/**  test_church.c
 *
 *  Church words (church.c), on aviary's spellings: numerals CSUC^(n-1) I,
 *  1 as I and 0 as K I, CSUC = S (S (K S) K), and its terms for ADD, MUL,
 *  EXP, PRED and SUB.
 *
 *  - A Church word prints, hashes and jams as its numeral; Scott words are
 *    unaffected.
 *  - A Church word applied to f and x unfolds in one step, to the reduct
 *    its term reaches, so even a weak head normal form is copy mode's; one
 *    applied to f alone runs its term, whose weak head normal form it is.
 *  - Every operation agrees with copy mode's normal form on operands 0 .. 6
 *    (EXP 0 .. 4), firing once.
 *  - An operand not held runs the term; a divergent operand is never forced.
 *  - Copy mode runs a Church word's term, counts unchanged.
 *  - Where C n f is shared, the unfold leaves it as the term's run would,
 *    so weak head normal forms are share mode's on the plain term.
 *  - With templates (--discover): every operation agrees with copy mode
 *    and fires on numerals a template wraps; deferring instances' roots
 *    changes no count or state at any fuel to 400.
 *  - Collections keep Church words; fuel stops a run.
 *  - A Church word alone is a normal form, and making one never writes a
 *    word, so a numeral shared with an operation stays held.
 *  - A fire whose answer would crowd the node cap declines, and the term
 *    finishes the run.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "avon.h"
#include "test.h"

#define CSUC "S (S (K S) K)"

/*  aviary's spelling of the Church numeral n. */
static char *numeral(unsigned n) {
    size_t cap = 32 + 20 * (size_t)n;
    char *s = malloc(cap);
    if (!s) return NULL;
    if (n == 0) { strcpy(s, "(K I)"); return s; }
    size_t len = 0;
    for (unsigned i = 1; i < n; i++) len += (size_t)snprintf(s + len, cap - len, "(" CSUC " ");
    len += (size_t)snprintf(s + len, cap - len, "I");
    for (unsigned i = 1; i < n; i++) s[len++] = ')';
    s[len] = '\0';
    return s;
}

static char *power(unsigned v) {
    size_t cap = 8 + 4 * (size_t)v;
    char *s = malloc(cap);
    size_t len = 0;
    for (unsigned i = 0; i < v; i++) len += (size_t)snprintf(s + len, cap - len, "f (");
    len += (size_t)snprintf(s + len, cap - len, "x");
    for (unsigned i = 0; i < v; i++) s[len++] = ')';
    s[len] = '\0';
    /* av_print writes f (f x), not f (f (x)) */
    if (v) {
        char *t = malloc(cap);
        size_t k = 0;
        for (unsigned i = 0; i < v - 1; i++) k += (size_t)snprintf(t + k, cap - k, "f (");
        k += (size_t)snprintf(t + k, cap - k, "f x");
        for (unsigned i = 0; i + 1 < v; i++) t[k++] = ')';
        t[k] = '\0';
        free(s);
        return t;
    }
    return s;
}

typedef struct {
    av_status status;
    uint64_t  steps, unfolds, ops, declines;
    char      out[65536];
} outcome;

/*  src reduced: share mode with Church words and operations (church), or
 *  on the plain term in share mode (share) or copy mode. */
static outcome run_in(const char *src, bool church, bool share, bool whnf, uint64_t fuel,
                      uint32_t cap) {
    outcome out = { .status = AV_SIZE };
    av_arena *a = av_arena_new(cap);
    av_parse_error pe;
    uint32_t t = a ? av_parse(a, src, strlen(src), &pe) : AV_NONE;
    const char *err = NULL;
    if (t != AV_NONE && church && av_church_on(a, &err)) t = av_church_bind(a, t, NULL, NULL);
    else if (church) t = AV_NONE;
    if (t == AV_NONE) { av_arena_free(a); return out; }
    av_opts o = av_opts_default();
    o.strategy = church || share ? AV_SHARE : AV_COPY;
    o.church = church;
    o.whnf_only = whnf;
    o.max_steps = fuel;
    av_root_push(a, &t);
    av_result r = av_reduce(a, t, &o);
    av_root_pop(a);
    out.status = r.status;
    out.steps = r.steps;
    out.unfolds = r.church_unfolds;
    out.ops = r.church_ops;
    out.declines = r.church_declines;
    av_buf b = { 0 };
    if (r.term != AV_NONE && av_print(a, r.term, 10000000, &b) && b.len < sizeof out.out)
        memcpy(out.out, b.s, b.len + 1);
    av_buf_free(&b);
    av_arena_free(a);
    return out;
}

static outcome run(const char *src, bool church, bool whnf, uint64_t fuel, uint32_t cap) {
    return run_in(src, church, false, whnf, fuel, cap);
}

TEST(a_church_word_prints_hashes_and_jams_as_its_numeral) {
    char *c5 = numeral(5);
    av_arena *a = av_arena_new(1u << 12);
    av_parse_error pe;
    const char *err = NULL;
    REQUIRE(a && c5 && av_church_on(a, &err));
    uint32_t plain = av_parse(a, c5, strlen(c5), &pe);
    uint32_t t = av_parse(a, c5, strlen(c5), &pe);
    long words = 0;
    t = av_church_bind(a, t, &words, NULL);
    REQUIRE(t != AV_NONE);
    uint32_t n = 0;
    CHECK(av_church(a, t, &n) && n == 5);
    CHECK_EQ(words, 4);                     /* C2 .. C5; C1 is I */
    long sites = -1;
    uint32_t t2 = av_parse(a, c5, strlen(c5), &pe);
    REQUIRE(av_church_bind(a, t2, NULL, &sites) != AV_NONE);
    CHECK_EQ(sites, 0);                     /* the B in each CSUC is no site */
    CHECK(!av_is_word(a, av_res(a, t)) && !av_is_list(a, av_res(a, t)));
    uint32_t w;
    CHECK(!av_numeral(a, t, &w));           /* no Scott numeral */
    av_buf p1 = { 0 }, p2 = { 0 };
    CHECK(av_print(a, t, 10000, &p1) && av_print(a, plain, 10000, &p2) && strcmp(p1.s, p2.s) == 0);
    av_buf_free(&p1);
    av_buf_free(&p2);
    char h1[AV_HASH_LEN + 1], h2[AV_HASH_LEN + 1];
    CHECK(av_structural_hash(a, t, h1) && av_structural_hash(a, plain, h2) && strcmp(h1, h2) == 0);
    av_buf j1 = { 0 }, j2 = { 0 };
    CHECK(av_jam(a, t, 10000, &j1, NULL) && av_jam(a, plain, 10000, &j2, NULL));
    CHECK(j1.len == j2.len && memcmp(j1.s, j2.s, j1.len) == 0);
    av_buf_free(&j1);
    av_buf_free(&j2);
    CHECK_EQ(av_equal(a, t, plain, 1000), 1);
    av_arena_free(a);
    free(c5);
}

TEST(a_church_word_unfolds_in_one_step) {
    char *c6 = numeral(6), src[4096];
    snprintf(src, sizeof src, "%s f x", c6);
    outcome j = run(src, true, false, UINT64_MAX, 1u << 12);
    outcome p = run(src, false, false, UINT64_MAX, 1u << 12);
    char *want = power(6);
    CHECK_EQ(j.status, AV_NORMAL);
    CHECK(strcmp(j.out, want) == 0 && strcmp(p.out, want) == 0);
    CHECK_EQ(j.unfolds, 5);                 /* C6 .. C2; I f x is S, K, I's */
    CHECK_EQ(j.steps, 6);
    CHECK_EQ(p.steps, 5 * 5 + 1);
    /* weak head normal form: the unfold is its term's own reduct */
    outcome jw = run(src, true, true, UINT64_MAX, 1u << 12);
    outcome pw = run(src, false, true, UINT64_MAX, 1u << 12);
    CHECK_EQ(jw.status, AV_WHNF);
    CHECK(strcmp(jw.out, pw.out) == 0);
    CHECK_EQ(jw.steps, 1);
    CHECK_EQ(pw.steps, 5);
    /* with f alone: S (K f) (p f), the term's weak head normal form */
    snprintf(src, sizeof src, "%s f", c6);
    outcome j1 = run(src, true, true, UINT64_MAX, 1u << 12);
    outcome p1 = run(src, false, true, UINT64_MAX, 1u << 12);
    CHECK_EQ(j1.status, AV_WHNF);
    CHECK(strcmp(j1.out, p1.out) == 0);
    CHECK_EQ(j1.steps, p1.steps);
    /* alone it is a value, as its term is */
    outcome j0 = run(c6, true, true, UINT64_MAX, 1u << 12);
    outcome p0 = run(c6, false, true, UINT64_MAX, 1u << 12);
    CHECK(strcmp(j0.out, p0.out) == 0);
    CHECK_EQ(j0.steps, 0);
    free(c6);
    free(want);
}

TEST(every_operation_agrees_with_copy_mode) {
    for (unsigned op = 1; op < AV_COP_COUNT; op++) {
        unsigned mmax = op == AV_COP_PRED ? 0 : op == AV_COP_EXP ? 4 : 6;
        unsigned nmax = op == AV_COP_EXP ? 4 : 6;
        for (unsigned m = 0; m <= mmax; m++) {
            for (unsigned n = 0; n <= nmax; n++) {
                char *cm = numeral(m), *cn = numeral(n), src[8192];
                if (op == AV_COP_PRED)
                    snprintf(src, sizeof src, "(%s) %s f x", av_church_pinned(op), cn);
                else
                    snprintf(src, sizeof src, "(%s) %s %s f x", av_church_pinned(op), cm, cn);
                outcome j = run(src, true, false, UINT64_MAX, 1u << 14);
                outcome p = run(src, false, false, UINT64_MAX, 1u << 14);
                CHECK_EQ(j.status, AV_NORMAL);
                CHECK_EQ(p.status, AV_NORMAL);
                CHECK(strcmp(j.out, p.out) == 0);
                CHECK_EQ(j.ops, 1);
                free(cm);
                free(cn);
            }
        }
    }
}

TEST(an_operand_not_held_runs_the_term) {
    /* ADD (ADD 1 2) 3 f x: the outer operand is a call, not a numeral */
    char src[8192], *c2 = numeral(2), *c3 = numeral(3);
    const char *add = av_church_pinned(AV_COP_ADD);
    snprintf(src, sizeof src, "(%s) ((%s) I %s) %s f x", add, add, c2, c3);
    outcome j = run(src, true, false, UINT64_MAX, 1u << 14);
    outcome p = run(src, false, false, UINT64_MAX, 1u << 14);
    char *want = power(6);
    CHECK(strcmp(j.out, want) == 0 && strcmp(p.out, want) == 0);
    CHECK(j.declines >= 1);
    CHECK(j.steps < p.steps);
    free(c2);
    free(c3);
    free(want);
}

TEST(a_divergent_operand_is_never_forced) {
    /* MUL 0 Ω f x is K I (Ω f) x, which is x */
    char src[4096];
    snprintf(src, sizeof src, "(%s) (K I) (S I I (S I I)) f x", av_church_pinned(AV_COP_MUL));
    outcome j = run(src, true, false, 100000, 1u << 12);
    CHECK_EQ(j.status, AV_NORMAL);
    CHECK(strcmp(j.out, "x") == 0);
    CHECK_EQ(j.declines, 1);
}

TEST(copy_mode_runs_a_church_words_term) {
    char *c9 = numeral(9), src[4096];
    snprintf(src, sizeof src, "%s f x", c9);
    av_arena *a = av_arena_new(1u << 12);
    av_parse_error pe;
    const char *err = NULL;
    REQUIRE(a && av_church_on(a, &err));
    uint32_t t = av_parse(a, src, strlen(src), &pe);
    t = av_church_bind(a, t, NULL, NULL);
    REQUIRE(t != AV_NONE);
    av_opts o = av_opts_default();
    o.strategy = AV_COPY;
    av_result r = av_reduce(a, t, &o);
    outcome p = run(src, false, false, UINT64_MAX, 1u << 12);
    CHECK_EQ(r.status, AV_NORMAL);
    CHECK_EQ(r.steps, p.steps);
    CHECK_EQ(r.church_unfolds, 0);
    av_arena_free(a);
    free(c9);
}

TEST(collections_keep_church_words_and_fuel_stops) {
    /* ADD 300 300 f x in an arena of 1024 nodes: it must collect */
    char *c = numeral(300);
    REQUIRE(c);
    size_t len = 2 * strlen(c) + 256;
    char *src = malloc(len);
    REQUIRE(src);
    snprintf(src, len, "(%s) %s %s f x", av_church_pinned(AV_COP_ADD), c, c);
    outcome j = run(src, true, false, UINT64_MAX, 1u << 10);
    char *want = power(600);
    CHECK_EQ(j.status, AV_NORMAL);
    CHECK(strcmp(j.out, want) == 0);
    CHECK_EQ(j.ops, 1);
    outcome f = run(src, true, false, 100, 1u << 10);
    CHECK_EQ(f.status, AV_FUEL);
    CHECK_EQ(f.steps, 100);
    free(c);
    free(src);
    free(want);
}

TEST(a_church_word_alone_is_a_normal_form_and_stays_held) {
    char *c7 = numeral(7), src[8192];
    const char *ctx[] = { "%s", "K %s y", "g %s", "S (K g) I %s" };
    for (size_t i = 0; i < sizeof ctx / sizeof *ctx; i++) {
        snprintf(src, sizeof src, ctx[i], c7);
        outcome j = run(src, true, false, UINT64_MAX, 1u << 12);
        outcome p = run(src, false, false, UINT64_MAX, 1u << 12);
        CHECK_EQ(j.status, AV_NORMAL);
        CHECK(strcmp(j.out, p.out) == 0);
    }
    /* (\n. h n (ADD n n g y)) 7: h's argument is normalized first, and
     * the shared numeral must still be held after: ADD's operands are the
     * calls I n, so ADD declines, but n unfolds in one step each time */
    char lam[8192];
    snprintf(lam, sizeof lam, "S (S (K h) I) (S (S (S (S (K (%s)) I) I) (K g)) (K y)) %s",
             av_church_pinned(AV_COP_ADD), c7);
    outcome j = run(lam, true, false, UINT64_MAX, 1u << 12);
    outcome p = run(lam, false, false, UINT64_MAX, 1u << 12);
    CHECK_EQ(j.status, AV_NORMAL);
    CHECK(strcmp(j.out, p.out) == 0);
    CHECK_EQ(j.unfolds, 2 * 6);
    CHECK(j.steps < p.steps);
    free(c7);
}

TEST(a_fire_that_would_crowd_the_node_cap_declines) {
    /* MUL 300 300 f x: its answer's chain, 180,002 nodes, is past a quarter
     * of a 100,000 cap; the term runs and finishes */
    char *c = numeral(300);
    REQUIRE(c);
    size_t len = 2 * strlen(c) + 256;
    char *src = malloc(len);
    REQUIRE(src);
    snprintf(src, len, "(%s) %s %s f x", av_church_pinned(AV_COP_MUL), c, c);
    av_arena *a = av_arena_new(1u << 12);
    av_parse_error pe;
    const char *err = NULL;
    REQUIRE(a && av_church_on(a, &err));
    uint32_t t = av_church_bind(a, av_parse(a, src, strlen(src), &pe), NULL, NULL);
    REQUIRE(t != AV_NONE);
    av_opts o = av_opts_default();
    o.strategy = AV_SHARE;
    o.church = true;
    o.max_nodes = 100000;
    av_root_push(a, &t);
    av_result r = av_reduce(a, t, &o);
    av_root_pop(a);
    CHECK_EQ(r.status, AV_NORMAL);
    CHECK_EQ(r.church_ops, 0);
    CHECK_EQ(r.church_declines, 1);
    av_arena_free(a);
    free(c);
    free(src);
}

TEST(a_shared_partial_numeral_is_left_as_the_term_leaves_it) {
    /* S (S I (K x)) I (C n f): C n f is shared between the unfolded call
     * and an argument the weak head normal form shows */
    const char *ctx[] = { "S (S I (K x)) I (%s f)", "S (S I I) (K y) (%s f)",
                          "S (S (K g) I) (S I (K x)) (%s f)" };
    for (unsigned n = 2; n <= 5; n++) {
        char *c = numeral(n), src[4096];
        for (size_t i = 0; i < sizeof ctx / sizeof *ctx; i++) {
            snprintf(src, sizeof src, ctx[i], c);
            for (int whnf = 1; whnf >= 0; whnf--) {
                outcome j = run_in(src, true, true, whnf, UINT64_MAX, 1u << 12);
                outcome p = run_in(src, false, true, whnf, UINT64_MAX, 1u << 12);
                CHECK_EQ(j.status, p.status);
                CHECK(strcmp(j.out, p.out) == 0);
            }
        }
        free(c);
    }
}

/*  src with templates discovered, Church words on or off, instances'
 *  roots deferred or not. */
static outcome run_t(const char *src, bool church, bool no_defer, bool whnf, uint64_t fuel) {
    outcome out = { .status = AV_SIZE };
    av_arena *a = av_arena_new(1u << 14);
    av_parse_error pe;
    const char *err = NULL;
    uint32_t t = a ? av_parse(a, src, strlen(src), &pe) : AV_NONE;
    if (t != AV_NONE && church && !av_church_on(a, &err)) t = AV_NONE;
    av_tmplset *ts = t == AV_NONE ? NULL : av_templates_discover(a, t, 2, &err);
    if (ts) {
        t = av_jets_match(a, t);
        if (t != AV_NONE && !av_templates_bind(a, ts, t)) t = AV_NONE;
        av_templates_free(ts);
    } else {
        t = AV_NONE;
    }
    if (t != AV_NONE && church && !av_church_hold(a, t, NULL, NULL)) t = AV_NONE;
    if (t == AV_NONE) { av_arena_free(a); return out; }
    av_opts o = av_opts_default();
    o.strategy = AV_SHARE;
    o.templates = true;
    o.church = church;
    o.no_defer = no_defer;
    o.whnf_only = whnf;
    o.max_steps = fuel;
    av_root_push(a, &t);
    av_result r = av_reduce(a, t, &o);
    av_root_pop(a);
    out.status = r.status;
    out.steps = r.steps;
    out.unfolds = r.church_unfolds;
    out.ops = r.church_ops;
    out.declines = r.church_declines;
    av_buf b = { 0 };
    if (r.term != AV_NONE && av_print(a, r.term, 10000000, &b) && b.len < sizeof out.out)
        memcpy(out.out, b.s, b.len + 1);
    av_buf_free(&b);
    av_arena_free(a);
    return out;
}

TEST(every_operation_agrees_with_copy_mode_under_templates) {
    for (unsigned op = 1; op < AV_COP_COUNT; op++) {
        unsigned mmax = op == AV_COP_PRED ? 0 : 4, nmax = op == AV_COP_EXP ? 3 : 5;
        for (unsigned m = 0; m <= mmax; m++) {
            for (unsigned n = 0; n <= nmax; n++) {
                char *cm = numeral(m), *cn = numeral(n), src[8192];
                if (op == AV_COP_PRED)
                    snprintf(src, sizeof src, "(%s) %s f x", av_church_pinned(op), cn);
                else
                    snprintf(src, sizeof src, "(%s) %s %s f x", av_church_pinned(op), cm, cn);
                outcome j = run_t(src, true, false, false, UINT64_MAX);
                outcome p = run(src, false, false, UINT64_MAX, 1u << 14);
                CHECK_EQ(j.status, AV_NORMAL);
                CHECK(strcmp(j.out, p.out) == 0);
                CHECK_EQ(j.ops, 1);
                free(cm);
                free(cn);
            }
        }
    }
}

TEST(deferred_roots_change_nothing_with_church_words) {
    /* computed numerals and literal ones, through templates: FACT 4 by Y,
     * ADD 7 9, PRED of a sum */
    char *c4 = numeral(4), *c7 = numeral(7), *c9 = numeral(9), src[3][16384];
    const char *add = av_church_pinned(AV_COP_ADD), *mul = av_church_pinned(AV_COP_MUL),
               *pred = av_church_pinned(AV_COP_PRED);
    /* Y (\r n. ISZERO n 1 (MUL n (r (PRED n)))), ISZERO n = n (K (K I)) K */
    snprintf(src[0], sizeof src[0],
             "S (K (S I I)) (S (S (K S) K) (K (S I I))) (S (K (S (S (S (S I (K (K (K I)))) (K K)) (K I))))"
             " (S (K (S (S (K (%s)) I))) (S (S (K S) K) (K (%s))))) %s f x", mul, pred, c4);
    snprintf(src[1], sizeof src[1], "(%s) %s %s f x", add, c7, c9);
    snprintf(src[2], sizeof src[2], "(%s) ((%s) %s %s) f x", pred, add, c7, c9);
    for (int i = 0; i < 3; i++) {
        outcome full = run_t(src[i], true, false, false, UINT64_MAX);
        outcome plain = run(src[i], false, false, UINT64_MAX, 1u << 14);
        CHECK_EQ(full.status, AV_NORMAL);
        CHECK(strcmp(full.out, plain.out) == 0);
        for (uint64_t fuel = 0; fuel <= 400; fuel++) {
            for (int whnf = 0; whnf < 2; whnf++) {
                outcome d = run_t(src[i], true, false, whnf, fuel);
                outcome n = run_t(src[i], true, true, whnf, fuel);
                CHECK_EQ(d.status, n.status);
                CHECK_EQ(d.steps, n.steps);
                CHECK(strcmp(d.out, n.out) == 0);
            }
        }
    }
    free(c4);
    free(c7);
    free(c9);
}

TEST(a_fire_that_would_crowd_the_node_cap_declines_under_templates) {
    char *c = numeral(300);
    REQUIRE(c);
    size_t len = 2 * strlen(c) + 256;
    char *src = malloc(len);
    REQUIRE(src);
    snprintf(src, len, "(%s) %s %s f x", av_church_pinned(AV_COP_MUL), c, c);
    av_arena *a = av_arena_new(1u << 14);
    av_parse_error pe;
    const char *err = NULL;
    REQUIRE(a && av_church_on(a, &err));
    uint32_t t = av_parse(a, src, strlen(src), &pe);
    av_tmplset *ts = av_templates_discover(a, t, 2, &err);
    REQUIRE(ts);
    t = av_jets_match(a, t);
    REQUIRE(t != AV_NONE && av_templates_bind(a, ts, t));
    av_templates_free(ts);
    REQUIRE(av_church_hold(a, t, NULL, NULL));
    av_opts o = av_opts_default();
    o.strategy = AV_SHARE;
    o.templates = true;
    o.church = true;
    o.max_nodes = 100000;
    av_root_push(a, &t);
    av_result r = av_reduce(a, t, &o);
    av_root_pop(a);
    CHECK_EQ(r.status, AV_NORMAL);
    CHECK_EQ(r.church_ops, 0);
    CHECK(r.church_declines >= 1);
    /* a declining operation instantiates its template, as a run without
     * Church words does: the same steps and the same instantiations */
    av_arena *a2 = av_arena_new(1u << 14);
    REQUIRE(a2);
    uint32_t t2 = av_parse(a2, src, strlen(src), &pe);
    av_tmplset *ts2 = av_templates_discover(a2, t2, 2, &err);
    REQUIRE(ts2);
    t2 = av_jets_match(a2, t2);
    REQUIRE(t2 != AV_NONE && av_templates_bind(a2, ts2, t2));
    av_templates_free(ts2);
    o.church = false;
    av_root_push(a2, &t2);
    av_result r2 = av_reduce(a2, t2, &o);
    av_root_pop(a2);
    CHECK_EQ(r2.status, AV_NORMAL);
    CHECK_EQ(r.steps, r2.steps);
    CHECK_EQ(r.tmpl_calls, r2.tmpl_calls);
    av_arena_free(a2);
    av_arena_free(a);
    free(c);
    free(src);
}

TEST_MAIN(
    TEST_CASE(a_church_word_prints_hashes_and_jams_as_its_numeral),
    TEST_CASE(a_church_word_unfolds_in_one_step),
    TEST_CASE(every_operation_agrees_with_copy_mode),
    TEST_CASE(an_operand_not_held_runs_the_term),
    TEST_CASE(a_divergent_operand_is_never_forced),
    TEST_CASE(copy_mode_runs_a_church_words_term),
    TEST_CASE(collections_keep_church_words_and_fuel_stops),
    TEST_CASE(a_church_word_alone_is_a_normal_form_and_stays_held),
    TEST_CASE(a_fire_that_would_crowd_the_node_cap_declines),
    TEST_CASE(a_shared_partial_numeral_is_left_as_the_term_leaves_it),
    TEST_CASE(every_operation_agrees_with_copy_mode_under_templates),
    TEST_CASE(deferred_roots_change_nothing_with_church_words),
    TEST_CASE(a_fire_that_would_crowd_the_node_cap_declines_under_templates),
)
