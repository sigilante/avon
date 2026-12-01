/**  test_church.c
 *
 *  Church words (church.c), on aviary's spellings: numerals CSUC^(n-1) I,
 *  1 as I and 0 as K I, CSUC = S (S (K S) K), and its terms for ADD, MUL,
 *  EXP, PRED and SUB.
 *
 *  - A Church word prints, hashes and jams as its numeral; Scott words are
 *    unaffected.
 *  - A Church word applied to f and x unfolds in one step, to the reduct
 *    its term reaches, so even a weak head normal form is copy mode's.
 *  - Every operation agrees with copy mode's normal form on operands 0 .. 6
 *    (EXP 0 .. 4), firing once.
 *  - An operand not held runs the term; a divergent operand is never forced.
 *  - Copy mode runs a Church word's term, counts unchanged.
 *  - Collections keep Church words; fuel stops a run.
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
 *  copy mode on the plain term. */
static outcome run(const char *src, bool church, bool whnf, uint64_t fuel, uint32_t cap) {
    outcome out = { .status = AV_SIZE };
    av_arena *a = av_arena_new(cap);
    av_parse_error pe;
    uint32_t t = a ? av_parse(a, src, strlen(src), &pe) : AV_NONE;
    const char *err = NULL;
    if (t != AV_NONE && church && av_church_on(a, &err)) t = av_church_bind(a, t, NULL, NULL);
    else if (church) t = AV_NONE;
    if (t == AV_NONE) { av_arena_free(a); return out; }
    av_opts o = av_opts_default();
    o.strategy = church ? AV_SHARE : AV_COPY;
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

TEST_MAIN(
    TEST_CASE(a_church_word_prints_hashes_and_jams_as_its_numeral),
    TEST_CASE(a_church_word_unfolds_in_one_step),
    TEST_CASE(every_operation_agrees_with_copy_mode),
    TEST_CASE(an_operand_not_held_runs_the_term),
    TEST_CASE(a_divergent_operand_is_never_forced),
    TEST_CASE(copy_mode_runs_a_church_words_term),
    TEST_CASE(collections_keep_church_words_and_fuel_stops),
)
