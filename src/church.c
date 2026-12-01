/**  church.c
 *
 *  Church words: Church numerals held as numbers, for clients that are not
 *  Scott-encoded (DESIGN.md §6.16).  C n is a jet node flagged
 *  AV_JET_CHURCH whose id field holds n and whose term is CSUC p, p the
 *  predecessor: a Church word, I (1) or K I (0).  So n >= 2 in aviary's
 *  spelling, whose 1 is the bare leaf I, and n >= 1 where a numeral spells
 *  1 as CSUC (K I).  CSUC is
 *  S (S (K S) K), \n f x. f (n f x), the successor aviary's bracket
 *  abstraction writes in every numeral: it spells n >= 2 as CSUC applied
 *  n - 1 times to I, 1 as I and 0 as K I.  A reader sees the numeral
 *  through av_view, node for node.
 *
 *  Church words come from two places: closed numerals in the loaded term
 *  (av_church_bind) and the operations' results (reduce.c), which are
 *  built in the spelling above.  A Church word applied to f and x unfolds
 *  to f (p f x), the reduct its term reaches in five contractions, in one
 *  step.
 *
 *  The operations are aviary's terms for ADD, MUL, EXP, PRED and SUB,
 *  pinned node for node.  MUL is B and EXP is T, so they fire wherever B
 *  or T meets two numerals held; B m n f x is m (n f) x, f applied m n
 *  times, and T m n f x is n m f x, m^n times, whatever the program
 *  meant.  av_church_on runs each term on small numerals before the native
 *  code may stand in for it; lean/Church.lean proves it for every input.
 */

#include <stdlib.h>
#include <string.h>

#include "avon.h"
#include "jets.h"
#include "church_pins.h"

/*  CSUC, and aviary's bracket abstractions of the operations as
 *  combinator-benchmarks family C writes them (bench/families/c_church.py):
 *      ADD m n f x -> m f (n f x)        MUL m n f -> m (n f)
 *      EXP m n -> n m                    PRED n f x -> n (PSTEP f) (K x) I
 *      SUB m n -> n PRED m               PSTEP f g h -> h (g f)
 *  lean/Church.lean prints them as src/church_pins.h and proves each
 *  operation computes its function on every input, a held numeral a
 *  numeral, the unfold a reduct, and church_fire's arithmetic sound. */
static const char CSUC_TEXT[] = AV_PIN_CSUC;
static const char *const PINNED[AV_COP_COUNT] = {
    NULL, AV_PIN_CADD, AV_PIN_CMUL, AV_PIN_CEXP, AV_PIN_CPRED, AV_PIN_CSUB,
};

const char *av_church_pinned(unsigned op) {
    return op >= 1 && op < AV_COP_COUNT ? PINNED[op] : NULL;
}

uint32_t church_succ(av_arena *a, uint32_t pred) {
    uint32_t n;
    pred = av_res(a, pred);
    if (!a->church_suc || !av_church(a, pred, &n) || n >= AV_WORD_MAX) return AV_NONE;
    uint32_t t = arena_app_reserved(a, a->church_suc, pred);
    uint32_t w = arena_app_reserved(a, t, t);
    arena_set(a, w, (av_node){ (AV_JET << AV_TAG_SHIFT) | AV_JET_CHURCH | (n + 1), t });
    return w;
}

uint32_t church_build(av_arena *a, uint32_t v) {
    if (v == 0) return arena_app_reserved(a, AV_NODE_K, AV_NODE_I);
    uint32_t x = AV_NODE_I;
    for (uint32_t i = 1; i < v && x != AV_NONE; i++) x = church_succ(a, x);
    return x;
}

/*  ------------------------------------------------------------ the scan */

/*  Whether x denotes CSUC: compared as trees, through its wrappers. */
static bool is_csuc(const av_arena *a, uint32_t x, nmap *memo) {
    uint32_t v = av_view(a, x);
    uint64_t got;
    if (nmap_get(memo, v, &got)) return got != 0;
    bool yes = av_tag(a, v) == AV_APP && av_equal(a, v, a->church_suc, 64) == 1;
    nmap_put(memo, v, yes);
    return yes;
}

/*  Every closed Church numeral below t, children first: CSUC applied to
 *  I, K I or a Church word becomes a Church word in place, so each parent
 *  keeps it.  Jet nodes are passed through to their terms. */
static bool scan(av_arena *a, uint32_t t, long *made, nmap *seen, nmap *memo) {
    typedef struct { uint32_t node; bool done; } item;
    size_t cap = 256, top = 0;
    item *todo = malloc(cap * sizeof *todo);
    bool ok = todo != NULL;
    if (ok) todo[top++] = (item){ t, false };
    while (ok && top) {
        item it = todo[--top];
        uint32_t x = av_res(a, it.node);
        uint64_t v;
        if (av_tag(a, x) == AV_JET && !(av_left(a, x) & AV_JET_WORD) && !it.done) {
            x = av_res(a, av_right(a, x));          /* a jet node: its term */
        }
        if (av_tag(a, x) != AV_APP) continue;          /* leaves, words */
        if (!it.done) {
            if (nmap_get(seen, x, &v)) continue;
            if (!(ok = nmap_put(seen, x, 1))) break;
            if (top + 3 > cap) {
                item *q = realloc(todo, (cap *= 2) * sizeof *q);
                if (!(ok = q != NULL)) break;
                todo = q;
            }
            todo[top++] = (item){ x, true };
            todo[top++] = (item){ av_right(a, x), false };
            todo[top++] = (item){ av_left(a, x), false };
            continue;
        }
        uint32_t pred = av_res(a, av_right(a, x)), n;
        if (!av_church(a, pred, &n) || n >= AV_WORD_MAX || !is_csuc(a, av_left(a, x), memo))
            continue;
        uint32_t st = av_app(a, a->church_suc, pred);
        if (!(ok = st != AV_NONE)) break;
        arena_set(a, x, (av_node){ (AV_JET << AV_TAG_SHIFT) | AV_JET_CHURCH | (n + 1), st });
        (*made)++;
    }
    free(todo);
    return ok;
}

/*  The operation jet nodes reachable from t once the numerals are words:
 *  the B inside each numeral's CSUC went with the numeral.  -1: out of
 *  memory. */
static long sites(const av_arena *a, uint32_t t) {
    nmap seen = { 0 };
    size_t cap = 256, top = 0;
    uint32_t *todo = malloc(cap * sizeof *todo);
    long n = todo ? 0 : -1;
    if (todo) todo[top++] = t;
    while (n >= 0 && top) {
        uint32_t x = av_res(a, todo[--top]);
        uint64_t v;
        if (nmap_get(&seen, x, &v)) continue;
        if (!nmap_put(&seen, x, 1)) { n = -1; break; }
        if (av_tag(a, x) == AV_JET) {
            if (av_left(a, x) & AV_JET_WORD) continue;      /* a numeral */
            if (a->jets[AV_JET_ID(av_left(a, x))].church_op) n++;
            x = av_res(a, av_right(a, x));
        }
        if (av_tag(a, x) != AV_APP) continue;
        if (top + 2 > cap) {
            uint32_t *q = realloc(todo, (cap *= 2) * sizeof *q);
            if (!q) { n = -1; break; }
            todo = q;
        }
        todo[top++] = av_left(a, x);
        todo[top++] = av_right(a, x);
    }
    free(todo);
    nmap_free(&seen);
    return n;
}

/*  ----------------------------------------------------------- admission */

static uint32_t parse_text(av_arena *a, const char *s) {
    av_parse_error pe;
    return av_parse(a, s, strlen(s), &pe);
}

/*  The Church numeral k as a plain term, aviary's spelling, over a fresh
 *  CSUC each level. */
static uint32_t plain_church(av_arena *a, uint32_t k) {
    if (k == 0) return av_app(a, AV_NODE_K, AV_NODE_I);
    uint32_t t = AV_NODE_I;
    for (uint32_t i = 1; i < k && t != AV_NONE; i++) {
        uint32_t s = parse_text(a, CSUC_TEXT);
        t = s == AV_NONE ? AV_NONE : av_app(a, s, t);
    }
    return t;
}

/*  f applied v times to x, the markers. */
static uint32_t plain_power(av_arena *a, uint32_t f, uint32_t x, uint64_t v) {
    uint32_t t = x;
    for (uint64_t i = 0; i < v && t != AV_NONE; i++) t = av_app(a, f, t);
    return t;
}

#define ADMIT_MAX 4u

/*  Whether op's pinned term, applied to the numerals and the markers f and
 *  x, has f^v x for its normal form, v the native answer, on every operand
 *  up to ADMIT_MAX (EXP's exponent up to 3), run with no jets on private
 *  copies, never collecting. */
static bool admit(av_arena *a, unsigned op) {
    av_opts o = av_opts_default();
    o.no_collect = true;
    o.jets = false;
    o.max_steps = 10000000;
    uint32_t f = a->jet_mark[0], x = a->jet_mark[1];
    unsigned mmax = op == AV_COP_PRED ? 0 : ADMIT_MAX;
    unsigned nmax = op == AV_COP_EXP ? 3 : ADMIT_MAX + (op == AV_COP_PRED);
    for (uint32_t m = 0; m <= mmax; m++) {
        for (uint32_t n = 0; n <= nmax; n++) {
            uint64_t v = 0;
            switch (op) {
            case AV_COP_ADD: v = (uint64_t)m + n; break;
            case AV_COP_MUL: v = (uint64_t)m * n; break;
            case AV_COP_EXP: v = 1; for (uint32_t i = 0; i < n; i++) v *= m; break;
            case AV_COP_PRED: v = n ? n - 1 : 0; break;
            case AV_COP_SUB: v = m > n ? m - n : 0; break;
            default: return false;
            }
            uint32_t t = parse_text(a, PINNED[op]);
            if (op != AV_COP_PRED) {
                uint32_t cm = plain_church(a, m);
                t = t == AV_NONE || cm == AV_NONE ? AV_NONE : av_app(a, t, cm);
            }
            uint32_t cn = plain_church(a, n);
            t = t == AV_NONE || cn == AV_NONE ? AV_NONE : av_app(a, t, cn);
            t = t == AV_NONE ? t : av_app(a, t, f);
            t = t == AV_NONE ? t : av_app(a, t, x);
            uint32_t want = plain_power(a, f, x, v);
            if (t == AV_NONE || want == AV_NONE) return false;
            av_result r = av_reduce(a, t, &o);
            if (r.status != AV_NORMAL || av_equal(a, r.term, want, 1000000) != 1) return false;
        }
    }
    return true;
}

/*  -------------------------------------------------------- registration */

bool av_church_on(av_arena *a, const char **err) {
    if (a->church_suc) return true;
    if (a->ntmpls) {
        /* the operations' entries must exist before a template claims one */
        *err = "Church words must be on before templates are loaded";
        return false;
    }
    if (!jet_marks(a)) { *err = "out of memory"; return false; }
    uint32_t s = parse_text(a, CSUC_TEXT);
    if (s == AV_NONE) { *err = "out of memory"; return false; }
    a->church_suc = s;                      /* admit's numerals read it */
    for (unsigned op = 1; op < AV_COP_COUNT; op++) {
        if (!admit(a, op)) {
            a->church_suc = 0;
            *err = "a Church operation's term disagrees with its native code";
            return false;
        }
    }
    /* every term admitted: register all five, or none */
    uint32_t ids[AV_COP_COUNT];
    for (unsigned op = 1; op < AV_COP_COUNT; op++) {
        uint32_t p = parse_text(a, PINNED[op]);
        ids[op] = p == AV_NONE ? AV_NONE : pin_register(a, p, NULL, NULL, NULL, err);
        if (p == AV_NONE) *err = "out of memory";
        if (ids[op] != AV_NONE && (a->jets[ids[op]].church_op || a->jets[ids[op]].p2 ||
                                   a->jets[ids[op]].nock_dec || a->jets[ids[op]].hoon_dec)) {
            *err = "the term's digest is already another kind of jet";
            ids[op] = AV_NONE;
        }
        if (ids[op] == AV_NONE) {
            for (unsigned q = 1; q < op; q++) a->jets[ids[q]].church_op = 0;
            a->church_suc = 0;
            return false;
        }
        a->jets[ids[op]].church_op = (uint8_t)op;
    }
    return true;
}

bool av_church_hold(av_arena *a, uint32_t t, long *words, long *ops) {
    if (words) *words = 0;
    if (ops) *ops = 0;
    if (!a->church_suc) return true;
    for (uint32_t id = 0; id < a->njets; id++)
        if (a->jets[id].church_op && av_pin_bind(a, t, id) < 0) return false;
    long made = 0;
    nmap seen = { 0 }, memo = { 0 };    /* one walk: the constants share structure */
    bool ok = scan(a, t, &made, &seen, &memo);
    for (uint32_t g = 0; ok && g < a->nglobals; g++)    /* the templates' constants */
        ok = scan(a, a->tmpl_globals[g], &made, &seen, &memo);
    nmap_free(&seen);
    nmap_free(&memo);
    if (!ok) return false;
    if (words) *words = made;
    if (ops && (*ops = sites(a, t)) < 0) return false;
    return true;
}

uint32_t av_church_bind(av_arena *a, uint32_t t, long *words, long *ops) {
    if (words) *words = 0;
    if (ops) *ops = 0;
    if (!a->church_suc) return t;
    t = av_jets_match(a, t);
    return t != AV_NONE && av_church_hold(a, t, words, ops) ? t : AV_NONE;
}
