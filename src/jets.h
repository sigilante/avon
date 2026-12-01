/**  jets.h
 *
 *  Internal to the runtime: node-keyed maps, and what the reducer needs
 *  from the dashboard.  Not part of the public interface.
 */

#ifndef JETS_H
#define JETS_H

#include <assert.h>

#include "avon.h"

/*  An invariant whose breach would write past the arena: checked in
 *  release builds too, as assert is not, and fatal, so a wrong
 *  reservation stops the process instead of corrupting the heap.  One
 *  compare on the allocation path. */
__attribute__((cold)) _Noreturn void av_invariant_failed(const char *what, const char *file,
                                                         int line);
#define AV_ALWAYS(cond, what) \
    (__builtin_expect(!!(cond), 1) ? (void)0 : av_invariant_failed((what), __FILE__, __LINE__))

typedef struct { uint32_t *key; uint64_t *val; size_t cap, n; } nmap;

bool     nmap_get(const nmap *m, uint32_t k, uint64_t *v);
bool     nmap_put(nmap *m, uint32_t k, uint64_t v);
void     nmap_free(nmap *m);

/*  A node-keyed map to digests, laid out as nmap is. */
typedef struct { uint32_t *key; av_digest *val; size_t cap, n; } dmap;

bool     dmap_get(const dmap *m, uint32_t k, av_digest *v);
bool     dmap_put(dmap *m, uint32_t k, av_digest v);
void     dmap_free(dmap *m);

/*  Structural digests: an atom's, from its name; an application's, from its
 *  two parts'. */
av_digest digest_leaf(const char *name);
av_digest digest_app(av_digest f, av_digest x);

/*  Every node's digest below t, keyed by viewed node. */
bool     hash_all(const av_arena *a, uint32_t t, dmap *m);

uint32_t jet_find(const av_arena *a, av_digest digest);

/*  The matcher's dictionary of jets' terms, freed with the arena. */
void jet_dict_free(av_arena *a);

/*  The profile's hooks (profile.c): charge one contraction of combinator
 *  c, whose partial applications are spine[-1] .. spine[-k], innermost
 *  first; follow a collection. */
void     profile_charge(av_profile *p, const uint32_t *spine, unsigned k, ski_leaf c);
void     profile_remap(av_profile *p, const av_gc *g);
/*  Templates (tmpl.c): an instance program's operands, as for residuals; a
 *  jet node wrapping inner for jet id (not the dashboard's term, so a run
 *  may write it); tmpl_instance, at the end of this file, an instance of
 *  T over args[0 .. T->k-1], allocating T->nops + T->nsuc nodes at most
 *  (reserve them first; it never collects).  With `into` a redex root, the
 *  instance is written there---its root application over the node, or an
 *  indirection to it---and `into` returned; AV_NONE, the instance's root. */
#define TMPL_CONST 0u
#define TMPL_ARG   1u
#define TMPL_RES   2u
#define TMPL_OPND(kind, i) ((kind) << 30 | (i))
uint32_t jet_wrap(av_arena *a, uint32_t id, uint32_t inner);
/*  The residual markers @x0 .. @x31, made if not yet: templates' formals. */
bool     jet_marks(av_arena *a);

/*  Words (words.c): W (n+1) over pred, a numeral held (K or a
 *  word), in two reserved nodes, or AV_NONE if pred is not one; a word's
 *  predecessor; whether a numeral operation's term computes it on the
 *  operands 0 .. 5, run in share mode on private copies, never collecting. */
uint32_t word_succ(av_arena *a, uint32_t pred);
static inline uint32_t word_pred(const av_arena *a, uint32_t w) {
    return av_right(a, av_right(a, w));
}
/*  Church words (church.c): C (n+1) over pred, a Church numeral held (K I,
 *  I or a Church word), in two reserved nodes, or AV_NONE if pred is not
 *  one; its predecessor is word_pred's.  church_build: the Church numeral
 *  v, I for 1 and K I for 0, in at most 2 v reserved nodes. */
uint32_t church_succ(av_arena *a, uint32_t pred);
uint32_t church_build(av_arena *a, uint32_t v);
/*  List words (words.c): L (n+1), the cell of x before rest, a list held
 *  (K or a list word), in three reserved nodes, or AV_NONE if rest is not
 *  one; a list word's head and rest. */
uint32_t list_cell(av_arena *a, uint32_t x, uint32_t rest);
static inline uint32_t list_head(const av_arena *a, uint32_t w) {
    return av_right(a, av_left(a, av_right(a, w)));
}
static inline uint32_t list_rest(const av_arena *a, uint32_t w) {
    return av_right(a, av_right(a, w));
}
bool     word_admit(av_arena *a, uint32_t term, unsigned op);
const char *av_word_pinned(unsigned op);
/*  The bit-string operations (words.c, "Bit strings"): op's pinned term,
 *  and whether term, that one, agrees with the native operation on small
 *  bit strings and tries. */
const char *av_bits_pinned(unsigned op);
bool     bits_admit(av_arena *a, uint32_t term, unsigned op);

/*  The jet stats' hooks (jetstats.c): a fire of jet id at jet node `node`;
 *  a miss; a share-mode demotion, copied or not; a jet node made fresh
 *  from jet owner's residual or term; a collection. */
void     jetstats_fire(av_jetstats *s, uint32_t node, uint32_t id);
void     jetstats_miss(av_jetstats *s, uint32_t id);
void     jetstats_demote(av_jetstats *s, uint32_t id, bool copied);
void     jetstats_made(av_jetstats *s, uint32_t node, uint32_t owner, unsigned kind);
void     jetstats_remap(av_jetstats *s, const av_gc *g);
/*  A template instance over args, by its body's head (jetstats.c). */
void     jetstats_instance(av_jetstats *s, const av_arena *a, uint32_t id, const uint32_t *args);

/*  A redex root rewritten in place is no longer loaded code. */
void     profile_rewrote(av_profile *p, uint32_t node);

/*  A fresh instance of jet id's residual over args[0 .. arity-1].  The
 *  caller has reserved jets[id].nodes nodes, so this never collects.
 *  With fresh_jets, the template's jet nodes are copied too, so a share-
 *  mode run can demote them without touching the template. */
uint32_t jet_instance(av_arena *a, uint32_t id, const uint32_t *args,
                      bool fresh_jets);

/*  A private copy of jet id's term, its inner jet nodes copied: what a
 *  share-mode run may write.  The caller has reserved jets[id].term_nodes
 *  nodes. */
uint32_t jet_term_copy(av_arena *a, uint32_t id);

/*  A dashboard entry for term t under its digest, with no residual: the
 *  key an interpreter jet attaches to.  The existing entry if its term is
 *  t's; a digest is 64 bits, so an entry under it holding another term is
 *  a collision, refused.  AV_NONE when refused or out of memory, with *why
 *  saying which (why may be NULL). */
uint32_t jet_entry_for(av_arena *a, av_digest digest, uint32_t t, const char **why);

/*  What jet_entry_for and registration say of a collision: a caller tells a
 *  refusal from running out of memory by this pointer. */
extern const char jet_collision[];

/*  Fire the interpreter jet of dashboard entry id over argv[0 .. params+1]
 *  (the parameters, the fuel, the datum), spending at most host_left
 *  contractions.  1: fired, *out the outcome datum and *charge the
 *  contractions spent.  0: declined; the caller steps the interpreter.
 *  -1: stop the run with *st (and *fault if a nested check failed). */
int interp_fire(av_arena *a, uint32_t id, const uint32_t *argv,
                const av_opts *o, uint64_t host_left, uint32_t *out,
                uint64_t *charge, av_status *st, bool *fault);

/*  --jet-check for an interpreter jet: the unjetted interpreter over the
 *  same arguments must peel to the same result constructor and decode to
 *  the same payload.  False only on a definite disagreement. */
bool interp_check(av_arena *a, uint32_t id, uint32_t node, const uint32_t *argv,
                  uint32_t out);

/*  The unquoter's jet (install.c): UQ d, d the argument, installed
 *  natively; the charge is the probes' contractions.  1 fired, 0
 *  declined.  And its check against UQ's own reduction. */
int  install_fire(av_arena *a, uint32_t datum, const av_opts *o, uint64_t host_left,
                  uint32_t *out, uint64_t *charge);
bool install_check(av_arena *a, uint32_t node, uint32_t datum, uint32_t out);

/*  The compiler jet (compiler.c): abs x t, argv[0] x and argv[1] t,
 *  answered natively; and its check against the term's reduction. */
int  compile_fire(av_arena *a, const uint32_t *argv, const av_opts *o, uint64_t host_left,
                  uint32_t *out, uint64_t *charge);
bool compile_check(av_arena *a, uint32_t node, const uint32_t *argv, uint32_t out);

/*  The Poseidon2 jet's output (p2.c): stateN s in P2_STATE_NODES
 *  reserved nodes at most; it never collects. */
#define P2_STATE_NODES (2u + 16u * 32u * 5u)
uint32_t p2_state_build(av_arena *a, const uint32_t s[16]);
/*  P's registration without the digest pin, for tests with a stand-in
 *  term. */
uint32_t p2_register(av_arena *a, uint32_t p, bool pin, const char **err);

/*  Pinned jets (pin.c).  pin_register makes p a dashboard entry, its
 *  pin_nodes set, refusing it unless its full digest is sha256 or sha256b (no
 *  pin when sha256 is NULL; sha256b may be NULL), with `refusal` as the message; the caller refuses an entry of the
 *  other pinned kind, and sets its own: registering a term again is a no-op.
 *  pin_same: whether x is jet id's term, node for node, within pin_budget
 *  pairs (false past them, or out of memory): enough for any x that is the
 *  term as a tree, shared or not, up to PIN_TREE_MAX nodes.  pairT x y =
 *  S (S I (K x)) (K y), read through views and built from reserved nodes,
 *  si the node S I. */
uint32_t pin_register(av_arena *a, uint32_t p, const char *sha256, const char *sha256b,
                      const char *refusal, const char **err);
#define PIN_TREE_MAX (1u << 22)
bool     pin_same(const av_arena *a, uint32_t x, uint32_t id);
bool     pin_pair_read(const av_arena *a, uint32_t t, uint32_t *x, uint32_t *y);
uint32_t pin_pair_build(av_arena *a, uint32_t si, uint32_t x, uint32_t y);

/*  The Nock decrements' output (nockdec.c), in NOCK_DEC_NODES reserved
 *  nodes at most; it never collects.  nock_dec_build: Cell (Atom k) rest,
 *  k below 2^32; nock_dec_err: Err. */
#define NOCK_DEC_NODES (17u + 32u * 6u)
uint32_t nock_dec_build(av_arena *a, uint32_t k, uint32_t rest);
uint32_t nock_dec_err(av_arena *a);
/*  Hoon's ++dec's output: Atom k, k below 2^32, within NOCK_DEC_NODES. */
uint32_t hoon_dec_build(av_arena *a, uint32_t k);

/*  The decrements' readers (nockdec.c) over a reader c: with c->force
 *  NULL, the term as it stands (av_nock_dec_read, av_hoon_dec_read);
 *  else every node read is first given to c->force, which reduces it in
 *  place to a weak head normal form and returns it, or AV_NONE to give up
 *  (c->stop is then set, and what the reader returns is meaningless).  A
 *  reduction in place is a weak reduction t ->> t', so a fire on t' is
 *  licensed for t (skinock's hoon_dec_bare_fire_sound_red,
 *  hoon_dec_fire_sound_red; for jetT decF, dec_transport under the same
 *  step). */
typedef struct dec_rd dec_rd;
struct dec_rd {
    const av_arena *a;
    uint32_t      (*force)(dec_rd *c, uint32_t t);
    bool            stop;
};
int nock_dec_read_rd(dec_rd *c, uint32_t t, uint32_t *k, uint32_t *rest);
int hoon_dec_read_rd(dec_rd *c, uint32_t t, uint32_t *k);

/*  The census's hook (census.c): x was put in function position with
 *  `avail` arguments at the head. */
void census_record(av_census *c, const av_arena *a, uint32_t x, size_t avail);

/*  The frame trace's hook (trace.c): before an S contraction of the head
 *  run, the slots stk[base..top).  False if the trace cannot follow. */
bool trace_step(av_trace *t, const av_arena *a, const uint32_t *stk, size_t base,
                size_t top, uint64_t step);

/*  The persistent arena (pma.c): an in-place write of node i marks its
 *  chunk; growth maps more of the reservation; a collection copies back
 *  into the mapping and marks everything; freeing unmaps. */
void pma_touch(av_arena *a, uint32_t i);
bool pma_grow(av_arena *a, uint64_t nodes);
void pma_collected(av_arena *a, const av_node *to, uint32_t used);
void pma_release(av_arena *a);

/*  An application in a node the caller has already reserved (ensure(),
 *  av_reserve): av_app with its check for room and its call inlined away,
 *  the reservation having made the room.  The instance loops' allocator. */
static inline uint32_t arena_app_reserved(av_arena *a, uint32_t f, uint32_t x) {
    AV_ALWAYS(a->used < a->cap, "allocation past what was reserved");
    uint32_t i = a->used++;
    a->nodes[i] = (av_node){ f, x };
    return i;
}

/*  Every in-place write of an existing node goes through here. */
static inline void arena_set(av_arena *a, uint32_t i, av_node n) {
    if (a->pma) pma_touch(a, i);
    a->nodes[i] = n;
}

/*  The fact store, for the interpreter jet's native lookup (src/scry.c):
 *  which of the first n facts has path `path` (leaves leaf[i]): 1 with
 *  *which, 0 none, -1 unprintable; fact i's answer copied into a; whether
 *  t is fact i's answer; fact i's key path with the leaves leaf[i]. */
int      facts_find(const av_facts *f, size_t n, av_arena *a, uint32_t path,
                    const uint32_t *leaf, size_t *which);
uint32_t facts_answer(const av_facts *f, size_t i, av_arena *a);
bool     facts_same_answer(const av_facts *f, size_t i, const av_arena *a, uint32_t t);
uint32_t facts_live_path(const av_facts *f, size_t i, av_arena *a, const uint32_t *leaf);

/*  An instance of template T (declared above, with tmpl.c's other hooks):
 *  inlined into the reducer's two call sites, a fire's fixed cost being
 *  most of a small template's. */
static inline __attribute__((always_inline))
uint32_t tmpl_instance(av_arena *a, const av_tmpl *T, const uint32_t *args,
                                     uint32_t into) {
    /* scratch, sized at load for every template: the instructions'
     * results, then the constants' nodes */
    assert(a->tmpl_scratch_cap >= T->nops + T->nconsts);
    uint32_t *out = a->tmpl_scratch, *cv = out + T->nops;
    for (uint32_t j = 0; j < T->nconsts; j++) cv[j] = a->tmpl_globals[T->consts[j]];
    /* an operand is base[kind][index]: no branch on its kind */
    const uint32_t *const base[3] = { cv, args, out };
#define OPND(x) (base[(x) >> 30][(x) & AV_PAYLOAD])
    const uint32_t *ops = T->ops;
    uint32_t n = T->nops;
    /* the root application is written over the redex root, as S writes its
     * result: no node for it, no indirection to it */
    bool in_place = into != AV_NONE && T->root_last && !(T->sucop && T->sucop[n - 1]);
    uint32_t end = in_place ? n - 1 : n;
    if (!T->sucop) {
        /* the common loop, the arena's pointer and bump counter held in
         * locals: nothing it stores can move them */
        av_node *nodes = a->nodes;
        uint32_t used = a->used;
        AV_ALWAYS(a->cap - used >= end, "allocation past what was reserved");
        for (uint32_t i = 0; i < end; i++) {
            nodes[used] = (av_node){ OPND(ops[2 * i]), OPND(ops[2 * i + 1]) };
            out[i] = used++;
        }
        a->used = used;
    } else {
        for (uint32_t i = 0; i < end; i++) {
            uint32_t f = OPND(ops[2 * i]), x = OPND(ops[2 * i + 1]), v;
            /* SUC of a numeral held: a word, two nodes where one was */
            out[i] = T->sucop[i] && av_numeral(a, x, &v) && v < AV_WORD_MAX
                   ? word_succ(a, x) : arena_app_reserved(a, f, x);
        }
    }
    if (in_place) {
        arena_set(a, into, (av_node){ OPND(ops[2 * (n - 1)]), OPND(ops[2 * (n - 1) + 1]) });
        return into;
    }
    uint32_t root = OPND(T->root);
    if (into != AV_NONE)
        arena_set(a, into, (av_node){ (AV_IND << AV_TAG_SHIFT) | root, 0 });
    return into != AV_NONE ? into : root;
#undef OPND
}

#endif /* JETS_H */
