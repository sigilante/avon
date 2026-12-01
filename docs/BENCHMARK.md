# Benchmarks

What was measured, at which commits, and how to measure it again. The
design each measurement informed is in `docs/DESIGN.md`; the commands are
in `docs/RUNTIME.md`.

**Counts are exact, times are not.** A contraction count depends only on
the term, the strategy and the jets, and reproduces exactly at the same
commits. Times were taken on one machine, often under load, and are given
as the method says (best of five, interleaved, user CPU) where that method
was used; a single wall-clock figure is marked as one.

**The machine.** Apple M4 Max, 16 cores, 48 GB, macOS 26.6.2, Apple clang
21.0.0 (Command Line Tools), `make` (`-O2`). Load averages during runs
ranged from about 5 to 12, mostly a browser.

## The SKIjack-0 front end compiling itself

The headline workload: skijack's front end, a SKIjack program compiled to
one term, run in Avon's `share` mode on its own source, reaching every
name's term hash for hash with Python's (§20.3). Each row changed one
thing; the source grew along the way, so the names column is the program's
size.

| # | avon | skijack | change | names | contractions | time |
|---|---|---|---|---:|---:|---|
| 1 | `52093bc` | `a333629` | the first fixed point | 375 | 2,176,424,461 | about 40 s wall, renderer included |
| 2 | `a3b36ff` | `8b861ee` | linear recursion analysis; search trees for rules, memo, names | 433 | 1,262,327,332 | 16 s wall, Avon alone |
| 3 | `8d80314` | `711d6c4` | identifiers interned; tries keyed by their bits | 492 | 740,558,347 | 10.5 s wall, Avon alone |
| 4 | `eb054d8` | `e706d6e` | the result read by probing (`avon front0`), no renderer | 492 | 306,991,371 | 8.0 s wall; 4.38 s user, best of 5, at `a0fba14` without templates |
| 5 | `a0fba14` | `5f81687` | supercombinator templates (§6.9) | 492 | 21,238,890 | 0.97 s user, best of 5 |
| 6 | `f414272` | `8b34529` | data jets (§6.10): constructors dispatched, fused into the branch | 492 | 17,389,998 | 0.92 s user, best of 5, against row 5's 0.96 s run beside it |

- Rows 1–3 wrote the result out through a renderer (`render0.ascii.ski`)
  as a tree of marker atoms for `avon reduce` to print; its contractions
  are in their counts. The profile put the renderer at 13.8% of row 1,
  32.7% of row 2 and 29.3% of row 3.
- Row 5's 21,238,890 includes 18,930,884 template instantiations, one step
  each. Of its 0.97 s, 0.39 s loads and checks the templates (6 MB of
  printed terms); the compile itself took about 0.58 s against row 4's
  4.38 s.
- Avon's commit is the binary each row ran. `b984542` changed only
  DESIGN.md, so row 2 is the same at either. At `a0fba14` without
  `--templates`, row 4's workload takes the same 306,991,371 contractions
  it took at `eb054d8`.
- Row 6's 17,389,998 includes 6,554,787 instantiations and 8,527,205
  dispatches, 3,848,892 of them fused into the branch's template. The
  front end names no numeral operation; 9 closed numerals became words.
  Both row 5 and row 6 load templates for about 0.39 s, so the compile
  itself went from about 0.57 s to 0.53 s.
- Every row's output is the same set of terms, checked by hash against
  Python's; rows 4, 5 and 6 also agree with each other byte for byte.

**Reproduce.** At the listed commits, from skijack's `python/`:

```sh
PYTHONPATH=. python3 -m skijack.selfhost.run0 --avon ~/avon/build/avon            # rows 1-4
PYTHONPATH=. python3 -m skijack.selfhost.run0 --avon ~/avon/build/avon --templates  # row 5
PYTHONPATH=. python3 -m skijack.selfhost.run0 --avon ~/avon/build/avon --templates --data  # row 6
```

The fixed-point line reports the contractions.

### Where row 1's time went, and what rows 2–4 changed

The profile (`avon reduce --profile`, §6.7, avon `a3b36ff`) charges each
contraction to the named code it runs. On row 1:

| | share |
|---|---:|
| name comparison (`eqCode`, `eqName`, `eqBit`, `andB`, `notB`) | 39.5% |
| built at run time (S, K, I: Scott dispatch the cases read) | 32.2% |
| the renderer | 13.8% |
| everything else | 14.5% |

Split by call site, the recursion analysis's quadratic comparisons were
24.5% and the memo's linear scans 4.7%. Rows 2 and 3 removed them. After
row 2, name comparison was 11.4% of the run.

## Jets on the front end

Measured at avon `7e6ff17`, skijack `e706d6e` (row 4's front end), each
output checked identical to the unjetted run. *Work* is contractions
stepped plus fires, since a fire in `share` mode is charged its copy cost.

| jets | work | user time, best of 5 |
|---|---:|---:|
| none | 306,991,371 | 5.31 s |
| birds (`jets/birds.tsv`) | 271,732,988 (−11%) | 5.31 s |
| constructors (`--ctors`) | 228,890,634 (−25%) | 5.12 s |
| census top 40 and birds | 317,361,509 (+3%) | 7.58 s |
| its own rules, 5–64 atoms | 353,526,862 (+15%) | 7.20 s |
| all of these | 251,033,829 (−18%) | 7.41 s |

These timings ran under a load average near 12, which is why "none" is
5.31 s here and 4.38 s in row 4.

- Residual jets for all 747 of the front end's rules of eight atoms or
  more had not finished after 13.5 minutes. A separate run of the 587
  rules over 64 atoms, capped at 30 million contractions, never missed and
  demoted four times: the cost was the fires, each instantiating a large
  residual, not demotion.
- A first constructor-jet run did not finish in 20 minutes: the constructor
  scan sized each subterm with its own walk. Avon `8d80314` sizes every
  node in one pass, and the scan takes seconds.

Templates (row 5) are the jet mechanism that pays here: they instantiate
the compiler's own supercombinators without copying what sharing reduces
once.

## Jets on the corpora, together and alone

`avon jetstat` (avon `7e6ff17`) on skijack's conformance corpus and
SKIlark's workloads, 84 runs that halt (`--halting` leaves out two
fuel-bounded loops, 800,000 of the 2.66 million contractions). The jets:
`census --top=40 --emit` (201 rows with their layers) and the 153 bird
encodings, 348 registered.

| | copy | share |
|---|---:|---:|
| contractions, no jets | 1,858,830 | 1,169,837 |
| absorbed by the jets together | 1,313,452 | 1,228,237 |
| fires | 109,793 | 90,848 |
| contractions stepped, with jets | 545,378 | 202,448 |
| each jet alone, summed | 11,329,207 | 10,886,105 |

- Together the jets absorb 88% less than their alone figures summed:
  small patterns are eaten by the supercombinators around them.
  `S (K (S (K K)))` absorbs 216,345 alone and 28,250 together; T 147,292
  and 6,136; Cons 188,005 and 39,235.
- Every nested fire came from another jet's residual (Y fires L 14,792
  times, L fires KM 16,567); none from a term entered after a miss. There
  were 61 misses in all.
- Every `copy` count, with jets on, equals the manifest's.

## Templates on the corpus

Avon `a0fba14`, skijack `5f81687`: the 43 conformance runs that halt, in
`share` mode, with the corpus's templates (`templates.tsv` from
`skijack.export`), fuel ten times the manifest's.

| | steps |
|---|---:|
| SKI | 640,853 |
| with templates | 63,774 (36,616 instantiations) |

Every run reaches the same normal form. Of the corpus's 240 templates,
110 are used: 128 are the constructors of a 128-way character type, past
the 32 arguments a template takes, and 2 are duplicates or bare leaves.

## Against the Reduceron

The Reduceron is Naylor and Runciman's template-instantiation machine on
an FPGA ("The Reduceron reconfigured and re-evaluated", JFP 22(4–5), 2012).
Its benchmarks are small lazy programs in F-lite, a subset of Haskell. Five
of them are ported to SKIjack in `tests/workloads/reduceron/`: OrdList
and Queens2, which the paper calls purely symbolic; Clausify, almost so;
and Taut and PermSort, whose integers are small. Avon runs each at `0c7682b`, compiled by
skijack `bbb2ff4`, in `share` mode, as SKI and with templates (§6.9).

### The published numbers

From the paper: Table 6 (the Reduceron on a Virtex-5 at 96 MHz), Table 5
(GHC 7.0.3 `-O2` on a 3 GHz Core 2 Duo) and Table 7 (hand-reductions per
clock cycle). A hand-reduction is a function or primitive application,
counting the functions case compilation introduces and excluding
constructor reduction, updating and unwinding.

| program | Reduceron, s | GHC, s | hand-reductions per cycle |
|---|---:|---:|---:|
| Adjoxo | 0.39 | 0.07 | 0.65 |
| Braun | 0.74 | 0.27 | 0.46 |
| Cichelli | 0.41 | 0.06 | 0.52 |
| Clausify | 0.73 | 0.20 | 0.54 |
| CountDown | 0.19 | 0.05 | 0.62 |
| Fib | 2.52 | 0.28 | 0.90 |
| KnuthBendix | 0.19 | 0.05 | 0.47 |
| Mate | 6.74 | 0.66 | 0.52 |
| MSS | 0.69 | 0.13 | 0.65 |
| OrdList | 0.98 | 0.61 | 0.43 |
| PermSort | 1.62 | 0.51 | 0.43 |
| Queens | 1.00 | 0.11 | 0.72 |
| Queens2 | 1.29 | 0.47 | 0.40 |
| SumPuz | 3.82 | 0.80 | 0.46 |
| Taut | 0.57 | 0.16 | 0.46 |
| While | 0.36 | 0.08 | 0.49 |

The paper puts the Reduceron at 4–5 times slower than GHC on the PC and
at 6.4 times fewer cycles than its 2007 design.

### The ports

Each port keeps the original's algorithm, inputs and evaluation order.
SKIjack has no integers and no polymorphic data, so four things change:

- integers become Scott numerals (PermSort's 1–10, Taut's counts,
  Clausify's symbols, all 0) and Taut's variable names become five-bit
  codes;
- each list type is declared once per element type, with its own `map`
  and `append`;
- a type may have one binary self-referential constructor, so Taut's
  `And` and `Implies` and Clausify's `Con` and `Dis` hold a pair;
- every `main` checks its answer and returns a boolean: OrdList's and
  Taut's are the original's; Queens2 checks 2,680 solutions, PermSort the
  list 1..10, Clausify the one clause `([0], [])` that
  `clausify_ref.py`, a transliteration of the original, computes.

Every run returns True. Changing each expected answer (93 queens for 92 on
eight, a non-tautology, `([], [0])`, the list 0..10) makes it return False.
PermSort is the port that differs most: its `<=` walks two numerals, up to
ten steps where the Reduceron takes one.

### Results

Avon at `0c7682b`; user CPU, best of five, interleaved; load average 3.3
to 4.7.

| program | SKI steps | SKI, s | template steps | instantiations | templates, s | Reduceron, s | templates ÷ Reduceron |
|---|---:|---:|---:|---:|---:|---:|---:|
| OrdList | 1,030,065,841 | 23.12 | 111,124,752 | 92,915,213 | 2.74 | 0.98 | 2.8 |
| Queens2 | 979,383,271 | 10.49 | 103,498,308 | 92,891,133 | 2.54 | 1.29 | 2.0 |
| Taut | 1,047,965,671 | 21.91 | 85,212,816 | 68,331,304 | 2.01 | 0.57 | 3.5 |
| Clausify | 943,064,451 | 10.37 | 100,493,557 | 88,121,044 | 2.70 | 0.73 | 3.7 |
| PermSort | 2,741,630,882 | 29.94 | 307,482,207 | 244,002,158 | 7.76 | 1.62 | 4.8 |

- **Time.** With templates Avon takes 2.0 to 4.8 times the Reduceron's
  time, 3.2 by geometric mean; as SKI, 18 times. Against the paper's GHC
  it takes 4.5 to 15 times, 9.1 by geometric mean, on a machine a decade
  newer than GHC's.
- **Work.** Counting the Reduceron's hand-reductions as rate × time × 96
  MHz (40.5 million for OrdList, 49.5 Queens2, 25.2 Taut, 37.8 Clausify,
  66.9 PermSort), Avon instantiates 1.9 to 2.7 templates per
  hand-reduction, and PermSort 3.6. A template instantiation counts what a
  hand-reduction excludes: a constructor applied to its case's
  alternatives is one. SKI takes 20 to 42 contractions per hand-reduction.
- **Rate.** Avon spends 24 to 27 ns per step with templates. The
  Reduceron spends 19 to 26 ns per hand-reduction on these five: a
  10.4 ns cycle at 0.40 to 0.54 per cycle. As SKI Avon steps 91 to 93 million contractions a second on
  Queens2, Clausify and PermSort and 45 to 48 million on OrdList and Taut;
  those two spend 44 to 45% of their time collecting ("Plain SKI at half
  rate: the collector", below).
- Templates cut steps 8.9 to 12.3 times and time 3.8 to 10.9 times.

**Reproduce** at `1e2f24f`, where the ports are as above:

```sh
python3 tests/workloads/reduceron/run.py --avon build/avon --skijack ~/skijack
```

It prints each port's steps, instantiations and best user time, and fails
if an answer is not True.

### With data jets

Data jets (§6.10) run on the same ports with one change to three of them:
`eqNat`, `leNat`, `add` and `mul` in Clausify, PermSort and Queens2 now
call the prelude's numeral operations (`eqNat m n = natIfEq m n True
False`), as the originals call integer primitives. That changes their SKI:
the prelude's operations are `Y`-tied, and cost more as pure SKI than the
hand-written recursions did. The table above keeps the ports as they were
at `0c7682b`; this one is avon `f414272`, skijack
`8b34529`, every mode run beside the others, user CPU,
best of five, load average about 2.5.

| program | SKI, s | templates: steps | s | data: steps | instantiations | dispatches (fused) | numeral operations | s | Reduceron, s | data ÷ Reduceron |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| OrdList | 22.32 | 111,124,752 | 2.76 | 86,769,589 | 37,791,738 | 30,768,312 (24,355,163) | 0 | 2.49 | 0.98 | 2.5 |
| Queens2 | 10.30 | 103,498,309 | 2.61 | 79,407,036 | 34,024,582 | 34,778,139 (24,089,377) | 4 | 2.31 | 1.29 | 1.8 |
| Taut | 21.41 | 85,212,816 | 2.05 | 69,679,137 | 25,590,624 | 27,207,001 (15,533,679) | 0 | 1.86 | 0.57 | 3.3 |
| Clausify | 12.00 | 104,257,799 | 2.88 | 68,204,552 | 25,887,702 | 33,708,614 (28,524,686) | 3,764,243 | 2.43 | 0.73 | 3.3 |
| PermSort | 43.28 | 313,717,527 | 9.20 | 132,810,527 | 52,797,028 | 42,114,724 (39,508,198) | 6,235,320 | 4.34 | 1.62 | 2.7 |

- **Time.** Data jets take 1.10 to 1.19 times less time than templates on
  OrdList, Queens2, Taut and Clausify, and 2.12 times less on PermSort,
  whose comparisons of list elements run on words; 1.28 by geometric
  mean. Clausify's 3.8 million numeral operations gain little: its
  symbols are all 0, and comparing 0 with 0 was a step or two as a term,
  where PermSort's elements run to 10. Against the Reduceron, 1.8 to 3.3 times its time, 2.7 by
  geometric mean, where templates on these ports take 3.4.
- **Where the gain comes from.** Fusion takes a `case` from three steps
  to two -- the function, then constructor and branch in one -- but a
  fused step still builds the branch's instance, so time falls by about a
  tenth, as the estimate from the sampling profile below had it. The numeral operations fire only on
  operands already words: 6.2 million times in PermSort, 3.8 million in
  Clausify, 4 times in Queens2, whose counts are built lazily.
- **Counts.** A dispatch and a numeral operation are one step each, and
  appear in their own columns; the steps column is contractions plus
  instantiations plus these.

**Before building: where a templated step's time goes.** A sampling
profile (`sample`, 1 s, Queens2 with templates at `0c7682b`): `whnf_share`
47% of samples, `av_app` 23%, `tmpl_instance` 21%, `try_interp` 5%, the
collector 3%. No constructor template missed its continuations on any of
the five ports, which is why the plan's constructor-value nodes were
dropped (§6.10).

**Reproduce.**

```sh
python3 tests/workloads/reduceron/run.py --avon build/avon --skijack ~/skijack
```

It runs each port as SKI, with templates and with data jets, prints every
count and the best user time, and fails if an answer is not True.

### Remeasured, 2026-10-04

Every share-mode change since, together: data jets, the case joined to its
instance, `--fix`, and deferred roots (`DESIGN.md` §6.10, §6.11, §6.13).
Avon `reduceron-remeasure` over `f51e478`, skijack `312288c`, `run.py`,
user CPU, best of five, interleaved; load average 2.3 to 5.1, and 4.2 to
7.2 for the inlined runs, on 16 cores. Each cell: seconds, then the
multiple of the Reduceron's time.

| program | SKI | templates | data jets | + `--fix` | `--fix`, inlined |
|---|---:|---:|---:|---:|---:|
| OrdList | 22.91, 23.4 | 2.45, 2.50 | 2.06, 2.10 | 1.94, 1.98 | 1.92, 1.96 |
| Queens2 | 10.74, 8.3 | 2.37, 1.84 | 1.90, 1.47 | 1.90, 1.47 | 1.94, 1.50 |
| Taut | 22.82, 40.0 | 1.71, 3.00 | 1.55, 2.72 | 1.52, 2.67 | 1.33, 2.33 |
| Clausify | 12.54, 17.2 | 2.28, 3.12 | 1.79, 2.45 | 1.76, 2.41 | 1.52, 2.08 |
| PermSort | 46.09, 28.5 | 7.72, 4.77 | 3.52, 2.17 | 3.33, 2.06 | 2.90, 1.79 |
| geometric mean | 20.7 | 2.90 | 2.14 | 2.08 | 1.91 |

- **Avon takes 1.47 to 2.67 times the Reduceron's time, 2.08 by
  geometric mean;** compiled with skijack's inlining, 1.50 to 2.33 and
  1.91. "Y unfolded in one step" had 2.22 and 1.98, before the case join
  and deferred roots.
- **Every count is as before.** With templates, data jets and `--fix`,
  the steps, instantiations, dispatches and unfoldings equal the tables
  above.
- **Plain SKI paid for the deferral at first.** Before deferral, the
  reducer read and wrote the stack as plain nodes. Merged, every
  argument read tested the entry's kind, even in runs that defer
  nothing: plain SKI ran 5 to 10% slower than at `c46df7d`, interleaved.
  `whnf_share` is now compiled twice, deferral a constant in each, and
  the copy that defers nothing reads the stack as before. Against
  `50d74d8`, the last commit before deferral, plain SKI at `66634fa`
  retires 2.9 to 3.2% more instructions on all five ports and takes 1.0
  to 3.4% more cycles, best of three, interleaved (`reduce --whnf` on
  each port's `main.ski`). `2851dff`, before the split, retired 20.0 to
  21.9% more. Of the remaining 3%, deferral costs 1.5% of instructions
  and all of the extra cycles; the release checks of `9bd012d` cost 1.7%
  of instructions and no cycles. Removing deferral's extra instructions
  leaves the cycles 2 to 4% over `50d74d8`, from back-end stalls whose
  cause is not located. Deferral stays, for its 5.8 to 14.5% on the
  template runs (`AUDIT.md` item 25). With `--fix`,
  the same pairs run 4 to 9% faster than at `c46df7d`.
- **The SKI column is not the table above's.** Clausify's and PermSort's
  ports call the prelude's numeral operations since "With data jets",
  which cost more as pure SKI.

### Other machines

- **NORMA** (Scheevel, 1986), a Turner-combinator machine, did about
  250,000 reductions a second at 5 MHz, 0.125 per cycle (the Reduceron
  paper, §6.10). Avon's SKI mode does 45 to 93 million.
- **Heron** (Ramsay and Stewart, IFL 2023) reimplements the Reduceron on
  an Alveo U280 at 193 MHz. Its per-benchmark results are plots, not
  tables. It reports its runtime at 48% of the Reduceron's, 1.88% of
  the device against the Reduceron's 90%, and GHC 8.6.5 on an i7-1250U
  doing 22% of its hand-reductions per cycle, on an i3-4030U 15%. It beats
  GHC on the i3 on 5 of 16 benchmarks; desktop and server CPUs beat it by
  about 2.5 times. At 48%, Avon's templates would trail Heron by about 6.7
  times on these five; this is an estimate, not a measurement.
- **SKIM** (Clarke, Gladstone, MacLean and Norman, LISP 1980): its
  figures were not obtained. The paper is a scanned PDF behind the ACM
  library.

### What the comparison does not say

- The ports are not the originals. Scott numerals and pair constructors
  add work the Reduceron's integers and wide constructors avoid; PermSort
  pays most.
- The Reduceron's times include its garbage collector (0.9% to 4.4% of
  them on these five) and ran on 2012 hardware; Avon's include loading
  and checking templates.
- Eleven benchmarks are not ported. Fib, Queens, Braun and the rest do
  integer arithmetic (Braun compares the numbers 0 to 255 six thousand
  times over), which Scott numerals would turn into a different benchmark.

## The cost of a step

With templates and data jets a step cost about 570 instructions, at 4.6
instructions a cycle: Queens2's heap is 0.5 MB and PermSort's 67 MB, and
each took about 30 ns a step, so the cost is instructions, not memory. A
template whose body is one node (`M M`, M = `S I I` with the template
`v0 v0`) took 314 instructions a fire; pure SKI takes 130 a contraction.

Avon `aeae3c9`, on master, each change measured by
instructions retired (`/usr/bin/time -l`, deterministic), then user CPU,
best of five:

| change | instructions a step, Queens2 with data jets | a one-node fire |
|---|---:|---:|
| data jets as committed (`c065aa4`) | 568 | 314 |
| allocation inlined where `ensure()` reserved | 511 | 298 |
| the root application written over the redex root | 512 | 272 |
| the instance loop without reloads or a branch per operand | 470 | 283 |
| `try_interp` called only for jets with an interpreter's role | 424 | 230 |
| the scratch sized at load; the instance builder inlined | 401 | 193 |

| program | before, s | after, s |
|---|---:|---:|
| OrdList | 2.58 | 2.25 |
| Queens2 | 2.38 | 2.01 |
| Taut | 1.90 | 1.71 |
| Clausify | 2.50 | 2.16 |
| PermSort | 4.59 | 3.95 |
| the front end | 0.96 | 0.91 |

Tried and taken out, each within noise: reusing the collector's buffers
between collections, growing the heap at a quarter full rather than half
(3 to 5% for twice the memory), and a tighter spine-unwinding loop. What
is left of a one-node fire, 190 instructions, is spread two to seven at a
time over the loop's checks.

## Plain SKI at half rate: the collector

**OrdList and Taut run plain SKI at half the others' rate because they
collect for 44 to 45% of their time.** Their live sets reach 11 and 21
million nodes, beyond the caches, and copying a node then costs 31 to 49
ns against about 3 ns for the other ports. Without the collector every
port steps 57 to 62 million contractions a second.

Avon `8839645` with the collector timed (a scratch build, not committed;
its forwarding is now Avon's),
the ports compiled at skijack `935683f` without inlining, `reduce --whnf`
in share mode, one run each under `/usr/bin/time -l`:

| program | contractions | user, s | collecting, s | collections | largest live set, nodes | nodes copied | ns a copy | instructions a step | instructions a cycle | without the collector, M/s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| OrdList | 1,030,065,841 | 32.70 | 14.65 | 59 | 21,383,539 | 299,542,838 | 49 | 195 | 1.59 | 57 |
| Taut | 1,047,965,671 | 30.77 | 13.67 | 237 | 11,433,025 | 442,490,147 | 31 | 201 | 1.75 | 61 |
| Queens2 | 979,586,993 | 16.58 | 0.89 | 1,013 | 956,535 | 273,303,914 | 3.3 | 184 | 2.77 | 62 |
| Clausify | 1,101,162,615 | 19.17 | 1.40 | 24,663 | 28,319 | 488,662,657 | 2.9 | 193 | 2.83 | 62 |
| PermSort | 4,000,853,681 | 71.12 | 6.35 | 7,898 | 1,455,976 | 2,254,640,633 | 2.8 | 198 | 2.87 | 62 |

- **Instructions are not the difference; cycles are.** Every port retires
  184 to 201 instructions a contraction. OrdList and Taut retire 1.6 to
  1.75 a cycle, the others 2.8.
- **The cost is in copying.** Cheney's scan reaches a large live set in an
  order unrelated to memory, about one cache miss a node. Page reclaims
  (180,663 on OrdList) cost under a second.
- **Forwarding is written into from-space** (since 2026-10-30; it was a side
  array), so a copy reads one array, not two, and a collection allocates
  only its to-space. In the scratch build above it took OrdList's
  collecting from 14.65 s to 13.56 and Taut's from 13.67 to 13.43. With
  templates, data jets and `--fix` the five inlined ports take the same
  steps and, best of five interleaved against `793337f`, 0.98 to 1.005
  times the time.
- **`--aggressive-heap` trades memory for collections:** the arena grows
  while the live set passes a quarter of it, not half. OrdList collects 27
  times, not 59, copying 121 million nodes, not 300; Taut 101 times, not
  237, copying 175 million, not 442. Every step and answer is the same.
  Avon `b552988`, plain SKI, `reduce --whnf` in share mode, best of three
  interleaved runs under `/usr/bin/time -l` (each run within 0.5% of its
  best):

  | Port | Arena grows past | Time (s) | Peak footprint (MiB) |
  |---|---|--:|--:|
  | OrdList | half | 29.89 | 2,044 |
  | OrdList | quarter | 20.16 | 3,583 |
  | Taut | half | 29.07 | 952 |
  | Taut | quarter | 26.35 | 1,928 |

  OrdList runs 1.48 times faster for 1.75 times the memory; Taut 1.10
  times faster for 2.0 times.
- **What would remove it** is copying long-lived nodes once: a nursery
  collected alone, its survivors promoted. OrdList copies its live set
  about 14 times over (300 million copies, a largest live set of 21
  million).
- **Templates and data jets leave little of it.** `--templates` and
  `--fix` do not apply to plain SKI, and with them OrdList's live set is
  2.3 million nodes (`--fix`) or 584 (`--memory`) ("Y shared", below).

## What the gap is made of

**Per step Avon is at the Reduceron's pace; it takes more steps.** Avon
`aeae3c9`, data jets, against Table 6's times and Table 7's rates (a
hand-reduction every 1/(rate x 96 MHz)):

| program | Avon ÷ Reduceron | Avon steps per hand-reduction | ns a step | Reduceron ns a hand-reduction |
|---|---:|---:|---:|---:|
| OrdList | 2.30 | 2.14 | 25.9 | 24.2 |
| Queens2 | 1.56 | 1.60 | 25.3 | 26.0 |
| Taut | 3.00 | 2.77 | 24.5 | 22.6 |
| Clausify | 2.96 | 1.80 | 31.7 | 19.3 |
| PermSort | 2.44 | 1.99 | 29.7 | 24.2 |

A step takes about 90 cycles of a 4.5 GHz core; a hand-reduction takes
the Reduceron 2.3 cycles at 96 MHz.

A step here is Avon's step: an S, K or I contraction, an instantiation, a
fused dispatch or a numeral operation, each counted as one ("Counts",
above). A fused dispatch does the work of two template steps, so the pace
per step depends on that rule; the times in the first column do not.

**Recursion re-derives its fixed point.** One-line loops, per element (the
difference of runs over 200 and 100), with templates and data jets:

| loop | steps | of them instantiations and dispatches | S, K, I |
|---|---:|---:|---:|
| `loop n = n \|> { Zero True ; Suc m loop m }` | 8 | 2 | 6 |
| `walk (build n)` | 16 | 5 | 11 |
| `count n acc`, accumulating `Suc acc` | 18 | 8 | 10 |

The S, K and I are `Y`'s: skijack ties recursion as `Y g`, and SKI's Y
cannot share its unfolding -- a pure term has no cycle -- so every
recursive call unfolds it again.

**Taken apart** (avon `e74e581`, tag `experiment/knot`, not for
merging; `tests/workloads/reduceron/variants/measure.py` there). Three
changes, measured alone and together, each port answering True, best of
three, the time as a multiple of the Reduceron's:

- the *knot*: `avon reduce --knot` rewrites each `Y g` of the loaded term
  to the cycle `n = g n`, the graph form of what `Y g` denotes, so a
  recursive call unfolds nothing;
- a *variant* of each port by hand: small helpers inlined (`and`,
  `implies`, `not`, `or`, `comp`), as the Reduceron's compiler inlines
  (its Table 3 credits inlining with 10 to 27% of cycles); Taut's names
  and Queens2's tags as numerals compared by `natIfEq`, where the
  Reduceron compares integers.

| program | as it is | knot | variant | variant and knot |
|---|---:|---:|---:|---:|
| OrdList (inlined) | 2.21 | 1.73 | 2.00 | 1.57 |
| Queens2 (tags as numerals) | 1.48 | 1.49 | 1.42 | 1.41 |
| Taut (names as numerals, inlined) | 2.86 | 2.60 | 1.57 | 1.34 |
| Clausify (inlined) | 2.88 | 2.45 | 2.66 | 2.25 |
| PermSort (inlined) | 2.37 | 1.65 | 2.07 | 1.35 |
| geometric mean | 2.30 | 1.93 | 1.90 | 1.55 |

- The knot is the largest single gain: 1.44 times on PermSort, 1.28 on
  OrdList. Queens2's S, K and I are cases on `False` and `Nil`, which
  are one step by nature; the knot leaves it where it was.
- Numerals decide Taut: its names compared as numerals, not five bits at a
  time, take 1.63 s to 0.96 s by themselves; inlining takes it to 0.89.
- Inlining alone is worth 1.08 to 1.15 times.
- What remains is Clausify, whose connectives are pairs (a SKIjack type
  has one binary self-reference), and Queens2.

Each is compatible with a proven SKI machine: inlining is skijack's, its
output pure SKI; numerals are words (§6.10, §18.2); a knot is a node
written once with its own address, a witness row that a fixed-point
theorem would license.

## Inlining

skijack's inlining pass (skijack `21cdef7`, branch `inline`;
`RUNTIME-DESIGN.md` §10), off by default, unfolds small non-recursive
functions at their calls and simplifies the cases it exposes: what the
hand-made variants of "What the gap is made of" did by hand, automatically.
Avon `9cf2b9f`; `run.py --inline` against `run.py`, run one after the
other, user CPU, best of five, load average about 2; every answer True.

| program | data jets, s | inlined, s | speedup | inlined ÷ Reduceron | steps | inlined steps | SKI, s | inlined SKI, s |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| OrdList | 2.09 | 1.94 | 1.08 | 1.98 | 86,769,589 | 75,241,689 | 22.02 | 25.85 |
| Queens2 | 1.92 | 1.92 | 1.00 | 1.49 | 79,407,036 | 78,750,055 | 10.08 | 10.04 |
| Taut | 1.62 | 1.40 | 1.16 | 2.46 | 69,679,137 | 54,575,750 | 21.19 | 21.24 |
| Clausify | 2.07 | 1.74 | 1.19 | 2.38 | 68,204,552 | 62,167,886 | 11.65 | 11.79 |
| PermSort | 3.65 | 3.10 | 1.18 | 1.91 | 132,810,527 | 120,339,895 | 42.54 | 42.56 |

- With data jets, inlining takes 1.12 times less time by geometric mean,
  and the ports from 2.25 times the Reduceron's time to 2.01. Queens2's
  helpers are higher-order (`one (eq L)`), and its numbers stay.
- As pure SKI it gains nothing, and costs OrdList 17%: a larger body is
  more S and K plumbing.
- The front end compiled with it (`run0 --inline`): 14,448,777 steps
  against 17,389,998 with templates and data jets, all 492 names the same,
  0.84 s against 0.85 s -- the compile itself is about 0.45 s of each,
  loading the templates the rest.

**Reproduce.** `python3 tests/workloads/reduceron/run.py --avon build/avon
--skijack ~/skijack` against the same with `--no-inline`, skijack at
`21cdef7` or later.

**The default since 2026-10-30.** `run.py` and the fixture exporters
(`tests/fixtures/`, `tests/data/`, `tests/kernel/`, `tests/drivers/`)
compile with the pass; `--no-inline` turns it off and writes what they
wrote before. At skijack `935683f` the ports' counts with data jets are this
table's inlined ones, step for step, and every answer is True. Every
measurement above this section, and "Y unfolded in one step" below, was
taken without the pass; rerun them with `--no-inline`. Two exporters keep
it off: `tests/selfhost/` records the bracket abstractions front0 must
reproduce, and `tests/zkwords/measure.py` measures lean-ski's statements as
lean-ski compiles them. On `tests/data/nats`, the
pass costs 0.4 to 0.7% more steps as SKI, with templates and with
`--discover` (58,360, 7,840 and 8,205 against 58,140, 7,789 and 8,170)
and none with data jets (5,986) or `--fix` (4,201).

## Y unfolded in one step

`--fix` (DESIGN §6.11) rewrites `Y g` to `g (Y g)` in one step, against the
true cycle `n = g n` of `e74e581` (tag `experiment/knot`, built from the
same code plus `--knot`). Avon `fix-jet` over `68a19a4`; every mode with
templates and data jets; user CPU, best of five, interleaved; load average
2 to 3; every answer True. Each cell: time, steps, time as a multiple of
the Reduceron's.

| program | data jets | + `--fix` | + cycle | fix ÷ cycle |
|---|---:|---:|---:|---:|
| OrdList | 2.12 s, 86.8M, 2.16 | 2.02 s, 77.6M, 2.07 | 1.69 s, 75.3M, 1.73 | 1.20 |
| Queens2 | 1.92 s, 79.4M, 1.49 | 1.93 s, 79.4M, 1.49 | 1.89 s, 79.4M, 1.47 | 1.02 |
| Taut | 1.63 s, 69.7M, 2.86 | 1.60 s, 67.6M, 2.81 | 1.46 s, 67.1M, 2.55 | 1.10 |
| Clausify | 2.10 s, 68.2M, 2.87 | 2.07 s, 65.6M, 2.83 | 1.75 s, 64.8M, 2.39 | 1.18 |
| PermSort | 3.73 s, 132.8M, 2.30 | 3.52 s, 116.8M, 2.17 | 2.60 s, 112.9M, 1.61 | 1.35 |
| geometric mean, ÷ Reduceron | 2.28 | 2.22 | 1.90 | 1.17 |

Compiled with skijack's inlining, the geometric means are 2.04, 1.98 and
1.77, and fix ÷ cycle 1.12.

- **The steps fall almost as far as the cycle's; the time does not.**
  `--fix` takes 1.03 times less time than data jets alone; the cycle 1.20.
- **The difference is memory.** Peak resident set, PermSort: 244 MB with
  data jets, 266 MB with `--fix`, 3.5 MB with the cycle; OrdList 236, 244
  and 3.4 MB. Instructions, PermSort: 59.1, 56.8 and 45.3 billion. A cycle
  shares one node for a function's recursion; each unfolding makes a fresh
  `Y g`, and the lazy structures (PermSort's pending permutations) keep
  every copy they captured.
- **The front end:** 16,892,457 steps with `--fix` against 17,389,998,
  124,279 unfoldings, 0.83 s against 0.85 s, the same names.
- **The plan's gate** was `--fix` within about 10% of the cycle; it is
  17% off (12% inlined). The cycle's worth is its sharing, which an
  acyclic unfolding cannot have; making a cycle safe is a plan of its own
  (DESIGN §6.11).

**Reproduce.** `python3 tests/workloads/reduceron/run.py --avon build/avon
--skijack ~/skijack` (its `fix` mode); the cycle from `e74e581`'s binary
with `--templates=DIR --data --knot`.

## Y shared (`--memory`)

`--memory` (`DESIGN.md` §6.11, "Shared") against `--fix`, Avon
`fix-shared` over `eb71bb1`, share mode with templates and data jets.
Time: user CPU, best of five, interleaved, load average 1.3 to 2.7. Live
set: the largest after any collection, from a build that logs each one.

| program | `--fix`, s | shared, s | ratio | largest live set, nodes | peak memory, MB | unfoldings, `--fix` → shared |
|---|---:|---:|---:|---:|---:|---:|
| OrdList | 1.85 | 1.86 | 0.99 | 2,289,826 → 584 | 235 → 4 | 2.3M → 27.1M |
| Queens2 | 1.81 | 2.05 | 0.88 | 11,303 → 7,802 | 4 → 4 | 8,782 → 26.9M |
| Taut | 1.46 | 1.45 | 1.01 | 529,958 → 6,241 | 62 → 4 | 0.52M → 10.2M |
| Clausify | 1.68 | 1.63 | 1.03 | 856,744 → 3,972 | 63 → 8 | 0.86M → 16.7M |
| PermSort | 3.15 | 2.86 | 1.10 | 3,991,450 → 1,379 | 237 → 4 | 4.0M → 40.3M |

- **The memory is the cycle's.** The tag `experiment/knot` (the cycle
  `n = g n`) leaves 590 nodes live on OrdList and 1,355 on PermSort.
- **The time is not.** By geometric mean the shared unfolding takes as
  long as `--fix`, where the cycle took 1.17 times less. Every recursive
  call passes through the shared `Y g`, its jet and a table lookup: the
  unfoldings column counts them. Queens2 recurses shallowly, so `--fix`
  kept little and the lookups only cost.
- **Steps rise with them:** OrdList 103.4 million against 77.6, PermSort
  156.8 against 116.8. The front end compiles itself in 19.8 million
  against 16.9, in 0.76 s against 0.75, hash for hash.

**The ceiling for a true cycle, measured 2026-10-05.** The knot's rewrite
of `experiment/knot`, grafted onto `eb71bb1` in a scratch build (not
committed), against `--fix` and `--memory` from the same build; user CPU,
best of five, interleaved, load average 2.2 to 2.8. Every port answers
`Ff`.

| program | `--fix`, s | `--memory`, s | knot, s | `--fix` ÷ knot | knot ÷ Reduceron |
|---|---:|---:|---:|---:|---:|
| OrdList | 1.94 | 1.90 | 1.66 | 1.17 | 1.69 |
| Queens2 | 1.86 | 2.10 | 1.85 | 1.01 | 1.43 |
| Taut | 1.49 | 1.48 | 1.39 | 1.07 | 2.44 |
| Clausify | 1.73 | 1.67 | 1.52 | 1.14 | 2.08 |
| PermSort | 3.32 | 2.97 | 2.65 | 1.25 | 1.64 |
| geometric mean | | | | 1.12 | 1.82 |

A cycle would take 1.12 times less time than `--fix` by geometric mean,
and Avon from 2.08 times the Reduceron's time to 1.82. Its peak memory,
3 to 8 MB, is `--memory`'s. Safe cycles are parked on this measurement
(`WORKLIST.md`, item 4).

## What becomes of an instance's cells

**Strictness has little to save here; the spine does.** Avon `strictness`
branch, `make stats` (`build/stats/avon`, `src/sstats.h`), share mode with
templates and data jets, each run's steps and answer equal to the release
binary's. An instance writes its body's open applications. A *spine* cell
is only ever the function part of another application in the body, so it
is unwound as soon as the instance is. An *argument thunk* is an argument
cell that is a redex when written. It is *forced* when the reducer first
unwinds through it, and *never forced* when the collector finds it dead or
the run ends with it.

| program | instances | cells | spine | argument thunks | thunks forced | case on a known value (of instances) | speculable ops |
|---|---:|---:|---:|---:|---:|---:|---:|
| OrdList | 62.1M | 185.3M | 62% | 34.1M (18%) | 91% | 10.9M (18%) | 0 |
| Queens2 | 58.1M | 244.9M | 63% | 45.1M (18%) | 69% | 15.8M (27%) | 0 |
| Taut | 41.1M | 182.1M | 63% | 37.0M (20%) | 69% | 19.4M (47%) | 0 |
| Clausify | 54.4M | 257.7M | 61% | 20.8M (8%) | 60% | 19.7M (36%) | 1 |
| PermSort | 92.3M | 352.6M | 65% | 49.8M (14%) | 85% | 14.3M (16%) | 0 |
| the front end | 10.4M | 54.5M | 65% | 10.4M (19%) | 50% | 5.8M (56%) | 0 |

- **Speculation has nothing to take.** Not one numeral operation in the
  five ports meets both its numerals already held when its cell is
  written, and only Clausify has one. The operands are thunks themselves.
  An instance already makes a word of SUC applied to a word (§6.10), and
  SUC applied to a thunk is rare (93,224 times in the front end, 32,960 in
  Queens2, none elsewhere).
- **Thunks are 8 to 20% of the cells, and 50 to 91% of them are forced.**
  Most are forced 10 to 100 steps after they are written. Update in place
  already writes a forced thunk's value over its own cell, so forcing it
  early would save the revisit, not the node. The 9 to 50% never forced
  are what laziness saves, and an eager evaluation could not skip them
  without a proof that they are needed.
- **A body that cases on a formal that arrived as a value** -- a
  constructor short of its continuations, or a numeral -- is 16 to 56% of
  instances. The next step dispatches on it; joining that dispatch to the
  instance would save a step and the root's write each time.
- **Spine cells are 61 to 65% of everything an instance writes.** The
  Reduceron writes no spine: it pushes the body's spine onto the stack and
  writes only the other applications to the heap, updating a shared redex
  root when its value is reached. Avon writes the whole result over the
  redex root at once, so that every pointer to it sees the value.

**Most spine cells are contracted through at once** (measured
2026-10-04, `make stats`, the same runs with the case join on; a joined
instance writes no spine and is not counted). An instance's spine is
*under a saturated head* when the body's head, with the arguments it
already holds and the body's own, can step at once: the reducer then
unwinds the spine it has just written and contracts through it, writes a
deferred update of the redex root would skip. The rest belong to an
instance that is a value, or that waits for arguments its context
supplies; some of those may be skippable too, so the first column is a
lower bound on what deferral could save.

| program | spine cells | under a saturated head | a value or awaiting arguments |
|---|---:|---:|---:|
| OrdList | 105.1M | 58.4M (55.5%) | 46.8M |
| Queens2 | 99.9M | 71.6M (71.7%) | 28.2M |
| Taut | 61.8M | 51.3M (83.0%) | 10.5M |
| Clausify | 107.3M | 96.7M (90.1%) | 10.7M |
| PermSort | 199.3M | 122.9M (61.7%) | 76.4M |
| the front end | 19.5M | 18.5M (94.9%) | 1.0M |

So deferring the root's update could skip at least 55 to 95% of spine
cells, which are 61 to 65% of what instances write: a third to three
fifths of all instance cells. What it would cost is a frame per deferred
root and a write when a shared root reaches its value; the time saved
is not measured.

## A case joined to its instance

**Joining a case to its instance saves time, not instructions.** Avon
`18fccbf` against its parent `cd3c73a`, both on master and built clean, share mode with
templates and data jets, user time best of 5. The ratio is the base
binary's time over the joined one's, from paired runs. Every answer,
step, instantiation, dispatch and fused count is the base's, with and
without `--fix` (`DESIGN.md` §6.10, "A case joined to its instance").

| program | joins | base, s | joined, s | ratio | instructions | peak memory, MB |
|---|---:|---:|---:|---:|---:|---:|
| OrdList | 6,222,282 | 2.33 | 2.33 | 1.00 | +5.9% | 230 → 222 |
| Queens2 | 15,824,179 | 2.08 | 1.99 | 1.05 | +2.8% | 5 → 5 |
| Taut | 15,018,246 | 1.76 | 1.66 | 1.06 | +0.1% | 58 → 70 |
| Clausify | 12,511,833 | 2.25 | 2.08 | 1.08 | −1.8% | 56 → 66 |
| PermSort | 10,681,769 | 4.06 | 4.04 | 1.01 | +4.3% | 234 → 225 |
| the front end | 4,040,346 | 0.85 | 0.78 | 1.09 | −2.0% | 166 → 159 |

A repeat of the five ports' timing gave ratios within 0.008 of these.
The front end's time includes 0.39 s of loading templates.

- **Where the instructions go.** Nearly every instance of these programs
  is of a case template, and most meet their formal unevaluated: OrdList
  tries 36.2 million joins and makes 6.2 million, PermSort 46.6 million
  and 10.7 million. On a build instrumented to count them, a join saved
  about 180 to 210 instructions. Each attempt that fails spends its test,
  so OrdList and PermSort retire more instructions than before.
- **Where the time comes from.** Joins are 16% of instantiations in
  OrdList, 20% in PermSort, 47% in Queens2, 48% in Clausify, 59% in Taut
  and 62% in the front end. The time falls where that share is high and
  holds level where it is low. A join writes no spine and no root
  application, and the reducer does not unwind them; fewer nodes through
  the cache is the likely cause, not measured here.
- **Memory.** Fewer nodes are written, yet peak memory falls on three
  programs and rises on two. Peak memory follows when the arena doubles,
  which a different allocation pattern moves; that is the likely cause,
  not measured here.

**Reproduce.** Build `18fccbf` and `cd3c73a` each into its own tree, and
run `python3 tests/workloads/reduceron/run.py --avon BIN` with each binary,
one after the other; compare the `data` and `fix` rows.

## Deferred roots

**Leaving an instance's root and spine in the stack runs 5.8 to 14.5%
faster.** Avon `2851dff`, on master, with deferred roots (`DESIGN.md` §6.13)
against the same binary with `--no-defer`, share mode with templates and
data jets, user time best of 5, interleaved. Every answer, step,
instantiation, dispatch, fusion and join is the same in the two runs, and
so are the runs with templates alone and with `--fix`.

| program | no-defer, s | deferred, s | ratio | instructions | peak memory, MB |
|---|---:|---:|---:|---:|---:|
| OrdList | 2.32 | 2.10 | 1.104 | +10.6% | 213 → 252 |
| Queens2 | 1.99 | 1.86 | 1.069 | +10.0% | 4 → 4 |
| Taut | 1.63 | 1.54 | 1.058 | +6.0% | 67 → 59 |
| Clausify | 2.05 | 1.79 | 1.145 | +3.5% | 58 → 66 |
| PermSort | 4.03 | 3.53 | 1.141 | +7.8% | 225 → 256 |

- **Time falls where instructions rise.** Deferral retires 3.5 to 10.6%
  more instructions, for its bookkeeping, and writes fewer nodes, so
  fewer collections run: OrdList collects 168 times against 197, PermSort
  253 against 308, Clausify 454 against 570. The likely cause of the time
  saved is the cache traffic of the nodes not written, not measured here.
- **A deferred node first kept its old redex, and so kept alive what the
  undeferred reducer lets go.** An adversarial review found the live set
  up to 2.3 times the undeferred one on a lazy list consumed in a loop,
  and 15% larger on Clausify. A deferred node is now overwritten with
  `I I` when it is deferred. The smallest node cap a run fits within is
  then the same within 1.3%: `tests/data/nats` 1,241 nodes against 1,225,
  where the version that kept the redex needed 1,470. On the lazy list the
  deferred run fits in 2,337 against 2,590. `tests/test_data.c` checks
  that a cap the undeferred run fits within by 10% fits both.
- **Peak memory still rises on three programs, by 8 to 39 MB.** The
  largest live set after a collection is the same within 0.1% on OrdList,
  PermSort and Clausify, the arena reaches the same size, and on OrdList
  malloc's heap in use peaks at 160 MB in both runs; the extra is memory
  the allocator keeps. At OrdList's peak, freed large blocks that malloc
  keeps resident total 180 MB in 14 regions deferred, against 140 MB in 7
  undeferred, which accounts for the footprints' 252.3 MB against 212.8.
  The reducer's stacks peak at 1,024 and 64 entries. On Taut the peak
  falls by 8 MB instead (`AUDIT.md` item 26).
- **Near a node cap the outcome can differ.** A run that stops writes its
  deferred roots, and the arena keeps a node free for every virtual entry
  so that this cannot fail, so when `--max-nodes` binds the deferred run
  may stop at SIZE a few steps sooner or later than the undeferred one.
  Away from a binding cap every state is the same.
- **The first version gained 0.5 to 11%.** It kept two arrays beside the
  stack, an entry's kind and argument, and called `free` on every
  deferred instance. Keeping the kind in a node index's two spare bits,
  and the argument in the entry or beside the deferred entry's index, cut
  the deferred runs' instructions by 9 to 13%.
- **Joins no longer depend on the arena.** A join now reserves its nodes
  before it asks (`DESIGN.md` §6.13), so cases join slightly more often
  than in "A case joined to its instance": OrdList 6,222,685 against
  6,222,282, PermSort 10,682,340 against 10,681,769.

**Reproduce.** `run.py` has no `--no-defer` mode. Build the ports'
directories as `run.py` does:

```sh
python3 -c "import sys, pathlib; sys.path.insert(0, 'tests/workloads/reduceron'); import run
for p in run.PROGS: run.build(pathlib.Path.home() / 'skijack', p, pathlib.Path('/tmp/ports') / p)"
```

then time each port both ways at `2851dff`, interleaved, best of five:

```sh
build/avon reduce --whnf --templates=/tmp/ports/queens2 --data /tmp/ports/queens2/main.ski
build/avon reduce --whnf --templates=/tmp/ports/queens2 --data --no-defer /tmp/ports/queens2/main.ski
```

## The hider census through frame traces

The pure-S paper's passenger census (`fixed_points_hider.py census 12`)
against the same census with each head run done by `avon --trace-frame`
and the census's own verdict code and fold certificate called unchanged
(`tests/hider/client.py`, DESIGN §22). Avon `frame-trace`; the census at
horizon 600, confirmation 150, depth 4; user time, one run each.

| sizes | the census in Python | through Avon | verdicts |
|---|---:|---:|---|
| 1..12 (82,500 terms) | 164 s, 213 MB | 42 s, 195 MB | the same: FROZEN-c 21,258, HALT-X 38,307, OPEN 22,930, RIDE>FROZEN-c 3, RIDE>HALT-X 2 |
| 1..13 (290,512 terms) | -- | 173 s | FROZEN-c 86,426, HALT-X 131,335, OPEN 72,741, RIDE>FROZEN-c 4, RIDE>HALT-X 6 |

- The verdicts are not only the same in total: `make hider-check` checks
  every term's verdict, exit and trail against the census's, and every
  trace line against its run.
- **Where the time goes.** Avon alone traces all 208,012 terms of size 13,
  with every frame the census could ask for, in 16.6 s; the client's 131 s
  for that size is mostly Python reading those frames -- 6.1 GB of output,
  since every confirmed record's frames are dumped and the census decides
  at the first, nearly always. Dumping only the first record's frames, and
  asking for more when the census goes on, is the next lever.
- **Stage 1: dump only what the census reads** (`--frame-dump=census`).
  The census reads one frame at the first confirmed record that decides
  (a deep item, or one at L-1), and frame n+1 of every confirmed record
  only when it rides on. Avon now dumps those, with each confirmed
  record's L, lowest X-headed position and L-1 flag (`K` lines). Size 13
  through Avon alone: 6.1 GB of output to 222 MB, 16.6 s to 4.0 s. The
  census through Avon, sizes 1..13: 173 s to 15 s, the same verdicts;
  `make hider-check`'s verdict parity on 1..12 unchanged.
- **Stage 2: stream the level-0 runs.** A profile of the client after
  stage 1 put its time in waiting on one avon run at a time and in
  building each level-0 term's DAG line, and 1.7 s in materializing the
  census's term lists. The level-0 runs depend on nothing, so
  `client.py census` now pipes `avon enum` into one avon from a thread and
  reads the blocks in order while that avon runs; only the descents, each
  depending on a verdict, go one at a time through a second avon. The
  census through Avon, sizes 1..12: 42 s at first, 1.8 s now; sizes
  1..13: 173 s, then 15 s, now 7.9 s. `make hider-check` checks this
  path term by term against the census's classify, as it does the
  one-at-a-time path.

  With it, the sizes the census could not reach, run (user time and wall
  time differ by the two avon processes and the client running at once):

  | size | terms | wall time | peak memory | verdicts |
  |---|---:|---:|---:|---|
  | 14 | 742,900 | 23 s | 836 MB | FROZEN-c 255,253; HALT-X 326,184; OPEN 161,449; RIDE>FROZEN-c 1; RIDE>HALT-X 13 |
  | 15 | 2,674,440 | 92 s | 863 MB | FROZEN-c 986,662; HALT-X 1,156,446; OPEN 531,296; RIDE>FROZEN-c 4; RIDE>HALT-X 32 |
  | 16 | 9,694,845 | 357 s | 925 MB | FROZEN-c 3,783,230; HALT-X 4,138,194; OPEN 1,773,321; RIDE>FROZEN-c 13; RIDE>HALT-X 81; RIDE>OPEN 6 |

  At every size through 16, every term has a certified exit: no
  `>NONE`, no FROZEN-u. That is the census's verdict through Avon, its
  certificate unchanged; parity with the census itself is checked to
  size 12, where the census can run.
- **Sizes 15 and 16, before stage 1.** At size 13's rate, 0.63 ms a term, size 15's
  2,674,440 terms would take about 28 minutes and size 16's 9,694,845 about
  1.7 hours through the client as it is; Avon's own share, about 0.08 ms a
  term, would be 3.5 and 13 minutes. `avon enum` produces size 15 in
  0.6 s, never holding size 15 itself. These are estimates, not runs.

## The defect lemma's check through frame traces

The pure-S paper checks its defect lemma on every closed term of size
<= 11 (`fixed_points_fold.py defect 11`): along each level-0 run, followed
while one X-headed item persists and is not at the x-seat, D never falls,
and after a y-step it is at least 1 at every step and every confirmed
record. `python3 tests/hider/client.py defect N build/avon N` makes the
same count with Avon's `--defect`, horizon 600, confirmation 150. Avon
`75f352c` and `hider-defect`, an Apple M4 Max, one run each.

| sizes | terms | steps followed | y-steps | confirmed records after one, all with D >= 1 | the check in Python | through Avon |
|---|---:|---:|---:|---:|---:|---:|
| 1..11 | 23,714 | 2,955,501 | 8,914 | 6,029 | about 8 min, with the term-by-term parity | -- |
| 12 | 58,786 | 9,596,434 | 19,587 | 46,327 | -- | 0.6 s |
| 13 | 208,012 | 38,249,362 | 63,668 | 291,041 | -- | 2.3 s |
| 14 | 742,900 | 149,242,080 | 213,871 | 1,516,525 | -- | 8.7 s |
| 15 | 2,674,440 | 574,727,068 | 726,514 | 7,141,048 | -- | 34 s |
| 16 | 9,694,845 | 2,196,224,781 | 2,515,694 | 31,451,163 | -- | 126 s, 55 MB |

- At every size, no fall of D and no step after a y-step with D = 0; the
  totals for 1..11 are the paper's, and `make hider-check` checks them
  against its mode `defect`, run unchanged, and every term's count
  against the definitions.
- The Python time for 1..11 is `parity.py defect 11`, which runs mode
  `defect` and recounts every term from the definitions; mode `defect`
  is part of it, not timed alone.

## Data jets on the corpus

Avon `f414272`, the corpus export used for "Templates on
the corpus": the 43 halting conformance runs, `share` mode, to weak head
normal form, fuel ten times the manifest's. With templates they take
43,348 steps; with data jets 33,244, of them 13,627 dispatches, 10,104
fused. Every weak head normal form is templates', and every normal form
is SKI's.

## Bit-string operations on front1

2026-10-28, avon `stageb-jets` against master (`f95bc72`), skijack front1 with
the prelude's later operations (skijack #39): `avon front0 --templates --data`,
wall clock of one run each, the template load included (DESIGN §6.10, "Bit
strings"). Every name's hash is the same both ways.

| run | master | bit-string operations | of them native |
|---|---:|---:|---:|
| front0's source: contractions | 50,728,634 | 33,814,092 | 1,213,753 |
| front0's source: dispatches | 25,593,119 | 15,288,253 | |
| front0's source: wall clock | 5.5 s | 5.1 s | |
| front1's fixed point, 1,529 names: contractions | 633,573,940 | 411,048,920 | |
| front1's fixed point: wall clock | 53 s | 47 s | |
| front1's fixed point: peak | 2.24 GB | 2.12 GB | |

Loading front1's templates alone, on a one-line source, took 4.3 s; the
sampled profile of front0's source was mostly that load, SHA-256 and
hash-consing. The SHA-256 was the matcher's, and is gone: see the next
section.

## The matcher by trees

2026-10-28, avon `d8baad7` against master `298c252`, skijack front1 at `b0b980a`:
`avon front0 --templates --data`, wall clock with `/usr/bin/time`, the best of three
runs for the two sources and one run for the fixed point (`SKA.md` §3). Every output
and every count is the same both ways.

| run | master | by trees | peak, master | peak |
|---|---:|---:|---:|---:|
| a one-line source | 4.0 s | 1.4 s | | |
| front0's source, 33,814,092 contractions | 5.1 s | 2.4 s | 1.66 GB | 1.43 GB |
| front1's fixed point, 411,048,920 contractions | 14.4 s | 11.3 s | 1.74 GB | 1.43 GB |

The sampled profile of master on the one-line source: 3,432 ms in all, 2,012 in
`av_jets_match` (1,918 of them SHA-256 over the program's nodes), 639 loading the
template files and 288 binding them. Under ASan, `tests/test_jets.c` takes 14.5 s
against 23.6 and `tests/test_interp.c` 2:12 against 3:46.

## Template instances by their head

The same sources with that branch's `--jet-stats`, which also reports whether the head
completes a known function's call (`SKA.md` §4): of 12,118,784 template
instances on front0's source, 95.0% have a formal at the body's head, and of those 51.3%
hold a constructor, 31.6% an unevaluated application and 7.8% a known function; the
head completes 56,940 of the known functions' calls. On the fixed point: 149,696,475
instances, 97.1%, 57.8%, 33.2%, 2.9%, and 266,162.

## front1's tokens at the cap of 64

2026-10-28, avon `wide-ctors` against master `95b260c`, the same runs as "The matcher
by trees": wall clock the best of three on front0's source, one run on the fixed point.
front1's `tok` is a 34-way sum whose constructors take 34 and 35 arguments; at the cap
of 64 they are templates and dispatch (`SKA.md` §4). Every output is the same.

| run | master | the cap of 64 |
|---|---:|---:|
| templates accepted | 2,262 | 2,296 |
| front0's source: contractions | 33,814,092 | 32,817,600 |
| front0's source: wall clock | 2.35 s | 2.32 s |
| the fixed point: contractions | 411,048,920 | 406,467,740 |
| the fixed point: wall clock | 11.9 s | 11.8 s |

## Templates discovered

2026-10-28, avon `discover` (on master `ac3f654`): `avon reduce --strategy=share` to
normal form, and `front0 --data`, with no templates, with `--discover`, and with the
compiler's templates (`SKA.md` §6). Every normal form is SKI's, and front1's output
the same.

| program | SKI | `--discover` | compiler's templates |
|---|---:|---:|---:|
| the corpus, the 43 halting runs, fuel ten times the manifest's | 640,853 | 145,620 | 63,774 (`a0fba14`, above) |
| `tests/data/nats` | 58,140 | 8,170 | 7,789 |
| `tests/data/lists` | 5,380 | 1,010 | 787 |
| `tests/data/listops` | 5,523 | 907 | 723 |
| `tests/data/bits` | 9,090 | 1,461 | 726 |
| `tests/data/quot` | 84,808 | 11,859 | 10,194 |
| front1 on a one-line source: contractions | 1,693,922 | 176,951 | 69,410 |
| front1 on a one-line source: wall clock | 0.07 s | 2.3 s | 1.2 s |

On front1, discovery keeps 25,695 templates, none refused. front1 on front0's source
passes 3.5 GB between 40 and 100 million contractions with them, and is not measured
further; with the compiler's templates it takes 32,817,600 in 1.43 GB.

## front1's own templates

2026-10-28, avon `front1-own` (master `ef4721a`, `front0 --emit`), SKIjack #40 (front1's
`ROk outs tpls`): `avon front0 --data`, front1's terms from Python either way, with no
templates, discovered, Python's `templates.tsv`, or those front1 emitted compiling its own
source (`SKA.md` §7). Wall clock the best of three, one run for the fixed point; every
output the same.

| run | SKI | `--discover` | Python's | front1's own |
|---|---:|---:|---:|---:|
| a one-line source: contractions | 1,693,941 | 176,960 | 69,410 | 74,411 |
| a one-line source: wall clock | 0.04 s | 1.93 s | 1.26 s | 0.81 s |
| front0's source: contractions | | | 32,817,600 | 32,946,393 |
| front0's source: wall clock | | | 2.23 s | 1.77 s |
| front1's fixed point: contractions | | | 410,925,316 | 412,552,742 |
| front1's fixed point: wall clock | | | 11.5 s | 11.3 s |

front1 emits 2,326 templates for its own source, all of Python's; compiling it with
`--emit` takes 566,401,252 contractions, 14.7 s and 1.44 GB. Its `template_terms.tsv`
is 21 MB, Python's 123 MB.

## Discovery told references by running

2026-10-29, an experiment on master `ed2b360`, not kept (`SKA.md` §8): discovered
templates run once recording the keys that fired, then discovery again keeping each
fired key whole inside other keys. Share mode to normal form, every normal form SKI's.

| program | `--discover` | with the fired keys kept whole |
|---|---:|---:|
| the corpus, the 43 halting runs | 145,620 | 286,662 |
| `tests/data`: nats, lists, listops, bits, quot | 8,170 / 1,010 / 907 / 1,461 / 11,859 | 18,790 / 1,954 / 2,302 / 3,652 / 29,580 |

## The interpreter jet's wall clock

**The tower collapses in time as well as in steps, by 4.8 times on T2.**
Avon `2851dff`, on master, in process: the arena loaded with the
conformance dictionary and interpreter specs, then `av_reduce` alone timed,
the best of 21 runs, to weak head normal form. The timing harness was never
committed, so these times cannot be reproduced from the repository; the
step counts can, with `reduce` and `--interp`.

| target | strategy | plain | residual jets | interpreter jet |
|---|---|---:|---:|---:|
| T1 | copy | 91,556 steps, 0.291 ms | 91,556, 0.284 ms | 109, 0.051 ms |
| T2 | copy | 504,930 steps, 1.977 ms | 504,930, 1.583 ms | 342, 0.410 ms |
| T1 | share | 63,520 steps, 0.592 ms | 81,825, 0.451 ms | 109, 0.051 ms |
| T2 | share | 314,309 steps, 3.764 ms | 412,300, 2.282 ms | 342, 0.413 ms |

- **Steps fall 1,476 times on T2, time 4.8 times.** A fire decodes the
  quoted interpreter and its object term by probing, matches jets in the
  live term, runs it and re-encodes the value. Those costs are not
  contractions, so the step count overstates the saving; the time is the
  honest figure.
- **Half of a fire was allocation, now removed.** The decoder compares
  each node with each constructor (`av_equal`), and each comparison used
  to `calloc` an 8 KB set and a 2 KB stack. Keeping the first 64 set slots
  and 32 stack entries on the C stack, and moving to the heap only when
  they grow, took T2 from 0.95 ms to 0.41 ms and T1 from 0.123 ms to
  0.051 ms. Results and the budget's count are unchanged. Of what remains
  inside a fire, about half is matching jets in the decoded term (SHA-256
  hashing), which the design needs.
- T0 costs microseconds in every mode.

## Church and Scott

**The same eight algorithms, Church-encoded and Scott-encoded, on Avon
(2026-12-01, `bench/encodings/`).**
- *Programs.* Church programs are aviary rules compiled by aviary's
  bracket abstraction, the spelling `--church` matches (`DESIGN.md`
  §6.16). Scott programs are SKIjack, compiled by skijack. Both are built
  at Avon's pins.
- *Destructuring.* Each side takes values apart in its own encoding's
  way: a Church predecessor or tail goes through pairs, a Scott one is a
  case. Each binds a predecessor once and shares it.
- *Operations.* Each uses its operations in their cheap order. skijack's
  `natAdd` and `natMul` recurse on their second argument, so the small
  operand goes there. Church ADD iterates its first, and MUL composes.
- *Runs.* Every run is share mode, read back as `f` applied to `x`, and
  capped at `--max-nodes=200000000`, with a kill above 3.5 GB. Time is
  user CPU, best of three.
- *Two ways of writing a loop.* FACT and the lists come twice. The
  recursive pairs count down with a predecessor at every step, which costs
  Church a pass through pairs each time. The iter pairs iterate a numeral,
  stepping a pair `(k, acc)` n times and counting up, as Church programs
  are usually written. The Scott side runs the same iteration.
- *Files.* `programs.py` writes the terms, `run.py` runs them, and
  `results.tsv` holds all 99 runs. All read back the expected answer, and
  none was killed. The 27 iter runs were checked against the exact printed
  numeral; the first 72 were checked with the earlier, token-only check.

| program | answer | Church, best | Scott, best | faster |
|---|---:|---:|---:|---|
| ADD 5000 5000 | 10,000 | <0.01 s | 0.01 s (templates) | tie |
| MUL 300 300 | 90,000 | <0.01 s | 0.01 s (templates, `--data`) | tie |
| SUB 3000 1000 | 2,000 | <0.01 s (`--church`) | <0.01 s | tie |
| FACT 8, recursive | 40,320 | 0.11 s (`--discover`) | 0.01 s (templates, `--data`) | Scott, about 11× |
| FIB 22 | 17,711 | 1.51 s (`--discover`) | 0.01 s (templates) | Scott, about 150× |
| ACK 3 5 | 253 | 10.06 s (`--discover`)¹ | <0.01 s | Scott, at least 250×¹ |
| sum of 1..1000, recursive | 500,500 | 11.26 s (`--discover`) | 0.11 s (templates, `--data`) | Scott, about 100× |
| item 300 of 1..600, recursive | 301 | 0.82 s (`--discover`) | <0.01 s | Scott, at least 80× |
| FACT 8, iter | 40,320 | <0.01 s, 178,985 steps (`--discover`) | 0.01 s, 775,670 steps (templates, `--data`) | tie |
| sum of 1..1000, iter | 500,500 | 0.05 s (plain) | 0.12 s (templates, `--data`) | Church, about 2.4× |
| item 300 of 600..1, iter | 300 | 0.02 s (`--discover`) | <0.01 s | Scott, at least 2× |

¹ ACK binds its predecessor once (`ACK1`). The version that took it twice
ran in 2.51 s under `--discover` (commit `ccff1ac`'s results), so the bound
is at least 250×, not the 1,000× the shared version alone gives.

Scott's best times are at or below the timer's 10 ms resolution, so every
ratio is a lower bound or near one.

- **Literal arithmetic is a tie** once each side's data jets run:
  `--church` for Church, templates with `--data` for Scott. Without them,
  Scott's unary MUL took 4.43 s and Church's SUB, which takes a
  predecessor through pairs per unit, 0.33 s.
- **Scott wins where the algorithm takes a predecessor or a tail at every
  step.** For Scott that is a case; for Church it is a pass over the value
  through pairs. FIB and ACK need a predecessor per call, and indexing a
  tail per element: Scott leads by two orders of magnitude or more.
- **Written as numeral iteration, Church ties or wins.** Iterating FACT's
  loop, Church takes 179,000 steps to Scott's 776,000, both under 10 ms.
  Building the list by iteration and folding it, Church is about 2.4×
  faster. Indexing still takes a Church tail per element, so Scott still
  leads there, but by 2× or more rather than 80×.
- **So the recursive rows say more about the programs than the encodings.**
  The recursive FACT and the recursive list builder count down with a
  Church predecessor at every step, which is how they lose by 11× and
  100×. The Witchhunter's review caught this; the iter pairs answer it.
- **An earlier version of this table was wrong.** It wrote the Scott side
  with `natAdd h (suml t)` and `natMul n (fact m)`, which put the large
  value where skijack's operations recurse. That made Church look 46×
  faster at FACT and 1.6× faster at the sum. Angel's review caught it;
  swapped, plain Scott FACT fell from 2.38 billion steps to 6.7 million.
- **`--church` adds little to computed programs.** Its operations fire on
  numerals held, and a computed program's operands are calls. On literals,
  `--church` alone does the work: SUB in 2,001 steps, against 25 million
  plain. `--discover --church` reaches the same count but pays for
  discovery, 0.37 s against under 0.01 s.
- **Steps do not compare across tiers.** Under `--discover`, a literal
  numeral is a template of its own that builds its answer in one step:
  ADD takes 3 steps, after 1.0 s of discovery.
- **Sharing ACK's predecessor slowed its Church run under `--discover`.**
  Binding `PRED m` once (`ACK1`) changed the templates discovery finds.
  The run took 10.06 s, where the version that took the predecessor twice
  took 2.51 s. Plain share mode is unchanged at 12.8 s. Scott is three
  orders of magnitude ahead either way.
- **What still differs by encoding.**
  - Church recursion is aviary's Y; Scott's is skijack's own.
  - The read-back costs about one step a unit for a Church numeral
    applied to f and x, against about eight for Scott's `toF`: 90,001 and
    720,013 steps for MUL's answer.
  - Both are under the timer's resolution here.
- **Memory.** Every run stayed under the guard in this run. With the
  biased Scott programs, `--discover` on FACT and the sum passed 3.5 GB
  and was killed. Since `--max-nodes` was set, `--discover`'s own tables
  are the likely cause; that is inferred, not measured.

## Earlier measurements

Recorded in `docs/DESIGN.md` with their dates:

- residual jets on T2 in `copy` mode: 2.03 ms without, 1.41 ms with, the
  same 504,930 contractions (§6.5);
- the interpreter jet on T2: 504,930 contractions to 342 (§7);
- the census of both corpora: 1,730,432 and 928,398 contractions (§6.7),
  SKIlark's 333,013 on Church fuel, 558,847 with Joy's integers and
  truth values, 564,740 with its lists (2026-10-23), 742,609 with its
  combinators, characters and strings, 882,928 with its type tests
  and sets (2026-10-24), and 941,408 with its library words and its
  naturals on skijack's operations (2026-10-25);
- the compiler core: 81 abstractions of its own compilation in 687,177
  contractions, the corpus's 8,554 in 476,833,099, over bodies whose
  references are atoms since skijack #36 (§20.3);
- the persistent arena: a 32 MB kernel reopens in 0.3 ms, against 160 ms
  from a snapshot (§19.1).
