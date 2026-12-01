import Ski.BitArith

/-!
# Avon's Church numeral operations, proved, and their pins printed

With `--church`, share mode holds Church numerals as Church words and runs
five operations on them natively (`docs/DESIGN.md` §6.16): aviary's terms
for ADD, MUL, EXP, PRED and SUB.  This file proves what the C relies on
and prints the pins (`src/church_pins.h`), so the terms proved are the
terms matched.

* **A numeral held is a numeral.**  `Held t n` is what `av_church` reads as
  the numeral n: `K I` (0), `I` (1), or `CSUC p` with p held (`church.c`'s
  scan and `church_succ` make no other).  Every held term is a Church
  numeral by behaviour: `t ⬝ f ⬝ x ↠ f^n x` (`held_rep`).
* **The unfold is the term's own reduct.**  `CSUC ⬝ p ⬝ f ⬝ x` reaches
  `f ⬝ (p ⬝ f ⬝ x)` in exactly five head contractions (`unfold_steps`), so
  the C's one-step unfold writes a reduct.
* **The terms compute the operations**, for every input, by weak
  reduction, over any numerals by behaviour (`Rep`), held or not:
  `add_spec`, `mul_spec`, `exp_spec`, `pred_spec` (truncating at 0) and
  `sub_spec` (truncating).
* **The C computes them.**  `fireC` is `church_fire`'s arithmetic, line
  for line: the answer, EXP's loop and its early stop, and the declines.
  Whenever it fires with v, the answer it builds and the redex both reduce
  to `f^v x` (`fire_sound`): the fire is convertible with the redex.

**What stays trusted:** that `fireC` reads as the C does (read it beside
`church_fire` in `src/reduce.c`); that `church_build` builds `enc v`; the
printer `pr`; and the reducer's glue: the match, the reading of Church
words, the cells it writes.  The theorems are about values; a fire's
count is not the term's (`docs/DESIGN.md` §6.5).

Run from lean-ski at Avon's pin (`tests/pins.sh`), which supplies
`Ski.BitArith`:

    cd LEAN_SKI && lake env lean --run ~/avon/lean/Church.lean OUT.h

`tests/church_lean_check.sh` compares `OUT.h` with `src/church_pins.h`,
byte for byte, and checks every theorem rests on Lean's axioms alone.
-/

set_option linter.unusedSectionVars false

open Term BitArith

namespace AvonChurch

/-- Closing substitution from a list: variable i is the i-th term. -/
def sig (ts : List Term) : Nat → Term := fun i => ts.getD i K

-- ---------------------------------------------------------------------------
-- The pins
-- ---------------------------------------------------------------------------

/-- `B = S (K S) K`; `CSUC = S B`, `\n f x. f (n f x)`. -/
def bT : Term := S ⬝ (K ⬝ S) ⬝ K
def csucT : Term := S ⬝ bT

/-- aviary's bracket abstractions (combinator-benchmarks family C,
    `bench/families/c_church.py`). -/
def addT : Term := S ⬝ (K ⬝ S) ⬝ (S ⬝ (K ⬝ (S ⬝ (K ⬝ S))) ⬝ (S ⬝ (K ⬝ K)))
def mulT : Term := bT
def expT : Term := S ⬝ (K ⬝ (S ⬝ I)) ⬝ K
/-- `PSTEP f g h -> h (g f)`, abstracted over f, g and h. -/
def pstepT : Term :=
  S ⬝ (K ⬝ (S ⬝ (K ⬝ (S ⬝ I)))) ⬝ (S ⬝ (K ⬝ (S ⬝ (K ⬝ K))) ⬝ (S ⬝ (K ⬝ (S ⬝ I)) ⬝ K))
def predT : Term :=
  S ⬝ (S ⬝ (K ⬝ S) ⬝ (S ⬝ (K ⬝ (S ⬝ (K ⬝ S))) ⬝ (S ⬝ (S ⬝ (K ⬝ S) ⬝ (S ⬝ (K ⬝ (S ⬝ (K ⬝ S))) ⬝
    (S ⬝ (K ⬝ (S ⬝ (K ⬝ K))) ⬝ (S ⬝ (S ⬝ (K ⬝ S) ⬝ K) ⬝ (K ⬝ pstepT))))) ⬝ (K ⬝ (K ⬝ K))))) ⬝
    (K ⬝ (K ⬝ (K ⬝ I)))
def subT : Term := S ⬝ (K ⬝ (S ⬝ (S ⬝ I ⬝ (K ⬝ predT)))) ⬝ K

-- ---------------------------------------------------------------------------
-- Numerals by behaviour
-- ---------------------------------------------------------------------------

/-- `f` applied `n` times to `x`. -/
def iter (f : Term) : Nat → Term → Term
  | 0, x => x
  | n + 1, x => f ⬝ iter f n x

theorem iter_add (f : Term) : ∀ a b x, iter f a (iter f b x) = iter f (a + b) x
  | 0, b, x => by simp [iter]
  | a + 1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [iter, iter_add f a b x]

theorem iter_congr (f : Term) {x x' : Term} (h : WSteps x x') :
    ∀ k, WSteps (iter f k x) (iter f k x')
  | 0 => h
  | k + 1 => WSteps.right f (iter_congr f h k)

/-- `t` is the Church numeral `n` by behaviour. -/
def Rep (t : Term) (n : Nat) : Prop := ∀ f x, WSteps (t ⬝ f ⬝ x) (iter f n x)

/-- Iterating a numeral `k`, `j` times, is `k * j`. -/
theorem iter_compose {g f : Term} {k : Nat} (hg : ∀ y, WSteps (g ⬝ y) (iter f k y)) :
    ∀ j x, WSteps (iter g j x) (iter f (k * j) x)
  | 0, x => by simpa [iter] using WSteps.refl x
  | j + 1, x => by
    have h1 : WSteps (iter g (j + 1) x) (g ⬝ iter f (k * j) x) :=
      WSteps.right g (iter_compose hg j x)
    have h2 := hg (iter f (k * j) x)
    rw [iter_add, show k + k * j = k * (j + 1) by rw [Nat.mul_succ, Nat.add_comm]] at h2
    exact h1.trans h2

-- ---------------------------------------------------------------------------
-- Numerals held
-- ---------------------------------------------------------------------------

/-- What the C reads as the numeral n: `K I`, `I`, or `CSUC` applied to one. -/
inductive Held : Term → Nat → Prop
  | zero : Held (K ⬝ I) 0
  | one : Held I 1
  | succ {p : Term} {n : Nat} : Held p n → Held (csucT ⬝ p) (n + 1)

/-- aviary's spelling of n, and what `church_build` builds. -/
def enc : Nat → Term
  | 0 => K ⬝ I
  | 1 => I
  | n + 2 => csucT ⬝ enc (n + 1)

theorem enc_held : ∀ n, Held (enc n) n
  | 0 => .zero
  | 1 => .one
  | n + 2 => .succ (enc_held (n + 1))

theorem csuc_run (p f x : Term) : WSteps (csucT ⬝ p ⬝ f ⬝ x) (f ⬝ (p ⬝ f ⬝ x)) := by
  have h := run (n := 10) (t := csucT.toO ⬝ₒ .var 0 ⬝ₒ .var 1 ⬝ₒ .var 2)
    (u := .var 1 ⬝ₒ (.var 0 ⬝ₒ .var 1 ⬝ₒ .var 2)) (by decide) (sig [p, f, x])
  simpa [OTerm.close, close_toO, sig] using h

theorem held_rep : ∀ {t n}, Held t n → Rep t n
  | _, _, .zero => fun f x => by
    have h := run (n := 10) (t := .K ⬝ₒ .I ⬝ₒ .var 0 ⬝ₒ .var 1) (u := .var 1) (by decide)
      (sig [f, x])
    simpa [OTerm.close, sig, iter] using h
  | _, _, .one => fun f x => by
    have h := run (n := 10) (t := .I ⬝ₒ .var 0 ⬝ₒ .var 1) (u := .var 0 ⬝ₒ .var 1) (by decide)
      (sig [f, x])
    simpa [OTerm.close, sig, iter] using h
  | _, _, .succ hp => fun f x =>
    (csuc_run _ f x).trans (WSteps.right f (held_rep hp f x))

/-- The unfold: five head contractions from `CSUC p f x` to `f (p f x)`. -/
theorem unfold_steps (p f x : Term) : Steps (csucT ⬝ p ⬝ f ⬝ x) (f ⬝ (p ⬝ f ⬝ x)) :=
  .step (.left x (.S bT p f)) <|
  .step (.left x (.left (p ⬝ f) (.S (K ⬝ S) K f))) <|
  .step (.left x (.left (p ⬝ f) (.left (K ⬝ f) (.K S f)))) <|
  .step (.S (K ⬝ f) (p ⬝ f) x) <|
  .step (.left (p ⬝ f ⬝ x) (.K f x)) <|
  .refl _

-- ---------------------------------------------------------------------------
-- The operations
-- ---------------------------------------------------------------------------

theorem add_spec {m n : Term} {a b : Nat} (hm : Rep m a) (hn : Rep n b) :
    Rep (addT ⬝ m ⬝ n) (a + b) := fun f x => by
  have h := run (n := 30) (t := addT.toO ⬝ₒ .var 0 ⬝ₒ .var 1 ⬝ₒ .var 2 ⬝ₒ .var 3)
    (u := .var 0 ⬝ₒ .var 2 ⬝ₒ (.var 1 ⬝ₒ .var 2 ⬝ₒ .var 3)) (by decide) (sig [m, n, f, x])
  simp only [OTerm.close, close_toO, sig, List.getD] at h
  have h2 := (hm f (n ⬝ f ⬝ x)).trans (iter_congr f (hn f x) a)
  rw [iter_add] at h2
  exact h.trans h2

theorem mul_spec {m n : Term} {a b : Nat} (hm : Rep m a) (hn : Rep n b) :
    Rep (mulT ⬝ m ⬝ n) (a * b) := fun f x => by
  have h := run (n := 30) (t := mulT.toO ⬝ₒ .var 0 ⬝ₒ .var 1 ⬝ₒ .var 2 ⬝ₒ .var 3)
    (u := .var 0 ⬝ₒ (.var 1 ⬝ₒ .var 2) ⬝ₒ .var 3) (by decide) (sig [m, n, f, x])
  simp only [OTerm.close, close_toO, sig, List.getD] at h
  have h2 := (hm (n ⬝ f) x).trans (iter_compose (g := n ⬝ f) (fun y => hn f y) a x)
  rw [Nat.mul_comm] at h2
  exact h.trans h2

/-- `n m`, applied: m iterated n times over f, as m^n. -/
theorem pow_iter {m : Term} {a : Nat} (hm : Rep m a) :
    ∀ b f x, WSteps (iter m b f ⬝ x) (iter f (a ^ b) x)
  | 0, f, x => by simpa [iter] using WSteps.refl (f ⬝ x)
  | b + 1, f, x => by
    have h1 := hm (iter m b f) x
    have h2 := iter_compose (g := iter m b f) (k := a ^ b) (fun y => pow_iter hm b f y) a x
    rw [← Nat.pow_succ] at h2
    exact h1.trans h2

theorem exp_spec {m n : Term} {a b : Nat} (hm : Rep m a) (hn : Rep n b) :
    Rep (expT ⬝ m ⬝ n) (a ^ b) := fun f x => by
  have h := run (n := 30) (t := expT.toO ⬝ₒ .var 0 ⬝ₒ .var 1 ⬝ₒ .var 2 ⬝ₒ .var 3)
    (u := .var 1 ⬝ₒ .var 0 ⬝ₒ .var 2 ⬝ₒ .var 3) (by decide) (sig [m, n, f, x])
  simp only [OTerm.close, close_toO, sig, List.getD] at h
  exact h.trans ((WSteps.left x (hn m f)).trans (pow_iter hm b f x))

/-- `PSTEP f`, as the run leaves it. -/
def gT (f : Term) : Term := S ⬝ (K ⬝ (S ⬝ I)) ⬝ (S ⬝ (K ⬝ K) ⬝ (S ⬝ I ⬝ (K ⬝ f)))

theorem g_run (f y h : Term) : WSteps (gT f ⬝ y ⬝ h) (h ⬝ (y ⬝ f)) := by
  have r := run (n := 20)
    (t := (.S ⬝ₒ (.K ⬝ₒ (.S ⬝ₒ .I)) ⬝ₒ (.S ⬝ₒ (.K ⬝ₒ .K) ⬝ₒ (.S ⬝ₒ .I ⬝ₒ (.K ⬝ₒ .var 0))))
      ⬝ₒ .var 1 ⬝ₒ .var 2)
    (u := .var 2 ⬝ₒ (.var 1 ⬝ₒ .var 0)) (by decide) (sig [f, y, h])
  simpa [OTerm.close, sig, gT] using r

/-- The pairs PRED builds: after a + 1 steps from `K x`, the pair holds
    f^a x. -/
theorem pred_pairs (f x : Term) : ∀ a h, WSteps (iter (gT f) (a + 1) (K ⬝ x) ⬝ h) (h ⬝ iter f a x)
  | 0, h => (g_run f (K ⬝ x) h).trans (WSteps.right h (.single (.K x f)))
  | a + 1, h => (g_run f _ h).trans (WSteps.right h (pred_pairs f x a f))

theorem pred_spec {n : Term} {b : Nat} (hn : Rep n b) : Rep (predT ⬝ n) (b - 1) := fun f x => by
  have h := run (n := 200) (t := predT.toO ⬝ₒ .var 0 ⬝ₒ .var 1 ⬝ₒ .var 2)
    (u := .var 0 ⬝ₒ (.S ⬝ₒ (.K ⬝ₒ (.S ⬝ₒ .I)) ⬝ₒ (.S ⬝ₒ (.K ⬝ₒ .K) ⬝ₒ (.S ⬝ₒ .I ⬝ₒ (.K ⬝ₒ .var 1))))
      ⬝ₒ (.K ⬝ₒ .var 2) ⬝ₒ .I) (by decide) (sig [n, f, x])
  simp only [OTerm.close, close_toO, sig, List.getD] at h
  have h1 : WSteps (n ⬝ gT f ⬝ (K ⬝ x) ⬝ I) (iter (gT f) b (K ⬝ x) ⬝ I) :=
    WSteps.left I (hn (gT f) (K ⬝ x))
  refine h.trans (h1.trans ?_)
  cases b with
  | zero => exact .single (.K x I)
  | succ a => exact (pred_pairs f x a I).trans (.single (.I _))

theorem sub_iter {m : Term} {a : Nat} (hm : Rep m a) : ∀ b, Rep (iter predT b m) (a - b)
  | 0 => by simpa [iter] using hm
  | b + 1 => by
    have h := pred_spec (sub_iter hm b)
    rw [show a - b - 1 = a - (b + 1) by omega] at h
    exact h

theorem sub_spec {m n : Term} {a b : Nat} (hm : Rep m a) (hn : Rep n b) :
    Rep (subT ⬝ m ⬝ n) (a - b) := fun f x => by
  have h := run (n := 30) (t := subT.toO ⬝ₒ .var 0 ⬝ₒ .var 1 ⬝ₒ .var 2 ⬝ₒ .var 3)
    (u := .var 1 ⬝ₒ predT.toO ⬝ₒ .var 0 ⬝ₒ .var 2 ⬝ₒ .var 3) (by decide) (sig [m, n, f, x])
  simp only [OTerm.close, close_toO, sig, List.getD] at h
  exact h.trans ((WSteps.left x (WSteps.left f (hn predT m))).trans (sub_iter hm b f x))

-- ---------------------------------------------------------------------------
-- The C's arithmetic
-- ---------------------------------------------------------------------------

/-- `AV_WORD_MAX`, `WORD_BUILD_MAX`. -/
def wordMax : Nat := 2 ^ 27 - 1
def buildMax : Nat := 2 ^ 20

/-- EXP's loop: `v = 1; for (i = 0; i < n && v <= AV_WORD_MAX; i++) v *= m;`
    with `v` from `k` steps left. -/
def expLoop (m : Nat) : Nat → Nat → Nat
  | v, 0 => v
  | v, k + 1 => if v ≤ wordMax then expLoop m (v * m) k else v

/-- `church_fire`'s answer, before its declines: op 1 ADD, 2 MUL, 3 EXP,
    4 PRED (n alone), 5 SUB, from the numerals m and n held. -/
def answer (op m n : Nat) : Option Nat :=
  match op with
  | 1 => some (m + n)
  | 2 => some (m * n)
  | 3 => some (expLoop m 1 n)
  | 4 => some (n - 1)
  | 5 => some (m - n)
  | _ => none

/-- `church_fire`: the answer, or a decline past `AV_WORD_MAX`, past
    `WORD_BUILD_MAX` nodes, or past a quarter of the node cap. -/
def fireC (op m n cap : Nat) : Option Nat :=
  match answer op m n with
  | none => none
  | some v => if v > wordMax ∨ 2 * v + 2 > buildMax ∨ 2 * v + 2 > cap / 4 then none else some v

theorem expLoop_eq (m : Nat) : ∀ k v, expLoop m v k ≤ wordMax → expLoop m v k = v * m ^ k
  | 0, v, _ => by simp [expLoop]
  | k + 1, v, h => by
    unfold expLoop at h ⊢
    split
    · rename_i hv
      rw [if_pos hv] at h
      rw [expLoop_eq m k (v * m) h, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm m (m ^ k)]
    · rename_i hv
      rw [if_neg hv] at h
      exact absurd h hv

/-- The loop's product stays in `uint64_t`: each factor is at most
    `AV_WORD_MAX` before it is multiplied. -/
theorem expLoop_no_overflow (m v : Nat) (hm : m ≤ wordMax) (hv : v ≤ wordMax) :
    v * m < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hv hm) (by decide)

/-- The redex the fire replaces: the operation's term applied to its
    operands (PRED's numeral is its only one). -/
def redex (op : Nat) (m n f x : Term) : Term :=
  match op with
  | 1 => addT ⬝ m ⬝ n ⬝ f ⬝ x
  | 2 => mulT ⬝ m ⬝ n ⬝ f ⬝ x
  | 3 => expT ⬝ m ⬝ n ⬝ f ⬝ x
  | 4 => predT ⬝ n ⬝ f ⬝ x
  | _ => subT ⬝ m ⬝ n ⬝ f ⬝ x

/-- A fire is convertible with its redex: whenever `church_fire` builds
    `C v f x`, the redex and that term both reduce to `f^v x`. -/
theorem fire_sound {op a b cap v : Nat} {m n : Term} (hm : Held m a) (hn : Held n b)
    (h : fireC op a b cap = some v) (f x : Term) :
    WSteps (redex op m n f x) (iter f v x) ∧ WSteps (enc v ⬝ f ⬝ x) (iter f v x) := by
  refine ⟨?_, held_rep (enc_held v) f x⟩
  have rm := held_rep hm
  have rn := held_rep hn
  unfold fireC at h
  cases hw : answer op a b with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    simp only at h
    split at h
    · cases h
    · rename_i hlim
      cases h
      have hv : v ≤ wordMax := by omega
      rcases op with _ | _ | _ | _ | _ | _ | op
      · simp [answer] at hw
      · simp [answer] at hw; subst hw; exact add_spec rm rn f x
      · simp [answer] at hw; subst hw; exact mul_spec rm rn f x
      · simp [answer] at hw; subst hw
        rw [expLoop_eq a b 1 hv, Nat.one_mul]
        exact exp_spec rm rn f x
      · simp [answer] at hw; subst hw; exact pred_spec rn f x
      · simp [answer] at hw; subst hw; exact sub_spec rm rn f x
      · simp [answer] at hw

-- ---------------------------------------------------------------------------
-- The pins, printed
-- ---------------------------------------------------------------------------

def pr : Term → String
  | .S => "S" | .K => "K" | .I => "I"
  | .app f x => pr f ++ " " ++ (match x with | .app _ _ => "(" ++ pr x ++ ")" | _ => pr x)

/-- A C string literal over lines of at most `w` characters. -/
def chunks (w : Nat) (cs : List Char) : List String :=
  match cs with
  | [] => []
  | c :: rest => String.ofList ((c :: rest).take w) :: chunks w (rest.drop (w - 1))
termination_by cs.length
decreasing_by simp; omega

def pin (name : String) (t : Term) : String :=
  s!"#define AV_PIN_{name} \\\n" ++
    String.intercalate " \\\n" ((chunks 72 (pr t).toList).map fun c => s!"    \"{c}\"") ++ "\n\n"

def header : String :=
  "/*  The Church numeral operations' pinned terms and CSUC, printed by\n" ++
  " *  lean/Church.lean, which proves each operation computes its function\n" ++
  " *  on every input (AvonChurch.add_spec .. sub_spec), a held numeral a\n" ++
  " *  numeral (held_rep), the unfold a reduct (unfold_steps) and its model\n" ++
  " *  of church_fire sound (fire_sound).  Generated; do not edit. */\n\n" ++
  pin "CSUC" csucT ++ pin "CADD" addT ++ pin "CMUL" mulT ++ pin "CEXP" expT ++
  pin "CPRED" predT ++ pin "CSUB" subT

end AvonChurch

#print axioms AvonChurch.held_rep
#print axioms AvonChurch.unfold_steps
#print axioms AvonChurch.add_spec
#print axioms AvonChurch.mul_spec
#print axioms AvonChurch.exp_spec
#print axioms AvonChurch.pred_spec
#print axioms AvonChurch.sub_spec
#print axioms AvonChurch.expLoop_eq
#print axioms AvonChurch.expLoop_no_overflow
#print axioms AvonChurch.fire_sound

def main (args : List String) : IO UInt32 := do
  match args with
  | [out] => IO.FS.writeFile out AvonChurch.header; return 0
  | _ => IO.eprintln "usage: lake env lean --run Church.lean OUT.h"; return 1
