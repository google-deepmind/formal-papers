module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Deterministic Read-Once Branching Programs

Foundational theory of deterministic read-once branching programs (ROBPs) of fixed length `n` over
an input alphabet `Alph` with outputs in `Z`.

An ROBP consists of finite vertex layers `V 0, ..., V n`, a unique start vertex `start : V 0`,
deterministic single-step transitions `step i : V i.castSucc → Alph → V i.succ` for `i : Fin n`,
terminal output labels `output : V (Fin.last n) → Z`, and layerwise reachability of every vertex
from some prefix input.

## Main definitions

- `PaperLib.Computability.robpEvalPrefixAux`: recursive prefix evaluation on layered transitions.
- `PaperLib.Computability.ROBP`: length-`n` deterministic read-once branching program over `Alph`
  with outputs in `Z`.
- `PaperLib.Computability.ROBP.evalPrefix`, `PaperLib.Computability.ROBP.evalPrefixOn`,
  `PaperLib.Computability.ROBP.eval`, `PaperLib.Computability.ROBP.run`,
  `PaperLib.Computability.ROBP.width`: prefix evaluation, full evaluation, output, and width.
- `PaperLib.Computability.ROBP.Computes`, `PaperLib.Computability.ROBP.ComputesRel`: functional
  and relational computation by an ROBP.
- `PaperLib.Computability.ROBP.ofLayeredSystem`, `PaperLib.Computability.ROBP.reindex`,
  `PaperLib.Computability.ROBP.mapOutput`, `PaperLib.Computability.ROBP.comap`: reachable pruning,
  universe-`0` state reindexing, output post-composition, and alphabet restriction.
- `PaperLib.Computability.StreamingAlgorithm`, `PaperLib.Computability.streamingToROBP`,
  `PaperLib.Computability.streamingToROBPOfSpaceLE`: deterministic single-pass streaming algorithms
  and width-preserving reductions to ROBPs (both finite-state and `SpaceLE`).
- `PaperLib.Computability.exactHammingROBP`, `PaperLib.Computability.parityROBP`: exact Hamming
  weight and Boolean parity ROBPs.

## Main results

- `PaperLib.Computability.ROBP.card_layer_le_width`, `PaperLib.Computability.ROBP.one_le_width`,
  `PaperLib.Computability.ROBP.card_image_run_le_width`,
  `PaperLib.Computability.ROBP.two_le_width_of_computes`,
  `PaperLib.Computability.not_exists_width_one_robp_computes`: layer, output-image, and width-`1`
  impossibility bounds.
- `PaperLib.Computability.streamingToROBP_run`,
  `PaperLib.Computability.streamingToROBP_width_le`,
  `PaperLib.Computability.streamingToROBPOfSpaceLE_run`,
  `PaperLib.Computability.streamingToROBPOfSpaceLE_width_le`: soundness and width bounds for
  single-pass streaming reductions.
- `PaperLib.Computability.ROBP.ofLayeredSystem_run`,
  `PaperLib.Computability.ROBP.ofLayeredSystem_width_le`,
  `PaperLib.Computability.ROBP.reindex_run`, `PaperLib.Computability.ROBP.reindex_width`,
  `PaperLib.Computability.ROBP.mapOutput_run`, `PaperLib.Computability.ROBP.mapOutput_width`,
  `PaperLib.Computability.ROBP.comap_run`, `PaperLib.Computability.ROBP.comap_width_le`:
  combinator soundness and width laws.
- `PaperLib.Computability.exactHammingROBP_width`,
  `PaperLib.Computability.computes_exactHammingROBP`,
  `PaperLib.Computability.parityROBP_width_le`, `PaperLib.Computability.computes_parityROBP`:
  concrete width-separation results.

## References

- N. Nisan, *Pseudorandom generators for space-bounded computation*, Combinatorica 12 (1992),
  449–461, doi:10.1007/BF01305237.
- S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7 (2012),
  Section 8.2.1, doi:10.1561/0400000010.
- Y. Wang, *Tight Streaming Lower Bounds for Deterministic Approximate Counting*,
  arXiv:2406.12149 (2024).
-/

public section

namespace PaperLib.Computability

universe u u' v v' w

section CoreDefs

/-- Auxiliary recursive prefix evaluation of a layered transition system with vertex layers
`V : Fin (n + 1) → Type w`, initial state `start : V 0`, and transitions `step`. -/
@[expose] def robpEvalPrefixAux {n : ℕ} {Alph : Type u} {V : Fin (n + 1) → Type w}
    (start : V 0) (step : ∀ i : Fin n, V i.castSucc → Alph → V i.succ) :
    (k : ℕ) → (hk : k ≤ n) → (Fin k → Alph) → V ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _, _ => start
  | k + 1, hk, x =>
    step ⟨k, hk⟩
      (robpEvalPrefixAux start step k (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc))
      (x (Fin.last k))

/-- Base equation for `robpEvalPrefixAux` at prefix length `0`. -/
@[simp]
lemma robpEvalPrefixAux_zero {n : ℕ} {Alph : Type u} {V : Fin (n + 1) → Type w}
    (start : V 0) (step : ∀ i : Fin n, V i.castSucc → Alph → V i.succ)
    (h0 : 0 ≤ n) (x : Fin 0 → Alph) :
    robpEvalPrefixAux start step 0 h0 x = start := rfl

/-- Step equation for `robpEvalPrefixAux` at prefix length `k + 1`. -/
@[simp]
lemma robpEvalPrefixAux_succ {n : ℕ} {Alph : Type u} {V : Fin (n + 1) → Type w}
    (start : V 0) (step : ∀ i : Fin n, V i.castSucc → Alph → V i.succ)
    (k : ℕ) (hk : k + 1 ≤ n) (x : Fin (k + 1) → Alph) :
    robpEvalPrefixAux start step (k + 1) hk x =
      step ⟨k, hk⟩
        (robpEvalPrefixAux start step k (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc))
        (x (Fin.last k)) := rfl

/-- A deterministic length-`n` read-once branching program (ROBP) over input alphabet `Alph` with
outputs in `Z`, consisting of finite vertex layers `V 0, ..., V n`, a unique start state
`start : V 0`, single-step transitions `step`, terminal outputs `output`, and reachability of every
vertex in every layer. -/
structure ROBP (n : ℕ) (Alph : Type u) (Z : Type v) where
  /-- Vertex sets `V t` for each layer `t : Fin (n + 1)`. -/
  V : Fin (n + 1) → Type w
  /-- Finiteness of each layer `V t`. -/
  instFintypeV : ∀ t : Fin (n + 1), Fintype (V t)
  /-- Unique start vertex in layer `V 0`. -/
  start : V 0
  /-- Every vertex in `V 0` equals `start`. -/
  eq_start : ∀ v : V 0, v = start
  /-- Deterministic edge transition from layer `i` to layer `i + 1` labeled by `Alph`. -/
  step : ∀ i : Fin n, V i.castSucc → Alph → V i.succ
  /-- Terminal output label on layer `V (Fin.last n)`. -/
  output : V (Fin.last n) → Z
  /-- Every vertex in every layer is reachable by some prefix input. -/
  reachable : ∀ (t : Fin (n + 1)) (v : V t),
    ∃ x : Fin t.val → Alph, robpEvalPrefixAux start step t.val (Nat.lt_succ_iff.mp t.isLt) x = v

instance ROBP.instFintypeLayer {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (t : Fin (n + 1)) : Fintype (P.V t) :=
  P.instFintypeV t

end CoreDefs

namespace ROBP

section Evaluation

variable {n : ℕ} {Alph : Type u} {Z : Type v} (P : ROBP.{u, v, w} n Alph Z)

/-- Vertex in layer `V t` reached by `P` on a prefix input `x : Fin t.1 → Alph`. -/
def evalPrefix (t : Fin (n + 1)) (x : Fin t.val → Alph) : P.V t :=
  robpEvalPrefixAux P.start P.step t.val (Nat.lt_succ_iff.mp t.isLt) x

/-- Every vertex in every layer `t` is reachable by `P.evalPrefix t`. -/
theorem evalPrefix_reachable (t : Fin (n + 1)) (v : P.V t) :
    ∃ x : Fin t.val → Alph, P.evalPrefix t x = v :=
  P.reachable t v

/-- Evaluating `P` on the empty prefix at layer `0` yields `P.start`. -/
@[simp, grind =]
lemma evalPrefix_zero (x : Fin (0 : Fin (n + 1)).val → Alph) :
    P.evalPrefix 0 x = P.start :=
  P.eq_start _

/-- Right-step recurrence for `ROBP.evalPrefix` at layer `k + 1`. -/
lemma evalPrefix_step_right {k : ℕ} (hk : k < n) (x : Fin (k + 1) → Alph) :
    P.evalPrefix ⟨k + 1, Nat.succ_lt_succ hk⟩ x =
      P.step ⟨k, hk⟩
        (P.evalPrefix ⟨k, Nat.lt_succ_of_lt hk⟩ (fun i ↦ x i.castSucc))
        (x (Fin.last k)) := by
  rfl

/-- Vertex in layer `m ≤ n` reached by `P` on the `m`-letter prefix of a full input
`x : Fin n → Alph`. -/
def evalPrefixOn {m : ℕ} (hm : m ≤ n) (x : Fin n → Alph) : P.V ⟨m, Nat.lt_succ_of_le hm⟩ :=
  P.evalPrefix ⟨m, Nat.lt_succ_of_le hm⟩ (fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)

/-- Evaluating `P.evalPrefixOn` at prefix length `0` yields `P.start`. -/
@[simp, grind =]
lemma evalPrefixOn_zero (h0 : 0 ≤ n) (x : Fin n → Alph) :
    P.evalPrefixOn h0 x = P.start := by
  rfl

/-- Step recurrence for `ROBP.evalPrefixOn` at prefix length `m + 1 ≤ n`. -/
@[simp, grind =]
lemma evalPrefixOn_succ {m : ℕ} (hm : m + 1 ≤ n) (x : Fin n → Alph) :
    P.evalPrefixOn hm x =
      P.step ⟨m, hm⟩ (P.evalPrefixOn (Nat.le_of_succ_le hm) x) (x ⟨m, hm⟩) := by
  rfl

/-- Congruence of `ROBP.evalPrefixOn`: inputs agreeing on the first `m` coordinates reach the same
vertex in layer `m`. -/
lemma evalPrefixOn_congr {m : ℕ} (hm : m ≤ n) {x y : Fin n → Alph}
    (hxy : ∀ i : Fin m, x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = y ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) :
    P.evalPrefixOn hm x = P.evalPrefixOn hm y := by
  unfold evalPrefixOn
  congr 1
  ext i
  exact hxy i

/-- Terminal vertex in `V (Fin.last n)` reached by `P` on full input `x : Fin n → Alph`. -/
def eval (x : Fin n → Alph) : P.V (Fin.last n) :=
  P.evalPrefix (Fin.last n) x

/-- Evaluating `P.evalPrefixOn` on all `n` coordinates agrees with `P.eval`. -/
@[simp, grind =]
lemma evalPrefixOn_last (x : Fin n → Alph) : P.evalPrefixOn le_rfl x = P.eval x := by
  rfl

/-- Evaluating `P.eval x` equals `P.evalPrefix (Fin.last n) x`. -/
lemma eval_eq_evalPrefix_last (x : Fin n → Alph) :
    P.eval x = P.evalPrefix (Fin.last n) x := by
  rfl

/-- Output in `Z` produced by `P` on full input `x : Fin n → Alph`. -/
def run (x : Fin n → Alph) : Z :=
  P.output (P.eval x)

/-- Evaluation formula for `ROBP.run` via `P.output` and `P.eval`. -/
@[grind =]
lemma run_eq (x : Fin n → Alph) : P.run x = P.output (P.eval x) := by
  rfl

/-- Width of `P`, defined as the maximum layer cardinality `max_{0 ≤ t ≤ n} |V t|`. -/
def width : ℕ :=
  Finset.univ.sup fun t : Fin (n + 1) ↦ Fintype.card (P.V t)

/-- Width characterization via the supremum over layers. -/
lemma width_eq_sup :
    P.width = Finset.univ.sup fun t : Fin (n + 1) ↦ Fintype.card (P.V t) := by
  rfl

/-- Upper-bound characterization of `P.width`. -/
lemma width_le_iff {m : ℕ} : P.width ≤ m ↔ ∀ t : Fin (n + 1), Fintype.card (P.V t) ≤ m := by
  simp [width]

/-- An ROBP `P` computes a function `f : (Fin n → Alph) → Z` if `P.run x = f x` for all `x`. -/
def Computes (f : (Fin n → Alph) → Z) : Prop :=
  ∀ x, P.run x = f x

/-- Pointwise characterization of `ROBP.Computes`. -/
@[grind =]
lemma computes_iff {f : (Fin n → Alph) → Z} : P.Computes f ↔ ∀ x, P.run x = f x := Iff.rfl

/-- An ROBP `P` computes an input-output relation `R : (Fin n → Alph) → Z → Prop` if
`R x (P.run x)` holds for every input `x`. -/
def ComputesRel (R : (Fin n → Alph) → Z → Prop) : Prop :=
  ∀ x, R x (P.run x)

/-- Pointwise characterization of `ROBP.ComputesRel`. -/
@[grind =]
lemma computesRel_iff {R : (Fin n → Alph) → Z → Prop} :
    P.ComputesRel R ↔ ∀ x, R x (P.run x) := Iff.rfl

/-- Every layer `P.V t` has cardinality at most `P.width`. -/
lemma card_layer_le_width (t : Fin (n + 1)) : Fintype.card (P.V t) ≤ P.width :=
  Finset.le_sup (f := fun s : Fin (n + 1) ↦ Fintype.card (P.V s)) (Finset.mem_univ t)

/-- The initial layer `P.V 0` has cardinality `1`. -/
@[simp]
lemma card_V_zero : Fintype.card (P.V 0) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨P.start, P.eq_start⟩

/-- Every ROBP has width at least `1`. -/
lemma one_le_width : 1 ≤ P.width :=
  P.card_V_zero ▸ P.card_layer_le_width 0

/-- The terminal layer `P.V (Fin.last n)` has cardinality at most `P.width`. -/
lemma card_last_le_width : Fintype.card (P.V (Fin.last n)) ≤ P.width :=
  P.card_layer_le_width (Fin.last n)

/-- Over a nonempty alphabet `Alph`, every layer `P.V t` of `P` is nonempty. -/
lemma layerNonempty [Nonempty Alph] (t : Fin (n + 1)) : Nonempty (P.V t) :=
  ⟨P.evalPrefix t (fun _ ↦ Classical.arbitrary Alph)⟩

/-- Over a finite alphabet `Alph` and decidable output type `Z`, the image of `P.run` has
cardinality at most `P.width`. -/
theorem card_image_run_le_width [Fintype Alph] [DecidableEq Z] :
    (Finset.univ.image P.run).card ≤ P.width := by
  have hsub :
      Finset.univ.image P.run ⊆ (Finset.univ : Finset (P.V (Fin.last n))).image P.output := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact Finset.mem_image.mpr ⟨P.eval x, Finset.mem_univ _, (P.run_eq x).symm⟩
  calc
    (Finset.univ.image P.run).card
      ≤ ((Finset.univ : Finset (P.V (Fin.last n))).image P.output).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (P.V (Fin.last n))).card := Finset.card_image_le
    _ = Fintype.card (P.V (Fin.last n)) := Finset.card_univ
    _ ≤ P.width := P.card_last_le_width

/-- Over a nonempty alphabet `Alph`, any prefix input `x : Fin m → Alph` with `m ≤ n` extends to a
full input `y : Fin n → Alph` agreeing with `x` on the first `m` coordinates and reaching the same
layer-`m` vertex. -/
lemma exists_input_extends_prefix [Nonempty Alph] {m : ℕ} (hm : m ≤ n) (x : Fin m → Alph) :
    ∃ y : Fin n → Alph,
      (∀ i : Fin m, y ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = x i) ∧
        P.evalPrefixOn hm y = P.evalPrefix ⟨m, Nat.lt_succ_of_le hm⟩ x := by
  classical
  let a : Alph := Classical.arbitrary Alph
  let y : Fin n → Alph := fun j ↦ if hj : j.val < m then x ⟨j.val, hj⟩ else a
  refine ⟨y, fun i ↦ by simp [y, i.isLt], ?_⟩
  unfold evalPrefixOn
  congr 1
  ext i
  simp [y, i.isLt]

/-- Over a nonempty alphabet `Alph`, any prefix input `x : Fin m → Alph` with `m ≤ n` extends to a
full input `y : Fin n → Alph` whose `evalPrefixOn hm y` equals
`P.evalPrefix ⟨m, Nat.lt_succ_of_le hm⟩ x`. -/
theorem exists_input_evalPrefixOn_eq [Nonempty Alph] {m : ℕ} (hm : m ≤ n) (x : Fin m → Alph) :
    ∃ y : Fin n → Alph, P.evalPrefixOn hm y = P.evalPrefix ⟨m, Nat.lt_succ_of_le hm⟩ x := by
  obtain ⟨y, _, hy⟩ := P.exists_input_extends_prefix hm x
  exact ⟨y, hy⟩

/-- Over a nonempty alphabet `Alph`, every vertex in layer `t` is reached by `evalPrefixOn` on some
full input `y : Fin n → Alph`. -/
lemma exists_input_evalPrefixOn_eq_vertex [Nonempty Alph] (t : Fin (n + 1)) (v : P.V t) :
    ∃ y : Fin n → Alph, P.evalPrefixOn (Nat.lt_succ_iff.mp t.isLt) y = v := by
  obtain ⟨x, hx⟩ := P.evalPrefix_reachable t v
  obtain ⟨y, hy⟩ := P.exists_input_evalPrefixOn_eq (Nat.lt_succ_iff.mp t.isLt) x
  exact ⟨y, hy.trans hx⟩

end Evaluation

end ROBP

section Combinators

private lemma robpEvalPrefixAux_val_eq {n : ℕ} {Alph : Type u}
    {U V : Fin (n + 1) → Type w} (val : ∀ t, V t → U t)
    (startU : U 0) (stepU : ∀ i : Fin n, U i.castSucc → Alph → U i.succ)
    (startV : V 0) (stepV : ∀ i : Fin n, V i.castSucc → Alph → V i.succ)
    (h0 : val 0 startV = startU)
    (hstep : ∀ i v a, val i.succ (stepV i v a) = stepU i (val i.castSucc v) a) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin k → Alph),
      val ⟨k, Nat.lt_succ_of_le hk⟩ (robpEvalPrefixAux startV stepV k hk x) =
        robpEvalPrefixAux startU stepU k hk x := by
  intro k
  induction k with
  | zero =>
    intro hk x
    rw [robpEvalPrefixAux_zero, robpEvalPrefixAux_zero]
    simpa using h0
  | succ k ih =>
    intro hk x
    rw [robpEvalPrefixAux_succ, robpEvalPrefixAux_succ]
    have hs := hstep ⟨k, hk⟩
      (robpEvalPrefixAux startV stepV k (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc))
      (x (Fin.last k))
    have ih' := ih (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)
    change val (⟨k, hk⟩ : Fin n).castSucc _ = _ at ih'
    change val (⟨k, hk⟩ : Fin n).succ _ = _
    rw [hs, ih']

private lemma robpEvalPrefixAux_step_reachable {n : ℕ} {Alph : Type u}
    {U : Fin (n + 1) → Type w}
    (start : U 0) (step : ∀ i : Fin n, U i.castSucc → Alph → U i.succ)
    (i : Fin n)
    (v : {u : U i.castSucc // ∃ x : Fin i.castSucc.val → Alph,
      robpEvalPrefixAux start step i.castSucc.val (Nat.lt_succ_iff.mp i.castSucc.isLt) x = u})
    (a : Alph) :
    ∃ y : Fin i.succ.val → Alph,
      robpEvalPrefixAux start step i.succ.val (Nat.lt_succ_iff.mp i.succ.isLt) y =
        step i v.val a := by
  rcases v with ⟨u, x, hx⟩
  have hcast : i.castSucc.val = i.val := Fin.val_castSucc i
  have hsucc : i.succ.val = i.val + 1 := Fin.val_succ i
  let x' : Fin i.val → Alph := fun j ↦ x (Fin.cast hcast.symm j)
  let y' : Fin (i.val + 1) → Alph := Fin.snoc (α := fun _ ↦ Alph) x' a
  refine ⟨fun j ↦ y' (Fin.cast hsucc j), ?_⟩
  have heq :
      robpEvalPrefixAux start step i.succ.val (Nat.lt_succ_iff.mp i.succ.isLt)
          (fun j ↦ y' (Fin.cast hsucc j)) =
        robpEvalPrefixAux start step (i.val + 1) (Nat.succ_le_of_lt i.isLt) y' := by
    cases hsucc
    rfl
  rw [heq, robpEvalPrefixAux_succ]
  have hpref : (fun j : Fin i.val ↦ y' j.castSucc) = x' := by
    ext j
    simp [y']
  have hlast : y' (Fin.last i.val) = a := by simp [y']
  rw [hpref, hlast]
  have hsub :
      robpEvalPrefixAux start step i.val (Nat.le_of_succ_le (Nat.succ_le_of_lt i.isLt)) x' = u := by
    have h1 :
        robpEvalPrefixAux start step i.val (Nat.le_of_succ_le (Nat.succ_le_of_lt i.isLt)) x' =
          robpEvalPrefixAux start step i.castSucc.val (Nat.lt_succ_iff.mp i.castSucc.isLt) x := by
      cases hcast
      rfl
    exact h1.trans hx
  rw [hsub]

private lemma robpEvalPrefixAux_zero_reachable {n : ℕ} {Alph : Type u}
    {U : Fin (n + 1) → Type w}
    (start : U 0) (step : ∀ i : Fin n, U i.castSucc → Alph → U i.succ) :
    ∃ x : Fin (0 : Fin (n + 1)).val → Alph,
      robpEvalPrefixAux start step (0 : Fin (n + 1)).val
        (Nat.lt_succ_iff.mp (0 : Fin (n + 1)).isLt) x = start := by
  have h0 : ∀ (k : ℕ) (hk : k ≤ n) (hk0 : k = 0) (x : Fin k → Alph),
      HEq (robpEvalPrefixAux start step k hk x) start := by
    rintro k hk rfl x
    rw [robpEvalPrefixAux_zero]
    rfl
  exact ⟨fun i ↦ Fin.elim0 (Fin.cast (Fin.val_zero _) i), eq_of_heq (h0 _ _ (Fin.val_zero _) _)⟩

/-- Construct an `ROBP` from any finite layered transition system `(U, start, step, output)` by
pruning each layer `t` to the subtype of vertices reachable from `start`. -/
@[expose] noncomputable def ROBP.ofLayeredSystem {n : ℕ} {Alph : Type u} {Z : Type v}
    (U : Fin (n + 1) → Type w) [∀ t, Fintype (U t)]
    (start : U 0) (step : ∀ i : Fin n, U i.castSucc → Alph → U i.succ)
    (output : U (Fin.last n) → Z) : ROBP.{u, v, w} n Alph Z where
  V t :=
    {u : U t //
      ∃ x : Fin t.val → Alph, robpEvalPrefixAux start step t.val (Nat.lt_succ_iff.mp t.isLt) x = u}
  instFintypeV _ := by
    classical
    exact inferInstance
  start := ⟨start, by exact robpEvalPrefixAux_zero_reachable start step⟩
  eq_start v := by
    rcases v with ⟨u, x, hx⟩
    have hx' : robpEvalPrefixAux start step 0 (Nat.zero_le n) x = start :=
      robpEvalPrefixAux_zero start step (Nat.zero_le n) x
    exact Subtype.ext (hx'.symm.trans hx).symm
  step i v a := ⟨step i v.val a, by exact robpEvalPrefixAux_step_reachable start step i v a⟩
  output v := output v.val
  reachable t v := by
    rcases v with ⟨u, x, hx⟩
    refine ⟨x, Subtype.ext ?_⟩
    have heval := robpEvalPrefixAux_val_eq (n := n)
      (fun (t : Fin (n + 1)) (v : {u : U t //
        ∃ x : Fin t.val →
          Alph, robpEvalPrefixAux start step t.val (Nat.lt_succ_iff.mp t.isLt) x = u}) ↦
          v.val)
      start step ⟨start, robpEvalPrefixAux_zero_reachable start step⟩
      (fun i v a ↦ ⟨step i v.val a, robpEvalPrefixAux_step_reachable start step i v a⟩)
      rfl (fun _ _ _ ↦ rfl) t.val (Nat.lt_succ_iff.mp t.isLt) x
    exact heval.trans hx

/-- Underlying state reached in `U t` by `ROBP.ofLayeredSystem`. -/
lemma ROBP.ofLayeredSystem_evalPrefix_val {n : ℕ} {Alph : Type u} {Z : Type v}
    (U : Fin (n + 1) → Type w) [∀ t, Fintype (U t)]
    (start : U 0) (step : ∀ i : Fin n, U i.castSucc → Alph → U i.succ)
    (output : U (Fin.last n) → Z) (t : Fin (n + 1)) (x : Fin t.val → Alph) :
    ((ROBP.ofLayeredSystem U start step output).evalPrefix t x).val =
      robpEvalPrefixAux start step t.val (Nat.lt_succ_iff.mp t.isLt) x :=
  robpEvalPrefixAux_val_eq (n := n)
    (fun (t : Fin (n + 1)) (v : (ROBP.ofLayeredSystem U start step output).V t) ↦ v.val)
    start step (ROBP.ofLayeredSystem U start step output).start
    (ROBP.ofLayeredSystem U start step output).step rfl (fun _ _ _ ↦ rfl)
    t.val (Nat.lt_succ_iff.mp t.isLt) x

/-- Output of `ROBP.ofLayeredSystem` on `x : Fin n → Alph` matches evaluating the underlying layered
system directly via `robpEvalPrefixAux`. -/
@[simp, grind =]
theorem ROBP.ofLayeredSystem_run {n : ℕ} {Alph : Type u} {Z : Type v}
    (U : Fin (n + 1) → Type w) [∀ t, Fintype (U t)]
    (start : U 0) (step : ∀ i : Fin n, U i.castSucc → Alph → U i.succ)
    (output : U (Fin.last n) → Z) (x : Fin n → Alph) :
    (ROBP.ofLayeredSystem U start step output).run x =
      output (robpEvalPrefixAux start step n le_rfl x) := by
  rw [ROBP.run_eq, ROBP.eval_eq_evalPrefix_last]
  change output ((ROBP.ofLayeredSystem U start step output).evalPrefix (Fin.last n) x).val = _
  rw [ROBP.ofLayeredSystem_evalPrefix_val]
  rfl

/-- Pruning to reachable vertices never increases the cardinality of any layer `t`. -/
lemma ROBP.ofLayeredSystem_layerCard_le {n : ℕ} {Alph : Type u} {Z : Type v}
    (U : Fin (n + 1) → Type w) [∀ t, Fintype (U t)]
    (start : U 0) (step : ∀ i : Fin n, U i.castSucc → Alph → U i.succ)
    (output : U (Fin.last n) → Z) (t : Fin (n + 1)) :
    Fintype.card ((ROBP.ofLayeredSystem U start step output).V t) ≤ Fintype.card (U t) :=
  Fintype.card_le_of_injective
    (fun v : (ROBP.ofLayeredSystem U start step output).V t ↦ v.val)
    Subtype.coe_injective

/-- The width of `ROBP.ofLayeredSystem` is bounded by the supremum of layer cardinalities of `U`. -/
theorem ROBP.ofLayeredSystem_width_le {n : ℕ} {Alph : Type u} {Z : Type v}
    (U : Fin (n + 1) → Type w) [∀ t, Fintype (U t)]
    (start : U 0) (step : ∀ i : Fin n, U i.castSucc → Alph → U i.succ)
    (output : U (Fin.last n) → Z) :
    (ROBP.ofLayeredSystem U start step output).width ≤
      Finset.univ.sup fun t ↦ Fintype.card (U t) := by
  rw [ROBP.width_le_iff]
  intro t
  exact (ROBP.ofLayeredSystem_layerCard_le U start step output t).trans
    (Finset.le_sup (f := fun s : Fin (n + 1) ↦ Fintype.card (U s)) (Finset.mem_univ t))

private lemma robpEvalPrefixAux_reindex {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin k → Alph),
      robpEvalPrefixAux (V := fun t ↦ Fin (Fintype.card (P.V t)))
          (Fintype.equivFin (P.V 0) P.start)
          (fun i v a ↦ Fintype.equivFin (P.V i.succ)
            (P.step i ((Fintype.equivFin (P.V i.castSucc)).symm v) a))
          k hk x =
        Fintype.equivFin (P.V ⟨k, Nat.lt_succ_of_le hk⟩)
          (robpEvalPrefixAux P.start P.step k hk x) := by
  intro k
  induction k with
  | zero =>
    intro hk x
    rw [robpEvalPrefixAux_zero, robpEvalPrefixAux_zero]
    rfl
  | succ k ih =>
    intro hk x
    rw [robpEvalPrefixAux_succ, robpEvalPrefixAux_succ]
    have ih' := ih (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)
    change robpEvalPrefixAux (V := fun t ↦ Fin (Fintype.card (P.V t)))
        (Fintype.equivFin (P.V 0) P.start)
        (fun i v a ↦ Fintype.equivFin (P.V i.succ)
          (P.step i ((Fintype.equivFin (P.V i.castSucc)).symm v) a))
        k (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc) =
      Fintype.equivFin (P.V (⟨k, hk⟩ : Fin n).castSucc)
        (robpEvalPrefixAux P.start P.step k (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)) at ih'
    rw [ih', Equiv.symm_apply_apply]
    rfl

/-- Canonical reindexing of an `ROBP` replacing each vertex layer `P.V t` by the universe-`0`
finite type `Fin (Fintype.card (P.V t))` via `Fintype.equivFin`. -/
noncomputable def ROBP.reindex {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) : ROBP.{u, v, 0} n Alph Z where
  V t := Fin (Fintype.card (P.V t))
  instFintypeV _ := inferInstance
  start := Fintype.equivFin (P.V 0) P.start
  eq_start v := by
    have hv : (Fintype.equivFin (P.V 0)).symm v = P.start := P.eq_start _
    simpa [hv] using ((Fintype.equivFin (P.V 0)).apply_symm_apply v).symm
  step i v a :=
    Fintype.equivFin (P.V i.succ) (P.step i ((Fintype.equivFin (P.V i.castSucc)).symm v) a)
  output v := P.output ((Fintype.equivFin (P.V (Fin.last n))).symm v)
  reachable t v := by
    obtain ⟨x, hx⟩ := P.reachable t ((Fintype.equivFin (P.V t)).symm v)
    refine ⟨x, ?_⟩
    rw [robpEvalPrefixAux_reindex P t.val (Nat.lt_succ_iff.mp t.isLt) x, hx]
    exact (Fintype.equivFin (P.V t)).apply_symm_apply v

/-- Reindexing an ROBP preserves its output on every input `x : Fin n → Alph`. -/
@[simp, grind =]
theorem ROBP.reindex_run {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (x : Fin n → Alph) :
    P.reindex.run x = P.run x := by
  rw [ROBP.run_eq, ROBP.run_eq, ROBP.eval_eq_evalPrefix_last, ROBP.eval_eq_evalPrefix_last]
  change P.output ((Fintype.equivFin (P.V (Fin.last n))).symm
    (robpEvalPrefixAux (V := fun t ↦ Fin (Fintype.card (P.V t)))
      (Fintype.equivFin (P.V 0) P.start)
      (fun i v a ↦ Fintype.equivFin (P.V i.succ)
        (P.step i ((Fintype.equivFin (P.V i.castSucc)).symm v) a))
      n le_rfl x)) = _
  rw [robpEvalPrefixAux_reindex P n le_rfl x]
  change P.output ((Fintype.equivFin (P.V (Fin.last n))).symm
    ((Fintype.equivFin (P.V (Fin.last n))) (robpEvalPrefixAux P.start P.step n le_rfl x))) = _
  simp [ROBP.evalPrefix]

/-- Reindexing an ROBP preserves its width. -/
@[simp, grind =]
theorem ROBP.reindex_width {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) :
    P.reindex.width = P.width := by
  rw [ROBP.width_eq_sup, ROBP.width_eq_sup]
  refine Finset.sup_congr rfl fun t _ ↦ ?_
  change Fintype.card (Fin (Fintype.card (P.V t))) = Fintype.card (P.V t)
  exact Fintype.card_fin _

/-- Reindexing an ROBP preserves function computation. -/
@[simp, grind =]
theorem ROBP.reindex_computes_iff {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) {f : (Fin n → Alph) → Z} :
    P.reindex.Computes f ↔ P.Computes f := by
  simp only [ROBP.computes_iff, ROBP.reindex_run]

/-- Reindexing an ROBP preserves relation computation. -/
@[simp, grind =]
theorem ROBP.reindex_computesRel_iff {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) {R : (Fin n → Alph) → Z → Prop} :
    P.reindex.ComputesRel R ↔ P.ComputesRel R := by
  simp only [ROBP.computesRel_iff, ROBP.reindex_run]

/-- Post-compose the terminal outputs of an ROBP `P` with a map `g : Z → Z'`. -/
@[expose] def ROBP.mapOutput {n : ℕ} {Alph : Type u} {Z : Type v} {Z' : Type v'}
    (P : ROBP.{u, v, w} n Alph Z) (g : Z → Z') : ROBP.{u, v', w} n Alph Z' where
  V := P.V
  instFintypeV := P.instFintypeV
  start := P.start
  eq_start := P.eq_start
  step := P.step
  output v := g (P.output v)
  reachable := P.reachable

/-- Vertex layers of `P.mapOutput g` agree with `P.V`. -/
@[simp]
lemma ROBP.mapOutput_V {n : ℕ} {Alph : Type u} {Z : Type v} {Z' : Type v'}
    (P : ROBP.{u, v, w} n Alph Z) (g : Z → Z') (t : Fin (n + 1)) :
    (P.mapOutput g).V t = P.V t := rfl

/-- Terminal vertex reached by `P.mapOutput g` agrees with `P.eval`. -/
@[simp, grind =]
lemma ROBP.mapOutput_eval {n : ℕ} {Alph : Type u} {Z : Type v} {Z' : Type v'}
    (P : ROBP.{u, v, w} n Alph Z) (g : Z → Z') (x : Fin n → Alph) :
    (P.mapOutput g).eval x = P.eval x := by
  rfl

/-- Executing `P.mapOutput g` on `x` applies `g` to `P.run x`. -/
@[simp, grind =]
theorem ROBP.mapOutput_run {n : ℕ} {Alph : Type u} {Z : Type v} {Z' : Type v'}
    (P : ROBP.{u, v, w} n Alph Z) (g : Z → Z') (x : Fin n → Alph) :
    (P.mapOutput g).run x = g (P.run x) := by
  rfl

/-- Post-composing outputs preserves the width of an ROBP. -/
@[simp, grind =]
theorem ROBP.mapOutput_width {n : ℕ} {Alph : Type u} {Z : Type v} {Z' : Type v'}
    (P : ROBP.{u, v, w} n Alph Z) (g : Z → Z') :
    (P.mapOutput g).width = P.width := by
  rfl

/-- Pull back an ROBP `P` along an alphabet map `ι : Alph' → Alph`, pruning layers to reachable
vertices over `Alph'`. -/
noncomputable def ROBP.comap {n : ℕ} {Alph : Type u} {Alph' : Type u'} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (ι : Alph' → Alph) : ROBP.{u', v, w} n Alph' Z :=
  ROBP.ofLayeredSystem P.V P.start (fun i v a ↦ P.step i v (ι a)) P.output

private lemma robpEvalPrefixAux_comap {n : ℕ} {Alph : Type u} {Alph' : Type u'} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (ι : Alph' → Alph) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin k → Alph'),
      robpEvalPrefixAux P.start (fun i v a ↦ P.step i v (ι a)) k hk x =
        robpEvalPrefixAux P.start P.step k hk (ι ∘ x) := by
  intro k
  induction k with
  | zero =>
    intro hk x
    rfl
  | succ k ih =>
    intro hk x
    rw [robpEvalPrefixAux_succ, robpEvalPrefixAux_succ, ih (Nat.le_of_succ_le hk)]
    rfl

/-- Executing `P.comap ι` on `x : Fin n → Alph'` equals executing `P` on `ι ∘ x`. -/
@[simp, grind =]
theorem ROBP.comap_run {n : ℕ} {Alph : Type u} {Alph' : Type u'} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (ι : Alph' → Alph) (x : Fin n → Alph') :
    (P.comap ι).run x = P.run (ι ∘ x) := by
  unfold ROBP.comap
  rw [ROBP.ofLayeredSystem_run, robpEvalPrefixAux_comap, ROBP.run_eq, ROBP.eval_eq_evalPrefix_last]
  rfl

/-- Pulling back along `ι : Alph' → Alph` cannot increase the width of an ROBP. -/
theorem ROBP.comap_width_le {n : ℕ} {Alph : Type u} {Alph' : Type u'} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) (ι : Alph' → Alph) :
    (P.comap ι).width ≤ P.width := by
  unfold ROBP.comap
  exact (ROBP.ofLayeredSystem_width_le P.V P.start (fun i v a ↦ P.step i v (ι a)) P.output).trans_eq
    P.width_eq_sup.symm

end Combinators

section StreamingBridge

private lemma robpEvalPrefixAux_foldl_eq {n : ℕ} {Alph : Type u} {S : Type w}
    (s0 : S) (stepS : S → Alph → S) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin k → Alph),
      robpEvalPrefixAux (V := fun _ : Fin (n + 1) ↦ S) s0 (fun _ s a ↦ stepS s a) k hk x =
        (List.ofFn x).foldl stepS s0 := by
  intro k
  induction k with
  | zero =>
    intro hk x
    simp
  | succ k ih =>
    intro hk x
    rw [robpEvalPrefixAux_succ, ih (Nat.le_of_succ_le hk),
      List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    rfl

/-- A deterministic single-pass streaming algorithm with state space `S`, token alphabet `Alph`,
and output type `Z`. -/
structure StreamingAlgorithm (S : Type w) (Alph : Type u) (Z : Type v) where
  /-- Initial state before reading any stream tokens. -/
  init : S
  /-- State transition function consuming a single stream token. -/
  update : S → Alph → S
  /-- Output readout function applied to the final state. -/
  output : S → Z

namespace StreamingAlgorithm

/-- State reached by `A` after reading a token stream `w`. -/
@[expose] def state {S : Type w} {Alph : Type u} {Z : Type v}
    (A : StreamingAlgorithm S Alph Z) (w : List Alph) : S :=
  w.foldl A.update A.init

/-- Output produced by `A` on token stream `w`. -/
@[expose] def run {S : Type w} {Alph : Type u} {Z : Type v}
    (A : StreamingAlgorithm S Alph Z) (w : List Alph) : Z :=
  A.output (A.state w)

/-- Set of states reachable by `A` on streams of length at most `n`. -/
@[expose] def reachable {S : Type w} {Alph : Type u} {Z : Type v}
    (A : StreamingAlgorithm S Alph Z) (n : ℕ) : Set S :=
  {s | ∃ w : List Alph, w.length ≤ n ∧ A.state w = s}

/-- `A` uses at most `b` bits of space on streams of length at most `n`: reachable states inject
into `Fin b → Bool`. -/
@[expose] def SpaceLE {S : Type w} {Alph : Type u} {Z : Type v}
    (A : StreamingAlgorithm S Alph Z) (n b : ℕ) : Prop :=
  ∃ enc : S → (Fin b → Bool), Set.InjOn enc (A.reachable n)

/-- State evolution along a concatenated stream `u ++ v`. -/
lemma state_append {S : Type w} {Alph : Type u} {Z : Type v}
    (A : StreamingAlgorithm S Alph Z) (u v : List Alph) :
    A.state (u ++ v) = v.foldl A.update (A.state u) :=
  List.foldl_append

end StreamingAlgorithm

/-- Canonical length-`n` ROBP induced by a finite-state single-pass `StreamingAlgorithm`
over token alphabet `Alph`, obtained by restricting each layer `t` to states reachable in `t`
steps. -/
@[expose] noncomputable def streamingToROBP {Alph : Type u} {Z : Type v} {S : Type w}
    [Fintype S] (A : StreamingAlgorithm S Alph Z) (n : ℕ) : ROBP.{u, v, w} n Alph Z :=
  ROBP.ofLayeredSystem (fun _ : Fin (n + 1) ↦ S) A.init (fun _ s a ↦ A.update s a) A.output

/-- Running `streamingToROBP A n` on `x : Fin n → Alph` matches `A.run (List.ofFn x)`. -/
@[simp, grind =]
theorem streamingToROBP_run {Alph : Type u} {Z : Type v} {S : Type w} [Fintype S]
    (A : StreamingAlgorithm S Alph Z) (n : ℕ) (x : Fin n → Alph) :
    (streamingToROBP A n).run x = A.run (List.ofFn x) := by
  unfold streamingToROBP
  rw [ROBP.ofLayeredSystem_run, robpEvalPrefixAux_foldl_eq]
  rfl

/-- The layer-`t` underlying state of `streamingToROBP A n` equals `A.state (List.ofFn x)`. -/
lemma streamingToROBP_evalPrefix_val {Alph : Type u} {Z : Type v} {S : Type w} [Fintype S]
    (A : StreamingAlgorithm S Alph Z) (n : ℕ) (t : Fin (n + 1)) (x : Fin t.val → Alph) :
    ((streamingToROBP A n).evalPrefix t x).val = A.state (List.ofFn x) := by
  unfold streamingToROBP
  rw [ROBP.ofLayeredSystem_evalPrefix_val, robpEvalPrefixAux_foldl_eq]
  rfl

/-- The width of `streamingToROBP A n` is at most `Fintype.card S`. -/
theorem streamingToROBP_width_le {Alph : Type u} {Z : Type v} {S : Type w} [Fintype S]
    (A : StreamingAlgorithm S Alph Z) (n : ℕ) :
    (streamingToROBP A n).width ≤ Fintype.card S := by
  unfold streamingToROBP
  refine (ROBP.ofLayeredSystem_width_le _ _ _ _).trans ?_
  exact Finset.sup_le fun _ _ ↦ le_rfl

/-- Canonical length-`n` universe-`0` ROBP induced by any `StreamingAlgorithm` satisfying
`A.SpaceLE n b` (without requiring `[Fintype S]`), obtained by encoding reachable states into
`Fin b → Bool`. -/
noncomputable def streamingToROBPOfSpaceLE {Alph : Type u} {Z : Type v} {S : Type w}
    (A : StreamingAlgorithm S Alph Z) {n b : ℕ} (hA : A.SpaceLE n b) :
    ROBP.{u, v, 0} n Alph Z := by
  classical
  let enc : S → (Fin b → Bool) := Classical.choose hA
  let decode (t : Fin (n + 1)) (c : Fin b → Bool) : S :=
    if h : ∃ x : Fin t.val → Alph, enc (A.state (List.ofFn x)) = c then
      A.state (List.ofFn (Classical.choose h))
    else A.init
  let stepEnc : ∀ i : Fin n, (Fin b → Bool) → Alph → (Fin b → Bool) := fun i c a ↦
    enc (A.update (decode i.castSucc c) a)
  exact ROBP.ofLayeredSystem (fun _ : Fin (n + 1) ↦ Fin b → Bool)
    (enc A.init) stepEnc (fun c ↦ A.output (decode (Fin.last n) c))

/-- Running `streamingToROBPOfSpaceLE A hA` on `x : Fin n → Alph` matches `A.run (List.ofFn x)`. -/
@[simp, grind =]
theorem streamingToROBPOfSpaceLE_run {Alph : Type u} {Z : Type v} {S : Type w}
    (A : StreamingAlgorithm S Alph Z) {n b : ℕ} (hA : A.SpaceLE n b) (x : Fin n → Alph) :
    (streamingToROBPOfSpaceLE A hA).run x = A.run (List.ofFn x) := by
  classical
  unfold streamingToROBPOfSpaceLE
  simp only [ROBP.ofLayeredSystem_run]
  set enc := Classical.choose hA
  have henc : Set.InjOn enc (A.reachable n) := Classical.choose_spec hA
  have hmem_reach : ∀ (t : Fin (n + 1)) (y : Fin t.val → Alph),
      A.state (List.ofFn y) ∈ A.reachable n :=
    fun t y ↦ ⟨List.ofFn y, by rw [List.length_ofFn]; exact Nat.lt_succ_iff.mp t.isLt, rfl⟩
  let decode (t : Fin (n + 1)) (c : Fin b → Bool) : S :=
    if h : ∃ y : Fin t.val → Alph, enc (A.state (List.ofFn y)) = c then
      A.state (List.ofFn (Classical.choose h))
    else A.init
  have hdecode : ∀ (t : Fin (n + 1)) (y : Fin t.val → Alph),
      decode t (enc (A.state (List.ofFn y))) = A.state (List.ofFn y) := by
    intro t y
    have h : ∃ z : Fin t.val → Alph, enc (A.state (List.ofFn z)) = enc (A.state (List.ofFn y)) :=
      ⟨y, rfl⟩
    dsimp only [decode]
    simp only [h, ↓reduceDIte]
    exact henc (hmem_reach t _) (hmem_reach t y) (Classical.choose_spec h)
  have heval : ∀ (k : ℕ) (hk : k ≤ n) (y : Fin k → Alph),
      robpEvalPrefixAux (V := fun _ : Fin (n + 1) ↦ Fin b → Bool)
          (enc A.init) (fun i c a ↦ enc (A.update (decode i.castSucc c) a)) k hk y =
        enc (A.state (List.ofFn y)) := by
    intro k
    induction k with
    | zero =>
      intro hk y
      rw [robpEvalPrefixAux_zero]
      have hnil : List.ofFn y = [] := List.ofFn_eq_nil_iff.mpr rfl
      rw [hnil]
      rfl
    | succ k ih =>
      intro hk y
      rw [robpEvalPrefixAux_succ, ih (Nat.le_of_succ_le hk)]
      have hstep : decode (⟨k, hk⟩ : Fin n).castSucc
            (enc (A.state (List.ofFn fun i : Fin k ↦ y i.castSucc))) =
          A.state (List.ofFn fun i : Fin k ↦ y i.castSucc) :=
        hdecode (⟨k, hk⟩ : Fin n).castSucc (fun i ↦ y i.castSucc)
      rw [hstep, List.ofFn_succ', List.concat_eq_append, StreamingAlgorithm.state_append]
      rfl
  rw [heval n le_rfl x]
  exact congrArg A.output (hdecode (Fin.last n) x)

/-- The width of `streamingToROBPOfSpaceLE A hA` is at most `2 ^ b`. -/
theorem streamingToROBPOfSpaceLE_width_le {Alph : Type u} {Z : Type v} {S : Type w}
    (A : StreamingAlgorithm S Alph Z) {n b : ℕ} (hA : A.SpaceLE n b) :
    (streamingToROBPOfSpaceLE A hA).width ≤ 2 ^ b := by
  unfold streamingToROBPOfSpaceLE
  refine (ROBP.ofLayeredSystem_width_le _ _ _ _).trans ?_
  refine Finset.sup_le fun _ _ ↦ ?_
  simp

end StreamingBridge

section Witnesses

private lemma exactHamming_evalAux (n : ℕ) :
    let V : Fin (n + 1) → Type := fun t ↦ Fin (t.val + 1)
    let start : V 0 := ⟨0, Nat.zero_lt_succ _⟩
    let step : ∀ i : Fin n, V i.castSucc → Bool → V i.succ := fun i v b ↦
      ⟨v.val + (if b then 1 else 0), by
        have hv : v.val < i.val + 1 := by simp [Fin.val_castSucc]
        rw [Fin.val_succ]
        split_ifs <;> omega⟩
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin k → Bool),
      (robpEvalPrefixAux start step k hk x).val =
        (Finset.univ.filter fun i : Fin k ↦ x i = true).card := by
  intro V start step k
  induction k with
  | zero =>
    intro hk x
    simp [start]
  | succ k ih =>
    intro hk x
    rw [robpEvalPrefixAux_succ]
    change (robpEvalPrefixAux start step k (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)).val +
        (if x (Fin.last k) = true then 1 else 0) = _
    rw [ih (Nat.le_of_succ_le hk) (fun i ↦ x i.castSucc)]
    simp only [Finset.card_filter]
    rw [Fin.sum_univ_castSucc]

private lemma card_filter_lt_eq (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ decide (j.val < k) = true).card = k := by
  have heq : (Finset.univ.filter fun j : Fin m ↦ decide (j.val < k) = true) =
      (Finset.range k).attach.map
        ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le (Finset.mem_range.mp i.property) hk⟩, fun a b h ↦ by
          ext; exact congrArg Fin.val h⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hj
      exact ⟨j.val, hj, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Length-`n` ROBP over `Bool` computing the exact Hamming weight of its input, with layer `t`
having size `t + 1`. -/
def exactHammingROBP (n : ℕ) : ROBP.{0, 0, 0} n Bool ℕ where
  V t := Fin (t.val + 1)
  instFintypeV _ := inferInstance
  start := ⟨0, Nat.zero_lt_succ _⟩
  eq_start v := by
    have hv : v.val < 1 := by simpa [Fin.val_zero] using v.isLt
    exact Fin.ext (Nat.lt_one_iff.mp hv)
  step i v b := ⟨v.val + (if b then 1 else 0), by
    have hv : v.val < i.val + 1 := by simp [Fin.val_castSucc]
    rw [Fin.val_succ]
    split_ifs <;> omega⟩
  output v := v.val
  reachable t v := by
    refine ⟨fun j ↦ decide (j.val < v.val), Fin.ext ?_⟩
    rw [exactHamming_evalAux n t.val (Nat.lt_succ_iff.mp t.isLt) _]
    exact card_filter_lt_eq t.val v.val (Nat.lt_succ_iff.mp v.isLt)

/-- Width of `exactHammingROBP n` is at most `n + 1`. -/
theorem exactHammingROBP_width_le (n : ℕ) : (exactHammingROBP n).width ≤ n + 1 := by
  rw [ROBP.width_le_iff]
  intro t
  change Fintype.card (Fin (t.val + 1)) ≤ n + 1
  rw [Fintype.card_fin]
  omega

/-- Width of `exactHammingROBP n` equals `n + 1`. -/
@[simp]
theorem exactHammingROBP_width (n : ℕ) : (exactHammingROBP n).width = n + 1 := by
  refine le_antisymm (exactHammingROBP_width_le n) ?_
  have hlast := (exactHammingROBP n).card_last_le_width
  change Fintype.card (Fin ((Fin.last n).val + 1)) ≤ (exactHammingROBP n).width at hlast
  simpa using hlast

/-- Output of `exactHammingROBP n` on `x : Fin n → Bool` is the Hamming weight of `x`. -/
@[simp, grind =]
theorem exactHammingROBP_run (n : ℕ) (x : Fin n → Bool) :
    (exactHammingROBP n).run x = (Finset.univ.filter fun i ↦ x i = true).card := by
  rw [ROBP.run_eq, ROBP.eval_eq_evalPrefix_last]
  exact exactHamming_evalAux n n le_rfl x

/-- `exactHammingROBP n` computes the exact Hamming weight function on `Fin n → Bool`. -/
theorem computes_exactHammingROBP (n : ℕ) :
    (exactHammingROBP n).Computes fun x ↦ (Finset.univ.filter fun i ↦ x i = true).card :=
  fun x ↦ exactHammingROBP_run n x

private lemma bne_foldr_bne (ys : List Bool) (a : Bool) :
    bne (ys.foldr bne false) a = ys.foldr bne a := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons, ← ih]
    cases y <;> cases ys.foldr bne false <;> cases a <;> rfl

private lemma parity_evalAux (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin k → Bool),
      robpEvalPrefixAux (V := fun _ : Fin (n + 1) ↦ Bool)
          false (fun _ s b ↦ bne s b) k hk x =
        (List.ofFn x).foldr bne false := by
  intro k
  induction k with
  | zero =>
    intro hk x
    simp
  | succ k ih =>
    intro hk x
    rw [robpEvalPrefixAux_succ, ih (Nat.le_of_succ_le hk)]
    rw [List.ofFn_succ', List.concat_eq_append, List.foldr_append, bne_foldr_bne]
    simp

/-- Length-`n` ROBP over `Bool` of width at most `2` computing the Boolean parity of its input. -/
noncomputable def parityROBP (n : ℕ) : ROBP.{0, 0, 0} n Bool Bool :=
  ROBP.ofLayeredSystem (fun _ ↦ Bool) false (fun _ s b ↦ bne s b) id

/-- Width of `parityROBP n` is at most `2`. -/
theorem parityROBP_width_le (n : ℕ) : (parityROBP n).width ≤ 2 := by
  unfold parityROBP
  refine (ROBP.ofLayeredSystem_width_le _ _ _ _).trans ?_
  refine Finset.sup_le fun _ _ ↦ ?_
  simp

/-- Output of `parityROBP n` on `x : Fin n → Bool` is the parity `(List.ofFn x).foldr bne false`. -/
@[simp, grind =]
theorem parityROBP_run (n : ℕ) (x : Fin n → Bool) :
    (parityROBP n).run x = (List.ofFn x).foldr bne false := by
  unfold parityROBP
  rw [ROBP.ofLayeredSystem_run]
  exact parity_evalAux n n le_rfl x

/-- `parityROBP n` computes the Boolean parity function `fun x ↦ (List.ofFn x).foldr bne false`. -/
theorem computes_parityROBP (n : ℕ) :
    (parityROBP n).Computes fun x ↦ (List.ofFn x).foldr bne false :=
  fun x ↦ parityROBP_run n x

/-- Any ROBP computing a non-constant function `f : (Fin n → Alph) → Z` has width at least `2`. -/
theorem ROBP.two_le_width_of_computes {n : ℕ} {Alph : Type u} {Z : Type v}
    (P : ROBP.{u, v, w} n Alph Z) {f : (Fin n → Alph) → Z} (hP : P.Computes f)
    {x y : Fin n → Alph} (hxy : f x ≠ f y) : 2 ≤ P.width := by
  by_contra hlt
  have hle : P.width ≤ 1 := by omega
  have hcard : Fintype.card (P.V (Fin.last n)) ≤ 1 := P.card_last_le_width.trans hle
  have hsub : Subsingleton (P.V (Fin.last n)) := Fintype.card_le_one_iff_subsingleton.mp hcard
  have heval : P.eval x = P.eval y := Subsingleton.elim _ _
  have hrun : P.run x = P.run y := by rw [P.run_eq, P.run_eq, heval]
  exact hxy ((hP x).symm.trans (hrun.trans (hP y)))

/-- No ROBP of width at most `1` can compute a function `f : (Fin n → Alph) → Z` taking two
distinct values `f x ≠ f y`. -/
theorem not_exists_width_one_robp_computes {n : ℕ} {Alph : Type u} {Z : Type v}
    {f : (Fin n → Alph) → Z} {x y : Fin n → Alph} (hxy : f x ≠ f y) :
    ¬ ∃ P : ROBP.{u, v, w} n Alph Z, P.width ≤ 1 ∧ P.Computes f := by
  rintro ⟨P, hw, hP⟩
  have h2 := P.two_le_width_of_computes hP hxy
  omega

private lemma foldr_bne_const_false :
    ∀ (m : ℕ) (f : Fin m → Bool), (∀ i, f i = false) → (List.ofFn f).foldr bne false = false := by
  intro m
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro f hf
    rw [List.ofFn_succ, List.foldr_cons, ih _ fun i ↦ hf i.succ, hf 0]
    rfl

/-- Concrete width separation: for every `n ≥ 1`, parity on `Fin n → Bool` is computed by a
width-`2` ROBP (`parityROBP n`) and by no ROBP of width at most `1`. -/
theorem not_exists_width_one_robp_computes_parity {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ P : ROBP.{0, 0, w} n Bool Bool,
      P.width ≤ 1 ∧ P.Computes fun x ↦ (List.ofFn x).foldr bne false := by
  let x : Fin n → Bool := fun _ ↦ false
  let y : Fin n → Bool := fun i ↦ decide (i.val = 0)
  have hfx : (List.ofFn x).foldr bne false = false :=
    foldr_bne_const_false n x fun _ ↦ rfl
  have hfy : (List.ofFn y).foldr bne false = true := by
    cases n with
    | zero => omega
    | succ m =>
      rw [List.ofFn_succ, List.foldr_cons]
      have hy0 : y 0 = true := by simp [y]
      have htail : (List.ofFn fun i : Fin m ↦ y i.succ).foldr bne false = false :=
        foldr_bne_const_false m _ fun i ↦ by simp [y]
      rw [hy0, htail]
      rfl
  exact not_exists_width_one_robp_computes (x := x) (y := y) (by rw [hfx, hfy]; decide)

end Witnesses

end PaperLib.Computability
