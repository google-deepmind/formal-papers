/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ParameterizedComplexity.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The Parameterized Complexity W-Hierarchy

This module develops Boolean circuits with small (bounded fan-in) and large (unbounded fan-in)
gates, circuit depth and weft, the canonical parameterized Weighted Circuit Satisfiability
problems $\mathrm{WCS}[t, d]$ (`Computability.wcsLanguage`), and the Downey--Fellows
$\mathrm{W}$-hierarchy (`Computability.InW`, `Computability.IsWHard`,
`Computability.IsWComplete`) over deterministic multi-stack Turing machines (`Turing.FinTM2`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Computability.BoolGate`, `Computability.BoolCircuit`: topological gate-array Boolean circuits
  with small (`not`, `and2`, `or2`) and large (`bigAnd`, `bigOr`) gates, well-formedness
  (`BoolGate.IsWellFormedAt`, `BoolCircuit.IsWellFormed`), evaluation (`BoolCircuit.evalGate`,
  `BoolCircuit.eval`), depth (`BoolCircuit.gateDepth`, `BoolCircuit.depth`), weft
  (`BoolCircuit.gateWeft`, `BoolCircuit.weft`), weighted satisfiability
  (`BoolCircuit.HasWeightSatisfyingAssignment`), and constant circuits (`BoolCircuit.constTrue`,
  `BoolCircuit.constFalse`).
* `Computability.WCSInstance`, `Computability.WCSBoundedInstance`, `Computability.encodeBoolGate`,
  `Computability.encodeWCS`, `Computability.encodeWCSBounded`, `Computability.wcsParam`,
  `Computability.wcsBoundedParam`, `Computability.wcsLanguage`, `Computability.embedWCS`,
  `Computability.wcsConstTrue`, `Computability.wcsConstFalse`: prefix-free binary encoding,
  canonical parameterizations, and monotone level inclusions for $\mathrm{WCS}[t, d]$.
* `Computability.InW`, `Computability.IsWHard`, `Computability.IsWComplete`: the parameterized
  complexity classes $\mathrm{W}[t]$, $\mathrm{W}[t]$-hardness, and $\mathrm{W}[t]$-completeness.

## Main results

* `Computability.BoolCircuit.gateWeft_le_gateDepth`, `Computability.BoolCircuit.weft_le_depth`:
  weft is bounded above by depth at every gate and at the output gate.
* `Computability.encodeWCS_injective`, `Computability.encodeWCSBounded_injective`: injectivity of
  the canonical prefix-free binary encodings.
* `Computability.fptReducible_wcsLanguage_mono`: monotone FPT-reducibility
  $\mathrm{WCS}[t_1, d_1] \le_{\mathrm{FPT}} \mathrm{WCS}[t_2, d_2]$ for $t_1 \le t_2$ and
  $d_1 \le d_2$.
* `Computability.wcsLanguage_inW`, `Computability.InW.mono`, `Computability.InFPT.inW`,
  `Computability.InP.inW`, `Computability.InW.of_fptReducible`,
  `Computability.isWHard_iff_forall_inW`, `Computability.IsWHard.of_fptReducible`,
  `Computability.IsWHard.of_le`, `Computability.IsWComplete.inFPT_iff`,
  `Computability.IsWComplete.of_fptReducible`: structural closure, inclusions
  $\mathrm{P} \subseteq \mathrm{FPT} \subseteq \mathrm{W}[t]$, universal hardness
  characterization, and FPT-collapse criteria for the $\mathrm{W}$-hierarchy.
* `Computability.wcsConst_witness_0_0`, `Computability.wcs_witness_1_2`: concrete non-vacuity
  witnesses at levels $(0, 0)$ and $(1, 2)$.

## References

* K. Abrahamson, R. G. Downey, and M. R. Fellows, *Fixed-parameter tractability and completeness
  IV: On completeness for W[P] and PSPACE analogues*, Ann. Pure Appl. Logic (1995),
  doi:10.1016/0168-0072(94)00034-z.
* J. Flum and M. Grohe, *Parameterized Complexity Theory*, Texts in Theoretical Computer Science.
  An EATCS Series, Springer-Verlag, Berlin, 2006, ISBN 978-3-540-29952-3, MR2238686,
  Zbl 1143.68016.
* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and
  S. Saurabh, *Parameterized Algorithms*, Springer, Cham, 2015, ISBN 978-3-319-21274-6,
  MR3380745, Zbl 1334.90001.

## Tags

parameterized complexity, W-hierarchy, weighted circuit satisfiability, weft, FPT-reduction
-/

public section

namespace Computability

open Turing

/-! ### 1. Boolean Circuits, Depth, Weft, and Weighted Satisfiability -/

/-- Gates of a Boolean circuit in topological array representation, distinguishing small
bounded-fan-in gates (`not`, `and2`, `or2`) from large unbounded-fan-in gates (`bigAnd`,
`bigOr`). -/
inductive BoolGate : Type
  | const (b : Bool)
  | input (i : ℕ)
  | not (g : ℕ)
  | and2 (g₁ g₂ : ℕ)
  | or2 (g₁ g₂ : ℕ)
  | bigAnd (gs : List ℕ)
  | bigOr (gs : List ℕ)
  deriving DecidableEq, Repr

/-- A Boolean circuit over `numInputs` input wires given as a topologically ordered list of gates,
with the last gate serving as the circuit output. -/
@[ext]
structure BoolCircuit : Type where
  /-- Number of Boolean input variables. -/
  numInputs : ℕ
  /-- Topologically ordered array of gates. -/
  gates : List BoolGate
  deriving DecidableEq, Repr

/-- Well-formedness of a gate at topological index `idx` inside a circuit with `numInputs` input
wires: input indices lie below `numInputs` and all referenced child gates lie below `idx`. -/
def BoolGate.IsWellFormedAt (numInputs idx : ℕ) : BoolGate → Prop
  | .const _ => True
  | .input i => i < numInputs
  | .not g => g < idx
  | .and2 g₁ g₂ | .or2 g₁ g₂ => g₁ < idx ∧ g₂ < idx
  | .bigAnd gs | .bigOr gs => ∀ g ∈ gs, g < idx

/-- Definitional unfolding of `Computability.BoolGate.IsWellFormedAt`. -/
lemma BoolGate.isWellFormedAt_def (numInputs idx : ℕ) (g : BoolGate) :
    g.IsWellFormedAt numInputs idx =
      match g with
      | .const _ => True
      | .input i => i < numInputs
      | .not g' => g' < idx
      | .and2 g₁ g₂ | .or2 g₁ g₂ => g₁ < idx ∧ g₂ < idx
      | .bigAnd gs | .bigOr gs => ∀ g' ∈ gs, g' < idx := by cases g <;> rfl

/-- Constant gates are always well-formed. -/
@[simp, grind =] lemma BoolGate.isWellFormedAt_const (n idx : ℕ) (b : Bool) :
    (BoolGate.const b).IsWellFormedAt n idx ↔ True := Iff.rfl

/-- An input gate at index `i` is well-formed iff `i < n`. -/
@[simp, grind =] lemma BoolGate.isWellFormedAt_input (n idx i : ℕ) :
    (BoolGate.input i).IsWellFormedAt n idx ↔ i < n := Iff.rfl

/-- A negation gate referencing `g` is well-formed at `idx` iff `g < idx`. -/
@[simp, grind =] lemma BoolGate.isWellFormedAt_not (n idx g : ℕ) :
    (BoolGate.not g).IsWellFormedAt n idx ↔ g < idx := Iff.rfl

/-- A binary conjunction gate is well-formed at `idx` iff both children lie below `idx`. -/
@[simp, grind =] lemma BoolGate.isWellFormedAt_and2 (n idx g₁ g₂ : ℕ) :
    (BoolGate.and2 g₁ g₂).IsWellFormedAt n idx ↔ g₁ < idx ∧ g₂ < idx := Iff.rfl

/-- A binary disjunction gate is well-formed at `idx` iff both children lie below `idx`. -/
@[simp, grind =] lemma BoolGate.isWellFormedAt_or2 (n idx g₁ g₂ : ℕ) :
    (BoolGate.or2 g₁ g₂).IsWellFormedAt n idx ↔ g₁ < idx ∧ g₂ < idx := Iff.rfl

/-- A large conjunction gate is well-formed at `idx` iff every child lies below `idx`. -/
@[simp, grind =] lemma BoolGate.isWellFormedAt_bigAnd (n idx : ℕ) (gs : List ℕ) :
    (BoolGate.bigAnd gs).IsWellFormedAt n idx ↔ ∀ g ∈ gs, g < idx := Iff.rfl

/-- A large disjunction gate is well-formed at `idx` iff every child lies below `idx`. -/
@[simp, grind =] lemma BoolGate.isWellFormedAt_bigOr (n idx : ℕ) (gs : List ℕ) :
    (BoolGate.bigOr gs).IsWellFormedAt n idx ↔ ∀ g ∈ gs, g < idx := Iff.rfl

/-- A Boolean circuit is well-formed if it has at least one gate and every gate at index `idx`
only references valid input wires `< numInputs` and earlier gates `< idx`. -/
def BoolCircuit.IsWellFormed (C : BoolCircuit) : Prop :=
  C.gates ≠ [] ∧ ∀ idx (h : idx < C.gates.length), (C.gates[idx]'h).IsWellFormedAt C.numInputs idx

/-- Definitional unfolding of `Computability.BoolCircuit.IsWellFormed`. -/
lemma BoolCircuit.isWellFormed_def (C : BoolCircuit) :
    C.IsWellFormed = (C.gates ≠ [] ∧
      ∀ idx (h : idx < C.gates.length), (C.gates[idx]'h).IsWellFormedAt C.numInputs idx) := by rfl

/-- Equivalence characterization of `Computability.BoolCircuit.IsWellFormed`. -/
@[simp, grind =] lemma BoolCircuit.isWellFormed_iff (C : BoolCircuit) :
    C.IsWellFormed ↔ C.gates ≠ [] ∧
      ∀ idx (h : idx < C.gates.length), (C.gates[idx]'h).IsWellFormedAt C.numInputs idx := Iff.rfl

/-- Recursive evaluation of gate `idx` of a Boolean circuit `C` on input assignment `x`.
Non-topological or out-of-range references default to `false`, agreeing identically with standard
DAG evaluation on all well-formed circuits. -/
def BoolCircuit.evalGate (C : BoolCircuit) (x : Fin C.numInputs → Bool) (idx : ℕ) : Bool :=
  match C.gates[idx]? with
  | none => false
  | some (.const b) => b
  | some (.input i) => if h : i < C.numInputs then x ⟨i, h⟩ else false
  | some (.not g) => if _h : g < idx then !(C.evalGate x g) else false
  | some (.and2 g₁ g₂) =>
    (if _h₁ : g₁ < idx then C.evalGate x g₁ else false) &&
      (if _h₂ : g₂ < idx then C.evalGate x g₂ else false)
  | some (.or2 g₁ g₂) =>
    (if _h₁ : g₁ < idx then C.evalGate x g₁ else false) ||
      (if _h₂ : g₂ < idx then C.evalGate x g₂ else false)
  | some (.bigAnd gs) => gs.all fun g ↦ if _h : g < idx then C.evalGate x g else false
  | some (.bigOr gs) => gs.any fun g ↦ if _h : g < idx then C.evalGate x g else false
termination_by idx

/-- Definitional unfolding of `Computability.BoolCircuit.evalGate`. -/
lemma BoolCircuit.evalGate_def (C : BoolCircuit) (x : Fin C.numInputs → Bool) (idx : ℕ) :
    C.evalGate x idx =
      match C.gates[idx]? with
      | none => false
      | some (.const b) => b
      | some (.input i) => if h : i < C.numInputs then x ⟨i, h⟩ else false
      | some (.not g) => if _h : g < idx then !(C.evalGate x g) else false
      | some (.and2 g₁ g₂) =>
        (if _h₁ : g₁ < idx then C.evalGate x g₁ else false) &&
          (if _h₂ : g₂ < idx then C.evalGate x g₂ else false)
      | some (.or2 g₁ g₂) =>
        (if _h₁ : g₁ < idx then C.evalGate x g₁ else false) ||
          (if _h₂ : g₂ < idx then C.evalGate x g₂ else false)
      | some (.bigAnd gs) => gs.all fun g ↦ if _h : g < idx then C.evalGate x g else false
      | some (.bigOr gs) => gs.any fun g ↦ if _h : g < idx then C.evalGate x g else false := by
  rw [BoolCircuit.evalGate]; rfl

/-- Evaluating an out-of-range gate index yields `false`. -/
lemma BoolCircuit.evalGate_of_none (C : BoolCircuit) (x : Fin C.numInputs → Bool) {idx : ℕ}
    (h : C.gates[idx]? = none) : C.evalGate x idx = false := by rw [evalGate_def, h]

/-- Evaluating a constant gate yields its Boolean constant. -/
lemma BoolCircuit.evalGate_const (C : BoolCircuit) (x : Fin C.numInputs → Bool) {idx : ℕ}
    {b : Bool} (h : C.gates[idx]? = some (.const b)) : C.evalGate x idx = b := by
  rw [evalGate_def, h]

/-- Evaluating a valid input gate returns the corresponding input wire value. -/
lemma BoolCircuit.evalGate_input (C : BoolCircuit) (x : Fin C.numInputs → Bool) {idx i : ℕ}
    (h : C.gates[idx]? = some (.input i)) (hi : i < C.numInputs) :
    C.evalGate x idx = x ⟨i, hi⟩ := by rw [evalGate_def, h]; simp [hi]

/-- Evaluating a well-formed negation gate negates its child gate's value. -/
lemma BoolCircuit.evalGate_not (C : BoolCircuit) (x : Fin C.numInputs → Bool) {idx g : ℕ}
    (h : C.gates[idx]? = some (.not g)) (hg : g < idx) :
    C.evalGate x idx = !(C.evalGate x g) := by rw [evalGate_def, h]; simp [hg]

/-- Evaluating a well-formed binary conjunction gate takes the conjunction of its children. -/
lemma BoolCircuit.evalGate_and2 (C : BoolCircuit) (x : Fin C.numInputs → Bool) {idx g₁ g₂ : ℕ}
    (h : C.gates[idx]? = some (.and2 g₁ g₂)) (hg₁ : g₁ < idx) (hg₂ : g₂ < idx) :
    C.evalGate x idx = (C.evalGate x g₁ && C.evalGate x g₂) := by
  rw [evalGate_def, h]; simp [hg₁, hg₂]

/-- Evaluating a well-formed binary disjunction gate takes the disjunction of its children. -/
lemma BoolCircuit.evalGate_or2 (C : BoolCircuit) (x : Fin C.numInputs → Bool) {idx g₁ g₂ : ℕ}
    (h : C.gates[idx]? = some (.or2 g₁ g₂)) (hg₁ : g₁ < idx) (hg₂ : g₂ < idx) :
    C.evalGate x idx = (C.evalGate x g₁ || C.evalGate x g₂) := by
  rw [evalGate_def, h]; simp [hg₁, hg₂]

/-- Evaluating a well-formed large conjunction gate returns `true` iff every child is `true`. -/
lemma BoolCircuit.evalGate_bigAnd (C : BoolCircuit) (x : Fin C.numInputs → Bool) {idx : ℕ}
    {gs : List ℕ} (h : C.gates[idx]? = some (.bigAnd gs)) (hgs : ∀ g ∈ gs, g < idx) :
    C.evalGate x idx = gs.all (fun g ↦ C.evalGate x g) := by
  rw [evalGate_def, h]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true]
  exact forall_congr' fun g ↦ imp_congr_right fun hg ↦ by simp [hgs g hg]

/-- Evaluating a well-formed large disjunction gate returns `true` iff some child is `true`. -/
lemma BoolCircuit.evalGate_bigOr (C : BoolCircuit) (x : Fin C.numInputs → Bool) {idx : ℕ}
    {gs : List ℕ} (h : C.gates[idx]? = some (.bigOr gs)) (hgs : ∀ g ∈ gs, g < idx) :
    C.evalGate x idx = gs.any (fun g ↦ C.evalGate x g) := by
  rw [evalGate_def, h]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true]
  exact exists_congr fun g ↦ and_congr_right fun hg ↦ by simp [hgs g hg]

/-- Output evaluation of a Boolean circuit `C` on input `x`, defined as the value of its last
gate `C.gates.length - 1` (or `false` if `C.gates = []`). -/
def BoolCircuit.eval (C : BoolCircuit) (x : Fin C.numInputs → Bool) : Bool :=
  C.evalGate x (C.gates.length - 1)

/-- Definitional unfolding of `Computability.BoolCircuit.eval`. -/
lemma BoolCircuit.eval_def (C : BoolCircuit) :
    C.eval = fun x ↦ C.evalGate x (C.gates.length - 1) := by rfl

/-- Evaluation formula for `Computability.BoolCircuit.eval`. -/
@[simp, grind =] lemma BoolCircuit.eval_apply (C : BoolCircuit) (x : Fin C.numInputs → Bool) :
    C.eval x = C.evalGate x (C.gates.length - 1) := by rfl

/-- An empty-gate circuit evaluates to `false`. -/
lemma BoolCircuit.eval_nil (n : ℕ) (x : Fin n → Bool) :
    (BoolCircuit.mk n []).eval x = false := by simp [BoolCircuit.evalGate_of_none]

/-- Depth of gate `idx` in `C`: `0` on constants and inputs, and `1 + max` of child depths on all
other gates (with the maximum over an empty child list equal to `0`). -/
def BoolCircuit.gateDepth (C : BoolCircuit) (idx : ℕ) : ℕ :=
  match C.gates[idx]? with
  | none | some (.const _) | some (.input _) => 0
  | some (.not g) => 1 + (if _h : g < idx then C.gateDepth g else 0)
  | some (.and2 g₁ g₂) | some (.or2 g₁ g₂) =>
    1 + max (if _h₁ : g₁ < idx then C.gateDepth g₁ else 0)
      (if _h₂ : g₂ < idx then C.gateDepth g₂ else 0)
  | some (.bigAnd gs) | some (.bigOr gs) =>
    1 + (gs.map fun g ↦ if _h : g < idx then C.gateDepth g else 0).foldr max 0
termination_by idx

/-- Definitional unfolding of `Computability.BoolCircuit.gateDepth`. -/
lemma BoolCircuit.gateDepth_def (C : BoolCircuit) (idx : ℕ) :
    C.gateDepth idx =
      match C.gates[idx]? with
      | none | some (.const _) | some (.input _) => 0
      | some (.not g) => 1 + (if _h : g < idx then C.gateDepth g else 0)
      | some (.and2 g₁ g₂) | some (.or2 g₁ g₂) =>
        1 + max (if _h₁ : g₁ < idx then C.gateDepth g₁ else 0)
          (if _h₂ : g₂ < idx then C.gateDepth g₂ else 0)
      | some (.bigAnd gs) | some (.bigOr gs) =>
        1 + (gs.map fun g ↦ if _h : g < idx then C.gateDepth g else 0).foldr max 0 := by
  rw [BoolCircuit.gateDepth]; rfl

/-- Depth of a Boolean circuit `C`, defined as the depth of its output gate
`C.gates.length - 1` (or `0` if `C.gates = []`). -/
def BoolCircuit.depth (C : BoolCircuit) : ℕ := C.gateDepth (C.gates.length - 1)

/-- Definitional unfolding of `Computability.BoolCircuit.depth`. -/
lemma BoolCircuit.depth_def (C : BoolCircuit) :
    C.depth = C.gateDepth (C.gates.length - 1) := by rfl

/-- An empty-gate circuit has depth `0`. -/
@[simp] lemma BoolCircuit.depth_nil (n : ℕ) : (BoolCircuit.mk n []).depth = 0 := by
  rw [BoolCircuit.depth_def, BoolCircuit.gateDepth_def]; rfl

/-- Weft of gate `idx` in `C`: the maximum number of large (`bigAnd`/`bigOr`) gates on any path
from an input or constant to gate `idx`. Small gates do not increment weft; large gates increment
weft by `1`. -/
def BoolCircuit.gateWeft (C : BoolCircuit) (idx : ℕ) : ℕ :=
  match C.gates[idx]? with
  | none | some (.const _) | some (.input _) => 0
  | some (.not g) => if _h : g < idx then C.gateWeft g else 0
  | some (.and2 g₁ g₂) | some (.or2 g₁ g₂) =>
    max (if _h₁ : g₁ < idx then C.gateWeft g₁ else 0)
      (if _h₂ : g₂ < idx then C.gateWeft g₂ else 0)
  | some (.bigAnd gs) | some (.bigOr gs) =>
    1 + (gs.map fun g ↦ if _h : g < idx then C.gateWeft g else 0).foldr max 0
termination_by idx

/-- Definitional unfolding of `Computability.BoolCircuit.gateWeft`. -/
lemma BoolCircuit.gateWeft_def (C : BoolCircuit) (idx : ℕ) :
    C.gateWeft idx =
      match C.gates[idx]? with
      | none | some (.const _) | some (.input _) => 0
      | some (.not g) => if _h : g < idx then C.gateWeft g else 0
      | some (.and2 g₁ g₂) | some (.or2 g₁ g₂) =>
        max (if _h₁ : g₁ < idx then C.gateWeft g₁ else 0)
          (if _h₂ : g₂ < idx then C.gateWeft g₂ else 0)
      | some (.bigAnd gs) | some (.bigOr gs) =>
        1 + (gs.map fun g ↦ if _h : g < idx then C.gateWeft g else 0).foldr max 0 := by
  rw [BoolCircuit.gateWeft]; rfl

/-- Weft of a Boolean circuit `C`, defined as the weft of its output gate
`C.gates.length - 1` (or `0` if `C.gates = []`). -/
def BoolCircuit.weft (C : BoolCircuit) : ℕ := C.gateWeft (C.gates.length - 1)

/-- Definitional unfolding of `Computability.BoolCircuit.weft`. -/
lemma BoolCircuit.weft_def (C : BoolCircuit) :
    C.weft = C.gateWeft (C.gates.length - 1) := by rfl

/-- An empty-gate circuit has weft `0`. -/
@[simp] lemma BoolCircuit.weft_nil (n : ℕ) : (BoolCircuit.mk n []).weft = 0 := by
  rw [BoolCircuit.weft_def, BoolCircuit.gateWeft_def]; rfl

private lemma foldr_max_map_le {α : Type*} (l : List α) {f g : α → ℕ}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).foldr max 0 ≤ (l.map g).foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le_max (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

/-- At every gate index, the gate weft is bounded above by the gate depth. -/
theorem BoolCircuit.gateWeft_le_gateDepth (C : BoolCircuit) (idx : ℕ) :
    C.gateWeft idx ≤ C.gateDepth idx := by
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    rw [BoolCircuit.gateWeft_def, BoolCircuit.gateDepth_def]
    have hchild (g : ℕ) : (if _h : g < idx then C.gateWeft g else 0) ≤
        (if _h : g < idx then C.gateDepth g else 0) := by
      split_ifs with hg <;> [exact ih g hg; exact le_rfl]
    cases C.gates[idx]? with
    | none => exact le_rfl
    | some gate =>
      cases gate with
      | const _ | input _ => exact le_rfl
      | not g => exact (hchild g).trans (Nat.le_add_left _ 1)
      | and2 g₁ g₂ | or2 g₁ g₂ =>
        exact (max_le_max (hchild g₁) (hchild g₂)).trans (Nat.le_add_left _ 1)
      | bigAnd gs | bigOr gs =>
        exact Nat.add_le_add_left (foldr_max_map_le gs fun g _ ↦ hchild g) 1

/-- Every Boolean circuit satisfies `C.weft ≤ C.depth`. -/
theorem BoolCircuit.weft_le_depth (C : BoolCircuit) : C.weft ≤ C.depth :=
  C.gateWeft_le_gateDepth (C.gates.length - 1)

/-- Weighted circuit satisfiability predicate: `C` is well-formed and admits a Boolean assignment
of exact Hamming weight `k` making `C.eval x = true`. -/
def BoolCircuit.HasWeightSatisfyingAssignment (C : BoolCircuit) (k : ℕ) : Prop :=
  C.IsWellFormed ∧ ∃ x : Fin C.numInputs → Bool,
    (Finset.univ.filter (fun i ↦ x i = true)).card = k ∧ C.eval x = true

/-- Definitional unfolding of `Computability.BoolCircuit.HasWeightSatisfyingAssignment`. -/
lemma BoolCircuit.hasWeightSatisfyingAssignment_def (C : BoolCircuit) (k : ℕ) :
    C.HasWeightSatisfyingAssignment k =
      (C.IsWellFormed ∧ ∃ x : Fin C.numInputs → Bool,
        (Finset.univ.filter (fun i ↦ x i = true)).card = k ∧ C.eval x = true) := by rfl

/-- Equivalence characterization of `Computability.BoolCircuit.HasWeightSatisfyingAssignment`. -/
@[simp, grind =] lemma BoolCircuit.hasWeightSatisfyingAssignment_iff (C : BoolCircuit) (k : ℕ) :
    C.HasWeightSatisfyingAssignment k ↔
      C.IsWellFormed ∧ ∃ x : Fin C.numInputs → Bool,
        (Finset.univ.filter (fun i ↦ x i = true)).card = k ∧ C.eval x = true := Iff.rfl

/-- Canonical constant-`true` Boolean circuit (`0` inputs, single `.const true` gate). -/
def BoolCircuit.constTrue : BoolCircuit := ⟨0, [.const true]⟩

/-- Definitional unfolding of `Computability.BoolCircuit.constTrue`. -/
lemma BoolCircuit.constTrue_def : BoolCircuit.constTrue = ⟨0, [.const true]⟩ := by rfl

/-- Canonical constant-`false` Boolean circuit (`0` inputs, single `.const false` gate). -/
def BoolCircuit.constFalse : BoolCircuit := ⟨0, [.const false]⟩

/-- Definitional unfolding of `Computability.BoolCircuit.constFalse`. -/
lemma BoolCircuit.constFalse_def : BoolCircuit.constFalse = ⟨0, [.const false]⟩ := by rfl

/-- `BoolCircuit.constTrue` is well-formed. -/
lemma BoolCircuit.constTrue_isWellFormed : BoolCircuit.constTrue.IsWellFormed :=
  ⟨by decide, fun idx h ↦ by obtain rfl : idx = 0 := Nat.lt_one_iff.mp h; trivial⟩

/-- `BoolCircuit.constFalse` is well-formed. -/
lemma BoolCircuit.constFalse_isWellFormed : BoolCircuit.constFalse.IsWellFormed :=
  ⟨by decide, fun idx h ↦ by obtain rfl : idx = 0 := Nat.lt_one_iff.mp h; trivial⟩

/-- `BoolCircuit.constTrue` always evaluates to `true`. -/
lemma BoolCircuit.eval_constTrue (x : Fin BoolCircuit.constTrue.numInputs → Bool) :
    BoolCircuit.constTrue.eval x = true := by
  rw [BoolCircuit.eval_apply, BoolCircuit.evalGate_def]; rfl

/-- `BoolCircuit.constFalse` always evaluates to `false`. -/
lemma BoolCircuit.eval_constFalse (x : Fin BoolCircuit.constFalse.numInputs → Bool) :
    BoolCircuit.constFalse.eval x = false := by
  rw [BoolCircuit.eval_apply, BoolCircuit.evalGate_def]; rfl

/-- `BoolCircuit.constTrue` has depth `0`. -/
@[simp] lemma BoolCircuit.depth_constTrue : BoolCircuit.constTrue.depth = 0 := by
  rw [BoolCircuit.depth_def, BoolCircuit.gateDepth_def]; rfl

/-- `BoolCircuit.constFalse` has depth `0`. -/
@[simp] lemma BoolCircuit.depth_constFalse : BoolCircuit.constFalse.depth = 0 := by
  rw [BoolCircuit.depth_def, BoolCircuit.gateDepth_def]; rfl

/-- `BoolCircuit.constTrue` has weft `0`. -/
@[simp] lemma BoolCircuit.weft_constTrue : BoolCircuit.constTrue.weft = 0 := by
  rw [BoolCircuit.weft_def, BoolCircuit.gateWeft_def]; rfl

/-- `BoolCircuit.constFalse` has weft `0`. -/
@[simp] lemma BoolCircuit.weft_constFalse : BoolCircuit.constFalse.weft = 0 := by
  rw [BoolCircuit.weft_def, BoolCircuit.gateWeft_def]; rfl

/-- `BoolCircuit.constTrue` has a weight-`k` satisfying assignment iff `k = 0`. -/
lemma BoolCircuit.constTrue_hasWeightSatisfyingAssignment_iff (k : ℕ) :
    BoolCircuit.constTrue.HasWeightSatisfyingAssignment k ↔ k = 0 := by
  have : IsEmpty (Fin BoolCircuit.constTrue.numInputs) := Fin.isEmpty
  constructor
  · rintro ⟨_, x, hx, _⟩
    exact hx.symm.trans (Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _))
  · rintro rfl
    exact ⟨BoolCircuit.constTrue_isWellFormed, fun i ↦ Fin.elim0 i,
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _), BoolCircuit.eval_constTrue _⟩

/-- `BoolCircuit.constFalse` never has a weight-`k` satisfying assignment. -/
lemma BoolCircuit.not_constFalse_hasWeightSatisfyingAssignment (k : ℕ) :
    ¬ BoolCircuit.constFalse.HasWeightSatisfyingAssignment k := by
  rintro ⟨_, x, _, h⟩; rw [BoolCircuit.eval_constFalse] at h; exact Bool.false_ne_true h

/-! ### 2. Weighted Circuit Satisfiability (`WCS[t, d]`) and Canonical Encoding -/

/-- An instance of Weighted Circuit Satisfiability, consisting of a Boolean circuit and a target
Hamming weight `k`. -/
@[ext]
structure WCSInstance : Type where
  /-- Underlying Boolean circuit. -/
  circuit : BoolCircuit
  /-- Target Hamming weight parameter. -/
  weight : ℕ
  deriving DecidableEq, Repr

/-- Natural-number parameterization of a `WCSInstance` by its target weight. -/
def wcsParam (I : WCSInstance) : ℕ := I.weight

/-- Definitional unfolding of `Computability.wcsParam`. -/
lemma wcsParam_def : wcsParam = fun I ↦ I.weight := by rfl

/-- Evaluation of `Computability.wcsParam`. -/
@[simp, grind =] lemma wcsParam_apply (I : WCSInstance) : wcsParam I = I.weight := by rfl

/-- Prefix-free tag-and-length-prefixed encoding of a `BoolGate` as a list of natural numbers. -/
def encodeBoolGate : BoolGate → List ℕ
  | .const false => [0]
  | .const true => [1]
  | .input i => [2, i]
  | .not g => [3, g]
  | .and2 g₁ g₂ => [4, g₁, g₂]
  | .or2 g₁ g₂ => [5, g₁, g₂]
  | .bigAnd gs => [6, gs.length] ++ gs
  | .bigOr gs => [7, gs.length] ++ gs

/-- Definitional unfolding of `Computability.encodeBoolGate`. -/
lemma encodeBoolGate_def (g : BoolGate) :
    encodeBoolGate g =
      match g with
      | .const false => [0]
      | .const true => [1]
      | .input i => [2, i]
      | .not g' => [3, g']
      | .and2 g₁ g₂ => [4, g₁, g₂]
      | .or2 g₁ g₂ => [5, g₁, g₂]
      | .bigAnd gs => [6, gs.length] ++ gs
      | .bigOr gs => [7, gs.length] ++ gs := by cases g <;> rfl

/-- `encodeBoolGate` on `.const false`. -/
@[simp] lemma encodeBoolGate_const_false : encodeBoolGate (.const false) = [0] := by rfl

/-- `encodeBoolGate` on `.const true`. -/
@[simp] lemma encodeBoolGate_const_true : encodeBoolGate (.const true) = [1] := by rfl

/-- `encodeBoolGate` on `.input i`. -/
@[simp] lemma encodeBoolGate_input (i : ℕ) : encodeBoolGate (.input i) = [2, i] := by rfl

/-- `encodeBoolGate` on `.not g`. -/
@[simp] lemma encodeBoolGate_not (g : ℕ) : encodeBoolGate (.not g) = [3, g] := by rfl

/-- `encodeBoolGate` on `.and2 g₁ g₂`. -/
@[simp] lemma encodeBoolGate_and2 (g₁ g₂ : ℕ) :
    encodeBoolGate (.and2 g₁ g₂) = [4, g₁, g₂] := by rfl

/-- `encodeBoolGate` on `.or2 g₁ g₂`. -/
@[simp] lemma encodeBoolGate_or2 (g₁ g₂ : ℕ) :
    encodeBoolGate (.or2 g₁ g₂) = [5, g₁, g₂] := by rfl

/-- `encodeBoolGate` on `.bigAnd gs`. -/
@[simp] lemma encodeBoolGate_bigAnd (gs : List ℕ) :
    encodeBoolGate (.bigAnd gs) = [6, gs.length] ++ gs := by rfl

/-- `encodeBoolGate` on `.bigOr gs`. -/
@[simp] lemma encodeBoolGate_bigOr (gs : List ℕ) :
    encodeBoolGate (.bigOr gs) = [7, gs.length] ++ gs := by rfl

private lemma encodeBoolGate_ne_nil (g : BoolGate) : encodeBoolGate g ≠ [] := by
  rcases g with (_ | _) | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ <;> simp

private lemma encodeBoolGate_append_inj {g₁ g₂ : BoolGate} {r₁ r₂ : List ℕ}
    (h : encodeBoolGate g₁ ++ r₁ = encodeBoolGate g₂ ++ r₂) : g₁ = g₂ ∧ r₁ = r₂ := by
  rcases g₁ with (_ | _) | i₁ | a₁ | ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ | gs₁ | gs₁ <;>
    rcases g₂ with (_ | _) | i₂ | a₂ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ | gs₂ | gs₂ <;>
    simp only [encodeBoolGate, List.cons_append, List.nil_append, List.cons.injEq] at h
  all_goals try exact (by omega : False).elim
  · exact ⟨rfl, h.2⟩
  · exact ⟨rfl, h.2⟩
  · exact ⟨congrArg BoolGate.input h.2.1, h.2.2⟩
  · exact ⟨congrArg BoolGate.not h.2.1, h.2.2⟩
  · rcases h with ⟨_, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases h with ⟨_, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases List.append_inj h.2.2 h.2.1 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases List.append_inj h.2.2 h.2.1 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

private lemma flatMap_encodeBoolGate_injective :
    Function.Injective (fun l : List BoolGate ↦ l.flatMap encodeBoolGate) := by
  intro l₁
  induction l₁ with
  | nil =>
    rintro (_ | ⟨g, gs⟩) h
    · rfl
    · exact (List.append_ne_nil_of_left_ne_nil (encodeBoolGate_ne_nil g) _ h.symm).elim
  | cons g₁ gs₁ ih =>
    rintro (_ | ⟨g₂, gs₂⟩) h
    · exact (List.append_ne_nil_of_left_ne_nil (encodeBoolGate_ne_nil g₁) _ h).elim
    · simp only [List.flatMap_cons] at h
      rcases encodeBoolGate_append_inj h with ⟨rfl, hrest⟩
      exact congrArg (g₁ :: ·) (ih hrest)

/-- Canonical binary encoding of a `WCSInstance` via `encodeBinaryNatList` over its weight,
input count, gate count, and concatenated prefix-free gate encodings. -/
def encodeWCS (I : WCSInstance) : List Bool :=
  encodeBinaryNatList
    ([I.weight, I.circuit.numInputs, I.circuit.gates.length] ++
      I.circuit.gates.flatMap encodeBoolGate)

/-- Definitional unfolding of `Computability.encodeWCS`. -/
lemma encodeWCS_def :
    encodeWCS = fun I ↦ encodeBinaryNatList
      ([I.weight, I.circuit.numInputs, I.circuit.gates.length] ++
        I.circuit.gates.flatMap encodeBoolGate) := by rfl

/-- Evaluation formula for `Computability.encodeWCS`. -/
@[simp, grind =] lemma encodeWCS_apply (I : WCSInstance) :
    encodeWCS I = encodeBinaryNatList
      ([I.weight, I.circuit.numInputs, I.circuit.gates.length] ++
        I.circuit.gates.flatMap encodeBoolGate) := by rfl

/-- The canonical encoding `Computability.encodeWCS` is injective. -/
theorem encodeWCS_injective : Function.Injective encodeWCS := by
  intro I₁ I₂ h
  have hlist := encodeBinaryNatList_injective h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlist
  rcases hlist with ⟨hw, hn, _, hgates⟩
  exact WCSInstance.ext (BoolCircuit.ext hn (flatMap_encodeBoolGate_injective hgates)) hw

/-- Weighted Circuit Satisfiability instances whose circuit has weft at most `t` and depth at most
`d` (the instance domain of $\mathrm{WCS}[t, d]$). -/
abbrev WCSBoundedInstance (t d : ℕ) : Type :=
  {I : WCSInstance // I.circuit.weft ≤ t ∧ I.circuit.depth ≤ d}

/-- Canonical binary encoding of a weft- and depth-bounded WCS instance. -/
def encodeWCSBounded {t d : ℕ} (I : WCSBoundedInstance t d) : List Bool := encodeWCS I.val

/-- Definitional unfolding of `Computability.encodeWCSBounded`. -/
lemma encodeWCSBounded_def (t d : ℕ) :
    (encodeWCSBounded : WCSBoundedInstance t d → List Bool) = fun I ↦ encodeWCS I.val := by rfl

/-- Evaluation formula for `Computability.encodeWCSBounded`. -/
@[simp, grind =] lemma encodeWCSBounded_apply {t d : ℕ} (I : WCSBoundedInstance t d) :
    encodeWCSBounded I = encodeWCS I.val := by rfl

/-- The canonical encoding `Computability.encodeWCSBounded` is injective. -/
theorem encodeWCSBounded_injective (t d : ℕ) :
    Function.Injective (encodeWCSBounded : WCSBoundedInstance t d → List Bool) :=
  fun _ _ h ↦ Subtype.ext (encodeWCS_injective h)

/-- Parameter map of a weft- and depth-bounded WCS instance: its target Hamming weight. -/
def wcsBoundedParam {t d : ℕ} (I : WCSBoundedInstance t d) : ℕ := I.val.weight

/-- Definitional unfolding of `Computability.wcsBoundedParam`. -/
lemma wcsBoundedParam_def (t d : ℕ) :
    (wcsBoundedParam : WCSBoundedInstance t d → ℕ) = fun I ↦ I.val.weight := by rfl

/-- Evaluation formula for `Computability.wcsBoundedParam`. -/
@[simp, grind =] lemma wcsBoundedParam_apply {t d : ℕ} (I : WCSBoundedInstance t d) :
    wcsBoundedParam I = I.val.weight := by rfl

/-- The canonical Weighted Circuit Satisfiability language $\mathrm{WCS}[t, d]$ over circuits of
weft at most `t` and depth at most `d`. -/
def wcsLanguage (t d : ℕ) : Set (WCSBoundedInstance t d) :=
  {I : WCSBoundedInstance t d | I.val.circuit.HasWeightSatisfyingAssignment I.val.weight}

/-- Definitional unfolding of `Computability.wcsLanguage`. -/
lemma wcsLanguage_def (t d : ℕ) :
    wcsLanguage t d =
      {I : WCSBoundedInstance t d |
        I.val.circuit.HasWeightSatisfyingAssignment I.val.weight} := by rfl

/-- Membership characterization for `Computability.wcsLanguage`. -/
@[simp, grind =] lemma mem_wcsLanguage_iff {t d : ℕ} (I : WCSBoundedInstance t d) :
    I ∈ wcsLanguage t d ↔ I.val.circuit.HasWeightSatisfyingAssignment I.val.weight := Iff.rfl

/-- Monotone inclusion of bounded WCS instances from `(t₁, d₁)` into `(t₂, d₂)` when `t₁ ≤ t₂` and
`d₁ ≤ d₂`. -/
def embedWCS {t₁ t₂ d₁ d₂ : ℕ} (ht : t₁ ≤ t₂) (hd : d₁ ≤ d₂)
    (I : WCSBoundedInstance t₁ d₁) : WCSBoundedInstance t₂ d₂ :=
  ⟨I.val, I.property.1.trans ht, I.property.2.trans hd⟩

/-- Definitional unfolding of `Computability.embedWCS`. -/
lemma embedWCS_def {t₁ t₂ d₁ d₂ : ℕ} (ht : t₁ ≤ t₂) (hd : d₁ ≤ d₂) :
    embedWCS ht hd = fun I : WCSBoundedInstance t₁ d₁ ↦
      ⟨I.val, I.property.1.trans ht, I.property.2.trans hd⟩ := by rfl

/-- Underlying `WCSInstance` of `embedWCS ht hd I`. -/
@[simp, grind =] lemma embedWCS_val {t₁ t₂ d₁ d₂ : ℕ} (ht : t₁ ≤ t₂) (hd : d₁ ≤ d₂)
    (I : WCSBoundedInstance t₁ d₁) : (embedWCS ht hd I).val = I.val := by rfl

/-- `embedWCS` preserves the canonical binary encoding identically. -/
lemma encodeWCSBounded_embedWCS {t₁ t₂ d₁ d₂ : ℕ} (ht : t₁ ≤ t₂) (hd : d₁ ≤ d₂)
    (I : WCSBoundedInstance t₁ d₁) :
    encodeWCSBounded (embedWCS ht hd I) = encodeWCSBounded I := by rfl

/-- `embedWCS` preserves the weight parameter identically. -/
lemma wcsBoundedParam_embedWCS {t₁ t₂ d₁ d₂ : ℕ} (ht : t₁ ≤ t₂) (hd : d₁ ≤ d₂)
    (I : WCSBoundedInstance t₁ d₁) :
    wcsBoundedParam (embedWCS ht hd I) = wcsBoundedParam I := by rfl

/-- `embedWCS` preserves membership in `wcsLanguage` identically. -/
lemma mem_wcsLanguage_embedWCS_iff {t₁ t₂ d₁ d₂ : ℕ} (ht : t₁ ≤ t₂) (hd : d₁ ≤ d₂)
    (I : WCSBoundedInstance t₁ d₁) :
    embedWCS ht hd I ∈ wcsLanguage t₂ d₂ ↔ I ∈ wcsLanguage t₁ d₁ := Iff.rfl

/-- Canonical constant-`true` bounded WCS instance with target weight `0` in any `(t, d)`. -/
def wcsConstTrue (t d : ℕ) : WCSBoundedInstance t d :=
  ⟨⟨BoolCircuit.constTrue, 0⟩, by simp, by simp⟩

/-- Definitional unfolding of `Computability.wcsConstTrue`. -/
lemma wcsConstTrue_def (t d : ℕ) : (wcsConstTrue t d).val = ⟨BoolCircuit.constTrue, 0⟩ := by rfl

/-- Canonical constant-`false` bounded WCS instance with target weight `0` in any `(t, d)`. -/
def wcsConstFalse (t d : ℕ) : WCSBoundedInstance t d :=
  ⟨⟨BoolCircuit.constFalse, 0⟩, by simp, by simp⟩

/-- Definitional unfolding of `Computability.wcsConstFalse`. -/
lemma wcsConstFalse_def (t d : ℕ) : (wcsConstFalse t d).val = ⟨BoolCircuit.constFalse, 0⟩ := by rfl

/-- `wcsConstTrue t d` has weight parameter `0`. -/
lemma wcsBoundedParam_wcsConstTrue (t d : ℕ) : wcsBoundedParam (wcsConstTrue t d) = 0 := by rfl

/-- `wcsConstFalse t d` has weight parameter `0`. -/
lemma wcsBoundedParam_wcsConstFalse (t d : ℕ) : wcsBoundedParam (wcsConstFalse t d) = 0 := by rfl

/-- `wcsConstTrue t d` always belongs to `wcsLanguage t d`. -/
lemma wcsConstTrue_mem_wcsLanguage (t d : ℕ) : wcsConstTrue t d ∈ wcsLanguage t d :=
  (BoolCircuit.constTrue_hasWeightSatisfyingAssignment_iff 0).mpr rfl

/-- `wcsConstFalse t d` never belongs to `wcsLanguage t d`. -/
lemma wcsConstFalse_not_mem_wcsLanguage (t d : ℕ) : wcsConstFalse t d ∉ wcsLanguage t d :=
  BoolCircuit.not_constFalse_hasWeightSatisfyingAssignment 0

private lemma computableInPolyTime_of_encode_eq {α β αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List αΓ) (f : α → β)
    (hf : ∀ a, eb (f a) = ea a) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id ea) with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
       time := M.time
       outputsFun := fun a ↦ by simpa only [hf a, id_eq] using M.outputsFun a }⟩

/-- Monotone FPT-reducibility of $\mathrm{WCS}[t_1, d_1]$ to $\mathrm{WCS}[t_2, d_2]$ whenever
$t_1 \le t_2$ and $d_1 \le d_2$. -/
theorem fptReducible_wcsLanguage_mono {t₁ t₂ d₁ d₂ : ℕ} (ht : t₁ ≤ t₂) (hd : d₁ ≤ d₂) :
    FPTReducible encodeWCSBounded encodeWCSBounded wcsBoundedParam wcsBoundedParam
      (wcsLanguage t₁ d₁) (wcsLanguage t₂ d₂) :=
  FPTReducible.of_polyTime
    (computableInPolyTime_of_encode_eq encodeWCSBounded encodeWCSBounded (embedWCS ht hd)
      (encodeWCSBounded_embedWCS ht hd))
    Computable.id (fun _ ↦ le_rfl) (fun _ ↦ Iff.rfl)

/-! ### 3. The Parameterized W-Hierarchy (`InW`, `IsWHard`, `IsWComplete`) -/

/-- Membership in level `t` of the Downey--Fellows $\mathrm{W}$-hierarchy ($\mathrm{W}[t]$):
`L` belongs to $\mathrm{W}[t]$ relative to `(ea, κ)` if there exists a depth bound `d : ℕ` such
that `L` FPT-reduces to $\mathrm{WCS}[t, d]$. -/
def InW (t : ℕ) {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) : Prop :=
  ∃ d : ℕ, FPTReducible ea encodeWCSBounded κ wcsBoundedParam L (wcsLanguage t d)

/-- Definitional unfolding of `Computability.InW`. -/
lemma inW_def (t : ℕ) {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) :
    InW t ea κ L =
      (∃ d : ℕ, FPTReducible ea encodeWCSBounded κ wcsBoundedParam L (wcsLanguage t d)) := by rfl

/-- Equivalence characterization of `Computability.InW`. -/
@[simp, grind =] lemma inW_iff {t : ℕ} {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α} :
    InW t ea κ L ↔
      ∃ d : ℕ, FPTReducible ea encodeWCSBounded κ wcsBoundedParam L (wcsLanguage t d) := Iff.rfl

/-- $\mathrm{W}[t]$-hardness relative to `(ea, κ)`: every $\mathrm{WCS}[t, d]$ FPT-reduces to
`L`. -/
def IsWHard (t : ℕ) {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) : Prop :=
  ∀ d : ℕ, FPTReducible encodeWCSBounded ea wcsBoundedParam κ (wcsLanguage t d) L

/-- Definitional unfolding of `Computability.IsWHard`. -/
lemma isWHard_def (t : ℕ) {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) :
    IsWHard t ea κ L =
      (∀ d : ℕ, FPTReducible encodeWCSBounded ea wcsBoundedParam κ (wcsLanguage t d) L) := by rfl

/-- Equivalence characterization of `Computability.IsWHard`. -/
@[simp, grind =] lemma isWHard_iff {t : ℕ} {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ}
    {L : Set α} :
    IsWHard t ea κ L ↔
      ∀ d : ℕ, FPTReducible encodeWCSBounded ea wcsBoundedParam κ (wcsLanguage t d) L := Iff.rfl

/-- $\mathrm{W}[t]$-completeness relative to `(ea, κ)`: membership in $\mathrm{W}[t]$ and
$\mathrm{W}[t]$-hardness. -/
def IsWComplete (t : ℕ) {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) : Prop :=
  InW t ea κ L ∧ IsWHard t ea κ L

/-- Definitional unfolding of `Computability.IsWComplete`. -/
lemma isWComplete_def (t : ℕ) {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) (L : Set α) :
    IsWComplete t ea κ L = (InW t ea κ L ∧ IsWHard t ea κ L) := by rfl

/-- Equivalence characterization of `Computability.IsWComplete`. -/
@[simp, grind =] lemma isWComplete_iff {t : ℕ} {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ}
    {L : Set α} : IsWComplete t ea κ L ↔ InW t ea κ L ∧ IsWHard t ea κ L := Iff.rfl

private def pushRevListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (pushRevListStmt k xs q)

private lemma stepAux_pushRevListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushRevListStmt k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [pushRevListStmt]
  | cons x xs ih =>
    simp only [pushRevListStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private abbrev boolBranchΓ (βΓ : Type) : Bool → Type
  | false => Bool
  | true => βΓ

private def boolBranchStk {βΓ : Type} (s₀ : List Bool) (s₁ : List βΓ) :
    ∀ k : Bool, List (boolBranchΓ βΓ k)
  | false => s₀
  | true => s₁

private def boolBranchProg {β βΓ : Type} (eb : β → List βΓ) (bTrue bFalse : β) :
    Unit → TM2.Stmt (boolBranchΓ βΓ) Unit (Option Bool)
  | () =>
    .pop false (fun _ o ↦ o)
      (.branch (fun s ↦ s.getD false)
        (pushRevListStmt true ((eb bTrue).reverse : List (boolBranchΓ βΓ true))
          (.load (fun _ ↦ none) .halt))
        (pushRevListStmt true ((eb bFalse).reverse : List (boolBranchΓ βΓ true))
          (.load (fun _ ↦ none) .halt)))

private noncomputable def boolBranchComputableInPolyTime {β βΓ : Type}
    (eb : β → List βΓ) (bTrue bFalse : β) :
    TM2ComputableInPolyTime encodeBool eb (fun b : Bool ↦ if b then bTrue else bFalse) :=
  let tm₀ : FinTM2 :=
    { K := Bool, k₀ := false, k₁ := true, Γ := boolBranchΓ βΓ, Λ := Unit, main := (),
      σ := Option Bool, initialState := none, m := boolBranchProg eb bTrue bFalse }
  { tm := tm₀, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl βΓ, time := 1
    outputsFun := fun b ↦
      { steps := 1, steps_le_m := by simp
        evals_in_steps := by
          have hinit : initList tm₀ ((encodeBool b).map (Equiv.refl Bool).invFun) =
              ⟨some (), none, boolBranchStk [b] []⟩ :=
            cfg_ext rfl rfl fun k ↦ by cases k <;> rfl
          have hhalt :
              haltList tm₀ ((eb (if b then bTrue else bFalse)).map (Equiv.refl βΓ).invFun) =
                ⟨none, none, boolBranchStk [] (if b then eb bTrue else eb bFalse)⟩ :=
            cfg_ext rfl rfl fun k ↦ by
              cases k <;> [rfl; (cases b <;> simp [haltList, tm₀, boolBranchStk])]
          rw [Function.iterate_one]; simp only [flip, Option.bind_eq_bind, Option.map_some]
          rw [hinit, hhalt]
          dsimp only [Option.bind, FinTM2.step, tm₀, TM2.step, boolBranchProg, TM2.stepAux,
            boolBranchStk, Option.getD, List.head?, List.tail]
          cases b <;>
          · dsimp only [cond]; rw [stepAux_pushRevListStmt, List.reverse_reverse]
            exact congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> simp [boolBranchStk]) } }

/-- Every canonical language $\mathrm{WCS}[t, d]$ belongs to $\mathrm{W}[t]$. -/
theorem wcsLanguage_inW (t d : ℕ) :
    InW t encodeWCSBounded wcsBoundedParam (wcsLanguage t d) :=
  ⟨d, FPTReducible.refl encodeWCSBounded wcsBoundedParam (wcsLanguage t d)⟩

/-- Monotonicity of the $\mathrm{W}$-hierarchy: $\mathrm{W}[t_1] \subseteq \mathrm{W}[t_2]$ for
all $t_1 \le t_2$. -/
theorem InW.mono {t₁ t₂ : ℕ} {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (ht : t₁ ≤ t₂) (h : InW t₁ ea κ L) : InW t₂ ea κ L :=
  let ⟨d, hd⟩ := h; ⟨d, hd.trans (fptReducible_wcsLanguage_mono ht le_rfl)⟩

/-- Every fixed-parameter tractable problem belongs to $\mathrm{W}[t]$ for every level `t : ℕ`
($\mathrm{FPT} \subseteq \mathrm{W}[t]$). -/
theorem InFPT.inW {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (t : ℕ) (h : InFPT ea κ L) : InW t ea κ L := by
  rcases inFPT_iff.mp h with ⟨dec, hdecL, hdecFPT⟩
  let tr : Bool → WCSBoundedInstance t 0 :=
    fun b ↦ if b then wcsConstTrue t 0 else wcsConstFalse t 0
  have htr : ComputableInFPTTime encodeBool encodeWCSBounded (fun _ : Bool ↦ 0) tr :=
    (computableInPolyTime_iff.mpr
      ⟨boolBranchComputableInPolyTime encodeWCSBounded (wcsConstTrue t 0)
        (wcsConstFalse t 0)⟩).computableInFPTTime
  refine ⟨0, fptReducible_iff.mpr ⟨tr ∘ dec, fun _ ↦ 0,
    hdecFPT.comp htr ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ le_rfl⟩,
    Computable.const 0, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [Function.comp_apply, tr]
    split_ifs
    · exact (wcsBoundedParam_wcsConstTrue t 0).le
    · exact (wcsBoundedParam_wcsConstFalse t 0).le
  · rw [hdecL x]; change dec x = true ↔ tr (dec x) ∈ wcsLanguage t 0
    cases dec x
    · exact iff_of_false Bool.false_ne_true (wcsConstFalse_not_mem_wcsLanguage t 0)
    · exact iff_of_true rfl (wcsConstTrue_mem_wcsLanguage t 0)

/-- Every polynomial-time decidable problem belongs to $\mathrm{W}[t]$ for every `t : ℕ` and every
parameterization `κ` ($\mathrm{P} \subseteq \mathrm{FPT} \subseteq \mathrm{W}[t]$). -/
theorem InP.inW {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (t : ℕ) (hL : InP ea L) : InW t ea κ L := hL.inFPT.inW t

/-- Downward closure of $\mathrm{W}[t]$ under parameterized FPT-reductions. -/
theorem InW.of_fptReducible {t : ℕ} {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {κ₁ : α → ℕ} {κ₂ : β → ℕ} {L₁ : Set α} {L₂ : Set β}
    (hred : FPTReducible ea eb κ₁ κ₂ L₁ L₂) (h₂ : InW t eb κ₂ L₂) : InW t ea κ₁ L₁ :=
  let ⟨d, hd⟩ := h₂; ⟨d, hred.trans hd⟩

/-- Universal characterization of $\mathrm{W}[t]$-hardness: `L` is $\mathrm{W}[t]$-hard if and
only if every parameterized problem in $\mathrm{W}[t]$ FPT-reduces to `L`. -/
theorem isWHard_iff_forall_inW {t : ℕ} {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α} :
    IsWHard t ea κ L ↔
      ∀ {β βΓ : Type} (eb : β → List βΓ) (κ' : β → ℕ) (L' : Set β),
        InW t eb κ' L' → FPTReducible eb ea κ' κ L' L :=
  ⟨fun h _ _ _ _ _ ⟨d, hd⟩ ↦ hd.trans (h d),
   fun h d ↦ h encodeWCSBounded wcsBoundedParam (wcsLanguage t d) (wcsLanguage_inW t d)⟩

/-- Upward transfer of $\mathrm{W}[t]$-hardness along parameterized FPT-reductions. -/
theorem IsWHard.of_fptReducible {t : ℕ} {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {κ₁ : α → ℕ} {κ₂ : β → ℕ} {L₁ : Set α} {L₂ : Set β}
    (h₁ : IsWHard t ea κ₁ L₁) (hred : FPTReducible ea eb κ₁ κ₂ L₁ L₂) : IsWHard t eb κ₂ L₂ :=
  fun d ↦ (h₁ d).trans hred

/-- Downward level inheritance of hardness: every $\mathrm{W}[t_2]$-hard problem is also
$\mathrm{W}[t_1]$-hard whenever $t_1 \le t_2$. -/
theorem IsWHard.of_le {t₁ t₂ : ℕ} {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (ht : t₁ ≤ t₂) (h : IsWHard t₂ ea κ L) : IsWHard t₁ ea κ L :=
  fun d ↦ (fptReducible_wcsLanguage_mono ht le_rfl).trans (h d)

/-- Collapse criterion for $\mathrm{W}[t]$-complete problems: a $\mathrm{W}[t]$-complete problem
belongs to $\mathrm{FPT}$ iff every problem in $\mathrm{W}[t]$ belongs to $\mathrm{FPT}$. -/
theorem IsWComplete.inFPT_iff {t : ℕ} {α αΓ : Type} {ea : α → List αΓ} {κ : α → ℕ} {L : Set α}
    (hL : IsWComplete t ea κ L) :
    InFPT ea κ L ↔
      ∀ {β βΓ : Type} (eb : β → List βΓ) (κ' : β → ℕ) (L' : Set β),
        InW t eb κ' L' → InFPT eb κ' L' :=
  ⟨fun hFPT _ _ eb κ' L' hL' ↦ hFPT.of_fptReducible (isWHard_iff_forall_inW.mp hL.2 eb κ' L' hL'),
   fun h ↦ h ea κ L hL.1⟩

/-- Transfer of $\mathrm{W}[t]$-completeness along a parameterized FPT-reduction into a problem
already in $\mathrm{W}[t]$. -/
theorem IsWComplete.of_fptReducible {t : ℕ} {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {κ₁ : α → ℕ} {κ₂ : β → ℕ} {L₁ : Set α} {L₂ : Set β}
    (h₁ : IsWComplete t ea κ₁ L₁) (h₂ : InW t eb κ₂ L₂)
    (hred : FPTReducible ea eb κ₁ κ₂ L₁ L₂) : IsWComplete t eb κ₂ L₂ :=
  ⟨h₂, h₁.2.of_fptReducible hred⟩

/-! ### 4. Non-Vacuity Witnesses -/

/-- Non-vacuity witness at `(t, d) = (0, 0)`: `wcsConstTrue 0 0 ∈ wcsLanguage 0 0` and
`wcsConstFalse 0 0 ∉ wcsLanguage 0 0`, both of weft `0` and depth `0`. -/
theorem wcsConst_witness_0_0 :
    (wcsConstTrue 0 0).val.circuit.weft = 0 ∧ (wcsConstTrue 0 0).val.circuit.depth = 0 ∧
      wcsConstTrue 0 0 ∈ wcsLanguage 0 0 ∧
    (wcsConstFalse 0 0).val.circuit.weft = 0 ∧ (wcsConstFalse 0 0).val.circuit.depth = 0 ∧
      wcsConstFalse 0 0 ∉ wcsLanguage 0 0 :=
  ⟨BoolCircuit.weft_constTrue, BoolCircuit.depth_constTrue, wcsConstTrue_mem_wcsLanguage 0 0,
   BoolCircuit.weft_constFalse, BoolCircuit.depth_constFalse,
   wcsConstFalse_not_mem_wcsLanguage 0 0⟩

private def witnessCircuit12 : BoolCircuit :=
  ⟨3, [.input 0, .input 1, .input 2, .not 2, .bigAnd [0, 1, 3]]⟩

private lemma witnessCircuit12_isWellFormed : witnessCircuit12.IsWellFormed :=
  ⟨by decide, fun idx h ↦ by have : idx < 5 := h; interval_cases idx <;> simp [witnessCircuit12]⟩

private lemma witnessCircuit12_g3 : witnessCircuit12.gates[3]? = some (.not 2) := rfl

private lemma witnessCircuit12_g4 : witnessCircuit12.gates[4]? = some (.bigAnd [0, 1, 3]) := rfl

private lemma witnessCircuit12_depth : witnessCircuit12.depth = 2 := by
  have h (i : ℕ) (hi : i < 3) : witnessCircuit12.gateDepth i = 0 := by
    interval_cases i <;> (rw [BoolCircuit.gateDepth_def]; rfl)
  have h3 : witnessCircuit12.gateDepth 3 = 1 := by
    rw [BoolCircuit.gateDepth_def, witnessCircuit12_g3]; simp [h 2 (by decide)]
  rw [BoolCircuit.depth_def]; change witnessCircuit12.gateDepth 4 = 2
  rw [BoolCircuit.gateDepth_def, witnessCircuit12_g4]
  simp [h 0 (by decide), h 1 (by decide), h3]

private lemma witnessCircuit12_weft : witnessCircuit12.weft = 1 := by
  have h (i : ℕ) (hi : i < 3) : witnessCircuit12.gateWeft i = 0 := by
    interval_cases i <;> (rw [BoolCircuit.gateWeft_def]; rfl)
  have h3 : witnessCircuit12.gateWeft 3 = 0 := by
    rw [BoolCircuit.gateWeft_def, witnessCircuit12_g3]; simp [h 2 (by decide)]
  rw [BoolCircuit.weft_def]; change witnessCircuit12.gateWeft 4 = 1
  rw [BoolCircuit.gateWeft_def, witnessCircuit12_g4]
  simp [h 0 (by decide), h 1 (by decide), h3]

private lemma witnessCircuit12_eval (x : Fin witnessCircuit12.numInputs → Bool) :
    witnessCircuit12.eval x = (x ⟨0, by decide⟩ && x ⟨1, by decide⟩ && !(x ⟨2, by decide⟩)) := by
  have h0 := BoolCircuit.evalGate_input witnessCircuit12 x (idx := 0) (i := 0) rfl (by decide)
  have h1 := BoolCircuit.evalGate_input witnessCircuit12 x (idx := 1) (i := 1) rfl (by decide)
  have h2 := BoolCircuit.evalGate_input witnessCircuit12 x (idx := 2) (i := 2) rfl (by decide)
  have h3 : witnessCircuit12.evalGate x 3 = !(x ⟨2, by decide⟩) := by
    rw [BoolCircuit.evalGate_not witnessCircuit12 x witnessCircuit12_g3 (by decide), h2]
  rw [BoolCircuit.eval_apply]; change witnessCircuit12.evalGate x 4 = _
  rw [BoolCircuit.evalGate_bigAnd witnessCircuit12 x witnessCircuit12_g4 (by decide)]
  simp [h0, h1, h3, Bool.and_assoc]

/-- Non-vacuity witness at `(t, d) = (1, 2)`: there exist concrete bounded instances
`I_yes, I_no : WCSBoundedInstance 1 2` built on a 3-input depth-2 weft-1 circuit containing a
large conjunction gate (`bigAnd`), with positive target weights, such that
`I_yes ∈ wcsLanguage 1 2` and `I_no ∉ wcsLanguage 1 2`. -/
theorem wcs_witness_1_2 :
    ∃ (I_yes I_no : WCSBoundedInstance 1 2),
      2 ≤ I_yes.val.circuit.numInputs ∧ 1 ≤ I_yes.val.weight ∧
      I_yes.val.circuit.weft = 1 ∧ I_yes.val.circuit.depth = 2 ∧ I_yes ∈ wcsLanguage 1 2 ∧
      2 ≤ I_no.val.circuit.numInputs ∧ 1 ≤ I_no.val.weight ∧
      I_no.val.circuit.weft = 1 ∧ I_no.val.circuit.depth = 2 ∧ I_no ∉ wcsLanguage 1 2 := by
  refine ⟨⟨⟨witnessCircuit12, 2⟩, witnessCircuit12_weft.le, witnessCircuit12_depth.le⟩,
    ⟨⟨witnessCircuit12, 1⟩, witnessCircuit12_weft.le, witnessCircuit12_depth.le⟩,
    by decide, by decide, witnessCircuit12_weft, witnessCircuit12_depth, ?_,
    by decide, by decide, witnessCircuit12_weft, witnessCircuit12_depth, ?_⟩
  · refine ⟨witnessCircuit12_isWellFormed, fun i ↦ decide (i.val < 2), by decide, ?_⟩
    change witnessCircuit12.eval (fun i ↦ decide (i.val < 2)) = true
    rw [witnessCircuit12_eval]; decide
  · rintro ⟨_, x, hcard, heval⟩
    change witnessCircuit12.eval x = true at heval; rw [witnessCircuit12_eval] at heval
    let x' : Fin 3 → Bool := x
    have heval' : (x' 0 && x' 1 && !(x' 2)) = true := heval
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at heval'
    rcases heval' with ⟨⟨h0, h1⟩, h2⟩
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ x' i = true) =
        ({0, 1} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [h0, h1, h2]
    change (Finset.univ.filter (fun i : Fin 3 ↦ x' i = true)).card = 1 at hcard
    rw [hfilt] at hcard; exact absurd hcard (by decide)

end Computability
