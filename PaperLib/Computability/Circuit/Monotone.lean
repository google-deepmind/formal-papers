module

public import PaperLib.Computability.Circuit.Defs.Basic
public import PaperLib.Computability.Circuit.Defs.Combinators
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Monotone Boolean Circuits, Bounded-Lattice Semantics, and Berkowitz Slice Decomposition

This module formalizes negation-free (monotone) straight-line Boolean circuits, bounded-lattice
evaluation, Post's finite-cube expressiveness theorem, dynamic-programming monotone threshold
networks, and Berkowitz's $(n + 1)$-negation slice synthesis.

## Main declarations

- `BooleanCircuit.Gate.IsMonotone`, `BooleanCircuit.Gate.latticeEvalVal`: monotone gate predicate
  and bounded-lattice gate evaluation.
- `BooleanCircuit.Circuit.IsMonotone`, `BooleanCircuit.Circuit.complCount`,
  `BooleanCircuit.Circuit.latticeGateVal`, `BooleanCircuit.Circuit.latticeWireVal`,
  `BooleanCircuit.Circuit.latticeEval`: monotone circuits, complement counts, and bounded-lattice
  evaluation.
- `BooleanCircuit.ComputableByMonotone`, `BooleanCircuit.HasMonotoneCircuitSize`,
  `BooleanCircuit.computableByMonotone_iff_monotone`: monotone circuit complexity and Post's
  finite-cube characterization.
- `BooleanCircuit.hammingWeight`, `BooleanCircuit.thresholdFunc`, `BooleanCircuit.sliceFunc`,
  `BooleanCircuit.eval_slice_threshold_reconstruction`: Hamming weight, threshold and slice
  functions, and slice-threshold reconstruction.
- `BooleanCircuit.thresholdNetwork`, `BooleanCircuit.thresholdWire`,
  `BooleanCircuit.hasMonotoneCircuitSize_thresholdFunc`,
  `BooleanCircuit.exists_circuit_of_slice_monotoneCircuitSize`: shared monotone threshold network
  and Berkowitz $(n + 1)$-negation slice synthesis.

## References

* Anup Rao, *The Story of Sunflowers*, arXiv:2509.14790 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanCircuit
/-! ### Monotone Gates and Bounded-Lattice Gate Evaluation -/

namespace Wire
/-- Wire evaluation in a bounded preorder is order-preserving in both valuations. -/
lemma evalVal_mono {α L : Type*} {k : ℕ} [Preorder L] [BoundedOrder L] {u v : α → L}
    {prev₁ prev₂ : Fin k → L} (huv : u ≤ v) (hp : prev₁ ≤ prev₂) (w : Wire α k) :
    w.evalVal u prev₁ ≤ w.evalVal v prev₂ := by
  cases w with | const b => cases b <;> simp | input x => exact huv x | gate j => exact hp j
end Wire

namespace Gate
section Monotone
variable {α β : Type*} {k m : ℕ}
/-- A stage-$k$ De Morgan gate is monotone if it is a binary meet (`inf`) or join (`sup`) gate. -/
def IsMonotone : Gate α k → Prop | .compl _ => False | .inf _ _ => True | .sup _ _ => True

/-- Definitional unfolding of `Gate.IsMonotone`. -/
lemma isMonotone_def (g : Gate α k) :
    g.IsMonotone = match g with | .compl _ => False | .inf _ _ => True | .sup _ _ => True := rfl

/-- Decidability of `Gate.IsMonotone` by constructor inspection. -/
instance instDecidableIsMonotone (g : Gate α k) : Decidable g.IsMonotone :=
  match g with | .compl _ => isFalse id | .inf _ _ => isTrue trivial | .sup _ _ => isTrue trivial

/-- A complement gate is never monotone. -/
@[simp, grind .] lemma isMonotone_compl (w : Wire α k) : ¬ (Gate.compl w).IsMonotone := id

/-- Every binary meet gate is monotone. -/
@[simp, grind .] lemma isMonotone_inf (w₁ w₂ : Wire α k) : (Gate.inf w₁ w₂).IsMonotone := trivial

/-- Every binary join gate is monotone. -/
@[simp, grind .] lemma isMonotone_sup (w₁ w₂ : Wire α k) : (Gate.sup w₁ w₂).IsMonotone := trivial

/-- A gate fails to be monotone if and only if it is a unary complement gate. -/
lemma not_isMonotone_iff {g : Gate α k} : ¬ g.IsMonotone ↔ ∃ w, g = .compl w := by cases g <;> simp

/-- Stage inclusion `Gate.castLE` preserves and reflects gate monotonicity. -/
@[simp, grind =] lemma isMonotone_castLE (h : k ≤ m) (g : Gate α k) :
    (g.castLE h).IsMonotone ↔ g.IsMonotone := by cases g <;> simp

/-- Gate-index shifting `Gate.shiftGates` preserves and reflects gate monotonicity. -/
@[simp, grind =] lemma isMonotone_shiftGates (s : ℕ) (g : Gate α k) :
    (g.shiftGates s).IsMonotone ↔ g.IsMonotone := by cases g <;> simp

/-- Input relabeling `Gate.mapInput` preserves and reflects gate monotonicity. -/
@[simp, grind =] lemma isMonotone_mapInput (f : α → β) (g : Gate α k) :
    (g.mapInput f).IsMonotone ↔ g.IsMonotone := by cases g <;> simp

/-- `Gate.castLE` preserves gate monotonicity. -/
lemma IsMonotone.castLE {g : Gate α k} (hg : g.IsMonotone) (h : k ≤ m) : (g.castLE h).IsMonotone :=
  (isMonotone_castLE h g).mpr hg

/-- `Gate.shiftGates` preserves gate monotonicity. -/
lemma IsMonotone.shiftGates {g : Gate α k} (hg : g.IsMonotone) (s : ℕ) :
    (g.shiftGates s).IsMonotone := (isMonotone_shiftGates s g).mpr hg

/-- `Gate.mapInput` preserves gate monotonicity. -/
lemma IsMonotone.mapInput {g : Gate α k} (hg : g.IsMonotone) (f : α → β) :
    (g.mapInput f).IsMonotone := (isMonotone_mapInput f g).mpr hg

/-- Non-vacuity witness on `Gate (Fin 2) 0`: both monotone and non-monotone gates exist. -/
lemma exists_isMonotone_and_not_isMonotone :
    (∃ g : Gate (Fin 2) 0, g.IsMonotone) ∧ (∃ g : Gate (Fin 2) 0, ¬ g.IsMonotone) :=
  ⟨⟨.inf (.input 0) (.input 1), trivial⟩, ⟨.compl (.input 0), id⟩⟩
end Monotone

section LatticeEval
variable {α β L : Type*} [Lattice L] [BoundedOrder L] {k m : ℕ}
/-- Evaluates a stage-$k$ gate in a bounded lattice $L$, sending `compl` formally to $\bot$. -/
def latticeEvalVal (v : α → L) (prev : Fin k → L) : Gate α k → L
  | .compl _ => ⊥
  | .inf w₁ w₂ => w₁.evalVal v prev ⊓ w₂.evalVal v prev
  | .sup w₁ w₂ => w₁.evalVal v prev ⊔ w₂.evalVal v prev

/-- Definitional unfolding of `Gate.latticeEvalVal`. -/
lemma latticeEvalVal_def (v : α → L) (prev : Fin k → L) (g : Gate α k) :
    g.latticeEvalVal v prev = match g with
      | .compl _ => ⊥ | .inf w₁ w₂ => w₁.evalVal v prev ⊓ w₂.evalVal v prev
      | .sup w₁ w₂ => w₁.evalVal v prev ⊔ w₂.evalVal v prev := rfl

/-- Bounded-lattice gate evaluation sends complement gates to $\bot$. -/
@[simp, grind =] lemma latticeEvalVal_compl (v : α → L) (prev : Fin k → L) (w : Wire α k) :
    (Gate.compl w).latticeEvalVal v prev = ⊥ := rfl

/-- Bounded-lattice gate evaluation on a meet gate computes the meet of its operand wire values. -/
@[simp, grind =] lemma latticeEvalVal_inf (v : α → L) (prev : Fin k → L) (w₁ w₂ : Wire α k) :
    (Gate.inf w₁ w₂).latticeEvalVal v prev = w₁.evalVal v prev ⊓ w₂.evalVal v prev := rfl

/-- Bounded-lattice gate evaluation on a join gate computes the join of its operand wire values. -/
@[simp, grind =] lemma latticeEvalVal_sup (v : α → L) (prev : Fin k → L) (w₁ w₂ : Wire α k) :
    (Gate.sup w₁ w₂).latticeEvalVal v prev = w₁.evalVal v prev ⊔ w₂.evalVal v prev := rfl

/-- Evaluating a stage-cast gate in a bounded lattice pulls back `prev` along `Fin.castLE h`. -/
@[simp, grind =] lemma latticeEvalVal_castLE (h : k ≤ m) (v : α → L) (prev : Fin m → L)
    (g : Gate α k) :
    (g.castLE h).latticeEvalVal v prev = g.latticeEvalVal v (fun j ↦ prev (j.castLE h)) := by
  cases g <;> simp

/-- Evaluating a shifted gate in a bounded lattice pulls back `prev` by adding $s$ to indices. -/
@[simp, grind =] lemma latticeEvalVal_shiftGates (s : ℕ) (v : α → L) (prev : Fin (s + k) → L)
    (g : Gate α k) : (g.shiftGates s).latticeEvalVal v prev =
      g.latticeEvalVal v (fun j ↦ prev ⟨s + j.val, by omega⟩) := by cases g <;> simp

/-- Evaluating a relabeled gate in a bounded lattice at $v$ equals evaluating at $v \circ f$. -/
@[simp, grind =] lemma latticeEvalVal_mapInput (f : α → β) (v : β → L) (prev : Fin k → L)
    (g : Gate α k) :
    (g.mapInput f).latticeEvalVal v prev = g.latticeEvalVal (v ∘ f) prev := by cases g <;> simp

/-- Bounded-lattice gate evaluation is order-preserving in both valuations. -/
lemma latticeEvalVal_mono {u v : α → L} {prev₁ prev₂ : Fin k → L} (huv : u ≤ v)
    (hp : prev₁ ≤ prev₂) (g : Gate α k) : g.latticeEvalVal u prev₁ ≤ g.latticeEvalVal v prev₂ := by
  cases g with
  | compl _ => simp
  | inf w₁ w₂ => exact inf_le_inf (Wire.evalVal_mono huv hp w₁) (Wire.evalVal_mono huv hp w₂)
  | sup w₁ w₂ => exact sup_le_sup (Wire.evalVal_mono huv hp w₁) (Wire.evalVal_mono huv hp w₂)
end LatticeEval

/-- Over any Boolean algebra $B$, bounded-lattice and Boolean gate evaluation agree on monotone
gates. -/
lemma IsMonotone.latticeEvalVal_eq_evalVal {α B : Type*} [BooleanAlgebra B] {k : ℕ} {g : Gate α k}
    (hg : g.IsMonotone) (v : α → B) (prev : Fin k → B) :
    g.latticeEvalVal v prev = g.evalVal v prev := by
  cases g with | compl w => exact False.elim (isMonotone_compl w hg) | inf _ _ | sup _ _ => simp
end Gate

/-! ### Monotone Circuits, Complement Counts, and Bounded-Lattice Evaluation -/

namespace Circuit
section MonotoneAndComplCount
variable {α β : Type*}
/-- A straight-line circuit $C$ over $\alpha$ is monotone if every internal gate is monotone. -/
def IsMonotone (C : Circuit α) : Prop := ∀ k, (C.gates k).IsMonotone

/-- Definitional unfolding of `Circuit.IsMonotone`. -/
lemma isMonotone_def (C : Circuit α) : C.IsMonotone = ∀ k, (C.gates k).IsMonotone := rfl

/-- Equivalence unfolding `Circuit.IsMonotone` to pointwise gate monotonicity. -/
@[simp, grind =] lemma isMonotone_iff {C : Circuit α} :
    C.IsMonotone ↔ ∀ k, (C.gates k).IsMonotone := Iff.rfl

/-- Decidability of `Circuit.IsMonotone` over finite gate indices `Fin C.size`. -/
instance instDecidableIsMonotone (C : Circuit α) : Decidable C.IsMonotone :=
  inferInstanceAs (Decidable (∀ k, (C.gates k).IsMonotone))

/-- Number of unary complement (`Gate.compl`) gates occurring among the internal gates of $C$. -/
def complCount (C : Circuit α) : ℕ :=
  (Finset.univ.filter (fun k : Fin C.size ↦ ¬ (C.gates k).IsMonotone)).card

/-- Definitional unfolding of `Circuit.complCount`. -/
lemma complCount_def (C : Circuit α) :
    C.complCount = (Finset.univ.filter (fun k : Fin C.size ↦ ¬ (C.gates k).IsMonotone)).card := rfl

/-- A circuit has zero complement gates if and only if it is monotone. -/
@[simp, grind =] lemma complCount_eq_zero_iff {C : Circuit α} :
    C.complCount = 0 ↔ C.IsMonotone := by
  simp only [complCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    not_not, forall_const, isMonotone_iff]

/-- The number of complement gates in a circuit never exceeds its total gate size. -/
lemma complCount_le_size (C : Circuit α) : C.complCount ≤ C.size :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin C.size)

/-- Every constant circuit `Circuit.const b` has $0$ gates and is therefore monotone. -/
@[grind .] lemma isMonotone_const (b : Bool) : (Circuit.const b : Circuit α).IsMonotone :=
  fun k ↦ absurd (k.isLt.trans_eq (size_const b)) (Nat.not_lt_zero k.val)

/-- Every variable projection circuit `Circuit.var x` has $0$ gates and is therefore monotone. -/
@[grind .] lemma isMonotone_var (x : α) : (Circuit.var x).IsMonotone :=
  fun k ↦ absurd (k.isLt.trans_eq (size_var x)) (Nat.not_lt_zero k.val)

/-- Every constant circuit `Circuit.const b` has $0$ complement gates. -/
@[simp, grind =] lemma complCount_const (b : Bool) :
    (Circuit.const b : Circuit α).complCount = 0 := complCount_eq_zero_iff.mpr (isMonotone_const b)

/-- Every variable projection circuit `Circuit.var x` has $0$ complement gates. -/
@[simp, grind =] lemma complCount_var (x : α) : (Circuit.var x).complCount = 0 :=
  complCount_eq_zero_iff.mpr (isMonotone_var x)

/-- Binary conjunction `Circuit.inf` preserves circuit monotonicity. -/
lemma IsMonotone.inf {C₁ C₂ : Circuit α} (h₁ : C₁.IsMonotone) (h₂ : C₂.IsMonotone) :
    (C₁.inf C₂).IsMonotone := fun k ↦ by
  by_cases hk₁ : k.val < C₁.size
  · rw [gates_inf_lt_left C₁ C₂ k hk₁]; exact h₁ ⟨k.val, hk₁⟩
  · by_cases hk₂ : k.val < C₁.size + C₂.size
    · rw [gates_inf_lt_right C₁ C₂ k (Nat.not_lt.mp hk₁) hk₂]
      exact ((h₂ ⟨k.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE _
    · rw [gates_inf_ge C₁ C₂ k (Nat.not_lt.mp hk₂)]; exact Gate.isMonotone_inf _ _

/-- Binary disjunction `Circuit.sup` preserves circuit monotonicity. -/
lemma IsMonotone.sup {C₁ C₂ : Circuit α} (h₁ : C₁.IsMonotone) (h₂ : C₂.IsMonotone) :
    (C₁.sup C₂).IsMonotone := fun k ↦ by
  by_cases hk₁ : k.val < C₁.size
  · rw [gates_sup_lt_left C₁ C₂ k hk₁]; exact h₁ ⟨k.val, hk₁⟩
  · by_cases hk₂ : k.val < C₁.size + C₂.size
    · rw [gates_sup_lt_right C₁ C₂ k (Nat.not_lt.mp hk₁) hk₂]
      exact ((h₂ ⟨k.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE _
    · rw [gates_sup_ge C₁ C₂ k (Nat.not_lt.mp hk₂)]; exact Gate.isMonotone_sup _ _

/-- Input variable relabeling `Circuit.mapInput` preserves and reflects circuit monotonicity. -/
@[grind =] lemma isMonotone_mapInput (f : α → β) (C : Circuit α) :
    (C.mapInput f).IsMonotone ↔ C.IsMonotone := by
  simp only [isMonotone_iff, gates_mapInput, Gate.isMonotone_mapInput]
  exact ⟨fun h k ↦ h (k.cast (size_mapInput f C).symm), fun h k ↦ h (k.cast (size_mapInput f C))⟩

/-- Input variable relabeling `Circuit.mapInput` preserves circuit monotonicity. -/
lemma IsMonotone.mapInput {C : Circuit α} (hC : C.IsMonotone) (f : α → β) :
    (C.mapInput f).IsMonotone := (isMonotone_mapInput f C).mpr hC

/-- Monotone-safe size padding `Circuit.padToSize` preserves and reflects circuit monotonicity. -/
@[grind =] lemma isMonotone_padToSize (C : Circuit α) {s : ℕ} (hs : C.size ≤ s) :
    (C.padToSize hs).IsMonotone ↔ C.IsMonotone := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hk : k.val < (C.padToSize hs).size := by
      rw [size_padToSize]; exact Nat.lt_of_lt_of_le k.isLt hs
    have hg := h ⟨k.val, hk⟩; rwa [gates_padToSize_lt C hs ⟨k.val, hk⟩ k.isLt] at hg
  · by_cases hk : k.val < C.size
    · rw [gates_padToSize_lt C hs k hk]; exact h ⟨k.val, hk⟩
    · rw [gates_padToSize_ge C hs k (Nat.not_lt.mp hk)]; exact Gate.isMonotone_inf _ _

/-- Dummy-gate size padding `Circuit.padToSize` preserves circuit monotonicity. -/
lemma IsMonotone.padToSize {C : Circuit α} (hC : C.IsMonotone) {s : ℕ} (hs : C.size ≤ s) :
    (C.padToSize hs).IsMonotone := (isMonotone_padToSize C hs).mpr hC
end MonotoneAndComplCount

section LatticeEvaluation
variable {α L : Type*} [Lattice L] [BoundedOrder L]
/-- Value computed at internal gate $k$ of circuit $C$ in a bounded lattice $L$. -/
def latticeGateVal (C : Circuit α) (v : α → L) (k : Fin C.size) : L :=
  (C.gates k).latticeEvalVal v
    (fun j : Fin k.val ↦ C.latticeGateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val

/-- Explicit unfolding equation for `Circuit.latticeGateVal` in terms of `Gate.latticeEvalVal`. -/
lemma latticeGateVal_eq (C : Circuit α) (v : α → L) (k : Fin C.size) :
    C.latticeGateVal v k = (C.gates k).latticeEvalVal v
      (fun j : Fin k.val ↦ C.latticeGateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  rw [latticeGateVal]

/-- Prefix-agreement invariance of `Circuit.latticeGateVal` on shared initial gate segments. -/
lemma latticeGateVal_congr_prefix {C₁ C₂ : Circuit α} {m : ℕ} (hm₁ : m ≤ C₁.size)
    (hm₂ : m ≤ C₂.size) (hg : ∀ (i : ℕ) (hi : i < m),
      C₁.gates ⟨i, Nat.lt_of_lt_of_le hi hm₁⟩ = C₂.gates ⟨i, Nat.lt_of_lt_of_le hi hm₂⟩)
    (v : α → L) (k : ℕ) (hk : k < m) : C₁.latticeGateVal v ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩ =
      C₂.latticeGateVal v ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩ := by
  induction k using Nat.strongRecOn with | ind n ih =>
    rw [latticeGateVal_eq, latticeGateVal_eq, hg n hk]
    congr 1; ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

/-- Bounded-lattice value carried by a stage-$k$ wire $w$ ($k \le C.\mathrm{size}$) in $C$. -/
def latticeWireVal (C : Circuit α) (v : α → L) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) : L :=
  w.evalVal v (fun j : Fin k ↦ C.latticeGateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Definitional unfolding of `Circuit.latticeWireVal`. -/
lemma latticeWireVal_def (C : Circuit α) (v : α → L) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    C.latticeWireVal v hk w =
      w.evalVal v (fun j : Fin k ↦ C.latticeGateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := rfl

/-- Constant `false` wire evaluates to $\bot$ under bounded-lattice wire evaluation. -/
@[simp, grind =] lemma latticeWireVal_const_false (C : Circuit α) (v : α → L) {k : ℕ}
    (hk : k ≤ C.size) : C.latticeWireVal v hk (.const false) = ⊥ := rfl

/-- Constant `true` wire evaluates to $\top$ under bounded-lattice wire evaluation. -/
@[simp, grind =] lemma latticeWireVal_const_true (C : Circuit α) (v : α → L) {k : ℕ}
    (hk : k ≤ C.size) : C.latticeWireVal v hk (.const true) = ⊤ := rfl

/-- Input wire `.input x` evaluates to `v x` under bounded-lattice wire evaluation. -/
@[simp, grind =] lemma latticeWireVal_input (C : Circuit α) (v : α → L) {k : ℕ}
    (hk : k ≤ C.size) (x : α) : C.latticeWireVal v hk (.input x) = v x := rfl

/-- Internal gate wire `.gate j` evaluates to `C.latticeGateVal` at $j$. -/
@[simp, grind =] lemma latticeWireVal_gate (C : Circuit α) (v : α → L) {k : ℕ}
    (hk : k ≤ C.size) (j : Fin k) : C.latticeWireVal v hk (.gate j) =
      C.latticeGateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := rfl

/-- Stage inclusion `Wire.castLE` preserves bounded-lattice wire evaluation. -/
@[simp, grind =] lemma latticeWireVal_castLE (C : Circuit α) (v : α → L) {k m : ℕ} (hkm : k ≤ m)
    (hm : m ≤ C.size) (w : Wire α k) :
    C.latticeWireVal v hm (w.castLE hkm) = C.latticeWireVal v (le_trans hkm hm) w := by
  simp [latticeWireVal]

/-- Bounded-lattice output value computed by circuit $C$ at valuation $v : \alpha \to L$. -/
def latticeEval (C : Circuit α) (v : α → L) : L := C.latticeWireVal v le_rfl C.output

/-- Definitional unfolding of `Circuit.latticeEval` in terms of `Circuit.latticeWireVal`. -/
lemma latticeEval_def (C : Circuit α) (v : α → L) :
    C.latticeEval v = C.latticeWireVal v le_rfl C.output := rfl

/-- Pointwise monotonicity of bounded-lattice gate evaluation over any bounded lattice $L$. -/
lemma monotone_latticeGateVal (C : Circuit α) (k : Fin C.size) :
    Monotone (fun v : α → L ↦ C.latticeGateVal v k) := by
  intro u v huv; dsimp only
  induction hn : k.val using Nat.strongRecOn generalizing k with | ind n ih =>
    subst hn; rw [latticeGateVal_eq, latticeGateVal_eq]
    exact Gate.latticeEvalVal_mono huv
      (fun j ↦ ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl) (C.gates k)

/-- Pointwise monotonicity of bounded-lattice wire evaluation over any bounded lattice $L$. -/
lemma monotone_latticeWireVal (C : Circuit α) {k : ℕ} (hk : k ≤ C.size) (w : Wire α k) :
    Monotone (fun v : α → L ↦ C.latticeWireVal v hk w) := by
  intro u v huv; dsimp only; rw [latticeWireVal_def, latticeWireVal_def]
  exact Wire.evalVal_mono huv
    (fun j ↦ C.monotone_latticeGateVal ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ huv) w

/-- Pointwise monotonicity of bounded-lattice circuit evaluation `C.latticeEval` over $L$. -/
theorem monotone_latticeEval (C : Circuit α) : Monotone (C.latticeEval : (α → L) → L) :=
  C.monotone_latticeWireVal le_rfl C.output
end LatticeEvaluation

section BooleanAgreement
variable {α B : Type*} [BooleanAlgebra B]
/-- Over any Boolean algebra $B$, bounded-lattice and Boolean gate evaluation agree on monotone
circuits. -/
lemma IsMonotone.latticeGateVal_eq_gateVal {C : Circuit α} (hC : C.IsMonotone) (v : α → B)
    (k : Fin C.size) : C.latticeGateVal v k = C.gateVal v k := by
  induction hn : k.val using Nat.strongRecOn generalizing k with | ind n ih =>
    subst hn; rw [latticeGateVal_eq, gateVal_eq, (hC k).latticeEvalVal_eq_evalVal]
    congr 1; ext j; exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- Over any Boolean algebra $B$, bounded-lattice and Boolean wire evaluation agree on monotone
circuits. -/
lemma IsMonotone.latticeWireVal_eq_wireVal {C : Circuit α} (hC : C.IsMonotone) (v : α → B) {k : ℕ}
    (hk : k ≤ C.size) (w : Wire α k) : C.latticeWireVal v hk w = C.wireVal v hk w := by
  rw [latticeWireVal_def, wireVal_def]; congr 1; ext j
  exact hC.latticeGateVal_eq_gateVal v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩

/-- Over any Boolean algebra $B$, bounded-lattice evaluation of a monotone circuit $C$ coincides
with standard Boolean-algebra circuit evaluation. -/
lemma IsMonotone.latticeEval_eq_eval {C : Circuit α} (hC : C.IsMonotone) (v : α → B) :
    C.latticeEval v = C.eval v := hC.latticeWireVal_eq_wireVal v le_rfl C.output

/-- Over any Boolean algebra $B$, every monotone circuit computes a pointwise monotone operator. -/
theorem IsMonotone.monotone_eval {C : Circuit α} (hC : C.IsMonotone) :
    Monotone (C.eval : (α → B) → B) := fun _ _ huv ↦ by
  rw [← hC.latticeEval_eq_eval, ← hC.latticeEval_eq_eval]; exact C.monotone_latticeEval huv
end BooleanAgreement
end Circuit

/-! ### Monotone Computability, Size Complexity, and Post's Characterization -/

section MonotoneComplexity
variable {α B : Type*} [BooleanAlgebra B]
/-- An operator $f : (\alpha \to B) \to B$ over a Boolean algebra $B$ is computable by a monotone
circuit if some monotone circuit $C$ over $\alpha$ computes $f$. -/
def ComputableByMonotone (f : (α → B) → B) : Prop := ∃ C : Circuit α, C.IsMonotone ∧ C.Computes f

/-- Definitional unfolding of `ComputableByMonotone`. -/
lemma computableByMonotone_def (f : (α → B) → B) :
    ComputableByMonotone f = ∃ C : Circuit α, C.IsMonotone ∧ C.Computes f := rfl

/-- Equivalence unfolding `ComputableByMonotone` to existence of a computing monotone circuit. -/
@[simp, grind =] lemma computableByMonotone_iff {f : (α → B) → B} :
    ComputableByMonotone f ↔ ∃ C : Circuit α, C.IsMonotone ∧ C.Computes f := Iff.rfl

/-- Every operator computable by a monotone circuit over a Boolean algebra is monotone. -/
lemma ComputableByMonotone.monotone {f : (α → B) → B} (hf : ComputableByMonotone f) :
    Monotone f := by
  rcases hf with ⟨C, hmono, hcomp⟩; intro u v huv
  rw [Circuit.computes_iff] at hcomp; rw [← hcomp u, ← hcomp v]; exact hmono.monotone_eval huv

/-- An operator $f : (\alpha \to B) \to B$ has monotone circuit size at most $s \in \mathbb{N}$ if
some monotone circuit of gate size at most $s$ computes $f$. -/
def HasMonotoneCircuitSize (f : (α → B) → B) (s : ℕ) : Prop :=
  ∃ C : Circuit α, C.IsMonotone ∧ C.size ≤ s ∧ C.Computes f

/-- Definitional unfolding of `HasMonotoneCircuitSize`. -/
lemma hasMonotoneCircuitSize_def (f : (α → B) → B) (s : ℕ) :
    HasMonotoneCircuitSize f s = ∃ C : Circuit α, C.IsMonotone ∧ C.size ≤ s ∧ C.Computes f := rfl

/-- Equivalence unfolding `HasMonotoneCircuitSize` via a size-bounded monotone circuit. -/
@[simp, grind =] lemma hasMonotoneCircuitSize_iff {f : (α → B) → B} {s : ℕ} :
    HasMonotoneCircuitSize f s ↔ ∃ C : Circuit α, C.IsMonotone ∧ C.size ≤ s ∧ C.Computes f :=
  Iff.rfl

/-- Upward monotonicity of `HasMonotoneCircuitSize` in the gate-size bound $s \le t$. -/
lemma HasMonotoneCircuitSize.mono {f : (α → B) → B} {s t : ℕ} (h : HasMonotoneCircuitSize f s)
    (hst : s ≤ t) : HasMonotoneCircuitSize f t := by
  rcases h with ⟨C, hmono, hs, hcomp⟩; exact ⟨C, hmono, le_trans hs hst, hcomp⟩

/-- Any function with bounded monotone circuit size is computable by a monotone circuit. -/
lemma HasMonotoneCircuitSize.computableByMonotone {f : (α → B) → B} {s : ℕ}
    (h : HasMonotoneCircuitSize f s) : ComputableByMonotone f := by
  rcases h with ⟨C, hmono, _, hcomp⟩; exact ⟨C, hmono, hcomp⟩

/-- Any function with monotone circuit size at most $s$ has De Morgan circuit size at most $s$. -/
lemma HasMonotoneCircuitSize.hasCircuitSize {f : (α → B) → B} {s : ℕ}
    (h : HasMonotoneCircuitSize f s) : HasCircuitSize f s := by
  rcases h with ⟨C, _, hs, hcomp⟩; exact hasCircuitSize_iff.mpr ⟨C, hs, hcomp⟩

/-- An operator $f : (\alpha \to B) \to B$ has monotone circuit size at most $s$ if and only if it
is computed by a monotone circuit of exact gate size $s$. -/
theorem hasMonotoneCircuitSize_iff_exists_size_eq {f : (α → B) → B} {s : ℕ} :
    HasMonotoneCircuitSize f s ↔ ∃ C : Circuit α, C.IsMonotone ∧ C.size = s ∧ C.Computes f := by
  refine ⟨?_, fun ⟨C, hmono, hsz, hcomp⟩ ↦ ⟨C, hmono, hsz.le, hcomp⟩⟩
  rintro ⟨C, hmono, hs, hcomp⟩
  refine ⟨C.padToSize hs, hmono.padToSize hs, C.size_padToSize hs, ?_⟩
  rw [Circuit.computes_iff] at hcomp ⊢; exact fun v ↦ (C.eval_padToSize hs v).trans (hcomp v)
end MonotoneComplexity

section PostCharacterization
private def monotoneListInf {α : Type*} : List (Circuit α) → Circuit α
  | [] => Circuit.const true | c :: cs => c.inf (monotoneListInf cs)

private lemma monotoneListInf_isMonotone {α : Type*} {l : List (Circuit α)}
    (hl : ∀ c ∈ l, c.IsMonotone) : (monotoneListInf l).IsMonotone := by
  induction l with | nil => exact Circuit.isMonotone_const true | cons c cs ih =>
    exact (hl c List.mem_cons_self).inf (ih (fun d hd ↦ hl d (List.mem_cons_of_mem c hd)))

private lemma eval_monotoneListInf_eq_true {α : Type*} (l : List (Circuit α)) (v : α → Bool) :
    (monotoneListInf l).eval v = true ↔ ∀ c ∈ l, c.eval v = true := by
  induction l with | nil => simp [monotoneListInf] | cons c cs ih =>
    simp only [monotoneListInf, Circuit.eval_inf, Bool.inf_eq_band, Bool.and_eq_true, ih,
      List.mem_cons, forall_eq_or_imp]

private def monotoneListSup {α : Type*} : List (Circuit α) → Circuit α
  | [] => Circuit.const false | c :: cs => c.sup (monotoneListSup cs)

private lemma monotoneListSup_isMonotone {α : Type*} {l : List (Circuit α)}
    (hl : ∀ c ∈ l, c.IsMonotone) : (monotoneListSup l).IsMonotone := by
  induction l with | nil => exact Circuit.isMonotone_const false | cons c cs ih =>
    exact (hl c List.mem_cons_self).sup (ih (fun d hd ↦ hl d (List.mem_cons_of_mem c hd)))

private lemma eval_monotoneListSup_eq_true {α : Type*} (l : List (Circuit α)) (v : α → Bool) :
    (monotoneListSup l).eval v = true ↔ ∃ c ∈ l, c.eval v = true := by
  induction l with | nil => simp [monotoneListSup] | cons c cs ih =>
    simp only [monotoneListSup, Circuit.eval_sup, Bool.sup_eq_bor, Bool.or_eq_true, ih,
      List.mem_cons, exists_eq_or_imp]

/-- Post's monotone circuit expressiveness characterization on finite Boolean cubes: for a finite
variable type $\alpha$, a Boolean function $f : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$ is
computable by a monotone circuit if and only if $f$ is pointwise monotone. -/
theorem computableByMonotone_iff_monotone {α : Type*} [Finite α] {f : (α → Bool) → Bool} :
    ComputableByMonotone f ↔ Monotone f := by
  refine ⟨ComputableByMonotone.monotone, fun hf ↦ ?_⟩
  classical
  cases nonempty_fintype α
  let minterm (a : α → Bool) : Circuit α :=
    monotoneListInf (((Finset.univ.filter (fun x ↦ a x = true)).toList).map Circuit.var)
  have hmin_mono : ∀ a : α → Bool, (minterm a).IsMonotone := fun a ↦
    monotoneListInf_isMonotone (fun _ hc ↦ by
      rcases List.mem_map.mp hc with ⟨x, _, rfl⟩; exact Circuit.isMonotone_var x)
  have hmin_eval : ∀ (a v : α → Bool), (minterm a).eval v = true ↔ a ≤ v := by
    intro a v; rw [eval_monotoneListInf_eq_true]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h x ↦ ?_, ?_⟩
    · cases ha : a x with
      | false => exact Bool.false_le _
      | true => have hvx := h (Circuit.var x) ⟨x, ha, rfl⟩; rw [Circuit.eval_var] at hvx; rw [hvx]
    · rintro hav _ ⟨x, hax, rfl⟩; rw [Circuit.eval_var]
      have hx := hav x; rw [hax] at hx; exact eq_top_iff.mpr hx
  let accepts : List (α → Bool) := (Finset.univ.filter (fun a ↦ f a = true)).toList
  refine ⟨monotoneListSup (accepts.map minterm), monotoneListSup_isMonotone (fun _ hc ↦ by
    rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; exact hmin_mono a), Circuit.computes_iff.mpr ?_⟩
  intro v; apply Bool.eq_iff_iff.mpr; rw [eval_monotoneListSup_eq_true]
  simp only [accepts, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and]
  refine ⟨?_, fun hfv ↦ ⟨minterm v, ⟨v, hfv, rfl⟩, (hmin_eval v v).mpr le_rfl⟩⟩
  rintro ⟨_, ⟨a, hfa, rfl⟩, heval⟩
  have hfv : f a ≤ f v := hf ((hmin_eval a v).mp heval)
  rw [hfa] at hfv; exact eq_top_iff.mpr hfv

/-- Unary Boolean negation `fun v : Fin 1 → Bool ↦ !(v 0)` is not computable by any monotone
circuit. -/
theorem not_computableByMonotone_not :
    ¬ ComputableByMonotone (fun v : Fin 1 → Bool ↦ !(v 0)) := fun h ↦
  absurd (h.monotone (a := fun _ ↦ false) (b := fun _ ↦ true) (fun _ ↦ Bool.false_le _) :
    (!(false) : Bool) ≤ !(true)) (by decide)

/-- Two-input Boolean parity `fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)` is not computable by any
monotone circuit. -/
theorem not_computableByMonotone_xor :
    ¬ ComputableByMonotone (fun v : Fin 2 → Bool ↦ bne (v 0) (v 1)) := fun h ↦
  absurd (h.monotone (a := fun i ↦ i == 0) (b := fun _ ↦ true) (fun _ ↦ Bool.le_true _) :
    bne ((0 : Fin 2) == 0) ((1 : Fin 2) == 0) ≤ bne true true) (by decide)

/-- The explicit $4$-gate parity circuit `xorCircuit` is not monotone. -/
lemma not_isMonotone_xorCircuit : ¬ xorCircuit.IsMonotone :=
  fun h ↦ not_computableByMonotone_xor ⟨xorCircuit, h, computes_xorCircuit⟩

/-- Positive and negative non-vacuity witnesses for `Circuit.IsMonotone` on `Circuit (Fin 2)`. -/
theorem exists_isMonotone_and_not_isMonotone :
    (∃ C : Circuit (Fin 2), C.IsMonotone) ∧ (∃ C : Circuit (Fin 2), ¬ C.IsMonotone) :=
  ⟨⟨(Circuit.var 0).inf (Circuit.var 1), (Circuit.isMonotone_var 0).inf (Circuit.isMonotone_var 1)⟩,
    ⟨xorCircuit, not_isMonotone_xorCircuit⟩⟩

/-- Positive and negative non-vacuity witnesses for `ComputableByMonotone` on `Fin 2 → Bool`. -/
theorem exists_computableByMonotone_and_not_computableByMonotone :
    (∃ f : (Fin 2 → Bool) → Bool, ComputableByMonotone f) ∧
      (∃ f : (Fin 2 → Bool) → Bool, ¬ ComputableByMonotone f) :=
  ⟨⟨fun v ↦ v 0 && v 1, (Circuit.var 0).inf (Circuit.var 1),
      (Circuit.isMonotone_var 0).inf (Circuit.isMonotone_var 1),
      Circuit.computes_iff.mpr (fun _ ↦ by simp)⟩,
    ⟨fun v ↦ bne (v 0) (v 1), not_computableByMonotone_xor⟩⟩

/-- Positive and negative non-vacuity witnesses for `HasMonotoneCircuitSize` on `Fin 2 → Bool`. -/
theorem exists_hasMonotoneCircuitSize_and_not_hasMonotoneCircuitSize :
    (∃ f : (Fin 2 → Bool) → Bool, HasMonotoneCircuitSize f 1) ∧
      (∃ f : (Fin 2 → Bool) → Bool, ¬ HasMonotoneCircuitSize f 1) :=
  ⟨⟨fun v ↦ v 0 && v 1, (Circuit.var 0).inf (Circuit.var 1),
      (Circuit.isMonotone_var 0).inf (Circuit.isMonotone_var 1), by simp,
      Circuit.computes_iff.mpr (fun _ ↦ by simp)⟩,
    ⟨fun v ↦ bne (v 0) (v 1), fun h ↦ not_computableByMonotone_xor h.computableByMonotone⟩⟩
end PostCharacterization

/-! ### Hamming Weight, Threshold Functions, and Berkowitz Slice Functions -/

section SliceFunctions
variable {α : Type*} [Fintype α]
/-- Hamming weight $|x|_1$ of $x : \alpha \to \mathrm{Bool}$, counting coordinates with
$x(i) = \mathrm{true}$. -/
def hammingWeight (x : α → Bool) : ℕ := (Finset.univ.filter (fun i ↦ x i = true)).card

/-- Definitional unfolding of `hammingWeight`. -/
lemma hammingWeight_def (x : α → Bool) :
    hammingWeight x = (Finset.univ.filter (fun i ↦ x i = true)).card := rfl

/-- The all-`false` assignment has Hamming weight $0$. -/
@[simp, grind =] lemma hammingWeight_const_false :
    hammingWeight (fun _ : α ↦ false) = 0 := by simp [hammingWeight]

/-- The all-`true` assignment has Hamming weight $|\alpha|$. -/
@[simp, grind =] lemma hammingWeight_const_true :
    hammingWeight (fun _ : α ↦ true) = Fintype.card α := by simp [hammingWeight]

/-- The Hamming weight of any assignment on $\alpha$ is at most $|\alpha|$. -/
lemma hammingWeight_le_card (x : α → Bool) : hammingWeight x ≤ Fintype.card α :=
  Finset.card_filter_le _ _

/-- The $k$-th Boolean threshold function $T_k : (\alpha \to \mathrm{Bool}) \to \mathrm{Bool}$,
outputting `true` iff $k \le |x|_1$. -/
def thresholdFunc (k : ℕ) (x : α → Bool) : Bool := decide (k ≤ hammingWeight x)

/-- Definitional unfolding of `thresholdFunc`. -/
lemma thresholdFunc_def (k : ℕ) (x : α → Bool) :
    thresholdFunc k x = decide (k ≤ hammingWeight x) := rfl

/-- `thresholdFunc k x = true` if and only if $k \le |x|_1$. -/
@[simp, grind =] lemma thresholdFunc_eq_true_iff {k : ℕ} {x : α → Bool} :
    thresholdFunc k x = true ↔ k ≤ hammingWeight x := decide_eq_true_iff

/-- `thresholdFunc k x = false` if and only if $|x|_1 < k$. -/
@[simp, grind =] lemma thresholdFunc_eq_false_iff {k : ℕ} {x : α → Bool} :
    thresholdFunc k x = false ↔ hammingWeight x < k := by
  rw [thresholdFunc, decide_eq_false_iff_not, not_le]

/-- The $0$-th threshold function is identically `true`. -/
@[simp, grind =] lemma thresholdFunc_zero (x : α → Bool) : thresholdFunc 0 x = true := by
  simp [thresholdFunc]

/-- When $k > |\alpha|$, the $k$-th threshold function is identically `false`. -/
lemma thresholdFunc_eq_false_of_card_lt {k : ℕ} (hk : Fintype.card α < k) (x : α → Bool) :
    thresholdFunc k x = false :=
  thresholdFunc_eq_false_iff.mpr (lt_of_le_of_lt (hammingWeight_le_card x) hk)

/-- The $k$-th Berkowitz slice function $\mathrm{slice}_k(f)$, equal to `false` when $|x|_1 < k$,
`true` when $k < |x|_1$, and $f(x)$ when $|x|_1 = k$. -/
def sliceFunc (f : (α → Bool) → Bool) (k : ℕ) (x : α → Bool) : Bool :=
  if hammingWeight x < k then false else if k < hammingWeight x then true else f x

/-- Definitional unfolding of `sliceFunc`. -/
lemma sliceFunc_def (f : (α → Bool) → Bool) (k : ℕ) (x : α → Bool) : sliceFunc f k x =
      if hammingWeight x < k then false else if k < hammingWeight x then true else f x := rfl

/-- Below the $k$-th slice ($|x|_1 < k$), `sliceFunc f k x` evaluates to `false`. -/
@[simp, grind =] lemma sliceFunc_of_lt (f : (α → Bool) → Bool) {k : ℕ} {x : α → Bool}
    (h : hammingWeight x < k) : sliceFunc f k x = false := by simp only [sliceFunc, h, ↓reduceIte]

/-- Above the $k$-th slice ($k < |x|_1$), `sliceFunc f k x` evaluates to `true`. -/
@[simp, grind =] lemma sliceFunc_of_gt (f : (α → Bool) → Bool) {k : ℕ} {x : α → Bool}
    (h : k < hammingWeight x) : sliceFunc f k x = true := by
  simp only [sliceFunc, show ¬ hammingWeight x < k by omega, h, ↓reduceIte]

/-- On the $k$-th slice ($|x|_1 = k$), `sliceFunc f k x` agrees with `f x`. -/
@[simp, grind =] lemma sliceFunc_of_eq (f : (α → Bool) → Bool) {k : ℕ} {x : α → Bool}
    (h : hammingWeight x = k) : sliceFunc f k x = f x := by
  simp only [sliceFunc, h, lt_irrefl, ↓reduceIte]

/-- Hamming weight is order-preserving on the finite Boolean cube $\alpha \to \mathrm{Bool}$. -/
theorem hammingWeight_mono : Monotone (hammingWeight : (α → Bool) → ℕ) :=
  fun _ y hxy ↦ Finset.card_le_card (fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, eq_top_iff.mpr (hi.2.symm.le.trans (hxy i))⟩)

/-- Hamming weight is strictly order-preserving on $\alpha \to \mathrm{Bool}$. -/
theorem hammingWeight_strictMono : StrictMono (hammingWeight : (α → Bool) → ℕ) := by
  intro x y hxy; apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, eq_top_iff.mpr (hi.2.symm.le.trans (hxy.le i))⟩, fun heq ↦ ?_⟩
  obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp hxy.ne; have hle := hxy.le i
  cases hxi : x i <;> cases hyi : y i
  · exact hi_ne (hxi.trans hyi.symm)
  · have hmem : i ∈ Finset.univ.filter (fun j ↦ x j = true) := heq ▸ by simp [hyi]
    simp [hxi] at hmem
  · rw [hxi, hyi] at hle; exact Bool.false_ne_true (eq_top_iff.mpr hle)
  · exact hi_ne (hxi.trans hyi.symm)

/-- Every threshold function $T_k$ is pointwise monotone on $\alpha \to \mathrm{Bool}$. -/
theorem monotone_thresholdFunc (k : ℕ) : Monotone (thresholdFunc k : (α → Bool) → Bool) := by
  intro x y hxy; cases hx : thresholdFunc k x with | false => exact Bool.false_le _ | true =>
    rw [thresholdFunc_eq_true_iff.mpr
      (le_trans (thresholdFunc_eq_true_iff.mp hx) (hammingWeight_mono hxy))]

/-- Every threshold function $T_k$ on a finite Boolean cube is computable by a monotone circuit. -/
theorem computableByMonotone_thresholdFunc (k : ℕ) :
    ComputableByMonotone (thresholdFunc k : (α → Bool) → Bool) :=
  computableByMonotone_iff_monotone.mpr (monotone_thresholdFunc k)

/-- Universal monotonicity of Berkowitz slice functions: for *every* Boolean function $f$ (monotone
or not) and every $k \in \mathbb{N}$, $\mathrm{slice}_k(f)$ is pointwise monotone. -/
theorem monotone_sliceFunc (f : (α → Bool) → Bool) (k : ℕ) : Monotone (sliceFunc f k) := by
  intro x y hxy; rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hw : hammingWeight x < hammingWeight y := hammingWeight_strictMono hlt
    by_cases hxk : hammingWeight x < k
    · rw [sliceFunc_of_lt f hxk]; exact Bool.false_le _
    · rw [sliceFunc_of_gt f (x := y) (by omega)]; exact Bool.le_true _

/-- Every Berkowitz slice function $\mathrm{slice}_k(f)$ is computable by a monotone circuit. -/
theorem computableByMonotone_sliceFunc (f : (α → Bool) → Bool) (k : ℕ) :
    ComputableByMonotone (sliceFunc f k) :=
  computableByMonotone_iff_monotone.mpr (monotone_sliceFunc f k)

/-- Exact slice-threshold reconstruction identity:
$f(x) = \bigvee_{k = 0}^{|\alpha|} (\mathrm{slice}_k(f)(x) \sqcap (T_{k + 1}(x))^c)$. -/
theorem eval_slice_threshold_reconstruction (f : (α → Bool) → Bool) (x : α → Bool) :
    f x = (Finset.range (Fintype.card α + 1)).sup
      (fun k ↦ sliceFunc f k x ⊓ (thresholdFunc (k + 1) x)ᶜ) := by
  let m := hammingWeight x
  have hm_mem : m ∈ Finset.range (Fintype.card α + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le_card x))
  apply le_antisymm
  · have hterm : f x = sliceFunc f m x ⊓ (thresholdFunc (m + 1) x)ᶜ := by
      rw [sliceFunc_of_eq f rfl, thresholdFunc_eq_false_iff.mpr (Nat.lt_succ_self m)]
      change f x = f x ⊓ true; simp
    rw [hterm]
    exact Finset.le_sup (f := fun k ↦ sliceFunc f k x ⊓ (thresholdFunc (k + 1) x)ᶜ) hm_mem
  · refine Finset.sup_le (fun k _ ↦ ?_); rcases lt_trichotomy k m with hlt | rfl | hgt
    · rw [thresholdFunc_eq_true_iff.mpr hlt]; change sliceFunc f k x ⊓ false ≤ f x; simp
    · exact inf_le_left.trans (sliceFunc_of_eq f rfl).le
    · rw [sliceFunc_of_lt f hgt]; change false ⊓ (thresholdFunc (k + 1) x)ᶜ ≤ f x; simp
end SliceFunctions
end BooleanCircuit
end

public section

namespace BooleanCircuit
/-! ### Straight-Line Segment Assembly, Shared Threshold Network, and Berkowitz Synthesis -/

section SegmentAssembly
variable {α B : Type*} [BooleanAlgebra B]
private abbrev monotoneWithOutput (C : Circuit α) (w : Wire α C.size) : Circuit α :=
  ⟨C.size, C.gates, w⟩

private lemma monotoneWithOutput_eval (C : Circuit α) (w : Wire α C.size) (v : α → B) :
    (monotoneWithOutput C w).eval v = C.wireVal v le_rfl w := by
  rw [Circuit.eval_def, Circuit.wireVal_def, Circuit.wireVal_def]
  change w.evalVal v _ = w.evalVal v _; congr 1; ext j
  exact Circuit.gateVal_congr_prefix (C₁ := monotoneWithOutput C w) (C₂ := C)
    le_rfl le_rfl (fun _ _ ↦ rfl) v j.val j.isLt

private abbrev monotoneAppendGate (C : Circuit α) (g : Gate α C.size) : Circuit α :=
  ⟨C.size + 1, fun i ↦ if hi : i.val < C.size then C.gates ⟨i.val, hi⟩
    else g.castLE (Nat.not_lt.mp hi), .gate (Fin.last C.size)⟩

private lemma monotoneAppendGate_gates_lt (C : Circuit α) (g : Gate α C.size)
    (i : Fin (C.size + 1)) (hi : i.val < C.size) :
    (monotoneAppendGate C g).gates i = C.gates ⟨i.val, hi⟩ := by
  simp only [monotoneAppendGate, hi, ↓reduceDIte]

private lemma monotoneAppendGate_gates_last (C : Circuit α) (g : Gate α C.size) :
    (monotoneAppendGate C g).gates (Fin.last C.size) = g := by
  simp only [monotoneAppendGate, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Gate.castLE_rfl]

private lemma monotoneAppendGate_isMonotone {C : Circuit α} {g : Gate α C.size}
    (hC : C.IsMonotone) (hg : g.IsMonotone) : (monotoneAppendGate C g).IsMonotone := fun i ↦ by
  by_cases hi : i.val < C.size
  · rw [monotoneAppendGate_gates_lt C g i hi]; exact hC ⟨i.val, hi⟩
  · simp only [monotoneAppendGate, hi, ↓reduceDIte]; exact hg.castLE _

private lemma monotoneAppendGate_complCount (C : Circuit α) (g : Gate α C.size) :
    (monotoneAppendGate C g).complCount = C.complCount + if g.IsMonotone then 0 else 1 := by
  rw [Circuit.complCount_def, Circuit.complCount_def, Finset.card_filter, Finset.card_filter]
  change (∑ k : Fin (C.size + 1), _) = (∑ k : Fin C.size, _) + _; rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [monotoneAppendGate_gates_lt C g k.castSucc k.isLt]; rfl
  · rw [monotoneAppendGate_gates_last]; by_cases hg : g.IsMonotone <;> simp [hg]

private lemma monotoneAppendGate_gateVal_lt (C : Circuit α) (g : Gate α C.size) (v : α → B)
    (j : ℕ) (hj : j < C.size) :
    (monotoneAppendGate C g).gateVal v ⟨j, Nat.lt_succ_of_lt hj⟩ = C.gateVal v ⟨j, hj⟩ :=
  Circuit.gateVal_congr_prefix (C₁ := monotoneAppendGate C g) (C₂ := C) (Nat.le_succ C.size) le_rfl
    (fun i hi ↦ monotoneAppendGate_gates_lt C g ⟨i, Nat.lt_succ_of_lt hi⟩ hi) v j hj

private lemma monotoneAppendGate_wireVal_prefix (C : Circuit α) (g : Gate α C.size) (v : α → B)
    {k : ℕ} (hk : k ≤ C.size) (hk' : k ≤ C.size + 1) (w : Wire α k) :
    (monotoneAppendGate C g).wireVal v hk' w = C.wireVal v hk w := by
  rw [Circuit.wireVal_def, Circuit.wireVal_def]; congr 1; ext j
  exact monotoneAppendGate_gateVal_lt C g v j.val (Nat.lt_of_lt_of_le j.isLt hk)

private lemma monotoneAppendGate_wireVal_last (C : Circuit α) (g : Gate α C.size) (v : α → B) :
    (monotoneAppendGate C g).wireVal v le_rfl (.gate (Fin.last C.size)) =
      g.evalVal v (fun j ↦ C.gateVal v j) := by
  rw [Circuit.wireVal_gate, Circuit.gateVal_eq]
  change ((monotoneAppendGate C g).gates (Fin.last C.size)).evalVal v _ = _
  rw [monotoneAppendGate_gates_last]; congr 1; ext j
  exact monotoneAppendGate_gateVal_lt C g v j.val j.isLt

private lemma monotoneAppendGate_last_inf (C : Circuit α) (w₁ w₂ : Wire α C.size) (v : α → B) :
    (monotoneAppendGate C (.inf w₁ w₂)).wireVal v le_rfl (.gate (Fin.last C.size)) =
      C.wireVal v le_rfl w₁ ⊓ C.wireVal v le_rfl w₂ := by
  rw [monotoneAppendGate_wireVal_last, Gate.evalVal_inf, ← Circuit.wireVal_def,
    ← Circuit.wireVal_def]

private lemma monotoneAppendGate_last_sup (C : Circuit α) (w₁ w₂ : Wire α C.size) (v : α → B) :
    (monotoneAppendGate C (.sup w₁ w₂)).wireVal v le_rfl (.gate (Fin.last C.size)) =
      C.wireVal v le_rfl w₁ ⊔ C.wireVal v le_rfl w₂ := by
  rw [monotoneAppendGate_wireVal_last, Gate.evalVal_sup, ← Circuit.wireVal_def,
    ← Circuit.wireVal_def]

private lemma monotoneAppendGate_last_compl (C : Circuit α) (w : Wire α C.size) (v : α → B) :
    (monotoneAppendGate C (.compl w)).wireVal v le_rfl (.gate (Fin.last C.size)) =
      (C.wireVal v le_rfl w)ᶜ := by
  rw [monotoneAppendGate_wireVal_last, Gate.evalVal_compl, ← Circuit.wireVal_def]

private abbrev monotoneConcat (C₁ C₂ : Circuit α) : Circuit α :=
  ⟨C₁.size + C₂.size, fun i ↦ if hi : i.val < C₁.size then C₁.gates ⟨i.val, hi⟩
    else ((C₂.gates ⟨i.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE
      (Nat.add_sub_of_le (Nat.not_lt.mp hi)).le, C₂.output.shiftGates C₁.size⟩

private lemma monotoneConcat_gates_lt (C₁ C₂ : Circuit α) (i : Fin (C₁.size + C₂.size))
    (hi : i.val < C₁.size) : (monotoneConcat C₁ C₂).gates i = C₁.gates ⟨i.val, hi⟩ := by
  simp only [monotoneConcat, hi, ↓reduceDIte]

private lemma monotoneConcat_gates_add (C₁ C₂ : Circuit α) (m : ℕ) (hm : m < C₂.size) :
    (monotoneConcat C₁ C₂).gates ⟨C₁.size + m, Nat.add_lt_add_left hm C₁.size⟩ =
      (C₂.gates ⟨m, hm⟩).shiftGates C₁.size := by
  simp only [monotoneConcat, show ¬ C₁.size + m < C₁.size by omega, ↓reduceDIte]
  generalize_proofs hp₁ hp₂; revert hp₁ hp₂
  rw [Nat.add_sub_cancel_left]; intro _ _; exact Gate.castLE_rfl _

private lemma monotoneConcat_isMonotone {C₁ C₂ : Circuit α} (h₁ : C₁.IsMonotone)
    (h₂ : C₂.IsMonotone) : (monotoneConcat C₁ C₂).IsMonotone := fun i ↦ by
  have hi_bound : i.val < C₁.size + C₂.size := i.isLt
  by_cases hi : i.val < C₁.size
  · rw [monotoneConcat_gates_lt C₁ C₂ i hi]; exact h₁ ⟨i.val, hi⟩
  · simp only [monotoneConcat, hi, ↓reduceDIte]
    exact ((h₂ ⟨i.val - C₁.size, by omega⟩).shiftGates C₁.size).castLE _

private lemma monotoneConcat_wireVal_left (C₁ C₂ : Circuit α) (v : α → B) (w : Wire α C₁.size) :
    (monotoneConcat C₁ C₂).wireVal v le_rfl (w.castLE (Nat.le_add_right C₁.size C₂.size)) =
      C₁.wireVal v le_rfl w := by
  rw [Circuit.wireVal_def, Wire.evalVal_castLE, Circuit.wireVal_def]; congr 1; ext j
  exact Circuit.gateVal_congr_prefix (C₁ := monotoneConcat C₁ C₂) (C₂ := C₁)
    (Nat.le_add_right C₁.size C₂.size) le_rfl
    (fun i hi ↦ monotoneConcat_gates_lt C₁ C₂ ⟨i, by omega⟩ hi) v j.val j.isLt

private lemma monotoneConcat_gateVal_right (C₁ C₂ : Circuit α) (v : α → B) (j : Fin C₂.size) :
    (monotoneConcat C₁ C₂).gateVal v ⟨C₁.size + j.val, Nat.add_lt_add_left j.isLt C₁.size⟩ =
      C₂.gateVal v j := by
  obtain ⟨m, hm⟩ := j; dsimp only
  induction m using Nat.strongRecOn with | ind r ih =>
    rw [Circuit.gateVal_eq, Circuit.gateVal_eq, monotoneConcat_gates_add C₁ C₂ r hm,
      Gate.evalVal_shiftGates]; congr 1; ext i; exact ih i.val i.isLt (Nat.lt_trans i.isLt hm)

private lemma monotoneConcat_wireVal_right (C₁ C₂ : Circuit α) (v : α → B) (w : Wire α C₂.size) :
    (monotoneConcat C₁ C₂).wireVal v le_rfl (w.shiftGates C₁.size) = C₂.wireVal v le_rfl w := by
  rw [Circuit.wireVal_def, Wire.evalVal_shiftGates, Circuit.wireVal_def]; congr 1; ext j
  exact monotoneConcat_gateVal_right C₁ C₂ v j
end SegmentAssembly

section ThresholdNetwork
private def monotonePrefixWeight {n : ℕ} (m : ℕ) (hm : m ≤ n) (x : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun i ↦ x (i.castLE hm) = true)).card

private lemma monotonePrefixWeight_zero {n : ℕ} (h0 : 0 ≤ n) (x : Fin n → Bool) :
    monotonePrefixWeight 0 h0 x = 0 := rfl

private lemma monotonePrefixWeight_succ {n : ℕ} (m : ℕ) (hm : m + 1 ≤ n) (x : Fin n → Bool) :
    monotonePrefixWeight (m + 1) hm x =
      monotonePrefixWeight m (Nat.le_of_succ_le hm) x + (if x ⟨m, hm⟩ then 1 else 0) := by
  simp only [monotonePrefixWeight, Finset.card_filter, Fin.sum_univ_castSucc]; rfl

private lemma monotonePrefixWeight_le {n : ℕ} (m : ℕ) (hm : m ≤ n) (x : Fin n → Bool) :
    monotonePrefixWeight m hm x ≤ m := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)

private lemma monotonePrefixWeight_self (n : ℕ) (x : Fin n → Bool) :
    monotonePrefixWeight n le_rfl x = hammingWeight x := rfl

private structure MonotoneThresholdInner (n m baseSize : ℕ) where
  (circuit : Circuit (Fin n)) (hle : baseSize ≤ circuit.size)
  (wires : Fin (m + 3) → Wire (Fin n) circuit.size)

private abbrev thresholdInnerC1 {n m : ℕ} (hm : m < n) {base : Circuit (Fin n)}
    (baseWires : Fin (m + 2) → Wire (Fin n) base.size) (j : ℕ) (hj : j + 1 ≤ m + 1)
    (p : MonotoneThresholdInner n m base.size) : Circuit (Fin n) :=
  monotoneAppendGate p.circuit (.inf (.input ⟨m, hm⟩) ((baseWires ⟨j, by omega⟩).castLE p.hle))

private abbrev thresholdInnerC2 {n m : ℕ} (hm : m < n) {base : Circuit (Fin n)}
    (baseWires : Fin (m + 2) → Wire (Fin n) base.size) (j : ℕ) (hj : j + 1 ≤ m + 1)
    (p : MonotoneThresholdInner n m base.size) : Circuit (Fin n) :=
  monotoneAppendGate (thresholdInnerC1 hm baseWires j hj p)
    (.sup ((baseWires ⟨j + 1, by omega⟩).castLE (Nat.le_succ_of_le p.hle))
      (.gate (Fin.last p.circuit.size)))

private def monotoneThresholdInnerLoop {n m : ℕ} (hm : m < n) (base : Circuit (Fin n))
    (baseWires : Fin (m + 2) → Wire (Fin n) base.size) :
    (j : ℕ) → j ≤ m + 1 → MonotoneThresholdInner n m base.size
  | 0, _ => ⟨base, le_rfl, fun k ↦ if k.val = 0 then .const true else .const false⟩
  | j + 1, hj =>
    let p := monotoneThresholdInnerLoop hm base baseWires j (Nat.le_of_succ_le hj)
    ⟨thresholdInnerC2 hm baseWires j hj p, Nat.le_succ_of_le (Nat.le_succ_of_le p.hle), fun k ↦
      if k.val = j + 1 then .gate (Fin.last (thresholdInnerC1 hm baseWires j hj p).size)
      else (p.wires k).castLE (Nat.le_succ_of_le (Nat.le_succ p.circuit.size))⟩

private lemma monotoneThresholdInnerLoop_spec {n m : ℕ} (hm : m < n) (base : Circuit (Fin n))
    (hbase : base.IsMonotone) (baseWires : Fin (m + 2) → Wire (Fin n) base.size) (j : ℕ)
    (hj : j ≤ m + 1) :
    let st := monotoneThresholdInnerLoop hm base baseWires j hj
    st.circuit.size = base.size + 2 * j ∧ st.circuit.IsMonotone ∧
      (∀ (x : Fin n → Bool) (h : base.size ≤ st.circuit.size) (w : Wire (Fin n) base.size),
        st.circuit.wireVal x h w = base.wireVal x le_rfl w) ∧
      (∀ x : Fin n → Bool,
        st.circuit.wireVal x le_rfl (st.wires ⟨0, by omega⟩) = true ∧
        st.circuit.wireVal x le_rfl (st.wires ⟨m + 2, by omega⟩) = false ∧
        ∀ (k : Fin (m + 3)) (_hk1 : 1 ≤ k.val) (_hkj : k.val ≤ j),
          st.circuit.wireVal x le_rfl (st.wires k) =
            (base.wireVal x le_rfl (baseWires ⟨k.val, by omega⟩) ⊔
              (x ⟨m, hm⟩ ⊓ base.wireVal x le_rfl (baseWires ⟨k.val - 1, by omega⟩)))) := by
  induction j with
  | zero =>
    dsimp only [monotoneThresholdInnerLoop]
    refine ⟨by omega, hbase, fun _ _ _ ↦ rfl, fun x ↦ ⟨rfl, ?_, fun _ hk1 hk0 ↦ by omega⟩⟩
    simp only [show m + 2 ≠ 0 by omega, ↓reduceIte]; rfl
  | succ j ih =>
    let prev := monotoneThresholdInnerLoop hm base baseWires j (Nat.le_of_succ_le hj)
    obtain ⟨hsize, hmono, hprefix, hvals⟩ :
        prev.circuit.size = base.size + 2 * j ∧ prev.circuit.IsMonotone ∧ _ ∧ _ :=
      ih (Nat.le_of_succ_le hj)
    let C₁ := thresholdInnerC1 hm baseWires j hj prev
    let C₂ := thresholdInnerC2 hm baseWires j hj prev
    dsimp only [monotoneThresholdInnerLoop]
    have hstep2 : ∀ (x : Fin n → Bool) {r : ℕ} (hr : r ≤ prev.circuit.size)
        (hr' : r ≤ prev.circuit.size + 1 + 1) (w : Wire (Fin n) r),
        C₂.wireVal x hr' w = prev.circuit.wireVal x hr w := fun x {_} hr hr' w ↦ by
      rw [monotoneAppendGate_wireVal_prefix C₁ _ x (Nat.le_succ_of_le hr) hr' w,
        monotoneAppendGate_wireVal_prefix prev.circuit _ x hr (Nat.le_succ_of_le hr) w]
    refine ⟨by change prev.circuit.size + 1 + 1 = _; omega,
      monotoneAppendGate_isMonotone (monotoneAppendGate_isMonotone hmono
        (Gate.isMonotone_inf _ _)) (Gate.isMonotone_sup _ _),
      fun x h w ↦ (hstep2 x prev.hle h w).trans (hprefix x prev.hle w), fun x ↦ ?_⟩
    obtain ⟨hv0, hvm2, hvk⟩ := hvals x
    refine ⟨?_, ?_, fun k hk1 hkj ↦ ?_⟩
    · simp only [show (0 : ℕ) ≠ j + 1 by omega, ↓reduceIte, Circuit.wireVal_castLE]
      exact (hstep2 x le_rfl _ _).trans hv0
    · simp only [show m + 2 ≠ j + 1 by omega, ↓reduceIte, Circuit.wireVal_castLE]
      exact (hstep2 x le_rfl _ _).trans hvm2
    · split_ifs with hkeq
      · rw [monotoneAppendGate_last_sup, Circuit.wireVal_castLE,
          monotoneAppendGate_wireVal_prefix prev.circuit _ x prev.hle _ _, hprefix,
          monotoneAppendGate_last_inf, Circuit.wireVal_input, Circuit.wireVal_castLE, hprefix]
        congr 2; · congr 1; ext; exact hkeq.symm
        · congr 2; ext; dsimp only; omega
      · rw [Circuit.wireVal_castLE, hstep2 x le_rfl _ _]; exact hvk k hk1 (by omega)

private structure MonotoneThresholdStage (n m : ℕ) where
  (circuit : Circuit (Fin n)) (wires : Fin (m + 2) → Wire (Fin n) circuit.size)

private def buildThresholdStage (n : ℕ) : (m : ℕ) → m ≤ n → MonotoneThresholdStage n m
  | 0, _ => ⟨Circuit.const false, fun k ↦ if k.val = 0 then .const true else .const false⟩
  | m + 1, hm =>
    let prev := buildThresholdStage n m (Nat.le_of_succ_le hm)
    let inner := monotoneThresholdInnerLoop hm prev.circuit prev.wires (m + 1) le_rfl
    ⟨inner.circuit, inner.wires⟩

private lemma buildThresholdStage_spec (n m : ℕ) (hm : m ≤ n) : let st := buildThresholdStage n m hm
    st.circuit.size = m * (m + 1) ∧ st.circuit.IsMonotone ∧
      ∀ (x : Fin n → Bool) (k : Fin (m + 2)),
        st.circuit.wireVal x le_rfl (st.wires k) =
          decide (k.val ≤ monotonePrefixWeight m hm x) := by
  induction m with
  | zero =>
    dsimp only [buildThresholdStage]
    refine ⟨rfl, Circuit.isMonotone_const false, fun x k ↦ ?_⟩
    rw [monotonePrefixWeight_zero]; split_ifs with hk0
    · simp only [hk0, le_refl, decide_true]; rfl
    · simp only [show ¬ k.val ≤ 0 by omega, decide_false]; rfl
  | succ m ih =>
    let prev := buildThresholdStage n m (Nat.le_of_succ_le hm)
    obtain ⟨hsize_m, hmono_m, hval_m⟩ :
        prev.circuit.size = m * (m + 1) ∧ prev.circuit.IsMonotone ∧ _ :=
      ih (Nat.le_of_succ_le hm)
    obtain ⟨hsize_in, hmono_in, _, hvals_in⟩ :=
      monotoneThresholdInnerLoop_spec hm prev.circuit hmono_m prev.wires (m + 1) le_rfl
    dsimp only [buildThresholdStage]
    refine ⟨by rw [hsize_in, hsize_m]; ring, hmono_in, fun x k ↦ ?_⟩
    obtain ⟨hv0, hvm2, hvk⟩ := hvals_in x
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hv0]; simp
    · by_cases hkm2 : k.val = m + 2
      · have hwt := monotonePrefixWeight_le (m + 1) hm x
        have hnot : ¬ m + 2 ≤ monotonePrefixWeight (m + 1) hm x := by omega
        rw [show k = ⟨m + 2, by omega⟩ from Fin.ext hkm2, hvm2]; exact (decide_eq_false hnot).symm
      · rw [hvk k (by omega) (by omega), hval_m x ⟨k.val, by omega⟩,
          hval_m x ⟨k.val - 1, by omega⟩, monotonePrefixWeight_succ m hm x]
        generalize monotonePrefixWeight m (Nat.le_of_succ_le hm) x = w
        dsimp only [Fin.val_mk]; cases x ⟨m, hm⟩ with
        | false => simp
        | true =>
          simp only [Bool.sup_eq_bor, Bool.inf_eq_band, Bool.true_and, ↓reduceIte,
            Bool.or_eq_decide, decide_eq_true_eq]
          exact decide_eq_decide.mpr ⟨by omega, by omega⟩

/-- Explicit dynamic-programming monotone straight-line circuit over `Fin n` of exact gate size
$n(n + 1)$ whose designated wires `thresholdWire n k` ($0 \le k \le n + 1$) simultaneously compute
all threshold functions $T_k^n$. -/
def thresholdNetwork (n : ℕ) : Circuit (Fin n) := (buildThresholdStage n n le_rfl).circuit

/-- Designated wire in `thresholdNetwork n` carrying the $k$-th threshold value $T_k^n(x)$ for each
$k \in \mathrm{Fin}\, (n + 2)$. -/
def thresholdWire (n : ℕ) (k : Fin (n + 2)) : Wire (Fin n) (thresholdNetwork n).size :=
  (buildThresholdStage n n le_rfl).wires k

/-- `thresholdNetwork n` has exact gate size $n(n + 1)$. -/
@[simp, grind =] theorem size_thresholdNetwork (n : ℕ) :
    (thresholdNetwork n).size = n * (n + 1) := (buildThresholdStage_spec n n le_rfl).1

/-- `thresholdNetwork n` is a monotone circuit (contains zero complement gates). -/
@[grind .] theorem isMonotone_thresholdNetwork (n : ℕ) :
    (thresholdNetwork n).IsMonotone := (buildThresholdStage_spec n n le_rfl).2.1

/-- Every designated wire `thresholdWire n k` ($0 \le k \le n + 1$) in `thresholdNetwork n`
evaluates on $x : \mathrm{Fin}\, n \to \mathrm{Bool}$ to `thresholdFunc k.val x`. -/
@[simp, grind =] theorem wireVal_thresholdWire (n : ℕ) (k : Fin (n + 2)) (x : Fin n → Bool) :
    (thresholdNetwork n).wireVal x le_rfl (thresholdWire n k) = thresholdFunc k.val x := by
  change (buildThresholdStage n n le_rfl).circuit.wireVal x le_rfl
    ((buildThresholdStage n n le_rfl).wires k) = _
  rw [thresholdFunc_def, ← monotonePrefixWeight_self]
  exact (buildThresholdStage_spec n n le_rfl).2.2 x k

/-- Every $n$-variable threshold function $T_k^n$ ($n, k \in \mathbb{N}$) has monotone circuit size
at most $n(n + 1)$. -/
theorem hasMonotoneCircuitSize_thresholdFunc (n k : ℕ) :
    HasMonotoneCircuitSize (thresholdFunc k : (Fin n → Bool) → Bool) (n * (n + 1)) := by
  by_cases hk : k < n + 2
  · refine ⟨monotoneWithOutput (thresholdNetwork n) (thresholdWire n ⟨k, hk⟩),
      isMonotone_thresholdNetwork n, (size_thresholdNetwork n).le,
      Circuit.computes_iff.mpr (fun x ↦ ?_)⟩
    rw [monotoneWithOutput_eval, wireVal_thresholdWire]
  · refine ⟨Circuit.const false, Circuit.isMonotone_const false, Nat.zero_le _,
      Circuit.computes_iff.mpr (fun x ↦ ?_)⟩
    rw [Circuit.eval_const_bool, thresholdFunc_eq_false_of_card_lt (by simp; omega) x]
end ThresholdNetwork

section BerkowitzSynthesis
private structure MonotoneSlicePack (n m : ℕ) where
  (circuit : Circuit (Fin n)) (wires : Fin m → Wire (Fin n) circuit.size)

private def packMonotoneCircuits {n : ℕ} :
    {m : ℕ} → (Fin m → Circuit (Fin n)) → MonotoneSlicePack n m
  | 0, _ => ⟨Circuit.const false, Fin.elim0⟩
  | m + 1, cs =>
    let prev := packMonotoneCircuits (fun i : Fin m ↦ cs i.castSucc)
    let lastC := cs (Fin.last m)
    ⟨monotoneConcat prev.circuit lastC,
      Fin.lastCases (lastC.output.shiftGates prev.circuit.size)
        (fun i ↦ (prev.wires i).castLE (Nat.le_add_right prev.circuit.size lastC.size))⟩

private lemma packMonotoneCircuits_spec {n m : ℕ} (cs : Fin m → Circuit (Fin n))
    (hmono : ∀ i, (cs i).IsMonotone) :
    let pk := packMonotoneCircuits cs
    pk.circuit.IsMonotone ∧ pk.circuit.size = (∑ i : Fin m, (cs i).size) ∧
      ∀ (i : Fin m) (x : Fin n → Bool),
        pk.circuit.wireVal x le_rfl (pk.wires i) = (cs i).eval x := by
  induction m with
  | zero => exact ⟨Circuit.isMonotone_const false, by simp [packMonotoneCircuits], fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨hmono_p, hsize_p, hval_p⟩ := ih (fun i ↦ cs i.castSucc) (fun i ↦ hmono i.castSucc)
    dsimp only [packMonotoneCircuits]
    refine ⟨monotoneConcat_isMonotone hmono_p (hmono (Fin.last m)), ?_, fun i x ↦ ?_⟩
    · rw [Fin.sum_univ_castSucc, ← hsize_p]
    · refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.lastCases_last]; rw [monotoneConcat_wireVal_right, ← Circuit.eval_def]
      · intro j; simp only [Fin.lastCases_castSucc]; rw [monotoneConcat_wireVal_left, hval_p j x]

private structure BerkowitzCombineState (n baseSize : ℕ) where
  (circuit : Circuit (Fin n)) (hle : baseSize ≤ circuit.size) (acc : Wire (Fin n) circuit.size)

private def berkowitzCombineLoop {n : ℕ} (M : Circuit (Fin n))
    (sliceWires : Fin (n + 1) → Wire (Fin n) M.size)
    (threshWires : Fin (n + 2) → Wire (Fin n) M.size) :
    (m : ℕ) → m ≤ n + 1 → BerkowitzCombineState n M.size
  | 0, _ => ⟨M, le_rfl, .const false⟩
  | m + 1, hm =>
    let prev := berkowitzCombineLoop M sliceWires threshWires m (Nat.le_of_succ_le hm)
    let C₁ := monotoneAppendGate prev.circuit
      (.compl ((threshWires ⟨m + 1, by omega⟩).castLE prev.hle))
    let C₂ := monotoneAppendGate C₁
      (.inf ((sliceWires ⟨m, hm⟩).castLE (Nat.le_succ_of_le prev.hle))
        (.gate (Fin.last prev.circuit.size)))
    let C₃ := monotoneAppendGate C₂
      (.sup (prev.acc.castLE (Nat.le_succ_of_le (Nat.le_succ prev.circuit.size)))
        (.gate (Fin.last C₁.size)))
    ⟨C₃, Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le prev.hle)),
      .gate (Fin.last C₂.size)⟩

private lemma berkowitzCombineLoop_spec {n : ℕ} (f : (Fin n → Bool) → Bool) (M : Circuit (Fin n))
    (hM_compl : M.complCount = 0) (sliceWires : Fin (n + 1) → Wire (Fin n) M.size)
    (threshWires : Fin (n + 2) → Wire (Fin n) M.size)
    (hslice : ∀ (k : Fin (n + 1)) (x : Fin n → Bool),
      M.wireVal x le_rfl (sliceWires k) = sliceFunc f k.val x)
    (hthresh : ∀ (k : Fin (n + 2)) (x : Fin n → Bool),
      M.wireVal x le_rfl (threshWires k) = thresholdFunc k.val x)
    (m : ℕ) (hm : m ≤ n + 1) :
    let st := berkowitzCombineLoop M sliceWires threshWires m hm
    st.circuit.size = M.size + 3 * m ∧ st.circuit.complCount = m ∧
      (∀ (x : Fin n → Bool) (h : M.size ≤ st.circuit.size) (w : Wire (Fin n) M.size),
        st.circuit.wireVal x h w = M.wireVal x le_rfl w) ∧
      (∀ x : Fin n → Bool, st.circuit.wireVal x le_rfl st.acc =
        (Finset.range m).sup (fun k ↦ sliceFunc f k x ⊓ (thresholdFunc (k + 1) x)ᶜ)) := by
  induction m with
  | zero => exact ⟨rfl, hM_compl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  | succ m ih =>
    let prev := berkowitzCombineLoop M sliceWires threshWires m (Nat.le_of_succ_le hm)
    obtain ⟨hsize, hcompl, hprefix, hacc⟩ :
        prev.circuit.size = M.size + 3 * m ∧ prev.circuit.complCount = m ∧ _ ∧ _ :=
      ih (Nat.le_of_succ_le hm)
    let C₁ := monotoneAppendGate prev.circuit
      (.compl ((threshWires ⟨m + 1, by omega⟩).castLE prev.hle))
    let C₂ := monotoneAppendGate C₁
      (.inf ((sliceWires ⟨m, hm⟩).castLE (Nat.le_succ_of_le prev.hle))
        (.gate (Fin.last prev.circuit.size)))
    let C₃ := monotoneAppendGate C₂
      (.sup (prev.acc.castLE (Nat.le_succ_of_le (Nat.le_succ prev.circuit.size)))
        (.gate (Fin.last C₁.size)))
    dsimp only [berkowitzCombineLoop]
    have hstep3 : ∀ (x : Fin n → Bool) {r : ℕ} (hr : r ≤ prev.circuit.size)
        (hr' : r ≤ prev.circuit.size + 1 + 1 + 1) (w : Wire (Fin n) r),
        C₃.wireVal x hr' w = prev.circuit.wireVal x hr w := fun x {_} hr hr' w ↦ by
      rw [monotoneAppendGate_wireVal_prefix C₂ _ x (Nat.le_succ_of_le (Nat.le_succ_of_le hr)) hr' w,
        monotoneAppendGate_wireVal_prefix C₁ _ x (Nat.le_succ_of_le hr) _ w,
        monotoneAppendGate_wireVal_prefix prev.circuit _ x hr _ w]
    refine ⟨by change prev.circuit.size + 1 + 1 + 1 = _; omega, ?_,
      fun x h w ↦ (hstep3 x prev.hle h w).trans (hprefix x prev.hle w), fun x ↦ ?_⟩
    · change C₃.complCount = m + 1
      rw [monotoneAppendGate_complCount, monotoneAppendGate_complCount,
        monotoneAppendGate_complCount, hcompl]; simp
    · rw [monotoneAppendGate_last_sup, Finset.range_add_one, Finset.sup_insert, sup_comm,
        Circuit.wireVal_castLE, monotoneAppendGate_wireVal_prefix C₁ _ x
          (Nat.le_succ prev.circuit.size) _ _,
        monotoneAppendGate_wireVal_prefix prev.circuit _ x le_rfl _ _, hacc,
        monotoneAppendGate_last_inf, Circuit.wireVal_castLE,
        monotoneAppendGate_wireVal_prefix prev.circuit _ x prev.hle _ _, hprefix, hslice,
        monotoneAppendGate_last_compl, Circuit.wireVal_castLE, hprefix,
        hthresh ⟨m + 1, by omega⟩ x]

/-- Berkowitz's $(n + 1)$-negation slice synthesis: if each slice function $\mathrm{slice}_k(f)$
($0 \le k \le n$) of $f : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to \mathrm{Bool}$ has monotone
circuit size at most $s_k$, then $f$ is computed by a straight-line De Morgan circuit over
$\mathrm{Fin}\, n$ using at most $n + 1$ complement gates and at most
$(\sum_{k = 0}^n s_k) + n(n + 1) + 3(n + 1)$ gates in total. -/
theorem exists_circuit_of_slice_monotoneCircuitSize {n : ℕ} (f : (Fin n → Bool) → Bool)
    (s : Fin (n + 1) → ℕ)
    (hs : ∀ k : Fin (n + 1), HasMonotoneCircuitSize (sliceFunc f k.val) (s k)) :
    ∃ C : Circuit (Fin n),
      C.Computes f ∧ C.complCount ≤ n + 1 ∧
        C.size ≤ (∑ k : Fin (n + 1), s k) + n * (n + 1) + 3 * (n + 1) := by
  classical
  choose cs hcs_mono hcs_size hcs_comp using hs
  let pk := packMonotoneCircuits cs
  obtain ⟨hpk_mono, hpk_size, hpk_val⟩ := packMonotoneCircuits_spec cs hcs_mono
  let M := monotoneConcat pk.circuit (thresholdNetwork n)
  have hM_compl : M.complCount = 0 := Circuit.complCount_eq_zero_iff.mpr
    (monotoneConcat_isMonotone hpk_mono (isMonotone_thresholdNetwork n))
  let sliceWires : Fin (n + 1) → Wire (Fin n) M.size :=
    fun k ↦ (pk.wires k).castLE (Nat.le_add_right pk.circuit.size (thresholdNetwork n).size)
  let threshWires : Fin (n + 2) → Wire (Fin n) M.size :=
    fun k ↦ (thresholdWire n k).shiftGates pk.circuit.size
  have hslice : ∀ (k : Fin (n + 1)) (x : Fin n → Bool),
      M.wireVal x le_rfl (sliceWires k) = sliceFunc f k.val x := fun k x ↦ by
    rw [monotoneConcat_wireVal_left, hpk_val k x]; exact Circuit.computes_iff.mp (hcs_comp k) x
  have hthresh : ∀ (k : Fin (n + 2)) (x : Fin n → Bool),
      M.wireVal x le_rfl (threshWires k) = thresholdFunc k.val x := fun k x ↦ by
    rw [monotoneConcat_wireVal_right, wireVal_thresholdWire]
  let st := berkowitzCombineLoop M sliceWires threshWires (n + 1) le_rfl
  obtain ⟨hst_size, hst_compl, _, hst_acc⟩ :
      st.circuit.size = M.size + 3 * (n + 1) ∧ st.circuit.complCount = n + 1 ∧ _ ∧ _ :=
    berkowitzCombineLoop_spec f M hM_compl sliceWires threshWires hslice hthresh (n + 1) le_rfl
  refine ⟨monotoneWithOutput st.circuit st.acc, Circuit.computes_iff.mpr (fun x ↦ ?_),
    hst_compl.le, ?_⟩
  · rw [monotoneWithOutput_eval, hst_acc x, eval_slice_threshold_reconstruction f x,
      Fintype.card_fin]
  · change st.circuit.size ≤ _
    have hM_size : M.size = pk.circuit.size + n * (n + 1) := by
      change pk.circuit.size + (thresholdNetwork n).size = _; rw [size_thresholdNetwork]
    have hsum_le : pk.circuit.size ≤ ∑ k : Fin (n + 1), s k := by
      rw [hpk_size]; exact Finset.sum_le_sum (fun k _ ↦ hcs_size k)
    rw [hst_size, hM_size]; omega
end BerkowitzSynthesis
end BooleanCircuit
end
