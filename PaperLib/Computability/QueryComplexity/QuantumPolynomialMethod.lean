/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Computability.QuantumQuery.DiscreteAdversary
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

import PaperLib.Computability.QuantumQuery.PhaseEstimation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantum Query Polynomial Method and Phase-Oracle Equivalence

This module develops the finite-dimensional unitary phase-oracle quantum query model, telescopic
operator-norm error bounds on sequential unitary compositions (`QuantumQuery.composeFin`), an
exact query-preserving phase-kickback equivalence between phase-oracle algorithms
(`QuantumQuery.PhaseQueryAlgorithm`) and standard $1$-bit Boolean XOR quantum query algorithms
(`QuantumQuery.IsBitQuery`), bridged Ambainis adversary and unstructured search lower bounds, the
Beals--Buhrman--Cleve--Mosca--de Wolf (BBCMW) polynomial method together with the exact
$\lceil n/2 \rceil$ query lower bound for $n$-bit parity, exact $1$-query algorithms for the
Deutsch--Jozsa and Bernstein--Vazirani promise problems, and unconditional non-degenerate
witnesses, proved from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace QuantumQuery

universe u v

open scoped InnerProductSpace

/-! ### Telescopic Operator-Norm Error on `QuantumQuery.composeFin` -/

section GateErrorTelescopic

/-- `composeFin` on `k + 1` unitary operators appends `U (Fin.last k)` after `composeFin k`. -/
@[simp] theorem composeFin_succ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (U : Fin (k + 1) → (H ≃ₗᵢ[ℂ] H)) : composeFin (k + 1) U =
      (composeFin k (fun i ↦ U i.castSucc)).trans (U (Fin.last k)) := rfl
/-- Telescopic subadditivity of operator-norm gate errors across a sequence of `m` unitaries. -/
theorem norm_composeFin_sub_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℕ) (U V : Fin m → (H ≃ₗᵢ[ℂ] H)) :
    ‖(composeFin m U : H →L[ℂ] H) - (composeFin m V : H →L[ℂ] H)‖ ≤
      ∑ i : Fin m, ‖(U i : H →L[ℂ] H) - (V i : H →L[ℂ] H)‖ := by
  induction m with | zero => simp [composeFin_zero] | succ k ih =>
    let U' (i : Fin k) := U i.castSucc; let V' (i : Fin k) := V i.castSucc
    let PU : H →L[ℂ] H := composeFin k U'; let PV : H →L[ℂ] H := composeFin k V'
    let A : H →L[ℂ] H := U (Fin.last k); let B : H →L[ℂ] H := V (Fin.last k)
    rw [show (composeFin (k + 1) U : H →L[ℂ] H) - (composeFin (k + 1) V : H →L[ℂ] H) =
      A.comp (PU - PV) + (A - B).comp PV by ext w; simp [A, B, PU, PV, U', V', sub_eq_add_neg]]
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp (U (Fin.last k)) (PU - PV),
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (A - B) (composeFin k V')]
    exact (add_le_add (ih U' V') le_rfl).trans_eq (Fin.sum_univ_castSucc
      fun i : Fin (k + 1) ↦ ‖(U i : H →L[ℂ] H) - (V i : H →L[ℂ] H)‖).symm
/-- Vector-application form of telescopic gate-error subadditivity for
`QuantumQuery.composeFin`. -/
theorem norm_composeFin_apply_sub_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℕ) (U V : Fin m → (H ≃ₗᵢ[ℂ] H)) (w : H) :
    ‖composeFin m U w - composeFin m V w‖ ≤
      (∑ i : Fin m, ‖(U i : H →L[ℂ] H) - (V i : H →L[ℂ] H)‖) * ‖w‖ :=
  (((composeFin m U : H →L[ℂ] H) - (composeFin m V : H →L[ℂ] H)).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (norm_composeFin_sub_le m U V) (norm_nonneg w))
end GateErrorTelescopic
/-! ### Phase-Oracle Model (`PhaseQueryAlgorithm`) -/
section PhaseOracleModel
section OracleOperators
variable {D : Type u} {W : Type v} [Fintype D] [Fintype W]
/-- The unitary phase-oracle operator associated to a Boolean string `x : D → Bool`. -/
def phaseOracle (x : D → Bool) :
    EuclideanSpace ℂ (Option D × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option D × W) := by
  classical
  exact phaseFlip fun b : Option D × W ↦ match b.1 with | none => False | some i => x i = true
/-- Pointwise coordinate formula for `phaseOracle`. -/
theorem phaseOracle_apply (x : D → Bool) (v : EuclideanSpace ℂ (Option D × W))
    (b : Option D × W) : (phaseOracle (W := W) x v).ofLp b =
      (match b.1 with | none => (1 : ℂ) | some i => if x i then (-1 : ℂ) else 1) * v.ofLp b := by
  unfold phaseOracle; rw [phaseFlip_apply]
  cases b.1 with | none => simp | some i => cases hx : x i <;> simp [hx]
/-- `phaseOracle` acts as the identity on workspace basis indices `(none, w)`. -/
@[simp] theorem phaseOracle_apply_none (x : D → Bool) (v : EuclideanSpace ℂ (Option D × W))
    (w : W) : (phaseOracle (W := W) x v).ofLp (none, w) = v.ofLp (none, w) := by
  simp [phaseOracle_apply]
/-- `phaseOracle` multiplies query basis indices `(some i, w)` by `(-1)^{x i}`. -/
@[simp] theorem phaseOracle_apply_some (x : D → Bool) (v : EuclideanSpace ℂ (Option D × W))
    (i : D) (w : W) : (phaseOracle (W := W) x v).ofLp (some i, w) =
      (if x i then (-1 : ℂ) else 1) * v.ofLp (some i, w) := by simp [phaseOracle_apply]
/-- `phaseOracle` is self-inverse (`symm = self`). -/
@[simp] theorem phaseOracle_symm (x : D → Bool) :
    (phaseOracle (W := W) x).symm = phaseOracle x := by ext v b; unfold phaseOracle; rfl
/-- Applying `phaseOracle x` twice returns the input vector. -/
@[simp] theorem phaseOracle_involutive (x : D → Bool) (v : EuclideanSpace ℂ (Option D × W)) :
    phaseOracle x (phaseOracle x v) = v :=
  (phaseOracle_symm (W := W) x) ▸ (phaseOracle x).symm_apply_apply v
/-- Composing `phaseOracle x` with itself yields the identity linear isometry equivalence. -/
@[simp] theorem phaseOracle_trans_self (x : D → Bool) :
    (phaseOracle (W := W) x).trans (phaseOracle x) = LinearIsometryEquiv.refl ℂ _ := by
  ext v b; simp
end OracleOperators
section OracleSingle
variable {D : Type u} {W : Type v} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]
/-- Action of `phaseOracle` on a workspace basis vector `(none, w)`. -/
@[simp] theorem phaseOracle_single_none (x : D → Bool) (w : W) (c : ℂ) :
    phaseOracle x (EuclideanSpace.single (none, w) c) = EuclideanSpace.single (none, w) c := by
  ext b; rw [phaseOracle_apply]; by_cases hb : b = (none, w) <;> simp [hb]
/-- Action of `phaseOracle` on a query basis vector `(some i, w)`. -/
@[simp] theorem phaseOracle_single_some (x : D → Bool) (i : D) (w : W) (c : ℂ) :
    phaseOracle x (EuclideanSpace.single (some i, w) c) =
      EuclideanSpace.single (some i, w) ((if x i then (-1 : ℂ) else 1) * c) := by
  ext b; rw [phaseOracle_apply]; by_cases hb : b = (some i, w) <;> simp [hb]
end OracleSingle
/-- A `T`-query quantum algorithm in the finite-dimensional unitary phase-oracle model over domain
`D` and workspace `W`. -/
structure PhaseQueryAlgorithm (D : Type u) (W : Type v) [Fintype D] [Fintype W] where
  /-- Number of phase-oracle queries made by the algorithm. -/
  numQueries : ℕ
  /-- Normalized initial quantum state. -/
  initState : EuclideanSpace ℂ (Option D × W)
  /-- Normalization condition on the initial state. -/
  initState_norm : ‖initState‖ = 1
  /-- Sequence of `numQueries + 1` query-independent unitary operators. -/
  unitaries : Fin (numQueries + 1) →
    (EuclideanSpace ℂ (Option D × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option D × W))
  /-- Computational basis subset corresponding to outputting `true`. -/
  acceptSet : Finset (Option D × W)
namespace PhaseQueryAlgorithm
section API
variable {D : Type u} {W : Type v} [Fintype D] [Fintype W]
/-- Extensionality lemma for `PhaseQueryAlgorithm` with matching `numQueries`. -/
@[ext (iff := false)] theorem ext {A B : PhaseQueryAlgorithm D W}
    (hnum : A.numQueries = B.numQueries) (hinit : A.initState = B.initState)
    (hunit : ∀ t : Fin (A.numQueries + 1),
      A.unitaries t = B.unitaries (Fin.cast (congrArg (· + 1) hnum) t))
    (hacc : A.acceptSet = B.acceptSet) : A = B := by
  rcases A with ⟨_, _, _, _, _⟩; rcases B with ⟨_, _, _, _, _⟩
  dsimp only at hnum hinit hunit hacc; subst hnum hinit hacc; congr 1; funext t; exact hunit t
private def stateAtAux (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    ℕ → EuclideanSpace ℂ (Option D × W)
  | 0 => A.unitaries 0 A.initState
  | k + 1 => if h : k + 1 < A.numQueries + 1 then
      A.unitaries ⟨k + 1, h⟩ (phaseOracle x (stateAtAux A x k)) else stateAtAux A x k
/-- The quantum state of `A` on oracle `x` after `t.val` phase-oracle queries. -/
def stateAt (A : PhaseQueryAlgorithm D W) (x : D → Bool) (t : Fin (A.numQueries + 1)) :
    EuclideanSpace ℂ (Option D × W) := stateAtAux A x t.val
/-- Before the first query (`t = 0`), the state is `A.unitaries 0 A.initState`. -/
@[simp] theorem stateAt_zero (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    A.stateAt x 0 = A.unitaries 0 A.initState := by unfold stateAt stateAtAux; rfl
/-- State update across one phase-oracle query and subsequent unitary. -/
@[simp] theorem stateAt_succ (A : PhaseQueryAlgorithm D W) (x : D → Bool) (k : Fin A.numQueries) :
    A.stateAt x k.succ = A.unitaries k.succ (phaseOracle x (A.stateAt x k.castSucc)) := by
  rw [show k.succ = ⟨k.val + 1, k.succ.isLt⟩ from Fin.ext rfl,
    show k.castSucc = ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ from rfl]
  simp only [stateAt, stateAtAux]; exact dite_eq_iff.mpr (Or.inl ⟨k.succ.isLt, rfl⟩)
/-- Natural-number index form of `stateAt_succ`. -/
theorem stateAt_succ_nat (A : PhaseQueryAlgorithm D W) (x : D → Bool) {k : ℕ}
    (hk : k < A.numQueries) : A.stateAt x ⟨k + 1, Nat.succ_lt_succ hk⟩ =
      A.unitaries ⟨k + 1, Nat.succ_lt_succ hk⟩
        (phaseOracle x (A.stateAt x ⟨k, Nat.lt_succ_of_lt hk⟩)) := A.stateAt_succ x ⟨k, hk⟩
/-- The final state of `A` on oracle `x` after all `A.numQueries` queries. -/
def finalState (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    EuclideanSpace ℂ (Option D × W) := A.stateAt x (Fin.last A.numQueries)
/-- Definition equation for `finalState`. -/
theorem finalState_def (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    A.finalState x = A.stateAt x (Fin.last A.numQueries) := by unfold finalState; rfl
private lemma norm_stateAtAux (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    ∀ k : ℕ, ‖stateAtAux A x k‖ = 1
  | 0 => by simp [stateAtAux, A.initState_norm]
  | k + 1 => by by_cases h : k + 1 < A.numQueries + 1 <;> simp [stateAtAux, h, norm_stateAtAux]
/-- Every intermediate state `A.stateAt x t` has unit norm. -/
@[simp] theorem norm_stateAt (A : PhaseQueryAlgorithm D W) (x : D → Bool)
    (t : Fin (A.numQueries + 1)) : ‖A.stateAt x t‖ = 1 := norm_stateAtAux A x t.val
/-- The final state `A.finalState x` has unit norm. -/
@[simp] theorem norm_finalState (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    ‖A.finalState x‖ = 1 := A.norm_stateAt x (Fin.last A.numQueries)
/-- Total squared norm of the computational-basis amplitudes of `A.finalState x` equals `1`. -/
theorem sum_norm_sq_finalState (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    ∑ b : Option D × W, ‖(A.finalState x).ofLp b‖ ^ 2 = 1 :=
  (EuclideanSpace.norm_sq_eq (A.finalState x)).symm.trans (by rw [A.norm_finalState, one_pow])
/-- Probability that measuring `A.finalState x` lands in `A.acceptSet`. -/
def acceptanceProb (A : PhaseQueryAlgorithm D W) (x : D → Bool) : ℝ :=
  ∑ b ∈ A.acceptSet, ‖(A.finalState x).ofLp b‖ ^ 2
/-- Definition equation for `acceptanceProb`. -/
theorem acceptanceProb_def (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    A.acceptanceProb x = ∑ b ∈ A.acceptSet, ‖(A.finalState x).ofLp b‖ ^ 2 := by
  unfold acceptanceProb; rfl
/-- Acceptance probabilities are nonnegative. -/
theorem acceptanceProb_nonneg (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    0 ≤ A.acceptanceProb x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Acceptance probabilities are at most `1`. -/
theorem acceptanceProb_le_one (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    A.acceptanceProb x ≤ 1 := (acceptanceProb_def A x).symm ▸
  (sum_norm_sq_finalState A x).symm ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
/-- `A` computes `f` on promise `P` with worst-case error `ε`. -/
def ComputesWithError (A : PhaseQueryAlgorithm D W) (f : (D → Bool) → Bool)
    (P : Set (D → Bool)) (ε : ℝ) : Prop :=
  ∀ x ∈ P, (f x = true → 1 - ε ≤ A.acceptanceProb x) ∧ (f x = false → A.acceptanceProb x ≤ ε)
/-- Definition equation for `ComputesWithError`. -/
theorem computesWithError_def (A : PhaseQueryAlgorithm D W) (f : (D → Bool) → Bool)
    (P : Set (D → Bool)) (ε : ℝ) : A.ComputesWithError f P ε = (∀ x ∈ P,
      (f x = true → 1 - ε ≤ A.acceptanceProb x) ∧ (f x = false → A.acceptanceProb x ≤ ε)) := by
  unfold ComputesWithError; rfl
/-- Equivalence characterization of `ComputesWithError`. -/
theorem computesWithError_iff (A : PhaseQueryAlgorithm D W) (f : (D → Bool) → Bool)
    (P : Set (D → Bool)) (ε : ℝ) : A.ComputesWithError f P ε ↔ ∀ x ∈ P,
      (f x = true → 1 - ε ≤ A.acceptanceProb x) ∧ (f x = false → A.acceptanceProb x ≤ ε) :=
  (computesWithError_def A f P ε).to_iff
/-- `A` computes the total Boolean function `f` on `D → Bool` with worst-case error `ε`. -/
def ComputesTotalWithError (A : PhaseQueryAlgorithm D W) (f : (D → Bool) → Bool) (ε : ℝ) :
    Prop := A.ComputesWithError f Set.univ ε
/-- Definition equation for `ComputesTotalWithError`. -/
theorem computesTotalWithError_def (A : PhaseQueryAlgorithm D W) (f : (D → Bool) → Bool)
    (ε : ℝ) : A.ComputesTotalWithError f ε = A.ComputesWithError f Set.univ ε := by
  unfold ComputesTotalWithError; rfl
/-- Equivalence characterization of `ComputesTotalWithError`. -/
theorem computesTotalWithError_iff (A : PhaseQueryAlgorithm D W) (f : (D → Bool) → Bool)
    (ε : ℝ) : A.ComputesTotalWithError f ε ↔ ∀ x : D → Bool,
      (f x = true → 1 - ε ≤ A.acceptanceProb x) ∧ (f x = false → A.acceptanceProb x ≤ ε) := by
  simp [computesTotalWithError_def, computesWithError_iff]
/-- Error monotonicity for `ComputesWithError`. -/
theorem ComputesWithError.mono_error {A : PhaseQueryAlgorithm D W} {f : (D → Bool) → Bool}
    {P : Set (D → Bool)} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (h : A.ComputesWithError f P ε₁) :
    A.ComputesWithError f P ε₂ := (computesWithError_iff ..).mpr fun x hx ↦
  ⟨fun ht ↦ by linarith [((computesWithError_iff ..).mp h x hx).1 ht],
    fun hf ↦ le_trans (((computesWithError_iff ..).mp h x hx).2 hf) hε⟩
/-- Promise monotonicity for `ComputesWithError`. -/
theorem ComputesWithError.mono_promise {A : PhaseQueryAlgorithm D W} {f : (D → Bool) → Bool}
    {P₁ P₂ : Set (D → Bool)} {ε : ℝ} (hP : P₁ ⊆ P₂) (h : A.ComputesWithError f P₂ ε) :
    A.ComputesWithError f P₁ ε :=
  (computesWithError_iff ..).mpr fun x hx ↦ (computesWithError_iff ..).mp h x (hP hx)
/-- Error monotonicity for `ComputesTotalWithError`. -/
theorem ComputesTotalWithError.mono_error {A : PhaseQueryAlgorithm D W} {f : (D → Bool) → Bool}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (h : A.ComputesTotalWithError f ε₁) :
    A.ComputesTotalWithError f ε₂ := ComputesWithError.mono_error hε h
/-- A total computation restricts to any promise `P`. -/
theorem ComputesTotalWithError.to_computesWithError {A : PhaseQueryAlgorithm D W}
    {f : (D → Bool) → Bool} {ε : ℝ} (h : A.ComputesTotalWithError f ε) (P : Set (D → Bool)) :
    A.ComputesWithError f P ε := h.mono_promise (Set.subset_univ P)
/-- Complementing the acceptance set of `A` (output negation). -/
@[expose] def complement (A : PhaseQueryAlgorithm D W) : PhaseQueryAlgorithm D W where
  numQueries := A.numQueries; initState := A.initState; initState_norm := A.initState_norm
  unitaries := A.unitaries; acceptSet := by classical exact Finset.univ \ A.acceptSet
/-- Query count of `A.complement` equals `A.numQueries`. -/
@[simp] theorem complement_numQueries (A : PhaseQueryAlgorithm D W) :
    A.complement.numQueries = A.numQueries := rfl
/-- Initial state of `A.complement` equals `A.initState`. -/
@[simp] theorem complement_initState (A : PhaseQueryAlgorithm D W) :
    A.complement.initState = A.initState := rfl
/-- Unitaries of `A.complement` equal `A.unitaries`. -/
@[simp] theorem complement_unitaries (A : PhaseQueryAlgorithm D W) :
    A.complement.unitaries = A.unitaries := rfl
/-- Membership in `A.complement.acceptSet` is non-membership in `A.acceptSet`. -/
@[simp] theorem mem_complement_acceptSet (A : PhaseQueryAlgorithm D W) (b : Option D × W) :
    b ∈ A.complement.acceptSet ↔ b ∉ A.acceptSet := by
  classical exact Finset.mem_sdiff.trans (and_iff_right (Finset.mem_univ b))
/-- Acceptance set of `A.complement` equals `Finset.univ \ A.acceptSet`. -/
theorem complement_acceptSet [DecidableEq D] [DecidableEq W] (A : PhaseQueryAlgorithm D W) :
    A.complement.acceptSet = Finset.univ \ A.acceptSet := by ext b; simp
/-- Intermediate states of `A.complement` coincide with those of `A`. -/
@[simp] theorem complement_stateAt (A : PhaseQueryAlgorithm D W) (x : D → Bool)
    (t : Fin (A.numQueries + 1)) : A.complement.stateAt x t = A.stateAt x t := by
  unfold stateAt
  suffices h : ∀ k : ℕ, stateAtAux A.complement x k = stateAtAux A x k from h t.val
  intro k; induction k with | zero => rfl | succ k ih =>
    by_cases hk : k + 1 < A.numQueries + 1 <;> simp [stateAtAux, hk, ih]
/-- Final state of `A.complement` equals `A.finalState x`. -/
@[simp] theorem complement_finalState (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    A.complement.finalState x = A.finalState x := complement_stateAt A x (Fin.last A.numQueries)
/-- Acceptance probability of the complement algorithm equals `1 - A.acceptanceProb x`. -/
@[simp] theorem acceptanceProb_complement (A : PhaseQueryAlgorithm D W) (x : D → Bool) :
    A.complement.acceptanceProb x = 1 - A.acceptanceProb x := by
  classical
  rw [acceptanceProb_def, complement_acceptSet, complement_finalState, acceptanceProb_def]
  have hp := Finset.sum_sdiff (Finset.subset_univ A.acceptSet)
    (f := fun b : Option D × W ↦ ‖(A.finalState x).ofLp b‖ ^ 2)
  rw [A.sum_norm_sq_finalState x] at hp; linarith
/-- Complementing `A` negates the computed Boolean function while preserving promise and error. -/
theorem ComputesWithError.complement {A : PhaseQueryAlgorithm D W} {f : (D → Bool) → Bool}
    {P : Set (D → Bool)} {ε : ℝ} (h : A.ComputesWithError f P ε) :
    A.complement.ComputesWithError (fun x ↦ !f x) P ε := by
  rw [computesWithError_iff] at h ⊢; intro x hx; rw [acceptanceProb_complement]
  rcases h x hx with ⟨ht, hf⟩; cases hfx : f x <;> simp <;> [linarith [hf hfx]; linarith [ht hfx]]
/-- Complementing `A` negates the computed total Boolean function while preserving error. -/
theorem ComputesTotalWithError.complement {A : PhaseQueryAlgorithm D W} {f : (D → Bool) → Bool}
    {ε : ℝ} (h : A.ComputesTotalWithError f ε) :
    A.complement.ComputesTotalWithError (fun x ↦ !f x) ε := ComputesWithError.complement h
end API
end PhaseQueryAlgorithm
end PhaseOracleModel
/-! ### Exact Query-Preserving Phase-Kickback Equivalence Bridge -/
section PhaseKickbackBridge
private lemma half_sq2 : (2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 1 := by
  exact_mod_cast (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num :
    (2 : ℝ) * (1 / Real.sqrt 2) ^ 2 = 1)
private lemma basis_sum_repr {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    v = ∑ i : ι, v.ofLp i • EuclideanSpace.single i (1 : ℂ) :=
  (EuclideanSpace.basisFun ι ℂ).sum_repr v |>.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply])
private lemma lie_ext_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι}
    (h : ∀ i : ι, U (EuclideanSpace.single i 1) = V (EuclideanSpace.single i 1)) : U = V := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  conv_lhs => rw [basis_sum_repr v, map_sum]
  conv_rhs => rw [basis_sum_repr v, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [LinearIsometryEquiv.map_smul, h i]
private def twoCoordHadamard {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (hab : a ≠ b) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  let s : ℂ := (1 / Real.sqrt 2 : ℝ)
  let act (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun c ↦
    if c = a then s * (v.ofLp a + v.ofLp b)
    else if c = b then s * (v.ofLp a - v.ofLp b) else v.ofLp c
  have hinv (v : EuclideanSpace ℂ ι) : act (act v) = v := by
    ext c; simp only [act, ite_true, ite_false, hab, hab.symm]
    split_ifs with hca hcb <;>
      [subst hca; subst hcb; rfl] <;> linear_combination v.ofLp c * half_sq2
  { toLinearMap :=
      { toFun := act
        map_add' := fun _ _ ↦ by ext _; simp only [act, PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun _ _ ↦ by
          ext _; simp only [act, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
    invFun := act, left_inv := hinv, right_inv := hinv
    norm_map' := fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [EuclideanSpace.norm_sq_eq]; change ∑ c, ‖(act v).ofLp c‖ ^ 2 = _
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Finset.sum_subset (s₁ := {a, b})
          (Finset.subset_univ _) (fun c _ hc ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
            simp [act, hc.1, hc.2]), Finset.sum_pair hab, sub_add_sub_comm]
      have hsq :
          ‖(act v).ofLp a‖ ^ 2 + ‖(act v).ofLp b‖ ^ 2 = ‖v.ofLp a‖ ^ 2 + ‖v.ofLp b‖ ^ 2 := by
        simp only [act, s, ite_true, ite_false, hab.symm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 2), mul_pow,
          (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] : (1 / Real.sqrt 2) ^ 2 = 1 / 2)]
        linarith [parallelogram_law_with_norm ℝ (v.ofLp a) (v.ofLp b)]
      linarith }
private def embedVec {α β : Type*} [Fintype α] [DecidableEq β] (e : α ↪ β)
    (v : EuclideanSpace ℂ α) : EuclideanSpace ℂ β :=
  WithLp.toLp 2 fun b ↦ ∑ a : α, if e a = b then v.ofLp a else 0
private lemma embedVec_mem {α β : Type*} [Fintype α] [DecidableEq β] (e : α ↪ β)
    (v : EuclideanSpace ℂ α) (a : α) : (embedVec e v).ofLp (e a) = v.ofLp a :=
  (Finset.sum_eq_single a (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ (h (e.injective h')).elim)
    (fun h ↦ (h (Finset.mem_univ a)).elim)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
private lemma embedVec_notMem {α β : Type*} [Fintype α] [DecidableEq β] (e : α ↪ β)
    (v : EuclideanSpace ℂ α) {b : β} (hb : ∀ a, e a ≠ b) : (embedVec e v).ofLp b = 0 :=
  Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ (hb a h).elim
private lemma norm_embedVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α ↪ β)
    (v : EuclideanSpace ℂ α) : ‖embedVec e v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_eq_zero fun b hb ↦ by rw [embedVec_notMem e v fun a ha ↦ (Finset.mem_sdiff.mp hb).2
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)]; simp,
    zero_add, Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [embedVec_mem]
private lemma phaseFlip_embedVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ a, q (e a) ↔ p a) (v : EuclideanSpace ℂ α) :
    phaseFlip q (embedVec e v) = embedVec e (phaseFlip p v) := by
  ext b; rw [phaseFlip_apply]; by_cases hb : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := hb; simp [embedVec_mem, phaseFlip_apply, hpq a]
  · have hn := not_exists.mp hb; rw [embedVec_notMem e _ hn, embedVec_notMem e _ hn]; simp
private def extendUnitary {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α ↪ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β :=
  let res (w : EuclideanSpace ℂ β) : EuclideanSpace ℂ α := WithLp.toLp 2 fun a ↦ w.ofLp (e a)
  let act (V : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (w : EuclideanSpace ℂ β) :=
    w + embedVec e (V (res w) - res w)
  have hm (V : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (w : EuclideanSpace ℂ β) (a : α) :
      (act V w).ofLp (e a) = (V (res w)).ofLp a := by
    change w.ofLp (e a) + (embedVec e _).ofLp (e a) = _; rw [embedVec_mem]; simp [res]
  have hn (V : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (w : EuclideanSpace ℂ β) {b : β}
      (hb : ∀ a, e a ≠ b) : (act V w).ofLp b = w.ofLp b := by
    change w.ofLp b + (embedVec e _).ofLp b = _; rw [embedVec_notMem e _ hb, add_zero]
  have hinv (V₁ V₂ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (hV : ∀ x, V₂ (V₁ x) = x)
      (w : EuclideanSpace ℂ β) : act V₂ (act V₁ w) = w := by
    ext b; rcases em (∃ a, e a = b) with ⟨a, rfl⟩ | hb
    · rw [hm, show res (act V₁ w) = V₁ (res w) from by ext a'; exact hm V₁ w a', hV]
    · have hnb := not_exists.mp hb; rw [hn V₂ _ hnb, hn V₁ _ hnb]
  { toLinearMap :=
      { toFun := act U
        map_add' := fun u v ↦ by ext b; rcases em (∃ a, e a = b) with ⟨a, rfl⟩ | hb <;>
          [simp only [hm, PiLp.add_apply, show res (u + v) = res u + res v from rfl, U.map_add];
           simp [hn _ _ (not_exists.mp hb)]]
        map_smul' := fun c w ↦ by ext b; rcases em (∃ a, e a = b) with ⟨a, rfl⟩ | hb <;>
          [simp only [hm, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, show res (c • w) =
            c • res w from rfl, U.map_smul]; simp [hn _ _ (not_exists.mp hb)]] }
    invFun := act U.symm, left_inv := hinv U U.symm U.symm_apply_apply
    right_inv := hinv U.symm U U.apply_symm_apply
    norm_map' := fun w ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [EuclideanSpace.norm_sq_eq]; change ∑ b, ‖(act U w).ofLp b‖ ^ 2 = _
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← Finset.sum_subset (s₁ := Finset.univ.image e)
          (Finset.subset_univ _) (fun b _ hb ↦ by
            rw [hn U w fun a ha ↦ hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩),
              sub_self]), Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
      simp_rw [hm U w, Finset.sum_sub_distrib]
      have hn' := congrArg (· ^ 2) (U.norm_map (res w))
      simp only [EuclideanSpace.norm_sq_eq, res] at hn'; exact sub_eq_zero.mpr hn' }
private lemma extendUnitary_embedVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (v : EuclideanSpace ℂ α) :
    extendUnitary e U (embedVec e v) = embedVec e (U v) := by
  ext b; change (embedVec e v).ofLp b + (embedVec e _).ofLp b = _
  rcases em (∃ a, e a = b) with ⟨a, rfl⟩ | hb <;>
    [simp [embedVec_mem]; simp [embedVec_notMem e _ (not_exists.mp hb)]]
private def splitOut {D : Type*} (Q : QuantumQuery D Bool) (hm'' : Q.m'' = 1) :
    Fin (2 ^ Q.m) ≃ Fin 2 × (Fin (2 ^ Q.m') × Fin (2 ^ (Q.m - Q.m' - Q.m''))) :=
  let eBit : Fin (2 ^ Q.m'') ≃ Fin 2 := finCongr (by rw [hm'']; norm_num)
  (registerEquiv Q.hm).trans ⟨fun p ↦ (eBit p.2.1, p.1, p.2.2),
    fun q ↦ (q.2.1, eBit.symm q.1, q.2.2), fun ⟨_, _, _⟩ ↦ by simp, fun ⟨_, _, _⟩ ↦ by simp⟩
private def hadamardOut {D : Type*} (Q : QuantumQuery D Bool) (hm'' : Q.m'' = 1) :
    QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m :=
  let e := splitOut Q hm''; let h1 := twoCoordHadamard (0 : Fin 2) (1 : Fin 2) (by decide)
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans (tensorRight h1)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm)
private lemma hadamardOut_single {D : Type*} (Q : QuantumQuery D Bool) (hm'' : Q.m'' = 1)
    (k : Fin (2 ^ Q.m)) : let e := splitOut Q hm''
    hadamardOut Q hm'' (EuclideanSpace.single k 1) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • EuclideanSpace.single (e.symm (0, (e k).2)) 1 +
        ((if (e k).1 = 0 then (1 : ℂ) else -1) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) •
          EuclideanSpace.single (e.symm (1, (e k).2)) 1 := by
  intro e; set h1 := twoCoordHadamard (0 : Fin 2) (1 : Fin 2) (by decide)
  have htr : tensorRight h1 (EuclideanSpace.single (e k) (1 : ℂ)) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • EuclideanSpace.single (0, (e k).2) 1 +
        ((if (e k).1 = 0 then (1 : ℂ) else -1) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) •
          EuclideanSpace.single (1, (e k).2) 1 := by
    ext ⟨c, b⟩; change (h1 (WithLp.toLp 2 fun a ↦ (EuclideanSpace.single (e k) (1 : ℂ)).ofLp
      (a, b))).ofLp c = _
    by_cases hb : b = (e k).2
    · subst hb; rw [show (WithLp.toLp 2 fun a ↦ (EuclideanSpace.single (e k) (1 : ℂ)).ofLp
        (a, (e k).2)) = EuclideanSpace.single (e k).1 1 from by
          ext a; simp [EuclideanSpace.single, Prod.ext_iff]]
      rcases show (e k).1 = 0 ∨ (e k).1 = 1 by
          rcases show (e k).1.val = 0 ∨ (e k).1.val = 1 by omega with h | h <;>
            [left; right] <;> exact Fin.ext h with h0 | h1e <;>
        [rw [h0]; rw [h1e]] <;> fin_cases c <;> simp [h1, twoCoordHadamard, EuclideanSpace.single]
    · rw [show (WithLp.toLp 2 fun a ↦ (EuclideanSpace.single (e k) (1 : ℂ)).ofLp (a, b)) = 0
        from by ext a; simp [EuclideanSpace.single, Prod.ext_iff, hb], map_zero]
      by_cases h0 : (e k).1 = 0 <;> simp [h0, EuclideanSpace.single, hb]
  change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm (tensorRight h1
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (EuclideanSpace.single k 1))) = _
  rw [EuclideanSpace.piLpCongrLeft_single, htr, map_add, map_smul, map_smul,
    EuclideanSpace.piLpCongrLeft_single, EuclideanSpace.piLpCongrLeft_single]
private lemma hadamardOut_invol {D : Type*} (Q : QuantumQuery D Bool) (hm'' : Q.m'' = 1)
    (v : QubitHilbert Q.m) : hadamardOut Q hm'' (hadamardOut Q hm'' v) = v := by
  set h1 := twoCoordHadamard (0 : Fin 2) (1 : Fin 2) (by decide)
  let β := Fin (2 ^ Q.m') × Fin (2 ^ (Q.m - Q.m' - Q.m''))
  have hh1 (u : EuclideanSpace ℂ (Fin 2)) : h1 (h1 u) = u := by
    have hs : h1.symm = h1 := rfl; conv_lhs => arg 1; rw [← hs]
    exact h1.apply_symm_apply u
  have hT (w : EuclideanSpace ℂ (Fin 2 × β)) : tensorRight h1 (tensorRight h1 w) = w := by
    ext ⟨a, b⟩; change (h1 (h1 _)).ofLp a = _; rw [hh1]
  have hL (w : EuclideanSpace ℂ (Fin 2 × β)) : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (splitOut Q hm'')
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitOut Q hm'').symm w) = w := by
    ext p; simp
  dsimp only [hadamardOut, LinearIsometryEquiv.trans_apply]; rw [hL, hT]; ext k; simp
private def bitQueryFlip {D : Type*} (Q : QuantumQuery D Bool) (x : D → Bool) :
    QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m := by
  classical
  exact phaseFlip fun k ↦ ∃ hi : (registerEquiv Q.hm k).1 ∈ Q.Z,
    (registerEquiv Q.hm k).2.1.val = 1 ∧ x (Q.τ ⟨(registerEquiv Q.hm k).1, hi⟩) = true
private lemma hadamardOut_conj {D : Type*} (Q : QuantumQuery D Bool) (hbit : IsBitQuery Q)
    (x : D → Bool) : let hm'' : Q.m'' = 1 := (isBitQuery_iff Q).mp hbit |>.1
    ((hadamardOut Q hm'').trans (Q.unitary x)).trans (hadamardOut Q hm'') = bitQueryFlip Q x := by
  classical
  have ⟨hm'', hβ⟩ := (isBitQuery_iff Q).mp hbit
  let e := splitOut Q hm''; let eBit : Fin (2 ^ Q.m'') ≃ Fin 2 := finCongr (by simp [hm''])
  refine lie_ext_single fun k ↦ ?_
  set i := (registerEquiv Q.hm k).1; set b := (registerEquiv Q.hm k).2.1
  set y := (registerEquiv Q.hm k).2.2; have hb_lt : b.val < 2 := by simpa [hm''] using b.isLt
  have hq (c : Fin 2) : Q.unitary x (EuclideanSpace.single (e.symm (c, i, y)) 1) =
      EuclideanSpace.single (e.symm ((if hi : i ∈ Q.Z then
        if x (Q.τ ⟨i, hi⟩) then 1 - c else c else c), i, y)) 1 := by
    change Q.unitary x
      (EuclideanSpace.single ((registerEquiv Q.hm).symm (i, eBit.symm c, y)) 1) = _
    rw [unitary_single]; congr 1; by_cases hi : i ∈ Q.Z
    · rw [dite_eq_iff.mpr (Or.inl ⟨hi, rfl⟩), queryPerm_apply_register_mem Q x hi]
      refine congrArg (registerEquiv Q.hm).symm (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl))
      cases hx : x (Q.τ ⟨i, hi⟩) <;> [fin_cases c;
        (simp only [ite_true, val_addMod, hβ true, eBit, finCongr_symm, finCongr_apply,
          Fin.val_cast]; fin_cases c)] <;> simp [val_addMod, hβ false, hm'', eBit]
    · rw [dite_eq_iff.mpr (Or.inr ⟨hi, rfl⟩), queryPerm_apply_register_notMem Q x hi]; rfl
  have hbp : bitQueryFlip Q x (EuclideanSpace.single k 1) =
      (if ∃ hi : i ∈ Q.Z, b.val = 1 ∧ x (Q.τ ⟨i, hi⟩) = true then (-1 : ℂ) else 1) •
        EuclideanSpace.single k 1 := by
    unfold bitQueryFlip; ext k'; rw [phaseFlip_apply]
    by_cases h : k' = k <;> by_cases hp : ∃ hi : (registerEquiv Q.hm k).1 ∈ Q.Z,
      (registerEquiv Q.hm k).2.1.val = 1 ∧ x (Q.τ ⟨(registerEquiv Q.hm k).1, hi⟩) = true <;>
      simp [h, hp, i, b, EuclideanSpace.single]
  change hadamardOut Q hm'' (Q.unitary x (hadamardOut Q hm'' (EuclideanSpace.single k 1))) = _
  rw [hadamardOut_single Q hm'' k, show (e k).1 = eBit b from rfl, show (e k).2 = (i, y) from rfl,
    map_add, map_smul, map_smul, hq 0, hq 1, hbp]
  by_cases hact : ∃ hi : i ∈ Q.Z, x (Q.τ ⟨i, hi⟩) = true
  · obtain ⟨hi, hxi⟩ := hact
    have hev (c : Fin 2) : (if hi' : i ∈ Q.Z then if x (Q.τ ⟨i, hi'⟩) then 1 - c else c else c) =
        1 - c := by simp [hi, hxi]
    rw [hev 0, hev 1]; rcases show b.val = 0 ∨ b.val = 1 by omega with hb0 | hb1
    · have h0 : eBit b = 0 := Fin.ext hb0
      rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) • EuclideanSpace.single (e.symm (1 - 0, i, y)) 1 +
            ((if eBit b = 0 then (1 : ℂ) else -1) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) •
              EuclideanSpace.single (e.symm (1 - 1, i, y)) 1 =
          hadamardOut Q hm'' (EuclideanSpace.single k 1) by
        rw [hadamardOut_single Q hm'' k, show (e k).1 = eBit b from rfl,
          show (e k).2 = (i, y) from rfl, h0]
        simp only [ite_true, Fin.reduceSub, one_mul]; rw [add_comm], hadamardOut_invol]
      simp [show b.val ≠ 1 by omega]
    · have h1 : eBit b = 1 := Fin.ext hb1
      rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) • EuclideanSpace.single (e.symm (1 - 0, i, y)) 1 +
            ((if eBit b = 0 then (1 : ℂ) else -1) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) •
              EuclideanSpace.single (e.symm (1 - 1, i, y)) 1 =
          (-1 : ℂ) • hadamardOut Q hm'' (EuclideanSpace.single k 1) by
        rw [hadamardOut_single Q hm'' k, show (e k).1 = eBit b from rfl,
          show (e k).2 = (i, y) from rfl, h1]
        simp only [Fin.isValue, one_ne_zero, ite_false, Fin.reduceSub]
        ext c; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
        map_smul, hadamardOut_invol]; simp [hi, hb1, hxi]
  · have hfix (c : Fin 2) : (if hi' : i ∈ Q.Z then
        if x (Q.τ ⟨i, hi'⟩) then 1 - c else c else c) = c := by
      by_cases hi : i ∈ Q.Z <;> [simp [hi, Bool.eq_false_iff.mpr fun h ↦ hact ⟨hi, h⟩]; simp [hi]]
    have hno : ¬ ∃ hi : i ∈ Q.Z, b.val = 1 ∧ x (Q.τ ⟨i, hi⟩) = true :=
      fun ⟨hi, _, hxi⟩ ↦ hact ⟨hi, hxi⟩
    rw [hfix 0, hfix 1, ← show (e k).2 = (i, y) from rfl, ← show (e k).1 = eBit b from rfl,
      ← hadamardOut_single Q hm'' k, hadamardOut_invol,
      ite_eq_right_iff.mpr fun h ↦ (hno h).elim, one_smul]
/-- **Phase-Kickback Equivalence (Direction 1)**: every `T`-query phase-oracle algorithm `A` over
finite types `D` (nonempty) and `W` can be simulated with the exact same query count `T` by a
standard `1`-bit Boolean XOR quantum query algorithm (`IsBitQuery`) whose acceptance and rejection
probabilities match `A.acceptanceProb x` and `1 - A.acceptanceProb x` identically. -/
theorem PhaseQueryAlgorithm.exists_bitQueryAlgorithm {D : Type u} {W : Type v}
    [Fintype D] [Fintype W] [Nonempty D] (A : PhaseQueryAlgorithm D W) :
    ∃ A' : QuantumAlgorithm D Bool Bool, IsBitQuery A'.query ∧ A'.numQueries = A.numQueries ∧
      (∀ x : D → Bool, A'.prob x {true} = A.acceptanceProb x) ∧
      (∀ x : D → Bool, A'.prob x {false} = 1 - A.acceptanceProb x) := by
  classical
  let eD := Fintype.equivFin D; let eW := Fintype.equivFin W
  let m' := Fintype.card D + 1; have hDpos : 0 < Fintype.card D := Fintype.card_pos
  let Q : QuantumQuery D Bool :=
    { m := m' + 1 + Fintype.card W, m' := m', m'' := 1, hm := by omega
      Z := {i : Fin (2 ^ m') | 1 ≤ i.val ∧ i.val < 1 + Fintype.card D}
      hZ := ⟨⟨1, by have := Nat.lt_two_pow_self (n := m'); omega⟩, by simp; omega⟩
      τ := fun ⟨i, hi⟩ ↦ eD.symm ⟨i.val - 1, by obtain ⟨_, _⟩ := hi; omega⟩, β := boolBit }
  have hbit : IsBitQuery Q := (isBitQuery_iff Q).mpr ⟨rfl, fun b ↦ val_boolBit b⟩
  let idxD : Option D → Fin (2 ^ Q.m')
    | none => ⟨0, by positivity⟩
    | some d => ⟨1 + (eD d).val, by
        have := (eD d).isLt; have := Nat.lt_two_pow_self (n := m'); dsimp [Q]; omega⟩
  have hmW : Q.m - Q.m' - Q.m'' = Fintype.card W := by dsimp [Q]; omega
  let idxW (w : W) : Fin (2 ^ (Q.m - Q.m' - Q.m'')) :=
    ⟨(eW w).val, ((eW w).isLt.trans Nat.lt_two_pow_self).trans_eq (by rw [hmW])⟩
  have hidxD : Function.Injective idxD := fun a b h ↦ by
    have hv := congrArg Fin.val h; cases a <;> cases b <;> dsimp [idxD] at hv <;> try omega
    · rfl
    · exact congrArg some (eD.injective (Fin.ext (by omega)))
  let emb : Option D × W ↪ Fin (2 ^ Q.m) :=
    ⟨fun p ↦ (registerEquiv Q.hm).symm (idxD p.1, ⟨1, by simp [Q]⟩, idxW p.2),
      fun _ _ h ↦ Prod.ext (hidxD (congrArg Prod.fst ((registerEquiv Q.hm).symm.injective h)))
        (eW.injective (Fin.ext (by
          have hw := congrArg (fun q ↦ q.2.2.val) ((registerEquiv Q.hm).symm.injective h)
          simpa [idxW] using hw)))⟩
  let v₀ : QubitHilbert Q.m := embedVec emb A.initState
  have hnorm0 : ‖v₀‖ = 1 := by rw [norm_embedVec, A.initState_norm]
  have hv₀ : ∃ r : ℝ, 0 ≤ r ∧ v₀.ofLp ⟨0, by positivity⟩ = (r : ℂ) := by
    refine ⟨0, le_rfl, (Complex.ofReal_zero).symm ▸ embedVec_notMem emb A.initState fun p hp ↦ ?_⟩
    have hv : (registerEquiv Q.hm).symm (idxD p.1, ⟨1, by simp [Q]⟩, idxW p.2) =
        (registerEquiv Q.hm).symm (0, 0, 0) :=
      hp.trans (Fin.ext (by simp [val_registerEquiv_symm]))
    have h1 := congrArg (fun q ↦ q.2.1.val) ((registerEquiv Q.hm).symm.injective hv); simp at h1
  let U_init := unitaryFromZeroReal (by positivity) v₀ hnorm0 hv₀
  let H := hadamardOut Q rfl; have hH : ∀ w, H (H w) = w := hadamardOut_invol Q rfl
  have hconj (x : D → Bool) (v : EuclideanSpace ℂ (Option D × W)) :
      Q.unitary x (H (embedVec emb v)) = H (embedVec emb (phaseOracle x v)) := by
    suffices hs : H (Q.unitary x (H (embedVec emb v))) = embedVec emb (phaseOracle x v) by
      rw [← hs, hH]
    have ha := congrArg (fun U ↦ U (embedVec emb v)) (hadamardOut_conj Q hbit x)
    dsimp only [LinearIsometryEquiv.trans_apply] at ha; rw [ha]
    unfold bitQueryFlip phaseOracle; convert phaseFlip_embedVec emb _ _ (fun ⟨o, w⟩ ↦ ?_) v
    have hr := registerEquiv_symm_apply Q.hm
      (idxD o, (⟨1, by simp [Q]⟩ : Fin (2 ^ Q.m'')), idxW w)
    cases o with
    | none => exact ⟨fun ⟨hi, _⟩ ↦ absurd (congrArg (fun p ↦ p.1.val) hr)
        (Nat.ne_of_gt (Set.mem_ofPred.mp hi).1), False.elim⟩
    | some d =>
      have h1 : (registerEquiv Q.hm (emb (some d, w))).1 = idxD (some d) := congrArg Prod.fst hr
      have hZ : (registerEquiv Q.hm (emb (some d, w))).1 ∈ Q.Z := by
        rw [h1]; exact ⟨by dsimp [idxD]; omega, by have := (eD d).isLt; dsimp [idxD]; omega⟩
      have ht : Q.τ ⟨(registerEquiv Q.hm (emb (some d, w))).1, hZ⟩ = d := by
        have hv := congrArg Fin.val h1; dsimp [idxD] at hv; dsimp [Q]
        rw [eD.symm_apply_eq]; exact Fin.ext (by simp only; omega)
      have h2 : (registerEquiv Q.hm (emb (some d, w))).2.1 = ⟨1, by simp [Q]⟩ :=
        congrArg (fun p ↦ p.2.1) hr
      exact ⟨fun ⟨_, _, hx⟩ ↦ by rwa [← ht], fun hx ↦ ⟨hZ, by simp [h2], by rwa [ht]⟩⟩
  let pre (j : Fin (A.numQueries + 1)) := if j.val = 0 then U_init else H
  let post (j : Fin (A.numQueries + 1)) :=
    if j.val = A.numQueries then LinearIsometryEquiv.refl ℂ _ else H
  let A' : QuantumAlgorithm D Bool Bool :=
    { query := Q, numQueries := A.numQueries, initState := ⟨0, by positivity⟩
      unitaries := fun j ↦ ((pre j).trans (extendUnitary emb (A.unitaries j))).trans (post j)
      output := fun k ↦ decide (k ∈ A.acceptSet.image emb) }
  have hfinal (x : D → Bool) : A'.finalState x = embedVec emb (A.finalState x) := by
    have hstep (t : ℕ) (ht : t ≤ A.numQueries) : evalOpAux Q x t (fun j ↦ A'.unitaries
        ⟨j.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans ht)⟩)
        (EuclideanSpace.single ⟨0, by positivity⟩ 1) =
        post ⟨t, Nat.lt_succ_of_le ht⟩
          (embedVec emb (A.stateAt x ⟨t, Nat.lt_succ_of_le ht⟩)) := by
      induction t with
      | zero =>
        rw [evalOpAux_zero]; change post 0 (extendUnitary emb (A.unitaries 0) (pre 0 _)) =
          post 0 (embedVec emb (A.stateAt x ⟨0, Nat.lt_succ_of_le ht⟩))
        rw [show (⟨0, Nat.lt_succ_of_le ht⟩ : Fin (A.numQueries + 1)) = 0 from rfl,
          A.stateAt_zero, show pre 0 = U_init from ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          unitaryFromZeroReal_zero (by positivity) v₀ hnorm0 hv₀, extendUnitary_embedVec]
      | succ k ih =>
        rw [evalOpAux_succ]
        change A'.unitaries ⟨k + 1, _⟩ (Q.unitary x (evalOpAux Q x k _ _)) = _
        rw [show (fun j : Fin (k + 1) ↦ A'.unitaries ⟨j.castSucc.val,
            Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.castSucc.isLt).trans ht)⟩) =
            fun j : Fin (k + 1) ↦ A'.unitaries ⟨j.val,
              Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans (Nat.le_of_succ_le ht))⟩ from
            rfl, ih (Nat.le_of_succ_le ht), show post ⟨k, _⟩ = H from
            ite_eq_right_iff.mpr fun heq ↦ absurd heq (Nat.ne_of_lt ht), hconj]
        change (post ⟨k + 1, _⟩) (extendUnitary emb (A.unitaries ⟨k + 1, _⟩)
          (pre ⟨k + 1, _⟩ (H (embedVec emb _)))) = _
        rw [show pre ⟨k + 1, _⟩ = H from
            ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k),
          hH, extendUnitary_embedVec, ← A.stateAt_succ_nat x ht]
    have hl := hstep A.numQueries le_rfl
    rw [show post ⟨A.numQueries, Nat.lt_succ_of_le le_rfl⟩ = LinearIsometryEquiv.refl ℂ _ from
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hl
    rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def, A.finalState_def]; exact hl
  have htrue (x : D → Bool) : A'.prob x {true} = A.acceptanceProb x := by
    rw [A'.prob_def, hfinal x, A.acceptanceProb_def, show (Finset.univ.filter fun k ↦
        A'.output k ∈ ({true} : Set Bool)) = A.acceptSet.image emb by ext k; simp [A'],
      Finset.sum_image fun _ _ _ _ h ↦ emb.injective h]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [embedVec_mem]
  refine ⟨A', hbit, rfl, htrue, fun x ↦ ?_⟩
  rw [show ({false} : Set Bool) = ({true} : Set Bool)ᶜ by ext b; cases b <;> simp, A'.prob_compl,
    htrue x]
private lemma complexity_le_of_phaseAlg_aux {D : Type u} {W : Type v} [Fintype D] [Fintype W]
    [Nonempty D] (A : PhaseQueryAlgorithm D W) {f : (D → Bool) → Bool}
    {P : Set (D → Bool)} {ε : ℝ} (hA : A.ComputesWithError f P ε) :
    ∃ A' : QuantumAlgorithm D Bool Bool, IsBitQuery A'.query ∧
      A'.numQueries = A.numQueries ∧ ∀ x : P, A'.prob x.val {f x.val} ≥ 1 - ε := by
  obtain ⟨A', hbit, hnum, htrue, hfalse⟩ := A.exists_bitQueryAlgorithm
  refine ⟨A', hbit, hnum, fun x ↦ ?_⟩; rcases hA x.val x.property with ⟨ht, hf⟩
  cases hfx : f x.val <;> [rw [hfalse x.val]; rw [htrue x.val]] <;> [linarith [hf hfx]; exact ht
      hfx]
/-- Any phase-oracle algorithm computing `f` on promise `P` with error `ε` gives an upper bound on
`bitQueryComplexity ε P f`. -/
theorem bitQueryComplexity_le_of_phaseAlg {D : Type u} {W : Type v}
    [Fintype D] [Fintype W] [Nonempty D] (A : PhaseQueryAlgorithm D W) {f : (D → Bool) → Bool}
    {P : Set (D → Bool)} {ε : ℝ} (hA : A.ComputesWithError f P ε) :
    bitQueryComplexity ε P (fun x : P ↦ f x.val) ≤ A.numQueries := by
  obtain ⟨A', hbit, hnum, hp⟩ := complexity_le_of_phaseAlg_aux A hA
  exact (bitQueryComplexity_le_of_alg A' hbit hp).trans_eq hnum
/-- Any phase-oracle algorithm computing `f` on promise `P` with error `ε` gives an upper bound on
`partialQueryComplexity ε P f`. -/
theorem partialQueryComplexity_le_of_phaseAlg {D : Type u} {W : Type v}
    [Fintype D] [Fintype W] [Nonempty D] (A : PhaseQueryAlgorithm D W) {f : (D → Bool) → Bool}
    {P : Set (D → Bool)} {ε : ℝ} (hA : A.ComputesWithError f P ε) :
    partialQueryComplexity ε P (fun x : P ↦ f x.val) ≤ A.numQueries := by
  obtain ⟨A', _, hnum, hp⟩ := complexity_le_of_phaseAlg_aux A hA
  exact (partialQueryComplexity_le_of_alg A' hp).trans_eq hnum
/-- **Phase-Kickback Equivalence (Direction 2)**: every `T`-query standard `1`-bit Boolean XOR
quantum query algorithm `A` (`IsBitQuery A.query`) can be simulated with the exact same query
count `T` by a `PhaseQueryAlgorithm` over workspace `Fin (2 ^ A.query.m)` whose acceptance
probability equals `A.prob x {true}` identically. -/
theorem exists_phaseQueryAlgorithm_of_bitQuery {D : Type u} [Fintype D]
    (A : QuantumAlgorithm D Bool Bool) (hbit : IsBitQuery A.query) :
    ∃ A' : PhaseQueryAlgorithm D (Fin (2 ^ A.query.m)),
      A'.numQueries = A.numQueries ∧ ∀ x : D → Bool, A'.acceptanceProb x = A.prob x {true} := by
  classical
  let Q := A.query; have hm'' : Q.m'' = 1 := ((isBitQuery_iff Q).mp hbit).1
  let H := hadamardOut Q hm''; have hH : ∀ w, H (H w) = w := hadamardOut_invol Q hm''
  let emb : Fin (2 ^ Q.m) ↪ Option D × Fin (2 ^ Q.m) :=
    ⟨fun k ↦ (if h : (registerEquiv Q.hm k).1 ∈ Q.Z ∧ (registerEquiv Q.hm k).2.1.val = 1 then
      some (Q.τ ⟨(registerEquiv Q.hm k).1, h.1⟩) else none, k), fun _ _ h ↦ congrArg Prod.snd h⟩
  have hconj (x : D → Bool) (v : QubitHilbert Q.m) :
      phaseOracle x (embedVec emb v) = embedVec emb (H (Q.unitary x (H v))) := by
    have ha := congrArg (fun U ↦ U v) (hadamardOut_conj Q hbit x)
    dsimp only [LinearIsometryEquiv.trans_apply] at ha
    rw [ha]; unfold phaseOracle bitQueryFlip; convert phaseFlip_embedVec emb _ _ (fun k ↦ ?_) v
    by_cases hk : (registerEquiv Q.hm k).1 ∈ Q.Z ∧ (registerEquiv Q.hm k).2.1.val = 1
    · rw [show (emb k).1 = some (Q.τ ⟨(registerEquiv Q.hm k).1, hk.1⟩) from
        dite_eq_iff.mpr (Or.inl ⟨hk, rfl⟩)]
      exact ⟨fun hx ↦ ⟨hk.1, hk.2, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    · rw [show (emb k).1 = none from dite_eq_iff.mpr (Or.inr ⟨hk, rfl⟩)]
      exact ⟨False.elim, fun ⟨hi, hb1, _⟩ ↦ hk ⟨hi, hb1⟩⟩
  let pre (j : Fin (A.numQueries + 1)) := if j.val = 0 then LinearIsometryEquiv.refl ℂ _ else H
  let post (j : Fin (A.numQueries + 1)) :=
    if j.val = A.numQueries then LinearIsometryEquiv.refl ℂ _ else H
  let A' : PhaseQueryAlgorithm D (Fin (2 ^ Q.m)) :=
    { numQueries := A.numQueries, initState := embedVec emb (EuclideanSpace.single A.initState 1)
      initState_norm := by rw [norm_embedVec]; simp [EuclideanSpace.single, PiLp.norm_single]
      unitaries := fun j ↦ extendUnitary emb (((pre j).trans (A.unitaries j)).trans (post j))
      acceptSet := (Finset.univ.filter fun k : Fin (2 ^ Q.m) ↦ A.output k = true).image emb }
  have hfinal (x : D → Bool) : A'.finalState x = embedVec emb (A.finalState x) := by
    have hstep (t : ℕ) (ht : t ≤ A.numQueries) : A'.stateAt x ⟨t, Nat.lt_succ_of_le ht⟩ =
        embedVec emb (post ⟨t, Nat.lt_succ_of_le ht⟩ (evalOpAux Q x t (fun j ↦ A.unitaries
          ⟨j.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans ht)⟩)
          (EuclideanSpace.single A.initState 1))) := by
      induction t with
      | zero =>
        change A'.stateAt x 0 = _; rw [A'.stateAt_zero x]
        dsimp [A']; rw [extendUnitary_embedVec]; simp [pre]
      | succ k ih =>
        rw [A'.stateAt_succ_nat x ht, ih (Nat.le_of_succ_le ht),
          show post ⟨k, _⟩ = H from ite_eq_right_iff.mpr fun heq ↦ absurd heq (Nat.ne_of_lt ht),
          hconj]
        change extendUnitary emb (((pre ⟨k + 1, _⟩).trans _).trans _) (embedVec emb _) = _
        rw [extendUnitary_embedVec, LinearIsometryEquiv.trans_apply,
          LinearIsometryEquiv.trans_apply, show pre ⟨k + 1, _⟩ = H from
            ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), hH, hH, evalOpAux_succ]
        rfl
    have hl := hstep A.numQueries le_rfl
    rw [show post ⟨A.numQueries, Nat.lt_succ_of_le le_rfl⟩ = LinearIsometryEquiv.refl ℂ _ from
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hl
    rw [A'.finalState_def, QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def]; exact hl
  refine ⟨A', rfl, fun x ↦ ?_⟩
  rw [A'.acceptanceProb_def, hfinal x, A.prob_def,
    Finset.sum_image fun _ _ _ _ h ↦ emb.injective h]
  exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ by rw [embedVec_mem]
/-! ### Bridged Ambainis Adversary and Grover Lower Bounds -/
/-- **Ambainis Unweighted Quantum Adversary Lower Bound for `PhaseQueryAlgorithm`**, derived
directly from `QuantumQuery.le_partialQueryComplexity_of_ambainisAdversary` via the phase-kickback
bridge. -/
theorem PhaseQueryAlgorithm.ambainis_adversary_lowerBound {D : Type u} {W : Type v}
    [Fintype D] [Nonempty D] [Fintype W] (A : PhaseQueryAlgorithm D W)
    {f : (D → Bool) → Bool} {P : Set (D → Bool)} [DecidableEq P] {ε : ℝ}
    (hA : A.ComputesWithError f P ε) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (X Y : Finset P) (hXY : ∀ x ∈ X, ∀ y ∈ Y, f x.val ≠ f y.val)
    (Rel : Finset (P × P)) (hRel_ne : Rel.Nonempty) (hRel_sub : ∀ p ∈ Rel, p.1 ∈ X ∧ p.2 ∈ Y)
    {m m' ℓ ℓ' : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ')
    (hm : ∀ x ∈ X, m ≤ (Y.filter fun y ↦ (x, y) ∈ Rel).card)
    (hm' : ∀ y ∈ Y, m' ≤ (X.filter fun x ↦ (x, y) ∈ Rel).card)
    (hℓ_bd : ∀ x ∈ X, ∀ d : D, (Y.filter fun y ↦ (x, y) ∈ Rel ∧ x.val d ≠ y.val d).card ≤ ℓ)
    (hℓ'_bd : ∀ y ∈ Y, ∀ d : D, (X.filter fun x ↦ (x, y) ∈ Rel ∧ x.val d ≠ y.val d).card ≤ ℓ') :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 * Real.sqrt ((m * m' : ℝ) / ((ℓ * ℓ' : ℕ) : ℝ)) ≤
      (A.numQueries : ℝ) :=
  (le_partialQueryComplexity_of_ambainisAdversary hε0 hε X Y hXY Rel hRel_ne hRel_sub
    hℓ hℓ' hm hm' hℓ_bd hℓ'_bd).trans
    (Nat.cast_le.mpr (partialQueryComplexity_le_of_phaseAlg A hA))
/-- **BBBV / Grover $\Omega(\sqrt{n})$ Unstructured Search Lower Bound for `PhaseQueryAlgorithm`**
on canonical `QuantumQuery.boolOr`, derived from `QuantumQuery.quantum_or_lower_bound` via the
phase-kickback bridge. -/
theorem PhaseQueryAlgorithm.groverSearch_sqrtN_queryLowerBound {W : Type v} [Fintype W]
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (A : PhaseQueryAlgorithm (Fin n) W)
    (hA : A.ComputesTotalWithError (boolOr n) ε) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 * Real.sqrt (n : ℝ) ≤ (A.numQueries : ℝ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (quantum_or_lower_bound hn hε0 hε).trans
    (Nat.cast_le.mpr (partialQueryComplexity_le_of_phaseAlg A hA))
end PhaseKickbackBridge
/-! ### BBCMW Polynomial Method and Parity Lower Bound -/
section BBCMWPolynomialMethod
/-- Embedding of a Boolean string `x : D → Bool` into a semiring `R` as `0`/`1` indicators. -/
def boolToRing {D : Type u} (R : Type v) [Semiring R] (x : D → Bool) : D → R :=
  fun i ↦ if x i then 1 else 0
/-- Definition equation for `boolToRing`. -/
theorem boolToRing_def {D : Type u} (R : Type v) [Semiring R] (x : D → Bool) :
    boolToRing R x = fun i ↦ if x i then 1 else 0 := by unfold boolToRing; rfl
/-- Coordinate application lemma for `boolToRing`. -/
@[simp] theorem boolToRing_apply {D : Type u} (R : Type v) [Semiring R] (x : D → Bool) (i : D) :
    boolToRing R x i = if x i then 1 else 0 := by unfold boolToRing; rfl
private def oracleSignPoly {D : Type u} : Option D → MvPolynomial D ℂ
  | none => 1 | some i => 1 - 2 * MvPolynomial.X i
/-- **BBCMW Amplitude Degree Bound**: `(A.stateAt x t).ofLp b` agrees on `D → Bool` with a
multivariate complex polynomial of total degree at most `t.val`. -/
theorem PhaseQueryAlgorithm.stateAt_amp_polyDegree_le {D : Type u} {W : Type v}
    [Fintype D] [Fintype W] (A : PhaseQueryAlgorithm D W)
    (t : Fin (A.numQueries + 1)) (b : Option D × W) :
    ∃ p : MvPolynomial D ℂ, p.totalDegree ≤ t.val ∧
      ∀ x : D → Bool, MvPolynomial.eval (boolToRing ℂ x) p = (A.stateAt x t).ofLp b := by
  classical
  have hdeg1 (o : Option D) : (oracleSignPoly o).totalDegree ≤ 1 := by
    cases o with | none => simp [oracleSignPoly] | some i =>
      rw [oracleSignPoly, sub_eq_add_neg]; refine (MvPolynomial.totalDegree_add _ _).trans ?_
      simp only [MvPolynomial.totalDegree_one, zero_le, max_eq_right]; rw [← neg_one_smul ℂ]
      exact (MvPolynomial.totalDegree_smul_le (-1) _).trans <|
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have h2 : (2 : MvPolynomial D ℂ) = MvPolynomial.C 2 :=
            (map_ofNat MvPolynomial.C 2).symm
          rw [h2, MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
  have hev1 (x : D → Bool) (o : Option D) : MvPolynomial.eval (boolToRing ℂ x)
      (oracleSignPoly o) = match o with | none => (1 : ℂ) | some i => if x i then -1 else 1 := by
    cases o with | none => simp [oracleSignPoly] | some i =>
      rw [oracleSignPoly, map_sub, map_one, map_mul, map_ofNat, MvPolynomial.eval_X]
      cases hx : x i <;> [simp [hx]; (simp [hx]; norm_num)]
  have hexp (U : EuclideanSpace ℂ (Option D × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option D × W))
      (w : EuclideanSpace ℂ (Option D × W)) (c : Option D × W) :
      (U w).ofLp c = ∑ d, w.ofLp d * (U (EuclideanSpace.single d 1)).ofLp c := by
    conv_lhs => rw [basis_sum_repr w, map_sum]
    simp only [LinearIsometryEquiv.map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
  suffices h : ∀ (k : ℕ) (hk : k < A.numQueries + 1) (b : Option D × W), ∃ p : MvPolynomial D ℂ,
      p.totalDegree ≤ k ∧ ∀ x : D → Bool, MvPolynomial.eval (boolToRing ℂ x) p =
        (A.stateAt x ⟨k, hk⟩).ofLp b from h t.val t.isLt b
  intro k; induction k with
  | zero =>
    intro _ b; refine ⟨MvPolynomial.C ((A.unitaries 0 A.initState).ofLp b), by simp, fun x ↦ ?_⟩
    rw [show (⟨0, _⟩ : Fin (A.numQueries + 1)) = 0 from rfl, A.stateAt_zero x]; simp
  | succ k ih =>
    intro hk b; have hk' : k < A.numQueries := Nat.lt_of_succ_lt_succ hk
    choose pc hdeg heval using ih (Nat.lt_succ_of_lt hk')
    refine ⟨∑ c, MvPolynomial.C ((A.unitaries ⟨k + 1, hk⟩ (EuclideanSpace.single c 1)).ofLp b) *
        (oracleSignPoly c.1 * pc c), MvPolynomial.totalDegree_finsetSum_le (fun c _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_mul _ _).trans
            ((add_le_add (hdeg1 c.1) (hdeg c)).trans_eq (Nat.add_comm 1 k)))), fun x ↦ ?_⟩
    rw [show A.stateAt x ⟨k + 1, hk⟩ = A.unitaries ⟨k + 1, hk⟩
        (phaseOracle x (A.stateAt x ⟨k, Nat.lt_succ_of_lt hk'⟩)) by
      simpa [Fin.succ, Fin.castSucc] using A.stateAt_succ x ⟨k, hk'⟩,
      hexp (A.unitaries ⟨k + 1, hk⟩), map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, map_mul, hev1, heval, phaseOracle_apply]; exact mul_comm _ _
private def mlRed {D : Type u} (p : MvPolynomial D ℝ) : MvPolynomial D ℝ :=
  ∑ m ∈ p.support,
    MvPolynomial.monomial (m.mapRange (fun k ↦ min k 1) (Nat.zero_min 1)) (p.coeff m)
private lemma mlRed_totDeg {D : Type u} (p : MvPolynomial D ℝ) :
    (mlRed p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_finsetSum_le fun m hm ↦
    (MvPolynomial.totalDegree_monomial_le _ _).trans <|
      ((Finset.sum_congr rfl fun _ _ ↦ Finsupp.mapRange_apply).trans_le <|
        (Finset.sum_le_sum_of_subset (f := fun i ↦ min (m i) 1) Finsupp.support_mapRange).trans
          (Finset.sum_le_sum fun _ _ ↦ min_le_left _ 1)).trans (MvPolynomial.le_totalDegree hm)
private lemma mlRed_degOf {D : Type u} (p : MvPolynomial D ℝ) (i : D) :
    (mlRed p).degreeOf i ≤ 1 := by
  classical
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun m _ ↦ ?_)
  rw [MvPolynomial.degreeOf_le_iff]; intro s hs
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs), Finsupp.mapRange_apply]
  exact min_le_right _ _
private lemma eval_mlRed {D : Type u} (p : MvPolynomial D ℝ) (x : D → Bool) :
    MvPolynomial.eval (boolToRing ℝ x) (mlRed p) = MvPolynomial.eval (boolToRing ℝ x) p := by
  rw [mlRed, map_sum, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod]; congr 1
  refine (Finset.prod_subset Finsupp.support_mapRange fun i _ hni ↦ by
    rw [Finsupp.notMem_support_iff.mp hni, pow_zero]).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [Finsupp.mapRange_apply]; cases hxi : x i
  · rcases Nat.eq_zero_or_pos (m i) with h0 | h1 <;>
      [simp [h0]; (rw [min_eq_right h1, pow_one, boolToRing_apply, hxi]; simp [zero_pow h1.ne'])]
  · simp [boolToRing_apply, hxi]
/-- **BBCMW Polynomial Method Theorem**: `A.acceptanceProb x` agrees on `D → Bool` with a real
multilinear polynomial `q` of total degree at most `2 * A.numQueries`. -/
theorem PhaseQueryAlgorithm.acceptanceProb_polyDegree_le_twoMulQueries {D : Type u} {W : Type v}
    [Fintype D] [Fintype W] (A : PhaseQueryAlgorithm D W) :
    ∃ q : MvPolynomial D ℝ, q.totalDegree ≤ 2 * A.numQueries ∧ (∀ i : D, q.degreeOf i ≤ 1) ∧
      ∀ x : D → Bool, MvPolynomial.eval (boolToRing ℝ x) q = A.acceptanceProb x := by
  classical
  choose p hp_deg hp_eval using fun b : Option D × W ↦
    A.stateAt_amp_polyDegree_le (Fin.last A.numQueries) b
  let qC : MvPolynomial D ℂ := ∑ b ∈ A.acceptSet, p b * MvPolynomial.map (starRingEnd ℂ) (p b)
  have hqC_deg : qC.totalDegree ≤ 2 * A.numQueries :=
    MvPolynomial.totalDegree_finsetSum_le fun b _ ↦ (MvPolynomial.totalDegree_mul _ _).trans <| by
      have hm : (MvPolynomial.map (starRingEnd ℂ) (p b)).totalDegree ≤ (p b).totalDegree :=
        Finset.sup_mono (MvPolynomial.support_map_subset _ _)
      have hpb : (p b).totalDegree ≤ A.numQueries := by simpa using hp_deg b
      omega
  have hprod_real (x : D → Bool) (m : D →₀ ℕ) : (∏ i ∈ m.support, boolToRing ℂ x i ^ m i) =
      ((∏ i ∈ m.support, boolToRing ℝ x i ^ m i : ℝ) : ℂ) := by
    push_cast; exact Finset.prod_congr rfl fun i _ ↦ by cases hxi : x i <;> simp [hxi]
  have hqC_eval (x : D → Bool) :
      MvPolynomial.eval (boolToRing ℂ x) qC = (A.acceptanceProb x : ℂ) := by
    rw [map_sum, A.acceptanceProb_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, hp_eval b x, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
      show ∑ d ∈ (p b).support, starRingEnd ℂ ((p b).coeff d) * (∏ i, boolToRing ℂ x i ^ d i) =
          starRingEnd ℂ ((A.finalState x).ofLp b) by
        rw [A.finalState_def, ← hp_eval b x, MvPolynomial.eval_eq, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsub : (∏ i, boolToRing ℂ x i ^ m i) = ∏ i ∈ m.support, boolToRing ℂ x i ^ m i :=
          (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
        rw [map_mul, hsub, hprod_real, Complex.conj_ofReal], A.finalState_def]
    simp [Complex.mul_conj']
  let qR : MvPolynomial D ℝ := ∑ m ∈ qC.support, MvPolynomial.monomial m (qC.coeff m).re
  refine ⟨mlRed qR, (mlRed_totDeg _).trans ((MvPolynomial.totalDegree_finsetSum_le fun m hm ↦
    (MvPolynomial.totalDegree_monomial_le m _).trans (MvPolynomial.le_totalDegree hm)).trans
      hqC_deg), mlRed_degOf _, fun x ↦ ?_⟩
  rw [eval_mlRed, map_sum, Finset.sum_congr rfl (fun m _ ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod, hprod_real, Complex.re_mul_ofReal] :
      ∀ m ∈ qC.support,
        MvPolynomial.eval (boolToRing ℝ x) (MvPolynomial.monomial m (qC.coeff m).re) =
        (qC.coeff m * ∏ i ∈ m.support, boolToRing ℂ x i ^ m i).re),
    ← Complex.re_sum, ← MvPolynomial.eval_eq, hqC_eval x, Complex.ofReal_re]
/-- **BBCMW Polynomial Method for Bit-Query Algorithms**: for any `IsBitQuery` algorithm `A`, the
acceptance probability `x ↦ A.prob x {true}` agrees on `D → Bool` with a real multilinear
polynomial of total degree at most `2 * A.numQueries`. -/
theorem bitQuery_prob_polyDegree_le_twoMulQueries {D : Type u}
    (A : QuantumAlgorithm D Bool Bool) (hbit : IsBitQuery A.query) :
    ∃ q : MvPolynomial D ℝ, q.totalDegree ≤ 2 * A.numQueries ∧ (∀ i : D, q.degreeOf i ≤ 1) ∧
      ∀ x : D → Bool, MvPolynomial.eval (boolToRing ℝ x) q = A.prob x {true} := by
  let A₀ : QuantumAlgorithm A.query.Z Bool Bool :=
    { query := { A.query with τ := id }, numQueries := A.numQueries, unitaries := A.unitaries
      initState := A.initState, output := A.output }
  have _ : Fintype A.query.Z := Fintype.ofFinite _
  obtain ⟨A', hnum, hprob⟩ := exists_phaseQueryAlgorithm_of_bitQuery A₀
    ((isBitQuery_iff A₀.query).mpr ((isBitQuery_iff A.query).mp hbit))
  obtain ⟨q₀, hdeg, _, heval⟩ := A'.acceptanceProb_polyDegree_le_twoMulQueries
  refine ⟨mlRed (MvPolynomial.rename A.query.τ q₀), (mlRed_totDeg _).trans
    ((MvPolynomial.totalDegree_rename_le _ _).trans (hnum ▸ hdeg)), mlRed_degOf _, fun x ↦ ?_⟩
  have hcomp : A₀.comapDomain A.query.τ = A := by
    rcases A with ⟨⟨m, m', m'', hm, Z, hZ, τ, β⟩, n, u, init, out⟩; rfl
  rw [eval_mlRed, MvPolynomial.eval_rename,
    show boolToRing ℝ x ∘ A.query.τ = boolToRing ℝ (x ∘ A.query.τ) from rfl, heval, hprob,
    ← QuantumAlgorithm.prob_comapDomain, hcomp]
private def indicatorVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool := fun i ↦ decide (i ∈ S)
private lemma powersetCard_subset_id {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    (((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun A ↦ S ⊆ A)).card : ℝ) *
        (∏ j ∈ Finset.range S.card, ((n : ℝ) - j)) =
      (n.choose k : ℝ) * (∏ j ∈ Finset.range S.card, ((k : ℝ) - j)) := by
  have hsn : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hdesc (m : ℕ) (hsm : S.card ≤ m) :
      (m.descFactorial S.card : ℝ) = ∏ j ∈ Finset.range S.card, ((m : ℝ) - j) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun _ hj ↦ Nat.cast_sub (le_trans (Finset.mem_range.mp hj).le hsm)
  by_cases hsk : S.card ≤ k
  · have hbij : ((Finset.powersetCard k Finset.univ).filter (fun A ↦ S ⊆ A)).card =
        ((Finset.univ \ S).powersetCard (k - S.card)).card := Finset.card_bij (fun A _ ↦ A \ S)
      (fun A hA ↦ Finset.mem_powersetCard.mpr ⟨fun _ hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        (Finset.mem_sdiff.mp hi).2⟩, by
          rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hA).2,
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2]⟩)
      (fun _ h₁ _ h₂ heq ↦ by rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₁).2,
        ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₂).2, heq])
      (fun B hB ↦ by
        obtain ⟨hB1, hB2⟩ := Finset.mem_powersetCard.mp hB
        have hd : Disjoint S B := Finset.disjoint_left.mpr fun _ hi hBi ↦
          (Finset.mem_sdiff.mp (hB1 hBi)).2 hi
        exact ⟨S ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_union_of_disjoint hd, hB2]; omega⟩, Finset.subset_union_left⟩,
          Finset.union_sdiff_cancel_left hd⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, ← hdesc n hsn, ← hdesc k hsk]
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_factorial_mul_choose n,
        Nat.descFactorial_eq_factorial_mul_choose k]
      linear_combination Nat.factorial S.card * (Nat.choose_mul hsk (n := n)).symm :
        (n - S.card).choose (k - S.card) * n.descFactorial S.card =
          n.choose k * k.descFactorial S.card)
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun A hA hSA ↦
        hsk ((Finset.card_le_card hSA).trans_eq (Finset.mem_powersetCard.mp hA).2)),
      Nat.cast_zero, zero_mul, Finset.prod_eq_zero (Finset.mem_range.mpr
        (Nat.lt_of_not_ge hsk)) (sub_self (k : ℝ)), mul_zero]
/-- **Exact $\lceil n/2 \rceil$ Phase-Oracle Query Lower Bound for Parity** on canonical
`BooleanFunction.parity`. -/
theorem parity_phaseQueryLowerBound {W : Type v} [Fintype W] (n : ℕ) {ε : ℝ}
    (A : PhaseQueryAlgorithm (Fin n) W)
    (hA : A.ComputesTotalWithError BooleanFunction.parity ε) (hε : ε < 1 / 2) :
    n ≤ 2 * A.numQueries := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact Nat.zero_le _
  obtain ⟨q, hq_deg, hq_ml, hq_eval⟩ := A.acceptanceProb_polyDegree_le_twoMulQueries
  let falling (s : ℕ) : Polynomial ℝ :=
    ∏ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (j : ℝ))
  have hfall_deg (s : ℕ) : (falling s).natDegree ≤ s := by
    induction s with | zero => simp [falling] | succ s ih =>
      rw [show falling (s + 1) = falling s * (Polynomial.X - Polynomial.C (s : ℝ)) from
        Finset.prod_range_succ _ s]
      exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X_sub_C]; omega)
  let denom (S : Finset (Fin n)) : ℝ := ∏ j ∈ Finset.range S.card, ((n : ℝ) - j)
  have hdenom_ne (S : Finset (Fin n)) : denom S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (by exact_mod_cast (lt_of_lt_of_le (Finset.mem_range.mp hj)
      ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))).ne')
  let Q : Polynomial ℝ :=
    ∑ m ∈ q.support, Polynomial.C (q.coeff m / denom m.support) * falling m.support.card
  have hQ_deg : Q.natDegree ≤ 2 * A.numQueries := Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm ↦ Polynomial.natDegree_mul_le.trans <| by
      rw [Polynomial.natDegree_C, zero_add]
      have hcard : m.support.card = m.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum, Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hp : 0 < m i := (Finsupp.mem_support_iff.mp hi).bot_lt
        have hl : m i ≤ 1 := (MvPolynomial.monomial_le_degreeOf i hm).trans (hq_ml i); omega
      exact (hfall_deg _).trans (hcard ▸ (MvPolynomial.le_totalDegree hm).trans hq_deg)
  have hQ_avg (k : ℕ) : (n.choose k : ℝ) * Q.eval (k : ℝ) =
      ∑ B ∈ Finset.powersetCard k Finset.univ, A.acceptanceProb (indicatorVec B) := by
    change (n.choose k : ℝ) * (∑ m ∈ q.support, Polynomial.C (q.coeff m / denom m.support) *
      falling m.support.card).eval (k : ℝ) = _
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp only [Polynomial.coe_evalRingHom,
      Finset.mul_sum]
    have heval_sum : ∑ B ∈ Finset.powersetCard k Finset.univ, A.acceptanceProb (indicatorVec B) =
        ∑ B ∈ Finset.powersetCard k Finset.univ, ∑ m ∈ q.support, q.coeff m *
          (if m.support ⊆ B then (1 : ℝ) else 0) := Finset.sum_congr rfl fun B _ ↦ by
      rw [← hq_eval (indicatorVec B), MvPolynomial.eval_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1; by_cases hmB : m.support ⊆ B
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmB h]
        exact Finset.prod_eq_one fun i hi ↦ by simp [indicatorVec, boolToRing_apply, hmB hi]
      · obtain ⟨i, him, hiB⟩ := Finset.not_subset.mp hmB
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmB]
        exact Finset.prod_eq_zero him (by simp [indicatorVec, boolToRing_apply, hiB,
          zero_pow (Finsupp.mem_support_iff.mp him)])
    rw [heval_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, show (falling m.support.card).eval (k : ℝ) =
        ∏ j ∈ Finset.range m.support.card, ((k : ℝ) - j) by
      rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by simp]
    rw [show ∑ x ∈ Finset.powersetCard k Finset.univ, q.coeff m *
        (if m.support ⊆ x then (1 : ℝ) else 0) = q.coeff m *
        (((Finset.powersetCard k Finset.univ).filter (fun B ↦ m.support ⊆ B)).card : ℝ) by
      rw [← Finset.mul_sum, Finset.sum_boole],
      show (n.choose k : ℝ) * (q.coeff m / denom m.support *
        ∏ j ∈ Finset.range m.support.card, ((k : ℝ) - j)) = q.coeff m * ((n.choose k : ℝ) *
          ∏ j ∈ Finset.range m.support.card, ((k : ℝ) - j)) / denom m.support by ring,
      ← powersetCard_subset_id m.support k, mul_div_assoc, mul_div_cancel_right₀ _ (hdenom_ne _)]
  have hpar_ind (S : Finset (Fin n)) :
      BooleanFunction.parity (indicatorVec S) = decide (S.card % 2 = 1) := by
    simp [BooleanFunction.parity_def, BooleanFunction.boolSupport_def, indicatorVec]
  have hQ_sign (k : ℕ) (hk : k ≤ n) :
      (k % 2 = 0 → Q.eval (k : ℝ) ≤ ε) ∧ (k % 2 = 1 → 1 - ε ≤ Q.eval (k : ℝ)) :=
    ⟨fun hev ↦ le_of_mul_le_mul_left ((hQ_avg k).trans_le (Finset.sum_le_sum fun B hB ↦
        ((A.computesTotalWithError_iff _ _).mp hA (indicatorVec B)).2 (by
          rw [hpar_ind, (Finset.mem_powersetCard.mp hB).2, hev]; decide)) |>.trans_eq (by
        simp [Finset.card_powersetCard, nsmul_eq_mul])) (by exact_mod_cast Nat.choose_pos hk),
      fun hodd ↦ le_of_mul_le_mul_left (le_trans (by simp [Finset.card_powersetCard, nsmul_eq_mul,
          mul_sub, mul_one]) ((Finset.sum_le_sum fun B hB ↦
          ((A.computesTotalWithError_iff _ _).mp hA (indicatorVec B)).1
            (by rw [hpar_ind, (Finset.mem_powersetCard.mp hB).2, hodd]; decide)).trans_eq
          (hQ_avg k).symm)) (by exact_mod_cast Nat.choose_pos hk)⟩
  let R : Polynomial ℝ := Q - Polynomial.C (1 / 2 : ℝ)
  have hR_deg : R.natDegree ≤ 2 * A.numQueries :=
    (sub_eq_add_neg Q _ ▸ Polynomial.natDegree_add_le _ _).trans (by simpa using hQ_deg)
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have hv := congr_arg (fun P : Polynomial ℝ ↦ P.eval 0) h0
    have h0' : Q.eval (0 : ℝ) ≤ ε := by simpa using (hQ_sign 0 (Nat.zero_le n)).1 rfl
    simp [R] at hv; linarith
  have hroots (k : ℕ) (hk : k ∈ Finset.range n) :
      ∃ r ∈ Set.Ioo (k : ℝ) (k + 1 : ℝ), r ∈ R.roots := by
    have hk1 : k + 1 ≤ n := Finset.mem_range.mp hk
    have hRk (t : ℝ) : R.eval t = Q.eval t - 1 / 2 := by simp [R]
    rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
    · obtain ⟨r, hr, hev⟩ := intermediate_value_Ioo (by exact_mod_cast Nat.le_succ k)
        (R.continuous.continuousOn (s := Set.Icc (k : ℝ) (k + 1 : ℝ))) (by rw [hRk, hRk]; exact
          ⟨by linarith [(hQ_sign k (by omega)).1 hpar],
            by have := (hQ_sign (k + 1) hk1).2 (by omega); push_cast at this; linarith⟩ :
          (0 : ℝ) ∈ Set.Ioo _ _)
      exact ⟨r, hr, (Polynomial.mem_roots hR_ne).mpr hev⟩
    · obtain ⟨r, hr, hev⟩ := intermediate_value_Ioo' (by exact_mod_cast Nat.le_succ k)
        (R.continuous.continuousOn (s := Set.Icc (k : ℝ) (k + 1 : ℝ))) (by rw [hRk, hRk]; exact
          ⟨by have := (hQ_sign (k + 1) hk1).1 (by omega); push_cast at this; linarith,
            by linarith [(hQ_sign k (by omega)).2 hpar]⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
      exact ⟨r, hr, (Polynomial.mem_roots hR_ne).mpr hev⟩
  choose root hroot_Ioo hroot_mem using fun k : { k // k ∈ Finset.range n } ↦ hroots k.val
      k.property
  have hinj : Function.Injective root := fun a b h ↦ by
    by_contra hne; rcases lt_or_gt_of_ne (fun e ↦ hne (Subtype.ext e)) with hlt | hgt
    · exact absurd h (ne_of_lt ((hroot_Ioo a).2.trans (lt_of_le_of_lt
        (by exact_mod_cast hlt : (a.val : ℝ) + 1 ≤ b.val) (hroot_Ioo b).1)))
    · exact absurd h (ne_of_gt ((hroot_Ioo b).2.trans (lt_of_le_of_lt
        (by exact_mod_cast hgt : (b.val : ℝ) + 1 ≤ a.val) (hroot_Ioo a).1)))
  classical
  have hcard : n ≤ R.roots.toFinset.card := by
    rw [← Finset.card_range n, ← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun k ↦ ⟨root k, Multiset.mem_toFinset.mpr (hroot_mem k)⟩)
      (fun _ _ h ↦ hinj (congr_arg Subtype.val h))
  exact (hcard.trans (Multiset.toFinset_card_le R.roots)).trans
    ((Polynomial.card_roots' R).trans hR_deg)
/-- Ceiling phase-oracle query lower bound `(n + 1) / 2 ≤ A.numQueries` for `n`-bit parity. -/
theorem parity_ceil_phaseQueryLowerBound {W : Type v} [Fintype W] (n : ℕ) {ε : ℝ}
    (A : PhaseQueryAlgorithm (Fin n) W)
    (hA : A.ComputesTotalWithError BooleanFunction.parity ε) (hε : ε < 1 / 2) :
    (n + 1) / 2 ≤ A.numQueries := by have h := parity_phaseQueryLowerBound n A hA hε; omega
/-- **Exact $\lceil n/2 \rceil$ Bit-Query Complexity Lower Bound for Parity** on canonical
`QuantumQuery.bitQueryComplexity` and `BooleanFunction.parity`, proved via the phase-kickback
bridge. -/
theorem bitQueryComplexity_parity_lowerBound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) : (n + 1) / 2 ≤ bitQueryComplexity ε
      (Set.univ : Set (Fin n → Bool)) (fun x ↦ BooleanFunction.parity x.val) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [bitQueryComplexity_def]; refine le_csInf ?_ ?_
  · obtain ⟨A, hbit, hnum, hprob⟩ := exists_bitQuery_alg_of_fintype
      (Set.univ : Set (Fin n → Bool)) (fun x ↦ BooleanFunction.parity x.val)
    exact ⟨Fintype.card (Fin n), A, hbit, fun x ↦ by rw [hprob x]; linarith, hnum.le⟩
  · rintro t ⟨A, hbit, hprob, hle⟩
    obtain ⟨A', hnum, hacc⟩ := exists_phaseQueryAlgorithm_of_bitQuery A hbit
    have hcomp : A'.ComputesTotalWithError BooleanFunction.parity ε := by
      rw [PhaseQueryAlgorithm.computesTotalWithError_iff]; intro x; have hx := hprob ⟨x, trivial⟩
      refine ⟨fun ht ↦ by rw [hacc x]; simpa [ht] using hx, fun hf ↦ ?_⟩
      have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
      rw [hf, hcompl, A.prob_compl, ← hacc x] at hx; linarith
    exact (parity_ceil_phaseQueryLowerBound n A' hcomp hε).trans (hnum.trans_le hle)
end BBCMWPolynomialMethod
/-! ### Exact 1-Query Separations: Deutsch--Jozsa and Bernstein--Vazirani -/
section OneQuerySeparations
private def boolDot {m : ℕ} (z y : Fin m → Bool) : ℕ := ∑ i : Fin m, if z i && y i then 1 else 0
private lemma inv_sqrt_2pow_sq (m : ℕ) :
    ((1 / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) * ((1 / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) =
      ((1 / (2 : ℝ) ^ m : ℝ) : ℂ) := by
  exact_mod_cast (by rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)] :
    (1 / Real.sqrt ((2 : ℝ) ^ m)) * (1 / Real.sqrt ((2 : ℝ) ^ m)) = 1 / (2 : ℝ) ^ m)
private lemma sum_neg1_pow_dot (m : ℕ) (a : Fin m → Bool) :
    ∑ y : Fin m → Bool, (-1 : ℂ) ^ boolDot a y =
      if a = (fun _ ↦ false) then (2 : ℂ) ^ m else 0 := by
  induction m with
  | zero =>
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by ext i; exact i.elim0) h,
      (by ext; simp [funext_iff] : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i ↦ i.elim0}),
      Finset.sum_singleton]; simp [boolDot]
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      ⟨fun y ↦ (y 0, fun i ↦ y i.succ), fun p ↦ Fin.cons p.1 p.2,
        fun y ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i, fun ⟨_, _⟩ ↦ by ext <;> rfl⟩
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]; let a' : Fin m → Bool := fun i ↦ a i.succ
    have hsum : ∑ b : Bool, ∑ y' : Fin m → Bool, (-1 : ℂ) ^ boolDot a (e.symm (b, y')) =
        (∑ b : Bool, (-1 : ℂ) ^ (if a 0 && b then 1 else 0)) *
          ∑ y' : Fin m → Bool, (-1 : ℂ) ^ boolDot a' y' := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y' _ ↦ by
        rw [show boolDot a (e.symm (b, y')) = (if a 0 && b then 1 else 0) + boolDot a' y' from
          Fin.sum_univ_succ _, pow_add]
    rw [hsum, ih a']; cases ha0 : a 0
    · rw [show (∑ b : Bool, (-1 : ℂ) ^ (if false && b then 1 else 0)) = 2 by simp]
      by_cases ha' : a' = (fun _ ↦ false)
      · have ha : a = (fun _ ↦ false) := by ext i; exact Fin.cases ha0 (fun j ↦ congr_fun ha' j) i
        simp [ha, ha', pow_succ']
      · simp [show a ≠ (fun _ ↦ false) from fun h ↦ ha' (by ext j; exact congr_fun h j.succ), ha']
    · have hne : a ≠ (fun _ ↦ false) := fun h ↦ by have := congr_fun h 0; simp_all
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        show (∑ b : Bool, (-1 : ℂ) ^ (if true && b then 1 else 0)) = 0 by norm_num, zero_mul]
private def whFun (m : ℕ) (v : EuclideanSpace ℂ (Option (Fin m → Bool) × Unit)) :
    EuclideanSpace ℂ (Option (Fin m → Bool) × Unit) :=
  WithLp.toLp 2 fun b ↦ match b.1 with
    | none => v.ofLp (none, ())
    | some z => ((1 / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) *
        ∑ y : Fin m → Bool, (-1 : ℂ) ^ boolDot z y * v.ofLp (some y, ())
private lemma whFun_invol (m : ℕ) (v : EuclideanSpace ℂ (Option (Fin m → Bool) × Unit)) :
    whFun m (whFun m v) = v := by
  ext ⟨b, w⟩; obtain rfl : w = () := Subsingleton.elim _ _; cases b with
  | none => simp [whFun]
  | some z =>
    simp only [whFun]
    have hmul (u y : Fin m → Bool) : (-1 : ℂ) ^ boolDot z y * (-1 : ℂ) ^ boolDot y u =
        (-1 : ℂ) ^ boolDot (fun i ↦ xor (z i) (u i)) y := by
      rw [← pow_add, neg_one_pow_eq_ite, neg_one_pow_eq_ite]
      suffices hm : (boolDot z y + boolDot y u) % 2 = boolDot (fun i ↦ xor (z i) (u i)) y % 2 by
        simp [Nat.even_iff, hm]
      rw [boolDot, boolDot, boolDot, ← Finset.sum_add_distrib, Finset.sum_nat_mod,
        Finset.sum_nat_mod (s := Finset.univ)
          (f := fun i ↦ if xor (z i) (u i) && y i then 1 else 0)]
      exact congr_arg (· % 2) (Finset.sum_congr rfl fun i _ ↦ by
        cases z i <;> cases y i <;> cases u i <;> decide)
    have hexp : ∑ y : Fin m → Bool, (-1 : ℂ) ^ boolDot z y * (((1 / Real.sqrt ((2 : ℝ) ^ m) : ℝ) :
          ℂ) * ∑ u : Fin m → Bool, (-1 : ℂ) ^ boolDot y u * v.ofLp (some u, ())) =
        ((1 / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) * ∑ u : Fin m → Bool,
          (∑ y : Fin m → Bool, (-1 : ℂ) ^ boolDot (fun i ↦ xor (z i) (u i)) y) *
            v.ofLp (some u, ()) := by
      simp_rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ boolDot z _), mul_assoc, ← Finset.mul_sum]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by rw [← mul_assoc, hmul u y]
    have hsum_u : ∑ u : Fin m → Bool, (∑ y : Fin m → Bool,
          (-1 : ℂ) ^ boolDot (fun i ↦ xor (z i) (u i)) y) * v.ofLp (some u, ()) =
        (2 : ℂ) ^ m * v.ofLp (some z, ()) := by
      rw [Finset.sum_eq_single z]
      · simp [sum_neg1_pow_dot]
      · intro u _ huz
        have hne : (fun i ↦ xor (z i) (u i)) ≠ fun _ ↦ false := fun h ↦ huz (by
          ext i; have hi := congr_fun h i; cases hzi : z i <;> cases hui : u i <;> simp_all)
        simp [sum_neg1_pow_dot, hne]
      · exact fun hz ↦ (hz (Finset.mem_univ z)).elim
    rw [hexp, hsum_u, ← mul_assoc, ← mul_assoc, inv_sqrt_2pow_sq,
      (by exact_mod_cast one_div_mul_cancel (by positivity : (2 : ℝ) ^ m ≠ 0) :
        ((1 / (2 : ℝ) ^ m : ℝ) : ℂ) * (2 : ℂ) ^ m = 1), one_mul]
/-- The unitary Walsh--Hadamard transform on `EuclideanSpace ℂ (Option (Fin m → Bool) × Unit)`. -/
def walshHadamard (m : ℕ) : EuclideanSpace ℂ (Option (Fin m → Bool) × Unit) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Option (Fin m → Bool) × Unit) where
  toLinearMap :=
    { toFun := whFun m
      map_add' := fun _ _ ↦ by
        ext ⟨b, _⟩; cases b <;> simp [whFun, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext ⟨b, _⟩; cases b with | none => simp [whFun] | some z =>
        simp only [whFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show ∑ y : Fin m → Bool, (-1 : ℂ) ^ boolDot z y * (c * v.ofLp (some y, ())) =
          c * ∑ y : Fin m → Bool, (-1 : ℂ) ^ boolDot z y * v.ofLp (some y, ()) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring }
  invFun := whFun m; left_inv := whFun_invol m; right_inv := whFun_invol m
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hsymm (u w : EuclideanSpace ℂ (Option (Fin m → Bool) × Unit)) :
        ⟪whFun m u, w⟫_ℂ = ⟪u, whFun m w⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Fintype.sum_prod_type,
        Fintype.sum_unique, Fintype.sum_option]
      congr 1; simp only [whFun, map_mul, Complex.conj_ofReal, map_sum, map_pow,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      rw [show (starRingEnd ℂ) (-1 : ℂ) = (-1 : ℂ) by simp, show boolDot z y = boolDot y z from
        Finset.sum_congr rfl fun _ _ ↦ by rw [Bool.and_comm]]; ring
    exact_mod_cast (calc (‖whFun m v‖ : ℂ) ^ 2 = ⟪whFun m v, whFun m v⟫_ℂ :=
          (@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (whFun m v)).symm
      _ = ⟪v, v⟫_ℂ := by rw [hsymm v (whFun m v), whFun_invol]
      _ = (‖v‖ : ℂ) ^ 2 := @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ v)
/-- `walshHadamard` fixes the workspace coordinate `(none, ())`. -/
@[simp] theorem walshHadamard_apply_none (m : ℕ)
    (v : EuclideanSpace ℂ (Option (Fin m → Bool) × Unit)) :
    (walshHadamard m v).ofLp (none, ()) = v.ofLp (none, ()) := by unfold walshHadamard whFun; rfl
/-- Coordinate formula for `walshHadamard` on query basis indices `(some z, ())`. -/
@[simp] theorem walshHadamard_apply_some (m : ℕ)
    (v : EuclideanSpace ℂ (Option (Fin m → Bool) × Unit)) (z : Fin m → Bool) :
    (walshHadamard m v).ofLp (some z, ()) = ((1 / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) *
        ∑ y : Fin m → Bool,
          (if (∑ i : Fin m, if z i && y i then 1 else 0) % 2 = 1 then (-1 : ℂ) else 1) *
            v.ofLp (some y, ()) := by
  change (whFun m v).ofLp (some z, ()) = _; dsimp only [whFun]; congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1; rw [neg_one_pow_eq_ite]
  rcases Nat.mod_two_eq_zero_or_one (boolDot z y) with h | h
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (Nat.even_iff.mpr h)).elim),
      ite_eq_right_iff.mpr (fun h1 ↦ by rw [boolDot] at h; omega)]
  · rw [ite_eq_right_iff.mpr (fun hev ↦ by simp [Nat.even_iff, h] at hev),
      ite_eq_left_iff.mpr (fun hn ↦ (hn (by simpa [boolDot] using h)).elim)]
/-- `walshHadamard m` is self-inverse (`symm = self`). -/
@[simp] theorem walshHadamard_symm (m : ℕ) : (walshHadamard m).symm = walshHadamard m := by
  ext v ⟨b, _⟩; cases b <;> rfl
/-- Applying `walshHadamard m` twice returns the original vector. -/
@[simp] theorem walshHadamard_involutive (m : ℕ)
    (v : EuclideanSpace ℂ (Option (Fin m → Bool) × Unit)) :
    walshHadamard m (walshHadamard m v) = v := (walshHadamard m).symm_apply_apply v
/-- Predicate asserting that a Boolean function `f : (Fin m → Bool) → Bool` is constant. -/
def isConstantBool (m : ℕ) (f : (Fin m → Bool) → Bool) : Prop := ∀ x y : Fin m → Bool, f x = f y
/-- Definition equation for `isConstantBool`. -/
theorem isConstantBool_def (m : ℕ) (f : (Fin m → Bool) → Bool) :
    isConstantBool m f = ∀ x y : Fin m → Bool, f x = f y := by unfold isConstantBool; rfl
/-- Predicate asserting that a Boolean function `f : (Fin m → Bool) → Bool` is balanced. -/
def isBalancedBool (m : ℕ) (f : (Fin m → Bool) → Bool) : Prop :=
  (Finset.univ.filter (fun y : Fin m → Bool ↦ f y = true)).card * 2 = 2 ^ m
/-- Definition equation for `isBalancedBool`. -/
theorem isBalancedBool_def (m : ℕ) (f : (Fin m → Bool) → Bool) : isBalancedBool m f =
    ((Finset.univ.filter (fun y : Fin m → Bool ↦ f y = true)).card * 2 = 2 ^ m) := by
  unfold isBalancedBool; rfl
/-- The Deutsch--Jozsa promise set consisting of constant and balanced Boolean functions. -/
def deutschJozsaPromise (m : ℕ) : Set ((Fin m → Bool) → Bool) :=
  { f | isConstantBool m f ∨ isBalancedBool m f }
/-- Definition equation for `deutschJozsaPromise`. -/
theorem deutschJozsaPromise_def (m : ℕ) :
    deutschJozsaPromise m = { f | isConstantBool m f ∨ isBalancedBool m f } := by
  unfold deutschJozsaPromise; rfl
/-- Target Boolean classification for Deutsch--Jozsa: `false` on constant, `true` on balanced. -/
def deutschJozsaFn (m : ℕ) (f : (Fin m → Bool) → Bool) : Bool := by
  classical exact decide (isBalancedBool m f)
private lemma finalState_oneQ {D : Type u} {W : Type v} [Fintype D] [Fintype W]
    (A : PhaseQueryAlgorithm D W) (hnum : A.numQueries = 1) (x : D → Bool) :
    A.finalState x = A.unitaries ⟨1, by omega⟩ (phaseOracle x (A.unitaries 0 A.initState)) := by
  rw [PhaseQueryAlgorithm.finalState_def, show Fin.last A.numQueries = (⟨0, by omega⟩ :
    Fin A.numQueries).succ from Fin.ext hnum, A.stateAt_succ, show (⟨0, by omega⟩ :
    Fin A.numQueries).castSucc = 0 from Fin.ext rfl, A.stateAt_zero]; rfl
private def walshAlg (m : ℕ) (acc : Finset (Option (Fin m → Bool) × Unit)) :
    PhaseQueryAlgorithm (Fin m → Bool) Unit where
  numQueries := 1; initState := EuclideanSpace.single (some (fun _ ↦ false), ()) 1
  initState_norm := by simp [EuclideanSpace.single, PiLp.norm_single]
  unitaries := fun _ ↦ walshHadamard m; acceptSet := acc
private lemma walsh_unif (m : ℕ) (y : Fin m → Bool) :
    (walshHadamard m (EuclideanSpace.single (some (fun _ ↦ false), ()) 1)).ofLp (some y, ()) =
      ((1 / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) := by
  rw [walshHadamard_apply_some]; simp [EuclideanSpace.single]
/-- **Exact 1-Query Deutsch--Jozsa Algorithm** in the phase-oracle model. -/
theorem deutschJozsa_oneQuery (m : ℕ) :
    ∃ A : PhaseQueryAlgorithm (Fin m → Bool) Unit,
      A.numQueries = 1 ∧ A.ComputesWithError (deutschJozsaFn m) (deutschJozsaPromise m) 0 := by
  classical
  let z0 : Fin m → Bool := fun _ ↦ false; let A := walshAlg m (Finset.univ \ {(some z0, ())})
  refine ⟨A, rfl, ?_⟩; rw [PhaseQueryAlgorithm.computesWithError_iff]; intro f hf
  have hza : (A.finalState f).ofLp (some z0, ()) =
      ((1 / (2 : ℝ) ^ m : ℝ) : ℂ) * ∑ y : Fin m → Bool, (if f y then (-1 : ℂ) else 1) := by
    rw [finalState_oneQ A rfl f, show A.unitaries ⟨1, _⟩ = walshHadamard m from rfl,
      show A.unitaries 0 = walshHadamard m from rfl, show A.initState = EuclideanSpace.single
        (some z0, ()) 1 from rfl, walshHadamard_apply_some, Finset.sum_congr rfl (fun y _ ↦ by
        rw [Finset.sum_eq_zero (fun i _ ↦ by simp [z0]), Nat.zero_mod, ite_eq_right_iff.mpr
          (fun h ↦ by cases h), one_mul, phaseOracle_apply_some, walsh_unif]),
      ← Finset.sum_mul, mul_comm (∑ y, _), ← mul_assoc, inv_sqrt_2pow_sq]
  have hpz : A.acceptanceProb f = 1 - ‖(A.finalState f).ofLp (some z0, ())‖ ^ 2 := by
    rw [PhaseQueryAlgorithm.acceptanceProb_def]
    have hs := Finset.sum_sdiff (Finset.singleton_subset_iff.mpr (Finset.mem_univ (some z0, ())))
      (f := fun b ↦ ‖(A.finalState f).ofLp b‖ ^ 2)
    rw [A.sum_norm_sq_finalState f, Finset.sum_singleton] at hs
    change ∑ b ∈ Finset.univ \ {(some z0, ())}, ‖(A.finalState f).ofLp b‖ ^ 2 = _; linarith
  have hbal (hb : isBalancedBool m f) :
      (∑ y : Fin m → Bool, (if f y then (-1 : ℂ) else 1)) = 0 := by
    rw [isBalancedBool_def] at hb; let S := Finset.univ.filter (fun y : Fin m → Bool ↦ f y = true)
    have hsp : ∑ y : Fin m → Bool, (if f y then (-1 : ℂ) else 1) =
        (∑ _y ∈ S, (-1 : ℂ)) + ∑ _y ∈ Finset.univ \ S, (1 : ℂ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S) (f := fun y ↦ if f y then (-1 : ℂ) else 1),
        add_comm]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2])
        (Finset.sum_congr rfl fun y hy ↦ by
          have h := (Finset.mem_sdiff.mp hy).2; simp [S, Finset.mem_filter] at h; simp [h])
    rw [hsp, Finset.sum_const, Finset.sum_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_neg, mul_one,
      Nat.cast_sub ((Finset.card_le_univ S).trans_eq (by simp))]
    push_cast; linear_combination -(by exact_mod_cast hb : (S.card : ℂ) * 2 = (2 : ℂ) ^ m)
  have hcst (hc : isConstantBool m f) : A.acceptanceProb f = 0 := by
    rw [isConstantBool_def] at hc; rw [hpz, hza, show (∑ y : Fin m → Bool,
      if f y then (-1 : ℂ) else 1) = (2 : ℂ) ^ m * (if f z0 then (-1 : ℂ) else 1) by
        simp_rw [fun y ↦ hc y z0, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl,
      ← mul_assoc, (by exact_mod_cast one_div_mul_cancel (by positivity : (2 : ℝ) ^ m ≠ 0) :
        ((1 / (2 : ℝ) ^ m : ℝ) : ℂ) * (2 : ℂ) ^ m = 1), one_mul,
      (by cases f z0 <;> simp : ‖(if f z0 then (-1 : ℂ) else 1)‖ = 1)]; norm_num
  refine ⟨fun ht ↦ ?_, fun hfl ↦ ?_⟩
  · have hb : isBalancedBool m f := by
      by_contra hnb; exact Bool.false_ne_true
        ((by unfold deutschJozsaFn; rw [decide_eq_false hnb] :
          deutschJozsaFn m f = false).symm.trans ht)
    rw [hpz, hza, hbal hb]; simp
  · have hnbal : ¬isBalancedBool m f := fun hb ↦
      Bool.false_ne_true (hfl.symm.trans (by unfold deutschJozsaFn; rw [decide_eq_true hb]))
    rcases hf with hc | hb <;> [rw [hcst hc]; exact (hnbal hb).elim]
/-- Exact $0$-error bit-query complexity upper bound `≤ 1` for Deutsch--Jozsa. -/
theorem bitQueryComplexity_deutschJozsa_le_one (m : ℕ) :
    bitQueryComplexity 0 (deutschJozsaPromise m)
      (fun f : deutschJozsaPromise m ↦ deutschJozsaFn m f.val) ≤ 1 := by
  obtain ⟨A, hnum, hcomp⟩ := deutschJozsa_oneQuery m
  exact (bitQueryComplexity_le_of_phaseAlg A hcomp).trans_eq hnum
/-- The linear inner-product Boolean oracle `y ↦ ⟨s, y⟩ mod 2` for `s : Fin m → Bool`. -/
def bernsteinVaziraniOracle {m : ℕ} (s : Fin m → Bool) (y : Fin m → Bool) : Bool :=
  decide (boolDot s y % 2 = 1)
/-- Definition equation for `bernsteinVaziraniOracle`. -/
theorem bernsteinVaziraniOracle_def {m : ℕ} (s y : Fin m → Bool) :
    bernsteinVaziraniOracle s y =
      decide ((∑ i : Fin m, if s i && y i then 1 else 0) % 2 = 1) := by
  unfold bernsteinVaziraniOracle boolDot; rfl
private lemma bv_final (m : ℕ) (acc : Finset (Option (Fin m → Bool) × Unit)) (s : Fin m → Bool) :
    (walshAlg m acc).finalState (bernsteinVaziraniOracle s) =
      EuclideanSpace.single (some s, ()) 1 := by
  rw [finalState_oneQ (walshAlg m acc) rfl]
  suffices hmid : phaseOracle (bernsteinVaziraniOracle s) (walshHadamard m
      (EuclideanSpace.single (some (fun _ ↦ false), ()) 1)) = walshHadamard m
      (EuclideanSpace.single (some s, ()) 1) by
    simpa [walshAlg] using congrArg (walshHadamard m) hmid
  ext ⟨b, w⟩; obtain rfl : w = () := Subsingleton.elim _ _; cases b with
  | none => simp [EuclideanSpace.single]
  | some y =>
    rw [phaseOracle_apply_some, walsh_unif m y, walshHadamard_apply_some]
    simp_rw [show ∀ u : Fin m → Bool, (EuclideanSpace.single (some s, ()) (1 : ℂ) :
        EuclideanSpace ℂ (Option (Fin m → Bool) × Unit)).ofLp (some u, ()) =
          if u = s then 1 else 0 from fun u ↦ by simp [EuclideanSpace.single],
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hor : bernsteinVaziraniOracle s y = decide (boolDot y s % 2 = 1) := by
      unfold bernsteinVaziraniOracle
      rw [show boolDot s y = boolDot y s from
        Finset.sum_congr rfl fun _ _ ↦ by rw [Bool.and_comm]]
    change _ = ((1 / Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ) *
      (if boolDot y s % 2 = 1 then (-1 : ℂ) else 1)
    rw [hor]; cases h : decide (boolDot y s % 2 = 1) <;> simp_all [mul_comm]
/-- **Exact 1-Query Bernstein--Vazirani Algorithm**: recovers the entire hidden string `s` in a
single phase-oracle query. -/
theorem bernsteinVazirani_oneQuery (m : ℕ) :
    ∃ A : PhaseQueryAlgorithm (Fin m → Bool) Unit, A.numQueries = 1 ∧ ∀ s : Fin m → Bool,
        A.finalState (bernsteinVaziraniOracle s) = EuclideanSpace.single (some s, ()) 1 :=
  ⟨walshAlg m ∅, rfl, bv_final m ∅⟩
/-- Exact 1-query recovery of each individual coordinate `s i` in Bernstein--Vazirani. -/
theorem bernsteinVazirani_bit_oneQuery (m : ℕ) (i : Fin m) :
    ∃ A : PhaseQueryAlgorithm (Fin m → Bool) Unit, A.numQueries = 1 ∧
      A.ComputesWithError (fun f ↦ f (fun j ↦ decide (j = i)))
        { f | ∃ s : Fin m → Bool, f = bernsteinVaziraniOracle s } 0 := by
  classical
  let acc : Finset (Option (Fin m → Bool) × Unit) :=
    Finset.univ.filter fun b ↦ match b.1 with | none => false | some z => z i
  refine ⟨walshAlg m acc, rfl, ?_⟩
  rw [PhaseQueryAlgorithm.computesWithError_iff]; rintro f ⟨s, rfl⟩
  have heval_i : bernsteinVaziraniOracle s (fun j ↦ decide (j = i)) = s i := by
    rw [bernsteinVaziraniOracle_def, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; cases s i <;> simp
  have hprob : (walshAlg m acc).acceptanceProb (bernsteinVaziraniOracle s) =
      if s i then 1 else 0 := by
    rw [PhaseQueryAlgorithm.acceptanceProb_def, bv_final m acc s]
    by_cases hsi : s i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsi h, Finset.sum_eq_single (some s, ())]
      · simp [EuclideanSpace.single]
      · intro b _ hbs; simp [EuclideanSpace.single, hbs]
      · exact fun hn ↦ (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsi]; refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbs : b ≠ (some s, ()) := fun heq ↦ by subst heq; exact hsi (Finset.mem_filter.mp hb).2
      simp [EuclideanSpace.single, hbs]
  rw [heval_i, hprob]; exact ⟨fun ht ↦ by simp [ht], fun hf ↦ by simp [hf]⟩
/-- Exact $0$-error bit-query complexity upper bound `≤ 1` for each Bernstein--Vazirani bit. -/
theorem bitQueryComplexity_bernsteinVazirani_bit_le_one (m : ℕ) (i : Fin m) :
    bitQueryComplexity 0
      { f : (Fin m → Bool) → Bool | ∃ s : Fin m → Bool, f = bernsteinVaziraniOracle s }
      (fun f ↦ f.val (fun j ↦ decide (j = i))) ≤ 1 := by
  obtain ⟨A, hnum, hcomp⟩ := bernsteinVazirani_bit_oneQuery m i
  exact (bitQueryComplexity_le_of_phaseAlg A hcomp).trans_eq hnum
end OneQuerySeparations
/-! ### Unconditional Non-Degenerate Witnesses -/
section NonVacuityWitnesses
private lemma inv_sqrt2_add_norm :
    |Real.sqrt 2|⁻¹ * ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ) + ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ = 1 := by
  rw [show ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) + ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
      (((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), abs_of_pos (by positivity), ← two_mul, mul_comm (2 : ℝ),
    ← mul_assoc, mul_comm _ 2, ← sq, ← one_div]; exact_mod_cast half_sq2
/-- Concrete non-vacuity witness for `PhaseQueryAlgorithm` and `ComputesTotalWithError`. -/
theorem witness_phaseQueryAlgorithm_nonvacuous : ∃ A : PhaseQueryAlgorithm Unit Unit,
      A.numQueries = 0 ∧ A.ComputesTotalWithError (fun _ ↦ false) 0 := by
  let A : PhaseQueryAlgorithm Unit Unit :=
    { numQueries := 0, initState := EuclideanSpace.single (none, ()) 1
      initState_norm := by simp [EuclideanSpace.single, PiLp.norm_single]
      unitaries := fun _ ↦ LinearIsometryEquiv.refl ℂ _, acceptSet := ∅ }
  exact ⟨A, rfl, (A.computesTotalWithError_iff _ _).mpr fun x ↦ by
    simp [A, PhaseQueryAlgorithm.acceptanceProb_def]⟩
/-- Concrete non-vacuity witness: an exact 1-query phase-oracle algorithm computing
`BooleanFunction.parity` on `Fin 2`. -/
theorem witness_parity_two_oneQuery : ∃ A : PhaseQueryAlgorithm (Fin 2) Unit,
      A.numQueries = 1 ∧ A.ComputesTotalWithError BooleanFunction.parity 0 := by
  let U := twoCoordHadamard (some (0 : Fin 2), ()) (some (1 : Fin 2), ()) (by decide)
  let A : PhaseQueryAlgorithm (Fin 2) Unit :=
    { numQueries := 1, initState := U (EuclideanSpace.single (some 0, ()) 1)
      initState_norm := by rw [U.norm_map]; simp [EuclideanSpace.single, PiLp.norm_single]
      unitaries := fun t ↦ if t.val = 0 then LinearIsometryEquiv.refl ℂ _ else U
      acceptSet := {(some 1, ())} }
  refine ⟨A, rfl, (A.computesTotalWithError_iff _ _).mpr fun x ↦ ?_⟩
  have hp : A.acceptanceProb x = ‖(U (phaseOracle x A.initState)).ofLp (some 1, ())‖ ^ 2 := by
    rw [PhaseQueryAlgorithm.acceptanceProb_def, finalState_oneQ A rfl x]; simp [A]
  have hv : (U (phaseOracle x A.initState)).ofLp (some 1, ()) = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((if x 0 then (-1 : ℂ) else 1) * ((1 / Real.sqrt 2 : ℝ) : ℂ) -
        (if x 1 then (-1 : ℂ) else 1) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
    simp [A, U, twoCoordHadamard, phaseOracle_apply, EuclideanSpace.single]
  have hneg : |Real.sqrt 2|⁻¹ * ‖-((Real.sqrt 2 : ℝ)⁻¹ : ℂ) - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ = 1 := by
    rw [show -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) - ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) =
        -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) + ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) by ring,
      norm_neg, inv_sqrt2_add_norm]
  rw [show BooleanFunction.parity x = xor (x 0) (x 1) by
      rw [BooleanFunction.parity_def, BooleanFunction.boolSupport_def, Finset.card_filter,
        Fin.sum_univ_two]; cases x 0 <;> cases x 1 <;> decide, hp, hv]
  cases x 0 <;> cases x 1 <;> simp [inv_sqrt2_add_norm, hneg]
/-- Concrete non-vacuity witness: an exact 1-query phase-oracle algorithm computing
`QuantumQuery.boolOr 1`. -/
theorem witness_boolOr_one_oneQuery : ∃ A : PhaseQueryAlgorithm (Fin 1) Unit,
      A.numQueries = 1 ∧ A.ComputesTotalWithError (boolOr 1) 0 := by
  let H := twoCoordHadamard (none, ()) (some (0 : Fin 1), ()) (by decide)
  let B : PhaseQueryAlgorithm (Fin 1) Unit :=
    { numQueries := 1, initState := EuclideanSpace.single (none, ()) 1
      initState_norm := by simp [EuclideanSpace.single, PiLp.norm_single]
      unitaries := fun _ ↦ H, acceptSet := {(some 0, ())} }
  refine ⟨B, rfl, (B.computesTotalWithError_iff _ _).mpr fun x ↦ ?_⟩
  have hp : B.acceptanceProb x = ‖(H (phaseOracle x (H B.initState))).ofLp (some 0, ())‖ ^ 2 := by
    rw [PhaseQueryAlgorithm.acceptanceProb_def, finalState_oneQ B rfl x]; simp [B]
  have hv : (H (phaseOracle x (H B.initState))).ofLp (some 0, ()) = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) -
        (if x 0 then (-1 : ℂ) else 1) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
    simp [B, H, twoCoordHadamard, phaseOracle_apply, EuclideanSpace.single]
  rw [show boolOr 1 x = x 0 by rw [boolOr_def]; cases hx : x 0 <;> simp [Fin.exists_fin_one, hx],
    hp, hv]; cases x 0 <;> simp [inv_sqrt2_add_norm]
/-- Unconditional sharpness witness: exact $0$-error bit-query complexity of $2$-bit parity
(`BooleanFunction.parity` on `Fin 2`) equals `1`. -/
theorem witness_parity_two_bitQueryComplexity_eq_one :
    bitQueryComplexity 0 (Set.univ : Set (Fin 2 → Bool))
      (fun x : (Set.univ : Set (Fin 2 → Bool)) ↦ BooleanFunction.parity x.val) = 1 := by
  apply le_antisymm
  · obtain ⟨A, hnum, hcomp⟩ := witness_parity_two_oneQuery
    exact (bitQueryComplexity_le_of_phaseAlg A hcomp).trans_eq hnum
  · exact bitQueryComplexity_parity_lowerBound (n := 2) (by decide) le_rfl (by norm_num)
end NonVacuityWitnesses
end QuantumQuery
