/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Basic

import TauCeti.LinearAlgebra.TotallyReal.Complex

/-!
# Nonstationary Commuting Operator Splittings and Peaceman–Rachford ADI Calculus

Operator-theoretic framework in `namespace PaperLib.Module.End` for nonstationary and commuting
linear splittings `A = M_k - N_k` in `Module.End R V`, Peaceman–Rachford ADI operator calculus
over fields `K`, and two-step preservation of maximal totally real subspaces over `ℂ` via
`TauCeti.IsMaximalTotallyReal`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Module.End.IsOperatorSplitting`, `PaperLib.Module.End.IsCommutingSplitting`,
  `PaperLib.Module.End.splittingIterOp`, `PaperLib.Module.End.splittingStep`: single-step
  splitting predicates, iteration operator `M⁻¹ * N`, and step map `x ↦ M⁻¹ (N x + b)`.
* `PaperLib.Module.End.nonstationaryIter`, `PaperLib.Module.End.opResidual`,
  `PaperLib.Module.End.splittingIncrement`: nonstationary iteration sequences, operator residuals
  `A x - b`, and splitting increments `-M⁻¹ r`.
* `PaperLib.Module.End.IsFullyCommutingSplitting`, `PaperLib.Module.End.splittingSchedule`:
  pairwise-commuting splitting families and list-based schedule execution.
* `PaperLib.Module.End.adiHPlus`, `PaperLib.Module.End.adiVPlus`,
  `PaperLib.Module.End.adiHMinus`, `PaperLib.Module.End.adiVMinus`,
  `PaperLib.Module.End.adiSplitM`, `PaperLib.Module.End.adiSplitN`: Peaceman–Rachford ADI
  shifted operators and splitting pair `(M_ADI, N_ADI)`.

## Main results

* `PaperLib.Module.End.apply_splittingStep`, `PaperLib.Module.End.eq_splittingStep_iff`,
  `PaperLib.Module.End.splittingStep_eq_self_iff`,
  `PaperLib.Module.End.splittingStep_eq_sub_inv_apply`,
  `PaperLib.Module.End.splittingStep_sub_eq_splittingIterOp_sub`,
  `PaperLib.Module.End.commute_inv_of_commute`, `PaperLib.Module.End.commute_sub_inv_of_commute`,
  `PaperLib.Module.End.commute_sub_splittingIterOp_of_commute`: single-step normal forms, error
  recurrence, and inverse commutation.
* `PaperLib.Module.End.nonstationaryIter_succ_eq_add_increment`,
  `PaperLib.Module.End.nonstationaryIter_eq_add_sum_increment`,
  `PaperLib.Module.End.opResidual_nonstationaryIter_succ_eq_neg_apply_increment`,
  `PaperLib.Module.End.apply_splittingIncrement_succ`,
  `PaperLib.Module.End.opResidual_nonstationaryIter_succ`,
  `PaperLib.Module.End.apply_opResidual_nonstationaryIter_succ`: nonstationary telescoping,
  increment-to-increment, and commuting residual recursions.
* `PaperLib.Module.End.commute_splittingIterOp_of_commute`,
  `PaperLib.Module.End.splittingStep_comm_of_commute`,
  `PaperLib.Module.End.IsFullyCommutingSplitting.splittingSchedule_perm`,
  `PaperLib.Module.End.IsFullyCommutingSplitting.nonstationaryIter_perm_fin`,
  `PaperLib.Module.End.IsFullyCommutingSplitting.opResidual_nonstationaryIter_perm_fin`,
  `PaperLib.Module.End.splittingSchedule_sub_eq_prod_sub`,
  `PaperLib.Module.End.nonstationaryIter_sub_eq_prod_sub`: permutation invariance and multi-step
  error formulas without inverting `A`.
* `PaperLib.Module.End.adiSplitM_sub_adiSplitN`,
  `PaperLib.Module.End.isOperatorSplitting_adiSplit`,
  `PaperLib.Module.End.adiSplit_two_half_step`, `PaperLib.Module.End.adiSplit_two_half_step_iff`,
  `PaperLib.Module.End.isFullyCommutingSplitting_adiSplit`,
  `PaperLib.Module.End.smul_adiSplitM_mul`, `PaperLib.Module.End.smul_adiSplitN_mul`,
  `PaperLib.Module.End.smul_adiSplitM_add_adiSplitN`,
  `PaperLib.Module.End.mul_add_splittingIncrement_eq_neg_add_mul_opResidual`,
  `PaperLib.Module.End.mapsTo_inv_of_mapsTo`, `PaperLib.Module.End.adi_real_double_step`,
  `PaperLib.Module.End.adi_real_double_step_nonstationaryIter`,
  `PaperLib.Module.End.adi_real_double_step_conj`: ADI consistency, half-step equivalence,
  double-step polynomial identities, and real-subspace preservation.
* `PaperLib.Module.End.exists_adi_nonScalar_nonReal_mid_real_double_step_fin_two`,
  `PaperLib.Module.End.exists_noncommuting_splitting_failure_fin_two`: concrete `Fin 2 → ℂ`
  non-scalar ADI return and non-commuting failure witnesses.

## References

* [D. W. Peaceman and H. H. Rachford, *The Numerical Solution of Parabolic and Elliptic
  Differential Equations*][peaceman_rachford_1955], J. Soc. Indust. Appl. Math. **3** (1955),
  28–41, `doi:10.1137/0103003`.
* [R. S. Varga, *Matrix Iterative Analysis*][varga_2000], 2nd ed., Springer Series in Computational
  Mathematics **27**, Springer, 2000, `doi:10.1007/978-3-642-05156-2`.
* [D. M. Young, *Iterative Solution of Large Linear Systems*][young_1971], Academic Press, 1971,
  `doi:10.1016/c2013-0-11733-3`.
* [Y. Saad, *Iterative Methods for Sparse Linear Systems*][saad_2003], 2nd ed., SIAM, 2003,
  `doi:10.1137/1.9780898718003`.
* [V. Simoncini, *Computational Methods for Linear Matrix Equations*][simoncini_2016_matrix_eq],
  SIAM Rev. **58** (2016), 377–441, `doi:10.1137/130912839`.
* Jonas Schulze, Jens Saak, *A unifying framework for ADI-like methods for linear matrix
  equations and beneficial consequences*, arXiv:2406.13477 (2024) (source licensed under CC BY
  4.0).

## Tags

operator splitting, commuting splitting, Peaceman-Rachford ADI, nonstationary iteration
-/

public section

namespace PaperLib.Module.End

open _root_.Module (End)
open _root_.Module.End

/-! ### 1. Single-Step Operator Splittings -/

section SingleStep

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

private lemma mul_units_inv {M : End R V} (hM : IsUnit M) : M * ↑hM.unit⁻¹ = 1 := by
  have h : (↑hM.unit : End R V) = M := hM.unit_spec
  calc M * ↑hM.unit⁻¹ = ↑hM.unit * ↑hM.unit⁻¹ := by rw [h]
    _ = 1 := Units.mul_inv _

private lemma units_inv_mul {M : End R V} (hM : IsUnit M) : ↑hM.unit⁻¹ * M = 1 := by
  have h : (↑hM.unit : End R V) = M := hM.unit_spec
  calc ↑hM.unit⁻¹ * M = ↑hM.unit⁻¹ * ↑hM.unit := by rw [h]
    _ = 1 := Units.inv_mul _

private lemma isUnit_injective {M : End R V} (hM : IsUnit M) : Function.Injective M :=
  Function.LeftInverse.injective (isUnit_inv_apply_apply_of_isUnit hM)

/-- `(M, N)` is an operator splitting of `A` if `IsUnit M` and `A = M - N`. -/
@[expose] def IsOperatorSplitting (A M N : End R V) : Prop := IsUnit M ∧ A = M - N

/-- Definitional expansion of `PaperLib.Module.End.IsOperatorSplitting`. -/
theorem isOperatorSplitting_def (A M N : End R V) :
    IsOperatorSplitting A M N ↔ IsUnit M ∧ A = M - N := Iff.rfl

/-- Characterization of `PaperLib.Module.End.IsOperatorSplitting`. -/
@[grind =] theorem isOperatorSplitting_iff {A M N : End R V} :
    IsOperatorSplitting A M N ↔ IsUnit M ∧ A = M - N := Iff.rfl

/-- The preconditioner `M` of an operator splitting is a unit. -/
theorem IsOperatorSplitting.isUnit {A M N : End R V} (h : IsOperatorSplitting A M N) :
    IsUnit M := h.1

/-- An operator splitting satisfies `A = M - N`. -/
theorem IsOperatorSplitting.eq_sub {A M N : End R V} (h : IsOperatorSplitting A M N) :
    A = M - N := h.2

/-- Rearranged splitting identity `M - A = N`. -/
theorem IsOperatorSplitting.sub_eq {A M N : End R V} (h : IsOperatorSplitting A M N) :
    M - A = N := by rw [h.eq_sub, sub_sub_cancel]

/-- `(M, N)` is a commuting splitting of `A` if it splits `A` and `Commute M N`. -/
@[expose] def IsCommutingSplitting (A M N : End R V) : Prop :=
  IsOperatorSplitting A M N ∧ Commute M N

/-- Definitional expansion of `PaperLib.Module.End.IsCommutingSplitting`. -/
theorem isCommutingSplitting_def (A M N : End R V) :
    IsCommutingSplitting A M N ↔ IsOperatorSplitting A M N ∧ Commute M N := Iff.rfl

/-- Characterization of `PaperLib.Module.End.IsCommutingSplitting`. -/
@[grind =] theorem isCommutingSplitting_iff {A M N : End R V} :
    IsCommutingSplitting A M N ↔ IsOperatorSplitting A M N ∧ Commute M N := Iff.rfl

/-- A commuting splitting is an operator splitting. -/
theorem IsCommutingSplitting.isOperatorSplitting {A M N : End R V}
    (h : IsCommutingSplitting A M N) : IsOperatorSplitting A M N := h.1

/-- The components of a commuting splitting commute. -/
theorem IsCommutingSplitting.commute {A M N : End R V}
    (h : IsCommutingSplitting A M N) : Commute M N := h.2

/-- The iteration operator `M⁻¹ * N` associated with a unit `M` and remainder `N`. -/
@[expose] noncomputable def splittingIterOp (M N : End R V) (hM : IsUnit M) : End R V :=
  ↑hM.unit⁻¹ * N

/-- Definitional expansion of `PaperLib.Module.End.splittingIterOp`. -/
theorem splittingIterOp_def (M N : End R V) (hM : IsUnit M) :
    splittingIterOp M N hM = ↑hM.unit⁻¹ * N := rfl

/-- Pointwise evaluation of `PaperLib.Module.End.splittingIterOp`. -/
@[grind =] theorem splittingIterOp_apply (M N : End R V) (hM : IsUnit M) (x : V) :
    splittingIterOp M N hM x = (↑hM.unit⁻¹ : End R V) (N x) := rfl

/-- The iteration operator for zero remainder `N = 0` vanishes. -/
@[simp, grind =] theorem splittingIterOp_zero_right (M : End R V) (hM : IsUnit M) :
    splittingIterOp M 0 hM = 0 := by simp [splittingIterOp_def]

/-- The iteration operator for unit preconditioner `M = 1` equals `N`. -/
@[simp, grind =] theorem splittingIterOp_one_left (N : End R V)
    (h1 : IsUnit (1 : End R V)) : splittingIterOp 1 N h1 = N := by
  simp [splittingIterOp_def]

/-- Left multiplication by `M` recovers `N` from `splittingIterOp M N hM`. -/
theorem mul_splittingIterOp (M N : End R V) (hM : IsUnit M) :
    M * splittingIterOp M N hM = N := by
  rw [splittingIterOp_def, ← mul_assoc, mul_units_inv hM, one_mul]

/-- Residual operator identity `1 - splittingIterOp M N h.isUnit = M⁻¹ * A`. -/
theorem one_sub_splittingIterOp {A M N : End R V} (h : IsOperatorSplitting A M N) :
    1 - splittingIterOp M N h.isUnit = ↑h.isUnit.unit⁻¹ * A := by
  have h1 := congrArg (fun x : End R V ↦ (↑h.isUnit.unit⁻¹ : End R V) * x) h.eq_sub
  rw [splittingIterOp_def, h1, mul_sub, units_inv_mul h.isUnit]

/-- One step `x ↦ M⁻¹ (N x + b)` of the operator splitting iteration. -/
@[expose] noncomputable def splittingStep (M N : End R V) (hM : IsUnit M) (b x : V) : V :=
  (↑hM.unit⁻¹ : End R V) (N x + b)

/-- Definitional expansion of `PaperLib.Module.End.splittingStep`. -/
theorem splittingStep_def (M N : End R V) (hM : IsUnit M) (b x : V) :
    splittingStep M N hM b x = (↑hM.unit⁻¹ : End R V) (N x + b) := rfl

/-- Evaluating a single splitting step at `x = 0`. -/
@[simp, grind =] theorem splittingStep_zero (M N : End R V) (hM : IsUnit M) (b : V) :
    splittingStep M N hM b 0 = (↑hM.unit⁻¹ : End R V) b := by simp [splittingStep_def]

/-- Affine form `splittingStep M N hM b x = splittingIterOp M N hM x + M⁻¹ b`. -/
theorem splittingStep_eq_splittingIterOp_add (M N : End R V) (hM : IsUnit M) (b x : V) :
    splittingStep M N hM b x = splittingIterOp M N hM x + (↑hM.unit⁻¹ : End R V) b := by
  rw [splittingStep_def, map_add, splittingIterOp_apply]

/-- First normal form: `M (splittingStep M N hM b x) = N x + b`. -/
theorem apply_splittingStep (M N : End R V) (hM : IsUnit M) (b x : V) :
    M (splittingStep M N hM b x) = N x + b := by
  rw [splittingStep_def, ← mul_apply_eq_comp, mul_units_inv hM, one_apply_eq_self]

/-- First normal form equivalence: `y = splittingStep M N hM b x ↔ M y = N x + b`. -/
theorem eq_splittingStep_iff (M N : End R V) (hM : IsUnit M) (b x y : V) :
    y = splittingStep M N hM b x ↔ M y = N x + b := by
  refine ⟨fun h ↦ h ▸ apply_splittingStep M N hM b x, fun hMy ↦ ?_⟩
  have h := congrArg (↑hM.unit⁻¹ : End R V) hMy
  rwa [← mul_apply_eq_comp, units_inv_mul hM, one_apply_eq_self, ← splittingStep_def] at h

/-- Consistency / fixed-point equivalence: `splittingStep M N h.isUnit b x = x ↔ A x = b`. -/
theorem splittingStep_eq_self_iff {A M N : End R V} (h : IsOperatorSplitting A M N)
    (b x : V) : splittingStep M N h.isUnit b x = x ↔ A x = b := by
  rw [eq_comm, eq_splittingStep_iff]
  have hAx : A x = M x - N x := DFunLike.congr_fun h.eq_sub x
  exact ⟨fun hMx ↦ by rw [hAx, hMx]; abel, fun hb ↦ by rw [← hb, hAx]; abel⟩

/-- Second normal form: `splittingStep M N h.isUnit b x = x - M⁻¹ (A x - b)`. -/
theorem splittingStep_eq_sub_inv_apply {A M N : End R V} (h : IsOperatorSplitting A M N)
    (b x : V) :
    splittingStep M N h.isUnit b x = x - (↑h.isUnit.unit⁻¹ : End R V) (A x - b) := by
  have hN : N x + b = M x - (A x - b) := by rw [← h.sub_eq, LinearMap.sub_apply]; abel
  rw [splittingStep_def, hN, map_sub, ← mul_apply_eq_comp, units_inv_mul h.isUnit,
    one_apply_eq_self]

/-- Single-step error recursion under `A x_star = b`. -/
theorem splittingStep_sub_eq_splittingIterOp_sub {A M N : End R V}
    (h : IsOperatorSplitting A M N) {b x_star : V} (hx : A x_star = b) (x : V) :
    splittingStep M N h.isUnit b x - x_star = splittingIterOp M N h.isUnit (x - x_star) := by
  conv_lhs => rw [← (splittingStep_eq_self_iff h b x_star).mpr hx]
  simp only [splittingStep_eq_splittingIterOp_add, add_sub_add_right_eq_sub, ← map_sub]

/-- If `M` is a unit and `Commute M N`, then `Commute (↑hM.unit⁻¹) N`. -/
theorem commute_inv_of_commute {M N : End R V} (hM : IsUnit M) (hMN : Commute M N) :
    Commute (↑hM.unit⁻¹ : End R V) N :=
  (show Commute (↑hM.unit : End R V) N by rwa [hM.unit_spec]).units_inv_left

/-- If `M` is a unit, `A = M - N`, and `Commute M N`, then `Commute A (↑hM.unit⁻¹)`. -/
theorem commute_sub_inv_of_commute {A M N : End R V} (hM : IsUnit M) (hA : A = M - N)
    (hMN : Commute M N) : Commute A (↑hM.unit⁻¹ : End R V) := by
  rw [hA]
  exact ((show Commute M (↑hM.unit : End R V) by rw [hM.unit_spec]).units_inv_right).sub_left
    (commute_inv_of_commute hM hMN).symm

/-- If `M` is a unit, `A = M - N`, and `Commute M N`, then `Commute A (splittingIterOp M N hM)`. -/
theorem commute_sub_splittingIterOp_of_commute {A M N : End R V} (hM : IsUnit M)
    (hA : A = M - N) (hMN : Commute M N) : Commute A (splittingIterOp M N hM) := by
  rw [splittingIterOp_def]
  exact (commute_sub_inv_of_commute hM hA hMN).mul_right
    (by rw [hA]; exact hMN.sub_left (Commute.refl N))

/-- For a commuting splitting `(M, N)` of `A`, `A` commutes with `M⁻¹`. -/
theorem IsCommutingSplitting.commute_inv {A M N : End R V} (h : IsCommutingSplitting A M N) :
    Commute A (↑h.isOperatorSplitting.isUnit.unit⁻¹ : End R V) :=
  commute_sub_inv_of_commute h.isOperatorSplitting.isUnit h.isOperatorSplitting.eq_sub h.commute

/-- For a commuting splitting `(M, N)` of `A`, `A` commutes with `splittingIterOp M N`. -/
theorem IsCommutingSplitting.commute_splittingIterOp {A M N : End R V}
    (h : IsCommutingSplitting A M N) :
    Commute A (splittingIterOp M N h.isOperatorSplitting.isUnit) :=
  commute_sub_splittingIterOp_of_commute h.isOperatorSplitting.isUnit
    h.isOperatorSplitting.eq_sub h.commute

end SingleStep

/-! ### 2. Nonstationary Sequences, Residual & Increment Recursions, and Telescoping -/

section Nonstationary

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- Nonstationary splitting sequence starting at `x₀` and stepping via `(M k, N k)`. -/
@[expose] noncomputable def nonstationaryIter (M N : ℕ → End R V) (hM : ∀ k, IsUnit (M k))
    (b x₀ : V) : ℕ → V
  | 0 => x₀
  | k + 1 => splittingStep (M k) (N k) (hM k) b (nonstationaryIter M N hM b x₀ k)

/-- Initial value of `PaperLib.Module.End.nonstationaryIter` at `k = 0`. -/
@[simp, grind =] theorem nonstationaryIter_zero (M N : ℕ → End R V)
    (hM : ∀ k, IsUnit (M k)) (b x₀ : V) : nonstationaryIter M N hM b x₀ 0 = x₀ := rfl

/-- One-step recurrence for `PaperLib.Module.End.nonstationaryIter` at `k + 1`. -/
@[simp, grind =] theorem nonstationaryIter_succ (M N : ℕ → End R V)
    (hM : ∀ k, IsUnit (M k)) (b x₀ : V) (k : ℕ) : nonstationaryIter M N hM b x₀ (k + 1) =
      splittingStep (M k) (N k) (hM k) b (nonstationaryIter M N hM b x₀ k) := rfl

/-- Operator residual `A x - b`. -/
@[expose] def opResidual (A : End R V) (b x : V) : V := A x - b

/-- Definitional expansion of `PaperLib.Module.End.opResidual`. -/
theorem opResidual_def (A : End R V) (b x : V) : opResidual A b x = A x - b := rfl

/-- Evaluating `PaperLib.Module.End.opResidual` at `x = 0`. -/
@[simp, grind =] theorem opResidual_zero (A : End R V) (b : V) :
    opResidual A b 0 = -b := by simp [opResidual_def]

/-- Vanishing of the operator residual characterizes `A x = b`. -/
@[simp, grind =] theorem opResidual_eq_zero_iff (A : End R V) (b x : V) :
    opResidual A b x = 0 ↔ A x = b := sub_eq_zero

/-- Splitting increment `-M⁻¹ r`. -/
@[expose] noncomputable def splittingIncrement (M : End R V) (hM : IsUnit M) (r : V) : V :=
  -(↑hM.unit⁻¹ : End R V) r

/-- Definitional expansion of `PaperLib.Module.End.splittingIncrement`. -/
theorem splittingIncrement_def (M : End R V) (hM : IsUnit M) (r : V) :
    splittingIncrement M hM r = -(↑hM.unit⁻¹ : End R V) r := rfl

/-- The splitting increment at zero residual vanishes. -/
@[simp, grind =] theorem splittingIncrement_zero (M : End R V) (hM : IsUnit M) :
    splittingIncrement M hM 0 = 0 := by simp [splittingIncrement_def]

/-- Applying `M` to `splittingIncrement M hM r` returns `-r`. -/
theorem apply_splittingIncrement (M : End R V) (hM : IsUnit M) (r : V) :
    M (splittingIncrement M hM r) = -r := by
  rw [splittingIncrement_def, map_neg, ← mul_apply_eq_comp, mul_units_inv hM, one_apply_eq_self]

private lemma splittingStep_eq_add_increment {A M N : End R V}
    (h : IsOperatorSplitting A M N) (b x : V) :
    splittingStep M N h.isUnit b x = x + splittingIncrement M h.isUnit (opResidual A b x) := by
  rw [splittingStep_eq_sub_inv_apply h, splittingIncrement_def, opResidual_def, sub_eq_add_neg]

private lemma opResidual_splittingStep_eq_neg_apply {A M N : End R V}
    (h : IsOperatorSplitting A M N) (b x : V) :
    opResidual A b (splittingStep M N h.isUnit b x) =
      -N (splittingIncrement M h.isUnit (opResidual A b x)) := by
  have hx1 := splittingStep_eq_add_increment h b x
  have hMx := apply_splittingStep M N h.isUnit b x
  have hAx := DFunLike.congr_fun h.eq_sub (splittingStep M N h.isUnit b x)
  rw [opResidual_def, hAx, LinearMap.sub_apply, hMx]
  conv_lhs => lhs; rhs; rw [hx1, map_add]
  abel

private lemma opResidual_splittingStep {A M N : End R V} (h : IsCommutingSplitting A M N)
    (b x : V) : opResidual A b (splittingStep M N h.isOperatorSplitting.isUnit b x) =
      splittingIterOp M N h.isOperatorSplitting.isUnit (opResidual A b x) := by
  have hsplit := h.isOperatorSplitting
  rw [opResidual_def, splittingStep_eq_sub_inv_apply hsplit, map_sub, ← mul_apply_eq_comp,
    h.commute_inv.eq, mul_apply_eq_comp]
  have h1 : (1 - (↑hsplit.isUnit.unit⁻¹ : End R V) * A) (opResidual A b x) =
      splittingIterOp M N hsplit.isUnit (opResidual A b x) := by
    rw [← one_sub_splittingIterOp hsplit, sub_sub_cancel]
  simpa only [LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp, opResidual_def,
    sub_right_comm] using h1

/-- One-step increment update `x (k + 1) = x k + v k`. -/
theorem nonstationaryIter_succ_eq_add_increment {A : End R V}
    {M N : ℕ → End R V} (hsplit : ∀ k, IsOperatorSplitting A (M k) (N k)) (b x₀ : V)
    (k : ℕ) : nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ (k + 1) =
      nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k +
        splittingIncrement (M k) (hsplit k).isUnit
          (opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k)) :=
  splittingStep_eq_add_increment (hsplit k) b _

/-- Telescoping sum formula `x k = x₀ + ∑ j ∈ Finset.range k, v j`. -/
theorem nonstationaryIter_eq_add_sum_increment {A : End R V}
    {M N : ℕ → End R V} (hsplit : ∀ k, IsOperatorSplitting A (M k) (N k)) (b x₀ : V)
    (k : ℕ) : nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k =
      x₀ + ∑ j ∈ Finset.range k, splittingIncrement (M j) (hsplit j).isUnit
        (opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [nonstationaryIter_succ_eq_add_increment hsplit]; lhs; rw [ih]
    rw [Finset.sum_range_succ, add_assoc]

/-- Residual from increment (without commutativity): `r (k + 1) = -N k (v k)`. -/
theorem opResidual_nonstationaryIter_succ_eq_neg_apply_increment {A : End R V}
    {M N : ℕ → End R V} (hsplit : ∀ k, IsOperatorSplitting A (M k) (N k)) (b x₀ : V)
    (k : ℕ) : opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ (k + 1)) =
      -N k (splittingIncrement (M k) (hsplit k).isUnit
        (opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k))) :=
  opResidual_splittingStep_eq_neg_apply (hsplit k) b _

/-- Increment-to-increment recursion (without commutativity): `M (k + 1) (v (k + 1)) = N k (v k)`.
-/
theorem apply_splittingIncrement_succ {A : End R V} {M N : ℕ → End R V}
    (hsplit : ∀ k, IsOperatorSplitting A (M k) (N k)) (b x₀ : V) (k : ℕ) :
    M (k + 1) (splittingIncrement (M (k + 1)) (hsplit (k + 1)).isUnit
      (opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ (k + 1)))) =
      N k (splittingIncrement (M k) (hsplit k).isUnit
        (opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k))) := by
  rw [apply_splittingIncrement, opResidual_nonstationaryIter_succ_eq_neg_apply_increment hsplit,
    neg_neg]

/-- Increment-to-increment recursion for `1 ≤ k`: `M k (v k) = N (k - 1) (v (k - 1))`. -/
theorem apply_splittingIncrement_of_one_le {A : End R V} {M N : ℕ → End R V}
    (hsplit : ∀ k, IsOperatorSplitting A (M k) (N k)) (b x₀ : V) {k : ℕ} (hk : 1 ≤ k) :
    M k (splittingIncrement (M k) (hsplit k).isUnit
      (opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k))) =
      N (k - 1) (splittingIncrement (M (k - 1)) (hsplit (k - 1)).isUnit
        (opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ (k - 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact apply_splittingIncrement_succ hsplit b x₀ m

/-- Residual recursion under commuting splittings: `r (k + 1) = G_k (r k)`. -/
theorem opResidual_nonstationaryIter_succ {A : End R V} {M N : ℕ → End R V}
    (hcomm : ∀ k, IsCommutingSplitting A (M k) (N k)) (b x₀ : V) (k : ℕ) :
    opResidual A b
        (nonstationaryIter M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀ (k + 1)) =
      splittingIterOp (M k) (N k) (hcomm k).isOperatorSplitting.isUnit
        (opResidual A b
          (nonstationaryIter M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀ k)) :=
  opResidual_splittingStep (hcomm k) b _

/-- Normal-form residual relation under commuting splittings: `M k (r (k + 1)) = N k (r k)`. -/
theorem apply_opResidual_nonstationaryIter_succ {A : End R V} {M N : ℕ → End R V}
    (hcomm : ∀ k, IsCommutingSplitting A (M k) (N k)) (b x₀ : V) (k : ℕ) :
    M k (opResidual A b
        (nonstationaryIter M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀ (k + 1))) =
      N k (opResidual A b
        (nonstationaryIter M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀ k)) := by
  rw [opResidual_nonstationaryIter_succ hcomm, ← mul_apply_eq_comp,
    mul_splittingIterOp (M k) (N k) (hcomm k).isOperatorSplitting.isUnit]

end Nonstationary

/-! ### 3. Fully Commuting Splitting Families and Permutation Invariance -/

section FullyCommuting

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- A family `(M i, N i)` is a fully commuting splitting of `A` if every `(M i, N i)` splits `A`
and all `M i` and `N j` pairwise commute. -/
@[expose] def IsFullyCommutingSplitting {ι : Type*} (A : End R V) (M N : ι → End R V) : Prop :=
  (∀ i, IsOperatorSplitting A (M i) (N i)) ∧ (∀ i j, Commute (M i) (N j)) ∧
    (∀ i j, Commute (M i) (M j)) ∧ (∀ i j, Commute (N i) (N j))

/-- Definitional expansion of `PaperLib.Module.End.IsFullyCommutingSplitting`. -/
theorem isFullyCommutingSplitting_def {ι : Type*} (A : End R V)
    (M N : ι → End R V) : IsFullyCommutingSplitting A M N ↔
      (∀ i, IsOperatorSplitting A (M i) (N i)) ∧ (∀ i j, Commute (M i) (N j)) ∧
      (∀ i j, Commute (M i) (M j)) ∧ (∀ i j, Commute (N i) (N j)) := Iff.rfl

/-- Characterization of `PaperLib.Module.End.IsFullyCommutingSplitting`. -/
theorem isFullyCommutingSplitting_iff {ι : Type*} {A : End R V}
    {M N : ι → End R V} : IsFullyCommutingSplitting A M N ↔
      (∀ i, IsOperatorSplitting A (M i) (N i)) ∧ (∀ i j, Commute (M i) (N j)) ∧
      (∀ i j, Commute (M i) (M j)) ∧ (∀ i j, Commute (N i) (N j)) := Iff.rfl

/-- Every index of a fully commuting splitting yields an operator splitting. -/
theorem IsFullyCommutingSplitting.isOperatorSplitting {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N) (i : ι) :
    IsOperatorSplitting A (M i) (N i) := h.1 i

/-- Every preconditioner `M i` of a fully commuting splitting is a unit. -/
theorem IsFullyCommutingSplitting.isUnit {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N) (i : ι) :
    IsUnit (M i) := (h.isOperatorSplitting i).isUnit

/-- Each `M i` commutes with each `N j` in a fully commuting splitting. -/
theorem IsFullyCommutingSplitting.commute_M_N {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N) (i j : ι) :
    Commute (M i) (N j) := h.2.1 i j

/-- All preconditioners `M i` pairwise commute in a fully commuting splitting. -/
theorem IsFullyCommutingSplitting.commute_M_M {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N) (i j : ι) :
    Commute (M i) (M j) := h.2.2.1 i j

/-- All remainders `N i` pairwise commute in a fully commuting splitting. -/
theorem IsFullyCommutingSplitting.commute_N_N {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N) (i j : ι) :
    Commute (N i) (N j) := h.2.2.2 i j

/-- Every index of a fully commuting splitting is a commuting splitting. -/
theorem IsFullyCommutingSplitting.isCommutingSplitting {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N) (i : ι) :
    IsCommutingSplitting A (M i) (N i) := ⟨h.isOperatorSplitting i, h.commute_M_N i i⟩

/-- For any two splittings of the same operator `A`, commutation of the remainders `Nᵢ` and `Nⱼ`
follows algebraically from `Commute Mᵢ Mⱼ`, `Commute Mᵢ Nⱼ`, and `Commute Mⱼ Nᵢ`. -/
theorem commute_of_isOperatorSplitting {A Mᵢ Nᵢ Mⱼ Nⱼ : End R V}
    (hi : IsOperatorSplitting A Mᵢ Nᵢ) (hj : IsOperatorSplitting A Mⱼ Nⱼ)
    (hMM : Commute Mᵢ Mⱼ) (hMN : Commute Mᵢ Nⱼ) (hNM : Commute Mⱼ Nᵢ) :
    Commute Nᵢ Nⱼ := by
  have hMjA : Commute Mⱼ A := by rw [hi.eq_sub]; exact (hMM.sub_left hNM.symm).symm
  have hANj : Commute A Nⱼ := by rw [← hj.sub_eq]; exact (hMjA.sub_left (Commute.refl A)).symm
  rw [← hi.sub_eq]
  exact hMN.sub_left hANj

/-- Construct a fully commuting splitting from the three algebraically independent conditions;
pairwise commutation of the remainders `N i` follows via `commute_of_isOperatorSplitting`. -/
theorem IsFullyCommutingSplitting.of_commute {ι : Type*} {A : End R V} {M N : ι → End R V}
    (hsplit : ∀ i, IsOperatorSplitting A (M i) (N i))
    (hMN : ∀ i j, Commute (M i) (N j)) (hMM : ∀ i j, Commute (M i) (M j)) :
    IsFullyCommutingSplitting A M N :=
  ⟨hsplit, hMN, hMM, fun i j ↦
    commute_of_isOperatorSplitting (hsplit i) (hsplit j) (hMM i j) (hMN i j) (hMN j i)⟩

/-- Pairwise commutation of `splittingIterOp` from pairwise commutation of constituents. -/
theorem commute_splittingIterOp_of_commute {Mᵢ Nᵢ Mⱼ Nⱼ : End R V}
    (hMi : IsUnit Mᵢ) (hMj : IsUnit Mⱼ) (hMM : Commute Mᵢ Mⱼ)
    (hMN : Commute Mᵢ Nⱼ) (hNM : Commute Mⱼ Nᵢ) (hNN : Commute Nᵢ Nⱼ) :
    Commute (splittingIterOp Mᵢ Nᵢ hMi) (splittingIterOp Mⱼ Nⱼ hMj) := by
  rw [splittingIterOp_def, splittingIterOp_def]
  have h1 := (commute_inv_of_commute hMj (commute_inv_of_commute hMi hMM).symm).symm
  exact (h1.mul_right (commute_inv_of_commute hMi hMN)).mul_left
    ((commute_inv_of_commute hMj hNM).symm.mul_right hNN)

/-- Iteration operators pairwise commute in any fully commuting splitting family. -/
theorem IsFullyCommutingSplitting.commute_splittingIterOp {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N) (i j : ι) :
    Commute (splittingIterOp (M i) (N i) (h.isUnit i))
      (splittingIterOp (M j) (N j) (h.isUnit j)) :=
  commute_splittingIterOp_of_commute (h.isUnit i) (h.isUnit j)
    (h.commute_M_M i j) (h.commute_M_N i j) (h.commute_M_N j i) (h.commute_N_N i j)

/-- Exact affine step commutation without assuming `A` is invertible. -/
theorem splittingStep_comm_of_commute {A Mᵢ Nᵢ Mⱼ Nⱼ : End R V}
    (hi : IsOperatorSplitting A Mᵢ Nᵢ) (hj : IsOperatorSplitting A Mⱼ Nⱼ)
    (hMM : Commute Mᵢ Mⱼ) (hMN : Commute Mᵢ Nⱼ) (hNM : Commute Mⱼ Nᵢ)
    (hNN : Commute Nᵢ Nⱼ) (b x : V) :
    splittingStep Mⱼ Nⱼ hj.isUnit b (splittingStep Mᵢ Nᵢ hi.isUnit b x) =
      splittingStep Mᵢ Nᵢ hi.isUnit b (splittingStep Mⱼ Nⱼ hj.isUnit b x) := by
  apply isUnit_injective hi.isUnit; apply isUnit_injective hj.isUnit
  have h1 : Mᵢ (Mⱼ (splittingStep Mⱼ Nⱼ hj.isUnit b (splittingStep Mᵢ Nᵢ hi.isUnit b x))) =
      (Nⱼ * Nᵢ) x + (Nⱼ + Mᵢ) b := by
    rw [apply_splittingStep, map_add, ← mul_apply_eq_comp, hMN.eq, mul_apply_eq_comp,
      apply_splittingStep, map_add, mul_apply_eq_comp, LinearMap.add_apply]; abel
  have h2 : Mᵢ (Mⱼ (splittingStep Mᵢ Nᵢ hi.isUnit b (splittingStep Mⱼ Nⱼ hj.isUnit b x))) =
      (Nᵢ * Nⱼ) x + (Nᵢ + Mⱼ) b := by
    rw [← mul_apply_eq_comp, hMM.eq, mul_apply_eq_comp, apply_splittingStep, map_add,
      ← mul_apply_eq_comp, hNM.eq, mul_apply_eq_comp, apply_splittingStep, map_add,
      mul_apply_eq_comp, LinearMap.add_apply]; abel
  have hsum : Nⱼ + Mᵢ = Nᵢ + Mⱼ := by
    rw [add_comm Nⱼ Mᵢ, add_comm Nᵢ Mⱼ]
    exact sub_eq_sub_iff_add_eq_add.mp (hi.eq_sub.symm.trans hj.eq_sub)
  rw [← mul_apply_eq_comp, ← hMM.eq, mul_apply_eq_comp, h1]
  conv_rhs => rw [← mul_apply_eq_comp, ← hMM.eq, mul_apply_eq_comp, h2]
  rw [hNN.eq, hsum]

/-- Affine step commutation for any two indices of a fully commuting splitting family. -/
theorem IsFullyCommutingSplitting.splittingStep_comm {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N) (i j : ι) (b x : V) :
    splittingStep (M j) (N j) (h.isUnit j) b (splittingStep (M i) (N i) (h.isUnit i) b x) =
      splittingStep (M i) (N i) (h.isUnit i) b (splittingStep (M j) (N j) (h.isUnit j) b x) :=
  splittingStep_comm_of_commute (h.isOperatorSplitting i) (h.isOperatorSplitting j)
    (h.commute_M_M i j) (h.commute_M_N i j) (h.commute_M_N j i) (h.commute_N_N i j) b x

/-- Execution of a finite schedule `sched : List ι` via `List.foldl`. -/
@[expose] noncomputable def splittingSchedule {ι : Type*} (M N : ι → End R V)
    (hM : ∀ i, IsUnit (M i)) (b : V) (sched : List ι) (x₀ : V) : V :=
  sched.foldl (fun x i ↦ splittingStep (M i) (N i) (hM i) b x) x₀

/-- Definitional expansion of `PaperLib.Module.End.splittingSchedule`. -/
theorem splittingSchedule_def {ι : Type*} (M N : ι → End R V) (hM : ∀ i, IsUnit (M i))
    (b : V) (sched : List ι) (x₀ : V) : splittingSchedule M N hM b sched x₀ =
      sched.foldl (fun x i ↦ splittingStep (M i) (N i) (hM i) b x) x₀ := rfl

/-- Executing the empty schedule returns the initial vector `x₀`. -/
@[simp, grind =] theorem splittingSchedule_nil {ι : Type*} (M N : ι → End R V)
    (hM : ∀ i, IsUnit (M i)) (b x₀ : V) : splittingSchedule M N hM b [] x₀ = x₀ := rfl

/-- Executing a `cons` schedule steps by the head index before folding the tail. -/
@[simp, grind =] theorem splittingSchedule_cons {ι : Type*} (M N : ι → End R V)
    (hM : ∀ i, IsUnit (M i)) (b : V) (i : ι) (sched : List ι) (x₀ : V) :
    splittingSchedule M N hM b (i :: sched) x₀ =
      splittingSchedule M N hM b sched (splittingStep (M i) (N i) (hM i) b x₀) := rfl

/-- Executing a concatenated schedule composes the executions of the two sub-schedules. -/
theorem splittingSchedule_append {ι : Type*} (M N : ι → End R V) (hM : ∀ i, IsUnit (M i))
    (b : V) (sched₁ sched₂ : List ι) (x₀ : V) :
    splittingSchedule M N hM b (sched₁ ++ sched₂) x₀ =
      splittingSchedule M N hM b sched₂ (splittingSchedule M N hM b sched₁ x₀) := by
  simp only [splittingSchedule_def, List.foldl_append]

/-- Executing the schedule `List.range n` coincides with `nonstationaryIter` at step `n`. -/
@[simp, grind =] theorem splittingSchedule_range (M N : ℕ → End R V)
    (hM : ∀ k, IsUnit (M k)) (b x₀ : V) (n : ℕ) :
    splittingSchedule M N hM b (List.range n) x₀ = nonstationaryIter M N hM b x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, splittingSchedule_append, ih, splittingSchedule_cons,
      splittingSchedule_nil, nonstationaryIter_succ]

/-- List permutation invariance for fully commuting splitting schedules (without inverting `A`). -/
theorem IsFullyCommutingSplitting.splittingSchedule_perm {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N) (b : V)
    {sched₁ sched₂ : List ι} (hperm : sched₁.Perm sched₂) (x₀ : V) :
    splittingSchedule M N h.isUnit b sched₁ x₀ = splittingSchedule M N h.isUnit b sched₂ x₀ := by
  induction hperm generalizing x₀ with
  | nil => rfl
  | cons i _ ih => simp only [splittingSchedule_cons]; exact ih _
  | swap j i l => simp only [splittingSchedule_cons]; rw [h.splittingStep_comm i j b x₀]
  | trans _ _ ih₁ ih₂ => exact (ih₁ x₀).trans (ih₂ x₀)

private lemma perm_map_finRange {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    ((List.finRange (k + 1)).map (fun i ↦ (σ i : ℕ))).Perm (List.range (k + 1)) := by
  have h1 : ((List.finRange (k + 1)).map σ).Perm (List.finRange (k + 1)) := by
    refine List.perm_iff_count.mpr fun i ↦ ?_; classical
    rw [List.Nodup.count ((List.nodup_finRange (k + 1)).map σ.injective),
      List.Nodup.count (List.nodup_finRange (k + 1))]
    have hm1 : i ∈ (List.finRange (k + 1)).map σ :=
      List.mem_map.mpr ⟨σ.symm i, List.mem_finRange _, by simp⟩
    simp [hm1, List.mem_finRange]
  simpa [List.map_map, Function.comp_def, List.map_coe_finRange_eq_range] using h1.map Fin.val

private lemma splittingSchedule_map_eq {ι κ : Type*} (M N : ι → End R V)
    (hM : ∀ i, IsUnit (M i)) (f : κ → ι) (b : V) (l : List κ) (x₀ : V) :
    splittingSchedule (M ∘ f) (N ∘ f) (fun c ↦ hM (f c)) b l x₀ =
      splittingSchedule M N hM b (l.map f) x₀ := by
  simp only [splittingSchedule_def, List.foldl_map, Function.comp_apply]

private lemma splittingStep_congr {M M' N N' : End R V} (hMM' : M = M') (hNN' : N = N')
    (hM : IsUnit M) (hM' : IsUnit M') (b x : V) :
    splittingStep M N hM b x = splittingStep M' N' hM' b x := by subst hMM' hNN'; rfl

private lemma splittingSchedule_congr_mem {ι : Type*} {M M' N N' : ι → End R V}
    {hM : ∀ i, IsUnit (M i)} {hM' : ∀ i, IsUnit (M' i)} (b : V) (l : List ι)
    (hMeq : ∀ i ∈ l, M i = M' i) (hNeq : ∀ i ∈ l, N i = N' i) (x₀ : V) :
    splittingSchedule M N hM b l x₀ = splittingSchedule M' N' hM' b l x₀ := by
  induction l generalizing x₀ with
  | nil => rfl
  | cons i l ih =>
    simp only [splittingSchedule_cons]
    rw [splittingStep_congr (hMeq i (by simp)) (hNeq i (by simp)) (hM i) (hM' i)]
    exact ih (fun j hj ↦ hMeq j (by simp [hj])) (fun j hj ↦ hNeq j (by simp [hj])) _

/-- Finite permutation invariance of nonstationary iterates for `σ : Equiv.Perm (Fin (k + 1))`,
without assuming `A` is invertible. -/
theorem IsFullyCommutingSplitting.nonstationaryIter_perm_fin {A : End R V}
    {M N : ℕ → End R V} (hfc : IsFullyCommutingSplitting A M N) (b x₀ : V) (k : ℕ)
    (σ : Equiv.Perm (Fin (k + 1))) :
    nonstationaryIter (fun m ↦ if hm : m < k + 1 then M (σ ⟨m, hm⟩) else M m)
        (fun m ↦ if hm : m < k + 1 then N (σ ⟨m, hm⟩) else N m)
        (fun m ↦ by split_ifs <;> exact hfc.isUnit _) b x₀ (k + 1) =
      nonstationaryIter M N hfc.isUnit b x₀ (k + 1) := by
  let M' : ℕ → End R V := fun m ↦ if hm : m < k + 1 then M (σ ⟨m, hm⟩) else M m
  let N' : ℕ → End R V := fun m ↦ if hm : m < k + 1 then N (σ ⟨m, hm⟩) else N m
  have hM' : ∀ m, IsUnit (M' m) := fun m ↦ by dsimp [M']; split_ifs <;> exact hfc.isUnit _
  change nonstationaryIter M' N' hM' b x₀ (k + 1) = _
  rw [← splittingSchedule_range, ← List.map_coe_finRange_eq_range,
    ← splittingSchedule_map_eq M' N' hM' Fin.val]
  have hcongr := splittingSchedule_congr_mem (M := M' ∘ Fin.val) (N := N' ∘ Fin.val)
    (M' := M ∘ fun i ↦ (σ i : ℕ)) (N' := N ∘ fun i ↦ (σ i : ℕ))
    (hM := fun i ↦ hM' i) (hM' := fun i ↦ hfc.isUnit _) b (List.finRange (k + 1))
    (fun i _ ↦ by dsimp [M']; simp [i.isLt]) (fun i _ ↦ by dsimp [N']; simp [i.isLt]) x₀
  rw [hcongr, splittingSchedule_map_eq M N hfc.isUnit (fun i ↦ (σ i : ℕ)),
    hfc.splittingSchedule_perm b (perm_map_finRange σ) x₀, splittingSchedule_range]

/-- Finite permutation invariance of residuals `r^{k+1}` for `σ : Equiv.Perm (Fin (k + 1))`. -/
theorem IsFullyCommutingSplitting.opResidual_nonstationaryIter_perm_fin {A : End R V}
    {M N : ℕ → End R V} (hfc : IsFullyCommutingSplitting A M N) (b x₀ : V) (k : ℕ)
    (σ : Equiv.Perm (Fin (k + 1))) :
    opResidual A b (nonstationaryIter (fun m ↦ if hm : m < k + 1 then M (σ ⟨m, hm⟩) else M m)
        (fun m ↦ if hm : m < k + 1 then N (σ ⟨m, hm⟩) else N m)
        (fun m ↦ by split_ifs <;> exact hfc.isUnit _) b x₀ (k + 1)) =
      opResidual A b (nonstationaryIter M N hfc.isUnit b x₀ (k + 1)) := by
  rw [hfc.nonstationaryIter_perm_fin b x₀ k σ]

/-- Multi-step error formula along a list schedule when `A x_star = b`. -/
theorem splittingSchedule_sub_eq_prod_sub {ι : Type*} {A : End R V}
    {M N : ι → End R V} (hM : ∀ i, IsUnit (M i)) {sched : List ι}
    (hsplit : ∀ i ∈ sched, IsOperatorSplitting A (M i) (N i))
    {b x_star : V} (hx : A x_star = b) (x₀ : V) :
    splittingSchedule M N hM b sched x₀ - x_star =
      (sched.reverse.map (fun i ↦ splittingIterOp (M i) (N i) (hM i))).prod (x₀ - x_star) := by
  induction sched generalizing x₀ with
  | nil => simp
  | cons i sched ih =>
    rw [splittingSchedule_cons, ih (fun j hj ↦ hsplit j (by simp [hj])) _,
      List.reverse_cons, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_apply_eq_comp, splittingStep_sub_eq_splittingIterOp_sub (hsplit i (by simp)) hx x₀]

/-- Multi-step error formula for `nonstationaryIter` when `A x_star = b`. -/
theorem nonstationaryIter_sub_eq_prod_sub {A : End R V} {M N : ℕ → End R V}
    (hsplit : ∀ k, IsOperatorSplitting A (M k) (N k)) {b x_star : V} (hx : A x_star = b)
    (x₀ : V) (n : ℕ) :
    nonstationaryIter M N (fun k ↦ (hsplit k).isUnit) b x₀ n - x_star =
      ((List.range n).reverse.map
        (fun k ↦ splittingIterOp (M k) (N k) (hsplit k).isUnit)).prod (x₀ - x_star) := by
  rw [← splittingSchedule_range]
  exact splittingSchedule_sub_eq_prod_sub (fun k ↦ (hsplit k).isUnit) (fun k _ ↦ hsplit k) hx x₀

/-- Permutation invariance of the product of iteration operators for a fully commuting splitting. -/
theorem IsFullyCommutingSplitting.prod_splittingIterOp_perm {ι : Type*} {A : End R V}
    {M N : ι → End R V} (h : IsFullyCommutingSplitting A M N)
    {sched₁ sched₂ : List ι} (hperm : sched₁.Perm sched₂) :
    (sched₁.map (fun i ↦ splittingIterOp (M i) (N i) (h.isUnit i))).prod =
      (sched₂.map (fun i ↦ splittingIterOp (M i) (N i) (h.isUnit i))).prod := by
  refine (hperm.map _).prod_eq' ?_; rw [List.pairwise_map]
  exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ h.commute_splittingIterOp _ _

end FullyCommuting

/-! ### 4. Peaceman–Rachford ADI Operator Calculus and Double-Step Identities -/

section ADI

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Forward horizontal shifted operator `H + α • 1` in Peaceman–Rachford ADI. -/
@[expose] def adiHPlus (HOp : End K V) (α : K) : End K V := HOp + α • 1

/-- Definitional expansion of `PaperLib.Module.End.adiHPlus`. -/
theorem adiHPlus_def (HOp : End K V) (α : K) : adiHPlus HOp α = HOp + α • 1 := rfl

/-- Pointwise evaluation of `PaperLib.Module.End.adiHPlus`. -/
@[grind =] theorem adiHPlus_apply (HOp : End K V) (α : K) (x : V) :
    adiHPlus HOp α x = HOp x + α • x := rfl

/-- Forward vertical shifted operator `V + β • 1` in Peaceman–Rachford ADI. -/
@[expose] def adiVPlus (VOp : End K V) (β : K) : End K V := VOp + β • 1

/-- Definitional expansion of `PaperLib.Module.End.adiVPlus`. -/
theorem adiVPlus_def (VOp : End K V) (β : K) : adiVPlus VOp β = VOp + β • 1 := rfl

/-- Pointwise evaluation of `PaperLib.Module.End.adiVPlus`. -/
@[grind =] theorem adiVPlus_apply (VOp : End K V) (β : K) (x : V) :
    adiVPlus VOp β x = VOp x + β • x := rfl

/-- Backward horizontal shifted operator `H - β • 1` in Peaceman–Rachford ADI. -/
@[expose] def adiHMinus (HOp : End K V) (β : K) : End K V := HOp - β • 1

/-- Definitional expansion of `PaperLib.Module.End.adiHMinus`. -/
theorem adiHMinus_def (HOp : End K V) (β : K) : adiHMinus HOp β = HOp - β • 1 := rfl

/-- Pointwise evaluation of `PaperLib.Module.End.adiHMinus`. -/
@[grind =] theorem adiHMinus_apply (HOp : End K V) (β : K) (x : V) :
    adiHMinus HOp β x = HOp x - β • x := rfl

/-- Backward vertical shifted operator `V - α • 1` in Peaceman–Rachford ADI. -/
@[expose] def adiVMinus (VOp : End K V) (α : K) : End K V := VOp - α • 1

/-- Definitional expansion of `PaperLib.Module.End.adiVMinus`. -/
theorem adiVMinus_def (VOp : End K V) (α : K) : adiVMinus VOp α = VOp - α • 1 := rfl

/-- Pointwise evaluation of `PaperLib.Module.End.adiVMinus`. -/
@[grind =] theorem adiVMinus_apply (VOp : End K V) (α : K) (x : V) :
    adiVMinus VOp α x = VOp x - α • x := rfl

/-- Peaceman–Rachford ADI preconditioner `(α + β)⁻¹ • (adiHPlus HOp α * adiVPlus VOp β)`. -/
@[expose] def adiSplitM (HOp VOp : End K V) (α β : K) : End K V :=
  (α + β)⁻¹ • (adiHPlus HOp α * adiVPlus VOp β)

/-- Definitional expansion of `PaperLib.Module.End.adiSplitM`. -/
theorem adiSplitM_def (HOp VOp : End K V) (α β : K) :
    adiSplitM HOp VOp α β = (α + β)⁻¹ • (adiHPlus HOp α * adiVPlus VOp β) := rfl

/-- Peaceman–Rachford ADI remainder `(α + β)⁻¹ • (adiHMinus HOp β * adiVMinus VOp α)`. -/
@[expose] def adiSplitN (HOp VOp : End K V) (α β : K) : End K V :=
  (α + β)⁻¹ • (adiHMinus HOp β * adiVMinus VOp α)

/-- Definitional expansion of `PaperLib.Module.End.adiSplitN`. -/
theorem adiSplitN_def (HOp VOp : End K V) (α β : K) :
    adiSplitN HOp VOp α β = (α + β)⁻¹ • (adiHMinus HOp β * adiVMinus VOp α) := rfl

private lemma commute_add_smul_one {A B : End K V} (h : Commute A B) (a b : K) :
    Commute (A + a • 1) (B + b • 1) :=
  (h.add_right ((Commute.one_right A).smul_right b)).add_left
    (((Commute.one_left B).smul_left a).add_right
      (((Commute.one_right 1).smul_right b).smul_left a))

private lemma commute_sub_smul_one {A B : End K V} (h : Commute A B) (a b : K) :
    Commute (A - a • 1) (B - b • 1) := by
  simpa only [sub_eq_add_neg, ← neg_smul] using commute_add_smul_one h (-a) (-b)

private lemma commute_add_sub_smul_one {A B : End K V} (h : Commute A B) (a b : K) :
    Commute (A + a • 1) (B - b • 1) := by
  simpa only [sub_eq_add_neg, ← neg_smul] using commute_add_smul_one h a (-b)

/-- Unconditional ADI consistency (without `Commute HOp VOp`):
`adiSplitM HOp VOp α β - adiSplitN HOp VOp α β = HOp + VOp` when `α + β ≠ 0`. -/
theorem adiSplitM_sub_adiSplitN (HOp VOp : End K V) {α β : K} (hαβ : α + β ≠ 0) :
    adiSplitM HOp VOp α β - adiSplitN HOp VOp α β = HOp + VOp := by
  rw [adiSplitM_def, adiSplitN_def, ← smul_sub, adiHPlus_def, adiVPlus_def, adiHMinus_def,
    adiVMinus_def]
  have hexp : (HOp + α • 1) * (VOp + β • 1) - (HOp - β • 1) * (VOp - α • 1) =
      (α + β) • (HOp + VOp) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, smul_smul, add_smul]
    rw [mul_comm α β]; abel
  rw [hexp, smul_smul, inv_mul_cancel₀ hαβ, one_smul]

/-- Operator splitting property for Peaceman–Rachford ADI. -/
theorem isOperatorSplitting_adiSplit (HOp VOp : End K V) {α β : K} (hαβ : α + β ≠ 0)
    (hH : IsUnit (adiHPlus HOp α)) (hV : IsUnit (adiVPlus VOp β)) :
    IsOperatorSplitting (HOp + VOp) (adiSplitM HOp VOp α β) (adiSplitN HOp VOp α β) := by
  refine ⟨⟨⟨adiSplitM HOp VOp α β, (α + β) • (↑hV.unit⁻¹ * ↑hH.unit⁻¹), ?_, ?_⟩, rfl⟩,
    (adiSplitM_sub_adiSplitN HOp VOp hαβ).symm⟩
  · rw [adiSplitM_def, smul_mul_smul_comm, inv_mul_cancel₀ hαβ, one_smul, mul_assoc,
      ← mul_assoc (adiVPlus VOp β), mul_units_inv hV, one_mul, mul_units_inv hH]
  · rw [adiSplitM_def, smul_mul_smul_comm, mul_inv_cancel₀ hαβ, one_smul, mul_assoc,
      ← mul_assoc (↑hH.unit⁻¹ : End K V), units_inv_mul hH, one_mul, units_inv_mul hV]

/-- Peaceman–Rachford two-half-step implication when `α + β ≠ 0`. -/
theorem adiSplit_two_half_step {HOp VOp : End K V}
    {α β : K} (hαβ : α + β ≠ 0) {b x x_half x_next : V}
    (h1 : adiHPlus HOp α x_half = b - adiVMinus VOp α x)
    (h2 : adiVPlus VOp β x_next = b - adiHMinus HOp β x_half) :
    adiSplitM HOp VOp α β x_next = adiSplitN HOp VOp α β x + b := by
  have hHH : Commute (adiHPlus HOp α) (adiHMinus HOp β) :=
    commute_add_sub_smul_one (Commute.refl HOp) α β
  have hdiff : adiHPlus HOp α b - adiHMinus HOp β b = (α + β) • b := by
    rw [adiHPlus_def, adiHMinus_def, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, add_smul]; abel
  have hmain : (adiHPlus HOp α * adiVPlus VOp β) x_next =
      (adiHMinus HOp β * adiVMinus VOp α) x + (α + β) • b := by
    calc (adiHPlus HOp α * adiVPlus VOp β) x_next
      _ = adiHPlus HOp α (b - adiHMinus HOp β x_half) := by rw [mul_apply_eq_comp, h2]
      _ = adiHPlus HOp α b - adiHMinus HOp β (adiHPlus HOp α x_half) := by
          rw [map_sub, ← mul_apply_eq_comp, hHH.eq]; rfl
      _ = (adiHMinus HOp β * adiVMinus VOp α) x + (adiHPlus HOp α b - adiHMinus HOp β b) := by
          rw [h1, map_sub]; change _ = adiHMinus HOp β (adiVMinus VOp α x) + _; abel
      _ = (adiHMinus HOp β * adiVMinus VOp α) x + (α + β) • b := by rw [hdiff]
  simpa only [adiSplitM_def, adiSplitN_def, LinearMap.smul_apply, smul_add, smul_smul,
    inv_mul_cancel₀ hαβ, one_smul] using congrArg ((α + β)⁻¹ • ·) hmain

/-- Peaceman–Rachford two-half-step equivalence when `adiHPlus HOp α` is a unit. -/
theorem adiSplit_two_half_step_iff {HOp VOp : End K V}
    {α β : K} (hαβ : α + β ≠ 0) (hH : IsUnit (adiHPlus HOp α)) {b x x_next : V} :
    adiSplitM HOp VOp α β x_next = adiSplitN HOp VOp α β x + b ↔
      ∃ x_half : V, adiHPlus HOp α x_half = b - adiVMinus VOp α x ∧
        adiVPlus VOp β x_next = b - adiHMinus HOp β x_half := by
  refine ⟨fun hfull ↦ ?_, fun ⟨_, h1, h2⟩ ↦ adiSplit_two_half_step hαβ h1 h2⟩
  let x_half : V := (↑hH.unit⁻¹ : End K V) (b - adiVMinus VOp α x)
  have h1 : adiHPlus HOp α x_half = b - adiVMinus VOp α x := by
    change (adiHPlus HOp α * ↑hH.unit⁻¹) _ = _; rw [mul_units_inv hH, one_apply_eq_self]
  have hHH : Commute (adiHPlus HOp α) (adiHMinus HOp β) :=
    commute_add_sub_smul_one (Commute.refl HOp) α β
  have hdiff : adiHPlus HOp α b - adiHMinus HOp β b = (α + β) • b := by
    rw [adiHPlus_def, adiHMinus_def, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, add_smul]; abel
  have hmain := congrArg ((α + β) • ·) hfull
  simp only [adiSplitM_def, adiSplitN_def, LinearMap.smul_apply, smul_add, smul_smul,
    mul_inv_cancel₀ hαβ, one_smul] at hmain
  have hzero : adiHPlus HOp α (adiVPlus VOp β x_next - (b - adiHMinus HOp β x_half)) = 0 := by
    rw [map_sub, map_sub]
    change (adiHPlus HOp α * adiVPlus VOp β) x_next -
        (adiHPlus HOp α b - (adiHPlus HOp α * adiHMinus HOp β) x_half) = 0
    rw [hmain, hHH.eq]
    change (adiHMinus HOp β * adiVMinus VOp α) x + (α + β) • b -
        (adiHPlus HOp α b - adiHMinus HOp β (adiHPlus HOp α x_half)) = 0
    rw [h1, map_sub, ← mul_apply_eq_comp, ← hdiff]; abel
  exact ⟨x_half, h1, sub_eq_zero.mp (isUnit_injective hH (by simpa using hzero))⟩

private lemma commute_adi_prod {A₁ B₁ A₂ B₂ : End K V} {c₁ c₂ : K}
    (h11 : Commute A₁ A₂) (h12 : Commute A₁ B₂) (h21 : Commute B₁ A₂) (h22 : Commute B₁ B₂) :
    Commute (c₁ • (A₁ * B₁)) (c₂ • (A₂ * B₂)) :=
  ((h11.mul_right h12).mul_left (h21.mul_right h22)).smul_left _ |>.smul_right _

/-- Nonstationary Peaceman–Rachford ADI with commuting `HOp` and `VOp` is a fully commuting
splitting family of `HOp + VOp`. -/
theorem isFullyCommutingSplitting_adiSplit {ι : Type*} (HOp VOp : End K V)
    (hcomm : Commute HOp VOp) (α β : ι → K) (hαβ : ∀ k, α k + β k ≠ 0)
    (hH : ∀ k, IsUnit (adiHPlus HOp (α k))) (hV : ∀ k, IsUnit (adiVPlus VOp (β k))) :
    IsFullyCommutingSplitting (HOp + VOp)
      (fun k ↦ adiSplitM HOp VOp (α k) (β k)) (fun k ↦ adiSplitN HOp VOp (α k) (β k)) :=
  ⟨fun k ↦ isOperatorSplitting_adiSplit HOp VOp (hαβ k) (hH k) (hV k),
    fun i j ↦ commute_adi_prod (commute_add_sub_smul_one (Commute.refl HOp) (α i) (β j))
      (commute_add_sub_smul_one hcomm (α i) (α j))
      (commute_add_sub_smul_one hcomm.symm (β i) (β j))
      (commute_add_sub_smul_one (Commute.refl VOp) (β i) (α j)),
    fun i j ↦ commute_adi_prod (commute_add_smul_one (Commute.refl HOp) (α i) (α j))
      (commute_add_smul_one hcomm (α i) (β j))
      (commute_add_smul_one hcomm.symm (β i) (α j))
      (commute_add_smul_one (Commute.refl VOp) (β i) (β j)),
    fun i j ↦ commute_adi_prod (commute_sub_smul_one (Commute.refl HOp) (β i) (β j))
      (commute_sub_smul_one hcomm (β i) (α j))
      (commute_sub_smul_one hcomm.symm (α i) (β j))
      (commute_sub_smul_one (Commute.refl VOp) (α i) (α j))⟩

/-- ADI double-step `M`-product polynomial identity under `Commute HOp VOp`. -/
theorem smul_adiSplitM_mul (HOp VOp : End K V) (hcomm : Commute HOp VOp)
    {α₀ β₀ α₁ β₁ : K} (h0 : α₀ + β₀ ≠ 0) (h1 : α₁ + β₁ ≠ 0) :
    ((α₁ + β₁) * (α₀ + β₀)) • (adiSplitM HOp VOp α₁ β₁ * adiSplitM HOp VOp α₀ β₀) =
      (HOp ^ 2 + (α₀ + α₁) • HOp + (α₀ * α₁) • 1) *
        (VOp ^ 2 + (β₀ + β₁) • VOp + (β₀ * β₁) • 1) := by
  have hVH : Commute (adiVPlus VOp β₁) (adiHPlus HOp α₀) :=
    commute_add_smul_one hcomm.symm β₁ α₀
  rw [adiSplitM_def, adiSplitM_def, smul_mul_smul_comm, smul_smul,
    show ((α₁ + β₁) * (α₀ + β₀)) * ((α₁ + β₁)⁻¹ * (α₀ + β₀)⁻¹) = 1 by field_simp,
    one_smul, mul_assoc, ← mul_assoc (adiVPlus VOp β₁), hVH.eq, mul_assoc, ← mul_assoc]
  congr 1 <;> simp only [adiHPlus_def, adiVPlus_def, add_mul, mul_add, smul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul, pow_two, add_smul] <;> abel

/-- ADI double-step `N`-product polynomial identity under `Commute HOp VOp`. -/
theorem smul_adiSplitN_mul (HOp VOp : End K V) (hcomm : Commute HOp VOp)
    {α₀ β₀ α₁ β₁ : K} (h0 : α₀ + β₀ ≠ 0) (h1 : α₁ + β₁ ≠ 0) :
    ((α₁ + β₁) * (α₀ + β₀)) • (adiSplitN HOp VOp α₁ β₁ * adiSplitN HOp VOp α₀ β₀) =
      (HOp ^ 2 - (β₀ + β₁) • HOp + (β₀ * β₁) • 1) *
        (VOp ^ 2 - (α₀ + α₁) • VOp + (α₀ * α₁) • 1) := by
  have hVH : Commute (adiVMinus VOp α₁) (adiHMinus HOp β₀) :=
    commute_sub_smul_one hcomm.symm α₁ β₀
  rw [adiSplitN_def, adiSplitN_def, smul_mul_smul_comm, smul_smul,
    show ((α₁ + β₁) * (α₀ + β₀)) * ((α₁ + β₁)⁻¹ * (α₀ + β₀)⁻¹) = 1 by field_simp,
    one_smul, mul_assoc, ← mul_assoc (adiVMinus VOp α₁), hVH.eq, mul_assoc, ← mul_assoc]
  congr 1 <;> simp only [adiHMinus_def, adiVMinus_def, sub_mul, mul_sub, smul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul, pow_two, add_smul] <;> abel

/-- ADI double-step mixed-sum identity (valid without assuming `Commute HOp VOp`). -/
theorem smul_adiSplitM_add_adiSplitN (HOp VOp : End K V)
    {α₀ β₀ α₁ β₁ : K} (h0 : α₀ + β₀ ≠ 0) (h1 : α₁ + β₁ ≠ 0) :
    ((α₁ + β₁) * (α₀ + β₀)) • (adiSplitM HOp VOp α₁ β₁ + adiSplitN HOp VOp α₀ β₀) =
      (α₀ + α₁ + β₀ + β₁) • (HOp * VOp) + (β₀ * β₁ - α₀ * α₁) • (HOp - VOp) +
        ((α₀ + α₁) * (β₀ * β₁) + (α₀ * α₁) * (β₀ + β₁)) • 1 := by
  rw [adiSplitM_def, adiSplitN_def, smul_add, smul_smul, smul_smul,
    show ((α₁ + β₁) * (α₀ + β₀)) * (α₁ + β₁)⁻¹ = α₀ + β₀ by field_simp,
    show ((α₁ + β₁) * (α₀ + β₀)) * (α₀ + β₀)⁻¹ = α₁ + β₁ by field_simp,
    adiHPlus_def, adiVPlus_def, adiHMinus_def, adiVMinus_def]
  conv_lhs => simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_smul, smul_add, smul_sub]
  have hHV : (α₀ + β₀) • (HOp * VOp) + (α₁ + β₁) • (HOp * VOp) =
      (α₀ + α₁ + β₀ + β₁) • (HOp * VOp) := by rw [← add_smul]; congr 1; ring
  have hH : (α₀ * β₁ + β₀ * β₁) • HOp - (α₁ * α₀ + β₁ * α₀) • HOp =
      (β₀ * β₁ - α₀ * α₁) • HOp := by rw [← sub_smul]; congr 1; ring
  have hV : (β₀ * β₁ - α₀ * α₁) • VOp =
      (α₁ * β₀ + β₁ * β₀) • VOp - (α₀ * α₁ + β₀ * α₁) • VOp := by rw [← sub_smul]; congr 1; ring
  have h1c : (α₀ * (β₁ * α₁) + β₀ * (β₁ * α₁)) • (1 : End K V) +
      (α₁ * (α₀ * β₀) + β₁ * (α₀ * β₀)) • 1 =
      ((α₀ + α₁) * (β₀ * β₁) + (α₀ * α₁) * (β₀ + β₁)) • 1 := by rw [← add_smul]; congr 1; ring
  rw [smul_sub, ← hHV, ← hH, hV, ← h1c]; abel

end ADI

section TwoStepIncrement

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- Abstract two-step increment equation: `(M₁ * M₀) (v₀ + v₁) = -(M₁ + N₀) r₀`. -/
theorem mul_add_splittingIncrement_eq_neg_add_mul_opResidual {A M₀ N₀ M₁ N₁ : End R V}
    (h0 : IsCommutingSplitting A M₀ N₀) (h1 : IsOperatorSplitting A M₁ N₁)
    (hM01 : Commute M₀ M₁) (b x₀ : V) :
    let r₀ := opResidual A b x₀
    let x₁ := splittingStep M₀ N₀ h0.isOperatorSplitting.isUnit b x₀
    let r₁ := opResidual A b x₁
    let v₀ := splittingIncrement M₀ h0.isOperatorSplitting.isUnit r₀
    let v₁ := splittingIncrement M₁ h1.isUnit r₁
    (M₁ * M₀) (v₀ + v₁) = -(M₁ + N₀) r₀ := by
  dsimp only
  set hM₀ := h0.isOperatorSplitting.isUnit; set r₀ := opResidual A b x₀
  set x₁ := splittingStep M₀ N₀ hM₀ b x₀; set v₀ := splittingIncrement M₀ hM₀ r₀
  set v₁ := splittingIncrement M₁ h1.isUnit (opResidual A b x₁)
  have hMv0 : M₀ v₀ = -r₀ := apply_splittingIncrement M₀ hM₀ r₀
  have hMv1 : M₁ v₁ = N₀ v₀ := by
    rw [show v₁ = splittingIncrement M₁ h1.isUnit (opResidual A b x₁) from rfl,
      apply_splittingIncrement, opResidual_splittingStep_eq_neg_apply h0.isOperatorSplitting,
      neg_neg]
  have hM0v0 : (M₁ * M₀) v₀ = -M₁ r₀ := by rw [mul_apply_eq_comp, hMv0, map_neg]
  have hM0v1 : (M₁ * M₀) v₁ = -N₀ r₀ := by
    rw [← hM01.eq, mul_apply_eq_comp, hMv1, ← mul_apply_eq_comp, h0.commute.eq,
      mul_apply_eq_comp, hMv0, map_neg]
  rw [map_add, hM0v0, hM0v1, ← neg_add, LinearMap.add_apply]

/-- Nonstationary `k`-indexed two-step increment equation. -/
theorem mul_add_splittingIncrement_nonstationaryIter {A : End R V}
    {M N : ℕ → End R V} (hsplit : ∀ k, IsOperatorSplitting A (M k) (N k))
    (k : ℕ) (hcommk : Commute (M k) (N k)) (hMkk : Commute (M k) (M (k + 1))) (b x₀ : V) :
    let x := nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀
    let r := fun j ↦ opResidual A b (x j)
    let v := fun j ↦ splittingIncrement (M j) (hsplit j).isUnit (r j)
    (M (k + 1) * M k) (v k + v (k + 1)) = -(M (k + 1) + N k) (r k) :=
  mul_add_splittingIncrement_eq_neg_add_mul_opResidual ⟨hsplit k, hcommk⟩ (hsplit (k + 1)) hMkk b _

end TwoStepIncrement

/-! ### 5. Inverse Real-Invariance and Real-Valued ADI Double-Step Theorem -/

section RealDoubleStep

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  {L : Submodule ℝ V}

private lemma smul_mem_of_im_eq_zero {c : ℂ} (hc : c.im = 0) {v : V} (hv : v ∈ L) :
    c • v ∈ L := by
  have hcr : c = (c.re : ℂ) := Complex.ext rfl hc
  have hr : (c.re : ℂ) • v = c.re • v := by
    rw [← smul_one_smul ℂ c.re v, Complex.real_smul, mul_one]
  rw [hcr, hr]; exact L.smul_mem c.re hv

private lemma mapsTo_poly2 {f : End ℂ V} (hf : Set.MapsTo f L L) {c₁ c₀ : ℂ}
    (hc₁ : c₁.im = 0) (hc₀ : c₀.im = 0) :
    Set.MapsTo ⇑(f ^ 2 + c₁ • f + c₀ • (1 : End ℂ V)) L L := by
  intro x hx
  simp only [LinearMap.add_apply, LinearMap.smul_apply, pow_two, mul_apply_eq_comp,
    one_apply_eq_self]
  exact L.add_mem (L.add_mem (hf (hf hx)) (smul_mem_of_im_eq_zero hc₁ (hf hx)))
    (smul_mem_of_im_eq_zero hc₀ hx)

private lemma mapsTo_poly2_sub {f : End ℂ V} (hf : Set.MapsTo f L L) {c₁ c₀ : ℂ}
    (hc₁ : c₁.im = 0) (hc₀ : c₀.im = 0) :
    Set.MapsTo ⇑(f ^ 2 - c₁ • f + c₀ • (1 : End ℂ V)) L L := by
  intro x hx
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, pow_two,
    mul_apply_eq_comp, one_apply_eq_self]
  exact L.add_mem (L.sub_mem (hf (hf hx)) (smul_mem_of_im_eq_zero hc₁ (hf hx)))
    (smul_mem_of_im_eq_zero hc₀ hx)

/-- If `L` is maximal totally real in `V`, `f` is a unit, and `Set.MapsTo f L L`, then
`Set.MapsTo (↑hf.unit⁻¹) L L`. -/
theorem mapsTo_inv_of_mapsTo
    (hL : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L)
    {f : End ℂ V} (hf : IsUnit f) (hfmap : Set.MapsTo f L L) :
    Set.MapsTo (↑hf.unit⁻¹ : End ℂ V) L L := by
  intro y hy; set v : V := (↑hf.unit⁻¹ : End ℂ V) y
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, hab⟩ :=
    Submodule.mem_sup.mp (hL.sup_eq_top ▸ Submodule.mem_top : v ∈ _)
  simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply] at hab
  have hfv : f v = y := by
    change (f * ↑hf.unit⁻¹) y = y; rw [mul_units_inv hf, one_apply_eq_self]
  have hfab : f a + Complex.I • f b = y := by rw [← map_smul, ← map_add, hab, hfv]
  have hIb : Complex.I • f b ∈ L ⊓ L.map ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) :=
    ⟨by rw [eq_sub_of_add_eq' hfab]; exact L.sub_mem hy (hfmap ha), ⟨f b, hfmap hb, rfl⟩⟩
  rw [hL.inf_eq_bot, Submodule.mem_bot, smul_eq_zero] at hIb
  have hb0 : b = 0 := isUnit_injective hf (by simpa using hIb.resolve_left Complex.I_ne_zero)
  rw [← hab, hb0, smul_zero, add_zero]; exact ha

private lemma adi_double_step_maps_and_unit {HOp VOp : End ℂ V}
    (hHL : Set.MapsTo HOp L L) (hVL : Set.MapsTo VOp L L) (hcomm : Commute HOp VOp)
    {α₀ β₀ α₁ β₁ : ℂ} (h0 : α₀ + β₀ ≠ 0) (h1 : α₁ + β₁ ≠ 0)
    (hH0 : IsUnit (adiHPlus HOp α₀)) (hV0 : IsUnit (adiVPlus VOp β₀))
    (hH1 : IsUnit (adiHPlus HOp α₁)) (hV1 : IsUnit (adiVPlus VOp β₁))
    (hα_mul : (α₀ * α₁).im = 0) (hα_add : (α₀ + α₁).im = 0)
    (hβ_mul : (β₀ * β₁).im = 0) (hβ_add : (β₀ + β₁).im = 0) :
    let σ := (α₁ + β₁) * (α₀ + β₀)
    let M₀ := adiSplitM HOp VOp α₀ β₀; let N₀ := adiSplitN HOp VOp α₀ β₀
    let M₁ := adiSplitM HOp VOp α₁ β₁; let N₁ := adiSplitN HOp VOp α₁ β₁
    Set.MapsTo (σ • (M₁ * M₀)) L L ∧ Set.MapsTo (σ • (N₁ * N₀)) L L ∧
      Set.MapsTo (σ • (M₁ + N₀)) L L ∧ IsUnit (σ • (M₁ * M₀)) := by
  dsimp only
  set σ := (α₁ + β₁) * (α₀ + β₀); have hσ : σ ≠ 0 := mul_ne_zero h1 h0
  set hsp0 := isOperatorSplitting_adiSplit HOp VOp h0 hH0 hV0
  set hsp1 := isOperatorSplitting_adiSplit HOp VOp h1 hH1 hV1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_adiSplitM_mul HOp VOp hcomm h0 h1]
    exact fun _ hx ↦ mapsTo_poly2 hHL hα_add hα_mul (mapsTo_poly2 hVL hβ_add hβ_mul hx)
  · rw [smul_adiSplitN_mul HOp VOp hcomm h0 h1]
    exact fun _ hx ↦ mapsTo_poly2_sub hHL hβ_add hβ_mul (mapsTo_poly2_sub hVL hα_add hα_mul hx)
  · rw [smul_adiSplitM_add_adiSplitN HOp VOp h0 h1]
    have hc1 : (α₀ + α₁ + β₀ + β₁).im = 0 := by
      rw [show α₀ + α₁ + β₀ + β₁ = (α₀ + α₁) + (β₀ + β₁) by ring, Complex.add_im,
        hα_add, hβ_add, add_zero]
    have hc2 : (β₀ * β₁ - α₀ * α₁).im = 0 := by rw [Complex.sub_im, hβ_mul, hα_mul, sub_zero]
    have hc3 : ((α₀ + α₁) * (β₀ * β₁) + (α₀ * α₁) * (β₀ + β₁)).im = 0 := by
      simp [Complex.add_im, Complex.mul_im, hα_add, hβ_mul, hα_mul, hβ_add]
    intro x hx
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      one_apply_eq_self]
    exact L.add_mem (L.add_mem (smul_mem_of_im_eq_zero hc1 (hHL (hVL hx)))
      (smul_mem_of_im_eq_zero hc2 (L.sub_mem (hHL hx) (hVL hx)))) (smul_mem_of_im_eq_zero hc3 hx)
  · refine ⟨⟨σ • (adiSplitM HOp VOp α₁ β₁ * adiSplitM HOp VOp α₀ β₀),
        σ⁻¹ • (↑hsp0.isUnit.unit⁻¹ * ↑hsp1.isUnit.unit⁻¹), ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ, one_smul, mul_assoc,
        ← mul_assoc (adiSplitM HOp VOp α₀ β₀), mul_units_inv hsp0.isUnit, one_mul,
        mul_units_inv hsp1.isUnit]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hσ, one_smul, mul_assoc,
        ← mul_assoc (↑hsp1.isUnit.unit⁻¹ : End ℂ V), units_inv_mul hsp1.isUnit, one_mul,
        units_inv_mul hsp0.isUnit]

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
private lemma prod_iterOp_eq_inv_smul_mul {M₀ N₀ M₁ N₁ : End ℂ V}
    (h0 : IsUnit M₀) (h1 : IsUnit M₁) (hMM : Commute M₀ M₁) (hM0N1 : Commute M₀ N₁)
    {σ : ℂ} (hP : IsUnit (σ • (M₁ * M₀))) :
    splittingIterOp M₁ N₁ h1 * splittingIterOp M₀ N₀ h0 = ↑hP.unit⁻¹ * (σ • (N₁ * N₀)) := by
  rw [splittingIterOp_def, splittingIterOp_def]
  have hN1M0 := (commute_inv_of_commute h0 hM0N1).symm
  have hM1_inv := (commute_inv_of_commute h1 hMM.symm).symm
  apply (IsUnit.mul_right_inj hP).mp
  calc σ • (M₁ * M₀) * (↑h1.unit⁻¹ * N₁ * (↑h0.unit⁻¹ * N₀))
    _ = σ • (M₁ * (M₀ * ↑h1.unit⁻¹) * (N₁ * ↑h0.unit⁻¹) * N₀) := by
        rw [smul_mul_assoc]; simp only [mul_assoc]
    _ = σ • (M₁ * (↑h1.unit⁻¹ * M₀) * (↑h0.unit⁻¹ * N₁) * N₀) := by rw [hM1_inv.eq, hN1M0.eq]
    _ = σ • (M₁ * ↑h1.unit⁻¹ * (M₀ * ↑h0.unit⁻¹) * (N₁ * N₀)) := by simp only [mul_assoc]
    _ = σ • (N₁ * N₀) := by rw [mul_units_inv h1, mul_units_inv h0, one_mul, one_mul]
    _ = σ • (M₁ * M₀) * (↑hP.unit⁻¹ * (σ • (N₁ * N₀))) := by
        rw [← mul_assoc, mul_units_inv hP, one_mul]

/-- **Real-Valued ADI Double-Step Theorem**: under real-invariant commuting `HOp, VOp` and real
quadratic shift sums/products `(α₀ * α₁).im = (α₀ + α₁).im = (β₀ * β₁).im = (β₀ + β₁).im = 0`,
`x₀ ∈ L` and `r₀ ∈ L` imply `r₂ ∈ L`, `v₀ + v₁ ∈ L`, and `x₂ ∈ L`. -/
theorem adi_real_double_step
    (hL : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L)
    {HOp VOp : End ℂ V} (hHL : Set.MapsTo HOp L L) (hVL : Set.MapsTo VOp L L)
    (hcomm : Commute HOp VOp) {α₀ β₀ α₁ β₁ : ℂ}
    (h0 : α₀ + β₀ ≠ 0) (h1 : α₁ + β₁ ≠ 0)
    (hH0 : IsUnit (adiHPlus HOp α₀)) (hV0 : IsUnit (adiVPlus VOp β₀))
    (hH1 : IsUnit (adiHPlus HOp α₁)) (hV1 : IsUnit (adiVPlus VOp β₁))
    (hα_mul : (α₀ * α₁).im = 0) (hα_add : (α₀ + α₁).im = 0)
    (hβ_mul : (β₀ * β₁).im = 0) (hβ_add : (β₀ + β₁).im = 0)
    (b x₀ : V) (hx₀ : x₀ ∈ L) (hr₀ : opResidual (HOp + VOp) b x₀ ∈ L) :
    let M₀ := adiSplitM HOp VOp α₀ β₀; let N₀ := adiSplitN HOp VOp α₀ β₀
    let M₁ := adiSplitM HOp VOp α₁ β₁; let N₁ := adiSplitN HOp VOp α₁ β₁
    let hM₀ := (isOperatorSplitting_adiSplit HOp VOp h0 hH0 hV0).isUnit
    let hM₁ := (isOperatorSplitting_adiSplit HOp VOp h1 hH1 hV1).isUnit
    let x₁ := splittingStep M₀ N₀ hM₀ b x₀; let x₂ := splittingStep M₁ N₁ hM₁ b x₁
    let r₀ := opResidual (HOp + VOp) b x₀; let r₁ := opResidual (HOp + VOp) b x₁
    let r₂ := opResidual (HOp + VOp) b x₂
    let v₀ := splittingIncrement M₀ hM₀ r₀; let v₁ := splittingIncrement M₁ hM₁ r₁
    r₂ ∈ L ∧ v₀ + v₁ ∈ L ∧ x₂ ∈ L := by
  dsimp only
  set σ : ℂ := (α₁ + β₁) * (α₀ + β₀)
  set M₀ := adiSplitM HOp VOp α₀ β₀; set N₀ := adiSplitN HOp VOp α₀ β₀
  set M₁ := adiSplitM HOp VOp α₁ β₁; set N₁ := adiSplitN HOp VOp α₁ β₁
  set hsp0 := isOperatorSplitting_adiSplit HOp VOp h0 hH0 hV0
  set hsp1 := isOperatorSplitting_adiSplit HOp VOp h1 hH1 hV1
  let hfc := isFullyCommutingSplitting_adiSplit HOp VOp hcomm
    (fun j : Bool ↦ if j then α₁ else α₀) (fun j : Bool ↦ if j then β₁ else β₀)
    (fun j ↦ by cases j <;> assumption) (fun j ↦ by cases j <;> assumption)
    (fun j ↦ by cases j <;> assumption)
  have hMM : Commute M₀ M₁ := by simpa using hfc.commute_M_M false true
  have hMN0 : Commute M₀ N₀ := by simpa using hfc.commute_M_N false false
  have hMN1 : Commute M₁ N₁ := by simpa using hfc.commute_M_N true true
  have hM0N1 : Commute M₀ N₁ := by simpa using hfc.commute_M_N false true
  obtain ⟨hP_map, hQ_map, hS_map, hP_unit⟩ := adi_double_step_maps_and_unit hHL hVL hcomm h0 h1
    hH0 hV0 hH1 hV1 hα_mul hα_add hβ_mul hβ_add
  have hPinv_map := mapsTo_inv_of_mapsTo hL hP_unit hP_map
  have hr2_mem : opResidual (HOp + VOp) b (splittingStep M₁ N₁ hsp1.isUnit b
      (splittingStep M₀ N₀ hsp0.isUnit b x₀)) ∈ L := by
    rw [opResidual_splittingStep ⟨hsp1, hMN1⟩, opResidual_splittingStep ⟨hsp0, hMN0⟩,
      ← mul_apply_eq_comp, prod_iterOp_eq_inv_smul_mul hsp0.isUnit hsp1.isUnit hMM hM0N1 hP_unit]
    exact hPinv_map (hQ_map hr₀)
  have hv_mem : splittingIncrement M₀ hsp0.isUnit (opResidual (HOp + VOp) b x₀) +
      splittingIncrement M₁ hsp1.isUnit (opResidual (HOp + VOp) b
        (splittingStep M₀ N₀ hsp0.isUnit b x₀)) ∈ L := by
    have hinc := mul_add_splittingIncrement_eq_neg_add_mul_opResidual ⟨hsp0, hMN0⟩ hsp1 hMM b x₀
    dsimp only at hinc
    have hscaled := congrArg (σ • ·) hinc
    change (σ • (M₁ * M₀)) _ = σ • _ at hscaled; rw [smul_neg] at hscaled
    have hres := congrArg (↑hP_unit.unit⁻¹ : End ℂ V) hscaled
    rw [← mul_apply_eq_comp, units_inv_mul hP_unit, one_apply_eq_self, map_neg] at hres
    rw [hres]; exact L.neg_mem (hPinv_map (hS_map hr₀))
  have hx2_eq : splittingStep M₁ N₁ hsp1.isUnit b (splittingStep M₀ N₀ hsp0.isUnit b x₀) =
      x₀ + (splittingIncrement M₀ hsp0.isUnit (opResidual (HOp + VOp) b x₀) +
        splittingIncrement M₁ hsp1.isUnit (opResidual (HOp + VOp) b
          (splittingStep M₀ N₀ hsp0.isUnit b x₀))) := by
    rw [splittingStep_eq_add_increment hsp1, splittingStep_eq_add_increment hsp0, add_assoc]
  exact ⟨hr2_mem, hv_mem, by rw [hx2_eq]; exact L.add_mem hx₀ hv_mem⟩

/-- Nonstationary `k → k + 2` form of the Real-Valued ADI Double-Step Theorem. -/
theorem adi_real_double_step_nonstationaryIter
    (hL : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L)
    {HOp VOp : End ℂ V} (hHL : Set.MapsTo HOp L L) (hVL : Set.MapsTo VOp L L)
    (hcomm : Commute HOp VOp) {α β : ℕ → ℂ} (hαβ : ∀ j, α j + β j ≠ 0)
    (hH : ∀ j, IsUnit (adiHPlus HOp (α j))) (hV : ∀ j, IsUnit (adiVPlus VOp (β j))) (k : ℕ)
    (hα_mul : (α k * α (k + 1)).im = 0) (hα_add : (α k + α (k + 1)).im = 0)
    (hβ_mul : (β k * β (k + 1)).im = 0) (hβ_add : (β k + β (k + 1)).im = 0) (b x₀ : V) :
    let hM := fun j ↦ (isOperatorSplitting_adiSplit HOp VOp (hαβ j) (hH j) (hV j)).isUnit
    let x := nonstationaryIter (fun j ↦ adiSplitM HOp VOp (α j) (β j))
      (fun j ↦ adiSplitN HOp VOp (α j) (β j)) hM b x₀
    let r := fun j ↦ opResidual (HOp + VOp) b (x j)
    let v := fun j ↦ splittingIncrement (adiSplitM HOp VOp (α j) (β j)) (hM j) (r j)
    x k ∈ L → r k ∈ L → r (k + 2) ∈ L ∧ v k + v (k + 1) ∈ L ∧ x (k + 2) ∈ L :=
  fun hxk hrk ↦ adi_real_double_step hL hHL hVL hcomm (hαβ k) (hαβ (k + 1)) (hH k) (hV k)
    (hH (k + 1)) (hV (k + 1)) hα_mul hα_add hβ_mul hβ_add b _ hxk hrk

private lemma isUnit_add_star_smul_one
    (hL : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L)
    {T : End ℂ V} (hTL : Set.MapsTo T L L) {c : ℂ} (hT : IsUnit (T + c • 1)) :
    IsUnit (T + star c • 1) := by
  have hmax : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ)
      L.subtype.range := by simpa only [Submodule.range_subtype] using hL
  let K := L.subtype.conjugationOfMaximalTotallyReal L.injective_subtype hmax
  have hfix : ∀ u ∈ L, K u = u := fun u hu ↦
    (L.subtype.conjugationOfMaximalTotallyReal_eq_self_iff L.injective_subtype hmax u).mpr
      (by simpa using hu)
  have hKT : ∀ v : V, K (T v) = T (K v) := by
    intro v
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, hab⟩ :=
      Submodule.mem_sup.mp (hL.sup_eq_top ▸ Submodule.mem_top : v ∈ _)
    rw [← hab]; simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, map_add,
      map_smul, map_smulₛₗ, Complex.conj_I, neg_smul, map_neg, hfix a ha, hfix b hb,
      hfix (T a) (hTL ha), hfix (T b) (hTL hb)]
  let g : End ℂ V :=
    { toFun := fun v ↦ K ((↑hT.unit⁻¹ : End ℂ V) (K v))
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smulₛₗ, RingHom.id_apply, Complex.conj_conj] }
  have hKK := L.subtype.conjugationOfMaximalTotallyReal_conjugationOfMaximalTotallyReal
    L.injective_subtype hmax
  refine ⟨⟨T + star c • 1, g, LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_⟩, rfl⟩
  · change (T + star c • 1) (K ((↑hT.unit⁻¹ : End ℂ V) (K v))) = v
    have hKc : ∀ w : V, (T + star c • 1) (K w) = K ((T + c • 1) w) := fun w ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add,
        map_smulₛₗ, hKT w]; rfl
    rw [hKc, show (T + c • 1) ((↑hT.unit⁻¹ : End ℂ V) (K v)) = K v from by
      change ((T + c • 1) * ↑hT.unit⁻¹) (K v) = K v; rw [mul_units_inv hT, one_apply_eq_self], hKK]
  · change K ((↑hT.unit⁻¹ : End ℂ V) (K ((T + star c • 1) v))) = v
    have hKc : ∀ w : V, K ((T + star c • 1) w) = (T + c • 1) (K w) := fun w ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add,
        map_smulₛₗ, hKT w, Complex.star_def, Complex.conj_conj]
    rw [hKc, show (↑hT.unit⁻¹ : End ℂ V) ((T + c • 1) (K v)) = K v from by
      change (↑hT.unit⁻¹ * (T + c • 1)) (K v) = K v; rw [units_inv_mul hT, one_apply_eq_self], hKK]

/-- **Conjugate-pair specialization of the Real-Valued ADI Double-Step Theorem**. -/
theorem adi_real_double_step_conj
    (hL : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L)
    {HOp VOp : End ℂ V} (hHL : Set.MapsTo HOp L L) (hVL : Set.MapsTo VOp L L)
    (hcomm : Commute HOp VOp) {α₀ β₀ : ℂ} (h0 : α₀ + β₀ ≠ 0)
    (hH0 : IsUnit (adiHPlus HOp α₀)) (hV0 : IsUnit (adiVPlus VOp β₀))
    (b x₀ : V) (hx₀ : x₀ ∈ L) (hr₀ : opResidual (HOp + VOp) b x₀ ∈ L) :
    let M₀ := adiSplitM HOp VOp α₀ β₀; let N₀ := adiSplitN HOp VOp α₀ β₀
    let M₁ := adiSplitM HOp VOp (star α₀) (star β₀)
    let N₁ := adiSplitN HOp VOp (star α₀) (star β₀)
    let h1 : star α₀ + star β₀ ≠ 0 := by rw [← star_add]; exact star_ne_zero.mpr h0
    let hH1 : IsUnit (adiHPlus HOp (star α₀)) := by
      simpa only [adiHPlus_def] using isUnit_add_star_smul_one hL hHL hH0
    let hV1 : IsUnit (adiVPlus VOp (star β₀)) := by
      simpa only [adiVPlus_def] using isUnit_add_star_smul_one hL hVL hV0
    let hM₀ := (isOperatorSplitting_adiSplit HOp VOp h0 hH0 hV0).isUnit
    let hM₁ := (isOperatorSplitting_adiSplit HOp VOp h1 hH1 hV1).isUnit
    let x₁ := splittingStep M₀ N₀ hM₀ b x₀; let x₂ := splittingStep M₁ N₁ hM₁ b x₁
    let r₀ := opResidual (HOp + VOp) b x₀; let r₁ := opResidual (HOp + VOp) b x₁
    let r₂ := opResidual (HOp + VOp) b x₂
    let v₀ := splittingIncrement M₀ hM₀ r₀; let v₁ := splittingIncrement M₁ hM₁ r₁
    r₂ ∈ L ∧ v₀ + v₁ ∈ L ∧ x₂ ∈ L :=
  adi_real_double_step hL hHL hVL hcomm h0 (by rw [← star_add]; exact star_ne_zero.mpr h0)
    hH0 hV0 (by simpa only [adiHPlus_def] using isUnit_add_star_smul_one hL hHL hH0)
    (by simpa only [adiVPlus_def] using isUnit_add_star_smul_one hL hVL hV0)
    (by simp [Complex.mul_im]; ring) (by simp [Complex.add_im])
    (by simp [Complex.mul_im]; ring) (by simp [Complex.add_im]) b x₀ hx₀ hr₀

end RealDoubleStep

/-! ### 6. Concrete `Fin 2 → ℂ` Positive and Negative Witnesses -/

section FinTwoWitnesses

private def realPiSubmodule (n : ℕ) : Submodule ℝ (Fin n → ℂ) where
  carrier := {v : Fin n → ℂ | ∀ i, (v i).im = 0}
  add_mem' {u v} hu hv i := by simp [hu i, hv i]
  zero_mem' _ := by simp
  smul_mem' r v hv i := by simp [Complex.real_smul, hv i]

private lemma isMaximalTotallyReal_realPi (n : ℕ) :
    TauCeti.IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ (Fin n → ℂ) Complex.I).restrictScalars ℝ) (realPiSubmodule n) := by
  rw [TauCeti.isMaximalTotallyReal_iff]
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rintro v hv ⟨w, hw, rfl⟩; ext i
    have h3 : (Complex.I * w i).im = 0 := hv i
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h3
    exact Complex.ext (by simp [hw i]) (hv i)
  · intro v _
    exact Submodule.mem_sup.mpr ⟨fun i ↦ ((v i).re : ℂ), fun _ ↦ by simp,
      Complex.I • (fun i ↦ ((v i).im : ℂ)), ⟨fun i ↦ ((v i).im : ℂ), fun _ ↦ by simp, rfl⟩,
      by ext i; simp [mul_comm Complex.I, Complex.re_add_im]⟩

private def twoByTwo (a b c d : ℂ) : End ℂ (Fin 2 → ℂ) where
  toFun v := ![a * v 0 + b * v 1, c * v 0 + d * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp <;> ring

@[simp] private lemma twoByTwo_apply (a b c d : ℂ) (v : Fin 2 → ℂ) :
    twoByTwo a b c d v = ![a * v 0 + b * v 1, c * v 0 + d * v 1] := rfl

private lemma isUnit_symmTwoLin (a : ℂ) (ha : a ^ 2 - 1 ≠ 0) : IsUnit (twoByTwo a 1 1 a) := by
  let invLin := (a ^ 2 - 1)⁻¹ • twoByTwo a (-1) (-1) a
  refine ⟨⟨twoByTwo a 1 1 a, invLin, LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_⟩, rfl⟩
  · ext i; fin_cases i <;> simp [invLin] <;> field_simp <;> ring
  · ext i; fin_cases i <;> simp [invLin] <;> field_simp <;> ring

private lemma twoByTwo_isUnit (a b c d a' b' c' d' : ℂ)
    (h1 : a * a' + b * c' = 1 ∧ a * b' + b * d' = 0 ∧ c * a' + d * c' = 0 ∧ c * b' + d * d' = 1)
    (h2 : a' * a + b' * c = 1 ∧ a' * b + b' * d = 0 ∧ c' * a + d' * c = 0 ∧ c' * b + d' * d = 1) :
    IsUnit (twoByTwo a b c d) ∧ ∀ h : IsUnit (twoByTwo a b c d),
      (↑h.unit⁻¹ : End ℂ (Fin 2 → ℂ)) = twoByTwo a' b' c' d' := by
  have hmul (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℂ) (e1 : x₁ * y₁ + x₂ * y₃ = 1)
      (e2 : x₁ * y₂ + x₂ * y₄ = 0) (e3 : x₃ * y₁ + x₄ * y₃ = 0) (e4 : x₃ * y₂ + x₄ * y₄ = 1) :
      twoByTwo x₁ x₂ x₃ x₄ * twoByTwo y₁ y₂ y₃ y₄ = 1 := by
    refine LinearMap.ext fun v ↦ ?_; ext i; fin_cases i
    · simp [mul_apply_eq_comp, one_apply_eq_self]
      linear_combination (v 0) * e1 + (v 1) * e2
    · simp [mul_apply_eq_comp, one_apply_eq_self]
      linear_combination (v 0) * e3 + (v 1) * e4
  have hu : IsUnit (twoByTwo a b c d) := ⟨⟨twoByTwo a b c d, twoByTwo a' b' c' d',
    hmul a b c d a' b' c' d' h1.1 h1.2.1 h1.2.2.1 h1.2.2.2,
    hmul a' b' c' d' a b c d h2.1 h2.2.1 h2.2.2.1 h2.2.2.2⟩, rfl⟩
  refine ⟨hu, fun h ↦ (IsUnit.mul_right_inj h).mp ?_⟩
  rw [mul_units_inv h, hmul a b c d a' b' c' d' h1.1 h1.2.1 h1.2.2.1 h1.2.2.2]

/-- Concrete non-scalar commuting ADI witness on `Fin 2 → ℂ`:
`x₁ ∉ L` is non-real while `x₂ ∈ L` and `r₂ ∈ L` return to the maximal totally real subspace
`L`. -/
theorem exists_adi_nonScalar_nonReal_mid_real_double_step_fin_two :
    ∃ (L : Submodule ℝ (Fin 2 → ℂ)) (HOp VOp : End ℂ (Fin 2 → ℂ))
      (α₀ β₀ : ℂ) (b x₀ : Fin 2 → ℂ),
      TauCeti.IsMaximalTotallyReal
        ((LinearMap.lsmul ℂ (Fin 2 → ℂ) Complex.I).restrictScalars ℝ) L ∧
      (¬ ∃ c : ℂ, HOp = c • 1) ∧ (¬ ∃ c : ℂ, VOp = c • 1) ∧
      Commute HOp VOp ∧ Set.MapsTo HOp L L ∧ Set.MapsTo VOp L L ∧
      x₀ ∈ L ∧ opResidual (HOp + VOp) b x₀ ∈ L ∧
      ∃ (h0 : α₀ + β₀ ≠ 0) (h1 : star α₀ + star β₀ ≠ 0)
        (hH0 : IsUnit (adiHPlus HOp α₀)) (hV0 : IsUnit (adiVPlus VOp β₀))
        (hH1 : IsUnit (adiHPlus HOp (star α₀))) (hV1 : IsUnit (adiVPlus VOp (star β₀))),
        let M₀ := adiSplitM HOp VOp α₀ β₀; let N₀ := adiSplitN HOp VOp α₀ β₀
        let M₁ := adiSplitM HOp VOp (star α₀) (star β₀)
        let N₁ := adiSplitN HOp VOp (star α₀) (star β₀)
        let hM₀ := (isOperatorSplitting_adiSplit HOp VOp h0 hH0 hV0).isUnit
        let hM₁ := (isOperatorSplitting_adiSplit HOp VOp h1 hH1 hV1).isUnit
        let x₁ := splittingStep M₀ N₀ hM₀ b x₀; let x₂ := splittingStep M₁ N₁ hM₁ b x₁
        x₁ ∉ L ∧ x₂ ∈ L ∧ opResidual (HOp + VOp) b x₂ ∈ L := by
  let L := realPiSubmodule 2; let hL := isMaximalTotallyReal_realPi 2
  let HOp := twoByTwo 2 1 1 2; let VOp := twoByTwo 3 1 1 3
  let α₀ : ℂ := Complex.I; let β₀ : ℂ := Complex.I
  let b : Fin 2 → ℂ := ![1, 0]; let x₀ : Fin 2 → ℂ := 0
  have hnon (a : ℂ) : ¬ ∃ c : ℂ, twoByTwo a 1 1 a = c • 1 := fun ⟨c, hc⟩ ↦ by
    have hv := congrArg (fun f : End ℂ (Fin 2 → ℂ) ↦ (f ![0, 1]) 0) hc; simp at hv
  have hcomm : Commute HOp VOp := by ext v i; fin_cases i <;> simp [HOp, VOp] <;> ring
  have hHL : Set.MapsTo HOp L L := fun v hv i ↦ by fin_cases i <;> simp [HOp, hv 0, hv 1]
  have hVL : Set.MapsTo VOp L L := fun v hv i ↦ by fin_cases i <;> simp [VOp, hv 0, hv 1]
  have hx0 : x₀ ∈ L := fun _ ↦ by simp [x₀]
  have hr0 : opResidual (HOp + VOp) b x₀ ∈ L := fun i ↦ by
    fin_cases i <;> simp [opResidual_def, x₀, b]
  have h0 : α₀ + β₀ ≠ 0 := by simp [α₀, β₀, Complex.ext_iff]
  have h1 : star α₀ + star β₀ ≠ 0 := by rw [← star_add]; exact star_ne_zero.mpr h0
  have hunit (k : ℝ) (hk : k ≠ 0) (c : ℂ) (hc : c = Complex.I ∨ c = -Complex.I) :
      IsUnit (twoByTwo (k : ℂ) 1 1 k + c • 1) := by
    have heq : twoByTwo (k : ℂ) 1 1 k + c • 1 = twoByTwo (k + c) 1 1 (k + c) := by
      ext v i; fin_cases i <;> simp <;> ring
    rw [heq]; apply isUnit_symmTwoLin; intro h; have him := congrArg Complex.im h
    exact hk (by rcases hc with rfl | rfl <;> (simp [pow_two] at him; linarith))
  have hH0 : IsUnit (adiHPlus HOp α₀) := hunit 2 (by norm_num) α₀ (Or.inl rfl)
  have hV0 : IsUnit (adiVPlus VOp β₀) := hunit 3 (by norm_num) β₀ (Or.inl rfl)
  have hH1 : IsUnit (adiHPlus HOp (star α₀)) :=
    hunit 2 (by norm_num) (star α₀) (Or.inr (by simp [α₀]))
  have hV1 : IsUnit (adiVPlus VOp (star β₀)) :=
    hunit 3 (by norm_num) (star β₀) (Or.inr (by simp [β₀]))
  refine ⟨L, HOp, VOp, α₀, β₀, b, x₀, hL, hnon 2, hnon 3, hcomm, hHL, hVL, hx0, hr0,
    h0, h1, hH0, hV0, hH1, hV1, ?_⟩
  dsimp only
  set M₀ := adiSplitM HOp VOp α₀ β₀; set N₀ := adiSplitN HOp VOp α₀ β₀
  set hM₀ := (isOperatorSplitting_adiSplit HOp VOp h0 hH0 hV0).isUnit
  set x₁ := splittingStep M₀ N₀ hM₀ b x₀
  have hx1_not : x₁ ∉ L := by
    intro hx1L
    have hMx : M₀ x₁ = b := (apply_splittingStep M₀ N₀ hM₀ b x₀).trans (by simp [x₀])
    have hprod := congrArg ((α₀ + β₀) • ·) hMx
    have hM0s : (α₀ + β₀) • M₀ x₁ = (adiHPlus HOp α₀ * adiVPlus VOp β₀) x₁ := by
      simp only [M₀, adiSplitM_def, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ h0, one_smul]
    rw [hM0s] at hprod
    have hre0 := congrArg (fun v : Fin 2 → ℂ ↦ (v 0).re) hprod
    have hre1 := congrArg (fun v : Fin 2 → ℂ ↦ (v 1).re) hprod
    have him0 := congrArg (fun v : Fin 2 → ℂ ↦ (v 0).im) hprod
    simp only [mul_apply_eq_comp, adiHPlus_apply, adiVPlus_apply, HOp, VOp, twoByTwo_apply,
      α₀, β₀, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, hx1L 0, hx1L 1] at hre0 hre1 him0
    norm_num at hre0 hre1 him0; linarith
  have hconj := adi_real_double_step_conj hL hHL hVL hcomm h0 hH0 hV0 b x₀ hx0 hr0
  exact ⟨hx1_not, hconj.2.2, hconj.1⟩

/-- Concrete non-commuting `Fin 2 → ℂ` splitting witness failing both `r₁ = G₀ r₀` and step
permutation invariance. -/
theorem exists_noncommuting_splitting_failure_fin_two :
    ∃ (A M₀ N₀ M₁ N₁ : End ℂ (Fin 2 → ℂ))
      (h0 : IsOperatorSplitting A M₀ N₀) (h1 : IsOperatorSplitting A M₁ N₁)
      (b x₀ : Fin 2 → ℂ),
      ¬ Commute M₀ N₀ ∧
      opResidual A b (splittingStep M₀ N₀ h0.isUnit b x₀) ≠
        splittingIterOp M₀ N₀ h0.isUnit (opResidual A b x₀) ∧
      splittingStep M₁ N₁ h1.isUnit b (splittingStep M₀ N₀ h0.isUnit b x₀) ≠
        splittingStep M₀ N₀ h0.isUnit b (splittingStep M₁ N₁ h1.isUnit b x₀) := by
  let A := twoByTwo 1 1 0 2
  let M₀ := twoByTwo 1 0 0 2; let N₀ := twoByTwo 0 (-1) 0 0
  let M₁ := twoByTwo 1 1 0 1; let N₁ := twoByTwo 0 0 0 (-1)
  obtain ⟨hM₀u, hinv0_fn⟩ := twoByTwo_isUnit 1 0 0 2 1 0 0 (2 : ℂ)⁻¹ (by norm_num) (by norm_num)
  obtain ⟨hM₁u, hinv1_fn⟩ := twoByTwo_isUnit 1 1 0 1 1 (-1) 0 1 (by norm_num) (by norm_num)
  have h0 : IsOperatorSplitting A M₀ N₀ := ⟨hM₀u, LinearMap.ext fun v ↦ by
    ext i; fin_cases i <;> simp [A, M₀, N₀]⟩
  have h1 : IsOperatorSplitting A M₁ N₁ := ⟨hM₁u, LinearMap.ext fun v ↦ by
    ext i; fin_cases i
    · simp [A, M₁, N₁]
    · simp [A, M₁, N₁]; ring⟩
  let b : Fin 2 → ℂ := ![1, 0]; let x₀ : Fin 2 → ℂ := ![0, 1]
  have hnoncomm : ¬ Commute M₀ N₀ := fun hc ↦ by
    have hval := congrArg (fun f : End ℂ (Fin 2 → ℂ) ↦ (f ![0, 1]) 0) hc.eq
    simp [M₀, N₀] at hval
  have hinv0 := hinv0_fn h0.isUnit; have hinv1 := hinv1_fn h1.isUnit
  have hr_fail : opResidual A b (splittingStep M₀ N₀ h0.isUnit b x₀) ≠
      splittingIterOp M₀ N₀ h0.isUnit (opResidual A b x₀) := fun heq ↦ by
    have h00 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) heq
    simp [opResidual_def, splittingStep_def, splittingIterOp_def, hinv0, A, N₀, b, x₀] at h00
  have hperm_fail : splittingStep M₁ N₁ h1.isUnit b (splittingStep M₀ N₀ h0.isUnit b x₀) ≠
      splittingStep M₀ N₀ h0.isUnit b (splittingStep M₁ N₁ h1.isUnit b x₀) := fun heq ↦ by
    have h00 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) heq
    simp [splittingStep_def, hinv0, hinv1, N₀, N₁, b, x₀] at h00
  exact ⟨A, M₀, N₀, M₁, N₁, h0, h1, b, x₀, hnoncomm, hr_fail, hperm_fail⟩

end FinTwoWitnesses

end PaperLib.Module.End
