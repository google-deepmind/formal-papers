/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.Basic
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.OperatorSpace.CStarAlgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Potapov--Möbius Transform on Bounded Hilbert-Space Operators

This module develops the Potapov--Möbius transform on bounded linear operators `H →L[ℂ] H` over a
complex Hilbert space `H` (Potapov 1955; Isidro--Stachó, *Holomorphic Automorphism Groups in
Banach Spaces*, Theorem 8.19; Caldwell--Greenbaum--Li 2017):

$$m_A(X) = (I - A A^*)^{-1/2}(X + A)(I + A^* X)^{-1}(I - A^* A)^{1/2}.$$

1. **Defect strict positivity and transform calculus** (`ContinuousLinearMap`):
   Strict positivity of `1 - A.adjoint * A` and `1 - A * A.adjoint` for strict contractions
   `‖A‖ < 1`, invertibility of `1 + A.adjoint * X` for `‖A‖ * ‖X‖ < 1`, definition and base case
   `potapovMobius 0 X = X`, and the defect-intertwining evaluation formula
   `potapovMobius_apply_invDefect_one_add`.
2. **Quadratic energy identity and Isidro--Stachó unit-ball contractivity**:
   Defect intertwining for `Ring.inverse`, the operator quadratic identity
   `(1 + X^* A)(1 - A^* A)^{-1}(1 + A^* X) - (X^* + A^*)(1 - A A^*)^{-1}(X + A) = 1 - X^* X`,
   its Hilbert-space vector energy identity, and `‖potapovMobius A X‖ ≤ 1` for `‖A‖ < 1` and
   `‖X‖ ≤ 1`.
3. **Matrix-amplified scalar shift compatibility, closed-subalgebra invariance, and equivariance**:
   The unital `⋆`-homomorphism `scalarAmplifyStarAlgHom`, block-operator multiplicativity and
   adjoint formulas, invariance of norm-closed subalgebras `A ≤ (K →L[ℂ] K)` under
   `potapovMobius (scalarAmplifyCLM K M) (blockCLM X)`, and equivariance under continuous unital
   algebra homomorphisms `θ : A →ₐ[ℂ] (H →L[ℂ] H)` via Neumann series continuity.
4. **First-order defect-root Taylor estimate and `[Nontrivial]` witnesses**:
   Spectral functional calculus estimate `‖(1 - P) ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ‖P‖` for
   `0 ≤ P` with `‖P‖ ≤ 1 / 2`, quadratic scaling corollaries for `(t • A)`, and concrete
   `[Nontrivial]` positive and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `ContinuousLinearMap.isStrictlyPositive_one_sub_adjoint_mul_self`,
  `ContinuousLinearMap.isStrictlyPositive_one_sub_mul_adjoint_self`,
  `ContinuousLinearMap.isUnit_one_add_adjoint_mul`, `ContinuousLinearMap.potapovMobius`,
  `ContinuousLinearMap.potapovMobius_def`, `ContinuousLinearMap.potapovMobius_zero_left`,
  `ContinuousLinearMap.potapovMobius_apply_invDefect_one_add`.
* `ContinuousLinearMap.ringInverse_one_sub_mul_adjoint_self_mul`,
  `ContinuousLinearMap.adjoint_mul_ringInverse_one_sub_mul_adjoint_self`,
  `ContinuousLinearMap.potapovMobius_quadratic_identity`,
  `ContinuousLinearMap.norm_invDefect_one_add_sq_sub_norm_invDefect_add_sq`,
  `ContinuousLinearMap.norm_potapovMobius_le_one`.
* `ContinuousLinearMap.blockCLM_one`, `ContinuousLinearMap.blockCLM_mul`,
  `ContinuousLinearMap.adjoint_blockCLM`, `ContinuousLinearMap.scalarAmplifyCLM_one`,
  `ContinuousLinearMap.scalarAmplifyCLM_mul`, `ContinuousLinearMap.adjoint_scalarAmplifyCLM`,
  `ContinuousLinearMap.scalarAmplifyStarAlgHom`,
  `ContinuousLinearMap.scalarAmplifyStarAlgHom_def`,
  `ContinuousLinearMap.scalarAmplifyStarAlgHom_apply`,
  `ContinuousLinearMap.norm_scalarAmplifyStarAlgHom_le`,
  `ContinuousLinearMap.potapovMobius_scalarAmplify_mem`,
  `ContinuousLinearMap.blockCLM_map_algHom_potapovMobius`.
* `ContinuousLinearMap.norm_rpow_neg_half_one_sub_sub_one_le`,
  `ContinuousLinearMap.norm_cfcSqrt_one_sub_sub_one_le`,
  `ContinuousLinearMap.norm_rpow_neg_half_one_sub_smul_adjoint_mul_self_sub_one_le`,
  `ContinuousLinearMap.norm_rpow_neg_half_one_sub_smul_mul_adjoint_self_sub_one_le`.
* `ContinuousLinearMap.exists_potapovMobius_contraction_witness_finTwo`,
  `ContinuousLinearMap.exists_not_potapovMobius_contraction_witness_finTwo`,
  `ContinuousLinearMap.exists_rpow_neg_half_taylor_witness_finTwo`.

## References

* Michael Hartz, John E. McCarthy, *From Clouâtre-Ostermann-Ransford to Okubo-Ando*,
  arXiv:2606.02922 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix NNReal Topology

namespace ContinuousLinearMap

/-! ### Section 1: Defect Strict Positivity and the Potapov--Möbius Transform -/

section DefectAndTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `‖A‖ < 1`, the right defect operator `1 - A.adjoint * A` is strictly positive. -/
theorem isStrictlyPositive_one_sub_adjoint_mul_self {A : H →L[ℂ] H} (hA : ‖A‖ < 1) :
    IsStrictlyPositive (1 - A.adjoint * A) := by
  have hnorm : ‖A.adjoint * A‖ < 1 := by
    rw [← star_eq_adjoint, CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg A]
  have hnonneg : 0 ≤ 1 - A.adjoint * A := by
    rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg (A.adjoint * A)
      (by rw [← star_eq_adjoint]; exact star_mul_self_nonneg A)]
    exact hnorm.le
  exact (IsUnit.one_sub_of_norm_lt_one hnorm).isStrictlyPositive hnonneg

/-- If `‖A‖ < 1`, the left defect operator `1 - A * A.adjoint` is strictly positive. -/
theorem isStrictlyPositive_one_sub_mul_adjoint_self {A : H →L[ℂ] H} (hA : ‖A‖ < 1) :
    IsStrictlyPositive (1 - A * A.adjoint) := by
  have hnorm : ‖A * A.adjoint‖ < 1 := by
    rw [← star_eq_adjoint, CStarRing.norm_self_mul_star]
    nlinarith [norm_nonneg A]
  have hnonneg : 0 ≤ 1 - A * A.adjoint := by
    rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg (A * A.adjoint)
      (by rw [← star_eq_adjoint]; exact mul_star_self_nonneg A)]
    exact hnorm.le
  exact (IsUnit.one_sub_of_norm_lt_one hnorm).isStrictlyPositive hnonneg

/-- If `‖A‖ * ‖X‖ < 1`, then `1 + A.adjoint * X` is invertible in `H →L[ℂ] H`. -/
theorem isUnit_one_add_adjoint_mul {A X : H →L[ℂ] H} (hAX : ‖A‖ * ‖X‖ < 1) :
    IsUnit (1 + A.adjoint * X) := by
  have hnorm : ‖-(A.adjoint * X)‖ < 1 := by
    rw [norm_neg]
    calc ‖A.adjoint * X‖ ≤ ‖A.adjoint‖ * ‖X‖ := norm_mul_le _ _
      _ = ‖A‖ * ‖X‖ := by rw [adjoint.norm_map]
      _ < 1 := hAX
  simpa [sub_neg_eq_add] using (Units.oneSub (-(A.adjoint * X)) hnorm).isUnit

/-- The Potapov--Möbius transform
`m_A(X) = (1 - A A^*)^{-1/2} (X + A) (1 + A^* X)^{-1} (1 - A^* A)^{1/2}`
on bounded operators `H →L[ℂ] H`. -/
@[expose] def potapovMobius (A X : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 - A * A.adjoint) ^ (-(1 / 2 : ℝ))) * (X + A) *
    Ring.inverse (1 + A.adjoint * X) * CFC.sqrt (1 - A.adjoint * A)

/-- Definitional unfolding of `ContinuousLinearMap.potapovMobius`. -/
theorem potapovMobius_def (A X : H →L[ℂ] H) :
    potapovMobius A X =
      ((1 - A * A.adjoint) ^ (-(1 / 2 : ℝ))) * (X + A) *
        Ring.inverse (1 + A.adjoint * X) * CFC.sqrt (1 - A.adjoint * A) := rfl

/-- At `A = 0`, the Potapov--Möbius transform reduces to the identity `potapovMobius 0 X = X`. -/
@[simp]
theorem potapovMobius_zero_left (X : H →L[ℂ] H) : potapovMobius 0 X = X := by
  simp [potapovMobius_def]

private lemma cfcSqrt_mul_rpow_neg_half {S : H →L[ℂ] H} (hS : IsStrictlyPositive S) :
    CFC.sqrt S * S ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [CFC.sqrt_eq_rpow, ← CFC.rpow_add hS.isUnit]
  norm_num
  exact CFC.rpow_zero S hS.nonneg

private lemma rpow_neg_half_mul_cfcSqrt {S : H →L[ℂ] H} (hS : IsStrictlyPositive S) :
    S ^ (-(1 / 2 : ℝ)) * CFC.sqrt S = 1 := by
  rw [CFC.sqrt_eq_rpow, ← CFC.rpow_add hS.isUnit]
  norm_num
  exact CFC.rpow_zero S hS.nonneg

private lemma rpow_neg_half_mul_self {S : H →L[ℂ] H} (hS : IsStrictlyPositive S) :
    S ^ (-(1 / 2 : ℝ)) * S ^ (-(1 / 2 : ℝ)) = Ring.inverse S := by
  rw [← CFC.rpow_add hS.isUnit, CFC.inverse_eq_rpow_neg_one hS]
  norm_num

private lemma adjoint_rpow (S : H →L[ℂ] H) (r : ℝ) : (S ^ r).adjoint = S ^ r := by
  rw [← star_eq_adjoint]
  exact (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg (a := S) (y := r))).star_eq

/-- Evaluation of `potapovMobius A X` on vectors of the form `(1 - A^* A)^{-1/2} (1 + A^* X) y`.
-/
theorem potapovMobius_apply_invDefect_one_add {A X : H →L[ℂ] H}
    (hA : ‖A‖ < 1) (hAX : ‖A‖ * ‖X‖ < 1) (y : H) :
    potapovMobius A X (((1 - A.adjoint * A) ^ (-(1 / 2 : ℝ))) ((1 + A.adjoint * X) y)) =
      ((1 - A * A.adjoint) ^ (-(1 / 2 : ℝ))) ((X + A) y) := by
  have hD : IsStrictlyPositive (1 - A.adjoint * A) :=
    isStrictlyPositive_one_sub_adjoint_mul_self hA
  have hU : IsUnit (1 + A.adjoint * X) := isUnit_one_add_adjoint_mul hAX
  rw [potapovMobius_def]
  change ((((1 - A * A.adjoint) ^ (-(1 / 2 : ℝ))) * (X + A) * Ring.inverse (1 + A.adjoint * X) *
    CFC.sqrt (1 - A.adjoint * A)) * ((1 - A.adjoint * A) ^ (-(1 / 2 : ℝ))) *
    (1 + A.adjoint * X)) y = _
  rw [mul_assoc _ (CFC.sqrt (1 - A.adjoint * A)) _,
    cfcSqrt_mul_rpow_neg_half hD, mul_one, mul_assoc _ (Ring.inverse (1 + A.adjoint * X)) _,
    Ring.inverse_mul_cancel _ hU, mul_one]
  rfl

end DefectAndTransform

/-! ### Section 2: Quadratic Energy Identity and Isidro--Stachó Unit-Ball Contractivity -/

section QuadraticIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Defect inverse intertwining: `(1 - A A^*)^{-1} A = A (1 - A^* A)^{-1}` for `‖A‖ < 1`. -/
theorem ringInverse_one_sub_mul_adjoint_self_mul {A : H →L[ℂ] H} (hA : ‖A‖ < 1) :
    Ring.inverse (1 - A * A.adjoint) * A = A * Ring.inverse (1 - A.adjoint * A) := by
  have hL : IsStrictlyPositive (1 - A * A.adjoint) :=
    isStrictlyPositive_one_sub_mul_adjoint_self hA
  have hR : IsStrictlyPositive (1 - A.adjoint * A) :=
    isStrictlyPositive_one_sub_adjoint_mul_self hA
  have hinter : (1 - A * A.adjoint) * A = A * (1 - A.adjoint * A) := by noncomm_ring
  calc Ring.inverse (1 - A * A.adjoint) * A
      = Ring.inverse (1 - A * A.adjoint) *
          (A * ((1 - A.adjoint * A) * Ring.inverse (1 - A.adjoint * A))) := by
          rw [Ring.mul_inverse_cancel _ hR.isUnit, mul_one]
    _ = (Ring.inverse (1 - A * A.adjoint) * (1 - A * A.adjoint)) *
          (A * Ring.inverse (1 - A.adjoint * A)) := by
          rw [← mul_assoc A, ← hinter, mul_assoc (1 - A * A.adjoint) A,
            ← mul_assoc (Ring.inverse (1 - A * A.adjoint))]
    _ = A * Ring.inverse (1 - A.adjoint * A) := by
          rw [Ring.inverse_mul_cancel _ hL.isUnit, one_mul]

/-- Adjoint defect inverse intertwining:
`A^* (1 - A A^*)^{-1} = (1 - A^* A)^{-1} A^*` for `‖A‖ < 1`. -/
theorem adjoint_mul_ringInverse_one_sub_mul_adjoint_self {A : H →L[ℂ] H} (hA : ‖A‖ < 1) :
    A.adjoint * Ring.inverse (1 - A * A.adjoint) =
      Ring.inverse (1 - A.adjoint * A) * A.adjoint := by
  have hL : IsStrictlyPositive (1 - A * A.adjoint) :=
    isStrictlyPositive_one_sub_mul_adjoint_self hA
  have hR : IsStrictlyPositive (1 - A.adjoint * A) :=
    isStrictlyPositive_one_sub_adjoint_mul_self hA
  have hinter : A.adjoint * (1 - A * A.adjoint) = (1 - A.adjoint * A) * A.adjoint := by
    noncomm_ring
  calc A.adjoint * Ring.inverse (1 - A * A.adjoint)
      = ((Ring.inverse (1 - A.adjoint * A) * (1 - A.adjoint * A)) * A.adjoint) *
          Ring.inverse (1 - A * A.adjoint) := by
          rw [Ring.inverse_mul_cancel _ hR.isUnit, one_mul]
    _ = (Ring.inverse (1 - A.adjoint * A) * A.adjoint) *
          ((1 - A * A.adjoint) * Ring.inverse (1 - A * A.adjoint)) := by
          rw [mul_assoc (Ring.inverse (1 - A.adjoint * A)), ← hinter,
            ← mul_assoc (Ring.inverse (1 - A.adjoint * A)), mul_assoc]
    _ = Ring.inverse (1 - A.adjoint * A) * A.adjoint := by
          rw [Ring.mul_inverse_cancel _ hL.isUnit, mul_one]

/-- Operator quadratic identity underlying the Isidro--Stachó ball invariance theorem:
`(1 + X^* A)(1 - A^* A)^{-1}(1 + A^* X) - (X^* + A^*)(1 - A A^*)^{-1}(X + A) = 1 - X^* X`. -/
theorem potapovMobius_quadratic_identity {A : H →L[ℂ] H} (hA : ‖A‖ < 1) (X : H →L[ℂ] H) :
    (1 + X.adjoint * A) * Ring.inverse (1 - A.adjoint * A) * (1 + A.adjoint * X) -
      (X.adjoint + A.adjoint) * Ring.inverse (1 - A * A.adjoint) * (X + A) =
      1 - X.adjoint * X := by
  set R₁ : H →L[ℂ] H := Ring.inverse (1 - A.adjoint * A)
  set R₂ : H →L[ℂ] H := Ring.inverse (1 - A * A.adjoint)
  have hR₁ : R₁ * (1 - A.adjoint * A) = 1 :=
    Ring.inverse_mul_cancel _ (isStrictlyPositive_one_sub_adjoint_mul_self hA).isUnit
  have hR₂ : R₂ * (1 - A * A.adjoint) = 1 :=
    Ring.inverse_mul_cancel _ (isStrictlyPositive_one_sub_mul_adjoint_self hA).isUnit
  have hR₁_mul : R₁ * A.adjoint * A = R₁ - 1 := by
    have hsub : R₁ - R₁ * A.adjoint * A = 1 := by
      simpa [mul_sub, mul_assoc] using hR₁
    exact eq_sub_of_add_eq (by rw [← hsub]; abel)
  have hR₂_mul : R₂ * A * A.adjoint = R₂ - 1 := by
    have hsub : R₂ - R₂ * A * A.adjoint = 1 := by
      simpa [mul_sub, mul_assoc] using hR₂
    exact eq_sub_of_add_eq (by rw [← hsub]; abel)
  have hRA : R₂ * A = A * R₁ := ringInverse_one_sub_mul_adjoint_self_mul hA
  have hAR : A.adjoint * R₂ = R₁ * A.adjoint :=
    adjoint_mul_ringInverse_one_sub_mul_adjoint_self hA
  calc (1 + X.adjoint * A) * R₁ * (1 + A.adjoint * X) -
        (X.adjoint + A.adjoint) * R₂ * (X + A)
      = (R₁ + R₁ * A.adjoint * X + X.adjoint * (A * R₁) +
          X.adjoint * (A * R₁) * A.adjoint * X) -
        (X.adjoint * R₂ * X + X.adjoint * (R₂ * A) + (A.adjoint * R₂) * X +
          (A.adjoint * R₂) * A) := by noncomm_ring
    _ = (R₁ + R₁ * A.adjoint * X + X.adjoint * (R₂ * A) +
          X.adjoint * (R₂ * A * A.adjoint) * X) -
        (X.adjoint * R₂ * X + X.adjoint * (R₂ * A) + R₁ * A.adjoint * X +
          (R₁ * A.adjoint * A)) := by
          rw [← hRA, hAR]
          noncomm_ring
    _ = (R₁ - R₁ * A.adjoint * A) - X.adjoint * (R₂ - R₂ * A * A.adjoint) * X := by
          noncomm_ring
    _ = 1 - X.adjoint * X := by
          rw [hR₁_mul, hR₂_mul]
          noncomm_ring

/-- Hilbert-space vector energy identity for `‖A‖ < 1`:
`‖(1 - A^* A)^{-1/2} (1 + A^* X) y‖^2 - ‖(1 - A A^*)^{-1/2} (X + A) y‖^2 = ‖y‖^2 - ‖X y‖^2`. -/
theorem norm_invDefect_one_add_sq_sub_norm_invDefect_add_sq {A : H →L[ℂ] H} (hA : ‖A‖ < 1)
    (X : H →L[ℂ] H) (y : H) :
    ‖((1 - A.adjoint * A) ^ (-(1 / 2 : ℝ))) ((1 + A.adjoint * X) y)‖ ^ 2 -
      ‖((1 - A * A.adjoint) ^ (-(1 / 2 : ℝ))) ((X + A) y)‖ ^ 2 =
      ‖y‖ ^ 2 - ‖X y‖ ^ 2 := by
  set D₁ : H →L[ℂ] H := (1 - A.adjoint * A) ^ (-(1 / 2 : ℝ))
  set D₂ : H →L[ℂ] H := (1 - A * A.adjoint) ^ (-(1 / 2 : ℝ))
  have hD₁_sq : D₁ * D₁ = Ring.inverse (1 - A.adjoint * A) :=
    rpow_neg_half_mul_self (isStrictlyPositive_one_sub_adjoint_mul_self hA)
  have hD₂_sq : D₂ * D₂ = Ring.inverse (1 - A * A.adjoint) :=
    rpow_neg_half_mul_self (isStrictlyPositive_one_sub_mul_adjoint_self hA)
  have hD₁_adj : D₁.adjoint = D₁ := adjoint_rpow _ _
  have hD₂_adj : D₂.adjoint = D₂ := adjoint_rpow _ _
  have norm_sq_clm : ∀ (B : H →L[ℂ] H),
      ((‖B y‖ ^ 2 : ℝ) : ℂ) = ⟪y, (B.adjoint * B) y⟫_ℂ := fun B ↦ by
    calc ((‖B y‖ ^ 2 : ℝ) : ℂ) = ⟪B y, B y⟫_ℂ :=
          (Complex.ofReal_pow ‖B y‖ 2).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (B y)).symm
      _ = ⟪y, B.adjoint (B y)⟫_ℂ := (adjoint_inner_right B y (B y)).symm
      _ = ⟪y, (B.adjoint * B) y⟫_ℂ := rfl
  have hB₁_adj : (D₁ * (1 + A.adjoint * X)).adjoint * (D₁ * (1 + A.adjoint * X)) =
      (1 + X.adjoint * A) * Ring.inverse (1 - A.adjoint * A) * (1 + A.adjoint * X) := by
    rw [← star_eq_adjoint, star_mul, star_add, star_one, star_mul, star_eq_adjoint,
      star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, hD₁_adj]
    calc (1 + X.adjoint * A) * D₁ * (D₁ * (1 + A.adjoint * X))
        = (1 + X.adjoint * A) * (D₁ * D₁) * (1 + A.adjoint * X) := by noncomm_ring
      _ = (1 + X.adjoint * A) * Ring.inverse (1 - A.adjoint * A) * (1 + A.adjoint * X) := by
          rw [hD₁_sq]
  have hB₂_adj : (D₂ * (X + A)).adjoint * (D₂ * (X + A)) =
      (X.adjoint + A.adjoint) * Ring.inverse (1 - A * A.adjoint) * (X + A) := by
    rw [← star_eq_adjoint, star_mul, star_add, star_eq_adjoint, star_eq_adjoint,
      star_eq_adjoint, hD₂_adj]
    calc (X.adjoint + A.adjoint) * D₂ * (D₂ * (X + A))
        = (X.adjoint + A.adjoint) * (D₂ * D₂) * (X + A) := by noncomm_ring
      _ = (X.adjoint + A.adjoint) * Ring.inverse (1 - A * A.adjoint) * (X + A) := by
          rw [hD₂_sq]
  have hC : (((‖D₁ ((1 + A.adjoint * X) y)‖ ^ 2 - ‖D₂ ((X + A) y)‖ ^ 2 : ℝ)) : ℂ) =
      (((‖y‖ ^ 2 - ‖X y‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    change (((‖(D₁ * (1 + A.adjoint * X)) y‖ ^ 2 : ℝ) : ℂ) -
      ((‖(D₂ * (X + A)) y‖ ^ 2 : ℝ) : ℂ)) =
      ((‖(1 : H →L[ℂ] H) y‖ ^ 2 : ℝ) : ℂ) - ((‖X y‖ ^ 2 : ℝ) : ℂ)
    rw [norm_sq_clm (D₁ * (1 + A.adjoint * X)), norm_sq_clm (D₂ * (X + A)),
      norm_sq_clm 1, norm_sq_clm X, ← inner_sub_right, ← inner_sub_right, ← sub_apply,
      ← sub_apply, hB₁_adj, hB₂_adj, adjoint_one, one_mul,
      potapovMobius_quadratic_identity hA X]
  exact Complex.ofReal_inj.mp hC

/-- **Isidro--Stachó unit-ball invariance**: if `‖A‖ < 1` and `‖X‖ ≤ 1`, then
`‖potapovMobius A X‖ ≤ 1`. -/
theorem norm_potapovMobius_le_one {A X : H →L[ℂ] H} (hA : ‖A‖ < 1) (hX : ‖X‖ ≤ 1) :
    ‖potapovMobius A X‖ ≤ 1 := by
  have hAX : ‖A‖ * ‖X‖ < 1 := by nlinarith [norm_nonneg A, norm_nonneg X]
  have hD : IsStrictlyPositive (1 - A.adjoint * A) :=
    isStrictlyPositive_one_sub_adjoint_mul_self hA
  have hU : IsUnit (1 + A.adjoint * X) := isUnit_one_add_adjoint_mul hAX
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul]
  let y : H := Ring.inverse (1 + A.adjoint * X) (CFC.sqrt (1 - A.adjoint * A) z)
  have hz : ((1 - A.adjoint * A) ^ (-(1 / 2 : ℝ))) ((1 + A.adjoint * X) y) = z := by
    change (((1 - A.adjoint * A) ^ (-(1 / 2 : ℝ))) *
      ((1 + A.adjoint * X) * Ring.inverse (1 + A.adjoint * X)) *
      CFC.sqrt (1 - A.adjoint * A)) z = z
    rw [Ring.mul_inverse_cancel _ hU, mul_one, rpow_neg_half_mul_cfcSqrt hD]
    rfl
  have hmob : potapovMobius A X z = ((1 - A * A.adjoint) ^ (-(1 / 2 : ℝ))) ((X + A) y) := by
    conv_lhs => rw [← hz]
    exact potapovMobius_apply_invDefect_one_add hA hAX y
  have hquad := norm_invDefect_one_add_sq_sub_norm_invDefect_add_sq hA X y
  rw [hz, ← hmob] at hquad
  have hXy : ‖X y‖ ≤ ‖y‖ :=
    (X.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hX)
  have hXy_sq : ‖X y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hXy
  have hsq : ‖potapovMobius A X z‖ ^ 2 ≤ ‖z‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end QuadraticIdentity

/-! ### Section 3: Matrix-Amplified Scalar Shifts, Subalgebra Invariance, and Equivariance -/

section ScalarAmplify

/-- Block operator `blockCLM 1` on `PiLp 2 (fun _ : n ↦ H)` equals the identity operator. -/
theorem blockCLM_one (H : Type*) {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] :
    blockCLM (1 : Matrix n n (H →L[𝕜] H)) = 1 := by
  ext ξ i
  rw [blockCLM_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- Composition of conformable block operators multiplies their underlying operator matrices. -/
theorem blockCLM_mul {𝕜 l m n H : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (T : Matrix l m (H →L[𝕜] H)) (S : Matrix m n (H →L[𝕜] H)) :
    (blockCLM T).comp (blockCLM S) = blockCLM (T * S) := by
  ext ξ i
  simp only [comp_apply, blockCLM_apply, Matrix.mul_apply, map_sum, sum_apply,
    ContinuousLinearMap.mul_def]
  exact Finset.sum_comm

/-- The Hilbert-space adjoint of `blockCLM T` is the block operator of the conjugate-transpose
matrix `Tᴴ` (in `H →L[𝕜] H`, where `star = adjoint`). -/
theorem adjoint_blockCLM {𝕜 m n H : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (T : Matrix m n (H →L[𝕜] H)) :
    (blockCLM T).adjoint = blockCLM Tᴴ := by
  symm
  rw [eq_adjoint_iff]
  intro η ξ
  simp only [PiLp.inner_apply, blockCLM_apply, Matrix.conjTranspose_apply, inner_sum, sum_inner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    adjoint_inner_left (T i j) (ξ.ofLp j) (η.ofLp i)

/-- Scalar amplification of the identity matrix equals `1`. -/
theorem scalarAmplifyCLM_one (H : Type*) {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] :
    scalarAmplifyCLM H (1 : Matrix n n 𝕜) = 1 := by
  ext ξ i
  simp [scalarAmplifyCLM_apply, Matrix.one_apply]

/-- Composition of conformable scalar matrix amplifications multiplies the scalar matrices. -/
theorem scalarAmplifyCLM_mul (H : Type*) {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (α : Matrix l m 𝕜) (β : Matrix m n 𝕜) :
    (scalarAmplifyCLM H α).comp (scalarAmplifyCLM H β) = scalarAmplifyCLM H (α * β) := by
  ext ξ i
  simp only [comp_apply, scalarAmplifyCLM_apply, Matrix.mul_apply,
    Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

/-- The Hilbert-space adjoint of `scalarAmplifyCLM H α` is `scalarAmplifyCLM H αᴴ`. -/
theorem adjoint_scalarAmplifyCLM (H : Type*) {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (α : Matrix m n 𝕜) :
    (scalarAmplifyCLM H α).adjoint = scalarAmplifyCLM H αᴴ := by
  rw [scalarAmplifyCLM_def, adjoint_blockCLM]
  congr 1
  ext i j
  simp [star_eq_adjoint, star_smul, adjoint_id]

/-- Matrix amplification `M ↦ M ⊗ I_K` bundled as a unital `⋆`-algebra homomorphism from
`CStarMatrix (Fin n) (Fin n) ℂ` to `PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K)`.
-/
@[expose] def scalarAmplifyStarAlgHom (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ]
      (PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K)) where
  toFun M := scalarAmplifyCLM K (CStarMatrix.ofMatrix.symm M)
  map_one' := by
    have h1 : (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin n) (Fin n) ℂ)) = 1 := by
      ext i j; simp [Matrix.one_apply, CStarMatrix.one_apply]
    rw [h1, scalarAmplifyCLM_one]
  map_mul' M₁ M₂ := by
    have hm : CStarMatrix.ofMatrix.symm (M₁ * M₂) =
        CStarMatrix.ofMatrix.symm M₁ * CStarMatrix.ofMatrix.symm M₂ := by
      ext i j; simp [CStarMatrix.mul_apply, Matrix.mul_apply]
    rw [hm, ← scalarAmplifyCLM_mul]
    rfl
  map_zero' := by ext ξ i; simp
  map_add' M₁ M₂ := by ext ξ i; simp [add_smul, Finset.sum_add_distrib]
  commutes' c := by
    ext ξ i
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  map_star' M := by
    have hs : CStarMatrix.ofMatrix.symm (star M) = (CStarMatrix.ofMatrix.symm M)ᴴ := by
      ext i j; simp [CStarMatrix.star_apply]
    rw [star_eq_adjoint, adjoint_scalarAmplifyCLM, hs]

/-- Definitional unfolding of `ContinuousLinearMap.scalarAmplifyStarAlgHom`. -/
theorem scalarAmplifyStarAlgHom_def (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (n : ℕ) :
    ⇑(scalarAmplifyStarAlgHom K n) =
      fun M ↦ scalarAmplifyCLM K (CStarMatrix.ofMatrix.symm M) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.scalarAmplifyStarAlgHom`. -/
@[simp, grind =]
theorem scalarAmplifyStarAlgHom_apply (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) ℂ) :
    scalarAmplifyStarAlgHom K n M = scalarAmplifyCLM K (CStarMatrix.ofMatrix.symm M) := rfl

/-- Contractive norm bound `‖scalarAmplifyStarAlgHom K n M‖ ≤ ‖M‖`. -/
theorem norm_scalarAmplifyStarAlgHom_le (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) ℂ) :
    ‖scalarAmplifyStarAlgHom K n M‖ ≤ ‖M‖ :=
  NonUnitalStarAlgHom.norm_apply_le (scalarAmplifyStarAlgHom K n).toNonUnitalStarAlgHom M

private lemma norm_cstarMatrix_eq_l2OpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖(CStarMatrix.ofMatrix M : CStarMatrix (Fin n) (Fin n) ℂ)‖ = Matrix.l2OpNorm M := by
  have h1 := CStarAlgebra.matrixNorm_apply (A := ℂ) n n M
  rw [CStarAlgebra.instOperatorSpace_eq_self, OperatorSpace.matrixNorm_self] at h1
  exact h1.symm

private lemma norm_cstarMatrix_star {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖star (CStarMatrix.ofMatrix M : CStarMatrix (Fin n) (Fin n) ℂ)‖ =
      ‖(CStarMatrix.ofMatrix M : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
  have hs : star (CStarMatrix.ofMatrix M : CStarMatrix (Fin n) (Fin n) ℂ) =
      CStarMatrix.ofMatrix Mᴴ := by
    ext i j; simp [CStarMatrix.star_apply]
  rw [hs, norm_cstarMatrix_eq_l2OpNorm, Matrix.l2OpNorm_conjTranspose,
    norm_cstarMatrix_eq_l2OpNorm]

private lemma isStrictlyPositive_cstarMatrix_one_sub_mul_star {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : Matrix.l2OpNorm M < 1) :
    IsStrictlyPositive (1 - (CStarMatrix.ofMatrix M : CStarMatrix (Fin n) (Fin n) ℂ) *
      star (CStarMatrix.ofMatrix M)) := by
  let C : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix M
  have hC : ‖C‖ < 1 := by simpa [C, norm_cstarMatrix_eq_l2OpNorm] using hM
  have hnorm : ‖C * star C‖ < 1 := by
    calc ‖C * star C‖ ≤ ‖C‖ * ‖star C‖ := norm_mul_le _ _
      _ = ‖C‖ * ‖C‖ := by rw [norm_cstarMatrix_star M]
      _ < 1 := by nlinarith [norm_nonneg C]
  have hnonneg : 0 ≤ 1 - C * star C := by
    rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg (C * star C) (mul_star_self_nonneg C)]
    exact hnorm.le
  exact (IsUnit.one_sub_of_norm_lt_one hnorm).isStrictlyPositive hnonneg

private lemma isStrictlyPositive_cstarMatrix_one_sub_star_mul {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : Matrix.l2OpNorm M < 1) :
    IsStrictlyPositive (1 - star (CStarMatrix.ofMatrix M : CStarMatrix (Fin n) (Fin n) ℂ) *
      CStarMatrix.ofMatrix M) := by
  let C : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix M
  have hC : ‖C‖ < 1 := by simpa [C, norm_cstarMatrix_eq_l2OpNorm] using hM
  have hnorm : ‖star C * C‖ < 1 := by
    calc ‖star C * C‖ ≤ ‖star C‖ * ‖C‖ := norm_mul_le _ _
      _ = ‖C‖ * ‖C‖ := by rw [norm_cstarMatrix_star M]
      _ < 1 := by nlinarith [norm_nonneg C]
  have hnonneg : 0 ≤ 1 - star C * C := by
    rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg (star C * C) (star_mul_self_nonneg C)]
    exact hnorm.le
  exact (IsUnit.one_sub_of_norm_lt_one hnorm).isStrictlyPositive hnonneg

private def scalarDefectInvSqrt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let _ : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin n) (Fin n) ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let C : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix M
  CStarMatrix.ofMatrix.symm ((1 - C * star C) ^ (-(1 / 2 : ℝ)))

private def scalarDefectSqrt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let _ : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin n) (Fin n) ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let C : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix M
  CStarMatrix.ofMatrix.symm (CFC.sqrt (1 - star C * C))

private lemma rpow_neg_half_scalarAmplify (L : Type*) [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : Matrix.l2OpNorm M < 1) :
    (1 - (scalarAmplifyCLM L M) * (scalarAmplifyCLM L M).adjoint) ^ (-(1 / 2 : ℝ)) =
      scalarAmplifyCLM L (scalarDefectInvSqrt M) := by
  let _ : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin n) (Fin n) ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let _ : PartialOrder (CStarMatrix (Fin n) (Fin n) ℂ) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (CStarMatrix (Fin n) (Fin n) ℂ) := CStarAlgebra.spectralOrderedRing _
  let C : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix M
  let P : CStarMatrix (Fin n) (Fin n) ℂ := 1 - C * star C
  have hP : IsStrictlyPositive P := isStrictlyPositive_cstarMatrix_one_sub_mul_star hM
  let R : CStarMatrix (Fin n) (Fin n) ℂ := P ^ (-(1 / 2 : ℝ))
  have hR_nonneg : 0 ≤ R := CFC.rpow_nonneg
  have hRRP : R * R * P = 1 := by
    have hRR : R * R = P ^ (-(1 : ℝ)) := by
      rw [← CFC.rpow_add hP.isUnit]; norm_num
    calc R * R * P = P ^ (-(1 : ℝ)) * P ^ (1 : ℝ) := by
          rw [hRR, CFC.rpow_one P hP.nonneg]
      _ = P ^ (-(1 : ℝ) + 1) := (CFC.rpow_add hP.isUnit).symm
      _ = 1 := by norm_num; exact CFC.rpow_zero P hP.nonneg
  let φ := scalarAmplifyStarAlgHom L n
  have hφP : φ P = 1 - (scalarAmplifyCLM L M) * (scalarAmplifyCLM L M).adjoint := by
    simp only [φ, P, map_sub, map_one, map_mul, map_star, scalarAmplifyStarAlgHom_apply,
      C, Equiv.symm_apply_apply, star_eq_adjoint]
  have hφP_sp : IsStrictlyPositive (φ P) := by
    rw [hφP]
    exact isStrictlyPositive_one_sub_mul_adjoint_self
      ((norm_scalarAmplifyCLM_le M).trans_lt hM)
  have hφR_nonneg : 0 ≤ φ R := map_nonneg φ hR_nonneg
  have hφR_sq : φ R * φ R = Ring.inverse (φ P) := by
    calc φ R * φ R = φ R * φ R * (φ P * Ring.inverse (φ P)) := by
          rw [Ring.mul_inverse_cancel _ hφP_sp.isUnit, mul_one]
      _ = (φ (R * R * P)) * Ring.inverse (φ P) := by
          simp only [map_mul, mul_assoc]
      _ = Ring.inverse (φ P) := by rw [hRRP, map_one, one_mul]
  have hrpow_sq : (φ P) ^ (-(1 / 2 : ℝ)) * (φ P) ^ (-(1 / 2 : ℝ)) = Ring.inverse (φ P) :=
    rpow_neg_half_mul_self hφP_sp
  rw [← hφP]
  calc (φ P) ^ (-(1 / 2 : ℝ))
      = φ R := (CFC.mul_self_eq_mul_self_iff ((φ P) ^ (-(1 / 2 : ℝ))) (φ R)
          CFC.rpow_nonneg hφR_nonneg).mp (hrpow_sq.trans hφR_sq.symm)
    _ = scalarAmplifyCLM L (scalarDefectInvSqrt M) := rfl

private lemma cfcSqrt_scalarAmplify (L : Type*) [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : Matrix.l2OpNorm M < 1) :
    CFC.sqrt (1 - (scalarAmplifyCLM L M).adjoint * (scalarAmplifyCLM L M)) =
      scalarAmplifyCLM L (scalarDefectSqrt M) := by
  let _ : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin n) (Fin n) ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let _ : PartialOrder (CStarMatrix (Fin n) (Fin n) ℂ) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (CStarMatrix (Fin n) (Fin n) ℂ) := CStarAlgebra.spectralOrderedRing _
  let C : CStarMatrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix M
  let P : CStarMatrix (Fin n) (Fin n) ℂ := 1 - star C * C
  have hP : IsStrictlyPositive P := isStrictlyPositive_cstarMatrix_one_sub_star_mul hM
  let R : CStarMatrix (Fin n) (Fin n) ℂ := CFC.sqrt P
  have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg P
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  let φ := scalarAmplifyStarAlgHom L n
  have hφP : φ P = 1 - (scalarAmplifyCLM L M).adjoint * (scalarAmplifyCLM L M) := by
    simp only [φ, P, map_sub, map_one, map_mul, map_star, scalarAmplifyStarAlgHom_apply,
      C, Equiv.symm_apply_apply, star_eq_adjoint]
  rw [← hφP]
  have hφRR : φ R * φ R = φ P := by rw [← map_mul, hRR]
  exact CFC.sqrt_unique hφRR (map_nonneg φ hR_nonneg)

private def blockEntryCLM (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (n : ℕ) (i j : Fin n) :
    (PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K)) →L[ℂ] (K →L[ℂ] K) :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ K)
  let proj : PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] K :=
    (ContinuousLinearMap.proj (R := ℂ) i).comp e.toContinuousLinearMap
  let inj : K →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K) :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ (fun _ : Fin n ↦ K) j)
  ContinuousLinearMap.compL ℂ K (PiLp 2 (fun _ : Fin n ↦ K)) K proj |>.comp
    ((ContinuousLinearMap.compL ℂ K (PiLp 2 (fun _ : Fin n ↦ K))
      (PiLp 2 (fun _ : Fin n ↦ K))).flip inj)

private lemma blockEntryCLM_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {n : ℕ} (i j : Fin n)
    (B : PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K)) (v : K) :
    blockEntryCLM K n i j B v = B (WithLp.toLp 2 (Pi.single j v)) i := rfl

private lemma norm_blockEntryCLM_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {n : ℕ} (i j : Fin n) (B : PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K)) :
    ‖blockEntryCLM K n i j B‖ ≤ ‖B‖ := by
  refine opNorm_le_bound _ (norm_nonneg B) fun v ↦ ?_
  rw [blockEntryCLM_apply]
  let w : PiLp 2 (fun _ : Fin n ↦ K) := WithLp.toLp 2 (Pi.single j v)
  have h1 : ‖B w i‖ ≤ ‖B w‖ := PiLp.norm_apply_le _ i
  have h2 : ‖B w‖ ≤ ‖B‖ * ‖w‖ := B.le_opNorm w
  have h3 : ‖w‖ = ‖v‖ := by simp [w, PiLp.norm_single]
  exact h1.trans (h2.trans_eq (by rw [h3]))

private lemma blockEntryCLM_blockCLM {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {n : ℕ} (T : Matrix (Fin n) (Fin n) (K →L[ℂ] K)) (i j : Fin n) :
    blockEntryCLM K n i j (blockCLM T) = T i j := by
  ext v
  rw [blockEntryCLM_apply, blockCLM_apply]
  rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [hr])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

private lemma blockCLM_blockEntryCLM {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {n : ℕ} (B : PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K)) :
    blockCLM (Matrix.of fun i j ↦ blockEntryCLM K n i j B) = B := by
  ext ξ i
  rw [blockCLM_apply]
  have hξ : ξ = ∑ j : Fin n, WithLp.toLp 2 (Pi.single j (ξ j)) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hξ, map_sum]
  change ∑ j : Fin n, blockEntryCLM K n i j B (ξ j) =
    (∑ j : Fin n, B (WithLp.toLp 2 (Pi.single j (ξ j)))).ofLp i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  rfl

private def blockSubalgebra (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (n : ℕ) (A : Subalgebra ℂ (K →L[ℂ] K)) :
    Subalgebra ℂ (PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K)) where
  carrier := {B | ∀ i j : Fin n, blockEntryCLM K n i j B ∈ A}
  one_mem' i j := by
    rw [← blockCLM_one K (𝕜 := ℂ) (n := Fin n), blockEntryCLM_blockCLM]
    by_cases hij : i = j
    · subst hij; simp [A.one_mem]
    · simp [hij, A.zero_mem]
  mul_mem' {B₁ B₂} h₁ h₂ i j := by
    rw [← blockCLM_blockEntryCLM B₁, ← blockCLM_blockEntryCLM B₂, mul_def, blockCLM_mul,
      blockEntryCLM_blockCLM, Matrix.mul_apply]
    exact A.sum_mem fun k _ ↦ A.mul_mem (h₁ i k) (h₂ k j)
  zero_mem' i j := by
    have hz : blockEntryCLM K n i j 0 = 0 := map_zero _
    rw [hz]
    exact A.zero_mem
  add_mem' {B₁ B₂} h₁ h₂ i j := by
    rw [map_add]
    exact A.add_mem (h₁ i j) (h₂ i j)
  algebraMap_mem' c i j := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ← blockCLM_one K (𝕜 := ℂ) (n := Fin n),
      blockEntryCLM_blockCLM]
    by_cases hij : i = j
    · subst hij
      simpa [Algebra.algebraMap_eq_smul_one] using A.algebraMap_mem c
    · simp [hij, A.zero_mem]

private lemma mem_blockSubalgebra {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {n : ℕ} {A : Subalgebra ℂ (K →L[ℂ] K)} (B : blockSubalgebra K n A) (i j : Fin n) :
    blockEntryCLM K n i j B.val ∈ A :=
  B.property i j

private lemma isClosed_blockSubalgebra {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {n : ℕ} {A : Subalgebra ℂ (K →L[ℂ] K)} (hA : IsClosed (A : Set (K →L[ℂ] K))) :
    IsClosed (blockSubalgebra K n A :
      Set (PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K))) := by
  have heq : (blockSubalgebra K n A :
      Set (PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K))) =
      ⋂ p : Fin n × Fin n, blockEntryCLM K n p.1 p.2 ⁻¹' (A : Set (K →L[ℂ] K)) := by
    ext B
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun h p ↦ h p.1 p.2, fun h i j ↦ h (i, j)⟩
  rw [heq]
  exact isClosed_iInter fun p ↦ hA.preimage (blockEntryCLM K n p.1 p.2).continuous

private lemma blockCLM_mem_blockSubalgebra {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {n : ℕ} {A : Subalgebra ℂ (K →L[ℂ] K)}
    {X : Matrix (Fin n) (Fin n) (K →L[ℂ] K)} (hX : ∀ i j, X i j ∈ A) :
    blockCLM X ∈ blockSubalgebra K n A := fun i j ↦ by
  rw [blockEntryCLM_blockCLM]
  exact hX i j

private lemma scalarAmplifyCLM_mem_blockSubalgebra {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {n : ℕ} (A : Subalgebra ℂ (K →L[ℂ] K))
    (γ : Matrix (Fin n) (Fin n) ℂ) :
    scalarAmplifyCLM K γ ∈ blockSubalgebra K n A := by
  rw [scalarAmplifyCLM_def]
  refine blockCLM_mem_blockSubalgebra fun i j ↦ ?_
  simp [Matrix.map_apply, ← ContinuousLinearMap.one_def, ← Algebra.algebraMap_eq_smul_one]

/-- **Closed-subalgebra invariance** of the matrix-amplified Potapov--Möbius transform:
if `A ≤ (K →L[ℂ] K)` is norm-closed, `Matrix.l2OpNorm M < 1`, `X` has entries in `A`, and
`Matrix.l2OpNorm M * ‖blockCLM X‖ < 1`, then `potapovMobius (scalarAmplifyCLM K M) (blockCLM X)`
equals `blockCLM (Y.map A.val)` for some `Y : Matrix (Fin n) (Fin n) A`. -/
theorem potapovMobius_scalarAmplify_mem {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (A : Subalgebra ℂ (K →L[ℂ] K))
    (hA : IsClosed (A : Set (K →L[ℂ] K))) {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : Matrix.l2OpNorm M < 1) {X : Matrix (Fin n) (Fin n) (K →L[ℂ] K)}
    (hXA : ∀ i j, X i j ∈ A) (hMX : Matrix.l2OpNorm M * ‖blockCLM X‖ < 1) :
    ∃ Y : Matrix (Fin n) (Fin n) A,
      blockCLM (Y.map A.val) = potapovMobius (scalarAmplifyCLM K M) (blockCLM X) := by
  let S := scalarAmplifyCLM K M
  let B := blockCLM X
  let SA := blockSubalgebra K n A
  have hS_mem : S ∈ SA := scalarAmplifyCLM_mem_blockSubalgebra A M
  have hSadj_mem : S.adjoint ∈ SA := by
    rw [adjoint_scalarAmplifyCLM]
    exact scalarAmplifyCLM_mem_blockSubalgebra A Mᴴ
  have hB_mem : B ∈ SA := blockCLM_mem_blockSubalgebra hXA
  have hf1_mem : (1 - S * S.adjoint) ^ (-(1 / 2 : ℝ)) ∈ SA := by
    rw [rpow_neg_half_scalarAmplify K hM]
    exact scalarAmplifyCLM_mem_blockSubalgebra A (scalarDefectInvSqrt M)
  have hf2_mem : B + S ∈ SA := SA.add_mem hB_mem hS_mem
  have hf4_mem : CFC.sqrt (1 - S.adjoint * S) ∈ SA := by
    rw [cfcSqrt_scalarAmplify K hM]
    exact scalarAmplifyCLM_mem_blockSubalgebra A (scalarDefectSqrt M)
  let Z := -(S.adjoint * B)
  have hZ_mem : Z ∈ SA := SA.neg_mem (SA.mul_mem hSadj_mem hB_mem)
  have hZ_norm : ‖Z‖ < 1 := by
    rw [norm_neg]
    calc ‖S.adjoint * B‖ ≤ ‖S.adjoint‖ * ‖B‖ := norm_mul_le _ _
      _ = ‖S‖ * ‖B‖ := by rw [adjoint.norm_map]
      _ ≤ Matrix.l2OpNorm M * ‖B‖ :=
          mul_le_mul_of_nonneg_right (norm_scalarAmplifyCLM_le M) (norm_nonneg B)
      _ < 1 := hMX
  have hsum : HasSum (fun k : ℕ ↦ Z ^ k) (Ring.inverse (1 + S.adjoint * B)) := by
    simpa [Z, sub_neg_eq_add] using hasSum_geom_series_inverse Z hZ_norm
  have hinv_mem : Ring.inverse (1 + S.adjoint * B) ∈ SA := by
    refine (isClosed_blockSubalgebra hA).mem_of_tendsto hsum.tendsto_sum_nat ?_
    exact Filter.Eventually.of_forall fun N ↦ SA.sum_mem fun k _ ↦ SA.pow_mem hZ_mem k
  have hmob_mem : potapovMobius S B ∈ SA := by
    rw [potapovMobius_def]
    exact SA.mul_mem (SA.mul_mem (SA.mul_mem hf1_mem hf2_mem) hinv_mem) hf4_mem
  refine ⟨Matrix.of fun i j ↦ ⟨blockEntryCLM K n i j (potapovMobius S B), hmob_mem i j⟩, ?_⟩
  exact blockCLM_blockEntryCLM (potapovMobius S B)

private noncomputable def liftBlockAlgHom {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : Subalgebra ℂ (K →L[ℂ] K)} {n : ℕ} (θ : A →ₐ[ℂ] (H →L[ℂ] H)) :
    blockSubalgebra K n A →ₐ[ℂ]
      (PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H)) where
  toFun B := blockCLM (Matrix.of fun i j ↦ θ ⟨blockEntryCLM K n i j B.val, mem_blockSubalgebra B i
      j⟩)
  map_one' := by
    have hmat : (Matrix.of fun i j ↦ θ ⟨blockEntryCLM K n i j (1 : blockSubalgebra K n A).val,
        mem_blockSubalgebra (1 : blockSubalgebra K n A) i j⟩) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      have he : blockEntryCLM K n i j (1 : blockSubalgebra K n A).val =
          if i = j then (1 : K →L[ℂ] K) else 0 := by
        change blockEntryCLM K n i j (1 : PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] _) = _
        rw [← blockCLM_one K (𝕜 := ℂ) (n := Fin n), blockEntryCLM_blockCLM]
        simp [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have h1 : (⟨blockEntryCLM K n i i (1 : blockSubalgebra K n A).val,
            mem_blockSubalgebra (1 : blockSubalgebra K n A) i i⟩ : A) = 1 :=
          Subtype.ext (he.trans (by simp))
        change θ ⟨blockEntryCLM K n i i _, _⟩ = (1 : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) i i
        rw [h1, map_one]; simp
      · have h0 : (⟨blockEntryCLM K n i j (1 : blockSubalgebra K n A).val,
            mem_blockSubalgebra (1 : blockSubalgebra K n A) i j⟩ : A) = 0 :=
          Subtype.ext (he.trans (by simp [hij]))
        change θ ⟨blockEntryCLM K n i j _, _⟩ = (1 : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) i j
        rw [h0, map_zero]; simp [hij]
    rw [hmat, blockCLM_one]
  map_mul' B₁ B₂ := by
    rw [ContinuousLinearMap.mul_def, blockCLM_mul]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    have hm : blockEntryCLM K n i j (B₁.val * B₂.val) =
        ∑ k : Fin n, blockEntryCLM K n i k B₁.val * blockEntryCLM K n k j B₂.val := by
      conv_lhs => rw [← blockCLM_blockEntryCLM B₁.val, ← blockCLM_blockEntryCLM B₂.val, mul_def,
        blockCLM_mul, blockEntryCLM_blockCLM]
      simp [Matrix.mul_apply]
    have hmA : (⟨blockEntryCLM K n i j (B₁ * B₂).val, mem_blockSubalgebra (B₁ * B₂) i j⟩ : A) =
        ∑ k : Fin n, ⟨blockEntryCLM K n i k B₁.val, mem_blockSubalgebra B₁ i k⟩ *
          ⟨blockEntryCLM K n k j B₂.val, mem_blockSubalgebra B₂ k j⟩ := Subtype.ext <| by
      change blockEntryCLM K n i j (B₁.val * B₂.val) = _
      rw [hm]; simp
    change θ ⟨blockEntryCLM K n i j (B₁ * B₂).val, _⟩ =
      ((Matrix.of fun r s ↦ θ ⟨blockEntryCLM K n r s B₁.val, _⟩) *
        (Matrix.of fun r s ↦ θ ⟨blockEntryCLM K n r s B₂.val, _⟩)) i j
    rw [hmA, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ map_mul θ _ _
  map_zero' := by
    have hmat : (Matrix.of fun i j ↦ θ ⟨blockEntryCLM K n i j (0 : blockSubalgebra K n A).val,
        mem_blockSubalgebra (0 : blockSubalgebra K n A) i j⟩) = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      have h0 : (⟨blockEntryCLM K n i j (0 : blockSubalgebra K n A).val,
          mem_blockSubalgebra (0 : blockSubalgebra K n A) i j⟩ : A) = 0 :=
        Subtype.ext (map_zero (blockEntryCLM K n i j))
      change θ ⟨blockEntryCLM K n i j (0 : blockSubalgebra K n A).val, _⟩ = 0
      rw [h0, map_zero]
    rw [hmat]; ext ξ i; simp [blockCLM_apply]
  map_add' B₁ B₂ := by
    rw [← blockCLM_add]
    congr 1; refine Matrix.ext fun i j ↦ ?_
    have ha : (⟨blockEntryCLM K n i j (B₁ + B₂).val, mem_blockSubalgebra (B₁ + B₂) i j⟩ : A) =
        ⟨blockEntryCLM K n i j B₁.val, mem_blockSubalgebra B₁ i j⟩ +
          ⟨blockEntryCLM K n i j B₂.val, mem_blockSubalgebra B₂ i j⟩ :=
      Subtype.ext (map_add (blockEntryCLM K n i j) B₁.val B₂.val)
    change θ ⟨blockEntryCLM K n i j (B₁ + B₂).val, _⟩ =
      θ ⟨blockEntryCLM K n i j B₁.val, _⟩ + θ ⟨blockEntryCLM K n i j B₂.val, _⟩
    rw [ha, map_add]
  commutes' c := by
    have hmat : (Matrix.of fun i j ↦ θ ⟨blockEntryCLM K n i j
        (algebraMap ℂ (blockSubalgebra K n A) c).val,
        mem_blockSubalgebra (algebraMap ℂ (blockSubalgebra K n A) c) i j⟩) =
        c • (1 : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) := by
      refine Matrix.ext fun i j ↦ ?_
      have he : blockEntryCLM K n i j (algebraMap ℂ (blockSubalgebra K n A) c).val =
          if i = j then (algebraMap ℂ A c : K →L[ℂ] K) else 0 := by
        change blockEntryCLM K n i j (algebraMap ℂ _ c) = _
        rw [Algebra.algebraMap_eq_smul_one, map_smul, ← blockCLM_one K (𝕜 := ℂ) (n := Fin n),
          blockEntryCLM_blockCLM]
        by_cases hij : i = j
        · subst hij; simp [Algebra.algebraMap_eq_smul_one]
        · simp [hij]
      by_cases hij : i = j
      · subst hij
        have hc : (⟨blockEntryCLM K n i i (algebraMap ℂ (blockSubalgebra K n A) c).val,
            mem_blockSubalgebra (algebraMap ℂ (blockSubalgebra K n A) c) i i⟩ : A) =
            algebraMap ℂ A c := Subtype.ext (he.trans (by simp))
        change θ ⟨blockEntryCLM K n i i _, _⟩ =
          (c • (1 : Matrix (Fin n) (Fin n) (H →L[ℂ] H))) i i
        rw [hc, θ.commutes, Algebra.algebraMap_eq_smul_one]; simp
      · have h0 : (⟨blockEntryCLM K n i j (algebraMap ℂ (blockSubalgebra K n A) c).val,
            mem_blockSubalgebra (algebraMap ℂ (blockSubalgebra K n A) c) i j⟩ : A) = 0 :=
          Subtype.ext (he.trans (by simp [hij]))
        change θ ⟨blockEntryCLM K n i j _, _⟩ =
          (c • (1 : Matrix (Fin n) (Fin n) (H →L[ℂ] H))) i j
        rw [h0, map_zero]; simp [hij]
    rw [hmat, blockCLM_smul, blockCLM_one, Algebra.algebraMap_eq_smul_one]

private lemma norm_blockCLM_le_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    ‖blockCLM X‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ := by
  refine opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _) fun ξ ↦ ?_
  have hsq : ∀ s : Finset (Fin n), ∑ i ∈ s, ‖blockCLM X ξ i‖ ^ 2 ≤
      (∑ i ∈ s, ‖blockCLM X ξ i‖) ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
        have hpos : 0 ≤ 2 * ‖blockCLM X ξ a‖ * ∑ i ∈ s, ‖blockCLM X ξ i‖ :=
          mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        linarith
  have h1 : ‖blockCLM X ξ‖ ≤ ∑ i : Fin n, ‖blockCLM X ξ i‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact hsq Finset.univ
  calc ‖blockCLM X ξ‖
      ≤ ∑ i : Fin n, ‖∑ j : Fin n, X i j (ξ j)‖ := by simpa [blockCLM_apply] using h1
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ * ‖ξ‖ :=
        Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans <|
          Finset.sum_le_sum fun j _ ↦ ((X i j).le_opNorm (ξ j)).trans
            (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ j) (norm_nonneg _))
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖) * ‖ξ‖ := by
        simp only [← Finset.sum_mul]

private lemma continuous_liftBlockAlgHom {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : Subalgebra ℂ (K →L[ℂ] K)} {n : ℕ} (θ : A →ₐ[ℂ] (H →L[ℂ] H)) (hθ : Continuous θ) :
    Continuous (liftBlockAlgHom (H := H) (K := K) (A := A) (n := n) θ) := by
  let θCLM : A →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.mk θ.toLinearMap hθ
  refine AddMonoidHomClass.continuous_of_bound
    (liftBlockAlgHom (H := H) (K := K) (A := A) (n := n) θ) ((n : ℝ) * (n : ℝ) * ‖θCLM‖)
    fun B ↦ ?_
  rw [show liftBlockAlgHom θ B = blockCLM (Matrix.of fun i j ↦
      θ ⟨blockEntryCLM K n i j B.val, mem_blockSubalgebra B i j⟩) from rfl]
  calc ‖blockCLM (Matrix.of fun i j ↦
          θ ⟨blockEntryCLM K n i j B.val, mem_blockSubalgebra B i j⟩)‖
      ≤ ∑ i : Fin n, ∑ j : Fin n,
          ‖θCLM ⟨blockEntryCLM K n i j B.val, mem_blockSubalgebra B i j⟩‖ :=
        norm_blockCLM_le_sum _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖θCLM‖ * ‖B‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact (θCLM.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_blockEntryCLM_le i j B.val) (norm_nonneg θCLM))
    _ = ((n : ℝ) * (n : ℝ) * ‖θCLM‖) * ‖B‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma liftBlockAlgHom_blockCLM {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : Subalgebra ℂ (K →L[ℂ] K)} {n : ℕ} (θ : A →ₐ[ℂ] (H →L[ℂ] H))
    (a : Matrix (Fin n) (Fin n) A) :
    liftBlockAlgHom θ ⟨blockCLM (a.map A.val),
      blockCLM_mem_blockSubalgebra fun i j ↦ (a i j).property⟩ =
      blockCLM (a.map θ) := by
  change blockCLM (Matrix.of fun i j ↦
    θ ⟨blockEntryCLM K n i j (blockCLM (a.map A.val)), _⟩) = blockCLM (a.map θ)
  congr 1; refine Matrix.ext fun i j ↦ ?_
  have heq : (⟨blockEntryCLM K n i j (blockCLM (a.map A.val)),
      mem_blockSubalgebra ⟨blockCLM (a.map A.val),
        blockCLM_mem_blockSubalgebra fun r s ↦ (a r s).property⟩ i j⟩ : A) = a i j :=
    Subtype.ext (blockEntryCLM_blockCLM (a.map A.val) i j)
  exact congrArg θ heq

private lemma liftBlockAlgHom_scalarAmplifyCLM {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : Subalgebra ℂ (K →L[ℂ] K)} {n : ℕ} (θ : A →ₐ[ℂ] (H →L[ℂ] H))
    (γ : Matrix (Fin n) (Fin n) ℂ) :
    liftBlockAlgHom θ ⟨scalarAmplifyCLM K γ, scalarAmplifyCLM_mem_blockSubalgebra A γ⟩ =
      scalarAmplifyCLM H γ := by
  let γA : Matrix (Fin n) (Fin n) A := γ.map fun c ↦ algebraMap ℂ A c
  have hK : scalarAmplifyCLM K γ = blockCLM (γA.map A.val) := by
    ext ξ i; simp [scalarAmplifyCLM_apply, blockCLM_apply, γA, Algebra.algebraMap_eq_smul_one]
  have hH : scalarAmplifyCLM H γ = blockCLM (γA.map θ) := by
    ext ξ i; simp [scalarAmplifyCLM_apply, blockCLM_apply, γA, Algebra.algebraMap_eq_smul_one]
  rw [hH, ← liftBlockAlgHom_blockCLM θ γA]
  exact congrArg (liftBlockAlgHom θ) (Subtype.ext hK.symm)

/-- **Algebra-homomorphism equivariance** of the matrix-amplified Potapov--Möbius transform:
if `A ≤ (K →L[ℂ] K)` is norm-closed, `θ : A →ₐ[ℂ] (H →L[ℂ] H)` is continuous,
`Matrix.l2OpNorm M < 1`, both `blockCLM (a.map A.val)` and `blockCLM (a.map θ)` satisfy the
invertibility bound against `Matrix.l2OpNorm M`, and `b` realizes `potapovMobius` on `K`, then `b`
mapped by `θ` realizes `potapovMobius` on `H`. -/
theorem blockCLM_map_algHom_potapovMobius {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {A : Subalgebra ℂ (K →L[ℂ] K)}
    (hA : IsClosed (A : Set (K →L[ℂ] K))) (θ : A →ₐ[ℂ] (H →L[ℂ] H))
    (hθ : Continuous θ) {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : Matrix.l2OpNorm M < 1) {a b : Matrix (Fin n) (Fin n) A}
    (haK : Matrix.l2OpNorm M * ‖blockCLM (a.map A.val)‖ < 1)
    (haH : Matrix.l2OpNorm M * ‖blockCLM (a.map θ)‖ < 1)
    (hb : blockCLM (b.map A.val) =
      potapovMobius (scalarAmplifyCLM K M) (blockCLM (a.map A.val))) :
    blockCLM (b.map θ) = potapovMobius (scalarAmplifyCLM H M) (blockCLM (a.map θ)) := by
  let SA := blockSubalgebra K n A
  let Φ := liftBlockAlgHom (H := H) (K := K) (A := A) (n := n) θ
  have hΦ_cont : Continuous Φ := continuous_liftBlockAlgHom θ hθ
  let S_K := scalarAmplifyCLM K M
  let S_H := scalarAmplifyCLM H M
  let X_K := blockCLM (a.map A.val)
  let X_H := blockCLM (a.map θ)
  have hSK_mem : S_K ∈ SA := scalarAmplifyCLM_mem_blockSubalgebra A M
  have hSKadj_mem : S_K.adjoint ∈ SA := by
    rw [adjoint_scalarAmplifyCLM]
    exact scalarAmplifyCLM_mem_blockSubalgebra A Mᴴ
  have hXK_mem : X_K ∈ SA := blockCLM_mem_blockSubalgebra fun i j ↦ (a i j).property
  have hf1_mem : (1 - S_K * S_K.adjoint) ^ (-(1 / 2 : ℝ)) ∈ SA := by
    rw [rpow_neg_half_scalarAmplify K hM]
    exact scalarAmplifyCLM_mem_blockSubalgebra A (scalarDefectInvSqrt M)
  have hf2_mem : X_K + S_K ∈ SA := SA.add_mem hXK_mem hSK_mem
  have hf4_mem : CFC.sqrt (1 - S_K.adjoint * S_K) ∈ SA := by
    rw [cfcSqrt_scalarAmplify K hM]
    exact scalarAmplifyCLM_mem_blockSubalgebra A (scalarDefectSqrt M)
  let Z_K := -(S_K.adjoint * X_K)
  have hZK_mem : Z_K ∈ SA := SA.neg_mem (SA.mul_mem hSKadj_mem hXK_mem)
  have hZK_norm : ‖Z_K‖ < 1 := by
    rw [norm_neg]
    calc ‖S_K.adjoint * X_K‖ ≤ ‖S_K.adjoint‖ * ‖X_K‖ := norm_mul_le _ _
      _ = ‖S_K‖ * ‖X_K‖ := by rw [adjoint.norm_map]
      _ ≤ Matrix.l2OpNorm M * ‖X_K‖ :=
          mul_le_mul_of_nonneg_right (norm_scalarAmplifyCLM_le M) (norm_nonneg X_K)
      _ < 1 := haK
  have hsumK : HasSum (fun k : ℕ ↦ Z_K ^ k) (Ring.inverse (1 + S_K.adjoint * X_K)) := by
    simpa [Z_K, sub_neg_eq_add] using hasSum_geom_series_inverse Z_K hZK_norm
  have hinv_mem : Ring.inverse (1 + S_K.adjoint * X_K) ∈ SA := by
    refine (isClosed_blockSubalgebra hA).mem_of_tendsto hsumK.tendsto_sum_nat ?_
    exact Filter.Eventually.of_forall fun N ↦ SA.sum_mem fun k _ ↦ SA.pow_mem hZK_mem k
  let f1 : SA := ⟨(1 - S_K * S_K.adjoint) ^ (-(1 / 2 : ℝ)), hf1_mem⟩
  let f2 : SA := ⟨X_K + S_K, hf2_mem⟩
  let f3 : SA := ⟨Ring.inverse (1 + S_K.adjoint * X_K), hinv_mem⟩
  let f4 : SA := ⟨CFC.sqrt (1 - S_K.adjoint * S_K), hf4_mem⟩
  let Z_sub : SA := ⟨Z_K, hZK_mem⟩
  have hΦ_ZK : Φ Z_sub = -(S_H.adjoint * X_H) := by
    have hZ_sub_eq : Z_sub = -(⟨S_K.adjoint, hSKadj_mem⟩ * ⟨X_K, hXK_mem⟩) := rfl
    rw [hZ_sub_eq, map_neg, map_mul]
    have h1 : Φ ⟨S_K.adjoint, hSKadj_mem⟩ = S_H.adjoint := by
      have hadjK : S_K.adjoint = scalarAmplifyCLM K Mᴴ := adjoint_scalarAmplifyCLM K M
      have hadjH : S_H.adjoint = scalarAmplifyCLM H Mᴴ := adjoint_scalarAmplifyCLM H M
      rw [hadjH, ← liftBlockAlgHom_scalarAmplifyCLM (H := H) (K := K) θ Mᴴ]
      exact congrArg Φ (Subtype.ext hadjK)
    rw [h1, liftBlockAlgHom_blockCLM θ a]
  let Z_H := -(S_H.adjoint * X_H)
  have hZH_norm : ‖Z_H‖ < 1 := by
    rw [norm_neg]
    calc ‖S_H.adjoint * X_H‖ ≤ ‖S_H.adjoint‖ * ‖X_H‖ := norm_mul_le _ _
      _ = ‖S_H‖ * ‖X_H‖ := by rw [adjoint.norm_map]
      _ ≤ Matrix.l2OpNorm M * ‖X_H‖ :=
          mul_le_mul_of_nonneg_right (norm_scalarAmplifyCLM_le M) (norm_nonneg X_H)
      _ < 1 := haH
  have hsumH : HasSum (fun k : ℕ ↦ Z_H ^ k) (Ring.inverse (1 + S_H.adjoint * X_H)) := by
    simpa [Z_H, sub_neg_eq_add] using hasSum_geom_series_inverse Z_H hZH_norm
  have htend_sub : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, Z_sub ^ k)
      Filter.atTop (nhds f3) := by
    refine tendsto_subtype_rng.mpr ?_
    have hcoe : (fun N : ℕ ↦ ((∑ k ∈ Finset.range N, Z_sub ^ k : SA) :
        PiLp 2 (fun _ : Fin n ↦ K) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ K))) =
        fun N : ℕ ↦ ∑ k ∈ Finset.range N, Z_K ^ k := funext fun N ↦ by
      induction N with
      | zero => simp
      | succ N _ => simp [Finset.sum_range_succ, Z_sub]
    rw [hcoe]
    exact hsumK.tendsto_sum_nat
  have htend_Φ : Filter.Tendsto (fun N : ℕ ↦ Φ (∑ k ∈ Finset.range N, Z_sub ^ k))
      Filter.atTop (nhds (Φ f3)) := (hΦ_cont.tendsto f3).comp htend_sub
  have hseq_eq : (fun N : ℕ ↦ Φ (∑ k ∈ Finset.range N, Z_sub ^ k)) =
      fun N : ℕ ↦ ∑ k ∈ Finset.range N, Z_H ^ k := funext fun N ↦ by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_pow, hΦ_ZK]
  have hΦ_f3 : Φ f3 = Ring.inverse (1 + S_H.adjoint * X_H) :=
    tendsto_nhds_unique (hseq_eq ▸ htend_Φ) hsumH.tendsto_sum_nat
  have hΦ_f1 : Φ f1 = (1 - S_H * S_H.adjoint) ^ (-(1 / 2 : ℝ)) := by
    rw [rpow_neg_half_scalarAmplify H hM,
      ← liftBlockAlgHom_scalarAmplifyCLM (H := H) (K := K) θ (scalarDefectInvSqrt M)]
    exact congrArg Φ (Subtype.ext (rpow_neg_half_scalarAmplify K hM))
  have hΦ_f2 : Φ f2 = X_H + S_H := by
    have hf2_eq : f2 = ⟨X_K, hXK_mem⟩ + ⟨S_K, hSK_mem⟩ := rfl
    rw [hf2_eq, map_add, liftBlockAlgHom_blockCLM θ a, liftBlockAlgHom_scalarAmplifyCLM θ M]
  have hΦ_f4 : Φ f4 = CFC.sqrt (1 - S_H.adjoint * S_H) := by
    rw [cfcSqrt_scalarAmplify H hM,
      ← liftBlockAlgHom_scalarAmplifyCLM (H := H) (K := K) θ (scalarDefectSqrt M)]
    exact congrArg Φ (Subtype.ext (cfcSqrt_scalarAmplify K hM))
  have hb_sub : (⟨blockCLM (b.map A.val),
      blockCLM_mem_blockSubalgebra fun i j ↦ (b i j).property⟩ : SA) = f1 * f2 * f3 * f4 :=
    Subtype.ext (hb.trans (potapovMobius_def S_K X_K))
  calc blockCLM (b.map θ)
      = Φ ⟨blockCLM (b.map A.val), blockCLM_mem_blockSubalgebra fun i j ↦ (b i j).property⟩ :=
          (liftBlockAlgHom_blockCLM θ b).symm
    _ = Φ (f1 * f2 * f3 * f4) := by rw [hb_sub]
    _ = Φ f1 * Φ f2 * Φ f3 * Φ f4 := by simp only [map_mul]
    _ = potapovMobius S_H X_H := by
          rw [hΦ_f1, hΦ_f2, hΦ_f3, hΦ_f4, ← potapovMobius_def]

end ScalarAmplify

/-! ### Section 4: First-Order Defect-Root Taylor Estimates and Concrete Witnesses -/

section TaylorEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma real_abs_rpow_neg_half_one_sub_sub_one_le {x : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) :
    |(1 - x) ^ (-(1 / 2 : ℝ)) - 1| ≤ 2 * x := by
  let y : ℝ := Real.sqrt (1 - x)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hy_pos : 0 < y := Real.sqrt_pos.mpr h1mx_pos
  have hy_sq : y ^ 2 = 1 - x := Real.sq_sqrt h1mx_pos.le
  have hy_le : y ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hrpow : (1 - x) ^ (-(1 / 2 : ℝ)) = y⁻¹ := by
    rw [Real.rpow_neg h1mx_pos.le, ← Real.sqrt_eq_rpow (1 - x)]
  rw [hrpow]
  have hge1 : 1 ≤ y⁻¹ := (one_le_inv₀ hy_pos).mpr hy_le
  rw [abs_of_nonneg (sub_nonneg.mpr hge1), sub_le_iff_le_add]
  have hmul : 1 ≤ (2 * x + 1) * y := by
    have hpoly : 0 ≤ (1 - y) * (2 * y + 2 * y ^ 2 - 1) := by
      have h2y2 : 1 ≤ 2 * y ^ 2 := by linarith [hy_sq]
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith [hy_sq, hpoly]
  calc y⁻¹ = 1 / y := inv_eq_one_div y
    _ ≤ 2 * x + 1 := (div_le_iff₀ hy_pos).mpr hmul

private lemma real_abs_sqrt_one_sub_sub_one_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    |Real.sqrt (1 - x) - 1| ≤ x := by
  have hle1 : Real.sqrt (1 - x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  have h1mx_le : 1 - x ≤ Real.sqrt (1 - x) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- First-order defect-root Taylor bound: for any `P : H →L[ℂ] H` with `0 ≤ P` and
`‖P‖ ≤ 1 / 2`, `‖(1 - P) ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ‖P‖`. -/
theorem norm_rpow_neg_half_one_sub_sub_one_le {P : H →L[ℂ] H}
    (hP₀ : 0 ≤ P) (hPn : ‖P‖ ≤ 1 / 2) :
    ‖(1 - P) ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ‖P‖ := by
  by_cases hH : Nontrivial H
  · have hPsa : IsSelfAdjoint P := hP₀.isSelfAdjoint
    have h1sub : 1 - P = cfc (fun t : ℝ ↦ 1 - t) P := by
      calc 1 - P = cfc (fun _ : ℝ ↦ (1 : ℝ)) P - cfc (fun t : ℝ ↦ t) P := by
            rw [cfc_const_one ℝ P, show cfc (fun t : ℝ ↦ t) P = P from cfc_id ℝ P]
        _ = cfc (fun t : ℝ ↦ 1 - t) P :=
            (cfc_sub (R := ℝ) (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) P
              continuousOn_const continuousOn_id).symm
    have hpos_spec : ∀ t ∈ spectrum ℝ P, 0 < 1 - t := fun t ht ↦ by
      have ht_le : t ≤ ‖P‖ := (Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)
      linarith
    have hcont_sub : ContinuousOn (fun t : ℝ ↦ 1 - t) (spectrum ℝ P) := by fun_prop
    have hrpow : (1 - P) ^ (-(1 / 2 : ℝ)) =
        cfc (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) P := by
      rw [h1sub]; exact CFC.cfc_rpow hpos_spec hcont_sub hPsa
    have hcont_rpow : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (spectrum ℝ P) :=
      hcont_sub.rpow_const fun t ht ↦ Or.inl (hpos_spec t ht).ne'
    have hdiff : (1 - P) ^ (-(1 / 2 : ℝ)) - 1 =
        cfc (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) - 1) P := by
      calc (1 - P) ^ (-(1 / 2 : ℝ)) - 1
          = cfc (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) P - cfc (fun _ : ℝ ↦ (1 : ℝ)) P := by
            rw [hrpow, cfc_const_one ℝ P]
        _ = cfc (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ)) - 1) P :=
            (cfc_sub (R := ℝ) (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (fun _ : ℝ ↦ (1 : ℝ)) P
              hcont_rpow continuousOn_const).symm
    rw [hdiff]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP₀ ht
    have htP : t ≤ ‖P‖ := (Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)
    rw [Real.norm_eq_abs]
    exact (real_abs_rpow_neg_half_one_sub_sub_one_le ht0 (htP.trans hPn)).trans
      (mul_le_mul_of_nonneg_left htP zero_le_two)
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    rw [Subsingleton.elim ((1 - P) ^ (-(1 / 2 : ℝ)) - 1) 0, norm_zero]; positivity

/-- Defect square-root Taylor bound: for any `P : H →L[ℂ] H` with `0 ≤ P` and `‖P‖ ≤ 1`,
`‖CFC.sqrt (1 - P) - 1‖ ≤ ‖P‖`. -/
theorem norm_cfcSqrt_one_sub_sub_one_le {P : H →L[ℂ] H}
    (hP₀ : 0 ≤ P) (hPn : ‖P‖ ≤ 1) :
    ‖CFC.sqrt (1 - P) - 1‖ ≤ ‖P‖ := by
  by_cases hH : Nontrivial H
  · have hPsa : IsSelfAdjoint P := hP₀.isSelfAdjoint
    let S := cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) P
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 - t)) (spectrum ℝ P) := by fun_prop
    have hS_nonneg : 0 ≤ S := cfc_nonneg fun t _ ↦ Real.sqrt_nonneg _
    have hS_sq : S * S = 1 - P := by
      rw [← cfc_mul _ _ P hcont hcont]
      calc cfc (fun t : ℝ ↦ Real.sqrt (1 - t) * Real.sqrt (1 - t)) P
          = cfc (fun t : ℝ ↦ 1 - t) P := cfc_congr fun t ht ↦ by
              have ht_le : t ≤ ‖P‖ := (Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)
              exact Real.mul_self_sqrt (by linarith)
        _ = cfc (fun _ : ℝ ↦ (1 : ℝ)) P - cfc (fun t : ℝ ↦ t) P :=
              cfc_sub (R := ℝ) (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) P
                continuousOn_const continuousOn_id
        _ = 1 - P := by rw [cfc_const_one ℝ P, show cfc (fun t : ℝ ↦ t) P = P from cfc_id ℝ P]
    have hsqrt : CFC.sqrt (1 - P) = S := CFC.sqrt_unique hS_sq hS_nonneg
    have hdiff : CFC.sqrt (1 - P) - 1 = cfc (fun t : ℝ ↦ Real.sqrt (1 - t) - 1) P := by
      calc CFC.sqrt (1 - P) - 1
          = S - cfc (fun _ : ℝ ↦ (1 : ℝ)) P := by rw [hsqrt, cfc_const_one ℝ P]
        _ = cfc (fun t : ℝ ↦ Real.sqrt (1 - t) - 1) P :=
            (cfc_sub (R := ℝ) (fun t : ℝ ↦ Real.sqrt (1 - t)) (fun _ : ℝ ↦ (1 : ℝ)) P
              hcont continuousOn_const).symm
    rw [hdiff]
    refine norm_cfc_le (norm_nonneg P) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP₀ ht
    have htP : t ≤ ‖P‖ := (Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)
    rw [Real.norm_eq_abs]
    exact (real_abs_sqrt_one_sub_sub_one_le ht0 (htP.trans hPn)).trans htP
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    rw [Subsingleton.elim (CFC.sqrt (1 - P) - 1) 0, norm_zero]; positivity

/-- Quadratic Taylor bound for the right scaled defect root `(1 - (t • A)^* (t • A))^{-1/2} - 1`
whenever `‖t‖ ^ 2 * ‖A‖ ^ 2 ≤ 1 / 2`. -/
theorem norm_rpow_neg_half_one_sub_smul_adjoint_mul_self_sub_one_le {t : ℂ} {A : H →L[ℂ] H}
    (htA : ‖t‖ ^ 2 * ‖A‖ ^ 2 ≤ 1 / 2) :
    ‖(1 - (t • A).adjoint * (t • A)) ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ‖t‖ ^ 2 * ‖A‖ ^ 2 := by
  let P := (t • A).adjoint * (t • A)
  have hP₀ : 0 ≤ P := by dsimp only [P]; rw [← star_eq_adjoint]; exact star_mul_self_nonneg (t • A)
  have hPnorm : ‖P‖ = ‖t‖ ^ 2 * ‖A‖ ^ 2 := by
    dsimp only [P]; rw [← star_eq_adjoint, CStarRing.norm_star_mul_self, norm_smul]; ring
  calc ‖(1 - P) ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ‖P‖ :=
        norm_rpow_neg_half_one_sub_sub_one_le hP₀ (hPnorm ▸ htA)
    _ = 2 * ‖t‖ ^ 2 * ‖A‖ ^ 2 := by rw [hPnorm]; ring

/-- Quadratic Taylor bound for the left scaled defect root `(1 - (t • A) (t • A)^*)^{-1/2} - 1`
whenever `‖t‖ ^ 2 * ‖A‖ ^ 2 ≤ 1 / 2`. -/
theorem norm_rpow_neg_half_one_sub_smul_mul_adjoint_self_sub_one_le {t : ℂ} {A : H →L[ℂ] H}
    (htA : ‖t‖ ^ 2 * ‖A‖ ^ 2 ≤ 1 / 2) :
    ‖(1 - (t • A) * (t • A).adjoint) ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ‖t‖ ^ 2 * ‖A‖ ^ 2 := by
  let P := (t • A) * (t • A).adjoint
  have hP₀ : 0 ≤ P := by dsimp only [P]; rw [← star_eq_adjoint]; exact mul_star_self_nonneg (t • A)
  have hPnorm : ‖P‖ = ‖t‖ ^ 2 * ‖A‖ ^ 2 := by
    dsimp only [P]; rw [← star_eq_adjoint, CStarRing.norm_self_mul_star, norm_smul]; ring
  calc ‖(1 - P) ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ‖P‖ :=
        norm_rpow_neg_half_one_sub_sub_one_le hP₀ (hPnorm ▸ htA)
    _ = 2 * ‖t‖ ^ 2 * ‖A‖ ^ 2 := by rw [hPnorm]; ring

end TaylorEstimates

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private noncomputable def shiftFinTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin 2) (n := Fin 2)
    (Matrix.single 1 0 1)).toContinuousLinearMap

private lemma shiftFinTwo_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    shiftFinTwo v i = if i = 1 then v 0 else 0 := by
  change (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) *ᵥ v.ofLp) i = _
  rw [Matrix.single_mulVec]; fin_cases i <;> simp

private lemma norm_shiftFinTwo : ‖shiftFinTwo‖ = 1 := by
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
  · rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, shiftFinTwo_apply]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    nlinarith [sq_nonneg ‖v.ofLp 1‖]
  · let e₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hse₀ : ‖shiftFinTwo e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      simp [e₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, shiftFinTwo_apply]
    simpa [he₀, hse₀] using shiftFinTwo.le_opNorm e₀

private lemma norm_smul_one_finTwo (c : ℂ) :
    ‖c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ = ‖c‖ := by
  rw [norm_smul, norm_one, mul_one]

private lemma rpow_smul_one_finTwo {r : ℝ≥0} (y : ℝ) :
    (((r : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ^ y =
      ((((r ^ y : ℝ≥0) : ℝ) : ℂ) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  have h1 : (((r : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
      algebraMap ℝ≥0 _ r := by rw [Algebra.algebraMap_eq_smul_one]; rfl
  have h2 : ((((r ^ y : ℝ≥0) : ℝ) : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
      algebraMap ℝ≥0 _ (r ^ y) := by rw [Algebra.algebraMap_eq_smul_one]; rfl
  rw [h1, h2, CFC.rpow_algebraMap]

private lemma sqrt_smul_one_finTwo (r : ℝ≥0) :
    CFC.sqrt (((r : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
      ((((NNReal.sqrt r : ℝ≥0) : ℝ) : ℂ) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  have h1 : (((r : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
      algebraMap ℝ≥0 _ r := by rw [Algebra.algebraMap_eq_smul_one]; rfl
  have h2 : ((((NNReal.sqrt r : ℝ≥0) : ℝ) : ℂ) •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
      algebraMap ℝ≥0 _ (NNReal.sqrt r) := by rw [Algebra.algebraMap_eq_smul_one]; rfl
  rw [h1, h2, CFC.sqrt_algebraMap]

/-- Positive `[Nontrivial]` non-normal contraction witness on `EuclideanSpace ℂ (Fin 2)`:
`A = (1 / 2 : ℂ) • shiftFinTwo` and `X = (1 / 2 : ℂ) • 1` satisfy `A.adjoint * A ≠ A * A.adjoint`,
`‖A‖ < 1`, `‖X‖ ≤ 1`, strict positivity of both defects, invertibility of `1 + A.adjoint * X`, and
`‖potapovMobius A X‖ ≤ 1`. -/
theorem exists_potapovMobius_contraction_witness_finTwo :
    ∃ A X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      A.adjoint * A ≠ A * A.adjoint ∧
      ‖A‖ < 1 ∧
      ‖X‖ ≤ 1 ∧
      IsStrictlyPositive (1 - A.adjoint * A) ∧
      IsStrictlyPositive (1 - A * A.adjoint) ∧
      IsUnit (1 + A.adjoint * X) ∧
      ‖potapovMobius A X‖ ≤ 1 := by
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • shiftFinTwo
  let X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • 1
  have hA : ‖A‖ < 1 := by
    rw [norm_smul, norm_shiftFinTwo, mul_one, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    norm_num
  have hX : ‖X‖ ≤ 1 := by
    rw [norm_smul_one_finTwo, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]; norm_num
  have hAX : ‖A‖ * ‖X‖ < 1 := by nlinarith [norm_nonneg A, norm_nonneg X]
  have hnonnorm : A.adjoint * A ≠ A * A.adjoint := by
    intro h
    let e₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 1
    have h01 : ⟪e₀, (A.adjoint * A) e₀⟫_ℂ = ⟪e₀, (A * A.adjoint) e₀⟫_ℂ :=
      congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ ⟪e₀, T e₀⟫_ℂ) h
    have hL : ⟪e₀, (A.adjoint * A) e₀⟫_ℂ = (1 / 4 : ℂ) := by
      have hadj : ⟪e₀, (A.adjoint * A) e₀⟫_ℂ = ⟪A e₀, A e₀⟫_ℂ := by
        rw [ContinuousLinearMap.mul_def, comp_apply, adjoint_inner_right]
      have hAe₀ : A e₀ = (1 / 2 : ℂ) • e₁ := by
        ext i; change (1 / 2 : ℂ) * shiftFinTwo e₀ i = (1 / 2 : ℂ) * e₁ i
        fin_cases i <;> simp [shiftFinTwo_apply, e₀, e₁]
      rw [hadj, hAe₀, inner_smul_left, inner_smul_right, show ⟪e₁, e₁⟫_ℂ = 1 by simp [e₁], mul_one]
      norm_num [Complex.ext_iff]
    have hR : ⟪e₀, (A * A.adjoint) e₀⟫_ℂ = 0 := by
      have hadj : ⟪e₀, (A * A.adjoint) e₀⟫_ℂ = ⟪A.adjoint e₀, A.adjoint e₀⟫_ℂ := by
        rw [ContinuousLinearMap.mul_def, comp_apply, ← adjoint_inner_left]
      have hAdje₀ : A.adjoint e₀ = 0 := by
        refine ext_inner_right ℂ fun v ↦ ?_
        rw [adjoint_inner_left, inner_zero_left]
        have hAv : A v = ((1 / 2 : ℂ) * v 0) • e₁ := by
          ext i; change (1 / 2 : ℂ) * shiftFinTwo v i = ((1 / 2 : ℂ) * v 0) * e₁ i
          fin_cases i <;> simp [shiftFinTwo_apply, e₁]
        have h01' : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, PiLp.inner_apply, PiLp.single_apply]
        rw [hAv, inner_smul_right, h01', mul_zero]
      rw [hadj, hAdje₀, inner_zero_left]
    rw [hL, hR] at h01; norm_num at h01
  exact ⟨A, X, inferInstance, hnonnorm, hA, hX,
    isStrictlyPositive_one_sub_adjoint_mul_self hA,
    isStrictlyPositive_one_sub_mul_adjoint_self hA,
    isUnit_one_add_adjoint_mul hAX, norm_potapovMobius_le_one hA hX⟩

/-- Negative `[Nontrivial]` sharpness witness on `EuclideanSpace ℂ (Fin 2)`:
1. With `A = (1 / 3 : ℂ) • 1` (`‖A‖ < 1`) and `X = (2 : ℂ) • 1` (`1 < ‖X‖`, `‖A‖ * ‖X‖ < 1`),
   `‖potapovMobius A X‖ = 7 / 5 > 1`, showing `‖X‖ ≤ 1` cannot be omitted in
   `norm_potapovMobius_le_one`.
2. With `A = 1` (`‖A‖ = 1`), `1 - A.adjoint * A` fails to be strictly positive.
3. With `A = (1 / 2 : ℂ) • 1` and `X = -(2 : ℂ) • 1` (`‖A‖ * ‖X‖ = 1`), `1 + A.adjoint * X` fails
   to be invertible. -/
theorem exists_not_potapovMobius_contraction_witness_finTwo :
    (∃ A X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧ ‖A‖ < 1 ∧ ‖A‖ * ‖X‖ < 1 ∧ 1 < ‖X‖ ∧
      1 < ‖potapovMobius A X‖) ∧
    (∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ‖A‖ = 1 ∧ ¬ IsStrictlyPositive (1 - A.adjoint * A)) ∧
    (∃ A X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ‖A‖ * ‖X‖ = 1 ∧ ¬ IsUnit (1 + A.adjoint * X)) := by
  refine ⟨?_, ?_, ?_⟩
  · let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 / 3 : ℂ) • 1
    let X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • 1
    have hA : ‖A‖ < 1 := by
      rw [norm_smul_one_finTwo, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]; norm_num
    have hX : 1 < ‖X‖ := by rw [norm_smul_one_finTwo, Complex.norm_ofNat]; norm_num
    have hAX : ‖A‖ * ‖X‖ < 1 := by
      rw [norm_smul_one_finTwo, norm_smul_one_finTwo,
        show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num, Complex.norm_ofNat]; norm_num
    have hmob : potapovMobius A X = (7 / 5 : ℂ) • 1 := by
      have hadj : A.adjoint = A := by rw [← star_eq_adjoint, star_smul, star_one]; simp [A]
      have hdef : 1 - A * A.adjoint =
          ((((8 / 9 : ℝ≥0) : ℝ) : ℂ) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
        rw [hadj]; ext v i; simp [A]; ring
      have hdef' : 1 - A.adjoint * A =
          ((((8 / 9 : ℝ≥0) : ℝ) : ℂ) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
        rw [hadj] at hdef ⊢; exact hdef
      have hsum : X + A = (7 / 3 : ℂ) • 1 := by ext v i; simp [X, A]; ring
      have hden : 1 + A.adjoint * X = (5 / 3 : ℂ) • 1 := by rw [hadj]; ext v i; simp [X, A]; ring
      have hinv : Ring.inverse ((5 / 3 : ℂ) •
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) = (3 / 5 : ℂ) • 1 := by
        let u : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
          { val := (5 / 3 : ℂ) • 1, inv := (3 / 5 : ℂ) • 1,
            val_inv := by ext v i; simp; ring, inv_val := by ext v i; simp; ring }
        simpa [u] using Ring.inverse_unit u
      rw [potapovMobius_def, hdef, hdef', hsum, hden, hinv,
        rpow_smul_one_finTwo, sqrt_smul_one_finTwo]
      have hr89 : (8 / 9 : ℝ≥0) ^ (-(1 / 2 : ℝ)) * NNReal.sqrt (8 / 9 : ℝ≥0) = 1 := by
        rw [NNReal.sqrt_eq_rpow, ← NNReal.rpow_add (by norm_num)]; norm_num
      have hprod : ((((8 / 9 : ℝ≥0) ^ (-(1 / 2 : ℝ)) : ℝ≥0) : ℝ) : ℂ) *
          ((((NNReal.sqrt (8 / 9 : ℝ≥0) : ℝ≥0) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← NNReal.coe_mul, hr89, NNReal.coe_one, Complex.ofReal_one]
      simp only [smul_mul_smul_comm, mul_one]
      congr 1
      calc ((((8 / 9 : ℝ≥0) ^ (-(1 / 2 : ℝ)) : ℝ≥0) : ℝ) : ℂ) * (7 / 3 : ℂ) * (3 / 5 : ℂ) *
              ((((NNReal.sqrt (8 / 9 : ℝ≥0) : ℝ≥0) : ℝ) : ℂ))
          = (((((8 / 9 : ℝ≥0) ^ (-(1 / 2 : ℝ)) : ℝ≥0) : ℝ) : ℂ) *
              ((((NNReal.sqrt (8 / 9 : ℝ≥0) : ℝ≥0) : ℝ) : ℂ))) * ((7 / 3 : ℂ) * (3 / 5 : ℂ)) := by
              ring
        _ = 1 * (7 / 5 : ℂ) := by rw [hprod]; norm_num
        _ = 7 / 5 := one_mul _
    have hnorm : 1 < ‖potapovMobius A X‖ := by
      rw [hmob, norm_smul_one_finTwo, show ‖(7 / 5 : ℂ)‖ = (7 / 5 : ℝ) by norm_num]; norm_num
    exact ⟨A, X, inferInstance, hA, hAX, hX, hnorm⟩
  · refine ⟨1, norm_one, fun h ↦ ?_⟩
    rw [show (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint = 1 from
      adjoint_one, mul_one, sub_self] at h
    exact not_isUnit_zero h.isUnit
  · let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • 1
    let X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := -((2 : ℂ) • 1)
    have hadj : A.adjoint = A := by rw [← star_eq_adjoint, star_smul, star_one]; simp [A]
    have hnorm : ‖A‖ * ‖X‖ = 1 := by
      rw [norm_smul_one_finTwo, norm_neg, norm_smul_one_finTwo,
        show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Complex.norm_ofNat]; norm_num
    have hzero : 1 + A.adjoint * X = 0 := by rw [hadj]; ext v i; simp [A, X]
    exact ⟨A, X, hnorm, fun h ↦ by rw [hzero] at h; exact not_isUnit_zero h⟩

/-- Positive and sharpness `[Nontrivial]` witnesses for `norm_rpow_neg_half_one_sub_sub_one_le` on
`EuclideanSpace ℂ (Fin 2)`:
1. `P = (1 / 2 : ℂ) • 1` satisfies `0 ≤ P`, `‖P‖ = 1 / 2`, and
   `0 < ‖(1 - P) ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ‖P‖`.
2. `Q = (8 / 9 : ℂ) • 1` satisfies `0 ≤ Q`, `IsStrictlyPositive (1 - Q)`, `1 / 2 < ‖Q‖`, and
   `2 * ‖Q‖ < ‖(1 - Q) ^ (-(1 / 2 : ℝ)) - 1‖`. -/
theorem exists_rpow_neg_half_taylor_witness_finTwo :
    (∃ P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      0 ≤ P ∧ ‖P‖ = 1 / 2 ∧
      0 < ‖(1 - P) ^ (-(1 / 2 : ℝ)) - 1‖ ∧
      ‖(1 - P) ^ (-(1 / 2 : ℝ)) - 1‖ ≤ 2 * ‖P‖) ∧
    (∃ Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ Q ∧ IsStrictlyPositive (1 - Q) ∧ 1 / 2 < ‖Q‖ ∧
      2 * ‖Q‖ < ‖(1 - Q) ^ (-(1 / 2 : ℝ)) - 1‖) := by
  refine ⟨?_, ?_⟩
  · let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ((((1 / 2 : ℝ≥0) : ℝ) : ℂ) • 1)
    have hP₀ : 0 ≤ P := by
      have h : P = (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) := by
        ext v i; simp [P, Complex.real_smul]
      rw [h]; exact smul_nonneg (by positivity) zero_le_one
    have hPn : ‖P‖ = 1 / 2 := by
      dsimp only [P]
      rw [norm_smul_one_finTwo, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num
    have h1P : 1 - P = ((((1 / 2 : ℝ≥0) : ℝ) : ℂ) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
      ext v i; simp [P]; ring
    have hval : (1 - P) ^ (-(1 / 2 : ℝ)) - 1 =
        (((Real.sqrt 2 - 1 : ℝ) : ℂ) •
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
      rw [h1P, rpow_smul_one_finTwo]
      have hr : (((1 / 2 : ℝ≥0) ^ (-(1 / 2 : ℝ)) : ℝ≥0) : ℝ) = Real.sqrt 2 := by
        change (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          Real.sqrt_eq_rpow, one_div]
      rw [hr]
      have h1 : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          ((1 : ℝ) : ℂ) • 1 := by simp
      conv_lhs => rhs; rw [h1]
      rw [← sub_smul, ← Complex.ofReal_sub]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hpos : 0 < ‖(1 - P) ^ (-(1 / 2 : ℝ)) - 1‖ := by
      rw [hval, norm_smul_one_finTwo, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hsqrt2)]
      linarith
    exact ⟨P, inferInstance, hP₀, hPn, hpos, norm_rpow_neg_half_one_sub_sub_one_le hP₀ hPn.le⟩
  · let Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ((((8 / 9 : ℝ≥0) : ℝ) : ℂ) • 1)
    have hQ₀ : 0 ≤ Q := by
      have h : Q = (8 / 9 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) := by
        ext v i; simp [Q, Complex.real_smul]
      rw [h]; exact smul_nonneg (by positivity) zero_le_one
    have hQn : ‖Q‖ = 8 / 9 := by
      dsimp only [Q]
      rw [norm_smul_one_finTwo, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num
    have h1Q : 1 - Q = ((((1 / 9 : ℝ≥0) : ℝ) : ℂ) •
        (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
      ext v i; simp [Q]; ring
    have h1Q_sp : IsStrictlyPositive (1 - Q) := by
      have hnorm : ‖Q‖ < 1 := by rw [hQn]; norm_num
      have hnonneg : 0 ≤ 1 - Q := by
        rw [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg Q hQ₀]; exact hnorm.le
      exact (IsUnit.one_sub_of_norm_lt_one hnorm).isStrictlyPositive hnonneg
    have hval : (1 - Q) ^ (-(1 / 2 : ℝ)) - 1 = (2 : ℂ) • 1 := by
      rw [h1Q, rpow_smul_one_finTwo]
      have hr : ((1 / 9 : ℝ≥0) ^ (-(1 / 2 : ℝ)) : ℝ≥0) = 3 := by
        apply NNReal.eq; change (1 / 9 : ℝ) ^ (-(1 / 2 : ℝ)) = 3
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          show (9 : ℝ) = 3 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hr]; ext v i; simp; ring
    have hsharp : 2 * ‖Q‖ < ‖(1 - Q) ^ (-(1 / 2 : ℝ)) - 1‖ := by
      rw [hQn, hval, norm_smul_one_finTwo, Complex.norm_ofNat]; norm_num
    exact ⟨Q, hQ₀, h1Q_sp, by rw [hQn]; norm_num, hsharp⟩

end Witnesses

end ContinuousLinearMap

end
