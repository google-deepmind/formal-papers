/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.ConcaveOperator
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Q-Isometries and the Douglas–Vigier Existence Theorem

This module develops $Q$-isometries for bounded linear operators on Hilbert spaces over an
arbitrary `RCLike 𝕜` and proves the fixed-point / Douglas–Vigier existence theorem for expansive
operators (`ContinuousLinearMap.exists_qIsometry_ge_of_expansive`) and its corollary for expansive
$m$-concave operators (`ContinuousLinearMap.IsMConcave.exists_qIsometry_ge_betaOp_pred`):

1. **`Q`-isometries (`ContinuousLinearMap.IsQIsometry`)**: an operator `T : H →L[𝕜] H` is a
   `Q`-isometry if `0 ≤ Q` in the Loewner order and `T† ∘L Q ∘L T = Q`. We establish the basic API
   (`isQIsometry_def`, `isQIsometry_iff`, `IsQIsometry.nonneg`, `IsQIsometry.isSelfAdjoint`,
   `IsQIsometry.adjoint_conj_eq`, `IsQIsometry.pow_adjoint_conj_eq`, `IsQIsometry.inner_apply`,
   `isQIsometry_iff_inner`, `IsQIsometry.norm_posSqrt_apply`, `isQIsometry_iff_norm_posSqrt`,
   `IsQIsometry.ker_posSqrt_invariant`, `IsQIsometry.ker_invariant`,
   `isQIsometry_one_iff_isometry`, `isQIsometry_zero`, `IsQIsometry.conj`,
   `isQIsometry_conj_iff`).
2. **Douglas–Vigier fixed-point existence**
   (`ContinuousLinearMap.exists_qIsometry_ge_of_expansive`,
   `ContinuousLinearMap.IsMConcave.exists_qIsometry_ge_betaOp_pred`):
   if `T : H →L[𝕜] H` is expansive (`∀ x, ‖x‖ ≤ ‖T x‖`) and `Δ : H →L[𝕜] H` satisfies `0 ≤ Δ`
   and `T† ∘L Δ ∘L T ≤ Δ`, then iterating Douglas contraction factorization yields a monotone
   sequence converging in the strong operator topology (by Vigier's theorem) to a `Q`-isometry
   `Q` satisfying `Δ ≤ Q ≤ ((‖Δ‖ : ℝ) : 𝕜) • 1`. In particular, when `T` is expansive and
   $m$-concave (`1 ≤ m`), Gu's theorem supplies such a `Q`-isometric majorant for
   `T.betaOp (m - 1)`.
3. **Concrete witnesses**: an infinite-dimensional positive witness on `lp (fun _ : ℕ ↦ 𝕜) 2`
   constructed from a rank-1 perturbed unilateral shift, and a finite-dimensional sharpness witness
   on `EuclideanSpace 𝕜 (Fin 2)` showing that `T† ∘L Δ ∘L T ≤ Δ` cannot be omitted.

## Main declarations

* `ContinuousLinearMap.IsQIsometry`, `ContinuousLinearMap.isQIsometry_def`,
  `ContinuousLinearMap.isQIsometry_iff`, `ContinuousLinearMap.IsQIsometry.nonneg`,
  `ContinuousLinearMap.IsQIsometry.isSelfAdjoint`,
  `ContinuousLinearMap.IsQIsometry.adjoint_conj_eq`,
  `ContinuousLinearMap.IsQIsometry.pow_adjoint_conj_eq`,
  `ContinuousLinearMap.IsQIsometry.inner_apply`, `ContinuousLinearMap.isQIsometry_iff_inner`,
  `ContinuousLinearMap.IsQIsometry.norm_posSqrt_apply`,
  `ContinuousLinearMap.isQIsometry_iff_norm_posSqrt`,
  `ContinuousLinearMap.IsQIsometry.ker_posSqrt_invariant`,
  `ContinuousLinearMap.IsQIsometry.ker_invariant`,
  `ContinuousLinearMap.isQIsometry_one_iff_isometry`, `ContinuousLinearMap.isQIsometry_zero`,
  `ContinuousLinearMap.IsQIsometry.conj`, `ContinuousLinearMap.isQIsometry_conj_iff`.
* `ContinuousLinearMap.exists_qIsometry_ge_of_expansive`,
  `ContinuousLinearMap.IsMConcave.exists_qIsometry_ge_betaOp_pred`.
* `ContinuousLinearMap.perturbedShiftLp`, `ContinuousLinearMap.perturbedShiftLp_def`,
  `ContinuousLinearMap.perturbedShiftLp_apply`, `ContinuousLinearMap.coordZeroProjLp`,
  `ContinuousLinearMap.coordZeroProjLp_def`, `ContinuousLinearMap.perturbedShiftQOpLp`,
  `ContinuousLinearMap.perturbedShiftQOpLp_def`,
  `ContinuousLinearMap.exists_qIsometry_perturbedShift_witness`,
  `ContinuousLinearMap.eq_zero_of_isQIsometry_two_smul_one`,
  `ContinuousLinearMap.exists_no_nonzero_qIsometry_two_smul_one`.

## References

* Michał Buchała, *Every expansive $ m $-concave operator has $ m $-isometric dilation*,
  arXiv:2507.07252 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal lp

namespace ContinuousLinearMap

section QIsometryAPI

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- An operator `T : H →L[𝕜] H` is a **`Q`-isometry** if `0 ≤ Q` in the Loewner order and
`T† ∘L Q ∘L T = Q`. -/
def IsQIsometry (T Q : H →L[𝕜] H) : Prop :=
  0 ≤ Q ∧ T† ∘L Q ∘L T = Q

/-- Definitional characterization of `ContinuousLinearMap.IsQIsometry`. -/
theorem isQIsometry_def (T Q : H →L[𝕜] H) :
    T.IsQIsometry Q ↔ 0 ≤ Q ∧ T† ∘L Q ∘L T = Q :=
  Iff.rfl

/-- Simp and grind characterization of `ContinuousLinearMap.IsQIsometry`. -/
@[simp, grind =]
theorem isQIsometry_iff (T Q : H →L[𝕜] H) :
    T.IsQIsometry Q ↔ 0 ≤ Q ∧ T† ∘L Q ∘L T = Q :=
  Iff.rfl

/-- The weight operator `Q` of a `Q`-isometry is nonnegative in the Loewner order. -/
theorem IsQIsometry.nonneg {T Q : H →L[𝕜] H} (h : T.IsQIsometry Q) : 0 ≤ Q :=
  h.1

/-- The weight operator `Q` of a `Q`-isometry is self-adjoint. -/
theorem IsQIsometry.isSelfAdjoint {T Q : H →L[𝕜] H} (h : T.IsQIsometry Q) : IsSelfAdjoint Q :=
  (nonneg_iff_isPositive.mp h.nonneg).isSelfAdjoint

/-- The defining conjugation equation `T† ∘L Q ∘L T = Q` of a `Q`-isometry. -/
theorem IsQIsometry.adjoint_conj_eq {T Q : H →L[𝕜] H} (h : T.IsQIsometry Q) :
    T† ∘L Q ∘L T = Q :=
  h.2

/-- Every power `T ^ n` of a `Q`-isometry satisfies `(T ^ n)† ∘L Q ∘L (T ^ n) = Q`. -/
theorem IsQIsometry.pow_adjoint_conj_eq {T Q : H →L[𝕜] H} (h : T.IsQIsometry Q) (n : ℕ) :
    (T ^ n)† ∘L Q ∘L (T ^ n) = Q := by
  induction n with
  | zero =>
    rw [pow_zero, adjoint_one]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp
  | succ k ih =>
    rw [pow_succ', mul_def, adjoint_comp]
    calc ((T ^ k)† ∘L T†) ∘L Q ∘L (T ∘L T ^ k)
        = (T ^ k)† ∘L (T† ∘L Q ∘L T) ∘L (T ^ k) := by simp only [comp_assoc]
      _ = (T ^ k)† ∘L Q ∘L (T ^ k) := by rw [h.adjoint_conj_eq]
      _ = Q := ih

/-- A `Q`-isometry preserves the `Q`-sesquilinear form: `⟪Q (T x), T y⟫_𝕜 = ⟪Q x, y⟫_𝕜`. -/
theorem IsQIsometry.inner_apply {T Q : H →L[𝕜] H} (h : T.IsQIsometry Q) (x y : H) :
    ⟪Q (T x), T y⟫_𝕜 = ⟪Q x, y⟫_𝕜 := by
  conv_rhs => rw [← h.adjoint_conj_eq]
  simp only [comp_apply]
  rw [adjoint_inner_left]

/-- For `0 ≤ Q`, an operator `T` is a `Q`-isometry if and only if
`⟪Q (T x), T y⟫_𝕜 = ⟪Q x, y⟫_𝕜` for all `x, y : H`. -/
theorem isQIsometry_iff_inner {T Q : H →L[𝕜] H} (hQ : 0 ≤ Q) :
    T.IsQIsometry Q ↔ ∀ x y : H, ⟪Q (T x), T y⟫_𝕜 = ⟪Q x, y⟫_𝕜 := by
  refine ⟨fun h ↦ h.inner_apply, fun h ↦ ⟨hQ, ?_⟩⟩
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
  rw [comp_apply, comp_apply, adjoint_inner_left, h x y]

/-- A `Q`-isometry preserves the `Q^{1/2}`-seminorm: `‖Q.posSqrt (T x)‖ = ‖Q.posSqrt x‖`. -/
theorem IsQIsometry.norm_posSqrt_apply {T Q : H →L[𝕜] H} (h : T.IsQIsometry Q) (x : H) :
    ‖Q.posSqrt (T x)‖ = ‖Q.posSqrt x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_posSqrt_apply_sq h.nonneg, norm_posSqrt_apply_sq h.nonneg, h.inner_apply x x]

/-- For `0 ≤ Q`, an operator `T` is a `Q`-isometry if and only if
`‖Q.posSqrt (T x)‖ = ‖Q.posSqrt x‖` for all `x : H`. -/
theorem isQIsometry_iff_norm_posSqrt {T Q : H →L[𝕜] H} (hQ : 0 ≤ Q) :
    T.IsQIsometry Q ↔ ∀ x : H, ‖Q.posSqrt (T x)‖ = ‖Q.posSqrt x‖ := by
  refine ⟨fun h ↦ h.norm_posSqrt_apply, fun h ↦ ⟨hQ, ?_⟩⟩
  have hGram : (Q.posSqrt ∘L T)† ∘L (Q.posSqrt ∘L T) = Q.posSqrt† ∘L Q.posSqrt := by
    refine le_antisymm ?_ ?_
    · have hle := (forall_norm_sq_le_iff_adjoint_comp_self_le (Q.posSqrt ∘L T) Q.posSqrt 1).mp
        fun x ↦ by simp only [comp_apply, one_pow, one_mul, h x, le_refl]
      simpa only [one_pow, RCLike.ofReal_one, one_smul] using hle
    · have hle := (forall_norm_sq_le_iff_adjoint_comp_self_le Q.posSqrt (Q.posSqrt ∘L T) 1).mp
        fun x ↦ by simp only [comp_apply, one_pow, one_mul, h x, le_refl]
      simpa only [one_pow, RCLike.ofReal_one, one_smul] using hle
  have hL : (Q.posSqrt ∘L T)† ∘L (Q.posSqrt ∘L T) = T† ∘L Q ∘L T := by
    rw [adjoint_comp, adjoint_posSqrt, comp_assoc, ← comp_assoc Q.posSqrt Q.posSqrt T,
      posSqrt_comp_posSqrt hQ]
  have hR : Q.posSqrt† ∘L Q.posSqrt = Q := by
    rw [adjoint_posSqrt, posSqrt_comp_posSqrt hQ]
  rwa [hL, hR] at hGram

/-- The kernel of `Q.posSqrt` is `T`-invariant whenever `T.IsQIsometry Q`. -/
theorem IsQIsometry.ker_posSqrt_invariant {T Q : H →L[𝕜] H} (h : T.IsQIsometry Q) :
    ∀ x ∈ Q.posSqrt.ker, T x ∈ Q.posSqrt.ker := by
  intro x hx
  rw [LinearMap.mem_ker, coe_coe] at hx ⊢
  rw [← norm_eq_zero, h.norm_posSqrt_apply, hx, norm_zero]

/-- The kernel of `Q` is `T`-invariant whenever `T.IsQIsometry Q`. -/
theorem IsQIsometry.ker_invariant {T Q : H →L[𝕜] H} (h : T.IsQIsometry Q) :
    ∀ x ∈ Q.ker, T x ∈ Q.ker := by
  simpa only [ker_posSqrt h.nonneg] using h.ker_posSqrt_invariant

/-- An operator is a `1`-isometry if and only if it is an isometry. -/
theorem isQIsometry_one_iff_isometry (T : H →L[𝕜] H) :
    T.IsQIsometry 1 ↔ Isometry T := by
  rw [isQIsometry_iff, ← mul_def, ← mul_def, one_mul, mul_def, isometry_iff_adjoint_comp_self,
    and_iff_right (nonneg_iff_isPositive.mpr isPositive_one)]

/-- Every bounded operator is a `0`-isometry. -/
theorem isQIsometry_zero (T : H →L[𝕜] H) : T.IsQIsometry 0 :=
  ⟨le_refl 0, by simp⟩

/-- Conjugation by a linear isometric equivalence preserves `Q`-isometries. -/
theorem IsQIsometry.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {T Q : H →L[𝕜] H} (h : T.IsQIsometry Q) :
    ((e : H →L[𝕜] H') ∘L T ∘L (e.symm : H' →L[𝕜] H)).IsQIsometry
      ((e : H →L[𝕜] H') ∘L Q ∘L (e.symm : H' →L[𝕜] H)) := by
  refine ⟨?_, ?_⟩
  · rw [nonneg_iff_isPositive]
    simpa only [LinearIsometryEquiv.adjoint_eq_symm] using
      (nonneg_iff_isPositive.mp h.nonneg).conj_adjoint (e : H →L[𝕜] H')
  · rw [← e.conjStarAlgEquiv_apply, ← e.conjStarAlgEquiv_apply]
    change star (e.conjStarAlgEquiv T) * e.conjStarAlgEquiv Q * e.conjStarAlgEquiv T =
      e.conjStarAlgEquiv Q
    rw [← map_star, ← map_mul, ← map_mul]
    exact congrArg e.conjStarAlgEquiv h.adjoint_conj_eq

/-- Conjugation by a linear isometric equivalence preserves and reflects `Q`-isometries. -/
theorem isQIsometry_conj_iff {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') (T Q : H →L[𝕜] H) :
    ((e : H →L[𝕜] H') ∘L T ∘L (e.symm : H' →L[𝕜] H)).IsQIsometry
      ((e : H →L[𝕜] H') ∘L Q ∘L (e.symm : H' →L[𝕜] H)) ↔ T.IsQIsometry Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  have h' := h.conj e.symm
  have hT : (e.symm : H' →L[𝕜] H) ∘L ((e : H →L[𝕜] H') ∘L T ∘L (e.symm : H' →L[𝕜] H)) ∘L
      (e : H →L[𝕜] H') = T :=
    ContinuousLinearMap.ext fun x ↦ by simp
  have hQ : (e.symm : H' →L[𝕜] H) ∘L ((e : H →L[𝕜] H') ∘L Q ∘L (e.symm : H' →L[𝕜] H)) ∘L
      (e : H →L[𝕜] H') = Q :=
    ContinuousLinearMap.ext fun x ↦ by simp
  simpa only [LinearIsometryEquiv.symm_symm, hT, hQ] using h'

end QIsometryAPI

section ExistenceTheorem

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma le_opNorm_smul_one_of_isSelfAdjoint {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) :
    A ≤ ((‖A‖ : ℝ) : 𝕜) • (1 : H →L[𝕜] H) := by
  rw [le_def, isPositive_def']
  have hM : (((‖A‖ : ℝ) : 𝕜) • (1 : H →L[𝕜] H)).IsPositive :=
    isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (norm_nonneg A))
  refine ⟨hM.isSelfAdjoint.sub hA, fun x ↦ ?_⟩
  simp only [reApplyInnerSelf, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, map_sub,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), sub_nonneg]
  calc RCLike.re ⟪A x, x⟫_𝕜 ≤ ‖A x‖ * ‖x‖ := re_inner_le_norm (A x) x
    _ ≤ (‖A‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

private lemma one_le_adjoint_comp_self_of_expansive {T : H →L[𝕜] H}
    (hT : ∀ x : H, ‖x‖ ≤ ‖T x‖) :
    (1 : H →L[𝕜] H) ≤ T† ∘L T := by
  rw [le_def, isPositive_def']
  refine ⟨(isPositive_adjoint_comp_self T).isSelfAdjoint.sub isPositive_one.isSelfAdjoint,
    fun x ↦ ?_⟩
  simp only [reApplyInnerSelf, sub_apply, comp_apply, one_apply_eq_self, inner_sub_left,
    adjoint_inner_left, map_sub, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), sub_nonneg]
  exact (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (T x))).mpr (hT x)

private lemma exists_step_of_expansive {T : H →L[𝕜] H} (hT : ∀ x : H, ‖x‖ ≤ ‖T x‖)
    {M : ℝ} (hM0 : 0 ≤ M) {A : H →L[𝕜] H} (hA0 : 0 ≤ A)
    (hAM : A ≤ ((M : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) (hAconj : T† ∘L A ∘L T ≤ A) :
    ∃ A' : H →L[𝕜] H,
      0 ≤ A' ∧ A' ≤ ((M : ℝ) : 𝕜) • (1 : H →L[𝕜] H) ∧ A ≤ A' ∧ T† ∘L A' ∘L T = A := by
  let M1 : H →L[𝕜] H := ((M : ℝ) : 𝕜) • (1 : H →L[𝕜] H)
  let MTT : H →L[𝕜] H := ((M : ℝ) : 𝕜) • (T† ∘L T)
  let D : H →L[𝕜] H := M1 - A
  let E : H →L[𝕜] H := MTT - A
  let S : H →L[𝕜] H := D.posSqrt
  let C : H →L[𝕜] H := E.posSqrt
  have h1le : (1 : H →L[𝕜] H) ≤ T† ∘L T := one_le_adjoint_comp_self_of_expansive hT
  have hM1_le_MTT : M1 ≤ MTT := by
    rw [le_def]
    have hsub : MTT - M1 = ((M : ℝ) : 𝕜) • (T† ∘L T - (1 : H →L[𝕜] H)) := by
      simp only [MTT, M1, smul_sub]
    rw [hsub]
    exact (le_def.mp h1le).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hM0)
  have hD0 : 0 ≤ D := sub_nonneg.mpr hAM
  have hE0 : 0 ≤ E := sub_nonneg.mpr (hAM.trans hM1_le_MTT)
  have hSS : S† ∘L S = D := by
    rw [adjoint_posSqrt, posSqrt_comp_posSqrt hD0]
  have hCC : C† ∘L C = E := by
    rw [adjoint_posSqrt, posSqrt_comp_posSqrt hE0]
  have hST_gram : (S ∘L T)† ∘L (S ∘L T) = MTT - T† ∘L A ∘L T := by
    calc (S ∘L T)† ∘L (S ∘L T)
        = T† ∘L (S† ∘L S) ∘L T := by simp only [adjoint_comp, comp_assoc]
      _ = T† ∘L D ∘L T := by rw [hSS]
      _ = T† ∘L (M1 - A) ∘L T := rfl
      _ = MTT - T† ∘L A ∘L T := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          simp only [MTT, M1, sub_apply, comp_apply, smul_apply, one_apply_eq_self, map_sub,
            map_smul]
  have hC_le_ST : C† ∘L C ≤ (S ∘L T)† ∘L (S ∘L T) := by
    rw [le_def, hCC, hST_gram]
    have hsub : (MTT - T† ∘L A ∘L T) - (MTT - A) = A - T† ∘L A ∘L T := by abel
    rw [hsub]
    exact le_def.mp hAconj
  have hC_le_ST' : C† ∘L C ≤ (((1 : ℝ) ^ 2 : ℝ) : 𝕜) • ((S ∘L T)† ∘L (S ∘L T)) := by
    simpa only [one_pow, RCLike.ofReal_one, one_smul] using hC_le_ST
  have hnorm_le : ∀ x : H, ‖C x‖ ≤ 1 * ‖(S ∘L T) x‖ :=
    (forall_norm_le_iff_adjoint_comp_self_le C (S ∘L T) zero_le_one).mpr hC_le_ST'
  obtain ⟨K, hKeq, hKnorm⟩ :=
    (forall_norm_le_iff_exists_comp_eq C (S ∘L T) zero_le_one).mp hnorm_le
  let X : H →L[𝕜] H := K ∘L S
  let A' : H →L[𝕜] H := M1 - X† ∘L X
  have hX_norm : ∀ x : H, ‖X x‖ ≤ 1 * ‖S x‖ := fun x ↦
    (K.le_opNorm (S x)).trans (mul_le_mul_of_nonneg_right hKnorm (norm_nonneg (S x)))
  have hX_le_S : X† ∘L X ≤ S† ∘L S := by
    simpa only [one_pow, RCLike.ofReal_one, one_smul] using
      (forall_norm_le_iff_adjoint_comp_self_le X S zero_le_one).mp hX_norm
  have hAA' : A ≤ A' := by
    rw [le_def]
    have hsub : A' - A = D - X† ∘L X := by
      simp only [A', D]
      abel
    rw [hsub, ← hSS]
    exact le_def.mp hX_le_S
  have hA'M : A' ≤ M1 := by
    rw [le_def]
    have hsub : M1 - A' = X† ∘L X := by
      simp only [A']
      abel
    rw [hsub]
    exact isPositive_adjoint_comp_self X
  have hA'conj : T† ∘L A' ∘L T = A := by
    have hXT : X ∘L T = C := by
      simpa only [X, comp_assoc] using hKeq
    have hTXXT : T† ∘L (X† ∘L X) ∘L T = E := by
      calc T† ∘L (X† ∘L X) ∘L T
          = (X ∘L T)† ∘L (X ∘L T) := by simp only [adjoint_comp, comp_assoc]
        _ = C† ∘L C := by rw [hXT]
        _ = E := hCC
    have hTM1T : T† ∘L M1 ∘L T = MTT := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [M1, MTT, comp_apply, smul_apply, one_apply_eq_self, map_smul]
    calc T† ∘L A' ∘L T
        = T† ∘L M1 ∘L T - T† ∘L (X† ∘L X) ∘L T := by
            refine ContinuousLinearMap.ext fun x ↦ ?_
            simp only [A', sub_apply, comp_apply, map_sub]
      _ = MTT - E := by rw [hTM1T, hTXXT]
      _ = A := by simp only [E]; abel
  exact ⟨A', hA0.trans hAA', hA'M, hAA', hA'conj⟩

/-- **Douglas–Vigier existence theorem for `Q`-isometries.** If `T : H →L[𝕜] H` is expansive
(`∀ x, ‖x‖ ≤ ‖T x‖`) and `Δ : H →L[𝕜] H` satisfies `0 ≤ Δ` and `T† ∘L Δ ∘L T ≤ Δ`, then there
exists `Q : H →L[𝕜] H` such that `T.IsQIsometry Q` and `Δ ≤ Q ≤ ((‖Δ‖ : ℝ) : 𝕜) • 1`. -/
theorem exists_qIsometry_ge_of_expansive
    {T Δ : H →L[𝕜] H} (hT : ∀ x : H, ‖x‖ ≤ ‖T x‖) (hΔ : 0 ≤ Δ)
    (hconj : T† ∘L Δ ∘L T ≤ Δ) :
    ∃ Q : H →L[𝕜] H, T.IsQIsometry Q ∧ Δ ≤ Q ∧ Q ≤ ((‖Δ‖ : ℝ) : 𝕜) • (1 : H →L[𝕜] H) := by
  let M : ℝ := ‖Δ‖
  have hM0 : 0 ≤ M := norm_nonneg Δ
  have hΔsa : IsSelfAdjoint Δ := (nonneg_iff_isPositive.mp hΔ).isSelfAdjoint
  have hΔM : Δ ≤ ((M : ℝ) : 𝕜) • (1 : H →L[𝕜] H) := le_opNorm_smul_one_of_isSelfAdjoint hΔsa
  let P (A : H →L[𝕜] H) : Prop :=
    0 ≤ A ∧ A ≤ ((M : ℝ) : 𝕜) • (1 : H →L[𝕜] H) ∧ T† ∘L A ∘L T ≤ A
  let stepFun (s : { A : H →L[𝕜] H // P A }) :
      { A' : H →L[𝕜] H // P A' ∧ s.val ≤ A' ∧ T† ∘L A' ∘L T = s.val } := by
    have hex := exists_step_of_expansive hT hM0 s.property.1 s.property.2.1 s.property.2.2
    let A' := Classical.choose hex
    have hA' := Classical.choose_spec hex
    exact ⟨A', ⟨hA'.1, hA'.2.1, hA'.2.2.2.symm ▸ hA'.2.2.1⟩, hA'.2.2.1, hA'.2.2.2⟩
  let seq : ℕ → { A : H →L[𝕜] H // P A } :=
    Nat.rec ⟨Δ, hΔ, hΔM, hconj⟩ fun _ s ↦ ⟨(stepFun s).val, (stepFun s).property.1⟩
  have hseq_mono : Monotone (fun n ↦ (seq n).val) :=
    monotone_nat_of_le_succ fun n ↦ (stepFun (seq n)).property.2.1
  have hMsa : IsSelfAdjoint (((M : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) :=
    (isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hM0)).isSelfAdjoint
  obtain ⟨Q, -, hQlim, hseq_le_Q, hQ_le_M⟩ :=
    exists_sotLimit_of_monotone_bddAbove hMsa hseq_mono fun n ↦ (seq n).property.2.1
  have hΔQ : Δ ≤ Q := hseq_le_Q 0
  have hQ0 : 0 ≤ Q := hΔ.trans hΔQ
  have hQconj : T† ∘L Q ∘L T = Q := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have h1 : Tendsto (fun n ↦ (seq n).val x) atTop (𝓝 (Q x)) := hQlim x
    have h2 : Tendsto (fun n ↦ (seq (n + 1)).val (T x)) atTop (𝓝 (Q (T x))) :=
      (hQlim (T x)).comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun n ↦ (T†) ((seq (n + 1)).val (T x))) atTop (𝓝 ((T†) (Q (T x)))) :=
      ((T†).continuous.tendsto _).comp h2
    have h3' : Tendsto (fun n ↦ (seq n).val x) atTop (𝓝 ((T† ∘L Q ∘L T) x)) := by
      refine h3.congr fun n ↦ ?_
      change (T† ∘L (seq (n + 1)).val ∘L T) x = (seq n).val x
      rw [(stepFun (seq n)).property.2.2]
    exact tendsto_nhds_unique h3' h1
  exact ⟨Q, ⟨hQ0, hQconj⟩, hΔQ, hQ_le_M⟩

/-- **$Q$-isometric majorant for expansive $m$-concave operators.** If `T : H →L[𝕜] H` is
expansive and $m$-concave (`1 ≤ m`), then there exists `Q : H →L[𝕜] H` such that
`T.IsQIsometry Q` and `T.betaOp (m - 1) ≤ Q ≤ ((‖T.betaOp (m - 1)‖ : ℝ) : 𝕜) • 1`. -/
theorem IsMConcave.exists_qIsometry_ge_betaOp_pred
    {T : H →L[𝕜] H} {m : ℕ} (hexp : T.IsExpansive) (hm : T.IsMConcave m) :
    ∃ Q : H →L[𝕜] H, T.IsQIsometry Q ∧ T.betaOp (m - 1) ≤ Q ∧
      Q ≤ ((‖T.betaOp (m - 1)‖ : ℝ) : 𝕜) • (1 : H →L[𝕜] H) :=
  exists_qIsometry_ge_of_expansive hexp.norm_le hm.betaOp_pred_nonneg hm.betaOp_pred_conj_le

end ExistenceTheorem

section Witnesses

private lemma antitone_coordZero : Antitone (fun n : ℕ ↦ if n = 0 then (1 : ℝ≥0) else 0) := by
  intro m n hmn
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.le_zero.mp hmn]
  · simp [hn]

private lemma antitone_one_half_tail :
    Antitone (fun n : ℕ ↦ if n = 0 then (1 : ℝ≥0) else (2⁻¹ : ℝ≥0)) := by
  intro m n hmn
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.le_zero.mp hmn]
  · rcases eq_or_ne m 0 with rfl | hm
    · simp [hn]
    · simp [hn, hm]

private lemma memℓp_perturbedShift {𝕜 : Type*} [RCLike 𝕜] (f : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Memℓp (fun n : ℕ ↦ match n with
      | 0 => (0 : 𝕜)
      | 1 => ((Real.sqrt 2 : ℝ) : 𝕜) • f 0
      | k + 2 => f (k + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hf := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  rw [h2] at hf
  rw [← summable_nat_add_iff 2]
  exact (summable_nat_add_iff 1).mpr hf

private lemma norm_sq_perturbedShift_eq {𝕜 : Type*} [RCLike 𝕜] (f : lp (fun _ : ℕ ↦ 𝕜) 2)
    (Tf : lp (fun _ : ℕ ↦ 𝕜) 2)
    (h0 : Tf 0 = 0) (h1 : Tf 1 = ((Real.sqrt 2 : ℝ) : 𝕜) • f 0)
    (h2 : ∀ k : ℕ, Tf (k + 2) = f (k + 1)) :
    ‖Tf‖ ^ 2 = ‖f‖ ^ 2 + ‖f 0‖ ^ 2 := by
  have hsum_Tf : Summable fun n ↦ ‖Tf n‖ ^ 2 := by
    have hs := (lp.memℓp Tf).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num] using hs
  have hsum_f : Summable fun n ↦ ‖f n‖ ^ 2 := by
    have hs := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num] using hs
  have hnorm_sq (u : lp (fun _ : ℕ ↦ 𝕜) 2) : ‖u‖ ^ 2 = ∑' n, ‖u n‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), lp.inner_eq_tsum, ← RCLike.reCLM_apply,
      RCLike.reCLM.map_tsum (lp.summable_inner (𝕜 := 𝕜) u u)]
    refine tsum_congr fun n ↦ ?_
    rw [RCLike.reCLM_apply, ← norm_sq_eq_re_inner (𝕜 := 𝕜)]
  rw [hnorm_sq Tf, hnorm_sq f, hsum_Tf.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hsum_Tf).tsum_eq_zero_add, hsum_f.tsum_eq_zero_add]
  have hterm1 : ‖Tf 1‖ ^ 2 = 2 * ‖f 0‖ ^ 2 := by
    rw [h1, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt (by norm_num)]
  have htail : (∑' k, ‖Tf (k + 2)‖ ^ 2) = ∑' k, ‖f (k + 1)‖ ^ 2 :=
    tsum_congr fun k ↦ by rw [h2 k]
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add, hterm1, htail]
  ring

/-- The rank-1 perturbed unilateral shift on `ℓ²(ℕ, 𝕜)` sending
`(f₀, f₁, f₂, ...) ↦ (0, √2 f₀, f₁, f₂, ...)`. -/
noncomputable def perturbedShiftLp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ match n with
        | 0 => 0
        | 1 => ((Real.sqrt 2 : ℝ) : 𝕜) • f 0
        | k + 2 => f (k + 1), memℓp_perturbedShift f⟩
      map_add' := fun f g ↦ by
        ext n
        simp only [FunLike.coe_add, Pi.add_apply]
        rcases n with _ | _ | k
        · simp
        · simp [smul_eq_mul, mul_add]
        · rfl
      map_smul' := fun c f ↦ by
        ext n
        simp only [FunLike.coe_smul, Pi.smul_apply]
        rcases n with _ | _ | k
        · simp
        · change ((Real.sqrt 2 : ℝ) : 𝕜) • (c • f 0) = c • (((Real.sqrt 2 : ℝ) : 𝕜) • f 0)
          simp only [smul_eq_mul]
          ring
        · simp }
    2
    fun f ↦ by
      let Tf : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun n ↦ match n with
        | 0 => 0
        | 1 => ((Real.sqrt 2 : ℝ) : 𝕜) • f 0
        | k + 2 => f (k + 1), memℓp_perturbedShift f⟩
      have hsq := norm_sq_perturbedShift_eq f Tf rfl rfl (fun _ ↦ rfl)
      have hf0 : ‖f 0‖ ≤ ‖f‖ := lp.norm_apply_le_norm (by norm_num) f 0
      have hle : ‖Tf‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
        rw [hsq]
        have h0sq : ‖f 0‖ ^ 2 ≤ ‖f‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hf0
        nlinarith [sq_nonneg ‖f‖]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hle

/-- Definitional formula for `ContinuousLinearMap.perturbedShiftLp` as a sequence map. -/
theorem perturbedShiftLp_def {𝕜 : Type*} [RCLike 𝕜] (f : lp (fun _ : ℕ ↦ 𝕜) 2) :
    (perturbedShiftLp 𝕜 f : ℕ → 𝕜) = fun n ↦ match n with
      | 0 => 0
      | 1 => ((Real.sqrt 2 : ℝ) : 𝕜) • f 0
      | k + 2 => f (k + 1) := by
  funext n
  rcases n with _ | _ | k <;> simp [perturbedShiftLp]

/-- Coordinatewise formula for `ContinuousLinearMap.perturbedShiftLp`. -/
theorem perturbedShiftLp_apply {𝕜 : Type*} [RCLike 𝕜] (f : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    perturbedShiftLp 𝕜 f n = match n with
      | 0 => 0
      | 1 => ((Real.sqrt 2 : ℝ) : 𝕜) • f 0
      | k + 2 => f (k + 1) :=
  congrFun (perturbedShiftLp_def f) n

/-- Coordinate `0` of `perturbedShiftLp 𝕜 f` vanishes. -/
@[simp, grind =]
theorem perturbedShiftLp_apply_zero {𝕜 : Type*} [RCLike 𝕜] (f : lp (fun _ : ℕ ↦ 𝕜) 2) :
    perturbedShiftLp 𝕜 f 0 = 0 := by
  simp [perturbedShiftLp]

/-- Coordinate `1` of `perturbedShiftLp 𝕜 f` is `(√2 : 𝕜) • f 0`. -/
@[simp, grind =]
theorem perturbedShiftLp_apply_one {𝕜 : Type*} [RCLike 𝕜] (f : lp (fun _ : ℕ ↦ 𝕜) 2) :
    perturbedShiftLp 𝕜 f 1 = ((Real.sqrt 2 : ℝ) : 𝕜) • f 0 := by
  simp [perturbedShiftLp]

/-- Coordinate `k + 2` of `perturbedShiftLp 𝕜 f` is `f (k + 1)`. -/
@[simp, grind =]
theorem perturbedShiftLp_apply_add_two {𝕜 : Type*} [RCLike 𝕜] (f : lp (fun _ : ℕ ↦ 𝕜) 2)
    (k : ℕ) :
    perturbedShiftLp 𝕜 f (k + 2) = f (k + 1) := by
  simp [perturbedShiftLp]

/-- Rank-1 orthogonal projection onto the `0`-th coordinate of `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
noncomputable def coordZeroProjLp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 antitone_coordZero)

/-- Definitional formula for `ContinuousLinearMap.coordZeroProjLp`. -/
theorem coordZeroProjLp_def (𝕜 : Type*) [RCLike 𝕜] :
    coordZeroProjLp 𝕜 = lp.diagonalCLM (p := 2)
      (lp.ofAntitone 𝕜 (c := fun n : ℕ ↦ if n = 0 then (1 : ℝ≥0) else 0) fun m n hmn ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp [Nat.le_zero.mp hmn]
        · simp [hn]) := by
  rw [coordZeroProjLp]

/-- Coordinatewise formula for `coordZeroProjLp`. -/
@[simp, grind =]
theorem coordZeroProjLp_apply {𝕜 : Type*} [RCLike 𝕜] (f : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    coordZeroProjLp 𝕜 f n = if n = 0 then f 0 else 0 := by
  rw [coordZeroProjLp, lp.diagonalCLM_apply, lp.ofAntitone_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- Explicit `Q`-isometry diagonal operator `diag(1, 1/2, 1/2, ...)` on `lp (fun _ : ℕ ↦ 𝕜) 2`
for `perturbedShiftLp 𝕜`. -/
noncomputable def perturbedShiftQOpLp (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 antitone_one_half_tail)

/-- Definitional formula for `ContinuousLinearMap.perturbedShiftQOpLp`. -/
theorem perturbedShiftQOpLp_def (𝕜 : Type*) [RCLike 𝕜] :
    perturbedShiftQOpLp 𝕜 = lp.diagonalCLM (p := 2)
      (lp.ofAntitone 𝕜 (c := fun n : ℕ ↦ if n = 0 then (1 : ℝ≥0) else (2⁻¹ : ℝ≥0))
        fun m n hmn ↦ by
          rcases eq_or_ne n 0 with rfl | hn
          · simp [Nat.le_zero.mp hmn]
          · rcases eq_or_ne m 0 with rfl | hm
            · simp [hn]
            · simp [hn, hm]) := by
  rw [perturbedShiftQOpLp]

/-- Coordinatewise formula for `perturbedShiftQOpLp`. -/
@[simp, grind =]
theorem perturbedShiftQOpLp_apply {𝕜 : Type*} [RCLike 𝕜] (f : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    perturbedShiftQOpLp 𝕜 f n = if n = 0 then f 0 else ((2⁻¹ : ℝ) : 𝕜) * f n := by
  rw [perturbedShiftQOpLp, lp.diagonalCLM_apply, lp.ofAntitone_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- **Infinite-dimensional positive witness on `lp (fun _ : ℕ ↦ 𝕜) 2`.** For the rank-1 perturbed
unilateral shift `T = perturbedShiftLp 𝕜`, the rank-1 coordinate-0 projection
`Δ = coordZeroProjLp 𝕜`, and `Q = perturbedShiftQOpLp 𝕜 = diag(1, 1/2, 1/2, ...)`:
`T` is expansive and not an isometry, `0 ≤ Δ`, `Δ ≠ 0`, `T† ∘L Δ ∘L T ≤ Δ`,
`T.IsQIsometry Q`, `Δ ≤ Q`, and `Q ≤ ((‖Δ‖ : ℝ) : 𝕜) • 1`. -/
theorem exists_qIsometry_perturbedShift_witness {𝕜 : Type*} [RCLike 𝕜] :
    let T := perturbedShiftLp 𝕜
    let Δ := coordZeroProjLp 𝕜
    let Q := perturbedShiftQOpLp 𝕜
    (∀ x, ‖x‖ ≤ ‖T x‖) ∧ ¬ Isometry T ∧ 0 ≤ Δ ∧ Δ ≠ 0 ∧
      T† ∘L Δ ∘L T ≤ Δ ∧ T.IsQIsometry Q ∧ Δ ≤ Q ∧
      Q ≤ ((‖Δ‖ : ℝ) : 𝕜) • (1 : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
  let T := perturbedShiftLp 𝕜
  let Δ := coordZeroProjLp 𝕜
  let Q := perturbedShiftQOpLp 𝕜
  have hT_exp : ∀ x, ‖x‖ ≤ ‖T x‖ := fun x ↦ by
    have hsq := norm_sq_perturbedShift_eq x (T x)
      (perturbedShiftLp_apply_zero x) (perturbedShiftLp_apply_one x)
      (perturbedShiftLp_apply_add_two x)
    have hle : ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      rw [hsq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (T x))).mp hle
  have hT_not_iso : ¬ Isometry T := by
    intro hiso
    let e0 : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 (1 : 𝕜)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hTe0 : ‖T e0‖ = ‖e0‖ := by
      simpa using hiso.dist_eq e0 0
    have hsq := norm_sq_perturbedShift_eq e0 (T e0)
      (perturbedShiftLp_apply_zero e0) (perturbedShiftLp_apply_one e0)
      (perturbedShiftLp_apply_add_two e0)
    have he00 : ‖e0 0‖ = 1 := by simp [e0]
    rw [hTe0, he0_norm, he00] at hsq
    norm_num at hsq
  have hΔ_nonneg : 0 ≤ Δ :=
    nonneg_iff_isPositive.mpr (lp.isPositive_diagonalCLM_ofAntitone antitone_coordZero)
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    let e0 : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 (1 : 𝕜)
    have hval := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ f 0) (congr($h0 e0))
    simp [Δ, e0] at hval
  have hΔ_norm : ‖Δ‖ = 1 := by
    change ‖coordZeroProjLp 𝕜‖ = 1
    rw [coordZeroProjLp, lp.norm_diagonalCLM]
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
      rw [lp.norm_ofAntitone_apply]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]
    · have h0 := lp.norm_apply_le_norm ENNReal.top_ne_zero (lp.ofAntitone 𝕜 antitone_coordZero) 0
      simpa [lp.norm_ofAntitone_apply] using h0
  have hΔ_conj : T† ∘L Δ ∘L T ≤ Δ := by
    have hzero : T† ∘L Δ ∘L T = 0 := by
      refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
      rw [comp_apply, comp_apply, adjoint_inner_left, zero_apply, inner_zero_left, lp.inner_eq_tsum]
      have hterm : ∀ n, ⟪Δ (T x) n, T y n⟫_𝕜 = 0 := fun n ↦ by
        rcases n with _ | k
        · simp [T]
        · simp [Δ]
      simp only [hterm, tsum_zero]
    rwa [hzero]
  have hQ_nonneg : 0 ≤ Q :=
    nonneg_iff_isPositive.mpr (lp.isPositive_diagonalCLM_ofAntitone antitone_one_half_tail)
  have hQ_conj : T† ∘L Q ∘L T = Q := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
    rw [comp_apply, comp_apply, adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hs1 : Summable fun n ↦ ⟪Q (T x) n, T y n⟫_𝕜 := lp.summable_inner (𝕜 := 𝕜) (Q (T x)) (T y)
    have hs2 : Summable fun n ↦ ⟪Q x n, y n⟫_𝕜 := lp.summable_inner (𝕜 := 𝕜) (Q x) y
    rw [hs1.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs1).tsum_eq_zero_add,
      hs2.tsum_eq_zero_add]
    have h0 : ⟪Q (T x) 0, T y 0⟫_𝕜 = 0 := by simp [T]
    have h1 : ⟪Q (T x) 1, T y 1⟫_𝕜 = ⟪Q x 0, y 0⟫_𝕜 := by
      have hQx : Q x 0 = x 0 := by simp [Q]
      rw [hQx]
      simp only [Q, T, perturbedShiftQOpLp_apply, one_ne_zero, ↓reduceIte,
        perturbedShiftLp_apply_one, smul_eq_mul]
      rw [← smul_eq_mul, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left,
        inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.conj_ofReal]
      have hsqrt :
          (((2⁻¹ : ℝ) : 𝕜) * ((Real.sqrt 2 : ℝ) : 𝕜)) * ((Real.sqrt 2 : ℝ) : 𝕜) = 1 := by
        rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, mul_assoc, Real.mul_self_sqrt (by norm_num)]
        norm_num
      calc ((2⁻¹ : ℝ) : 𝕜) * (((Real.sqrt 2 : ℝ) : 𝕜) *
              (((Real.sqrt 2 : ℝ) : 𝕜) * ⟪x 0, y 0⟫_𝕜))
          = ((((2⁻¹ : ℝ) : 𝕜) * ((Real.sqrt 2 : ℝ) : 𝕜)) *
              ((Real.sqrt 2 : ℝ) : 𝕜)) * ⟪x 0, y 0⟫_𝕜 := by ring
        _ = ⟪x 0, y 0⟫_𝕜 := by rw [hsqrt, one_mul]
    have htail : (∑' k, ⟪Q (T x) (k + 2), T y (k + 2)⟫_𝕜) = ∑' k, ⟪Q x (k + 1), y (k + 1)⟫_𝕜 :=
      tsum_congr fun k ↦ by simp [Q, T]
    rw [h0, zero_add, h1, htail]
  have hΔ_le_Q : Δ ≤ Q := by
    change coordZeroProjLp 𝕜 ≤ perturbedShiftQOpLp 𝕜
    rw [coordZeroProjLp, perturbedShiftQOpLp, lp.diagonalCLM_le_diagonalCLM_iff]
    intro n
    rcases n with _ | k
    · simp
    · simp [RCLike.ofReal_nonneg]
  have hQ_le_M : Q ≤ ((‖Δ‖ : ℝ) : 𝕜) • (1 : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
    change perturbedShiftQOpLp 𝕜 ≤
      ((‖Δ‖ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)
    rw [hΔ_norm, RCLike.ofReal_one, one_smul, ← lp.diagonalCLM_one (p := 2),
      perturbedShiftQOpLp, lp.diagonalCLM_le_diagonalCLM_iff]
    intro n
    rcases n with _ | k
    · simp
    · simp only [lp.ofAntitone_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        FunLike.coe_one, Pi.one_apply, NNReal.coe_inv, NNReal.coe_ofNat]
      simpa [sub_nonneg] using (RCLike.ofReal_le_ofReal (K := 𝕜)).mpr (by norm_num : (2⁻¹ : ℝ) ≤ 1)
  exact ⟨hT_exp, hT_not_iso, hΔ_nonneg, hΔ_ne, hΔ_conj, ⟨hQ_nonneg, hQ_conj⟩, hΔ_le_Q, hQ_le_M⟩

/-- **Finite-dimensional sharpness witness on `EuclideanSpace 𝕜 (Fin 2)`.** The operator
`((2 : ℝ) : 𝕜) • 1` is expansive, yet every `Q` for which it is a `Q`-isometry vanishes. -/
theorem eq_zero_of_isQIsometry_two_smul_one {𝕜 : Type*} [RCLike 𝕜]
    {Q : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)}
    (hQ : (((2 : ℝ) : 𝕜) • (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜]
      EuclideanSpace 𝕜 (Fin 2))).IsQIsometry Q) :
    Q = 0 := by
  have hadj : (((2 : ℝ) : 𝕜) • (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜]
      EuclideanSpace 𝕜 (Fin 2)))† = ((2 : ℝ) : 𝕜) • 1 := by
    rw [← star_eq_adjoint, star_smul, star_eq_adjoint, adjoint_one, RCLike.star_def,
      RCLike.conj_ofReal]
  have heq := hQ.adjoint_conj_eq
  rw [hadj] at heq
  have h4Q : (4 : 𝕜) • Q = Q := by
    calc (4 : 𝕜) • Q
        = (((2 : ℝ) : 𝕜) • (1 : _ →L[𝕜] _)) ∘L Q ∘L (((2 : ℝ) : 𝕜) • (1 : _ →L[𝕜] _)) := by
            refine ContinuousLinearMap.ext fun x ↦ ?_
            simp only [comp_apply, smul_apply, one_apply_eq_self, map_smul, smul_smul,
              RCLike.ofReal_ofNat]
            congr 1
            norm_num
      _ = Q := heq
  have h3Q : (3 : 𝕜) • Q = 0 := by
    have hsub : (4 : 𝕜) • Q - (1 : 𝕜) • Q = Q - Q := by rw [h4Q, one_smul]
    rw [← sub_smul, sub_self] at hsub
    simpa only [show (4 : 𝕜) - 1 = 3 by norm_num] using hsub
  have h3ne : (3 : 𝕜) ≠ 0 := by norm_num
  calc Q = (3 : 𝕜)⁻¹ • ((3 : 𝕜) • Q) := by rw [smul_smul, inv_mul_cancel₀ h3ne, one_smul]
    _ = 0 := by rw [h3Q, smul_zero]

/-- **Sharpness of `T† ∘L Δ ∘L T ≤ Δ` on `EuclideanSpace 𝕜 (Fin 2)`.** The operator
`T = ((2 : ℝ) : 𝕜) • 1` is expansive (`∀ x, ‖x‖ ≤ ‖T x‖`), yet there is no nonzero `Q` with
`T.IsQIsometry Q` (in particular, no `Q ≥ Δ` for any `Δ ≥ 0`, `Δ ≠ 0`). -/
theorem exists_no_nonzero_qIsometry_two_smul_one {𝕜 : Type*} [RCLike 𝕜] :
    let T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := ((2 : ℝ) : 𝕜) • 1
    (∀ x, ‖x‖ ≤ ‖T x‖) ∧ ∀ Q, T.IsQIsometry Q → Q = 0 := by
  let T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := ((2 : ℝ) : 𝕜) • 1
  refine ⟨fun x ↦ ?_, fun Q hQ ↦ eq_zero_of_isQIsometry_two_smul_one hQ⟩
  rw [smul_apply, one_apply_eq_self, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
  linarith [norm_nonneg x]

end Witnesses

end ContinuousLinearMap
