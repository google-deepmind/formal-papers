/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PositiveDeterminant
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Linear Perturbation Invertibility, `GL(n)^+` Factorization, and Rank-One Perturbations

This module develops quantitative linear perturbation theory across Banach algebras, continuous
linear maps on Banach spaces, real square matrices with the Euclidean `ℓ₂` operator and Frobenius
norms, and rank-one updates:

1. **Neumann-series invertibility and norm bounds**: unit-ball perturbation criteria in complete
   normed rings (`NormedRing.isUnit_of_norm_sub_lt`,
   `NormedRing.isUnit_and_norm_inverse_le_of_norm_sub_lt`), operator-norm invertibility and
   inverse-norm bounds on Banach spaces
   (`ContinuousLinearMap.isInvertible_and_norm_inverse_le_of_norm_sub_lt`,
   `ContinuousLinearEquiv.norm_symm_le_of_norm_sub_lt`), and real matrix invertibility and
   positive-determinant preservation (`Matrix.det_ne_zero_of_norm_toEuclideanCLM_sub_lt`,
   `Matrix.det_pos_of_norm_toEuclideanCLM_sub_lt`), with sharp boundary counterexamples.
2. **`GL(n)^+` small-perturbation factorization**: factoring every positive-determinant real
   matrix (`Matrix.exists_list_prod_eq_of_det_pos`) and every orientation-preserving continuous
   linear automorphism of `EuclideanSpace ℝ ι`
   (`ContinuousLinearEquiv.exists_list_prod_eq_of_det_pos`) into finitely many
   positive-determinant factors arbitrarily close to the identity.
3. **Matrix norm comparisons, determinant Lipschitz bounds, and rank-one perturbations**: comparison
   between the Euclidean `ℓ₂` operator norm, Frobenius norm, and entrywise absolute values; local
   Lipschitz bounds for the matrix determinant; and exact operator norms, determinants, and
   Sherman–Morrison invertibility for rank-one perturbations `id + smulRight (innerSL v) u` and
   `1 + vecMulVec u v`.

## Main declarations

- `NormedRing.isUnit_of_norm_sub_lt`, `NormedRing.isUnit_and_norm_inverse_le_of_norm_sub_lt`,
  `NormedRing.isUnit_and_norm_inverse_le_of_norm_one_sub_lt`,
  `NormedRing.not_isUnit_zero_and_norm_sub_eq_inv_norm_inv`.
- `ContinuousLinearMap.isInvertible_and_norm_inverse_le_of_norm_sub_lt`,
  `ContinuousLinearMap.exists_equiv_norm_symm_le_of_norm_sub_lt`,
  `ContinuousLinearEquiv.norm_symm_le_of_norm_sub_lt`,
  `ContinuousLinearMap.not_isInvertible_zero_and_norm_sub_eq_inv_norm_inv`.
- `Matrix.norm_toEuclideanCLM_le_sqrt_sum_sq`, `Matrix.norm_toEuclideanCLM_real_le_sqrt_sum_sq`,
  `Matrix.norm_apply_le_norm_toEuclideanCLM`, `Matrix.abs_apply_le_norm_toEuclideanCLM`,
  `Matrix.sqrt_sum_sq_le_sqrt_card_mul_norm_toEuclideanCLM`,
  `Matrix.abs_det_le_factorial_mul_pow_norm_toEuclideanCLM`,
  `Matrix.abs_det_sub_det_le_of_norm_toEuclideanCLM_le`,
  `Matrix.lipschitzOnWith_det_closedBall_l2Op`.
- `Matrix.det_ne_zero_of_norm_toEuclideanCLM_sub_lt`,
  `Matrix.norm_toEuclideanCLM_inv_le_of_norm_toEuclideanCLM_sub_lt`,
  `Matrix.det_pos_of_norm_toEuclideanCLM_sub_lt`,
  `Matrix.det_zero_and_norm_toEuclideanCLM_sub_eq_inv_norm_inv`.
- `Matrix.exists_list_prod_eq_of_det_pos`,
  `ContinuousLinearEquiv.exists_list_prod_eq_of_det_pos`.
- `ContinuousLinearMap.norm_smulRight_innerSL`,
  `ContinuousLinearMap.det_id_add_smulRight_innerSL`,
  `ContinuousLinearMap.det_id_add_smulRight_innerSL_real`,
  `ContinuousLinearMap.isInvertible_id_add_smulRight_innerSL`,
  `Matrix.toEuclideanCLM_vecMulVec`, `Matrix.norm_toEuclideanCLM_vecMulVec`,
  `Matrix.sqrt_sum_sq_vecMulVec`, `Matrix.det_one_add_vecMulVec`,
  `Matrix.det_one_add_vecMulVec_real`.

## References

* Paweł Goldstein, Zofia Grochulska, Piotr Hajłasz, *Constructing diffeomorphisms and
  homeomorphisms with prescribed derivative*, arXiv:2312.13078 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Banach-Algebra Neumann-Series Invertibility -/

namespace NormedRing

/-- In a complete normed ring, any element `b` within distance `‖u⁻¹‖⁻¹` of a unit `u` is
itself a unit. -/
theorem isUnit_of_norm_sub_lt {R : Type*} [NormedRing R] [CompleteSpace R]
    (u : Rˣ) {b : R} (h : ‖(u : R) - b‖ < ‖((u⁻¹ : Rˣ) : R)‖⁻¹) : IsUnit b :=
  (u.ofNearby b (by rwa [norm_sub_rev])).isUnit

/-- In a complete normed ring, any element `b` within distance `‖u⁻¹‖⁻¹` of a unit `u` is
a unit and satisfies `‖Ring.inverse b‖ ≤ (‖u⁻¹‖⁻¹ - ‖u - b‖)⁻¹`. -/
theorem isUnit_and_norm_inverse_le_of_norm_sub_lt {R : Type*} [NormedRing R] [CompleteSpace R]
    (u : Rˣ) {b : R} (h : ‖(u : R) - b‖ < ‖((u⁻¹ : Rˣ) : R)‖⁻¹) :
    IsUnit b ∧ ‖Ring.inverse b‖ ≤ (‖((u⁻¹ : Rˣ) : R)‖⁻¹ - ‖(u : R) - b‖)⁻¹ := by
  have hunit : IsUnit b := isUnit_of_norm_sub_lt u h
  refine ⟨hunit, ?_⟩
  obtain ⟨v, rfl⟩ := hunit
  rw [Ring.inverse_unit]
  have hpos_inv_norm_inv : 0 < ‖((u⁻¹ : Rˣ) : R)‖⁻¹ := (norm_nonneg _).trans_lt h
  have hpos_norm_uinv : 0 < ‖((u⁻¹ : Rˣ) : R)‖ := inv_pos.mp hpos_inv_norm_inv
  have hmul : ‖(u : R) - v‖ * ‖((u⁻¹ : Rˣ) : R)‖ < 1 :=
    (mul_lt_mul_of_pos_right h hpos_norm_uinv).trans_eq (inv_mul_cancel₀ hpos_norm_uinv.ne')
  have hsub_pos : 0 < 1 - ‖(u : R) - v‖ * ‖((u⁻¹ : Rˣ) : R)‖ := sub_pos.mpr hmul
  have hid : ((v⁻¹ : Rˣ) : R) - ((u⁻¹ : Rˣ) : R) =
      ((v⁻¹ : Rˣ) : R) * ((u : R) - v) * ((u⁻¹ : Rˣ) : R) := by
    rw [mul_sub, sub_mul, mul_assoc, Units.mul_inv, mul_one, Units.inv_mul, one_mul]
  have htri : ‖((v⁻¹ : Rˣ) : R)‖ ≤
      ‖((u⁻¹ : Rˣ) : R)‖ + ‖((v⁻¹ : Rˣ) : R)‖ * ‖(u : R) - v‖ * ‖((u⁻¹ : Rˣ) : R)‖ := by
    calc
      ‖((v⁻¹ : Rˣ) : R)‖ = ‖((u⁻¹ : Rˣ) : R) + (((v⁻¹ : Rˣ) : R) - ((u⁻¹ : Rˣ) : R))‖ := by
        simp
      _ ≤ ‖((u⁻¹ : Rˣ) : R)‖ + ‖((v⁻¹ : Rˣ) : R) - ((u⁻¹ : Rˣ) : R)‖ := norm_add_le _ _
      _ = ‖((u⁻¹ : Rˣ) : R)‖ + ‖((v⁻¹ : Rˣ) : R) * ((u : R) - v) * ((u⁻¹ : Rˣ) : R)‖ := by
        rw [hid]
      _ ≤ ‖((u⁻¹ : Rˣ) : R)‖ + ‖((v⁻¹ : Rˣ) : R) * ((u : R) - v)‖ * ‖((u⁻¹ : Rˣ) : R)‖ :=
        add_le_add_right (norm_mul_le _ _) _
      _ ≤ ‖((u⁻¹ : Rˣ) : R)‖ + ‖((v⁻¹ : Rˣ) : R)‖ * ‖(u : R) - v‖ * ‖((u⁻¹ : Rˣ) : R)‖ := by
        gcongr; exact norm_mul_le _ _
  have hle_div : ‖((v⁻¹ : Rˣ) : R)‖ ≤
      ‖((u⁻¹ : Rˣ) : R)‖ / (1 - ‖(u : R) - v‖ * ‖((u⁻¹ : Rˣ) : R)‖) := by
    rw [le_div_iff₀ hsub_pos]
    linarith
  refine hle_div.trans_eq ?_
  have hden : ‖((u⁻¹ : Rˣ) : R)‖⁻¹ - ‖(u : R) - v‖ ≠ 0 := (sub_pos.mpr h).ne'
  field_simp [hpos_norm_uinv.ne', hden]

/-- Specialization of `NormedRing.isUnit_and_norm_inverse_le_of_norm_sub_lt` around `1`:
if `‖1 - b‖ < 1` in a complete normed ring with `‖1‖ = 1`, then `IsUnit b` and
`‖Ring.inverse b‖ ≤ (1 - ‖1 - b‖)⁻¹`. -/
theorem isUnit_and_norm_inverse_le_of_norm_one_sub_lt {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormOneClass R] {b : R} (h : ‖(1 : R) - b‖ < 1) :
    IsUnit b ∧ ‖Ring.inverse b‖ ≤ (1 - ‖(1 : R) - b‖)⁻¹ := by
  simpa using isUnit_and_norm_inverse_le_of_norm_sub_lt (1 : Rˣ) (b := b) (by simpa using h)

/-- Sharp boundary witness for Neumann-series invertibility in a nontrivial normed ring with
`‖1‖ = 1`: taking `u = 1` and `b = 0` gives `‖(u : R) - b‖ = ‖(u⁻¹ : R)‖⁻¹` while `¬ IsUnit 0`. -/
theorem not_isUnit_zero_and_norm_sub_eq_inv_norm_inv {R : Type*} [NormedRing R] [NormOneClass R]
    [Nontrivial R] :
    ‖((1 : Rˣ) : R) - 0‖ = ‖(((1 : Rˣ)⁻¹ : Rˣ) : R)‖⁻¹ ∧ ¬ IsUnit (0 : R) := by
  refine ⟨?_, not_isUnit_zero⟩
  simp

end NormedRing

/-! ### Continuous Linear Map Perturbation Invertibility -/

section ContinuousLinearMapPerturbation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map `T : E →L[𝕜] F` on a Banach space `E` satisfying
`‖L - T‖ < ‖L.symm‖⁻¹` for a continuous linear equivalence `L : E ≃L[𝕜] F` is invertible, and
its inverse obeys `‖T.inverse‖ ≤ (‖L.symm‖⁻¹ - ‖L - T‖)⁻¹`. -/
theorem ContinuousLinearMap.isInvertible_and_norm_inverse_le_of_norm_sub_lt [CompleteSpace E]
    (L : E ≃L[𝕜] F) {T : E →L[𝕜] F}
    (h : ‖(L : E →L[𝕜] F) - T‖ < ‖(L.symm : F →L[𝕜] E)‖⁻¹) :
    T.IsInvertible ∧
      ‖T.inverse‖ ≤ (‖(L.symm : F →L[𝕜] E)‖⁻¹ - ‖(L : E →L[𝕜] F) - T‖)⁻¹ := by
  have hpos_inv : 0 < ‖(L.symm : F →L[𝕜] E)‖⁻¹ := (norm_nonneg _).trans_lt h
  have hpos : 0 < ‖(L.symm : F →L[𝕜] E)‖ := inv_pos.mp hpos_inv
  have hnn : ‖T - (L : E →L[𝕜] F)‖₊ < ‖(L.symm : F →L[𝕜] E)‖₊⁻¹ := by
    rw [← NNReal.coe_lt_coe]
    simpa only [NNReal.coe_inv, coe_nnNorm, norm_sub_rev] using h
  have hinv : T.IsInvertible := ContinuousLinearMap.isInvertible_of_norm_sub_lt L hnn
  have hmul : ‖(L.symm : F →L[𝕜] E)‖ * ‖T - (L : E →L[𝕜] F)‖ < 1 := by
    rw [norm_sub_rev]
    exact (mul_lt_mul_of_pos_left h hpos).trans_eq (mul_inv_cancel₀ hpos.ne')
  have hbound := ContinuousLinearMap.IsInvertible.norm_inverse_le_of_mul_norm_sub_lt
    (ContinuousLinearMap.isInvertible_equiv (f := L))
    (M := ‖(L.symm : F →L[𝕜] E)‖) (by simp) hmul
  refine ⟨hinv, hbound.trans_eq ?_⟩
  rw [norm_sub_rev]
  have hden : ‖(L.symm : F →L[𝕜] E)‖⁻¹ - ‖(L : E →L[𝕜] F) - T‖ ≠ 0 := (sub_pos.mpr h).ne'
  field_simp [hpos.ne', hden]

/-- Witness form of `ContinuousLinearMap.isInvertible_and_norm_inverse_le_of_norm_sub_lt`:
produces `M : E ≃L[𝕜] F` with `(M : E →L[𝕜] F) = T` and
`‖(M.symm : F →L[𝕜] E)‖ ≤ (‖(L.symm : F →L[𝕜] E)‖⁻¹ - ‖(L : E →L[𝕜] F) - T‖)⁻¹`. -/
theorem ContinuousLinearMap.exists_equiv_norm_symm_le_of_norm_sub_lt [CompleteSpace E]
    (L : E ≃L[𝕜] F) {T : E →L[𝕜] F}
    (h : ‖(L : E →L[𝕜] F) - T‖ < ‖(L.symm : F →L[𝕜] E)‖⁻¹) :
    ∃ M : E ≃L[𝕜] F, (M : E →L[𝕜] F) = T ∧
      ‖(M.symm : F →L[𝕜] E)‖ ≤ (‖(L.symm : F →L[𝕜] E)‖⁻¹ - ‖(L : E →L[𝕜] F) - T‖)⁻¹ := by
  obtain ⟨⟨M, hM⟩, hbound⟩ :=
    ContinuousLinearMap.isInvertible_and_norm_inverse_le_of_norm_sub_lt L h
  refine ⟨M, hM, ?_⟩
  simpa [← hM] using hbound

/-- Operator-norm bound on the inverse `M.symm` of any equivalence `M : E ≃L[𝕜] F` satisfying
`‖L - M‖ < ‖L.symm‖⁻¹`, without requiring completeness. -/
theorem ContinuousLinearEquiv.norm_symm_le_of_norm_sub_lt
    (L M : E ≃L[𝕜] F)
    (h : ‖(L : E →L[𝕜] F) - (M : E →L[𝕜] F)‖ < ‖(L.symm : F →L[𝕜] E)‖⁻¹) :
    ‖(M.symm : F →L[𝕜] E)‖ ≤
      (‖(L.symm : F →L[𝕜] E)‖⁻¹ - ‖(L : E →L[𝕜] F) - (M : E →L[𝕜] F)‖)⁻¹ := by
  have hpos_inv : 0 < ‖(L.symm : F →L[𝕜] E)‖⁻¹ := (norm_nonneg _).trans_lt h
  have hpos : 0 < ‖(L.symm : F →L[𝕜] E)‖ := inv_pos.mp hpos_inv
  have hmul : ‖(L.symm : F →L[𝕜] E)‖ * ‖(L : E →L[𝕜] F) - (M : E →L[𝕜] F)‖ < 1 :=
    (mul_lt_mul_of_pos_left h hpos).trans_eq (mul_inv_cancel₀ hpos.ne')
  have hsub_pos : 0 < 1 - ‖(L.symm : F →L[𝕜] E)‖ * ‖(L : E →L[𝕜] F) - (M : E →L[𝕜] F)‖ :=
    sub_pos.mpr hmul
  have hid : (M.symm : F →L[𝕜] E) - (L.symm : F →L[𝕜] E) =
      (L.symm : F →L[𝕜] E).comp (((L : E →L[𝕜] F) - (M : E →L[𝕜] F)).comp
        (M.symm : F →L[𝕜] E)) := by
    ext y
    simp
  have htri : ‖(M.symm : F →L[𝕜] E)‖ ≤ ‖(L.symm : F →L[𝕜] E)‖ +
      ‖(L.symm : F →L[𝕜] E)‖ * ‖(L : E →L[𝕜] F) - (M : E →L[𝕜] F)‖ *
        ‖(M.symm : F →L[𝕜] E)‖ := by
    calc
      ‖(M.symm : F →L[𝕜] E)‖
          = ‖(L.symm : F →L[𝕜] E) + ((M.symm : F →L[𝕜] E) - (L.symm : F →L[𝕜] E))‖ := by
        simp
      _ ≤ ‖(L.symm : F →L[𝕜] E)‖ + ‖(M.symm : F →L[𝕜] E) - (L.symm : F →L[𝕜] E)‖ :=
        norm_add_le _ _
      _ = ‖(L.symm : F →L[𝕜] E)‖ +
          ‖(L.symm : F →L[𝕜] E).comp (((L : E →L[𝕜] F) - (M : E →L[𝕜] F)).comp
            (M.symm : F →L[𝕜] E))‖ := by rw [hid]
      _ ≤ ‖(L.symm : F →L[𝕜] E)‖ +
          ‖(L.symm : F →L[𝕜] E)‖ *
            ‖((L : E →L[𝕜] F) - (M : E →L[𝕜] F)).comp (M.symm : F →L[𝕜] E)‖ :=
        add_le_add_right (ContinuousLinearMap.opNorm_comp_le _ _) _
      _ ≤ ‖(L.symm : F →L[𝕜] E)‖ +
          ‖(L.symm : F →L[𝕜] E)‖ *
            (‖(L : E →L[𝕜] F) - (M : E →L[𝕜] F)‖ * ‖(M.symm : F →L[𝕜] E)‖) := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(L.symm : F →L[𝕜] E)‖ +
          ‖(L.symm : F →L[𝕜] E)‖ * ‖(L : E →L[𝕜] F) - (M : E →L[𝕜] F)‖ *
            ‖(M.symm : F →L[𝕜] E)‖ := by
        ring
  have hle_div : ‖(M.symm : F →L[𝕜] E)‖ ≤
      ‖(L.symm : F →L[𝕜] E)‖ /
        (1 - ‖(L.symm : F →L[𝕜] E)‖ * ‖(L : E →L[𝕜] F) - (M : E →L[𝕜] F)‖) := by
    rw [le_div_iff₀ hsub_pos]
    linarith
  refine hle_div.trans_eq ?_
  have hden : ‖(L.symm : F →L[𝕜] E)‖⁻¹ - ‖(L : E →L[𝕜] F) - (M : E →L[𝕜] F)‖ ≠ 0 :=
    (sub_pos.mpr h).ne'
  field_simp [hpos.ne', hden]

/-- Sharp boundary witness on a nontrivial normed space: taking `L = ContinuousLinearEquiv.refl 𝕜 E`
and `T = 0` achieves `‖L - T‖ = ‖L.symm‖⁻¹` while `¬ T.IsInvertible`. -/
theorem ContinuousLinearMap.not_isInvertible_zero_and_norm_sub_eq_inv_norm_inv [Nontrivial E] :
    ‖((ContinuousLinearEquiv.refl 𝕜 E : E ≃L[𝕜] E) : E →L[𝕜] E) - 0‖ =
      ‖((ContinuousLinearEquiv.refl 𝕜 E : E ≃L[𝕜] E).symm : E →L[𝕜] E)‖⁻¹ ∧
      ¬ (0 : E →L[𝕜] E).IsInvertible := by
  refine ⟨?_, ?_⟩
  · simp [ContinuousLinearMap.norm_id]
  · rw [ContinuousLinearMap.isInvertible_zero_iff]
    exact fun h ↦ not_subsingleton E h.1

end ContinuousLinearMapPerturbation

/-! ### Matrix Norm Comparisons and Determinant Lipschitz Bounds -/

namespace Matrix

section NormComparisons

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The Euclidean `ℓ₂` operator norm of `M.toEuclideanCLM` is bounded above by the Frobenius norm
`√(∑ i, ∑ j, ‖M i j‖ ^ 2)`. -/
theorem norm_toEuclideanCLM_le_sqrt_sum_sq (M : Matrix ι ι 𝕜) :
    ‖toEuclideanCLM (𝕜 := 𝕜) M‖ ≤ √(∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [toEuclideanCLM_apply_apply]
  calc
    ‖∑ j : ι, M i j * x j‖ ^ 2 ≤ (∑ j : ι, ‖M i j‖ * ‖x j‖) ^ 2 := by
      gcongr
      simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset ι) fun j ↦ M i j * x j
    _ ≤ (∑ j : ι, ‖M i j‖ ^ 2) * ∑ j : ι, ‖x j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖x j‖)

/-- Real specialization of `Matrix.norm_toEuclideanCLM_le_sqrt_sum_sq`. -/
theorem norm_toEuclideanCLM_real_le_sqrt_sum_sq (M : Matrix ι ι ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) M‖ ≤ √(∑ i : ι, ∑ j : ι, M i j ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using norm_toEuclideanCLM_le_sqrt_sum_sq M

/-- Every matrix entry is bounded in norm by `‖M.toEuclideanCLM‖`. -/
theorem norm_apply_le_norm_toEuclideanCLM (M : Matrix ι ι 𝕜) (i j : ι) :
    ‖M i j‖ ≤ ‖toEuclideanCLM (𝕜 := 𝕜) M‖ := by
  let _ := instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := 𝕜)
  simpa only [l2_opNorm_toEuclideanCLM] using norm_apply_le_l2_opNorm M i j

/-- Over `ℝ`, every matrix entry satisfies `|M i j| ≤ ‖M.toEuclideanCLM‖`. -/
theorem abs_apply_le_norm_toEuclideanCLM (M : Matrix ι ι ℝ) (i j : ι) :
    |M i j| ≤ ‖toEuclideanCLM (𝕜 := ℝ) M‖ := by
  simpa only [Real.norm_eq_abs] using norm_apply_le_norm_toEuclideanCLM M i j

/-- Reverse Frobenius-to-operator comparison:
`√(∑ i, ∑ j, M i j ^ 2) ≤ √(card ι) * ‖M.toEuclideanCLM‖`. -/
theorem sqrt_sum_sq_le_sqrt_card_mul_norm_toEuclideanCLM (M : Matrix ι ι ℝ) :
    √(∑ i : ι, ∑ j : ι, M i j ^ 2) ≤ √(Fintype.card ι : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) M‖ := by
  have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : ι, M i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hsum_nn, Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_comm]
  calc
    ∑ j : ι, ∑ i : ι, M i j ^ 2
        = ∑ j : ι, ‖toEuclideanCLM (𝕜 := ℝ) M (PiLp.single 2 j (1 : ℝ))‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, toEuclideanCLM_apply_apply]
        simp [PiLp.single_apply]
    _ ≤ ∑ _j : ι, ‖toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        have hle := (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (PiLp.single 2 j (1 : ℝ))
        simpa [PiLp.norm_single] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (Fintype.card ι : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end NormComparisons

section DetLipschitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma abs_finset_prod_sub_finset_prod_le {α : Type*} (s : Finset α) (a b : α → ℝ)
    {R : ℝ} (ha : ∀ x ∈ s, |a x| ≤ R) (hb : ∀ x ∈ s, |b x| ≤ R) :
    |∏ x ∈ s, a x - ∏ x ∈ s, b x| ≤
      ∑ x ∈ s, |a x - b x| * R ^ (s.card - 1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have ha_s : ∀ y ∈ s, |a y| ≤ R := fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)
    have hb_s : ∀ y ∈ s, |b y| ≤ R := fun y hy ↦ hb y (Finset.mem_insert_of_mem hy)
    have hprod_b : |∏ y ∈ s, b y| ≤ R ^ s.card := by
      rw [Finset.abs_prod]
      calc
        ∏ y ∈ s, |b y| ≤ ∏ _y ∈ s, R :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun y hy ↦ hb_s y hy)
        _ = R ^ s.card := by simp
    have hsplit : a x * (∏ y ∈ s, a y) - b x * (∏ y ∈ s, b y) =
        (a x - b x) * (∏ y ∈ s, b y) + a x * (∏ y ∈ s, a y - ∏ y ∈ s, b y) := by ring
    rw [Finset.prod_insert hx, Finset.prod_insert hx, hsplit, Finset.sum_insert hx,
      Finset.card_insert_of_notMem hx, Nat.add_sub_cancel]
    have h1 : |(a x - b x) * (∏ y ∈ s, b y)| ≤ |a x - b x| * R ^ s.card := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hprod_b (abs_nonneg _)
    have h2 : |a x * (∏ y ∈ s, a y - ∏ y ∈ s, b y)| ≤
        R * ∑ y ∈ s, |a y - b y| * R ^ (s.card - 1) := by
      rw [abs_mul]
      exact mul_le_mul (ha x (Finset.mem_insert_self x s)) (ih ha_s hb_s) (abs_nonneg _)
        ((abs_nonneg _).trans (ha x (Finset.mem_insert_self x s)))
    calc
      |(a x - b x) * (∏ y ∈ s, b y) + a x * (∏ y ∈ s, a y - ∏ y ∈ s, b y)|
          ≤ |(a x - b x) * (∏ y ∈ s, b y)| + |a x * (∏ y ∈ s, a y - ∏ y ∈ s, b y)| :=
        abs_add_le _ _
      _ ≤ |a x - b x| * R ^ s.card + R * ∑ y ∈ s, |a y - b y| * R ^ (s.card - 1) :=
        add_le_add h1 h2
      _ = |a x - b x| * R ^ s.card + ∑ y ∈ s, |a y - b y| * R ^ s.card := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨y, hy⟩
        have hsucc : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hpos
        calc
          R * (|a y - b y| * R ^ (s.card - 1)) = |a y - b y| * (R ^ (s.card - 1) * R) := by
            ring
          _ = |a y - b y| * R ^ (s.card - 1 + 1) := by rw [← pow_succ]
          _ = |a y - b y| * R ^ s.card := by rw [hsucc]

/-- Determinant bound in terms of the Euclidean `ℓ₂` operator norm:
`|M.det| ≤ (card ι)! * ‖M.toEuclideanCLM‖ ^ card ι`. -/
theorem abs_det_le_factorial_mul_pow_norm_toEuclideanCLM (M : Matrix ι ι ℝ) :
    |M.det| ≤ (Fintype.card ι).factorial * ‖toEuclideanCLM (𝕜 := ℝ) M‖ ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i : ι, |M (σ i) i| := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ _i : ι, ‖toEuclideanCLM (𝕜 := ℝ) M‖ :=
      Finset.sum_le_sum fun σ _ ↦
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          (fun i _ ↦ abs_apply_le_norm_toEuclideanCLM M (σ i) i)
    _ = (Fintype.card ι).factorial * ‖toEuclideanCLM (𝕜 := ℝ) M‖ ^ Fintype.card ι := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_perm]

/-- Local Lipschitz bound for the determinant on operator-norm balls: if `‖A.toEuclideanCLM‖ ≤ R`
and `‖B.toEuclideanCLM‖ ≤ R`, then
`|A.det - B.det| ≤ (card ι)! * (card ι) * R ^ (card ι - 1) * ‖(A - B).toEuclideanCLM‖`. -/
theorem abs_det_sub_det_le_of_norm_toEuclideanCLM_le {A B : Matrix ι ι ℝ} {R : ℝ}
    (hA : ‖toEuclideanCLM (𝕜 := ℝ) A‖ ≤ R) (hB : ‖toEuclideanCLM (𝕜 := ℝ) B‖ ≤ R) :
    |A.det - B.det| ≤
      (Fintype.card ι).factorial * (Fintype.card ι : ℝ) * R ^ (Fintype.card ι - 1) *
        ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hA
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  calc
    |∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A (σ i) i -
          (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, B (σ i) i)|
        ≤ ∑ σ : Equiv.Perm ι,
          |(Equiv.Perm.sign σ : ℝ) * (∏ i : ι, A (σ i) i - ∏ i : ι, B (σ i) i)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_sub]
    _ = ∑ σ : Equiv.Perm ι, |∏ i : ι, A (σ i) i - ∏ i : ι, B (σ i) i| := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, hsign, one_mul]
    _ ≤ ∑ σ : Equiv.Perm ι,
          ∑ i : ι, |A (σ i) i - B (σ i) i| * R ^ (Fintype.card ι - 1) := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      simpa only [Finset.card_univ] using
        abs_finset_prod_sub_finset_prod_le Finset.univ (fun i ↦ A (σ i) i) (fun i ↦ B (σ i) i)
          (fun i _ ↦ (abs_apply_le_norm_toEuclideanCLM A (σ i) i).trans hA)
          (fun i _ ↦ (abs_apply_le_norm_toEuclideanCLM B (σ i) i).trans hB)
    _ ≤ ∑ _σ : Equiv.Perm ι,
          ∑ _i : ι, ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖ * R ^ (Fintype.card ι - 1) := by
      refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR _)
      simpa only [Matrix.sub_apply] using abs_apply_le_norm_toEuclideanCLM (A - B) (σ i) i
    _ = (Fintype.card ι).factorial * (Fintype.card ι : ℝ) * R ^ (Fintype.card ι - 1) *
          ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
      ring

open scoped Matrix.Norms.L2Operator in
/-- On every closed `ℓ₂` operator-norm ball `Metric.closedBall (0 : Matrix ι ι ℝ) R`, the
determinant is Lipschitz continuous. -/
theorem lipschitzOnWith_det_closedBall_l2Op {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith
      ((((Fintype.card ι).factorial * Fintype.card ι : ℕ) : NNReal) *
        (Real.toNNReal R) ^ (Fintype.card ι - 1))
      (det : Matrix ι ι ℝ → ℝ) (Metric.closedBall (0 : Matrix ι ι ℝ) R) := by
  intro A hA B hB
  rw [Metric.mem_closedBall, dist_zero_right, ← l2_opNorm_toEuclideanCLM] at hA hB
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← l2_opNorm_toEuclideanCLM]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  rw [Real.coe_toNNReal R hR]
  have hbound := abs_det_sub_det_le_of_norm_toEuclideanCLM_le hA hB
  simpa only [mul_assoc] using hbound

end DetLipschitz

/-! ### Real Matrix Neumann-Series Invertibility and Positive Determinant Stability -/

section MatrixNeumann

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A.det ≠ 0` and `‖(A - B).toEuclideanCLM‖ < ‖A⁻¹.toEuclideanCLM‖⁻¹`, then `B.det ≠ 0`. -/
theorem det_ne_zero_of_norm_toEuclideanCLM_sub_lt {A B : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (h : ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖ < ‖toEuclideanCLM (𝕜 := ℝ) A⁻¹‖⁻¹) :
    B.det ≠ 0 := by
  let L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanCLE hA
  have hL : (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) = toEuclideanCLM (𝕜 := ℝ) A := by
    simp [L]
  have hLsymm :
      (L.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) = toEuclideanCLM (𝕜 := ℝ) A⁻¹ := by
    ext x
    simp [L]
  have hsub : ‖(L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) - toEuclideanCLM (𝕜 := ℝ) B‖ <
      ‖(L.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖⁻¹ := by
    rw [hL, hLsymm, ← map_sub]
    exact h
  obtain ⟨⟨M, hM⟩, -⟩ :=
    ContinuousLinearMap.isInvertible_and_norm_inverse_le_of_norm_sub_lt L hsub
  have hdetM : (toEuclideanCLM (𝕜 := ℝ) B).det ≠ 0 := by
    rw [← hM]
    change LinearMap.det (M : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≠ 0
    exact M.toLinearEquiv.isUnit_det'.ne_zero
  simpa only [det_toEuclideanCLM] using hdetM

/-- Under `A.det ≠ 0` and `‖(A - B).toEuclideanCLM‖ < ‖A⁻¹.toEuclideanCLM‖⁻¹`, the inverse matrix
obeys `‖B⁻¹.toEuclideanCLM‖ ≤ (‖A⁻¹.toEuclideanCLM‖⁻¹ - ‖(A - B).toEuclideanCLM‖)⁻¹`. -/
theorem norm_toEuclideanCLM_inv_le_of_norm_toEuclideanCLM_sub_lt {A B : Matrix ι ι ℝ}
    (hA : A.det ≠ 0)
    (h : ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖ < ‖toEuclideanCLM (𝕜 := ℝ) A⁻¹‖⁻¹) :
    ‖toEuclideanCLM (𝕜 := ℝ) B⁻¹‖ ≤
      (‖toEuclideanCLM (𝕜 := ℝ) A⁻¹‖⁻¹ - ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖)⁻¹ := by
  have hB : B.det ≠ 0 := det_ne_zero_of_norm_toEuclideanCLM_sub_lt hA h
  let L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanCLE hA
  let M : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι := B.toEuclideanCLE hB
  have hL : (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) = toEuclideanCLM (𝕜 := ℝ) A := by
    simp [L]
  have hM : (M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) = toEuclideanCLM (𝕜 := ℝ) B := by
    simp [M]
  have hLsymm :
      (L.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) = toEuclideanCLM (𝕜 := ℝ) A⁻¹ := by
    ext x; simp [L]
  have hMsymm :
      (M.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) = toEuclideanCLM (𝕜 := ℝ) B⁻¹ := by
    ext x; simp [M]
  have hbound := ContinuousLinearEquiv.norm_symm_le_of_norm_sub_lt L M (by
    rw [hL, hM, hLsymm, ← map_sub]
    exact h)
  simpa only [hL, hM, hLsymm, hMsymm, ← map_sub] using hbound

/-- Small perturbations preserve positive determinants: if `0 < A.det` and
`‖(A - B).toEuclideanCLM‖ < ‖A⁻¹.toEuclideanCLM‖⁻¹`, then `0 < B.det`. -/
theorem det_pos_of_norm_toEuclideanCLM_sub_lt {A B : Matrix ι ι ℝ} (hA : 0 < A.det)
    (h : ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖ < ‖toEuclideanCLM (𝕜 := ℝ) A⁻¹‖⁻¹) :
    0 < B.det := by
  have hB_ne : B.det ≠ 0 := det_ne_zero_of_norm_toEuclideanCLM_sub_lt hA.ne' h
  by_contra hB_le
  have hB_lt : B.det < 0 := lt_of_le_of_ne (not_lt.mp hB_le) hB_ne
  let γ : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t) • A + t • B
  have hcont : ContinuousOn (fun t ↦ (γ t).det) (Set.Icc 0 1) := by
    have hγ : Continuous γ := by
      refine continuous_matrix fun i j ↦ ?_
      simp only [γ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    exact hγ.matrix_det.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (γ 1).det (γ 0).det := by
    simp only [γ, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
    exact ⟨hB_lt.le, hA.le⟩
  obtain ⟨t, ht, ht_det⟩ := intermediate_value_Icc' zero_le_one hcont hmem
  have hnorm_t : ‖toEuclideanCLM (𝕜 := ℝ) (A - γ t)‖ < ‖toEuclideanCLM (𝕜 := ℝ) A⁻¹‖⁻¹ := by
    have hdiff : A - γ t = t • (A - B) := by
      ext i j
      simp only [γ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, map_smul, norm_smul, Real.norm_of_nonneg ht.1]
    calc
      t * ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖ ≤ 1 * ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖ :=
        mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖toEuclideanCLM (𝕜 := ℝ) (A - B)‖ := one_mul _
      _ < ‖toEuclideanCLM (𝕜 := ℝ) A⁻¹‖⁻¹ := h
  exact det_ne_zero_of_norm_toEuclideanCLM_sub_lt hA.ne' hnorm_t ht_det

/-- Sharp boundary witness on every nonempty finite index type: taking `A = 1` and `B = 0` gives
`0 < A.det` and `‖(A - B).toEuclideanCLM‖ = ‖A⁻¹.toEuclideanCLM‖⁻¹`, while `B.det = 0`. -/
theorem det_zero_and_norm_toEuclideanCLM_sub_eq_inv_norm_inv [Nonempty ι] :
    0 < (1 : Matrix ι ι ℝ).det ∧
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) ((1 : Matrix ι ι ℝ) - 0)‖ =
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹‖⁻¹ ∧
      (0 : Matrix ι ι ℝ).det = 0 := by
  simp

end MatrixNeumann

/-! ### `GL(n)^+` Small-Perturbation Factorization -/

section GLPosFactorization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_nonsing_inv_of_det_ne_zero {γ : ℝ → Matrix ι ι ℝ}
    (hγ : Continuous γ) (hdet : ∀ t, (γ t).det ≠ 0) :
    Continuous (fun t ↦ (γ t)⁻¹) := by
  have h_eq : (fun t ↦ (γ t)⁻¹) = fun t ↦ (γ t).det⁻¹ • (γ t).adjugate := by
    ext t i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [h_eq]
  exact (hγ.matrix_det.inv₀ hdet).smul hγ.matrix_adjugate

private lemma list_prod_inv_mul_step {γ : ℝ → Matrix ι ι ℝ} (hdet : ∀ t, (γ t).det ≠ 0)
    (N : ℕ) :
    ∀ k : ℕ, k ≤ N →
      (List.ofFn fun i : Fin k ↦
        (γ ((i : ℝ) / N))⁻¹ * γ (((i : ℝ) + 1) / N)).prod =
        (γ 0)⁻¹ * γ ((k : ℝ) / N) := by
  intro k hk
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Nat.cast_zero, zero_div]
    exact (nonsing_inv_mul (γ 0) (isUnit_iff_ne_zero.mpr (hdet 0))).symm
  | succ k ih =>
    rw [List.ofFn_succ', List.prod_concat]
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    have hih := ih hk'
    have hmul_inv :
        γ ((k : ℝ) / N) * (γ ((k : ℝ) / N))⁻¹ = 1 :=
      mul_nonsing_inv (γ ((k : ℝ) / N)) (isUnit_iff_ne_zero.mpr (hdet _))
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ] at hih ⊢
    rw [hih, Matrix.mul_assoc, ← Matrix.mul_assoc (γ ((k : ℝ) / N)), hmul_inv, Matrix.one_mul]

/-- Every positive-determinant real matrix `A` factors as a finite product `F₀ ⋯ F_{M-1}` of
positive-determinant matrices lying arbitrarily close to the identity in `ℓ₂` operator norm,
Frobenius norm, and entrywise absolute value. -/
theorem exists_list_prod_eq_of_det_pos {A : Matrix ι ι ℝ} (hA : 0 < A.det)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (F : Fin M → Matrix ι ι ℝ),
      (∀ i, 0 < (F i).det ∧ ‖toEuclideanCLM (𝕜 := ℝ) (F i) - 1‖ < ε ∧
        √(∑ r : ι, ∑ c : ι, (F i r c - (1 : Matrix ι ι ℝ) r c) ^ 2) < ε ∧
        ∀ r c : ι, |F i r c - (1 : Matrix ι ι ℝ) r c| < ε) ∧
      (List.ofFn F).prod = A := by
  obtain ⟨γ, hγ_smooth, hγ0, hγ1, hγ_det⟩ := Matrix.exists_contDiff_det_pos A hA
  have hγ_cont : Continuous γ := by
    let _ := Matrix.normedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := ι) (n := ι) (α := ℝ)
    exact hγ_smooth.continuous
  have hγ_inv_cont : Continuous (fun t ↦ (γ t)⁻¹) :=
    continuous_nonsing_inv_of_det_ne_zero hγ_cont fun t ↦ (hγ_det t).ne'
  let Φ : ℝ × ℝ → Matrix ι ι ℝ := fun p ↦ (γ p.1)⁻¹ * γ p.2
  have hΦ_cont : Continuous Φ := (hγ_inv_cont.comp continuous_fst).matrix_mul
    (hγ_cont.comp continuous_snd)
  let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  have hΦ_uc : UniformContinuousOn Φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hδ_pos
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  let F : Fin M → Matrix ι ι ℝ := fun i ↦
    (γ ((i : ℝ) / M))⁻¹ * γ (((i : ℝ) + 1) / M)
  refine ⟨M, F, fun i ↦ ?_, ?_⟩
  · have hi_le : (i : ℝ) ≤ M := by exact_mod_cast i.isLt.le
    have hi1_le : (i : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hs_mem : (i : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hi_le⟩
    have ht_mem : ((i : ℝ) + 1) / M ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by positivity) hM_pos.le, (div_le_one hM_pos).mpr hi1_le⟩
    have hdist :
        dist (((i : ℝ) / M, ((i : ℝ) + 1) / M) : ℝ × ℝ) ((i : ℝ) / M, (i : ℝ) / M) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      have hsub : ((i : ℝ) + 1) / M - (i : ℝ) / M = 1 / (M₀ + 1 : ℝ) := by
        simp only [M, Nat.cast_add, Nat.cast_one]
        ring
      rw [hsub, abs_of_pos (by positivity), max_eq_right (by positivity)]
      exact hM₀
    have hΦ_diag : Φ ((i : ℝ) / M, (i : ℝ) / M) = 1 :=
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hγ_det _).ne')
    have hF_frob : ‖F i - 1‖ < ε := by
      have hd := hδ _ ⟨hs_mem, ht_mem⟩ _ ⟨hs_mem, hs_mem⟩ hdist
      rwa [dist_eq_norm, hΦ_diag] at hd
    have hF_sqrt : √(∑ r : ι, ∑ c : ι, (F i r c - (1 : Matrix ι ι ℝ) r c) ^ 2) < ε := by
      have hsq : ‖F i - 1‖ = √(∑ r : ι, ∑ c : ι, (F i r c - (1 : Matrix ι ι ℝ) r c) ^ 2) := by
        rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
        simp [Real.norm_eq_abs, sq_abs, Matrix.sub_apply]
      rwa [← hsq]
    have hF_op : ‖toEuclideanCLM (𝕜 := ℝ) (F i) - 1‖ < ε := by
      rw [← map_one (toEuclideanCLM (n := ι) (𝕜 := ℝ)), ← map_sub]
      exact (norm_toEuclideanCLM_real_le_sqrt_sum_sq (F i - 1)).trans_lt (by simpa using hF_sqrt)
    have hF_det : 0 < (F i).det := by
      simp only [F, Matrix.det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
      exact mul_pos (inv_pos.mpr (hγ_det _)) (hγ_det _)
    have hF_entry : ∀ r c : ι, |F i r c - (1 : Matrix ι ι ℝ) r c| < ε := fun r c ↦ by
      have hle : |F i r c - (1 : Matrix ι ι ℝ) r c| ≤ ‖toEuclideanCLM (𝕜 := ℝ) (F i) - 1‖ := by
        rw [← map_one (toEuclideanCLM (n := ι) (𝕜 := ℝ)), ← map_sub]
        have hraw := abs_apply_le_norm_toEuclideanCLM (F i - 1) r c
        rwa [Matrix.sub_apply] at hraw
      exact hle.trans_lt hF_op
    exact ⟨hF_det, hF_op, hF_sqrt, hF_entry⟩
  · have hprod := list_prod_inv_mul_step (fun t ↦ (hγ_det t).ne') M M le_rfl
    simpa [F, hγ0, hγ1, div_self hM_pos.ne'] using hprod

end GLPosFactorization

end Matrix

section CLEFactorization

variable {ι : Type*} [Fintype ι]

/-- Factorization corollary for orientation-preserving continuous linear automorphisms of
`EuclideanSpace ℝ ι`: if `0 < LinearMap.det (T : _ →ₗ[ℝ] _)` and `0 < ε`, then `T` factors as
a finite product of automorphisms `F i` with positive determinant and
`‖(F i : _ →L[ℝ] _) - 1‖ < ε`. -/
theorem ContinuousLinearEquiv.exists_list_prod_eq_of_det_pos
    (T : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (hT : 0 < LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (F : Fin M → EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι),
      (∀ i, 0 < LinearMap.det (F i : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ∧
        ‖(F i : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) - 1‖ < ε) ∧
      (List.ofFn F).prod = T := by
  classical
  let G := Matrix.GeneralLinearGroup.ofEuclideanCLE T
  let A : Matrix ι ι ℝ := G
  have hAT :
      Matrix.toEuclideanCLM (𝕜 := ℝ) A = (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    Matrix.GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE T
  have hA_det : 0 < A.det := by
    have hdet_eq : A.det = LinearMap.det (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := by
      rw [← Matrix.det_toEuclideanCLM, hAT]
      rfl
    rwa [hdet_eq]
  obtain ⟨M, F, hF_prop, hF_prod⟩ := Matrix.exists_list_prod_eq_of_det_pos hA_det hε
  let E : Fin M → EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    fun i ↦ (F i).toEuclideanCLE (hF_prop i).1.ne'
  refine ⟨M, E, fun i ↦ ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simpa [E, Matrix.det_toEuclideanCLE] using (hF_prop i).1
    · simpa [E, Matrix.coe_toEuclideanCLE] using (hF_prop i).2.1
  · have hcoe_prod : ∀ L : List (EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι),
        ((L.prod : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =
          (L.map ContinuousLinearEquiv.toContinuousLinearMap).prod := by
      intro L
      induction L with
      | nil => simp
      | cons e L ih =>
        refine ContinuousLinearMap.ext fun x ↦ ?_
        change e (L.prod x) =
          (e : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
            (((L.map ContinuousLinearEquiv.toContinuousLinearMap).prod) x)
        rw [← ih]
        rfl
    refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
    have hmap :
        ((List.ofFn E).map ContinuousLinearEquiv.toContinuousLinearMap).prod =
          (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := by
      rw [← List.ofFn_comp']
      have hfn_eq : (fun i ↦ (E i).toContinuousLinearMap) =
          fun i ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (F i) := by
        ext i y
        simp [E]
      rw [hfn_eq, List.ofFn_comp', ← map_list_prod (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)),
        hF_prod, hAT]
    exact congrArg (fun f : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦ f x)
      ((hcoe_prod (List.ofFn E)).trans hmap)

end CLEFactorization

/-! ### Rank-One Perturbations -/

section RankOneCLM

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Operator norm of the rank-one map `u ⊗ v` written as `smulRight (innerSL 𝕜 v) u`:
`‖ContinuousLinearMap.smulRight (innerSL 𝕜 v) u‖ = ‖u‖ * ‖v‖`. -/
theorem ContinuousLinearMap.norm_smulRight_innerSL (u v : E) :
    ‖ContinuousLinearMap.smulRight (innerSL 𝕜 v) u‖ = ‖u‖ * ‖v‖ := by
  simpa only [InnerProductSpace.rankOne_def] using InnerProductSpace.norm_rankOne (𝕜 := 𝕜) u v

/-- Determinant of a rank-one perturbation of the identity on a finite-dimensional inner product
space: `det (id + smulRight (innerSL 𝕜 v) u) = 1 + ⟪v, u⟫_𝕜`. -/
theorem ContinuousLinearMap.det_id_add_smulRight_innerSL [FiniteDimensional 𝕜 E] (u v : E) :
    LinearMap.det
      ((ContinuousLinearMap.id 𝕜 E + ContinuousLinearMap.smulRight (innerSL 𝕜 v) u : E →L[𝕜] E) :
        E →ₗ[𝕜] E) = 1 + ⟪v, u⟫_𝕜 := by
  have hlin :
      ((ContinuousLinearMap.id 𝕜 E + ContinuousLinearMap.smulRight (innerSL 𝕜 v) u : E →L[𝕜] E) :
        E →ₗ[𝕜] E) =
        1 + (LinearMap.toSpanSingleton 𝕜 E u).comp (innerSL 𝕜 v : E →ₗ[𝕜] 𝕜) := by
    ext x
    simp [LinearMap.toSpanSingleton_apply]
  rw [hlin, LinearMap.det_one_add_comp_comm]
  have h1 :
      (1 + (innerSL 𝕜 v : E →ₗ[𝕜] 𝕜).comp (LinearMap.toSpanSingleton 𝕜 E u) : 𝕜 →ₗ[𝕜] 𝕜) =
        (1 + ⟪v, u⟫_𝕜) • (1 : 𝕜 →ₗ[𝕜] 𝕜) := by
    ext
    simp [smul_eq_mul]
  rw [h1, LinearMap.det_smul, map_one, mul_one, Module.finrank_self, pow_one]

/-- Real specialization of `ContinuousLinearMap.det_id_add_smulRight_innerSL`:
`det (id + smulRight (innerSL ℝ v) u) = 1 + ⟪u, v⟫_ℝ`. -/
theorem ContinuousLinearMap.det_id_add_smulRight_innerSL_real {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] (u v : E') :
    LinearMap.det
      ((ContinuousLinearMap.id ℝ E' + ContinuousLinearMap.smulRight (innerSL ℝ v) u : E' →L[ℝ] E') :
        E' →ₗ[ℝ] E') = 1 + ⟪u, v⟫_ℝ := by
  rw [ContinuousLinearMap.det_id_add_smulRight_innerSL, real_inner_comm]

/-- Sherman–Morrison invertibility for a rank-one perturbation of the identity on any inner product
space (not necessarily finite-dimensional): if `1 + ⟪v, u⟫_𝕜 ≠ 0`, then
`id + smulRight (innerSL 𝕜 v) u` is invertible with explicit inverse
`id - (1 + ⟪v, u⟫_𝕜)⁻¹ • smulRight (innerSL 𝕜 v) u`. -/
theorem ContinuousLinearMap.isInvertible_id_add_smulRight_innerSL {u v : E}
    (h : 1 + ⟪v, u⟫_𝕜 ≠ 0) :
    (ContinuousLinearMap.id 𝕜 E + ContinuousLinearMap.smulRight (innerSL 𝕜 v) u).IsInvertible := by
  let R₁ : E →L[𝕜] E := ContinuousLinearMap.smulRight (innerSL 𝕜 v) u
  let S : E →L[𝕜] E := ContinuousLinearMap.id 𝕜 E - (1 + ⟪v, u⟫_𝕜)⁻¹ • R₁
  have hR₁_sq : R₁.comp R₁ = ⟪v, u⟫_𝕜 • R₁ := by
    ext x
    simp [R₁, smul_smul, mul_comm]
  have hc : 1 - (1 + ⟪v, u⟫_𝕜)⁻¹ - (1 + ⟪v, u⟫_𝕜)⁻¹ * ⟪v, u⟫_𝕜 = 0 := by
    field_simp [h]
    ring
  have h1 : (ContinuousLinearMap.id 𝕜 E + R₁).comp S = ContinuousLinearMap.id 𝕜 E := by
    ext x
    simp only [S, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, smul_apply]
    have hcomp := congrArg (fun f : E →L[𝕜] E ↦ f x) hR₁_sq
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at hcomp
    simp only [map_sub, map_smul, hcomp]
    have hzero :
        R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • (⟪v, u⟫_𝕜 • R₁ x) = 0 := by
      rw [smul_smul]
      calc
        R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • R₁ x - ((1 + ⟪v, u⟫_𝕜)⁻¹ * ⟪v, u⟫_𝕜) • R₁ x
            = (1 - (1 + ⟪v, u⟫_𝕜)⁻¹ - (1 + ⟪v, u⟫_𝕜)⁻¹ * ⟪v, u⟫_𝕜) • R₁ x := by
          module
        _ = 0 := by rw [hc, zero_smul]
    calc
      x - (1 + ⟪v, u⟫_𝕜)⁻¹ • R₁ x + (R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • (⟪v, u⟫_𝕜 • R₁ x))
          = x + (R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • (⟪v, u⟫_𝕜 • R₁ x)) := by
        abel
      _ = x := by rw [hzero, add_zero]
  have h2 : S.comp (ContinuousLinearMap.id 𝕜 E + R₁) = ContinuousLinearMap.id 𝕜 E := by
    ext x
    simp only [S, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, smul_apply]
    have hcomp := congrArg (fun f : E →L[𝕜] E ↦ f x) hR₁_sq
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at hcomp
    simp only [map_add, hcomp]
    have hzero :
        R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • (⟪v, u⟫_𝕜 • R₁ x) = 0 := by
      rw [smul_smul]
      calc
        R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • R₁ x - ((1 + ⟪v, u⟫_𝕜)⁻¹ * ⟪v, u⟫_𝕜) • R₁ x
            = (1 - (1 + ⟪v, u⟫_𝕜)⁻¹ - (1 + ⟪v, u⟫_𝕜)⁻¹ * ⟪v, u⟫_𝕜) • R₁ x := by
          module
        _ = 0 := by rw [hc, zero_smul]
    calc
      x + R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • (R₁ x + ⟪v, u⟫_𝕜 • R₁ x)
          = x + (R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • R₁ x - (1 + ⟪v, u⟫_𝕜)⁻¹ • (⟪v, u⟫_𝕜 • R₁ x)) := by
        rw [smul_add]; abel
      _ = x := by rw [hzero, add_zero]
  exact ContinuousLinearMap.IsInvertible.of_inverse h1 h2

end RankOneCLM

namespace Matrix

section RankOneMatrix

variable {ι : Type*} [Fintype ι]

/-- The Euclidean operator of a rank-one real outer product `vecMulVec u v` is
`ContinuousLinearMap.smulRight (innerSL ℝ (WithLp.toLp 2 v)) (WithLp.toLp 2 u)`. -/
theorem toEuclideanCLM_vecMulVec [DecidableEq ι] (u v : ι → ℝ) :
    toEuclideanCLM (𝕜 := ℝ) (vecMulVec u v) =
      ContinuousLinearMap.smulRight (innerSL ℝ (WithLp.toLp 2 v)) (WithLp.toLp 2 u) := by
  ext x i
  rw [toEuclideanCLM_apply_apply]
  simp [vecMulVec_apply, PiLp.inner_apply, Finset.mul_sum, mul_assoc, mul_comm]

/-- The Euclidean `ℓ₂` operator norm of the rank-one outer product `vecMulVec u v` equals
`‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖`. -/
theorem norm_toEuclideanCLM_vecMulVec [DecidableEq ι] (u v : ι → ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (vecMulVec u v)‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [toEuclideanCLM_vecMulVec, ContinuousLinearMap.norm_smulRight_innerSL]

/-- The Frobenius norm of `vecMulVec u v` equals `‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖`. -/
theorem sqrt_sum_sq_vecMulVec (u v : ι → ℝ) :
    √(∑ i : ι, ∑ j : ι, (vecMulVec u v i j) ^ 2) = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hsum : ∑ i : ι, ∑ j : ι, (vecMulVec u v i j) ^ 2 =
      (∑ i : ι, u i ^ 2) * ∑ j : ι, v j ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [vecMulVec_apply, mul_pow]
  rw [hsum, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [EuclideanSpace.norm_eq]

/-- Determinant of a rank-one update of the identity matrix over any commutative ring:
`(1 + vecMulVec u v).det = 1 + u ⬝ᵥ v`. -/
theorem det_one_add_vecMulVec [DecidableEq ι] {R : Type*} [CommRing R] (u v : ι → R) :
    (1 + vecMulVec u v).det = 1 + u ⬝ᵥ v := by
  rw [vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_comm]

/-- Real Euclidean inner-product form of `Matrix.det_one_add_vecMulVec`. -/
theorem det_one_add_vecMulVec_real [DecidableEq ι] (u v : ι → ℝ) :
    (1 + vecMulVec u v).det = 1 + ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
  rw [det_one_add_vecMulVec, PiLp.inner_apply]
  simp [dotProduct, mul_comm]

end RankOneMatrix

end Matrix

end

