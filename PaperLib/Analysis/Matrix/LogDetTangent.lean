/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.HermitianLogDet
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Complex Hermitian Log-Determinant Concavity and Rank-One MMSE Identities

For finite square matrices over an `[RCLike 𝕜]` scalar field (`ℝ` or `ℂ`), this module develops:
1. First-order tangent inequalities and convexity corollaries for
   `A ↦ Real.log (RCLike.re A.det)` on the positive-definite cone `{A : Matrix ι ι 𝕜 | A.PosDef}`
   over `ℝ`, proved via congruence by `CFC.sqrt A⁻¹` (complementing
   `PaperLib.Analysis.Matrix.HermitianLogDet`).
2. Algebraic and positivity identities for Hermitian rank-one outer products `vecMulVec v (star v)`
   (extending Mathlib's `Matrix.posSemidef_vecMulVec_self_star`) and noise-regularized matrices
   `(N₀ : 𝕜) • 1 + Q`.
3. The LMMSE filter reduction `Matrix.add_vecMulVec_star_mulVec_inv` (proved via
   `Matrix.PosDef.inv_add_vecMulVec_self_star` from `PaperLib.LinearAlgebra.Matrix.Woodbury`),
   the MMSE–SINR identity `MMSE(u) = (1 + γ)⁻¹`, global strict MMSE optimality of
   `u = (B + vecMulVec a (star a))⁻¹ *ᵥ a`, and the generalized Cauchy–Schwarz SINR bound.
4. Concrete non-real complex Hermitian `2 × 2` witnesses on `Fin 2` over `ℂ`.

## Main declarations

- **Hermitian `log (re det)` tangent bounds & concavity corollaries (`HermitianLogDetConcavity`)**:
  `Matrix.IsHermitian.det_eq_ofReal_re`, `Matrix.IsHermitian.trace_eq_ofReal_re`,
  `Matrix.PosDef.re_det_pos_rclike`,
  `Matrix.PosDef.re_trace_inv_mul_sub_self`, `Matrix.PosDef.log_re_det_le_re_trace_sub_card`,
  `Matrix.PosDef.log_re_det_lt_re_trace_sub_card`,
  `Matrix.PosDef.log_re_det_eq_re_trace_sub_card_iff`,
  `Matrix.PosDef.log_re_det_le_add_re_trace_mul_sub`,
  `Matrix.PosDef.log_re_det_lt_add_re_trace_mul_sub`,
  `Matrix.PosDef.log_re_det_eq_add_re_trace_mul_sub_iff`,
  `Matrix.log_re_det_convex_combination_ge`, `Matrix.log_re_det_convex_combination_gt`.
- **Hermitian rank-one outer products & regularized matrices (`RankOneOuterProduct`)**:
  `Matrix.vecMulVec_self_star_isHermitian`, `Matrix.trace_mul_vecMulVec_star`,
  `Matrix.trace_vecMulVec_star_mul_left`, `Matrix.dotProduct_star_vecMulVec_star_mulVec`,
  `Matrix.re_dotProduct_star_vecMulVec_star_mulVec`, `Matrix.posDef_smul_one_add_posSemidef`,
  `Matrix.posDef_posSemidef_add_smul_one`.
- **LMMSE / MMSE–SINR identities (`ShermanMorrisonLMMSE`)**:
  `Matrix.PosDef.re_dotProduct_inv_mulVec_nonneg`,
  `Matrix.PosDef.one_add_star_dotProduct_inv_mulVec_ne_zero`,
  `Matrix.add_vecMulVec_star_mulVec_inv`, `Matrix.lmmse_mse_eq_inv_one_add_sinr`,
  `Matrix.lmmse_sinr_eq`, `Matrix.lmmse_sinr_div_eq`, `Matrix.mse_sub_lmmse_eq`,
  `Matrix.mse_ge_lmmse`, `Matrix.mse_eq_lmmse_iff`, `Matrix.sinr_le_lmmse`,
  `Matrix.sinr_div_le_lmmse`.
- **Complex `2 × 2` witnesses (`HermitianLogDetWitnesses`)**:
  `Matrix.hermitianLogDet_strict_tangent_witness_fin_two`, `Matrix.lmmse_sinr_witness_fin_two`,
  `Matrix.not_log_re_det_le_add_re_trace_mul_sub_singular_fin_two`.

## References

* Mohammad NaseriTehrani, MohammadJavad Salehi, Antti Tölli, *Cache-Aided MIMO Communications:
  DoF Analysis and Transmitter Optimization*, arXiv:2407.15743 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### Hermitian `log (re det)` Tangent Inequality and Strict Concavity -/

section HermitianLogDetConcavity

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- The trace of a Hermitian matrix over an `RCLike` field is real, equal to the canonical
embedding of its real part. -/
theorem IsHermitian.trace_eq_ofReal_re {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.trace = (RCLike.re A.trace : 𝕜) := by
  refine (RCLike.conj_eq_iff_re.mp ?_).symm
  rw [starRingEnd_apply, ← trace_conjTranspose, hA.eq]

variable [DecidableEq ι]

/-- The determinant of a Hermitian matrix over an `RCLike` field is real, equal to the canonical
embedding of its real part. -/
theorem IsHermitian.det_eq_ofReal_re {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.det = (RCLike.re A.det : 𝕜) := by
  refine (RCLike.conj_eq_iff_re.mp ?_).symm
  rw [starRingEnd_apply, ← det_conjTranspose, hA.eq]

/-- The real part of the determinant of a positive-definite matrix over an `RCLike` field is
strictly positive. -/
theorem PosDef.re_det_pos_rclike {A : Matrix ι ι 𝕜} (hA : A.PosDef) : 0 < RCLike.re A.det := by
  have hdet : RCLike.re A.det = ∏ i, hA.isHermitian.eigenvalues i := by
    have h : A.det = ((∏ i, hA.isHermitian.eigenvalues i : ℝ) : 𝕜) := by
      simpa only [RCLike.ofReal_prod] using hA.isHermitian.det_eq_prod_eigenvalues
    rw [h, RCLike.ofReal_re]
  rw [hdet]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

private lemma posDef_det_ne_zero {A : Matrix ι ι 𝕜} (hA : A.PosDef) : A.det ≠ 0 :=
  fun h ↦ hA.re_det_pos_rclike.ne' (by simp [h])

/-- For a positive-definite matrix `A` over an `RCLike` field,
`RCLike.re ((A⁻¹ * (B - A)).trace) = RCLike.re ((A⁻¹ * B).trace) - Fintype.card ι`. -/
theorem PosDef.re_trace_inv_mul_sub_self {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    (B : Matrix ι ι 𝕜) :
    RCLike.re ((A⁻¹ * (B - A)).trace) = RCLike.re ((A⁻¹ * B).trace) - Fintype.card ι := by
  rw [mul_sub, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hA)), trace_sub,
    trace_one, map_sub]
  simp

private lemma eq_one_of_eigenvalues_eq_one_rclike {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
    (heig : ∀ i, hM.eigenvalues i = 1) : M = 1 := by
  conv_lhs => rw [hM.spectral_theorem]
  have hdiag : diagonal (RCLike.ofReal ∘ hM.eigenvalues) = (1 : Matrix ι ι 𝕜) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig i]
    · simp [hij]
  rw [Unitary.conjStarAlgAut_apply, hdiag, mul_one]
  exact Unitary.coe_mul_star_self hM.eigenvectorUnitary

private lemma re_trace_eq_sum_eigenvalues {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) :
    RCLike.re M.trace = ∑ i, hM.eigenvalues i := by
  have h : M.trace = ((∑ i, hM.eigenvalues i : ℝ) : 𝕜) := by
    simpa only [RCLike.ofReal_sum] using hM.trace_eq_sum_eigenvalues
  rw [h, RCLike.ofReal_re]

private lemma log_re_det_eq_sum_log_eigenvalues {M : Matrix ι ι 𝕜} (hM : M.PosDef) :
    Real.log (RCLike.re M.det) = ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i) := by
  have h : M.det = ((∏ i, hM.isHermitian.eigenvalues i : ℝ) : 𝕜) := by
    simpa only [RCLike.ofReal_prod] using hM.isHermitian.det_eq_prod_eigenvalues
  rw [h, RCLike.ofReal_re, Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne']

/-- First-order tangent inequality at the identity over an `RCLike` field:
`Real.log (RCLike.re M.det) ≤ RCLike.re M.trace - Fintype.card ι` for positive-definite `M`. -/
theorem PosDef.log_re_det_le_re_trace_sub_card {M : Matrix ι ι 𝕜} (hM : M.PosDef) :
    Real.log (RCLike.re M.det) ≤ RCLike.re M.trace - Fintype.card ι := by
  rw [log_re_det_eq_sum_log_eigenvalues hM, re_trace_eq_sum_eigenvalues hM.isHermitian]
  calc ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i)
      ≤ ∑ i : ι, (hM.isHermitian.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)
    _ = (∑ i : ι, hM.isHermitian.eigenvalues i) - Fintype.card ι := by
        simp [Finset.sum_sub_distrib]

/-- Strict first-order tangent inequality at the identity over an `RCLike` field:
if `M.PosDef` and `M ≠ 1`, then
`Real.log (RCLike.re M.det) < RCLike.re M.trace - Fintype.card ι`. -/
theorem PosDef.log_re_det_lt_re_trace_sub_card {M : Matrix ι ι 𝕜} (hM : M.PosDef)
    (hne : M ≠ 1) :
    Real.log (RCLike.re M.det) < RCLike.re M.trace - Fintype.card ι := by
  have hex : ∃ i : ι, hM.isHermitian.eigenvalues i ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hne (eq_one_of_eigenvalues_eq_one_rclike hM.isHermitian hall)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [log_re_det_eq_sum_log_eigenvalues hM, re_trace_eq_sum_eigenvalues hM.isHermitian]
  calc ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i)
      < ∑ i : ι, (hM.isHermitian.eigenvalues i - 1) :=
        Finset.sum_lt_sum (fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i))
          ⟨i₀, Finset.mem_univ i₀, Real.log_lt_sub_one_of_pos (hM.eigenvalues_pos i₀) hi₀⟩
    _ = (∑ i : ι, hM.isHermitian.eigenvalues i) - Fintype.card ι := by
        simp [Finset.sum_sub_distrib]

/-- Equality in `Real.log (RCLike.re M.det) ≤ RCLike.re M.trace - Fintype.card ι` holds if and
only if `M = 1`. -/
theorem PosDef.log_re_det_eq_re_trace_sub_card_iff {M : Matrix ι ι 𝕜} (hM : M.PosDef) :
    Real.log (RCLike.re M.det) = RCLike.re M.trace - Fintype.card ι ↔ M = 1 :=
  ⟨fun heq ↦ by by_contra hne; exact (hM.log_re_det_lt_re_trace_sub_card hne).ne heq,
   by rintro rfl; simp⟩

private lemma exists_congruence_posDef_rclike {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    ∃ M : Matrix ι ι 𝕜, M.PosDef ∧
      Real.log (RCLike.re B.det) - Real.log (RCLike.re A.det) = Real.log (RCLike.re M.det) ∧
      RCLike.re ((A⁻¹ * (B - A)).trace) = RCLike.re M.trace - Fintype.card ι ∧
      (M = 1 ↔ A = B) := by
  classical
  let C : Matrix ι ι 𝕜 := CFC.sqrt A⁻¹
  let M : Matrix ι ι 𝕜 := C * B * Cᴴ
  have hAinv : A⁻¹.PosDef := hA.inv
  have hC_psd : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)
  have hC_herm : C.IsHermitian := hC_psd.isHermitian
  have hC_sq : C * C = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hAinv.posSemidef.nonneg
  have hA_det : IsUnit A.det := isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hA)
  have hAC_left : (A * C) * C = 1 := by
    rw [Matrix.mul_assoc, hC_sq, mul_nonsing_inv A hA_det]
  have hCA_right : C * (C * A) = 1 := by
    rw [← Matrix.mul_assoc, hC_sq, nonsing_inv_mul A hA_det]
  have hC_unit : IsUnit C := ⟨⟨C, C * A, hCA_right, by
    calc (C * A) * C = ((A * C) * C) * ((C * A) * C) := by rw [hAC_left, Matrix.one_mul]
      _ = (A * C) * (C * (C * A)) * C := by simp only [Matrix.mul_assoc]
      _ = (A * C) * C := by rw [hCA_right, Matrix.mul_one]
      _ = 1 := hAC_left⟩, rfl⟩
  have hM : M.PosDef := by
    change (C * B * Cᴴ).PosDef
    exact Matrix.IsUnit.posDef_star_right_conjugate_iff hC_unit |>.mpr hB
  have hAinv_det : A⁻¹.det = (A.det)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← det_mul, nonsing_inv_mul A hA_det, det_one]
  have hM_det : M.det = (A.det)⁻¹ * B.det := by
    calc M.det = C.det * B.det * Cᴴ.det := by simp only [M, det_mul]
      _ = C.det * B.det * C.det := by rw [hC_herm.eq]
      _ = (C * C).det * B.det := by rw [det_mul]; ring
      _ = A⁻¹.det * B.det := by rw [hC_sq]
      _ = (A.det)⁻¹ * B.det := by rw [hAinv_det]
  have hre_det : RCLike.re M.det = (RCLike.re A.det)⁻¹ * RCLike.re B.det := by
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [← hM.isHermitian.det_eq_ofReal_re, hM_det, RCLike.ofReal_mul, RCLike.ofReal_inv,
      ← hA.isHermitian.det_eq_ofReal_re, ← hB.isHermitian.det_eq_ofReal_re]
  have hlog :
      Real.log (RCLike.re B.det) - Real.log (RCLike.re A.det) = Real.log (RCLike.re M.det) := by
    rw [hre_det, Real.log_mul (inv_ne_zero hA.re_det_pos_rclike.ne') hB.re_det_pos_rclike.ne',
      Real.log_inv]
    ring
  have hM_tr : M.trace = (A⁻¹ * B).trace := by
    calc M.trace = (C * B * C).trace := by simp only [M, hC_herm.eq]
      _ = (C * C * B).trace := trace_mul_cycle C B C
      _ = (A⁻¹ * B).trace := by rw [hC_sq]
  have htr : RCLike.re ((A⁻¹ * (B - A)).trace) = RCLike.re M.trace - Fintype.card ι := by
    rw [hA.re_trace_inv_mul_sub_self B, hM_tr]
  have heq_iff : M = 1 ↔ A = B := by
    refine ⟨fun hM1 ↦ ?_, ?_⟩
    · have hCBC : C * B * C = 1 := by simpa only [M, hC_herm.eq] using hM1
      exact (calc B = 1 * B * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((A * C) * C) * B * (C * (C * A)) := by rw [hAC_left, hCA_right]
        _ = (A * C) * (C * B * C) * (C * A) := by simp only [Matrix.mul_assoc]
        _ = (A * C) * 1 * (C * A) := by rw [hCBC]
        _ = A * (C * (C * A)) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = A := by rw [hCA_right, Matrix.mul_one]).symm
    · intro hAB
      subst B
      calc M = C * A * C := by simp only [M, hC_herm.eq]
        _ = C * (C * A) := by
            have hCA_comm : C * A = A * C := by
              calc C * A = ((A * C) * C) * (C * A) := by rw [hAC_left, Matrix.one_mul]
                _ = (A * C) * (C * (C * A)) := by simp only [Matrix.mul_assoc]
                _ = A * C := by rw [hCA_right, Matrix.mul_one]
            rw [Matrix.mul_assoc, hCA_comm, ← Matrix.mul_assoc]
        _ = 1 := hCA_right
  exact ⟨M, hM, hlog, htr, heq_iff⟩

/-- **First-order tangent inequality for complex Hermitian `log det`**: for positive-definite
matrices `A` and `B` over an `RCLike` field,
`Real.log (RCLike.re B.det) ≤ Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (B - A)).trace)`.
The positive-definiteness assumption on `B` is essential because `Real.log 0 = 0` by totalization
(see `not_log_re_det_le_add_re_trace_mul_sub_singular_fin_two`). -/
theorem PosDef.log_re_det_le_add_re_trace_mul_sub {A B : Matrix ι ι 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Real.log (RCLike.re B.det) ≤
      Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (B - A)).trace) := by
  obtain ⟨M, hM, hlog, htr, _⟩ := exists_congruence_posDef_rclike hA hB
  linarith [hM.log_re_det_le_re_trace_sub_card]

/-- **Strict first-order tangent inequality for complex Hermitian `log det`**: for distinct
positive-definite matrices `A ≠ B` over an `RCLike` field,
`Real.log (RCLike.re B.det) < Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (B - A)).trace)`. -/
theorem PosDef.log_re_det_lt_add_re_trace_mul_sub {A B : Matrix ι ι 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (hne : A ≠ B) :
    Real.log (RCLike.re B.det) <
      Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (B - A)).trace) := by
  obtain ⟨M, hM, hlog, htr, heq_iff⟩ := exists_congruence_posDef_rclike hA hB
  linarith [hM.log_re_det_lt_re_trace_sub_card fun h1 ↦ hne (heq_iff.mp h1)]

/-- Equality in `PosDef.log_re_det_le_add_re_trace_mul_sub` holds if and only if `A = B`. -/
theorem PosDef.log_re_det_eq_add_re_trace_mul_sub_iff {A B : Matrix ι ι 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    Real.log (RCLike.re B.det) =
      Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (B - A)).trace) ↔ A = B :=
  ⟨fun heq ↦ by by_contra hne; exact (hA.log_re_det_lt_add_re_trace_mul_sub hB hne).ne heq,
   by rintro rfl; simp⟩

/-- Explicit convex-combination concavity inequality for `Real.log (RCLike.re A.det)`. -/
theorem log_re_det_convex_combination_ge {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log (RCLike.re A.det) + b * Real.log (RCLike.re B.det) ≤
      Real.log (RCLike.re (a • A + b • B).det) :=
  concaveOn_log_re_det_posDef.2 hA hB ha hb hab

/-- Strict convex-combination concavity inequality for `Real.log (RCLike.re A.det)` on distinct
positive-definite matrices. -/
theorem log_re_det_convex_combination_gt {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hne : A ≠ B) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * Real.log (RCLike.re A.det) + b * Real.log (RCLike.re B.det) <
      Real.log (RCLike.re (a • A + b • B).det) :=
  strictConcaveOn_log_re_det_posDef.2 hA hB hne ha hb hab

end HermitianLogDetConcavity

/-! ### Hermitian Rank-One Outer Products and Noise-Regularized Matrices -/

section RankOneOuterProduct

/-- The rank-one outer product `vecMulVec v (star v)` is Hermitian. -/
theorem vecMulVec_self_star_isHermitian {R ι : Type*} [NonUnitalSemiring R] [StarRing R]
    (v : ι → R) : (vecMulVec v (star v)).IsHermitian := by
  rw [IsHermitian, conjTranspose_vecMulVec, star_star]

/-- Trace of a matrix multiplied on the right by a Hermitian rank-one outer product:
`(M * vecMulVec v (star v)).trace = star v ⬝ᵥ (M *ᵥ v)`. -/
theorem trace_mul_vecMulVec_star {R ι : Type*} [Fintype ι] [NonUnitalCommSemiring R] [Star R]
    (M : Matrix ι ι R) (v : ι → R) :
    (M * vecMulVec v (star v)).trace = star v ⬝ᵥ (M *ᵥ v) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- Trace of a Hermitian rank-one outer product multiplied on the right by a matrix:
`(vecMulVec v (star v) * M).trace = star v ⬝ᵥ (M *ᵥ v)`. -/
theorem trace_vecMulVec_star_mul_left {R ι : Type*} [Fintype ι] [NonUnitalCommSemiring R] [Star R]
    (v : ι → R) (M : Matrix ι ι R) :
    (vecMulVec v (star v) * M).trace = star v ⬝ᵥ (M *ᵥ v) := by
  rw [trace_mul_comm, trace_mul_vecMulVec_star]

/-- Quadratic form of a Hermitian rank-one outer product:
`star u ⬝ᵥ (vecMulVec v (star v) *ᵥ u) = (star u ⬝ᵥ v) * (star v ⬝ᵥ u)`. -/
theorem dotProduct_star_vecMulVec_star_mulVec {R ι : Type*} [Fintype ι]
    [NonUnitalSemiring R] [Star R] (u v : ι → R) :
    star u ⬝ᵥ (vecMulVec v (star v) *ᵥ u) = (star u ⬝ᵥ v) * (star v ⬝ᵥ u) := by
  simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Real part of the quadratic form of a Hermitian rank-one outer product over an `RCLike`
field: `RCLike.re (star u ⬝ᵥ (vecMulVec v (star v) *ᵥ u)) = ‖star u ⬝ᵥ v‖ ^ 2`. -/
theorem re_dotProduct_star_vecMulVec_star_mulVec {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (u v : ι → 𝕜) :
    RCLike.re (star u ⬝ᵥ (vecMulVec v (star v) *ᵥ u)) = ‖star u ⬝ᵥ v‖ ^ 2 := by
  rw [dotProduct_star_vecMulVec_star_mulVec]
  have hconj : star v ⬝ᵥ u = starRingEnd 𝕜 (star u ⬝ᵥ v) := by
    rw [starRingEnd_apply, star_dotProduct]
  rw [hconj, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Adding a positive-semidefinite matrix `Q` to a strictly positive real scalar multiple
`(N₀ : 𝕜) • (1 : Matrix ι ι 𝕜)` yields a positive-definite matrix. -/
theorem posDef_smul_one_add_posSemidef {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {N₀ : ℝ} (hN₀ : 0 < N₀) {Q : Matrix ι ι 𝕜} (hQ : Q.PosSemidef) :
    ((N₀ : 𝕜) • (1 : Matrix ι ι 𝕜) + Q).PosDef := by
  have h1 : ((N₀ : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef := by
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact (PosDef.one : (1 : Matrix ι ι 𝕜).PosDef).smul hN₀
  exact h1.add_posSemidef hQ

/-- Adding a strictly positive real scalar multiple `(N₀ : 𝕜) • (1 : Matrix ι ι 𝕜)` on the right
to a positive-semidefinite matrix `Q` yields a positive-definite matrix. -/
theorem posDef_posSemidef_add_smul_one {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {Q : Matrix ι ι 𝕜} (hQ : Q.PosSemidef) {N₀ : ℝ} (hN₀ : 0 < N₀) :
    (Q + (N₀ : 𝕜) • (1 : Matrix ι ι 𝕜)).PosDef := by
  rw [add_comm]
  exact posDef_smul_one_add_posSemidef hN₀ hQ

end RankOneOuterProduct

/-! ### LMMSE / MMSE–SINR Identities -/

section ShermanMorrisonLMMSE

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

private lemma IsHermitian.star_dotProduct_mulVec_eq_ofReal_re {M : Matrix ι ι 𝕜}
    (hM : M.IsHermitian) (x : ι → 𝕜) :
    star x ⬝ᵥ (M *ᵥ x) = (RCLike.re (star x ⬝ᵥ (M *ᵥ x)) : 𝕜) := by
  refine (RCLike.conj_eq_iff_re.mp ?_).symm
  rw [starRingEnd_apply]
  exact hM.star_dotProduct_mulVec_comm x x

private lemma mse_expand_eq {B : Matrix ι ι 𝕜} (a w : ι → 𝕜) :
    ‖1 - star w ⬝ᵥ a‖ ^ 2 + RCLike.re (star w ⬝ᵥ (B *ᵥ w)) =
      1 - 2 * RCLike.re (star w ⬝ᵥ a) +
        RCLike.re (star w ⬝ᵥ ((B + vecMulVec a (star a)) *ᵥ w)) := by
  have hnorm :
      ‖1 - star w ⬝ᵥ a‖ ^ 2 =
        1 - 2 * RCLike.re (star w ⬝ᵥ a) + ‖star w ⬝ᵥ a‖ ^ 2 := by
    have hmul :
        (1 - star w ⬝ᵥ a) * starRingEnd 𝕜 (1 - star w ⬝ᵥ a) =
          1 - (star w ⬝ᵥ a + starRingEnd 𝕜 (star w ⬝ᵥ a)) +
            (star w ⬝ᵥ a) * starRingEnd 𝕜 (star w ⬝ᵥ a) := by
      rw [map_sub, map_one]
      ring
    have hre := congrArg RCLike.re hmul
    rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
    conv_rhs at hre =>
      rw [map_add, map_sub, RCLike.one_re, map_add, RCLike.conj_re,
        RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    linarith
  rw [hnorm, add_mulVec, dotProduct_add, map_add,
    ← re_dotProduct_star_vecMulVec_star_mulVec w a]
  ring

variable [DecidableEq ι]

/-- For positive-definite `B`, the quadratic form `RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))` is
nonnegative. -/
theorem PosDef.re_dotProduct_inv_mulVec_nonneg {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    (a : ι → 𝕜) : 0 ≤ RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) :=
  hB.inv.posSemidef.re_dotProduct_nonneg a

/-- For positive-definite `B` and any `a`, `1 + star a ⬝ᵥ (B⁻¹ *ᵥ a) ≠ 0`. -/
theorem PosDef.one_add_star_dotProduct_inv_mulVec_ne_zero {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    (a : ι → 𝕜) : 1 + star a ⬝ᵥ (B⁻¹ *ᵥ a) ≠ 0 := by
  intro h
  have hre := congrArg RCLike.re h
  simp only [map_add, RCLike.one_re, map_zero] at hre
  linarith [hB.re_dotProduct_inv_mulVec_nonneg a]

/-- **LMMSE filter Sherman–Morrison reduction**: for positive-definite `B` and any `a`,
`(B + vecMulVec a (star a))⁻¹ *ᵥ a = (1 + star a ⬝ᵥ (B⁻¹ *ᵥ a))⁻¹ • (B⁻¹ *ᵥ a)`. -/
theorem add_vecMulVec_star_mulVec_inv {B : Matrix ι ι 𝕜} (hB : B.PosDef) (a : ι → 𝕜) :
    (B + vecMulVec a (star a))⁻¹ *ᵥ a =
      (1 + star a ⬝ᵥ (B⁻¹ *ᵥ a))⁻¹ • (B⁻¹ *ᵥ a) := by
  set s : 𝕜 := 1 + star a ⬝ᵥ (B⁻¹ *ᵥ a) with hs_def
  have hs : s ≠ 0 := hB.one_add_star_dotProduct_inv_mulVec_ne_zero a
  have hdot : (star a ᵥ* B⁻¹) ⬝ᵥ a = s - 1 := by
    rw [← dotProduct_mulVec]
    exact eq_sub_of_add_eq' (rfl : 1 + star a ⬝ᵥ (B⁻¹ *ᵥ a) = s)
  rw [hB.inv_add_vecMulVec_self_star a, sub_mulVec, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, hdot, ← hs_def, smul_smul]
  calc B⁻¹ *ᵥ a - (s⁻¹ * (s - 1)) • (B⁻¹ *ᵥ a)
      = (1 - s⁻¹ * (s - 1)) • (B⁻¹ *ᵥ a) := by module
    _ = s⁻¹ • (B⁻¹ *ᵥ a) := by congr 1; field_simp; ring

private lemma lmmse_filter_identities {B : Matrix ι ι 𝕜} (hB : B.PosDef) (a : ι → 𝕜) :
    let u := (B + vecMulVec a (star a))⁻¹ *ᵥ a
    let γ := RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))
    0 ≤ γ ∧
      star u ⬝ᵥ a = ((γ / (1 + γ) : ℝ) : 𝕜) ∧
      ‖1 - star u ⬝ᵥ a‖ ^ 2 = ((1 + γ)⁻¹) ^ 2 ∧
      RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = γ / (1 + γ) ^ 2 := by
  intro u γ
  have hγ : 0 ≤ γ := hB.re_dotProduct_inv_mulVec_nonneg a
  have h1γ_pos : 0 < 1 + γ := by linarith
  have h1γ_ne : 1 + γ ≠ 0 := h1γ_pos.ne'
  have hquad : star a ⬝ᵥ (B⁻¹ *ᵥ a) = (γ : 𝕜) :=
    hB.inv.isHermitian.star_dotProduct_mulVec_eq_ofReal_re a
  have hu : u = (((1 + γ)⁻¹ : ℝ) : 𝕜) • (B⁻¹ *ᵥ a) := by
    have hs : 1 + star a ⬝ᵥ (B⁻¹ *ᵥ a) = ((1 + γ : ℝ) : 𝕜) := by
      rw [hquad, RCLike.ofReal_add, RCLike.ofReal_one]
    rw [show u = (B + vecMulVec a (star a))⁻¹ *ᵥ a from rfl,
      add_vecMulVec_star_mulVec_inv hB a, hs, RCLike.ofReal_inv]
  have hua : star u ⬝ᵥ a = ((γ / (1 + γ) : ℝ) : 𝕜) := by
    have hstar_Binv : star (B⁻¹ *ᵥ a) ⬝ᵥ a = (γ : 𝕜) := by
      calc star (B⁻¹ *ᵥ a) ⬝ᵥ a
          = star (star a ⬝ᵥ (B⁻¹ *ᵥ a)) := star_dotProduct (B⁻¹ *ᵥ a) a
        _ = star (γ : 𝕜) := by rw [hquad]
        _ = (γ : 𝕜) := by rw [← starRingEnd_apply, RCLike.conj_ofReal]
    rw [hu, star_smul, ← starRingEnd_apply, RCLike.conj_ofReal, smul_dotProduct, hstar_Binv,
      smul_eq_mul, ← RCLike.ofReal_mul, inv_mul_eq_div]
  have h1ua : ‖1 - star u ⬝ᵥ a‖ ^ 2 = ((1 + γ)⁻¹) ^ 2 := by
    have hsub : (1 : 𝕜) - star u ⬝ᵥ a = (((1 + γ)⁻¹ : ℝ) : 𝕜) := by
      rw [hua, ← RCLike.ofReal_one, ← RCLike.ofReal_sub]
      congr 1
      field_simp
      ring
    rw [hsub, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h1γ_pos)]
  have huBu : RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = γ / (1 + γ) ^ 2 := by
    have hBu : B *ᵥ u = (((1 + γ)⁻¹ : ℝ) : 𝕜) • a := by
      rw [hu, mulVec_smul, mulVec_mulVec,
        mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hB)), one_mulVec]
    rw [hBu, dotProduct_smul, smul_eq_mul, hua, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    field_simp
  exact ⟨hγ, hua, h1ua, huBu⟩

/-- **LMMSE minimum mean-squared error identity**: for positive-definite `B` and any `a`, setting
`u := (B + vecMulVec a (star a))⁻¹ *ᵥ a` and `γ := RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))`,
`‖1 - star u ⬝ᵥ a‖ ^ 2 + RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = (1 + γ)⁻¹`. -/
theorem lmmse_mse_eq_inv_one_add_sinr {B : Matrix ι ι 𝕜} (hB : B.PosDef) (a : ι → 𝕜) :
    ‖1 - star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ a‖ ^ 2 +
        RCLike.re (star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ
          (B *ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a))) =
      (1 + RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)))⁻¹ := by
  obtain ⟨hγ, _, h1ua, huBu⟩ := lmmse_filter_identities hB a
  set γ := RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))
  have h1γ_ne : 1 + γ ≠ 0 := (by linarith : 0 < 1 + γ).ne'
  rw [h1ua, huBu]
  field_simp

/-- **LMMSE output SINR product identity**: for positive-definite `B` and any `a`, setting
`u := (B + vecMulVec a (star a))⁻¹ *ᵥ a` and `γ := RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))`,
`‖star u ⬝ᵥ a‖ ^ 2 = γ * RCLike.re (star u ⬝ᵥ (B *ᵥ u))`. -/
theorem lmmse_sinr_eq {B : Matrix ι ι 𝕜} (hB : B.PosDef) (a : ι → 𝕜) :
    ‖star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ a‖ ^ 2 =
      RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) *
        RCLike.re (star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ
          (B *ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a))) := by
  obtain ⟨hγ, hua, _, huBu⟩ := lmmse_filter_identities hB a
  set γ := RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))
  have h1γ_ne : 1 + γ ≠ 0 := (by linarith : 0 < 1 + γ).ne'
  rw [hua, RCLike.norm_ofReal, sq_abs, huBu]
  field_simp

/-- **LMMSE output SINR quotient identity**: for positive-definite `B` and nonzero `a`, setting
`u := (B + vecMulVec a (star a))⁻¹ *ᵥ a`,
`‖star u ⬝ᵥ a‖ ^ 2 / RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))`. -/
theorem lmmse_sinr_div_eq {B : Matrix ι ι 𝕜} (hB : B.PosDef) {a : ι → 𝕜} (ha : a ≠ 0) :
    ‖star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ a‖ ^ 2 /
        RCLike.re (star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ
          (B *ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a))) =
      RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) := by
  obtain ⟨_, _, _, huBu⟩ := lmmse_filter_identities hB a
  have hγ_pos : 0 < RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) := hB.inv.re_dotProduct_pos ha
  have h1γ_pos : 0 < 1 + RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) := by linarith
  have hden_ne :
      RCLike.re (star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ
        (B *ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a))) ≠ 0 := by
    rw [huBu]
    exact div_ne_zero hγ_pos.ne' (pow_ne_zero 2 h1γ_pos.ne')
  rw [lmmse_sinr_eq hB a, mul_div_cancel_right₀ _ hden_ne]

/-- **Exact quadratic MSE excess identity**: for positive-definite `B` and `u := M⁻¹ *ᵥ a` with
`M := B + vecMulVec a (star a)`, `MSE(v) - MSE(u) = RCLike.re (star (v - u) ⬝ᵥ (M *ᵥ (v - u)))`. -/
theorem mse_sub_lmmse_eq {B : Matrix ι ι 𝕜} (hB : B.PosDef) (a v : ι → 𝕜) :
    (‖1 - star v ⬝ᵥ a‖ ^ 2 + RCLike.re (star v ⬝ᵥ (B *ᵥ v))) -
        (‖1 - star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ a‖ ^ 2 +
          RCLike.re (star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ
            (B *ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a)))) =
      RCLike.re (star (v - (B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ
        ((B + vecMulVec a (star a)) *ᵥ (v - (B + vecMulVec a (star a))⁻¹ *ᵥ a))) := by
  set M : Matrix ι ι 𝕜 := B + vecMulVec a (star a)
  set u : ι → 𝕜 := M⁻¹ *ᵥ a
  have hM : M.PosDef := hB.add_posSemidef (posSemidef_vecMulVec_self_star a)
  have hMu : M *ᵥ u = a := by
    rw [show u = M⁻¹ *ᵥ a from rfl, mulVec_mulVec,
      mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hM)), one_mulVec]
  rw [mse_expand_eq (B := B) a v, mse_expand_eq (B := B) a u]
  change (1 - 2 * RCLike.re (star v ⬝ᵥ a) + RCLike.re (star v ⬝ᵥ (M *ᵥ v))) -
      (1 - 2 * RCLike.re (star u ⬝ᵥ a) + RCLike.re (star u ⬝ᵥ (M *ᵥ u))) =
    RCLike.re (star (v - u) ⬝ᵥ (M *ᵥ (v - u)))
  rw [← hMu]
  have hsym : RCLike.re (star u ⬝ᵥ (M *ᵥ v)) = RCLike.re (star v ⬝ᵥ (M *ᵥ u)) := by
    rw [← hM.isHermitian.star_dotProduct_mulVec_comm v u, ← starRingEnd_apply, RCLike.conj_re]
  have hexp :
      RCLike.re (star (v - u) ⬝ᵥ (M *ᵥ (v - u))) =
        RCLike.re (star v ⬝ᵥ (M *ᵥ v)) - 2 * RCLike.re (star v ⬝ᵥ (M *ᵥ u)) +
          RCLike.re (star u ⬝ᵥ (M *ᵥ u)) := by
    simp only [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, map_sub]
    linarith
  linarith

/-- **Global MSE optimality of the LMMSE filter**: for positive-definite `B` and any `a, v`,
`MSE(u) ≤ MSE(v)` where `u := (B + vecMulVec a (star a))⁻¹ *ᵥ a`. -/
theorem mse_ge_lmmse {B : Matrix ι ι 𝕜} (hB : B.PosDef) (a v : ι → 𝕜) :
    ‖1 - star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ a‖ ^ 2 +
        RCLike.re (star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ
          (B *ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a))) ≤
      ‖1 - star v ⬝ᵥ a‖ ^ 2 + RCLike.re (star v ⬝ᵥ (B *ᵥ v)) := by
  have hM : (B + vecMulVec a (star a)).PosDef :=
    hB.add_posSemidef (posSemidef_vecMulVec_self_star a)
  have hnonneg := hM.posSemidef.re_dotProduct_nonneg (v - (B + vecMulVec a (star a))⁻¹ *ᵥ a)
  rw [← mse_sub_lmmse_eq hB a v] at hnonneg
  linarith

/-- **Unique MSE optimality of the LMMSE filter**: `MSE(v) = MSE(u)` if and only if
`v = (B + vecMulVec a (star a))⁻¹ *ᵥ a`. -/
theorem mse_eq_lmmse_iff {B : Matrix ι ι 𝕜} (hB : B.PosDef) (a v : ι → 𝕜) :
    ‖1 - star v ⬝ᵥ a‖ ^ 2 + RCLike.re (star v ⬝ᵥ (B *ᵥ v)) =
        ‖1 - star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ a‖ ^ 2 +
          RCLike.re (star ((B + vecMulVec a (star a))⁻¹ *ᵥ a) ⬝ᵥ
            (B *ᵥ ((B + vecMulVec a (star a))⁻¹ *ᵥ a))) ↔
      v = (B + vecMulVec a (star a))⁻¹ *ᵥ a := by
  set M : Matrix ι ι 𝕜 := B + vecMulVec a (star a)
  set u : ι → 𝕜 := M⁻¹ *ᵥ a
  have hM : M.PosDef := hB.add_posSemidef (posSemidef_vecMulVec_self_star a)
  constructor
  · intro heq
    have hzero : RCLike.re (star (v - u) ⬝ᵥ (M *ᵥ (v - u))) = 0 := by
      rw [← mse_sub_lmmse_eq hB a v, heq, sub_self]
    by_contra hne
    exact (hM.re_dotProduct_pos (sub_ne_zero.mpr hne)).ne' hzero
  · rintro rfl
    rfl

/-- **Generalized Cauchy–Schwarz SINR bound**: for positive-definite `B` and any vectors `a, v`,
`‖star v ⬝ᵥ a‖ ^ 2 ≤ RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) * RCLike.re (star v ⬝ᵥ (B *ᵥ v))`. -/
theorem sinr_le_lmmse {B : Matrix ι ι 𝕜} (hB : B.PosDef) (a v : ι → 𝕜) :
    ‖star v ⬝ᵥ a‖ ^ 2 ≤
      RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) * RCLike.re (star v ⬝ᵥ (B *ᵥ v)) := by
  by_cases hv : v = 0
  · subst hv
    simp only [star_zero, zero_dotProduct, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mulVec_zero, dotProduct_zero, map_zero, mul_zero, le_refl]
  · set w : ι → 𝕜 := B⁻¹ *ᵥ a
    set z : 𝕜 := star v ⬝ᵥ a
    set q : ℝ := RCLike.re (star v ⬝ᵥ (B *ᵥ v))
    set γ : ℝ := RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))
    have hq_pos : 0 < q := hB.re_dotProduct_pos hv
    have hB_det : IsUnit B.det := isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hB)
    have hBw : B *ᵥ w = a := by
      rw [show w = B⁻¹ *ᵥ a from rfl, mulVec_mulVec, mul_nonsing_inv B hB_det, one_mulVec]
    have hza : star z = star a ⬝ᵥ v := by
      dsimp only [z]
      rw [star_dotProduct v a, star_star]
    have hwBv : star w ⬝ᵥ (B *ᵥ v) = star z := by
      calc star w ⬝ᵥ (B *ᵥ v)
          = (star a ᵥ* B⁻¹) ⬝ᵥ (B *ᵥ v) := by rw [star_mulVec, hB.inv.isHermitian.eq]
        _ = ((star a ᵥ* B⁻¹) ᵥ* B) ⬝ᵥ v := dotProduct_mulVec (star a ᵥ* B⁻¹) B v
        _ = (star a ᵥ* (B⁻¹ * B)) ⬝ᵥ v := by rw [vecMul_vecMul]
        _ = star a ⬝ᵥ v := by rw [nonsing_inv_mul B hB_det, vecMul_one]
        _ = star z := hza.symm
    have hwBw_re : RCLike.re (star w ⬝ᵥ (B *ᵥ w)) = γ := by
      have h : star w ⬝ᵥ (B *ᵥ w) = star (star a ⬝ᵥ (B⁻¹ *ᵥ a)) := by
        rw [hBw]
        exact star_dotProduct w a
      rw [h, ← starRingEnd_apply, RCLike.conj_re]
    have hnonneg :
        0 ≤ RCLike.re (star ((q : 𝕜) • w - z • v) ⬝ᵥ (B *ᵥ ((q : 𝕜) • w - z • v))) :=
      hB.posSemidef.re_dotProduct_nonneg ((q : 𝕜) • w - z • v)
    have hexpand :
        RCLike.re (star ((q : 𝕜) • w - z • v) ⬝ᵥ (B *ᵥ ((q : 𝕜) • w - z • v))) =
          q * (γ * q - ‖z‖ ^ 2) := by
      have h1 :
          star ((q : 𝕜) • w - z • v) ⬝ᵥ (B *ᵥ ((q : 𝕜) • w - z • v)) =
            (q : 𝕜) * (q : 𝕜) * (star w ⬝ᵥ (B *ᵥ w)) -
              (q : 𝕜) * (z * star z) - (q : 𝕜) * (star z * z) +
              (star z * z) * (star v ⬝ᵥ (B *ᵥ v)) := by
        have hqstar : star (q : 𝕜) = (q : 𝕜) := RCLike.conj_ofReal q
        have hvz : star v ⬝ᵥ a = z := rfl
        rw [star_sub, star_smul, star_smul, hqstar, mulVec_sub, mulVec_smul, mulVec_smul, hBw,
          sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
          smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, hwBv]
        simp only [smul_eq_mul]
        rw [hvz]
        ring
      have hzz : RCLike.re (z * star z) = ‖z‖ ^ 2 := by
        rw [← starRingEnd_apply, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      have hzz' : RCLike.re (star z * z) = ‖z‖ ^ 2 := by
        rw [mul_comm, hzz]
      have hfirst : RCLike.re ((q : 𝕜) * (q : 𝕜) * (star w ⬝ᵥ (B *ᵥ w))) = q * q * γ := by
        rw [← RCLike.ofReal_mul, RCLike.re_ofReal_mul, hwBw_re]
      have hlast : RCLike.re (star z * z * (star v ⬝ᵥ (B *ᵥ v))) = ‖z‖ ^ 2 * q := by
        have hmul : star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
          rw [mul_comm, ← starRingEnd_apply, RCLike.mul_conj, ← RCLike.ofReal_pow]
        rw [hmul, RCLike.re_ofReal_mul]
      rw [h1]
      simp only [map_add, map_sub, RCLike.re_ofReal_mul, hzz, hzz', hfirst, hlast]
      ring
    rw [hexpand] at hnonneg
    nlinarith

/-- **Generalized Cauchy–Schwarz SINR ratio bound**: for positive-definite `B`, any `a`, and
nonzero `v`,
`‖star v ⬝ᵥ a‖ ^ 2 / RCLike.re (star v ⬝ᵥ (B *ᵥ v)) ≤ RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a))`. -/
theorem sinr_div_le_lmmse {B : Matrix ι ι 𝕜} (hB : B.PosDef) (a : ι → 𝕜)
    {v : ι → 𝕜} (hv : v ≠ 0) :
    ‖star v ⬝ᵥ a‖ ^ 2 / RCLike.re (star v ⬝ᵥ (B *ᵥ v)) ≤
      RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) := by
  rw [div_le_iff₀ (hB.re_dotProduct_pos hv)]
  exact sinr_le_lmmse hB a v

end ShermanMorrisonLMMSE

/-! ### Concrete Non-Real Complex `2 × 2` Witnesses -/

section HermitianLogDetWitnesses

/-- **Non-real complex `2 × 2` strict `log (re det)` tangent witness**:
for `A = ![![2, I], ![-I, 2]]` (`det A = 3`) and `B = ![![3, -2 * I], ![2 * I, 3]]`
(`det B = 5`), both are non-real complex Hermitian positive-definite matrices with `A ≠ B`,
`RCLike.re ((A⁻¹ * (B - A)).trace) = 10 / 3`, and
`Real.log (RCLike.re B.det) < Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (B - A)).trace)`. -/
theorem hermitianLogDet_strict_tangent_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![3, -2 * Complex.I], ![2 * Complex.I, 3]]
    A.PosDef ∧
      B.PosDef ∧
      A 0 1 ∉ Set.range ((↑) : ℝ → ℂ) ∧
      B 0 1 ∉ Set.range ((↑) : ℝ → ℂ) ∧
      A ≠ B ∧
      RCLike.re A.det = 3 ∧
      RCLike.re B.det = 5 ∧
      RCLike.re ((A⁻¹ * (B - A)).trace) = 10 / 3 ∧
      Real.log (RCLike.re B.det) <
        Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (B - A)).trace) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
  set B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![3, -2 * Complex.I], ![2 * Complex.I, 3]]
  have hAherm : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hBherm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hAdet : A.det = 3 := by
    simp [A, det_fin_two, Complex.I_mul_I]
    norm_num
  have hBdet : B.det = 5 := by
    simp only [B, det_fin_two_of]
    calc (3 : ℂ) * 3 - (-2 * Complex.I) * (2 * Complex.I)
        = 9 + 4 * (Complex.I * Complex.I) := by ring
      _ = 5 := by rw [Complex.I_mul_I]; norm_num
  have hAtr : A.trace = 4 := by simp [A, trace_fin_two]; norm_num
  have hBtr : B.trace = 6 := by simp [B, trace_fin_two]; norm_num
  have hA : A.PosDef := hAherm.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by
    rw [hAtr, hAdet]
    exact ⟨by norm_num, by norm_num⟩)
  have hB : B.PosDef := hBherm.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by
    rw [hBtr, hBdet]
    exact ⟨by norm_num, by norm_num⟩)
  have hne : A ≠ B := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B] at h00
  have hA01 : A 0 1 ∉ Set.range ((↑) : ℝ → ℂ) := by
    rintro ⟨r, hr⟩
    have him := congrArg Complex.im hr
    simp [A] at him
  have hB01 : B 0 1 ∉ Set.range ((↑) : ℝ → ℂ) := by
    rintro ⟨r, hr⟩
    have him := congrArg Complex.im hr
    simp [B] at him
  have hAinv : A⁻¹ = (1 / 3 : ℂ) • Matrix.of ![![2, -Complex.I], ![Complex.I, 2]] := by
    rw [inv_def, hAdet, Ring.inverse_eq_inv, one_div]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A, adjugate_fin_two]
  have htr_re : RCLike.re ((A⁻¹ * (B - A)).trace) = 10 / 3 := by
    rw [hAinv, smul_mul_assoc, trace_smul]
    have htr_num :
        (Matrix.of ![![(2 : ℂ), -Complex.I], ![Complex.I, 2]] * (B - A)).trace = 10 := by
      simp only [B, A, trace_fin_two]
      simp
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [htr_num, smul_eq_mul]
    norm_num
  refine ⟨hA, hB, hA01, hB01, hne, ?_, ?_, htr_re,
    hA.log_re_det_lt_add_re_trace_mul_sub hB hne⟩
  · rw [hAdet]; norm_num
  · rw [hBdet]; norm_num

/-- **Non-real complex `2 × 2` LMMSE and MMSE–SINR witness**:
for `B = ![![2, I], ![-I, 2]]` and `a = ![1, I]`, we have `B.PosDef`, `B⁻¹ *ᵥ a = a`,
`γ = RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) = 2`, `u = (B + vecMulVec a (star a))⁻¹ *ᵥ a = (1 / 3) • a`,
`MSE(u) = (1 + 2)⁻¹ = 1 / 3`, `‖star u ⬝ᵥ a‖ ^ 2 / RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = 2`, and
suboptimal `v = ![1, 0]` satisfies `MSE(u) < MSE(v) = 2` and
`‖star v ⬝ᵥ a‖ ^ 2 = 1 < 4 = γ * RCLike.re (star v ⬝ᵥ (B *ᵥ v))`. -/
theorem lmmse_sinr_witness_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
    let a : Fin 2 → ℂ := ![1, Complex.I]
    let u : Fin 2 → ℂ := (B + vecMulVec a (star a))⁻¹ *ᵥ a
    let v : Fin 2 → ℂ := ![1, 0]
    B.PosDef ∧
      B 0 1 ∉ Set.range ((↑) : ℝ → ℂ) ∧
      a 1 ∉ Set.range ((↑) : ℝ → ℂ) ∧
      RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) = 2 ∧
      ‖1 - star u ⬝ᵥ a‖ ^ 2 + RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = (1 + 2 : ℝ)⁻¹ ∧
      ‖star u ⬝ᵥ a‖ ^ 2 / RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = 2 ∧
      ‖1 - star u ⬝ᵥ a‖ ^ 2 + RCLike.re (star u ⬝ᵥ (B *ᵥ u)) <
        ‖1 - star v ⬝ᵥ a‖ ^ 2 + RCLike.re (star v ⬝ᵥ (B *ᵥ v)) ∧
      ‖star v ⬝ᵥ a‖ ^ 2 ≤
        RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) * RCLike.re (star v ⬝ᵥ (B *ᵥ v)) := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
  set a : Fin 2 → ℂ := ![1, Complex.I]
  set u : Fin 2 → ℂ := (B + vecMulVec a (star a))⁻¹ *ᵥ a
  set v : Fin 2 → ℂ := ![1, 0]
  have hBherm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hBdet : B.det = 3 := by
    simp [B, det_fin_two, Complex.I_mul_I]
    norm_num
  have hBtr : B.trace = 4 := by simp [B, trace_fin_two]; norm_num
  have hB : B.PosDef := hBherm.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by
    rw [hBtr, hBdet]
    exact ⟨by norm_num, by norm_num⟩)
  have hB01 : B 0 1 ∉ Set.range ((↑) : ℝ → ℂ) := by
    rintro ⟨r, hr⟩
    have him := congrArg Complex.im hr
    simp [B] at him
  have ha1 : a 1 ∉ Set.range ((↑) : ℝ → ℂ) := by
    rintro ⟨r, hr⟩
    have him := congrArg Complex.im hr
    simp [a] at him
  have hBa : B *ᵥ a = a := by
    ext i
    fin_cases i
    · simp [B, a, mulVec, dotProduct, Complex.I_mul_I]; norm_num
    · simp [B, a, mulVec, dotProduct]; ring
  have hBinva : B⁻¹ *ᵥ a = a := by
    calc B⁻¹ *ᵥ a = B⁻¹ *ᵥ (B *ᵥ a) := by rw [hBa]
      _ = a := by
          rw [mulVec_mulVec,
            nonsing_inv_mul B (isUnit_iff_ne_zero.mpr (posDef_det_ne_zero hB)), one_mulVec]
  have hγ : RCLike.re (star a ⬝ᵥ (B⁻¹ *ᵥ a)) = 2 := by
    rw [hBinva]
    simp [a, dotProduct]
    norm_num
  have ha_ne : a ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [a] at h0
  have hmse_u :
      ‖1 - star u ⬝ᵥ a‖ ^ 2 + RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = (1 + 2 : ℝ)⁻¹ := by
    rw [lmmse_mse_eq_inv_one_add_sinr hB a, hγ]
  have hsinr_u : ‖star u ⬝ᵥ a‖ ^ 2 / RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = 2 := by
    rw [lmmse_sinr_div_eq hB ha_ne, hγ]
  have hmse_v :
      ‖1 - star v ⬝ᵥ a‖ ^ 2 + RCLike.re (star v ⬝ᵥ (B *ᵥ v)) = 2 := by
    have hva : star v ⬝ᵥ a = 1 := by simp [v, a, dotProduct]
    have hvBv : RCLike.re (star v ⬝ᵥ (B *ᵥ v)) = 2 := by
      simp [v, B, mulVec, dotProduct]
    rw [hva, hvBv]
    norm_num
  refine ⟨hB, hB01, ha1, hγ, hmse_u, hsinr_u, ?_, sinr_le_lmmse hB a v⟩
  rw [hmse_u, hmse_v]
  norm_num

/-- **Sharpness witness at a singular rank-one complex Hermitian matrix**:
for `A = ![![3 / 2, I], ![-I, 3 / 2]]` (`PosDef`, `det A = 5 / 4`) and
`S = (1 / 4 : ℂ) • vecMulVec ![1, -I] (star ![1, -I])` (`PosSemidef`, rank 1, `det S = 0`,
`¬ S.PosDef`), totalized `Real.log (RCLike.re S.det) = Real.log 0 = 0` exceeds
`Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (S - A)).trace) = Real.log (5 / 4) - 9 / 5`. -/
theorem not_log_re_det_le_add_re_trace_mul_sub_singular_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![3 / 2, Complex.I], ![-Complex.I, 3 / 2]]
    let w : Fin 2 → ℂ := ![1, -Complex.I]
    let S : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • vecMulVec w (star w)
    A.PosDef ∧
      S.PosSemidef ∧ ¬ S.PosDef ∧ S ≠ 0 ∧
      A 0 1 ∉ Set.range ((↑) : ℝ → ℂ) ∧
      S 0 1 ∉ Set.range ((↑) : ℝ → ℂ) ∧
      ¬ (Real.log (RCLike.re S.det) ≤
          Real.log (RCLike.re A.det) + RCLike.re ((A⁻¹ * (S - A)).trace)) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![3 / 2, Complex.I], ![-Complex.I, 3 / 2]]
  set w : Fin 2 → ℂ := ![1, -Complex.I]
  set S : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • vecMulVec w (star w)
  have hS_eq :
      S = Matrix.of ![![(1 / 4 : ℂ), Complex.I / 4], ![-Complex.I / 4, 1 / 4]] := by
    refine Matrix.ext (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    · dsimp only [S]; rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]; simp [w]
    · dsimp only [S]; rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]; simp [w]; ring
    · dsimp only [S]; rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]; simp [w]; ring
    · dsimp only [S]; rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      simp [w, Complex.I_mul_I]
  have hAherm : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAdet : A.det = 5 / 4 := by
    simp [A, det_fin_two, Complex.I_mul_I]
    norm_num
  have hAtr : A.trace = 3 := by simp [A, trace_fin_two]
  have hA : A.PosDef := hAherm.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by
    rw [hAtr, hAdet]
    exact ⟨by norm_num, by norm_num⟩)
  have hSpsd : S.PosSemidef := by
    rw [show S = (1 / 4 : ℝ) • vecMulVec w (star w) from by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      norm_num [S]]
    exact (posSemidef_vecMulVec_self_star w).smul (by norm_num)
  have hSdet : S.det = 0 := by
    rw [hS_eq]
    simp only [det_fin_two_of]
    calc (1 / 4 : ℂ) * (1 / 4) - (Complex.I / 4) * (-Complex.I / 4)
        = 1 / 16 + (Complex.I ^ 2) / 16 := by ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  have hSnpd : ¬ S.PosDef := fun hpd ↦ by
    have hpos := hpd.re_det_pos_rclike
    rw [hSdet, map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hSne : S ≠ 0 := fun h ↦ by
    rw [hS_eq] at h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have hA01 : A 0 1 ∉ Set.range ((↑) : ℝ → ℂ) := by
    rintro ⟨r, hr⟩
    have him := congrArg Complex.im hr
    simp [A] at him
  have hS01 : S 0 1 ∉ Set.range ((↑) : ℝ → ℂ) := by
    rintro ⟨r, hr⟩
    rw [hS_eq] at hr
    have him := congrArg Complex.im hr
    simp at him
  have hAinv : A⁻¹ = (4 / 5 : ℂ) • Matrix.of ![![3 / 2, -Complex.I], ![Complex.I, 3 / 2]] := by
    rw [inv_def, hAdet, Ring.inverse_eq_inv]
    congr 1
    · norm_num
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [A, adjugate_fin_two]
  have htr_re : RCLike.re ((A⁻¹ * (S - A)).trace) = -9 / 5 := by
    rw [hAinv, hS_eq, smul_mul_assoc, trace_smul]
    have htr_num :
        (Matrix.of ![![(3 / 2 : ℂ), -Complex.I], ![Complex.I, 3 / 2]] *
          (Matrix.of ![![(1 / 4 : ℂ), Complex.I / 4], ![-Complex.I / 4, 1 / 4]] - A)).trace =
          -9 / 4 := by
      simp only [A, trace_fin_two]
      simp
      ring_nf
      rw [Complex.I_sq]
      norm_num
    rw [htr_num, smul_eq_mul]
    norm_num
  refine ⟨hA, hSpsd, hSnpd, hSne, hA01, hS01, ?_⟩
  rw [hSdet, map_zero, Real.log_zero, htr_re,
    show RCLike.re A.det = 5 / 4 by rw [hAdet]; norm_num]
  have hlog_lt : Real.log (5 / 4 : ℝ) < 1 / 4 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num)]
  linarith

end HermitianLogDetWitnesses

end Matrix
