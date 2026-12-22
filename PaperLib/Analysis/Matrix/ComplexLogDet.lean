/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Order.Bounds.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Complex Hermitian Log-Determinant, Loewner Order, Schur Epigraph, and Rank-One Updates

This module develops the analytic and algebraic theory of `Real.log (Complex.re A.det)` and
`Complex.re (C⁻¹ * R).trace` on the cone of complex Hermitian positive-definite matrices, together
with Schur-complement epigraph characterizations, rank-one Sherman–Morrison and matrix determinant
formulas, and exact scalar gain optimization for sequential rank-one covariance updates.

## Main declarations

- **Hermitian determinant and trace inner product (`HermitianDetTrace`)**:
  `Matrix.IsHermitian.im_det_eq_zero`, `Matrix.PosDef.complex_re_det_pos`,
  `Matrix.PosDef.det_eq_ofReal_re_det`, `Matrix.IsHermitian.im_star_dotProduct_mulVec_mul_self`
  (and re-exporting `Matrix.PosSemidef.re_trace_mul_nonneg` from
  `PaperLib.Analysis.Matrix.SkewHermitianSpectral`).
- **Tangent inequality and Loewner monotonicity (`HermitianLogDetOrder`)**:
  `Matrix.re_log_det_le_add_re_trace_mul_sub`, `Matrix.re_log_det_lt_add_re_trace_mul_sub`,
  `Matrix.re_log_det_eq_add_re_trace_mul_sub_iff`, `Matrix.re_trace_inv_mul_le_of_le`,
  `Matrix.re_log_det_le_of_le`, `Matrix.re_log_det_lt_of_posDef_sub`,
  `Matrix.re_log_det_add_posDef_gt`.
- **Schur-complement epigraph (`SchurComplementEpigraph`)**:
  `Matrix.fromBlocks_one_posSemidef_iff`, `Matrix.fromBlocks_inv_one_posSemidef`,
  `Matrix.re_trace_inv_mul_le_of_fromBlocks`, `Matrix.isLeast_re_trace_fromBlocks`.
- **Rank-one updates and sequential SBL gain (`RankOneShermanMorrison`)**:
  `Matrix.det_add_smul_vecMulVec_star`, `Matrix.add_smul_vecMulVec_star_inv`,
  `Matrix.PosDef.add_smul_vecMulVec_star`, `Matrix.PosDef.re_star_dotProduct_inv_mulVec_nonneg`,
  `Matrix.re_log_det_add_re_trace_inv_mul_rankOne`, `Matrix.sblRankOneGain`,
  `Matrix.sblRankOneOptGamma`, `Matrix.sblRankOneGain_def`, `Matrix.sblRankOneOptGamma_def`,
  `Matrix.sblRankOneGain_zero`, `Matrix.sblRankOneOptGamma_nonneg`, `Matrix.sblRankOneGain_opt`,
  `Matrix.sblRankOneGain_opt_le`, `Matrix.sblRankOneGain_opt_nonpos`,
  `Matrix.sblRankOneGain_opt_eq_zero_iff`, `Matrix.sblRankOneGain_opt_antitone_ratio`,
  `Matrix.antitone_sblRankOneGain_opt_one`.
- **Witnesses (`ComplexLogDetWitnesses`)**:
  `Matrix.complexLogDet_tangent_finTwo_witness`, `Matrix.schur_fromBlocks_finTwo_witness`.

## References

* Rohan R. Pote, Bhaskar D. Rao, *Maximum Likelihood-based Gridless DoA Estimation Using
  Structured Covariance Matrix Recovery and SBL with Grid Refinement*, arXiv:2210.03266 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### Complex Hermitian Determinant and Quadratic-Form Reality -/

section HermitianDetTrace

private lemma isHermitian_det_eq_ofReal_prod_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.det = ((∏ i, hA.eigenvalues i : ℝ) : ℂ) := by
  simpa [← Complex.ofReal_prod] using hA.det_eq_prod_eigenvalues

/-- The determinant of a complex Hermitian matrix has zero imaginary part. -/
private theorem IsHermitian.im_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Complex.im A.det = 0 := by
  rw [isHermitian_det_eq_ofReal_prod_eigenvalues hA, Complex.ofReal_im]

/-- The determinant of a complex positive-definite matrix has strictly positive real part. -/
theorem PosDef.complex_re_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < Complex.re A.det := by
  rw [isHermitian_det_eq_ofReal_prod_eigenvalues hA.isHermitian, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

/-- The determinant of a complex positive-definite matrix equals the real coercion of its real
part. -/
theorem PosDef.det_eq_ofReal_re_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : A.det = (Complex.re A.det : ℂ) :=
  Complex.ext rfl hA.isHermitian.im_det_eq_zero

/-- The Hermitian quadratic form `star x ⬝ᵥ A *ᵥ x` of a complex Hermitian matrix has zero
imaginary part. -/
theorem IsHermitian.im_star_dotProduct_mulVec_mul_self {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    Complex.im (star x ⬝ᵥ A *ᵥ x) = 0 :=
  hA.im_star_dotProduct_mulVec_self x

end HermitianDetTrace

/-! ### Tangent Inequality and Loewner Monotonicity for Complex `log Re det` -/

section HermitianLogDetOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posDef_isUnit_det {A : Matrix ι ι ℂ} (hA : A.PosDef) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit

private lemma eq_one_of_eigenvalues_eq_one_complex {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (heig : ∀ i, hM.eigenvalues i = 1) : M = 1 := by
  conv_lhs => rw [hM.spectral_theorem]
  have hdiag : diagonal (RCLike.ofReal ∘ hM.eigenvalues) = (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [heig i]
    · simp [hij]
  rw [Unitary.conjStarAlgAut_apply, hdiag, mul_one]
  exact Unitary.coe_mul_star_self hM.eigenvectorUnitary

private lemma re_log_det_eq_sum_log_eigenvalues_complex {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    Real.log (Complex.re M.det) = ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i) := by
  rw [isHermitian_det_eq_ofReal_prod_eigenvalues hM.isHermitian, Complex.ofReal_re]
  exact Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne'

private lemma re_log_det_le_re_trace_sub_card_complex {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    Real.log (Complex.re M.det) ≤ Complex.re M.trace - Fintype.card ι := by
  have htr : Complex.re M.trace = ∑ i, hM.isHermitian.eigenvalues i := by
    rw [hM.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  rw [re_log_det_eq_sum_log_eigenvalues_complex hM, htr]
  calc ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i)
      ≤ ∑ i : ι, (hM.isHermitian.eigenvalues i - 1) :=
        Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)
    _ = (∑ i : ι, hM.isHermitian.eigenvalues i) - Fintype.card ι := by
        simp [Finset.sum_sub_distrib]

private lemma re_log_det_lt_re_trace_sub_card_complex {M : Matrix ι ι ℂ} (hM : M.PosDef)
    (hne : M ≠ 1) :
    Real.log (Complex.re M.det) < Complex.re M.trace - Fintype.card ι := by
  have htr : Complex.re M.trace = ∑ i, hM.isHermitian.eigenvalues i := by
    rw [hM.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, hM.isHermitian.eigenvalues i ≠ 1 := by
    by_contra hall; push Not at hall
    exact hne (eq_one_of_eigenvalues_eq_one_complex hM.isHermitian hall)
  rw [re_log_det_eq_sum_log_eigenvalues_complex hM, htr]
  calc ∑ i : ι, Real.log (hM.isHermitian.eigenvalues i)
      < ∑ i : ι, (hM.isHermitian.eigenvalues i - 1) :=
        Finset.sum_lt_sum (fun i _ ↦ Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i))
          ⟨i₀, Finset.mem_univ i₀, Real.log_lt_sub_one_of_pos (hM.eigenvalues_pos i₀) hi₀⟩
    _ = (∑ i : ι, hM.isHermitian.eigenvalues i) - Fintype.card ι := by
        simp [Finset.sum_sub_distrib]

private lemma exists_congruence_posDef_complex {A B : Matrix ι ι ℂ} (hA : A.PosDef)
    (hB : B.PosDef) :
    ∃ M : Matrix ι ι ℂ, M.PosDef ∧
      Real.log (Complex.re B.det) - Real.log (Complex.re A.det) =
        Real.log (Complex.re M.det) ∧
      Complex.re (A⁻¹ * (B - A)).trace = Complex.re M.trace - Fintype.card ι ∧
      (M = 1 ↔ A = B) := by
  set S : Matrix ι ι ℂ := CFC.sqrt A
  set Sinv : Matrix ι ι ℂ := S⁻¹
  set M : Matrix ι ι ℂ := Sinv * B * Sinv
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS_unit : IsUnit S := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hS_det_unit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hSinv_unit : IsUnit Sinv := Matrix.isUnit_nonsing_inv_iff.mpr hS_unit
  have hSinv_herm : Sinv.IsHermitian := hS_psd.isHermitian.inv
  have hSSinv : S * Sinv = 1 := Matrix.mul_nonsing_inv S hS_det_unit
  have hSinvS : Sinv * S = 1 := Matrix.nonsing_inv_mul S hS_det_unit
  have hM_pd : M.PosDef := by
    have hstar : star Sinv = Sinv := by rw [star_eq_conjTranspose, hSinv_herm.eq]
    rw [show M = Sinv * B * star Sinv by rw [hstar]]
    exact Matrix.IsUnit.posDef_star_right_conjugate_iff hSinv_unit |>.mpr hB
  have hSMS : S * M * S = B := by
    calc S * M * S = (S * Sinv) * B * (Sinv * S) := by simp only [M, Matrix.mul_assoc]
      _ = B := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
  have hdetB : B.det = A.det * M.det := by
    calc B.det = (S * M * S).det := by rw [hSMS]
      _ = S.det * M.det * S.det := by simp only [det_mul]
      _ = S.det * S.det * M.det := by ring
      _ = (S * S).det * M.det := by rw [← det_mul]
      _ = A.det * M.det := by rw [hS_sq]
  have hre_detB : Complex.re B.det = Complex.re A.det * Complex.re M.det := by
    have h1 : B.det = ((Complex.re A.det * Complex.re M.det : ℝ) : ℂ) := by
      rw [hdetB, Complex.ofReal_mul]
      congr 1
      exacts [hA.det_eq_ofReal_re_det, hM_pd.det_eq_ofReal_re_det]
    rw [h1, Complex.ofReal_re]
  have hlog : Real.log (Complex.re B.det) - Real.log (Complex.re A.det) =
      Real.log (Complex.re M.det) := by
    rw [hre_detB, Real.log_mul hA.complex_re_det_pos.ne' hM_pd.complex_re_det_pos.ne']
    ring
  have hAinv : A⁻¹ = Sinv * Sinv := by
    refine inv_eq_right_inv ?_
    calc A * (Sinv * Sinv) = S * (S * Sinv) * Sinv := by simp only [← hS_sq, Matrix.mul_assoc]
      _ = 1 := by rw [hSSinv, Matrix.mul_one, hSSinv]
  have htr : Complex.re (A⁻¹ * (B - A)).trace = Complex.re M.trace - Fintype.card ι := by
    have htrC : (A⁻¹ * (B - A)).trace = M.trace - (Fintype.card ι : ℂ) := by
      rw [mul_sub, nonsing_inv_mul A (posDef_isUnit_det hA), trace_sub, trace_one, hAinv]
      congr 1
      calc (Sinv * Sinv * B).trace = (Sinv * (Sinv * B)).trace := by rw [Matrix.mul_assoc]
        _ = (Sinv * B * Sinv).trace := Matrix.trace_mul_comm Sinv (Sinv * B)
    rw [htrC, Complex.sub_re, Complex.natCast_re]
  have heq_iff : M = 1 ↔ A = B := by
    refine ⟨fun hM1 ↦ by rw [← hSMS, hM1, Matrix.mul_one, hS_sq], fun hAB ↦ ?_⟩
    subst hAB
    calc M = (Sinv * S) * (S * Sinv) := by simp only [M, ← hS_sq, Matrix.mul_assoc]
      _ = 1 := by rw [hSinvS, hSSinv, Matrix.one_mul]
  exact ⟨M, hM_pd, hlog, htr, heq_iff⟩

/-- **First-order tangent inequality for complex `log Re det`**: for all complex positive-definite
matrices `A` and `B`,
`Real.log (Complex.re B.det) ≤ Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace`. -/
theorem re_log_det_le_add_re_trace_mul_sub {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log (Complex.re B.det) ≤
      Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace := by
  obtain ⟨M, hM, hlog, htr, _⟩ := exists_congruence_posDef_complex hA hB
  linarith [re_log_det_le_re_trace_sub_card_complex hM]

/-- **Strict first-order tangent inequality for complex `log Re det`**: for distinct complex
positive-definite matrices `A ≠ B`,
`Real.log (Complex.re B.det) < Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace`. -/
theorem re_log_det_lt_add_re_trace_mul_sub {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hne : A ≠ B) :
    Real.log (Complex.re B.det) <
      Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace := by
  obtain ⟨M, hM, hlog, htr, heq_iff⟩ := exists_congruence_posDef_complex hA hB
  linarith [re_log_det_lt_re_trace_sub_card_complex hM fun h1 ↦ hne (heq_iff.mp h1)]

/-- Equality in `re_log_det_le_add_re_trace_mul_sub` holds iff `A = B`. -/
theorem re_log_det_eq_add_re_trace_mul_sub_iff {A B : Matrix ι ι ℂ} (hA : A.PosDef)
    (hB : B.PosDef) :
    Real.log (Complex.re B.det) =
      Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace ↔ A = B :=
  ⟨fun heq ↦ by by_contra hne; exact (re_log_det_lt_add_re_trace_mul_sub hA hB hne).ne heq,
   by rintro rfl; simp⟩

/-- **Weighted inverse-trace antitonicity in the Loewner order**: if `A` is positive definite,
`A ≤ B`, and `R` is positive semidefinite, then
`Complex.re (B⁻¹ * R).trace ≤ Complex.re (A⁻¹ * R).trace`. -/
theorem re_trace_inv_mul_le_of_le {A B R : Matrix ι ι ℂ} (hA : A.PosDef) (hAB : A ≤ B)
    (hR : R.PosSemidef) :
    Complex.re (B⁻¹ * R).trace ≤ Complex.re (A⁻¹ * R).trace := by
  have hdiff_psd : (A⁻¹ - B⁻¹).PosSemidef := Matrix.le_iff.mp (hA.inv_le_inv hAB)
  have htr : 0 ≤ Complex.re ((A⁻¹ - B⁻¹) * R).trace := hdiff_psd.re_trace_mul_nonneg hR
  rw [sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at htr
  exact htr

/-- **Loewner monotonicity of `log Re det`**: if `A` is positive definite and `A ≤ B`, then
`Real.log (Complex.re A.det) ≤ Real.log (Complex.re B.det)`. -/
theorem re_log_det_le_of_le {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hAB : A ≤ B) :
    Real.log (Complex.re A.det) ≤ Real.log (Complex.re B.det) := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hBA
  have htan := re_log_det_le_add_re_trace_mul_sub hB hA
  have htr_nonneg : 0 ≤ Complex.re (B⁻¹ * (B - A)).trace :=
    hB.inv.posSemidef.re_trace_mul_nonneg hBA
  have htr_nonpos : Complex.re (B⁻¹ * (A - B)).trace ≤ 0 := by
    have hneg : B⁻¹ * (A - B) = -(B⁻¹ * (B - A)) := by rw [← mul_neg, neg_sub]
    rw [hneg, trace_neg, Complex.neg_re]
    linarith
  linarith

/-- **Strict Loewner monotonicity under positive-definite increments**: on a nonempty index type,
if `A.PosDef` and `(B - A).PosDef`, then
`Real.log (Complex.re A.det) < Real.log (Complex.re B.det)`. -/
theorem re_log_det_lt_of_posDef_sub [Nonempty ι] {A B : Matrix ι ι ℂ} (hA : A.PosDef)
    (hBA : (B - A).PosDef) :
    Real.log (Complex.re A.det) < Real.log (Complex.re B.det) := by
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add hBA
  have hne : B ≠ A := by
    intro h
    have hz : (B - A) = 0 := sub_eq_zero.mpr h
    have i₀ : ι := Classical.arbitrary ι
    have hpos := hBA.re_dotProduct_pos (x := Pi.single i₀ (1 : ℂ)) (by simp)
    rw [hz, zero_mulVec, dotProduct_zero, RCLike.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have htan := re_log_det_lt_add_re_trace_mul_sub hB hA hne
  have htr_nonneg : 0 ≤ Complex.re (B⁻¹ * (B - A)).trace :=
    hB.inv.posSemidef.re_trace_mul_nonneg hBA.posSemidef
  have htr_nonpos : Complex.re (B⁻¹ * (A - B)).trace ≤ 0 := by
    have hneg : B⁻¹ * (A - B) = -(B⁻¹ * (B - A)) := by rw [← mul_neg, neg_sub]
    rw [hneg, trace_neg, Complex.neg_re]
    linarith
  linarith

/-- **Strict increase of `log Re det` under positive-definite perturbations**: on a nonempty
index type, if `A.PosDef` and `C.PosDef`, then
`Real.log (Complex.re A.det) < Real.log (Complex.re (A + C).det)`. -/
theorem re_log_det_add_posDef_gt [Nonempty ι] {A C : Matrix ι ι ℂ} (hA : A.PosDef)
    (hC : C.PosDef) :
    Real.log (Complex.re A.det) < Real.log (Complex.re (A + C).det) :=
  re_log_det_lt_of_posDef_sub hA (by simpa only [add_sub_cancel_left] using hC)

end HermitianLogDetOrder

/-! ### Schur-Complement Epigraph Characterization of `Re tr(C⁻¹ R)` -/

section SchurComplementEpigraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Schur-complement epigraph equivalence**: for positive-definite `C`, the `2 × 2` block
matrix `fromBlocks U 1 1 C` is positive semidefinite if and only if `C⁻¹ ≤ U` in the Loewner
order. -/
theorem fromBlocks_one_posSemidef_iff {U C : Matrix ι ι ℂ} (hC : C.PosDef) :
    (fromBlocks U 1 1 C).PosSemidef ↔ C⁻¹ ≤ U := by
  let _ : Invertible C := hC.isUnit.invertible
  have h := hC.fromBlocks₂₂ U (1 : Matrix ι ι ℂ)
  simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.le_iff] using h

/-- For positive-definite `C`, the minimal block matrix `fromBlocks C⁻¹ 1 1 C` is positive
semidefinite. -/
theorem fromBlocks_inv_one_posSemidef {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    (fromBlocks C⁻¹ 1 1 C).PosSemidef :=
  (fromBlocks_one_posSemidef_iff hC).mpr (le_refl C⁻¹)

/-- **Schur-complement trace lower bound**: if `C.PosDef`, `R.PosSemidef`, and
`(fromBlocks U 1 1 C).PosSemidef`, then `Complex.re (C⁻¹ * R).trace ≤ Complex.re (U * R).trace`. -/
theorem re_trace_inv_mul_le_of_fromBlocks {U C R : Matrix ι ι ℂ} (hC : C.PosDef)
    (hR : R.PosSemidef) (hblk : (fromBlocks U 1 1 C).PosSemidef) :
    Complex.re (C⁻¹ * R).trace ≤ Complex.re (U * R).trace := by
  have hdiff_psd : (U - C⁻¹).PosSemidef :=
    Matrix.le_iff.mp ((fromBlocks_one_posSemidef_iff hC).mp hblk)
  have htr : 0 ≤ Complex.re ((U - C⁻¹) * R).trace := hdiff_psd.re_trace_mul_nonneg hR
  rw [sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at htr
  exact htr

/-- **Schur-complement SDP variational characterization**: for positive-definite `C` and positive
semidefinite `R`, `Complex.re (C⁻¹ * R).trace` is the least value of `Complex.re (U * R).trace`
subject to `(fromBlocks U 1 1 C).PosSemidef`, attained uniquely at `U = C⁻¹`. -/
theorem isLeast_re_trace_fromBlocks {C R : Matrix ι ι ℂ} (hC : C.PosDef) (hR : R.PosSemidef) :
    IsLeast {t : ℝ | ∃ U : Matrix ι ι ℂ, (fromBlocks U 1 1 C).PosSemidef ∧
      t = Complex.re (U * R).trace} (Complex.re (C⁻¹ * R).trace) :=
  ⟨⟨C⁻¹, fromBlocks_inv_one_posSemidef hC, rfl⟩,
    fun _ ⟨_, hblk, ht⟩ ↦ ht ▸ re_trace_inv_mul_le_of_fromBlocks hC hR hblk⟩

end SchurComplementEpigraph

/-! ### Complex Rank-One Sherman–Morrison, Matrix Determinant Lemma & SBL Gain -/

section RankOneShermanMorrison

private lemma vecMulVec_mul_vecMulVec_complex {ι : Type*} [Fintype ι] (a b x y : ι → ℂ) :
    vecMulVec a b * vecMulVec x y = (b ⬝ᵥ x) • vecMulVec a y := by
  ext i j
  change ∑ k, a i * b k * (x k * y j) = (∑ k, b k * x k) * (a i * y j)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_mul_complex {ι : Type*} [Fintype ι] (a b : ι → ℂ) (M : Matrix ι ι ℂ) :
    vecMulVec a b * M = vecMulVec a (b ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Complex rank-one matrix determinant lemma**: for nonsingular `C`,
`(C + γ • vecMulVec φ (star φ)).det = C.det * (1 + γ * (star φ ⬝ᵥ C⁻¹ *ᵥ φ))`. -/
theorem det_add_smul_vecMulVec_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : IsUnit C.det) (γ : ℂ) (φ : ι → ℂ) :
    (C + γ • vecMulVec φ (star φ)).det = C.det * (1 + γ * (star φ ⬝ᵥ C⁻¹ *ᵥ φ)) := by
  have houter : γ • vecMulVec φ (star φ) =
      replicateCol Unit (γ • φ) * replicateRow Unit (star φ) := by
    ext i j
    simp [vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  rw [houter, det_add_replicateCol_mul_replicateRow (ι := Unit) hC (γ • φ) (star φ)]
  congr 1
  have h11 : ((1 : Matrix Unit Unit ℂ) +
      replicateRow Unit (star φ) * C⁻¹ * replicateCol Unit (γ • φ)) default default =
      1 + γ * (star φ ⬝ᵥ C⁻¹ *ᵥ φ) := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc, ← replicateCol_mulVec,
      replicateRow_mul_replicateCol_apply, mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [det_unique, h11]

/-- **Complex rank-one Sherman–Morrison inverse formula**: for nonsingular Hermitian `C` and
nonvanishing denominator `1 + γ * (star φ ⬝ᵥ C⁻¹ *ᵥ φ) ≠ 0`,
`(C + γ • vecMulVec φ (star φ))⁻¹ =
  C⁻¹ - (γ / (1 + γ * (star φ ⬝ᵥ C⁻¹ *ᵥ φ))) • vecMulVec (C⁻¹ *ᵥ φ) (star (C⁻¹ *ᵥ φ))`. -/
theorem add_smul_vecMulVec_star_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : IsUnit C.det) (hCh : C.IsHermitian) (γ : ℂ) (φ : ι → ℂ)
    (hdenom : 1 + γ * (star φ ⬝ᵥ C⁻¹ *ᵥ φ) ≠ 0) :
    (C + γ • vecMulVec φ (star φ))⁻¹ =
      C⁻¹ - (γ / (1 + γ * (star φ ⬝ᵥ C⁻¹ *ᵥ φ))) •
        vecMulVec (C⁻¹ *ᵥ φ) (star (C⁻¹ *ᵥ φ)) := by
  set d : ℂ := 1 + γ * (star φ ⬝ᵥ C⁻¹ *ᵥ φ)
  set c : ℂ := γ / d
  set u : ι → ℂ := C⁻¹ *ᵥ φ
  have hCu : C *ᵥ u = φ := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv C hC, one_mulVec]
  have hstar_u : star u = star φ ᵥ* C⁻¹ := by
    rw [star_mulVec, hCh.inv.eq]
  have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  have h1 : C * vecMulVec u (star u) = vecMulVec φ (star u) := by
    rw [mul_vecMulVec, hCu]
  have h2 : vecMulVec φ (star φ) * C⁻¹ = vecMulVec φ (star u) := by
    rw [vecMulVec_mul_complex, hstar_u]
  have h3 : vecMulVec φ (star φ) * vecMulVec u (star u) =
      (star φ ⬝ᵥ u) • vecMulVec φ (star u) :=
    vecMulVec_mul_vecMulVec_complex φ (star φ) u (star u)
  have hscalar : γ - c - γ * c * (star φ ⬝ᵥ u) = 0 := by
    have hd : γ - c * d = 0 := by
      rw [sub_eq_zero, div_mul_cancel₀ γ hdenom]
    calc γ - c - γ * c * (star φ ⬝ᵥ u) = γ - c * (1 + γ * (star φ ⬝ᵥ u)) := by ring
      _ = γ - c * d := rfl
      _ = 0 := hd
  have hexp : (C + γ • vecMulVec φ (star φ)) * (C⁻¹ - c • vecMulVec u (star u)) =
      C * C⁻¹ - c • (C * vecMulVec u (star u)) + γ • (vecMulVec φ (star φ) * C⁻¹) -
        (γ * c) • (vecMulVec φ (star φ) * vecMulVec u (star u)) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  refine inv_eq_right_inv ?_
  rw [hexp, hCCinv, h1, h2, h3, smul_smul]
  have hcomb : (1 : Matrix ι ι ℂ) - c • vecMulVec φ (star u) + γ • vecMulVec φ (star u) -
      (γ * c * (star φ ⬝ᵥ u)) • vecMulVec φ (star u) =
      1 + (γ - c - γ * c * (star φ ⬝ᵥ u)) • vecMulVec φ (star u) := by
    module
  rw [hcomb, hscalar, zero_smul, add_zero]

/-- Adding a nonnegative real multiple of a complex rank-one Hermitian outer product
`(γ : ℂ) • vecMulVec φ (star φ)` to a positive-definite matrix preserves positive definiteness. -/
theorem PosDef.add_smul_vecMulVec_star {ι : Type*}
    {C : Matrix ι ι ℂ} (hC : C.PosDef) {γ : ℝ} (hγ : 0 ≤ γ) (φ : ι → ℂ) :
    (C + (γ : ℂ) • vecMulVec φ (star φ)).PosDef := by
  have houter : (vecMulVec φ (star φ)).PosSemidef := by
    refine ⟨by ext i j; simp [vecMulVec_apply, mul_comm], fun x ↦ ?_⟩
    set s : ℂ := x.sum fun i xi ↦ star xi * φ i
    have hmul : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * (vecMulVec φ (star φ)) i j * xj) = s * star s := by
      simp only [s, Finsupp.sum, vecMulVec_apply, star_sum, star_mul', Complex.star_def,
        starRingEnd_self_apply, Pi.star_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    exact mul_star_self_nonneg s
  have hγ_nn : (0 : ℂ) ≤ (γ : ℂ) := by exact_mod_cast hγ
  exact hC.add_posSemidef (houter.smul hγ_nn)

/-- For positive-definite `C` and any vector `φ`, the real part of `star φ ⬝ᵥ C⁻¹ *ᵥ φ` is
nonnegative. -/
theorem PosDef.re_star_dotProduct_inv_mulVec_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) (φ : ι → ℂ) :
    0 ≤ Complex.re (star φ ⬝ᵥ C⁻¹ *ᵥ φ) :=
  hC.inv.posSemidef.re_dotProduct_nonneg φ

/-- **Exact rank-one update decomposition for `log Re det + Re tr(C⁻¹ R)`**: for positive-definite
`C`, Hermitian `R`, nonnegative `γ : ℝ`, and `φ : ι → ℂ`, with
`s = Complex.re (star φ ⬝ᵥ C⁻¹ *ᵥ φ)` and `q = Complex.re (star φ ⬝ᵥ (C⁻¹ * R * C⁻¹) *ᵥ φ)`,
the rank-one update `C + (γ : ℂ) • vecMulVec φ (star φ)` is positive definite, `0 ≤ s`, and
`Real.log (Complex.re (C + (γ : ℂ) • vecMulVec φ (star φ)).det) +
  Complex.re ((C + (γ : ℂ) • vecMulVec φ (star φ))⁻¹ * R).trace =
  Real.log (Complex.re C.det) + Complex.re (C⁻¹ * R).trace +
    Real.log (1 + γ * s) - γ * q / (1 + γ * s)`. -/
theorem re_log_det_add_re_trace_inv_mul_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C R : Matrix ι ι ℂ} (hC : C.PosDef) (hR : R.IsHermitian) {γ : ℝ} (hγ : 0 ≤ γ)
    (φ : ι → ℂ) :
    let s := Complex.re (star φ ⬝ᵥ C⁻¹ *ᵥ φ)
    let q := Complex.re (star φ ⬝ᵥ (C⁻¹ * R * C⁻¹) *ᵥ φ)
    (C + (γ : ℂ) • vecMulVec φ (star φ)).PosDef ∧ 0 ≤ s ∧
      Real.log (Complex.re (C + (γ : ℂ) • vecMulVec φ (star φ)).det) +
        Complex.re ((C + (γ : ℂ) • vecMulVec φ (star φ))⁻¹ * R).trace =
        Real.log (Complex.re C.det) + Complex.re (C⁻¹ * R).trace +
          Real.log (1 + γ * s) - γ * q / (1 + γ * s) := by
  intro s q
  have hCγ : (C + (γ : ℂ) • vecMulVec φ (star φ)).PosDef := hC.add_smul_vecMulVec_star hγ φ
  have hs_nn : 0 ≤ s := hC.re_star_dotProduct_inv_mulVec_nonneg φ
  have hCRC_herm : (C⁻¹ * R * C⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hC.inv.isHermitian.eq, hR.eq,
      Matrix.mul_assoc]
  have hs_eq : star φ ⬝ᵥ C⁻¹ *ᵥ φ = (s : ℂ) :=
    Complex.ext rfl (hC.inv.isHermitian.im_star_dotProduct_mulVec_mul_self φ)
  have hq_eq : star φ ⬝ᵥ (C⁻¹ * R * C⁻¹) *ᵥ φ = (q : ℂ) :=
    Complex.ext rfl (hCRC_herm.im_star_dotProduct_mulVec_mul_self φ)
  have h1γs_pos : 0 < 1 + γ * s := by positivity
  have hdenom_eq : 1 + (γ : ℂ) * (star φ ⬝ᵥ C⁻¹ *ᵥ φ) = ((1 + γ * s : ℝ) : ℂ) := by
    rw [hs_eq]; push_cast; ring
  have hdenom_ne : 1 + (γ : ℂ) * (star φ ⬝ᵥ C⁻¹ *ᵥ φ) ≠ 0 := by
    rw [hdenom_eq]; exact Complex.ofReal_ne_zero.mpr h1γs_pos.ne'
  have hC_det_unit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hre_det : Complex.re (C + (γ : ℂ) • vecMulVec φ (star φ)).det =
      Complex.re C.det * (1 + γ * s) := by
    have hdet : (C + (γ : ℂ) • vecMulVec φ (star φ)).det =
        ((Complex.re C.det * (1 + γ * s) : ℝ) : ℂ) := by
      rw [det_add_smul_vecMulVec_star hC_det_unit (γ : ℂ) φ, hdenom_eq]
      nth_rewrite 1 [hC.det_eq_ofReal_re_det]
      push_cast; ring
    rw [hdet, Complex.ofReal_re]
  have hlog_det : Real.log (Complex.re (C + (γ : ℂ) • vecMulVec φ (star φ)).det) =
      Real.log (Complex.re C.det) + Real.log (1 + γ * s) := by
    rw [hre_det, Real.log_mul hC.complex_re_det_pos.ne' h1γs_pos.ne']
  have htr_outer : (vecMulVec (C⁻¹ *ᵥ φ) (star (C⁻¹ *ᵥ φ)) * R).trace = (q : ℂ) := by
    set u : ι → ℂ := C⁻¹ *ᵥ φ
    have hstar_u : star u = star φ ᵥ* C⁻¹ := by rw [star_mulVec, hC.inv.isHermitian.eq]
    calc (vecMulVec u (star u) * R).trace
        = (vecMulVec u (star u ᵥ* R)).trace := by rw [vecMulVec_mul_complex]
      _ = u ⬝ᵥ (star u ᵥ* R) := trace_vecMulVec u (star u ᵥ* R)
      _ = (star u ᵥ* R) ⬝ᵥ u := dotProduct_comm u (star u ᵥ* R)
      _ = star u ⬝ᵥ (R *ᵥ u) := (dotProduct_mulVec (star u) R u).symm
      _ = (star φ ᵥ* C⁻¹) ⬝ᵥ (R *ᵥ (C⁻¹ *ᵥ φ)) := by rw [hstar_u]
      _ = star φ ⬝ᵥ (C⁻¹ *ᵥ (R *ᵥ (C⁻¹ *ᵥ φ))) :=
          (dotProduct_mulVec (star φ) C⁻¹ (R *ᵥ (C⁻¹ *ᵥ φ))).symm
      _ = star φ ⬝ᵥ ((C⁻¹ * R * C⁻¹) *ᵥ φ) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (q : ℂ) := hq_eq
  have hre_tr : Complex.re ((C + (γ : ℂ) • vecMulVec φ (star φ))⁻¹ * R).trace =
      Complex.re (C⁻¹ * R).trace - γ * q / (1 + γ * s) := by
    have hinv := add_smul_vecMulVec_star_inv hC_det_unit hC.isHermitian (γ : ℂ) φ hdenom_ne
    have htrC : ((C + (γ : ℂ) • vecMulVec φ (star φ))⁻¹ * R).trace =
        (C⁻¹ * R).trace - ((γ * q / (1 + γ * s) : ℝ) : ℂ) := by
      rw [hinv, sub_mul, trace_sub, smul_mul, trace_smul, smul_eq_mul, htr_outer, hdenom_eq]
      congr 1; push_cast; ring
    rw [htrC, Complex.sub_re, Complex.ofReal_re]
  refine ⟨hCγ, hs_nn, ?_⟩
  rw [hlog_det, hre_tr]
  ring

/-- Scalar rank-one update objective change `log (1 + γ * s) - γ * q / (1 + γ * s)` for
sequential Sparse Bayesian Learning (SBL). -/
def sblRankOneGain (γ s q : ℝ) : ℝ :=
  Real.log (1 + γ * s) - γ * q / (1 + γ * s)

/-- Optimal nonnegative step weight `(q - s) / s ^ 2` (when `q > s`, and `0` otherwise)
minimizing `sblRankOneGain γ s q` over `0 ≤ γ`. -/
def sblRankOneOptGamma (s q : ℝ) : ℝ :=
  if q > s then (q - s) / s ^ 2 else 0

/-- Definitional unfolding for `sblRankOneGain`. -/
lemma sblRankOneGain_def (γ s q : ℝ) :
    sblRankOneGain γ s q = Real.log (1 + γ * s) - γ * q / (1 + γ * s) := by rfl

/-- Definitional unfolding for `sblRankOneOptGamma`. -/
lemma sblRankOneOptGamma_def (s q : ℝ) :
    sblRankOneOptGamma s q = if q > s then (q - s) / s ^ 2 else 0 := by rfl

@[simp, grind =]
lemma sblRankOneGain_zero (s q : ℝ) : sblRankOneGain 0 s q = 0 := by
  simp [sblRankOneGain_def]

@[simp]
lemma sblRankOneOptGamma_nonneg (s q : ℝ) : 0 ≤ sblRankOneOptGamma s q := by
  rw [sblRankOneOptGamma_def]
  split_ifs with hqs
  · exact div_nonneg (sub_nonneg.mpr hqs.le) (sq_nonneg s)
  · exact le_rfl

/-- **Closed-form optimal SBL rank-one gain**: for `0 < s`,
`sblRankOneGain (sblRankOneOptGamma s q) s q = if q > s then Real.log (q / s) - q / s + 1 else 0`.
(Positivity `0 < s` is required because `Real.log (q / 0) = 0` by totalization.) -/
theorem sblRankOneGain_opt {s q : ℝ} (hs : 0 < s) :
    sblRankOneGain (sblRankOneOptGamma s q) s q =
      if q > s then Real.log (q / s) - q / s + 1 else 0 := by
  rw [sblRankOneOptGamma_def]
  split_ifs with hqs
  · have hq_pos : 0 < q := hs.trans hqs
    have hs0 : s ≠ 0 := hs.ne'
    have hq0 : q ≠ 0 := hq_pos.ne'
    have h1γs : 1 + (q - s) / s ^ 2 * s = q / s := by field_simp; ring
    have hnum : (q - s) / s ^ 2 * q / (q / s) = q / s - 1 := by field_simp
    rw [sblRankOneGain_def, h1γs, hnum]
    ring
  · exact sblRankOneGain_zero s q

/-- **Global optimality of `sblRankOneOptGamma`**: for `0 < s` and all `0 ≤ γ`,
`sblRankOneGain (sblRankOneOptGamma s q) s q ≤ sblRankOneGain γ s q`. -/
theorem sblRankOneGain_opt_le {γ s q : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) :
    sblRankOneGain (sblRankOneOptGamma s q) s q ≤ sblRankOneGain γ s q := by
  set u : ℝ := 1 + γ * s
  have hu_ge_one : 1 ≤ u := le_add_of_nonneg_right (mul_nonneg hγ hs.le)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge_one
  have hs0 : s ≠ 0 := hs.ne'
  have hu0 : u ≠ 0 := hu_pos.ne'
  have hgain_u : sblRankOneGain γ s q = Real.log u - q / s + q / (s * u) := by
    rw [sblRankOneGain_def]
    have hγ_eq : γ = (u - 1) / s := by simp only [u]; field_simp; ring
    have hu_eq : 1 + γ * s = u := rfl
    have hdiv : γ * q / u = q / s - q / (s * u) := by
      rw [hγ_eq]
      field_simp
    rw [hu_eq, hdiv]
    linarith
  rw [sblRankOneGain_opt hs, hgain_u]
  split_ifs with hqs
  · have hq_pos : 0 < q := hs.trans hqs
    have hlog_le : Real.log (q / (s * u)) ≤ q / (s * u) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq_pos (mul_pos hs hu_pos))
    have hlog_eq : Real.log (q / (s * u)) = Real.log (q / s) - Real.log u := by
      rw [div_mul_eq_div_div, Real.log_div (div_pos hq_pos hs).ne' hu_pos.ne']
    linarith
  · have hqs_le : q / s ≤ 1 := (div_le_one hs).mpr (not_lt.mp hqs)
    have hu_inv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
    have h1_sub_nonneg : 0 ≤ 1 - u⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hu_ge_one)
    have hlog_inv : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos hu_inv_pos
    rw [Real.log_inv] at hlog_inv
    have hmul : (q / s) * (1 - u⁻¹) ≤ 1 * (1 - u⁻¹) :=
      mul_le_mul_of_nonneg_right hqs_le h1_sub_nonneg
    have hdiv_eq : (q / s) * (1 - u⁻¹) = q / s - q / (s * u) := by field_simp
    linarith

/-- **Nonpositivity of optimal SBL rank-one gain**: for `0 < s`,
`sblRankOneGain (sblRankOneOptGamma s q) s q ≤ 0`. -/
theorem sblRankOneGain_opt_nonpos {s q : ℝ} (hs : 0 < s) :
    sblRankOneGain (sblRankOneOptGamma s q) s q ≤ 0 := by
  rw [sblRankOneGain_opt hs]
  split_ifs with hqs
  · have h1 : 1 < q / s := (one_lt_div hs).mpr hqs
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans h1)]
  · exact le_rfl

/-- **Zero-gain characterization**: for `0 < s`,
`sblRankOneGain (sblRankOneOptGamma s q) s q = 0 ↔ q ≤ s`. -/
theorem sblRankOneGain_opt_eq_zero_iff {s q : ℝ} (hs : 0 < s) :
    sblRankOneGain (sblRankOneOptGamma s q) s q = 0 ↔ q ≤ s := by
  rw [sblRankOneGain_opt hs]
  split_ifs with hqs
  · have h1 : 1 < q / s := (one_lt_div hs).mpr hqs
    have hlt : Real.log (q / s) < q / s - 1 :=
      Real.log_lt_sub_one_of_pos (zero_lt_one.trans h1) h1.ne'
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ not_lt.mp hqs, fun _ ↦ rfl⟩

/-- **Ratio antitonicity of optimal SBL rank-one gain**: if `0 < s₁`, `0 < s₂`, and
`q₁ / s₁ ≤ q₂ / s₂`, then
`sblRankOneGain (sblRankOneOptGamma s₂ q₂) s₂ q₂ ≤
  sblRankOneGain (sblRankOneOptGamma s₁ q₁) s₁ q₁`. -/
theorem sblRankOneGain_opt_antitone_ratio {s₁ q₁ s₂ q₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hratio : q₁ / s₁ ≤ q₂ / s₂) :
    sblRankOneGain (sblRankOneOptGamma s₂ q₂) s₂ q₂ ≤
      sblRankOneGain (sblRankOneOptGamma s₁ q₁) s₁ q₁ := by
  by_cases h₂ : q₂ > s₂
  · by_cases h₁ : q₁ > s₁
    · rw [sblRankOneGain_opt hs₁, sblRankOneGain_opt hs₂]
      split_ifs
      set r₁ : ℝ := q₁ / s₁
      set r₂ : ℝ := q₂ / s₂
      have hr₁ : 1 < r₁ := (one_lt_div hs₁).mpr h₁
      have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁
      have hr₂_pos : 0 < r₂ := zero_lt_one.trans ((one_lt_div hs₂).mpr h₂)
      have hlog : Real.log (r₂ / r₁) ≤ r₂ / r₁ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hr₂_pos hr₁_pos)
      rw [Real.log_div hr₂_pos.ne' hr₁_pos.ne'] at hlog
      have hdiv_le : r₂ / r₁ - 1 ≤ r₂ - r₁ := by
        rw [show r₂ / r₁ - 1 = (r₂ - r₁) / r₁ by field_simp [hr₁_pos.ne']]
        exact div_le_self (sub_nonneg.mpr hratio) hr₁.le
      linarith
    · rw [sblRankOneGain_opt hs₁]
      split_ifs
      exact sblRankOneGain_opt_nonpos hs₂
  · have h₁ : ¬ (q₁ > s₁) := fun hlt ↦
      h₂ ((one_lt_div hs₂).mp ((one_lt_div hs₁).mpr hlt |>.trans_le hratio))
    rw [sblRankOneGain_opt hs₁, sblRankOneGain_opt hs₂]
    split_ifs
    exact le_rfl

/-- **One-parameter ratio antitonicity**: `r ↦ sblRankOneGain (sblRankOneOptGamma 1 r) 1 r` is
globally antitone on `ℝ`. -/
theorem antitone_sblRankOneGain_opt_one :
    Antitone (fun r : ℝ ↦ sblRankOneGain (sblRankOneOptGamma 1 r) 1 r) := fun _ _ hr ↦
  sblRankOneGain_opt_antitone_ratio zero_lt_one zero_lt_one (by simpa only [div_one] using hr)

end RankOneShermanMorrison

/-! ### Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section ComplexLogDetWitnesses

/-- **Concrete `Fin 2` non-vacuity and sharpness witness for complex `log Re det`**:
1. For non-diagonal complex positive-definite `A = 1 + vecMulVec ![1, -I] (star ![1, -I])`
   (`det A = 3`) and `B = (2 : ℂ) • 1 + vecMulVec ![1, I] (star ![1, I])` (`det B = 8`), we have
   `A ≠ B` and strict tangent inequality
   `Real.log (Complex.re B.det) < Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace`.
2. Sharpness of `B.PosDef`: `E = vecMulVec ![1, -I] (star ![1, -I])` satisfies `E.PosSemidef` and
   `¬ E.PosDef` (`E.det = 0`). -/
theorem complexLogDet_tangent_finTwo_witness :
    let φ : Fin 2 → ℂ := ![1, -Complex.I]
    let ψ : Fin 2 → ℂ := ![1, Complex.I]
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1 + vecMulVec φ (star φ)
    let B : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1 + vecMulVec ψ (star ψ)
    let E : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec φ (star φ)
    A.PosDef ∧ B.PosDef ∧ A ≠ B ∧
      Real.log (Complex.re B.det) <
        Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace ∧
      E.PosSemidef ∧ ¬ E.PosDef := by
  intro φ ψ A B E
  have hA : A.PosDef := by
    simpa only [A, Complex.ofReal_one, one_smul] using
      (PosDef.one (n := Fin 2) (R := ℂ)).add_smul_vecMulVec_star zero_le_one φ
  have hB : B.PosDef := by
    have h2 : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
      have h2r : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
        (PosDef.one (n := Fin 2) (R := ℂ)).smul (by norm_num : (0 : ℝ) < 2)
      convert h2r using 1
    simpa only [B, Complex.ofReal_one, one_smul] using
      h2.add_smul_vecMulVec_star zero_le_one ψ
  have hne : A ≠ B := by
    intro h
    have h00 : A 0 0 = B 0 0 := congrFun (congrFun h 0) 0
    have hA00 : A 0 0 = 2 := by simp [A, φ, vecMulVec]; norm_num
    have hB00 : B 0 0 = 3 := by simp [B, ψ, vecMulVec]; norm_num
    rw [hA00, hB00] at h00
    norm_num at h00
  have hlt : Real.log (Complex.re B.det) <
      Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace :=
    re_log_det_lt_add_re_trace_mul_sub hA hB hne
  have hE_psd : E.PosSemidef := by
    have hE_eq : E = replicateCol Unit φ * (replicateCol Unit φ)ᴴ := by
      rw [show E = vecMulVec φ (star φ) from rfl, vecMulVec_eq Unit φ (star φ),
        conjTranspose_replicateCol]
    rw [hE_eq]
    exact posSemidef_self_mul_conjTranspose _
  have hE_npd : ¬ E.PosDef := by
    intro hpd
    have hdet := hpd.complex_re_det_pos
    have hdet0 : E.det = 0 := by
      rw [det_fin_two]
      simp [E, φ]
    rw [hdet0, Complex.zero_re] at hdet
    exact lt_irrefl 0 hdet
  exact ⟨hA, hB, hne, hlt, hE_psd, hE_npd⟩

/-- **Concrete `Fin 2` Schur-complement epigraph witness**:
for non-diagonal `C = 1 + vecMulVec ![1, -I] (star ![1, -I])` (`PosDef`),
`R = vecMulVec ![2, I] (star ![2, I])` (`PosSemidef`), and `U = 1`:
1. `(fromBlocks C⁻¹ 1 1 C).PosSemidef` (epigraph attainment),
2. `(fromBlocks U 1 1 C).PosSemidef` with `U ≠ C⁻¹` (strict feasibility),
3. `Complex.re (C⁻¹ * R).trace < Complex.re (U * R).trace` (`14 / 3 < 5`),
4. `¬ (fromBlocks 0 1 1 C).PosSemidef` (epigraph infeasibility). -/
theorem schur_fromBlocks_finTwo_witness :
    let φ : Fin 2 → ℂ := ![1, -Complex.I]
    let ψ : Fin 2 → ℂ := ![2, Complex.I]
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1 + vecMulVec φ (star φ)
    let R : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec ψ (star ψ)
    C.PosDef ∧ R.PosSemidef ∧
      (fromBlocks C⁻¹ 1 1 C).PosSemidef ∧
      (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 C).PosSemidef ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ C⁻¹ ∧
      Complex.re (C⁻¹ * R).trace < Complex.re ((1 : Matrix (Fin 2) (Fin 2) ℂ) * R).trace ∧
      ¬ (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 C).PosSemidef := by
  intro φ ψ C R
  have hC : C.PosDef := by
    simpa only [C, Complex.ofReal_one, one_smul] using
      (PosDef.one (n := Fin 2) (R := ℂ)).add_smul_vecMulVec_star zero_le_one φ
  have hR : R.PosSemidef := by
    have hR_eq : R = replicateCol Unit ψ * (replicateCol Unit ψ)ᴴ := by
      rw [show R = vecMulVec ψ (star ψ) from rfl, vecMulVec_eq Unit ψ (star ψ),
        conjTranspose_replicateCol]
    rw [hR_eq]
    exact posSemidef_self_mul_conjTranspose _
  have hblk_opt : (fromBlocks C⁻¹ 1 1 C).PosSemidef := fromBlocks_inv_one_posSemidef hC
  have hCinv : C⁻¹ = 1 - (3⁻¹ : ℂ) • vecMulVec φ (star φ) := by
    have hdenom : (1 : ℂ) + (1 : ℂ) * (star φ ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ φ) = 3 := by
      simp [φ, dotProduct]; norm_num
    have hsm := add_smul_vecMulVec_star_inv (C := (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (by simp) isHermitian_one (1 : ℂ) φ (by rw [hdenom]; norm_num)
    rw [hdenom, inv_one, one_mulVec, one_div] at hsm
    simpa only [C, one_smul] using hsm
  have hCinv_le_one : C⁻¹ ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.le_iff, hCinv, sub_sub_cancel]
    have houter : (vecMulVec φ (star φ)).PosSemidef := by
      rw [vecMulVec_eq Unit φ (star φ), ← conjTranspose_replicateCol]
      exact posSemidef_self_mul_conjTranspose _
    have h3 : (0 : ℂ) ≤ ((3⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
    simpa only [Complex.ofReal_inv, Complex.ofReal_ofNat] using houter.smul h3
  have hblk_one : (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 C).PosSemidef :=
    (fromBlocks_one_posSemidef_iff hC).mpr hCinv_le_one
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ C⁻¹ := by
    intro h
    have hC1 : C = 1 := by
      let _ := hC.isUnit.invertible
      simpa using congrArg Inv.inv h.symm
    have h01 : C 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := congrFun (congrFun hC1 0) 1
    simp [C, φ, vecMulVec] at h01
  have htr_lt : Complex.re (C⁻¹ * R).trace <
      Complex.re ((1 : Matrix (Fin 2) (Fin 2) ℂ) * R).trace := by
    have htr_diff : ((3⁻¹ : ℂ) • vecMulVec φ (star φ) * R).trace =
        ((3⁻¹ : ℂ) * (star φ ⬝ᵥ R *ᵥ φ)) := by
      rw [smul_mul, trace_smul, smul_eq_mul, vecMulVec_mul_complex, trace_vecMulVec,
        dotProduct_comm, dotProduct_mulVec]
    have hval : star φ ⬝ᵥ R *ᵥ φ = 1 := by
      simp [R, φ, ψ, dotProduct, mulVec]
      ring_nf
      rw [Complex.I_sq, map_ofNat]
      norm_num
    have hre_diff : Complex.re (((1 : Matrix (Fin 2) (Fin 2) ℂ) - C⁻¹) * R).trace = 1 / 3 := by
      rw [hCinv, sub_sub_cancel, htr_diff, hval]
      norm_num
    have hre_sub : Complex.re ((1 : Matrix (Fin 2) (Fin 2) ℂ) * R).trace -
        Complex.re (C⁻¹ * R).trace = 1 / 3 := by
      rw [← Complex.sub_re, ← trace_sub, ← sub_mul]
      exact hre_diff
    linarith
  have hblk_zero : ¬ (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 C).PosSemidef := by
    rw [fromBlocks_one_posSemidef_iff hC, Matrix.le_iff, zero_sub]
    intro hneg
    have h0 := hneg.re_dotProduct_nonneg (Pi.single 0 (1 : ℂ))
    have hpos := hC.inv.re_dotProduct_pos (x := Pi.single 0 (1 : ℂ)) (by simp)
    rw [neg_mulVec, dotProduct_neg, map_neg] at h0
    linarith
  exact ⟨hC, hR, hblk_opt, hblk_one, hne, htr_lt, hblk_zero⟩

end ComplexLogDetWitnesses

end Matrix
