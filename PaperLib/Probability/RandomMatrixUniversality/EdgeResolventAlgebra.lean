module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw

import PaperLib.Probability.RandomMatrixUniversality.MinorResolvent

/-!
# Deterministic Semicircle Stability, Vertical Bootstrap, and Minor Resolvent Algebra

This module supplies the deterministic analytic and algebraic foundation for the edge local
semicircle law, fluctuation averaging, and Green function comparison:

1. **Quantitative semicircle Stieltjes transform estimates** on the upper half-plane `0 < z.im`:
   `‖z + m_sc(z)‖ > 1`, upper and lower bounds on `‖m_sc(z)‖` and `Im m_sc(z)` near and away from
   the spectral edges `±2`, Lipschitz continuity in `z`, strict monotonicity of
   `η ↦ ‖semicircleStabilityDenom 0 1 (E + i η)‖`, and a self-contained vertical continuity
   bootstrap lemma (`semicircle_vertical_bootstrap`).
2. **Extended principal minor resolvents** `Matrix.jMinRes A T z : Matrix n n ℂ` (vanishing on
   rows and columns in `T` and agreeing with `(A^{(T)} - z • 1)⁻¹` off `T`): Ward identity,
   off-diagonal row expansion, rank-one minor update `G^{(T)}_{ij} - G^{(Tk)}_{ij}`, Schur
   diagonal identity, inverse-diagonal rank-one update for fluctuation averaging, sharp trace
   difference bound, parameter Lipschitz stability, and the exact averaged self-consistent
   semicircle residual identity.

## Main declarations

* `ProbabilityTheory.je_norm_semiStabDenom_mono_im`,
  `ProbabilityTheory.je_sqrt_abs_sub_two_le_semiStab`,
  `ProbabilityTheory.je_im_resTrans_semi_le_div_sqrt`,
  `ProbabilityTheory.im_resolventTransform_semicircleReal_le_div_sq`,
  `ProbabilityTheory.div_le_im_resolventTransform_semicircleReal`,
  `ProbabilityTheory.je_im_resTrans_semi_le_two_sqrt`,
  `ProbabilityTheory.je_norm_resTrans_semi_sub_le`,
  `ProbabilityTheory.semicircle_vertical_bootstrap`: quantitative semicircle analysis and bootstrap.
* `Matrix.jMinRes`, `Matrix.jMinRes_empty`, `Matrix.minorRes_transpose_of_transpose_eq`,
  `Matrix.IsHermitian.sum_norm_minorRes_apply_sq`, `Matrix.IsHermitian.minorRes_offDiag_eq`,
  `Matrix.IsHermitian.minorRes_sub_insert`, `Matrix.IsHermitian.inv_minorRes_diag_eq`,
  `Matrix.IsHermitian.inv_minorRes_diag_sub_insert`,
  `Matrix.IsHermitian.norm_minorRes_trace_sub_insert_le_sharp`,
  `Matrix.IsHermitian.neg_add_mul_semicircleResidual_eq`: minor resolvent algebra.
-/

public section
noncomputable section

open Complex MeasureTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Quantitative Semicircle Stieltjes Transform and Vertical Bootstrap -/

section SemicircleEstimates

/-- For `0 < z.im`, `(m_sc(z))⁻¹ = -(z + m_sc(z))`. -/
theorem inv_resolventTransform_semicircleReal_zero_one {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z)⁻¹ =
      -(z + resolventTransform (semicircleReal 0 1) z) := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hq : m * m + z * m + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simpa [m] using h
  refine mul_right_cancel₀ hm_ne ?_
  rw [inv_mul_cancel₀ hm_ne]
  linear_combination hq

/-- For every `z` with `0 < z.im`, `1 < ‖z + m_sc(z)‖`. -/
theorem one_lt_norm_add_resolventTransform_semicircleReal {z : ℂ} (hz : 0 < z.im) :
    1 < ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
  have hm_lt : ‖resolventTransform (semicircleReal 0 1) z‖ < 1 :=
    norm_resolventTransform_semicircleReal_zero_one_lt_one hz
  have hm_pos : 0 < ‖resolventTransform (semicircleReal 0 1) z‖ :=
    norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hinv : ‖z + resolventTransform (semicircleReal 0 1) z‖ =
      ‖resolventTransform (semicircleReal 0 1) z‖⁻¹ := by
    rw [← norm_neg, ← inv_resolventTransform_semicircleReal_zero_one hz, norm_inv]
  rw [hinv]
  exact one_lt_inv₀ hm_pos |>.mpr hm_lt

/-- For every `z` with `0 < z.im`, `(‖z‖ + 1)⁻¹ ≤ ‖m_sc(z)‖`. -/
theorem norm_resolventTransform_semicircleReal_ge_inv_add_one {z : ℂ} (hz : 0 < z.im) :
    (‖z‖ + 1)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  have hm_pos : 0 < ‖resolventTransform (semicircleReal 0 1) z‖ :=
    norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hle : ‖resolventTransform (semicircleReal 0 1) z‖⁻¹ ≤ ‖z‖ + 1 := by
    rw [← norm_inv, inv_resolventTransform_semicircleReal_zero_one hz, norm_neg]
    linarith [norm_add_le z (resolventTransform (semicircleReal 0 1) z),
      norm_resolventTransform_semicircleReal_zero_one_le_one hz]
  exact (inv_le_comm₀ hm_pos (by positivity)).mp hle

/-- For `0 < z.im` and `1 < |z.re|`, `‖m_sc(z)‖ ≤ (|z.re| - 1)⁻¹`. -/
theorem norm_resolventTransform_semicircleReal_le_inv_sub_one {z : ℂ} (hz : 0 < z.im)
    (hre : 1 < |z.re|) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ (|z.re| - 1)⁻¹ := by
  have hm_pos : 0 < ‖resolventTransform (semicircleReal 0 1) z‖ :=
    norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)
  have hlow : |z.re| - 1 ≤ ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
    have h1 : ‖z‖ - ‖resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le z (-resolventTransform (semicircleReal 0 1) z)
    have h2 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h3 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
    linarith
  have hinv : ‖z + resolventTransform (semicircleReal 0 1) z‖ =
      ‖resolventTransform (semicircleReal 0 1) z‖⁻¹ := by
    rw [← norm_neg, ← inv_resolventTransform_semicircleReal_zero_one hz, norm_inv]
  rw [hinv] at hlow
  exact (le_inv_comm₀ (by linarith) hm_pos).mp hlow

/-- Exact fourth-power identity for the semicircle stability denominator:
`‖semicircleStabilityDenom 0 1 z‖ ^ 4 = (z.re^2 - 4)^2 + (2 * z.re^2 + 8) * z.im^2 + z.im^4`. -/
theorem norm_semicircleStabilityDenom_zero_one_pow_four {z : ℂ} (hz : 0 < z.im) :
    ‖semicircleStabilityDenom 0 1 z‖ ^ 4 =
      (z.re ^ 2 - 4) ^ 2 + (2 * z.re ^ 2 + 8) * z.im ^ 2 + z.im ^ 4 := by
  have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z ^ 2 - 4‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz]; simp
  calc ‖semicircleStabilityDenom 0 1 z‖ ^ 4
      = (‖semicircleStabilityDenom 0 1 z‖ ^ 2) ^ 2 := by ring
    _ = ‖z ^ 2 - 4‖ ^ 2 := by rw [hsq]
    _ = Complex.normSq (z ^ 2 - 4) := Complex.sq_norm _
    _ = (z ^ 2 - 4).re * (z ^ 2 - 4).re + (z ^ 2 - 4).im * (z ^ 2 - 4).im :=
        Complex.normSq_apply _
    _ = (z.re ^ 2 - 4) ^ 2 + (2 * z.re ^ 2 + 8) * z.im ^ 2 + z.im ^ 4 := by
        simp [sq, mul_re, mul_im]; ring

/-- Along any vertical line `E + i η` (`η > 0`), `η ↦ ‖semicircleStabilityDenom 0 1 (E + i η)‖` is
monotonically increasing. -/
theorem je_norm_semiStabDenom_mono_im {E η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₁ : ℂ) * I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₂ : ℂ) * I)‖ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hle
  set z₁ : ℂ := (E : ℂ) + (η₁ : ℂ) * I
  set z₂ : ℂ := (E : ℂ) + (η₂ : ℂ) * I
  have hz₁_im : z₁.im = η₁ := by simp [z₁]
  have hz₂_im : z₂.im = η₂ := by simp [z₂]
  have hz₁_re : z₁.re = E := by simp [z₁]
  have hz₂_re : z₂.re = E := by simp [z₂]
  have h4 : ‖semicircleStabilityDenom 0 1 z₁‖ ^ 4 ≤ ‖semicircleStabilityDenom 0 1 z₂‖ ^ 4 := by
    rw [norm_semicircleStabilityDenom_zero_one_pow_four (hz₁_im.symm ▸ hη₁),
      norm_semicircleStabilityDenom_zero_one_pow_four (hz₂_im.symm ▸ hη₂),
      hz₁_re, hz₂_re, hz₁_im, hz₂_im]
    have hsq : η₁ ^ 2 ≤ η₂ ^ 2 := sq_le_sq' (by linarith) hle
    have h4p : η₁ ^ 4 ≤ η₂ ^ 4 := pow_le_pow_left₀ hη₁.le hle 4
    nlinarith [sq_nonneg E]
  by_contra hlt
  push Not at hlt
  have hgt : ‖semicircleStabilityDenom 0 1 z₂‖ ^ 4 < ‖semicircleStabilityDenom 0 1 z₁‖ ^ 4 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
  linarith

/-- Uniform lower bound on the semicircle stability denominator across the entire upper half-plane:
`√(abs (|z.re| - 2) + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖`. -/
theorem je_sqrt_abs_sub_two_le_semiStab {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (abs (|z.re| - 2) + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz, show (z - (0 : ℝ)) ^ 2 - 4 * ((1 : ℝ≥0) : ℂ) =
      (z - 2) * (z + 2) by push_cast; ring, norm_mul]
  have hprod : abs (|z.re| - 2) + z.im ≤ ‖z - 2‖ * ‖z + 2‖ := by
    have h2norm : ∀ w : ℂ, |w.re| + |w.im| ≤ 2 * ‖w‖ := fun w ↦ by
      have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h2 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
      linarith
    by_cases hre : 0 ≤ z.re
    · have hp : 2 ≤ ‖z + 2‖ := by
        have := Complex.abs_re_le_norm (z + 2)
        have hre2 : (z + 2).re = z.re + 2 := by simp
        rw [hre2, abs_of_nonneg (by linarith)] at this
        linarith
      have hm : |z.re - 2| + z.im ≤ 2 * ‖z - 2‖ := by
        have := h2norm (z - 2)
        simpa [abs_of_pos hz] using this
      rw [abs_of_nonneg hre]
      nlinarith [norm_nonneg (z - 2)]
    · push Not at hre
      have hm : 2 ≤ ‖z - 2‖ := by
        have := Complex.abs_re_le_norm (z - 2)
        have hre2 : (z - 2).re = z.re - 2 := by simp
        rw [hre2, abs_of_neg (by linarith)] at this
        linarith
      have hp : |z.re + 2| + z.im ≤ 2 * ‖z + 2‖ := by
        have := h2norm (z + 2)
        simpa [abs_of_pos hz] using this
      have habs : abs (|z.re| - 2) = |z.re + 2| := by
        rw [abs_of_neg hre, show -z.re - 2 = -(z.re + 2) by ring, abs_neg]
      rw [habs]
      nlinarith [norm_nonneg (z + 2)]
  refine (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, ?_⟩
  linarith

/-- Sharp exterior upper bound on `Im m_sc(z)` to the right of the spectral edge:
for `2 < z.re` and `0 < z.im`, `Im m_sc(z) ≤ z.im / (2 * √(z.re - 2))`. -/
theorem je_im_resTrans_semi_le_div_sqrt {z : ℂ} (hre : 2 < z.re)
    (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / (2 * Real.sqrt (z.re - 2)) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hD_def : D = 2 * m + z := by simp [D, semicircleStabilityDenom_def, m]
  have hD_im : D.im = 2 * m.im + z.im := by rw [hD_def]; simp
  have hD_sq : D ^ 2 = z ^ 2 - 4 := by
    have := semicircleStabilityDenom_sq (a := 0) (v := 1) hz
    simpa [D] using this
  have hsq_re : D.re ^ 2 - D.im ^ 2 = z.re ^ 2 - z.im ^ 2 - 4 := by
    have := congrArg Complex.re hD_sq
    simp only [sq, mul_re, sub_re] at this
    simpa [sq] using this
  have hsq_im : D.re * D.im = z.re * z.im := by
    have := congrArg Complex.im hD_sq
    simp only [sq, mul_im, sub_im, Complex.im_ofNat] at this
    linarith
  have hDim_gt : z.im < D.im := by linarith
  have hDim_pos : 0 < D.im := hz.trans hDim_gt
  have hDre_pos : 0 < D.re := by
    have hmul : 0 < D.re * D.im := by rw [hsq_im]; positivity
    exact (mul_pos_iff_of_pos_right hDim_pos).mp hmul
  have hDre_sq_gt : z.re ^ 2 - 4 < D.re ^ 2 := by
    have : z.im ^ 2 < D.im ^ 2 := sq_lt_sq' (by linarith) hDim_gt
    linarith
  set r : ℝ := Real.sqrt (z.re ^ 2 - 4)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = z.re ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hr_lt_Dre : r < D.re := by
    have : r ^ 2 < D.re ^ 2 := hr_sq.symm ▸ hDre_sq_gt
    nlinarith
  have hDim_lt : D.im < z.re * z.im / r := by
    rw [lt_div_iff₀ hr_pos]
    have : D.im * r < D.im * D.re := mul_lt_mul_of_pos_left hr_lt_Dre hDim_pos
    linarith
  have h2m_lt : 2 * m.im < z.im * (z.re - r) / r := by
    have h1 : z.re * z.im / r - z.im = z.im * (z.re - r) / r := by
      field_simp [hr_pos.ne']
    linarith
  have hr_ge : 2 * Real.sqrt (z.re - 2) ≤ r := by
    have h4 : 4 * (z.re - 2) ≤ z.re ^ 2 - 4 := by nlinarith
    calc 2 * Real.sqrt (z.re - 2)
        = Real.sqrt 4 * Real.sqrt (z.re - 2) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ = Real.sqrt (4 * (z.re - 2)) := (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (z.re ^ 2 - 4) := Real.sqrt_le_sqrt h4
  have hconj : (z.re - r) * (z.re + r) = 4 := by nlinarith [hr_sq]
  have hsub_le : z.re - r ≤ 2 := by
    have hsum : 2 ≤ z.re + r := by linarith
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (z.re - 2) := Real.sqrt_pos.mpr (by linarith)
  have hbound : z.im * (z.re - r) / r ≤ z.im / Real.sqrt (z.re - 2) := by
    rw [div_le_div_iff₀ hr_pos hsqrt_pos]
    calc z.im * (z.re - r) * Real.sqrt (z.re - 2)
        ≤ z.im * 2 * Real.sqrt (z.re - 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hsub_le hz.le]
      _ = z.im * (2 * Real.sqrt (z.re - 2)) := by ring
      _ ≤ z.im * r := mul_le_mul_of_nonneg_left hr_ge hz.le
  have hdiv2 : z.im / Real.sqrt (z.re - 2) = 2 * (z.im / (2 * Real.sqrt (z.re - 2))) := by
    field_simp [hsqrt_pos.ne']
  linarith

/-- Far-field upper bound on `Im m_sc(z)` for `2 < |z.re|` and `0 < z.im`:
`Im m_sc(z) ≤ z.im / (|z.re| - 2) ^ 2`. -/
theorem im_resolventTransform_semicircleReal_le_div_sq {z : ℂ} (hre : 2 < |z.re|)
    (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / (|z.re| - 2) ^ 2 := by
  rw [MeasureTheory.im_resolventTransform]
  have hden_pos : 0 < (|z.re| - 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hae : ∀ᵐ x : ℝ ∂semicircleReal 0 1,
      z.im / ((x - z.re) ^ 2 + z.im ^ 2) ≤ z.im / (|z.re| - 2) ^ 2 := by
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with x hx
    have hx_le : |x| ≤ 2 := abs_le.mpr (by simpa using hx)
    have hgap : |z.re| - 2 ≤ |x - z.re| := by
      have htri := abs_sub_abs_le_abs_sub z.re x
      rw [abs_sub_comm] at htri
      linarith
    have hsq : (|z.re| - 2) ^ 2 ≤ (x - z.re) ^ 2 := by
      rw [← sq_abs (x - z.re)]
      exact pow_le_pow_left₀ (by linarith) hgap 2
    exact div_le_div_of_nonneg_left hz.le hden_pos (by nlinarith)
  have hint : Integrable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) (semicircleReal 0 1) := by
    refine (integrable_const (z.im⁻¹)).mono'
      (Continuous.aestronglyMeasurable (by
        refine continuous_const.div (by fun_prop) fun x ↦ by positivity)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hz]
    nlinarith [sq_nonneg (x - z.re)]
  calc ∫ x : ℝ, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂semicircleReal 0 1
      ≤ ∫ _ : ℝ, z.im / (|z.re| - 2) ^ 2 ∂semicircleReal 0 1 :=
        integral_mono_ae hint (integrable_const _) hae
    _ = z.im / (|z.re| - 2) ^ 2 := by simp [probReal_univ]

/-- Uniform lower bound on `Im m_sc(z)` on `|z.re| ≤ E₀, 0 < z.im ≤ η₀`:
`z.im / ((E₀ + 2)^2 + η₀^2) ≤ Im m_sc(z)`. -/
theorem div_le_im_resolventTransform_semicircleReal {z : ℂ} {E₀ η₀ : ℝ}
    (hE : |z.re| ≤ E₀) (hz : 0 < z.im) (hη : z.im ≤ η₀) :
    z.im / ((E₀ + 2) ^ 2 + η₀ ^ 2) ≤ (resolventTransform (semicircleReal 0 1) z).im := by
  rw [MeasureTheory.im_resolventTransform]
  have hE0_nn : 0 ≤ E₀ := (abs_nonneg _).trans hE
  have hη0_pos : 0 < η₀ := hz.trans_le hη
  have hden_pos : 0 < (E₀ + 2) ^ 2 + η₀ ^ 2 := by positivity
  have hae : ∀ᵐ x : ℝ ∂semicircleReal 0 1,
      z.im / ((E₀ + 2) ^ 2 + η₀ ^ 2) ≤ z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with x hx
    have hx_le : |x| ≤ 2 := abs_le.mpr (by simpa using hx)
    have hdiff : |x - z.re| ≤ E₀ + 2 := by
      have := abs_sub x z.re
      linarith
    have hsq1 : (x - z.re) ^ 2 ≤ (E₀ + 2) ^ 2 := by
      rw [← sq_abs (x - z.re)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hsq2 : z.im ^ 2 ≤ η₀ ^ 2 := pow_le_pow_left₀ hz.le hη 2
    exact div_le_div_of_nonneg_left hz.le (by positivity) (by linarith)
  have hint : Integrable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) (semicircleReal 0 1) := by
    refine (integrable_const (z.im⁻¹)).mono'
      (Continuous.aestronglyMeasurable (by
        refine continuous_const.div (by fun_prop) fun x ↦ by positivity)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hz]
    nlinarith [sq_nonneg (x - z.re)]
  calc z.im / ((E₀ + 2) ^ 2 + η₀ ^ 2)
      = ∫ _ : ℝ, z.im / ((E₀ + 2) ^ 2 + η₀ ^ 2) ∂semicircleReal 0 1 := by simp [probReal_univ]
    _ ≤ ∫ x : ℝ, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂semicircleReal 0 1 :=
        integral_mono_ae (integrable_const _) hint hae

/-- Near-edge upper bound on `Im m_sc(z)` for `|z.re| ≤ 3` and `0 < z.im ≤ 1`:
`Im m_sc(z) ≤ 2 * √(abs (|z.re| - 2) + z.im)`. -/
theorem je_im_resTrans_semi_le_two_sqrt {z : ℂ} (hE : |z.re| ≤ 3)
    (hz : 0 < z.im) (hη : z.im ≤ 1) :
    (resolventTransform (semicircleReal 0 1) z).im ≤
      2 * Real.sqrt (abs (|z.re| - 2) + z.im) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  have hD_im : D.im = 2 * m.im + z.im := by simp [D, semicircleStabilityDenom_def, m]
  have hm_le_D : 2 * m.im ≤ ‖D‖ := by
    have h1 : D.im ≤ ‖D‖ := (le_abs_self _).trans (Complex.abs_im_le_norm D)
    linarith
  have hD_sq : ‖D‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz, show (z - (0 : ℝ)) ^ 2 - 4 * ((1 : ℝ≥0) : ℂ) =
      (z - 2) * (z + 2) by push_cast; ring, norm_mul]
  have hbound : ‖z - 2‖ * ‖z + 2‖ ≤ 16 * (abs (|z.re| - 2) + z.im) := by
    have htri_norm : ∀ w : ℂ, ‖w‖ ≤ |w.re| + |w.im| := fun w ↦ by
      have h1 : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
      calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * I‖ := by rw [← h1]
        _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * I‖ := norm_add_le _ _
        _ = |w.re| + |w.im| := by simp [Complex.norm_real]
    by_cases hre : 0 ≤ z.re
    · have hp : ‖z + 2‖ ≤ 6 := by
        have := htri_norm (z + 2)
        have hre_le : z.re ≤ 3 := (abs_le.mp hE).2
        simp only [add_re, Complex.re_ofNat, add_im, Complex.im_ofNat, add_zero,
          abs_of_pos hz] at this
        rw [abs_of_nonneg (by linarith)] at this
        linarith
      have hm : ‖z - 2‖ ≤ |z.re - 2| + z.im := by
        have := htri_norm (z - 2)
        simpa [abs_of_pos hz] using this
      rw [abs_of_nonneg hre]
      nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]
    · push Not at hre
      have hm : ‖z - 2‖ ≤ 6 := by
        have := htri_norm (z - 2)
        have hre_ge : -3 ≤ z.re := (abs_le.mp hE).1
        simp only [sub_re, Complex.re_ofNat, sub_im, Complex.im_ofNat, sub_zero,
          abs_of_pos hz] at this
        rw [abs_of_neg (by linarith)] at this
        linarith
      have hp : ‖z + 2‖ ≤ |z.re + 2| + z.im := by
        have := htri_norm (z + 2)
        simpa [abs_of_pos hz] using this
      have habs : abs (|z.re| - 2) = |z.re + 2| := by
        rw [abs_of_neg hre, show -z.re - 2 = -(z.re + 2) by ring, abs_neg]
      rw [habs]
      nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]
  have hD_le : ‖D‖ ≤ 4 * Real.sqrt (abs (|z.re| - 2) + z.im) := by
    have hsq_le : ‖D‖ ^ 2 ≤ (4 * Real.sqrt (abs (|z.re| - 2) + z.im)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hD_sq]; linarith
    nlinarith [norm_nonneg D, Real.sqrt_nonneg (abs (|z.re| - 2) + z.im)]
  linarith

/-- Lipschitz bound on `m_sc(z)` in the upper half-plane:
`‖m_sc(z) - m_sc(w)‖ ≤ ‖z - w‖ / (z.im * w.im)`. -/
theorem je_norm_resTrans_semi_sub_le {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖resolventTransform (semicircleReal 0 1) z - resolventTransform (semicircleReal 0 1) w‖ ≤
      ‖z - w‖ / (z.im * w.im) := by
  have h := MeasureTheory.norm_resolventTransform_sub_le (μ := semicircleReal 0 1) hz.ne' hw.ne'
  simpa [abs_of_pos hz, abs_of_pos hw] using h

/-- Unconditional semicircle stability when the stability denominator is small:
if `‖semicircleResidual 0 1 z w‖ ≤ B` and `‖D(z)‖ ≤ 6 √B`, then `‖w - m_sc(z)‖ ≤ 7 √B`. -/
theorem semicircle_stability_small_denom {z w : ℂ} {B : ℝ} (hz : 0 < z.im)
    (hr : ‖semicircleResidual 0 1 z w‖ ≤ B)
    (hD : ‖semicircleStabilityDenom 0 1 z‖ ≤ 6 * Real.sqrt B) :
    ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤ 7 * Real.sqrt B := by
  set m := resolventTransform (semicircleReal 0 1) z
  set u := semicircleUnstableRoot 0 1 z
  have hmin := min_norm_sub_semicircleReal_roots_le_sqrt (a := 0) (v := 1) zero_lt_one hz w
  simp only [NNReal.coe_one, div_one] at hmin
  have hmin_le : min ‖w - m‖ ‖w - u‖ ≤ Real.sqrt B := hmin.trans (Real.sqrt_le_sqrt hr)
  have hdiff_mu : m - u = semicircleStabilityDenom 0 1 z := by
    dsimp only [m, u]
    rw [semicircleUnstableRoot_def, semicircleStabilityDenom_def]
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero]
    rw [inv_resolventTransform_semicircleReal_zero_one hz]
    ring
  rcases le_total ‖w - m‖ ‖w - u‖ with h | h
  · rw [min_eq_left h] at hmin_le
    linarith [Real.sqrt_nonneg B]
  · rw [min_eq_right h] at hmin_le
    have htri : ‖w - m‖ ≤ ‖w - u‖ + ‖u - m‖ := by
      have : w - m = (w - u) + (u - m) := by ring
      rw [this]; exact norm_add_le _ _
    rw [norm_sub_rev u m, hdiff_mu] at htri
    linarith

/-- **Vertical continuity bootstrap** for the semicircle quadratic equation along `E + i η_k`:
given a decreasing sequence `η_0 ≥ η_1 ≥ ... ≥ η_K > 0` and an increasing residual bound
`0 < B_0 ≤ ... ≤ B_K`, if `w_0` starts inside the stable basin `‖w_0 - m_0‖ ≤ ‖D_0‖ / 2` and
each step change is at most `√B_{k+1}`, then for EVERY `k`:
`‖w_k - m_k‖ ≤ 7 √B_k`, and whenever `6 √B_k < ‖D_k‖`, `‖w_k - m_k‖ ≤ 2 B_k / ‖D_k‖`. -/
theorem semicircle_vertical_bootstrap {E : ℝ} {K : ℕ}
    (η : Fin (K + 1) → ℝ) (hη_pos : ∀ k, 0 < η k)
    (hη_anti : ∀ (k : ℕ) (hk : k + 1 ≤ K), η ⟨k + 1, by omega⟩ ≤ η ⟨k, by omega⟩)
    (w : Fin (K + 1) → ℂ) (B : Fin (K + 1) → ℝ)
    (hB_pos : ∀ k, 0 < B k)
    (hB_mono : ∀ (k : ℕ) (hk : k + 1 ≤ K), B ⟨k, by omega⟩ ≤ B ⟨k + 1, by omega⟩)
    (hres : ∀ k, ‖semicircleResidual 0 1 ((E : ℂ) + (η k : ℂ) * I) (w k)‖ ≤ B k)
    (hinit : ‖w ⟨0, Nat.zero_lt_succ K⟩ -
        resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η ⟨0, Nat.zero_lt_succ K⟩ : ℂ) * I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η ⟨0, Nat.zero_lt_succ K⟩ : ℂ) * I)‖ / 2)
    (hstep : ∀ (k : ℕ) (hk : k + 1 ≤ K),
      ‖w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩‖ +
        ‖resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η ⟨k + 1, by omega⟩ : ℂ) * I) -
          resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η ⟨k, by omega⟩ : ℂ) * I)‖ ≤
        Real.sqrt (B ⟨k + 1, by omega⟩)) :
    ∀ k : Fin (K + 1),
      (6 * Real.sqrt (B k) < ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η k : ℂ) * I)‖ →
        ‖w k - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η k : ℂ) * I)‖ ≤
          2 * B k / ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η k : ℂ) * I)‖) ∧
      ‖w k - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η k : ℂ) * I)‖ ≤
        7 * Real.sqrt (B k) := by
  let z : Fin (K + 1) → ℂ := fun k ↦ (E : ℂ) + (η k : ℂ) * I
  have hz_im : ∀ k, 0 < (z k).im := fun k ↦ by simpa [z] using hη_pos k
  have hlarge : ∀ (k : ℕ) (hk : k ≤ K),
      6 * Real.sqrt (B ⟨k, by omega⟩) < ‖semicircleStabilityDenom 0 1 (z ⟨k, by omega⟩)‖ →
        ‖w ⟨k, by omega⟩ - resolventTransform (semicircleReal 0 1) (z ⟨k, by omega⟩)‖ ≤
          2 * B ⟨k, by omega⟩ / ‖semicircleStabilityDenom 0 1 (z ⟨k, by omega⟩)‖ := by
    intro k
    induction k with
    | zero =>
      intro hk _
      have h1 := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1)
        (hz_im ⟨0, Nat.zero_lt_succ K⟩) (by simpa [z] using hinit)
      refine h1.trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hres _) (by norm_num))
        (norm_nonneg _)
    | succ k ih =>
      intro hk hD_succ
      have hk0 : k ≤ K := by omega
      let k0 : Fin (K + 1) := ⟨k, by omega⟩
      let k1 : Fin (K + 1) := ⟨k + 1, by omega⟩
      have hD_mono : ‖semicircleStabilityDenom 0 1 (z k1)‖ ≤
          ‖semicircleStabilityDenom 0 1 (z k0)‖ :=
        je_norm_semiStabDenom_mono_im (hη_pos k1) (hη_anti k hk)
      have hsqrt_mono : Real.sqrt (B k0) ≤ Real.sqrt (B k1) :=
        Real.sqrt_le_sqrt (hB_mono k hk)
      have hD_prev : 6 * Real.sqrt (B k0) < ‖semicircleStabilityDenom 0 1 (z k0)‖ := by linarith
      have hprev := ih hk0 hD_prev
      have hprev_le : ‖w k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ ≤
          Real.sqrt (B k1) / 3 := by
        have hsqrt_pos : 0 < Real.sqrt (B k0) := Real.sqrt_pos.mpr (hB_pos k0)
        have h1 : 2 * B k0 / ‖semicircleStabilityDenom 0 1 (z k0)‖ ≤
            2 * B k0 / (6 * Real.sqrt (B k0)) :=
          div_le_div_of_nonneg_left (by linarith [hB_pos k0]) (by positivity) hD_prev.le
        have h2 : 2 * B k0 / (6 * Real.sqrt (B k0)) = Real.sqrt (B k0) / 3 := by
          field_simp [hsqrt_pos.ne']
          nlinarith [Real.sq_sqrt (hB_pos k0).le]
        linarith
      have htri : ‖w k1 - resolventTransform (semicircleReal 0 1) (z k1)‖ ≤
          ‖w k0 - resolventTransform (semicircleReal 0 1) (z k0)‖ +
            ‖w k1 - w k0‖ +
            ‖resolventTransform (semicircleReal 0 1) (z k1) -
              resolventTransform (semicircleReal 0 1) (z k0)‖ := by
        have hdecomp : w k1 - resolventTransform (semicircleReal 0 1) (z k1) =
            (w k0 - resolventTransform (semicircleReal 0 1) (z k0)) + (w k1 - w k0) -
              (resolventTransform (semicircleReal 0 1) (z k1) -
                resolventTransform (semicircleReal 0 1) (z k0)) := by ring
        rw [hdecomp]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hclose : ‖w k1 - resolventTransform (semicircleReal 0 1) (z k1)‖ ≤
          ‖semicircleStabilityDenom 0 1 (z k1)‖ / 2 := by
        have hst := hstep k hk
        have hsqrt1 : 0 < Real.sqrt (B k1) := Real.sqrt_pos.mpr (hB_pos k1)
        linarith
      have hstab := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1)
        (hz_im k1) (by simpa [z] using hclose)
      exact hstab.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hres k1) (by norm_num)) (norm_nonneg _))
  intro k
  have hk_le : k.val ≤ K := Nat.lt_succ_iff.mp k.isLt
  have h1 : 6 * Real.sqrt (B k) < ‖semicircleStabilityDenom 0 1 (z k)‖ →
      ‖w k - resolventTransform (semicircleReal 0 1) (z k)‖ ≤
        2 * B k / ‖semicircleStabilityDenom 0 1 (z k)‖ := hlarge k.val hk_le
  refine ⟨h1, ?_⟩
  by_cases hD : 6 * Real.sqrt (B k) < ‖semicircleStabilityDenom 0 1 (z k)‖
  · have h2 := h1 hD
    have hsqrt_pos : 0 < Real.sqrt (B k) := Real.sqrt_pos.mpr (hB_pos k)
    have h3 : 2 * B k / ‖semicircleStabilityDenom 0 1 (z k)‖ ≤
        2 * B k / (6 * Real.sqrt (B k)) :=
      div_le_div_of_nonneg_left (by linarith [hB_pos k]) (by positivity) hD.le
    have h4 : 2 * B k / (6 * Real.sqrt (B k)) = Real.sqrt (B k) / 3 := by
      field_simp [hsqrt_pos.ne']
      nlinarith [Real.sq_sqrt (hB_pos k).le]
    linarith
  · push Not at hD
    exact semicircle_stability_small_denom (hz_im k) (hres k) hD

end SemicircleEstimates

end ProbabilityTheory

/-! ### Section 2: Extended Principal Minor Resolvents and Resolvent Algebra -/

namespace Matrix

section MinorResolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Extended principal minor resolvent `G^{(T)}(z) : Matrix n n ℂ`, defined via
`ProbabilityTheory.minorResEntry`: agreeing with
`((A.submatrix (↑) (↑) : Matrix {a // a ∉ T} {a // a ∉ T} ℂ) - z • 1)⁻¹` off `T` and vanishing
on rows and columns in `T`. -/
def jMinRes (A : Matrix n n ℂ) (T : Finset n) (z : ℂ) : Matrix n n ℂ :=
  ProbabilityTheory.minorResEntry A z T

/-- Definitional expansion of `Matrix.jMinRes`. -/
theorem jMinRes_def (A : Matrix n n ℂ) (T : Finset n) (z : ℂ) (i j : n) :
    jMinRes A T z i j =
      if hi : i ∉ T then
        if hj : j ∉ T then
          ((A.submatrix ((↑) : {a : n // a ∉ T} → n) ((↑) : {a : n // a ∉ T} → n) - z • 1)⁻¹)
            ⟨i, hi⟩ ⟨j, hj⟩
        else 0
      else 0 := by
  by_cases hi : i ∉ T <;> by_cases hj : j ∉ T <;>
    simp [jMinRes, ProbabilityTheory.minorResEntry_def, ProbabilityTheory.minorRes_def,
      ProbabilityTheory.minorMatrix_def, hi, hj]

/-- `jMinRes A T z i j = 0` whenever `i ∈ T`. -/
theorem minorRes_apply_of_mem_left (A : Matrix n n ℂ) {T : Finset n} {z : ℂ} {i : n}
    (hi : i ∈ T) (j : n) : jMinRes A T z i j = 0 :=
  ProbabilityTheory.minorResEntry_of_mem_left A z hi j

/-- `jMinRes A T z i j = 0` whenever `j ∈ T`. -/
theorem minorRes_apply_of_mem_right (A : Matrix n n ℂ) {T : Finset n} {z : ℂ} (i : n) {j : n}
    (hj : j ∈ T) : jMinRes A T z i j = 0 :=
  ProbabilityTheory.minorResEntry_of_mem_right A z i hj

/-- Off `T`, `jMinRes A T z i j` equals the `(i, j)` entry of the minor inverse. -/
theorem minorRes_apply_of_notMem (A : Matrix n n ℂ) {T : Finset n} {z : ℂ} {i j : n}
    (hi : i ∉ T) (hj : j ∉ T) :
    jMinRes A T z i j =
      ((A.submatrix ((↑) : {a : n // a ∉ T} → n) ((↑) : {a : n // a ∉ T} → n) - z • 1)⁻¹)
        ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [jMinRes, ProbabilityTheory.minorResEntry_of_notMem A z T hi hj,
    ProbabilityTheory.minorRes_def, ProbabilityTheory.minorMatrix_def]

/-- With `T = ∅`, `jMinRes A ∅ z = (A - z • 1)⁻¹`. -/
@[simp, grind =]
theorem jMinRes_empty (A : Matrix n n ℂ) (z : ℂ) :
    jMinRes A ∅ z = (A - z • 1)⁻¹ := by
  ext i j
  exact ProbabilityTheory.minorResEntry_empty A z i j

/-- If `A` is complex-symmetric (`Aᵀ = A`), then `jMinRes A T z` is also symmetric. -/
theorem minorRes_transpose_of_transpose_eq {A : Matrix n n ℂ} (hA : Aᵀ = A) (T : Finset n)
    (z : ℂ) : (jMinRes A T z)ᵀ = jMinRes A T z :=
  ProbabilityTheory.minorResEntry_transpose_of_transpose_eq hA z T

/-- Symmetry of entries of `jMinRes A T z` when `Aᵀ = A`. -/
theorem minorRes_apply_symm {A : Matrix n n ℂ} (hA : Aᵀ = A) (T : Finset n) (z : ℂ) (i j : n) :
    jMinRes A T z j i = jMinRes A T z i j :=
  ProbabilityTheory.minorResEntry_apply_symm hA z T i j

end MinorResolvent

namespace IsHermitian

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Entrywise norm bound `‖jMinRes A T z i j‖ ≤ |z.im|⁻¹` for Hermitian `A` and `z.im ≠ 0`. -/
theorem norm_minorRes_apply_le (hA : A.IsHermitian) (T : Finset n) {z : ℂ} (hz : z.im ≠ 0)
    (i j : n) : ‖jMinRes A T z i j‖ ≤ |z.im|⁻¹ :=
  ProbabilityTheory.norm_minorResEntry_le_abs hA hz T i j

/-- Positive imaginary part of diagonal entries of `jMinRes A T z` off `T` when `0 < z.im`. -/
theorem je_im_minorRes_diag_pos (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : 0 < z.im)
    {i : n} (hi : i ∉ T) : 0 < (jMinRes A T z i i).im :=
  ProbabilityTheory.im_minorResEntry_self_pos hA hz hi

/-- Nonvanishing of diagonal entries of `jMinRes A T z` off `T` when `z.im ≠ 0`. -/
theorem jMinRes_diag_ne_zero (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {i : n} (hi : i ∉ T) : jMinRes A T z i i ≠ 0 :=
  ProbabilityTheory.minorResEntry_self_ne_zero hA hz hi

/-- **Minor Ward identity**: for Hermitian `A`, `z.im ≠ 0`, and `i ∉ T`,
`∑ j : n, ‖jMinRes A T z i j‖ ^ 2 = (jMinRes A T z i i).im / z.im`. -/
theorem sum_norm_minorRes_apply_sq (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {i : n} (hi : i ∉ T) :
    ∑ j : n, ‖jMinRes A T z i j‖ ^ 2 = (jMinRes A T z i i).im / z.im :=
  ProbabilityTheory.sum_norm_minorResEntry_sq_row_of_notMem hA hz T hi

/-- Parameter Lipschitz bound for `jMinRes A T z`:
`‖jMinRes A T z i j - jMinRes A T w i j‖ ≤ |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹`. -/
theorem norm_minorRes_sub_parameter_le (hA : A.IsHermitian) (T : Finset n) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (i j : n) :
    ‖jMinRes A T z i j - jMinRes A T w i j‖ ≤ |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹ :=
  ProbabilityTheory.norm_minorResEntry_sub_parameter_le hA hz hw T i j

/-- **Off-diagonal row expansion for minor resolvents**: for Hermitian `A`, `z.im ≠ 0`, `i ∉ T`,
and `k ∉ insert i T`,
`jMinRes A T z i k = -jMinRes A T z i i * ∑ a : n, A i a * jMinRes A (insert i T) z a k`. -/
theorem minorRes_offDiag_eq (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {i k : n} (hi : i ∉ T) (hk : k ∉ insert i T) :
    jMinRes A T z i k =
      -jMinRes A T z i i * ∑ a : n, A i a * jMinRes A (insert i T) z a k := by
  have hkT : k ∉ T := fun h ↦ hk (Finset.mem_insert_of_mem h)
  have hik : i ≠ k := fun h ↦ hk (Finset.mem_insert.mpr (Or.inl h.symm))
  dsimp only [jMinRes]
  rw [ProbabilityTheory.minorResEntry_offDiag_row hA hz hi hkT hik]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset (· ∉ insert i T) (Finset.univ : Finset n))
    fun a _ ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
  rw [ProbabilityTheory.minorResEntry_of_mem_left A z ha k, mul_zero]

/-- **Rank-one minor resolvent update formula**: for Hermitian `A`, `z.im ≠ 0`, `k ∉ T`,
`i ∉ insert k T`, `j ∉ insert k T`,
`G^{(T)}_{ij} - G^{(Tk)}_{ij} = G^{(T)}_{ik} * G^{(T)}_{kj} / G^{(T)}_{kk}`. -/
theorem minorRes_sub_insert (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {k i j : n} (hk : k ∉ T) (hi : i ∉ insert k T) (hj : j ∉ insert k T) :
    jMinRes A T z i j - jMinRes A (insert k T) z i j =
      jMinRes A T z i k * jMinRes A T z k j / jMinRes A T z k k := by
  dsimp only [jMinRes]
  rw [ProbabilityTheory.minorResEntry_insert hA hz hk hi hj]
  ring

/-- **Schur diagonal identity** for extended minor resolvents: for Hermitian `A`, `z.im ≠ 0`,
and `i ∉ T`,
`(jMinRes A T z i i)⁻¹ = A i i - z - ∑ a, ∑ b, A i a * jMinRes A (insert i T) z a b * A b i`. -/
theorem inv_minorRes_diag_eq (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {i : n} (hi : i ∉ T) :
    (jMinRes A T z i i)⁻¹ =
      A i i - z - ∑ a : n, ∑ b : n, A i a * jMinRes A (insert i T) z a b * A b i := by
  rw [jMinRes, ProbabilityTheory.inv_minorResEntry_self hA hz hi]
  congr 1
  calc
    ∑ k ∈ Finset.univ.filter (· ∉ insert i T),
        ∑ l ∈ Finset.univ.filter (· ∉ insert i T),
          star (A k i) * ProbabilityTheory.minorResEntry A z (insert i T) k l * A l i
      = ∑ a ∈ Finset.univ.filter (· ∉ insert i T),
          ∑ b ∈ Finset.univ.filter (· ∉ insert i T),
            A i a * ProbabilityTheory.minorResEntry A z (insert i T) a b * A b i := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hstar : star (A a i) = A i a := by simpa using hA.apply i a
          rw [hstar]
    _ = ∑ a : n,
          ∑ b ∈ Finset.univ.filter (· ∉ insert i T),
            A i a * ProbabilityTheory.minorResEntry A z (insert i T) a b * A b i := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
          exact Finset.sum_eq_zero fun b _ ↦ by
            rw [ProbabilityTheory.minorResEntry_of_mem_left A z ha b, mul_zero, zero_mul]
    _ = ∑ a : n, ∑ b : n, A i a * ProbabilityTheory.minorResEntry A z (insert i T) a b * A b i :=
        by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
          rw [ProbabilityTheory.minorResEntry_of_mem_right A z a hb, mul_zero, zero_mul]

/-- **Inverse-diagonal rank-one update** (core identity for fluctuation averaging):
for Hermitian `A`, `z.im ≠ 0`, `k ∉ T`, `i ∉ insert k T`,
`(G^{(T)}_{ii})⁻¹ - (G^{(Tk)}_{ii})⁻¹ =`
`-G^{(T)}_{ik} G^{(T)}_{ki} / (G^{(T)}_{ii} G^{(Tk)}_{ii} G^{(T)}_{kk})`. -/
theorem inv_minorRes_diag_sub_insert (hA : A.IsHermitian) {T : Finset n} {z : ℂ} (hz : z.im ≠ 0)
    {k i : n} (hk : k ∉ T) (hi : i ∉ insert k T) :
    (jMinRes A T z i i)⁻¹ - (jMinRes A (insert k T) z i i)⁻¹ =
      -(jMinRes A T z i k * jMinRes A T z k i) /
        (jMinRes A T z i i * jMinRes A (insert k T) z i i * jMinRes A T z k k) := by
  rw [jMinRes, jMinRes, ProbabilityTheory.inv_minorResEntry_self_insert hA hz hk hi]
  ring

/-- **Sharp trace-difference bound** for minor resolvents: for Hermitian `A`, `0 < z.im`, and
`i ∉ T`,
`‖∑ j, jMinRes A T z j j - ∑ j, jMinRes A (insert i T) z j j‖ ≤`
`  ‖jMinRes A T z i i‖ * (1 + (∑ a, ∑ b, A i a * G^{(iT)}_{ab} * A b i).im / z.im)`. -/
theorem norm_minorRes_trace_sub_insert_le_sharp (hA : A.IsHermitian) {T : Finset n} {z : ℂ}
    (hz : 0 < z.im) {i : n} (hi : i ∉ T) :
    ‖(∑ j : n, jMinRes A T z j j) - (∑ j : n, jMinRes A (insert i T) z j j)‖ ≤
      ‖jMinRes A T z i i‖ *
        (1 + (∑ a : n, ∑ b : n, A i a * jMinRes A (insert i T) z a b * A b i).im / z.im) :=
  ProbabilityTheory.norm_sum_minorResEntry_sub_insert_le_sharp hA hz T hi

/-- Unconditional trace-difference bound for minor resolvents:
`‖(∑ j, jMinRes A T z j j) - (∑ j, jMinRes A (insert i T) z j j)‖ ≤ z.im⁻¹`. -/
theorem norm_minorRes_trace_sub_insert_le (hA : A.IsHermitian) {T : Finset n} {z : ℂ}
    (hz : 0 < z.im) {i : n} (hi : i ∉ T) :
    ‖(∑ j : n, jMinRes A T z j j) - (∑ j : n, jMinRes A (insert i T) z j j)‖ ≤ z.im⁻¹ :=
  ProbabilityTheory.norm_sum_minorResEntry_sub_insert_le hA hz T hi

/-- Exact averaged self-consistent semicircle residual identity (eliminating `R i i` linearly up
to quadratic error): for Hermitian `A` on `[Nonempty n]` and `z.im ≠ 0`,
`(-z - m_A) * semicircleResidual 0 1 z m_A =`
`  (card n)⁻¹ * ∑ i, schurFluct i - (card n)⁻¹ * ∑ i, schurFluct i ^ 2 * R i i`. -/
theorem neg_add_mul_semicircleResidual_eq [Nonempty n] (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) :
    let mA : ℂ := ((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace
    (-z - mA) * ProbabilityTheory.semicircleResidual 0 1 z mA =
      ((Fintype.card n : ℂ)⁻¹) * ∑ i : n, A.schurFluctuation 1 z i -
        ((Fintype.card n : ℂ)⁻¹) *
          ∑ i : n, A.schurFluctuation 1 z i ^ 2 * (A - z • 1)⁻¹ i i := by
  intro mA
  rw [hA.semicircleResidual_normalized_trace_eq 1 hz]
  have hterm : ∀ i : n,
      (-z - mA) * (A.schurFluctuation 1 z i * (A - z • 1)⁻¹ i i) =
        A.schurFluctuation 1 z i - A.schurFluctuation 1 z i ^ 2 * (A - z • 1)⁻¹ i i := fun i ↦ by
    have hRii_ne : (A - z • 1)⁻¹ i i ≠ 0 := by
      have := hA.jMinRes_diag_ne_zero (T := ∅) hz (Finset.notMem_empty i)
      simpa using this
    have hinv : (A - z • 1)⁻¹ i i = (A.schurFluctuation 1 z i - z - mA)⁻¹ := by
      have h0 := hA.inv_sub_smul_one_apply_self_eq_schurFluctuation 1 hz i
      simpa [mA] using h0
    have h1 : (A.schurFluctuation 1 z i - z - mA) * (A - z • 1)⁻¹ i i = 1 := by
      have hne : A.schurFluctuation 1 z i - z - mA ≠ 0 := fun h0 ↦
        hRii_ne (by simpa [h0] using hinv)
      rw [hinv, mul_inv_cancel₀ hne]
    linear_combination A.schurFluctuation 1 z i * h1
  calc (-z - mA) * (((Fintype.card n : ℂ)⁻¹) *
          ∑ i : n, A.schurFluctuation 1 z i * (A - z • 1)⁻¹ i i)
      = ((Fintype.card n : ℂ)⁻¹) * ∑ i : n,
          (-z - mA) * (A.schurFluctuation 1 z i * (A - z • 1)⁻¹ i i) := by
        rw [mul_left_comm, Finset.mul_sum]
    _ = ((Fintype.card n : ℂ)⁻¹) * ∑ i : n,
          (A.schurFluctuation 1 z i - A.schurFluctuation 1 z i ^ 2 * (A - z • 1)⁻¹ i i) := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = _ := by rw [Finset.sum_sub_distrib, mul_sub]

/-- Decomposition of `A.schurFluctuation 1 z i` into centered fluctuation `Z_i` plus trace bias
`m_A - (card n)⁻¹ * ∑ a, jMinRes A {i} z a a`. -/
theorem schurFluctuation_eq_minorRes (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n) :
    A.schurFluctuation 1 z i =
      (A i i - ((∑ a : n, ∑ b : n, A i a * jMinRes A {i} z a b * A b i) -
          ((Fintype.card n : ℂ)⁻¹) * ∑ a : n, jMinRes A {i} z a a)) +
        (((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace -
          ((Fintype.card n : ℂ)⁻¹) * ∑ a : n, jMinRes A {i} z a a) := by
  have h1 := hA.inv_sub_smul_one_apply_self_eq_schurFluctuation 1 hz i
  have h2 := hA.inv_minorRes_diag_eq (T := ∅) hz (Finset.notMem_empty i)
  have hins : insert i (∅ : Finset n) = {i} := rfl
  simp only [jMinRes_empty, hins] at h2
  have hinv1 : ((A - z • 1)⁻¹ i i)⁻¹ =
      A.schurFluctuation 1 z i - z - ((Fintype.card n : ℂ)⁻¹) * (A - z • 1)⁻¹.trace := by
    rw [h1, inv_inv]; simp
  linear_combination h2 - hinv1

end IsHermitian

end Matrix

end
