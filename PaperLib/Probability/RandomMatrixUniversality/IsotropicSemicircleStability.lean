module

public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Stability

/-!
# Sharp Semicircle Stability, Continuity Bootstrap, and Multi-Minor Resolvents

Under standard Lean axioms, analytic and deterministic matrix tools for the Erdős--Yau--Yin
isotropic local
semicircle law:
1. Two-sided bounds on the standard semicircle Stieltjes transform `m_sc(z)` and its stability
   denominator `D(z) = 2 m_sc(z) + z`, including exterior decay
   `Im m_sc(z) ≤ (|E| + η) η / √(κ + η)` and monotonicity of `‖D(E + i η)‖` and
   `localLawControl N (E + i η)` in `η > 0`.
2. Quantitative quadratic dichotomy and decreasing-`η` continuity bootstrap step.
3. Uniform `ℓ^∞ → ℓ^∞` generalized-Wigner self-consistent stability with row-sum defect
   `c₃ / N`.
4. Zero-padded multi-minor resolvents `minorResolvent A T z` with diagonal Schur, off-diagonal
   Schur, symmetric off-diagonal Schur, rank-one update, Ward, Lipschitz, and trace-interlacing
   identities.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Sharp bounds on `m_sc(z)` and `semicircleStabilityDenom 0 1 z` -/

section SemicircleBounds

/-- Algebraic identity `1 - m_sc(z)^2 = -m_sc(z) * (2 m_sc(z) + z)` for `0 < z.im`. -/
theorem semicircle_one_sub_sq {z : ℂ} (hz : 0 < z.im) :
    1 - resolventTransform (semicircleReal 0 1) z ^ 2 =
      -resolventTransform (semicircleReal 0 1) z * semicircleStabilityDenom 0 1 z := by
  have hm := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hm; rw [semicircleStabilityDenom_def]
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hm ⊢
  linear_combination hm

/-- Algebraic identity `m_sc(z) - m_sc(z)⁻¹ = 2 m_sc(z) + z` for `0 < z.im`. -/
theorem semicircle_sub_inv {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal 0 1) z - (resolventTransform (semicircleReal 0 1) z)⁻¹ =
      semicircleStabilityDenom 0 1 z := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  refine mul_left_cancel₀ hm_ne ?_
  rw [mul_sub, mul_inv_cancel₀ hm_ne]
  have h := semicircle_one_sub_sq hz
  linear_combination -h

/-- Lower bound `(1 + ‖z‖)⁻¹ ≤ ‖m_sc(z)‖` for `0 < z.im`. -/
theorem norm_resolventTransform_semicircleReal_ge {z : ℂ} (hz : 0 < z.im) :
    (1 + ‖z‖)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_le : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hm := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hm
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hm
  have h1 : (1 : ℂ) = -m * (m + z) := by linear_combination hm
  have hnorm : (1 : ℝ) ≤ ‖m‖ * (1 + ‖z‖) := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖-m * (m + z)‖ := by rw [h1]
      _ = ‖m‖ * ‖m + z‖ := by rw [norm_mul, norm_neg]
      _ ≤ ‖m‖ * (‖m‖ + ‖z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le m z) (norm_nonneg m)
      _ ≤ ‖m‖ * (1 + ‖z‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg m)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

/-- Upper bound `‖m_sc(z)‖ ≤ z.im⁻¹` for `0 < z.im`. -/
theorem norm_resolventTransform_semicircleReal_le_inv_im {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ z.im⁻¹ := by
  have h := MeasureTheory.norm_resolventTransform_le (μ := semicircleReal 0 1)
    (z := z) (by simpa using hz.ne')
  simpa [Measure.real, measure_univ, abs_of_pos hz] using h

/-- Lower bound `z.im / (1 + ‖z‖)^2 ≤ (m_sc(z)).im` for `0 < z.im`. -/
theorem im_resolventTransform_semicircleReal_ge {z : ℂ} (hz : 0 < z.im) :
    z.im / (1 + ‖z‖) ^ 2 ≤ (resolventTransform (semicircleReal 0 1) z).im := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_ge : (1 + ‖z‖)⁻¹ ≤ ‖m‖ := norm_resolventTransform_semicircleReal_ge hz
  have hz_eq : z = -(m + m⁻¹) := by
    have hm := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at hm
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hm
    refine mul_right_cancel₀ hm_ne ?_
    rw [neg_mul, add_mul, inv_mul_cancel₀ hm_ne]; linear_combination hm
  have him : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    have h1 := congr_arg Complex.im hz_eq; rw [neg_im, add_im, Complex.inv_im] at h1
    rw [h1]; ring
  have hnsq_ge : ((1 + ‖z‖) ^ 2)⁻¹ ≤ Complex.normSq m := by
    rw [Complex.normSq_eq_norm_sq, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hm_ge 2
  have hinv_le : (Complex.normSq m)⁻¹ ≤ (1 + ‖z‖) ^ 2 := by
    have h := inv_anti₀ (by positivity) hnsq_ge
    rwa [inv_inv] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Exact squared modulus `‖z^2 - 4‖^2 = (E^2 - 4)^2 + 2 (E^2 + 4) η^2 + η^4`. -/
theorem norm_sq_sub_four_sq (z : ℂ) :
    ‖z ^ 2 - 4‖ ^ 2 = (z.re ^ 2 - 4) ^ 2 + 2 * (z.re ^ 2 + 4) * z.im ^ 2 + z.im ^ 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (z ^ 2 - 4).re = z.re ^ 2 - z.im ^ 2 - 4 := by simp [sq, mul_re]
  have him : (z ^ 2 - 4).im = 2 * z.re * z.im := by simp [sq, mul_im]; ring
  rw [hre, him]; ring

/-- Monotonicity of `‖semicircleStabilityDenom 0 1 (E + i η)‖` in `η > 0`. -/
theorem iso_norm_scStabDenom_mono_im (E : ℝ) {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) :
    ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₁ : ℂ) * Complex.I)‖ ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₂ : ℂ) * Complex.I)‖ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hη
  rw [norm_semicircleStabilityDenom (by simpa using hη₁),
    norm_semicircleStabilityDenom (by simpa using hη₂)]
  refine Real.sqrt_le_sqrt ?_
  have hsq : ‖((E : ℂ) + (η₁ : ℂ) * Complex.I) ^ 2 - 4‖ ^ 2 ≤
      ‖((E : ℂ) + (η₂ : ℂ) * Complex.I) ^ 2 - 4‖ ^ 2 := by
    simp only [norm_sq_sub_four_sq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    have hsq12 : η₁ ^ 2 ≤ η₂ ^ 2 := pow_le_pow_left₀ hη₁.le hη 2
    have h412 : η₁ ^ 4 ≤ η₂ ^ 4 := pow_le_pow_left₀ hη₁.le hη 4
    nlinarith [sq_nonneg E]
  have hle :
      ‖(((E : ℂ) + (η₁ : ℂ) * Complex.I) - (0 : ℝ)) ^ 2 -
        4 * ((1 : ℝ≥0) : ℂ)‖ ^ 2 ≤
      ‖(((E : ℂ) + (η₂ : ℂ) * Complex.I) - (0 : ℝ)) ^ 2 -
        4 * ((1 : ℝ≥0) : ℂ)‖ ^ 2 := by
    simpa using hsq
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hle

private lemma min_max_re_sub_two (E : ℝ) :
    (min |E - 2| |E + 2| = |(|E| - 2)|) ∧ (max |E - 2| |E + 2| = |E| + 2) := by
  by_cases hE : 0 ≤ E
  · rw [abs_of_nonneg hE, abs_of_nonneg (by linarith : 0 ≤ E + 2)]
    have hle : |E - 2| ≤ E + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨min_eq_left hle, max_eq_right hle⟩
  · push Not at hE
    rw [abs_of_neg hE, abs_of_neg (by linarith : E - 2 < 0)]
    have hle : |E + 2| ≤ -(E - 2) := abs_le.mpr ⟨by linarith, by linarith⟩
    have heq : |E + 2| = |-E - 2| := by rw [← abs_neg (E + 2)]; congr 1; ring
    exact ⟨(min_eq_right hle).trans heq, (max_eq_left hle).trans (by ring)⟩

/-- Lower bound `√(|(|z.re| - 2)| + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖` for
`0 < z.im`. -/
theorem sqrt_edgeDist_add_im_le_norm_semicircleStabilityDenom {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (|(|z.re| - 2)| + z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  rw [norm_semicircleStabilityDenom hz]
  refine Real.sqrt_le_sqrt ?_
  have hfac : (z - (0 : ℝ)) ^ 2 - 4 * ((1 : ℝ≥0) : ℂ) = (z - 2) * (z + 2) := by
    push_cast; ring
  rw [hfac, norm_mul]
  have hsub_sq : (z.re - 2) ^ 2 + z.im ^ 2 = ‖z - 2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hadd_sq : (z.re + 2) ^ 2 + z.im ^ 2 = ‖z + 2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have h1 : |z.re - 2| + z.im ≤ Real.sqrt 2 * ‖z - 2‖ := by
    have hsq : (|z.re - 2| + z.im) ^ 2 ≤ (Real.sqrt 2 * ‖z - 2‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h' : |z.re - 2| ^ 2 + z.im ^ 2 = ‖z - 2‖ ^ 2 := by simpa [sq_abs] using hsub_sq
      nlinarith [sq_nonneg (|z.re - 2| - z.im)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have h2 : |z.re + 2| + z.im ≤ Real.sqrt 2 * ‖z + 2‖ := by
    have hsq : (|z.re + 2| + z.im) ^ 2 ≤ (Real.sqrt 2 * ‖z + 2‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h' : |z.re + 2| ^ 2 + z.im ^ 2 = ‖z + 2‖ ^ 2 := by simpa [sq_abs] using hadd_sq
      nlinarith [sq_nonneg (|z.re + 2| - z.im)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hre1 : |z.re - 2| ≤ ‖z - 2‖ := by
    have := Complex.abs_re_le_norm (z - 2); simpa using this
  have hre2 : |z.re + 2| ≤ ‖z + 2‖ := by
    have := Complex.abs_re_le_norm (z + 2); simpa using this
  have hmm := min_max_re_sub_two z.re
  have hrt2_le : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  by_cases hcmp : |z.re - 2| ≤ |z.re + 2|
  · have hκ : |z.re - 2| = |(|z.re| - 2)| := by rw [← hmm.1, min_eq_left hcmp]
    have hbig : 2 ≤ ‖z + 2‖ := by
      have : |z.re| + 2 = |z.re + 2| := by rw [← hmm.2, max_eq_right hcmp]
      linarith [abs_nonneg z.re]
    have hprod : (|(|z.re| - 2)| + z.im) * 2 ≤ (Real.sqrt 2 * ‖z - 2‖) * ‖z + 2‖ := by
      rw [← hκ]; exact mul_le_mul h1 hbig (by norm_num) (by positivity)
    nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]
  · push Not at hcmp
    have hκ : |z.re + 2| = |(|z.re| - 2)| := by rw [← hmm.1, min_eq_right hcmp.le]
    have hbig : 2 ≤ ‖z - 2‖ := by
      have : |z.re| + 2 = |z.re - 2| := by rw [← hmm.2, max_eq_left hcmp.le]
      linarith [abs_nonneg z.re]
    have hprod : 2 * (|(|z.re| - 2)| + z.im) ≤ ‖z - 2‖ * (Real.sqrt 2 * ‖z + 2‖) := by
      rw [← hκ]; exact mul_le_mul hbig h2 (by positivity) (norm_nonneg _)
    nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]

/-- Upper bound `‖semicircleStabilityDenom 0 1 z‖ ≤ √(|z.re| + 2 + z.im) *
√(|(|z.re| - 2)| + z.im)`. -/
theorem norm_semicircleStabilityDenom_le {z : ℂ} (hz : 0 < z.im) :
    ‖semicircleStabilityDenom 0 1 z‖ ≤
      Real.sqrt (|z.re| + 2 + z.im) * Real.sqrt (|(|z.re| - 2)| + z.im) := by
  rw [norm_semicircleStabilityDenom hz,
    ← Real.sqrt_mul (by linarith [abs_nonneg z.re])]
  refine Real.sqrt_le_sqrt ?_
  have hfac : (z - (0 : ℝ)) ^ 2 - 4 * ((1 : ℝ≥0) : ℂ) = (z - 2) * (z + 2) := by
    push_cast; ring
  rw [hfac, norm_mul]
  have hle1 : ‖z - 2‖ ≤ |z.re - 2| + z.im := by
    have := Complex.norm_le_abs_re_add_abs_im (z - 2)
    simpa [abs_of_pos hz] using this
  have hle2 : ‖z + 2‖ ≤ |z.re + 2| + z.im := by
    have := Complex.norm_le_abs_re_add_abs_im (z + 2)
    simpa [abs_of_pos hz] using this
  have hmm := min_max_re_sub_two z.re
  by_cases hcmp : |z.re - 2| ≤ |z.re + 2|
  · have hκ : |z.re - 2| = |(|z.re| - 2)| := by rw [← hmm.1, min_eq_left hcmp]
    have hbig : |z.re + 2| = |z.re| + 2 := by rw [← hmm.2, max_eq_right hcmp]
    calc ‖z - 2‖ * ‖z + 2‖ ≤ (|z.re - 2| + z.im) * (|z.re + 2| + z.im) :=
          mul_le_mul hle1 hle2 (norm_nonneg _) (by positivity)
      _ = (|z.re| + 2 + z.im) * (|(|z.re| - 2)| + z.im) := by rw [hκ, hbig]; ring
  · push Not at hcmp
    have hκ : |z.re + 2| = |(|z.re| - 2)| := by rw [← hmm.1, min_eq_right hcmp.le]
    have hbig : |z.re - 2| = |z.re| + 2 := by rw [← hmm.2, max_eq_left hcmp.le]
    calc ‖z - 2‖ * ‖z + 2‖ ≤ (|z.re - 2| + z.im) * (|z.re + 2| + z.im) :=
          mul_le_mul hle1 hle2 (norm_nonneg _) (by positivity)
      _ = (|z.re| + 2 + z.im) * (|(|z.re| - 2)| + z.im) := by rw [hκ, hbig]

/-- Everywhere in `ℂ₊`, `Im m_sc(z) ≤ ‖semicircleStabilityDenom 0 1 z‖ / 2`. -/
theorem im_resolventTransform_semicircleReal_le_half_norm_denom {z : ℂ} (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤
      ‖semicircleStabilityDenom 0 1 z‖ / 2 := by
  have hDim : (semicircleStabilityDenom 0 1 z).im =
      2 * (resolventTransform (semicircleReal 0 1) z).im + z.im := by
    simp [semicircleStabilityDenom_def]
  have hle : (semicircleStabilityDenom 0 1 z).im ≤ ‖semicircleStabilityDenom 0 1 z‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  linarith

/-- Exterior decay: for `2 ≤ |z.re|` and `0 < z.im`,
`Im m_sc(z) ≤ (|z.re| + z.im) * z.im / √(|(|z.re| - 2)| + z.im)`. -/
theorem im_resolventTransform_semicircleReal_exterior_le {z : ℂ} (hz : 0 < z.im)
    (hE : 2 ≤ |z.re|) :
    (resolventTransform (semicircleReal 0 1) z).im ≤
      (|z.re| + z.im) * z.im / Real.sqrt (|(|z.re| - 2)| + z.im) := by
  set D := semicircleStabilityDenom 0 1 z
  have hD_im_eq : D.im = 2 * (resolventTransform (semicircleReal 0 1) z).im + z.im := by
    simp [D, semicircleStabilityDenom_def]
  have hm_im : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
    im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hD_im_pos : 0 < D.im := by linarith
  have hD_sq : D ^ 2 = z ^ 2 - 4 := by
    simpa [D] using semicircleStabilityDenom_sq (a := 0) (v := 1) hz
  have hre_sq : D.re ^ 2 - D.im ^ 2 = (z.re ^ 2 - 4) - z.im ^ 2 := by
    have h := congr_arg Complex.re hD_sq
    simp only [sq, mul_re, sub_re] at h; norm_num at h; linarith
  have him_sq : D.re * D.im = z.re * z.im := by
    have h := congr_arg Complex.im hD_sq
    simp only [sq, mul_im, sub_im] at h; norm_num at h; linarith
  have hnorm_sq : D.re ^ 2 + D.im ^ 2 = ‖D‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hD_ge : Real.sqrt (|(|z.re| - 2)| + z.im) ≤ ‖D‖ :=
    sqrt_edgeDist_add_im_le_norm_semicircleStabilityDenom hz
  have hsqrt_pos : 0 < Real.sqrt (|(|z.re| - 2)| + z.im) :=
    Real.sqrt_pos.mpr (by linarith [abs_nonneg (|z.re| - 2)])
  have hkey : D.im * ‖D‖ ≤ 2 * (|z.re| + z.im) * z.im := by
    by_cases hre : ‖D‖ / 2 ≤ |D.re|
    · have habs : |D.re| * D.im = |z.re| * z.im := by
        have := congr_arg abs him_sq
        rw [abs_mul, abs_mul, abs_of_pos hD_im_pos, abs_of_pos hz] at this
        exact this
      have h1 : (‖D‖ / 2) * D.im ≤ |D.re| * D.im :=
        mul_le_mul_of_nonneg_right hre hD_im_pos.le
      nlinarith [sq_nonneg z.im]
    · push Not at hre
      have hre_sq_lt : D.re ^ 2 ≤ ‖D‖ ^ 2 / 4 := by
        have h1 : |D.re| ^ 2 ≤ (‖D‖ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hre.le 2
        rw [sq_abs] at h1; linarith
      have hE2 : 0 ≤ z.re ^ 2 - 4 := by
        have : (2 : ℝ) ^ 2 ≤ |z.re| ^ 2 := pow_le_pow_left₀ (by norm_num) hE 2
        rw [sq_abs] at this; linarith
      have hD2_le : ‖D‖ ^ 2 ≤ 2 * z.im ^ 2 := by linarith
      have hDim_le : D.im ≤ ‖D‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have h1 : D.im * ‖D‖ ≤ ‖D‖ ^ 2 := by nlinarith [norm_nonneg D]
      nlinarith [abs_nonneg z.re]
  have hDim_mul : D.im * Real.sqrt (|(|z.re| - 2)| + z.im) ≤ 2 * (|z.re| + z.im) * z.im :=
    (mul_le_mul_of_nonneg_left hD_ge hD_im_pos.le).trans hkey
  rw [le_div_iff₀ hsqrt_pos]
  nlinarith

/-- Bulk lower bound: for `|z.re| ≤ 2` and `0 < z.im`,
`√(|(|z.re| - 2)| + z.im) / (6 * (1 + ‖z‖)^2) ≤ Im m_sc(z)`. -/
theorem im_resolventTransform_semicircleReal_bulk_ge {z : ℂ} (hz : 0 < z.im)
    (hE : |z.re| ≤ 2) :
    Real.sqrt (|(|z.re| - 2)| + z.im) / (6 * (1 + ‖z‖) ^ 2) ≤
      (resolventTransform (semicircleReal 0 1) z).im := by
  set D := semicircleStabilityDenom 0 1 z
  set m := resolventTransform (semicircleReal 0 1) z
  have hD_im_eq : D.im = 2 * m.im + z.im := by simp [D, m, semicircleStabilityDenom_def]
  have hm_ge := im_resolventTransform_semicircleReal_ge hz
  have hD_ge : Real.sqrt (|(|z.re| - 2)| + z.im) ≤ ‖D‖ :=
    sqrt_edgeDist_add_im_le_norm_semicircleStabilityDenom hz
  have hD_sq : D ^ 2 = z ^ 2 - 4 := by
    simpa [D] using semicircleStabilityDenom_sq (a := 0) (v := 1) hz
  have hre_sq : D.re ^ 2 - D.im ^ 2 = (z.re ^ 2 - 4) - z.im ^ 2 := by
    have h := congr_arg Complex.re hD_sq
    simp only [sq, mul_re, sub_re] at h; norm_num at h; linarith
  have hnorm_sq : D.re ^ 2 + D.im ^ 2 = ‖D‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hE2 : z.re ^ 2 - 4 ≤ 0 := by
    have : |z.re| ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [sq_abs] at this; linarith
  have hDim_pos : 0 < D.im := by
    have hpos := im_resolventTransform_pos (μ := semicircleReal 0 1)
      (IsProbabilityMeasure.ne_zero _) hz
    linarith
  have hDim_ge : 2 * ‖D‖ / 3 ≤ D.im := by
    have h1 : ‖D‖ ^ 2 ≤ 2 * D.im ^ 2 := by nlinarith [sq_nonneg z.im]
    nlinarith [norm_nonneg D]
  have h1z : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  by_cases hbig : ‖D‖ / 6 ≤ z.im
  · calc Real.sqrt (|(|z.re| - 2)| + z.im) / (6 * (1 + ‖z‖) ^ 2)
        ≤ ‖D‖ / (6 * (1 + ‖z‖) ^ 2) := by gcongr
      _ = (‖D‖ / 6) / (1 + ‖z‖) ^ 2 := by rw [div_div]
      _ ≤ z.im / (1 + ‖z‖) ^ 2 := by gcongr
      _ ≤ m.im := hm_ge
  · push Not at hbig
    have hm_ge2 : ‖D‖ / 4 ≤ m.im := by linarith
    calc Real.sqrt (|(|z.re| - 2)| + z.im) / (6 * (1 + ‖z‖) ^ 2)
        ≤ ‖D‖ / (6 * (1 + ‖z‖) ^ 2) := by gcongr
      _ ≤ ‖D‖ / 4 := div_le_div_of_nonneg_left (norm_nonneg D) (by positivity) (by nlinarith)
      _ ≤ m.im := hm_ge2

/-- `Im m_sc(E + i η) / η` is antitone in `η > 0`. -/
theorem im_resolventTransform_div_im_anti (E : ℝ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁)
    (hη : η₁ ≤ η₂) :
    (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₂ : ℂ) * Complex.I)).im / η₂ ≤
      (resolventTransform (semicircleReal 0 1)
        ((E : ℂ) + (η₁ : ℂ) * Complex.I)).im / η₁ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hη
  rw [MeasureTheory.im_resolventTransform, MeasureTheory.im_resolventTransform]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  have hdiv (η : ℝ) (hη0 : 0 < η) :
      (∫ x, η / ((x - E) ^ 2 + η ^ 2) ∂semicircleReal 0 1) / η =
        ∫ x, ((x - E) ^ 2 + η ^ 2)⁻¹ ∂semicircleReal 0 1 := by
    rw [div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    field_simp [hη0.ne']
  rw [hdiv η₁ hη₁, hdiv η₂ hη₂]
  have hint (η : ℝ) (hη0 : 0 < η) :
      Integrable (fun x : ℝ ↦ ((x - E) ^ 2 + η ^ 2)⁻¹) (semicircleReal 0 1) := by
    have hcont : Continuous fun x : ℝ ↦ ((x - E) ^ 2 + η ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
    refine Integrable.mono' (integrable_const (η ^ 2)⁻¹) hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (sq_pos_of_pos hη0) (by nlinarith [sq_nonneg (x - E)])
  refine integral_mono (hint η₂ hη₂) (hint η₁ hη₁) fun x ↦ ?_
  have hsq : η₁ ^ 2 ≤ η₂ ^ 2 := pow_le_pow_left₀ hη₁.le hη 2
  exact inv_anti₀ (by positivity) (by linarith)

/-- `localLawControl N (E + i η)` is antitone in `η > 0`. -/
theorem localLawControl_anti_im {N : ℕ} (hN : 0 < N) (E : ℝ) {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) :
    localLawControl N ((E : ℂ) + (η₂ : ℂ) * Complex.I) ≤
      localLawControl N ((E : ℂ) + (η₁ : ℂ) * Complex.I) := by
  rw [localLawControl_def, localLawControl_def]
  simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add,
    add_zero]
  refine add_le_add ?_ (inv_anti₀ (mul_pos (Nat.cast_pos.mpr hN) hη₁)
    (mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg N)))
  refine Real.sqrt_le_sqrt ?_
  have h1 := im_resolventTransform_div_im_anti E hη₁ hη
  rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)

/-- Lower bound `(√N * (1 + ‖z‖))⁻¹ ≤ localLawControl N z` for `0 < N` and `0 < z.im`. -/
theorem inv_sqrt_mul_le_localLawControl {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) :
    (Real.sqrt N * (1 + ‖z‖))⁻¹ ≤ localLawControl N z := by
  rw [localLawControl_def]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  have hm := im_resolventTransform_semicircleReal_ge hz
  have h1 : ((N : ℝ) * (1 + ‖z‖) ^ 2)⁻¹ ≤
      (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : z.im ≤ (resolventTransform (semicircleReal 0 1) z).im * (1 + ‖z‖) ^ 2 :=
      (div_le_iff₀ (by positivity)).mp hm
    nlinarith
  have hsqrt : (Real.sqrt N * (1 + ‖z‖))⁻¹ =
      Real.sqrt ((N : ℝ) * (1 + ‖z‖) ^ 2)⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  exact Real.sqrt_le_sqrt h1

/-- Exterior bound `Ψ(z)^2 / √(κ + η) ≤ C(τ) * exteriorLocalLawControl N z` on
`2 ≤ |z.re| ≤ τ⁻¹, 0 < z.im ≤ τ⁻¹`. -/
theorem localLawControl_sq_div_sqrt_le_exterior {N : ℕ} (hN : 0 < N) {τ : ℝ} {z : ℂ}
    (hz : 0 < z.im) (hE2 : 2 ≤ |z.re|) (hE : |z.re| ≤ τ⁻¹) (hη : z.im ≤ τ⁻¹) :
    localLawControl N z ^ 2 / Real.sqrt (|(|z.re| - 2)| + z.im) ≤
      (4 * τ⁻¹ + 2) *
        (((N : ℝ) * (|(|z.re| - 2)| + z.im))⁻¹ +
          (((N : ℝ) * z.im) ^ 2 * Real.sqrt (|(|z.re| - 2)| + z.im))⁻¹) := by
  set κη := |(|z.re| - 2)| + z.im
  have hκη_pos : 0 < κη := by linarith [abs_nonneg (|z.re| - 2)]
  have hsqrt_pos : 0 < Real.sqrt κη := Real.sqrt_pos.mpr hκη_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτ_pos : 0 < τ⁻¹ := lt_of_lt_of_le (by positivity) hE
  have hsq : localLawControl N z ^ 2 ≤
      2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
        2 * (((N : ℝ) * z.im) ^ 2)⁻¹ := by
    rw [localLawControl_def]
    have hnn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) :=
      div_nonneg (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le (by positivity)
    set a := Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))
    set b := ((N : ℝ) * z.im)⁻¹
    have h2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    rwa [Real.sq_sqrt hnn, inv_pow] at h2
  have him := im_resolventTransform_semicircleReal_exterior_le hz hE2
  have hterm1 : (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) /
      Real.sqrt κη ≤ (2 * τ⁻¹) * ((N : ℝ) * κη)⁻¹ := by
    have h1 : (resolventTransform (semicircleReal 0 1) z).im ≤
        (2 * τ⁻¹) * z.im / Real.sqrt κη :=
      him.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hz.le) hsqrt_pos.le)
    rw [div_le_iff₀ hsqrt_pos, div_le_iff₀ (mul_pos hN_pos hz)]
    calc (resolventTransform (semicircleReal 0 1) z).im
        ≤ 2 * τ⁻¹ * z.im / Real.sqrt κη := h1
      _ = 2 * τ⁻¹ * ((N : ℝ) * κη)⁻¹ * Real.sqrt κη * ((N : ℝ) * z.im) := by
          have hsq' : (Real.sqrt κη) ^ 2 = κη := Real.sq_sqrt hκη_pos.le
          field_simp [hsqrt_pos.ne', hN_pos.ne', hκη_pos.ne']
          rw [hsq']
  have hterm2 : (((N : ℝ) * z.im) ^ 2)⁻¹ / Real.sqrt κη =
      (((N : ℝ) * z.im) ^ 2 * Real.sqrt κη)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv]
  calc localLawControl N z ^ 2 / Real.sqrt κη
      ≤ (2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
          2 * (((N : ℝ) * z.im) ^ 2)⁻¹) / Real.sqrt κη := by gcongr
    _ = 2 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) / Real.sqrt κη) +
          2 * ((((N : ℝ) * z.im) ^ 2)⁻¹ / Real.sqrt κη) := by ring
    _ ≤ 2 * ((2 * τ⁻¹) * ((N : ℝ) * κη)⁻¹) +
          2 * (((N : ℝ) * z.im) ^ 2 * Real.sqrt κη)⁻¹ := by rw [hterm2]; gcongr
    _ ≤ (4 * τ⁻¹ + 2) *
          (((N : ℝ) * κη)⁻¹ + (((N : ℝ) * z.im) ^ 2 * Real.sqrt κη)⁻¹) := by
        have hA : 0 ≤ ((N : ℝ) * κη)⁻¹ := by positivity
        have hB : 0 ≤ (((N : ℝ) * z.im) ^ 2 * Real.sqrt κη)⁻¹ := by positivity
        nlinarith

end SemicircleBounds

/-! ### Quadratic dichotomy and decreasing-`η` continuity bootstrap -/

section QuadraticBootstrap

/-- Unconditional quadratic bound in the small-discriminant regime `‖D‖ ≤ 4 √R`. -/
theorem quadratic_bound_small_denom {D w r : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (heq : D * w + w ^ 2 = r) (hr : ‖r‖ ≤ R) (hD : ‖D‖ ≤ 4 * Real.sqrt R) :
    ‖w‖ ≤ 5 * Real.sqrt R := by
  have htri : ‖w‖ ^ 2 - ‖D‖ * ‖w‖ ≤ R := by
    have h1 : ‖w ^ 2‖ - ‖D * w‖ ≤ ‖D * w + w ^ 2‖ := by
      have := norm_sub_norm_le (w ^ 2) (-(D * w))
      simpa [sub_neg_eq_add, add_comm] using this
    rw [norm_pow, norm_mul, heq] at h1
    linarith
  have hsq : (‖w‖ - ‖D‖ / 2) ^ 2 ≤ 5 * R := by
    have hD2 : ‖D‖ ^ 2 ≤ 16 * R := by
      have := pow_le_pow_left₀ (norm_nonneg D) hD 2
      rw [mul_pow, Real.sq_sqrt hR] at this; linarith
    nlinarith
  have hdiff : ‖w‖ - ‖D‖ / 2 ≤ 3 * Real.sqrt R := by
    have h1 : (‖w‖ - ‖D‖ / 2) ^ 2 ≤ (3 * Real.sqrt R) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hR]; linarith
    nlinarith [Real.sqrt_nonneg R]
  linarith

/-- Quadratic dichotomy: when `‖w‖ ≤ ‖D‖ / 2`, `D * w + w^2 = r` forces
`‖w‖ ≤ 2 ‖r‖ / ‖D‖`. -/
theorem quadratic_dichotomy {D w r : ℂ} (hD : 0 < ‖D‖) (heq : D * w + w ^ 2 = r)
    (hw : ‖w‖ ≤ ‖D‖ / 2) : ‖w‖ ≤ 2 * ‖r‖ / ‖D‖ := by
  have hfac : w * (D + w) = r := by linear_combination heq
  have hrev : ‖D‖ / 2 ≤ ‖D + w‖ := by
    have := norm_sub_norm_le D (-w)
    rw [sub_neg_eq_add, norm_neg] at this; linarith
  have hprod : ‖w‖ * (‖D‖ / 2) ≤ ‖r‖ := by
    calc ‖w‖ * (‖D‖ / 2) ≤ ‖w‖ * ‖D + w‖ :=
          mul_le_mul_of_nonneg_left hrev (norm_nonneg w)
      _ = ‖w * (D + w)‖ := (norm_mul w (D + w)).symm
      _ = ‖r‖ := by rw [hfac]
  rw [le_div_iff₀ hD]; linarith

/-- Single continuity-bootstrap step from `z'` (larger `η`) to `z` (smaller `η`). -/
theorem quadratic_continuity_step {D D' w w' r : ℂ} {R R' δ : ℝ}
    (hR' : 0 ≤ R') (hRR' : R' ≤ R) (hD_pos : 0 < ‖D‖) (hDD' : ‖D‖ ≤ ‖D'‖)
    (heq : D * w + w ^ 2 = r) (hr : ‖r‖ ≤ R) (hjump : ‖w - w'‖ ≤ δ)
    (hδ : δ ≤ ‖D‖ / 8)
    (hprev : 4 * Real.sqrt R' ≤ ‖D'‖ → ‖w'‖ ≤ 2 * R' / ‖D'‖) :
    ‖w‖ ≤ 5 * Real.sqrt R ∧
      (4 * Real.sqrt R ≤ ‖D‖ → ‖w‖ ≤ 2 * R / ‖D‖) := by
  have hR : 0 ≤ R := hR'.trans hRR'
  by_cases hbig : 4 * Real.sqrt R ≤ ‖D‖
  · have hbig' : 4 * Real.sqrt R' ≤ ‖D'‖ :=
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRR') (by norm_num)).trans hbig).trans hDD'
    have hw' : ‖w'‖ ≤ 2 * R' / ‖D'‖ := hprev hbig'
    have hD'_pos : 0 < ‖D'‖ := hD_pos.trans_le hDD'
    have hfrac_le : 2 * R' / ‖D'‖ ≤ 2 * R / ‖D‖ := by
      calc 2 * R' / ‖D'‖ ≤ 2 * R / ‖D'‖ := by gcongr
        _ ≤ 2 * R / ‖D‖ := div_le_div_of_nonneg_left (by positivity) hD_pos hDD'
    have hfrac_D : 2 * R / ‖D‖ ≤ ‖D‖ / 8 := by
      have h16 : 16 * R ≤ ‖D‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hbig 2
        rw [mul_pow, Real.sq_sqrt hR] at this; linarith
      rw [div_le_div_iff₀ hD_pos (by norm_num)]; linarith
    have hw_small : ‖w‖ ≤ ‖D‖ / 2 := by
      have htri : ‖w‖ ≤ ‖w'‖ + ‖w - w'‖ := by
        have := norm_add_le w' (w - w'); simpa [add_sub_cancel] using this
      linarith
    have hsharp : ‖w‖ ≤ 2 * R / ‖D‖ :=
      (quadratic_dichotomy hD_pos heq hw_small).trans
        (div_le_div_of_nonneg_right (by linarith) hD_pos.le)
    have hsqrt : 2 * R / ‖D‖ ≤ 5 * Real.sqrt R := by
      rcases eq_or_lt_of_le hR with rfl | hR_pos
      · simp
      · have h1 : 2 * R / ‖D‖ ≤ 2 * R / (4 * Real.sqrt R) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hbig
        have h2 : 2 * R / (4 * Real.sqrt R) = Real.sqrt R / 2 := by
          have hsr : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
          field_simp [hsr]; rw [Real.sq_sqrt hR]; ring
        linarith [Real.sqrt_nonneg R]
    exact ⟨hsharp.trans hsqrt, fun _ ↦ hsharp⟩
  · push Not at hbig
    exact ⟨quadratic_bound_small_denom hR heq hr hbig.le, fun h ↦ absurd h (not_le.mpr hbig)⟩

/-- Base step of the continuity bootstrap from an upper-half-plane bound
`‖w‖ ≤ ‖D‖ / 2`. -/
theorem quadratic_base_step {D w r : ℂ} {R : ℝ} (hR : 0 ≤ R) (hD_pos : 0 < ‖D‖)
    (heq : D * w + w ^ 2 = r) (hr : ‖r‖ ≤ R) (hw : ‖w‖ ≤ ‖D‖ / 2) :
    ‖w‖ ≤ 5 * Real.sqrt R ∧
      (4 * Real.sqrt R ≤ ‖D‖ → ‖w‖ ≤ 2 * R / ‖D‖) := by
  have hsharp : ‖w‖ ≤ 2 * R / ‖D‖ :=
    (quadratic_dichotomy hD_pos heq hw).trans
      (div_le_div_of_nonneg_right (by linarith) hD_pos.le)
  by_cases hbig : 4 * Real.sqrt R ≤ ‖D‖
  · refine ⟨hsharp.trans ?_, fun _ ↦ hsharp⟩
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · simp
    · have h1 : 2 * R / ‖D‖ ≤ 2 * R / (4 * Real.sqrt R) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hbig
      have h2 : 2 * R / (4 * Real.sqrt R) = Real.sqrt R / 2 := by
        have hsr : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
        field_simp [hsr]; rw [Real.sq_sqrt hR]; ring
      linarith [Real.sqrt_nonneg R]
  · push Not at hbig
    exact ⟨quadratic_bound_small_denom hR heq hr hbig.le, fun h ↦ absurd h (not_le.mpr hbig)⟩

/-- Induction of `quadratic_continuity_step` along a finite chain `k = 0, 1, ..., M`. -/
theorem quadratic_chain_induction {M : ℕ} (D w r : Fin (M + 1) → ℂ)
    (R δ : Fin (M + 1) → ℝ)
    (hR_nn : ∀ k, 0 ≤ R k)
    (hR_mono : ∀ k : Fin M, R k.castSucc ≤ R k.succ)
    (hD_pos : ∀ k, 0 < ‖D k‖)
    (hD_anti : ∀ k : Fin M, ‖D k.succ‖ ≤ ‖D k.castSucc‖)
    (heq : ∀ k, D k * w k + w k ^ 2 = r k)
    (hr : ∀ k, ‖r k‖ ≤ R k)
    (hjump : ∀ k : Fin M, ‖w k.succ - w k.castSucc‖ ≤ δ k.succ)
    (hδ : ∀ k : Fin M, δ k.succ ≤ ‖D k.succ‖ / 8)
    (hbase : ‖w 0‖ ≤ ‖D 0‖ / 2) :
    ∀ k : Fin (M + 1),
      ‖w k‖ ≤ 5 * Real.sqrt (R k) ∧
        (4 * Real.sqrt (R k) ≤ ‖D k‖ → ‖w k‖ ≤ 2 * R k / ‖D k‖) := by
  intro k
  induction k using Fin.induction with
  | zero => exact quadratic_base_step (hR_nn 0) (hD_pos 0) (heq 0) (hr 0) hbase
  | succ j ih =>
    exact quadratic_continuity_step (hR_nn j.castSucc) (hR_mono j) (hD_pos j.succ) (hD_anti j)
      (heq j.succ) (hr j.succ) (hjump j) (hδ j) ih.2

end QuadraticBootstrap

/-! ### Generalized-Wigner `ℓ^∞ → ℓ^∞` self-consistent stability -/

section GeneralizedWignerStability

/-- Exact self-consistent identity for the centered diagonal errors `y_i = v_i - ⟨v⟩` and the
averaged error `⟨v⟩ = m_N - m_sc(z)`. -/
theorem generalized_wigner_selfConsistent_stability {N : ℕ} (hN : 1 ≤ N)
    {c₁ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₃ : 0 ≤ c₃)
    {S : Fin N → Fin N → ℝ}
    (hS_symm : ∀ i j, S i j = S j i)
    (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_lo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j)
    (hS_row : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    (hN_lo1 : (2 * c₁ + c₃) / (N : ℝ) ≤ c₁ / 2)
    (hN_lo2 : c₃ / (N : ℝ) ≤ c₁ / 8)
    (hN_lo3 : c₃ / (N : ℝ) ≤ 1)
    {z : ℂ} (hz : 0 < z.im)
    {Gdiag Υ : Fin N → ℂ} {E_Υ : ℝ} (hE_nn : 0 ≤ E_Υ)
    (hG_ne : ∀ i, Gdiag i ≠ 0)
    (hschur : ∀ i, (Gdiag i)⁻¹ = -z - ∑ j : Fin N, (S i j : ℂ) * Gdiag j + Υ i)
    (hΥ_bd : ∀ i, ‖Υ i‖ ≤ E_Υ)
    (hsmall : ∀ i, ‖Gdiag i - resolventTransform (semicircleReal 0 1) z‖ ≤
      min (c₁ / 96) (1 / 2)) :
    let m := resolventTransform (semicircleReal 0 1) z
    let D := semicircleStabilityDenom 0 1 z
    let vavg : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (Gdiag i - m)
    let Υavg : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, Υ i
    (∀ i, ‖Gdiag i - (m + vavg)‖ ≤ (40 / c₁) * (E_Υ + c₃ / (N : ℝ))) ∧
    ‖D * vavg + vavg ^ 2‖ ≤
      2 * ‖Υavg‖ + 6 * (c₃ / (N : ℝ)) +
        (40 / c₁) * (2 + 80 / c₁) * (E_Υ + c₃ / (N : ℝ)) ^ 2 := by
  intro m D vavg Υavg
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_le : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_quad : m * m + z * m + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at h
    exact h
  have hminv : -z - m = m⁻¹ := mul_left_cancel₀ hm_ne (by
    rw [mul_inv_cancel₀ hm_ne]; linear_combination -hm_quad)
  let v : Fin N → ℂ := fun i ↦ Gdiag i - m
  let y : Fin N → ℂ := fun i ↦ v i - vavg
  let d : Fin N → ℝ := fun i ↦ ∑ j : Fin N, S i j - 1
  let davg : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (d i : ℂ)
  let Bt : Fin N → ℂ := fun i ↦
    ∑ j : Fin N, (S i j : ℂ) * y j + (d i : ℂ) * (m + vavg) - Υ i
  let Btavg : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, Bt i
  have hsum_y : ∑ i : Fin N, y i = 0 := by
    simp only [y, v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, vavg, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, sub_self]
  have hrow_sum (i : Fin N) : (∑ j : Fin N, (S i j : ℂ)) = 1 + (d i : ℂ) := by
    rw [← ofReal_sum]; simp [d]
  have hv_eq (i : Fin N) :
      v i = m ^ 2 * (vavg + Bt i) + m * v i * (vavg + Bt i) := by
    have hB_eq : (Gdiag i)⁻¹ = m⁻¹ - (vavg + Bt i) := by
      have hSv : ∑ j : Fin N, (S i j : ℂ) * Gdiag j =
          m + vavg + ∑ j : Fin N, (S i j : ℂ) * y j + (d i : ℂ) * (m + vavg) := by
        have hdecomp (j : Fin N) : Gdiag j = (m + vavg) + y j := by simp [y, v]
        simp_rw [hdecomp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrow_sum i]
        ring
      rw [hschur i, hSv, ← hminv]; dsimp [Bt]; ring
    have hmul := congr_arg (fun w ↦ m * Gdiag i * w) hB_eq
    have hL : m * Gdiag i * (Gdiag i)⁻¹ = m := by
      rw [mul_assoc, mul_inv_cancel₀ (hG_ne i), mul_one]
    have hR : m * Gdiag i * (m⁻¹ - (vavg + Bt i)) = Gdiag i - m * Gdiag i * (vavg + Bt i) := by
      rw [mul_sub, mul_comm m (Gdiag i), mul_assoc (Gdiag i) m m⁻¹, mul_inv_cancel₀ hm_ne,
        mul_one, mul_comm (Gdiag i) m]
    rw [hL, hR] at hmul
    have hG_v : Gdiag i = m + v i := by simp [v]
    rw [hG_v] at hmul
    linear_combination -hmul
  have hBtavg_eq :
      Btavg = (N : ℂ)⁻¹ * ∑ j : Fin N, (d j : ℂ) * y j + davg * (m + vavg) - Υavg := by
    have hswap : ∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * y j =
        ∑ j : Fin N, (d j : ℂ) * y j := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin N, ∑ i : Fin N, (S i j : ℂ) * y j
          = ∑ j : Fin N, (∑ i : Fin N, (S j i : ℂ)) * y j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [hS_symm i j]
        _ = ∑ j : Fin N, (1 + (d j : ℂ)) * y j := by
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow_sum j]
        _ = ∑ j : Fin N, y j + ∑ j : Fin N, (d j : ℂ) * y j := by
              simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
        _ = ∑ j : Fin N, (d j : ℂ) * y j := by rw [hsum_y, zero_add]
    simp only [Btavg, Bt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap, ← Finset.sum_mul,
      mul_sub, mul_add, davg, Υavg, mul_assoc]
  have havg_eq :
      D * vavg + vavg ^ 2 = -(m + vavg) * Btavg - (N : ℂ)⁻¹ * ∑ i : Fin N, y i * Bt i := by
    have hsum_v : ∑ i : Fin N, v i = (N : ℂ) * vavg := by
      simp [v, vavg, ← mul_assoc, mul_inv_cancel₀ hN_ne]
    have hsum_eq : ∑ i : Fin N, v i =
        ∑ i : Fin N, (m ^ 2 * (vavg + Bt i) + m * (vavg + y i) * (vavg + Bt i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show vavg + y i = v i by simp [y]]; exact hv_eq i
    have havg1 : vavg = m ^ 2 * vavg + m ^ 2 * Btavg + m * vavg ^ 2 + m * vavg * Btavg +
        m * ((N : ℂ)⁻¹ * ∑ i : Fin N, y i * Bt i) := by
      have hexp : ∑ i : Fin N, (m ^ 2 * (vavg + Bt i) + m * (vavg + y i) * (vavg + Bt i)) =
          (N : ℂ) * (m ^ 2 * vavg + m * vavg ^ 2) + (m ^ 2 + m * vavg) * ∑ i : Fin N, Bt i +
            m * vavg * ∑ i : Fin N, y i + m * ∑ i : Fin N, y i * Bt i := by
        have hpt (i : Fin N) :
            m ^ 2 * (vavg + Bt i) + m * (vavg + y i) * (vavg + Bt i) =
              (m ^ 2 * vavg + m * vavg ^ 2) + (m ^ 2 + m * vavg) * Bt i +
                m * vavg * y i + m * (y i * Bt i) := by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hsum_v, hexp, hsum_y, mul_zero, add_zero] at hsum_eq
      have hmul := congr_arg ((N : ℂ)⁻¹ * ·) hsum_eq
      simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul] at hmul
      dsimp [Btavg]
      linear_combination hmul
    have h1m2 : 1 - m ^ 2 = -m * D := semicircle_one_sub_sq hz
    refine mul_left_cancel₀ hm_ne ?_
    linear_combination -havg1 + vavg * h1m2
  -- Step 1: Uniform bound on `y i = Gdiag i - (m + vavg)`.
  let δ : ℝ := min (c₁ / 96) (1 / 2)
  have hδ_c₁ : δ ≤ c₁ / 96 := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_nn : 0 ≤ δ := le_min (by positivity) (by norm_num)
  have hv_le (i : Fin N) : ‖v i‖ ≤ δ := hsmall i
  have hvavg_le : ‖vavg‖ ≤ δ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, v i‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, δ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hv_le i) (by positivity)
      _ = δ := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
  have hmv_le : ‖m + vavg‖ ≤ 2 := (norm_add_le m vavg).trans (by linarith)
  have hd_le (i : Fin N) : ‖(d i : ℂ)‖ ≤ c₃ / (N : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hS_row i
  have hdavg_le : ‖davg‖ ≤ c₃ / (N : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (d i : ℂ)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(d i : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (c₃ / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hd_le i) (by positivity)
      _ = c₃ / (N : ℝ) := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
  have hΥavg_le : ‖Υavg‖ ≤ E_Υ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, Υ i‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Υ i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, E_Υ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hΥ_bd i) (by positivity)
      _ = E_Υ := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖y i‖)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let My : ℝ := ‖y i₀‖
  have hMy_nn : 0 ≤ My := norm_nonneg _
  have hy_le (i : Fin N) : ‖y i‖ ≤ My := hi₀ i (Finset.mem_univ i)
  have hMy_le_2δ : My ≤ 2 * δ := by
    have : ‖y i₀‖ ≤ ‖v i₀‖ + ‖vavg‖ := norm_sub_le _ _
    linarith [hv_le i₀]
  -- Contraction bound `‖∑ j, S i j * y j‖ ≤ (1 - c₁ / 2) * My`.
  have hSy_contr (i : Fin N) :
      ‖∑ j : Fin N, (S i j : ℂ) * y j‖ ≤ (1 - c₁ / 2) * My := by
    have hshift : ∑ j : Fin N, (S i j : ℂ) * y j =
        ∑ j : Fin N, ((S i j - c₁ / (N : ℝ) : ℝ) : ℂ) * y j := by
      simp_rw [ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_y, mul_zero,
        sub_zero]
    have hsum_abs : ∑ j : Fin N, |S i j - c₁ / (N : ℝ)| ≤ 1 - c₁ / 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : |S i i - c₁ / (N : ℝ)| ≤ S i i + c₁ / (N : ℝ) :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (hS_nn i i), abs_of_pos (by positivity)])
      have hoff : ∑ j ∈ Finset.univ.erase i, |S i j - c₁ / (N : ℝ)| =
          ∑ j ∈ Finset.univ.erase i, (S i j - c₁ / (N : ℝ)) :=
        Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg
          (sub_nonneg.mpr (hS_lo i j (Finset.mem_erase.mp hj).1.symm))
      have hcard : ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hN, Nat.cast_one]
      have hsum_er : ∑ j ∈ Finset.univ.erase i, S i j = (∑ j : Fin N, S i j) - S i i := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ S i j) (Finset.mem_univ i)]; ring
      have hrow_hi : ∑ j : Fin N, S i j ≤ 1 + c₃ / (N : ℝ) := by
        linarith [(abs_le.mp (hS_row i)).2]
      rw [hoff, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsum_er]
      have hcalc : (N - 1 : ℝ) * (c₁ / (N : ℝ)) = c₁ - c₁ / (N : ℝ) := by
        field_simp [hN_pos.ne']
      have hlo1' : 2 * (c₁ / (N : ℝ)) + c₃ / (N : ℝ) ≤ c₁ / 2 := by
        have : (2 * c₁ + c₃) / (N : ℝ) = 2 * (c₁ / (N : ℝ)) + c₃ / (N : ℝ) := by ring
        linarith
      linarith
    rw [hshift]
    calc ‖∑ j : Fin N, ((S i j - c₁ / (N : ℝ) : ℝ) : ℂ) * y j‖
        ≤ ∑ j : Fin N, ‖((S i j - c₁ / (N : ℝ) : ℝ) : ℂ) * y j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, |S i j - c₁ / (N : ℝ)| * My := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hy_le j) (abs_nonneg _)
      _ = (∑ j : Fin N, |S i j - c₁ / (N : ℝ)|) * My := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - c₁ / 2) * My := mul_le_mul_of_nonneg_right hsum_abs hMy_nn
  have hSrow_le2 (i : Fin N) : ∑ j : Fin N, S i j ≤ 2 := by
    linarith [(abs_le.mp (hS_row i)).2]
  have hBt_le (i : Fin N) : ‖Bt i‖ ≤ 2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ := by
    have h1 : ‖∑ j : Fin N, (S i j : ℂ) * y j‖ ≤ 2 * My := by
      calc ‖∑ j : Fin N, (S i j : ℂ) * y j‖
          ≤ ∑ j : Fin N, S i j * My := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hS_nn i j)]
            exact mul_le_mul_of_nonneg_left (hy_le j) (hS_nn i j))
        _ = (∑ j : Fin N, S i j) * My := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * My := mul_le_mul_of_nonneg_right (hSrow_le2 i) hMy_nn
    have h2 : ‖(d i : ℂ) * (m + vavg)‖ ≤ 2 * (c₃ / (N : ℝ)) := by
      rw [norm_mul]
      calc ‖(d i : ℂ)‖ * ‖m + vavg‖ ≤ (c₃ / (N : ℝ)) * 2 :=
            mul_le_mul (hd_le i) hmv_le (norm_nonneg _) (by positivity)
        _ = 2 * (c₃ / (N : ℝ)) := by ring
    have h3 : ‖Bt i‖ ≤
        ‖∑ j : Fin N, (S i j : ℂ) * y j‖ + ‖(d i : ℂ) * (m + vavg)‖ + ‖Υ i‖ := by
      dsimp [Bt]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [hΥ_bd i]
  have hBtavg_le : ‖Btavg‖ ≤ (c₃ / (N : ℝ)) * My + 2 * (c₃ / (N : ℝ)) + E_Υ := by
    rw [hBtavg_eq]
    have h1 : ‖(N : ℂ)⁻¹ * ∑ j : Fin N, (d j : ℂ) * y j‖ ≤
        (c₃ / (N : ℝ)) * My := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, (d j : ℂ) * y j‖
          ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (c₃ / (N : ℝ)) * My :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]; exact mul_le_mul (hd_le j) (hy_le j) (norm_nonneg _) (by positivity)))
              (by positivity)
        _ = (c₃ / (N : ℝ)) * My := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
    have h2 : ‖davg * (m + vavg)‖ ≤ 2 * (c₃ / (N : ℝ)) := by
      rw [norm_mul]
      calc ‖davg‖ * ‖m + vavg‖ ≤ (c₃ / (N : ℝ)) * 2 :=
            mul_le_mul hdavg_le hmv_le (norm_nonneg _) (by positivity)
        _ = 2 * (c₃ / (N : ℝ)) := by ring
    have h3 := (norm_sub_le ((N : ℂ)⁻¹ * ∑ j : Fin N, (d j : ℂ) * y j + davg * (m + vavg))
      Υavg).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hy_sub_eq (i : Fin N) :
      y i - m ^ 2 * ∑ j : Fin N, (S i j : ℂ) * y j =
        m ^ 2 * ((d i : ℂ) * (m + vavg) - Υ i - Btavg) +
          m * vavg * (y i + Bt i - Btavg) +
          m * (y i * Bt i - (N : ℂ)⁻¹ * ∑ k : Fin N, y k * Bt k) := by
    have h1 := hv_eq i
    have h2 := havg_eq
    have h1m2 : 1 - m ^ 2 = -m * D := semicircle_one_sub_sq hz
    have havg' : vavg = m ^ 2 * vavg + m ^ 2 * Btavg + m * vavg ^ 2 + m * vavg * Btavg +
        m * ((N : ℂ)⁻¹ * ∑ k : Fin N, y k * Bt k) := by
      linear_combination -m * h2 + vavg * h1m2
    have hvi : v i = vavg + y i := by simp [y]
    rw [hvi] at h1
    have hBt_def : ∑ j : Fin N, (S i j : ℂ) * y j =
        Bt i - (d i : ℂ) * (m + vavg) + Υ i := by dsimp [Bt]; ring
    rw [hBt_def]
    linear_combination h1 - havg'
  have hyB_avg_le : ‖(N : ℂ)⁻¹ * ∑ k : Fin N, y k * Bt k‖ ≤
      My * (2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, y k * Bt k‖
        ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (My * (2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ)) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]; exact mul_le_mul (hy_le k) (hBt_le k) (norm_nonneg _) hMy_nn))
            (by positivity)
      _ = My * (2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ) := by
          simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
  have hMy_ineq : (c₁ / 4) * My ≤ 10 * (E_Υ + c₃ / (N : ℝ)) := by
    have hL : (c₁ / 2) * My ≤ ‖y i₀ - m ^ 2 * ∑ j : Fin N, (S i₀ j : ℂ) * y j‖ := by
      have h1 := norm_sub_norm_le (y i₀) (m ^ 2 * ∑ j : Fin N, (S i₀ j : ℂ) * y j)
      have h2 : ‖m ^ 2 * ∑ j : Fin N, (S i₀ j : ℂ) * y j‖ ≤ (1 - c₁ / 2) * My := by
        rw [norm_mul, norm_pow]
        have hm2 : ‖m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg m]
        exact (mul_le_of_le_one_left (norm_nonneg _) hm2).trans (hSy_contr i₀)
      dsimp [My]; linarith
    have hR1 : ‖m ^ 2 * ((d i₀ : ℂ) * (m + vavg) - Υ i₀ - Btavg)‖ ≤
        (c₃ / (N : ℝ)) * My + 4 * (c₃ / (N : ℝ)) + 2 * E_Υ := by
      rw [norm_mul, norm_pow]
      have hm2 : ‖m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg m]
      refine (mul_le_of_le_one_left (norm_nonneg _) hm2).trans ?_
      have htri := (norm_sub_le ((d i₀ : ℂ) * (m + vavg) - Υ i₀) Btavg).trans
        (add_le_add (norm_sub_le _ _) le_rfl)
      have hd0 : ‖(d i₀ : ℂ) * (m + vavg)‖ ≤ 2 * (c₃ / (N : ℝ)) := by
        rw [norm_mul]
        calc ‖(d i₀ : ℂ)‖ * ‖m + vavg‖ ≤ (c₃ / (N : ℝ)) * 2 :=
              mul_le_mul (hd_le i₀) hmv_le (norm_nonneg _) (by positivity)
          _ = 2 * (c₃ / (N : ℝ)) := by ring
      linarith [hΥ_bd i₀]
    have hR2 : ‖m * vavg * (y i₀ + Bt i₀ - Btavg)‖ ≤
        δ * (4 * My + 4 * (c₃ / (N : ℝ)) + 2 * E_Υ) := by
      rw [norm_mul, norm_mul]
      have hmv : ‖m‖ * ‖vavg‖ ≤ δ :=
        (mul_le_of_le_one_left (norm_nonneg _) hm_le).trans hvavg_le
      have htri : ‖y i₀ + Bt i₀ - Btavg‖ ≤
          4 * My + 4 * (c₃ / (N : ℝ)) + 2 * E_Υ := by
        have h := (norm_sub_le (y i₀ + Bt i₀) Btavg).trans (add_le_add (norm_add_le _ _) le_rfl)
        have h3 : (c₃ / (N : ℝ)) * My ≤ My := mul_le_of_le_one_left hMy_nn hN_lo3
        linarith [hBt_le i₀]
      exact mul_le_mul hmv htri (norm_nonneg _) hδ_nn
    have hR3 : ‖m * (y i₀ * Bt i₀ - (N : ℂ)⁻¹ * ∑ k : Fin N, y k * Bt k)‖ ≤
        4 * δ * (2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ) := by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hm_le).trans ?_
      have htri : ‖y i₀ * Bt i₀ - (N : ℂ)⁻¹ * ∑ k : Fin N, y k * Bt k‖ ≤
          2 * My * (2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ) := by
        have h1 : ‖y i₀ * Bt i₀‖ ≤ My * (2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ) := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hBt_le i₀) hMy_nn
        linarith [norm_sub_le (y i₀ * Bt i₀) ((N : ℂ)⁻¹ * ∑ k : Fin N, y k * Bt k)]
      refine htri.trans ?_
      have hpos : 0 ≤ 2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hpos
    have hR : ‖y i₀ - m ^ 2 * ∑ j : Fin N, (S i₀ j : ℂ) * y j‖ ≤
        ((c₃ / (N : ℝ)) + 12 * δ) * My +
          (4 + 12 * δ) * (c₃ / (N : ℝ)) + (2 + 6 * δ) * E_Υ := by
      rw [hy_sub_eq i₀]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      linarith
    have hcoeff : ((c₃ / (N : ℝ)) + 12 * δ) * My ≤ (c₁ / 4) * My :=
      mul_le_mul_of_nonneg_right (by linarith) hMy_nn
    have hc3_nn : 0 ≤ c₃ / (N : ℝ) := by positivity
    nlinarith
  have hMy_bound : My ≤ (40 / c₁) * (E_Υ + c₃ / (N : ℝ)) := by
    have : 40 / c₁ * (E_Υ + c₃ / (N : ℝ)) = 10 * (E_Υ + c₃ / (N : ℝ)) / (c₁ / 4) := by
      field_simp [hc₁.ne']; ring
    rw [this, le_div_iff₀ (by positivity)]; linarith
  refine ⟨fun i ↦ ?_, ?_⟩
  · have heq : Gdiag i - (m + vavg) = y i := by simp [y, v]; ring
    rw [heq]; exact (hy_le i).trans hMy_bound
  · rw [havg_eq]
    have htri := norm_sub_le (-(m + vavg) * Btavg) ((N : ℂ)⁻¹ * ∑ i : Fin N, y i * Bt i)
    have hterm1 : ‖-(m + vavg) * Btavg‖ ≤ 2 * ‖Υavg‖ + 6 * (c₃ / (N : ℝ)) := by
      rw [norm_mul, norm_neg]
      have hB : ‖Btavg‖ ≤ ‖Υavg‖ + 3 * (c₃ / (N : ℝ)) := by
        rw [hBtavg_eq]
        have h1 : ‖(N : ℂ)⁻¹ * ∑ j : Fin N, (d j : ℂ) * y j‖ ≤ c₃ / (N : ℝ) := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, (d j : ℂ) * y j‖
              ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (c₃ / (N : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                  rw [norm_mul]
                  exact mul_le_mul (hd_le j) ((hy_le j).trans (by linarith))
                    (norm_nonneg _) (by positivity))) (by positivity)
            _ = c₃ / (N : ℝ) := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
        have h2 : ‖davg * (m + vavg)‖ ≤ 2 * (c₃ / (N : ℝ)) := by
          rw [norm_mul]
          calc ‖davg‖ * ‖m + vavg‖ ≤ (c₃ / (N : ℝ)) * 2 :=
                mul_le_mul hdavg_le hmv_le (norm_nonneg _) (by positivity)
            _ = 2 * (c₃ / (N : ℝ)) := by ring
        have h3 := (norm_sub_le
          ((N : ℂ)⁻¹ * ∑ j : Fin N, (d j : ℂ) * y j + davg * (m + vavg))
          Υavg).trans (add_le_add (norm_add_le _ _) le_rfl)
        linarith
      exact (mul_le_mul hmv_le hB (norm_nonneg _) (by norm_num)).trans (by linarith)
    have hterm2 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, y i * Bt i‖ ≤
        (40 / c₁) * (2 + 80 / c₁) * (E_Υ + c₃ / (N : ℝ)) ^ 2 := by
      have hfac : 2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ ≤
          (2 + 80 / c₁) * (E_Υ + c₃ / (N : ℝ)) := by
        have h80 : (80 : ℝ) / c₁ = 2 * (40 / c₁) := by ring
        have : 2 * My ≤ (80 / c₁) * (E_Υ + c₃ / (N : ℝ)) := by rw [h80]; linarith
        linarith
      calc ‖(N : ℂ)⁻¹ * ∑ i : Fin N, y i * Bt i‖
          ≤ My * (2 * My + 2 * (c₃ / (N : ℝ)) + E_Υ) := hyB_avg_le
        _ ≤ ((40 / c₁) * (E_Υ + c₃ / (N : ℝ))) *
              ((2 + 80 / c₁) * (E_Υ + c₃ / (N : ℝ))) :=
            mul_le_mul hMy_bound hfac (by positivity) (by positivity)
        _ = (40 / c₁) * (2 + 80 / c₁) * (E_Υ + c₃ / (N : ℝ)) ^ 2 := by ring
    linarith

end GeneralizedWignerStability

/-! ### Zero-padded multi-minor resolvents and Schur / rank-one identities -/

section MultiMinorResolvent

variable {N : ℕ}

/-- Principal submatrix of `A` obtained by deleting all indices in `T : Finset (Fin N)`. -/
def minorSubmatrix (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) :
    Matrix {a : Fin N // a ∉ T} {a : Fin N // a ∉ T} ℂ :=
  A.submatrix (↑) (↑)

theorem minorSubmatrix_apply (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N))
    (a b : {x : Fin N // x ∉ T}) :
    minorSubmatrix A T a b = A a.val b.val := by
  rfl

/-- Zero-padded resolvent `G^{(T)}(z)` of the principal submatrix `minorSubmatrix A T`, indexed by
`Fin N × Fin N` with zero rows and columns on `T`. -/
def minorResolvent (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if hi : i ∉ T then
      if hj : j ∉ T then
        (minorSubmatrix A T -
          z • (1 : Matrix {a : Fin N // a ∉ T} {a : Fin N // a ∉ T} ℂ))⁻¹
          ⟨i, hi⟩ ⟨j, hj⟩
      else 0
    else 0

theorem minorResolvent_apply_of_mem_left (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N))
    (z : ℂ) {i : Fin N} (hi : i ∈ T) (j : Fin N) :
    minorResolvent A T z i j = 0 := by
  simp [minorResolvent, hi]

theorem minorResolvent_apply_of_mem_right (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N))
    (z : ℂ) (i : Fin N) {j : Fin N} (hj : j ∈ T) :
    minorResolvent A T z i j = 0 := by
  simp [minorResolvent, hj]

theorem minorResolvent_apply_of_notMem (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N))
    (z : ℂ) {i j : Fin N} (hi : i ∉ T) (hj : j ∉ T) :
    minorResolvent A T z i j =
      (minorSubmatrix A T -
        z • (1 : Matrix {a : Fin N // a ∉ T} {a : Fin N // a ∉ T} ℂ))⁻¹
        ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [minorResolvent, hi, hj]

/-- For `T = ∅`, `minorResolvent A ∅ z = (A - z • 1)⁻¹`. -/
theorem minorResolvent_empty {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) :
    minorResolvent A ∅ z = (A - z • 1)⁻¹ := by
  let e : {a : Fin N // a ∉ (∅ : Finset (Fin N))} ≃ Fin N :=
    ⟨Subtype.val, fun a ↦ ⟨a, Finset.notMem_empty a⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : minorSubmatrix A ∅ - z • 1 = (A - z • 1).submatrix e e := by
    ext a b; simp [minorSubmatrix, e, Matrix.one_apply, Subtype.ext_iff]
  have hinv : (minorSubmatrix A ∅ - z • 1)⁻¹ = (A - z • 1)⁻¹.submatrix e e := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp
      (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
    refine Matrix.inv_eq_right_inv ?_
    rw [hsub, Matrix.submatrix_mul_equiv _ _ _ e e, Matrix.mul_nonsing_inv _ hu]
    ext a b; simp [Matrix.one_apply, Subtype.ext_iff, e]
  ext i j
  rw [minorResolvent_apply_of_notMem A ∅ z (Finset.notMem_empty i) (Finset.notMem_empty j), hinv]
  rfl

/-- Every `minorSubmatrix A T` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_minorSubmatrix {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) : (minorSubmatrix A T).IsHermitian :=
  hA.submatrix _

/-- Conjugate transpose symmetry `(minorResolvent A T z)ᴴ = minorResolvent A T (conj z)`. -/
theorem conjTranspose_minorResolvent {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) (z : ℂ) :
    (minorResolvent A T z)ᴴ = minorResolvent A T (conj z) := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hi : i ∉ T
  · by_cases hj : j ∉ T
    · rw [minorResolvent_apply_of_notMem A T z hj hi,
        minorResolvent_apply_of_notMem A T (conj z) hi hj]
      have h := congr_fun
        (congr_fun ((isHermitian_minorSubmatrix hA T).conjTranspose_inv_sub_smul_one z) ⟨i, hi⟩)
        ⟨j, hj⟩
      simpa [Matrix.conjTranspose_apply] using h
    · push Not at hj
      rw [minorResolvent_apply_of_mem_left A T z hj i,
        minorResolvent_apply_of_mem_right A T (conj z) i hj, star_zero]
  · push Not at hi
    rw [minorResolvent_apply_of_mem_right A T z j hi,
      minorResolvent_apply_of_mem_left A T (conj z) hi j, star_zero]

/-- Entrywise bound `‖minorResolvent A T z i j‖ ≤ |z.im|⁻¹`. -/
theorem norm_minorResolvent_apply_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) (i j : Fin N) :
    ‖minorResolvent A T z i j‖ ≤ |z.im|⁻¹ := by
  by_cases hi : i ∉ T
  · by_cases hj : j ∉ T
    · rw [minorResolvent_apply_of_notMem A T z hi hj]
      open scoped Matrix.Norms.L2Operator in
      exact (Matrix.norm_apply_le_l2_opNorm _ ⟨i, hi⟩ ⟨j, hj⟩).trans
        ((isHermitian_minorSubmatrix hA T).l2_opNorm_inv_sub_smul_one_le (by simpa using hz))
    · push Not at hj; rw [minorResolvent_apply_of_mem_right A T z i hj, norm_zero]; positivity
  · push Not at hi; rw [minorResolvent_apply_of_mem_left A T z hi j, norm_zero]; positivity

/-- Strict positivity `0 < (minorResolvent A T z i i).im` for `i ∉ T` and `0 < z.im`. -/
theorem im_minorResolvent_self_pos {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ T) :
    0 < (minorResolvent A T z i i).im := by
  rw [minorResolvent_apply_of_notMem A T z hi hi]
  exact (isHermitian_minorSubmatrix hA T).im_inv_sub_smul_one_apply_self_pos hz ⟨i, hi⟩

/-- Nonvanishing `minorResolvent A T z i i ≠ 0` for `i ∉ T` and `z.im ≠ 0`. -/
theorem minorResolvent_self_ne_zero {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T) :
    minorResolvent A T z i i ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · intro h0
    have hconj : minorResolvent A T (conj z) i i = 0 := by
      have h := congr_fun (congr_fun (conjTranspose_minorResolvent hA T z) i) i
      rw [Matrix.conjTranspose_apply, h0, star_zero] at h; exact h.symm
    have hpos' : 0 < (conj z).im := by simp [hneg]
    have him := im_minorResolvent_self_pos hA T hpos' hi
    simp [hconj] at him
  · intro h0
    have him := im_minorResolvent_self_pos hA T hpos hi
    simp [h0] at him

/-- **Ward identity for `minorResolvent A T z`**:
`∑ j : Fin N, ‖G^{(T)}_{ij}‖^2 = Im G^{(T)}_{ii} / z.im` for `i ∉ T` and `z.im ≠ 0`. -/
theorem sum_norm_minorResolvent_apply_sq {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T) :
    ∑ j : Fin N, ‖minorResolvent A T z i j‖ ^ 2 = (minorResolvent A T z i i).im / z.im := by
  have hsum : ∑ j : Fin N, ‖minorResolvent A T z i j‖ ^ 2 =
      ∑ j : {a : Fin N // a ∉ T},
        ‖(minorSubmatrix A T - z • 1)⁻¹ ⟨i, hi⟩ j‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j ∉ T)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j ∉ T),
        ‖minorResolvent A T z i j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hmem : j ∈ T := not_not.mp (Finset.mem_filter.mp hj).2
        simp [minorResolvent_apply_of_mem_right A T z i hmem]
    rw [hzero, add_zero]
    refine (Finset.sum_bij (fun (j : {a : Fin N // a ∉ T}) _ ↦ j.val)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by rw [minorResolvent_apply_of_notMem A T z hi j.property])).symm
  rw [hsum, minorResolvent_apply_of_notMem A T z hi hi]
  exact (isHermitian_minorSubmatrix hA T).sum_norm_inv_sub_smul_one_apply_sq hz ⟨i, hi⟩

/-- Spectral-parameter Lipschitz bound for `minorResolvent A T z`. -/
theorem norm_minorResolvent_apply_sub_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (i j : Fin N) :
    ‖minorResolvent A T z i j - minorResolvent A T w i j‖ ≤
      |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹ := by
  by_cases hi : i ∉ T
  · by_cases hj : j ∉ T
    · rw [minorResolvent_apply_of_notMem A T z hi hj,
        minorResolvent_apply_of_notMem A T w hi hj]
      open scoped Matrix.Norms.L2Operator in
      have h :=
        (isHermitian_minorSubmatrix hA T).norm_inv_sub_smul_one_apply_sub_inv_sub_smul_one_apply_le
          (isHermitian_minorSubmatrix hA T) (by simpa using hz) (by simpa using hw)
          ⟨i, hi⟩ ⟨j, hj⟩
      open scoped Matrix.Norms.L2Operator in
      simpa [sub_self, norm_zero] using h
    · push Not at hj
      rw [minorResolvent_apply_of_mem_right A T z i hj,
        minorResolvent_apply_of_mem_right A T w i hj, sub_self, norm_zero]
      positivity
  · push Not at hi
    rw [minorResolvent_apply_of_mem_left A T z hi j,
      minorResolvent_apply_of_mem_left A T w hi j, sub_self, norm_zero]
    positivity

private def minorInsertEquiv (T : Finset (Fin N)) {i : Fin N} (hi : i ∉ T) :
    {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩} ≃ {b : Fin N // b ∉ insert i T} where
  toFun a := ⟨a.val.val, by
    intro hm
    rcases Finset.mem_insert.mp hm with h | ht
    · exact a.property (Subtype.ext h)
    · exact a.val.property ht⟩
  invFun b := ⟨⟨b.val, fun ht ↦ b.property (Finset.mem_insert_of_mem ht)⟩,
    fun h ↦ b.property (Finset.mem_insert.mpr (Or.inl (congr_arg Subtype.val h)))⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma minorSubmatrix_insert_equiv {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T) :
    (((minorSubmatrix A T).submatrix (↑) (↑) :
        Matrix {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩}
          {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩} ℂ) - z • 1)⁻¹ =
      (minorSubmatrix A (insert i T) - z • 1)⁻¹.submatrix
        (minorInsertEquiv T hi) (minorInsertEquiv T hi) := by
  have hsub : ((minorSubmatrix A T).submatrix (↑) (↑) :
      Matrix {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩}
        {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩} ℂ) - z • 1 =
      (minorSubmatrix A (insert i T) - z • 1).submatrix
        (minorInsertEquiv T hi) (minorInsertEquiv T hi) := by
    ext a b; simp [minorSubmatrix, minorInsertEquiv, Matrix.one_apply, Subtype.ext_iff]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    ((isHermitian_minorSubmatrix hA (insert i T)).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz))
  refine Matrix.inv_eq_right_inv ?_
  rw [hsub, Matrix.submatrix_mul_equiv _ _ _ (minorInsertEquiv T hi) (minorInsertEquiv T hi),
    Matrix.mul_nonsing_inv _ hu]
  ext a b; simp [Matrix.one_apply, Subtype.ext_iff, minorInsertEquiv]

private lemma sum_notMem_insert_eq {f : Fin N → ℂ} {T : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ T) (hzero : ∀ a ∈ insert i T, f a = 0) :
    ∑ a : {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩}, f a.val.val = ∑ a : Fin N, f a := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ a ∉ insert i T)]
  have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a ∉ insert i T), f a = 0 :=
    Finset.sum_eq_zero fun a ha ↦ hzero a (not_not.mp (Finset.mem_filter.mp ha).2)
  rw [h0, add_zero]
  refine Finset.sum_bij (fun a _ ↦ a.val.val)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (minorInsertEquiv T hi a).property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
    (fun b hb ↦ ⟨(minorInsertEquiv T hi).symm ⟨b, (Finset.mem_filter.mp hb).2⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Diagonal Schur identity for `minorResolvent A T z`**:
`(G^{(T)}_{ii})⁻¹ = A_{ii} - z - ∑_{a,b} A_{ia} G^{(T ∪ {i})}_{ab} A_{bi}`. -/
theorem inv_minorResolvent_self_eq {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T) :
    (minorResolvent A T z i i)⁻¹ =
      A i i - z - ∑ a : Fin N, ∑ b : Fin N,
        A i a * minorResolvent A (insert i T) z a b * A b i := by
  rw [minorResolvent_apply_of_notMem A T z hi hi,
    (isHermitian_minorSubmatrix hA T).inv_inv_sub_smul_one_apply_self (by simpa using hz)
      ⟨i, hi⟩, Matrix.minorResolvent_def, minorSubmatrix_insert_equiv hA T hz hi]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, Finset.mul_sum]
  have houter : ∑ a : {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩},
      ∑ b : {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩},
        star (minorSubmatrix A T a.val ⟨i, hi⟩) *
          ((minorSubmatrix A (insert i T) - z • 1)⁻¹
            (minorInsertEquiv T hi a) (minorInsertEquiv T hi b) *
            minorSubmatrix A T b.val ⟨i, hi⟩) =
      ∑ a : {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩},
        ∑ b : Fin N, A i a.val.val * minorResolvent A (insert i T) z a.val.val b * A b i := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (sum_notMem_insert_eq hi fun b hb ↦ by
      rw [minorResolvent_apply_of_mem_right A (insert i T) z a.val.val hb]; ring)
    have ha : a.val.val ∉ insert i T := (minorInsertEquiv T hi a).property
    have hb : b.val.val ∉ insert i T := (minorInsertEquiv T hi b).property
    rw [minorResolvent_apply_of_notMem A (insert i T) z ha hb]
    change star (A a.val.val i) *
      ((minorSubmatrix A (insert i T) - z • 1)⁻¹ ⟨a.val.val, ha⟩ ⟨b.val.val, hb⟩ *
        A b.val.val i) = _
    rw [hA.apply i a.val.val, mul_assoc]
  rw [houter]
  exact sum_notMem_insert_eq
    (f := fun a ↦ ∑ b : Fin N, A i a * minorResolvent A (insert i T) z a b * A b i) hi
    fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [minorResolvent_apply_of_mem_left A (insert i T) z ha b]; ring

/-- **First off-diagonal Schur identity (row expansion)**: for `i, j ∉ T` with `i ≠ j`,
`G^{(T)}_{ij} = - G^{(T)}_{ii} * ∑ k, A_{ik} * G^{(T ∪ {i})}_{kj}`. -/
theorem minorResolvent_offDiag_eq_left {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i j : Fin N}
    (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) :
    minorResolvent A T z i j =
      -minorResolvent A T z i i * ∑ k : Fin N, A i k * minorResolvent A (insert i T) z k j := by
  let B := minorSubmatrix A T
  let R := (B - z • 1)⁻¹
  let B' := minorSubmatrix A (insert i T)
  let R' := (B' - z • 1)⁻¹
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    ((isHermitian_minorSubmatrix hA T).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp
    ((isHermitian_minorSubmatrix hA (insert i T)).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz))
  have hmul : R * (B - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu
  have hmul' : (B' - z • 1) * R' = 1 := Matrix.mul_nonsing_inv _ hu'
  have hj' : j ∉ insert i T := by
    intro hm; rcases Finset.mem_insert.mp hm with rfl | ht
    · exact hij rfl
    · exact hj ht
  have hsys (m : {a : Fin N // a ∉ insert i T}) :
      ∑ l : {a : Fin N // a ∉ insert i T},
          minorResolvent A T z i l.val * (B' - z • 1) l m =
        -minorResolvent A T z i i * A i m.val := by
    have hm_notT : m.val ∉ T := fun ht ↦ m.property (Finset.mem_insert_of_mem ht)
    have hm_ne_i : m.val ≠ i := fun h ↦ m.property (Finset.mem_insert.mpr (Or.inl h))
    have h1 := congr_fun (congr_fun hmul ⟨i, hi⟩) ⟨m.val, hm_notT⟩
    rw [Matrix.mul_apply,
      show (1 : Matrix {a : Fin N // a ∉ T} {a : Fin N // a ∉ T} ℂ)
        ⟨i, hi⟩ ⟨m.val, hm_notT⟩ = 0 by simp [Subtype.ext_iff, hm_ne_i.symm],
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨i, hi⟩)] at h1
    have hdiag : R ⟨i, hi⟩ ⟨i, hi⟩ * (B - z • 1) ⟨i, hi⟩ ⟨m.val, hm_notT⟩ =
        minorResolvent A T z i i * A i m.val := by
      rw [minorResolvent_apply_of_notMem A T z hi hi]
      simp [R, B, minorSubmatrix, Subtype.ext_iff, hm_ne_i.symm]
    have hrest : ∑ l ∈ Finset.univ.erase ⟨i, hi⟩,
          R ⟨i, hi⟩ l * (B - z • 1) l ⟨m.val, hm_notT⟩ =
        ∑ l : {a : Fin N // a ∉ insert i T},
          minorResolvent A T z i l.val * (B' - z • 1) l m := by
      refine (Finset.sum_bij (fun (l : {a : Fin N // a ∉ insert i T}) _ ↦
          (⟨l.val, fun ht ↦ l.property (Finset.mem_insert_of_mem ht)⟩ : {a : Fin N // a ∉ T}))
        (fun l _ ↦ Finset.mem_erase.mpr ⟨fun h ↦
          l.property (Finset.mem_insert.mpr (Or.inl (congr_arg Subtype.val h))), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦
          Subtype.ext (congr_arg (Subtype.val : {a : Fin N // a ∉ T} → Fin N) h))
        (fun l hl ↦ ⟨⟨l.val, fun hm ↦ by
            rcases Finset.mem_insert.mp hm with h | ht
            · exact (Finset.mem_erase.mp hl).1 (Subtype.ext h)
            · exact l.property ht⟩,
          Finset.mem_univ _, rfl⟩)
        (fun l _ ↦ ?_)).symm
      rw [minorResolvent_apply_of_notMem A T z hi (fun ht ↦ l.property
          (Finset.mem_insert_of_mem ht))]
      simp [R, B, B', minorSubmatrix, Matrix.one_apply, Subtype.ext_iff]
    rw [hdiag, hrest] at h1
    linear_combination h1
  have hvec : minorResolvent A T z i j =
      -minorResolvent A T z i i *
        ∑ k : {a : Fin N // a ∉ insert i T}, A i k.val * R' k ⟨j, hj'⟩ := by
    have h1 : minorResolvent A T z i j =
        ∑ l : {a : Fin N // a ∉ insert i T}, minorResolvent A T z i l.val *
          (1 : Matrix {a : Fin N // a ∉ insert i T}
            {a : Fin N // a ∉ insert i T} ℂ) l ⟨j, hj'⟩ := by
      simp [Matrix.one_apply]
    rw [h1, ← hmul']
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep (k : {a : Fin N // a ∉ insert i T}) :
        ∑ l : {a : Fin N // a ∉ insert i T},
            minorResolvent A T z i l.val * ((B' - z • 1) l k * R' k ⟨j, hj'⟩) =
          (-minorResolvent A T z i i * A i k.val) * R' k ⟨j, hj'⟩ := by
      rw [← hsys k, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, mul_assoc]
  rw [hvec]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k ∉ insert i T)]
  have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k ∉ insert i T),
      A i k * minorResolvent A (insert i T) z k j = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hmem : k ∈ insert i T := not_not.mp (Finset.mem_filter.mp hk).2
      rw [minorResolvent_apply_of_mem_left A (insert i T) z hmem, mul_zero]
  rw [h0, add_zero]
  exact Finset.sum_bij (fun k _ ↦ k.val)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ ↦ by rw [minorResolvent_apply_of_notMem A (insert i T) z k.property hj'])

/-- **First off-diagonal Schur identity (column expansion)**: for `i, j ∉ T` with `i ≠ j`,
`G^{(T)}_{ij} = -(∑ k, G^{(T ∪ {j})}_{ik} * A_{kj}) * G^{(T)}_{jj}`. -/
theorem minorResolvent_offDiag_eq_right {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i j : Fin N}
    (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) :
    minorResolvent A T z i j =
      -(∑ k : Fin N, minorResolvent A (insert j T) z i k * A k j) * minorResolvent A T z j j := by
  have hzc : (conj z).im ≠ 0 := by simpa using hz
  have hleft := minorResolvent_offDiag_eq_left hA T hzc hj hi hij.symm
  have hstar := congr_arg star hleft
  have hconj (U : Finset (Fin N)) (a b : Fin N) :
      star (minorResolvent A U (conj z) a b) = minorResolvent A U z b a := by
    have h := congr_fun (congr_fun (conjTranspose_minorResolvent hA U (conj z)) b) a
    rw [Matrix.conjTranspose_apply, conj_conj] at h; exact h
  rw [hconj T j i, star_mul, star_neg, hconj T j j, star_sum] at hstar
  rw [hstar]
  have hsum : ∑ k : Fin N, star (A j k * minorResolvent A (insert j T) (conj z) k i) =
      ∑ k : Fin N, minorResolvent A (insert j T) z i k * A k j :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [star_mul, hconj (insert j T) k i, ← hA.apply k j]
  rw [hsum]; ring

/-- **Symmetric off-diagonal Schur identity**: for `i, j ∉ T` with `i ≠ j`,
`G^{(T)}_{ij} = -G^{(T)}_{ii} * G^{(T ∪ {i})}_{jj} *
(A_{ij} - ∑_{a,b} A_{ia} G^{(T∪{i,j})}_{ab} A_{bj})`. -/
theorem minorResolvent_offDiag_symm_eq {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i j : Fin N}
    (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) :
    minorResolvent A T z i j =
      -minorResolvent A T z i i * minorResolvent A (insert i T) z j j *
        (A i j - ∑ a : Fin N, ∑ b : Fin N,
          A i a * minorResolvent A (insert j (insert i T)) z a b * A b j) := by
  rw [minorResolvent_offDiag_eq_left hA T hz hi hj hij]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hj' : j ∉ insert i T := by
    intro hm; rcases Finset.mem_insert.mp hm with rfl | ht
    · exact hij rfl
    · exact hj ht
  have herase : ∑ k ∈ Finset.univ.erase j, A i k * minorResolvent A (insert i T) z k j =
      -(∑ a : Fin N, ∑ b : Fin N,
          A i a * minorResolvent A (insert j (insert i T)) z a b * A b j) *
        minorResolvent A (insert i T) z j j := by
    have hsplit : ∑ k ∈ Finset.univ.erase j, A i k * minorResolvent A (insert i T) z k j =
        ∑ k ∈ Finset.univ.erase j,
          -(∑ b : Fin N, A i k * minorResolvent A (insert j (insert i T)) z k b * A b j) *
            minorResolvent A (insert i T) z j j := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      by_cases hk' : k ∉ insert i T
      · rw [minorResolvent_offDiag_eq_right hA (insert i T) hz hk' hj' hkj]
        have hmul : A i k * (-(∑ b : Fin N,
              minorResolvent A (insert j (insert i T)) z k b * A b j) *
            minorResolvent A (insert i T) z j j) =
            -(A i k * ∑ b : Fin N, minorResolvent A (insert j (insert i T)) z k b * A b j) *
              minorResolvent A (insert i T) z j j := by ring
        rw [hmul, Finset.mul_sum]
        congr 2
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      · push Not at hk'
        rw [minorResolvent_apply_of_mem_left A (insert i T) z hk' j, mul_zero]
        have hmem : k ∈ insert j (insert i T) := Finset.mem_insert_of_mem hk'
        rw [Finset.sum_eq_zero fun b _ ↦ by
          rw [minorResolvent_apply_of_mem_left A (insert j (insert i T)) z hmem b]; ring]
        ring
    rw [hsplit, ← Finset.sum_mul, Finset.sum_neg_distrib]
    congr 2
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      Finset.sum_eq_zero fun b _ ↦ by
        rw [minorResolvent_apply_of_mem_left A (insert j (insert i T)) z
          (Finset.mem_insert_self j _) b]; ring,
      zero_add]
  rw [herase]; ring

/-- **Rank-one update identity**: for `i, j, k ∉ T` with `i ≠ k` and `j ≠ k`,
`G^{(T)}_{ij} = G^{(T ∪ {k})}_{ij} + G^{(T)}_{ik} * G^{(T)}_{kj} / G^{(T)}_{kk}`. -/
theorem minorResolvent_rank_one_update {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i j k : Fin N}
    (hi : i ∉ T) (hj : j ∉ T) (hk : k ∉ T) (hik : i ≠ k) (hjk : j ≠ k) :
    minorResolvent A T z i j =
      minorResolvent A (insert k T) z i j +
        minorResolvent A T z i k * minorResolvent A T z k j / minorResolvent A T z k k := by
  have hGkk_ne : minorResolvent A T z k k ≠ 0 := minorResolvent_self_ne_zero hA T hz hk
  have hi' : i ∉ insert k T := by
    intro hm; rcases Finset.mem_insert.mp hm with rfl | ht
    · exact hik rfl
    · exact hi ht
  have hj' : j ∉ insert k T := by
    intro hm; rcases Finset.mem_insert.mp hm with rfl | ht
    · exact hjk rfl
    · exact hj ht
  let pi : {a : {b : Fin N // b ∉ T} // a ≠ ⟨k, hk⟩} :=
    ⟨⟨i, hi⟩, fun h ↦ hik (congr_arg Subtype.val h)⟩
  let pj : {a : {b : Fin N // b ∉ T} // a ≠ ⟨k, hk⟩} :=
    ⟨⟨j, hj⟩, fun h ↦ hjk (congr_arg Subtype.val h)⟩
  have hminor := (isHermitian_minorSubmatrix hA T).inv_sub_smul_one_apply_minor hz ⟨k, hk⟩ pi pj
  rw [minorSubmatrix_insert_equiv hA T hz hk] at hminor
  have hL : (minorSubmatrix A T - z • 1)⁻¹ pi.val pj.val = minorResolvent A T z i j :=
    (minorResolvent_apply_of_notMem A T z hi hj).symm
  have hR0 : (minorSubmatrix A (insert k T) - z • 1)⁻¹.submatrix
      (minorInsertEquiv T hk) (minorInsertEquiv T hk) pi pj =
      minorResolvent A (insert k T) z i j := by
    simp only [Matrix.submatrix_apply]
    exact (minorResolvent_apply_of_notMem A (insert k T) z hi' hj').symm
  have hRkk : (minorSubmatrix A T - z • 1)⁻¹ ⟨k, hk⟩ ⟨k, hk⟩ =
      minorResolvent A T z k k :=
    (minorResolvent_apply_of_notMem A T z hk hk).symm
  have hcol : (((minorSubmatrix A (insert k T) - z • 1)⁻¹.submatrix
      (minorInsertEquiv T hk) (minorInsertEquiv T hk) *ᵥ
      fun a : {a : {b : Fin N // b ∉ T} // a ≠ ⟨k, hk⟩} ↦
        minorSubmatrix A T a.val ⟨k, hk⟩) pi) =
      ∑ b : Fin N, minorResolvent A (insert k T) z i b * A b k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (sum_notMem_insert_eq hk fun b hb ↦ by
      rw [minorResolvent_apply_of_mem_right A (insert k T) z i hb, zero_mul])
    have hb : b.val.val ∉ insert k T := (minorInsertEquiv T hk b).property
    rw [minorResolvent_apply_of_notMem A (insert k T) z hi' hb]; rfl
  have hrow : ((star (fun a : {a : {b : Fin N // b ∉ T} // a ≠ ⟨k, hk⟩} ↦
      minorSubmatrix A T a.val ⟨k, hk⟩) ᵥ*
      (minorSubmatrix A (insert k T) - z • 1)⁻¹.submatrix
        (minorInsertEquiv T hk) (minorInsertEquiv T hk)) pj) =
      ∑ a : Fin N, A k a * minorResolvent A (insert k T) z a j := by
    simp only [Matrix.vecMul, dotProduct, Pi.star_apply, Matrix.submatrix_apply]
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (sum_notMem_insert_eq hk fun a ha ↦ by
      rw [minorResolvent_apply_of_mem_left A (insert k T) z ha j, mul_zero])
    have ha : a.val.val ∉ insert k T := (minorInsertEquiv T hk a).property
    rw [minorResolvent_apply_of_notMem A (insert k T) z ha hj']
    change star (A a.val.val k) * _ = _
    rw [hA.apply k a.val.val]; rfl
  have hGik := minorResolvent_offDiag_eq_right hA T hz hi hk hik
  have hGkj := minorResolvent_offDiag_eq_left hA T hz hk hj hjk.symm
  rw [hL, hR0, hRkk, hcol, hrow] at hminor
  rw [hminor]
  have hprod :
      minorResolvent A T z i k * minorResolvent A T z k j / minorResolvent A T z k k =
        minorResolvent A T z k k *
          ((∑ b : Fin N, minorResolvent A (insert k T) z i b * A b k) *
            (∑ a : Fin N, A k a * minorResolvent A (insert k T) z a j)) := by
    rw [hGik, hGkj]; field_simp [hGkk_ne]
  rw [hprod]

/-- Refined rank-one Cauchy trace interlacing:
`‖(G^{(T)}).trace - (G^{(T ∪ {i})}).trace‖ ≤ (Im G^{(T)}_{ii} / ‖G^{(T)}_{ii}‖) / z.im`.
-/
theorem norm_trace_minorResolvent_sub_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ T) :
    ‖(minorResolvent A T z).trace - (minorResolvent A (insert i T) z).trace‖ ≤
      ((minorResolvent A T z i i).im / ‖minorResolvent A T z i i‖) / z.im := by
  have htr (U : Finset (Fin N)) :
      (minorResolvent A U z).trace = (minorSubmatrix A U - z • 1)⁻¹.trace := by
    simp only [Matrix.trace, Matrix.diag]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ a ∉ U)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a ∉ U),
        minorResolvent A U z a a = 0 :=
      Finset.sum_eq_zero fun a ha ↦
        minorResolvent_apply_of_mem_left A U z (not_not.mp (Finset.mem_filter.mp ha).2) a
    rw [h0, add_zero]
    exact (Finset.sum_bij (fun (a : {b : Fin N // b ∉ U}) _ ↦ a.val)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ by rw [minorResolvent_apply_of_notMem A U z a.property a.property])).symm
  have hinv := minorSubmatrix_insert_equiv hA T hz.ne' hi
  have htr_sub : (minorSubmatrix A (insert i T) - z • 1)⁻¹.trace =
      (((minorSubmatrix A T).submatrix (↑) (↑) :
        Matrix {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩}
          {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩} ℂ) - z • 1)⁻¹.trace := by
    rw [hinv]; simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact (Equiv.sum_comp (minorInsertEquiv T hi) fun x : {b : Fin N // b ∉ insert i T} ↦
      (minorSubmatrix A (insert i T) - z • 1)⁻¹ x x).symm
  rw [htr T, htr (insert i T), htr_sub,
    (isHermitian_minorSubmatrix hA T).trace_inv_sub_smul_one_sub_minor hz.ne' ⟨i, hi⟩, norm_mul]
  have h1 := (isHermitian_minorSubmatrix hA T).norm_one_add_star_dotProduct_minor_sq_le
    hz.ne' ⟨i, hi⟩
  have h2 := (isHermitian_minorSubmatrix hA T).im_neg_inv_inv_sub_smul_one_apply_self
    hz.ne' ⟨i, hi⟩
  set w : ℂ := minorResolvent A T z i i
  have hw_eq : (minorSubmatrix A T - z • 1)⁻¹ ⟨i, hi⟩ ⟨i, hi⟩ = w :=
    (minorResolvent_apply_of_notMem A T z hi hi).symm
  rw [hw_eq] at h2 ⊢
  have hw_ne : w ≠ 0 := minorResolvent_self_ne_zero hA T hz.ne' hi
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have him_neg_inv : (-w⁻¹).im = w.im / ‖w‖ ^ 2 := by
    rw [neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]; ring
  have hsum_eq : 1 + ∑ j : {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩},
      ‖((((minorSubmatrix A T).submatrix (↑) (↑) :
          Matrix {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩}
            {a : {b : Fin N // b ∉ T} // a ≠ ⟨i, hi⟩} ℂ) - z • 1)⁻¹ *ᵥ
          fun a ↦ minorSubmatrix A T a.val ⟨i, hi⟩) j‖ ^ 2 = (w.im / ‖w‖ ^ 2) / z.im := by
    rw [← him_neg_inv, h2]; field_simp [hz.ne']
  calc ‖w‖ * _
      ≤ ‖w‖ * ((w.im / ‖w‖ ^ 2) / z.im) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq hsum_eq) (norm_nonneg w)
    _ = (w.im / ‖w‖) / z.im := by field_simp [hw_norm_pos.ne', hz.ne']

end MultiMinorResolvent

end ProbabilityTheory
