module

public import PaperLib.NumberTheory.LSeries.Beurling.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

/-!
# Bohr's Theorem and Zero-Order Convergence via Gaussian-Smoothed Perron Inversion

This module proves Bohr's theorem and the Bohr--Titchmarsh zero-order convergence theorem for
generalized Dirichlet series $\sum_{n=0}^\infty a_n e^{-\lambda_n s}$ whose frequencies satisfy
Bohr's exponential-gap condition:

* **Gaussian-smoothed Perron kernel**: `PaperLib.Beurling.gaussPerronIntegrand`,
  `PaperLib.Beurling.gaussPerronKernel`, vertical integrability
  `PaperLib.Beurling.integrable_gaussPerronIntegrand`,
  abscissa invariance `PaperLib.Beurling.gaussPerronKernel_eq_of_pos` on $c > 0$, and the
  quantitative
  smoothed-indicator bound `PaperLib.Beurling.norm_gaussPerronKernel_sub_indicator_le` via rectangle
  Cauchy
  contour shifting.
* **Bohr--Titchmarsh zero-order convergence**:
  `PaperLib.Beurling.tendsto_genDirichletPartialSum_of_zeroOrder`,
  `PaperLib.Beurling.genDirichletConverges_of_zeroOrder`,
  `PaperLib.Beurling.genDirichletSum_eq_of_zeroOrder`,
  `PaperLib.Beurling.genAbscissaConv_le_of_zeroOrder`, and
  `PaperLib.Beurling.tendstoLocallyUniformlyOn_genDirichletPartialSum_of_zeroOrder` for analytic
  continuations of zero polynomial vertical growth order.
* **Bohr's theorem and ordinary-logarithm witness**:
  `PaperLib.Beurling.tendstoUniformlyOn_genDirichletPartialSum_of_bddAbove`,
  `PaperLib.Beurling.genAbscissaUniform_le_of_bddAbove`,
  `PaperLib.Beurling.SatisfiesBohrCondition.hasBohrProperty`, and
  `PaperLib.Beurling.hasBohrProperty_log_add_one`.

## Main declarations

- `PaperLib.Beurling.gaussPerronIntegrand`, `PaperLib.Beurling.gaussPerronKernel`,
  `PaperLib.Beurling.integrable_gaussPerronIntegrand`,
  `PaperLib.Beurling.gaussPerronKernel_eq_of_pos`,
  `PaperLib.Beurling.norm_gaussPerronKernel_sub_indicator_le`
- `PaperLib.Beurling.tendsto_genDirichletPartialSum_of_zeroOrder`,
  `PaperLib.Beurling.genDirichletConverges_of_zeroOrder`,
  `PaperLib.Beurling.genDirichletSum_eq_of_zeroOrder`,
  `PaperLib.Beurling.genAbscissaConv_le_of_zeroOrder`,
  `PaperLib.Beurling.tendstoLocallyUniformlyOn_genDirichletPartialSum_of_zeroOrder`
- `PaperLib.Beurling.tendstoUniformlyOn_genDirichletPartialSum_of_bddAbove`,
  `PaperLib.Beurling.genAbscissaUniform_le_of_bddAbove`,
  `PaperLib.Beurling.SatisfiesBohrCondition.hasBohrProperty`,
  `PaperLib.Beurling.hasBohrProperty_log_add_one`

## References

* Frederik Broucke, Athanasios Kouroupis, Karl-Mikael Perfekt, *A note on Bohr's theorem for
  Beurling integer systems*, arXiv:2301.11782 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Set
open scoped Topology

namespace PaperLib.Beurling

/-! ### 1. Whole-Line Vertical Contour Shift Helpers -/

private lemma ofReal_add_mul_I_ne_zero {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    (x : ℂ) + (t : ℂ) * I ≠ 0 :=
  fun h ↦ hx (by simpa using congrArg Complex.re h)

private lemma continuous_one_add_abs_rpow (α : ℝ) : Continuous (fun t : ℝ ↦ (1 + |t|) ^ α) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).comp
      (Continuous.continuousAt (by fun_prop))

private lemma integral_inv_vertical_eq_two_arctan {b : ℝ} (hb : b ≠ 0) (T : ℝ) :
    ∫ t in (-T)..T, ((b : ℂ) + (t : ℂ) * I)⁻¹ = 2 * (Real.arctan (T / b) : ℂ) := by
  have h := TauCeti.truncatedPerronKernel_one hb T
  rw [TauCeti.truncatedPerronKernel_def, intervalIntegral.integral_congr fun t _ ↦
    TauCeti.perronIntegrand_one b t] at h
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h' := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) h
  simp only [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at h'
  rw [h']; have : (Real.pi : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  push_cast; field_simp

private lemma integral_inv_horizontal_diff_eq {T : ℝ} (hT : T ≠ 0) (a b : ℝ) :
    (∫ σ in a..b, ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) -
        (∫ σ in a..b, ((σ : ℂ) + (T : ℂ) * I)⁻¹) =
      2 * I * ((Real.arctan (b / T) : ℂ) - (Real.arctan (a / T) : ℂ)) := by
  have hne : ∀ u : ℝ, u ≠ 0 → ∀ σ : ℝ, ((σ : ℂ) + (u : ℂ) * I) ≠ 0 := fun u hu σ h ↦ by
    have := congrArg Complex.im h; simp [hu] at this
  have hcont : ∀ u : ℝ, u ≠ 0 →
      IntervalIntegrable (fun σ : ℝ ↦ ((σ : ℂ) + (u : ℂ) * I)⁻¹) volume a b := fun u hu ↦
    ((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀
      fun σ _ ↦ hne u hu σ).intervalIntegrable
  rw [← intervalIntegral.integral_sub (hcont (-T) (neg_ne_zero.mpr hT)) (hcont T hT)]
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * I * (Real.arctan (u / T) : ℂ))
      (((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹ - ((σ : ℂ) + (T : ℂ) * I)⁻¹) σ := fun σ ↦ by
    have harctan : HasDerivAt (fun u : ℝ ↦ Real.arctan (u / T)) (T / (T ^ 2 + σ ^ 2)) σ := by
      refine (((hasDerivAt_id σ).div_const T).arctan).congr_deriv ?_
      have : T ^ 2 + σ ^ 2 ≠ 0 := by positivity
      simp only [id_eq]; field_simp
    refine (harctan.ofReal_comp.const_mul (2 * I)).congr_deriv ?_
    have hne₁ : ((σ : ℂ) + -(T : ℂ) * I) ≠ 0 := by
      simpa [Complex.ofReal_neg] using hne (-T) (neg_ne_zero.mpr hT) σ
    have hsq : ((T : ℂ) ^ 2 + (σ : ℂ) ^ 2) ≠ 0 :=
      mod_cast (by positivity : (0 : ℝ) < T ^ 2 + σ ^ 2).ne'
    have key : ((σ : ℂ) + -(T : ℂ) * I) * ((σ : ℂ) + (T : ℂ) * I) =
        (T : ℂ) ^ 2 + (σ : ℂ) ^ 2 := by linear_combination (-(T : ℂ) ^ 2) * Complex.I_sq
    push_cast; rw [inv_sub_inv hne₁ (hne T hT σ), key]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hderiv σ)
    ((hcont (-T) (neg_ne_zero.mpr hT)).sub (hcont T hT))]; ring

private lemma integral_rect_inv_eq_two_pi_I {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    ((∫ σ in a..b, ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)⁻¹) -
        ∫ σ in a..b, ((σ : ℂ) + (T : ℂ) * I)⁻¹) +
      I * (∫ t in (-T)..T, ((b : ℂ) + (t : ℂ) * I)⁻¹) -
      I * (∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I)⁻¹) = 2 * Real.pi * I := by
  rw [integral_inv_horizontal_diff_eq hT.ne' a b, integral_inv_vertical_eq_two_arctan hb.ne' T,
    integral_inv_vertical_eq_two_arctan ha.ne T]
  simpa [neg_neg] using TauCeti.arctan_corner_sum_eq_two_mul_pi_mul_I hb (neg_pos.mpr ha) hT

private lemma integrable_one_add_abs_mul_exp_neg_div_sq {Ω : ℝ} (hΩ : 0 < Ω) :
    Integrable (fun t : ℝ ↦ (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * Ω ^ 2))).const_mul
    ((1 + Ω) * Real.exp (1 / 2))).mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : 1 + |t| ≤ (1 + Ω) * (1 + |t| / Ω) := by
    have := mul_div_cancel₀ |t| hΩ.ne'; nlinarith [abs_nonneg t]
  have h2 : 1 + |t| / Ω ≤ Real.exp (1 / 2 + (|t| / Ω) ^ 2 / 2) :=
    (add_comm (|t| / Ω) 1 ▸ Real.add_one_le_exp (|t| / Ω)).trans
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|t| / Ω - 1)]))
  calc (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))
      ≤ (1 + Ω) * Real.exp (1 / 2 + (|t| / Ω) ^ 2 / 2) * Real.exp (-(t ^ 2 / Ω ^ 2)) :=
        mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (Real.exp_nonneg _)
    _ = (1 + Ω) * Real.exp (1 / 2) * Real.exp (-(1 / (2 * Ω ^ 2)) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc (1 + Ω), ← Real.exp_add, div_pow, sq_abs]
        congr 2; ring

private lemma integrable_vertical_div (E : ℂ → ℂ) {x C Ω : ℝ} (hx : x ≠ 0) (hC : 0 ≤ C)
    (hΩ : 0 < Ω) (hcont : Continuous (fun t : ℝ ↦ E ((x : ℂ) + (t : ℂ) * I)))
    (hbd : ∀ t : ℝ, ‖E ((x : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))) :
    Integrable (fun t : ℝ ↦ E ((x : ℂ) + (t : ℂ) * I) / ((x : ℂ) + (t : ℂ) * I)) := by
  refine ((integrable_one_add_abs_mul_exp_neg_div_sq hΩ).const_mul (C / |x|)).mono'
    (hcont.div (by fun_prop) (ofReal_add_mul_I_ne_zero hx)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_div]
  have hx_le : |x| ≤ ‖(x : ℂ) + (t : ℂ) * I‖ := by
    simpa using Complex.abs_re_le_norm ((x : ℂ) + (t : ℂ) * I)
  exact (div_le_div₀ (by positivity) (hbd t) (abs_pos.mpr hx) hx_le).trans_eq (by ring)

private lemma tendsto_horizontal_div_zero {E : ℂ → ℂ} {a b C Ω s : ℝ} (hab : a ≤ b)
    (hC : 0 ≤ C) (hΩ : 0 < Ω) (hs : |s| = 1)
    (hbd : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))) :
    Filter.Tendsto (fun T : ℝ ↦ ∫ σ in a..b,
      E ((σ : ℂ) + ((s * T : ℝ) : ℂ) * I) / ((σ : ℂ) + ((s * T : ℝ) : ℂ) * I))
      Filter.atTop (nhds 0) := by
  have hsq_s : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hlim : Filter.Tendsto
      (fun T : ℝ ↦ 2 * C * (b - a) * Real.exp (-(1 / Ω ^ 2) * T ^ 2))
      Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (by positivity : 0 < 1 / Ω ^ 2)))).const_mul (2 * C * (b - a))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hsT_abs : |s * T| = T := by rw [abs_mul, hs, one_mul, abs_of_pos hT_pos]
  have hnorm_const := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := C * (1 + T) * Real.exp (-(T ^ 2 / Ω ^ 2)) / T)
    (f := fun σ : ℝ ↦ E ((σ : ℂ) + ((s * T : ℝ) : ℂ) * I) / ((σ : ℂ) + ((s * T : ℝ) : ℂ) * I))
    fun σ hσ ↦ by
      rw [Set.uIoc_of_le hab] at hσ; rw [norm_div]
      have him : T ≤ ‖(σ : ℂ) + ((s * T : ℝ) : ℂ) * I‖ := by
        simpa [hsT_abs] using Complex.abs_im_le_norm ((σ : ℂ) + ((s * T : ℝ) : ℂ) * I)
      have hE_le := hbd σ ⟨hσ.1.le, hσ.2⟩ (s * T)
      rw [hsT_abs, mul_pow, hsq_s, one_mul] at hE_le
      exact div_le_div₀ (by positivity) hE_le hT_pos him
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm_const
  refine hnorm_const.trans ?_
  have h1T : (1 + T) / T ≤ 2 := by rw [div_le_iff₀ hT_pos]; linarith
  rw [show C * (1 + T) * Real.exp (-(T ^ 2 / Ω ^ 2)) / T * (b - a) =
      ((1 + T) / T) * (C * (b - a) * Real.exp (-(1 / Ω ^ 2) * T ^ 2)) by
    rw [show -(T ^ 2 / Ω ^ 2) = -(1 / Ω ^ 2) * T ^ 2 by ring]; ring]
  nlinarith [mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hab))
    (Real.exp_nonneg (-(1 / Ω ^ 2) * T ^ 2))]

private lemma tendsto_rect_boundary_div {E : ℂ → ℂ} {U : Set ℂ} {a b C Ω : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≤ b) (hC : 0 ≤ C) (hΩ : 0 < Ω)
    (hstrip : {w : ℂ | a ≤ w.re ∧ w.re ≤ b} ⊆ U) (hcontE : ContinuousOn E U)
    (hbd : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))) :
    Filter.Tendsto (fun T : ℝ ↦
      ((∫ σ in a..b, E ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) / ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        ∫ σ in a..b, E ((σ : ℂ) + (T : ℂ) * I) / ((σ : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, E ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, E ((a : ℂ) + (t : ℂ) * I) / ((a : ℂ) + (t : ℂ) * I)))
      Filter.atTop
      (nhds ((0 - 0) + I * (∫ t : ℝ, E ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I)) -
        I * (∫ t : ℝ, E ((a : ℂ) + (t : ℂ) * I) / ((a : ℂ) + (t : ℂ) * I)))) := by
  have ha_int := integrable_vertical_div E ha hC hΩ
    (hcontE.comp_continuous (by fun_prop) fun _ ↦ hstrip ⟨by simp, by simp [hab]⟩)
    (hbd a ⟨le_rfl, hab⟩)
  have hb_int := integrable_vertical_div E hb hC hΩ
    (hcontE.comp_continuous (by fun_prop) fun _ ↦ hstrip ⟨by simp [hab], by simp⟩)
    (hbd b ⟨hab, le_rfl⟩)
  have htop := tendsto_horizontal_div_zero hab hC hΩ (s := 1) (by norm_num) hbd
  have hbot := tendsto_horizontal_div_zero hab hC hΩ (s := -1) (by norm_num) hbd
  exact (((hbot.congr fun _ ↦ by simp).sub (htop.congr fun _ ↦ by simp)).add
    ((MeasureTheory.intervalIntegral_tendsto_integral hb_int
      tendsto_neg_atTop_atBot tendsto_id).const_mul I)).sub
    ((MeasureTheory.intervalIntegral_tendsto_integral ha_int
      tendsto_neg_atTop_atBot tendsto_id).const_mul I)

private lemma vertical_integral_eq_of_pos {E : ℂ → ℂ} {U : Set ℂ} {a b C Ω : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C) (hΩ : 0 < Ω) (hU : IsOpen U)
    (hstrip : {w : ℂ | a ≤ w.re ∧ w.re ≤ b} ⊆ U) (hE : DifferentiableOn ℂ E U)
    (hbd : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))) :
    (∫ t : ℝ, E ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, E ((a : ℂ) + (t : ℂ) * I) / ((a : ℂ) + (t : ℂ) * I) := by
  have hlim := tendsto_rect_boundary_div ha.ne' (ha.trans_le hab).ne' hab hC hΩ hstrip
    hE.continuousOn hbd
  have hzero : Filter.Tendsto (fun T : ℝ ↦
      ((∫ σ in a..b, E ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) / ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        ∫ σ in a..b, E ((σ : ℂ) + (T : ℂ) * I) / ((σ : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, E ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, E ((a : ℂ) + (t : ℂ) * I) / ((a : ℂ) + (t : ℂ) * I)))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T _
    have hdiff_rect : DifferentiableOn ℂ (fun w ↦ E w / w)
        (Set.uIcc a b ×ℂ Set.uIcc (-T) T) := fun w hw ↦ by
      have hw_re : w.re ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hw.1
      exact ((hE.differentiableAt (hU.mem_nhds (hstrip hw_re))).div differentiableAt_id
        (Complex.ne_zero_of_re_pos (ha.trans_le hw_re.1))).differentiableWithinAt
    simpa [smul_eq_mul] using (Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun w ↦ E w / w) ⟨a, -T⟩ ⟨b, T⟩ (by simpa using hdiff_rect)).symm
  have heq := tendsto_nhds_unique hlim hzero
  simp only [sub_self, zero_add, ← mul_sub, mul_eq_zero, Complex.I_ne_zero, false_or] at heq
  exact sub_eq_zero.mp heq

/-- Vertical contour-shift residue identity for a holomorphic function `E` on a neighborhood of the
strip `{w : ℂ | a ≤ w.re ∧ w.re ≤ b}` (`a < 0 < b`) decaying like
`C * (1 + |t|) * exp (-(t ^ 2 / Ω ^ 2))`:
`(2π)⁻¹ ∫ E(b + it) / (b + it) dt - E 0 = (2π)⁻¹ ∫ E(a + it) / (a + it) dt`. -/
theorem vertical_integral_sub_residue_eq_of_neg_pos {E : ℂ → ℂ} {U : Set ℂ}
    {a b C Ω : ℝ} (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C) (hΩ : 0 < Ω) (hU : IsOpen U)
    (hstrip : {w : ℂ | a ≤ w.re ∧ w.re ≤ b} ⊆ U) (hE : DifferentiableOn ℂ E U)
    (hbd : ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I)) - E 0 =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E ((a : ℂ) + (t : ℂ) * I) / ((a : ℂ) + (t : ℂ) * I)) := by
  have hab : a ≤ b := (ha.trans hb).le
  have h0U : (0 : ℂ) ∈ U := hstrip ⟨by simpa using ha.le, by simpa using hb.le⟩
  have hdslope : DifferentiableOn ℂ (dslope E 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0U)).mpr hE
  have hcontE : ContinuousOn E U := hE.continuousOn
  have hlim := tendsto_rect_boundary_div ha.ne hb.ne' hab hC hΩ hstrip hcontE hbd
  have hconst : Filter.Tendsto (fun T : ℝ ↦
      ((∫ σ in a..b, E ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) / ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        ∫ σ in a..b, E ((σ : ℂ) + (T : ℂ) * I) / ((σ : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, E ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, E ((a : ℂ) + (t : ℂ) * I) / ((a : ℂ) + (t : ℂ) * I)))
      Filter.atTop (nhds (E 0 * (2 * Real.pi * I))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hrect_sub : Set.uIcc a b ×ℂ Set.uIcc (-T) T ⊆ U := fun w hw ↦
      hstrip (by simpa [Set.uIcc_of_le hab] using hw.1)
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (dslope E 0) ⟨a, -T⟩ ⟨b, T⟩ (by simpa using hdslope.mono hrect_sub)
    simp only [smul_eq_mul] at hcauchy
    have hseg : ∀ (γ : ℝ → ℂ) (u v : ℝ), Continuous γ →
        (∀ t ∈ Set.uIcc u v, γ t ∈ U) → (∀ t ∈ Set.uIcc u v, γ t ≠ 0) →
        ∫ t in u..v, dslope E 0 (γ t) =
          (∫ t in u..v, E (γ t) / γ t) - E 0 * ∫ t in u..v, (γ t)⁻¹ := fun γ u v hγc hγU hγ0 ↦ by
      have hdiv_int : IntervalIntegrable (fun t ↦ E (γ t) / γ t) volume u v :=
        ((hcontE.comp hγc.continuousOn hγU).div hγc.continuousOn hγ0).intervalIntegrable
      have hinv_int : IntervalIntegrable (fun t ↦ E 0 * (γ t)⁻¹) volume u v :=
        (continuousOn_const.mul (hγc.continuousOn.inv₀ hγ0)).intervalIntegrable
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hdiv_int hinv_int]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [dslope_of_ne E (hγ0 t ht), slope_def_field, sub_zero, sub_div]; ring
    rw [hseg _ a b (by fun_prop) (fun _ hσ ↦ hstrip (by simpa [Set.uIcc_of_le hab] using hσ))
          (fun _ _ h ↦ by have := congrArg Complex.im h; simp [hT.ne'] at this),
        hseg _ a b (by fun_prop) (fun _ hσ ↦ hstrip (by simpa [Set.uIcc_of_le hab] using hσ))
          (fun _ _ h ↦ by have := congrArg Complex.im h; simp [hT.ne'] at this),
        hseg _ (-T) T (by fun_prop) (fun _ _ ↦ hstrip ⟨by simp [hab], by simp⟩)
          (fun t _ ↦ ofReal_add_mul_I_ne_zero hb.ne' t),
        hseg _ (-T) T (by fun_prop) (fun _ _ ↦ hstrip ⟨by simp, by simp [hab]⟩)
          (fun t _ ↦ ofReal_add_mul_I_ne_zero ha.ne t)] at hcauchy
    linear_combination -hcauchy - E 0 * integral_rect_inv_eq_two_pi_I ha hb hT
  have heq := tendsto_nhds_unique hlim hconst
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have heq' : (∫ t : ℝ, E ((b : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ) * E 0 =
      ∫ t : ℝ, E ((a : ℂ) + (t : ℂ) * I) / ((a : ℂ) + (t : ℂ) * I) := by
    apply mul_left_cancel₀ Complex.I_ne_zero; push_cast; linear_combination heq
  rw [← heq', mul_sub, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-! ### 2. Gaussian-Smoothed Perron Kernel -/

/-- The integrand $e^{y(c + i t) + ((c + i t) / \Omega)^2} / (c + i t)$ of the Gaussian-smoothed
Perron integral along the vertical line $\mathrm{Re}(w) = c$. -/
noncomputable def gaussPerronIntegrand (y Ω c t : ℝ) : ℂ :=
  Complex.exp ((y : ℂ) * ((c : ℂ) + (t : ℂ) * I) + (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) /
    ((c : ℂ) + (t : ℂ) * I)

/-- Definitional unfolding of `PaperLib.Beurling.gaussPerronIntegrand`. -/
theorem gaussPerronIntegrand_def (y Ω c t : ℝ) :
    gaussPerronIntegrand y Ω c t =
      Complex.exp ((y : ℂ) * ((c : ℂ) + (t : ℂ) * I) +
        (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((c : ℂ) + (t : ℂ) * I) := by rfl

@[simp, grind =]
theorem gaussPerronIntegrand_zero_zero (y Ω : ℝ) : gaussPerronIntegrand y Ω 0 0 = 0 := by
  simp [gaussPerronIntegrand_def]

@[simp, grind =]
theorem norm_gaussPerronIntegrand (y Ω c t : ℝ) :
    ‖gaussPerronIntegrand y Ω c t‖ =
      Real.exp (y * c + (c ^ 2 - t ^ 2) / Ω ^ 2) / Real.sqrt (c ^ 2 + t ^ 2) := by
  rw [gaussPerronIntegrand_def, norm_div, Complex.norm_exp, Complex.norm_add_mul_I]; congr 2
  have hsq : (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2 =
      ((c : ℂ) + (t : ℂ) * I) ^ 2 / ((Ω ^ 2 : ℝ) : ℂ) := by push_cast; rw [div_pow]
  have hw2 : (((c : ℂ) + (t : ℂ) * I) ^ 2).re = c ^ 2 - t ^ 2 := by rw [sq]; simp [sq]
  rw [hsq, Complex.add_re, Complex.div_ofReal_re, hw2]; simp

/-- The Gaussian-smoothed Perron kernel
$J(y, \Omega, c) = (2\pi)^{-1} \int_{-\infty}^{\infty} e^{y(c + i t) + ((c + i t)/\Omega)^2} /
(c + i t)\,dt$. -/
noncomputable def gaussPerronKernel (y Ω c : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, gaussPerronIntegrand y Ω c t

/-- Definitional unfolding of `PaperLib.Beurling.gaussPerronKernel`. -/
theorem gaussPerronKernel_def (y Ω c : ℝ) :
    gaussPerronKernel y Ω c =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, gaussPerronIntegrand y Ω c t := by rfl

private lemma norm_exp_gaussPerron_le {y Ω a b : ℝ} (hΩ : 0 < Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      ‖Complex.exp ((y : ℂ) * ((σ : ℂ) + (t : ℂ) * I) +
        (((σ : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)‖ ≤ C * Real.exp (-(t ^ 2 / Ω ^ 2)) := by
  let M : ℝ := max (|y| * max |a| |b| + (max |a| |b|) ^ 2 / Ω ^ 2) 0
  refine ⟨Real.exp M, Real.exp_nonneg M, fun σ hσ t ↦ ?_⟩
  have hσ_abs : |σ| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hσ.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hσ.2]⟩
  have hre : (((y : ℂ) * ((σ : ℂ) + (t : ℂ) * I) +
      (((σ : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)).re =
      (y * σ + σ ^ 2 / Ω ^ 2) + -(t ^ 2 / Ω ^ 2) := by
    have hsq : (((σ : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2 =
        ((σ : ℂ) + (t : ℂ) * I) ^ 2 / ((Ω ^ 2 : ℝ) : ℂ) := by push_cast; rw [div_pow]
    have hw2 : (((σ : ℂ) + (t : ℂ) * I) ^ 2).re = σ ^ 2 - t ^ 2 := by rw [sq]; simp [sq]
    rw [hsq, Complex.add_re, Complex.div_ofReal_re, hw2]; simp; ring
  have h1 : y * σ ≤ |y| * max |a| |b| :=
    (le_abs_self _).trans ((abs_mul y σ).le.trans (mul_le_mul_of_nonneg_left hσ_abs (abs_nonneg y)))
  have h2 : σ ^ 2 / Ω ^ 2 ≤ (max |a| |b|) ^ 2 / Ω ^ 2 := by
    rw [← sq_abs σ]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg σ) hσ_abs 2) (by positivity)
  rw [Complex.norm_exp, hre, Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((add_le_add h1 h2).trans (le_max_left _ _))) (Real.exp_nonneg _)

/-- Vertical integrability of `PaperLib.Beurling.gaussPerronIntegrand` for $\Omega > 0$ and $c \ne
0$. -/
theorem integrable_gaussPerronIntegrand {y Ω c : ℝ} (hΩ : 0 < Ω) (hc : c ≠ 0) :
    Integrable (gaussPerronIntegrand y Ω c) := by
  obtain ⟨C, hC, hbd⟩ := norm_exp_gaussPerron_le (y := y) (a := c) (b := c) hΩ
  refine integrable_vertical_div
    (fun w : ℂ ↦ Complex.exp ((y : ℂ) * w + (w / (Ω : ℂ)) ^ 2)) hc hC hΩ (by fun_prop) fun t ↦ ?_
  exact (hbd c ⟨le_rfl, le_rfl⟩ t).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hC (le_add_of_nonneg_right (abs_nonneg t))) (Real.exp_nonneg _))

/-- Abscissa invariance of `PaperLib.Beurling.gaussPerronKernel` on $c > 0$. -/
theorem gaussPerronKernel_eq_of_pos {y Ω c₁ c₂ : ℝ} (hΩ : 0 < Ω) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    gaussPerronKernel y Ω c₁ = gaussPerronKernel y Ω c₂ := by
  obtain ⟨C, hC, hbd⟩ := norm_exp_gaussPerron_le (y := y) (a := min c₁ c₂) (b := max c₁ c₂) hΩ
  have hE : Differentiable ℂ
      (fun w : ℂ ↦ Complex.exp ((y : ℂ) * w + (w / (Ω : ℂ)) ^ 2)) := by fun_prop
  have heq := vertical_integral_eq_of_pos (lt_min hc₁ hc₂) min_le_max hC hΩ isOpen_univ
    (Set.subset_univ _) hE.differentiableOn fun σ hσ t ↦ (hbd σ hσ t).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC (le_add_of_nonneg_right (abs_nonneg t))) (Real.exp_nonneg _))
  rcases le_total c₁ c₂ with hle | hle
  · simp only [min_eq_left hle, max_eq_right hle] at heq
    simp only [gaussPerronKernel_def, gaussPerronIntegrand_def, heq]
  · simp only [min_eq_right hle, max_eq_left hle] at heq
    simp only [gaussPerronKernel_def, gaussPerronIntegrand_def, heq]

/-- Quantitative smoothed-indicator bound for `PaperLib.Beurling.gaussPerronKernel`. -/
theorem norm_gaussPerronKernel_sub_indicator_le {y Ω c : ℝ} (hy : y ≠ 0) (hΩ : 0 < Ω)
    (hc : 0 < c) (hprod : 2 ≤ |y| * Ω) :
    ‖gaussPerronKernel y Ω c - (if 0 < y then (1 : ℂ) else 0)‖ ≤
      2 * Real.exp (-((y * Ω / 2) ^ 2)) := by
  set η : ℝ := -y * Ω ^ 2 / 2
  have hη_abs : Ω ≤ |η| := by
    have : |η| = (|y| * Ω / 2) * Ω := by
      simp only [η]
      rw [abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos hΩ, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [this]; nlinarith
  have hshift : gaussPerronKernel y Ω c - (if 0 < y then (1 : ℂ) else 0) =
      gaussPerronKernel y Ω η := by
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · simp only [hy_neg.not_gt, ↓reduceIte, sub_zero]
      exact gaussPerronKernel_eq_of_pos hΩ hc (by simp only [η]; nlinarith [sq_pos_of_pos hΩ])
    · exact absurd rfl hy
    · have hη_neg : η < 0 := by simp only [η]; nlinarith [sq_pos_of_pos hΩ]
      simp only [hy_pos, ↓reduceIte]
      obtain ⟨C, hC, hbd⟩ := norm_exp_gaussPerron_le (y := y) (a := η) (b := c) hΩ
      have hE : Differentiable ℂ
          (fun w : ℂ ↦ Complex.exp ((y : ℂ) * w + (w / (Ω : ℂ)) ^ 2)) := by fun_prop
      simpa [gaussPerronKernel_def, gaussPerronIntegrand_def] using
        vertical_integral_sub_residue_eq_of_neg_pos hη_neg hc hC hΩ isOpen_univ (Set.subset_univ _)
          hE.differentiableOn fun σ hσ t ↦ (hbd σ hσ t).trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right hC (le_add_of_nonneg_right (abs_nonneg t))) (Real.exp_nonneg _))
  rw [hshift, gaussPerronKernel_def, norm_mul,
    show ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
  have hint_gauss : Integrable
      (fun t : ℝ ↦ Real.exp (-((y * Ω / 2) ^ 2)) * Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < Ω⁻¹ ^ 2)).const_mul _
  have hnorm_int : ‖∫ t : ℝ, gaussPerronIntegrand y Ω η t‖ ≤
      ∫ t : ℝ, Real.exp (-((y * Ω / 2) ^ 2)) * Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2) := by
    refine norm_integral_le_of_norm_le hint_gauss (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_gaussPerronIntegrand, show y * η + (η ^ 2 - t ^ 2) / Ω ^ 2 =
      -((y * Ω / 2) ^ 2) + -(Ω⁻¹ ^ 2) * t ^ 2 by simp only [η]; field_simp [hΩ.ne']; ring,
      Real.exp_add]
    have hden_ge : Ω ≤ Real.sqrt (η ^ 2 + t ^ 2) := hη_abs.trans
      ((Real.sqrt_sq_eq_abs η).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg t])))
    exact (div_le_div_of_nonneg_left (by positivity) hΩ hden_ge).trans_eq (by ring)
  rw [integral_const_mul, integral_gaussian (Ω⁻¹ ^ 2),
    show Real.sqrt (Real.pi / Ω⁻¹ ^ 2) = Real.sqrt Real.pi * Ω by
      rw [inv_pow, div_inv_eq_mul, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hΩ.le]] at hnorm_int
  have hsqrt_pi : Real.sqrt Real.pi ≤ 4 * Real.pi :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.pi_gt_three]⟩
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, gaussPerronIntegrand y Ω η t‖
      ≤ (2 * Real.pi)⁻¹ * (Real.exp (-((y * Ω / 2) ^ 2)) * Ω⁻¹ * (Real.sqrt Real.pi * Ω)) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = ((2 * Real.pi)⁻¹ * Real.sqrt Real.pi) * Real.exp (-((y * Ω / 2) ^ 2)) := by
        field_simp [hΩ.ne', Real.pi_ne_zero]
    _ ≤ 2 * Real.exp (-((y * Ω / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_right
          (by rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith) (Real.exp_nonneg _)

/-! ### 3. Master Smoothed Perron Partial-Sum Approximation -/

/-- Upper bound on the vertical Gaussian-damped integral
`∫ t : ℝ, (1 + |t|) ^ α * exp (-(t ^ 2 / Ω ^ 2)) / √(η ^ 2 + t ^ 2)` for `0 < η`, `1 ≤ Ω`,
and `0 ≤ α ≤ 1`. -/
theorem integral_rpow_exp_neg_div_sqrt_le {η Ω α : ℝ} (hη : 0 < η) (hΩ : 1 ≤ Ω)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (∫ t : ℝ, (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2)) ≤
      (4 / min η 1) * Ω ^ α * (2 * Real.log (1 + Ω) + 2) := by
  have hΩ_pos : 0 < Ω := zero_lt_one.trans_le hΩ
  set m : ℝ := min η 1
  have hm_pos : 0 < m := lt_min hη zero_lt_one
  have hcont_inv : Continuous (fun t : ℝ ↦ (1 + |t|)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
  have hint_ind : Integrable ((Set.Ioc (-Ω) Ω).indicator (fun t : ℝ ↦ (1 + |t|)⁻¹)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (hcont_inv.intervalIntegrable (-Ω) Ω))
  have hint_g : Integrable (fun t : ℝ ↦ Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < Ω⁻¹ ^ 2)).const_mul Ω⁻¹
  have hint_rhs : Integrable (fun t : ℝ ↦ (4 / m) * Ω ^ α *
      ((Set.Ioc (-Ω) Ω).indicator (fun t : ℝ ↦ (1 + |t|)⁻¹) t +
        Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2))) := (hint_ind.add hint_g).const_mul _
  have hpt : ∀ t : ℝ,
      (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2) ≤
        (4 / m) * Ω ^ α * ((Set.Ioc (-Ω) Ω).indicator (fun t : ℝ ↦ (1 + |t|)⁻¹) t +
          Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) := fun t ↦ by
    have hsqrt_ge : m * (1 + |t|) ≤ 2 * Real.sqrt (η ^ 2 + t ^ 2) := by
      have hmη : m ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hm_pos.le (min_le_left η 1) 2
      have hm1 : m ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ hm_pos.le (min_le_right η 1) 2).trans_eq (one_pow 2)
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have h1t : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - |t|), sq_abs t]
      nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left h1t (sq_nonneg m)]
    have hden_le : (Real.sqrt (η ^ 2 + t ^ 2))⁻¹ ≤ (2 / m) * (1 + |t|)⁻¹ := by
      have hsqrt_pos : 0 < Real.sqrt (η ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, mul_one,
        div_le_div_iff₀ hsqrt_pos (mul_pos hm_pos (by positivity))]; linarith
    have hcore : (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) * (1 + |t|)⁻¹ ≤
        2 * Ω ^ α * ((Set.Ioc (-Ω) Ω).indicator (fun t : ℝ ↦ (1 + |t|)⁻¹) t +
          Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) := by
      by_cases ht : t ∈ Set.Ioc (-Ω) Ω
      · rw [Set.indicator_of_mem ht]
        have habs_le : |t| ≤ Ω := abs_le.mpr ⟨ht.1.le, ht.2⟩
        have hrpow_le : (1 + |t|) ^ α ≤ 2 * Ω ^ α :=
          (Real.rpow_le_rpow (by positivity) (by linarith) hα0).trans
            ((Real.mul_rpow zero_le_two hΩ_pos.le).trans_le (mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2))
              (by positivity)))
        have hexp_le : Real.exp (-(t ^ 2 / Ω ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul hrpow_le hexp_le (Real.exp_nonneg _) (by positivity)) (by positivity)).trans
          (by have : 0 ≤ 2 * Ω ^ α * (Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) := by positivity
              linarith)
      · rw [Set.indicator_of_notMem ht, zero_add]
        have habs_ge : Ω ≤ |t| := by
          by_contra! hlt; exact ht ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2.le⟩
        have hrpow_sub : (1 + |t|) ^ α * (1 + |t|)⁻¹ = (1 + |t|) ^ (α - 1) := by
          rw [← Real.rpow_neg_one (1 + |t|), ← Real.rpow_add (by positivity), sub_eq_add_neg]
        have hrpow_le : (1 + |t|) ^ (α - 1) ≤ Ω ^ α * Ω⁻¹ :=
          (Real.rpow_le_rpow_of_nonpos hΩ_pos (by linarith) (by linarith)).trans_eq
            (by rw [sub_eq_add_neg, Real.rpow_add hΩ_pos, Real.rpow_neg_one])
        calc (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) * (1 + |t|)⁻¹
            = (1 + |t|) ^ (α - 1) * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2) := by
              rw [← hrpow_sub, show -(t ^ 2 / Ω ^ 2) = -(Ω⁻¹ ^ 2) * t ^ 2 by ring]; ring
          _ ≤ (Ω ^ α * Ω⁻¹) * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2) :=
              mul_le_mul_of_nonneg_right hrpow_le (Real.exp_nonneg _)
          _ ≤ 2 * Ω ^ α * (Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) := by
              have : 0 ≤ Ω ^ α * Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2) := by positivity
              linarith
    calc (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2)
        ≤ (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) * ((2 / m) * (1 + |t|)⁻¹) := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (2 / m) * ((1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) * (1 + |t|)⁻¹) := by ring
      _ ≤ (4 / m) * Ω ^ α * ((Set.Ioc (-Ω) Ω).indicator (fun t : ℝ ↦ (1 + |t|)⁻¹) t +
            Ω⁻¹ * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) :=
          (mul_le_mul_of_nonneg_left hcore (by positivity)).trans_eq (by ring)
  have hcont_lhs : Continuous (fun t : ℝ ↦
      (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2)) :=
    ((continuous_one_add_abs_rpow α).mul (by fun_prop)).div (by fun_prop)
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hint_lhs := hint_rhs.mono' hcont_lhs.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt t)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_add hint_ind hint_g,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Ω ≤ Ω),
    integral_const_mul, integral_gaussian (Ω⁻¹ ^ 2)] at hint_le
  have hint0Ω : ∫ t in (0 : ℝ)..Ω, (1 + |t|)⁻¹ = Real.log (1 + Ω) := by
    have hcongr : ∫ t in (0 : ℝ)..Ω, (1 + |t|)⁻¹ = ∫ t in (0 : ℝ)..Ω, (1 + t)⁻¹ :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hΩ_pos.le] at ht; rw [abs_of_nonneg ht.1]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Ω,
        HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 + t)⁻¹ t := fun t ht ↦ by
      rw [Set.uIcc_of_le hΩ_pos.le] at ht
      simpa using ((hasDerivAt_id t).const_add 1).log (by simp only [id_eq]; linarith [ht.1])
    have hint_pos : IntervalIntegrable (fun t : ℝ ↦ (1 + t)⁻¹) volume 0 Ω :=
      (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
        rw [Set.uIcc_of_le hΩ_pos.le] at ht; linarith [ht.1]).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_pos]; simp
  have hint_neg : ∫ t in (-Ω)..(0 : ℝ), (1 + |t|)⁻¹ = Real.log (1 + Ω) := by
    simpa [abs_neg, hint0Ω] using
      intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ (1 + |t|)⁻¹) (a := -Ω) (b := 0)
  have hint_full : ∫ t in (-Ω)..Ω, (1 + |t|)⁻¹ = 2 * Real.log (1 + Ω) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_inv.intervalIntegrable (-Ω) 0) (hcont_inv.intervalIntegrable 0 Ω), hint_neg, hint0Ω]
    ring
  have hsqrt_eq : Ω⁻¹ * Real.sqrt (Real.pi / Ω⁻¹ ^ 2) = Real.sqrt Real.pi := by
    rw [inv_pow, div_inv_eq_mul, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hΩ_pos.le]
    field_simp [hΩ_pos.ne']
  have hsqrt_pi_le : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  rw [hint_full, hsqrt_eq] at hint_le
  exact hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma hasSum_right_contour_gaussPerronKernel {lam : ℕ → ℝ} {a : ℕ → ℂ} {σ_a c ω Ω : ℝ}
    {s₀ : ℂ} {F : ℂ → ℂ} (hadm : IsAdmissibleFreqSeq lam)
    (habs : Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-lam n * σ_a)))
    (hc : 0 < c) (hΩ : 0 < Ω) (hs₀c : σ_a < s₀.re + c)
    (heq_line : ∀ t : ℝ, F (s₀ + ((c : ℂ) + (t : ℂ) * I)) =
      genDirichletSum lam a (s₀ + ((c : ℂ) + (t : ℂ) * I))) :
    HasSum (fun n : ℕ ↦ genDirichletTerm lam a s₀ n * gaussPerronKernel (ω - lam n) Ω c)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F (s₀ + ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((ω : ℂ) * ((c : ℂ) + (t : ℂ) * I) +
          (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((c : ℂ) + (t : ℂ) * I)) := by
  let G : ℕ → ℝ → ℂ := fun n t ↦
    genDirichletTerm lam a s₀ n * gaussPerronIntegrand (ω - lam n) Ω c t
  have hG_int : ∀ n : ℕ, Integrable (G n) := fun _ ↦
    (integrable_gaussPerronIntegrand hΩ hc.ne').const_mul _
  have hint_gauss := integrable_exp_neg_mul_sq (by positivity : 0 < Ω⁻¹ ^ 2)
  have hG_norm_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖G n t‖) := by
    let K : ℝ := Real.exp (ω * c + c ^ 2 / Ω ^ 2) / c * ∫ t : ℝ, Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)
    refine (habs.mul_right K).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    have hpt : ∀ t : ℝ, ‖G n t‖ ≤ (‖a n‖ * Real.exp (-lam n * σ_a)) *
        (Real.exp (ω * c + c ^ 2 / Ω ^ 2) / c * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) := fun t ↦ by
      simp only [G, norm_mul, norm_genDirichletTerm, norm_gaussPerronIntegrand]
      have hden : c ≤ Real.sqrt (c ^ 2 + t ^ 2) :=
        (Real.sqrt_sq hc.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg t]))
      have hexp_le : -lam n * s₀.re + ((ω - lam n) * c + (c ^ 2 - t ^ 2) / Ω ^ 2) ≤
          -lam n * σ_a + (ω * c + c ^ 2 / Ω ^ 2) + -(Ω⁻¹ ^ 2) * t ^ 2 := by
        rw [show (c ^ 2 - t ^ 2) / Ω ^ 2 = c ^ 2 / Ω ^ 2 + -(Ω⁻¹ ^ 2) * t ^ 2 by rw [inv_pow]; ring]
        nlinarith [hadm.nonneg n]
      calc ‖a n‖ * Real.exp (-lam n * s₀.re) *
            (Real.exp ((ω - lam n) * c + (c ^ 2 - t ^ 2) / Ω ^ 2) / Real.sqrt (c ^ 2 + t ^ 2))
          = ‖a n‖ * Real.exp (-lam n * s₀.re + ((ω - lam n) * c + (c ^ 2 - t ^ 2) / Ω ^ 2)) /
              Real.sqrt (c ^ 2 + t ^ 2) := by rw [← mul_div_assoc, mul_assoc, ← Real.exp_add]
        _ ≤ ‖a n‖ * Real.exp (-lam n * σ_a + (ω * c + c ^ 2 / Ω ^ 2) + -(Ω⁻¹ ^ 2) * t ^ 2) / c :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (norm_nonneg _)) hc hden
        _ = (‖a n‖ * Real.exp (-lam n * σ_a)) *
              (Real.exp (ω * c + c ^ 2 / Ω ^ 2) / c * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) := by
            rw [Real.exp_add, Real.exp_add]; ring
    exact (integral_mono (hG_int n).norm (hint_gauss.const_mul _ |>.const_mul _) hpt).trans_eq
      (by simp only [K]; rw [integral_const_mul, integral_const_mul])
  have hFub := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_norm_sum
  have htsum_eq : ∀ t : ℝ, (∑' n : ℕ, G n t) =
      F (s₀ + ((c : ℂ) + (t : ℂ) * I)) * Complex.exp ((ω : ℂ) * ((c : ℂ) + (t : ℂ) * I) +
        (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((c : ℂ) + (t : ℂ) * I) := fun t ↦ by
    set w : ℂ := (c : ℂ) + (t : ℂ) * I
    have habs_σ : GenDirichletAbsConverges lam a (σ_a : ℂ) := by
      rw [genDirichletAbsConverges_iff]; simpa using habs
    have habs_w : GenDirichletAbsConverges lam a (s₀ + w) :=
      habs_σ.of_re_le_re (Filter.Eventually.of_forall hadm.nonneg) (by simpa [w] using hs₀c.le)
    have hterm : ∀ n : ℕ, G n t = genDirichletTerm lam a (s₀ + w) n *
        (Complex.exp ((ω : ℂ) * w + (w / (Ω : ℂ)) ^ 2) / w) := fun n ↦ by
      simp only [G, gaussPerronIntegrand_def, w]; rw [genDirichletTerm_add, mul_assoc]; congr 1
      rw [← mul_div_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hterm]
    rw [tsum_mul_right, ← habs_w.genDirichletSum_eq_tsum, ← heq_line t, ← mul_div_assoc]
  have h1 : HasSum (fun n : ℕ ↦ genDirichletTerm lam a s₀ n * gaussPerronKernel (ω - lam n) Ω c)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, ∑' n : ℕ, G n t) := by
    refine (hFub.const_smul (((2 * Real.pi : ℝ) : ℂ)⁻¹)).congr_fun fun n ↦ ?_
    simp only [smul_eq_mul, gaussPerronKernel_def, G, integral_const_mul]; ring
  simpa only [htsum_eq] using h1

private lemma norm_right_contour_sub_partialSum_le {lam : ℕ → ℝ} {a : ℕ → ℂ}
    {σ_a B₀ c δ ω K Ω : ℝ} {s₀ : ℂ} {F : ℂ → ℂ} (hadm : IsAdmissibleFreqSeq lam)
    (habs : Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-lam n * σ_a)))
    (hB₀ : 0 ≤ B₀) (hs₀B : σ_a - s₀.re ≤ B₀) (hc : 0 < c) (hs₀c : σ_a < s₀.re + c)
    (heq_line : ∀ t : ℝ, F (s₀ + ((c : ℂ) + (t : ℂ) * I)) =
      genDirichletSum lam a (s₀ + ((c : ℂ) + (t : ℂ) * I))) (N : ℕ)
    (hδ : δ = min (lam (N + 1) - lam N) 1) (hω : ω = lam N + δ / 2)
    (hK : K = 2 * B₀ * ω + B₀ + lam N + 1) (hΩ : Ω = (8 / δ) * Real.sqrt K) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, F (s₀ + ((c : ℂ) + (t : ℂ) * I)) *
        Complex.exp ((ω : ℂ) * ((c : ℂ) + (t : ℂ) * I) +
          (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((c : ℂ) + (t : ℂ) * I)) -
      genDirichletPartialSum lam a s₀ (N + 1)‖ ≤
      2 * (∑' n : ℕ, ‖a n‖ * Real.exp (-lam n * σ_a)) * Real.exp (-lam N) := by
  have hδ_pos : 0 < δ := by
    rw [hδ]; exact lt_min (sub_pos.mpr (hadm.strictMono (Nat.lt_succ_self N))) zero_lt_one
  have hδ_le_one : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have hδ_le_gap : δ ≤ lam (N + 1) - lam N := by rw [hδ]; exact min_le_left _ _
  have hK_ge : 1 ≤ K := by rw [hK, hω]; nlinarith [hadm.nonneg N]
  have hsqrtK_ge : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK_ge
  have hΩ_pos : 0 < Ω := by rw [hΩ]; positivity
  have hright := hasSum_right_contour_gaussPerronKernel (ω := ω) (Ω := Ω)
    hadm habs hc hΩ_pos hs₀c heq_line
  have hpart : HasSum (fun n : ℕ ↦
      genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0))
      (genDirichletPartialSum lam a s₀ (N + 1)) := by
    have hfin : HasSum
        (fun n : ℕ ↦ genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0))
        (∑ n ∈ Finset.range (N + 1),
          genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0)) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        have hle : lam (N + 1) ≤ lam n := hadm.monotone (by simpa [Finset.mem_range] using hn)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), mul_zero]
    have hsum_eq : (∑ n ∈ Finset.range (N + 1),
        genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0)) =
        genDirichletPartialSum lam a s₀ (N + 1) := by
      rw [genDirichletPartialSum_def]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : lam n ≤ lam N := hadm.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 0 < ω - lam n) h, mul_one]
    rwa [hsum_eq] at hfin
  have hdiff := hright.sub hpart
  have hδΩ_sq : δ ^ 2 * Ω ^ 2 = 64 * K := by
    rw [hΩ, mul_pow, Real.sq_sqrt (by linarith)]; field_simp [hδ_pos.ne']; ring
  have hΩ_sq_ge : 64 * K ≤ Ω ^ 2 := by
    have : δ ^ 2 ≤ 1 := (pow_le_pow_left₀ hδ_pos.le hδ_le_one 2).trans_eq (one_pow 2)
    nlinarith [sq_nonneg Ω]
  have hterm_bd : ∀ n : ℕ,
      ‖genDirichletTerm lam a s₀ n * gaussPerronKernel (ω - lam n) Ω c -
        genDirichletTerm lam a s₀ n * (if 0 < ω - lam n then (1 : ℂ) else 0)‖ ≤
        (2 * Real.exp (-lam N)) * (‖a n‖ * Real.exp (-lam n * σ_a)) := fun n ↦ by
    rw [← mul_sub, norm_mul, norm_genDirichletTerm]
    have hy_gap : δ / 2 ≤ |ω - lam n| := by
      rcases le_or_gt n N with hn | hn
      · have := hadm.monotone hn; rw [abs_of_nonneg (by linarith)]; linarith
      · have := hadm.monotone (Nat.succ_le_of_lt hn); rw [abs_of_nonpos (by linarith)]; linarith
    have hy_ne : ω - lam n ≠ 0 := fun h ↦ by rw [h, abs_zero] at hy_gap; linarith
    have hprod : 2 ≤ |ω - lam n| * Ω :=
      (by linarith only [hsqrtK_ge] : (2 : ℝ) ≤ 4 * Real.sqrt K).trans
        ((by rw [hΩ]; field_simp [hδ_pos.ne']; ring : 4 * Real.sqrt K = (δ / 2) * Ω).trans_le
          (mul_le_mul_of_nonneg_right hy_gap hΩ_pos.le))
    have hk_bd := norm_gaussPerronKernel_sub_indicator_le hy_ne hΩ_pos hc hprod
    have hexp_n : lam n * (σ_a - s₀.re) - ((ω - lam n) * Ω / 2) ^ 2 ≤ -lam N := by
      have hlam_nn := hadm.nonneg n
      have hlamN_nn := hadm.nonneg N
      have hlin_le : lam n * (σ_a - s₀.re) ≤ B₀ * lam n := by nlinarith only [hs₀B, hlam_nn]
      rcases le_or_gt (lam n) (2 * ω) with hlow | hhigh
      · have hsq_ge : K ≤ ((ω - lam n) * Ω / 2) ^ 2 := by
          have h1 : (δ / 2) ^ 2 ≤ (ω - lam n) ^ 2 := by
            rw [← sq_abs (ω - lam n)]; exact pow_le_pow_left₀ (by positivity) hy_gap 2
          have h2 : (δ / 2) ^ 2 * (Ω ^ 2 / 4) ≤ ((ω - lam n) * Ω / 2) ^ 2 := by
            rw [show ((ω - lam n) * Ω / 2) ^ 2 = (ω - lam n) ^ 2 * (Ω ^ 2 / 4) by ring]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
          have h3 : (δ / 2) ^ 2 * (Ω ^ 2 / 4) = 4 * K := by linear_combination hδΩ_sq / 16
          linarith only [h2, h3, hK_ge]
        nlinarith only [hlin_le, hB₀, hlow, hsq_ge, hK]
      · have hsq_split : δ ^ 2 / 8 + lam n ^ 2 / 8 ≤ (ω - lam n) ^ 2 := by
          have hs1 := pow_le_pow_left₀ (by positivity)
            (by linarith only [hhigh, hω, hlamN_nn] : δ / 2 ≤ lam n - ω) 2
          have hs2 := pow_le_pow_left₀ (by positivity : 0 ≤ lam n / 2)
            (by linarith only [hhigh] : lam n / 2 ≤ lam n - ω) 2
          linarith only [hs1, hs2]
        have hprod_ge : (B₀ + lam N) + B₀ * lam n ^ 2 ≤ ((ω - lam n) * Ω / 2) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hsq_split (by positivity : 0 ≤ Ω ^ 2 / 4)
          rw [show (ω - lam n) ^ 2 * (Ω ^ 2 / 4) = ((ω - lam n) * Ω / 2) ^ 2 by ring,
            add_mul] at hmul
          have hω_nn : 0 ≤ ω := by linarith only [hω, hlamN_nn, hδ_pos]
          have hp1 : B₀ + lam N ≤ δ ^ 2 / 8 * (Ω ^ 2 / 4) := by
            have h3 : δ ^ 2 / 8 * (Ω ^ 2 / 4) = 2 * K := by linear_combination hδΩ_sq / 32
            nlinarith only [h3, hK, hB₀, hω_nn, hlamN_nn]
          have hp2 : B₀ * lam n ^ 2 ≤ lam n ^ 2 / 8 * (Ω ^ 2 / 4) := by
            have hB_Ω : B₀ ≤ Ω ^ 2 / 32 := by nlinarith only [hΩ_sq_ge, hK, hB₀, hω_nn, hlamN_nn]
            nlinarith only [hB_Ω, sq_nonneg (lam n)]
          linarith only [hmul, hp1, hp2]
        have hquad : B₀ * lam n - B₀ * lam n ^ 2 ≤ B₀ := by
          nlinarith only [hB₀, sq_nonneg (lam n - 1 / 2)]
        linarith only [hlin_le, hprod_ge, hquad]
    have hsplit_e : -lam n * s₀.re + (-(((ω - lam n) * Ω / 2) ^ 2)) =
        -lam n * σ_a + (lam n * (σ_a - s₀.re) - ((ω - lam n) * Ω / 2) ^ 2) := by ring
    calc ‖a n‖ * Real.exp (-lam n * s₀.re) *
          ‖gaussPerronKernel (ω - lam n) Ω c - (if 0 < ω - lam n then (1 : ℂ) else 0)‖
        ≤ 2 * ‖a n‖ *
            (Real.exp (-lam n * s₀.re) * Real.exp (-(((ω - lam n) * Ω / 2) ^ 2))) :=
          (mul_le_mul_of_nonneg_left hk_bd (by positivity)).trans_eq (by ring)
      _ = 2 * (‖a n‖ * Real.exp (-lam n * σ_a)) *
            Real.exp (lam n * (σ_a - s₀.re) - ((ω - lam n) * Ω / 2) ^ 2) := by
          rw [← Real.exp_add, hsplit_e, Real.exp_add]; ring
      _ ≤ (2 * Real.exp (-lam N)) * (‖a n‖ * Real.exp (-lam n * σ_a)) := by
          have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_n)
            (by positivity : 0 ≤ 2 * (‖a n‖ * Real.exp (-lam n * σ_a)))
          linarith
  have hsum_norm := (habs.mul_left (2 * Real.exp (-lam N))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hterm_bd
  rw [← hdiff.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm_bd (habs.mul_left _)).trans_eq (by rw [tsum_mul_left]; ring))

private lemma norm_left_contour_le {F : ℂ → ℂ} {s₀ : ℂ} {c₂ η α M C_Ω C_log L ω Ω : ℝ}
    (hc₂ : 0 < c₂) (hη : 0 < η) (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hα_small : 2 * c₂ * α ≤ η / 4) (hM : 0 ≤ M) (hL : 0 ≤ L) (hC_Ω_ge : 1 ≤ C_Ω)
    (hC_log : C_log = (2 * Real.log (2 * C_Ω) + 4 * c₂ + 2) * (4 / η))
    (hω_ge : L ≤ ω) (hΩ_ge_one : 1 ≤ Ω) (hΩ_le : Ω ≤ C_Ω * Real.exp (2 * c₂ * L))
    (hF_eta : ∀ t : ℝ, ‖F (s₀ + (((-η : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ M * (1 + |t|) ^ α) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, (F (s₀ + (((-η : ℝ) : ℂ) + (t : ℂ) * I)) *
      Complex.exp ((ω : ℂ) * (((-η : ℝ) : ℂ) + (t : ℂ) * I) +
        (((( -η : ℝ) : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)) / (((-η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      ((2 * Real.pi)⁻¹ * M * Real.exp (η ^ 2) * (4 / min η 1) * C_Ω ^ α * C_log) *
        Real.exp (-(η / 2) * L) := by
  have hΩ_pos : 0 < Ω := zero_lt_one.trans_le hΩ_ge_one
  have hC_Ω_pos : 0 < C_Ω := zero_lt_one.trans_le hC_Ω_ge
  have hC_log_nn : 0 ≤ C_log := by
    rw [hC_log]; have : 0 ≤ Real.log (2 * C_Ω) := Real.log_nonneg (by linarith)
    positivity
  rw [norm_mul, show ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
  have hrpow_t_le : ∀ t : ℝ, (1 + |t|) ^ α ≤ 1 + |t| := fun t ↦
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t)) hα1).trans_eq
      (Real.rpow_one _)
  have hcont_maj : Continuous (fun t : ℝ ↦ M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) *
      ((1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2))) :=
    continuous_const.mul (((continuous_one_add_abs_rpow α).mul (by fun_prop)).div (by fun_prop)
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hint_maj : Integrable (fun t : ℝ ↦ M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) *
      ((1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2))) := by
    refine ((integrable_one_add_abs_mul_exp_neg_div_sq hΩ_pos).const_mul
      (M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) / η)).mono'
      hcont_maj.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hden_η : η ≤ Real.sqrt (η ^ 2 + t ^ 2) :=
      (Real.sqrt_sq hη.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg t]))
    exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hrpow_t_le t) (Real.exp_nonneg _)) hη hden_η)
      (by positivity)).trans_eq (by ring)
  have hint_norm : ‖∫ t : ℝ, (F (s₀ + (((-η : ℝ) : ℂ) + (t : ℂ) * I)) *
      Complex.exp ((ω : ℂ) * (((-η : ℝ) : ℂ) + (t : ℂ) * I) +
        (((( -η : ℝ) : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)) / (((-η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      ∫ t : ℝ, M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) *
        ((1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt (η ^ 2 + t ^ 2)) := by
    refine norm_integral_le_of_norm_le hint_maj (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_div, norm_mul, mul_div_assoc, ← norm_div, ← gaussPerronIntegrand_def,
      norm_gaussPerronIntegrand, neg_sq,
      show ω * -η + (η ^ 2 - t ^ 2) / Ω ^ 2 = (-η * ω + η ^ 2 / Ω ^ 2) + -(t ^ 2 / Ω ^ 2) by ring,
      Real.exp_add]
    exact (mul_le_mul_of_nonneg_right (hF_eta t) (by positivity)).trans_eq (by ring)
  rw [integral_const_mul] at hint_norm
  have hcore_int := integral_rpow_exp_neg_div_sqrt_le hη hΩ_ge_one hα0 hα1
  have hexp_ω : Real.exp (-η * ω + η ^ 2 / Ω ^ 2) ≤ Real.exp (η ^ 2) * Real.exp (-η * L) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have : η ^ 2 / Ω ^ 2 ≤ η ^ 2 := div_le_self (sq_nonneg η) (one_le_pow₀ hΩ_ge_one)
    nlinarith
  have hΩα_le : Ω ^ α ≤ C_Ω ^ α * Real.exp ((η / 4) * L) :=
    (Real.rpow_le_rpow hΩ_pos.le hΩ_le hα0).trans
      ((by rw [Real.mul_rpow hC_Ω_pos.le (Real.exp_nonneg _), ← Real.exp_mul]; congr 2; ring :
        (C_Ω * Real.exp (2 * c₂ * L)) ^ α = C_Ω ^ α * Real.exp ((2 * c₂ * α) * L)).trans_le
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_small hL)) (by positivity)))
  have hlog_le : 2 * Real.log (1 + Ω) + 2 ≤ C_log * Real.exp ((η / 4) * L) := by
    have hlog1 : Real.log (1 + Ω) ≤ Real.log (2 * C_Ω) + 2 * c₂ * L :=
      (Real.log_le_log (by positivity)
        (by linarith : 1 + Ω ≤ 2 * C_Ω * Real.exp (2 * c₂ * L))).trans_eq
        (by rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp])
    have hlin : 1 + L ≤ (4 / η) * Real.exp ((η / 4) * L) := by
      have h1 : 1 + L ≤ (4 / η) * (1 + (η / 4) * L) := by
        have hle4 : 1 ≤ 4 / η := by rw [le_div_iff₀ hη]; linarith only [hη1]
        have hmul4 : (4 / η) * ((η / 4) * L) = L := by field_simp [hη.ne']
        linarith only [hle4, hmul4]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp ((η / 4) * L)]) (by positivity))
    have hlog_nn : 0 ≤ Real.log (2 * C_Ω) := Real.log_nonneg (by linarith)
    calc 2 * Real.log (1 + Ω) + 2
        ≤ (2 * Real.log (2 * C_Ω) + 4 * c₂ + 2) * (1 + L) := by
          nlinarith only [hlog1, hlog_nn, hc₂, hL]
      _ ≤ C_log * Real.exp ((η / 4) * L) :=
          (mul_le_mul_of_nonneg_left hlin (by positivity)).trans_eq (by rw [hC_log]; ring)
  have hm_pos : 0 < min η 1 := lt_min hη zero_lt_one
  have hlog1Ω : 0 ≤ 2 * Real.log (1 + Ω) + 2 := by
    linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + Ω)]
  calc (2 * Real.pi)⁻¹ * _
      ≤ (2 * Real.pi)⁻¹ * (M * Real.exp (-η * ω + η ^ 2 / Ω ^ 2) *
          ((4 / min η 1) * Ω ^ α * (2 * Real.log (1 + Ω) + 2))) :=
        mul_le_mul_of_nonneg_left
          (hint_norm.trans (mul_le_mul_of_nonneg_left hcore_int (by positivity))) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * (M * (Real.exp (η ^ 2) * Real.exp (-η * L)) *
          ((4 / min η 1) * (C_Ω ^ α * Real.exp ((η / 4) * L)) *
            (C_log * Real.exp ((η / 4) * L)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hexp_ω hM)
          (mul_le_mul (mul_le_mul_of_nonneg_left hΩα_le (by positivity)) hlog_le
            hlog1Ω (by positivity))
          (mul_nonneg (by positivity) hlog1Ω) (by positivity)) (by positivity)
    _ = ((2 * Real.pi)⁻¹ * M * Real.exp (η ^ 2) * (4 / min η 1) * C_Ω ^ α * C_log) *
          (Real.exp (-η * L) * Real.exp ((η / 4) * L) * Real.exp ((η / 4) * L)) := by ring
    _ = ((2 * Real.pi)⁻¹ * M * Real.exp (η ^ 2) * (4 / min η 1) * C_Ω ^ α * C_log) *
          Real.exp (-(η / 2) * L) := by
        congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma exists_norm_partialSum_succ_sub_le {lam : ℕ → ℝ} {a : ℕ → ℂ} {c₁ c₂ σ_a θ η α M : ℝ}
    {F : ℂ → ℂ} (hadm : IsAdmissibleFreqSeq lam) (hbohr : SatisfiesBohrConditionWith lam c₁ c₂)
    (habs : Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-lam n * σ_a)))
    (hθ_lt : θ < σ_a) (hη : 0 < η) (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hα_small : 2 * c₂ * α ≤ η / 4) (hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ F {s : ℂ | θ < s.re})
    (heq : ∀ s : ℂ, σ_a < s.re → F s = genDirichletSum lam a s) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ (s₀ : ℂ), θ + 2 * η ≤ s₀.re →
      (∀ σ : ℝ, -η ≤ σ → ∀ t : ℝ, ‖F (s₀ + ((σ : ℂ) + (t : ℂ) * I))‖ ≤ M * (1 + |t|) ^ α) →
      ∀ N : ℕ, ‖genDirichletPartialSum lam a s₀ (N + 1) - F s₀‖ ≤
        C_err * Real.exp (-(η / 2) * lam N) := by
  obtain ⟨hc₁, hc₂, hgap⟩ := (satisfiesBohrConditionWith_def lam c₁ c₂).mp hbohr
  obtain ⟨B₀, hB₀_eq⟩ : ∃ x : ℝ, x = σ_a - θ := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B₀ := by rw [hB₀_eq]; exact sub_nonneg.mpr hθ_lt.le
  obtain ⟨c₁', hc₁'_eq⟩ : ∃ x : ℝ, x = min 1 (c₁ * Real.exp (-c₂)) := ⟨_, rfl⟩
  have hc₁'_pos : 0 < c₁' := by rw [hc₁'_eq]; exact lt_min zero_lt_one (by positivity)
  obtain ⟨C_Ω, hC_Ω_eq⟩ : ∃ x : ℝ, x = max 1 ((8 / c₁') * (3 * B₀ + 2) * (1 + c₂⁻¹)) := ⟨_, rfl⟩
  have hC_Ω_ge : 1 ≤ C_Ω := by rw [hC_Ω_eq]; exact le_max_left _ _
  have hC_Ω_pos : 0 < C_Ω := zero_lt_one.trans_le hC_Ω_ge
  obtain ⟨C_log, hC_log_eq⟩ :
      ∃ x : ℝ, x = (2 * Real.log (2 * C_Ω) + 4 * c₂ + 2) * (4 / η) := ⟨_, rfl⟩
  have hC_log_nn : 0 ≤ C_log := by
    rw [hC_log_eq]; have : 0 ≤ Real.log (2 * C_Ω) := Real.log_nonneg (by linarith)
    positivity
  obtain ⟨S_abs, hS_abs_eq⟩ : ∃ x : ℝ, x = ∑' n : ℕ, ‖a n‖ * Real.exp (-lam n * σ_a) := ⟨_, rfl⟩
  have hS_abs_nn : 0 ≤ S_abs := by rw [hS_abs_eq]; exact tsum_nonneg fun _ ↦ by positivity
  obtain ⟨C_left, hC_left_eq⟩ : ∃ x : ℝ, x =
      (2 * Real.pi)⁻¹ * M * Real.exp (η ^ 2) * (4 / min η 1) * C_Ω ^ α * C_log := ⟨_, rfl⟩
  have hC_left_nn : 0 ≤ C_left := by rw [hC_left_eq]; positivity
  refine ⟨2 * S_abs + C_left, by positivity, fun s₀ hs₀ hF_bd N ↦ ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = min (lam (N + 1) - lam N) 1 := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ x : ℝ, x = lam N + δ / 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = 2 * B₀ * ω + B₀ + lam N + 1 := ⟨_, rfl⟩
  obtain ⟨Ω, hΩ⟩ : ∃ x : ℝ, x = (8 / δ) * Real.sqrt K := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by
    rw [hδ]; exact lt_min (sub_pos.mpr (hadm.strictMono (Nat.lt_succ_self N))) zero_lt_one
  have hδ_le_one : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have hK_ge : 1 ≤ K := by
    have hlamN_nn := hadm.nonneg N; nlinarith only [hK, hω, hB₀, hδ_pos, hlamN_nn]
  have hΩ_ge_one : 1 ≤ Ω := by
    rw [hΩ]; have : 1 ≤ 8 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    exact (by linarith : (1 : ℝ) ≤ (8 / δ) * 1).trans
      (mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hK_ge) (by positivity))
  have hΩ_pos : 0 < Ω := zero_lt_one.trans_le hΩ_ge_one
  have hδ_low : c₁' * Real.exp (-c₂ * lam N) ≤ δ := by
    rw [hδ, hc₁'_eq]
    rcases le_or_gt 1 (lam (N + 1) - lam N) with hbig | hsmall
    · rw [min_eq_right hbig]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _)).trans
        (by rw [one_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith [hadm.nonneg N]))
    · rw [min_eq_left hsmall.le]
      calc min 1 (c₁ * Real.exp (-c₂)) * Real.exp (-c₂ * lam N)
          ≤ (c₁ * Real.exp (-c₂)) * Real.exp (-c₂ * lam N) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)
        _ = c₁ * Real.exp (-c₂ * (lam N + 1)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ c₁ * Real.exp (-c₂ * lam (N + 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hc₁.le
        _ ≤ lam (N + 1) - lam N := hgap N
  have hΩ_le : Ω ≤ C_Ω * Real.exp (2 * c₂ * lam N) := by
    have hinv_δ : 8 / δ ≤ (8 / c₁') * Real.exp (c₂ * lam N) := by
      rw [div_le_iff₀ hδ_pos]
      have h1 := mul_le_mul_of_nonneg_left hδ_low
        (by positivity : 0 ≤ (8 / c₁') * Real.exp (c₂ * lam N))
      have hcancel : (8 / c₁') * Real.exp (c₂ * lam N) * (c₁' * Real.exp (-c₂ * lam N)) = 8 := by
        calc (8 / c₁') * Real.exp (c₂ * lam N) * (c₁' * Real.exp (-c₂ * lam N))
            = ((8 / c₁') * c₁') * (Real.exp (c₂ * lam N) * Real.exp (-c₂ * lam N)) := by ring
          _ = 8 := by
              rw [div_mul_cancel₀ 8 hc₁'_pos.ne', ← Real.exp_add,
                show c₂ * lam N + -c₂ * lam N = 0 by ring, Real.exp_zero, mul_one]
      linarith only [h1, hcancel]
    have hsqrt_le : Real.sqrt K ≤ (3 * B₀ + 2) * (1 + c₂⁻¹) * Real.exp (c₂ * lam N) := by
      have hK_self := Real.sqrt_le_iff.mpr ⟨by linarith only [hK_ge], by nlinarith only [hK_ge]⟩
      have hlamN_nn := hadm.nonneg N
      have hK_le : K ≤ (3 * B₀ + 2) * (1 + lam N) := by
        nlinarith only [hK, hω, hδ_le_one, hB₀, hlamN_nn]
      have h1lam : 1 + lam N ≤ (1 + c₂⁻¹) * Real.exp (c₂ * lam N) := by
        have hmul_c : c₂⁻¹ * (c₂ * lam N) = lam N := inv_mul_cancel_left₀ hc₂.ne' (lam N)
        have hc2_inv : 0 < c₂⁻¹ := inv_pos.mpr hc₂
        exact (by nlinarith only [hmul_c, hc2_inv, hlamN_nn] :
          1 + lam N ≤ (1 + c₂⁻¹) * (1 + c₂ * lam N)).trans
          (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c₂ * lam N)])
            (by positivity))
      exact hK_self.trans (hK_le.trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1lam (by positivity)))
    calc Ω = (8 / δ) * Real.sqrt K := hΩ
      _ ≤ ((8 / c₁') * Real.exp (c₂ * lam N)) *
            ((3 * B₀ + 2) * (1 + c₂⁻¹) * Real.exp (c₂ * lam N)) :=
          mul_le_mul hinv_δ hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = ((8 / c₁') * (3 * B₀ + 2) * (1 + c₂⁻¹)) * Real.exp (2 * c₂ * lam N) := by
          rw [show ((8 / c₁') * Real.exp (c₂ * lam N)) *
              ((3 * B₀ + 2) * (1 + c₂⁻¹) * Real.exp (c₂ * lam N)) =
            ((8 / c₁') * (3 * B₀ + 2) * (1 + c₂⁻¹)) *
              (Real.exp (c₂ * lam N) * Real.exp (c₂ * lam N)) by ring, ← Real.exp_add]
          congr 2; ring
      _ ≤ C_Ω * Real.exp (2 * c₂ * lam N) := by
          rw [hC_Ω_eq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  obtain ⟨c, hc_eq⟩ : ∃ x : ℝ, x = max 1 (σ_a + 1 - s₀.re) := ⟨_, rfl⟩
  have hc_pos : 0 < c := by rw [hc_eq]; exact zero_lt_one.trans_le (le_max_left _ _)
  have hs₀c : σ_a < s₀.re + c := by rw [hc_eq]; linarith [le_max_right 1 (σ_a + 1 - s₀.re)]
  let E : ℂ → ℂ := fun w ↦ F (s₀ + w) * Complex.exp ((ω : ℂ) * w + (w / (Ω : ℂ)) ^ 2)
  let U : Set ℂ := {w : ℂ | θ - s₀.re < w.re}
  have hstrip : {w : ℂ | -η ≤ w.re ∧ w.re ≤ c} ⊆ U := fun w hw ↦ by
    simp only [U, Set.mem_ofPred_eq]; linarith [hw.1]
  have hE_diff : DifferentiableOn ℂ E U :=
    (hdiff.comp (differentiable_id.const_add s₀).differentiableOn fun w hw ↦ by
      simp only [U, Set.mem_ofPred_eq, Complex.add_re, id_eq] at hw ⊢; linarith).mul (by fun_prop)
  obtain ⟨C_g, hC_g, hbd_g⟩ := norm_exp_gaussPerron_le (y := ω) (a := -η) (b := c) hΩ_pos
  have hrpow_t_le : ∀ t : ℝ, (1 + |t|) ^ α ≤ 1 + |t| := fun t ↦
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t)) hα1).trans_eq
      (Real.rpow_one _)
  have hE_bd : ∀ σ ∈ Set.Icc (-η) c, ∀ t : ℝ,
      ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        (M * C_g) * (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2)) := fun σ hσ t ↦ by
    simp only [E, norm_mul]
    exact (mul_le_mul ((hF_bd σ hσ.1 t).trans (mul_le_mul_of_nonneg_left (hrpow_t_le t) hM))
      (hbd_g σ hσ t) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hshift := vertical_integral_sub_residue_eq_of_neg_pos (neg_lt_zero.mpr hη) hc_pos
    (mul_nonneg hM hC_g) hΩ_pos (isOpen_lt continuous_const Complex.continuous_re) hstrip hE_diff
    hE_bd
  rw [show E 0 = F s₀ by simp [E]] at hshift
  have hright_bd := norm_right_contour_sub_partialSum_le hadm habs hB₀ (by linarith) hc_pos hs₀c
    (fun _ ↦ heq _ (by simpa using hs₀c)) N hδ hω hK hΩ
  rw [← hS_abs_eq] at hright_bd
  have hleft_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, E (((-η : ℝ) : ℂ) + (t : ℂ) * I) / (((-η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      C_left * Real.exp (-(η / 2) * lam N) := by
    rw [hC_left_eq]
    exact norm_left_contour_le hc₂ hη hη1 hα0 hα1 hα_small hM (hadm.nonneg N) hC_Ω_ge hC_log_eq
      (by linarith) hΩ_ge_one hΩ_le (hF_bd (-η) le_rfl)
  have htri : ‖genDirichletPartialSum lam a s₀ (N + 1) - F s₀‖ ≤
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) -
        genDirichletPartialSum lam a s₀ (N + 1)‖ +
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E (((-η : ℝ) : ℂ) + (t : ℂ) * I) / (((-η : ℝ) : ℂ) + (t : ℂ) * I))‖ := by
    have hid : genDirichletPartialSum lam a s₀ (N + 1) - F s₀ =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, E (((-η : ℝ) : ℂ) + (t : ℂ) * I) / (((-η : ℝ) : ℂ) + (t : ℂ) * I))) -
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, E ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) -
          genDirichletPartialSum lam a s₀ (N + 1)) := by linear_combination hshift
    rw [hid]; linarith [norm_sub_le
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E (((-η : ℝ) : ℂ) + (t : ℂ) * I) / (((-η : ℝ) : ℂ) + (t : ℂ) * I)))
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, E ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) -
        genDirichletPartialSum lam a s₀ (N + 1))]
  have h2S : 2 * S_abs * Real.exp (-lam N) ≤ 2 * S_abs * Real.exp (-(η / 2) * lam N) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hη1, hadm.nonneg N])) (by positivity)
  calc ‖genDirichletPartialSum lam a s₀ (N + 1) - F s₀‖
      ≤ 2 * S_abs * Real.exp (-lam N) + C_left * Real.exp (-(η / 2) * lam N) :=
        htri.trans (add_le_add hright_bd hleft_bd)
    _ ≤ 2 * S_abs * Real.exp (-(η / 2) * lam N) + C_left * Real.exp (-(η / 2) * lam N) := by
        linarith only [h2S]
    _ = (2 * S_abs + C_left) * Real.exp (-(η / 2) * lam N) := by ring

private lemma exists_bohr_abs_params {lam : ℕ → ℝ} {a : ℕ → ℂ} {θ : ℝ} {F : ℂ → ℂ}
    (hadm : IsAdmissibleFreqSeq lam) (hbohr : SatisfiesBohrCondition lam)
    (hconv : genAbscissaConv lam a < ⊤)
    (heq : ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
      F s = genDirichletSum lam a s) :
    ∃ c₁ c₂ σ_a : ℝ, SatisfiesBohrConditionWith lam c₁ c₂ ∧ θ < σ_a ∧
      Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-lam n * σ_a)) ∧
      ∀ s : ℂ, σ_a < s.re → F s = genDirichletSum lam a s := by
  obtain ⟨c₁, c₂, hbohrW⟩ := (satisfiesBohrCondition_def lam).mp hbohr
  have habs_le := hbohrW.genAbscissaAbs_le_add hadm a
  have hadd_top := EReal.add_lt_top hconv.ne (EReal.coe_ne_top c₂)
  obtain ⟨σ_a, hmax_lt, _⟩ :=
    EReal.exists_between_coe_real (max_lt (habs_le.trans_lt hadd_top) (EReal.coe_lt_top θ))
  have hσ_abs : genAbscissaAbs lam a < (σ_a : EReal) := (le_max_left _ _).trans_lt hmax_lt
  have hθ_lt : θ < σ_a := EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hmax_lt)
  have habs : Summable (fun n : ℕ ↦ ‖a n‖ * Real.exp (-lam n * σ_a)) := by
    simpa [genDirichletAbsConverges_iff] using
      genDirichletAbsConverges_of_genAbscissaAbs_lt_re (Filter.Eventually.of_forall hadm.nonneg)
        (a := a) (s := (σ_a : ℂ)) (by simpa using hσ_abs)
  have hconv_le_abs : genAbscissaConv lam a ≤ genAbscissaAbs lam a :=
    (genAbscissaConv_le_genAbscissaUniform lam a).trans
      (genAbscissaUniform_le_genAbscissaAbs hadm.tendsto_atTop a)
  refine ⟨c₁, c₂, σ_a, hbohrW, hθ_lt, habs, fun s hs ↦ heq s ?_⟩
  exact (max_le_max hconv_le_abs le_rfl).trans_lt (hmax_lt.trans (EReal.coe_lt_coe_iff.mpr hs))

/-! ### 4. Bohr--Titchmarsh Zero-Order Convergence ( (i)) -/

/-- **Bohr--Titchmarsh zero-order convergence theorem.**
Under Bohr's gap condition, if `genDirichletSum lam a` admits a holomorphic continuation `F` to
$\{\mathrm{Re}(s) > \theta\}$ of zero polynomial vertical growth order, then the partial sums
$S_N(\lambda, a, s)$ converge pointwise to $F(s)$ everywhere on $\{\mathrm{Re}(s) > \theta\}$. -/
theorem tendsto_genDirichletPartialSum_of_zeroOrder {lam : ℕ → ℝ} {a : ℕ → ℂ} {θ : ℝ}
    {F : ℂ → ℂ} (hadm : IsAdmissibleFreqSeq lam) (hbohr : SatisfiesBohrCondition lam)
    (hconv : genAbscissaConv lam a < ⊤) (hdiff : DifferentiableOn ℂ F {s : ℂ | θ < s.re})
    (heq : ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
      F s = genDirichletSum lam a s)
    (hgrow : ∀ θ₀ : ℝ, θ < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    {s : ℂ} (hs : θ < s.re) :
    Filter.Tendsto (genDirichletPartialSum lam a s) Filter.atTop (nhds (F s)) := by
  obtain ⟨c₁, c₂, σ_a, hbohrW, hθ_lt, habs, heq'⟩ :=
    exists_bohr_abs_params hadm hbohr hconv heq
  have hc₂ : 0 < c₂ := ((satisfiesBohrConditionWith_def lam c₁ c₂).mp hbohrW).2.1
  let η : ℝ := min 1 ((s.re - θ) / 3)
  have hη : 0 < η := lt_min zero_lt_one (by linarith)
  have hs_re : θ + 2 * η ≤ s.re := by linarith [min_le_right 1 ((s.re - θ) / 3)]
  let α : ℝ := min 1 (η / (8 * c₂))
  have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
  have hα_small : 2 * c₂ * α ≤ η / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [hc₂.ne']; ring)
  obtain ⟨C, hC_pos, hF_grow⟩ := hgrow (s.re - η) (by linarith) α hα_pos
  let M : ℝ := C * (1 + |s.im|) ^ α
  obtain ⟨C_err, _, hmaster⟩ := exists_norm_partialSum_succ_sub_le hadm hbohrW habs hθ_lt
    hη (min_le_left _ _) hα_pos.le (min_le_left _ _) hα_small (by positivity : 0 ≤ M) hdiff heq'
  have hF_bd : ∀ σ : ℝ, -η ≤ σ → ∀ t : ℝ,
      ‖F (s + ((σ : ℂ) + (t : ℂ) * I))‖ ≤ M * (1 + |t|) ^ α := fun σ hσ t ↦ by
    rw [show s + ((σ : ℂ) + (t : ℂ) * I) =
        ((s.re + σ : ℝ) : ℂ) + ((s.im + t : ℝ) : ℂ) * I by apply Complex.ext <;> simp]
    have h1 : 1 + |s.im + t| ≤ (1 + |s.im|) * (1 + |t|) := by
      linarith [abs_add_le s.im t, mul_nonneg (abs_nonneg s.im) (abs_nonneg t)]
    exact (hF_grow (s.re + σ) (by linarith) (s.im + t)).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) h1 hα_pos.le) hC_pos.le).trans_eq
        (by simp only [M]; rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]))
  have hlim_exp : Filter.Tendsto
      (fun N : ℕ ↦ C_err * Real.exp (-(η / 2) * lam N)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_neg_atTop_atBot.comp hadm.tendsto_atTop).const_mul_atBot
        (half_pos hη))).const_mul C_err
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp
    (tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (hmaster s hs_re hF_bd) hlim_exp))

/-- Ordinary convergence of $\sum a_n e^{-\lambda_n s}$ on $\{\mathrm{Re}(s) > \theta\}$ under
Bohr's gap condition and zero-order vertical growth. -/
theorem genDirichletConverges_of_zeroOrder {lam : ℕ → ℝ} {a : ℕ → ℂ} {θ : ℝ}
    {F : ℂ → ℂ} (hadm : IsAdmissibleFreqSeq lam) (hbohr : SatisfiesBohrCondition lam)
    (hconv : genAbscissaConv lam a < ⊤) (hdiff : DifferentiableOn ℂ F {s : ℂ | θ < s.re})
    (heq : ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
      F s = genDirichletSum lam a s)
    (hgrow : ∀ θ₀ : ℝ, θ < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    {s : ℂ} (hs : θ < s.re) :
    GenDirichletConverges lam a s :=
  (genDirichletConverges_def lam a s).mpr
    ⟨F s, tendsto_genDirichletPartialSum_of_zeroOrder hadm hbohr hconv hdiff heq hgrow hs⟩

/-- Identification `genDirichletSum lam a s = F s` on $\{\mathrm{Re}(s) > \theta\}$ under Bohr's
gap condition and zero-order vertical growth. -/
theorem genDirichletSum_eq_of_zeroOrder {lam : ℕ → ℝ} {a : ℕ → ℂ} {θ : ℝ}
    {F : ℂ → ℂ} (hadm : IsAdmissibleFreqSeq lam) (hbohr : SatisfiesBohrCondition lam)
    (hconv : genAbscissaConv lam a < ⊤) (hdiff : DifferentiableOn ℂ F {s : ℂ | θ < s.re})
    (heq : ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
      F s = genDirichletSum lam a s)
    (hgrow : ∀ θ₀ : ℝ, θ < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    {s : ℂ} (hs : θ < s.re) :
    genDirichletSum lam a s = F s :=
  genDirichletSum_eq_of_tendsto
    (tendsto_genDirichletPartialSum_of_zeroOrder hadm hbohr hconv hdiff heq hgrow hs)

/-- Abscissa bound $\sigma_c(\lambda, a) \le \theta$ under Bohr's gap condition and zero-order
vertical growth. -/
theorem genAbscissaConv_le_of_zeroOrder {lam : ℕ → ℝ} {a : ℕ → ℂ} {θ : ℝ}
    {F : ℂ → ℂ} (hadm : IsAdmissibleFreqSeq lam) (hbohr : SatisfiesBohrCondition lam)
    (hconv : genAbscissaConv lam a < ⊤) (hdiff : DifferentiableOn ℂ F {s : ℂ | θ < s.re})
    (heq : ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
      F s = genDirichletSum lam a s)
    (hgrow : ∀ θ₀ : ℝ, θ < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α) :
    genAbscissaConv lam a ≤ (θ : EReal) :=
  genAbscissaConv_le_of_forall_lt fun _ hσ ↦
    genDirichletConverges_of_zeroOrder hadm hbohr hconv hdiff heq hgrow
      (by simpa using EReal.coe_lt_coe_iff.mp hσ)

/-- Locally uniform convergence on $\{\mathrm{Re}(s) > \theta\}$ under zero-order vertical
growth. -/
theorem tendstoLocallyUniformlyOn_genDirichletPartialSum_of_zeroOrder {lam : ℕ → ℝ}
    {a : ℕ → ℂ} {θ : ℝ} {F : ℂ → ℂ} (hadm : IsAdmissibleFreqSeq lam)
    (hbohr : SatisfiesBohrCondition lam) (hconv : genAbscissaConv lam a < ⊤)
    (hdiff : DifferentiableOn ℂ F {s : ℂ | θ < s.re})
    (heq : ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
      F s = genDirichletSum lam a s)
    (hgrow : ∀ θ₀ : ℝ, θ < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α) :
    TendstoLocallyUniformlyOn (fun N s ↦ genDirichletPartialSum lam a s N) F Filter.atTop
      {s : ℂ | θ < s.re} := by
  have hle := genAbscissaConv_le_of_zeroOrder hadm hbohr hconv hdiff heq hgrow
  have hsub : {s : ℂ | θ < s.re} ⊆ {s : ℂ | genAbscissaConv lam a < s.re} := fun _ hs ↦
    hle.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  exact ((tendstoLocallyUniformlyOn_genDirichletPartialSum hadm.monotone a).mono hsub).congr_right
    fun _ hs ↦ genDirichletSum_eq_of_zeroOrder hadm hbohr hconv hdiff heq hgrow hs

/-! ### 5. Bohr's Theorem and Logarithm Witness ( (ii)) -/

/-- **Bohr's uniform convergence theorem.**
Under Bohr's gap condition, if `genDirichletSum lam a` extends to a bounded holomorphic function
`F` on $\{\mathrm{Re}(s) > \theta\}$, then for every $\varepsilon > 0$ the partial sums converge
uniformly to `F` on $\{\mathrm{Re}(s) \ge \theta + \varepsilon\}$. -/
theorem tendstoUniformlyOn_genDirichletPartialSum_of_bddAbove {lam : ℕ → ℝ} {a : ℕ → ℂ}
    {θ : ℝ} {F : ℂ → ℂ} (hadm : IsAdmissibleFreqSeq lam) (hbohr : SatisfiesBohrCondition lam)
    (hconv : genAbscissaConv lam a < ⊤) (hdiff : DifferentiableOn ℂ F {s : ℂ | θ < s.re})
    (hbdd : BddAbove ((fun s ↦ ‖F s‖) '' {s : ℂ | θ < s.re}))
    (heq : ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
      F s = genDirichletSum lam a s)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun N s ↦ genDirichletPartialSum lam a s N) F Filter.atTop
      {s : ℂ | θ + ε ≤ s.re} := by
  obtain ⟨c₁, c₂, σ_a, hbohrW, hθ_lt, habs, heq'⟩ :=
    exists_bohr_abs_params hadm hbohr hconv heq
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  let η : ℝ := min 1 (ε / 2)
  have hη : 0 < η := lt_min zero_lt_one (half_pos hε)
  obtain ⟨C_err, _, hmaster⟩ := exists_norm_partialSum_succ_sub_le (α := 0) hadm hbohrW habs
    hθ_lt hη (min_le_left _ _) le_rfl zero_le_one (by linarith) (le_max_right M₀ 0) hdiff heq'
  have hlim_exp : Filter.Tendsto
      (fun N : ℕ ↦ C_err * Real.exp (-(η / 2) * lam N)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_neg_atTop_atBot.comp hadm.tendsto_atTop).const_mul_atBot
        (half_pos hη))).const_mul C_err
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim_exp) δ hδ
  refine Filter.eventually_atTop.mpr ⟨N₀ + 1, fun n hn s₀ hs₀ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_right_comm, dist_comm, dist_eq_norm]
  have hs₀_re : θ + 2 * η ≤ s₀.re := by
    have hs_mem : θ + ε ≤ s₀.re := hs₀
    linarith [min_le_right 1 (ε / 2)]
  have hF_bd : ∀ σ : ℝ, -η ≤ σ → ∀ t : ℝ,
      ‖F (s₀ + ((σ : ℂ) + (t : ℂ) * I))‖ ≤ M * (1 + |t|) ^ (0 : ℝ) := fun σ hσ t ↦ by
    rw [Real.rpow_zero, mul_one]
    have hmem : s₀ + ((σ : ℂ) + (t : ℂ) * I) ∈ {s : ℂ | θ < s.re} := by
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      linarith
    exact (hM₀ (Set.mem_image_of_mem _ hmem)).trans (le_max_left _ _)
  have hk_lt := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
  rw [dist_zero_right, Real.norm_of_nonneg
    (le_trans (norm_nonneg _) (hmaster s₀ hs₀_re hF_bd (N₀ + k)))] at hk_lt
  exact (hmaster s₀ hs₀_re hF_bd (N₀ + k)).trans_lt hk_lt

/-- Uniform convergence abscissa bound $\sigma_u(\lambda, a) \le \theta$ for bounded holomorphic
continuations under Bohr's gap condition. -/
theorem genAbscissaUniform_le_of_bddAbove {lam : ℕ → ℝ} {a : ℕ → ℂ} {θ : ℝ} {F : ℂ → ℂ}
    (hadm : IsAdmissibleFreqSeq lam) (hbohr : SatisfiesBohrCondition lam)
    (hconv : genAbscissaConv lam a < ⊤) (hdiff : DifferentiableOn ℂ F {s : ℂ | θ < s.re})
    (hbdd : BddAbove ((fun s ↦ ‖F s‖) '' {s : ℂ | θ < s.re}))
    (heq : ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
      F s = genDirichletSum lam a s) :
    genAbscissaUniform lam a ≤ (θ : EReal) :=
  genAbscissaUniform_le_of_forall_lt fun θ' hθ' ↦
    (genDirichletUniformConvergesOn_def lam a _).mpr
      ⟨F, by
        simpa [add_sub_cancel] using
          tendstoUniformlyOn_genDirichletPartialSum_of_bddAbove hadm hbohr hconv hdiff hbdd heq
            (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hθ'))⟩

/-- **Bohr's theorem.**
Every admissible frequency sequence satisfying Bohr's gap condition satisfies the Bohr uniform
convergence property `PaperLib.Beurling.HasBohrProperty`. -/
theorem SatisfiesBohrCondition.hasBohrProperty {lam : ℕ → ℝ}
    (hadm : IsAdmissibleFreqSeq lam) (hbohr : SatisfiesBohrCondition lam) :
    HasBohrProperty lam := by
  rw [hasBohrProperty_def]
  rintro a θ hconv ⟨F, hdiff, hbdd, heq⟩
  exact genAbscissaUniform_le_of_bddAbove hadm hbohr hconv hdiff hbdd heq

/-- **Ordinary-logarithm witness for Bohr's theorem.**
The classical Dirichlet frequency sequence $\lambda_n = \log(n + 1)$ satisfies
`PaperLib.Beurling.HasBohrProperty`. -/
theorem hasBohrProperty_log_add_one :
    HasBohrProperty (fun n : ℕ ↦ Real.log (n + 1)) :=
  satisfiesBohrCondition_log_add_one.hasBohrProperty isAdmissibleFreqSeq_log_add_one

end PaperLib.Beurling
