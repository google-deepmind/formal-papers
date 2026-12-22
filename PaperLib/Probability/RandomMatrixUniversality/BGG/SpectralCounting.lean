module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Counting Function via Exact 1D `arctan` Rectangle Identity

Establishes the deterministic spectral CDF comparison bound
`abs_cdf_spectralMeasure_sub_semicircle_le` from an optimal averaged local law using only
elementary 1D calculus (`arctan` Cauchy–Riemann rectangle identity and Poisson kernel smoothing).

## Main declarations

* `intervalIntegral_resolventTransform_im_eq`, `intervalIntegral_resolventTransform_re_eq`,
  `resolventTransform_rectangle_identity`: exact 1D `arctan` Cauchy–Riemann rectangle identity for
  the Stieltjes transform of any probability measure `μ`.
* `abs_cdf_spectralMeasure_sub_semicircle_le`: deterministic empirical CDF vs. semicircle CDF bound
  from the averaged optimal local law and spectral confinement `|λ_k| ≤ 3`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Matrix NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Exact 1D `arctan` Cauchy–Riemann rectangle identity -/

private lemma hasDerivAt_arctan_sub_div_x (t : ℝ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.arctan ((u - t) / y)) (y / ((t - x) ^ 2 + y ^ 2)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (u - t) / y) (1 / y) x :=
    ((hasDerivAt_id x).sub_const t).div_const y
  have h2 := (Real.hasDerivAt_arctan ((x - t) / y)).comp x h1
  refine h2.congr_deriv ?_
  have hden : (t - x) ^ 2 + y ^ 2 ≠ 0 := by positivity
  field_simp [hy.ne', hden]
  ring

private lemma hasDerivAt_arctan_sub_div_y (t x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun v : ℝ ↦ Real.arctan ((x - t) / v)) ((t - x) / ((t - x) ^ 2 + y ^ 2)) y := by
  have h1 : HasDerivAt (fun v : ℝ ↦ (x - t) / v) (-(x - t) / y ^ 2) y := by
    have hmul : HasDerivAt (fun v : ℝ ↦ (x - t) * v⁻¹) ((x - t) * -(y ^ 2)⁻¹) y :=
      (hasDerivAt_inv hy.ne').const_mul (x - t)
    have heq : (fun v : ℝ ↦ (x - t) * v⁻¹) = (fun v : ℝ ↦ (x - t) / v) := by
      ext v; rw [div_eq_mul_inv]
    rw [heq] at hmul
    exact hmul.congr_deriv (by ring)
  have h2 := (Real.hasDerivAt_arctan ((x - t) / y)).comp y h1
  refine h2.congr_deriv ?_
  have hden : (t - x) ^ 2 + y ^ 2 ≠ 0 := by positivity
  field_simp [hy.ne', hden]
  ring

private lemma intervalIntegral_im_kernel (t a b : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ x in a..b, y / ((t - x) ^ 2 + y ^ 2) =
      Real.arctan ((b - t) / y) - Real.arctan ((a - t) / y) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_arctan_sub_div_x t hy x) ?_
  refine Continuous.intervalIntegrable ?_ a b
  exact continuous_const.div
    (((continuous_const.sub continuous_id).pow 2).add continuous_const)
    fun x ↦ by positivity

private lemma intervalIntegral_re_kernel (t x : ℝ) {η₀ η₁ : ℝ} (hη₀ : 0 < η₀) (hη : η₀ ≤ η₁) :
    ∫ y in η₀..η₁, (t - x) / ((t - x) ^ 2 + y ^ 2) =
      Real.arctan ((x - t) / η₁) - Real.arctan ((x - t) / η₀) := by
  have hmem_pos : ∀ y ∈ uIcc η₀ η₁, 0 < y := fun y hy ↦ by
    rw [uIcc_of_le hη] at hy; linarith [hy.1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ hasDerivAt_arctan_sub_div_y t x (hmem_pos y hy)) ?_
  refine ContinuousOn.intervalIntegrable ?_
  exact continuousOn_const.div
    ((continuousOn_const.add (continuousOn_id.pow 2)))
    fun y hy ↦ by have := hmem_pos y hy; positivity

private lemma inv_sub_ofReal_add_im_re (t x y : ℝ) :
    (((t : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).re = (t - x) / ((t - x) ^ 2 + y ^ 2) := by
  have hsub : (t : ℂ) - ((x : ℂ) + (y : ℂ) * I) = ((t - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hsub, Complex.inv_re, Complex.normSq_add_mul_I]
  simp

private lemma inv_sub_ofReal_add_im_im (t x y : ℝ) :
    (((t : ℂ) - ((x : ℂ) + (y : ℂ) * I))⁻¹).im = y / ((t - x) ^ 2 + y ^ 2) := by
  have hsub : (t : ℂ) - ((x : ℂ) + (y : ℂ) * I) = ((t - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hsub, Complex.inv_im, Complex.normSq_add_mul_I]
  simp

private lemma resolventTransform_re_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).re =
      ∫ t, (t - x) / ((t - x) ^ 2 + y ^ 2) ∂μ := by
  have hz : (((x : ℂ) + (y : ℂ) * I)).im ≠ 0 := by simp [hy.ne']
  rw [resolventTransform_apply, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_resolvent_of_im_ne_zero (μ := μ) hz)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, resolvent, Ring.inverse_eq_inv']
  exact inv_sub_ofReal_add_im_re t x y

private lemma resolventTransform_im_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).im =
      ∫ t, y / ((t - x) ^ 2 + y ^ 2) ∂μ := by
  have hz : (((x : ℂ) + (y : ℂ) * I)).im ≠ 0 := by simp [hy.ne']
  rw [resolventTransform_apply, ← Complex.imCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_resolvent_of_im_ne_zero (μ := μ) hz)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.imCLM_apply, resolvent, Ring.inverse_eq_inv']
  exact inv_sub_ofReal_add_im_im t x y

/-- Integrating `Im m_μ(x + i y)` over `x ∈ [a, b]` gives the `arctan` Poisson kernel integral
against `μ`. -/
theorem intervalIntegral_resolventTransform_im_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b y : ℝ} (hab : a ≤ b) (hy : 0 < y) :
    ∫ x in a..b, (resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).im =
      ∫ t, (Real.arctan ((b - t) / y) - Real.arctan ((a - t) / y)) ∂μ := by
  simp_rw [resolventTransform_im_eq_integral μ _ hy]
  rw [intervalIntegral.integral_of_le hab]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ y / ((p.2 - p.1) ^ 2 + y ^ 2)) :=
    continuous_const.div
      (((continuous_snd.sub continuous_fst).pow 2).add continuous_const)
      fun p ↦ by positivity
  have hbd : ∀ p : ℝ × ℝ, ‖y / ((p.2 - p.1) ^ 2 + y ^ 2)‖ ≤ y⁻¹ := fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hden : y ^ 2 ≤ (p.2 - p.1) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (p.2 - p.1)]
    calc y / ((p.2 - p.1) ^ 2 + y ^ 2) ≤ y / y ^ 2 :=
          div_le_div_of_nonneg_left hy.le (sq_pos_of_pos hy) hden
      _ = y⁻¹ := by field_simp [hy.ne']
  have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint : Integrable (Function.uncurry fun x t : ℝ ↦ y / ((t - x) ^ 2 + y ^ 2))
      ((volume.restrict (Ioc a b)).prod μ) :=
    Integrable.of_bound hcont.aestronglyMeasurable y⁻¹ (.of_forall hbd)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_im_kernel t a b hy

/-- Integrating `Re m_μ(x + i y)` over `y ∈ [η₀, η₁]` gives the vertical `arctan` difference
integral against `μ`. -/
theorem intervalIntegral_resolventTransform_re_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) {η₀ η₁ : ℝ} (hη₀ : 0 < η₀) (hη : η₀ ≤ η₁) :
    ∫ y in η₀..η₁, (resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).re =
      ∫ t, (Real.arctan ((x - t) / η₁) - Real.arctan ((x - t) / η₀)) ∂μ := by
  have hcongr : EqOn (fun y : ℝ ↦ (resolventTransform μ ((x : ℂ) + (y : ℂ) * I)).re)
      (fun y : ℝ ↦ ∫ t, (t - x) / ((t - x) ^ 2 + y ^ 2) ∂μ) (uIoc η₀ η₁) := fun y hy ↦ by
    rw [uIoc_of_le hη] at hy
    exact resolventTransform_re_eq_integral μ x (lt_trans hη₀ hy.1)
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ hcongr hy),
    intervalIntegral.integral_of_le hη]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (p.2 - x) / ((p.2 - x) ^ 2 + p.1 ^ 2)) :=
    (measurable_snd.sub measurable_const).div
      (((measurable_snd.sub measurable_const).pow_const 2).add (measurable_fst.pow_const 2))
  have hfin : IsFiniteMeasure (volume.restrict (Ioc η₀ η₁)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hbd : ∀ᵐ p ∂((volume.restrict (Ioc η₀ η₁)).prod μ),
      ‖(p.2 - x) / ((p.2 - x) ^ 2 + p.1 ^ 2)‖ ≤ η₀⁻¹ := by
    have hfst : ∀ᵐ y ∂(volume.restrict (Ioc η₀ η₁)), y ∈ Ioc η₀ η₁ :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfst] with p hp
    have hy : 0 < p.1 := lt_trans hη₀ hp.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (p.2 - x) ^ 2 + p.1 ^ 2)]
    have h2 : 2 * |p.2 - x| * p.1 ≤ (p.2 - x) ^ 2 + p.1 ^ 2 := by
      have hsq : 0 ≤ (|p.2 - x| - p.1) ^ 2 := sq_nonneg _
      have habs : |p.2 - x| ^ 2 = (p.2 - x) ^ 2 := sq_abs _
      nlinarith
    have h1 : |p.2 - x| / ((p.2 - x) ^ 2 + p.1 ^ 2) ≤ p.1⁻¹ := by
      rw [div_le_iff₀ (by positivity : 0 < (p.2 - x) ^ 2 + p.1 ^ 2),
        mul_comm p.1⁻¹, ← div_eq_mul_inv, le_div_iff₀ hy]
      nlinarith [abs_nonneg (p.2 - x)]
    exact h1.trans (inv_anti₀ hη₀ hp.1.le)
  have hint : Integrable (Function.uncurry fun y t : ℝ ↦ (t - x) / ((t - x) ^ 2 + y ^ 2))
      ((volume.restrict (Ioc η₀ η₁)).prod μ) :=
    Integrable.of_bound hmeas.aestronglyMeasurable η₀⁻¹ hbd
  rw [integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le hη]
  exact intervalIntegral_re_kernel t x hη₀ hη

/-- **Exact 1D `arctan` Cauchy–Riemann rectangle identity** for the Stieltjes transform of any
probability measure `μ` on `[a, b] × [η₀, η₁]`. -/
theorem resolventTransform_rectangle_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b η₀ η₁ : ℝ} (hab : a ≤ b) (hη₀ : 0 < η₀) (hη : η₀ ≤ η₁) :
    ∫ x in a..b, (resolventTransform μ ((x : ℂ) + (η₀ : ℂ) * I)).im =
      (∫ x in a..b, (resolventTransform μ ((x : ℂ) + (η₁ : ℂ) * I)).im) -
      (∫ y in η₀..η₁, (resolventTransform μ ((b : ℂ) + (y : ℂ) * I)).re) +
      (∫ y in η₀..η₁, (resolventTransform μ ((a : ℂ) + (y : ℂ) * I)).re) := by
  have hη₁ : 0 < η₁ := lt_of_lt_of_le hη₀ hη
  rw [intervalIntegral_resolventTransform_im_eq μ hab hη₀,
    intervalIntegral_resolventTransform_im_eq μ hab hη₁,
    intervalIntegral_resolventTransform_re_eq μ b hη₀ hη,
    intervalIntegral_resolventTransform_re_eq μ a hη₀ hη]
  have hint_atan (c y : ℝ) : Integrable (fun t : ℝ ↦ Real.arctan ((c - t) / y)) μ :=
    Integrable.of_bound (by fun_prop) (Real.pi / 2) (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  have h1 : Integrable
      (fun t : ℝ ↦ Real.arctan ((b - t) / η₁) - Real.arctan ((a - t) / η₁)) μ :=
    (hint_atan b η₁).sub (hint_atan a η₁)
  have h2 : Integrable
      (fun t : ℝ ↦ Real.arctan ((b - t) / η₁) - Real.arctan ((b - t) / η₀)) μ :=
    (hint_atan b η₁).sub (hint_atan b η₀)
  have h3 : Integrable
      (fun t : ℝ ↦ Real.arctan ((a - t) / η₁) - Real.arctan ((a - t) / η₀)) μ :=
    (hint_atan a η₁).sub (hint_atan a η₀)
  have h12 : Integrable
      (fun t : ℝ ↦ (Real.arctan ((b - t) / η₁) - Real.arctan ((a - t) / η₁)) -
        (Real.arctan ((b - t) / η₁) - Real.arctan ((b - t) / η₀))) μ := h1.sub h2
  rw [← integral_sub h1 h2, ← integral_add h12 h3]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  ring

/-! ### Elementary Poisson kernel smoothing and deterministic CDF bound -/

private lemma arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) u,
      HasDerivAt (fun t ↦ Real.arctan t - t) (1 / (1 + x ^ 2) - 1) x := fun x _ ↦
    (Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)
  have hanti : AntitoneOn (fun t ↦ Real.arctan t - t) (Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
      (Real.continuous_arctan.sub continuous_id).continuousOn
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [(hderiv x (interior_subset hx)).deriv]
    have h1 : 1 / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
    linarith
  have hle := hanti (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  simp only [Real.arctan_zero, sub_zero] at hle
  linarith

private lemma pi_div_two_sub_arctan_le {u η : ℝ} (hu : 0 ≤ u) (hη : 0 < η) :
    (Real.pi / 2 - Real.arctan (u / η)) / Real.pi ≤ η / (u + η) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_cases h : u ≤ η
  · have h1 : (Real.pi / 2 - Real.arctan (u / η)) / Real.pi ≤ 1 / 2 := by
      have hnn : 0 ≤ Real.arctan (u / η) := Real.arctan_nonneg.mpr (div_nonneg hu hη.le)
      rw [div_le_iff₀ hpi]; linarith
    have h2 : (1 / 2 : ℝ) ≤ η / (u + η) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact h1.trans h2
  · push Not at h
    have hu_pos : 0 < u := lt_trans hη h
    have hinv : Real.pi / 2 - Real.arctan (u / η) = Real.arctan (η / u) := by
      have h1 := Real.arctan_inv_of_pos (div_pos hu_pos hη)
      rw [inv_div] at h1; exact h1.symm
    rw [hinv]
    have hle1 : Real.arctan (η / u) ≤ η / u := arctan_le_self_of_nonneg (div_nonneg hη.le hu_pos.le)
    have hle2 : (η / u) / Real.pi ≤ η / (u + η) := by
      rw [div_div, div_le_div_iff₀ (mul_pos hu_pos hpi) (by linarith)]
      have h1 : u + η ≤ 2 * u := by linarith
      have h2 : 2 * u ≤ u * Real.pi := by nlinarith
      nlinarith
    exact (div_le_div_of_nonneg_right hle1 hpi.le).trans hle2

private lemma abs_indicator_Iic_sub_smoothed_le {η : ℝ} (hη : 0 < η) (E t : ℝ) :
    |(Iic E).indicator (1 : ℝ → ℝ) t -
        (Real.arctan ((E - t) / η) + Real.pi / 2) / Real.pi| ≤
      η / (|t - E| + η) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases ht : t ≤ E
  · have h1 : (Iic E).indicator (1 : ℝ → ℝ) t = 1 := Set.indicator_of_mem ht _
    rw [h1]
    have heq : 1 - (Real.arctan ((E - t) / η) + Real.pi / 2) / Real.pi =
        (Real.pi / 2 - Real.arctan ((E - t) / η)) / Real.pi := by
      field_simp [hpi.ne']; ring
    rw [heq, abs_of_nonneg (div_nonneg (by linarith [Real.arctan_lt_pi_div_two ((E - t) / η)])
      hpi.le), show |t - E| = E - t by rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
    exact pi_div_two_sub_arctan_le (by linarith) hη
  · push Not at ht
    have h0 : (Iic E).indicator (1 : ℝ → ℝ) t = 0 := Set.indicator_of_notMem (not_le.mpr ht) _
    rw [h0, zero_sub, abs_neg]
    have hneg : Real.arctan ((E - t) / η) = -Real.arctan ((t - E) / η) := by
      rw [show (E - t) / η = -((t - E) / η) by ring, Real.arctan_neg]
    rw [hneg, show (-Real.arctan ((t - E) / η) + Real.pi / 2) / Real.pi =
        (Real.pi / 2 - Real.arctan ((t - E) / η)) / Real.pi by ring,
      abs_of_nonneg (div_nonneg (by linarith [Real.arctan_lt_pi_div_two ((t - E) / η)]) hpi.le),
      abs_of_pos (by linarith)]
    exact pi_div_two_sub_arctan_le (by linarith) hη

private lemma abs_smoothed_sub_poisson_le {η t : ℝ} (hη : 0 < η) (ht : -3 ≤ t) (E : ℝ) :
    |(Real.arctan ((E - t) / η) + Real.pi / 2) / Real.pi -
        (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η)) / Real.pi| ≤
      η / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < t + 4 := by linarith
  have hneg : Real.arctan ((-4 - t) / η) = -Real.arctan ((t + 4) / η) := by
    rw [show (-4 - t) / η = -((t + 4) / η) by ring, Real.arctan_neg]
  have heq : (Real.arctan ((E - t) / η) + Real.pi / 2) / Real.pi -
      (Real.arctan ((E - t) / η) - Real.arctan ((-4 - t) / η)) / Real.pi =
      (Real.pi / 2 - Real.arctan ((t + 4) / η)) / Real.pi := by
    rw [hneg]; ring
  rw [heq]
  have hinv : Real.pi / 2 - Real.arctan ((t + 4) / η) = Real.arctan (η / (t + 4)) := by
    have h1 := Real.arctan_inv_of_pos (div_pos hpos hη)
    rw [inv_div] at h1; exact h1.symm
  rw [hinv, abs_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr (div_nonneg hη.le hpos.le)) hpi.le)]
  refine div_le_div_of_nonneg_right ?_ hpi.le
  calc Real.arctan (η / (t + 4)) ≤ η / (t + 4) :=
        arctan_le_self_of_nonneg (div_nonneg hη.le hpos.le)
    _ ≤ η := div_le_self hη.le (by linarith)

private lemma div_add_le_five_mul_intervalIntegral {u η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hu : 0 ≤ u) (hu6 : u ≤ 6) :
    η / (u + η) ≤ 5 * η * ∫ y in η..12, (u ^ 2 + y ^ 2)⁻¹ := by
  set r : ℝ := max u η
  have hr_pos : 0 < r := lt_of_lt_of_le hη (le_max_right _ _)
  have hr_ge : η ≤ r := le_max_right _ _
  have hr_u : u ≤ r := le_max_left _ _
  have hr_le6 : r ≤ 6 := max_le hu6 (by linarith)
  have h2r_le12 : 2 * r ≤ 12 := by linarith
  have hcont : ContinuousOn (fun y : ℝ ↦ (u ^ 2 + y ^ 2)⁻¹) (Icc η 12) :=
    (continuousOn_const.add (continuousOn_id.pow 2)).inv₀ fun y hy ↦ by
      have hy_pos : 0 < y := lt_of_lt_of_le hη hy.1
      exact (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hy_pos)).ne'
  have hint_full : IntervalIntegrable (fun y : ℝ ↦ (u ^ 2 + y ^ 2)⁻¹) volume η 12 :=
    (hcont.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have hint_1 : IntervalIntegrable (fun y : ℝ ↦ (u ^ 2 + y ^ 2)⁻¹) volume η r :=
    hint_full.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨hr_ge, by linarith⟩))
  have hint_2 : IntervalIntegrable (fun y : ℝ ↦ (u ^ 2 + y ^ 2)⁻¹) volume r (2 * r) :=
    hint_full.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨hr_ge, by linarith⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, h2r_le12⟩))
  have hint_3 : IntervalIntegrable (fun y : ℝ ↦ (u ^ 2 + y ^ 2)⁻¹) volume (2 * r) 12 :=
    hint_full.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, h2r_le12⟩)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
  have hnn1 : 0 ≤ ∫ y in η..r, (u ^ 2 + y ^ 2)⁻¹ :=
    intervalIntegral.integral_nonneg hr_ge fun y _ ↦ inv_nonneg.mpr (by positivity)
  have hnn3 : 0 ≤ ∫ y in (2 * r)..12, (u ^ 2 + y ^ 2)⁻¹ :=
    intervalIntegral.integral_nonneg h2r_le12 fun y _ ↦ inv_nonneg.mpr (by positivity)
  have hmid : (5 * r)⁻¹ ≤ ∫ y in r..(2 * r), (u ^ 2 + y ^ 2)⁻¹ := by
    have hconst : ∫ _y in r..(2 * r), (5 * r ^ 2)⁻¹ = (5 * r)⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp [hr_pos.ne']; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_2
      fun y hy ↦ ?_
    have hy_pos : 0 < y := lt_of_lt_of_le hr_pos hy.1
    refine inv_anti₀ (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hy_pos)) ?_
    have h1 : u ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) hr_u
    have h2 : y ^ 2 ≤ (2 * r) ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
    nlinarith
  have hsplit : ∫ y in η..12, (u ^ 2 + y ^ 2)⁻¹ =
      (∫ y in η..r, (u ^ 2 + y ^ 2)⁻¹) +
      (∫ y in r..(2 * r), (u ^ 2 + y ^ 2)⁻¹) +
      (∫ y in (2 * r)..12, (u ^ 2 + y ^ 2)⁻¹) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2,
      intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3]
  have hge : (5 * r)⁻¹ ≤ ∫ y in η..12, (u ^ 2 + y ^ 2)⁻¹ := by linarith
  have hr_le_sum : r ≤ u + η := max_le (by linarith) (by linarith)
  calc η / (u + η) ≤ η / r := div_le_div_of_nonneg_left hη.le hr_pos hr_le_sum
    _ = 5 * η * (5 * r)⁻¹ := by field_simp [hr_pos.ne']
    _ ≤ 5 * η * ∫ y in η..12, (u ^ 2 + y ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hge (by positivity)

private lemma integral_div_add_le_of_ae_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ t ∂μ, t ∈ Icc (-3 : ℝ) 3) {E η : ℝ} (hE : E ∈ Icc (-3 : ℝ) 3)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∫ t, η / (|t - E| + η) ∂μ ≤
      5 * η * ∫ y in η..12, (resolventTransform μ ((E : ℂ) + (y : ℂ) * I)).im / y := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc η 12)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ((p.2 - E) ^ 2 + p.1 ^ 2)⁻¹) :=
    (((measurable_snd.sub measurable_const).pow_const 2).add (measurable_fst.pow_const 2)).inv
  have hbd : ∀ᵐ p ∂((volume.restrict (Ioc η 12)).prod μ),
      ‖((p.2 - E) ^ 2 + p.1 ^ 2)⁻¹‖ ≤ (η ^ 2)⁻¹ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    have hy : 0 < p.1 := lt_trans hη hp.1
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_anti₀ (sq_pos_of_pos hη) (by nlinarith [sq_nonneg (p.2 - E), hp.1])
  have hint_prod : Integrable (Function.uncurry fun y t : ℝ ↦ ((t - E) ^ 2 + y ^ 2)⁻¹)
      ((volume.restrict (Ioc η 12)).prod μ) :=
    Integrable.of_bound hmeas.aestronglyMeasurable (η ^ 2)⁻¹ hbd
  have hswap : ∫ t, (∫ y in η..12, ((t - E) ^ 2 + y ^ 2)⁻¹) ∂μ =
      ∫ y in η..12, (resolventTransform μ ((E : ℂ) + (y : ℂ) * I)).im / y := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : η ≤ 12)]
    rw [← integral_integral_swap hint_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hy_pos : 0 < y := lt_trans hη hy.1
    rw [resolventTransform_im_eq_integral μ E hy_pos, ← integral_div]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    field_simp [hy_pos.ne']
  have hcont_lhs : Continuous (fun t : ℝ ↦ η / (|t - E| + η)) :=
    continuous_const.div (((continuous_id.sub continuous_const).abs).add continuous_const)
      fun t ↦ (add_pos_of_nonneg_of_pos (abs_nonneg _) hη).ne'
  have hint_lhs : Integrable (fun t : ℝ ↦ η / (|t - E| + η)) μ :=
    Integrable.of_bound hcont_lhs.aestronglyMeasurable 1 (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity),
        div_le_one (by linarith [abs_nonneg (t - E)])]
      linarith [abs_nonneg (t - E)])
  have hint_rhs : Integrable (fun t : ℝ ↦ 5 * η * ∫ y in η..12, ((t - E) ^ 2 + y ^ 2)⁻¹) μ := by
    have h1 : Integrable (fun t : ℝ ↦ ∫ y in Ioc η 12, ((t - E) ^ 2 + y ^ 2)⁻¹) μ :=
      hint_prod.integral_prod_right
    simp_rw [intervalIntegral.integral_of_le (by linarith : η ≤ 12)]
    exact h1.const_mul (5 * η)
  calc ∫ t, η / (|t - E| + η) ∂μ
      ≤ ∫ t, (5 * η * ∫ y in η..12, ((t - E) ^ 2 + y ^ 2)⁻¹) ∂μ := by
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [hsupp] with t ht
        have hu6 : |t - E| ≤ 6 := abs_le.mpr ⟨by linarith [ht.1, hE.2], by linarith [ht.2, hE.1]⟩
        have h := div_add_le_five_mul_intervalIntegral hη hη1 (abs_nonneg (t - E)) hu6
        simpa only [sq_abs] using h
    _ = 5 * η * ∫ t, (∫ y in η..12, ((t - E) ^ 2 + y ^ 2)⁻¹) ∂μ := integral_const_mul _ _
    _ = 5 * η * ∫ y in η..12, (resolventTransform μ ((E : ℂ) + (y : ℂ) * I)).im / y := by
        rw [hswap]

private lemma continuousOn_resolventTransform_horiz (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ resolventTransform μ ((x : ℂ) + (y : ℂ) * I)) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  refine ⟨ε * y ^ 2, by positivity, fun x hx ↦ ?_⟩
  have hlip := norm_resolventTransform_sub_le (μ := μ)
    (z := (x : ℂ) + (y : ℂ) * I) (w := (x₀ : ℂ) + (y : ℂ) * I)
    (by simp [hy.ne']) (by simp [hy.ne'])
  rw [probReal_univ, mul_one] at hlip
  have hzd : ‖((x : ℂ) + (y : ℂ) * I) - ((x₀ : ℂ) + (y : ℂ) * I)‖ = |x - x₀| := by
    rw [show ((x : ℂ) + (y : ℂ) * I) - ((x₀ : ℂ) + (y : ℂ) * I) = ((x - x₀ : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  rw [dist_eq_norm]
  refine hlip.trans_lt ?_
  rw [hzd]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add, abs_of_pos hy]
  rw [div_lt_iff₀ (by positivity)]
  rw [Real.dist_eq] at hx
  nlinarith

private lemma continuousOn_resolventTransform_vert (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) :
    ContinuousOn (fun y : ℝ ↦ resolventTransform μ ((x : ℂ) + (y : ℂ) * I)) (Ioi (0 : ℝ)) := by
  intro y₀ hy₀
  have hy₀_pos : 0 < y₀ := hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (y₀ / 2) (ε * (y₀ ^ 2 / 2)), by positivity, fun y hy hdist ↦ ?_⟩
  have hy_pos : 0 < y := hy
  have hy_lo : y₀ / 2 < y := by
    have h1 : |y - y₀| < y₀ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
    linarith [(abs_lt.mp h1).1]
  have hlip := norm_resolventTransform_sub_le (μ := μ)
    (z := (x : ℂ) + (y : ℂ) * I) (w := (x : ℂ) + (y₀ : ℂ) * I)
    (by simp [hy_pos.ne']) (by simp [hy₀_pos.ne'])
  rw [probReal_univ, mul_one] at hlip
  have hzd : ‖((x : ℂ) + (y : ℂ) * I) - ((x : ℂ) + (y₀ : ℂ) * I)‖ = |y - y₀| := by
    rw [show ((x : ℂ) + (y : ℂ) * I) - ((x : ℂ) + (y₀ : ℂ) * I) = ((y - y₀ : ℝ) : ℂ) * I by
      push_cast; ring, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [dist_eq_norm]
  refine hlip.trans_lt ?_
  rw [hzd]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add, abs_of_pos hy_pos, abs_of_pos hy₀_pos]
  have h2 : |y - y₀| < ε * (y₀ ^ 2 / 2) := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [div_lt_iff₀ (mul_pos hy_pos hy₀_pos)]
  calc |y - y₀| < ε * (y₀ ^ 2 / 2) := h2
    _ = ε * ((y₀ / 2) * y₀) := by ring
    _ ≤ ε * (y * y₀) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hy_lo.le hy₀_pos.le) hε.le

private lemma ae_mem_Icc_spectralMeasure_of_abs_le {N : ℕ} [Nonempty (Fin N)]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {R : ℝ}
    (hbd : ∀ k : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ k| ≤ R) :
    ∀ᵐ t ∂(A.spectralMeasure hA : Measure ℝ), t ∈ Icc (-R) R := by
  rw [ae_iff]
  have hmeas : MeasurableSet {t : ℝ | ¬ t ∈ Icc (-R) R} := measurableSet_Icc.compl
  rw [Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    empiricalMeasureOfFintype_apply hmeas]
  have hsum : ∑ k : Fin (Fintype.card (Fin N)),
      ({t : ℝ | ¬ t ∈ Icc (-R) R}).indicator (1 : ℝ → ℝ≥0∞) (hA.eigenvalues₀ k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : hA.eigenvalues₀ k ∈ Icc (-R) R := abs_le.mp (hbd k)
    exact Set.indicator_of_notMem (not_not.mpr hk) _
  rw [hsum, mul_zero]

private lemma intervalIntegral_inv_sq_le {η : ℝ} (hη : 0 < η) (hη12 : η ≤ 12) :
    ∫ y in η..12, (y ^ 2)⁻¹ ≤ η⁻¹ := by
  have hderiv : ∀ y ∈ uIcc η 12, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (y ^ 2)⁻¹ y := fun y hy ↦ by
    rw [uIcc_of_le hη12] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hη hy.1
    exact (hasDerivAt_inv hy_pos.ne').neg.congr_deriv (neg_neg _)
  have hint : IntervalIntegrable (fun y : ℝ ↦ (y ^ 2)⁻¹) volume η 12 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_id.pow 2).inv₀ fun y hy ↦ by
      rw [uIcc_of_le hη12] at hy
      exact (sq_pos_of_pos (lt_of_lt_of_le hη hy.1)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  linarith [inv_pos.mpr (by norm_num : (0 : ℝ) < 12)]

/-- **Deterministic empirical CDF bound from the optimal averaged local law**: if all eigenvalues
of Hermitian `A` lie in `[-3, 3]` and `‖m_N(z) - m_sc(z)‖ ≤ B / (N * z.im)` on
`[-5, 5] × [η₀, 12]`, then `|F_A(E) - F_sc(E)|` is bounded explicitly for every `E ∈ [-3, 3]`. -/
theorem abs_cdf_spectralMeasure_sub_semicircle_le {N : ℕ} [Nonempty (Fin N)] (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {η₀ B : ℝ} (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1) (hB : 0 ≤ B)
    (hspec : ∀ k : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ k| ≤ 3)
    (hlaw : ∀ z : ℂ, |z.re| ≤ 5 → η₀ ≤ z.im → z.im ≤ 12 →
      ‖(N : ℂ)⁻¹ * (∑ i : Fin N, (A - z • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z‖ ≤ B / ((N : ℝ) * z.im))
    {E : ℝ} (hE : E ∈ Icc (-3 : ℝ) 3) :
    |cdf (A.spectralMeasure hA : Measure ℝ) E - cdf (semicircleReal 0 1) E| ≤
      (7 + 2 * Real.log (1 / η₀)) * (B / (N : ℝ)) / Real.pi +
      2 * η₀ / Real.pi + 10 * η₀ * Real.log (12 / η₀) + 5 * B / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpi : 0 < Real.pi := Real.pi_pos
  set μA : Measure ℝ := (A.spectralMeasure hA : Measure ℝ)
  set μS : Measure ℝ := semicircleReal 0 1
  have hlaw_m : ∀ z : ℂ, |z.re| ≤ 5 → η₀ ≤ z.im → z.im ≤ 12 →
      ‖resolventTransform μA z - resolventTransform μS z‖ ≤ B / ((N : ℝ) * z.im) :=
    fun z hre hlo hhi ↦ by
      have hz_im : z.im ≠ 0 := (lt_of_lt_of_le hη₀ hlo).ne'
      have hres := Matrix.resolventTransform_spectralMeasure A hA
        (hA.notMem_spectrum_of_im_ne_zero (by simpa using hz_im))
      rw [hres, Matrix.normalizedResolventTrace_def, Fintype.card_fin]
      simpa [Matrix.trace, Matrix.diag] using hlaw z hre hlo hhi
  let f_ind : ℝ → ℝ := (Iic E).indicator (1 : ℝ → ℝ)
  let f_sm : ℝ → ℝ := fun t ↦ (Real.arctan ((E - t) / η₀) + Real.pi / 2) / Real.pi
  let f_po : ℝ → ℝ := fun t ↦
    (Real.arctan ((E - t) / η₀) - Real.arctan ((-4 - t) / η₀)) / Real.pi
  have hint_ind (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable f_ind μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hint_sm (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable f_sm μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpi, div_le_one hpi, abs_le]
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((E - t) / η₀)],
        by linarith [Real.arctan_lt_pi_div_two ((E - t) / η₀)]⟩)
  have hint_po (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable f_po μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpi, div_le_one hpi, abs_le]
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((E - t) / η₀),
          Real.arctan_lt_pi_div_two ((-4 - t) / η₀)],
        by linarith [Real.arctan_lt_pi_div_two ((E - t) / η₀),
          Real.neg_pi_div_two_lt_arctan ((-4 - t) / η₀)]⟩)
  have hcdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] : cdf μ E = ∫ t, f_ind t ∂μ := by
    rw [cdf_eq_real, integral_indicator_one measurableSet_Iic]
  have hrect : |∫ t, f_po t ∂μA - ∫ t, f_po t ∂μS| ≤
      (7 + 2 * Real.log (1 / η₀)) * (B / (N : ℝ)) / Real.pi := by
    have hpo_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
        ∫ t, f_po t ∂μ =
          (∫ x in (-4 : ℝ)..E, (resolventTransform μ ((x : ℂ) + (η₀ : ℂ) * I)).im) / Real.pi := by
      rw [intervalIntegral_resolventTransform_im_eq μ (by linarith [hE.1]) hη₀, ← integral_div]
    rw [hpo_eq μA, hpo_eq μS, ← sub_div, abs_div, abs_of_pos hpi]
    refine div_le_div_of_nonneg_right ?_ hpi.le
    rw [resolventTransform_rectangle_identity μA (by linarith [hE.1]) hη₀ hη₁,
      resolventTransform_rectangle_identity μS (by linarith [hE.1]) hη₀ hη₁]
    simp only [Complex.ofReal_one]
    have hcont_h (μ : Measure ℝ) [IsProbabilityMeasure μ] :
        IntervalIntegrable (fun x : ℝ ↦ (resolventTransform μ ((x : ℂ) + (1 : ℂ) * I)).im)
          volume (-4) E :=
      (Complex.continuous_im.comp
        (continuousOn_resolventTransform_horiz μ zero_lt_one)).intervalIntegrable _ _
    have hcont_v (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
        IntervalIntegrable (fun y : ℝ ↦ (resolventTransform μ ((c : ℂ) + (y : ℂ) * I)).re)
          volume η₀ 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (Complex.continuous_re.comp_continuousOn
        ((continuousOn_resolventTransform_vert μ c).mono ?_))
      intro y hy; rw [uIcc_of_le hη₁] at hy; exact lt_of_lt_of_le hη₀ hy.1
    have htop : |(∫ x in (-4 : ℝ)..E, (resolventTransform μA ((x : ℂ) + (1 : ℂ) * I)).im) -
        (∫ x in (-4 : ℝ)..E, (resolventTransform μS ((x : ℂ) + (1 : ℂ) * I)).im)| ≤
        7 * (B / (N : ℝ)) := by
      rw [← intervalIntegral.integral_sub (hcont_h μA) (hcont_h μS)]
      calc |∫ x in (-4 : ℝ)..E, ((resolventTransform μA ((x : ℂ) + (1 : ℂ) * I)).im -
              (resolventTransform μS ((x : ℂ) + (1 : ℂ) * I)).im)|
          ≤ ∫ x in (-4 : ℝ)..E, |((resolventTransform μA ((x : ℂ) + (1 : ℂ) * I)).im -
              (resolventTransform μS ((x : ℂ) + (1 : ℂ) * I)).im)| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith [hE.1])
        _ ≤ ∫ _x in (-4 : ℝ)..E, (B / (N : ℝ)) := by
            refine intervalIntegral.integral_mono_on (by linarith [hE.1])
              ((hcont_h μA).sub (hcont_h μS)).abs intervalIntegrable_const fun x hx ↦ ?_
            have hre : |((x : ℂ) + (1 : ℂ) * I).re| ≤ 5 := by
              simp only [add_re, ofReal_re, mul_re, one_re, I_re, mul_zero, one_im, I_im,
                mul_one, sub_zero, add_zero, abs_le]
              constructor <;> linarith [hx.1, hx.2, hE.2]
            have h1 := hlaw_m ((x : ℂ) + (1 : ℂ) * I) hre (by simpa using hη₁) (by norm_num)
            have h2 := Complex.abs_im_le_norm (resolventTransform μA ((x : ℂ) + (1 : ℂ) * I) -
              resolventTransform μS ((x : ℂ) + (1 : ℂ) * I))
            simp only [Complex.sub_im] at h2
            exact h2.trans (by simpa using h1)
        _ = (E - (-4)) * (B / (N : ℝ)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 7 * (B / (N : ℝ)) := mul_le_mul_of_nonneg_right (by linarith [hE.2]) (by positivity)
    have hside (c : ℝ) (hc : |c| ≤ 5) :
        |(∫ y in η₀..1, (resolventTransform μA ((c : ℂ) + (y : ℂ) * I)).re) -
          (∫ y in η₀..1, (resolventTransform μS ((c : ℂ) + (y : ℂ) * I)).re)| ≤
        Real.log (1 / η₀) * (B / (N : ℝ)) := by
      rw [← intervalIntegral.integral_sub (hcont_v μA c) (hcont_v μS c)]
      have hinv_int : IntervalIntegrable (fun y : ℝ ↦ (B / (N : ℝ)) * y⁻¹) volume η₀ 1 :=
        (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ by
          rw [uIcc_of_le hη₁] at hy; exact (lt_of_lt_of_le hη₀ hy.1).ne')).intervalIntegrable
      calc |∫ y in η₀..1, ((resolventTransform μA ((c : ℂ) + (y : ℂ) * I)).re -
              (resolventTransform μS ((c : ℂ) + (y : ℂ) * I)).re)|
          ≤ ∫ y in η₀..1, |((resolventTransform μA ((c : ℂ) + (y : ℂ) * I)).re -
              (resolventTransform μS ((c : ℂ) + (y : ℂ) * I)).re)| :=
            intervalIntegral.abs_integral_le_integral_abs hη₁
        _ ≤ ∫ y in η₀..1, (B / (N : ℝ)) * y⁻¹ := by
            refine intervalIntegral.integral_mono_on hη₁
              ((hcont_v μA c).sub (hcont_v μS c)).abs hinv_int fun y hy ↦ ?_
            have h1 := hlaw_m ((c : ℂ) + (y : ℂ) * I) (by simpa using hc) (by simpa using hy.1)
              (by simpa using hy.2.trans (by norm_num : (1 : ℝ) ≤ 12))
            have h2 := Complex.abs_re_le_norm (resolventTransform μA ((c : ℂ) + (y : ℂ) * I) -
              resolventTransform μS ((c : ℂ) + (y : ℂ) * I))
            simp only [Complex.sub_re] at h2
            refine h2.trans ?_
            simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
        _ = (B / (N : ℝ)) * ∫ y in η₀..1, y⁻¹ := intervalIntegral.integral_const_mul _ _
        _ = Real.log (1 / η₀) * (B / (N : ℝ)) := by
            rw [integral_inv_of_pos hη₀ zero_lt_one, mul_comm]
    have hE5 : |E| ≤ 5 := abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have h45 : |(-4 : ℝ)| ≤ 5 := by norm_num
    have hsplit : ((∫ x in (-4 : ℝ)..E, (resolventTransform μA ((x : ℂ) + (1 : ℂ) * I)).im) -
        (∫ y in η₀..1, (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).re) +
        (∫ y in η₀..1, (resolventTransform μA (((-4 : ℝ) : ℂ) + (y : ℂ) * I)).re)) -
        ((∫ x in (-4 : ℝ)..E, (resolventTransform μS ((x : ℂ) + (1 : ℂ) * I)).im) -
        (∫ y in η₀..1, (resolventTransform μS ((E : ℂ) + (y : ℂ) * I)).re) +
        (∫ y in η₀..1, (resolventTransform μS (((-4 : ℝ) : ℂ) + (y : ℂ) * I)).re)) =
        ((∫ x in (-4 : ℝ)..E, (resolventTransform μA ((x : ℂ) + (1 : ℂ) * I)).im) -
          (∫ x in (-4 : ℝ)..E, (resolventTransform μS ((x : ℂ) + (1 : ℂ) * I)).im)) -
        ((∫ y in η₀..1, (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).re) -
          (∫ y in η₀..1, (resolventTransform μS ((E : ℂ) + (y : ℂ) * I)).re)) +
        ((∫ y in η₀..1, (resolventTransform μA (((-4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
          (∫ y in η₀..1, (resolventTransform μS (((-4 : ℝ) : ℂ) + (y : ℂ) * I)).re)) := by ring
    rw [hsplit]
    have htri := (abs_add_le
      (((∫ x in (-4 : ℝ)..E, (resolventTransform μA ((x : ℂ) + (1 : ℂ) * I)).im) -
          (∫ x in (-4 : ℝ)..E, (resolventTransform μS ((x : ℂ) + (1 : ℂ) * I)).im)) -
        ((∫ y in η₀..1, (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).re) -
          (∫ y in η₀..1, (resolventTransform μS ((E : ℂ) + (y : ℂ) * I)).re)))
      ((∫ y in η₀..1, (resolventTransform μA (((-4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
        (∫ y in η₀..1, (resolventTransform μS (((-4 : ℝ) : ℂ) + (y : ℂ) * I)).re))).trans
      (add_le_add (abs_sub _ _) le_rfl)
    have h1 := hside E hE5
    have h2 := hside (-4) h45
    linarith
  have hsuppA : ∀ᵐ t ∂μA, t ∈ Icc (-3 : ℝ) 3 := ae_mem_Icc_spectralMeasure_of_abs_le hA hspec
  have hsuppS : ∀ᵐ t ∂μS, t ∈ Icc (-3 : ℝ) 3 := by
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with t ht
    simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpo_sm (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsupp : ∀ᵐ t ∂μ, t ∈ Icc (-3 : ℝ) 3) :
      |∫ t, f_sm t ∂μ - ∫ t, f_po t ∂μ| ≤ η₀ / Real.pi := by
    rw [← integral_sub (hint_sm μ) (hint_po μ)]
    calc |∫ t, (f_sm t - f_po t) ∂μ|
        ≤ ∫ t, |f_sm t - f_po t| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _t, (η₀ / Real.pi) ∂μ := by
          refine integral_mono_ae ((hint_sm μ).sub (hint_po μ)).abs (integrable_const _) ?_
          filter_upwards [hsupp] with t ht
          exact abs_smoothed_sub_poisson_le hη₀ ht.1 E
      _ = η₀ / Real.pi := by simp
  have hind_sm (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsupp : ∀ᵐ t ∂μ, t ∈ Icc (-3 : ℝ) 3) :
      |∫ t, f_ind t ∂μ - ∫ t, f_sm t ∂μ| ≤
        5 * η₀ * ∫ y in η₀..12, (resolventTransform μ ((E : ℂ) + (y : ℂ) * I)).im / y := by
    rw [← integral_sub (hint_ind μ) (hint_sm μ)]
    have hcont_k : Continuous (fun t : ℝ ↦ η₀ / (|t - E| + η₀)) :=
      continuous_const.div (((continuous_id.sub continuous_const).abs).add continuous_const)
        fun t ↦ (add_pos_of_nonneg_of_pos (abs_nonneg _) hη₀).ne'
    have hint_k : Integrable (fun t : ℝ ↦ η₀ / (|t - E| + η₀)) μ :=
      Integrable.of_bound hcont_k.aestronglyMeasurable 1 (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity),
          div_le_one (by linarith [abs_nonneg (t - E)])]
        linarith [abs_nonneg (t - E)])
    calc |∫ t, (f_ind t - f_sm t) ∂μ|
        ≤ ∫ t, |f_ind t - f_sm t| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ t, η₀ / (|t - E| + η₀) ∂μ :=
          integral_mono_ae ((hint_ind μ).sub (hint_sm μ)).abs hint_k
            (.of_forall fun t ↦ abs_indicator_Iic_sub_smoothed_le hη₀ E t)
      _ ≤ 5 * η₀ * ∫ y in η₀..12, (resolventTransform μ ((E : ℂ) + (y : ℂ) * I)).im / y :=
          integral_div_add_le_of_ae_mem_Icc μ hsupp hE hη₀ hη₁
  have him_S : 5 * η₀ * ∫ y in η₀..12, (resolventTransform μS ((E : ℂ) + (y : ℂ) * I)).im / y ≤
      5 * η₀ * Real.log (12 / η₀) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcontS : IntervalIntegrable
        (fun y : ℝ ↦ (resolventTransform μS ((E : ℂ) + (y : ℂ) * I)).im / y) volume η₀ 12 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (Complex.continuous_im.comp_continuousOn
        ((continuousOn_resolventTransform_vert μS E).mono fun y hy ↦ by
          rw [uIcc_of_le (by linarith)] at hy; exact lt_of_lt_of_le hη₀ hy.1)).div
        continuousOn_id fun y hy ↦ by
          rw [uIcc_of_le (by linarith)] at hy; exact (lt_of_lt_of_le hη₀ hy.1).ne'
    have hinv : IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume η₀ 12 :=
      (continuousOn_inv₀.mono fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy; exact (lt_of_lt_of_le hη₀ hy.1).ne').intervalIntegrable
    calc ∫ y in η₀..12, (resolventTransform μS ((E : ℂ) + (y : ℂ) * I)).im / y
        ≤ ∫ y in η₀..12, y⁻¹ := by
          refine intervalIntegral.integral_mono_on (by linarith) hcontS hinv fun y hy ↦ ?_
          have hy_pos : 0 < y := lt_of_lt_of_le hη₀ hy.1
          rw [div_eq_mul_inv]
          refine mul_le_of_le_one_left (inv_nonneg.mpr hy_pos.le) ?_
          have h1 := (Complex.abs_im_le_norm (resolventTransform μS ((E : ℂ) + (y : ℂ) * I))).trans
            (norm_resolventTransform_semicircleReal_zero_one_le_one (by simpa using hy_pos))
          exact (le_abs_self _).trans h1
      _ = Real.log (12 / η₀) := integral_inv_of_pos hη₀ (by norm_num)
  have him_A : 5 * η₀ * ∫ y in η₀..12, (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).im / y ≤
      5 * η₀ * Real.log (12 / η₀) + 5 * B / (N : ℝ) := by
    have hcontA : IntervalIntegrable
        (fun y : ℝ ↦ (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).im / y) volume η₀ 12 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (Complex.continuous_im.comp_continuousOn
        ((continuousOn_resolventTransform_vert μA E).mono fun y hy ↦ by
          rw [uIcc_of_le (by linarith)] at hy; exact lt_of_lt_of_le hη₀ hy.1)).div
        continuousOn_id fun y hy ↦ by
          rw [uIcc_of_le (by linarith)] at hy; exact (lt_of_lt_of_le hη₀ hy.1).ne'
    have hinv1 : IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume η₀ 12 :=
      (continuousOn_inv₀.mono fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy; exact (lt_of_lt_of_le hη₀ hy.1).ne').intervalIntegrable
    have hinv2 : IntervalIntegrable (fun y : ℝ ↦ (B / (N : ℝ)) * (y ^ 2)⁻¹) volume η₀ 12 :=
      (continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy
        exact (sq_pos_of_pos (lt_of_lt_of_le hη₀ hy.1)).ne')).intervalIntegrable
    have hE5 : |E| ≤ 5 := abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have hint_le : ∫ y in η₀..12, (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).im / y ≤
        Real.log (12 / η₀) + (B / (N : ℝ)) * η₀⁻¹ := by
      calc ∫ y in η₀..12, (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).im / y
          ≤ ∫ y in η₀..12, (y⁻¹ + (B / (N : ℝ)) * (y ^ 2)⁻¹) := by
            refine intervalIntegral.integral_mono_on (by linarith) hcontA (hinv1.add hinv2)
              fun y hy ↦ ?_
            have hy_pos : 0 < y := lt_of_lt_of_le hη₀ hy.1
            have hS1 : (resolventTransform μS ((E : ℂ) + (y : ℂ) * I)).im ≤ 1 :=
              (le_abs_self _).trans
                ((Complex.abs_im_le_norm _).trans
                  (norm_resolventTransform_semicircleReal_zero_one_le_one (by simpa using hy_pos)))
            have hdiff := (le_abs_self _).trans
              ((Complex.abs_im_le_norm (resolventTransform μA ((E : ℂ) + (y : ℂ) * I) -
                resolventTransform μS ((E : ℂ) + (y : ℂ) * I))).trans
                (hlaw_m ((E : ℂ) + (y : ℂ) * I) (by simpa using hE5) (by simpa using hy.1)
                  (by simpa using hy.2)))
            simp only [Complex.sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
              I_re, mul_zero, add_zero, zero_add] at hdiff
            have him_le : (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).im ≤
                1 + B / ((N : ℝ) * y) := by linarith
            calc (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).im / y
                ≤ (1 + B / ((N : ℝ) * y)) / y := div_le_div_of_nonneg_right him_le hy_pos.le
              _ = y⁻¹ + (B / (N : ℝ)) * (y ^ 2)⁻¹ := by
                  field_simp [hy_pos.ne', hN_pos.ne']
        _ = (∫ y in η₀..12, y⁻¹) + (B / (N : ℝ)) * (∫ y in η₀..12, (y ^ 2)⁻¹) := by
            rw [intervalIntegral.integral_add hinv1 hinv2, intervalIntegral.integral_const_mul]
        _ ≤ Real.log (12 / η₀) + (B / (N : ℝ)) * η₀⁻¹ := by
            rw [integral_inv_of_pos hη₀ (by norm_num)]
            gcongr
            exact intervalIntegral_inv_sq_le hη₀ (by linarith)
    calc 5 * η₀ * ∫ y in η₀..12, (resolventTransform μA ((E : ℂ) + (y : ℂ) * I)).im / y
        ≤ 5 * η₀ * (Real.log (12 / η₀) + (B / (N : ℝ)) * η₀⁻¹) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 5 * η₀ * Real.log (12 / η₀) + 5 * B / (N : ℝ) := by
          field_simp [hη₀.ne', hN_pos.ne']
  rw [hcdf_eq μA, hcdf_eq μS]
  have h1 := (hind_sm μA hsuppA).trans him_A
  have h2 := hpo_sm μA hsuppA
  have h3 := hrect
  have h4 := hpo_sm μS hsuppS
  have h5 := (hind_sm μS hsuppS).trans him_S
  have hdecomp : (∫ t, f_ind t ∂μA) - (∫ t, f_ind t ∂μS) =
      ((∫ t, f_ind t ∂μA) - (∫ t, f_sm t ∂μA)) +
      ((∫ t, f_sm t ∂μA) - (∫ t, f_po t ∂μA)) +
      ((∫ t, f_po t ∂μA) - (∫ t, f_po t ∂μS)) -
      ((∫ t, f_sm t ∂μS) - (∫ t, f_po t ∂μS)) -
      ((∫ t, f_ind t ∂μS) - (∫ t, f_sm t ∂μS)) := by ring
  rw [hdecomp]
  have habs1 := abs_sub
    (((∫ t, f_ind t ∂μA) - (∫ t, f_sm t ∂μA)) + ((∫ t, f_sm t ∂μA) - (∫ t, f_po t ∂μA)) +
      ((∫ t, f_po t ∂μA) - (∫ t, f_po t ∂μS)) - ((∫ t, f_sm t ∂μS) - (∫ t, f_po t ∂μS)))
    ((∫ t, f_ind t ∂μS) - (∫ t, f_sm t ∂μS))
  have habs2 := abs_sub
    (((∫ t, f_ind t ∂μA) - (∫ t, f_sm t ∂μA)) + ((∫ t, f_sm t ∂μA) - (∫ t, f_po t ∂μA)) +
      ((∫ t, f_po t ∂μA) - (∫ t, f_po t ∂μS)))
    ((∫ t, f_sm t ∂μS) - (∫ t, f_po t ∂μS))
  have habs3 := abs_add_le
    (((∫ t, f_ind t ∂μA) - (∫ t, f_sm t ∂μA)) + ((∫ t, f_sm t ∂μA) - (∫ t, f_po t ∂μA)))
    ((∫ t, f_po t ∂μA) - (∫ t, f_po t ∂μS))
  have habs4 := abs_add_le
    ((∫ t, f_ind t ∂μA) - (∫ t, f_sm t ∂μA)) ((∫ t, f_sm t ∂μA) - (∫ t, f_po t ∂μA))
  have h24 : η₀ / Real.pi + η₀ / Real.pi = 2 * η₀ / Real.pi := by ring
  linarith


end ProbabilityTheory
