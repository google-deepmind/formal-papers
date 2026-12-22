module

public import PaperLib.Probability.Gaussian.Extreme.SpitzerSupremum
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import PaperLib.Probability.RandomWalk.SpitzerSurvival.Factorization
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Form Drifted Gaussian Random Walk Supremum MGF

Defines the unit-variance Gaussian walk Spitzer term `gaussianWalkTerm`, the discrete Spitzer
log-MGF `gaussianWalkLogMGF`, and the closed-form MGF `gaussianWalkMGF`, evaluates the general
1D Gaussian positive-part exponential expectation together with its drifted walk specialization,
proves exponential decay and summability of the Spitzer series for all `θ < 2 * μ`, establishes
the exact all-time supremum MGF formula
$\mathbb{E}[e^{\theta M_\infty}] = \mathrm{gaussianWalkMGF}(\theta, \mu, \delta)$, and proves
the exact logarithmic integral identity
$\int_0^\infty \frac{g(\theta, \mu, t)}{t}\,dt = \log\frac{2\mu}{2\mu - \theta}$.

## Main declarations

- `PaperLib.ProbabilityTheory.gaussianWalkTerm`,
  `PaperLib.ProbabilityTheory.gaussianWalkLogMGF`,
  `PaperLib.ProbabilityTheory.gaussianWalkMGF`: unit-variance Gaussian walk Spitzer integrand,
  log-MGF series, and closed-form MGF.
- `PaperLib.ProbabilityTheory.integral_exp_mul_max_stdGaussian_eq`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_max_gaussianReal`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_max_gaussianReal_eq`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_max_walkSum_gaussian_eq`: exact 1D and $n$-step
  Gaussian walk positive-part exponential expectations.
- `PaperLib.ProbabilityTheory.summable_one_div_mul_gaussianWalkTerm`,
  `PaperLib.ProbabilityTheory.integral_exp_mul_walkAllTimeMax_gaussian_eq`: summability and exact
  all-time supremum MGF formula for drifted Gaussian walks.
- `PaperLib.ProbabilityTheory.integrableOn_gaussianWalkTerm_div`,
  `PaperLib.ProbabilityTheory.integral_gaussianWalkTerm_div_eq_log`: integrability and exact
  logarithmic evaluation of the continuous Spitzer kernel integral.

## References

* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory PaperLib.Probability ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace PaperLib.ProbabilityTheory

section GaussianWalk

/-- Unit-variance Spitzer term for a drifted Gaussian random walk: for $t > 0$,
$g(\theta, \mu, t) = \exp(-\theta(\mu - \theta / 2)t)\,Q((\mu - \theta)\sqrt{t})
- Q(\mu\sqrt{t})$, and $0$ for $t \le 0$. -/
noncomputable def gaussianWalkTerm (θ μ t : ℝ) : ℝ :=
  if 0 < t then
    Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t)
  else 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.gaussianWalkTerm`. -/
theorem gaussianWalkTerm_def (θ μ t : ℝ) :
    gaussianWalkTerm θ μ t =
      if 0 < t then
        Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t)
      else 0 := by
  rw [gaussianWalkTerm]

/-- Evaluation of `PaperLib.ProbabilityTheory.gaussianWalkTerm` for $t > 0$. -/
@[simp, grind =]
theorem gaussianWalkTerm_of_pos {θ μ t : ℝ} (ht : 0 < t) :
    gaussianWalkTerm θ μ t =
      Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t) :=
  ite_eq_left ht

/-- Evaluation of `PaperLib.ProbabilityTheory.gaussianWalkTerm` for $t \le 0$. -/
@[simp, grind =]
theorem gaussianWalkTerm_of_nonpos {θ μ t : ℝ} (ht : t ≤ 0) :
    gaussianWalkTerm θ μ t = 0 :=
  ite_eq_right (not_lt.mpr ht)

/-- At $\theta = 0$, `gaussianWalkTerm 0 μ t = 0` for all $\mu, t \in \mathbb{R}$. -/
@[simp, grind =]
theorem gaussianWalkTerm_zero_left (μ t : ℝ) : gaussianWalkTerm 0 μ t = 0 := by
  by_cases ht : 0 < t <;> simp [gaussianWalkTerm, ht]

/-- Discrete Spitzer log-MGF series
$\sum_{k=0}^\infty \frac{1}{k + 1} g(\theta, \mu, (k + 1)\delta)$ for the all-time supremum of a
Gaussian walk with drift $-\mu\delta$ and unit-rate variance $\delta$. -/
noncomputable def gaussianWalkLogMGF (θ μ δ : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / ((k : ℝ) + 1)) * gaussianWalkTerm θ μ (((k : ℝ) + 1) * δ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.gaussianWalkLogMGF`. -/
theorem gaussianWalkLogMGF_def (θ μ δ : ℝ) :
    gaussianWalkLogMGF θ μ δ =
      ∑' k : ℕ, (1 / ((k : ℝ) + 1)) * gaussianWalkTerm θ μ (((k : ℝ) + 1) * δ) := by
  rw [gaussianWalkLogMGF]

/-- At $\theta = 0$, `gaussianWalkLogMGF 0 μ δ = 0`. -/
@[simp, grind =]
theorem gaussianWalkLogMGF_zero_left (μ δ : ℝ) : gaussianWalkLogMGF 0 μ δ = 0 := by
  simp [gaussianWalkLogMGF]

/-- Closed-form Spitzer MGF $\exp(\mathrm{gaussianWalkLogMGF}(\theta, \mu, \delta))$
for the all-time supremum of a drifted Gaussian random walk. -/
noncomputable def gaussianWalkMGF (θ μ δ : ℝ) : ℝ :=
  Real.exp (gaussianWalkLogMGF θ μ δ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.gaussianWalkMGF`. -/
theorem gaussianWalkMGF_def (θ μ δ : ℝ) :
    gaussianWalkMGF θ μ δ = Real.exp (gaussianWalkLogMGF θ μ δ) := by
  rw [gaussianWalkMGF]

/-- At $\theta = 0$, `gaussianWalkMGF 0 μ δ = 1`. -/
@[simp, grind =]
theorem gaussianWalkMGF_zero_left (μ δ : ℝ) : gaussianWalkMGF 0 μ δ = 1 := by
  simp [gaussianWalkMGF]

private lemma gaussianPDFReal_zero_one_eq' (u : ℝ) :
    gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, show (2 : ℝ) * 1 = 2 by norm_num]

private lemma rpow_neg_half_eq_one_div_sqrt' {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = 1 / √x := by rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow, one_div]

private lemma integrableOn_rpow_neg_half_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
    refine Integrable.mono' hrpow
      (ContinuousOn.aestronglyMeasurable (by
        refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
        exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne')
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht.1.le))
  · refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono_set (Ioi_subset_Ioi zero_le_one))
      (ContinuousOn.aestronglyMeasurable (by
        refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
        exact ContinuousOn.rpow_const continuousOn_id fun t (ht : 1 < t) ↦
          Or.inl (zero_lt_one.trans ht).ne')
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
        (Real.exp_nonneg _))]
    exact mul_le_of_le_one_left (Real.exp_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num))

private lemma abs_exp_mul_sub_one_le {a t : ℝ} (ht_pos : 0 ≤ t) (ht_le : t ≤ 1) :
    |Real.exp (a * t) - 1| ≤ |a| * t * Real.exp |a| := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ Real.exp (a * v)) (Real.exp (a * u) * a) u :=
    fun u ↦ by simpa using ((hasDerivAt_id' u).const_mul a).exp
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun u _ ↦ (hderiv u).differentiableAt)
    (fun u hu ↦ by
      rw [(hderiv u).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have hle : a * u ≤ |a| := by
        calc a * u ≤ |a * u| := le_abs_self _
          _ = |a| * |u| := abs_mul a u
          _ ≤ |a| * 1 := by gcongr; rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
          _ = |a| := mul_one _
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (abs_nonneg _))
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ⟨ht_pos, ht_le⟩
  simp only [Real.norm_eq_abs, mul_zero, Real.exp_zero, sub_zero, abs_of_nonneg ht_pos] at hmvt
  exact hmvt.trans_eq (by ring)

/-- **Standard Gaussian positive-part exponential moment**: for `σ > 0` and `θ, m : ℝ`,
$\mathbb{E}[e^{\theta \max(m + \sigma Z, 0)} - 1] =
\exp(\theta m + \theta^2 \sigma^2 / 2)\,Q(-(m / \sigma + \theta\sigma)) - Q(-m / \sigma)$
where $Z \sim \mathcal{N}(0, 1)$. -/
theorem integral_exp_mul_max_stdGaussian_eq (θ m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : ℝ, (Real.exp (θ * max (m + σ * z) 0) - 1) ∂(gaussianReal 0 1) =
      Real.exp (θ * m + θ ^ 2 * σ ^ 2 / 2) * gaussianQ (-(m / σ + θ * σ)) -
        gaussianQ (-m / σ) := by
  have hint_pos : Integrable (fun z : ℝ ↦ Real.exp (θ * max (m + σ * z) 0)) (gaussianReal 0 1) := by
    have he1 : Integrable (fun z : ℝ ↦ Real.exp (θ * (m + σ * z))) (gaussianReal 0 1) := by
      have hrew : (fun z : ℝ ↦ Real.exp (θ * (m + σ * z))) =
          fun z : ℝ ↦ Real.exp (θ * m) * Real.exp ((θ * σ) * z) := by
        ext z; rw [← Real.exp_add]; congr 1; ring
      rw [hrew]; exact (integrable_exp_mul_gaussianReal (θ * σ)).const_mul _
    refine Integrable.mono' (he1.add (integrable_const 1)) (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases le_total (m + σ * z) 0 with hle | hge
    · rw [max_eq_right hle, mul_zero, Real.exp_zero]; linarith [Real.exp_nonneg (θ * (m + σ * z))]
    · rw [max_eq_left hge]; linarith
  have hS_null : MeasurableSet (Ioi (-m / σ)) := measurableSet_Ioi
  have hcompl : (Ioi (-m / σ))ᶜ = Iic (-m / σ) := by ext z; simp
  rw [integral_sub hint_pos (integrable_const 1), ← integral_add_compl hS_null hint_pos, hcompl]
  have hleft_le : ∫ z in Iic (-m / σ), Real.exp (θ * max (m + σ * z) 0) ∂(gaussianReal 0 1) =
      (gaussianReal 0 1).real (Iic (-m / σ)) := by
    have hcongr : ∫ z in Iic (-m / σ), Real.exp (θ * max (m + σ * z) 0) ∂(gaussianReal 0 1) =
        ∫ _ in Iic (-m / σ), (1 : ℝ) ∂(gaussianReal 0 1) :=
      setIntegral_congr_fun measurableSet_Iic fun z hz ↦ by
        have hle : z ≤ -m / σ := hz
        have hmz : m + σ * z ≤ 0 := by nlinarith [(le_div_iff₀' hσ).mp hle]
        rw [max_eq_right hmz, mul_zero, Real.exp_zero]
    rw [hcongr]; simp
  have hright_gt : ∫ z in Ioi (-m / σ), Real.exp (θ * max (m + σ * z) 0) ∂(gaussianReal 0 1) =
      Real.exp (θ * m + θ ^ 2 * σ ^ 2 / 2) * gaussianQ (-(m / σ + θ * σ)) := by
    rw [← integral_indicator hS_null, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hrew_lhs : (∫ x, gaussianPDFReal 0 1 x •
        (Ioi (-m / σ)).indicator (fun z ↦ Real.exp (θ * max (m + σ * z) 0)) x) =
        ∫ x in Ioi (-m / σ), gaussianPDFReal 0 1 x • Real.exp (θ * max (m + σ * x) 0) := by
      rw [← integral_indicator hS_null]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Ioi (-m / σ) <;> simp [hx]
    have hcongr : ∫ z in Ioi (-m / σ),
        gaussianPDFReal 0 1 z • Real.exp (θ * max (m + σ * z) 0) =
        ∫ z in Ioi (-m / σ), (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(z ^ 2 / 2) + (θ * σ) * z + (θ * σ) * (m / σ)) :=
      setIntegral_congr_fun hS_null fun z hz ↦ by
        rw [smul_eq_mul, max_eq_left (by nlinarith [(div_lt_iff₀' hσ).mp (Set.mem_Ioi.mp hz)]),
          gaussianPDFReal_zero_one_eq', mul_assoc, ← Real.exp_add]
        congr 2; field_simp [hσ.ne']; ring
    rw [hrew_lhs, hcongr]
    have h1 : ∀ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(z ^ 2 / 2) + (θ * σ) * z + (θ * σ) * (m / σ)) =
        (Real.exp ((θ * σ) ^ 2 / 2 + (θ * σ) * (m / σ)) * (Real.sqrt (2 * Real.pi))⁻¹) *
          Real.exp (-(z - θ * σ) ^ 2 / 2) := fun z ↦ by
      rw [show -(z ^ 2 / 2) + (θ * σ) * z + (θ * σ) * (m / σ) =
          ((θ * σ) ^ 2 / 2 + (θ * σ) * (m / σ)) + (-(z - θ * σ) ^ 2 / 2) by
        field_simp [hσ.ne']; ring, Real.exp_add]
      ring
    simp_rw [h1, integral_const_mul]
    have hshift : (∫ x in Ioi (-m / σ), Real.exp (-(x - θ * σ) ^ 2 / 2)) =
        ∫ x in Ioi (-m / σ - θ * σ), Real.exp (-x ^ 2 / 2) := by
      have hm_ind : Measurable ((Ioi (-m / σ - θ * σ)).indicator
          fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) :=
        Measurable.indicator (by fun_prop) measurableSet_Ioi
      rw [← integral_indicator hS_null,
        show (Ioi (-m / σ)).indicator (fun x ↦ Real.exp (-(x - θ * σ) ^ 2 / 2)) =
          fun x ↦ ((Ioi (-m / σ - θ * σ)).indicator fun v ↦ Real.exp (-v ^ 2 / 2))
            (x + -(θ * σ)) by
          ext x; by_cases hx : x ∈ Ioi (-m / σ)
          · have hx' : x + -(θ * σ) ∈ Ioi (-m / σ - θ * σ) := by
              change -m / σ - θ * σ < x + -(θ * σ); linarith [Set.mem_Ioi.mp hx]
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', sub_eq_add_neg]
          · have hx' : x + -(θ * σ) ∉ Ioi (-m / σ - θ * σ) := by
              change ¬(-m / σ - θ * σ < x + -(θ * σ))
              intro h; exact hx (by change -m / σ < x; linarith)
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx'],
        ← integral_map (by fun_prop : Measurable fun x : ℝ ↦ x + -(θ * σ)).aemeasurable
          hm_ind.aestronglyMeasurable,
        map_add_right_eq_self volume (-(θ * σ)), integral_indicator measurableSet_Ioi]
    have hq : (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ x in Ioi (-m / σ - θ * σ), Real.exp (-x ^ 2 / 2) = gaussianQ (-(m / σ + θ * σ)) := by
      rw [gaussianQ_def, show -m / σ - θ * σ = -(m / σ + θ * σ) by ring]
    rw [hshift, mul_assoc, hq]
    congr 2; field_simp [hσ.ne']; ring
  have hprob : (gaussianReal 0 1).real (Iic (-m / σ)) = 1 - gaussianQ (-m / σ) := by
    rw [← cdf_eq_real, gaussianQ_eq_one_sub_cdf, sub_sub_cancel]
  rw [hright_gt, hleft_le, hprob]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]; ring

/-- **General 1D Gaussian positive-part exponential moment**: for `m : ℝ`, `v : ℝ≥0` with
`0 < v`, and `θ : ℝ`, if `Y` has law `gaussianReal m v` under `P`, then
$\mathbb{E}[e^{\theta \max(Y, 0)}] =
\exp(\theta m + \theta^2 v / 2)\,Q(-(m + \theta v) / \sqrt{v}) + 1 - Q(-m / \sqrt{v})$. -/
theorem integral_exp_mul_max_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : 0 < v) (hY : HasLaw Y (gaussianReal m v) P) (θ : ℝ) :
    ∫ ω, Real.exp (θ * max (Y ω) 0) ∂P =
      Real.exp (θ * m + θ ^ 2 * (v : ℝ) / 2) * gaussianQ (-(m + θ * v) / √(v : ℝ)) +
        1 - gaussianQ (-m / √(v : ℝ)) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let σ : ℝ := √(v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hσ2 : σ ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hlaw : HasLaw (fun z : ℝ ↦ m + σ * z) (gaussianReal m v) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ ↦ m + σ * z) = (fun y : ℝ ↦ m + y) ∘ (fun z : ℝ ↦ σ * z) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    simp only [mul_zero, zero_add]
    congr 1
    apply NNReal.coe_injective; simp [hσ2]
  have hf_m : Measurable (fun x : ℝ ↦ Real.exp (θ * max x 0) - 1) := by fun_prop
  have hint_pos : Integrable (fun ω ↦ Real.exp (θ * max (Y ω) 0)) P := by
    have he1 : Integrable (fun ω ↦ Real.exp (θ * Y ω)) P :=
      (hY.integrable_fun_comp (integrable_exp_mul_gaussianReal θ))
    refine Integrable.mono' (he1.add (integrable_const 1))
      ((by fun_prop : Measurable fun x : ℝ ↦ Real.exp (θ * max x 0)).comp_aemeasurable
        hY.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases le_total (Y ω) 0 with hle | hge
    · rw [max_eq_right hle, mul_zero, Real.exp_zero]; linarith [Real.exp_nonneg (θ * Y ω)]
    · rw [max_eq_left hge]; linarith
  have hsub : ∫ ω, (Real.exp (θ * max (Y ω) 0) - 1) ∂P =
      (∫ ω, Real.exp (θ * max (Y ω) 0) ∂P) - 1 := by
    rw [integral_sub hint_pos (integrable_const 1)]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hid : ∫ ω, (Real.exp (θ * max (Y ω) 0) - 1) ∂P =
      ∫ z : ℝ, (Real.exp (θ * max (m + σ * z) 0) - 1) ∂(gaussianReal 0 1) := by
    rw [← Function.comp_def (fun x : ℝ ↦ Real.exp (θ * max x 0) - 1) Y,
      hY.integral_comp hf_m.aestronglyMeasurable,
      ← hlaw.integral_comp hf_m.aestronglyMeasurable, Function.comp_def]
  have heq := hid.trans (integral_exp_mul_max_stdGaussian_eq θ m hσ)
  rw [hsub] at heq
  have harg1 : -(m / σ + θ * σ) = -(m + θ * v) / √(v : ℝ) := by
    dsimp only [σ]
    field_simp [hσ.ne']
    rw [Real.sq_sqrt v.coe_nonneg]; ring
  have harg2 : -m / σ = -m / √(v : ℝ) := rfl
  rw [hσ2, harg1, harg2] at heq
  linarith

/-- **1D Gaussian walk positive-part expectation**: for `t > 0` and `θ, μ : ℝ`, if `Y` has law
`gaussianReal (-μ * t) t.toNNReal` under `P`, then
$\mathbb{E}[e^{\theta \max(Y, 0)} - 1] = g(\theta, \mu, t)$. -/
theorem integral_exp_mul_max_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {θ μ t : ℝ} (ht : 0 < t)
    (hY : HasLaw Y (gaussianReal (-μ * t) t.toNNReal) P) :
    ∫ ω, (Real.exp (θ * max (Y ω) 0) - 1) ∂P = gaussianWalkTerm θ μ t := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hv : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hv_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have hint_pos : Integrable (fun ω ↦ Real.exp (θ * max (Y ω) 0)) P := by
    have he1 : Integrable (fun ω ↦ Real.exp (θ * Y ω)) P :=
      hY.integrable_fun_comp (integrable_exp_mul_gaussianReal θ)
    refine Integrable.mono' (he1.add (integrable_const 1))
      ((by fun_prop : Measurable fun x : ℝ ↦ Real.exp (θ * max x 0)).comp_aemeasurable
        hY.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases le_total (Y ω) 0 with hle | hge
    · rw [max_eq_right hle, mul_zero, Real.exp_zero]; linarith [Real.exp_nonneg (θ * Y ω)]
    · rw [max_eq_left hge]; linarith
  rw [integral_sub hint_pos (integrable_const 1),
    integral_exp_mul_max_gaussianReal hv hY θ, gaussianWalkTerm_of_pos ht]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [hv_coe]
  have hsqrt_ne : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have harg1 : -(-μ * t + θ * t) / √t = (μ - θ) * √t := by
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt ht.le]; ring
  have harg2 : -(-μ * t) / √t = μ * √t := by
    field_simp [hsqrt_ne]; rw [Real.sq_sqrt ht.le]
  rw [harg1, harg2]
  have hexp : θ * (-μ * t) + θ ^ 2 * t / 2 = -θ * (μ - θ / 2) * t := by ring
  rw [hexp]; ring

/-- Exact evaluation of $\mathbb{E}[e^{\theta \max(S_{k+1}, 0)} - 1]$ for an i.i.d. drifted
Gaussian random walk with step law `gaussianReal (-μ * δ) δ.toNNReal`. -/
theorem integral_exp_mul_max_walkSum_gaussian_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) {μ δ : ℝ} (hδ : 0 < δ)
    (hX : ∀ j, HasLaw (X j) (gaussianReal (-μ * δ) δ.toNNReal) P)
    (θ : ℝ) (k : ℕ) :
    ∫ ω, (Real.exp (θ * max (walkSum X (k + 1) ω) 0) - 1) ∂P =
      gaussianWalkTerm θ μ (((k : ℝ) + 1) * δ) := by
  have hS := walkSum_hasLaw_convolutionPower hind (fun j ↦ (hX j).identDistrib (hX 0)) (k + 1)
  have hconv : ∀ n : ℕ, (gaussianReal (-μ * δ) δ.toNNReal).convolutionPower n =
      gaussianReal (n * (-μ * δ)) (n * δ.toNNReal) := fun n ↦ by
    induction n with
    | zero => simp [Measure.convolutionPower_zero]
    | succ n ih =>
      rw [Measure.convolutionPower_succ, ih, gaussianReal_conv_gaussianReal]
      congr 1 <;> push_cast <;> ring
  rw [(hX 0).map_eq, hconv (k + 1)] at hS
  have hS' : HasLaw (walkSum X (k + 1))
      (gaussianReal (-μ * (((k : ℝ) + 1) * δ)) (((k : ℝ) + 1) * δ).toNNReal) P := by
    convert hS using 2
    · push_cast; ring
    · ext; rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ (by positivity),
        Real.coe_toNNReal _ (by positivity)]
      push_cast; ring
  exact integral_exp_mul_max_gaussianReal_eq (by positivity) hS'

private lemma gaussianWalkTerm_decay_rate_pos {θ μ : ℝ} (hμ : 0 < μ) (hθ : θ < 2 * μ) :
    0 < min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2) := by
  refine lt_min (by positivity) ?_; split_ifs with hθ_pos
  · exact mul_pos hθ_pos (by linarith)
  · positivity

private lemma exp_mul_gaussianQ_le_exp {θ μ t : ℝ} (ht : 0 < t) (hθ : θ < 2 * μ) :
    let α : ℝ := min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)
    Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) ≤ Real.exp (-α * t) := by
  intro α
  rcases le_or_gt θ μ with hle | hgt
  · have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := (μ - θ) * √t) (by positivity)
    rw [show -((μ - θ) * √t) ^ 2 / 2 = -(μ - θ) ^ 2 * t / 2 by
      rw [mul_pow, Real.sq_sqrt ht.le]; ring] at hch
    calc Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t)
        ≤ Real.exp (-θ * (μ - θ / 2) * t) * Real.exp (-(μ - θ) ^ 2 * t / 2) :=
          mul_le_mul_of_nonneg_left
            (hch.trans (by linarith [Real.exp_pos (-(μ - θ) ^ 2 * t / 2)]))
            (Real.exp_nonneg _)
      _ = Real.exp (-(μ ^ 2 / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-α * t) := Real.exp_le_exp.mpr (by
          nlinarith [min_le_left (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)])
  · have hθ_pos : 0 < θ := by linarith
    calc Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t)
        ≤ Real.exp (-(θ * (μ - θ / 2)) * t) := by
          rw [show -θ * (μ - θ / 2) * t = -(θ * (μ - θ / 2)) * t by ring]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (gaussianQ_lt_one _).le
      _ ≤ Real.exp (-α * t) := Real.exp_le_exp.mpr (by
          dsimp only [α]
          rw [ite_eq_left hθ_pos]
          nlinarith [min_le_right (μ ^ 2 / 2) (θ * (μ - θ / 2))])

private lemma abs_gaussianWalkTerm_le_exp {θ μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) (hθ : θ < 2 * μ) :
    let α : ℝ := min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)
    |gaussianWalkTerm θ μ t| ≤ (3 / 2) * Real.exp (-α * t) := by
  intro α
  have hQ2_ub : gaussianQ (μ * √t) ≤ (1 / 2) * Real.exp (-μ ^ 2 * t / 2) := by
    have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := μ * √t) (by positivity)
    rwa [show -(μ * √t) ^ 2 / 2 = -μ ^ 2 * t / 2 by
      rw [mul_pow, Real.sq_sqrt ht.le]; ring] at hch
  have hterm1 := exp_mul_gaussianQ_le_exp ht hθ
  have hterm2 : gaussianQ (μ * √t) ≤ (1 / 2) * Real.exp (-α * t) :=
    hQ2_ub.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [min_le_left (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)]))
      (by norm_num))
  rw [gaussianWalkTerm_of_pos ht, abs_le]
  have h1 := mul_nonneg (Real.exp_nonneg (-θ * (μ - θ / 2) * t)) (gaussianQ_nonneg ((μ - θ) * √t))
  have h2 := gaussianQ_nonneg (μ * √t)
  constructor <;> linarith

/-- Summability of the discrete Spitzer log-MGF series for a drifted Gaussian walk for all
`0 < μ`, `0 < δ`, and `θ < 2 * μ`. -/
theorem summable_one_div_mul_gaussianWalkTerm {θ μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ)
    (hθ : θ < 2 * μ) :
    Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * gaussianWalkTerm θ μ (((k : ℝ) + 1) * δ)) := by
  let α : ℝ := min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)
  have hα : 0 < α := gaussianWalkTerm_decay_rate_pos hμ hθ
  have hgeom : Summable (fun k : ℕ ↦ (3 / 2 : ℝ) * (Real.exp (-α * δ)) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by nlinarith))).comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  calc (1 / ((k : ℝ) + 1)) * |gaussianWalkTerm θ μ (((k : ℝ) + 1) * δ)|
      ≤ 1 * ((3 / 2) * Real.exp (-α * (((k : ℝ) + 1) * δ))) :=
        mul_le_mul hle1 (abs_gaussianWalkTerm_le_exp hμ (by positivity) hθ)
          (abs_nonneg _) zero_le_one
    _ = (3 / 2 : ℝ) * (Real.exp (-α * δ)) ^ (k + 1) := by
        rw [one_mul, ← exp_natCast_mul]; congr 2; push_cast; ring

/-- **Closed-form Spitzer MGF for drifted Gaussian walks**: for `0 < μ`, `0 < δ`, and all
`θ < 2 * μ`, an i.i.d. Gaussian random walk with increments `N(-μ * δ, δ)` satisfies:
1. `∀ᵐ ω ∂P, BddAbove (Set.range fun m ↦ walkMax X m ω)`,
2. `Integrable (fun ω ↦ Real.exp (θ * walkAllTimeMax X ω)) P`,
3. `∫ ω, Real.exp (θ * walkAllTimeMax X ω) ∂P = gaussianWalkMGF θ μ δ`. -/
theorem integral_exp_mul_walkAllTimeMax_gaussian_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    {μ δ θ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (hθ : θ < 2 * μ)
    (hX : ∀ j, HasLaw (X j) (gaussianReal (-μ * δ) δ.toNNReal) P) :
    (∀ᵐ ω ∂P, BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω)) ∧
      Integrable (fun ω ↦ Real.exp (θ * walkAllTimeMax X ω)) P ∧
      ∫ ω, Real.exp (θ * walkAllTimeMax X ω) ∂P = gaussianWalkMGF θ μ δ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hident : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦ (hX j).identDistrib (hX 0)
  have hae : ∀ j, AEMeasurable (X j) P := fun j ↦ (hX j).aemeasurable
  let θ₀ : ℝ := μ
  have hmgf_lt1 : ∀ {t : ℝ}, 0 < t → t < 2 * μ →
      Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P ∧ ∫ ω, Real.exp (t * X 0 ω) ∂P < 1 :=
    fun {t} ht_pos ht_lt ↦ by
      have hint : Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P :=
        (hX 0).integrable_fun_comp (integrable_exp_mul_gaussianReal t)
      have heq : ∫ ω, Real.exp (t * X 0 ω) ∂P = Real.exp (t * (t / 2 - μ) * δ) := by
        rw [show ∫ ω, Real.exp (t * X 0 ω) ∂P = mgf (X 0) P t from rfl, mgf_gaussianReal (hX 0),
          Real.coe_toNNReal _ (by positivity)]
        congr 1; ring
      exact ⟨hint, heq ▸ Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht_pos (by linarith)) hδ)⟩
  have hbdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω) := by
    have h0 := hmgf_lt1 (by positivity : 0 < θ₀) (by dsimp [θ₀]; linarith)
    exact ae_bddAbove_walkMax_of_mgf_lt_one hind hident (by positivity : 0 < θ₀) h0.1 h0.2
  rcases lt_trichotomy θ 0 with hθ_neg | rfl | hθ_pos
  · have hint_all : Integrable (fun ω ↦ Real.exp (θ * walkAllTimeMax X ω)) P :=
      Integrable.of_bound
        (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
          (aemeasurable_walkAllTimeMax hae)).aestronglyMeasurable) 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg hθ_neg.le (walkAllTimeMax_nonneg X ω)))
    refine ⟨hbdd, hint_all, ?_⟩
    let s : ℝ := -θ
    have hsum_neg : Summable (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) *
        ∫ ω, (1 - Real.exp (-s * max (walkSum X (k + 1) ω) 0)) ∂P) := by
      refine (summable_one_div_mul_gaussianWalkTerm hμ hδ hθ).neg.congr fun k ↦ ?_
      have hterm := (integral_exp_mul_max_walkSum_gaussian_eq hind hδ hX θ k).symm
      rw [← mul_neg, hterm, ← integral_neg]
      congr 1; exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [s]; rw [neg_neg, neg_sub])
    have hlap :=
      integral_exp_neg_walkAllTimeMax_eq_exp hind hident (neg_pos.mpr hθ_neg) hbdd hsum_neg
    have hlhs : ∫ ω, Real.exp (θ * walkAllTimeMax X ω) ∂P =
        ∫ ω, Real.exp (-s * walkAllTimeMax X ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [s]; rw [neg_neg])
    rw [hlhs, hlap, gaussianWalkMGF_def, gaussianWalkLogMGF_def]
    congr 1; rw [← tsum_neg]; refine tsum_congr fun k ↦ ?_
    have hterm := (integral_exp_mul_max_walkSum_gaussian_eq hind hδ hX θ k).symm
    rw [← mul_neg, hterm, ← integral_neg]
    congr 1; exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [s]; rw [neg_neg, neg_sub])
  · exact ⟨hbdd, by simp, by simp⟩
  · have hθ_mgf := hmgf_lt1 hθ_pos hθ
    refine ⟨hbdd, integrable_exp_mul_walkAllTimeMax_of_mgf_lt_one hind hident hθ_pos hθ_mgf.1
        hθ_mgf.2, ?_⟩
    rw [integral_exp_mul_walkAllTimeMax_eq_exp hind hident hθ_pos hθ_mgf.1 hθ_mgf.2,
      gaussianWalkMGF_def, gaussianWalkLogMGF_def]
    exact congrArg Real.exp <| tsum_congr fun k ↦ by
      rw [integral_exp_mul_max_walkSum_gaussian_eq hind hδ hX θ k]

private lemma gaussianWalkTerm_div_small_bound {θ μ t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    |gaussianWalkTerm θ μ t| / t ≤
      (|θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) + |θ| / √(2 * Real.pi)) *
        t ^ (-(1 / 2 : ℝ)) := by
  rw [gaussianWalkTerm_of_pos ht_pos]
  have hdecomp : Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t) =
      (Real.exp (-θ * (μ - θ / 2) * t) - 1) * gaussianQ ((μ - θ) * √t) +
        (gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t)) := by ring
  have hdiff_exp : |Real.exp (-θ * (μ - θ / 2) * t) - 1| ≤
      |θ * (μ - θ / 2)| * t * Real.exp (|θ * (μ - θ / 2)|) := by
    simpa [abs_neg] using abs_exp_mul_sub_one_le (a := -(θ * (μ - θ / 2))) ht_pos.le ht_le
  have hdiff_Q : |gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t)| ≤
      (|θ| / √(2 * Real.pi)) * √t := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun x _ ↦ (hasDerivAt_gaussianQ x).differentiableAt)
      (fun x _ ↦ by
        rw [deriv_gaussianQ, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_zero_one_eq']
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])))
      convex_univ (Set.mem_univ (μ * √t)) (Set.mem_univ ((μ - θ) * √t))
    have harg_diff : |(μ - θ) * √t - μ * √t| = |θ| * √t := by
      rw [show (μ - θ) * √t - μ * √t = -θ * √t by ring,
        abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg t)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, harg_diff] at hmvt
    refine hmvt.trans_eq ?_
    ring
  have hQ_le1 : |gaussianQ ((μ - θ) * √t)| ≤ 1 := by
    rw [abs_of_nonneg (gaussianQ_nonneg _)]; exact (gaussianQ_lt_one _).le
  have hsum_le : |Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) -
      gaussianQ (μ * √t)| ≤
      |θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) * t + (|θ| / √(2 * Real.pi)) * √t := by
    rw [hdecomp]
    calc |(Real.exp (-θ * (μ - θ / 2) * t) - 1) * gaussianQ ((μ - θ) * √t) +
          (gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t))|
        ≤ |(Real.exp (-θ * (μ - θ / 2) * t) - 1) * gaussianQ ((μ - θ) * √t)| +
            |gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t)| := abs_add_le _ _
      _ ≤ (|θ * (μ - θ / 2)| * t * Real.exp (|θ * (μ - θ / 2)|)) * 1 +
            (|θ| / √(2 * Real.pi)) * √t := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul hdiff_exp hQ_le1 (abs_nonneg _) (by positivity)) hdiff_Q
      _ = |θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) * t +
            (|θ| / √(2 * Real.pi)) * √t := by ring
  have ht_le_sqrt : t ≤ √t := by
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr ht_le) (Real.sqrt_nonneg t)
    rwa [Real.mul_self_sqrt ht_pos.le, mul_one] at this
  have hdiv_sqrt : √t / t = t ^ (-(1 / 2 : ℝ)) := by
    rw [rpow_neg_half_eq_one_div_sqrt' ht_pos.le, div_eq_div_iff ht_pos.ne'
      (Real.sqrt_pos.mpr ht_pos).ne', one_mul, Real.mul_self_sqrt ht_pos.le]
  calc |Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t)| / t
      ≤ (|θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) * t +
          (|θ| / √(2 * Real.pi)) * √t) / t :=
        div_le_div_of_nonneg_right hsum_le ht_pos.le
    _ ≤ (|θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) * √t +
          (|θ| / √(2 * Real.pi)) * √t) / t := by
        gcongr
    _ = (|θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) + |θ| / √(2 * Real.pi)) * (√t / t) := by
        ring
    _ = (|θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) + |θ| / √(2 * Real.pi)) *
          t ^ (-(1 / 2 : ℝ)) := by rw [hdiv_sqrt]

/-- Integrability of `t ↦ gaussianWalkTerm θ μ t / t` on `(0, ∞)` for `0 < μ` and `θ < 2 * μ`. -/
theorem integrableOn_gaussianWalkTerm_div {θ μ : ℝ} (hμ : 0 < μ) (hθ : θ < 2 * μ) :
    IntegrableOn (fun t : ℝ ↦ gaussianWalkTerm θ μ t / t) (Ioi 0) := by
  let α : ℝ := min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)
  have hα : 0 < α := gaussianWalkTerm_decay_rate_pos hμ hθ
  have hcont : ContinuousOn (fun t : ℝ ↦ gaussianWalkTerm θ μ t / t) (Ioi 0) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦
        (Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) - gaussianQ (μ * √t)) / t)
      ?_ (fun t ht ↦ by dsimp; rw [gaussianWalkTerm_of_pos (Set.mem_Ioi.mp ht)])
    refine ContinuousOn.div (((Continuous.continuousOn (by fun_prop)).mul
      (continuous_gaussianQ.continuousOn.comp (by fun_prop) (Set.mapsTo_univ _ _))).sub
      (continuous_gaussianQ.continuousOn.comp (by fun_prop) (Set.mapsTo_univ _ _)))
      continuousOn_id (fun t ht ↦ (Set.mem_Ioi.mp ht).ne')
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · let C : ℝ := |θ * (μ - θ / 2)| * Real.exp (|θ * (μ - θ / 2)|) + |θ| / √(2 * Real.pi)
    have hrpow : IntegrableOn (fun t : ℝ ↦ C * t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))).const_mul C
    refine Integrable.mono' hrpow
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
    exact gaussianWalkTerm_div_small_bound ht.1 ht.2
  · refine Integrable.mono'
      (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mono_set
        (Ioi_subset_Ioi zero_le_one)).const_mul (3 / 2))
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans ht)]
    exact ((div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one ht.le).trans_eq (div_one _)).trans
      (abs_gaussianWalkTerm_le_exp hμ (by linarith) hθ)

private lemma hasDerivAt_gaussianQ_sqrt {κ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ gaussianQ (κ * √t))
      (-(κ / (2 * √(2 * Real.pi))) * x ^ (-(1 / 2 : ℝ)) * Real.exp (-κ ^ 2 * x / 2)) x := by
  refine ((hasDerivAt_gaussianQ (κ * √x)).comp x
    ((Real.hasDerivAt_sqrt hx.ne').const_mul κ)).congr_deriv ?_
  rw [gaussianPDFReal_zero_one_eq', rpow_neg_half_eq_one_div_sqrt' hx.le,
    show -(κ * √x) ^ 2 / 2 = -κ ^ 2 * x / 2 by
      rw [mul_pow, Real.sq_sqrt hx.le]; ring]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hx).ne',
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']

private lemma hasDerivAt_gaussianWalkTerm {θ μ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ gaussianWalkTerm u μ t)
      (-(μ - θ) * t * Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) +
        (1 / √(2 * Real.pi)) * √t * Real.exp (-μ ^ 2 * t / 2)) θ := by
  let g1 : ℝ → ℝ := fun u ↦ Real.exp (-u * (μ - u / 2) * t)
  let g2 : ℝ → ℝ := fun u ↦ gaussianQ ((μ - u) * √t)
  have hg1 : HasDerivAt g1 (-(μ - θ) * t * g1 θ) θ := by
    have hpoly : HasDerivAt (fun u : ℝ ↦ -u * (μ - u / 2) * t) (-(μ - θ) * t) θ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -u * (μ - u / 2) * t)
          ((-1 * (μ - θ / 2) + (-θ) * (-(1 / 2))) * t) θ :=
        (((hasDerivAt_id' θ).neg.fun_mul
          (((hasDerivAt_id' θ).div_const 2).const_sub μ)).mul_const t)
      convert h1 using 1; ring
    convert hpoly.exp using 1; dsimp [g1]; ring
  have hg2 : HasDerivAt g2
      ((1 / √(2 * Real.pi)) * √t * Real.exp (-(μ - θ) ^ 2 * t / 2)) θ := by
    have harg : HasDerivAt (fun u : ℝ ↦ (μ - u) * √t) (-√t) θ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (μ - u) * √t) ((-1) * √t) θ :=
        ((hasDerivAt_id' θ).const_sub μ).mul_const √t
      convert h1 using 1; ring
    refine ((hasDerivAt_gaussianQ ((μ - θ) * √t)).comp θ harg).congr_deriv ?_
    rw [gaussianPDFReal_zero_one_eq',
      show -((μ - θ) * √t) ^ 2 / 2 = -(μ - θ) ^ 2 * t / 2 by
        rw [mul_pow, Real.sq_sqrt ht.le]; ring]
    ring
  have hprod := (hg1.mul hg2).sub_const (gaussianQ (μ * √t))
  have hcongr : (fun u : ℝ ↦ gaussianWalkTerm u μ t) =
      fun u : ℝ ↦ g1 u * g2 u - gaussianQ (μ * √t) := by
    ext u; exact gaussianWalkTerm_of_pos ht
  rw [hcongr]
  refine hprod.congr_deriv ?_
  have hcomb : Real.exp (-θ * (μ - θ / 2) * t) * Real.exp (-(μ - θ) ^ 2 * t / 2) =
      Real.exp (-μ ^ 2 * t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hre : Real.exp (-θ * (μ - θ / 2) * t) *
      (1 / √(2 * Real.pi) * √t * Real.exp (-(μ - θ) ^ 2 * t / 2)) =
      1 / √(2 * Real.pi) * √t * Real.exp (-μ ^ 2 * t / 2) := by
    rw [← hcomb]; ring
  dsimp [g1, g2]; rw [← hre]

private lemma tendsto_gaussianQ_sqrt_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ gaussianQ (a * √x)) atTop (𝓝 0) :=
  tendsto_gaussianQ_atTop.comp (tendsto_sqrt_atTop.const_mul_atTop ha)

private lemma integral_deriv_gaussianWalkTerm_div_eq {θ μ : ℝ} (hμ : 0 < μ) (hθ : θ < 2 * μ) :
    ∫ t in Ioi (0 : ℝ),
        (-(μ - θ) * Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ ((μ - θ) * √t) +
          (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)) =
      1 / (2 * μ - θ) := by
  let b : ℝ := μ - θ / 2; have hb : 0 < b := by dsimp [b]; linarith
  let c : ℝ := μ - θ
  let α : ℝ := min (μ ^ 2 / 2) (if 0 < θ then θ * (μ - θ / 2) else μ ^ 2 / 2)
  have hα : 0 < α := gaussianWalkTerm_decay_rate_pos hμ hθ
  have hQ_int : IntegrableOn (fun t : ℝ ↦
      -(μ - θ) * Real.exp (-θ * (μ - θ / 2) * t) * gaussianQ (c * √t)) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul |c|)
      (((Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦
        -(μ - θ) * Real.exp (-θ * (μ - θ / 2) * t))).mul
        (continuous_gaussianQ.continuousOn.comp (by fun_prop)
          (Set.mapsTo_univ _ _))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (gaussianQ_nonneg _), mul_assoc]
    dsimp only [c]
    exact mul_le_mul_of_nonneg_left (exp_mul_gaussianQ_le_exp ht hθ) (abs_nonneg _)
  have hI2_int : IntegrableOn (fun t : ℝ ↦ (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-μ ^ 2 * t / 2)) (Ioi 0) := by
    have hbase := integrableOn_rpow_neg_half_mul_exp_neg_mul_Ioi (by positivity : 0 < μ ^ 2 / 2)
    exact (hbase.const_mul (1 / √(2 * Real.pi))).congr (ae_of_all _ fun t ↦ by
      dsimp only; rw [show -μ ^ 2 * t / 2 = -(μ ^ 2 / 2) * t by ring]; ring)
  have hI2_val : ∫ t in Ioi (0 : ℝ), (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-μ ^ 2 * t / 2) = 1 / μ := by
    have hcongr : ∫ t in Ioi (0 : ℝ), (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-μ ^ 2 * t / 2) = (1 / √(2 * Real.pi)) *
          ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(μ ^ 2 / 2 * t)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring_nf
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) one_half_pos
        (by positivity : 0 < μ ^ 2 / 2), Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      show 1 / (μ ^ 2 / 2) = (√2 / μ) ^ 2 by
        rw [div_pow, Real.sq_sqrt zero_le_two]; field_simp [hμ.ne'],
      Real.sqrt_sq (by positivity : 0 ≤ √2 / μ), Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr two_pos).ne', hμ.ne']
  have hI1_val : ∫ t in Ioi (0 : ℝ), -(μ - θ) * Real.exp (-θ * (μ - θ / 2) * t) *
      gaussianQ (c * √t) = 1 / (2 * b) - 1 / μ := by
    by_cases hθ0 : θ = 0
    · subst hθ0
      let F : ℝ → ℝ := fun x ↦ -μ * (x * gaussianQ (μ * √x)) +
        (1 / √(2 * Real.pi)) * √x * Real.exp (-(μ ^ 2 / 2) * x) -
        (1 / (2 * μ)) * (1 - 2 * gaussianQ (μ * √x))
      have hF_deriv : ∀ x ∈ Ioi (0 : ℝ),
          HasDerivAt F (-μ * gaussianQ (μ * √x)) x := fun x hx ↦ by
        have h1 := ((hasDerivAt_id' x).mul (hasDerivAt_gaussianQ_sqrt (κ := μ) hx)).const_mul (-μ)
        have h2 := ((Real.hasDerivAt_sqrt hx.ne').const_mul (1 / √(2 * Real.pi))).mul
          (((hasDerivAt_id' x).const_mul (-(μ ^ 2 / 2))).exp)
        have h3 := (((hasDerivAt_gaussianQ_sqrt (κ := μ) hx).const_mul 2).const_sub
          1).const_mul (1 / (2 * μ))
        convert (h1.add h2).sub h3 using 1
        have hsq : √x = x * x ^ (-(1 / 2 : ℝ)) := by
          rw [rpow_neg_half_eq_one_div_sqrt' hx.le, mul_one_div,
            eq_div_iff (Real.sqrt_pos.mpr hx).ne', Real.mul_self_sqrt hx.le]
        have hinv : 1 / (2 * √x) = (1 / 2) * x ^ (-(1 / 2 : ℝ)) := by
          rw [rpow_neg_half_eq_one_div_sqrt' hx.le]; ring
        rw [hinv, show Real.exp (-(μ ^ 2 / 2) * x) = Real.exp (-μ ^ 2 * x / 2) by
          congr 1; ring, hsq]
        field_simp [hμ.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
        ring
      have hF_cont : ContinuousWithinAt F (Ici 0) 0 :=
        (by unfold F; fun_prop : Continuous F).continuousWithinAt
      have hF0 : F 0 = 0 := by simp [F, gaussianQ_zero]
      have hF_top : Tendsto F atTop (𝓝 (-(1 / (2 * μ)))) := by
        have htQ := tendsto_gaussianQ_sqrt_atTop (a := μ) hμ
        have htxQ : Tendsto (fun x : ℝ ↦ -μ * (x * gaussianQ (μ * √x))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ ↦ (μ / 2) * (x * Real.exp (-(μ ^ 2 / 2) * x)))
              atTop (𝓝 0) := by
            have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
              (tendsto_id.const_mul_atTop (by positivity : 0 < μ ^ 2 / 2))).const_mul (1 / μ)
            rw [mul_zero] at hcomp
            refine hcomp.congr fun x ↦ ?_
            change (1 / μ) * (((μ ^ 2 / 2 * x) ^ 1 * Real.exp (-(μ ^ 2 / 2 * x)))) = _
            rw [pow_one]; field_simp [hμ.ne']
          refine squeeze_zero_norm' ?_ h1
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hμ, abs_mul, abs_of_pos hx,
            abs_of_nonneg (gaussianQ_nonneg _)]
          have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := μ * √x) (by positivity)
          rw [show -(μ * √x) ^ 2 / 2 = -(μ ^ 2 / 2) * x by
            rw [mul_pow, Real.sq_sqrt hx.le]; ring] at hch
          nlinarith [mul_le_mul_of_nonneg_left hch hx.le]
        have htsqrt : Tendsto (fun x : ℝ ↦ (1 / √(2 * Real.pi)) * √x *
            Real.exp (-(μ ^ 2 / 2) * x)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ ↦ (1 / √(2 * Real.pi)) *
              (x * Real.exp (-(μ ^ 2 / 2) * x))) atTop (𝓝 0) := by
            have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
              (tendsto_id.const_mul_atTop (by positivity : 0 < μ ^ 2 / 2))).const_mul
              (2 / (√(2 * Real.pi) * μ ^ 2))
            rw [mul_zero] at hcomp
            refine hcomp.congr fun x ↦ ?_
            change 2 / (√(2 * Real.pi) * μ ^ 2) *
              (((μ ^ 2 / 2 * x) ^ 1 * Real.exp (-(μ ^ 2 / 2 * x)))) = _
            rw [pow_one]
            field_simp [hμ.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
          refine squeeze_zero_norm' ?_ h1
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
          have hsq_le : √x ≤ x := by
            calc √x ≤ √x * √x :=
                  le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hx)
              _ = x := Real.mul_self_sqrt (by linarith)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity))
            (Real.exp_nonneg _)).trans_eq (by ring)
        have htail : Tendsto (fun x : ℝ ↦ (1 / (2 * μ)) * (1 - 2 * gaussianQ (μ * √x)))
            atTop (𝓝 (1 / (2 * μ))) := by
          have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (htQ.const_mul 2)).const_mul
            (1 / (2 * μ))
          simpa using h
        simpa [F] using (htxQ.add htsqrt).sub htail
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv
        (by simpa [c, b] using hQ_int) hF_top
      rw [hF0, sub_zero] at hftc
      have hftc' : ∫ x in Ioi (0 : ℝ), -μ * gaussianQ (μ * √x) = -(1 / (2 * μ)) := hftc
      have hlhs : ∫ t in Ioi (0 : ℝ), -(μ - 0) * Real.exp (-0 * (μ - 0 / 2) * t) *
          gaussianQ (c * √t) = ∫ x in Ioi (0 : ℝ), -μ * gaussianQ (μ * √x) := by simp [c]
      rw [hlhs, hftc']; dsimp [b]; ring
    · let F : ℝ → ℝ := fun x ↦ (c / (θ * b)) * Real.exp (-θ * b * x) * gaussianQ (c * √x) +
        (c ^ 2 / (2 * θ * b * μ)) * (1 - 2 * gaussianQ (μ * √x))
      have hF_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F
          (-c * Real.exp (-θ * b * x) * gaussianQ (c * √x)) x := fun x hx ↦ by
        have h1 := (((hasDerivAt_id' x).const_mul (-θ * b)).exp.const_mul (c / (θ * b))).mul
          (hasDerivAt_gaussianQ_sqrt (κ := c) hx)
        have h2 := (((hasDerivAt_gaussianQ_sqrt (κ := μ) hx).const_mul 2).const_sub 1).const_mul
          (c ^ 2 / (2 * θ * b * μ))
        convert h1.add h2 using 1
        have hexp_comb : Real.exp (-θ * b * x) * Real.exp (-c ^ 2 * x / 2) =
            Real.exp (-μ ^ 2 * x / 2) := by
          rw [← Real.exp_add]; congr 1; dsimp [b, c]; ring
        have hsqrt2pi_ne : √(2 * Real.pi) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
        have hden : θ * b * μ * √(2 * Real.pi) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hθ0 hb.ne') hμ.ne') hsqrt2pi_ne
        have h1_simp : c / (θ * b) * (Real.exp (-θ * b * x) * (-θ * b * 1)) *
            gaussianQ (c * √x) = -c * Real.exp (-θ * b * x) * gaussianQ (c * √x) := by
          field_simp [hθ0, hb.ne']
        have h2_simp : c / (θ * b) * Real.exp (-θ * b * x) *
              (-(c / (2 * √(2 * Real.pi))) * x ^ (-(1 / 2 : ℝ)) * Real.exp (-c ^ 2 * x / 2)) +
            c ^ 2 / (2 * θ * b * μ) * (0 - 2 * (-(μ / (2 * √(2 * Real.pi))) *
              x ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * x / 2))) = 0 := by
          rw [show c / (θ * b) * Real.exp (-θ * b * x) *
                (-(c / (2 * √(2 * Real.pi))) * x ^ (-(1 / 2 : ℝ)) * Real.exp (-c ^ 2 * x / 2)) =
              -(c ^ 2 / (2 * θ * b * √(2 * Real.pi))) * x ^ (-(1 / 2 : ℝ)) *
                (Real.exp (-θ * b * x) * Real.exp (-c ^ 2 * x / 2)) by
                field_simp [hθ0, hb.ne', hsqrt2pi_ne],
            hexp_comb]
          field_simp [hden]; ring
        linarith [h1_simp, h2_simp]
      have hF_cont : ContinuousWithinAt F (Ici 0) 0 :=
        (by unfold F; fun_prop : Continuous F).continuousWithinAt
      have hF0 : F 0 = c / (2 * θ * b) := by
        simp [F, gaussianQ_zero]; field_simp [hθ0, hb.ne', hμ.ne']
      have hF_top : Tendsto F atTop (𝓝 (c ^ 2 / (2 * θ * b * μ))) := by
        have h1 : Tendsto (fun x : ℝ ↦
            (c / (θ * b)) * Real.exp (-θ * b * x) * gaussianQ (c * √x)) atTop (𝓝 0) := by
          have hz : Tendsto (fun x : ℝ ↦ Real.exp (-α * x)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
          have hsq : Tendsto (fun x : ℝ ↦ Real.exp (-θ * b * x) * gaussianQ (c * √x))
              atTop (𝓝 0) := by
            refine squeeze_zero' (Eventually.of_forall fun _ ↦
              mul_nonneg (Real.exp_nonneg _) (gaussianQ_nonneg _)) ?_ hz
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            exact exp_mul_gaussianQ_le_exp hx hθ
          have hmul := hsq.const_mul (c / (θ * b))
          rw [mul_zero] at hmul
          exact hmul.congr fun x ↦ by ring
        have htQ := tendsto_gaussianQ_sqrt_atTop (a := μ) hμ
        have h2 : Tendsto (fun x : ℝ ↦
            (c ^ 2 / (2 * θ * b * μ)) * (1 - 2 * gaussianQ (μ * √x)))
            atTop (𝓝 (c ^ 2 / (2 * θ * b * μ))) := by
          have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (htQ.const_mul 2)).const_mul
            (c ^ 2 / (2 * θ * b * μ))
          simpa using h
        simpa [F] using h1.add h2
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hQ_int hF_top
      rw [hF0] at hftc
      refine hftc.trans ?_
      have hden : θ * b * μ ≠ 0 := mul_ne_zero (mul_ne_zero hθ0 hb.ne') hμ.ne'
      field_simp [hden]; dsimp [c, b]; ring
  rw [integral_add hQ_int hI2_int, hI1_val, hI2_val]; dsimp [b]; ring

private lemma deriv_gaussianWalkTerm_div_bound {μ u r ε t : ℝ} (hμ : 0 < μ) (hε : ε ≤ 1)
    (hr_eq : r = u + ε) (hr_lt : r < 2 * μ) (ht : 0 < t) {w : ℝ} (hw : w ∈ Ioo (u - ε) r) :
    ‖-(μ - w) * Real.exp (-w * (μ - w / 2) * t) * gaussianQ ((μ - w) * √t) +
      (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)‖ ≤
      (|u| + |μ - u| + 1) * Real.exp (-min (μ ^ 2 / 2) (μ * (μ - r / 2)) * t) +
      (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(μ ^ 2 / 2) * t) := by
  let M : ℝ := |u| + |μ - u| + 1
  let α₀ : ℝ := min (μ ^ 2 / 2) (μ * (μ - r / 2))
  have hM_ge : |μ - w| ≤ M := by
    have h1 : |w - u| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hw.1, hw.2, hr_eq, hε]
    have h2 : |μ - w| = |(μ - u) - (w - u)| := by congr 1; ring
    rw [h2]
    calc |(μ - u) - (w - u)| ≤ |μ - u| + |w - u| := abs_sub _ _
      _ ≤ |μ - u| + 1 := by gcongr
      _ ≤ M := by dsimp [M]; linarith [abs_nonneg u]
  have hQ_le : Real.exp (-w * (μ - w / 2) * t) * gaussianQ ((μ - w) * √t) ≤
      Real.exp (-α₀ * t) := by
    rcases le_or_gt w μ with hle | hgt
    · have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := (μ - w) * √t) (by positivity)
      rw [show -((μ - w) * √t) ^ 2 / 2 = -(μ - w) ^ 2 * t / 2 by
        rw [mul_pow, Real.sq_sqrt ht.le]; ring] at hch
      calc Real.exp (-w * (μ - w / 2) * t) * gaussianQ ((μ - w) * √t)
          ≤ Real.exp (-w * (μ - w / 2) * t) * Real.exp (-(μ - w) ^ 2 * t / 2) :=
            mul_le_mul_of_nonneg_left
              (hch.trans (by linarith [Real.exp_pos (-(μ - w) ^ 2 * t / 2)]))
              (Real.exp_nonneg _)
        _ = Real.exp (-(μ ^ 2 / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-α₀ * t) := Real.exp_le_exp.mpr
            (by nlinarith [min_le_left (μ ^ 2 / 2) (μ * (μ - r / 2))])
    · have hwb : μ * (μ - r / 2) ≤ w * (μ - w / 2) :=
        mul_le_mul hgt.le (by linarith [hw.2]) (by linarith) (hμ.trans hgt).le
      calc Real.exp (-w * (μ - w / 2) * t) * gaussianQ ((μ - w) * √t)
          ≤ Real.exp (-(w * (μ - w / 2)) * t) := by
            rw [show -w * (μ - w / 2) * t = -(w * (μ - w / 2)) * t by ring]
            exact mul_le_of_le_one_right (Real.exp_nonneg _) (gaussianQ_lt_one _).le
        _ ≤ Real.exp (-α₀ * t) := Real.exp_le_exp.mpr
            (by nlinarith [min_le_right (μ ^ 2 / 2) (μ * (μ - r / 2))])
  have h1 : |-(μ - w) * Real.exp (-w * (μ - w / 2) * t) * gaussianQ ((μ - w) * √t)| ≤
      M * Real.exp (-α₀ * t) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.exp_nonneg _),
      abs_of_nonneg (gaussianQ_nonneg _), mul_assoc]
    exact mul_le_mul hM_ge hQ_le (mul_nonneg (Real.exp_nonneg _) (gaussianQ_nonneg _))
      (by positivity)
  have h2 : |(1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)| =
      (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(μ ^ 2 / 2) * t) := by
    rw [abs_of_nonneg (by positivity)]; congr 2; ring
  calc ‖-(μ - w) * Real.exp (-w * (μ - w / 2) * t) * gaussianQ ((μ - w) * √t) +
        (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)‖
      ≤ |-(μ - w) * Real.exp (-w * (μ - w / 2) * t) * gaussianQ ((μ - w) * √t)| +
          |(1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)| := by
        rw [Real.norm_eq_abs]; exact abs_add_le _ _
    _ ≤ M * Real.exp (-α₀ * t) +
          (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(μ ^ 2 / 2) * t) := by
        rw [h2]; exact add_le_add h1 le_rfl

/-- **Logarithmic integral identity for drifted Gaussian walks**: for `0 < μ` and `θ < 2 * μ`,
$\int_0^\infty \frac{g(\theta, \mu, t)}{t}\,dt = \log\frac{2\mu}{2\mu - \theta}$. -/
theorem integral_gaussianWalkTerm_div_eq_log {θ μ : ℝ} (hμ : 0 < μ) (hθ : θ < 2 * μ) :
    ∫ t in Ioi (0 : ℝ), gaussianWalkTerm θ μ t / t = Real.log (2 * μ / (2 * μ - θ)) := by
  let F : ℝ → ℝ := fun u ↦ ∫ t in Ioi (0 : ℝ), gaussianWalkTerm u μ t / t
  have hderiv : ∀ u ∈ Iio (2 * μ), HasDerivAt F (1 / (2 * μ - u)) u := by
    intro u hu
    have hu_lt : u < 2 * μ := hu
    let ε : ℝ := min 1 ((2 * μ - u) / 2)
    have hε_pos : 0 < ε := lt_min one_pos (by linarith)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    let r : ℝ := u + ε
    have hr_lt : r < 2 * μ := by dsimp [r]; linarith [min_le_right 1 ((2 * μ - u) / 2)]
    let M : ℝ := |u| + |μ - u| + 1
    let α₀ : ℝ := min (μ ^ 2 / 2) (μ * (μ - r / 2))
    have hα₀ : 0 < α₀ := lt_min (by positivity) (mul_pos hμ (by linarith))
    have hball : Ioo (u - ε) r ∈ 𝓝 u := Ioo_mem_nhds (by linarith) (by dsimp [r]; linarith)
    let B : ℝ → ℝ := fun t ↦ M * Real.exp (-α₀ * t) + (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(μ ^ 2 / 2) * t)
    have hB_int : IntegrableOn B (Ioi 0) := by
      have hbase := integrableOn_rpow_neg_half_mul_exp_neg_mul_Ioi (by positivity : 0 < μ ^ 2 / 2)
      have hB2 : IntegrableOn (fun t : ℝ ↦ (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(μ ^ 2 / 2) * t)) (Ioi 0) :=
        (hbase.const_mul (1 / √(2 * Real.pi))).congr (ae_of_all _ fun _ ↦ by ring)
      exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα₀) 0).const_mul M).add hB2
    let F' : ℝ → ℝ → ℝ := fun w t ↦
      -(μ - w) * Real.exp (-w * (μ - w / 2) * t) * gaussianQ ((μ - w) * √t) +
        (1 / √(2 * Real.pi)) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-μ ^ 2 * t / 2)
    have hF'_meas : AEStronglyMeasurable (F' u) (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (((Continuous.continuousOn (by fun_prop)).mul
        (continuous_gaussianQ.continuousOn.comp (by fun_prop) (Set.mapsTo_univ _ _))).add
        (((ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne')).mul
          (Continuous.continuousOn (by fun_prop)))))
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun w t ↦ gaussianWalkTerm w μ t / t)
      (F' := F') (x₀ := u) (s := Ioo (u - ε) r) (bound := B) hball
      (eventually_of_mem hball fun w hw ↦
        (integrableOn_gaussianWalkTerm_div hμ (hw.2.trans hr_lt)).aestronglyMeasurable)
      (integrableOn_gaussianWalkTerm_div hμ hu) hF'_meas
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
        exact deriv_gaussianWalkTerm_div_bound hμ hε_le1 rfl hr_lt ht hw)
      hB_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w _
        have hd_t := (hasDerivAt_gaussianWalkTerm (μ := μ) ht (θ := w)).div_const t
        convert hd_t using 1
        have hsqrt : √t / t = t ^ (-(1 / 2 : ℝ)) := by
          rw [rpow_neg_half_eq_one_div_sqrt' ht.le, div_eq_div_iff ht.ne'
            (Real.sqrt_pos.mpr ht).ne', one_mul, Real.mul_self_sqrt ht.le]
        dsimp [F']; rw [add_div, mul_div_assoc, ← hsqrt]; field_simp [ht.ne'])
    rw [integral_deriv_gaussianWalkTerm_div_eq hμ hu] at hdom
    exact hdom.2
  have hlog : ∀ u ∈ Iio (2 * μ),
      HasDerivAt (fun w : ℝ ↦ Real.log (2 * μ / (2 * μ - w))) (1 / (2 * μ - u)) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ 2 * μ / (2 * μ - w)) (2 * μ / (2 * μ - u) ^ 2) u := by
      convert (hasDerivAt_const u (2 * μ)).div ((hasDerivAt_id' u).const_sub (2 * μ))
        (sub_pos.mpr hu).ne' using 1
      ring
    convert h1.log (div_pos (by linarith) (sub_pos.mpr hu)).ne' using 1
    field_simp [(by linarith : (0 : ℝ) < 2 * μ).ne', (sub_pos.mpr hu).ne']
  have hconst := isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (2 * μ)).isPreconnected
    (fun u hu ↦ ((hderiv u hu).sub (hlog u hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by simpa using ((hderiv u hu).sub (hlog u hu)).deriv) hθ
    (by simp [Set.mem_Iio]; linarith : (0 : ℝ) ∈ Iio (2 * μ))
  have h0 : F 0 - Real.log (2 * μ / (2 * μ - 0)) = 0 := by
    simp [F, div_self (by linarith : 2 * μ ≠ 0)]
  change F θ = Real.log (2 * μ / (2 * μ - θ))
  have hconst' : F θ - Real.log (2 * μ / (2 * μ - θ)) =
      F 0 - Real.log (2 * μ / (2 * μ - 0)) := hconst
  linarith [hconst', h0]

/-- Unconditional non-vacuity witness on `Measure.infinitePi` for
`integral_exp_mul_walkAllTimeMax_gaussian_eq` at `μ = 1`, `δ = 1`, `θ = 1 / 2`. -/
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j, HasLaw (X j) (gaussianReal (-1 * (1 : ℝ)) (1 : ℝ).toNNReal) P) ∧
        (∀ᵐ ω ∂P, BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω)) ∧
        Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * walkAllTimeMax X ω)) P ∧
        ∫ ω, Real.exp ((1 / 2 : ℝ) * walkAllTimeMax X ω) ∂P =
          gaussianWalkMGF (1 / 2) 1 1 := by
  let m : Measure ℝ := gaussianReal (-1 * (1 : ℝ)) (1 : ℝ).toNNReal
  refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi (fun _ : ℕ ↦ m), fun j ω ↦ ω j,
    inferInstance, iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id,
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩, ?_⟩
  exact integral_exp_mul_walkAllTimeMax_gaussian_eq
    (iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id)
    one_pos one_pos (by norm_num : (1 / 2 : ℝ) < 2 * 1)
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

end GaussianWalk

end PaperLib.ProbabilityTheory
