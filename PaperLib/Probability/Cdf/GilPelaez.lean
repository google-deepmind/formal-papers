module

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Analysis.Fourier.TruncatedHilbert
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Gil–Pelaez Characteristic Function Inversion Theorem

This module formalizes Gil–Pelaez's inversion theorem recovering the symmetric cumulative
distribution function of a real probability measure from its characteristic function, together with
the uniform oscillatory Dirichlet integral estimate, continuity-point CDF recovery, positive-support
logarithmic specialization via imaginary powers, and concrete atomic and exponential examples.

1. **Uniform Dirichlet bound and two-parameter limit**: `MeasureTheory.abs_integral_sin_mul_div_le`
   bounds $\left|\int_a^b \frac{\sin(\omega t)}{t}\,dt\right| \le \pi + 4$ uniformly for
   $0 < a \le b$ and $\omega \in \mathbb{R}$, and
   `MeasureTheory.tendsto_integral_sin_mul_div_Ioc_atTop_nhds_zero` proves that
   $\int_\varepsilon^T \frac{\sin(a t)}{t}\,dt \to \frac{\pi}{2}\,\mathrm{sign}(a)$ as
   $(\varepsilon, T) \to (0^+, +\infty)$.
2. **Symmetric cumulative distribution function**: `ProbabilityTheory.gilPelaezSymmetricCdf`
   defines $\widetilde{F}_\mu(x) = \frac{1}{2}(\mu_{\mathbb{R}}((-\infty, x)) +
   \mu_{\mathbb{R}}((-\infty, x]))$, with bounds, monotonicity, the jump-midpoint formula
   $F_\mu(x) - \frac{1}{2}\mu_{\mathbb{R}}(\{x\})$, equality with $\frac{1}{2}(F_\mu(x^-) +
   F_\mu(x))$, and coincidence with `ProbabilityTheory.cdf` at continuity points.
3. **Fubini identity and Gil–Pelaez inversion**: `MeasureTheory.integral_im_exp_charFun_div_eq`
   establishes the Fubini identity on $[\varepsilon, T]$, and
   `MeasureTheory.tendsto_integral_im_exp_charFun_div`,
   `ProbabilityTheory.tendsto_gilPelaez_inversion`, and
   `ProbabilityTheory.tendsto_gilPelaez_cdf_of_continuousAt` deduce Gil–Pelaez's inversion formula
   and its symmetric truncation `T⁻¹..T` and continuity-point corollaries via dominated
   convergence.
4. **Logarithmic specialization on $(0, \infty)$**: for probability measures concentrated on
   $(0, \infty)$, `ProbabilityTheory.charFun_map_log_eq_integral_cpow` identifies the
   log-pushforward characteristic function with $\int t^{i\omega}\,d\nu(t)$, yielding the
   Mellin-type inversion theorems `ProbabilityTheory.tendsto_gilPelaez_rpow_of_pos` and
   `ProbabilityTheory.tendsto_gilPelaez_rpow_cdf_of_continuousAt`.
5. **Concrete examples**: evaluations on `Measure.dirac 0` (exhibiting the jump midpoint $1/2$
   and failure of right-continuity) and `ProbabilityTheory.expMeasure r` ($r > 0$).

## Main declarations

* `MeasureTheory.abs_integral_sin_mul_div_le`,
  `MeasureTheory.intervalIntegrable_sin_mul_div`,
  `MeasureTheory.tendsto_integral_sin_mul_div_Ioc_atTop_nhds_zero`: uniform truncated oscillatory
  Dirichlet bound and two-parameter improper limit.
* `ProbabilityTheory.gilPelaezSymmetricCdf`, `ProbabilityTheory.gilPelaezSymmetricCdf_def`,
  `ProbabilityTheory.gilPelaezSymmetricCdf_apply`,
  `ProbabilityTheory.gilPelaezSymmetricCdf_eq_cdf_of_continuousAt`: symmetric CDF and its API.
* `MeasureTheory.integral_im_exp_charFun_div_eq`,
  `MeasureTheory.tendsto_integral_im_exp_charFun_div`,
  `ProbabilityTheory.tendsto_gilPelaez_inversion`,
  `ProbabilityTheory.tendsto_gilPelaez_inversion_atTop`,
  `ProbabilityTheory.tendsto_gilPelaez_cdf_of_continuousAt`: Fubini identity and Gil–Pelaez
  characteristic function inversion.
* `ProbabilityTheory.charFun_map_log_eq_integral_cpow`,
  `ProbabilityTheory.tendsto_gilPelaez_rpow_of_pos`,
  `ProbabilityTheory.tendsto_gilPelaez_rpow_cdf_of_continuousAt`: positive-support imaginary-power
  inversion.
* `ProbabilityTheory.gilPelaezSymmetricCdf_dirac_zero`,
  `ProbabilityTheory.gilPelaezSymmetricCdf_dirac_zero_ne_cdf`,
  `ProbabilityTheory.not_isCdf_gilPelaezSymmetricCdf_dirac`,
  `ProbabilityTheory.tendsto_gilPelaez_rpow_expMeasure`: atomic and exponential examples.

## References

* Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, H. Vincent Poor, *Spatiotemporal Analysis for
  Age of Information in Random Access Networks under Last-Come First-Serve with Replacement
  Protocol*, arXiv:2109.08825 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace MeasureTheory

/-! ### Uniform Dirichlet bound and two-parameter limit -/

/-- Uniform truncated oscillatory Dirichlet integral bound: for all `0 < a ≤ b` and `ω : ℝ`,
$\left|\int_a^b \frac{\sin(\omega t)}{t}\,dt\right| \le \pi + 4$. -/
theorem abs_integral_sin_mul_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ω : ℝ) :
    |∫ t in a..b, Real.sin (ω * t) / t| ≤ Real.pi + 4 := by
  by_cases hω : ω = 0
  · subst hω
    simp only [zero_mul, Real.sin_zero, zero_div, intervalIntegral.integral_zero, abs_zero]
    positivity
  · have hsub := intervalIntegral.integral_comp_mul_left (a := a) (b := b)
      (fun u : ℝ ↦ Real.sin u / u) hω
    simp only [smul_eq_mul] at hsub
    have hrew : ∫ u in (ω * a)..(ω * b), Real.sin u / u =
        ∫ t in a..b, Real.sin (ω * t) / t := by
      have h1 : ∫ u in (ω * a)..(ω * b), Real.sin u / u =
          ω * ∫ t in a..b, Real.sin (ω * t) / (ω * t) := by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ hω, one_mul]
      rw [h1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
      field_simp [hω, ht0]
    rw [← hrew]
    exact abs_integral_sin_div_le (ω * a) (ω * b)

private lemma mul_sinc_eq_sin_mul_div {a t : ℝ} (ht : t ≠ 0) :
    a * Real.sinc (a * t) = Real.sin (a * t) / t := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ha ht)]
    field_simp [ha, ht]

/-- For every frequency `a : ℝ`, `t ↦ Real.sin (a * t) / t` is interval-integrable on every real
interval `[c, d]`. -/
theorem intervalIntegrable_sin_mul_div (a c d : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.sin (a * t) / t) volume c d := by
  have hcont : Continuous (fun t : ℝ ↦ a * Real.sinc (a * t)) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  refine (hcont.intervalIntegrable c d).congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
  exact mul_sinc_eq_sin_mul_div (by simpa using ht)

private lemma tendsto_integral_sin_mul_div_nhds_zero (a : ℝ) :
    Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.sin (a * t) / t) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous (fun t : ℝ ↦ a * Real.sinc (a * t)) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, a * Real.sinc (a * t)) (a * Real.sinc (a * x)) x :=
    fun x ↦ intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  have hprim : Continuous (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, a * Real.sinc (a * t)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hlim : Tendsto (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, a * Real.sinc (a * t)) (𝓝 0) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same] using hprim.tendsto 0
  refine hlim.congr fun r ↦ intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht _
  exact mul_sinc_eq_sin_mul_div (by simpa using ht)

private lemma tendsto_integral_sin_mul_div_atTop_sign (a : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, Real.sin (a * t) / t) atTop
      (𝓝 ((Real.pi / 2) * Real.sign a)) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hneg : 0 < -a := neg_pos.mpr ha
    have hlim := (TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hneg).neg
    rw [Real.sign_of_neg ha, mul_neg_one]
    refine hlim.congr fun R ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [neg_mul, Real.sin_neg, neg_div, neg_neg]
  · simp only [zero_mul, Real.sin_zero, zero_div, intervalIntegral.integral_zero, Real.sign_zero,
      mul_zero]
    exact tendsto_const_nhds
  · rw [Real.sign_of_pos ha, mul_one]
    exact TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha

/-- Two-parameter Dirichlet integral limit: for every `a : ℝ`,
$\int_\varepsilon^T \frac{\sin(a t)}{t}\,dt \to \frac{\pi}{2}\,\mathrm{sign}(a)$ as
$(\varepsilon, T) \to (0^+, +\infty)$. -/
theorem tendsto_integral_sin_mul_div_Ioc_atTop_nhds_zero (a : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Real.sin (a * t) / t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 ((Real.pi / 2) * Real.sign a)) := by
  have h1 : Tendsto (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.2, Real.sin (a * t) / t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 ((Real.pi / 2) * Real.sign a)) :=
    (tendsto_integral_sin_mul_div_atTop_sign a).comp tendsto_snd
  have h0 : Tendsto (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..p.1, Real.sin (a * t) / t)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 0) :=
    (tendsto_integral_sin_mul_div_nhds_zero a).comp (tendsto_fst.mono_right nhdsWithin_le_nhds)
  have hsub := h1.sub h0
  rw [sub_zero] at hsub
  refine hsub.congr fun p ↦ ?_
  exact intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_sin_mul_div a 0 p.2)
    (intervalIntegrable_sin_mul_div a 0 p.1)

end MeasureTheory

namespace ProbabilityTheory

/-! ### Symmetric cumulative distribution function -/

/-- The Gil–Pelaez symmetric cumulative distribution function of a real measure `μ`:
$\widetilde{F}_\mu(x) = \frac{1}{2}(\mu_{\mathbb{R}}((-\infty, x)) +
\mu_{\mathbb{R}}((-\infty, x]))$. -/
noncomputable def gilPelaezSymmetricCdf (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (μ.real (Set.Iio x) + μ.real (Set.Iic x)) / 2

/-- Function-level definitional equation for `ProbabilityTheory.gilPelaezSymmetricCdf`. -/
theorem gilPelaezSymmetricCdf_def (μ : Measure ℝ) :
    gilPelaezSymmetricCdf μ = fun x ↦ (μ.real (Set.Iio x) + μ.real (Set.Iic x)) / 2 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.gilPelaezSymmetricCdf`. -/
@[simp, grind =]
theorem gilPelaezSymmetricCdf_apply (μ : Measure ℝ) (x : ℝ) :
    gilPelaezSymmetricCdf μ x = (μ.real (Set.Iio x) + μ.real (Set.Iic x)) / 2 := by
  rfl

/-- `ProbabilityTheory.gilPelaezSymmetricCdf` is nonnegative everywhere. -/
theorem gilPelaezSymmetricCdf_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ gilPelaezSymmetricCdf μ x := by
  rw [gilPelaezSymmetricCdf_apply]
  exact div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (by norm_num)

/-- On a probability measure, `ProbabilityTheory.gilPelaezSymmetricCdf` is at most `1`. -/
theorem gilPelaezSymmetricCdf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    gilPelaezSymmetricCdf μ x ≤ 1 := by
  rw [gilPelaezSymmetricCdf_apply]
  have h1 : μ.real (Set.Iio x) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h2 : μ.real (Set.Iic x) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  linarith

/-- On a finite measure, `ProbabilityTheory.gilPelaezSymmetricCdf` is monotone nondecreasing. -/
theorem monotone_gilPelaezSymmetricCdf (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Monotone (gilPelaezSymmetricCdf μ) := by
  intro x y hxy
  rw [gilPelaezSymmetricCdf_apply, gilPelaezSymmetricCdf_apply]
  have h1 : μ.real (Set.Iio x) ≤ μ.real (Set.Iio y) :=
    measureReal_mono (Set.Iio_subset_Iio hxy)
  have h2 : μ.real (Set.Iic x) ≤ μ.real (Set.Iic y) :=
    measureReal_mono (Set.Iic_subset_Iic.mpr hxy)
  linarith

/-- Jump-midpoint decomposition of `ProbabilityTheory.gilPelaezSymmetricCdf`:
$\widetilde{F}_\mu(x) = F_\mu(x) - \frac{1}{2}\mu_{\mathbb{R}}(\{x\})$. -/
theorem gilPelaezSymmetricCdf_eq_cdf_sub_half_singleton (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) :
    gilPelaezSymmetricCdf μ x = cdf μ x - μ.real {x} / 2 := by
  have hunion : Set.Iic x = Set.Iio x ∪ {x} := (Set.Iio_union_right (a := x)).symm
  have hdisj : Disjoint (Set.Iio x) {x} :=
    Set.disjoint_singleton_right.mpr (Set.notMem_Iio.mpr le_rfl)
  have hadd : μ.real (Set.Iic x) = μ.real (Set.Iio x) + μ.real {x} := by
    rw [hunion]
    exact measureReal_union hdisj (measurableSet_singleton x)
  rw [gilPelaezSymmetricCdf_apply, cdf_eq_real]
  linarith

/-- Average of left limit and right value for `ProbabilityTheory.gilPelaezSymmetricCdf`:
$\widetilde{F}_\mu(x) = \frac{1}{2}\bigl(\lim_{t \uparrow x} F_\mu(t) + F_\mu(x)\bigr)$. -/
theorem gilPelaezSymmetricCdf_eq_leftLim_add_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    gilPelaezSymmetricCdf μ x = (Function.leftLim (cdf μ) x + cdf μ x) / 2 := by
  rw [gilPelaezSymmetricCdf_apply, Measure.leftLim_cdf, cdf_eq_real]

/-- When `μ {x} = 0`, `ProbabilityTheory.gilPelaezSymmetricCdf` equals `ProbabilityTheory.cdf`. -/
theorem gilPelaezSymmetricCdf_eq_cdf_of_measure_singleton_eq_zero (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {x : ℝ} (hx : μ {x} = 0) :
    gilPelaezSymmetricCdf μ x = cdf μ x := by
  rw [gilPelaezSymmetricCdf_eq_cdf_sub_half_singleton, measureReal_def, hx, ENNReal.toReal_zero]
  ring

/-- At any continuity point of `cdf μ`, `ProbabilityTheory.gilPelaezSymmetricCdf μ x = cdf μ x`. -/
theorem gilPelaezSymmetricCdf_eq_cdf_of_continuousAt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x : ℝ} (hcont : ContinuousAt (cdf μ) x) :
    gilPelaezSymmetricCdf μ x = cdf μ x :=
  gilPelaezSymmetricCdf_eq_cdf_of_measure_singleton_eq_zero μ
    ((Measure.continuousAt_cdf_iff μ x).mp hcont)

/-- On an atomless probability measure, `ProbabilityTheory.gilPelaezSymmetricCdf μ = cdf μ`. -/
theorem gilPelaezSymmetricCdf_eq_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    gilPelaezSymmetricCdf μ = cdf μ :=
  funext fun x ↦ gilPelaezSymmetricCdf_eq_cdf_of_measure_singleton_eq_zero μ (measure_singleton x)

/-- On an atomless probability measure, `ProbabilityTheory.gilPelaezSymmetricCdf μ` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_gilPelaezSymmetricCdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    IsCdf (gilPelaezSymmetricCdf μ) := by
  rw [gilPelaezSymmetricCdf_eq_cdf_of_noAtoms]
  exact isCdf_cdf μ

/-- Complementary sign-balance identity for `ProbabilityTheory.gilPelaezSymmetricCdf`:
$\frac{1}{2} - \widetilde{F}_\mu(x) = \frac{1}{2}(\mu_{\mathbb{R}}((x, \infty)) -
\mu_{\mathbb{R}}((-\infty, x)))$. -/
theorem one_half_sub_gilPelaezSymmetricCdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    1 / 2 - gilPelaezSymmetricCdf μ x = (μ.real (Set.Ioi x) - μ.real (Set.Iio x)) / 2 := by
  rw [gilPelaezSymmetricCdf_apply, Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_eq_real]
  ring

end ProbabilityTheory

namespace MeasureTheory

/-! ### Fubini identity and oscillatory characteristic-function limit -/

private lemma integrable_exp_mul_I (μ : Measure ℝ) [IsFiniteMeasure μ] (ω x : ℝ) :
    Integrable (fun y : ℝ ↦ Complex.exp ((ω * (y - x) : ℝ) * Complex.I)) μ := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun y ↦ ?_)
  · exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const)).aestronglyMeasurable
  · rw [Complex.norm_exp_ofReal_mul_I]

/-- Fubini identity for the Gil–Pelaez oscillatory kernel on `[ε, T]` with `0 < ε ≤ T`:
$\int_\varepsilon^T \frac{\mathrm{Im}(e^{-i \omega x} \varphi_\mu(\omega))}{\omega}\,d\omega =
\int_{\mathbb{R}} \left(\int_\varepsilon^T \frac{\sin(\omega(y - x))}{\omega}\,d\omega\right)
d\mu(y)$. -/
theorem integral_im_exp_charFun_div_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) :
    ∫ ω in ε..T, (Complex.exp (-(Complex.I * ω * x)) * charFun μ ω).im / ω =
      ∫ y, (∫ ω in ε..T, Real.sin (ω * (y - x)) / ω) ∂μ := by
  have hint_fn : ∀ ω : ℝ,
      (Complex.exp (-(Complex.I * ω * x)) * charFun μ ω).im / ω =
        ∫ y, Real.sin (ω * (y - x)) / ω ∂μ := by
    intro ω
    rw [charFun_apply_real]
    have hmul : Complex.exp (-(Complex.I * ω * x)) * ∫ y, Complex.exp (ω * y * Complex.I) ∂μ =
        ∫ y, Complex.exp ((ω * (y - x) : ℝ) * Complex.I) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmul, ← Complex.imCLM_apply,
      ← (Complex.imCLM.integral_comp_comm (integrable_exp_mul_I μ ω x))]
    have him : (fun y : ℝ ↦ Complex.imCLM (Complex.exp ((ω * (y - x) : ℝ) * Complex.I))) =
        fun y : ℝ ↦ Real.sin (ω * (y - x)) := by
      funext y
      exact Complex.exp_ofReal_mul_I_im (ω * (y - x))
    rw [him, ← integral_div]
  simp_rw [hint_fn]
  have hprod_int : Integrable (Function.uncurry fun ω y : ℝ ↦ Real.sin (ω * (y - x)) / ω)
      ((volume.restrict (Set.uIoc ε T)).prod μ) := by
    rw [Set.uIoc_of_le hεT, ← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    have hmeas_lt : (volume.prod μ) (Set.Ioc ε T ×ˢ Set.univ) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top (measure_lt_top μ Set.univ)
    have _ : IsFiniteMeasure ((volume.prod μ).restrict (Set.Ioc ε T ×ˢ Set.univ)) :=
      ⟨by simpa using hmeas_lt⟩
    refine Integrable.of_bound ?_ (1 / ε) ?_
    · exact (Measurable.div (Real.measurable_sin.comp
        (measurable_fst.mul (measurable_snd.sub measurable_const)))
        measurable_fst).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
      have hω : ε < p.1 := hp.1.1
      have hω_pos : 0 < p.1 := hε.trans hω
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hω_pos]
      calc |Real.sin (p.1 * (p.2 - x))| / p.1
          ≤ 1 / p.1 := by gcongr; exact Real.abs_sin_le_one _
        _ ≤ 1 / ε := by gcongr
  exact intervalIntegral_integral_swap hprod_int

/-- Dominated-convergence limit of the Gil–Pelaez oscillatory characteristic integral for any
finite measure `μ` on `ℝ`:
$\int_\varepsilon^T \frac{\mathrm{Im}(e^{-i\omega x}\varphi_\mu(\omega))}{\omega}\,d\omega \to
\frac{\pi}{2}\bigl(\mu_{\mathbb{R}}((x, \infty)) - \mu_{\mathbb{R}}((-\infty, x))\bigr)$
as $(\varepsilon, T) \to (0^+, +\infty)$. -/
theorem tendsto_integral_im_exp_charFun_div (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
      ∫ ω in p.1..p.2, (Complex.exp (-(Complex.I * ω * x)) * charFun μ ω).im / ω)
      (𝓝[>] (0 : ℝ) ×ˢ atTop)
      (𝓝 ((Real.pi / 2) * (μ.real (Set.Ioi x) - μ.real (Set.Iio x)))) := by
  let l : Filter (ℝ × ℝ) := 𝓝[>] (0 : ℝ) ×ˢ atTop
  let F : ℝ × ℝ → ℝ → ℝ := fun p y ↦ ∫ ω in p.1..p.2, Real.sin (ω * (y - x)) / ω
  have hev_dom : ∀ᶠ p : ℝ × ℝ in l, p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ici (1 : ℝ) :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) (Ici_mem_atTop 1)
  have hev_eq : (fun p : ℝ × ℝ ↦
      ∫ ω in p.1..p.2, (Complex.exp (-(Complex.I * ω * x)) * charFun μ ω).im / ω) =ᶠ[l]
      fun p : ℝ × ℝ ↦ ∫ y, F p y ∂μ := by
    filter_upwards [hev_dom] with p hp
    exact integral_im_exp_charFun_div_eq μ x hp.1.1 (hp.1.2.le.trans hp.2)
  have hlim_rhs : Tendsto (fun p : ℝ × ℝ ↦ ∫ y, F p y ∂μ) l
      (𝓝 ((Real.pi / 2) * (μ.real (Set.Ioi x) - μ.real (Set.Iio x)))) := by
    have hmeas : ∀ᶠ p : ℝ × ℝ in l, AEStronglyMeasurable (F p) μ := by
      filter_upwards [hev_dom] with p hp
      have hle : p.1 ≤ p.2 := hp.1.2.le.trans hp.2
      have hrewrite : F p = fun y : ℝ ↦
          ∫ ω : ℝ, Real.sin (ω * (y - x)) / ω ∂(volume.restrict (Set.Ioc p.1 p.2)) := by
        funext y
        exact intervalIntegral.integral_of_le hle
      rw [hrewrite]
      have hsm : StronglyMeasurable
          (Function.uncurry fun ω y : ℝ ↦ Real.sin (ω * (y - x)) / ω) :=
        (Measurable.div (Real.measurable_sin.comp
          (measurable_fst.mul (measurable_snd.sub measurable_const)))
          measurable_fst).stronglyMeasurable
      exact hsm.integral_prod_left.aestronglyMeasurable
    have hbound : ∃ C : ℝ, ∀ᶠ p : ℝ × ℝ in l, ∀ᵐ y ∂μ, ‖F p y‖ ≤ C := by
      refine ⟨Real.pi + 4, ?_⟩
      filter_upwards [hev_dom] with p hp
      refine Eventually.of_forall fun y ↦ ?_
      have hle : p.1 ≤ p.2 := hp.1.2.le.trans hp.2
      have hcomm : F p y = ∫ ω in p.1..p.2, Real.sin ((y - x) * ω) / ω :=
        intervalIntegral.integral_congr fun ω _ ↦ by rw [mul_comm ω (y - x)]
      rw [Real.norm_eq_abs, hcomm]
      exact abs_integral_sin_mul_div_le hp.1.1 hle (y - x)
    have hpt : ∀ᵐ y ∂μ, Tendsto (fun p : ℝ × ℝ ↦ F p y) l
        (𝓝 ((Real.pi / 2) * Real.sign (y - x))) := by
      refine Eventually.of_forall fun y ↦ ?_
      have hlim := tendsto_integral_sin_mul_div_Ioc_atTop_nhds_zero (y - x)
      refine hlim.congr fun p ↦ ?_
      exact intervalIntegral.integral_congr fun ω _ ↦ by rw [mul_comm (y - x) ω]
    have hdct := tendsto_integral_filter_of_norm_le_const hmeas hbound hpt
    have hsign_int : ∫ y, (Real.pi / 2) * Real.sign (y - x) ∂μ =
        (Real.pi / 2) * (μ.real (Set.Ioi x) - μ.real (Set.Iio x)) := by
      rw [integral_const_mul]
      congr 1
      have hsplit : (fun y : ℝ ↦ Real.sign (y - x)) =
          fun y : ℝ ↦ (Set.Ioi x).indicator (1 : ℝ → ℝ) y -
            (Set.Iio x).indicator (1 : ℝ → ℝ) y := by
        funext y
        rcases lt_trichotomy y x with hy | rfl | hy
        · rw [Real.sign_of_neg (sub_neg.mpr hy),
            Set.indicator_of_notMem (Set.notMem_Ioi.mpr hy.le),
            Set.indicator_of_mem hy]
          simp
        · rw [sub_self, Real.sign_zero, Set.indicator_of_notMem (Set.notMem_Ioi.mpr le_rfl),
            Set.indicator_of_notMem (Set.notMem_Iio.mpr le_rfl), sub_zero]
        · rw [Real.sign_of_pos (sub_pos.mpr hy), Set.indicator_of_mem hy,
            Set.indicator_of_notMem (Set.notMem_Iio.mpr hy.le)]
          simp
      have hi1 : Integrable ((Set.Ioi x).indicator (1 : ℝ → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
      have hi2 : Integrable ((Set.Iio x).indicator (1 : ℝ → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Iio
      rw [hsplit, integral_sub hi1 hi2, integral_indicator_one measurableSet_Ioi,
        integral_indicator_one measurableSet_Iio]
    rwa [hsign_int] at hdct
  exact hlim_rhs.congr' hev_eq.symm

end MeasureTheory

namespace ProbabilityTheory

/-! ### Gil–Pelaez inversion theorem and continuity corollaries -/

/-- **Gil–Pelaez inversion theorem**: for any probability measure `μ` on `ℝ` and `x : ℝ`,
$\frac{1}{2} - \frac{1}{\pi}\int_\varepsilon^T
\frac{\mathrm{Im}(e^{-i\omega x}\varphi_\mu(\omega))}{\omega}\,d\omega \to \widetilde{F}_\mu(x)$
as $(\varepsilon, T) \to (0^+, +\infty)$. -/
theorem tendsto_gilPelaez_inversion (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ 1 / 2 -
      (∫ ω in p.1..p.2, (Complex.exp (-(Complex.I * ω * x)) * charFun μ ω).im / ω) / Real.pi)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (gilPelaezSymmetricCdf μ x)) := by
  have hlim := ((tendsto_integral_im_exp_charFun_div μ x).div_const Real.pi).const_sub (1 / 2 : ℝ)
  have heq : 1 / 2 - (Real.pi / 2 * (μ.real (Set.Ioi x) - μ.real (Set.Iio x))) / Real.pi =
      gilPelaezSymmetricCdf μ x := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsub := one_half_sub_gilPelaezSymmetricCdf μ x
    field_simp [hpi]
    linarith
  rwa [heq] at hlim

/-- Symmetric one-parameter Gil–Pelaez inversion along $\int_{1/T}^T$ as $T \to +\infty$. -/
theorem tendsto_gilPelaez_inversion_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto (fun T : ℝ ↦ 1 / 2 -
      (∫ ω in T⁻¹..T, (Complex.exp (-(Complex.I * ω * x)) * charFun μ ω).im / ω) / Real.pi)
      atTop (𝓝 (gilPelaezSymmetricCdf μ x)) := by
  have hinv : Tendsto (fun T : ℝ ↦ (T⁻¹, T)) atTop (𝓝[>] (0 : ℝ) ×ˢ atTop) :=
    Filter.Tendsto.prodMk (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)) tendsto_id
  have hc := (tendsto_gilPelaez_inversion μ x).comp hinv
  exact hc

/-- Gil–Pelaez inversion at any non-atomic point `μ {x} = 0` recovers `cdf μ x`. -/
theorem tendsto_gilPelaez_cdf_of_measure_singleton_eq_zero (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {x : ℝ} (hx : μ {x} = 0) :
    Tendsto (fun p : ℝ × ℝ ↦ 1 / 2 -
      (∫ ω in p.1..p.2, (Complex.exp (-(Complex.I * ω * x)) * charFun μ ω).im / ω) / Real.pi)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (cdf μ x)) := by
  rw [← gilPelaezSymmetricCdf_eq_cdf_of_measure_singleton_eq_zero μ hx]
  exact tendsto_gilPelaez_inversion μ x

/-- Gil–Pelaez inversion at any continuity point of `cdf μ` recovers `cdf μ x`. -/
theorem tendsto_gilPelaez_cdf_of_continuousAt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x : ℝ} (hcont : ContinuousAt (cdf μ) x) :
    Tendsto (fun p : ℝ × ℝ ↦ 1 / 2 -
      (∫ ω in p.1..p.2, (Complex.exp (-(Complex.I * ω * x)) * charFun μ ω).im / ω) / Real.pi)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (cdf μ x)) := by
  rw [← gilPelaezSymmetricCdf_eq_cdf_of_continuousAt μ hcont]
  exact tendsto_gilPelaez_inversion μ x

/-- Symmetric one-parameter Gil–Pelaez inversion along $\int_{1/T}^T$ recovers `cdf μ x` at any
continuity point of `cdf μ`. -/
theorem tendsto_gilPelaez_cdf_atTop_of_continuousAt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x : ℝ} (hcont : ContinuousAt (cdf μ) x) :
    Tendsto (fun T : ℝ ↦ 1 / 2 -
      (∫ ω in T⁻¹..T, (Complex.exp (-(Complex.I * ω * x)) * charFun μ ω).im / ω) / Real.pi)
      atTop (𝓝 (cdf μ x)) := by
  rw [← gilPelaezSymmetricCdf_eq_cdf_of_continuousAt μ hcont]
  exact tendsto_gilPelaez_inversion_atTop μ x

/-! ### Positive-support logarithmic specialization via imaginary powers -/

private lemma ofReal_cpow_mul_I {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (t : ℂ) ^ z = Complex.exp ((Real.log t : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le]

/-- Characteristic function of the log-pushforward of a measure `ν` concentrated on `(0, ∞)`:
$\varphi_{\log_*\nu}(\omega) = \int_{(0,\infty)} t^{i\omega}\,d\nu(t)$. -/
theorem charFun_map_log_eq_integral_cpow (ν : Measure ℝ) (hν : ∀ᵐ t ∂ν, 0 < t) (ω : ℝ) :
    charFun (ν.map Real.log) ω = ∫ t, (t : ℂ) ^ (Complex.I * ω) ∂ν := by
  rw [charFun_apply_real, integral_map (Real.measurable_log.aemeasurable)]
  · refine integral_congr_ae ?_
    filter_upwards [hν] with t ht
    rw [ofReal_cpow_mul_I ht]
    congr 1
    ring
  · exact (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable

private lemma ae_iff_preimage_log_Iio (ν : Measure ℝ) (hν : ∀ᵐ t ∂ν, 0 < t)
    {u : ℝ} (hu : 0 < u) :
    (Real.log ⁻¹' Set.Iio (Real.log u) : Set ℝ) =ᵐ[ν] Set.Iio u := by
  filter_upwards [hν] with t ht
  exact Real.log_lt_log_iff ht hu

private lemma ae_iff_preimage_log_Iic (ν : Measure ℝ) (hν : ∀ᵐ t ∂ν, 0 < t)
    {u : ℝ} (hu : 0 < u) :
    (Real.log ⁻¹' Set.Iic (Real.log u) : Set ℝ) =ᵐ[ν] Set.Iic u := by
  filter_upwards [hν] with t ht
  exact Real.log_le_log_iff ht hu

/-- Log-pushforward preservation of `ProbabilityTheory.gilPelaezSymmetricCdf` for measures
concentrated on `(0, ∞)` and `u > 0`. -/
theorem gilPelaezSymmetricCdf_map_log (ν : Measure ℝ) (hν : ∀ᵐ t ∂ν, 0 < t)
    {u : ℝ} (hu : 0 < u) :
    gilPelaezSymmetricCdf (ν.map Real.log) (Real.log u) = gilPelaezSymmetricCdf ν u := by
  rw [gilPelaezSymmetricCdf_apply, gilPelaezSymmetricCdf_apply,
    map_measureReal_apply Real.measurable_log measurableSet_Iio,
    map_measureReal_apply Real.measurable_log measurableSet_Iic]
  have h1 : ν.real (Real.log ⁻¹' Set.Iio (Real.log u)) = ν.real (Set.Iio u) := by
    rw [measureReal_def, measureReal_def, measure_congr (ae_iff_preimage_log_Iio ν hν hu)]
  have h2 : ν.real (Real.log ⁻¹' Set.Iic (Real.log u)) = ν.real (Set.Iic u) := by
    rw [measureReal_def, measureReal_def, measure_congr (ae_iff_preimage_log_Iic ν hν hu)]
  rw [h1, h2]

/-- Log-pushforward preservation of `ProbabilityTheory.cdf` for probability measures
concentrated on `(0, ∞)` and `u > 0`. -/
theorem cdf_map_log_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ t ∂ν, 0 < t)
    {u : ℝ} (hu : 0 < u) :
    cdf (ν.map Real.log) (Real.log u) = cdf ν u := by
  have _ : IsProbabilityMeasure (ν.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).mpr ‹_›
  rw [cdf_eq_real, cdf_eq_real,
    map_measureReal_apply Real.measurable_log measurableSet_Iic,
    measureReal_def, measureReal_def, measure_congr (ae_iff_preimage_log_Iic ν hν hu)]

/-- Gil–Pelaez imaginary-power inversion for probability measures concentrated on `(0, ∞)` and
thresholds `u > 0`:
$\frac{1}{2} - \frac{1}{\pi}\int_\varepsilon^T \frac{\mathrm{Im}\bigl(u^{-i\omega}
\int t^{i\omega}\,d\nu(t)\bigr)}{\omega}\,d\omega \to \widetilde{F}_\nu(u)$
as $(\varepsilon, T) \to (0^+, +\infty)$. -/
theorem tendsto_gilPelaez_rpow_of_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 < t) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun p : ℝ × ℝ ↦ 1 / 2 -
      (∫ ω in p.1..p.2,
        ((u : ℂ) ^ (-(Complex.I * ω)) * ∫ t, (t : ℂ) ^ (Complex.I * ω) ∂ν).im / ω) / Real.pi)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (gilPelaezSymmetricCdf ν u)) := by
  have _ : IsProbabilityMeasure (ν.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).mpr ‹_›
  have hlim := tendsto_gilPelaez_inversion (ν.map Real.log) (Real.log u)
  rw [gilPelaezSymmetricCdf_map_log ν hν hu] at hlim
  refine hlim.congr fun p ↦ ?_
  congr 2
  refine intervalIntegral.integral_congr fun ω _ ↦ ?_
  rw [charFun_map_log_eq_integral_cpow ν hν ω, ofReal_cpow_mul_I hu]
  congr 3
  ring_nf

/-- Gil–Pelaez imaginary-power inversion at any continuity point `u > 0` of `cdf ν` for
probability measures concentrated on `(0, ∞)`. -/
theorem tendsto_gilPelaez_rpow_cdf_of_continuousAt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ t ∂ν, 0 < t) {u : ℝ} (hu : 0 < u) (hcont : ContinuousAt (cdf ν) u) :
    Tendsto (fun p : ℝ × ℝ ↦ 1 / 2 -
      (∫ ω in p.1..p.2,
        ((u : ℂ) ^ (-(Complex.I * ω)) * ∫ t, (t : ℂ) ^ (Complex.I * ω) ∂ν).im / ω) / Real.pi)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (cdf ν u)) := by
  rw [← gilPelaezSymmetricCdf_eq_cdf_of_continuousAt ν hcont]
  exact tendsto_gilPelaez_rpow_of_pos ν hν hu

/-! ### Concrete examples: Dirac mass and exponential distribution -/

/-- At the point mass `0`, `gilPelaezSymmetricCdf (Measure.dirac 0) 0 = 1 / 2`. -/
theorem gilPelaezSymmetricCdf_dirac_zero :
    gilPelaezSymmetricCdf (Measure.dirac (0 : ℝ)) 0 = 1 / 2 := by
  rw [gilPelaezSymmetricCdf_apply, measureReal_def, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iic]
  simp

/-- `gilPelaezSymmetricCdf` strictly separates from `cdf` at the jump of `Measure.dirac 0`. -/
theorem gilPelaezSymmetricCdf_dirac_zero_ne_cdf :
    gilPelaezSymmetricCdf (Measure.dirac (0 : ℝ)) 0 ≠ cdf (Measure.dirac (0 : ℝ)) 0 := by
  rw [gilPelaezSymmetricCdf_dirac_zero, cdf_eq_real, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic]
  norm_num

/-- `gilPelaezSymmetricCdf (Measure.dirac 0)` is not right-continuous at `0` and hence does not
satisfy `ProbabilityTheory.IsCdf`. -/
theorem not_isCdf_gilPelaezSymmetricCdf_dirac :
    ¬ IsCdf (gilPelaezSymmetricCdf (Measure.dirac (0 : ℝ))) := by
  intro h
  have hrc : ContinuousWithinAt (gilPelaezSymmetricCdf (Measure.dirac (0 : ℝ))) (Set.Ici 0) 0 :=
    h.continuousWithinAt_Ici 0
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ),
      gilPelaezSymmetricCdf (Measure.dirac (0 : ℝ)) x = 1 := fun x hx ↦ by
    rw [gilPelaezSymmetricCdf_apply, measureReal_def, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Iio x from hx),
      Set.indicator_of_mem (show (0 : ℝ) ∈ Set.Iic x from (Set.mem_Ioi.mp hx).le)]
    norm_num
  have htend : Tendsto (gilPelaezSymmetricCdf (Measure.dirac (0 : ℝ))) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (heq x hx).symm)
  have hlim : Tendsto (gilPelaezSymmetricCdf (Measure.dirac (0 : ℝ))) (𝓝[>] 0)
      (𝓝 (gilPelaezSymmetricCdf (Measure.dirac (0 : ℝ)) 0)) :=
    (continuousWithinAt_Ioi_iff_Ici.mpr hrc)
  have hval := tendsto_nhds_unique hlim htend
  rw [gilPelaezSymmetricCdf_dirac_zero] at hval
  norm_num at hval

/-- Gil–Pelaez imaginary-power inversion applied to the exponential distribution `expMeasure r`
(`r > 0`) recovers `1 - Real.exp (-(r * u))` for all `u > 0`. -/
theorem tendsto_gilPelaez_rpow_expMeasure {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Tendsto (fun p : ℝ × ℝ ↦ 1 / 2 -
      (∫ ω in p.1..p.2,
        ((u : ℂ) ^ (-(Complex.I * ω)) * ∫ t, (t : ℂ) ^ (Complex.I * ω) ∂(expMeasure r)).im / ω) /
        Real.pi)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (1 - Real.exp (-(r * u)))) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : NullSingletonClass (expMeasure r) := TauCeti.Probability.nullSingletonClass_expMeasure r
  have hcont : ContinuousAt (cdf (expMeasure r)) u :=
    (Measure.continuous_cdf_of_noAtoms (expMeasure r)).continuousAt
  have hlim := tendsto_gilPelaez_rpow_cdf_of_continuousAt (expMeasure r)
    (TauCeti.Probability.ae_pos_expMeasure r) hu hcont
  rwa [cdf_expMeasure_eq hr u, ite_eq_left hu.le] at hlim

end ProbabilityTheory
