module

public import PaperLib.Probability.GaussianTail.SzarekWerner

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Log-Scale Metropolis Acceptance, Gaussian Acceptance Moments, and Optimal Scaling

Log-scale Metropolis acceptance function, exact expectations of Gaussian Metropolis–Hastings
acceptance observables, Mills-ratio calculus of the longitudinal second-moment function, and
existence and uniqueness of optimal scaling maximizers.

## Main declarations

- `ProbabilityTheory.mhLogAccept` (`_def`, `_apply`, `_nonneg`, `_le_one`, `_of_nonneg`,
  `_of_nonpos`, `continuous_mhLogAccept`, `lipschitzWith_mhLogAccept`),
  `ProbabilityTheory.mhLogAcceptDeriv` (`_def`, `_apply`), and
  `ProbabilityTheory.abs_mhLogAccept_sub_sub_mul_le`.
- `ProbabilityTheory.gaussianAcceptSecondMoment` (`_def`, `_apply`),
  `ProbabilityTheory.integral_mhLogAccept_gaussianReal`,
  `ProbabilityTheory.integral_sub_mul_mhLogAccept_gaussianReal`,
  `ProbabilityTheory.integral_sq_sub_mul_mhLogAccept_gaussianReal`,
  `ProbabilityTheory.gaussianAcceptSecondMoment_pos`,
  `ProbabilityTheory.integral_sub_mul_exp_indicator_lt_zero_gaussianReal`, and `HasLaw` corollaries.
- `ProbabilityTheory.gaussianAcceptSecondMoment_zero`,
  `ProbabilityTheory.hasDerivAt_gaussianAcceptSecondMoment`,
  `ProbabilityTheory.deriv_gaussianAcceptSecondMoment_neg`,
  `ProbabilityTheory.strictAntiOn_gaussianAcceptSecondMoment`,
  `ProbabilityTheory.gaussianAcceptSecondMoment_lt_two_mul_cdf`.
- `ProbabilityTheory.powerGaussianTail` (`_def`, `_apply`),
  `ProbabilityTheory.existsUnique_powerGaussianTail_root`,
  `ProbabilityTheory.isStrictMaxOn_powerGaussianTail`,
  `ProbabilityTheory.existsUnique_longitudinalSpeed_root`,
  `ProbabilityTheory.isStrictMaxOn_longitudinalSpeed`.

## References

* Nayef Shkeir, Tobias Grafke, *Optimal scaling and curvature correction for constrained MCMC on
  spheres*, arXiv:2610.17946 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### Log-scale Metropolis acceptance function -/

/-- Log-scale Metropolis acceptance function $\alpha(x) = \min(1, e^x)$. -/
def mhLogAccept (x : ℝ) : ℝ := min 1 (Real.exp x)

/-- Defining formula for `ProbabilityTheory.mhLogAccept`. -/
theorem mhLogAccept_def : mhLogAccept = fun x : ℝ ↦ min 1 (Real.exp x) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.mhLogAccept`. -/
@[simp, grind =]
theorem mhLogAccept_apply (x : ℝ) : mhLogAccept x = min 1 (Real.exp x) := by rfl

/-- At the origin, `ProbabilityTheory.mhLogAccept` equals $1$. -/
theorem mhLogAccept_zero : mhLogAccept 0 = 1 := by simp [mhLogAccept]

/-- `ProbabilityTheory.mhLogAccept` is strictly positive on $\mathbb{R}$. -/
theorem mhLogAccept_pos (x : ℝ) : 0 < mhLogAccept x := lt_min zero_lt_one (Real.exp_pos x)

/-- `ProbabilityTheory.mhLogAccept` is nonnegative on $\mathbb{R}$. -/
theorem mhLogAccept_nonneg (x : ℝ) : 0 ≤ mhLogAccept x := (mhLogAccept_pos x).le

/-- `ProbabilityTheory.mhLogAccept` is bounded above by $1$ on $\mathbb{R}$. -/
theorem mhLogAccept_le_one (x : ℝ) : mhLogAccept x ≤ 1 := min_le_left 1 (Real.exp x)

/-- On $[0, \infty)$, `ProbabilityTheory.mhLogAccept` equals $1$. -/
theorem mhLogAccept_of_nonneg {x : ℝ} (hx : 0 ≤ x) : mhLogAccept x = 1 :=
  min_eq_left (Real.one_le_exp hx)

/-- On $(-\infty, 0]$, `ProbabilityTheory.mhLogAccept` equals $e^x$. -/
theorem mhLogAccept_of_nonpos {x : ℝ} (hx : x ≤ 0) : mhLogAccept x = Real.exp x :=
  min_eq_right (Real.exp_le_one_iff.mpr hx)

/-- `ProbabilityTheory.mhLogAccept` is monotonically nondecreasing on $\mathbb{R}$. -/
theorem monotone_mhLogAccept : Monotone mhLogAccept :=
  fun _ _ hxy ↦ min_le_min_left 1 (Real.exp_le_exp.mpr hxy)

/-- `ProbabilityTheory.mhLogAccept` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_mhLogAccept : Continuous mhLogAccept := continuous_const.min Real.continuous_exp

/-- `ProbabilityTheory.mhLogAccept` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_mhLogAccept : LipschitzWith 1 mhLogAccept := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr (monotone_mhLogAccept hxy)),
    abs_of_nonpos (sub_nonpos.mpr hxy)]
  rcases le_total 0 x with hx0 | hx0
  · rw [mhLogAccept_of_nonneg hx0, mhLogAccept_of_nonneg (hx0.trans hxy), sub_self]; linarith
  · have hexp_lip : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := fun a b hab hb0 ↦
      by
        have hd := ((convex_Iic 0).lipschitzOnWith_of_nnNorm_deriv_le
          (fun _ _ ↦ Real.differentiableAt_exp) fun z hz ↦ by
            rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos z), NNReal.coe_one]; exact Real.exp_le_one_iff.mpr hz
          ).dist_le_mul a (hab.trans hb0) b hb0
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
          abs_of_nonpos (sub_nonpos.mpr hab)] at hd; linarith
    rcases le_total y 0 with hy0 | hy0
    · rw [mhLogAccept_of_nonpos hx0, mhLogAccept_of_nonpos hy0]; linarith [hexp_lip x y hxy hy0]
    · rw [mhLogAccept_of_nonpos hx0, mhLogAccept_of_nonneg hy0]
      linarith [hexp_lip x 0 hx0 le_rfl, Real.exp_zero]

/-- Pointwise derivative representative $g(x) = e^x \mathbf{1}_{(-\infty, 0)}(x)$ of
`ProbabilityTheory.mhLogAccept` away from the kink at the origin. -/
def mhLogAcceptDeriv (x : ℝ) : ℝ := if x < 0 then Real.exp x else 0

/-- Defining formula for `ProbabilityTheory.mhLogAcceptDeriv`. -/
theorem mhLogAcceptDeriv_def :
    mhLogAcceptDeriv = fun x : ℝ ↦ if x < 0 then Real.exp x else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.mhLogAcceptDeriv`. -/
@[simp, grind =]
theorem mhLogAcceptDeriv_apply (x : ℝ) :
    mhLogAcceptDeriv x = if x < 0 then Real.exp x else 0 := by rfl

/-- `ProbabilityTheory.mhLogAcceptDeriv` is nonnegative on $\mathbb{R}$. -/
theorem mhLogAcceptDeriv_nonneg (x : ℝ) : 0 ≤ mhLogAcceptDeriv x := by
  rw [mhLogAcceptDeriv_apply]; split_ifs <;> positivity

/-- `ProbabilityTheory.mhLogAcceptDeriv` is bounded above by $1$ on $\mathbb{R}$. -/
theorem mhLogAcceptDeriv_le_one (x : ℝ) : mhLogAcceptDeriv x ≤ 1 := by
  rw [mhLogAcceptDeriv_apply]; split_ifs with hx
  · exact Real.exp_le_one_iff.mpr hx.le
  · exact zero_le_one

private lemma sign_mono_anti_max {f f' : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hderiv : ∀ x > 0, HasDerivAt f (f' x) x)
    (hpos : ∀ t ∈ Set.Ioo 0 x₀, 0 < f' t) (hneg : ∀ t ∈ Set.Ioi x₀, f' t < 0)
    {x : ℝ} (hx : 0 < x) (hne : x ≠ x₀) : f x < f x₀ := by
  have hcont : ContinuousOn f (Set.Ioi 0) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (strictMonoOn_of_deriv_pos (convex_Ioc 0 x₀) (hcont.mono Set.Ioc_subset_Ioi_self)
      fun t ht ↦ by rw [interior_Ioc] at ht; rw [(hderiv t ht.1).deriv]; exact hpos t ht)
      ⟨hx, hlt.le⟩ ⟨hx₀, le_rfl⟩ hlt
  · exact (strictAntiOn_of_deriv_neg (convex_Ici x₀) (hcont.mono fun t ht ↦ hx₀.trans_le ht)
      fun t ht ↦ by rw [interior_Ici] at ht; rw [(hderiv t (hx₀.trans ht)).deriv]; exact hneg t ht)
      le_rfl hgt.le hgt

private lemma exp_sub_exp_sub_mul_bounds {x h : ℝ} (hx : x ≤ 0) (hxh : x + h ≤ 0) :
    0 ≤ Real.exp (x + h) - Real.exp x - h * Real.exp x ∧
      Real.exp (x + h) - Real.exp x - h * Real.exp x ≤ h ^ 2 / 2 := by
  refine ⟨by rw [Real.exp_add]; nlinarith [Real.add_one_le_exp h, Real.exp_pos x], ?_⟩
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  let φ : ℝ → ℝ := fun t ↦
    Real.exp (x + h) - Real.exp t - (x + h - t) * Real.exp t - (x + h - t) ^ 2 / 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((x + h - t) * (1 - Real.exp t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + h - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (x + h)
    have h3 : HasDerivAt (fun s : ℝ ↦ (x + h - s) ^ 2 / 2) (-(x + h - t)) t :=
      ((h1.pow 2).div_const 2).congr_deriv (by ring)
    exact ((((hasDerivAt_const t (Real.exp (x + h))).fun_sub (Real.hasDerivAt_exp t)).fun_sub
      (h1.fun_mul (Real.hasDerivAt_exp t))).fun_sub h3).congr_deriv (by ring)
  have hφ_cont : Continuous φ := Differentiable.continuous fun t ↦ (hφ_deriv t).differentiableAt
  have hφ_end : φ (x + h) = 0 := by dsimp only [φ]; ring
  have hφ_start : φ x = Real.exp (x + h) - Real.exp x - h * Real.exp x - h ^ 2 / 2 := by
    dsimp only [φ]; ring
  rcases lt_or_gt_of_ne hh with hh_neg | hh_pos
  · have hb := (antitoneOn_of_deriv_nonpos (convex_Icc (x + h) x) hφ_cont.continuousOn
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hφ_deriv t).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1.le)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (ht.2.le.trans hx))))
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    rw [hφ_end, hφ_start] at hb; linarith
  · have hb := (monotoneOn_of_deriv_nonneg (convex_Icc x (x + h)) hφ_cont.continuousOn
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hφ_deriv t).deriv]
        exact mul_nonneg (sub_nonneg.mpr ht.2.le)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (ht.2.le.trans hxh))))
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    rw [hφ_start, hφ_end] at hb; linarith

/-- **Kink Taylor remainder inequality** for `ProbabilityTheory.mhLogAccept`: for all
$x, h \in \mathbb{R}$,
$|\alpha(x + h) - \alpha(x) - h\,\alpha'(x)| \le
\frac{1}{2} h^2 + 2 |h| \mathbf{1}_{\{|x| \le |h|\}}$. -/
theorem abs_mhLogAccept_sub_sub_mul_le (x h : ℝ) :
    |mhLogAccept (x + h) - mhLogAccept x - h * mhLogAcceptDeriv x| ≤
      h ^ 2 / 2 + 2 * |h| * (if |x| ≤ |h| then 1 else 0) := by
  split_ifs with hcond
  · rw [mul_one]
    have hlip : |mhLogAccept (x + h) - mhLogAccept x| ≤ |h| := by
      simpa [Real.dist_eq] using lipschitzWith_mhLogAccept.dist_le_mul (x + h) x
    have hder : |h * mhLogAcceptDeriv x| ≤ |h| := by
      rw [abs_mul, abs_of_nonneg (mhLogAcceptDeriv_nonneg x)]
      exact mul_le_of_le_one_right (abs_nonneg h) (mhLogAcceptDeriv_le_one x)
    linarith [abs_sub (mhLogAccept (x + h) - mhLogAccept x) (h * mhLogAcceptDeriv x),
      show (0 : ℝ) ≤ h ^ 2 / 2 by positivity]
  · rw [mul_zero, add_zero]; push Not at hcond
    rcases lt_or_ge x 0 with hx | hx
    · have hxh : x + h < 0 := by linarith [abs_of_neg hx, le_abs_self h]
      rw [mhLogAccept_of_nonpos hx.le, mhLogAccept_of_nonpos hxh.le, mhLogAcceptDeriv_apply]
      split_ifs with hx'
      · obtain ⟨h0, hup⟩ := exp_sub_exp_sub_mul_bounds hx.le hxh.le; rwa [abs_of_nonneg h0]
      · exact absurd hx hx'
    · have hxh : 0 < x + h := by linarith [abs_of_nonneg hx, neg_abs_le h]
      rw [mhLogAccept_of_nonneg hx, mhLogAccept_of_nonneg hxh.le, mhLogAcceptDeriv_apply]
      split_ifs with hx'
      · exact absurd hx (not_le.mpr hx')
      · simp only [mul_zero, sub_self, abs_zero]; positivity

/-! ### Gaussian Metropolis acceptance moments -/

/-- Longitudinal second-moment acceptance function
$K(\sigma) = (2 + \sigma^2 / 2)\,\Phi(-\sigma / 2) - \sigma\,\phi(\sigma / 2)$ for Gaussian
random-walk Metropolis proposals. -/
def gaussianAcceptSecondMoment (σ : ℝ) : ℝ :=
  (2 + σ ^ 2 / 2) * cdf (gaussianReal 0 1) (-σ / 2) - σ * gaussianPDFReal 0 1 (σ / 2)

/-- Defining formula for `ProbabilityTheory.gaussianAcceptSecondMoment`. -/
theorem gaussianAcceptSecondMoment_def :
    gaussianAcceptSecondMoment = fun σ : ℝ ↦
      (2 + σ ^ 2 / 2) * cdf (gaussianReal 0 1) (-σ / 2) - σ * gaussianPDFReal 0 1 (σ / 2) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianAcceptSecondMoment`. -/
@[simp, grind =]
theorem gaussianAcceptSecondMoment_apply (σ : ℝ) :
    gaussianAcceptSecondMoment σ =
      (2 + σ ^ 2 / 2) * cdf (gaussianReal 0 1) (-σ / 2) - σ * gaussianPDFReal 0 1 (σ / 2) := by rfl

private lemma gaussianPDFReal_mul_exp_tilt (a x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (a * x - a ^ 2 / 2) = gaussianPDFReal a 1 x := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma setIntegral_gaussianReal_zero_one_eq {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℝ → ℝ) :
    ∫ x in s, f x ∂gaussianReal 0 1 = ∫ x in s, gaussianPDFReal 0 1 x * f x := by
  rw [← integral_indicator hs, integral_gaussianReal_eq_integral_smul (μ := 0) one_ne_zero,
    ← integral_indicator hs]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])

private lemma integrable_sub_pow_mul_gaussianPDFReal (m : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x - m) ^ n * gaussianPDFReal m 1 x) volume := by
  have hp : Integrable (fun x : ℝ ↦ ((Polynomial.X - Polynomial.C m) ^ n).eval x)
      (gaussianReal m 1) :=
    TauCeti.integrable_eval_of_forall_integrable_pow
      (fun k ↦ TauCeti.integrable_pow_gaussianReal m 1 k) _
  exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := m) one_ne_zero).mp hp).congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])

private lemma integrableOn_const_mul_sub_pow_gaussianPDFReal (c m : ℝ) (n : ℕ) (s : Set ℝ) :
    IntegrableOn (fun x : ℝ ↦ c * ((x - m) ^ n * gaussianPDFReal m 1 x)) s :=
  ((integrable_sub_pow_mul_gaussianPDFReal m n).const_mul c).integrableOn

private lemma integral_Iic_gaussianPDFReal_eq_cdf (m b : ℝ) :
    ∫ x in Set.Iic b, gaussianPDFReal m 1 x = cdf (gaussianReal 0 1) (b - m) := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal m one_ne_zero b,
    ← TauCeti.Probability.cdf_gaussianReal_eq m one_ne_zero b,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m one_ne_zero b]; simp

private lemma integral_Ioi_gaussianPDFReal_eq_cdf' (m b : ℝ) :
    ∫ x in Set.Ioi b, gaussianPDFReal m 1 x = cdf (gaussianReal 0 1) (m - b) := by
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf m one_ne_zero b]; simp

private lemma integral_Iic_sub_mul_gaussianPDFReal (m b : ℝ) :
    ∫ x in Set.Iic b, (x - m) * gaussianPDFReal m 1 x = -gaussianPDFReal 0 1 (b - m) := by
  have hderiv : ∀ x ∈ Set.Iic b,
      HasDerivAt (fun y : ℝ ↦ -gaussianPDFReal 0 1 (y - m))
        ((x - m) * gaussianPDFReal m 1 x) x := fun x _ ↦ by
    refine (((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (x - m)).comp x
      ((hasDerivAt_id x).sub_const m)).neg).congr_deriv ?_
    have hshift : gaussianPDFReal 0 1 (x - m) = gaussianPDFReal m 1 x := by
      rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m 1 x]; simp
    simp only [sub_zero, NNReal.coe_one, div_one, hshift]; ring
  have hlim : Tendsto (fun x : ℝ ↦ -gaussianPDFReal 0 1 (x - m)) atBot (𝓝 0) := by
    have hbot := (TauCeti.Probability.tendsto_mul_gaussianPDFReal_cocompact 0 1).mono_left
      _root_.atBot_le_cocompact
    have hprod : Tendsto (fun y : ℝ ↦ y⁻¹ * (y * gaussianPDFReal 0 1 y)) atBot (𝓝 0) := by
      simpa using tendsto_inv_atBot_zero.mul hbot
    have hphi0 : Tendsto (fun y : ℝ ↦ -gaussianPDFReal 0 1 y) atBot (𝓝 0) := by
      simpa using (hprod.congr' (by
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
        exact inv_mul_cancel_left₀ hy.ne (gaussianPDFReal 0 1 y))).neg
    exact (hphi0.comp (tendsto_atBot_add_const_right _ (-m) tendsto_id)).congr
      fun x ↦ by dsimp only [Function.comp_def, id]; rw [sub_eq_add_neg]
  have hint : IntegrableOn (fun x : ℝ ↦ (x - m) * gaussianPDFReal m 1 x) (Set.Iic b) := by
    simpa [pow_one] using (integrable_sub_pow_mul_gaussianPDFReal m 1).integrableOn
  rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hlim, sub_zero]

private lemma integral_Ioi_sub_mul_gaussianPDFReal (m b : ℝ) :
    ∫ x in Set.Ioi b, (x - m) * gaussianPDFReal m 1 x = gaussianPDFReal 0 1 (b - m) := by
  have hfull : ∫ x : ℝ, (x - m) * gaussianPDFReal m 1 x = 0 := by
    have h : ∫ x : ℝ, (x - m) ∂gaussianReal m 1 = 0 := by
      rw [integral_sub (by simpa using TauCeti.integrable_pow_gaussianReal m 1 1)
        (integrable_const m), integral_id_gaussianReal, integral_const]; simp
    rw [integral_gaussianReal_eq_integral_smul (μ := m) one_ne_zero] at h
    simpa only [smul_eq_mul, mul_comm] using h
  have hint := integrable_sub_pow_mul_gaussianPDFReal m 1; simp only [pow_one] at hint
  have hsplit := integral_add_compl (s := Set.Iic b) measurableSet_Iic hint
  rw [Set.compl_Iic, integral_Iic_sub_mul_gaussianPDFReal, hfull] at hsplit; linarith

private lemma integral_Iic_sq_sub_mul_gaussianPDFReal (m b : ℝ) :
    ∫ x in Set.Iic b, (x - m) ^ 2 * gaussianPDFReal m 1 x =
      cdf (gaussianReal 0 1) (b - m) - (b - m) * gaussianPDFReal 0 1 (b - m) := by
  have hderiv : ∀ x ∈ Set.Iic b,
      HasDerivAt (fun y : ℝ ↦ -(y - m) * gaussianPDFReal 0 1 (y - m))
        (((x - m) ^ 2 - 1) * gaussianPDFReal m 1 x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - m) 1 x := (hasDerivAt_id x).sub_const m
    have h2 : HasDerivAt (fun y : ℝ ↦ -(y - m)) (-1) x := h1.neg
    refine (h2.fun_mul
      ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (x - m)).comp x h1)).congr_deriv ?_
    have hshift : gaussianPDFReal 0 1 (x - m) = gaussianPDFReal m 1 x := by
      rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m 1 x]; simp
    simp only [Function.comp_def, sub_zero, NNReal.coe_one, div_one, hshift]; ring
  have hlim : Tendsto (fun x : ℝ ↦ -(x - m) * gaussianPDFReal 0 1 (x - m)) atBot (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ x - m) atBot atBot :=
      tendsto_atBot_add_const_right _ (-m) tendsto_id
    have h := ((TauCeti.Probability.tendsto_mul_gaussianPDFReal_cocompact 0 1).mono_left
      _root_.atBot_le_cocompact).neg.comp hsub
    rw [neg_zero] at h; exact h.congr fun x ↦ by dsimp only [Function.comp_def]; ring
  have hint2 := (integrable_sub_pow_mul_gaussianPDFReal m 2).integrableOn (s := Set.Iic b)
  have hint0 : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal m 1 x) (Set.Iic b) := by
    simpa using (integrable_sub_pow_mul_gaussianPDFReal m 0).integrableOn
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    ((hint2.sub hint0).congr_fun (fun x _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Iic)
    hlim
  rw [(setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by ring).trans (integral_sub hint2 hint0),
    integral_Iic_gaussianPDFReal_eq_cdf, sub_zero] at hftc; linarith

private lemma integral_Ioi_sq_sub_mul_gaussianPDFReal (m b : ℝ) :
    ∫ x in Set.Ioi b, (x - m) ^ 2 * gaussianPDFReal m 1 x =
      cdf (gaussianReal 0 1) (m - b) + (b - m) * gaussianPDFReal 0 1 (b - m) := by
  have hfull : ∫ x : ℝ, (x - m) ^ 2 * gaussianPDFReal m 1 x = 1 := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m 1 1
    have h1 : (2 * 1 - 1 : ℕ).doubleFactorial = 1 := by norm_num [Nat.doubleFactorial]
    rw [h1, Nat.mul_one, integral_gaussianReal_eq_integral_smul (μ := m) one_ne_zero] at h
    simpa [smul_eq_mul, mul_comm] using h
  have hsplit := integral_add_compl (s := Set.Iic b) measurableSet_Iic
    (integrable_sub_pow_mul_gaussianPDFReal m 2)
  rw [Set.compl_Iic, integral_Iic_sq_sub_mul_gaussianPDFReal, hfull] at hsplit
  have hcdf := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (b - m); rw [neg_sub] at hcdf
  linarith

private lemma integrable_poly_mul_mhLogAccept_gaussianReal (a : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x - a / 2) ^ n * mhLogAccept (a * x - a ^ 2 / 2))
      (gaussianReal 0 1) := by
  have hp : Integrable (fun x : ℝ ↦ |x - a / 2| ^ n) (gaussianReal 0 1) :=
    (TauCeti.integrable_eval_of_forall_integrable_pow
      (fun k ↦ TauCeti.integrable_pow_gaussianReal 0 1 k)
      ((Polynomial.X - Polynomial.C (a / 2)) ^ n)).norm.congr (ae_of_all _ fun x ↦ by simp)
  refine hp.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (mhLogAccept_nonneg _)]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) n) (mhLogAccept_le_one _)

private lemma integral_gaussianReal_neg_subst (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    ∫ x, f (-x) ∂gaussianReal 0 1 = ∫ x, f x ∂gaussianReal 0 1 :=
  (⟨measurable_neg.aemeasurable, IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp)⟩ :
    HasLaw (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1)).integral_comp hf

private lemma integral_poly_mhLogAccept_split {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ∫ x, (x - b / 2) ^ n * mhLogAccept (b * x - b ^ 2 / 2) ∂gaussianReal 0 1 =
      (∫ x in Set.Iic (b / 2), (x - b / 2) ^ n * gaussianPDFReal b 1 x) +
        ∫ x in Set.Ioi (b / 2), (x - b / 2) ^ n * gaussianPDFReal 0 1 x := by
  rw [← integral_add_compl (s := Set.Iic (b / 2)) measurableSet_Iic
      (integrable_poly_mul_mhLogAccept_gaussianReal b n), Set.compl_Iic,
    setIntegral_gaussianReal_zero_one_eq measurableSet_Iic,
    setIntegral_gaussianReal_zero_one_eq measurableSet_Ioi]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rw [mhLogAccept_of_nonpos (by nlinarith [Set.mem_Iic.mp hx]),
      show gaussianPDFReal 0 1 x * ((x - b / 2) ^ n * Real.exp (b * x - b ^ 2 / 2)) =
        (x - b / 2) ^ n * (gaussianPDFReal 0 1 x * Real.exp (b * x - b ^ 2 / 2)) by ring,
      gaussianPDFReal_mul_exp_tilt]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [mhLogAccept_of_nonneg (by nlinarith [Set.mem_Ioi.mp hx])]; ring

/-- **Gaussian Metropolis acceptance rate**: for $Z \sim \mathcal{N}(0, 1)$ and any
$a \in \mathbb{R}$, $\mathbb{E}[\min(1, e^{a Z - a^2 / 2})] = 2\,\Phi(-|a| / 2)$. -/
theorem integral_mhLogAccept_gaussianReal (a : ℝ) :
    ∫ x, mhLogAccept (a * x - a ^ 2 / 2) ∂gaussianReal 0 1 =
      2 * cdf (gaussianReal 0 1) (-|a| / 2) := by
  have hnn : ∀ {b : ℝ}, 0 ≤ b →
      ∫ x, mhLogAccept (b * x - b ^ 2 / 2) ∂gaussianReal 0 1 =
        2 * cdf (gaussianReal 0 1) (-b / 2) := fun {b} hb ↦ by
    have h0 := integral_poly_mhLogAccept_split hb 0
    simp only [pow_zero, one_mul, integral_Iic_gaussianPDFReal_eq_cdf,
      integral_Ioi_gaussianPDFReal_eq_cdf'] at h0
    rw [h0]; ring_nf
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]; exact hnn ha
  · rw [abs_of_neg ha, ← hnn (neg_nonneg.mpr ha.le),
      ← integral_gaussianReal_neg_subst (fun x ↦ mhLogAccept (-a * x - (-a) ^ 2 / 2)) (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; congr 1; ring)

/-- **Centered first-moment cancellation**: for $Z \sim \mathcal{N}(0, 1)$ and any
$a \in \mathbb{R}$, $\mathbb{E}[(Z - a / 2)\,\min(1, e^{a Z - a^2 / 2})] = 0$. -/
theorem integral_sub_mul_mhLogAccept_gaussianReal (a : ℝ) :
    ∫ x, (x - a / 2) * mhLogAccept (a * x - a ^ 2 / 2) ∂gaussianReal 0 1 = 0 := by
  have hnn : ∀ {b : ℝ}, 0 ≤ b →
      ∫ x, (x - b / 2) * mhLogAccept (b * x - b ^ 2 / 2) ∂gaussianReal 0 1 = 0 := fun {b} hb ↦ by
    have h1 := integral_poly_mhLogAccept_split hb 1; simp only [pow_one] at h1; rw [h1]
    have hL : (fun x : ℝ ↦ (x - b / 2) * gaussianPDFReal b 1 x) =
        fun x ↦ 1 * ((x - b) ^ 1 * gaussianPDFReal b 1 x) +
          (b / 2) * ((x - b) ^ 0 * gaussianPDFReal b 1 x) := funext fun x ↦ by ring
    have hR : (fun x : ℝ ↦ (x - b / 2) * gaussianPDFReal 0 1 x) =
        fun x ↦ 1 * ((x - 0) ^ 1 * gaussianPDFReal 0 1 x) -
          (b / 2) * ((x - 0) ^ 0 * gaussianPDFReal 0 1 x) := funext fun x ↦ by ring
    rw [hL, integral_add (integrableOn_const_mul_sub_pow_gaussianPDFReal 1 b 1 _)
        (integrableOn_const_mul_sub_pow_gaussianPDFReal (b / 2) b 0 _),
      hR, integral_sub (integrableOn_const_mul_sub_pow_gaussianPDFReal 1 0 1 _)
        (integrableOn_const_mul_sub_pow_gaussianPDFReal (b / 2) 0 0 _)]
    simp only [one_mul, pow_one, pow_zero, integral_const_mul,
      integral_Iic_sub_mul_gaussianPDFReal, integral_Iic_gaussianPDFReal_eq_cdf,
      integral_Ioi_sub_mul_gaussianPDFReal, integral_Ioi_gaussianPDFReal_eq_cdf']
    rw [show b / 2 - b = -(b / 2) by ring, show 0 - b / 2 = -(b / 2) by ring, sub_zero,
      TauCeti.Probability.gaussianPDFReal_zero_neg]; ring
  rcases le_or_gt 0 a with ha | ha
  · exact hnn ha
  · have h := hnn (neg_nonneg.mpr ha.le)
    rw [← integral_gaussianReal_neg_subst
      (fun x ↦ (x - (-a) / 2) * mhLogAccept (-a * x - (-a) ^ 2 / 2)) (by fun_prop)] at h
    have hcongr : ∫ x, (-x - (-a) / 2) * mhLogAccept (-a * -x - (-a) ^ 2 / 2) ∂gaussianReal 0 1 =
        -(∫ x, (x - a / 2) * mhLogAccept (a * x - a ^ 2 / 2) ∂gaussianReal 0 1) := by
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [show -a * -x - (-a) ^ 2 / 2 = a * x - a ^ 2 / 2 by ring]; ring
    linarith

private lemma integral_sq_sub_mul_mhLogAccept_gaussianReal_nonneg {b : ℝ} (hb : 0 ≤ b) :
    ∫ x, (x - b / 2) ^ 2 * mhLogAccept (b * x - b ^ 2 / 2) ∂gaussianReal 0 1 =
      gaussianAcceptSecondMoment b := by
  rw [integral_poly_mhLogAccept_split hb 2]
  have hL : (fun x : ℝ ↦ (x - b / 2) ^ 2 * gaussianPDFReal b 1 x) =
      fun x ↦ (1 * ((x - b) ^ 2 * gaussianPDFReal b 1 x) +
        b * ((x - b) ^ 1 * gaussianPDFReal b 1 x)) +
        (b ^ 2 / 4) * ((x - b) ^ 0 * gaussianPDFReal b 1 x) := funext fun x ↦ by ring
  have hR : (fun x : ℝ ↦ (x - b / 2) ^ 2 * gaussianPDFReal 0 1 x) =
      fun x ↦ (1 * ((x - 0) ^ 2 * gaussianPDFReal 0 1 x) -
        b * ((x - 0) ^ 1 * gaussianPDFReal 0 1 x)) +
        (b ^ 2 / 4) * ((x - 0) ^ 0 * gaussianPDFReal 0 1 x) := funext fun x ↦ by ring
  have haddL := integral_add
    ((integrableOn_const_mul_sub_pow_gaussianPDFReal 1 b 2 (Set.Iic (b / 2))).add
      (integrableOn_const_mul_sub_pow_gaussianPDFReal b b 1 _))
    (integrableOn_const_mul_sub_pow_gaussianPDFReal (b ^ 2 / 4) b 0 _)
  have haddR := integral_add
    ((integrableOn_const_mul_sub_pow_gaussianPDFReal 1 0 2 (Set.Ioi (b / 2))).sub
      (integrableOn_const_mul_sub_pow_gaussianPDFReal b 0 1 _))
    (integrableOn_const_mul_sub_pow_gaussianPDFReal (b ^ 2 / 4) 0 0 _)
  simp only [Pi.add_apply, Pi.sub_apply] at haddL haddR
  rw [hL, haddL, integral_add (integrableOn_const_mul_sub_pow_gaussianPDFReal 1 b 2 _)
      (integrableOn_const_mul_sub_pow_gaussianPDFReal b b 1 _),
    hR, haddR, integral_sub (integrableOn_const_mul_sub_pow_gaussianPDFReal 1 0 2 _)
      (integrableOn_const_mul_sub_pow_gaussianPDFReal b 0 1 _)]
  simp only [one_mul, pow_one, pow_zero, integral_const_mul,
    integral_Iic_sq_sub_mul_gaussianPDFReal, integral_Iic_sub_mul_gaussianPDFReal,
    integral_Iic_gaussianPDFReal_eq_cdf, integral_Ioi_sq_sub_mul_gaussianPDFReal,
    integral_Ioi_sub_mul_gaussianPDFReal, integral_Ioi_gaussianPDFReal_eq_cdf',
    gaussianAcceptSecondMoment_apply]
  rw [show b / 2 - b = -(b / 2) by ring, show 0 - b / 2 = -(b / 2) by ring, sub_zero,
    TauCeti.Probability.gaussianPDFReal_zero_neg, ← neg_div]; ring

/-- **Centered second-moment Gaussian acceptance identity**: for $Z \sim \mathcal{N}(0, 1)$ and any
$a \in \mathbb{R}$,
$\mathbb{E}[(Z - a / 2)^2\,\min(1, e^{a Z - a^2 / 2})] = K(|a|)$. -/
theorem integral_sq_sub_mul_mhLogAccept_gaussianReal (a : ℝ) :
    ∫ x, (x - a / 2) ^ 2 * mhLogAccept (a * x - a ^ 2 / 2) ∂gaussianReal 0 1 =
      gaussianAcceptSecondMoment |a| := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]; exact integral_sq_sub_mul_mhLogAccept_gaussianReal_nonneg ha
  · rw [abs_of_neg ha, ← integral_sq_sub_mul_mhLogAccept_gaussianReal_nonneg (neg_nonneg.mpr ha.le),
      ← integral_gaussianReal_neg_subst
        (fun x ↦ (x - (-a) / 2) ^ 2 * mhLogAccept (-a * x - (-a) ^ 2 / 2)) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [show -a * -x - (-a) ^ 2 / 2 = a * x - a ^ 2 / 2 by ring]; ring

/-- For every $\sigma \ge 0$, `ProbabilityTheory.gaussianAcceptSecondMoment` is strictly
positive. -/
theorem gaussianAcceptSecondMoment_pos {σ : ℝ} (hσ : 0 ≤ σ) :
    0 < gaussianAcceptSecondMoment σ := by
  rw [← abs_of_nonneg hσ, ← integral_sq_sub_mul_mhLogAccept_gaussianReal σ,
    integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (mhLogAccept_nonneg _))
      (integrable_poly_mul_mhLogAccept_gaussianReal σ 2)]
  have hpos := TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
    (l := ((σ / 2 + 1 : ℝ) : EReal)) (r := ((σ / 2 + 2 : ℝ) : EReal))
    (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [EReal.preimage_coe_Ioo] at hpos
  exact hpos.trans_le (measure_mono fun x hx ↦ Function.mem_support.mpr
    (mul_ne_zero (pow_ne_zero 2 (by linarith [hx.1])) (mhLogAccept_pos _).ne'))

private lemma measurable_tilted_indicator (c : ℝ) :
    Measurable (fun x : ℝ ↦ (x - c / 2) * Real.exp (c * x - c ^ 2 / 2) *
      (if c * x - c ^ 2 / 2 < 0 then (1 : ℝ) else 0)) :=
  ((measurable_id.sub_const _).mul ((measurable_id.const_mul c).sub_const _).exp).mul
    (Measurable.ite (measurableSet_lt ((measurable_id.const_mul c).sub_const _)
      measurable_const) measurable_const measurable_const)

private lemma integral_sub_mul_exp_indicator_lt_zero_pos {b : ℝ} (hb : 0 < b) :
    ∫ x, (x - b / 2) * Real.exp (b * x - b ^ 2 / 2) *
        (if b * x - b ^ 2 / 2 < 0 then 1 else 0) ∂gaussianReal 0 1 =
      b / 2 * cdf (gaussianReal 0 1) (-b / 2) - gaussianPDFReal 0 1 (b / 2) := by
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) one_ne_zero]
  have hset : ∀ x : ℝ, (b * x - b ^ 2 / 2 < 0) ↔ x ∈ Set.Iio (b / 2) := fun x ↦ by
    rw [Set.mem_Iio]; constructor <;> intro h <;> nlinarith
  have hrew : (fun x : ℝ ↦ gaussianPDFReal 0 1 x •
      ((x - b / 2) * Real.exp (b * x - b ^ 2 / 2) *
        (if b * x - b ^ 2 / 2 < 0 then 1 else 0))) =
      Set.indicator (Set.Iio (b / 2))
        (fun x : ℝ ↦ 1 * ((x - b) ^ 1 * gaussianPDFReal b 1 x) +
          (b / 2) * ((x - b) ^ 0 * gaussianPDFReal b 1 x)) := by
    ext x; simp only [smul_eq_mul, hset x, Set.indicator]; split_ifs
    · rw [mul_one,
        show gaussianPDFReal 0 1 x * ((x - b / 2) * Real.exp (b * x - b ^ 2 / 2)) =
          (x - b / 2) * (gaussianPDFReal 0 1 x * Real.exp (b * x - b ^ 2 / 2)) by ring,
        gaussianPDFReal_mul_exp_tilt]; ring
    · ring
  rw [hrew, integral_indicator measurableSet_Iio,
    integral_add (integrableOn_const_mul_sub_pow_gaussianPDFReal 1 b 1 _)
      (integrableOn_const_mul_sub_pow_gaussianPDFReal (b / 2) b 0 _)]
  simp only [one_mul, pow_one, pow_zero, integral_const_mul,
    ← integral_Iic_eq_integral_Iio, integral_Iic_sub_mul_gaussianPDFReal,
    integral_Iic_gaussianPDFReal_eq_cdf]
  rw [show b / 2 - b = -(b / 2) by ring, TauCeti.Probability.gaussianPDFReal_zero_neg, ← neg_div]
  ring

/-- **Truncated tilted first-moment identity**: for $Z \sim \mathcal{N}(0, 1)$ and any
$a \neq 0$,
$\mathbb{E}[(Z - a / 2)\,e^{a Z - a^2 / 2}\,\mathbf{1}_{\{a Z - a^2 / 2 < 0\}}] =
\frac{a}{2}\,\Phi(-|a| / 2) - \mathrm{sgn}(a)\,\phi(|a| / 2)$. -/
theorem integral_sub_mul_exp_indicator_lt_zero_gaussianReal {a : ℝ} (ha : a ≠ 0) :
    ∫ x, (x - a / 2) * Real.exp (a * x - a ^ 2 / 2) *
        (if a * x - a ^ 2 / 2 < 0 then 1 else 0) ∂gaussianReal 0 1 =
      a / 2 * cdf (gaussianReal 0 1) (-|a| / 2) -
        (if 0 < a then (1 : ℝ) else -1) * gaussianPDFReal 0 1 (|a| / 2) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have h := integral_sub_mul_exp_indicator_lt_zero_pos (neg_pos.mpr ha_neg)
    rw [← integral_gaussianReal_neg_subst _ (measurable_tilted_indicator (-a)).aestronglyMeasurable]
      at h
    have hcongr : ∫ x, (-x - (-a) / 2) * Real.exp (-a * -x - (-a) ^ 2 / 2) *
        (if -a * -x - (-a) ^ 2 / 2 < 0 then (1 : ℝ) else 0) ∂gaussianReal 0 1 =
        -(∫ x, (x - a / 2) * Real.exp (a * x - a ^ 2 / 2) *
          (if a * x - a ^ 2 / 2 < 0 then 1 else 0) ∂gaussianReal 0 1) := by
      rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [show -a * -x - (-a) ^ 2 / 2 = a * x - a ^ 2 / 2 by ring]; ring
    rw [abs_of_neg ha_neg]; split_ifs with h0
    · exact absurd ha_neg (not_lt.mpr h0.le)
    · linarith
  · rw [abs_of_pos ha_pos]; split_ifs with h0
    · rw [one_mul]; exact integral_sub_mul_exp_indicator_lt_zero_pos ha_pos
    · exact absurd ha_pos h0

section HasLawCorollaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}

/-- Random-variable expectation form of `ProbabilityTheory.integral_mhLogAccept_gaussianReal`. -/
theorem HasLaw.integral_mhLogAccept (hZ : HasLaw Z (gaussianReal 0 1) P) (a : ℝ) :
    ∫ ω, mhLogAccept (a * Z ω - a ^ 2 / 2) ∂P = 2 * cdf (gaussianReal 0 1) (-|a| / 2) := by
  rw [← integral_mhLogAccept_gaussianReal a]
  exact hZ.integral_comp (f := fun x ↦ mhLogAccept (a * x - a ^ 2 / 2)) (by fun_prop)

/-- Random-variable expectation form of
`ProbabilityTheory.integral_sub_mul_mhLogAccept_gaussianReal`. -/
theorem HasLaw.integral_sub_mul_mhLogAccept (hZ : HasLaw Z (gaussianReal 0 1) P) (a : ℝ) :
    ∫ ω, (Z ω - a / 2) * mhLogAccept (a * Z ω - a ^ 2 / 2) ∂P = 0 := by
  rw [← integral_sub_mul_mhLogAccept_gaussianReal a]
  exact hZ.integral_comp (f := fun x ↦ (x - a / 2) * mhLogAccept (a * x - a ^ 2 / 2)) (by fun_prop)

/-- Random-variable expectation form of
`ProbabilityTheory.integral_sq_sub_mul_mhLogAccept_gaussianReal`. -/
theorem HasLaw.integral_sq_sub_mul_mhLogAccept (hZ : HasLaw Z (gaussianReal 0 1) P) (a : ℝ) :
    ∫ ω, (Z ω - a / 2) ^ 2 * mhLogAccept (a * Z ω - a ^ 2 / 2) ∂P =
      gaussianAcceptSecondMoment |a| := by
  rw [← integral_sq_sub_mul_mhLogAccept_gaussianReal a]
  exact hZ.integral_comp (f := fun x ↦ (x - a / 2) ^ 2 * mhLogAccept (a * x - a ^ 2 / 2))
    (by fun_prop)

/-- Random-variable expectation form of
`ProbabilityTheory.integral_sub_mul_exp_indicator_lt_zero_gaussianReal`. -/
theorem HasLaw.integral_sub_mul_exp_indicator_lt_zero (hZ : HasLaw Z (gaussianReal 0 1) P)
    {a : ℝ} (ha : a ≠ 0) :
    ∫ ω, (Z ω - a / 2) * Real.exp (a * Z ω - a ^ 2 / 2) *
        (if a * Z ω - a ^ 2 / 2 < 0 then 1 else 0) ∂P =
      a / 2 * cdf (gaussianReal 0 1) (-|a| / 2) -
        (if 0 < a then (1 : ℝ) else -1) * gaussianPDFReal 0 1 (|a| / 2) := by
  rw [← integral_sub_mul_exp_indicator_lt_zero_gaussianReal ha]
  exact hZ.integral_comp (measurable_tilted_indicator a).aestronglyMeasurable

end HasLawCorollaries

/-! ### Calculus and Mills-ratio properties of `gaussianAcceptSecondMoment` -/

/-- At $\sigma = 0$, `ProbabilityTheory.gaussianAcceptSecondMoment` evaluates to $1$. -/
theorem gaussianAcceptSecondMoment_zero : gaussianAcceptSecondMoment 0 = 1 := by
  rw [gaussianAcceptSecondMoment_apply, neg_zero, zero_div,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num

private lemma hasDerivAt_cdf_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (-t)) (-gaussianPDFReal 0 1 x) x := by
  refine ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-x)).comp x
    (hasDerivAt_id x).neg).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_neg]; ring

/-- Derivative of `ProbabilityTheory.gaussianAcceptSecondMoment`:
$K'(\sigma) = \sigma\,\Phi(-\sigma / 2) - 2\,\phi(\sigma / 2)$ for every $\sigma \in \mathbb{R}$. -/
theorem hasDerivAt_gaussianAcceptSecondMoment (σ : ℝ) :
    HasDerivAt gaussianAcceptSecondMoment
      (σ * cdf (gaussianReal 0 1) (-σ / 2) - 2 * gaussianPDFReal 0 1 (σ / 2)) σ := by
  rw [gaussianAcceptSecondMoment_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 + s ^ 2 / 2) σ σ := by
    simpa using (((hasDerivAt_pow 2 σ).div_const 2).const_add 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (-s / 2))
      (-(1 / 2) * gaussianPDFReal 0 1 (σ / 2)) σ := by
    have hin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) σ := by
      simpa using ((hasDerivAt_id σ).neg.div_const 2).congr_deriv (by ring)
    refine ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-σ / 2)).comp σ
      hin).congr_deriv ?_
    rw [neg_div, TauCeti.Probability.gaussianPDFReal_zero_neg]; ring
  have h3 : HasDerivAt (fun s : ℝ ↦ gaussianPDFReal 0 1 (s / 2))
      (-(σ / 4) * gaussianPDFReal 0 1 (σ / 2)) σ := by
    have hin : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) σ := by
      simpa using (hasDerivAt_id σ).div_const 2
    refine ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (σ / 2)).comp σ hin).congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one, div_one]; ring
  exact ((h1.fun_mul h2).fun_sub ((hasDerivAt_id' σ).fun_mul h3)).congr_deriv (by ring)

/-- Strict negativity of $K'(\sigma) = \sigma\,\Phi(-\sigma / 2) - 2\,\phi(\sigma / 2)$ for all
$\sigma \ge 0$. -/
theorem deriv_gaussianAcceptSecondMoment_neg {σ : ℝ} (hσ : 0 ≤ σ) :
    σ * cdf (gaussianReal 0 1) (-σ / 2) - 2 * gaussianPDFReal 0 1 (σ / 2) < 0 := by
  have hphi := gaussianPDFReal_pos 0 1 (σ / 2) one_ne_zero
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · linarith
  · have hm := mul_lt_mul_of_pos_left (millsRatio_lt_inv (half_pos hpos)) hpos
    rw [show σ * (σ / 2)⁻¹ = 2 by field_simp [hpos.ne']] at hm
    rw [neg_div, ← gaussianQ_eq_cdf_neg, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]; nlinarith

/-- `ProbabilityTheory.gaussianAcceptSecondMoment` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_gaussianAcceptSecondMoment :
    StrictAntiOn gaussianAcceptSecondMoment (Set.Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0)
    (Differentiable.continuous fun σ ↦
      (hasDerivAt_gaussianAcceptSecondMoment σ).differentiableAt).continuousOn fun σ hσ ↦ by
    rw [interior_Ici] at hσ; rw [(hasDerivAt_gaussianAcceptSecondMoment σ).deriv]
    exact deriv_gaussianAcceptSecondMoment_neg hσ.le

/-- For every $\sigma > 0$, $K(\sigma) < 2\,\Phi(-\sigma / 2)$. -/
theorem gaussianAcceptSecondMoment_lt_two_mul_cdf {σ : ℝ} (hσ : 0 < σ) :
    gaussianAcceptSecondMoment σ < 2 * cdf (gaussianReal 0 1) (-σ / 2) := by
  rw [gaussianAcceptSecondMoment_apply]
  nlinarith [deriv_gaussianAcceptSecondMoment_neg hσ.le]

/-! ### Optimal scaling unique maximizer theorems -/

/-- Power-tail efficiency functional $G_\alpha(x) = x^\alpha\,\Phi(-x)$ on $\mathbb{R}$. -/
def powerGaussianTail (α x : ℝ) : ℝ := x ^ α * cdf (gaussianReal 0 1) (-x)

/-- Defining formula for `ProbabilityTheory.powerGaussianTail`. -/
theorem powerGaussianTail_def (α : ℝ) :
    powerGaussianTail α = fun x : ℝ ↦ x ^ α * cdf (gaussianReal 0 1) (-x) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.powerGaussianTail`. -/
@[simp, grind =]
theorem powerGaussianTail_apply (α x : ℝ) :
    powerGaussianTail α x = x ^ α * cdf (gaussianReal 0 1) (-x) := by rfl

private lemma hasDerivAt_powerGaussianTail {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerGaussianTail α)
      (x ^ (α - 1) * (α * cdf (gaussianReal 0 1) (-x) - x * gaussianPDFReal 0 1 x)) x := by
  rw [powerGaussianTail_def]
  refine ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).fun_mul (hasDerivAt_cdf_neg x)).congr_deriv
    ?_
  have hpow : x ^ α = x ^ (α - 1) * x := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
  rw [hpow]; ring

private lemma strictMonoOn_div_millsRatio :
    StrictMonoOn (fun x : ℝ ↦ x / millsRatio x) (Set.Ici 0) := fun x hx y _ hxy ↦
  (div_lt_div_of_pos_right hxy (millsRatio_pos x)).trans
    (div_lt_div_of_pos_left (lt_of_le_of_lt hx hxy) (millsRatio_pos y) (strictAnti_millsRatio hxy))

private lemma powerGaussianTail_root_iff (α x : ℝ) :
    (α * cdf (gaussianReal 0 1) (-x) = x * gaussianPDFReal 0 1 x) ↔ x / millsRatio x = α := by
  rw [← gaussianQ_eq_cdf_neg, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    div_eq_iff (millsRatio_ne_zero x)]
  have hphi : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  refine ⟨fun h ↦ mul_right_cancel₀ hphi (by linarith), fun h ↦ ?_⟩
  calc α * (millsRatio x * gaussianPDFReal 0 1 x)
      = (α * millsRatio x) * gaussianPDFReal 0 1 x := by ring
    _ = x * gaussianPDFReal 0 1 x := by rw [← h]

/-- **Unique critical point for power-tail efficiency**: for every $\alpha > 0$, there is a unique
$x_* > 0$ satisfying $\alpha\,\Phi(-x_*) = x_*\,\phi(x_*)$. -/
theorem existsUnique_powerGaussianTail_root {α : ℝ} (hα : 0 < α) :
    ∃! x : ℝ, 0 < x ∧ α * cdf (gaussianReal 0 1) (-x) = x * gaussianPDFReal 0 1 x := by
  let g : ℝ → ℝ := fun x ↦ x / millsRatio x
  have hg_cont : Continuous g := continuous_id.div continuous_millsRatio millsRatio_ne_zero
  have hg_top : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id (α := ℝ))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [g, id]; have hx_pos : 0 < x := by linarith
    have hmul := mul_lt_mul_of_pos_left (millsRatio_lt_inv hx_pos) (sq_pos_of_pos hx_pos)
    rw [show x ^ 2 * x⁻¹ = x by field_simp [hx_pos.ne']] at hmul
    nlinarith [(lt_div_iff₀ (millsRatio_pos x)).mpr hmul]
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp hg_top α).exists_forall_of_atTop
  obtain ⟨x₀, hx₀_mem, hgx₀⟩ :=
    intermediate_value_Icc (by positivity : (0 : ℝ) ≤ max M 1) hg_cont.continuousOn
      ⟨by dsimp only [g]; rw [zero_div]; exact hα.le, hM (max M 1) (le_max_left M 1)⟩
  have hx₀_pos : 0 < x₀ := hx₀_mem.1.lt_of_ne' fun h0 ↦ by
    dsimp only [g] at hgx₀; rw [← h0.symm, zero_div] at hgx₀; linarith
  refine ⟨x₀, ⟨hx₀_pos, (powerGaussianTail_root_iff α x₀).mpr hgx₀⟩, fun y ⟨hy_pos, hy_eq⟩ ↦
    strictMonoOn_div_millsRatio.injOn hy_pos.le hx₀_pos.le
      (((powerGaussianTail_root_iff α y).mp hy_eq).trans hgx₀.symm)⟩

/-- **Strict global maximality for power-tail efficiency**: if $x_* > 0$ satisfies
$\alpha\,\Phi(-x_*) = x_*\,\phi(x_*)$, then $G_\alpha(x) < G_\alpha(x_*)$ for every
$x > 0$ with $x \neq x_*$. -/
theorem isStrictMaxOn_powerGaussianTail {α x₀ : ℝ} (hx₀ : 0 < x₀)
    (hroot : α * cdf (gaussianReal 0 1) (-x₀) = x₀ * gaussianPDFReal 0 1 x₀) :
    ∀ x > 0, x ≠ x₀ → powerGaussianTail α x < powerGaussianTail α x₀ := by
  have hgx₀ : x₀ / millsRatio x₀ = α := (powerGaussianTail_root_iff α x₀).mp hroot
  intro x hx hne
  refine sign_mono_anti_max hx₀ (fun t ht ↦ hasDerivAt_powerGaussianTail ht)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) hx hne
  · have hm := strictMonoOn_div_millsRatio ht.1.le hx₀.le ht.2; dsimp only at hm; rw [hgx₀] at hm
    have h := (div_lt_iff₀ (millsRatio_pos t)).mp hm
    have hphi := gaussianPDFReal_pos 0 1 t one_ne_zero
    rw [← gaussianQ_eq_cdf_neg, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (by nlinarith)
  · have ht_pos : 0 < t := hx₀.trans (Set.mem_Ioi.mp ht)
    have hm := strictMonoOn_div_millsRatio hx₀.le ht_pos.le ht; dsimp only at hm; rw [hgx₀] at hm
    have h := (lt_div_iff₀ (millsRatio_pos t)).mp hm
    have hphi := gaussianPDFReal_pos 0 1 t one_ne_zero
    rw [← gaussianQ_eq_cdf_neg, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht_pos _) (by nlinarith)

private lemma longitudinal_root_aux_neg {u : ℝ} (hu : (Real.sqrt 6)⁻¹ ≤ u) :
    (1 + 4 * u ^ 2) * cdf (gaussianReal 0 1) (-u) - 4 * u * gaussianPDFReal 0 1 u < 0 := by
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < u := (inv_pos.mpr hs6_pos).trans_le hu
  have hu_sq : (1 : ℝ) / 6 ≤ u ^ 2 := by
    have h1 := pow_le_pow_left₀ (inv_pos.mpr hs6_pos).le hu 2
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at h1; simpa [one_div] using h1
  have hsw := millsRatio_lt_szarekWerner (x := u) (by linarith)
  have hcomp : (1 + 4 * u ^ 2) * (4 / (3 * u + Real.sqrt (u ^ 2 + 8))) ≤ 4 * u := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have hdiff : (u ^ 2 + 8) - (1 / u + u) ^ 2 = (6 * u ^ 2 - 1) / u ^ 2 := by
      field_simp [hu_pos.ne']; ring
    have hnum : 0 ≤ (6 * u ^ 2 - 1) / u ^ 2 := div_nonneg (by linarith) (sq_nonneg u)
    have hsqrt_ge : 1 / u + u ≤ Real.sqrt (u ^ 2 + 8) := Real.le_sqrt_of_sq_le (by linarith)
    have h1 : 4 * u * (3 * u + (1 / u + u)) = 4 + 16 * u ^ 2 := by field_simp [hu_pos.ne']; ring
    nlinarith
  have hR_lt := (mul_lt_mul_of_pos_left hsw (by positivity)).trans_le hcomp
  have hphi := gaussianPDFReal_pos 0 1 u one_ne_zero
  rw [← gaussianQ_eq_cdf_neg, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]; nlinarith

private lemma longitudinal_root_aux_deriv_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (Real.sqrt 6)⁻¹) :
    8 * u * cdf (gaussianReal 0 1) (-u) - 5 * gaussianPDFReal 0 1 u < 0 := by
  have hphi := gaussianPDFReal_pos 0 1 u one_ne_zero
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · linarith
  have hu_sq : u ^ 2 ≤ 1 / 6 := by
    have h1 := pow_le_pow_left₀ hu0 hu1 2
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at h1; simpa [one_div] using h1
  have hsw := millsRatio_lt_szarekWerner (x := u) (by linarith)
  have hcomp : 8 * u * (4 / (3 * u + Real.sqrt (u ^ 2 + 8))) < 5 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have hsq : (17 * u) ^ 2 < (5 * Real.sqrt (u ^ 2 + 8)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    have habs := sq_lt_sq.mp hsq
    rw [abs_of_pos (by positivity : 0 < 17 * u),
      abs_of_pos (by positivity : 0 < 5 * Real.sqrt (u ^ 2 + 8))] at habs; linarith
  have hR_lt := (mul_lt_mul_of_pos_left hsw (by positivity)).trans hcomp
  rw [← gaussianQ_eq_cdf_neg, gaussianQ_eq_millsRatio_mul_gaussianPDFReal]; nlinarith

private lemma hasDerivAt_longitudinal_F (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (1 + 4 * t ^ 2) * cdf (gaussianReal 0 1) (-t) - 4 * t * gaussianPDFReal 0 1 t)
      (8 * u * cdf (gaussianReal 0 1) (-u) - 5 * gaussianPDFReal 0 1 u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 4 * t ^ 2) (8 * u) u := by
    simpa using (((hasDerivAt_pow 2 u).const_mul 4).const_add 1).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 u := by simpa using (hasDerivAt_id u).const_mul 4
  refine ((h1.fun_mul (hasDerivAt_cdf_neg u)).fun_sub
    (h3.fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 u))).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]; ring

private lemma strictAntiOn_longitudinal_F :
    StrictAntiOn
      (fun u : ℝ ↦ (1 + 4 * u ^ 2) * cdf (gaussianReal 0 1) (-u) - 4 * u * gaussianPDFReal 0 1 u)
      (Set.Icc 0 (Real.sqrt 6)⁻¹) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.sqrt 6)⁻¹)
    (Differentiable.continuous fun u ↦ (hasDerivAt_longitudinal_F u).differentiableAt).continuousOn
    fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hasDerivAt_longitudinal_F u).deriv]
      exact longitudinal_root_aux_deriv_neg hu.1.le hu.2.le

/-- **Unique critical point for longitudinal random-walk Metropolis speed**: there is a unique
$\sigma_* > 0$ satisfying
$(1 + \sigma_*^2)\,\Phi(-\sigma_* / 2) = 2\,\sigma_*\,\phi(\sigma_* / 2)$. -/
theorem existsUnique_longitudinalSpeed_root :
    ∃! σ : ℝ, 0 < σ ∧
      (1 + σ ^ 2) * cdf (gaussianReal 0 1) (-σ / 2) = 2 * σ * gaussianPDFReal 0 1 (σ / 2) := by
  let F : ℝ → ℝ := fun u ↦
    (1 + 4 * u ^ 2) * cdf (gaussianReal 0 1) (-u) - 4 * u * gaussianPDFReal 0 1 u
  have hF_cont : Continuous F :=
    Differentiable.continuous fun u ↦ (hasDerivAt_longitudinal_F u).differentiableAt
  have hF0 : 0 < F 0 := by
    dsimp only [F]; simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  set u₁ : ℝ := (Real.sqrt 6)⁻¹
  have hFu₁ : F u₁ < 0 := longitudinal_root_aux_neg le_rfl
  obtain ⟨u₀, hu₀_mem, hFu₀⟩ := intermediate_value_Icc'
    (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).le hF_cont.continuousOn ⟨hFu₁.le, hF0.le⟩
  have hu₀_pos : 0 < u₀ := by
    rcases eq_or_lt_of_le hu₀_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  have hbridge : ∀ σ : ℝ,
      ((1 + σ ^ 2) * cdf (gaussianReal 0 1) (-σ / 2) = 2 * σ * gaussianPDFReal 0 1 (σ / 2)) ↔
        F (σ / 2) = 0 := fun σ ↦ by
    dsimp only [F]
    rw [show -σ / 2 = -(σ / 2) by ring, show 1 + 4 * (σ / 2) ^ 2 = 1 + σ ^ 2 by ring,
      show 4 * (σ / 2) = 2 * σ by ring, sub_eq_zero]
  refine ⟨2 * u₀, ⟨by linarith, (hbridge (2 * u₀)).mpr (by simpa using hFu₀)⟩,
    fun σ ⟨hσ_pos, hσ_eq⟩ ↦ ?_⟩
  have hFσ : F (σ / 2) = 0 := (hbridge σ).mp hσ_eq
  have hle_u₁ : σ / 2 ≤ u₁ := by
    by_contra hgt; push Not at hgt; exact (longitudinal_root_aux_neg hgt.le).ne hFσ
  have heq_u : σ / 2 = u₀ :=
    strictAntiOn_longitudinal_F.injOn ⟨by linarith, hle_u₁⟩ hu₀_mem (hFσ.trans hFu₀.symm)
  linarith

/-- **Strict global maximizer of longitudinal random-walk Metropolis speed**: if $\sigma_* > 0$
satisfies $(1 + \sigma_*^2)\,\Phi(-\sigma_* / 2) = 2\,\sigma_*\,\phi(\sigma_* / 2)$, then
$\sigma_*$ strictly maximizes $\sigma \mapsto \sigma^{2/3}\,K(\sigma)$ on $(0, \infty)$. -/
theorem isStrictMaxOn_longitudinalSpeed {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hroot : (1 + σ₀ ^ 2) * cdf (gaussianReal 0 1) (-σ₀ / 2) =
      2 * σ₀ * gaussianPDFReal 0 1 (σ₀ / 2)) :
    ∀ σ > 0, σ ≠ σ₀ →
      σ ^ (2 / 3 : ℝ) * gaussianAcceptSecondMoment σ <
        σ₀ ^ (2 / 3 : ℝ) * gaussianAcceptSecondMoment σ₀ := by
  let F : ℝ → ℝ := fun u ↦
    (1 + 4 * u ^ 2) * cdf (gaussianReal 0 1) (-u) - 4 * u * gaussianPDFReal 0 1 u
  have hS_deriv : ∀ σ > 0, HasDerivAt
      (fun t : ℝ ↦ t ^ (2 / 3 : ℝ) * gaussianAcceptSecondMoment t)
      ((4 / 3) * σ ^ (-(1 / 3) : ℝ) * F (σ / 2)) σ := fun σ hσ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (2 / 3 : ℝ)) ((2 / 3 : ℝ) * σ ^ (-(1 / 3) : ℝ)) σ := by
      simpa [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num] using
        Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hσ.ne')
    refine (h1.fun_mul (hasDerivAt_gaussianAcceptSecondMoment σ)).congr_deriv ?_
    have hpow : σ ^ (2 / 3 : ℝ) = σ ^ (-(1 / 3) : ℝ) * σ := by
      conv_lhs =>
        rw [show (2 / 3 : ℝ) = -(1 / 3) + 1 by norm_num, Real.rpow_add hσ, Real.rpow_one]
    dsimp only [F]
    rw [gaussianAcceptSecondMoment_apply, hpow, show -σ / 2 = -(σ / 2) by ring]; ring
  set u₁ : ℝ := (Real.sqrt 6)⁻¹
  have hFu₀ : F (σ₀ / 2) = 0 := by
    dsimp only [F]
    rw [show 1 + 4 * (σ₀ / 2) ^ 2 = 1 + σ₀ ^ 2 by ring, show -(σ₀ / 2) = -σ₀ / 2 by ring,
      show 4 * (σ₀ / 2) = 2 * σ₀ by ring, sub_eq_zero]; exact hroot
  have hu₀_le : σ₀ / 2 ≤ u₁ := by
    by_contra hgt; push Not at hgt; exact (longitudinal_root_aux_neg hgt.le).ne hFu₀
  intro σ hσ hne
  refine sign_mono_anti_max hσ₀ hS_deriv (fun t ht ↦ ?_) (fun t ht ↦ ?_) hσ hne
  · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _))
      (hFu₀ ▸ strictAntiOn_longitudinal_F ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith, hu₀_le⟩ (by linarith [ht.2]))
  · have ht_gt : σ₀ < t := Set.mem_Ioi.mp ht
    have ht_pos : 0 < t := hσ₀.trans ht_gt
    have hF_neg : F (t / 2) < 0 := by
      rcases le_or_gt (t / 2) u₁ with hle | hgt'
      · exact hFu₀ ▸ strictAntiOn_longitudinal_F ⟨by linarith, hu₀_le⟩ ⟨by linarith, hle⟩
          (by linarith)
      · exact longitudinal_root_aux_neg hgt'.le
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht_pos _)) hF_neg

end ProbabilityTheory

end
