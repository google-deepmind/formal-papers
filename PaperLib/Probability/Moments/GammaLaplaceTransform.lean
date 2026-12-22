module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Cdf
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Gamma–Laplace Transforms of Cumulative Distribution Functions

This module defines the normalized Gamma–Laplace integral transform of a real-valued function `F`
at shape `p` and rate `q`,
$$
  \mathcal{L}_{p, q}(F)
  = \frac{q^p}{\Gamma(p)} \int_0^\infty e^{-q x} x^{p - 1} F(x)\,\mathrm{d}x,
$$
and establishes its Tonelli/Fubini duality with the regularized upper incomplete Gamma function
$Q(p, x) = \Gamma(p, x) / \Gamma(p)$ when $F = F_\mu$ is the cumulative distribution function of a
Borel probability measure $\mu$ on $\mathbb{R}$:
$$
  \mathcal{L}_{p, q}(F_\mu) = \int_{\mathbb{R}} Q\bigl(p, q \max(y, 0)\bigr)\,\mathrm{d}\mu(y)
  \qquad (p > 0,\; q > 0).
$$
All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.gammaLaplaceCdfTransform` and
  `ProbabilityTheory.gammaLaplaceCdfTransform_def`: core definition and unfolding lemma.
* `ProbabilityTheory.gammaLaplaceCdfTransform_zero_left`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_neg_nat_left`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_const_zero`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_const_one`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_const_one_of_nonpos`:
  boundary, pole, and constant-function evaluations.
* `ProbabilityTheory.gammaLaplaceCdfTransform_cdf_eq` and
  `ProbabilityTheory.gammaLaplaceCdfTransform_cdf_eq_of_ae_nonneg`:
  Tonelli/Fubini CDF–upper-incomplete-Gamma duality identities.
* `ProbabilityTheory.gammaLaplaceCdfTransform_cdf_nonneg`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_cdf_le_one`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_cdf_anti_rate`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_cdf_strictAnti_rate`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_cdf_lt_iff_measure_Ioi_pos`,
  `ProbabilityTheory.antitoneOn_gammaLaplaceCdfTransform_cdf`,
  `ProbabilityTheory.strictAntiOn_gammaLaplaceCdfTransform_cdf`:
  unit-interval bounds and weak/strict rate antitonicity.
* `ProbabilityTheory.gammaLaplaceCdfTransform_cdf_one_left` and
  `ProbabilityTheory.gammaLaplaceCdfTransform_cdf_one_left_of_ae_nonneg`:
  unit-shape Laplace transform specialization $\mathbb{E}[e^{-q \max(Y, 0)}]$.
* `ProbabilityTheory.gammaLaplaceCdfTransform_gammaMeasure`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_gammaMeasure_one_left`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_gammaMeasure_one_shape`:
  Gamma-law specializations and closed-form rational power laws.
* `ProbabilityTheory.gammaLaplaceCdfTransform_dirac`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_dirac_zero`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_gammaMeasure_one_one`,
  `ProbabilityTheory.gammaLaplaceCdfTransform_gammaMeasure_one_two_lt_one_one`:
  Dirac evaluations and concrete non-vacuity witnesses.

## References

* Pouya Agheli, Hamzeh Beyranvand, Mohammad Javad Emadi, *UAV-Assisted Underwater Sensor
  Networks using RF and Optical Wireless Links*, arXiv:2104.13236 (2021) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Core definition and elementary properties -/

/-- Normalized Gamma–Laplace integral transform of `F : ℝ → ℝ` at shape `p` and rate `q`:
`(q ^ p / Real.Gamma p) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-q * x) * x ^ (p - 1) * F x`. -/
def gammaLaplaceCdfTransform (p q : ℝ) (F : ℝ → ℝ) : ℝ :=
  (q ^ p / Real.Gamma p) *
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-q * x) * x ^ (p - 1) * F x

/-- Unfolding lemma for `ProbabilityTheory.gammaLaplaceCdfTransform`. -/
theorem gammaLaplaceCdfTransform_def (p q : ℝ) (F : ℝ → ℝ) :
    gammaLaplaceCdfTransform p q F =
      (q ^ p / Real.Gamma p) *
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-q * x) * x ^ (p - 1) * F x := by
  rfl

/-- At shape `p = 0`, `gammaLaplaceCdfTransform 0 q F = 0` since `Real.Gamma 0 = 0`. -/
@[simp]
theorem gammaLaplaceCdfTransform_zero_left (q : ℝ) (F : ℝ → ℝ) :
    gammaLaplaceCdfTransform 0 q F = 0 := by
  rw [gammaLaplaceCdfTransform_def, Real.Gamma_zero, div_zero, zero_mul]

/-- At nonpositive integer shapes `-n`, `gammaLaplaceCdfTransform (-n) q F = 0`. -/
theorem gammaLaplaceCdfTransform_neg_nat_left (n : ℕ) (q : ℝ) (F : ℝ → ℝ) :
    gammaLaplaceCdfTransform (-n) q F = 0 := by
  rw [gammaLaplaceCdfTransform_def, Real.Gamma_neg_nat_eq_zero, div_zero, zero_mul]

/-- The Gamma–Laplace transform of the zero function vanishes identically. -/
@[simp]
theorem gammaLaplaceCdfTransform_const_zero (p q : ℝ) :
    gammaLaplaceCdfTransform p q (fun _ ↦ 0) = 0 := by
  simp [gammaLaplaceCdfTransform_def]

private lemma exp_neg_mul_rpow_eq {p q x : ℝ} :
    Real.exp (-q * x) * x ^ (p - 1) = x ^ (p - 1) * Real.exp (-(q * x)) := by
  rw [mul_comm, neg_mul]

/-- For positive shape `0 < p` and positive rate `0 < q`, the normalized Gamma–Laplace transform
of the constant function `1` equals `1`. -/
@[simp]
theorem gammaLaplaceCdfTransform_const_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    gammaLaplaceCdfTransform p q (fun _ ↦ 1) = 1 := by
  rw [gammaLaplaceCdfTransform_def]
  have hcongr :
      ∫ x in Ioi (0 : ℝ), Real.exp (-q * x) * x ^ (p - 1) * (1 : ℝ) =
        ∫ x in Ioi (0 : ℝ), x ^ (p - 1) * Real.exp (-(q * x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_one, exp_neg_mul_rpow_eq]
  rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hp hq]
  have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hqpow : q ^ p * q ^ (-p) = 1 := by
    rw [← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]
  calc
    (q ^ p / Real.Gamma p) * (q ^ (-p) * Real.Gamma p)
      = (q ^ p * q ^ (-p)) * (Real.Gamma p / Real.Gamma p) := by ring
    _ = 1 * 1 := by rw [hqpow, div_self hG]
    _ = 1 := one_mul 1

/-- For nonpositive shape `p ≤ 0`, the Gamma–Laplace integral of the constant function `1`
diverges at the origin, so the totalized transform equals `0`. -/
theorem gammaLaplaceCdfTransform_const_one_of_nonpos {p : ℝ} (hp : p ≤ 0) (q : ℝ) :
    gammaLaplaceCdfTransform p q (fun _ ↦ 1) = 0 := by
  rw [gammaLaplaceCdfTransform_def]
  suffices hnot :
      ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (-q * x) * x ^ (p - 1) * 1) (Ioi 0) by
    rw [integral_undef hnot, mul_zero]
  intro hint
  have hIoo : IntegrableOn (fun x : ℝ ↦ Real.exp (-q * x) * x ^ (p - 1)) (Ioo 0 1) := by
    refine (hint.mono_set Ioo_subset_Ioi_self).congr_fun (fun x _ ↦ mul_one _)
      measurableSet_Ioo
  let c : ℝ := min 1 (Real.exp (-q))
  have hc : 0 < c := lt_min zero_lt_one (Real.exp_pos _)
  have hrpow : IntegrableOn (fun x : ℝ ↦ c * x ^ (p - 1)) (Ioo 0 1) := by
    refine hIoo.mono'
      ((measurable_const.mul (measurable_id'.pow_const _)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo 0 1)
    have hexp : c ≤ Real.exp (-q * x) := by
      rcases le_or_gt q 0 with hq | hq
      · exact (min_le_left _ _).trans (Real.one_le_exp (mul_nonneg (neg_nonneg.2 hq) hx.1.le))
      · exact (min_le_right _ _).trans
          (Real.exp_le_exp.2 (by nlinarith [hx.2, hq]))
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hx.1.le _))]
    exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hx.1.le _)
  have hp1 : IntegrableOn (fun x : ℝ ↦ x ^ (p - 1)) (Ioo 0 1) := by
    simpa only [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc.ne')] using hrpow
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hp1
  linarith

/-- Linearity under scalar multiplication of the integrand function. -/
theorem gammaLaplaceCdfTransform_const_mul (p q c : ℝ) (F : ℝ → ℝ) :
    gammaLaplaceCdfTransform p q (fun x ↦ c * F x) = c * gammaLaplaceCdfTransform p q F := by
  rw [gammaLaplaceCdfTransform_def, gammaLaplaceCdfTransform_def]
  have hcongr :
      ∫ x in Ioi (0 : ℝ), Real.exp (-q * x) * x ^ (p - 1) * (c * F x) =
        ∫ x in Ioi (0 : ℝ), c * (Real.exp (-q * x) * x ^ (p - 1) * F x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [hcongr, integral_const_mul]
  ring

/-- Nonnegativity of `gammaLaplaceCdfTransform` for `0 < p`, `0 < q`, and functions nonnegative
on `(0, ∞)`. -/
theorem gammaLaplaceCdfTransform_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {F : ℝ → ℝ}
    (hF : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ F x) :
    0 ≤ gammaLaplaceCdfTransform p q F := by
  rw [gammaLaplaceCdfTransform_def]
  refine mul_nonneg (div_nonneg (Real.rpow_nonneg hq.le _) (Real.Gamma_pos_of_pos hp).le) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)) (hF x hx)

/-! ### Tonelli / Fubini CDF–Upper-Incomplete-Gamma Duality -/

/-- For any measure `μ` on `ℝ` and `0 < p`, `0 < q`, the Gamma–Laplace integrand of `cdf μ` is
Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_rpow_mul_cdf (μ : Measure ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-q * x) * x ^ (p - 1) * cdf μ x) (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * Real.exp (-(q * x))) (Ioi 0) :=
    Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hp hq le_rfl
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.exp (-q * x) * x ^ (p - 1) * cdf μ x) (volume.restrict (Ioi 0)) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_id'.pow_const _)).mul (monotone_cdf μ).measurable).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hker : 0 ≤ Real.exp (-q * x) * x ^ (p - 1) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
  rw [Real.norm_of_nonneg (mul_nonneg hker (cdf_nonneg μ x)), ← exp_neg_mul_rpow_eq]
  exact mul_le_of_le_one_right hker (cdf_le_one μ x)

private lemma Ici_inter_Ioi_ae_eq_Ioi (y : ℝ) :
    (Ici y ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi (max y 0) := by
  rcases le_or_gt y 0 with hy | hy
  · have hset : Ici y ∩ Ioi (0 : ℝ) = Ioi (max y 0) := by
      rw [max_eq_right hy]
      exact inter_eq_right.2 fun x hx ↦ hy.trans hx.le
    rw [hset]
  · have hset : Ici y ∩ Ioi (0 : ℝ) = Ici (max y 0) := by
      rw [max_eq_left hy.le]
      exact inter_eq_left.2 fun x hx ↦ hy.trans_le hx
    rw [hset]
    exact Ioi_ae_eq_Ici.symm

private lemma integrable_regularizedUpperGamma_mul_max (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p q : ℝ) :
    Integrable (fun y : ℝ ↦ Real.regularizedUpperGamma p (q * max y 0)) μ := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y ↦ ?_)
  · exact ((Real.continuous_regularizedUpperGamma p).comp
      (continuous_const.mul (continuous_id.max continuous_const))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.regularizedUpperGamma_nonneg p _)]
    exact Real.regularizedUpperGamma_le_one p _

/-- **Tonelli / Fubini CDF–Upper-Incomplete-Gamma Duality.**
For any Borel probability measure `μ` on `ℝ` and any `0 < p`, `0 < q`,
`gammaLaplaceCdfTransform p q (cdf μ) = ∫ y, Real.regularizedUpperGamma p (q * max y 0) ∂μ`. -/
theorem gammaLaplaceCdfTransform_cdf_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    gammaLaplaceCdfTransform p q (cdf μ) =
      ∫ y, Real.regularizedUpperGamma p (q * max y 0) ∂μ := by
  let ker : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-q * x) * x ^ (p - 1))
  let K : ℝ × ℝ → ℝ≥0∞ :=
    ({z : ℝ × ℝ | z.2 ≤ z.1}).indicator fun z ↦ ker z.1
  have hS : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hker_meas : Measurable ker :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_id'.pow_const _)).ennreal_ofReal
  have hK_meas : Measurable K := (hker_meas.comp measurable_fst).indicator hS
  have hleft :
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, K (x, y) ∂μ =
        ENNReal.ofReal (∫ x in Ioi (0 : ℝ), Real.exp (-q * x) * x ^ (p - 1) * cdf μ x) := by
    have hinner : ∀ x : ℝ, ∫⁻ y, K (x, y) ∂μ = ker x * ENNReal.ofReal (cdf μ x) := by
      intro x
      have hind : (fun y : ℝ ↦ K (x, y)) = (Iic x).indicator (fun _ ↦ ker x) := by
        ext y
        simp only [K, indicator_apply, Set.mem_ofPred_eq, mem_Iic]
      rw [hind, lintegral_indicator measurableSet_Iic, setLIntegral_const, ofReal_cdf μ x]
    have hker_eq :
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, K (x, y) ∂μ =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * x) * x ^ (p - 1) * cdf μ x) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [hinner x,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))]
    have hae_nonneg :
        0 ≤ᵐ[volume.restrict (Ioi 0)]
          fun x : ℝ ↦ Real.exp (-q * x) * x ^ (p - 1) * cdf μ x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))
        (cdf_nonneg μ x)
    rw [hker_eq, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_neg_mul_rpow_mul_cdf μ hp hq) hae_nonneg]
  have hright :
      ∫⁻ y, (∫⁻ x in Ioi (0 : ℝ), K (x, y)) ∂μ =
        ∫⁻ y, ENNReal.ofReal (q ^ (-p) * Real.upperIncompleteGamma p (q * max y 0)) ∂μ := by
    refine lintegral_congr_ae (ae_of_all μ fun y ↦ ?_)
    have hind : (fun x : ℝ ↦ K (x, y)) = (Ici y).indicator ker := by
      ext x
      simp only [K, indicator_apply, Set.mem_ofPred_eq, mem_Ici]
    dsimp only
    rw [hind, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      Measure.restrict_congr_set (Ici_inter_Ioi_ae_eq_Ioi y)]
    have hint_y : IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * Real.exp (-(q * x)))
        (Ioi (max y 0)) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hp hq (le_max_right y 0)
    have hae_y : 0 ≤ᵐ[volume.restrict (Ioi (max y 0))]
        fun x : ℝ ↦ x ^ (p - 1) * Real.exp (-(q * x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_right y 0) hx
      exact mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.exp_pos _).le
    rw [← Real.integral_Ioi_rpow_mul_exp_neg_mul p hq (le_max_right y 0),
      ofReal_integral_eq_lintegral_ofReal hint_y hae_y]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp only [ker, exp_neg_mul_rpow_eq]
  have htonelli :
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, K (x, y) ∂μ = ∫⁻ y, (∫⁻ x in Ioi (0 : ℝ), K (x, y)) ∂μ :=
    (lintegral_prod (μ := volume.restrict (Ioi 0)) (ν := μ) K hK_meas.aemeasurable).symm.trans
      (lintegral_prod_symm (μ := volume.restrict (Ioi 0)) (ν := μ) K hK_meas.aemeasurable)
  have hc_nonneg : 0 ≤ q ^ p / Real.Gamma p :=
    div_nonneg (Real.rpow_nonneg hq.le _) (Real.Gamma_pos_of_pos hp).le
  have hmeas_g : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (q ^ (-p) * Real.upperIncompleteGamma p (q * max y 0))) :=
    (((Real.continuous_upperIncompleteGamma hp).comp
      (continuous_const.mul (continuous_id.max continuous_const))).measurable.const_mul
      (q ^ (-p))).ennreal_ofReal
  have hscale :
      ENNReal.ofReal (gammaLaplaceCdfTransform p q (cdf μ)) =
        ENNReal.ofReal (∫ y, Real.regularizedUpperGamma p (q * max y 0) ∂μ) := by
    rw [gammaLaplaceCdfTransform_def, ENNReal.ofReal_mul hc_nonneg, ← hleft, htonelli, hright,
      ← lintegral_const_mul (ENNReal.ofReal (q ^ p / Real.Gamma p)) hmeas_g]
    have hreg_eq : ∀ y : ℝ,
        ENNReal.ofReal (q ^ p / Real.Gamma p) *
            ENNReal.ofReal (q ^ (-p) * Real.upperIncompleteGamma p (q * max y 0)) =
          ENNReal.ofReal (Real.regularizedUpperGamma p (q * max y 0)) := by
      intro y
      rw [← ENNReal.ofReal_mul hc_nonneg, Real.regularizedUpperGamma_of_pos_left hp]
      congr 1
      have hqpow : q ^ p * q ^ (-p) = 1 := by
        rw [← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]
      calc
        (q ^ p / Real.Gamma p) * (q ^ (-p) * Real.upperIncompleteGamma p (q * max y 0))
          = (q ^ p * q ^ (-p)) * (Real.upperIncompleteGamma p (q * max y 0) / Real.Gamma p) := by
            ring
        _ = Real.upperIncompleteGamma p (q * max y 0) / Real.Gamma p := by
            rw [hqpow, one_mul]
    simp_rw [hreg_eq]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_regularizedUpperGamma_mul_max μ p q)
      (ae_of_all _ fun y ↦ Real.regularizedUpperGamma_nonneg p _)).symm
  have hLHS_nonneg : 0 ≤ gammaLaplaceCdfTransform p q (cdf μ) :=
    gammaLaplaceCdfTransform_nonneg hp hq fun x _ ↦ cdf_nonneg μ x
  have hRHS_nonneg : 0 ≤ ∫ y, Real.regularizedUpperGamma p (q * max y 0) ∂μ :=
    integral_nonneg fun y ↦ Real.regularizedUpperGamma_nonneg p _
  simpa only [ENNReal.toReal_ofReal hLHS_nonneg, ENNReal.toReal_ofReal hRHS_nonneg] using
    congrArg ENNReal.toReal hscale

/-- Duality identity simplified for probability measures supported on `[0, ∞)`:
`gammaLaplaceCdfTransform p q (cdf μ) = ∫ y, Real.regularizedUpperGamma p (q * y) ∂μ`. -/
theorem gammaLaplaceCdfTransform_cdf_eq_of_ae_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, 0 ≤ y) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    gammaLaplaceCdfTransform p q (cdf μ) = ∫ y, Real.regularizedUpperGamma p (q * y) ∂μ := by
  rw [gammaLaplaceCdfTransform_cdf_eq hp hq]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with y hy
  rw [max_eq_left hy]

/-- Nonnegativity of `gammaLaplaceCdfTransform p q (cdf μ)` for `0 < p` and `0 < q`. -/
theorem gammaLaplaceCdfTransform_cdf_nonneg (μ : Measure ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ gammaLaplaceCdfTransform p q (cdf μ) :=
  gammaLaplaceCdfTransform_nonneg hp hq fun x _ ↦ cdf_nonneg μ x

/-- Upper bound `gammaLaplaceCdfTransform p q (cdf μ) ≤ 1` for `0 < p` and `0 < q`. -/
theorem gammaLaplaceCdfTransform_cdf_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    gammaLaplaceCdfTransform p q (cdf μ) ≤ 1 := by
  rw [gammaLaplaceCdfTransform_cdf_eq hp hq]
  calc
    ∫ y, Real.regularizedUpperGamma p (q * max y 0) ∂μ
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ :=
        integral_mono (integrable_regularizedUpperGamma_mul_max μ p q) (integrable_const 1)
          fun y ↦ Real.regularizedUpperGamma_le_one p _
    _ = 1 := by simp

/-- Rate antitonicity: for fixed shape `0 < p` and rates `0 < q₁ ≤ q₂`,
`gammaLaplaceCdfTransform p q₂ (cdf μ) ≤ gammaLaplaceCdfTransform p q₁ (cdf μ)`. -/
theorem gammaLaplaceCdfTransform_cdf_anti_rate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p q₁ q₂ : ℝ} (hp : 0 < p) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) :
    gammaLaplaceCdfTransform p q₂ (cdf μ) ≤ gammaLaplaceCdfTransform p q₁ (cdf μ) := by
  have hq₂ : 0 < q₂ := hq₁.trans_le hq₁₂
  rw [gammaLaplaceCdfTransform_cdf_eq hp hq₂, gammaLaplaceCdfTransform_cdf_eq hp hq₁]
  refine integral_mono (integrable_regularizedUpperGamma_mul_max μ p q₂)
    (integrable_regularizedUpperGamma_mul_max μ p q₁) fun y ↦ ?_
  exact Real.antitone_regularizedUpperGamma p (mul_le_mul_of_nonneg_right hq₁₂ (le_max_right y 0))

/-- Strict rate antitonicity: for fixed shape `0 < p`, rates `0 < q₁ < q₂`, and a probability
measure `μ` assigning positive mass to `(0, ∞)`,
`gammaLaplaceCdfTransform p q₂ (cdf μ) < gammaLaplaceCdfTransform p q₁ (cdf μ)`. -/
theorem gammaLaplaceCdfTransform_cdf_strictAnti_rate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : 0 < μ (Ioi 0)) {p q₁ q₂ : ℝ} (hp : 0 < p) (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) :
    gammaLaplaceCdfTransform p q₂ (cdf μ) < gammaLaplaceCdfTransform p q₁ (cdf μ) := by
  have hq₂ : 0 < q₂ := hq₁.trans hq₁₂
  rw [gammaLaplaceCdfTransform_cdf_eq hp hq₂, gammaLaplaceCdfTransform_cdf_eq hp hq₁, ← sub_pos]
  let g₁ : ℝ → ℝ := fun y ↦ Real.regularizedUpperGamma p (q₁ * max y 0)
  let g₂ : ℝ → ℝ := fun y ↦ Real.regularizedUpperGamma p (q₂ * max y 0)
  have hg₁ : Integrable g₁ μ := integrable_regularizedUpperGamma_mul_max μ p q₁
  have hg₂ : Integrable g₂ μ := integrable_regularizedUpperGamma_mul_max μ p q₂
  rw [← integral_sub hg₁ hg₂]
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ ?_) (hg₁.sub hg₂)).2 ?_
  · exact sub_nonneg.2 (Real.antitone_regularizedUpperGamma p
      (mul_le_mul_of_nonneg_right hq₁₂.le (le_max_right y 0)))
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun y ↦ g₁ y - g₂ y) := by
      intro y (hy : 0 < y)
      rw [Function.mem_support, sub_ne_zero]
      have hmax : max y 0 = y := max_eq_left hy.le
      have hlt : q₁ * y < q₂ * y := mul_lt_mul_of_pos_right hq₁₂ hy
      dsimp only [g₁, g₂]
      rw [hmax]
      exact (Real.strictAntiOn_regularizedUpperGamma hp (mul_nonneg hq₁.le hy.le)
        (mul_nonneg hq₂.le hy.le) hlt).ne'
    exact hμ.trans_le (measure_mono hsub)

/-- Characterization of strict rate antitonicity: for `0 < p` and `0 < q₁ < q₂`,
`gammaLaplaceCdfTransform p q₂ (cdf μ) < gammaLaplaceCdfTransform p q₁ (cdf μ)` if and only if
`0 < μ (Set.Ioi 0)`. -/
theorem gammaLaplaceCdfTransform_cdf_lt_iff_measure_Ioi_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p q₁ q₂ : ℝ} (hp : 0 < p) (hq₁ : 0 < q₁) (hq₁₂ : q₁ < q₂) :
    gammaLaplaceCdfTransform p q₂ (cdf μ) < gammaLaplaceCdfTransform p q₁ (cdf μ) ↔
      0 < μ (Ioi 0) := by
  refine ⟨fun hlt ↦ ?_, fun hμ ↦ gammaLaplaceCdfTransform_cdf_strictAnti_rate hμ hp hq₁ hq₁₂⟩
  by_contra hnot
  have hzero : μ (Ioi 0) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hnot)
  have hae : ∀ᵐ y ∂μ, y ≤ 0 := by
    rw [ae_iff]
    simpa only [Set.Ioi_def, not_le] using hzero
  have hq₂ : 0 < q₂ := hq₁.trans hq₁₂
  have heq : gammaLaplaceCdfTransform p q₂ (cdf μ) = gammaLaplaceCdfTransform p q₁ (cdf μ) := by
    rw [gammaLaplaceCdfTransform_cdf_eq hp hq₂, gammaLaplaceCdfTransform_cdf_eq hp hq₁]
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [max_eq_right hy, mul_zero, mul_zero]
  exact hlt.ne heq

/-- `q ↦ gammaLaplaceCdfTransform p q (cdf μ)` is antitone on `(0, ∞)` for `0 < p`. -/
theorem antitoneOn_gammaLaplaceCdfTransform_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 0 < p) :
    AntitoneOn (fun q ↦ gammaLaplaceCdfTransform p q (cdf μ)) (Ioi 0) :=
  fun _ hq₁ _ _hq₂ hq₁₂ ↦ gammaLaplaceCdfTransform_cdf_anti_rate hp hq₁ hq₁₂

/-- `q ↦ gammaLaplaceCdfTransform p q (cdf μ)` is strictly antitone on `(0, ∞)` for `0 < p`
whenever `0 < μ (Set.Ioi 0)`. -/
theorem strictAntiOn_gammaLaplaceCdfTransform_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : 0 < μ (Ioi 0)) {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (fun q ↦ gammaLaplaceCdfTransform p q (cdf μ)) (Ioi 0) :=
  fun _ hq₁ _ _hq₂ hq₁₂ ↦ gammaLaplaceCdfTransform_cdf_strictAnti_rate hμ hp hq₁ hq₁₂

/-- Unit-shape specialization (`p = 1`): for any Borel probability measure `μ` on `ℝ` and `0 < q`,
`gammaLaplaceCdfTransform 1 q (cdf μ) = ∫ y, Real.exp (-(q * max y 0)) ∂μ`. -/
theorem gammaLaplaceCdfTransform_cdf_one_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 0 < q) :
    gammaLaplaceCdfTransform 1 q (cdf μ) = ∫ y, Real.exp (-(q * max y 0)) ∂μ := by
  rw [gammaLaplaceCdfTransform_cdf_eq zero_lt_one hq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  exact Real.regularizedUpperGamma_one_left (mul_nonneg hq.le (le_max_right y 0))

/-- Unit-shape specialization (`p = 1`) for probability measures carried by `[0, ∞)`:
`gammaLaplaceCdfTransform 1 q (cdf μ) = ∫ y, Real.exp (-(q * y)) ∂μ`. -/
theorem gammaLaplaceCdfTransform_cdf_one_left_of_ae_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, 0 ≤ y) {q : ℝ} (hq : 0 < q) :
    gammaLaplaceCdfTransform 1 q (cdf μ) = ∫ y, Real.exp (-(q * y)) ∂μ := by
  rw [gammaLaplaceCdfTransform_cdf_one_left hq]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with y hy
  rw [max_eq_left hy]

/-! ### Gamma-law specializations -/

/-- Gamma-law specialization: for shape `0 < m`, rate `0 < r`, and transform parameters `0 < p`,
`0 < q`,
`gammaLaplaceCdfTransform p q (cdf (gammaMeasure m r)) =`
`(1 / (Real.Gamma p * Real.Gamma m)) *`
`∫ u in Set.Ioi (0 : ℝ), u ^ (m - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u)`.
-/
theorem gammaLaplaceCdfTransform_gammaMeasure {m r p q : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) :
    gammaLaplaceCdfTransform p q (cdf (gammaMeasure m r)) =
      (1 / (Real.Gamma p * Real.Gamma m)) *
        ∫ u in Ioi (0 : ℝ),
          u ^ (m - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u) := by
  have hprob : IsProbabilityMeasure (gammaMeasure m r) := isProbabilityMeasure_gammaMeasure hm hr
  have hae : ∀ᵐ y ∂gammaMeasure m r, 0 ≤ y :=
    (TauCeti.Probability.ae_pos_gammaMeasure m r).mono fun _ hy ↦ hy.le
  rw [gammaLaplaceCdfTransform_cdf_eq_of_ae_nonneg hae hp hq,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hm hr]
  simp_rw [smul_eq_mul, Real.regularizedUpperGamma_of_pos_left hp]
  have hcongr :
      ∫ y in Ioi (0 : ℝ),
          r ^ m / Real.Gamma m * y ^ (m - 1) * Real.exp (-(r * y)) *
            (Real.upperIncompleteGamma p (q * y) / Real.Gamma p) =
        ∫ y in Ioi (0 : ℝ),
          (1 / (Real.Gamma p * Real.Gamma m)) *
            (r * ((r * y) ^ (m - 1) * Real.exp (-(r * y)) *
              Real.upperIncompleteGamma p ((q / r) * (r * y)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hrpow : (r * y) ^ (m - 1) = r ^ (m - 1) * y ^ (m - 1) :=
      Real.mul_rpow hr.le hy.le
    have hr_mul : r * r ^ (m - 1) = r ^ m := by
      have h := Real.rpow_add hr 1 (m - 1)
      rw [Real.rpow_one, add_sub_cancel] at h
      exact h.symm
    have hqr : (q / r) * (r * y) = q * y := by field_simp [hr.ne']
    rw [hrpow, hqr]
    calc
      r ^ m / Real.Gamma m * y ^ (m - 1) * Real.exp (-(r * y)) *
          (Real.upperIncompleteGamma p (q * y) / Real.Gamma p)
        = (1 / (Real.Gamma p * Real.Gamma m)) *
            ((r ^ m * y ^ (m - 1)) * Real.exp (-(r * y)) *
              Real.upperIncompleteGamma p (q * y)) := by ring
      _ = (1 / (Real.Gamma p * Real.Gamma m)) *
            (r * (r ^ (m - 1) * y ^ (m - 1) * Real.exp (-(r * y)) *
              Real.upperIncompleteGamma p (q * y))) := by
          rw [← hr_mul]
          ring
  rw [hcongr, integral_const_mul, integral_const_mul]
  congr 1
  have hscale := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (m - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u))
    (0 : ℝ) hr
  rw [mul_zero, smul_eq_mul] at hscale
  rw [hscale, mul_inv_cancel_left₀ hr.ne']

/-- Closed-form unit-shape Gamma–Laplace transform of a Gamma law: for `0 < m`, `0 < r`, and
`0 < q`,
`gammaLaplaceCdfTransform 1 q (cdf (gammaMeasure m r)) = (r / (r + q)) ^ m`. -/
theorem gammaLaplaceCdfTransform_gammaMeasure_one_left {m r q : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hq : 0 < q) :
    gammaLaplaceCdfTransform 1 q (cdf (gammaMeasure m r)) = (r / (r + q)) ^ m := by
  rw [gammaLaplaceCdfTransform_gammaMeasure hm hr zero_lt_one hq, Real.Gamma_one, one_mul]
  have hcongr :
      ∫ u in Ioi (0 : ℝ),
          u ^ (m - 1) * Real.exp (-u) * Real.upperIncompleteGamma 1 ((q / r) * u) =
        ∫ u in Ioi (0 : ℝ), u ^ (m - 1) * Real.exp (-((1 + q / r) * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [Real.upperIncompleteGamma_one_left (mul_nonneg (div_nonneg hq.le hr.le) hu.le),
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hrate : 0 < 1 + q / r := by positivity
  rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hm hrate]
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hpow : (1 + q / r) ^ (-m) = (r / (r + q)) ^ m := by
    have hsum : 1 + q / r = (r + q) / r := by field_simp [hr.ne']
    rw [hsum, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  calc
    (1 / Real.Gamma m) * ((1 + q / r) ^ (-m) * Real.Gamma m)
      = (1 + q / r) ^ (-m) * (Real.Gamma m / Real.Gamma m) := by ring
    _ = (r / (r + q)) ^ m := by rw [hpow, div_self hGm, mul_one]

/-- Closed-form Gamma–Laplace transform of an exponential law (`gammaMeasure 1 r`): for `0 < r`,
`0 < p`, and `0 < q`,
`gammaLaplaceCdfTransform p q (cdf (gammaMeasure 1 r)) = 1 - (q / (q + r)) ^ p`. -/
theorem gammaLaplaceCdfTransform_gammaMeasure_one_shape {r p q : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hq : 0 < q) :
    gammaLaplaceCdfTransform p q (cdf (gammaMeasure 1 r)) = 1 - (q / (q + r)) ^ p := by
  rw [gammaLaplaceCdfTransform_gammaMeasure zero_lt_one hr hp hq, Real.Gamma_one, mul_one]
  let K : ℝ × ℝ → ℝ≥0∞ :=
    ({z : ℝ × ℝ | (q / r) * z.1 < z.2}).indicator
      (fun z ↦ ENNReal.ofReal (Real.exp (-z.1) * z.2 ^ (p - 1) * Real.exp (-z.2)))
  have hS : MeasurableSet {z : ℝ × ℝ | (q / r) * z.1 < z.2} :=
    measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd
  have hK_meas : Measurable K :=
    ((((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_fst).mul
      (measurable_snd.pow_const _)).mul
        ((Real.continuous_exp.comp continuous_neg).measurable.comp
          measurable_snd)).ennreal_ofReal.indicator hS
  have hleft :
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K (u, t) =
        ENNReal.ofReal (∫ u in Ioi (0 : ℝ),
          u ^ ((1 : ℝ) - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u)) := by
    have hinner : ∀ u ∈ Ioi (0 : ℝ),
        ∫⁻ t in Ioi (0 : ℝ), K (u, t) =
          ENNReal.ofReal (u ^ ((1 : ℝ) - 1) * Real.exp (-u) *
            Real.upperIncompleteGamma p ((q / r) * u)) := by
      intro u (hu : 0 < u)
      have hqu : 0 ≤ (q / r) * u := mul_nonneg (div_nonneg hq.le hr.le) hu.le
      have hind : (fun t : ℝ ↦ K (u, t)) =
          (Ioi ((q / r) * u)).indicator
            (fun t ↦ ENNReal.ofReal (Real.exp (-u) * t ^ (p - 1) * Real.exp (-t))) := by
        ext t
        simp only [K, indicator_apply, Set.mem_ofPred_eq, mem_Ioi]
      have hinter : Ioi ((q / r) * u) ∩ Ioi (0 : ℝ) = Ioi ((q / r) * u) :=
        inter_eq_left.2 (Ioi_subset_Ioi hqu)
      rw [hind, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hinter]
      have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-u) * (t ^ (p - 1) * Real.exp (-t)))
          (Ioi ((q / r) * u)) :=
        (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hp hqu).const_mul _
      have hae_t : 0 ≤ᵐ[volume.restrict (Ioi ((q / r) * u))]
          fun t : ℝ ↦ Real.exp (-u) * (t ^ (p - 1) * Real.exp (-t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.rpow_nonneg (hqu.trans_lt ht).le _) (Real.exp_pos _).le)
      have heq_t :
          ∫ t in Ioi ((q / r) * u), Real.exp (-u) * (t ^ (p - 1) * Real.exp (-t)) =
            u ^ ((1 : ℝ) - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u) := by
        rw [integral_const_mul, Real.upperIncompleteGamma_eq_integral hqu]
        simp only [sub_self, Real.rpow_zero, one_mul]
      rw [← heq_t, ofReal_integral_eq_lintegral_ofReal hint_t hae_t]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      congr 1
      ring
    have hker_eq :
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K (u, t) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((1 : ℝ) - 1) * Real.exp (-u) *
            Real.upperIncompleteGamma p ((q / r) * u)) :=
      setLIntegral_congr_fun measurableSet_Ioi hinner
    have hint_u : IntegrableOn
        (fun u : ℝ ↦
          u ^ ((1 : ℝ) - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u))
        (Ioi 0) := by
      have hdom : IntegrableOn (fun u : ℝ ↦ Real.Gamma p * (u ^ ((1 : ℝ) - 1) * Real.exp (-u)))
          (Ioi 0) :=
        (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos zero_lt_one le_rfl).const_mul _
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * Real.exp (-u) *
            Real.upperIncompleteGamma p ((q / r) * u))
          (volume.restrict (Ioi 0)) :=
        (((measurable_id'.pow_const _).mul (Real.continuous_exp.comp continuous_neg).measurable).mul
          ((Real.continuous_upperIncompleteGamma hp).comp
            (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have h1 : 0 ≤ u ^ ((1 : ℝ) - 1) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg h1 (Real.upperIncompleteGamma_nonneg p _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.upperIncompleteGamma_le_gamma hp _) h1
    have hae_u : 0 ≤ᵐ[volume.restrict (Ioi 0)]
        fun u : ℝ ↦
          u ^ ((1 : ℝ) - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
        (Real.upperIncompleteGamma_nonneg p _)
    rw [hker_eq, ← ofReal_integral_eq_lintegral_ofReal hint_u hae_u]
  have hright :
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), K (u, t) =
        ENNReal.ofReal (Real.Gamma p * (1 - (q / (q + r)) ^ p)) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ u in Ioi (0 : ℝ), K (u, t) =
          ENNReal.ofReal (t ^ (p - 1) * Real.exp (-t) *
            (1 - Real.exp (-((r / q) * t)))) := by
      intro t (ht : 0 < t)
      have hrt : 0 ≤ (r / q) * t := mul_nonneg (div_nonneg hr.le hq.le) ht.le
      have hiff : ∀ u : ℝ, (q / r) * u < t ↔ u < (r / q) * t := fun u ↦ by
        rw [← lt_div_iff₀' (div_pos hq hr), div_div_eq_mul_div, mul_comm t r, div_mul_eq_mul_div]
      have hind : (fun u : ℝ ↦ K (u, t)) =
          (Iio ((r / q) * t)).indicator
            (fun u ↦ ENNReal.ofReal (Real.exp (-u) * t ^ (p - 1) * Real.exp (-t))) := by
        ext u
        simp only [K, indicator_apply, Set.mem_ofPred_eq, mem_Iio, hiff]
      rw [hind, lintegral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
      have hint_u : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u)) volume 0 ((r / q) * t) :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
      have hint_u' : IntegrableOn (fun u : ℝ ↦ (t ^ (p - 1) * Real.exp (-t)) * Real.exp (-u))
          (Ioo 0 ((r / q) * t)) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).1 hint_u).const_mul _
      have hae_u : 0 ≤ᵐ[volume.restrict (Ioo 0 ((r / q) * t))]
          fun u : ℝ ↦ (t ^ (p - 1) * Real.exp (-t)) * Real.exp (-u) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have heq_u :
          ∫ u in Ioo 0 ((r / q) * t), (t ^ (p - 1) * Real.exp (-t)) * Real.exp (-u) =
            t ^ (p - 1) * Real.exp (-t) * (1 - Real.exp (-((r / q) * t))) := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hrt,
          intervalIntegral.integral_comp_neg fun u ↦ Real.exp u, integral_exp]
        simp only [neg_zero, Real.exp_zero]
      rw [← heq_u, ofReal_integral_eq_lintegral_ofReal hint_u' hae_u]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      congr 1
      ring
    have hker_eq :
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), K (u, t) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1) * Real.exp (-t) *
            (1 - Real.exp (-((r / q) * t)))) :=
      setLIntegral_congr_fun measurableSet_Ioi hinner
    have hdiff_int :
        IntegrableOn (fun t : ℝ ↦
          t ^ (p - 1) * Real.exp (-t) - t ^ (p - 1) * Real.exp (-((1 + r / q) * t))) (Ioi 0) := by
      refine (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hp le_rfl).sub ?_
      exact Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hp (by positivity) le_rfl
    have heq_diff :
        ∫ t in Ioi (0 : ℝ),
            (t ^ (p - 1) * Real.exp (-t) - t ^ (p - 1) * Real.exp (-((1 + r / q) * t))) =
          Real.Gamma p * (1 - (q / (q + r)) ^ p) := by
      rw [integral_sub (Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos hp le_rfl)
        (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hp (by positivity) le_rfl)]
      have h1 : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-t) = Real.Gamma p := by
        simpa using Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hp zero_lt_one
      have h2 : ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-((1 + r / q) * t)) =
          (1 + r / q) ^ (-p) * Real.Gamma p :=
        Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hp (by positivity)
      have hpow : (1 + r / q) ^ (-p) = (q / (q + r)) ^ p := by
        have hsum : 1 + r / q = (q + r) / q := by field_simp [hq.ne']
        rw [hsum, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      rw [h1, h2, hpow]
      ring
    have hcongr_t :
        IntegrableOn
          (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-t) * (1 - Real.exp (-((r / q) * t))))
          (Ioi 0) := by
      refine hdiff_int.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      have hexp : Real.exp (-t) * Real.exp (-((r / q) * t)) =
          Real.exp (-((1 + r / q) * t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mul_sub, mul_one, mul_assoc, hexp]
    have hae_t : 0 ≤ᵐ[volume.restrict (Ioi 0)]
        fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-t) * (1 - Real.exp (-((r / q) * t))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hexp : Real.exp (-((r / q) * t)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (div_nonneg hr.le hq.le) ht.le))
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
        (sub_nonneg.2 hexp)
    have hint_eq :
        ∫ t in Ioi (0 : ℝ),
            t ^ (p - 1) * Real.exp (-t) * (1 - Real.exp (-((r / q) * t))) =
          Real.Gamma p * (1 - (q / (q + r)) ^ p) := by
      rw [← heq_diff]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hexp : Real.exp (-t) * Real.exp (-((r / q) * t)) =
          Real.exp (-((1 + r / q) * t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mul_sub, mul_one, mul_assoc, hexp]
    rw [hker_eq, ← hint_eq, ofReal_integral_eq_lintegral_ofReal hcongr_t hae_t]
  have htonelli :
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K (u, t) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), K (u, t) :=
    (lintegral_prod K hK_meas.aemeasurable).symm.trans
      (lintegral_prod_symm K hK_meas.aemeasurable)
  have hofReal :
      ENNReal.ofReal (∫ u in Ioi (0 : ℝ),
          u ^ ((1 : ℝ) - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u)) =
        ENNReal.ofReal (Real.Gamma p * (1 - (q / (q + r)) ^ p)) :=
    hleft.symm.trans (htonelli.trans hright)
  have hLHS_nn :
      0 ≤ ∫ u in Ioi (0 : ℝ),
        u ^ ((1 : ℝ) - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
        (Real.upperIncompleteGamma_nonneg p _)
  have hRHS_nn : 0 ≤ Real.Gamma p * (1 - (q / (q + r)) ^ p) := by
    have hle : (q / (q + r)) ^ p ≤ 1 :=
      Real.rpow_le_one (div_nonneg hq.le (add_pos hq hr).le)
        ((div_le_one (add_pos hq hr)).2 (le_add_of_nonneg_right hr.le)) hp.le
    exact mul_nonneg (Real.Gamma_pos_of_pos hp).le (sub_nonneg.2 hle)
  have hint_val :
      ∫ u in Ioi (0 : ℝ),
          u ^ ((1 : ℝ) - 1) * Real.exp (-u) * Real.upperIncompleteGamma p ((q / r) * u) =
        Real.Gamma p * (1 - (q / (q + r)) ^ p) := by
    simpa only [ENNReal.toReal_ofReal hLHS_nn, ENNReal.toReal_ofReal hRHS_nn] using
      congrArg ENNReal.toReal hofReal
  rw [hint_val]
  have hGp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  field_simp

/-! ### Dirac evaluations and concrete non-vacuity witnesses -/

/-- Evaluation of `gammaLaplaceCdfTransform` on a Dirac point mass `Measure.dirac a`: for
`0 < p` and `0 < q`, `gammaLaplaceCdfTransform p q (cdf (Measure.dirac a)) =`
`Real.regularizedUpperGamma p (q * max a 0)`. -/
theorem gammaLaplaceCdfTransform_dirac (a : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    gammaLaplaceCdfTransform p q (cdf (Measure.dirac a)) =
      Real.regularizedUpperGamma p (q * max a 0) := by
  rw [gammaLaplaceCdfTransform_cdf_eq hp hq]
  exact integral_dirac (fun y ↦ Real.regularizedUpperGamma p (q * max y 0)) a

/-- Concrete evaluation on the Dirac mass at `0`: for `0 < p` and `0 < q`,
`gammaLaplaceCdfTransform p q (cdf (Measure.dirac 0)) = 1`. -/
@[simp]
theorem gammaLaplaceCdfTransform_dirac_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    gammaLaplaceCdfTransform p q (cdf (Measure.dirac 0)) = 1 := by
  rw [gammaLaplaceCdfTransform_dirac 0 hp hq, max_self, mul_zero,
    Real.regularizedUpperGamma_zero_right hp]

/-- Concrete witness for the standard exponential law `gammaMeasure 1 1` at unit transform
parameters `p = 1`, `q = 1`: `gammaLaplaceCdfTransform 1 1 (cdf (gammaMeasure 1 1)) = 1 / 2`. -/
theorem gammaLaplaceCdfTransform_gammaMeasure_one_one :
    gammaLaplaceCdfTransform 1 1 (cdf (gammaMeasure 1 1)) = 1 / 2 := by
  rw [gammaLaplaceCdfTransform_gammaMeasure_one_left zero_lt_one zero_lt_one zero_lt_one]
  norm_num

/-- Strict rate-antitonicity witness on `gammaMeasure 1 1`:
`gammaLaplaceCdfTransform 1 2 (cdf (gammaMeasure 1 1)) <`
`gammaLaplaceCdfTransform 1 1 (cdf (gammaMeasure 1 1))`. -/
theorem gammaLaplaceCdfTransform_gammaMeasure_one_two_lt_one_one :
    gammaLaplaceCdfTransform 1 2 (cdf (gammaMeasure 1 1)) <
      gammaLaplaceCdfTransform 1 1 (cdf (gammaMeasure 1 1)) := by
  rw [gammaLaplaceCdfTransform_gammaMeasure_one_left zero_lt_one zero_lt_one zero_lt_two,
    gammaLaplaceCdfTransform_gammaMeasure_one_one]
  norm_num

end ProbabilityTheory

end
