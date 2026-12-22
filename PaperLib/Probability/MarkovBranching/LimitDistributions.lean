module

public import PaperLib.Probability.Distributions.MittagLeffler
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Limiting Probability Distributions for Markov Branching with Immigration

Constructive continuous and mixed limiting probability laws arising in critical and
infinite-variance continuous-time Markov branching processes with non-homogeneous Poisson
immigration, together with their Laplace transforms, atomlessness, and `cdf` regularity under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.isContinuousCompletelyMonotoneOnIoi_branchingPowerLaplace`: complete
  monotonicity on $(0, \infty)$ and continuity on $[0, \infty)$ of
  $\lambda \mapsto 1 - \lambda^\alpha (1 + \lambda^\gamma)^{-\alpha / \gamma}$.
* `ProbabilityTheory.branchingPowerLimitMeasure`: power-Mittag--Leffler law $D(\alpha, \gamma)$ on
  $[0, \infty)$.
* `ProbabilityTheory.branchingZeroMixturePowerLimitMeasure`: zero-inflated mixture
  $w \delta_0 + (1 - w) D(\alpha, \gamma)$.
* `ProbabilityTheory.branchingMittagLefflerMixtureMeasure`: zero-inflated Mittag--Leffler mixture
  $\frac{d}{1 + d} \delta_0 + \frac{1}{1 + d} \mathrm{ML}(\gamma, 1)$.
* `ProbabilityTheory.betaUnitMeasure`, `ProbabilityTheory.branchingBetaPowerLimitMeasure`:
  Beta-power scale mixture $D_1(\theta, \alpha, \gamma)$ of $U^{1 / \gamma} X$.
* `ProbabilityTheory.branchingCompoundLimitMeasure`: zero-truncated compound-Poisson limit law
  $D_2(\theta, \alpha, \gamma)$.
* `ProbabilityTheory.branchingStableLimitMeasure`: one-sided $\alpha$-stable law $D_3(\alpha)$
  with Laplace transform $e^{-\lambda^\alpha}$, identified with `stableSubMeasure (2 * α) 1` on
  $(0, 1)$ and `Measure.dirac 1` at $1$.

## References

* Kosto V. Mitov, Nikolay M. Yanev, *Markov branching process with infinite variance and
  non-homogeneous immigration with infinite mean*, arXiv:2501.03270 (2025) (source licensed
  under CC BY 4.0).
-/

namespace ProbabilityTheory

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### 1. Shared Laplace, Support, and Atomlessness Helpers -/

private lemma isContinuousCompletelyMonotoneOnIoi_of_neg_deriv {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0)) (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0))
    (hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    (hderiv : TauCeti.IsCompletelyMonotoneOnIoi (fun t ↦ -deriv f t)) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi f := by
  rw [TauCeti.isContinuousCompletelyMonotoneOnIoi_iff]
  refine ⟨hcont, hsmooth, fun n t ht ↦ ?_⟩
  rcases n with _ | n
  · simpa [iteratedDeriv_zero] using hnonneg t ht
  · have h := hderiv.neg_one_pow_mul_iteratedDeriv_nonneg n ht
    rw [iteratedDeriv_fun_neg] at h; rw [iteratedDeriv_succ', pow_succ]; linarith

private lemma isProbabilityMeasure_map_coe_bernsteinMeasure {f : ℝ → ℝ}
    (hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f) (hf0 : f 0 = 1) :
    IsProbabilityMeasure ((TauCeti.bernsteinMeasure f).map ((↑) : ℝ≥0 → ℝ)) := by
  have := TauCeti.isProbabilityMeasure_bernsteinMeasure hcm hf0
  exact (Measure.isProbabilityMeasure_map_iff NNReal.continuous_coe.measurable.aemeasurable).mpr
    inferInstance

private lemma map_coe_bernsteinMeasure_Iio_zero (f : ℝ → ℝ) :
    ((TauCeti.bernsteinMeasure f).map ((↑) : ℝ≥0 → ℝ)) (Iio 0) = 0 := by
  rw [Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Iio,
    show ((↑) : ℝ≥0 → ℝ) ⁻¹' Iio 0 = ∅ from
      eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr x.coe_nonneg hx, measure_empty]

private lemma integral_exp_neg_mul_map_coe_bernsteinMeasure {f : ℝ → ℝ}
    (hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂((TauCeti.bernsteinMeasure f).map ((↑) : ℝ≥0 → ℝ)) = f s := by
  rw [integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop),
    ← TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_bernsteinMeasure hcm hs]

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; convert hμ using 2; ext x; simp

private lemma integrable_exp_neg_mul_of_Iio_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ Real.exp (-(s * x))) μ :=
  Integrable.of_bound (by fun_prop) 1 ((ae_nonneg_of_Iio_zero hμ).mono fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx)))

private lemma measure_Iio_zero_conv {μ ν : Measure ℝ}
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) : (μ ∗ ν) (Iio 0) = 0 := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_of_Iio_zero hμ),
    Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_of_Iio_zero hν)] with p h1 h2
  simp [add_nonneg h1 h2]

private lemma integral_exp_neg_mul_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂(μ ∗ ν) =
      (∫ x, Real.exp (-(s * x)) ∂μ) * (∫ x, Real.exp (-(s * x)) ∂ν) := by
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop),
    show (fun p : ℝ × ℝ ↦ Real.exp (-(s * (p.1 + p.2)))) =
      fun p : ℝ × ℝ ↦ Real.exp (-(s * p.1)) * Real.exp (-(s * p.2)) from
        funext fun p ↦ by rw [← Real.exp_add]; congr 1; ring,
    integral_prod _ ((integrable_exp_neg_mul_of_Iio_zero hμ hs).mul_prod
      (integrable_exp_neg_mul_of_Iio_zero hν hs))]
  simp_rw [integral_const_mul]; rw [integral_mul_const]

private lemma convolutionPower_Iio_zero {μ : Measure ℝ}
    (hμ : μ (Iio 0) = 0) (n : ℕ) : μ.convolutionPower n (Iio 0) = 0 := by
  induction n with
  | zero => simp [Measure.dirac_apply' _ measurableSet_Iio]
  | succ n ih => rw [Measure.convolutionPower_succ]; exact measure_Iio_zero_conv ih hμ

private lemma integral_exp_neg_mul_convolutionPower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∫ x, Real.exp (-(s * x)) ∂(μ.convolutionPower n) = (∫ x, Real.exp (-(s * x)) ∂μ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ,
      integral_exp_neg_mul_conv (convolutionPower_Iio_zero hμ n) hμ hs, ih, pow_succ]

private lemma nullSingletonClass_conv_of_right {μ ν : Measure ℝ}
    [IsFiniteMeasure ν] [NullSingletonClass ν] :
    NullSingletonClass (μ ∗ ν) := by
  refine ⟨fun x₀ ↦ ?_⟩
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton x₀),
    Measure.prod_apply (measurable_add (measurableSet_singleton x₀))]
  refine (lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans lintegral_zero
  have hpre : Prod.mk y ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {x₀}) = {x₀ - y} := by
    ext z; simp [eq_sub_iff_add_eq']
  rw [hpre, measure_singleton]

private lemma nullSingletonClass_sum {ι : Type*} (μ : ι → Measure ℝ)
    [∀ i, NullSingletonClass (μ i)] : NullSingletonClass (Measure.sum μ) :=
  ⟨fun x₀ ↦ by rw [Measure.sum_apply _ (measurableSet_singleton x₀)]; simp [measure_singleton]⟩

private lemma nullSingletonClass_smul (c : ℝ≥0∞) (μ : Measure ℝ) [NullSingletonClass μ] :
    NullSingletonClass (c • μ) := ⟨fun x₀ ↦ by simp [measure_singleton]⟩

private lemma norm_cexp_I_mul_real (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma cauchyKernel_laplace_integral_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Iio 0) = 0) (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ, Complex.exp (-(x : ℂ)) *
        ((ε : ℂ) / ((ε : ℂ) - Complex.I * ((x - x₀ : ℝ) : ℂ))) ∂μ) =
      (ε : ℂ) * ∫ y in Ioi (0 : ℝ), Complex.exp (-((ε : ℂ) * (y : ℂ))) *
        Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) *
        (∫ x : ℝ, Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ))) ∂μ) := by
  set G : ℝ → ℂ := fun y ↦ ∫ x : ℝ, Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ))) ∂μ
  set Φ : ℝ × ℝ → ℂ := fun p ↦ (ε : ℂ) * Complex.exp (-((ε : ℂ) * (p.1 : ℂ))) *
    Complex.exp (-(Complex.I * (p.1 : ℂ) * (x₀ : ℂ))) *
    Complex.exp (-((1 - Complex.I * (p.1 : ℂ)) * (p.2 : ℂ)))
  have hnorm_ker : ∀ y x : ℝ,
      ‖Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ)))‖ = Real.exp (-x) := fun y x ↦ by
    rw [Complex.norm_exp, show (-((1 - Complex.I * (y : ℂ)) * (x : ℂ))).re = -x by
      simp [Complex.mul_re]]
  have hΦ_int : Integrable Φ ((volume.restrict (Ioi 0)).prod μ) := by
    refine (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).const_mul
      ε).mul_prod (integrable_const (1 : ℝ))).mono' (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_of_Iio_zero hsupp)] with p _ hp2
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
      Complex.norm_exp, show (-((ε : ℂ) * (p.1 : ℂ))).re = -ε * p.1 by simp,
      show -(Complex.I * (p.1 : ℂ) * (x₀ : ℂ)) =
        Complex.I * ((-p.1 : ℝ) : ℂ) * (x₀ : ℂ) by push_cast; ring,
      norm_cexp_I_mul_real, mul_one, hnorm_ker p.1 p.2]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp2))
      (mul_nonneg hε.le (Real.exp_pos (-ε * p.1)).le)).trans_eq (mul_one _)
  have hlhs : (∫ x : ℝ, (∫ y in Ioi (0 : ℝ), Φ (y, x)) ∂μ) =
      ∫ x : ℝ, Complex.exp (-(x : ℂ)) *
        ((ε : ℂ) / ((ε : ℂ) - Complex.I * ((x - x₀ : ℝ) : ℂ))) ∂μ := by
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_); dsimp only
    set a : ℂ := -((ε : ℂ) - Complex.I * ((x - x₀ : ℝ) : ℂ))
    have ha : a.re < 0 := by simp [a, hε]
    have hΦ_eq : (fun y : ℝ ↦ Φ (y, x)) =
        fun y : ℝ ↦ ((ε : ℂ) * Complex.exp (-(x : ℂ))) * Complex.exp (a * (y : ℂ)) := by
      ext y; dsimp only [Φ]
      have hexp : Complex.exp (-((ε : ℂ) * (y : ℂ))) *
          Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) *
          Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ))) =
          Complex.exp (-(x : ℂ)) * Complex.exp (a * (y : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; dsimp only [a]; push_cast; ring
      calc (ε : ℂ) * Complex.exp (-((ε : ℂ) * (y : ℂ))) *
            Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) *
            Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ)))
          = (ε : ℂ) * (Complex.exp (-((ε : ℂ) * (y : ℂ))) *
              Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) *
              Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ)))) := by ring
        _ = ((ε : ℂ) * Complex.exp (-(x : ℂ))) * Complex.exp (a * (y : ℂ)) := by
            rw [hexp]; ring
    rw [hΦ_eq, integral_const_mul, integral_exp_mul_complex_Ioi ha 0]
    dsimp only [a]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [neg_div_neg_eq]; ring
  have hrhs : (∫ y in Ioi (0 : ℝ), (∫ x : ℝ, Φ (y, x) ∂μ)) = (ε : ℂ) * ∫ y in Ioi (0 : ℝ),
      Complex.exp (-((ε : ℂ) * (y : ℂ))) *
        Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) * G y := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hrhs1 : (∫ x : ℝ, Φ (y, x) ∂μ) = ((ε : ℂ) * Complex.exp (-((ε : ℂ) * (y : ℂ))) *
        Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ)))) * G y := by
      have hΦy : (fun x : ℝ ↦ Φ (y, x)) = fun x : ℝ ↦ ((ε : ℂ) *
          Complex.exp (-((ε : ℂ) * (y : ℂ))) *
          Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ)))) *
          Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ))) := rfl
      rw [hΦy, integral_const_mul]
    rw [hrhs1]; ring
  exact hlhs.symm.trans ((integral_prod_symm Φ hΦ_int).symm.trans
    ((integral_prod Φ hΦ_int).trans hrhs))

private lemma tendsto_cauchyKernel_laplace_zero {G : ℝ → ℂ}
    (hG_cont : Continuous G) (hG_bound : ∀ y : ℝ, ‖G y‖ ≤ 1)
    (hdecay : Tendsto G atTop (𝓝 0)) (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * ∫ y in Ioi (0 : ℝ),
      Complex.exp (-((((n : ℝ) + 1)⁻¹ : ℝ) * (y : ℂ))) *
        Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) * G y) atTop (𝓝 0) := by
  set ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hdecay (δ / 2) (half_pos hδ)
  set M : ℝ := max M₀ 0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hε := hε_pos n
  have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn_gt : 2 * M / δ < n + 1 := by linarith [hN]
  have hεM : ε n * M < δ / 2 := by
    dsimp [ε]; rw [inv_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    rw [div_lt_iff₀ hδ] at hn_gt; linarith
  have hint_lhs : IntegrableOn (fun y : ℝ ↦ ‖Complex.exp (-((ε n : ℂ) * (y : ℂ))) *
      Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) * G y‖) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).mono' (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun y _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
          Complex.norm_exp, show (-((ε n : ℂ) * (y : ℂ))).re = -(ε n) * y by simp,
          show -(Complex.I * (y : ℂ) * (x₀ : ℂ)) =
            Complex.I * ((-y : ℝ) : ℂ) * (x₀ : ℂ) by push_cast; ring,
          norm_cexp_I_mul_real, mul_one]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hG_bound y))
  have hmono : ∀ y ∈ Ioi (0 : ℝ), ‖Complex.exp (-((ε n : ℂ) * (y : ℂ))) *
      Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) * G y‖ ≤
      (Ioc 0 M).indicator (fun _ ↦ (1 : ℝ)) y + (δ / 2) * Real.exp (-(ε n) * y) := fun y hy ↦ by
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show (-((ε n : ℂ) * (y : ℂ))).re = -(ε n) * y by simp,
      show -(Complex.I * (y : ℂ) * (x₀ : ℂ)) =
        Complex.I * ((-y : ℝ) : ℂ) * (x₀ : ℂ) by push_cast; ring,
      norm_cexp_I_mul_real, mul_one]
    by_cases hyM : y ≤ M
    · rw [Set.indicator_of_mem (⟨hy, hyM⟩ : y ∈ Ioc 0 M)]
      have h1 : Real.exp (-(ε n) * y) * ‖G y‖ ≤ 1 :=
        (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hε.le) hy.le)) (hG_bound y) (norm_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      linarith [mul_nonneg (half_pos hδ).le (Real.exp_pos (-(ε n) * y)).le]
    · rw [Set.indicator_of_notMem (fun (h : y ∈ Ioc 0 M) ↦ hyM h.2), zero_add]
      have hGy : ‖G y‖ ≤ δ / 2 := by
        simpa using (hM₀ y ((le_max_left M₀ 0).trans (le_of_not_ge hyM))).le
      linarith [mul_le_mul_of_nonneg_left hGy (Real.exp_pos (-(ε n) * y)).le]
  have hint_bound : (∫ y in Ioi (0 : ℝ), ‖Complex.exp (-((ε n : ℂ) * (y : ℂ))) *
      Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) * G y‖) ≤ M + (δ / 2) * (ε n)⁻¹ := by
    have hi1 : IntegrableOn (fun y : ℝ ↦ (Ioc 0 M).indicator (fun _ ↦ (1 : ℝ)) y) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
    have hi2 : IntegrableOn (fun y : ℝ ↦ (δ / 2) * Real.exp (-(ε n) * y)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).const_mul (δ / 2)
    have hle := setIntegral_mono_on hint_lhs (hi1.add hi2) measurableSet_Ioi hmono
    have h_add : (∫ y in Ioi (0 : ℝ),
        ((fun y : ℝ ↦ (Ioc 0 M).indicator (fun _ ↦ (1 : ℝ)) y) +
          (fun y : ℝ ↦ (δ / 2) * Real.exp (-(ε n) * y))) y) =
        (∫ y in Ioi (0 : ℝ), (Ioc 0 M).indicator (fun _ ↦ (1 : ℝ)) y) +
          ∫ y in Ioi (0 : ℝ), (δ / 2) * Real.exp (-(ε n) * y) := integral_add hi1 hi2
    have hM_eq : max M₀ 0 = M := rfl
    rw [h_add, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Ioc_of_le (le_max_right M₀ 0), sub_zero, hM_eq,
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hε) 0] at hle
    have hexp_val : (-Real.exp (-(ε n) * 0) / -(ε n)) = (ε n)⁻¹ := by simp
    rw [hexp_val] at hle; exact hle
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  calc ε n * ‖∫ y in Ioi (0 : ℝ), Complex.exp (-((ε n : ℂ) * (y : ℂ))) *
        Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) * G y‖
      ≤ ε n * ∫ y in Ioi (0 : ℝ), ‖Complex.exp (-((ε n : ℂ) * (y : ℂ))) *
          Complex.exp (-(Complex.I * (y : ℂ) * (x₀ : ℂ))) * G y‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hε.le
    _ ≤ ε n * (M + (δ / 2) * (ε n)⁻¹) := mul_le_mul_of_nonneg_left hint_bound hε.le
    _ = ε n * M + δ / 2 := by field_simp
    _ < δ := by linarith

private lemma nullSingletonClass_of_tendsto_laplace_one_sub_I_mul {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Iio 0) = 0)
    (hdecay : Tendsto (fun y : ℝ ↦
      ∫ x : ℝ, Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ))) ∂μ) atTop (𝓝 0)) :
    NullSingletonClass μ := by
  refine ⟨fun x₀ ↦ ?_⟩
  rcases lt_or_ge x₀ 0 with hx₀ | hx₀
  · exact measure_mono_null (singleton_subset_iff.mpr hx₀) hsupp
  set G : ℝ → ℂ := fun y ↦ ∫ x : ℝ, Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ))) ∂μ
  have hnorm_ker : ∀ y x : ℝ,
      ‖Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ)))‖ = Real.exp (-x) := fun y x ↦ by
    rw [Complex.norm_exp, show (-((1 - Complex.I * (y : ℂ)) * (x : ℂ))).re = -x by
      simp [Complex.mul_re]]
  have hG_cont : Continuous G := continuous_of_dominated
    (fun y ↦ (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ)))).aestronglyMeasurable)
    (fun y ↦ (ae_nonneg_of_Iio_zero hsupp).mono fun x hx ↦ (hnorm_ker y x).le)
    ((integrable_exp_neg_mul_of_Iio_zero hsupp zero_le_one).congr (ae_of_all _ fun x ↦ by simp))
    (ae_of_all _ fun x ↦ by fun_prop)
  have hG_bound : ∀ y : ℝ, ‖G y‖ ≤ 1 := fun y ↦ by
    have hint : Integrable (fun x : ℝ ↦ ‖Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ)))‖)
        μ := Integrable.of_bound (by fun_prop) 1 ((ae_nonneg_of_Iio_zero hsupp).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hnorm_ker y x]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    calc ‖G y‖ ≤ ∫ x : ℝ, ‖Complex.exp (-((1 - Complex.I * (y : ℂ)) * (x : ℂ)))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := integral_mono_ae hint (integrable_const 1)
          ((ae_nonneg_of_Iio_zero hsupp).mono fun x hx ↦
            (hnorm_ker y x).trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
      _ = 1 := by simp
  set ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  set K : ℕ → ℝ → ℂ := fun n x ↦ ((ε n : ℝ) : ℂ) / ((ε n : ℂ) - Complex.I * ((x - x₀ : ℝ) : ℂ))
  have hK_norm : ∀ n x, ‖K n x‖ ≤ 1 := fun n x ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε_pos n)]
    exact div_le_one_of_le₀ ((by simp [abs_of_pos (hε_pos n)] :
      ε n = |((ε n : ℂ) - Complex.I * ((x - x₀ : ℝ) : ℂ)).re|).trans_le
      (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have hK_lim : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ Complex.exp (-(x : ℂ)) * K n x) atTop
      (𝓝 (if x = x₀ then Complex.exp (-(x₀ : ℂ)) else 0)) := fun x ↦ by
    by_cases hx : x = x₀
    · subst hx; simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only [K]; rw [sub_self, Complex.ofReal_zero, mul_zero, sub_zero,
        div_self (Complex.ofReal_ne_zero.mpr (hε_pos n).ne'), mul_one]
    · rw [ite_eq_right hx]
      have him : ∀ n : ℕ, ‖K n x‖ ≤ ε n / |x - x₀| := fun n ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hε_pos n)]
        exact div_le_div_of_nonneg_left (hε_pos n).le (abs_pos.mpr (sub_ne_zero.mpr hx))
          ((by simp [abs_sub_comm] : |x - x₀| =
            |((ε n : ℂ) - Complex.I * ((x - x₀ : ℝ) : ℂ)).im|).trans_le
            (Complex.abs_im_le_norm _))
      have hdiv : Tendsto (fun n : ℕ ↦ ε n / |x - x₀|) atTop (𝓝 0) := by
        simpa [ε] using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).div_const |x - x₀|
      simpa using tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall him)))
  have hrhs_tendsto := tendsto_cauchyKernel_laplace_zero hG_cont hG_bound hdecay x₀
  have hlhs_tendsto : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, Complex.exp (-(x : ℂ)) * K n x ∂μ) atTop
      (𝓝 (∫ x : ℝ, (if x = x₀ then Complex.exp (-(x₀ : ℂ)) else 0) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (f := fun x : ℝ ↦ if x = x₀ then Complex.exp (-(x₀ : ℂ)) else 0)
      (fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ by fun_prop) (integrable_const 1)
      (fun n ↦ (ae_nonneg_of_Iio_zero hsupp).mono fun x hx ↦ by
        rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (hK_norm n x)
          (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)) (ae_of_all _ hK_lim)
  have hlim_eq := tendsto_nhds_unique hlhs_tendsto
    (hrhs_tendsto.congr fun n ↦ (cauchyKernel_laplace_integral_eq hsupp x₀ (hε_pos n)).symm)
  have hind : (∫ x : ℝ, (if x = x₀ then Complex.exp (-(x₀ : ℂ)) else 0) ∂μ) =
      Complex.exp (-(x₀ : ℂ)) * (μ.real {x₀} : ℂ) := by
    have heq : (fun x : ℝ ↦ if x = x₀ then Complex.exp (-(x₀ : ℂ)) else 0) =
        ({x₀} : Set ℝ).indicator (fun _ ↦ Complex.exp (-(x₀ : ℂ))) := by
      ext x; simp [Set.indicator_apply, eq_comm]
    rw [heq, integral_indicator (measurableSet_singleton x₀), setIntegral_const,
      Complex.real_smul, mul_comm]
  rw [hind, mul_eq_zero] at hlim_eq
  exact hlim_eq.elim (fun h ↦ absurd h (Complex.exp_ne_zero _)) fun h ↦ by
    have h0 : μ.real {x₀} = 0 := Complex.ofReal_eq_zero.mp h
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top μ {x₀})

private lemma differentiableOn_complexLaplace {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Iio 0) = 0) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ x : ℝ, Complex.exp (-(z * (x : ℂ))) ∂μ)
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  set r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hz₀_re
  have hF_int : Integrable (fun x : ℝ ↦ Complex.exp (-(z₀ * (x : ℂ)))) μ :=
    Integrable.of_bound (by fun_prop) 1 ((ae_nonneg_of_Iio_zero hsupp).mono fun x hx ↦ by
      rw [Complex.norm_exp, show (-(z₀ * (x : ℂ))).re = -(z₀.re * x) by simp [Complex.mul_re]]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz₀_re.le hx)))
  have h_bound : Filter.Eventually
      (fun x : ℝ ↦ ∀ z ∈ Metric.ball z₀ r, ‖-(x : ℂ) * Complex.exp (-(z * (x : ℂ)))‖ ≤ r⁻¹)
      (ae μ) := by
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with x hx z hz
    have hz_re : r ≤ z.re := by
      have h1 : z₀.re - z.re ≤ ‖z₀ - z‖ := by
        simpa [Complex.sub_re] using Complex.re_le_norm (z₀ - z)
      have hr_eq : r = z₀.re / 2 := rfl
      rw [← dist_eq_norm] at h1; linarith [Metric.mem_ball'.mp hz, hr_eq]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.norm_exp,
      show (-(z * (x : ℂ))).re = -(z.re * x) by simp [Complex.mul_re]]
    have hexp1 : Real.exp (-(z.re * x)) ≤ Real.exp (-(r * x)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hz_re hx))
    have hexp2 : r * x ≤ Real.exp (r * x) := by linarith [Real.add_one_le_exp (r * x)]
    calc x * Real.exp (-(z.re * x)) ≤ x * Real.exp (-(r * x)) := mul_le_mul_of_nonneg_left hexp1 hx
      _ = (r * x) * Real.exp (-(r * x)) * r⁻¹ := by field_simp
      _ ≤ Real.exp (r * x) * Real.exp (-(r * x)) * r⁻¹ := by gcongr
      _ = r⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (x : ℝ) ↦ Complex.exp (-(z * (x : ℂ))))
    (F' := fun (z : ℂ) (x : ℝ) ↦ -(x : ℂ) * Complex.exp (-(z * (x : ℂ))))
    (Metric.ball_mem_nhds z₀ hr) (Eventually.of_forall fun _ ↦ by fun_prop) hF_int
    (by fun_prop) h_bound (integrable_const r⁻¹) (ae_of_all _ fun x z _ ↦ by
      simpa [mul_comm] using
        (((hasDerivAt_id z).mul_const (x : ℂ)).neg).cexp)).2.differentiableAt.differentiableWithinAt

/-! ### 2. Power-Mittag-Leffler Limit Distribution $D(\alpha, \gamma)$ -/

private lemma hasDerivAt_branchingPowerLaplace {α γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ 1 - x ^ α / (1 + x ^ γ) ^ (α / γ))
      (-(α * u ^ (-(1 - α)) * (1 + u ^ γ) ^ (-(α / γ + 1)))) u := by
  have hbase : 0 < 1 + u ^ γ := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * u ^ (α - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x ^ γ) ^ (α / γ))
      ((α / γ) * (1 + u ^ γ) ^ (α / γ - 1) * (γ * u ^ (γ - 1))) u :=
    HasDerivAt.comp u (Real.hasDerivAt_rpow_const (Or.inl hbase.ne'))
      ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_add 1)
  refine (h1.div h2 (Real.rpow_pos_of_pos hbase _).ne').const_sub 1 |>.congr_deriv ?_
  have h_u : u ^ α * u ^ (γ - 1) = u ^ (α - 1) * u ^ γ := by
    rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
  have h_b : (1 + u ^ γ) ^ (α / γ) = (1 + u ^ γ) ^ (α / γ - 1) * (1 + u ^ γ) := by
    rw [← Real.rpow_add_one hbase.ne', sub_add_cancel]
  have h_div : (1 + u ^ γ) ^ (α / γ - 1) / ((1 + u ^ γ) ^ (α / γ)) ^ 2 =
      (1 + u ^ γ) ^ (-(α / γ + 1)) := by
    rw [sq, div_mul_eq_div_div, ← Real.rpow_sub hbase, ← Real.rpow_sub hbase]; congr 1; ring
  have h_num : α * u ^ (α - 1) * (1 + u ^ γ) ^ (α / γ) -
      u ^ α * ((α / γ) * (1 + u ^ γ) ^ (α / γ - 1) * (γ * u ^ (γ - 1))) =
      α * u ^ (α - 1) * (1 + u ^ γ) ^ (α / γ - 1) := by
    calc α * u ^ (α - 1) * (1 + u ^ γ) ^ (α / γ) -
          u ^ α * ((α / γ) * (1 + u ^ γ) ^ (α / γ - 1) * (γ * u ^ (γ - 1)))
        = α * u ^ (α - 1) * ((1 + u ^ γ) ^ (α / γ - 1) * (1 + u ^ γ)) -
            (α / γ * γ) * (1 + u ^ γ) ^ (α / γ - 1) * (u ^ α * u ^ (γ - 1)) := by rw [h_b]; ring
      _ = α * u ^ (α - 1) * ((1 + u ^ γ) ^ (α / γ - 1) * (1 + u ^ γ)) -
            α * (1 + u ^ γ) ^ (α / γ - 1) * (u ^ (α - 1) * u ^ γ) := by
          rw [div_mul_cancel₀ α hγ.ne', h_u]
      _ = α * u ^ (α - 1) * (1 + u ^ γ) ^ (α / γ - 1) := by ring
  rw [h_num, mul_div_assoc, h_div, show α - 1 = -(1 - α) by ring]

/-- For $\alpha, \gamma \in (0, 1]$, the function
$\lambda \mapsto 1 - \lambda^\alpha (1 + \lambda^\gamma)^{-\alpha / \gamma}$ is continuous on
$[0, \infty)$ and completely monotone on $(0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_branchingPowerLaplace
    {α γ : ℝ} (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun u : ℝ ↦ 1 - u ^ α / (1 + u ^ γ) ^ (α / γ)) := by
  have hbase_pos : ∀ u : ℝ, 0 ≤ u → 0 < 1 + u ^ γ := fun u hu ↦
    by have : 0 ≤ u ^ γ := Real.rpow_nonneg hu γ; linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 - u ^ α / (1 + u ^ γ) ^ (α / γ)) (Ici 0) :=
    continuousOn_const.sub ((Real.continuous_rpow_const hα.1.le).continuousOn.div
      ((continuousOn_const.add (Real.continuous_rpow_const hγ.1.le).continuousOn).rpow_const
        fun u hu ↦ Or.inl (hbase_pos u hu).ne')
      fun u hu ↦ (Real.rpow_pos_of_pos (hbase_pos u hu) _).ne')
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ 1 - u ^ α / (1 + u ^ γ) ^ (α / γ)) (Ioi 0) := by
    refine contDiffOn_const.sub (ContDiffOn.div
      (fun u hu ↦ (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp hu).ne').contDiffWithinAt)
      (fun u hu ↦ ?_) fun u hu ↦ (Real.rpow_pos_of_pos (hbase_pos u (mem_Ioi.mp hu).le) _).ne')
    have h_in : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 1 + x ^ γ) u :=
      contDiffAt_const.add (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp hu).ne')
    have h_out : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ y ^ (α / γ)) (1 + u ^ γ) :=
      Real.contDiffAt_rpow_const_of_ne (hbase_pos u (mem_Ioi.mp hu).le).ne'
    exact (h_out.comp u h_in).contDiffWithinAt
  have hnonneg : ∀ u : ℝ, 0 < u → 0 ≤ 1 - u ^ α / (1 + u ^ γ) ^ (α / γ) := fun u hu ↦ by
    have hpow_pos : 0 < (1 + u ^ γ) ^ (α / γ) := Real.rpow_pos_of_pos (hbase_pos u hu.le) _
    have hle : u ^ α ≤ (1 + u ^ γ) ^ (α / γ) := by
      rw [← show (u ^ γ) ^ (α / γ) = u ^ α from by
        rw [← Real.rpow_mul hu.le, mul_div_cancel₀ α hγ.1.ne']]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hu.le γ) (by linarith)
        (div_nonneg hα.1.le hγ.1.le)
    rw [sub_nonneg, div_le_one hpow_pos]; exact hle
  have hderiv : TauCeti.IsCompletelyMonotoneOnIoi
      (fun u ↦ -deriv (fun x : ℝ ↦ 1 - x ^ α / (1 + x ^ γ) ^ (α / γ)) u) := by
    have hcm1 := (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (s := 1 - α)
      (by linarith [hα.2])).smul hα.1.le
    have hbern := (TauCeti.isBernsteinFunction_rpow hγ.1.le hγ.2).const_add zero_le_one
    have hαγ_pos : 0 ≤ α / γ + 1 := add_nonneg (div_nonneg hα.1.le hγ.1.le) zero_le_one
    have hcm2 := (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (s := α / γ + 1)
      hαγ_pos).comp_isBernsteinFunction hbern
      fun u hu ↦ add_pos zero_lt_one (Real.rpow_pos_of_pos hu γ)
    exact (hcm1.mul hcm2).congr fun u hu ↦ by
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      rw [(hasDerivAt_branchingPowerLaplace hγ.1 hu).deriv, neg_neg]
  exact isContinuousCompletelyMonotoneOnIoi_of_neg_deriv hcont hsmooth hnonneg hderiv

/-- The power-Mittag--Leffler limit distribution $D(\alpha, \gamma)$ on $\mathbb{R}$, supported on
$[0, \infty)$ with Laplace transform
$\lambda \mapsto 1 - \lambda^\alpha (1 + \lambda^\gamma)^{-\alpha / \gamma}$. -/
@[expose] def branchingPowerLimitMeasure (α γ : ℝ) : Measure ℝ :=
  (TauCeti.bernsteinMeasure (fun u : ℝ ↦ 1 - u ^ α / (1 + u ^ γ) ^ (α / γ))).map ((↑) : ℝ≥0 → ℝ)

@[simp]
theorem branchingPowerLimitMeasure_apply (α γ : ℝ) (s : Set ℝ) :
    branchingPowerLimitMeasure α γ s =
      ((TauCeti.bernsteinMeasure (fun u : ℝ ↦ 1 - u ^ α / (1 + u ^ γ) ^ (α / γ))).map
        ((↑) : ℝ≥0 → ℝ)) s := rfl

theorem isProbabilityMeasure_branchingPowerLimitMeasure {α γ : ℝ}
    (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) :
    IsProbabilityMeasure (branchingPowerLimitMeasure α γ) :=
  isProbabilityMeasure_map_coe_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_branchingPowerLaplace hα hγ)
    (by simp [Real.zero_rpow hα.1.ne', Real.zero_rpow hγ.1.ne'])

theorem branchingPowerLimitMeasure_Iio_zero (α γ : ℝ) :
    branchingPowerLimitMeasure α γ (Iio 0) = 0 := map_coe_bernsteinMeasure_Iio_zero _

theorem integral_exp_neg_mul_branchingPowerLimitMeasure {α γ : ℝ}
    (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂branchingPowerLimitMeasure α γ =
      1 - s ^ α / (1 + s ^ γ) ^ (α / γ) :=
  integral_exp_neg_mul_map_coe_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_branchingPowerLaplace hα hγ) hs

private lemma complex_re_cpow_pos_of_re_pos {z : ℂ} (hz : 0 < z.re)
    {γ : ℝ} (hγ : γ ∈ Ioc 0 1) : 0 < (z ^ (γ : ℂ)).re := by
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [Complex.cpow_ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hzne) γ)
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hγ.1, hγ.2, Real.pi_pos],
      by nlinarith [hγ.1, hγ.2, Real.pi_pos]⟩)

private lemma complex_branchingPowerLaplace_eq_one_sub_inv {z : ℂ} (hz : 0 < z.re)
    (α : ℝ) {γ : ℝ} (hγ : γ ∈ Ioc 0 1) :
    1 - z ^ (α : ℂ) / (1 + z ^ (γ : ℂ)) ^ ((α / γ : ℝ) : ℂ) =
      1 - ((1 + (z ^ (γ : ℂ))⁻¹) ^ ((α / γ : ℝ) : ℂ))⁻¹ := by
  set w : ℂ := z ^ (γ : ℂ)
  have hw_re : 0 < w.re := complex_re_cpow_pos_of_re_pos hz hγ
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have harg_z := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hz_alpha : z ^ (α : ℂ) = w ^ ((α / γ : ℝ) : ℂ) := by
    have hmul : (γ : ℂ) * ((α / γ : ℝ) : ℂ) = (α : ℂ) := by
      push_cast; rw [mul_div_cancel₀ (α : ℂ) (Complex.ofReal_ne_zero.mpr hγ.1.ne')]
    rw [← hmul, Complex.cpow_mul] <;>
      simp only [Complex.mul_im, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add] <;> nlinarith [hγ.1, hγ.2, Real.pi_pos]
  have hwinv_re : 0 < (w⁻¹).re := by
    rw [Complex.inv_re]; exact div_pos hw_re (Complex.normSq_pos.mpr hw_ne)
  have h1w_re : 0 < (1 + w).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hmul_cpow := TauCeti.mul_cpow_of_re_pos hwinv_re h1w_re ((α / γ : ℝ) : ℂ)
  have harg_w := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))
  have hwinv_cpow : (w⁻¹) ^ ((α / γ : ℝ) : ℂ) = (w ^ ((α / γ : ℝ) : ℂ))⁻¹ :=
    Complex.inv_cpow w _ (by linarith [Real.pi_pos])
  have hprod_eq : w⁻¹ * (1 + w) = 1 + w⁻¹ := by
    rw [mul_add, mul_one, inv_mul_cancel₀ hw_ne, add_comm]
  rw [hprod_eq, hwinv_cpow] at hmul_cpow
  rw [hz_alpha, hmul_cpow, mul_inv, inv_inv, div_eq_mul_inv, mul_comm (w ^ ((α / γ : ℝ) : ℂ))]

theorem nullSingletonClass_branchingPowerLimitMeasure {α γ : ℝ}
    (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) :
    NullSingletonClass (branchingPowerLimitMeasure α γ) := by
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  have hsupp := branchingPowerLimitMeasure_Iio_zero α γ
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  set F : ℂ → ℂ := fun z ↦ 1 - z ^ (α : ℂ) / (1 + z ^ (γ : ℂ)) ^ ((α / γ : ℝ) : ℂ)
  set G : ℂ → ℂ := fun z ↦
    ∫ x : ℝ, Complex.exp (-(z * (x : ℂ))) ∂branchingPowerLimitMeasure α γ
  have hF_diff : DifferentiableOn ℂ F U := fun z hz ↦ by
    have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    have hw_re : 0 < (z ^ (γ : ℂ)).re := complex_re_cpow_pos_of_re_pos hz hγ
    have h1w_re : 0 < (1 + z ^ (γ : ℂ)).re := by
      simp only [Complex.add_re, Complex.one_re]; linarith
    have h1w_ne : 1 + z ^ (γ : ℂ) ≠ 0 := fun h ↦ by simp [h] at h1w_re
    have hden_ne : (1 + z ^ (γ : ℂ)) ^ ((α / γ : ℝ) : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl h1w_ne)
    exact (((hasDerivAt_id z).cpow_const hz_slit |>.differentiableAt.div
      (((hasDerivAt_id z).cpow_const hz_slit |>.const_add 1).cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl h1w_re)) |>.differentiableAt)
      hden_ne).const_sub 1).differentiableWithinAt
  have h_eq_on : EqOn F G U := by
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    refine (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_complexLaplace hsupp).analyticOnNhd hU_open)
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp [U]) ?_
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp hnat)).congr fun n ↦ by simp
    have hseq0 : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹ + (1 : ℂ)) atTop
        (𝓝 ((0 : ℂ) + (1 : ℂ))) := hinv.add (tendsto_const_nhds (x := (1 : ℂ)))
    rw [zero_add] at hseq0
    have hseq : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹ + 1) atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq0, Eventually.of_forall fun n h1' ↦ by
        rw [Set.mem_singleton_iff] at h1'
        have h2 : ((n : ℂ) + 1)⁻¹ = 0 := add_right_cancel (by rw [h1', zero_add])
        have h2' : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) = 0 := by simpa using h2
        exact Complex.ofReal_ne_zero.mpr (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0) h2'⟩
    refine hseq.frequently (Eventually.of_forall fun n ↦ ?_).frequently
    set s : ℝ := ((n : ℝ) + 1)⁻¹ + 1
    have hs : 0 < s := by positivity
    have hsC : ((n : ℂ) + 1)⁻¹ + 1 = (s : ℂ) := by dsimp [s]; push_cast; rfl
    rw [hsC]
    have hF_val : F (s : ℂ) = ((1 - s ^ α / (1 + s ^ γ) ^ (α / γ) : ℝ) : ℂ) := by
      dsimp only [F]
      rw [← Complex.ofReal_cpow hs.le α, ← Complex.ofReal_cpow hs.le γ, ← Complex.ofReal_one,
        ← Complex.ofReal_add 1 (s ^ γ),
        ← Complex.ofReal_cpow (by positivity : 0 ≤ 1 + s ^ γ) (α / γ), ← Complex.ofReal_div,
        ← Complex.ofReal_sub]
    have hG_val : G (s : ℂ) = ((1 - s ^ α / (1 + s ^ γ) ^ (α / γ) : ℝ) : ℂ) := by
      dsimp only [G]
      have hint : (fun x : ℝ ↦ Complex.exp (-((s : ℂ) * (x : ℂ)))) =
          fun x : ℝ ↦ ((Real.exp (-(s * x)) : ℝ) : ℂ) :=
        funext fun x ↦ by rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_exp]
      have hint_int : (∫ x : ℝ, ((Real.exp (-(s * x)) : ℝ) : ℂ)
          ∂branchingPowerLimitMeasure α γ) =
          ((∫ x : ℝ, Real.exp (-(s * x)) ∂branchingPowerLimitMeasure α γ : ℝ) : ℂ) :=
        integral_ofReal
      rw [hint, hint_int, integral_exp_neg_mul_branchingPowerLimitMeasure hα hγ hs.le]
    exact hF_val.trans hG_val.symm
  refine nullSingletonClass_of_tendsto_laplace_one_sub_I_mul hsupp ?_
  have hG_line : (fun y : ℝ ↦ G (1 - Complex.I * (y : ℂ))) =
      fun y : ℝ ↦ 1 - ((1 + ((1 - Complex.I * (y : ℂ)) ^ (γ : ℂ))⁻¹) ^
        ((α / γ : ℝ) : ℂ))⁻¹ := by
    ext y
    have hy_re : 0 < (1 - Complex.I * (y : ℂ)).re := by simp
    have hFG : G (1 - Complex.I * (y : ℂ)) = F (1 - Complex.I * (y : ℂ)) := (h_eq_on hy_re).symm
    rw [hFG]; dsimp only [F]; exact complex_branchingPowerLaplace_eq_one_sub_inv hy_re α hγ
  change Tendsto (fun y : ℝ ↦ G (1 - Complex.I * (y : ℂ))) atTop (𝓝 0)
  rw [hG_line]
  have hnorm_z : Tendsto (fun y : ℝ ↦ ‖1 - Complex.I * (y : ℂ)‖) atTop atTop :=
    tendsto_atTop_mono (fun y ↦ calc id y ≤ |y| := le_abs_self y
      _ = |(1 - Complex.I * (y : ℂ)).im| := by simp
      _ ≤ ‖1 - Complex.I * (y : ℂ)‖ := Complex.abs_im_le_norm _) tendsto_id
  have hnorm_w : Tendsto (fun y : ℝ ↦ ‖(1 - Complex.I * (y : ℂ)) ^ (γ : ℂ)‖) atTop atTop := by
    have hpow : (fun y : ℝ ↦ ‖(1 - Complex.I * (y : ℂ)) ^ (γ : ℂ)‖) =
        fun y : ℝ ↦ ‖1 - Complex.I * (y : ℂ)‖ ^ γ := funext fun y ↦ by
      have hne : 1 - Complex.I * (y : ℂ) ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h; simp at hre
      rw [Complex.norm_cpow_of_ne_zero hne (γ : ℂ), Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, Real.exp_zero, div_one]
    rw [hpow]; exact (tendsto_rpow_atTop hγ.1).comp hnorm_z
  have hwinv_zero : Tendsto (fun y : ℝ ↦ ((1 - Complex.I * (y : ℂ)) ^ (γ : ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_inv_atTop_zero.comp hnorm_w).congr fun y ↦ (norm_inv _).symm)
  have h1winv : Tendsto (fun y : ℝ ↦ (1 : ℂ) + ((1 - Complex.I * (y : ℂ)) ^ (γ : ℂ))⁻¹)
      atTop (𝓝 ((1 : ℂ) + 0)) := (tendsto_const_nhds (x := (1 : ℂ))).add hwinv_zero
  rw [add_zero] at h1winv
  have hcpow_one : Tendsto
      (fun y : ℝ ↦ (1 + ((1 - Complex.I * (y : ℂ)) ^ (γ : ℂ))⁻¹) ^ ((α / γ : ℝ) : ℂ))
      atTop (𝓝 ((1 : ℂ) ^ ((α / γ : ℝ) : ℂ))) :=
    (continuousAt_id.cpow continuousAt_const (by simp)).tendsto.comp h1winv
  rw [Complex.one_cpow] at hcpow_one
  have hsub : Tendsto
      (fun y : ℝ ↦ (1 : ℂ) - ((1 + ((1 - Complex.I * (y : ℂ)) ^ (γ : ℂ))⁻¹) ^
        ((α / γ : ℝ) : ℂ))⁻¹) atTop (𝓝 ((1 : ℂ) - (1 : ℂ)⁻¹)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).sub (hcpow_one.inv₀ one_ne_zero)
  simpa using hsub

theorem continuous_cdf_branchingPowerLimitMeasure {α γ : ℝ}
    (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) :
    Continuous (cdf (branchingPowerLimitMeasure α γ)) := by
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  have _ := nullSingletonClass_branchingPowerLimitMeasure hα hγ
  exact Measure.continuous_cdf_of_noAtoms (branchingPowerLimitMeasure α γ)

/-! ### 3. Zero-Inflated Power and Mittag-Leffler Mixtures -/

private lemma integral_exp_neg_mul_dirac_zero_add {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Iio 0) = 0) :
    ∫ x, Real.exp (-(s * x)) ∂(ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • μ) =
      a + b * ∫ x, Real.exp (-(s * x)) ∂μ := by
  have _ : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
  have _ : IsFiniteMeasure (ENNReal.ofReal b • μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩
  rw [integral_add_measure
    (integrable_exp_neg_mul_of_Iio_zero (by simp [Measure.dirac_apply' _ measurableSet_Iio]) hs)
    (integrable_exp_neg_mul_of_Iio_zero (by simp [hμ]) hs),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, integral_dirac]
  simp [smul_eq_mul]

/-- The zero-inflated power-Mittag--Leffler mixture
$w \delta_0 + (1 - w) D(\alpha, \gamma)$ on $\mathbb{R}$. -/
@[expose] def branchingZeroMixturePowerLimitMeasure (w α γ : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • Measure.dirac 0 + ENNReal.ofReal (1 - w) • branchingPowerLimitMeasure α γ

theorem isProbabilityMeasure_branchingZeroMixturePowerLimitMeasure {w α γ : ℝ}
    (hw : w ∈ Icc 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) :
    IsProbabilityMeasure (branchingZeroMixturePowerLimitMeasure w α γ) := by
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  refine ⟨?_⟩
  rw [branchingZeroMixturePowerLimitMeasure, add_apply, smul_apply, smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hw.1 (sub_nonneg.mpr hw.2), add_sub_cancel, ENNReal.ofReal_one]

theorem branchingZeroMixturePowerLimitMeasure_Iio_zero (w α γ : ℝ) :
    branchingZeroMixturePowerLimitMeasure w α γ (Iio 0) = 0 := by
  rw [branchingZeroMixturePowerLimitMeasure, add_apply, smul_apply, smul_apply,
    branchingPowerLimitMeasure_Iio_zero, Measure.dirac_apply' _ measurableSet_Iio]
  simp

theorem integral_exp_neg_mul_branchingZeroMixturePowerLimitMeasure {w α γ : ℝ}
    (hw : w ∈ Icc 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂branchingZeroMixturePowerLimitMeasure w α γ =
      w + (1 - w) * (1 - s ^ α / (1 + s ^ γ) ^ (α / γ)) := by
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  rw [branchingZeroMixturePowerLimitMeasure, integral_exp_neg_mul_dirac_zero_add hw.1
    (sub_nonneg.mpr hw.2) hs (branchingPowerLimitMeasure_Iio_zero α γ),
    integral_exp_neg_mul_branchingPowerLimitMeasure hα hγ hs]

theorem continuousAt_cdf_branchingZeroMixturePowerLimitMeasure_of_ne_zero {w α γ : ℝ}
    (hw : w ∈ Icc 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (cdf (branchingZeroMixturePowerLimitMeasure w α γ)) x := by
  have _ := isProbabilityMeasure_branchingZeroMixturePowerLimitMeasure hw hα hγ
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  have _ := nullSingletonClass_branchingPowerLimitMeasure hα hγ
  rw [Measure.continuousAt_cdf_iff]
  simp [branchingZeroMixturePowerLimitMeasure, Measure.dirac_apply' _ (measurableSet_singleton x),
    hx.symm, measure_singleton]

theorem cdf_branchingZeroMixturePowerLimitMeasure_zero {w α γ : ℝ}
    (hw : w ∈ Icc 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) :
    cdf (branchingZeroMixturePowerLimitMeasure w α γ) 0 = w := by
  have _ := isProbabilityMeasure_branchingZeroMixturePowerLimitMeasure hw hα hγ
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  have _ := nullSingletonClass_branchingPowerLimitMeasure hα hγ
  have hIic : branchingPowerLimitMeasure α γ (Iic 0) = 0 := by
    rw [show Iic (0 : ℝ) = Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq]]
    exact measure_union_null (branchingPowerLimitMeasure_Iio_zero α γ) (measure_singleton 0)
  rw [cdf_eq_real, measureReal_def, branchingZeroMixturePowerLimitMeasure, add_apply, smul_apply,
    smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_of_mem (mem_Iic.mpr le_rfl), Pi.one_apply, hIic, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hw.1]

theorem not_continuousAt_cdf_branchingZeroMixturePowerLimitMeasure_zero {w α γ : ℝ}
    (hw : w ∈ Ioc 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) :
    ¬ ContinuousAt (cdf (branchingZeroMixturePowerLimitMeasure w α γ)) 0 := by
  have _ := isProbabilityMeasure_branchingZeroMixturePowerLimitMeasure ⟨hw.1.le, hw.2⟩ hα hγ
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  have _ := nullSingletonClass_branchingPowerLimitMeasure hα hγ
  rw [Measure.continuousAt_cdf_iff]
  simp [branchingZeroMixturePowerLimitMeasure, measure_singleton, hw.1]

/-- The zero-inflated Mittag--Leffler mixture
$\frac{d}{1 + d} \delta_0 + \frac{1}{1 + d} \mathrm{ML}(\gamma, 1)$ on $\mathbb{R}$. -/
@[expose] def branchingMittagLefflerMixtureMeasure (γ d : ℝ) : Measure ℝ :=
  ENNReal.ofReal (d / (1 + d)) • Measure.dirac 0 +
    ENNReal.ofReal (1 / (1 + d)) • mittagLefflerMeasure γ 1

theorem isProbabilityMeasure_branchingMittagLefflerMixtureMeasure {γ d : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hd : 0 ≤ d) :
    IsProbabilityMeasure (branchingMittagLefflerMixtureMeasure γ d) := by
  have _ := isProbabilityMeasure_mittagLefflerMeasure hγ zero_lt_one
  refine ⟨?_⟩
  have h1d : 0 < 1 + d := by linarith
  rw [branchingMittagLefflerMixtureMeasure, add_apply, smul_apply, smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (div_nonneg hd h1d.le) (div_nonneg zero_le_one h1d.le),
    ← add_div, add_comm d 1, div_self h1d.ne', ENNReal.ofReal_one]

theorem branchingMittagLefflerMixtureMeasure_Iio_zero (γ d : ℝ) :
    branchingMittagLefflerMixtureMeasure γ d (Iio 0) = 0 := by
  have hIio : mittagLefflerMeasure γ 1 (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (mittagLefflerMeasure_Iic_zero γ 1)
  simp [branchingMittagLefflerMixtureMeasure, hIio, Measure.dirac_apply' _ measurableSet_Iio]

theorem integral_exp_neg_mul_branchingMittagLefflerMixtureMeasure {γ d : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hd : 0 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂branchingMittagLefflerMixtureMeasure γ d =
      d / (1 + d) + (1 / (1 + d)) * (1 / (1 + s ^ γ)) := by
  have _ := isProbabilityMeasure_mittagLefflerMeasure hγ zero_lt_one
  have h1d : 0 < 1 + d := by linarith
  rw [branchingMittagLefflerMixtureMeasure, integral_exp_neg_mul_dirac_zero_add
    (div_nonneg hd h1d.le) (div_nonneg zero_le_one h1d.le) hs
    (measure_mono_null Iio_subset_Iic_self (mittagLefflerMeasure_Iic_zero γ 1))]
  have hml := integral_exp_neg_mul_mittagLefflerMeasure hγ zero_lt_one hs
  simp only [neg_mul] at hml; rw [hml]

private lemma nullSingletonClass_mittagLefflerMeasure (γ t : ℝ) :
    NullSingletonClass (mittagLefflerMeasure γ t) := by
  rw [mittagLefflerMeasure_def]; infer_instance

theorem continuousAt_cdf_branchingMittagLefflerMixtureMeasure_of_ne_zero {γ d : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hd : 0 ≤ d) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (cdf (branchingMittagLefflerMixtureMeasure γ d)) x := by
  have _ := isProbabilityMeasure_branchingMittagLefflerMixtureMeasure hγ hd
  have _ := nullSingletonClass_mittagLefflerMeasure γ 1
  rw [Measure.continuousAt_cdf_iff]
  simp [branchingMittagLefflerMixtureMeasure, Measure.dirac_apply' _ (measurableSet_singleton x),
    hx.symm, measure_singleton]

theorem continuous_cdf_branchingMittagLefflerMixtureMeasure_zero {γ : ℝ}
    (hγ : γ ∈ Ioc 0 1) :
    Continuous (cdf (branchingMittagLefflerMixtureMeasure γ 0)) := by
  have _ := isProbabilityMeasure_branchingMittagLefflerMixtureMeasure hγ le_rfl
  have _ := nullSingletonClass_mittagLefflerMeasure γ 1
  have _ : NullSingletonClass (branchingMittagLefflerMixtureMeasure γ 0) :=
    ⟨fun x ↦ by simp [branchingMittagLefflerMixtureMeasure, measure_singleton]⟩
  exact Measure.continuous_cdf_of_noAtoms (branchingMittagLefflerMixtureMeasure γ 0)

theorem cdf_branchingMittagLefflerMixtureMeasure_zero_arg {γ d : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hd : 0 ≤ d) :
    cdf (branchingMittagLefflerMixtureMeasure γ d) 0 = d / (1 + d) := by
  have _ := isProbabilityMeasure_branchingMittagLefflerMixtureMeasure hγ hd
  have h1d : 0 < 1 + d := by linarith
  rw [cdf_eq_real, measureReal_def, branchingMittagLefflerMixtureMeasure, add_apply, smul_apply,
    smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_of_mem (mem_Iic.mpr le_rfl), Pi.one_apply, mittagLefflerMeasure_Iic_zero,
    smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero,
    ENNReal.toReal_ofReal (div_nonneg hd h1d.le)]

/-! ### 4. Beta-Power Scale Mixture $D_1(\theta, \alpha, \gamma)$ -/

/-- The Beta probability measure on $(0, 1)$ with positive shape parameters $a, b > 0$. -/
@[expose] def betaUnitMeasure (a b : ℝ) : Measure ℝ :=
  volume.withDensity (fun u ↦
    if u ∈ Ioo 0 1 then ENNReal.ofReal (u ^ (a - 1) * (1 - u) ^ (b - 1) / beta a b) else 0)

private lemma betaUnitMeasure_eq_betaMeasure (a b : ℝ) : betaUnitMeasure a b = betaMeasure a b := by
  rw [betaUnitMeasure, betaMeasure]
  congr 1; ext u
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [ite_eq_left hu, betaPDF_of_pos_lt_one hu.1 hu.2]; congr 1; ring
  · rw [ite_eq_right hu, betaPDF, betaPDFReal, ite_eq_right (by simpa [mem_Ioo] using hu),
      ENNReal.ofReal_zero]

theorem isProbabilityMeasure_betaUnitMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaUnitMeasure a b) := by
  rw [betaUnitMeasure_eq_betaMeasure]; exact isProbabilityMeasureBeta ha hb

theorem ae_mem_Ioo_betaUnitMeasure (a b : ℝ) : ∀ᵐ u ∂betaUnitMeasure a b, u ∈ Ioo 0 1 := by
  rw [betaUnitMeasure_eq_betaMeasure]; exact TauCeti.Probability.ae_mem_Ioo_betaMeasure a b

/-- The Beta-power scale mixture $D_1(\theta, \alpha, \gamma)$, defined as the law of
$U^{1 / \gamma} X$ where $U \sim \mathrm{Beta}(1 - \alpha / \gamma, 1 - \theta)$ and
$X \sim D(\alpha, \gamma)$ are independent. -/
@[expose] def branchingBetaPowerLimitMeasure (θ α γ : ℝ) : Measure ℝ :=
  ((betaUnitMeasure (1 - α / γ) (1 - θ)).prod (branchingPowerLimitMeasure α γ)).map
    (fun p : ℝ × ℝ ↦ p.1 ^ γ⁻¹ * p.2)

theorem isProbabilityMeasure_branchingBetaPowerLimitMeasure {θ α γ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1) :
    IsProbabilityMeasure (branchingBetaPowerLimitMeasure θ α γ) := by
  have _ := isProbabilityMeasure_betaUnitMeasure (sub_pos.mpr hαγ) (sub_pos.mpr hθ.2)
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 ^ γ⁻¹ * p.2).aemeasurable).mpr inferInstance

theorem branchingBetaPowerLimitMeasure_Iio_zero {θ α γ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1) :
    branchingBetaPowerLimitMeasure θ α γ (Iio 0) = 0 := by
  have _ := isProbabilityMeasure_betaUnitMeasure (sub_pos.mpr hαγ) (sub_pos.mpr hθ.2)
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  rw [branchingBetaPowerLimitMeasure,
    Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 ^ γ⁻¹ * p.2) measurableSet_Iio]
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioo_betaUnitMeasure _ _),
    Measure.quasiMeasurePreserving_snd.ae
      (ae_nonneg_of_Iio_zero (branchingPowerLimitMeasure_Iio_zero α γ))] with p hpu hpx
  simp only [mem_preimage, mem_Iio, not_lt]
  exact mul_nonneg (Real.rpow_nonneg hpu.1.le γ⁻¹) hpx

theorem integral_exp_neg_mul_branchingBetaPowerLimitMeasure {θ α γ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂branchingBetaPowerLimitMeasure θ α γ =
      1 - (s ^ α / beta (1 - θ) (1 - α / γ)) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ) := by
  have ha : 0 < 1 - α / γ := sub_pos.mpr hαγ
  have hb : 0 < 1 - θ := sub_pos.mpr hθ.2
  have _ := isProbabilityMeasure_betaUnitMeasure ha hb
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  set μ₁ := betaUnitMeasure (1 - α / γ) (1 - θ)
  set μ₂ := branchingPowerLimitMeasure α γ
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ Real.exp (-(s * (p.1 ^ γ⁻¹ * p.2)))) (μ₁.prod μ₂) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioo_betaUnitMeasure _ _),
      Measure.quasiMeasurePreserving_snd.ae
        (ae_nonneg_of_Iio_zero (branchingPowerLimitMeasure_Iio_zero α γ))] with p hpu hpx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs (mul_nonneg (Real.rpow_nonneg hpu.1.le _) hpx))
  rw [branchingBetaPowerLimitMeasure, integral_map (by fun_prop) (by fun_prop),
    integral_prod _ hprod_int]
  have houter : (∫ u, ∫ x, Real.exp (-(s * (u ^ γ⁻¹ * x))) ∂μ₂ ∂μ₁) =
      ∫ u, (1 - s ^ α * u ^ (α / γ) * (u * s ^ γ + 1) ^ (-α / γ)) ∂μ₁ := by
    refine integral_congr_ae ((ae_mem_Ioo_betaUnitMeasure _ _).mono fun u hu ↦ ?_)
    have hinner : (∫ x, Real.exp (-(s * (u ^ γ⁻¹ * x))) ∂μ₂) =
        1 - (s * u ^ γ⁻¹) ^ α / (1 + (s * u ^ γ⁻¹) ^ γ) ^ (α / γ) := by
      rw [← integral_exp_neg_mul_branchingPowerLimitMeasure hα hγ
        (mul_nonneg hs (Real.rpow_nonneg hu.1.le _))]
      congr 1; ext x; ring_nf
    dsimp only
    rw [hinner, Real.mul_rpow hs (Real.rpow_nonneg hu.1.le _), ← Real.rpow_mul hu.1.le,
      inv_mul_eq_div, Real.mul_rpow hs (Real.rpow_nonneg hu.1.le _), ← Real.rpow_mul hu.1.le,
      inv_mul_cancel₀ hγ.1.ne', Real.rpow_one, mul_comm (s ^ γ) u, div_eq_mul_inv,
      ← Real.rpow_neg (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hu.1.le (Real.rpow_nonneg hs γ))).le]
    ring_nf
  rw [houter, show μ₁ = betaMeasure (1 - α / γ) (1 - θ) from betaUnitMeasure_eq_betaMeasure _ _,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha hb, smul_eq_mul]
  have hker_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      (u ^ (1 - α / γ - 1) * (1 - u) ^ (1 - θ - 1)) *
        (s ^ α * u ^ (α / γ) * (u * s ^ γ + 1) ^ (-α / γ)) =
      s ^ α * ((1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ)) := fun u hu ↦ by
    have hcancel : u ^ (1 - α / γ - 1) * u ^ (α / γ) = 1 := by
      rw [← Real.rpow_add hu.1, show 1 - α / γ - 1 + α / γ = 0 by ring, Real.rpow_zero]
    calc (u ^ (1 - α / γ - 1) * (1 - u) ^ (1 - θ - 1)) *
          (s ^ α * u ^ (α / γ) * (u * s ^ γ + 1) ^ (-α / γ))
        = s ^ α * ((u ^ (1 - α / γ - 1) * u ^ (α / γ)) *
            (1 - u) ^ (1 - θ - 1) * (u * s ^ γ + 1) ^ (-α / γ)) := by ring
      _ = s ^ α * ((1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ)) := by
          rw [hcancel, show 1 - θ - 1 = -θ by ring, one_mul]
  have hint_ker : IntegrableOn
      (fun u : ℝ ↦ (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ)) (Ioo 0 1) := by
    have hcont_g : ContinuousOn (fun u : ℝ ↦ (u * s ^ γ + 1) ^ (-α / γ)) (Icc 0 1) :=
      (ContinuousOn.add (continuousOn_id.mul continuousOn_const) continuousOn_const).rpow_const
        fun u hu ↦ Or.inl (add_pos_of_nonneg_of_pos
          (mul_nonneg (mem_Icc.mp hu).1 (Real.rpow_nonneg hs γ)) zero_lt_one).ne'
    exact ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨zero_lt_one, hb⟩).mul_continuousOn_of_subset hcont_g measurableSet_Ioo isCompact_Icc
      Ioo_subset_Icc_self).congr_fun
      (fun u _ ↦ by simp [sub_eq_add_neg, add_comm]) measurableSet_Ioo
  have hsub : (∫ u in Ioo (0 : ℝ) 1,
      (u ^ (1 - α / γ - 1) * (1 - u) ^ (1 - θ - 1)) *
        (1 - s ^ α * u ^ (α / γ) * (u * s ^ γ + 1) ^ (-α / γ))) =
      (∫ u in Ioo (0 : ℝ) 1, u ^ (1 - α / γ - 1) * (1 - u) ^ (1 - θ - 1)) -
        ∫ u in Ioo (0 : ℝ) 1, (u ^ (1 - α / γ - 1) * (1 - u) ^ (1 - θ - 1)) *
          (s ^ α * u ^ (α / γ) * (u * s ^ γ + 1) ^ (-α / γ)) := by
    rw [← integral_sub (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩)
      (IntegrableOn.congr_fun (hint_ker.const_mul (s ^ α))
        (fun u hu ↦ (hker_eq u hu).symm) measurableSet_Ioo)]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by ring
  have hfirst : (∫ u in Ioo (0 : ℝ) 1, u ^ (1 - α / γ - 1) * (1 - u) ^ (1 - θ - 1)) =
      beta (1 - α / γ) (1 - θ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
  have hsecond : (∫ u in Ioo (0 : ℝ) 1,
      (u ^ (1 - α / γ - 1) * (1 - u) ^ (1 - θ - 1)) *
        (s ^ α * u ^ (α / γ) * (u * s ^ γ + 1) ^ (-α / γ))) =
      s ^ α * ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo hker_eq
  simp_rw [smul_eq_mul]
  rw [hsub, hfirst, hsecond, beta_comm (1 - α / γ) (1 - θ)]
  have hbeta_pos : beta (1 - θ) (1 - α / γ) ≠ 0 := (beta_pos hb ha).ne'
  field_simp
  have hint_comm : (∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-(α / γ))) =
      ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (s ^ γ * u + 1) ^ (-(α / γ)) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [mul_comm u (s ^ γ)]
  rw [hint_comm]

theorem nullSingletonClass_branchingBetaPowerLimitMeasure {θ α γ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1) :
    NullSingletonClass (branchingBetaPowerLimitMeasure θ α γ) := by
  have _ := isProbabilityMeasure_betaUnitMeasure (sub_pos.mpr hαγ) (sub_pos.mpr hθ.2)
  have _ := isProbabilityMeasure_branchingPowerLimitMeasure hα hγ
  have _ := nullSingletonClass_branchingPowerLimitMeasure hα hγ
  refine ⟨fun x₀ ↦ ?_⟩
  rw [branchingBetaPowerLimitMeasure,
    Measure.map_apply (by fun_prop) (measurableSet_singleton x₀),
    Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 ^ γ⁻¹ * p.2)
      (measurableSet_singleton x₀))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_mem_Ioo_betaUnitMeasure (1 - α / γ) (1 - θ)] with u hu
  have hupow : 0 < u ^ γ⁻¹ := Real.rpow_pos_of_pos hu.1 γ⁻¹
  have hpre : Prod.mk u ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 ^ γ⁻¹ * p.2) ⁻¹' {x₀}) = {x₀ / u ^ γ⁻¹} := by
    ext x; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ _ hupow.ne'],
      fun h ↦ by rw [h, mul_div_cancel₀ _ hupow.ne']⟩
  rw [hpre, measure_singleton]

theorem continuous_cdf_branchingBetaPowerLimitMeasure {θ α γ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1) :
    Continuous (cdf (branchingBetaPowerLimitMeasure θ α γ)) := by
  have _ := isProbabilityMeasure_branchingBetaPowerLimitMeasure hθ hα hγ hαγ
  have _ := nullSingletonClass_branchingBetaPowerLimitMeasure hθ hα hγ hαγ
  exact Measure.continuous_cdf_of_noAtoms (branchingBetaPowerLimitMeasure θ α γ)

/-! ### 5. Zero-Truncated Compound-Poisson Limit Law $D_2(\theta, \alpha, \gamma)$ -/

/-- The zero-truncated compound-Poisson limit law $D_2(\theta, \alpha, \gamma)$ with intensity
$c = K \mathrm{B}(1 - \theta, 1 - \alpha / \gamma)$. -/
@[expose] def branchingCompoundLimitMeasure (K θ α γ : ℝ) : Measure ℝ :=
  let c := K * beta (1 - θ) (1 - α / γ)
  ENNReal.ofReal ((1 - Real.exp (-c))⁻¹) •
    Measure.sum (fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (-c) * c ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        (branchingBetaPowerLimitMeasure θ α γ).convolutionPower (n + 1))

private lemma tsum_exp_neg_mul_pow_div_factorial_succ (c x : ℝ) :
    Summable (fun n : ℕ ↦ Real.exp (-c) * (c * x) ^ (n + 1) / ((n + 1).factorial : ℝ)) ∧
      ∑' n : ℕ, Real.exp (-c) * (c * x) ^ (n + 1) / ((n + 1).factorial : ℝ) =
        Real.exp (-c) * (Real.exp (c * x) - 1) := by
  have hmul := ((hasSum_nat_add_iff' 1).mpr
    (Real.summable_pow_div_factorial (c * x)).hasSum).mul_left (Real.exp (-c))
  have hexp : Real.exp (c * x) = ∑' k : ℕ, (c * x) ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← hexp] at hmul
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hmul
  have heq : (fun n : ℕ ↦ Real.exp (-c) * ((c * x) ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      fun n : ℕ ↦ Real.exp (-c) * (c * x) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    funext fun _ ↦ by ring
  rw [heq] at hmul; exact ⟨hmul.summable, hmul.tsum_eq⟩

theorem isProbabilityMeasure_branchingCompoundLimitMeasure {K θ α γ : ℝ}
    (hK : 0 < K) (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1) :
    IsProbabilityMeasure (branchingCompoundLimitMeasure K θ α γ) := by
  have _ := isProbabilityMeasure_branchingBetaPowerLimitMeasure hθ hα hγ hαγ
  set c : ℝ := K * beta (1 - θ) (1 - α / γ)
  have hc_pos : 0 < c := mul_pos hK (beta_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hαγ))
  have hden_pos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))
  refine ⟨?_⟩
  rw [branchingCompoundLimitMeasure, smul_apply, Measure.sum_apply _ MeasurableSet.univ,
    smul_eq_mul]
  have hterm : (fun n : ℕ ↦ (ENNReal.ofReal (Real.exp (-c) * c ^ (n + 1) /
      ((n + 1).factorial : ℝ)) •
      (branchingBetaPowerLimitMeasure θ α γ).convolutionPower (n + 1)) univ) =
      fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-c) * c ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    funext fun n ↦ by simp [measure_univ]
  have htsum := tsum_exp_neg_mul_pow_div_factorial_succ c 1
  simp only [mul_one] at htsum
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) htsum.1, htsum.2,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
  have hexp : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : Real.exp (-c) * (Real.exp c - 1) = 1 - Real.exp (-c) := by linear_combination hexp
  rw [h1, inv_mul_cancel₀ hden_pos.ne', ENNReal.ofReal_one]

theorem branchingCompoundLimitMeasure_Iio_zero {K θ α γ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1) :
    branchingCompoundLimitMeasure K θ α γ (Iio 0) = 0 := by
  have _ := isProbabilityMeasure_branchingBetaPowerLimitMeasure hθ hα hγ hαγ
  have hIio := branchingBetaPowerLimitMeasure_Iio_zero hθ hα hγ hαγ
  simp only [branchingCompoundLimitMeasure, smul_apply, Measure.sum_apply _ measurableSet_Iio,
    smul_eq_mul, convolutionPower_Iio_zero hIio, mul_zero, tsum_zero]

theorem integral_exp_neg_mul_branchingCompoundLimitMeasure {K θ α γ : ℝ}
    (hK : 0 < K) (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂branchingCompoundLimitMeasure K θ α γ =
      1 - (1 - Real.exp (-K * s ^ α *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ))) /
        (1 - Real.exp (-K * beta (1 - θ) (1 - α / γ))) := by
  have _ := isProbabilityMeasure_branchingBetaPowerLimitMeasure hθ hα hγ hαγ
  have _ := isProbabilityMeasure_branchingCompoundLimitMeasure hK hθ hα hγ hαγ
  have hIio₁ := branchingBetaPowerLimitMeasure_Iio_zero hθ hα hγ hαγ
  set ν := branchingBetaPowerLimitMeasure θ α γ
  set c : ℝ := K * beta (1 - θ) (1 - α / γ)
  have hc_pos : 0 < c := mul_pos hK (beta_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hαγ))
  have hden_pos : 0 < 1 - Real.exp (-c) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))
  set L₁ : ℝ := ∫ x, Real.exp (-(s * x)) ∂ν
  have hL₁_nonneg : 0 ≤ L₁ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hL₁_le_one : L₁ ≤ 1 := by
    calc L₁ ≤ ∫ _, (1 : ℝ) ∂ν := integral_mono_ae
          (integrable_exp_neg_mul_of_Iio_zero hIio₁ hs) (integrable_const 1)
          ((ae_nonneg_of_Iio_zero hIio₁).mono fun x hx ↦
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx)))
      _ = 1 := by simp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (by fun_prop),
    branchingCompoundLimitMeasure, lintegral_smul_measure, lintegral_sum_measure]
  have hterm : (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂
      (ENNReal.ofReal (Real.exp (-c) * c ^ (n + 1) / ((n + 1).factorial : ℝ)) •
        ν.convolutionPower (n + 1))) =
      fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-c) * (c * L₁) ^ (n + 1) /
        ((n + 1).factorial : ℝ)) := funext fun n ↦ by
    rw [lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_mul_of_Iio_zero (convolutionPower_Iio_zero hIio₁ (n + 1)) hs)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      integral_exp_neg_mul_convolutionPower hIio₁ hs (n + 1), smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have htsum := tsum_exp_neg_mul_pow_div_factorial_succ c L₁
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) htsum.1, htsum.2,
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
  have halg : (1 - Real.exp (-c))⁻¹ * (Real.exp (-c) * (Real.exp (c * L₁) - 1)) =
      1 - (1 - Real.exp (-(c * (1 - L₁)))) / (1 - Real.exp (-c)) := by
    have hexp : Real.exp (-c) * Real.exp (c * L₁) = Real.exp (-(c * (1 - L₁))) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-c) * (Real.exp (c * L₁) - 1) =
        Real.exp (-(c * (1 - L₁))) - Real.exp (-c) := by linear_combination hexp
    rw [h1]; field_simp; ring
  have hc_sub : c * (1 - L₁) = K * s ^ α *
      ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ) := by
    have hL₁_eq : L₁ = 1 - (s ^ α / beta (1 - θ) (1 - α / γ)) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ) :=
      integral_exp_neg_mul_branchingBetaPowerLimitMeasure hθ hα hγ hαγ hs
    have hbeta_ne : beta (1 - θ) (1 - α / γ) ≠ 0 :=
      (beta_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hαγ)).ne'
    have halg_beta : (K * beta (1 - θ) (1 - α / γ)) * (s ^ α / beta (1 - θ) (1 - α / γ)) =
        K * s ^ α := by field_simp
    dsimp only [c]; rw [hL₁_eq, sub_sub_cancel, ← mul_assoc, halg_beta, mul_assoc]
  have hneg_prod : -(K * s ^ α *
      ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ)) =
      -K * s ^ α * ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ) := by ring
  have hnonneg_rhs : 0 ≤ 1 - (1 - Real.exp (-K * s ^ α *
      ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ))) /
      (1 - Real.exp (-c)) := by
    rw [← hneg_prod, ← hc_sub, sub_nonneg, div_le_one hden_pos]
    have hexp_le : Real.exp (-(c * (1 - L₁))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc_pos.le (sub_nonneg.mpr hL₁_le_one)))
    have hexp_ge : Real.exp (-c) ≤ Real.exp (-(c * (1 - L₁))) :=
      Real.exp_le_exp.mpr (neg_le_neg (by
        calc c * (1 - L₁) ≤ c * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 hL₁_nonneg) hc_pos.le
          _ = c := mul_one c))
    linarith
  have hce : -K * beta (1 - θ) (1 - α / γ) = -c := by dsimp [c]; ring
  rw [halg, hc_sub, hneg_prod, hce]; exact ENNReal.toReal_ofReal hnonneg_rhs

theorem integral_exp_neg_mul_branchingCompoundLimitMeasure_of_add_eq_one {K θ α γ : ℝ}
    (hK : 0 < K) (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1)
    (hsum : θ + α / γ = 1) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂branchingCompoundLimitMeasure K θ α γ =
      1 - (1 - Real.exp (-K * s ^ α *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (θ - 1))) /
        (1 - Real.exp (-K * beta θ (1 - θ))) := by
  have hαγ : α / γ < 1 := by linarith [hθ.1]
  rw [integral_exp_neg_mul_branchingCompoundLimitMeasure hK hθ hα hγ hαγ hs]
  have h1 : -α / γ = θ - 1 := by rw [neg_div]; linarith
  have h2 : 1 - α / γ = θ := by linarith
  have h3 : (fun u : ℝ ↦ (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (-α / γ)) =
      fun u : ℝ ↦ (1 - u) ^ (-θ) * (u * s ^ γ + 1) ^ (θ - 1) := funext fun u ↦ by rw [h1]
  rw [h3, h2, beta_comm (1 - θ) θ]

theorem nullSingletonClass_branchingCompoundLimitMeasure {K θ α γ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1) :
    NullSingletonClass (branchingCompoundLimitMeasure K θ α γ) := by
  have _ := isProbabilityMeasure_branchingBetaPowerLimitMeasure hθ hα hγ hαγ
  have _ := nullSingletonClass_branchingBetaPowerLimitMeasure hθ hα hγ hαγ
  have _ : ∀ n : ℕ, NullSingletonClass
      ((branchingBetaPowerLimitMeasure θ α γ).convolutionPower (n + 1)) := fun n ↦
    by rw [Measure.convolutionPower_succ]; exact nullSingletonClass_conv_of_right
  have _ : ∀ n : ℕ, NullSingletonClass (ENNReal.ofReal
      (Real.exp (-(K * beta (1 - θ) (1 - α / γ))) *
        (K * beta (1 - θ) (1 - α / γ)) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
      (branchingBetaPowerLimitMeasure θ α γ).convolutionPower (n + 1)) :=
    fun _ ↦ nullSingletonClass_smul _ _
  have _ := nullSingletonClass_sum (fun n : ℕ ↦ ENNReal.ofReal
      (Real.exp (-(K * beta (1 - θ) (1 - α / γ))) *
        (K * beta (1 - θ) (1 - α / γ)) ^ (n + 1) / ((n + 1).factorial : ℝ)) •
      (branchingBetaPowerLimitMeasure θ α γ).convolutionPower (n + 1))
  exact nullSingletonClass_smul _ _

theorem continuous_cdf_branchingCompoundLimitMeasure {K θ α γ : ℝ}
    (hK : 0 < K) (hθ : θ ∈ Ioo 0 1) (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1) :
    Continuous (cdf (branchingCompoundLimitMeasure K θ α γ)) := by
  have _ := isProbabilityMeasure_branchingCompoundLimitMeasure hK hθ hα hγ hαγ
  have _ := @nullSingletonClass_branchingCompoundLimitMeasure K θ α γ hθ hα hγ hαγ
  exact Measure.continuous_cdf_of_noAtoms (branchingCompoundLimitMeasure K θ α γ)

/-! ### 6. One-Sided $\alpha$-Stable Limit Law $D_3(\alpha)$ -/

/-- The one-sided $\alpha$-stable limit law $D_3(\alpha)$ on $\mathbb{R}$, with Laplace transform
$\lambda \mapsto e^{-\lambda^\alpha}$ for $\alpha \in (0, 1]$. -/
@[expose] def branchingStableLimitMeasure (α : ℝ) : Measure ℝ :=
  (TauCeti.bernsteinMeasure (fun u : ℝ ↦ Real.exp (-(u ^ α)))).map ((↑) : ℝ≥0 → ℝ)

private lemma isContinuousCompletelyMonotoneOnIoi_exp_neg_rpow {α : ℝ} (hα : α ∈ Ioc 0 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun u : ℝ ↦ Real.exp (-(u ^ α))) :=
  (TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow zero_le_one hα.1.le hα.2).congr
    fun u _ ↦ by ring_nf

theorem isProbabilityMeasure_branchingStableLimitMeasure {α : ℝ} (hα : α ∈ Ioc 0 1) :
    IsProbabilityMeasure (branchingStableLimitMeasure α) :=
  isProbabilityMeasure_map_coe_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_exp_neg_rpow hα) (by simp [Real.zero_rpow hα.1.ne'])

theorem branchingStableLimitMeasure_Iio_zero (α : ℝ) :
    branchingStableLimitMeasure α (Iio 0) = 0 :=
  map_coe_bernsteinMeasure_Iio_zero (fun u : ℝ ↦ Real.exp (-(u ^ α)))

theorem integral_exp_neg_mul_branchingStableLimitMeasure {α : ℝ} (hα : α ∈ Ioc 0 1)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂branchingStableLimitMeasure α = Real.exp (-(s ^ α)) :=
  integral_exp_neg_mul_map_coe_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_exp_neg_rpow hα) hs

private lemma map_toNNReal_toReal_eq_self {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    (μ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = μ := by
  rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
  exact (Measure.map_congr
    ((ae_nonneg_of_Iio_zero hμ).mono fun x hx ↦ Real.coe_toNNReal x hx)).trans Measure.map_id

theorem branchingStableLimitMeasure_eq_stableSubMeasure {α : ℝ} (hα : α ∈ Ioo 0 1) :
    branchingStableLimitMeasure α = stableSubMeasure (2 * α) 1 := by
  have h2α0 : 0 < 2 * α := by linarith [hα.1]
  have h2α2 : 2 * α < 2 := by linarith [hα.2]
  have _ := isProbabilityMeasure_branchingStableLimitMeasure ⟨hα.1, hα.2.le⟩
  have _ := isProbabilityMeasure_stableSubMeasure h2α0 h2α2 1
  have hsupp1 := branchingStableLimitMeasure_Iio_zero α
  have hsupp2 := stableSubMeasure_Iio_zero h2α0 h2α2 1
  rw [← map_toNNReal_toReal_eq_self hsupp1, ← map_toNNReal_toReal_eq_self hsupp2]
  congr 1; refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun s hs ↦ ?_
  have _ := integrable_exp_neg_mul_of_Iio_zero hsupp1 hs
  have _ := integrable_exp_neg_mul_of_Iio_zero hsupp2 hs
  rw [integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop),
    integral_map continuous_real_toNNReal.measurable.aemeasurable (by fun_prop),
    integral_congr_ae ((ae_nonneg_of_Iio_zero hsupp1).mono fun x hx ↦ by
      rw [Real.coe_toNNReal x hx]),
    integral_congr_ae ((ae_nonneg_of_Iio_zero hsupp2).mono fun x hx ↦ by
      rw [Real.coe_toNNReal x hx])]
  have hlhs : (∫ x, Real.exp (-s * x) ∂branchingStableLimitMeasure α) = Real.exp (-(s ^ α)) := by
    simpa [neg_mul] using integral_exp_neg_mul_branchingStableLimitMeasure ⟨hα.1, hα.2.le⟩ hs
  rw [hlhs, integral_stableSubMeasure_eq_setIntegral h2α0 h2α2 zero_lt_one]
  have hlap := laplace_stableSubDensity h2α0 h2α2 zero_lt_one hs
  rw [show 2 * α / 2 = α by ring, one_mul] at hlap; simpa [neg_mul] using hlap.symm

theorem branchingStableLimitMeasure_one : branchingStableLimitMeasure 1 = Measure.dirac 1 := by
  have heq : (fun u : ℝ ↦ Real.exp (-(u ^ (1 : ℝ)))) =
      fun t : ℝ ↦ Real.exp (-(t * ((1 : ℝ≥0) : ℝ))) := funext fun u ↦ by simp
  rw [branchingStableLimitMeasure, heq, TauCeti.bernsteinMeasure_exp_neg_mul 1,
    Measure.map_dirac' NNReal.continuous_coe.measurable]; simp

theorem nullSingletonClass_branchingStableLimitMeasure {α : ℝ} (hα : α ∈ Ioo 0 1) :
    NullSingletonClass (branchingStableLimitMeasure α) := by
  rw [branchingStableLimitMeasure_eq_stableSubMeasure hα,
    stableSubMeasure_eq_withDensity (by linarith [hα.1]) (by linarith [hα.2]) zero_lt_one]
  infer_instance

theorem continuous_cdf_branchingStableLimitMeasure {α : ℝ} (hα : α ∈ Ioo 0 1) :
    Continuous (cdf (branchingStableLimitMeasure α)) := by
  have _ := isProbabilityMeasure_branchingStableLimitMeasure ⟨hα.1, hα.2.le⟩
  have _ := nullSingletonClass_branchingStableLimitMeasure hα
  exact Measure.continuous_cdf_of_noAtoms (branchingStableLimitMeasure α)

theorem continuousAt_cdf_branchingStableLimitMeasure_one {x : ℝ} (hx : x ≠ 1) :
    ContinuousAt (cdf (branchingStableLimitMeasure 1)) x := by
  rw [branchingStableLimitMeasure_one, Measure.continuousAt_cdf_iff,
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  simp [hx.symm]

end

end

end ProbabilityTheory
