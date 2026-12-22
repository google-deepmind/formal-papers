module

public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Hwang's Quasi-Powers Theorem and Berry–Esseen Smoothing Rate

This module develops the analytic-combinatorial quasi-powers framework for discrete probability
distributions on `ℕ` via their complex probability generating functions `complexPgf`:

1. **PGF mean and variance functionals**: `Combinatorics.Analytic.pgfMean` and
   `Combinatorics.Analytic.pgfVar`, together with scaling invariance and reciprocal identities.
2. **Complex probability generating functions**: `Combinatorics.Analytic.complexPgf`, bridging to
   `MeasureTheory.charFun` on the unit circle, `TauCeti.Probability.pgf` on `[-1, 1]`, and
   `ProbabilityTheory.binomial`, with analyticity criteria and exact factorial moment, expectation,
   and variance extraction at `z = 1` from `AnalyticAt ℂ _ 1`.
3. **Analytic Cauchy and Taylor infrastructure**: reusable Cauchy derivative bounds on closed
   discs, quasi-power product/exponential derivative formulas at `z = 1`, third-order chain-rule
   identities along `u ↦ exp (I * u)`, and symmetric second-order Taylor remainder bounds.
4. **Uniform fixed-scale Hwang quasi-powers theorem**: `hwang_quasiPower_rate`,
   `hwang_quasiPower_mean_isEquivalent`, `hwang_quasiPower_variance_isEquivalent`, and
   `hwang_quasiPower_clt`, establishing `O((κ n)⁻¹)` mean asymptotics, `O(1)` variance asymptotics,
   the quantitative `O((κ n)⁻¹ + (√(β n))⁻¹)` Berry–Esseen uniform CDF convergence rate via
   Esseen's smoothing inequality (`abs_cdf_sub_cdf_gaussianReal_zero_one_le_interval`), and weak
   convergence to `gaussianReal 0 1`.
5. **Non-vacuity witness**: `binomial_half_quasiPower_rate` on
   `ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩`.

## Main declarations

- `Combinatorics.Analytic.pgfMean`, `Combinatorics.Analytic.pgfVar`, `pgfMean_const_mul`,
  `pgfVar_const_mul`, `pgfMean_inv`, `pgfVar_inv`, `pgfMean_const_div`, `pgfVar_const_div`.
- `Combinatorics.Analytic.complexPgf`, `complexPgf_one`, `complexPgf_exp_mul_I`,
  `complexPgf_ofReal`, `complexPgf_binomial`, `hasDerivAt_complexPgf`,
  `summable_descFactorial_complexPgf_of_analyticAt_one`, `deriv_complexPgf_one`,
  `deriv_deriv_complexPgf_one`.
- `Combinatorics.Analytic.hwang_quasiPower_rate`,
  `Combinatorics.Analytic.hwang_quasiPower_mean_isEquivalent`,
  `Combinatorics.Analytic.hwang_quasiPower_variance_isEquivalent`,
  `Combinatorics.Analytic.hwang_quasiPower_clt`.
- `Combinatorics.Analytic.binomial_half_quasiPower_rate`.
-/

public section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Combinatorics.Analytic

/-! ### Mean and variance functionals of a generating function -/

/-- Mean functional `f'(1) / f(1)` of a real function `f : ℝ → ℝ` at `1`. -/
noncomputable def pgfMean (f : ℝ → ℝ) : ℝ :=
  deriv f 1 / f 1

/-- Unfolding formula for `Combinatorics.Analytic.pgfMean`. -/
theorem pgfMean_def (f : ℝ → ℝ) : pgfMean f = deriv f 1 / f 1 :=
  (rfl)

/-- Variance functional `f''(1) / f(1) + f'(1) / f(1) - (f'(1) / f(1)) ^ 2` of a real function
`f : ℝ → ℝ` at `1`. -/
noncomputable def pgfVar (f : ℝ → ℝ) : ℝ :=
  deriv (deriv f) 1 / f 1 + deriv f 1 / f 1 - (deriv f 1 / f 1) ^ 2

/-- Unfolding formula for `Combinatorics.Analytic.pgfVar`. -/
theorem pgfVar_def (f : ℝ → ℝ) :
    pgfVar f = deriv (deriv f) 1 / f 1 + deriv f 1 / f 1 - (deriv f 1 / f 1) ^ 2 :=
  (rfl)

/-- Scaling a function by a nonzero constant preserves `pgfMean`. -/
theorem pgfMean_const_mul (c : ℝ) (hc : c ≠ 0) (f : ℝ → ℝ) :
    pgfMean (fun x ↦ c * f x) = pgfMean f := by
  simp only [pgfMean_def, deriv_const_mul_field, mul_div_mul_left _ _ hc]

/-- Scaling a function by a nonzero constant preserves `pgfVar`. -/
theorem pgfVar_const_mul (c : ℝ) (hc : c ≠ 0) (f : ℝ → ℝ) :
    pgfVar (fun x ↦ c * f x) = pgfVar f := by
  have h1 : (deriv fun x ↦ c * f x) = fun x ↦ c * deriv f x := deriv_const_mul_field' c
  simp only [pgfVar_def, h1, deriv_const_mul_field, mul_div_mul_left _ _ hc]

/-- Taking the pointwise reciprocal negates `pgfMean` when `f` is differentiable at `1` and
`f 1 ≠ 0`. -/
theorem pgfMean_inv {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 1) (hf1 : f 1 ≠ 0) :
    pgfMean (fun x ↦ (f x)⁻¹) = -pgfMean f := by
  rw [pgfMean_def, pgfMean_def, show (fun x ↦ (f x)⁻¹) = f⁻¹ from rfl, deriv_inv'' hf hf1]
  field_simp

/-- Taking the pointwise reciprocal negates `pgfVar` when `f` is twice differentiable at `1` and
`f 1 ≠ 0`. -/
theorem pgfVar_inv {f : ℝ → ℝ} (hf : ∀ᶠ x in 𝓝 1, DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ (deriv f) 1) (hf1 : f 1 ≠ 0) :
    pgfVar (fun x ↦ (f x)⁻¹) = -pgfVar f := by
  have hf1_diff : DifferentiableAt ℝ f 1 := hf.self_of_nhds
  have hf_ne : ∀ᶠ x in 𝓝 1, f x ≠ 0 := hf1_diff.continuousAt.eventually_ne hf1
  have hderiv_eq : (deriv fun x ↦ (f x)⁻¹) =ᶠ[𝓝 1] fun x ↦ -deriv f x / f x ^ 2 := by
    filter_upwards [hf, hf_ne] with x hfx hfx0 using deriv_inv'' hfx hfx0
  have hd1 : deriv (fun x ↦ (f x)⁻¹) 1 = -deriv f 1 / f 1 ^ 2 := deriv_inv'' hf1_diff hf1
  have hd2_aux : HasDerivAt (fun x ↦ -deriv f x / f x ^ 2)
      ((-deriv (deriv f) 1 * f 1 ^ 2 - (-deriv f 1) * (2 * f 1 ^ (2 - 1) * deriv f 1)) /
        (f 1 ^ 2) ^ 2) 1 :=
    (hf'.hasDerivAt.neg).div (hf1_diff.hasDerivAt.pow 2) (pow_ne_zero 2 hf1)
  have hd2 : deriv (deriv fun x ↦ (f x)⁻¹) 1 =
      (-deriv (deriv f) 1 * f 1 ^ 2 + 2 * f 1 * deriv f 1 ^ 2) / f 1 ^ 4 := by
    rw [hderiv_eq.deriv_eq, hd2_aux.deriv]; ring
  rw [pgfVar_def, pgfVar_def, hd1, hd2]
  field_simp
  ring

/-- Dividing `f 1` by `f x` negates `pgfMean` when `f` is differentiable at `1` and `f 1 ≠ 0`. -/
theorem pgfMean_const_div {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 1) (hf1 : f 1 ≠ 0) :
    pgfMean (fun x ↦ f 1 / f x) = -pgfMean f := by
  simpa only [div_eq_mul_inv] using
    (pgfMean_const_mul (f 1) hf1 (fun x ↦ (f x)⁻¹)).trans (pgfMean_inv hf hf1)

/-- Dividing `f 1` by `f x` negates `pgfVar` when `f` is twice differentiable at `1` and
`f 1 ≠ 0`. -/
theorem pgfVar_const_div {f : ℝ → ℝ} (hf : ∀ᶠ x in 𝓝 1, DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ (deriv f) 1) (hf1 : f 1 ≠ 0) :
    pgfVar (fun x ↦ f 1 / f x) = -pgfVar f := by
  simpa only [div_eq_mul_inv] using
    (pgfVar_const_mul (f 1) hf1 (fun x ↦ (f x)⁻¹)).trans (pgfVar_inv hf hf' hf1)

/-! ### Complex probability generating functions -/

/-- Complex probability generating function `∑' k : ℕ, μ.real {k} * z ^ k` of a measure `μ` on
`ℕ`. -/
noncomputable def complexPgf (μ : Measure ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((μ.real {k} : ℝ) : ℂ) * z ^ k

/-- Unfolding formula for `Combinatorics.Analytic.complexPgf`. -/
theorem complexPgf_def (μ : Measure ℕ) (z : ℂ) :
    complexPgf μ z = ∑' k : ℕ, ((μ.real {k} : ℝ) : ℂ) * z ^ k :=
  (rfl)

/-- The complex PGF of the zero measure vanishes identically. -/
@[simp]
theorem complexPgf_zero_measure (z : ℂ) : complexPgf 0 z = 0 := by
  simp [complexPgf_def]

/-- Evaluating the complex PGF of a finite measure at `1` gives its total real mass. -/
theorem complexPgf_one_of_isFiniteMeasure (μ : Measure ℕ) [IsFiniteMeasure μ] :
    complexPgf μ 1 = (μ.real Set.univ : ℂ) := by
  have hsum := TauCeti.Probability.hasSum_pgf μ (t := 1) (by simp)
  rw [TauCeti.Probability.pgf_one] at hsum
  have hsumC : HasSum (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * (1 : ℂ) ^ k) (μ.real Set.univ : ℂ) := by
    simpa only [one_pow, mul_one, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasSum (by simpa only [one_pow, mul_one] using hsum)
  exact hsumC.tsum_eq

/-- Evaluating the complex PGF of a probability measure at `1` gives `1`. -/
@[simp]
theorem complexPgf_one (μ : Measure ℕ) [IsProbabilityMeasure μ] : complexPgf μ 1 = 1 := by
  simp [complexPgf_one_of_isFiniteMeasure]

/-- On the unit circle, `complexPgf μ (exp (I * t))` equals the characteristic function of the
real pushforward `μ.map (Nat.cast : ℕ → ℝ)` at `t`. -/
theorem complexPgf_exp_mul_I (μ : Measure ℕ) [IsFiniteMeasure μ] (t : ℝ) :
    complexPgf μ (Complex.exp (Complex.I * t)) =
      charFun (μ.map (Nat.cast : ℕ → ℝ)) t := by
  rw [charFun_apply_real, integral_map .of_discrete (by fun_prop)]
  have hint : Integrable (fun k : ℕ ↦ Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun k ↦ ?_)
    rw [show (t : ℂ) * ((k : ℝ) : ℂ) * Complex.I = Complex.I * ((t * (k : ℝ) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  rw [integral_countable hint, complexPgf_def]
  congr 1 with k
  rw [Complex.real_smul, ← exp_natCast_mul]
  congr 2; push_cast; ring

/-- On `[-1, 1]`, `complexPgf μ (x : ℂ)` agrees with `TauCeti.Probability.pgf id μ x`. -/
theorem complexPgf_ofReal (μ : Measure ℕ) [IsFiniteMeasure μ] {x : ℝ} (hx : |x| ≤ 1) :
    complexPgf μ (x : ℂ) = (TauCeti.Probability.pgf id μ x : ℂ) := by
  have hsum := TauCeti.Probability.hasSum_pgf μ hx
  have hsumC : HasSum (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * (x : ℂ) ^ k)
      (TauCeti.Probability.pgf id μ x : ℂ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using
      Complex.ofRealCLM.hasSum hsum
  exact hsumC.tsum_eq

/-- Closed-form complex PGF of the binomial distribution `ProbabilityTheory.binomial n p`. -/
theorem complexPgf_binomial (n : ℕ) (p : unitInterval) (z : ℂ) :
    complexPgf (ProbabilityTheory.binomial n p) z = (1 - (p : ℂ) + (p : ℂ) * z) ^ n := by
  rw [complexPgf_def]
  have hzero : ∀ k ∉ Finset.range (n + 1),
      ((ProbabilityTheory.binomial n p).real {k} : ℂ) * z ^ k = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [ProbabilityTheory.binomial_real_singleton, Nat.choose_eq_zero_of_lt hk]
    simp
  rw [tsum_eq_sum (s := Finset.range (n + 1)) hzero]
  have hsum : ∑ k ∈ Finset.range (n + 1),
        ((ProbabilityTheory.binomial n p).real {k} : ℂ) * z ^ k =
      ∑ k ∈ Finset.range (n + 1), ((p : ℂ) * z) ^ k * (1 - (p : ℂ)) ^ (n - k) * (n.choose k : ℂ) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [ProbabilityTheory.binomial_real_singleton]
      push_cast [unitInterval.coe_symm_eq]
      ring
  rw [hsum, ← add_pow ((p : ℂ) * z) (1 - (p : ℂ)) n]
  congr 1; ring

private lemma integrable_of_summable_measureReal_mul_norm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℕ} [IsFiniteMeasure μ] {f : ℕ → E}
    (hsum : Summable (fun k : ℕ ↦ μ.real {k} * ‖f k‖)) :
    Integrable f μ := by
  rw [← Measure.sum_smul_dirac μ]
  refine integrable_sum_dirac (fun k ↦ measure_ne_top μ {k}) ?_
  simpa only [measureReal_def] using hsum

/-- If `∑ k, μ.real {k} * R ^ k` converges for `R > 0`, then `complexPgf μ` has its defining
formal power series on the open disc of radius `R` around `0`. -/
theorem hasFPowerSeriesOnBall_complexPgf_of_summable {μ : Measure ℕ} {R : ℝ} (hR : 0 < R)
    (hsum : Summable (fun k : ℕ ↦ μ.real {k} * R ^ k)) :
    HasFPowerSeriesOnBall (complexPgf μ)
      (.ofScalars ℂ fun k ↦ ((μ.real {k} : ℝ) : ℂ)) 0 (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun k ↦ ((μ.real {k} : ℝ) : ℂ)
  have hp_rad : ENNReal.ofReal R ≤ p.radius := by
    have hr := p.le_radius_of_summable_norm (r := R.toNNReal) (by
      refine hsum.congr fun k ↦ ?_
      simp only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        Real.norm_of_nonneg measureReal_nonneg, Real.coe_toNNReal R hR.le])
    simpa only [ENNReal.coe_nnreal_eq, Real.coe_toNNReal R hR.le] using hr
  refine ⟨hp_rad, ENNReal.ofReal_pos.mpr hR, fun {z} hz ↦ ?_⟩
  have hz_lt : ‖z‖ < R := by
    rwa [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at hz
  have hz_sum : Summable (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * z ^ k) := by
    refine .of_norm_bounded (g := fun k ↦ μ.real {k} * R ^ k) hsum fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_lt.le k)
      measureReal_nonneg
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    complexPgf_def] using hz_sum.hasSum

/-- If `∑ k, μ.real {k} * R ^ k` converges for `R > 0`, then `complexPgf μ` is analytic on
`Metric.ball 0 R`. -/
theorem analyticOnNhd_complexPgf_of_summable {μ : Measure ℕ} {R : ℝ} (hR : 0 < R)
    (hsum : Summable (fun k : ℕ ↦ μ.real {k} * R ^ k)) :
    AnalyticOnNhd ℂ (complexPgf μ) (Metric.ball 0 R) := by
  refine (hasFPowerSeriesOnBall_complexPgf_of_summable hR hsum).analyticOnNhd.mono fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  rwa [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR]

/-- If `μ` has finite support (`∀ k > N, μ.real {k} = 0`), then `complexPgf μ` is entire. -/
theorem analyticOnNhd_complexPgf_of_finite_support {μ : Measure ℕ}
    (hsupp : ∃ N : ℕ, ∀ k > N, μ.real {k} = 0) :
    AnalyticOnNhd ℂ (complexPgf μ) Set.univ := by
  obtain ⟨N, hN⟩ := hsupp
  intro z _
  exact analyticOnNhd_complexPgf_of_summable (R := ‖z‖ + 1) (by positivity)
    (summable_of_ne_finset_zero (s := Finset.Iic N) fun k hk ↦ by
      simp only [Finset.mem_Iic, not_le] at hk; rw [hN k hk, zero_mul])
    z (by simp [Metric.mem_ball, dist_zero_right])

/-- Termwise derivative of `complexPgf μ` inside a convergence disc `‖z‖ < R`. -/
theorem hasDerivAt_complexPgf {μ : Measure ℕ} {R : ℝ} (hR : 0 < R)
    (hsum : Summable (fun k : ℕ ↦ μ.real {k} * R ^ k)) {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (complexPgf μ)
      (∑' k : ℕ, ((μ.real {k} : ℝ) : ℂ) * (k : ℂ) * z ^ (k - 1)) z := by
  have hp := hasFPowerSeriesOnBall_complexPgf_of_summable hR hsum
  have hz_ball : ‖z‖ₑ < ENNReal.ofReal R := by
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR]
  have hdiff : DifferentiableAt ℂ (complexPgf μ) z :=
    (hp.analyticOnNhd z (mem_eball_zero_iff.mpr hz_ball)).differentiableAt
  have hts : deriv (complexPgf μ) z =
      ∑' k : ℕ, ((μ.real {k} : ℝ) : ℂ) * (k : ℂ) * z ^ (k - 1) := by
    rw [← iteratedDeriv_one, hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_ball 1]
    congr 1 with k
    simp [mul_comm, mul_left_comm]
  exact hts ▸ hdiff.hasDerivAt

private lemma complexPgf_im_eq_zero_of_real (μ : Measure ℕ) (x : ℝ) :
    (complexPgf μ (x : ℂ)).im = 0 := by
  rw [complexPgf_def]
  have heq : (fun k : ℕ ↦ ((μ.real {k} : ℝ) : ℂ) * (x : ℂ) ^ k) =
      fun k : ℕ ↦ (((μ.real {k} * x ^ k : ℝ)) : ℂ) := by
    ext k; push_cast; rfl
  rw [heq]
  by_cases hsum : Summable (fun k : ℕ ↦ μ.real {k} * x ^ k)
  · rw [← Complex.ofReal_tsum]; simp
  · have hns : ¬Summable (fun k : ℕ ↦ (((μ.real {k} * x ^ k : ℝ)) : ℂ)) := fun hs ↦
      hsum (by simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.summable hs)
    rw [tsum_eq_zero_of_not_summable hns]; simp

/-- If `f : ℂ → ℂ` is analytic at a real point `c` and real-valued on a real neighborhood of `c`,
then every iterated complex derivative `iteratedDeriv n f c` has zero imaginary part. -/
theorem im_iteratedDeriv_eq_zero_of_real {f : ℂ → ℂ} {c : ℝ}
    (hf : AnalyticAt ℂ f (c : ℂ)) (hf_real : ∀ᶠ x : ℝ in 𝓝 c, (f (x : ℂ)).im = 0) (n : ℕ) :
    (iteratedDeriv n f (c : ℂ)).im = 0 := by
  induction n generalizing f c with
  | zero => simpa only [iteratedDeriv_zero] using hf_real.self_of_nhds
  | succ n ih =>
    rw [iteratedDeriv_succ']
    refine ih hf.deriv ?_
    filter_upwards [(Complex.continuous_ofReal.continuousAt.tendsto.eventually
      hf.eventually_analyticAt), hf_real.eventually_nhds] with x hax hfx
    have hhasC := hax.differentiableAt.hasDerivAt.comp_ofReal
    have him := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hfx
    have him2 : HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).im) (deriv f (x : ℂ)).im x := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, Complex.imCLM_apply] using
        (Complex.imCLM.hasFDerivAt.comp x hhasC.hasFDerivAt).hasDerivAt
    exact him2.unique him

private lemma analyticAt_iteratedDeriv_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (m : ℕ) : AnalyticAt ℂ (iteratedDeriv m f) z := by
  induction m generalizing f with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ']; exact ih hf.deriv

/-- Summability of the weighted falling-factorial series
`k.descFactorial m * μ.real {k} * x ^ (k - m)` for a finite measure `μ` on `ℕ` and `x ∈ (0, 1)`. -/
theorem summable_descFactorial_mul_pow_of_lt_one {μ : Measure ℕ} [IsFiniteMeasure μ]
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k.descFactorial m : ℝ) * μ.real {k} * x ^ (k - m)) := by
  have hgeom : Summable (fun k : ℕ ↦ (μ.real Set.univ / x ^ m) * ((k : ℝ) ^ m * x ^ k)) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) m
      (by rwa [Real.norm_of_nonneg hx0.le])).mul_left _
  refine .of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  rcases lt_or_ge k m with hkm | hkm
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkm, Nat.cast_zero, zero_mul, zero_mul]; positivity
  · have hle1 : μ.real {k} ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    have hle2 : (k.descFactorial m : ℝ) ≤ (k : ℝ) ^ m := by exact_mod_cast k.descFactorial_le_pow m
    have hxpow : x ^ (k - m) = x ^ k / x ^ m := by
      rw [eq_div_iff (pow_ne_zero m hx0.ne'), ← pow_add, Nat.sub_add_cancel hkm]
    rw [hxpow]
    calc (k.descFactorial m : ℝ) * μ.real {k} * (x ^ k / x ^ m)
        ≤ ((k : ℝ) ^ m * μ.real Set.univ) * (x ^ k / x ^ m) := by gcongr
      _ = (μ.real Set.univ / x ^ m) * ((k : ℝ) ^ m * x ^ k) := by ring

/-- When `complexPgf μ` is analytic at `1`, all falling-factorial moment series converge and equal
`(iteratedDeriv m (complexPgf μ) 1).re`. -/
theorem summable_descFactorial_complexPgf_of_analyticAt_one {μ : Measure ℕ}
    [IsFiniteMeasure μ] (hμ : AnalyticAt ℂ (complexPgf μ) 1) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k.descFactorial m : ℝ) * μ.real {k}) ∧
      (∑' k : ℕ, (k.descFactorial m : ℝ) * μ.real {k}) =
        (iteratedDeriv m (complexPgf μ) 1).re := by
  have hp := hasFPowerSeriesOnBall_complexPgf_of_summable (μ := μ) zero_lt_one
    (by simpa using (TauCeti.Probability.hasSum_pgf μ (t := 1) (by simp)).summable)
  have hg_tend : Tendsto (fun x : ℝ ↦ (iteratedDeriv m (complexPgf μ) (x : ℂ)).re)
      (𝓝[<] 1) (𝓝 (iteratedDeriv m (complexPgf μ) 1).re) :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      ((analyticAt_iteratedDeriv_of_analyticAt hμ m).continuousAt.tendsto.comp
        Complex.continuous_ofReal.continuousAt)).mono_left nhdsWithin_le_nhds
  have hreal_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (iteratedDeriv m (complexPgf μ) (x : ℂ)).re =
        ∑' k : ℕ, (k.descFactorial m : ℝ) * μ.real {k} * x ^ (k - m) := fun x hx ↦ by
    have hx_ball : ‖(x : ℂ)‖ₑ < ENNReal.ofReal 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_one, ENNReal.ofReal_lt_one, Complex.norm_real,
        Real.norm_of_nonneg hx.1.le]
      exact hx.2
    have hsumC : HasSum (fun k : ℕ ↦
        (k.descFactorial m : ℂ) * ((μ.real {k} : ℝ) : ℂ) * (x : ℂ) ^ (k - m))
        (((∑' k : ℕ, (k.descFactorial m : ℝ) * μ.real {k} * x ^ (k - m) : ℝ)) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow] using
        Complex.ofRealCLM.hasSum (summable_descFactorial_mul_pow_of_lt_one hx.1 hx.2 m).hasSum
    rw [hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hx_ball m, hsumC.tsum_eq, Complex.ofReal_re]
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (k.descFactorial m : ℝ) * μ.real {k} ≤
        (iteratedDeriv m (complexPgf μ) 1).re := fun N ↦ by
    have hlim_fin : Tendsto
        (fun x : ℝ ↦ ∑ k ∈ Finset.range N, (k.descFactorial m : ℝ) * μ.real {k} * x ^ (k - m))
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, (k.descFactorial m : ℝ) * μ.real {k})) := by
      have hc : Continuous (fun x : ℝ ↦
          ∑ k ∈ Finset.range N, (k.descFactorial m : ℝ) * μ.real {k} * x ^ (k - m)) := by fun_prop
      simpa only [one_pow, mul_one] using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim_fin hg_tend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    rw [hreal_eq x hx]
    exact (summable_descFactorial_mul_pow_of_lt_one hx.1 hx.2 m).sum_le_tsum
      (Finset.range N) fun k _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (pow_nonneg hx.1.le _)
  have hsummable : Summable (fun k : ℕ ↦ (k.descFactorial m : ℝ) * μ.real {k}) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hpartial
  have htsum_tend : Tendsto
      (fun x : ℝ ↦ ∑' k : ℕ, (k.descFactorial m : ℝ) * μ.real {k} * x ^ (k - m))
      (𝓝[<] 1) (𝓝 (∑' k : ℕ, (k.descFactorial m : ℝ) * μ.real {k})) := by
    refine tendsto_tsum_of_dominated_convergence hsummable (fun k ↦ ?_) ?_
    · have hc : Continuous (fun x : ℝ ↦ (k.descFactorial m : ℝ) * μ.real {k} * x ^ (k - m)) := by
        fun_prop
      simpa only [one_pow, mul_one] using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx k
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (pow_nonneg hx.1.le _))]
      exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
        (pow_le_one₀ hx.1.le hx.2.le)
  have htsum_tend' := htsum_tend.congr'
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using (hreal_eq x hx).symm)
  exact ⟨hsummable, tendsto_nhds_unique htsum_tend' hg_tend⟩

/-- When `complexPgf μ` is analytic at `1`, `Nat.cast : ℕ → ℝ` is integrable under `μ`, its
expectation equals `(deriv (complexPgf μ) 1).re`, and `(deriv (complexPgf μ) 1).im = 0`. -/
theorem deriv_complexPgf_one {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : AnalyticAt ℂ (complexPgf μ) 1) :
    Integrable (Nat.cast : ℕ → ℝ) μ ∧
      (∫ k : ℕ, (k : ℝ) ∂μ) = (deriv (complexPgf μ) 1).re ∧
      (deriv (complexPgf μ) 1).im = 0 := by
  have ⟨hs1, heq1⟩ := summable_descFactorial_complexPgf_of_analyticAt_one hμ 1
  simp only [Nat.descFactorial_one, iteratedDeriv_one] at hs1 heq1
  have hint : Integrable (Nat.cast : ℕ → ℝ) μ :=
    integrable_of_summable_measureReal_mul_norm <| hs1.congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k), mul_comm]
  refine ⟨hint, ?_, ?_⟩
  · rw [integral_countable hint]; simpa only [smul_eq_mul, mul_comm] using heq1
  · simpa only [iteratedDeriv_one, Complex.ofReal_one] using
      im_iteratedDeriv_eq_zero_of_real (c := 1) (by simpa using hμ)
        (Eventually.of_forall fun x ↦ complexPgf_im_eq_zero_of_real μ x) 1

/-- When `complexPgf μ` is analytic at `1`, `Nat.cast : ℕ → ℝ` lies in `L²(μ)`, its variance
equals `(deriv (deriv (complexPgf μ)) 1 + deriv (complexPgf μ) 1 -
(deriv (complexPgf μ) 1) ^ 2).re`, and `(deriv (deriv (complexPgf μ)) 1).im = 0`. -/
theorem deriv_deriv_complexPgf_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : AnalyticAt ℂ (complexPgf μ) 1) :
    MemLp (Nat.cast : ℕ → ℝ) 2 μ ∧
      variance (Nat.cast : ℕ → ℝ) μ =
        (deriv (deriv (complexPgf μ)) 1 + deriv (complexPgf μ) 1 -
          (deriv (complexPgf μ) 1) ^ 2).re ∧
      (deriv (deriv (complexPgf μ)) 1).im = 0 := by
  have ⟨hint1, hm_eq, him1⟩ := deriv_complexPgf_one hμ
  have ⟨hs2, heq2⟩ := summable_descFactorial_complexPgf_of_analyticAt_one hμ 2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at heq2
  have him2 : (deriv (deriv (complexPgf μ)) 1).im = 0 := by
    have h2 := im_iteratedDeriv_eq_zero_of_real (c := 1) (by simpa using hμ)
      (Eventually.of_forall fun x ↦ complexPgf_im_eq_zero_of_real μ x) 2
    rwa [iteratedDeriv_succ, iteratedDeriv_one, Complex.ofReal_one] at h2
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * μ.real {k}) := by
    simpa only [Nat.descFactorial_one] using
      (summable_descFactorial_complexPgf_of_analyticAt_one hμ 1).1
  have hsq_id : ∀ k : ℕ,
      (k.descFactorial 2 : ℝ) * μ.real {k} + (k : ℝ) * μ.real {k} = (k : ℝ) ^ 2 * μ.real {k} := by
    intro k
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    cases k with
    | zero => simp
    | succ k => push_cast; ring
  have hsq_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * μ.real {k}) :=
    (hs2.add hs1).congr hsq_id
  have hsq_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ :=
    integrable_of_summable_measureReal_mul_norm <| hsq_sum.congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm]
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hsq_int
  have hsq_val : (∫ k : ℕ, (k : ℝ) ^ 2 ∂μ) =
      (deriv (deriv (complexPgf μ)) 1).re + (deriv (complexPgf μ) 1).re := by
    rw [integral_countable hsq_int, ← heq2, ← hm_eq, integral_countable hint1]
    simp_rw [smul_eq_mul, mul_comm (μ.real _)]
    rw [← hs2.tsum_add hs1]
    congr 1 with k; exact (hsq_id k).symm
  refine ⟨hmem, ?_, him2⟩
  rw [variance_eq_sub hmem]
  have hpow_re : ((deriv (complexPgf μ) 1) ^ 2).re = (deriv (complexPgf μ) 1).re ^ 2 := by
    rw [sq, Complex.mul_re, him1]; ring
  simp only [Pi.pow_apply, Complex.sub_re, Complex.add_re, hpow_re, hm_eq]
  linarith [hsq_val]

/-! ### Analytic estimates and quasi-power moment identities -/

private lemma norm_cexp_sub_cexp_le {M : ℝ} {a b : ℂ} (ha : a.re ≤ M) (hb : b.re ≤ M) :
    ‖Complex.exp a - Complex.exp b‖ ≤ Real.exp M * ‖a - b‖ := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (b + (t : ℂ) * (a - b))
  have hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f ((a - b) * Complex.exp (b + (t : ℂ) * (a - b))) (Set.Icc 0 1) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ b + (s : ℂ) * (a - b)) (a - b) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const (a - b)).const_add b
    exact ((Complex.hasDerivAt_exp _).scomp t hlin).hasDerivWithinAt.congr_deriv (by
      simp only [smul_eq_mul])
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(a - b) * Complex.exp (b + (t : ℂ) * (a - b))‖ ≤ Real.exp M * ‖a - b‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp, mul_comm ‖a - b‖]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre : (b + (t : ℂ) * (a - b)).re = (1 - t) * b.re + t * a.re := by simp; ring
    rw [hre]; nlinarith [ht.1, ht.2]
  simpa [f] using norm_image_sub_le_of_norm_deriv_le_segment_01' hf_diff hbound

/-- Chord-length bound `‖exp (I * u) - 1‖ ≤ |u|` for real `u`. -/
theorem norm_cexp_I_mul_sub_one_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ |u| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hd : ∀ t : ℝ, HasDerivAt f (Complex.I * f t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
    simpa [f, mul_comm] using hlin.cexp
  have hbound : ∀ t : ℝ, ‖deriv f t‖ ≤ 1 := fun t ↦ by
    rw [(hd t).deriv, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal]
  simpa [f, Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hd t).differentiableAt)
      (fun t _ ↦ hbound t) (Set.mem_univ (0 : ℝ)) (Set.mem_univ u)

/-- Cauchy first- and second-derivative estimates on `Metric.closedBall 1 r` from a uniform norm
bound on `Metric.closedBall 1 (2 * r)` inside a disc of analyticity `Metric.ball 1 R`. -/
theorem norm_deriv_le_on_closedBall {f : ℂ → ℂ} {R r C : ℝ} (hr : 0 < r)
    (hrR : 2 * r < R) (hf : AnalyticOnNhd ℂ f (Metric.ball 1 R))
    (hC : ∀ z ∈ Metric.closedBall (1 : ℂ) (2 * r), ‖f z‖ ≤ C) :
    (∀ w ∈ Metric.closedBall (1 : ℂ) r, ‖deriv f w‖ ≤ C / r) ∧
      ‖deriv (deriv f) 1‖ ≤ 2 * C / r ^ 2 := by
  have hdiff_sub : ∀ w ∈ Metric.closedBall (1 : ℂ) r,
      Metric.closedBall w r ⊆ Metric.closedBall (1 : ℂ) (2 * r) := fun w hw z hz ↦ by
    rw [Metric.mem_closedBall] at hw hz ⊢; linarith [dist_triangle z w 1]
  have hdiff : ∀ w ∈ Metric.closedBall (1 : ℂ) r, DiffContOnCl ℂ f (Metric.ball w r) :=
    fun w hw ↦
      ((hf.mono fun z hz ↦ Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp (hdiff_sub w hw hz)).trans_lt hrR)).differentiableOn.mono
          Metric.closure_ball_subset_closedBall).diffContOnCl
  refine ⟨fun w hw ↦ Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hdiff w hw)
      fun z hz ↦ hC z (hdiff_sub w hw (Metric.sphere_subset_closedBall hz)), ?_⟩
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr
    (hdiff 1 (Metric.mem_closedBall_self hr.le)) fun z hz ↦
      hC z (hdiff_sub 1 (Metric.mem_closedBall_self hr.le) (Metric.sphere_subset_closedBall hz))
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  simpa using h2

private lemma norm_sub_zero_le_linear {f : ℂ → ℂ} {R r C : ℝ} (hr : 0 < r) (hrR : 2 * r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 1 R)) (hf1 : f 1 = 0)
    (hC : ∀ z ∈ Metric.closedBall (1 : ℂ) (2 * r), ‖f z‖ ≤ C)
    {z : ℂ} (hz : z ∈ Metric.closedBall (1 : ℂ) r) :
    ‖f z‖ ≤ (C / r) * ‖z - 1‖ := by
  have hder := (norm_deriv_le_on_closedBall hr hrR hf hC).1
  have hdiff : ∀ w ∈ Metric.closedBall (1 : ℂ) r, DifferentiableAt ℂ f w := fun w hw ↦
    (hf w (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hw).trans_lt (by linarith)))).differentiableAt
  simpa [hf1, dist_eq_norm] using
    (convex_closedBall (1 : ℂ) r).norm_image_sub_le_of_norm_deriv_le hdiff
      hder (Metric.mem_closedBall_self hr.le) hz

/-- Additive splitting of the first derivative and second cumulant functional at `1` for a local
multiplicative perturbation `P =ᶠ[𝓝 1] G * (1 + R)` with `G 1 = 1` and `R 1 = 0`. -/
theorem quasiPower_prod_deriv_one {P G R : ℂ → ℂ}
    (hPG : P =ᶠ[𝓝 1] fun z ↦ G z * (1 + R z))
    (hG : AnalyticAt ℂ G 1) (hR : AnalyticAt ℂ R 1) (hG1 : G 1 = 1) (hR1 : R 1 = 0) :
    deriv P 1 = deriv G 1 + deriv R 1 ∧
      deriv (deriv P) 1 + deriv P 1 - deriv P 1 ^ 2 =
        (deriv (deriv G) 1 + deriv G 1 - deriv G 1 ^ 2) +
          (deriv (deriv R) 1 + deriv R 1 - deriv R 1 ^ 2) := by
  have hd_ev : deriv P =ᶠ[𝓝 1] fun z ↦ deriv G z * (1 + R z) + G z * deriv R z := by
    filter_upwards [hPG.eventually_nhds, hG.eventually_analyticAt,
      hR.eventually_analyticAt] with z hz hGz hRz
    have hmul : HasDerivAt (fun w ↦ G w * (1 + R w))
        (deriv G z * (1 + R z) + G z * (0 + deriv R z)) z :=
      hGz.differentiableAt.hasDerivAt.mul
        ((hasDerivAt_const z (1 : ℂ)).add hRz.differentiableAt.hasDerivAt)
    rw [EventuallyEq.deriv_eq hz, hmul.deriv, zero_add]
  have hP_d1 : deriv P 1 = deriv G 1 + deriv R 1 := by
    have h1 := hd_ev.self_of_nhds
    dsimp only at h1
    rw [h1, hG1, hR1]; ring
  have hP_d2 : deriv (deriv P) 1 =
      deriv (deriv G) 1 + 2 * deriv G 1 * deriv R 1 + deriv (deriv R) 1 := by
    have h2 : HasDerivAt (fun z ↦ deriv G z * (1 + R z) + G z * deriv R z)
        ((deriv (deriv G) 1 * (1 + R 1) + deriv G 1 * (0 + deriv R 1)) +
          (deriv G 1 * deriv R 1 + G 1 * deriv (deriv R) 1)) 1 :=
      (hG.deriv.differentiableAt.hasDerivAt.mul
        ((hasDerivAt_const 1 (1 : ℂ)).add hR.differentiableAt.hasDerivAt)).add
        (hG.differentiableAt.hasDerivAt.mul hR.deriv.differentiableAt.hasDerivAt)
    rw [hd_ev.deriv_eq, h2.deriv, hG1, hR1]; ring
  refine ⟨hP_d1, ?_⟩
  rw [hP_d1, hP_d2]; ring

/-- First derivative and second cumulant functional at `1` for an exponential quasi-power model
`G z = A z * exp (β * L z)` with `A 1 = 1` and `L 1 = 0`. -/
theorem quasiPower_exp_deriv_one {A L : ℂ → ℂ} (β : ℂ)
    (hA : AnalyticAt ℂ A 1) (hL : AnalyticAt ℂ L 1) (hA1 : A 1 = 1) (hL1 : L 1 = 0) :
    let G := fun z ↦ A z * Complex.exp (β * L z)
    deriv G 1 = deriv A 1 + β * deriv L 1 ∧
      deriv (deriv G) 1 + deriv G 1 - deriv G 1 ^ 2 =
        (deriv (deriv A) 1 + deriv A 1 - deriv A 1 ^ 2) +
          β * (deriv (deriv L) 1 + deriv L 1) := by
  intro G
  let E : ℂ → ℂ := fun z ↦ Complex.exp (β * L z)
  have hE1 : E 1 = 1 := by simp [E, hL1]
  have hE_an : AnalyticAt ℂ E 1 := analyticAt_cexp.comp (analyticAt_const.mul hL)
  have hEd1 : ∀ᶠ z in 𝓝 1, deriv E z = β * deriv L z * E z := by
    filter_upwards [hL.eventually_analyticAt] with z hz
    have hhas : HasDerivAt (fun w ↦ Complex.exp (β * L w))
        (Complex.exp (β * L z) * (β * deriv L z)) z :=
      (Complex.hasDerivAt_exp _).comp z (hz.differentiableAt.hasDerivAt.const_mul β)
    rw [show deriv E z = Complex.exp (β * L z) * (β * deriv L z) from hhas.deriv]
    simp [E, mul_comm]
  have hEd1_1 : deriv E 1 = β * deriv L 1 := by simpa [hE1] using hEd1.self_of_nhds
  have hEd2_1 : deriv (deriv E) 1 = β * deriv (deriv L) 1 + (β * deriv L 1) ^ 2 := by
    have h2 : HasDerivAt (fun z ↦ β * deriv L z * E z)
        (β * deriv (deriv L) 1 * E 1 + β * deriv L 1 * deriv E 1) 1 :=
      (hL.deriv.differentiableAt.hasDerivAt.const_mul β).mul hE_an.differentiableAt.hasDerivAt
    rw [EventuallyEq.deriv_eq hEd1, h2.deriv, hE1, hEd1_1]; ring
  have hGd : ∀ᶠ z in 𝓝 1, deriv G z = deriv A z * E z + A z * deriv E z := by
    filter_upwards [hA.eventually_analyticAt, hE_an.eventually_analyticAt] with z hAz hEz using
      (hAz.differentiableAt.hasDerivAt.mul hEz.differentiableAt.hasDerivAt).deriv
  have hGd1 : deriv G 1 = deriv A 1 + β * deriv L 1 := by
    rw [hGd.self_of_nhds, hA1, hE1, hEd1_1]; ring
  have hGd2 : deriv (deriv G) 1 =
      deriv (deriv A) 1 + 2 * deriv A 1 * deriv E 1 + deriv (deriv E) 1 := by
    have h2 : HasDerivAt (fun z ↦ deriv A z * E z + A z * deriv E z)
        ((deriv (deriv A) 1 * E 1 + deriv A 1 * deriv E 1) +
          (deriv A 1 * deriv E 1 + A 1 * deriv (deriv E) 1)) 1 :=
      (hA.deriv.differentiableAt.hasDerivAt.mul hE_an.differentiableAt.hasDerivAt).add
        (hA.differentiableAt.hasDerivAt.mul hE_an.deriv.differentiableAt.hasDerivAt)
    rw [EventuallyEq.deriv_eq hGd, h2.deriv, hA1, hE1]; ring
  refine ⟨hGd1, ?_⟩
  rw [hGd1, hGd2, hEd1_1, hEd2_1]; ring

/-- Characteristic function of a standardized discrete distribution `k ↦ (k - m) / s` expressed in
terms of `complexPgf`. -/
theorem charFun_standardized_natCast (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (m : ℝ) (s t : ℝ) :
    charFun (μ.map (fun k : ℕ ↦ ((k : ℝ) - m) / s)) t =
      Complex.exp (-Complex.I * (m * t / s : ℝ)) *
        complexPgf μ (Complex.exp (Complex.I * ((t / s : ℝ) : ℂ))) := by
  by_cases hs : s = 0
  · simp [hs, complexPgf_one]
  · rw [complexPgf_exp_mul_I, charFun_apply_real, charFun_apply_real,
      integral_map .of_discrete (by fun_prop), integral_map .of_discrete (by fun_prop),
      ← integral_const_mul]
    congr 1 with k
    rw [← Complex.exp_add]
    congr 1; push_cast; field_simp; ring

/-- Real-analyticity of `t ↦ h (exp (I * t))` when `h` is complex-analytic on `Metric.ball 1 δ`
and `|u| < δ`. -/
theorem analyticAt_comp_cexp_I_mul {h : ℂ → ℂ} {δ : ℝ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 1 δ)) {u : ℝ} (hu : |u| < δ) :
    AnalyticAt ℝ (fun t : ℝ ↦ h (Complex.exp (Complex.I * (t : ℂ)))) u := by
  have hmem : Complex.exp (Complex.I * (u : ℂ)) ∈ Metric.ball (1 : ℂ) δ :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (norm_cexp_I_mul_sub_one_le u).trans_lt hu)
  have hcexp : AnalyticAt ℝ (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) u :=
    (AnalyticAt.restrictScalars analyticAt_cexp).comp
      (analyticAt_const.mul (Complex.ofRealCLM.analyticAt u))
  exact (AnalyticAt.restrictScalars (hh _ hmem)).fun_comp_of_eq hcexp rfl

/-- First, second, and third derivatives of `t ↦ h (exp (I * t))` expressed in terms of derivatives
of `h` at `exp (I * u)`. -/
theorem deriv_comp_cexp_I_mul {h : ℂ → ℂ} {δ r : ℝ} (hrδ : r < δ)
    (hh : AnalyticOnNhd ℂ h (Metric.ball 1 δ)) {u : ℝ} (hu : |u| ≤ r) :
    let f : ℝ → ℂ := fun t ↦ h (Complex.exp (Complex.I * (t : ℂ)))
    let e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
    deriv f u = Complex.I * e u * deriv h (e u) ∧
      deriv (deriv f) u = -e u * deriv h (e u) - e u ^ 2 * deriv (deriv h) (e u) ∧
      iteratedDeriv 3 f u = -Complex.I * e u * deriv h (e u) -
        3 * Complex.I * e u ^ 2 * deriv (deriv h) (e u) -
        Complex.I * e u ^ 3 * iteratedDeriv 3 h (e u) := by
  intro f e
  have hmem : ∀ {t : ℝ}, |t| < δ → e t ∈ Metric.ball (1 : ℂ) δ := fun {t} ht ↦
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (norm_cexp_I_mul_sub_one_le t).trans_lt ht)
  have he_diff : ∀ t : ℝ, HasDerivAt e (Complex.I * e t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
    simpa [e, mul_comm] using hlin.cexp
  have hd_eq : ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g (Metric.ball 1 δ) →
      ∀ t : ℝ, |t| < δ → HasDerivAt (fun s : ℝ ↦ g (e s)) (Complex.I * e t * deriv g (e t)) t :=
    fun hg t ht ↦ ((hg _ (hmem ht)).differentiableAt.hasDerivAt.scomp t (he_diff t)).congr_deriv
      (by simp only [smul_eq_mul])
  have hnear : ∀ᶠ t in 𝓝 u, |t| < δ :=
    Metric.eventually_nhds_iff.mpr ⟨δ - |u|, sub_pos.mpr (hu.trans_lt hrδ), fun {t} ht ↦ by
      rw [Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t u]⟩
  have hd1 : deriv f u = Complex.I * e u * deriv h (e u) :=
    (hd_eq hh u (hu.trans_lt hrδ)).deriv
  have hd2_ev : ∀ᶠ t in 𝓝 u,
      deriv (deriv f) t = -e t * deriv h (e t) - e t ^ 2 * deriv (deriv h) (e t) := by
    have hd_ev : ∀ᶠ t in 𝓝 u, deriv f t = Complex.I * e t * deriv h (e t) :=
      hnear.mono fun t ht ↦ (hd_eq hh t ht).deriv
    filter_upwards [hd_ev.eventually_nhds, hnear] with t hdt ht
    have h1 : HasDerivAt (fun s ↦ Complex.I * e s * deriv h (e s))
        ((Complex.I * (Complex.I * e t)) * deriv h (e t) +
          (Complex.I * e t) * (Complex.I * e t * deriv (deriv h) (e t))) t :=
      ((he_diff t).const_mul Complex.I).mul (hd_eq hh.deriv t ht)
    rw [EventuallyEq.deriv_eq hdt, h1.deriv]
    calc Complex.I * (Complex.I * e t) * deriv h (e t) +
          Complex.I * e t * (Complex.I * e t * deriv (deriv h) (e t))
        = (Complex.I ^ 2) * e t * deriv h (e t) +
            (Complex.I ^ 2) * e t ^ 2 * deriv (deriv h) (e t) := by ring
      _ = -e t * deriv h (e t) - e t ^ 2 * deriv (deriv h) (e t) := by rw [Complex.I_sq]; ring
  have hd3 : iteratedDeriv 3 f u = -Complex.I * e u * deriv h (e u) -
      3 * Complex.I * e u ^ 2 * deriv (deriv h) (e u) -
      Complex.I * e u ^ 3 * iteratedDeriv 3 h (e u) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, EventuallyEq.deriv_eq hd2_ev]
    have h_ht := hu.trans_lt hrδ
    have he2 : HasDerivAt (fun s : ℝ ↦ e s ^ 2) (2 * e u ^ 1 * (Complex.I * e u)) u :=
      (he_diff u).pow 2
    have h3 : HasDerivAt (fun t ↦ -e t * deriv h (e t) - e t ^ 2 * deriv (deriv h) (e t))
        ((-(Complex.I * e u) * deriv h (e u) + (-e u) * (Complex.I * e u * deriv (deriv h) (e u))) -
          ((2 * e u ^ 1 * (Complex.I * e u)) * deriv (deriv h) (e u) +
            e u ^ 2 * (Complex.I * e u * deriv (deriv (deriv h)) (e u)))) u :=
      ((he_diff u).neg.mul (hd_eq hh.deriv u h_ht)).sub (he2.mul (hd_eq hh.deriv.deriv u h_ht))
    rw [h3.deriv, show iteratedDeriv 3 h (e u) = deriv (deriv (deriv h)) (e u) by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]]
    ring
  exact ⟨hd1, hd2_ev.self_of_nhds, hd3⟩

/-- Symmetric second-order Taylor remainder bound on `[-r, r]` for a `C³` complex-valued function
of a real variable. -/
theorem norm_sub_taylor2_bound {f : ℝ → ℂ} {r C t : ℝ} (hr : 0 < r)
    (hf : ∀ y ∈ Set.Icc (-r) r, ContDiffAt ℝ 3 f y)
    (hC : ∀ y ∈ Set.Icc (-r) r, ‖iteratedDeriv 3 f y‖ ≤ C) (ht : t ∈ Set.Icc (-r) r) :
    ‖f t - (f 0 + (t : ℂ) * deriv f 0 + ((t ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv f) 0)‖ ≤
      C * |t| ^ 3 / 2 := by
  have hpos : ∀ {g : ℝ → ℂ} {x : ℝ}, 0 ≤ x → x ≤ r →
      (∀ y ∈ Set.Icc 0 r, ContDiffAt ℝ 3 g y) →
      (∀ y ∈ Set.Icc 0 r, ‖iteratedDeriv 3 g y‖ ≤ C) →
      ‖g x - (g 0 + (x : ℂ) * deriv g 0 + ((x ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv g) 0)‖ ≤
        C * x ^ 3 / 2 := fun {g x} hx0 hxr hg hCg ↦ by
    have hCgW : ∀ y ∈ Set.Icc 0 r, ‖iteratedDerivWithin 3 g (Set.Icc 0 r) y‖ ≤ C := fun y hy ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr) (hg y hy) hy]; exact hCg y hy
    have htay := taylor_mean_remainder_bound (n := 2)
      (fun y hy ↦ (hg y hy).contDiffWithinAt) ⟨hx0, hxr⟩ hCgW
    have h0 := Set.left_mem_Icc.mpr hr.le
    have h1 : iteratedDerivWithin 1 g (Set.Icc 0 r) 0 = deriv g 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr)
        ((hg 0 h0).of_le (by norm_num)) h0, iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 g (Set.Icc 0 r) 0 = deriv (deriv g) 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr)
        ((hg 0 h0).of_le (by norm_num)) h0, iteratedDeriv_succ, iteratedDeriv_one]
    have heval : taylorWithinEval g 2 (Set.Icc 0 r) 0 x =
        g 0 + (x : ℂ) * deriv g 0 + ((x ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv g) 0 := by
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, h1, h2]
      simp only [Complex.real_smul, sub_zero]; push_cast; ring
    rw [heval] at htay
    simpa [sub_zero, Nat.factorial_two] using htay
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
    exact hpos ht0 ht.2 (fun y hy ↦ hf y ⟨by linarith [hy.1], hy.2⟩)
      (fun y hy ↦ hC y ⟨by linarith [hy.1], hy.2⟩)
  · rw [abs_of_neg ht0]
    let g : ℝ → ℂ := fun s ↦ f (-s)
    have hg1 : deriv g 0 = -deriv f 0 := by
      simpa [← iteratedDeriv_one] using iteratedDeriv_comp_neg 1 f 0
    have hg2 : deriv (deriv g) 0 = deriv (deriv f) 0 := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, neg_zero, neg_one_sq,
        one_smul] using iteratedDeriv_comp_neg 2 f 0
    simpa [g, hg1, hg2] using hpos (g := g) (x := -t) (by linarith) (by linarith [ht.1])
      (fun y hy ↦ (hf (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).comp y contDiff_neg.contDiffAt)
      (fun y hy ↦ by
        rw [iteratedDeriv_comp_neg 3 f y]
        simpa using hC (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)

private lemma exp_neg_sq_div_eight_le_inv (t : ℝ) :
    (1 + |t| + t ^ 2) * Real.exp (-(t ^ 2 / 8)) ≤ 256 * (1 + t ^ 2)⁻¹ := by
  have h1 : 1 + t ^ 2 / 8 + (t ^ 2 / 8) ^ 2 / 2 ≤ Real.exp (t ^ 2 / 8) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (x := t ^ 2 / 8) (by positivity) 3
  have hexp : Real.exp (-(t ^ 2 / 8)) ≤ (1 + t ^ 2 / 8 + t ^ 4 / 128)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    linarith [show (t ^ 2 / 8) ^ 2 / 2 = t ^ 4 / 128 by ring]
  have hquad : (1 + |t| + t ^ 2) * (1 + t ^ 2) ≤ 256 * (1 + t ^ 2 / 8 + t ^ 4 / 128) := by
    have : |t| ≤ (1 + t ^ 2) / 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    have : (1 + t ^ 2) ^ 2 = 1 + 2 * t ^ 2 + t ^ 4 := by ring
    nlinarith [sq_nonneg t]
  calc (1 + |t| + t ^ 2) * Real.exp (-(t ^ 2 / 8))
      ≤ (1 + |t| + t ^ 2) * (1 + t ^ 2 / 8 + t ^ 4 / 128)⁻¹ := by gcongr
    _ ≤ (256 * (1 + t ^ 2 / 8 + t ^ 4 / 128) / (1 + t ^ 2)) * (1 + t ^ 2 / 8 + t ^ 4 / 128)⁻¹ := by
          gcongr; exact (le_div_iff₀ (by positivity)).mpr hquad
    _ = 256 * (1 + t ^ 2)⁻¹ := by field_simp

/-! ### Uniform fixed-scale Hwang Quasi-Powers Theorem -/

private lemma hwang_esseen_rate_step {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {A L R : ℂ → ℂ} {r₁ c₀ m v M_L M_μ M_σ C κ_n β_n μ_n σ2_n : ℝ}
    (hr₁ : 0 < r₁) (hc₀ : 0 < c₀) (hc₀_r₁ : c₀ ≤ r₁) (hv : 0 < v) (hM_L : 0 ≤ M_L)
    (hc₀_ML : M_L * c₀ / 2 ≤ v / 4) (hκ1 : 1 ≤ κ_n) (hβ1 : 1 ≤ β_n)
    (hA_norm : ∀ z ∈ Metric.closedBall (1 : ℂ) r₁, ‖A z‖ ≤ 2)
    (hA_sub : ∀ z ∈ Metric.closedBall (1 : ℂ) r₁, ‖A z - 1‖ ≤ (3 / r₁) * ‖z - 1‖)
    (hL_tay : ∀ u ∈ Set.Icc (-r₁) r₁,
      ‖L (Complex.exp (Complex.I * (u : ℂ))) -
        (Complex.I * (m : ℂ) * (u : ℂ) - ((v : ℂ) * (u ^ 2 / 2 : ℝ)))‖ ≤ M_L * |u| ^ 3 / 2)
    (hP_eq : ∀ z ∈ Metric.closedBall (1 : ℂ) r₁,
      complexPgf μ z = A z * Complex.exp ((β_n : ℂ) * L z) * (1 + R z) ∧
        ‖R z‖ ≤ (C / r₁) / κ_n * ‖z - 1‖)
    (hμ_bound : |μ_n - m * β_n| ≤ M_μ) (hσ_bound : |σ2_n - v * β_n| ≤ M_σ)
    (hMσ_le : M_σ ≤ v / 2 * β_n) (hσ_ge : 1 ≤ c₀ * Real.sqrt σ2_n)
    (hC0 : 0 ≤ C) (hMμ0 : 0 ≤ M_μ) (hMσ0 : 0 ≤ M_σ) :
    let B_κ : ℝ := 2 * (C / r₁) * c₀
    let B_β : ℝ := (3 / r₁ + M_μ) / Real.sqrt (v / 2) +
      M_σ / v + M_L / (v * Real.sqrt (v / 2))
    let C_BE : ℝ := 256 * max B_κ B_β +
      24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * c₀ * Real.sqrt (v / 2)) + 1
    ∀ x : ℝ,
      |ProbabilityTheory.cdf (μ.map (fun k : ℕ ↦ ((k : ℝ) - μ_n) / Real.sqrt σ2_n)) x -
        ProbabilityTheory.cdf (gaussianReal 0 1) x| ≤
        C_BE * ((κ_n)⁻¹ + (Real.sqrt β_n)⁻¹) := by
  intro B_κ B_β C_BE x
  have hβ_pos : 0 < β_n := by positivity
  have hsqrt_β_pos : 0 < Real.sqrt β_n := Real.sqrt_pos.mpr hβ_pos
  have hsqrt_le_β : Real.sqrt β_n ≤ β_n := by
    calc Real.sqrt β_n = Real.sqrt β_n * 1 := (mul_one _).symm
      _ ≤ Real.sqrt β_n * Real.sqrt β_n := by gcongr; exact Real.one_le_sqrt.mpr hβ1
      _ = β_n := Real.mul_self_sqrt hβ_pos.le
  have hv_half : v / 2 * β_n ≤ σ2_n := by linarith [(abs_sub_le_iff.mp hσ_bound).2]
  have hv_two : σ2_n ≤ 2 * v * β_n := by linarith [(abs_sub_le_iff.mp hσ_bound).1]
  let σ_n : ℝ := Real.sqrt σ2_n
  have hσ2_pos : 0 < σ2_n := lt_of_lt_of_le (by positivity) hv_half
  have hσ_pos : 0 < σ_n := Real.sqrt_pos.mpr hσ2_pos
  have hσ_sq : σ_n ^ 2 = σ2_n := Real.sq_sqrt hσ2_pos.le
  have hσ_lower : Real.sqrt (v / 2) * Real.sqrt β_n ≤ σ_n := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hv_half
  have hT_pos : 0 < c₀ * σ_n := by positivity
  have hσ_inv_le_c₀ : σ_n⁻¹ ≤ c₀ := (inv_le_iff_one_le_mul₀ hσ_pos).mpr (by linarith [hσ_ge])
  have hσ_inv_le_β : σ_n⁻¹ ≤ (Real.sqrt (v / 2))⁻¹ * (Real.sqrt β_n)⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (by positivity) hσ_lower
  let ν_n : Measure ℝ := μ.map (fun k : ℕ ↦ ((k : ℝ) - μ_n) / σ_n)
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) (c₀ * σ_n),
      ‖charFun ν_n t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t ≤
        256 * (B_κ * (κ_n)⁻¹ + B_β * (Real.sqrt β_n)⁻¹) * (1 + t ^ 2)⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    let u : ℝ := t / σ_n
    have hu_pos : 0 < u := by positivity
    have hu_le_c₀ : u ≤ c₀ := (div_le_iff₀ hσ_pos).mpr ht.2
    have hu_mem : u ∈ Set.Icc (-r₁) r₁ := ⟨by linarith, hu_le_c₀.trans hc₀_r₁⟩
    let z : ℂ := Complex.exp (Complex.I * (u : ℂ))
    have hz_norm : ‖z - 1‖ ≤ u := by
      simpa [abs_of_pos hu_pos] using norm_cexp_I_mul_sub_one_le u
    have hz_ball : z ∈ Metric.closedBall (1 : ℂ) r₁ :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz_norm.trans (hu_le_c₀.trans hc₀_r₁))
    obtain ⟨hP_eq_z, hR_z⟩ := hP_eq z hz_ball
    have htay := hL_tay u hu_mem
    rw [abs_of_pos hu_pos] at htay
    have hL_re : (L z).re ≤ -(v * u ^ 2 / 4) := by
      have hre1 : (L z).re + v * (u ^ 2 / 2) ≤ M_L * u ^ 3 / 2 := by
        have h_sub := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans htay)
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
          zero_sub, sub_neg_eq_add] at h_sub
        exact h_sub
      have hu3 : M_L * u ^ 3 / 2 ≤ v * u ^ 2 / 4 := by
        calc M_L * u ^ 3 / 2 = (M_L * u / 2) * u ^ 2 := by ring
          _ ≤ (M_L * c₀ / 2) * u ^ 2 := by gcongr
          _ ≤ (v / 4) * u ^ 2 := by gcongr
          _ = v * u ^ 2 / 4 := by ring
      linarith
    have hβL_re : ((β_n : ℂ) * L z).re ≤ -(t ^ 2 / 8) := by
      rw [Complex.re_ofReal_mul]
      have hu2_le : σ2_n * u ^ 2 ≤ 2 * v * β_n * u ^ 2 :=
        mul_le_mul_of_nonneg_right hv_two (sq_nonneg u)
      have ht2_eq : t ^ 2 = σ2_n * u ^ 2 := by dsimp [u]; field_simp; rw [hσ_sq]
      have hβL1 : β_n * (L z).re ≤ -(2 * v * β_n * u ^ 2 / 8) :=
        (mul_le_mul_of_nonneg_left hL_re hβ_pos.le).trans_eq (by ring)
      linarith
    let a : ℂ := -Complex.I * ((μ_n * u : ℝ) : ℂ) + (β_n : ℂ) * L z
    let b : ℂ := -((t : ℂ) ^ 2 / 2)
    have ha_re : a.re ≤ -(t ^ 2 / 8) := by simpa [a] using hβL_re
    have hb_re : b.re ≤ -(t ^ 2 / 8) := by
      have : b.re = -(t ^ 2 / 2) := by simp [b, ← Complex.ofReal_pow]
      linarith [sq_nonneg t]
    have hsplit : charFun ν_n t - Complex.exp b =
        A z * Complex.exp a * R z + (A z - 1) * Complex.exp a +
          (Complex.exp a - Complex.exp b) := by
      have hcf : charFun ν_n t = A z * Complex.exp a * (1 + R z) := by
        rw [charFun_standardized_natCast, hP_eq_z]
        dsimp only [ν_n, z, u, a]
        rw [Complex.exp_add, mul_div_assoc]; ring
      rw [hcf]; ring
    have hE1 : ‖A z * Complex.exp a * R z‖ ≤
        2 * Real.exp (-(t ^ 2 / 8)) * (((C / r₁) / κ_n) * u) := by
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hAz : ‖A z‖ ≤ 2 := hA_norm z hz_ball
      have hRz : ‖R z‖ ≤ (C / r₁) / κ_n * u :=
        hR_z.trans (mul_le_mul_of_nonneg_left hz_norm (by positivity))
      have hexp : Real.exp a.re ≤ Real.exp (-(t ^ 2 / 8)) := Real.exp_le_exp.mpr ha_re
      gcongr
    have hE2a : ‖(A z - 1) * Complex.exp a‖ ≤ ((3 / r₁) * u) * Real.exp (-(t ^ 2 / 8)) := by
      rw [norm_mul, Complex.norm_exp]
      have hAz1 := (hA_sub z hz_ball).trans (mul_le_mul_of_nonneg_left hz_norm (by positivity))
      have hexp : Real.exp a.re ≤ Real.exp (-(t ^ 2 / 8)) := Real.exp_le_exp.mpr ha_re
      gcongr
    have hdiff_ab : ‖a - b‖ ≤ M_μ * u + (t ^ 2 * M_σ / (v * β_n)) +
        (β_n * (M_L * u ^ 3 / 2)) := by
      have hab_eq : a - b =
          -Complex.I * (((μ_n - m * β_n : ℝ)) : ℂ) * (u : ℂ) +
            (((t ^ 2 / 2 : ℝ) * (1 - v * β_n / σ2_n)) : ℂ) +
            (β_n : ℂ) * (L z - (Complex.I * (m : ℂ) * (u : ℂ) - ((v : ℂ) * (u ^ 2 / 2 : ℝ)))) := by
        dsimp [a, b]
        have h_u2 : (u ^ 2 / 2 : ℝ) = t ^ 2 / (2 * σ2_n) := by
          dsimp [u]; rw [div_pow, hσ_sq]; ring
        have hσC : (σ2_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ2_pos.ne'
        push_cast [h_u2]; field_simp; ring
      rw [hab_eq]
      have ht1 : ‖-Complex.I * (((μ_n - m * β_n : ℝ)) : ℂ) * (u : ℂ)‖ ≤ M_μ * u := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu_pos]
        exact mul_le_mul_of_nonneg_right hμ_bound hu_pos.le
      have ht2 : ‖(((t ^ 2 / 2 : ℝ) * (1 - v * β_n / σ2_n)) : ℂ)‖ ≤ t ^ 2 * M_σ / (v * β_n) := by
        norm_cast
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
          show (1 : ℝ) - v * β_n / σ2_n = (σ2_n - v * β_n) / σ2_n by field_simp,
          abs_div, abs_of_pos hσ2_pos]
        calc (t ^ 2 / 2) * (|σ2_n - v * β_n| / σ2_n)
            ≤ (t ^ 2 / 2) * (M_σ / (v / 2 * β_n)) := by gcongr
          _ = t ^ 2 * M_σ / (v * β_n) := by ring
      have ht3 : ‖(β_n : ℂ) *
            (L z - (Complex.I * (m : ℂ) * (u : ℂ) - ((v : ℂ) * (u ^ 2 / 2 : ℝ))))‖ ≤
          β_n * (M_L * u ^ 3 / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ_pos]
        exact mul_le_mul_of_nonneg_left htay hβ_pos.le
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
    have hE2b : ‖Complex.exp a - Complex.exp b‖ ≤
        Real.exp (-(t ^ 2 / 8)) * (M_μ * u + (t ^ 2 * M_σ / (v * β_n)) +
          (β_n * (M_L * u ^ 3 / 2))) :=
      (norm_cexp_sub_cexp_le ha_re hb_re).trans
        (mul_le_mul_of_nonneg_left hdiff_ab (Real.exp_pos _).le)
    have htotal : ‖charFun ν_n t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
        Real.exp (-(t ^ 2 / 8)) * (2 * (C / r₁) / κ_n * u + (3 / r₁ + M_μ) * u +
          t ^ 2 * M_σ / (v * β_n) + β_n * (M_L * u ^ 3 / 2)) := by
      rw [show -((t : ℂ) ^ 2 / 2) = b from rfl, hsplit]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hE1 hE2a)) hE2b)).trans_eq (by ring)
    have hu_div : u / t = σ_n⁻¹ := by dsimp [u]; field_simp
    have hu3_div : β_n * (M_L * u ^ 3 / 2) / t ≤
        (M_L / (v * Real.sqrt (v / 2))) * (Real.sqrt β_n)⁻¹ * t ^ 2 := by
      rw [show β_n * (M_L * u ^ 3 / 2) / t = (β_n / σ2_n) * (M_L / 2) * σ_n⁻¹ * t ^ 2 by
        dsimp [u]; rw [← hσ_sq]; field_simp]
      have hβσ : β_n / σ2_n ≤ 2 / v := by rw [div_le_div_iff₀ hσ2_pos hv]; linarith
      calc (β_n / σ2_n) * (M_L / 2) * σ_n⁻¹ * t ^ 2
          ≤ (2 / v) * (M_L / 2) * ((Real.sqrt (v / 2))⁻¹ * (Real.sqrt β_n)⁻¹) * t ^ 2 := by gcongr
        _ = (M_L / (v * Real.sqrt (v / 2))) * (Real.sqrt β_n)⁻¹ * t ^ 2 := by ring
    have hterm1 : (2 * (C / r₁) / κ_n * u) / t ≤ B_κ * (κ_n)⁻¹ := by
      rw [show (2 * (C / r₁) / κ_n * u) / t = 2 * (C / r₁) * (u / t) * (κ_n)⁻¹ by ring, hu_div]
      dsimp [B_κ]; gcongr
    have hterm2 : ((3 / r₁ + M_μ) * u) / t ≤
        ((3 / r₁ + M_μ) / Real.sqrt (v / 2)) * (Real.sqrt β_n)⁻¹ := by
      calc ((3 / r₁ + M_μ) * u) / t = (3 / r₁ + M_μ) * σ_n⁻¹ := by rw [← hu_div]; ring
        _ ≤ (3 / r₁ + M_μ) * ((Real.sqrt (v / 2))⁻¹ * (Real.sqrt β_n)⁻¹) := by gcongr
        _ = ((3 / r₁ + M_μ) / Real.sqrt (v / 2)) * (Real.sqrt β_n)⁻¹ := by ring
    have hterm3 : (t ^ 2 * M_σ / (v * β_n)) / t ≤ (M_σ / v) * (Real.sqrt β_n)⁻¹ * |t| := by
      rw [abs_of_pos ht_pos, show (t ^ 2 * M_σ / (v * β_n)) / t = (M_σ / v) * (β_n)⁻¹ * t by
        field_simp]
      have hinv : (β_n)⁻¹ ≤ (Real.sqrt β_n)⁻¹ := inv_anti₀ hsqrt_β_pos hsqrt_le_β
      gcongr
    have hsum4 : 2 * (C / r₁) / κ_n * u / t + (3 / r₁ + M_μ) * u / t +
          (t ^ 2 * M_σ / (v * β_n)) / t + (β_n * (M_L * u ^ 3 / 2)) / t ≤
        (B_κ * (κ_n)⁻¹ + B_β * (Real.sqrt β_n)⁻¹) * (1 + |t| + t ^ 2) := by
      have h1 : (1 : ℝ) ≤ 1 + |t| + t ^ 2 := by linarith [abs_nonneg t, sq_nonneg t]
      have h2 : |t| ≤ 1 + |t| + t ^ 2 := by linarith [sq_nonneg t]
      have h3 : t ^ 2 ≤ 1 + |t| + t ^ 2 := by linarith [abs_nonneg t]
      have h_t1 := hterm1.trans (le_mul_of_one_le_right (by positivity) h1)
      have h_t2 := hterm2.trans (le_mul_of_one_le_right (by positivity) h1)
      have h_t3 := hterm3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h_t4 := hu3_div.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      dsimp only [B_β] at *; linarith
    have hdiv0 : ‖charFun ν_n t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t ≤
        Real.exp (-(t ^ 2 / 8)) * (2 * (C / r₁) / κ_n * u / t + (3 / r₁ + M_μ) * u / t +
          (t ^ 2 * M_σ / (v * β_n)) / t + (β_n * (M_L * u ^ 3 / 2)) / t) := by
      rw [div_le_iff₀ ht_pos]; exact htotal.trans_eq (by field_simp)
    calc ‖charFun ν_n t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t
        ≤ (B_κ * (κ_n)⁻¹ + B_β * (Real.sqrt β_n)⁻¹) *
            ((1 + |t| + t ^ 2) * Real.exp (-(t ^ 2 / 8))) :=
          (hdiv0.trans (mul_le_mul_of_nonneg_left hsum4 (Real.exp_pos _).le)).trans_eq (by ring)
      _ ≤ (B_κ * (κ_n)⁻¹ + B_β * (Real.sqrt β_n)⁻¹) * (256 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (exp_neg_sq_div_eight_le_inv t) (by positivity)
      _ = 256 * (B_κ * (κ_n)⁻¹ + B_β * (Real.sqrt β_n)⁻¹) * (1 + t ^ 2)⁻¹ := by ring
  let K : ℝ := 256 * (B_κ * (κ_n)⁻¹ + B_β * (Real.sqrt β_n)⁻¹)
  have hK0 : 0 ≤ K := by positivity
  have hdom : IntervalIntegrable (fun t : ℝ ↦ K * (1 + t ^ 2)⁻¹) volume 0 (c₀ * σ_n) :=
    (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity)).intervalIntegrable
      0 (c₀ * σ_n)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ ‖charFun ν_n t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t)
      volume 0 (c₀ * σ_n) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le] at hdom ⊢
    have hcf_cont : Continuous (fun t : ℝ ↦ charFun ν_n t) := by
      simp_rw [charFun_apply_real]
      refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) (by fun_prop)
        (fun t ↦ ae_of_all _ fun y ↦ ?_) (integrable_const 1) (ae_of_all _ fun y ↦ by fun_prop)
      rw [show (t : ℂ) * (y : ℂ) * Complex.I = Complex.I * ((t * y : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal]
    refine hdom.mono' (((hcf_cont.sub (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.pow 2).div_const 2).neg)).norm.measurable).div
        measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
    exact hpt t ht
  have hBE := ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_zero_one_le_interval ν_n hT_pos hint x
  have hint_le : (2 / Real.pi) * (∫ t in (0 : ℝ)..(c₀ * σ_n),
        ‖charFun ν_n t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t) ≤ K := by
    have hmono := intervalIntegral.integral_mono_on hT_pos.le hint hdom fun t ht ↦ by
      by_cases ht0 : t = 0
      · subst ht0; simp [hK0]
      · exact hpt t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    have heval : (∫ t in (0 : ℝ)..(c₀ * σ_n), K * (1 + t ^ 2)⁻¹) = K * Real.arctan (c₀ * σ_n) := by
      rw [intervalIntegral.integral_const_mul, show (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) =
          (fun t : ℝ ↦ ((1 : ℝ) + t ^ 2)⁻¹) by rfl, integral_inv_one_add_sq]
      simp
    rw [heval] at hmono
    have h1 := hmono.trans (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le hK0)
    calc (2 / Real.pi) * (∫ t in (0 : ℝ)..(c₀ * σ_n),
          ‖charFun ν_n t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t)
        ≤ (2 / Real.pi) * (K * (Real.pi / 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K := by field_simp
  have htail_le : 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (c₀ * σ_n)) ≤
      (24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * c₀ * Real.sqrt (v / 2))) *
        (Real.sqrt β_n)⁻¹ := by
    calc 24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * (c₀ * σ_n))
        = (24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * c₀)) * σ_n⁻¹ := by ring
      _ ≤ (24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * c₀)) *
            ((Real.sqrt (v / 2))⁻¹ * (Real.sqrt β_n)⁻¹) := by gcongr
      _ = _ := by ring
  have hsum_le : K + (24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * c₀ * Real.sqrt (v / 2))) *
        (Real.sqrt β_n)⁻¹ ≤ C_BE * ((κ_n)⁻¹ + (Real.sqrt β_n)⁻¹) := by
    have hB1 : B_κ ≤ max B_κ B_β := le_max_left _ _
    have hB2 : B_β ≤ max B_κ B_β := le_max_right _ _
    have h1 : B_κ * (κ_n)⁻¹ + B_β * (Real.sqrt β_n)⁻¹ ≤
        max B_κ B_β * ((κ_n)⁻¹ + (Real.sqrt β_n)⁻¹) := by
      calc _ ≤ max B_κ B_β * (κ_n)⁻¹ + max B_κ B_β * (Real.sqrt β_n)⁻¹ := by gcongr
        _ = _ := by ring
    have h2 : (24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * c₀ * Real.sqrt (v / 2))) *
          (Real.sqrt β_n)⁻¹ ≤
        (24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * c₀ * Real.sqrt (v / 2))) *
          ((κ_n)⁻¹ + (Real.sqrt β_n)⁻¹) := by
      gcongr; linarith [show 0 ≤ (κ_n)⁻¹ by positivity]
    have h3 : (0 : ℝ) ≤ (κ_n)⁻¹ + (Real.sqrt β_n)⁻¹ := by positivity
    dsimp only [K, C_BE]; linarith
  exact hBE.trans ((add_le_add hint_le htail_le).trans hsum_le)

/-- Uniform fixed-scale Hwang Quasi-Powers Theorem with quantitative Berry–Esseen CDF rate:
under analyticity on `Metric.ball 1 δ`, real derivatives of `L` at `1` with positive curvature
`v := (deriv (deriv L) 1 + deriv L 1).re > 0`, and uniform `O((κ n)⁻¹)` error on
`Metric.closedBall 1 δ`, the mean satisfies `O((κ n)⁻¹)` asymptotics, the variance satisfies
`O(1)` asymptotics, and the standardized CDF converges uniformly to `gaussianReal 0 1` at rate
`O((κ n)⁻¹ + (Real.sqrt (β n))⁻¹)`. -/
theorem hwang_quasiPower_rate {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)]
    {δ : ℝ} (hδ : 0 < δ) {A L : ℂ → ℂ}
    (hA_an : AnalyticOnNhd ℂ A (Metric.ball 1 δ))
    (hL_an : AnalyticOnNhd ℂ L (Metric.ball 1 δ))
    (hA1 : A 1 = 1) (hL1 : L 1 = 0)
    (hL_im₁ : (deriv L 1).im = 0) (hL_im₂ : (deriv (deriv L) 1).im = 0)
    (hv_pos : 0 < (deriv (deriv L) 1 + deriv L 1).re)
    {β κ : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (hκ : Tendsto κ atTop atTop)
    (hP_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (complexPgf (μ n)) (Metric.ball 1 δ))
    (h_err : ∃ C > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖complexPgf (μ n) z / (A z * Complex.exp ((β n : ℂ) * L z)) - 1‖ ≤ C / κ n) :
    (fun n ↦ (∫ k : ℕ, (k : ℝ) ∂(μ n)) -
        ((deriv L 1).re * β n + (deriv A 1).re)) =O[atTop] (fun n ↦ (κ n)⁻¹) ∧
      (fun n ↦ variance (Nat.cast : ℕ → ℝ) (μ n) -
        (deriv (deriv L) 1 + deriv L 1).re * β n) =O[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∃ C_BE > 0, ∀ᶠ n in atTop, ∀ x : ℝ,
        |ProbabilityTheory.cdf ((μ n).map (fun k : ℕ ↦
            ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂(μ n)) /
              Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n)))) x -
          ProbabilityTheory.cdf (gaussianReal 0 1) x| ≤
          C_BE * ((κ n)⁻¹ + (Real.sqrt (β n))⁻¹) := by
  obtain ⟨C, hC_pos, h_err_ev⟩ := h_err
  let m : ℝ := (deriv L 1).re
  let v : ℝ := (deriv (deriv L) 1 + deriv L 1).re
  let a₁ : ℝ := (deriv A 1).re
  let a₂ : ℝ := (deriv (deriv A) 1 + deriv A 1 - deriv A 1 ^ 2).re
  have hA_nhds : ∀ᶠ z in 𝓝 (1 : ℂ), A z ≠ 0 ∧ ‖A z‖ ≤ 2 := by
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖A z - 1‖ < 1 :=
      ((hA_an 1 (Metric.mem_ball_self hδ)).continuousAt.sub
        continuousAt_const).norm.eventually_lt_const (by simp [hA1])
    filter_upwards [h1] with z hz
    refine ⟨fun h0 ↦ by simp [h0] at hz, ?_⟩
    calc ‖A z‖ = ‖(A z - 1) + 1‖ := by ring_nf
      _ ≤ ‖A z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [hz.le, norm_one (α := ℂ)]
  obtain ⟨s, hs_pos, hs_ball⟩ := Metric.eventually_nhds_iff.mp hA_nhds
  let r₀ : ℝ := min δ s
  have hr₀ : 0 < r₀ := lt_min hδ hs_pos
  let r₁ : ℝ := r₀ / 3
  have hr₁ : 0 < r₁ := by positivity
  have h2r₁ : 2 * r₁ < r₀ := by dsimp [r₁]; linarith
  have h2r₁_δ : 2 * r₁ ≤ δ := by dsimp [r₁, r₀]; linarith [min_le_left δ s]
  let G : ℕ → ℂ → ℂ := fun n z ↦ A z * Complex.exp ((β n : ℂ) * L z)
  let R : ℕ → ℂ → ℂ := fun n z ↦ complexPgf (μ n) z / G n z - 1
  have hA_ball : ∀ z ∈ Metric.ball (1 : ℂ) r₀, A z ≠ 0 := fun z hz ↦
    (hs_ball ((Metric.mem_ball.mp hz).trans_le (min_le_right δ s))).1
  have hA_norm2 : ∀ z ∈ Metric.closedBall (1 : ℂ) (2 * r₁), ‖A z‖ ≤ 2 := fun z hz ↦
    (hs_ball ((Metric.mem_closedBall.mp hz).trans_lt (h2r₁.trans_le (min_le_right δ s)))).2
  have hG_an : ∀ n, AnalyticOnNhd ℂ (G n) (Metric.ball 1 r₀) := fun n ↦
    (hA_an.mono (Metric.ball_subset_ball (min_le_left δ s))).mul
      (AnalyticOnNhd.cexp (analyticOnNhd_const.mul
        (hL_an.mono (Metric.ball_subset_ball (min_le_left δ s)))))
  have hG_ne : ∀ n, ∀ z ∈ Metric.ball (1 : ℂ) r₀, G n z ≠ 0 := fun n z hz ↦
    mul_ne_zero (hA_ball z hz) (Complex.exp_ne_zero _)
  have hR_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (R n) (Metric.ball 1 r₀) :=
    hP_an.mono fun n hPn ↦
      ((hPn.mono (Metric.ball_subset_ball (min_le_left δ s))).div (hG_an n)
        (hG_ne n)).sub analyticOnNhd_const
  have hR1 : ∀ n, R n 1 = 0 := fun n ↦ by simp [R, G, hA1, hL1]
  have hG1 : ∀ n, G n 1 = 1 := fun n ↦ by simp [G, hA1, hL1]
  have hPG_nhds : ∀ n, complexPgf (μ n) =ᶠ[𝓝 1] fun z ↦ G n z * (1 + R n z) := fun n ↦ by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr₀] with z hz
    have hGz := hG_ne n z hz
    dsimp only [R]; field_simp; ring
  have hR_bounds : ∀ᶠ n in atTop,
      ‖deriv (R n) 1‖ ≤ (C / r₁) / κ n ∧
      ‖deriv (deriv (R n)) 1‖ ≤ (2 * C / r₁ ^ 2) / κ n ∧
      (∀ z ∈ Metric.closedBall (1 : ℂ) r₁, ‖R n z‖ ≤ ((C / r₁) / κ n) * ‖z - 1‖) := by
    filter_upwards [hR_an, h_err_ev] with n hRn h_en
    have hC_ball : ∀ z ∈ Metric.closedBall (1 : ℂ) (2 * r₁), ‖R n z‖ ≤ C / κ n := fun z hz ↦
      h_en z (Metric.closedBall_subset_closedBall h2r₁_δ hz)
    have hder := norm_deriv_le_on_closedBall hr₁ h2r₁ hRn hC_ball
    exact ⟨by simpa only [div_right_comm] using hder.1 1 (Metric.mem_closedBall_self hr₁.le),
      by simpa only [mul_div_assoc, div_right_comm] using hder.2,
      fun z hz ↦ by
        simpa only [div_right_comm] using norm_sub_zero_le_linear hr₁ h2r₁ hRn (hR1 n) hC_ball hz⟩
  have hmom_ev : ∀ᶠ n in atTop,
      |(∫ k : ℕ, (k : ℝ) ∂(μ n)) - (m * β n + a₁)| ≤ (C / r₁) * |(κ n)⁻¹| ∧
      |variance (Nat.cast : ℕ → ℝ) (μ n) - v * β n| ≤ |a₂| + 1 := by
    have hκ_large : ∀ᶠ n in atTop,
        (2 * C / r₁ ^ 2 + C / r₁ + (C / r₁) ^ 2 / κ n) / κ n ≤ 1 := by
      filter_upwards [hκ.eventually_ge_atTop 1,
        hκ.eventually_ge_atTop (2 * C / r₁ ^ 2 + C / r₁ + (C / r₁) ^ 2)] with n h1 h2
      rw [div_le_one (by positivity)]; linarith [div_le_self (sq_nonneg (C / r₁)) h1]
    filter_upwards [hP_an, hR_an, hR_bounds, hκ.eventually_gt_atTop 0, hκ_large] with
        n hPn hRn ⟨hRd1, hRd2, _⟩ hκ0 hκ_small
    have hP1 := hPn 1 (Metric.mem_ball_self hδ)
    have ⟨_, hmean_eq, _⟩ := deriv_complexPgf_one hP1
    have ⟨_, hvar_eq, _⟩ := deriv_deriv_complexPgf_one hP1
    have ⟨hPG1, hPG2⟩ := quasiPower_prod_deriv_one (hPG_nhds n)
      (hG_an n 1 (Metric.mem_ball_self hr₀)) (hRn 1 (Metric.mem_ball_self hr₀)) (hG1 n) (hR1 n)
    have ⟨hGL1, hGL2⟩ := quasiPower_exp_deriv_one (β n : ℂ)
      (hA_an 1 (Metric.mem_ball_self hδ)) (hL_an 1 (Metric.mem_ball_self hδ)) hA1 hL1
    have hm_re : (deriv (G n) 1).re = m * β n + a₁ := by
      rw [hGL1, Complex.add_re, Complex.re_ofReal_mul]; dsimp [m, a₁]; ring
    have hv_re : (deriv (deriv (G n)) 1 + deriv (G n) 1 - deriv (G n) 1 ^ 2).re =
        v * β n + a₂ := by
      rw [hGL2, Complex.add_re, Complex.re_ofReal_mul]; dsimp [v, a₂]; ring
    refine ⟨?_, ?_⟩
    · rw [hmean_eq, hPG1, Complex.add_re, hm_re, add_sub_cancel_left]
      calc |(deriv (R n) 1).re| ≤ ‖deriv (R n) 1‖ := Complex.abs_re_le_norm _
        _ ≤ (C / r₁) / κ n := hRd1
        _ = (C / r₁) * |(κ n)⁻¹| := by rw [div_eq_mul_inv, abs_of_pos (inv_pos.mpr hκ0)]
    · rw [hvar_eq, hPG2, Complex.add_re, hv_re]
      have herr_norm : |(deriv (deriv (R n)) 1 + deriv (R n) 1 - deriv (R n) 1 ^ 2).re| ≤ 1 := by
        calc |(deriv (deriv (R n)) 1 + deriv (R n) 1 - deriv (R n) 1 ^ 2).re|
            ≤ ‖deriv (deriv (R n)) 1 + deriv (R n) 1 - deriv (R n) 1 ^ 2‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ‖deriv (deriv (R n)) 1‖ + ‖deriv (R n) 1‖ + ‖deriv (R n) 1‖ ^ 2 := by
              have h1 := norm_sub_le (deriv (deriv (R n)) 1 + deriv (R n) 1) (deriv (R n) 1 ^ 2)
              have h2 := norm_add_le (deriv (deriv (R n)) 1) (deriv (R n) 1)
              rw [norm_pow] at h1; linarith
          _ ≤ (2 * C / r₁ ^ 2) / κ n + (C / r₁) / κ n + ((C / r₁) / κ n) ^ 2 := by gcongr
          _ = (2 * C / r₁ ^ 2 + C / r₁ + (C / r₁) ^ 2 / κ n) / κ n := by ring
          _ ≤ 1 := hκ_small
      calc |v * β n + a₂ + (deriv (deriv (R n)) 1 + deriv (R n) 1 -
              deriv (R n) 1 ^ 2).re - v * β n|
          = |a₂ + (deriv (deriv (R n)) 1 + deriv (R n) 1 - deriv (R n) 1 ^ 2).re| := by ring_nf
        _ ≤ |a₂| + |(deriv (deriv (R n)) 1 + deriv (R n) 1 - deriv (R n) 1 ^ 2).re| :=
            abs_add_le _ _
        _ ≤ |a₂| + 1 := by linarith
  refine ⟨IsBigO.of_bound (C / r₁)
      (hmom_ev.mono fun n hn ↦ by simpa [Real.norm_eq_abs] using hn.1),
    IsBigO.of_bound (|a₂| + 1)
      (hmom_ev.mono fun n hn ↦ by simpa [Real.norm_eq_abs, v] using hn.2), ?_⟩
  let g : ℝ → ℂ := fun u ↦ L (Complex.exp (Complex.I * (u : ℂ)))
  have hr₁_δ : r₁ < δ := by dsimp [r₁, r₀]; linarith [min_le_left δ s]
  have hg_c3 : ∀ u ∈ Set.Icc (-r₁) r₁, ContDiffAt ℝ 3 g u := fun u hu ↦
    (analyticAt_comp_cexp_I_mul hL_an ((abs_le.mpr hu).trans_lt hr₁_δ)).contDiffAt
  have hcont_sum : ContinuousOn (fun u : ℝ ↦
      ‖deriv L (Complex.exp (Complex.I * (u : ℂ)))‖ +
        3 * ‖deriv (deriv L) (Complex.exp (Complex.I * (u : ℂ)))‖ +
        ‖deriv (deriv (deriv L)) (Complex.exp (Complex.I * (u : ℂ)))‖) (Set.Icc (-r₁) r₁) := by
    have hcexp_cont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ))) := by fun_prop
    have hmaps : Set.MapsTo (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
        (Set.Icc (-r₁) r₁) (Metric.ball 1 δ) := fun u hu ↦
      Metric.mem_ball.mpr (by
        simpa only [dist_eq_norm] using
          (norm_cexp_I_mul_sub_one_le u).trans_lt ((abs_le.mpr hu).trans_lt hr₁_δ))
    exact (((hL_an.deriv.continuousOn.comp hcexp_cont.continuousOn hmaps).norm).add
      (continuousOn_const.mul ((hL_an.deriv.deriv.continuousOn.comp hcexp_cont.continuousOn
        hmaps).norm))).add
      ((hL_an.deriv.deriv.deriv.continuousOn.comp hcexp_cont.continuousOn hmaps).norm)
  obtain ⟨M_L, hM_L⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_sum
  let M_L' : ℝ := max M_L 0
  have hM_L' : ∀ u ∈ Set.Icc (-r₁) r₁, ‖iteratedDeriv 3 g u‖ ≤ M_L' := fun u hu ↦ by
    have h3 := (deriv_comp_cexp_I_mul hr₁_δ hL_an (abs_le.mpr hu)).2.2
    have hiter3 : iteratedDeriv 3 L (Complex.exp (Complex.I * (u : ℂ))) =
        deriv (deriv (deriv L)) (Complex.exp (Complex.I * (u : ℂ))) := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hnorm_e : ∀ k : ℕ, ‖Complex.exp (Complex.I * (u : ℂ)) ^ k‖ = 1 := fun k ↦ by
      rw [norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow]
    have hle1 : ‖iteratedDeriv 3 g u‖ ≤ ‖deriv L (Complex.exp (Complex.I * (u : ℂ)))‖ +
        3 * ‖deriv (deriv L) (Complex.exp (Complex.I * (u : ℂ)))‖ +
        ‖deriv (deriv (deriv L)) (Complex.exp (Complex.I * (u : ℂ)))‖ := by
      rw [show iteratedDeriv 3 g u = _ from h3, hiter3]
      calc ‖_ - _ - _‖ ≤ ‖_ - _‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ _ := by
          simp only [norm_mul, norm_neg, Complex.norm_I, norm_ofNat, one_mul,
            Complex.norm_exp_I_mul_ofReal, hnorm_e 2, hnorm_e 3, mul_one]; rfl
    exact hle1.trans ((le_abs_self _).trans ((hM_L u hu).trans (le_max_left _ _)))
  have hg0 : g 0 = 0 := by simp [g, hL1]
  have hg1 : deriv g 0 = Complex.I * (m : ℂ) := by
    have hdc := (deriv_comp_cexp_I_mul hr₁_δ hL_an (u := 0) (by simpa using hr₁.le)).1
    have hL1C : deriv L 1 = (m : ℂ) := Complex.ext rfl hL_im₁
    simpa [g, hL1C] using hdc
  have hg2 : deriv (deriv g) 0 = -(v : ℂ) := by
    have hdc := (deriv_comp_cexp_I_mul hr₁_δ hL_an (u := 0) (by simpa using hr₁.le)).2.1
    have hvC : deriv L 1 + deriv (deriv L) 1 = (v : ℂ) :=
      Complex.ext (by simp [v]; ring) (by simp [hL_im₁, hL_im₂])
    simpa [g, ← neg_add', hvC] using hdc
  have hL_tay : ∀ u ∈ Set.Icc (-r₁) r₁,
      ‖L (Complex.exp (Complex.I * (u : ℂ))) -
        (Complex.I * (m : ℂ) * (u : ℂ) - ((v : ℂ) * (u ^ 2 / 2 : ℝ)))‖ ≤ M_L' * |u| ^ 3 / 2 :=
    fun u hu ↦ by
      convert norm_sub_taylor2_bound hr₁ hg_c3 hM_L' hu using 2
      rw [hg0, hg1, hg2]; push_cast; ring
  have hA_sub : ∀ z ∈ Metric.closedBall (1 : ℂ) r₁, ‖A z - 1‖ ≤ (3 / r₁) * ‖z - 1‖ := fun z hz ↦
    norm_sub_zero_le_linear hr₁ h2r₁
      ((hA_an.mono (Metric.ball_subset_ball (min_le_left δ s))).sub analyticOnNhd_const)
      (by simp [hA1]) (fun w hw ↦
        (norm_sub_le _ _).trans (by linarith [hA_norm2 w hw, norm_one (α := ℂ)])) hz
  let c₀ : ℝ := min r₁ (v / (2 * (M_L' + 1)))
  have hc₀_pos : 0 < c₀ := lt_min hr₁ (by positivity)
  have hc₀_ML : M_L' * c₀ / 2 ≤ v / 4 := by
    have hc1 : c₀ ≤ v / (2 * (M_L' + 1)) := min_le_right _ _
    have hpos_m : 0 ≤ M_L' := le_max_right _ _
    calc M_L' * c₀ / 2 ≤ M_L' * (v / (2 * (M_L' + 1))) / 2 := by gcongr
      _ = (M_L' / (M_L' + 1)) * (v / 4) := by field_simp; ring
      _ ≤ 1 * (v / 4) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = v / 4 := one_mul _
  let M_σ : ℝ := |a₂| + 1
  let M_μ : ℝ := |a₁| + C / r₁
  let B_κ : ℝ := 2 * (C / r₁) * c₀
  let B_β : ℝ := (3 / r₁ + M_μ) / Real.sqrt (v / 2) +
    M_σ / v + M_L' / (v * Real.sqrt (v / 2))
  let C_BE : ℝ := 256 * max B_κ B_β +
    24 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.pi * c₀ * Real.sqrt (v / 2)) + 1
  refine ⟨C_BE, by positivity, ?_⟩
  have hβ_big : ∀ᶠ n in atTop,
      max (max (1 : ℝ) (2 * M_σ / v)) (1 / (c₀ ^ 2 * (v / 2))) ≤ β n :=
    hβ.eventually_ge_atTop _
  filter_upwards [hR_bounds, hmom_ev, hβ_big, hκ.eventually_ge_atTop 1] with
      n ⟨_, _, hR_lin⟩ ⟨hμ_err, hσ_err⟩ hβ_n hκ_n
  have hv0 : v ≠ 0 := hv_pos.ne'
  have hMσ_le : M_σ ≤ v / 2 * β n := by
    have h2Mσ : 2 * M_σ / v ≤ β n := (le_max_right _ _).trans ((le_max_left _ _).trans hβ_n)
    calc M_σ = (v / 2) * (2 * M_σ / v) := by field_simp
      _ ≤ (v / 2) * β n := by gcongr
  have hv_half : v / 2 * β n ≤ variance (Nat.cast : ℕ → ℝ) (μ n) := by
    linarith [(abs_sub_le_iff.mp hσ_err).2]
  have hσ_ge : 1 ≤ c₀ * Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n)) := by
    have h1 : 1 ≤ c₀ ^ 2 * (v / 2 * β n) := by
      have hbd : 1 / (c₀ ^ 2 * (v / 2)) ≤ β n := (le_max_right _ _).trans hβ_n
      calc (1 : ℝ) = c₀ ^ 2 * (v / 2) * (1 / (c₀ ^ 2 * (v / 2))) := by field_simp
        _ ≤ c₀ ^ 2 * (v / 2) * β n := by gcongr
        _ = c₀ ^ 2 * (v / 2 * β n) := by ring
    have h2 : 1 ≤ (c₀ * Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _)]; nlinarith
    have h0 : 0 ≤ c₀ * Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n)) := by positivity
    nlinarith
  have hμ_bound : |∫ k : ℕ, (k : ℝ) ∂(μ n) - m * β n| ≤ M_μ := by
    have hκinv : |(κ n)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (by positivity))]; exact inv_le_one_of_one_le₀ hκ_n
    calc |∫ k : ℕ, (k : ℝ) ∂(μ n) - m * β n|
        = |(∫ k : ℕ, (k : ℝ) ∂(μ n) - (m * β n + a₁)) + a₁| := by ring_nf
      _ ≤ |∫ k : ℕ, (k : ℝ) ∂(μ n) - (m * β n + a₁)| + |a₁| := abs_add_le _ _
      _ ≤ (C / r₁) * 1 + |a₁| := by nlinarith [show 0 ≤ C / r₁ by positivity]
      _ = M_μ := by ring
  have hP_eq : ∀ z ∈ Metric.closedBall (1 : ℂ) r₁,
      complexPgf (μ n) z = A z * Complex.exp ((β n : ℂ) * L z) * (1 + R n z) ∧
        ‖R n z‖ ≤ (C / r₁) / κ n * ‖z - 1‖ := fun z hz ↦ by
    have hGz := hG_ne n z (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hz).trans_lt (by dsimp [r₁]; linarith)))
    exact ⟨by dsimp only [R, G]; rw [add_sub_cancel, mul_div_cancel₀ _ hGz], hR_lin z hz⟩
  exact hwang_esseen_rate_step hr₁ hc₀_pos (min_le_left _ _) hv_pos (le_max_right _ _) hc₀_ML
    hκ_n ((le_max_left _ _).trans ((le_max_left _ _).trans hβ_n))
    (fun z hz ↦ hA_norm2 z (Metric.closedBall_subset_closedBall (by linarith) hz))
    hA_sub hL_tay hP_eq hμ_bound hσ_err hMσ_le hσ_ge hC_pos.le (by positivity) (by positivity)

/-- Mean asymptotic equivalence `∫ k, k ∂(μ n) ~ m * β n` when `m ≠ 0`, deduced from
`hwang_quasiPower_rate`. -/
theorem hwang_quasiPower_mean_isEquivalent {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)]
    {δ : ℝ} (hδ : 0 < δ) {A L : ℂ → ℂ}
    (hA_an : AnalyticOnNhd ℂ A (Metric.ball 1 δ))
    (hL_an : AnalyticOnNhd ℂ L (Metric.ball 1 δ))
    (hA1 : A 1 = 1) (hL1 : L 1 = 0)
    (hL_im₁ : (deriv L 1).im = 0) (hL_im₂ : (deriv (deriv L) 1).im = 0)
    (hv_pos : 0 < (deriv (deriv L) 1 + deriv L 1).re)
    (hm_ne : (deriv L 1).re ≠ 0)
    {β κ : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (hκ : Tendsto κ atTop atTop)
    (hP_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (complexPgf (μ n)) (Metric.ball 1 δ))
    (h_err : ∃ C > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖complexPgf (μ n) z / (A z * Complex.exp ((β n : ℂ) * L z)) - 1‖ ≤ C / κ n) :
    (fun n ↦ ∫ k : ℕ, (k : ℝ) ∂(μ n)) ~[atTop] fun n ↦ (deriv L 1).re * β n := by
  have hmean_O := (hwang_quasiPower_rate hδ hA_an hL_an hA1 hL1 hL_im₁ hL_im₂ hv_pos hβ hκ
    hP_an h_err).1
  have hβ_mul : Tendsto (fun n ↦ ‖(deriv L 1).re * β n‖) atTop atTop := by
    simpa [Real.norm_eq_abs, abs_mul] using
      (tendsto_abs_atTop_atTop.comp hβ).const_mul_atTop (abs_pos.mpr hm_ne)
  have h_little_κ : (fun n ↦ (κ n)⁻¹) =o[atTop] fun n ↦ (deriv L 1).re * β n :=
    ((isLittleO_one_iff ℝ).mpr (tendsto_inv_atTop_zero.comp hκ)).trans
      (isLittleO_const_left.mpr (Or.inr hβ_mul))
  have h_little_a : (fun _ : ℕ ↦ (deriv A 1).re) =o[atTop] fun n ↦ (deriv L 1).re * β n :=
    isLittleO_const_left.mpr (Or.inr hβ_mul)
  have h_diff : (fun n ↦ (∫ k : ℕ, (k : ℝ) ∂(μ n)) - (deriv L 1).re * β n) =o[atTop]
      fun n ↦ (deriv L 1).re * β n := by
    have h1 := hmean_O.trans_isLittleO h_little_κ
    simpa [sub_eq_add_neg, add_assoc] using h1.add h_little_a
  exact IsLittleO.isEquivalent h_diff

/-- Variance asymptotic equivalence `variance Nat.cast (μ n) ~ v * β n`, deduced from
`hwang_quasiPower_rate`. -/
theorem hwang_quasiPower_variance_isEquivalent {μ : ℕ → Measure ℕ}
    [∀ n, IsProbabilityMeasure (μ n)]
    {δ : ℝ} (hδ : 0 < δ) {A L : ℂ → ℂ}
    (hA_an : AnalyticOnNhd ℂ A (Metric.ball 1 δ))
    (hL_an : AnalyticOnNhd ℂ L (Metric.ball 1 δ))
    (hA1 : A 1 = 1) (hL1 : L 1 = 0)
    (hL_im₁ : (deriv L 1).im = 0) (hL_im₂ : (deriv (deriv L) 1).im = 0)
    (hv_pos : 0 < (deriv (deriv L) 1 + deriv L 1).re)
    {β κ : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (hκ : Tendsto κ atTop atTop)
    (hP_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (complexPgf (μ n)) (Metric.ball 1 δ))
    (h_err : ∃ C > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖complexPgf (μ n) z / (A z * Complex.exp ((β n : ℂ) * L z)) - 1‖ ≤ C / κ n) :
    (fun n ↦ variance (Nat.cast : ℕ → ℝ) (μ n)) ~[atTop]
      fun n ↦ (deriv (deriv L) 1 + deriv L 1).re * β n := by
  have hvar_O := (hwang_quasiPower_rate hδ hA_an hL_an hA1 hL1 hL_im₁ hL_im₂ hv_pos hβ hκ
    hP_an h_err).2.1
  have hβ_mul : Tendsto (fun n ↦ ‖(deriv (deriv L) 1 + deriv L 1).re * β n‖) atTop atTop := by
    simpa [Real.norm_eq_abs, abs_mul] using
      (tendsto_abs_atTop_atTop.comp hβ).const_mul_atTop (abs_pos.mpr hv_pos.ne')
  exact IsLittleO.isEquivalent
    (hvar_O.trans_isLittleO (isLittleO_const_left.mpr (Or.inr hβ_mul)))

/-- Uniform fixed-scale Hwang Quasi-Powers Central Limit Theorem: convergence in distribution
of the standardized random variables to `gaussianReal 0 1`. -/
theorem hwang_quasiPower_clt {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)]
    {δ : ℝ} (hδ : 0 < δ) {A L : ℂ → ℂ}
    (hA_an : AnalyticOnNhd ℂ A (Metric.ball 1 δ))
    (hL_an : AnalyticOnNhd ℂ L (Metric.ball 1 δ))
    (hA1 : A 1 = 1) (hL1 : L 1 = 0)
    (hL_im₁ : (deriv L 1).im = 0) (hL_im₂ : (deriv (deriv L) 1).im = 0)
    (hv_pos : 0 < (deriv (deriv L) 1 + deriv L 1).re)
    {β κ : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (hκ : Tendsto κ atTop atTop)
    (hP_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (complexPgf (μ n)) (Metric.ball 1 δ))
    (h_err : ∃ C > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) δ,
      ‖complexPgf (μ n) z / (A z * Complex.exp ((β n : ℂ) * L z)) - 1‖ ≤ C / κ n) :
    TendstoInDistribution
      (fun n (k : ℕ) ↦ ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂(μ n)) /
        Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n)))
      atTop id μ (gaussianReal 0 1) := by
  obtain ⟨C_BE, _, h_cdf⟩ := (hwang_quasiPower_rate hδ hA_an hL_an hA1 hL1 hL_im₁ hL_im₂
    hv_pos hβ hκ hP_an h_err).2.2
  refine TendstoInDistribution.of_tendsto_cdf
    (fun _ ↦ Measurable.aemeasurable .of_discrete) measurable_id.aemeasurable fun x ↦ ?_
  have hrhs : Tendsto (fun n ↦ C_BE * ((κ n)⁻¹ + (Real.sqrt (β n))⁻¹)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hκ).add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hβ))).const_mul C_BE
  rw [Measure.map_id]
  have hnorm : Tendsto (fun n ↦ ‖(ProbabilityTheory.cdf ((μ n).map (fun k : ℕ ↦
      ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂(μ n)) /
        Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n)))) x : ℝ) -
      ProbabilityTheory.cdf (gaussianReal 0 1) x‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (h_cdf.mono fun n hn ↦ by simpa only [Real.norm_eq_abs] using hn x)
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)

/-! ### Non-vacuity witness on `binomial n ⟨1 / 2, _⟩` -/

/-- Non-vacuity witness: applying `hwang_quasiPower_rate` to
`ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩` establishes `O(n⁻¹)` mean asymptotics,
`O(1)` variance asymptotics, and `O((√n)⁻¹)` uniform Berry–Esseen CDF convergence to
`gaussianReal 0 1`. -/
theorem binomial_half_quasiPower_rate :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let μ : ℕ → Measure ℕ := fun n ↦ ProbabilityTheory.binomial n p
    (fun n ↦ (∫ k : ℕ, (k : ℝ) ∂(μ n)) - (n : ℝ) / 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
      (fun n ↦ variance (Nat.cast : ℕ → ℝ) (μ n) - (n : ℝ) / 4) =O[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∃ C_BE > 0, ∀ᶠ n in atTop, ∀ x : ℝ,
        |ProbabilityTheory.cdf ((μ n).map (fun k : ℕ ↦
            ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂(μ n)) /
              Real.sqrt (variance (Nat.cast : ℕ → ℝ) (μ n)))) x -
          ProbabilityTheory.cdf (gaussianReal 0 1) x| ≤
          C_BE * ((n : ℝ)⁻¹ + (Real.sqrt (n : ℝ))⁻¹) := by
  intro p μ
  have hP_eq : ∀ n : ℕ, ∀ z : ℂ, complexPgf (μ n) z = ((1 + z) / 2) ^ n := fun n z ↦ by
    rw [complexPgf_binomial]
    have hp : (p : ℂ) = 1 / 2 := by simp [p]
    rw [hp]; congr 1; ring
  let A : ℂ → ℂ := fun _ ↦ 1
  let L : ℂ → ℂ := fun z ↦ Complex.log ((1 + z) / 2)
  have hL_slit : ∀ z ∈ Metric.ball (1 : ℂ) (1 / 2), (1 + z) / 2 ∈ Complex.slitPlane := fun z hz ↦ by
    rw [show (1 + z) / 2 = 1 + (z - 1) / 2 by ring]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [norm_div, Complex.norm_ofNat]; linarith
  have hL_an : AnalyticOnNhd ℂ L (Metric.ball 1 (1 / 2)) := fun z hz ↦
    (analyticAt_clog (hL_slit z hz)).fun_comp_of_eq
      ((analyticAt_const.add analyticAt_id).div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)) rfl
  have hL_d1 : deriv L 1 = 1 / 2 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (1 + z) / 2) (1 / 2) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).const_add 1).div_const 2
    simpa [L, Function.comp_def] using
      ((Complex.hasDerivAt_log (by norm_num : (1 + (1 : ℂ)) / 2 ∈ Complex.slitPlane)).comp
        1 hlin).deriv
  have hL_d2 : deriv (deriv L) 1 = -1 / 4 := by
    have hev : deriv L =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (1 + z)⁻¹ := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      have hlin : HasDerivAt (fun w : ℂ ↦ (1 + w) / 2) (1 / 2) z := by
        simpa using ((hasDerivAt_id z).const_add 1).div_const 2
      have hsl := hL_slit z hz
      have hdL : deriv L z = ((1 + z) / 2)⁻¹ * (1 / 2) := by
        simpa [L, Function.comp_def] using ((Complex.hasDerivAt_log hsl).comp z hlin).deriv
      have hz0 : 1 + z ≠ 0 := fun h0 ↦ Complex.slitPlane_ne_zero hsl (by simp [h0])
      rw [hdL]; field_simp
    have hinv : HasDerivAt (fun z : ℂ ↦ (1 + z)⁻¹) (-((1 + (1 : ℂ)) ^ 2)⁻¹) 1 := by
      simpa [Function.comp_def] using
        (hasDerivAt_inv (by norm_num : (1 + (1 : ℂ)) ≠ 0)).comp 1
          ((hasDerivAt_id (1 : ℂ)).const_add 1)
    rw [hev.deriv_eq, hinv.deriv]; norm_num
  have hP_an : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (complexPgf (μ n)) (Metric.ball 1 (1 / 2)) :=
    Eventually.of_forall fun n ↦ (analyticOnNhd_complexPgf_of_finite_support ⟨n, fun k hk ↦ by
      rw [ProbabilityTheory.binomial_real_singleton, Nat.choose_eq_zero_of_lt hk]; simp⟩).mono
        (Set.subset_univ _)
  have h_err : ∃ C > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2),
      ‖complexPgf (μ n) z / (A z * Complex.exp ((n : ℂ) * L z)) - 1‖ ≤ C / (n : ℝ) := by
    refine ⟨1, zero_lt_one, eventually_atTop.mpr ⟨1, fun n _ z hz ↦ ?_⟩⟩
    have hz_ne : (1 + z) / 2 ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hz_eq : z = -1 := by linear_combination 2 * h0
      rw [hz_eq] at hz; norm_num at hz
    rw [hP_eq n z, exp_natCast_mul, Complex.exp_log hz_ne]
    simp [A, div_self (pow_ne_zero n hz_ne)]
  have hr := hwang_quasiPower_rate (by norm_num : (0 : ℝ) < 1 / 2) analyticOnNhd_const hL_an rfl
    (by norm_num [L]) (by rw [hL_d1]; norm_num) (by rw [hL_d2]; norm_num)
    (by rw [hL_d1, hL_d2]; norm_num) tendsto_natCast_atTop_atTop tendsto_natCast_atTop_atTop
    hP_an h_err
  have hm_eq : (deriv L 1).re = 1 / 2 := by rw [hL_d1]; norm_num
  have hv_eq : (deriv (deriv L) 1 + deriv L 1).re = 1 / 4 := by rw [hL_d1, hL_d2]; norm_num
  have ha1_eq : (deriv A 1).re = 0 := by simp [A]
  exact ⟨by simpa [hm_eq, ha1_eq, div_eq_mul_inv, mul_comm] using hr.1,
    by simpa [hv_eq, div_eq_mul_inv, mul_comm] using hr.2.1, hr.2.2⟩

end Combinatorics.Analytic
