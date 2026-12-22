module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.OrnsteinUhlenbeck
public import Mathlib.Probability.Process.Kolmogorov
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.BoundedBelow

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Modal Stochastic Heat Equations, Dimension Thresholds, and Temporal Regularity

This module formalizes spectral trace regularity, Weyl spatial-dimension thresholds under
cylindrical space-time white noise, exact one-dimensional Sturm–Liouville Dirichlet traces, and
Gaussian hypercontractive Kolmogorov temporal regularity exponents for diagonalizable linear
stochastic heat and fractional parabolic equations:

1. **Modal stochastic heat variances and fractional spectral noise sums**: finite-horizon modal
   variances $v_k(t) = q_k \frac{1 - e^{-2\lambda_k t}}{2\lambda_k}$, stationary modal variances
   $v_k(\infty) = \frac{q_k}{2\lambda_k}$, the temporal Hölder constant
   $C_\theta = \frac{1 + 2^\theta}{2}$, and the extended-real fractional spectral noise sum
   $\mathcal{S}_\theta(\lambda, q) = \sum_{k=0}^\infty q_k \lambda_k^{\theta - 1} \in [0, \infty]$.
2. **Equivalence of finite-horizon and stationary trace regularity and diagonal $\ell^2$ bridge**:
   uniform two-sided comparison $(1 - e^{-2\lambda_* t}) v_k(\infty) \le v_k(t) \le v_k(\infty)$
   under $\lambda_k \ge \lambda_* > 0$, equivalence of finite-horizon and stationary trace
   summability for every $t > 0$, and coordinatewise identification of the infinite-dimensional
   Ornstein–Uhlenbeck covariance operators $Q_t$ and $Q_\infty$ on $\ell^2(\mathbb{N}, \mathbb{R})$.
3. **Sharp Weyl spatial-dimension threshold and Sturm–Liouville Dirichlet trace**: under cylindrical
   white noise ($q_k = 1$) and Weyl power-law bounds
   $c_1 (k + 1)^{2\alpha / d} \le \lambda_k \le c_2 (k + 1)^{2\alpha / d}$, modal trace summability
   holds if and only if $d < 2\alpha$; for the second-order stochastic heat equation ($\alpha = 1$),
   summability holds if and only if $d = 1$ (with exact stationary Dirichlet trace $\ell^2 / 12$ on
   $(0, \ell)$) and fails for every $d \ge 2$.
4. **Fractional temporal increment bounds and Gaussian Kolmogorov continuity**: exponential
   interpolation inequalities $1 - e^{-x} \le x^\theta$ and $1 - e^{-2x} \le 2^\theta x^\theta$
   for $\theta \in (0, 1]$, modal increment variance bounds controlled by
   $C_\theta (t - s)^\theta \sum_k q_k \lambda_k^{\theta - 1}$, even-moment hypercontractivity and
   `ProbabilityTheory.IsKolmogorovProcess` with exponents $(2m, m\theta)$ for linear observables of
   Hilbert-space processes with centered Gaussian increments, and the sharp $\theta < 1/2$
   temporal regularity threshold on $(0, \ell)$.

## Main declarations

* `ProbabilityTheory.modalHeatVariance`, `ProbabilityTheory.stationaryModalHeatVariance`,
  `ProbabilityTheory.spectralHolderConst`, `ProbabilityTheory.spectralNoiseSum`: modal finite-time
  and stationary variances, temporal Hölder constant, and extended-real fractional spectral sum.
* `ProbabilityTheory.summable_modalHeatVariance_iff_stationary`,
  `ProbabilityTheory.ouCovarianceOp_ofLpMultiplication_diagonalCLM_apply`,
  `ProbabilityTheory.stationaryOUCovarianceOp_ofLpMultiplication_diagonalCLM_apply`: trace-class
  regularity equivalence and coordinatewise Ornstein–Uhlenbeck covariance formulas on
  $\ell^2(\mathbb{N}, \mathbb{R})$.
* `ProbabilityTheory.summable_modalHeatVariance_weyl_iff`,
  `ProbabilityTheory.summable_modalHeatVariance_secondOrder_iff`,
  `ProbabilityTheory.hasSum_stationaryModalHeatVariance_dirichletLaplacian`,
  `ProbabilityTheory.tsum_stationaryModalHeatVariance_dirichletLaplacian`: sharp $d < 2\alpha$ and
  $d = 1$ dimension thresholds and exact $\ell^2 / 12$ Dirichlet trace.
* `ProbabilityTheory.tsum_modalHeatIncrement_le`,
  `ProbabilityTheory.integral_abs_inner_sub_pow_two_mul_le`,
  `ProbabilityTheory.isKolmogorovProcess_inner_of_isGaussian_sub`,
  `ProbabilityTheory.summable_rpow_dirichletLaplacian_iff`: fractional increment series bound,
  Gaussian hypercontractive $(2m)$-th moment estimate, Kolmogorov continuity condition, and 1D
  temporal regularity regime $\theta < 1/2$.
-/

public section

open MeasureTheory Set Filter InnerProductSpace TauCeti.Semigroups
open scoped NNReal ENNReal Topology RealInnerProductSpace ProbabilityTheory lp Nat

namespace ProbabilityTheory

/-! ### Modal Stochastic Heat Variances and Spectral Trace Series -/

section Definitions

/-- Finite-horizon $k$-th modal stochastic heat convolution variance
$v_k(t) = q_k (1 - e^{-2\lambda_k t}) / (2\lambda_k)$. -/
noncomputable def modalHeatVariance (lam q : ℕ → ℝ) (t : ℝ≥0) (k : ℕ) : ℝ :=
  q k * (1 - Real.exp (-2 * lam k * (t : ℝ))) / (2 * lam k)

/-- Pointwise evaluation of `ProbabilityTheory.modalHeatVariance`. -/
@[simp, grind =]
lemma modalHeatVariance_apply (lam q : ℕ → ℝ) (t : ℝ≥0) (k : ℕ) :
    modalHeatVariance lam q t k =
      q k * (1 - Real.exp (-2 * lam k * (t : ℝ))) / (2 * lam k) := by
  rfl

/-- At horizon $t = 0$, the modal stochastic heat variance sequence vanishes identically. -/
@[simp]
lemma modalHeatVariance_zero (lam q : ℕ → ℝ) :
    modalHeatVariance lam q 0 = 0 := by
  ext k
  simp [modalHeatVariance_apply]

/-- For $\lambda_k > 0$ and $q_k \ge 0$, the modal variance $v_k(t)$ is nonnegative for every
$t \ge 0$. -/
lemma modalHeatVariance_nonneg {lam q : ℕ → ℝ} (t : ℝ≥0) {k : ℕ}
    (hlam : 0 < lam k) (hq : 0 ≤ q k) :
    0 ≤ modalHeatVariance lam q t k := by
  rw [modalHeatVariance_apply]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.val_nonneg
  have hexp : Real.exp (-2 * lam k * (t : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  exact div_nonneg (mul_nonneg hq (sub_nonneg.mpr hexp)) (by positivity)

/-- Stationary $k$-th modal stochastic heat variance $v_k(\infty) = q_k / (2\lambda_k)$. -/
noncomputable def stationaryModalHeatVariance (lam q : ℕ → ℝ) (k : ℕ) : ℝ :=
  q k / (2 * lam k)

/-- Pointwise evaluation of `ProbabilityTheory.stationaryModalHeatVariance`. -/
@[simp, grind =]
lemma stationaryModalHeatVariance_apply (lam q : ℕ → ℝ) (k : ℕ) :
    stationaryModalHeatVariance lam q k = q k / (2 * lam k) := by
  rfl

/-- For $\lambda_k > 0$ and $q_k \ge 0$, the stationary modal variance $v_k(\infty)$ is
nonnegative. -/
lemma stationaryModalHeatVariance_nonneg {lam q : ℕ → ℝ} {k : ℕ}
    (hlam : 0 < lam k) (hq : 0 ≤ q k) :
    0 ≤ stationaryModalHeatVariance lam q k := by
  rw [stationaryModalHeatVariance_apply]
  exact div_nonneg hq (by positivity)

/-- Every finite-horizon modal variance is bounded above by the stationary modal variance when
$\lambda_k > 0$ and $q_k \ge 0$. -/
theorem modalHeatVariance_le_stationaryModalHeatVariance {lam q : ℕ → ℝ} (t : ℝ≥0) {k : ℕ}
    (hlam : 0 < lam k) (hq : 0 ≤ q k) :
    modalHeatVariance lam q t k ≤ stationaryModalHeatVariance lam q k := by
  rw [modalHeatVariance_apply, stationaryModalHeatVariance_apply]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hexp : 0 < Real.exp (-2 * lam k * (t : ℝ)) := Real.exp_pos _
  nlinarith

/-- For $\lambda_k > 0$, the finite-horizon modal variance $v_k(t)$ converges to the stationary
modal variance $v_k(\infty)$ as $t \to \infty$. -/
theorem tendsto_modalHeatVariance_atTop {lam : ℕ → ℝ} (q : ℕ → ℝ) {k : ℕ} (hlam : 0 < lam k) :
    Tendsto (fun t : ℝ≥0 ↦ modalHeatVariance lam q t k) atTop
      (𝓝 (stationaryModalHeatVariance lam q k)) := by
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-2 * lam k * (t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (tendsto_const_mul_atBot_of_neg (by linarith : -2 * lam k < 0)).mpr hcoe
  have hlim : Tendsto
      (fun t : ℝ≥0 ↦ q k * (1 - Real.exp (-2 * lam k * (t : ℝ))) / (2 * lam k)) atTop
      (𝓝 (q k * (1 - 0) / (2 * lam k))) :=
    ((tendsto_const_nhds.sub hexp).const_mul (q k)).div_const (2 * lam k)
  simpa [modalHeatVariance_apply, stationaryModalHeatVariance_apply] using hlim

/-- Temporal Hölder constant $C_\theta = (1 + 2^\theta) / 2$ governing fractional modal increments
of order $\theta$. -/
noncomputable def spectralHolderConst (θ : ℝ) : ℝ :=
  (1 + (2 : ℝ) ^ θ) / 2

/-- Definitional formula for `ProbabilityTheory.spectralHolderConst`. -/
@[simp, grind =]
lemma spectralHolderConst_def (θ : ℝ) :
    spectralHolderConst θ = (1 + (2 : ℝ) ^ θ) / 2 := by
  rfl

/-- Strict positivity of `ProbabilityTheory.spectralHolderConst` for every real exponent
$\theta$. -/
lemma spectralHolderConst_pos (θ : ℝ) : 0 < spectralHolderConst θ := by
  rw [spectralHolderConst_def]
  have h2 : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos two_pos θ
  linarith

/-- Fractional spectral noise sum
$\mathcal{S}_\theta(\lambda, q) = \sum_{k=0}^\infty q_k \lambda_k^{\theta - 1} \in [0, \infty]$,
valued in `ℝ≥0∞` so divergence is represented faithfully as `∞`. -/
noncomputable def spectralNoiseSum (lam q : ℕ → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (q k * (lam k) ^ (θ - 1))

/-- Definitional formula for `ProbabilityTheory.spectralNoiseSum`. -/
@[simp, grind =]
lemma spectralNoiseSum_def (lam q : ℕ → ℝ) (θ : ℝ) :
    spectralNoiseSum lam q θ = ∑' k : ℕ, ENNReal.ofReal (q k * (lam k) ^ (θ - 1)) := by
  rfl

/-- For $\lambda_k > 0$ and $q_k \ge 0$, `ProbabilityTheory.spectralNoiseSum` is finite (`≠ ∞`) if
and only if the real sequence $k \mapsto q_k \lambda_k^{\theta - 1}$ is summable. -/
theorem spectralNoiseSum_ne_top_iff_summable {lam q : ℕ → ℝ} (θ : ℝ)
    (hlam : ∀ k, 0 < lam k) (hq : ∀ k, 0 ≤ q k) :
    spectralNoiseSum lam q θ ≠ ∞ ↔ Summable (fun k ↦ q k * (lam k) ^ (θ - 1)) := by
  rw [spectralNoiseSum_def]
  have hnn : ∀ k, 0 ≤ q k * (lam k) ^ (θ - 1) :=
    fun k ↦ mul_nonneg (hq k) (Real.rpow_nonneg (hlam k).le _)
  refine ⟨fun hne ↦ ?_, fun hsum ↦ ?_⟩
  · exact (ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal (hnn k)
  · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_ne_top

/-- When $k \mapsto q_k \lambda_k^{\theta - 1}$ is summable with $\lambda_k > 0$ and $q_k \ge 0$,
`ENNReal.toReal` of `ProbabilityTheory.spectralNoiseSum` recovers the real `tsum`. -/
theorem toReal_spectralNoiseSum_eq_tsum {lam q : ℕ → ℝ} {θ : ℝ}
    (hlam : ∀ k, 0 < lam k) (hq : ∀ k, 0 ≤ q k)
    (hsum : Summable (fun k ↦ q k * (lam k) ^ (θ - 1))) :
    (spectralNoiseSum lam q θ).toReal = ∑' k : ℕ, q k * (lam k) ^ (θ - 1) := by
  have hnn : ∀ k, 0 ≤ q k * (lam k) ^ (θ - 1) :=
    fun k ↦ mul_nonneg (hq k) (Real.rpow_nonneg (hlam k).le _)
  rw [spectralNoiseSum_def, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

end Definitions

/-! ### Finite-Horizon vs. Stationary Trace Equivalence and Diagonal Ornstein–Uhlenbeck Bridge -/

section TraceEquivalenceAndDiagonalOU

/-- Under a uniform spectral gap $\lambda_k \ge \lambda_* > 0$ and $q_k \ge 0$, every finite-horizon
modal variance satisfies $(1 - e^{-2\lambda_* t}) v_k(\infty) \le v_k(t)$. -/
theorem mul_stationaryModalHeatVariance_le_modalHeatVariance {lam q : ℕ → ℝ} {lam_star : ℝ}
    (hstar : 0 < lam_star) (hlam : ∀ k, lam_star ≤ lam k) (hq : ∀ k, 0 ≤ q k)
    (t : ℝ≥0) (k : ℕ) :
    (1 - Real.exp (-2 * lam_star * (t : ℝ))) * stationaryModalHeatVariance lam q k ≤
      modalHeatVariance lam q t k := by
  have hk_pos : 0 < lam k := hstar.trans_le (hlam k)
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.val_nonneg
  have hlam_k : lam_star ≤ lam k := hlam k
  have hexp_le : Real.exp (-2 * lam k * (t : ℝ)) ≤ Real.exp (-2 * lam_star * (t : ℝ)) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hstat_nn : 0 ≤ stationaryModalHeatVariance lam q k :=
    stationaryModalHeatVariance_nonneg hk_pos (hq k)
  have hfactor : modalHeatVariance lam q t k =
      (1 - Real.exp (-2 * lam k * (t : ℝ))) * stationaryModalHeatVariance lam q k := by
    rw [modalHeatVariance_apply, stationaryModalHeatVariance_apply]
    ring
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right (by linarith) hstat_nn

/-- Equivalence of finite-horizon and stationary modal trace regularity: under
$\lambda_k \ge \lambda_* > 0$, $q_k \ge 0$, and $t > 0$, $(v_k(t))_{k \in \mathbb{N}}$ is summable
if and only if $(v_k(\infty))_{k \in \mathbb{N}}$ is summable. -/
theorem summable_modalHeatVariance_iff_stationary {lam q : ℕ → ℝ} {lam_star : ℝ}
    (hstar : 0 < lam_star) (hlam : ∀ k, lam_star ≤ lam k) (hq : ∀ k, 0 ≤ q k)
    {t : ℝ≥0} (ht : 0 < t) :
    Summable (modalHeatVariance lam q t) ↔ Summable (stationaryModalHeatVariance lam q) := by
  have ht_real : 0 < (t : ℝ) := ht
  have hc_pos : 0 < 1 - Real.exp (-2 * lam_star * (t : ℝ)) := by
    have hexp_lt : Real.exp (-2 * lam_star * (t : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith
    linarith
  refine ⟨fun hsum ↦ ?_, fun hsum ↦ ?_⟩
  · have hbound : Summable
        (fun k ↦ (1 - Real.exp (-2 * lam_star * (t : ℝ))) *
          stationaryModalHeatVariance lam q k) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg hc_pos.le
          (stationaryModalHeatVariance_nonneg (hstar.trans_le (hlam k)) (hq k)))
        (mul_stationaryModalHeatVariance_le_modalHeatVariance hstar hlam hq t) hsum
    exact (hbound.mul_left (1 - Real.exp (-2 * lam_star * (t : ℝ)))⁻¹).congr
      fun k ↦ inv_mul_cancel_left₀ hc_pos.ne' _
  · exact Summable.of_nonneg_of_le
      (fun k ↦ modalHeatVariance_nonneg t (hstar.trans_le (hlam k)) (hq k))
      (fun k ↦ modalHeatVariance_le_stationaryModalHeatVariance t (hstar.trans_le (hlam k)) (hq k))
      hsum

/-- Under $\lambda_k \ge \lambda_* > 0$, $q_k \ge 0$, and $t > 0$, finite-horizon modal trace
summability is equivalent to summability of $k \mapsto q_k / \lambda_k$. -/
theorem summable_modalHeatVariance_iff_div {lam q : ℕ → ℝ} {lam_star : ℝ}
    (hstar : 0 < lam_star) (hlam : ∀ k, lam_star ≤ lam k) (hq : ∀ k, 0 ≤ q k)
    {t : ℝ≥0} (ht : 0 < t) :
    Summable (modalHeatVariance lam q t) ↔ Summable (fun k ↦ q k / lam k) := by
  rw [summable_modalHeatVariance_iff_stationary hstar hlam hq ht]
  have heq : stationaryModalHeatVariance lam q = fun k ↦ (1 / 2 : ℝ) * (q k / lam k) := by
    ext k
    rw [stationaryModalHeatVariance_apply]
    ring
  rw [heq]
  exact summable_mul_left_iff (by norm_num)

private lemma inner_diagonal_ofLpMultiplication_single
    (lam : ℕ → ℝ) (lam_star : ℝ) (hlam : ∀ k, lam_star ≤ lam k)
    (d : ℓ^∞(ℕ, ℝ)) (x : ℓ^2(ℕ, ℝ)) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    let T := StronglyContinuousSemigroup.ofLpMultiplication (p := 2) (by simp) lam lam_star hlam
    let R := lp.diagonalCLM (p := 2) d
    ⟪R (T.realOperator s x), T.realOperator s (lp.single 2 k (1 : ℝ))⟫_ℝ =
      (d k * x k) * Real.exp ((-2 * lam k) * s) := by
  intro T R
  rw [T.realOperator_def]
  have hTsingle : T s.toNNReal (lp.single 2 k (1 : ℝ)) =
      lp.single 2 k (Real.exp (-((s.toNNReal : ℝ) * lam k))) := by
    ext j
    simp only [T, StronglyContinuousSemigroup.ofLpMultiplication_apply_apply_apply,
      lp.coeFn_single]
    by_cases hj : j = k
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hTsingle, lp.inner_single_right]
  simp only [R, T, lp.diagonalCLM_apply,
    StronglyContinuousSemigroup.ofLpMultiplication_apply_apply_apply,
    Real.coe_toNNReal s hs, RCLike.inner_apply, conj_trivial]
  have hexp : Real.exp (-(s * lam k)) * Real.exp (-(s * lam k)) =
      Real.exp ((-2 * lam k) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (d k * x k) * hexp

/-- Coordinatewise identification of `ProbabilityTheory.ouCovarianceOp` on
$\ell^2(\mathbb{N}, \mathbb{R})$
for the diagonal multiplication semigroup $(S(t) x)_k = e^{-\lambda_k t} x_k$ and bounded diagonal
noise covariance $(R x)_k = d_k x_k$: $(Q_t x)_k = v_k(t) x_k$. -/
theorem ouCovarianceOp_ofLpMultiplication_diagonalCLM_apply
    (lam : ℕ → ℝ) {lam_star : ℝ} (hstar : 0 < lam_star) (hlam : ∀ k, lam_star ≤ lam k)
    (d : ℓ^∞(ℕ, ℝ)) (t : ℝ≥0) (x : ℓ^2(ℕ, ℝ)) (k : ℕ) :
    (ouCovarianceOp
      (StronglyContinuousSemigroup.ofLpMultiplication (p := 2) (by simp) lam lam_star hlam)
      (lp.diagonalCLM (p := 2) d) t x) k =
      modalHeatVariance lam (fun n ↦ d n) t k * x k := by
  let T := StronglyContinuousSemigroup.ofLpMultiplication (p := 2) (by simp) lam lam_star hlam
  let R := lp.diagonalCLM (p := 2) d
  have hk_pos : 0 < lam k := hstar.trans_le (hlam k)
  have hinner : ⟪ouCovarianceOp T R t x, lp.single 2 k (1 : ℝ)⟫_ℝ =
      (ouCovarianceOp T R t x) k := by
    simpa using lp.inner_single_right (𝕜 := ℝ) k (1 : ℝ) (ouCovarianceOp T R t x)
  rw [← hinner, inner_ouCovarianceOp_left]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.val_nonneg
  rw [intervalIntegral.integral_congr
      (fun s hs ↦ inner_diagonal_ofLpMultiplication_single lam lam_star hlam d x k
        ((Set.uIcc_of_le ht0 ▸ hs).1)),
    intervalIntegral.integral_const_mul]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp ((-2 * lam k) * u) / (-2 * lam k))
      (Real.exp ((-2 * lam k) * s)) s := fun s ↦ by
    refine ((((hasDerivAt_id' s).const_mul (-2 * lam k)).exp).div_const
      (-2 * lam k)).congr_deriv ?_
    have : -2 * lam k ≠ 0 := by linarith
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  rw [modalHeatVariance_apply]
  simp only [mul_zero, Real.exp_zero]
  have : 2 * lam k ≠ 0 := by positivity
  field_simp; ring

/-- Coordinatewise identification of `ProbabilityTheory.stationaryOUCovarianceOp` on
$\ell^2(\mathbb{N}, \mathbb{R})$ for the diagonal multiplication semigroup
$(S(t) x)_k = e^{-\lambda_k t} x_k$ and bounded diagonal noise covariance $(R x)_k = d_k x_k$:
$(Q_\infty x)_k = v_k(\infty) x_k$. -/
theorem stationaryOUCovarianceOp_ofLpMultiplication_diagonalCLM_apply
    (lam : ℕ → ℝ) {lam_star : ℝ} (hstar : 0 < lam_star) (hlam : ∀ k, lam_star ≤ lam k)
    (d : ℓ^∞(ℕ, ℝ)) (x : ℓ^2(ℕ, ℝ)) (k : ℕ) :
    (stationaryOUCovarianceOp
      (StronglyContinuousSemigroup.ofLpMultiplication (p := 2) (by simp) lam lam_star hlam)
      (lp.diagonalCLM (p := 2) d) x) k =
      stationaryModalHeatVariance lam (fun n ↦ d n) k * x k := by
  let T := StronglyContinuousSemigroup.ofLpMultiplication (p := 2) (by simp) lam lam_star hlam
  let R := lp.diagonalCLM (p := 2) d
  have hk_pos : 0 < lam k := hstar.trans_le (hlam k)
  have hT : T.HasGrowthBound (-lam_star) 1 :=
    StronglyContinuousSemigroup.ofLpMultiplication_hasGrowthBound (by simp) lam lam_star hlam
  have hinner : ⟪stationaryOUCovarianceOp T R x, lp.single 2 k (1 : ℝ)⟫_ℝ =
      (stationaryOUCovarianceOp T R x) k := by
    simpa using lp.inner_single_right (𝕜 := ℝ) k (1 : ℝ) (stationaryOUCovarianceOp T R x)
  rw [← hinner, inner_stationaryOUCovarianceOp_left_of_hasGrowthBound T R hT hstar]
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun s hs ↦ inner_diagonal_ofLpMultiplication_single lam lam_star hlam d x k hs.le),
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -2 * lam k < 0) 0,
    stationaryModalHeatVariance_apply]
  simp only [mul_zero, Real.exp_zero]
  have : 2 * lam k ≠ 0 := by positivity
  field_simp

end TraceEquivalenceAndDiagonalOU

/-! ### Sharp Weyl Spatial-Dimension Threshold and Sturm–Liouville Dirichlet Trace -/

section WeylThresholdAndDirichletTrace

/-- Sharp Weyl spatial-dimension threshold under cylindrical space-time white noise ($q_k = 1$):
when $c_1 (k + 1)^{2\alpha / d} \le \lambda_k \le c_2 (k + 1)^{2\alpha / d}$ ($0 < c_1 \le c_2$,
$\alpha > 0$, $d \ge 1$), the finite-horizon modal variance sequence $(v_k(t))_{k \in \mathbb{N}}$
at $t > 0$ is summable if and only if $d < 2\alpha$. -/
theorem summable_modalHeatVariance_weyl_iff {lam : ℕ → ℝ} {c₁ c₂ α : ℝ} {d : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hα : 0 < α) (hd : 0 < d)
    (hweyl : ∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ (2 * α / (d : ℝ)) ≤ lam k ∧
      lam k ≤ c₂ * ((k : ℝ) + 1) ^ (2 * α / (d : ℝ)))
    {t : ℝ≥0} (ht : 0 < t) :
    Summable (modalHeatVariance lam (fun _ ↦ 1) t) ↔ (d : ℝ) < 2 * α := by
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlam_lb : ∀ k : ℕ, c₁ ≤ lam k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hrpow : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (2 * α / (d : ℝ)) :=
      Real.one_le_rpow hk1 (by positivity)
    exact (le_mul_of_one_le_right hc₁.le hrpow).trans (hweyl k).1
  rw [summable_modalHeatVariance_iff_div hc₁ hlam_lb (fun _ ↦ zero_le_one) ht]
  let p : ℝ := 2 * α / (d : ℝ)
  have hlower : ∀ k : ℕ, c₂⁻¹ * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ ≤ 1 / lam k := fun k ↦ by
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hrpow_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
    have hlam_pos : 0 < lam k := hc₁.trans_le (hlam_lb k)
    rw [← mul_inv, one_div]
    exact inv_anti₀ hlam_pos (by simpa [Nat.cast_add, Nat.cast_one] using (hweyl k).2)
  have hupper : ∀ k : ℕ, 1 / lam k ≤ c₁⁻¹ * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := fun k ↦ by
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hrpow_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
    rw [← mul_inv, one_div]
    exact inv_anti₀ (mul_pos hc₁ hrpow_pos)
      (by simpa [Nat.cast_add, Nat.cast_one] using (hweyl k).1)
  have hiff_p : Summable (fun k : ℕ ↦ 1 / lam k) ↔
      Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) := by
    refine ⟨fun hsum ↦ ?_, fun hsum ↦ ?_⟩
    · have hb : Summable (fun k : ℕ ↦ c₂⁻¹ * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
        Summable.of_nonneg_of_le (fun k ↦ by positivity) hlower hsum
      simpa [mul_inv_cancel_left₀ hc₂_pos.ne'] using hb.mul_left c₂
    · exact Summable.of_nonneg_of_le
        (fun k ↦ div_nonneg zero_le_one (hc₁.trans_le (hlam_lb k)).le)
        hupper (hsum.mul_left c₁⁻¹)
  rw [hiff_p, summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) 1, Real.summable_nat_rpow_inv]
  exact one_lt_div hd_pos

/-- Second-order stochastic heat equation ($\alpha = 1$) under cylindrical space-time white noise:
when $c_1 (k + 1)^{2/d} \le \lambda_k \le c_2 (k + 1)^{2/d}$ and $d \ge 1$, the modal variance
sequence at $t > 0$ is summable if and only if $d = 1$. -/
theorem summable_modalHeatVariance_secondOrder_iff {lam : ℕ → ℝ} {c₁ c₂ : ℝ} {d : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hd : 0 < d)
    (hweyl : ∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / (d : ℝ)) ≤ lam k ∧
      lam k ≤ c₂ * ((k : ℝ) + 1) ^ ((2 : ℝ) / (d : ℝ)))
    {t : ℝ≥0} (ht : 0 < t) :
    Summable (modalHeatVariance lam (fun _ ↦ 1) t) ↔ d = 1 := by
  have hweyl1 : ∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ (2 * (1 : ℝ) / (d : ℝ)) ≤ lam k ∧
      lam k ≤ c₂ * ((k : ℝ) + 1) ^ (2 * (1 : ℝ) / (d : ℝ)) := by
    simpa only [mul_one] using hweyl
  rw [summable_modalHeatVariance_weyl_iff hc₁ hc₂ one_pos hd hweyl1 ht]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩
  have hd_lt : d < 2 := by exact_mod_cast (show (d : ℝ) < 2 by linarith)
  omega

/-- Spatial-dimension obstruction for $d \ge 2$: for the second-order stochastic heat equation
driven by cylindrical white noise under Weyl bounds $c_1 (k + 1)^{2/d} \le \lambda_k \le
c_2 (k + 1)^{2/d}$, the modal variance series diverges at every $t > 0$ whenever $2 \le d$. -/
theorem not_summable_modalHeatVariance_secondOrder_of_two_le {lam : ℕ → ℝ} {c₁ c₂ : ℝ} {d : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hd : 2 ≤ d)
    (hweyl : ∀ k : ℕ, c₁ * ((k : ℝ) + 1) ^ ((2 : ℝ) / (d : ℝ)) ≤ lam k ∧
      lam k ≤ c₂ * ((k : ℝ) + 1) ^ ((2 : ℝ) / (d : ℝ)))
    {t : ℝ≥0} (ht : 0 < t) :
    ¬ Summable (modalHeatVariance lam (fun _ ↦ 1) t) := by
  rw [summable_modalHeatVariance_secondOrder_iff hc₁ hc₂ (by omega) hweyl ht]
  omega

/-- Exact stationary modal trace for the one-dimensional Sturm–Liouville Dirichlet Laplacian
$\lambda_k = \pi^2 (k + 1)^2 / \ell^2$ on $(0, \ell)$ ($\ell > 0$) under cylindrical white noise
($q_k = 1$): $\sum_{k=0}^\infty v_k(\infty) = \ell^2 / 12$. -/
theorem hasSum_stationaryModalHeatVariance_dirichletLaplacian {ℓ : ℝ} (hℓ : 0 < ℓ) :
    HasSum (stationaryModalHeatVariance
      (fun k : ℕ ↦ Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 / ℓ ^ 2) (fun _ ↦ 1))
      (ℓ ^ 2 / 12) := by
  have hzeta_shift : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)
      (g := Real.pi ^ 2 / 6) 1).mpr hasSum_zeta_two
    simpa [Nat.cast_add, Nat.cast_one] using h0
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  have heq : stationaryModalHeatVariance
      (fun k : ℕ ↦ Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 / ℓ ^ 2) (fun _ ↦ 1) =
      fun k : ℕ ↦ (ℓ ^ 2 / (2 * Real.pi ^ 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by
    ext k
    rw [stationaryModalHeatVariance_apply]
    field_simp
  rw [heq]
  convert hzeta_shift.mul_left (ℓ ^ 2 / (2 * Real.pi ^ 2)) using 1
  field_simp; ring

/-- `tsum` evaluation of the stationary Dirichlet Laplacian trace on $(0, \ell)$ ($\ell > 0$):
$\sum_{k=0}^\infty v_k(\infty) = \ell^2 / 12$. -/
theorem tsum_stationaryModalHeatVariance_dirichletLaplacian {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∑' k : ℕ, stationaryModalHeatVariance
      (fun k : ℕ ↦ Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 / ℓ ^ 2) (fun _ ↦ 1) k) =
      ℓ ^ 2 / 12 :=
  (hasSum_stationaryModalHeatVariance_dirichletLaplacian hℓ).tsum_eq

end WeylThresholdAndDirichletTrace

/-! ### Fractional Temporal Increment Bounds and Gaussian Kolmogorov Continuity -/

section TemporalRegularityAndKolmogorov

/-- Exponential-to-power interpolation bound: for $\theta \in (0, 1]$ and $x \ge 0$,
$1 - e^{-x} \le x^\theta$. -/
theorem one_sub_exp_neg_le_rpow {θ x : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ x ^ θ := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hθ.1.ne']
  · by_cases hx1 : x ≤ 1
    · have hexp : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
      have hpow : x ^ (1 : ℝ) ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hθ.2
      rw [Real.rpow_one] at hpow
      exact hexp.trans hpow
    · push Not at hx1
      have hexp : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
      have hpow : 1 ≤ x ^ θ := Real.one_le_rpow hx1.le hθ.1.le
      exact hexp.trans hpow

/-- Scaled exponential-to-power interpolation bound: for $\theta \in (0, 1]$ and $x \ge 0$,
$1 - e^{-2x} \le 2^\theta x^\theta$. -/
theorem one_sub_exp_neg_two_mul_le_rpow {θ x : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hx : 0 ≤ x) :
    1 - Real.exp (-2 * x) ≤ (2 : ℝ) ^ θ * x ^ θ := by
  have h2x : 0 ≤ 2 * x := mul_nonneg two_pos.le hx
  have h := one_sub_exp_neg_le_rpow hθ h2x
  have hneg : -(2 * x) = -2 * x := by ring
  rw [hneg, Real.mul_rpow two_pos.le hx] at h
  exact h

private lemma modalHeatIncrement_term_le {lam q : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hlam : ∀ k, 0 < lam k) (hq : ∀ k, 0 ≤ q k)
    {s t : ℝ≥0} (hst : s ≤ t) (k : ℕ) :
    (1 - Real.exp (-lam k * ((t : ℝ) - s))) ^ 2 * modalHeatVariance lam q s k +
      modalHeatVariance lam q (t - s) k ≤
      spectralHolderConst θ * ((t : ℝ) - s) ^ θ * (q k * (lam k) ^ (θ - 1)) := by
  let δ : ℝ := (t : ℝ) - s
  have hδ : 0 ≤ δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hk_pos : 0 < lam k := hlam k
  have hlamδ : 0 ≤ lam k * δ := mul_nonneg hk_pos.le hδ
  have hexp_le1 : Real.exp (-lam k * δ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hsub_nn : 0 ≤ 1 - Real.exp (-lam k * δ) := sub_nonneg.mpr hexp_le1
  have hsub_le1 : 1 - Real.exp (-lam k * δ) ≤ 1 := by linarith [Real.exp_pos (-lam k * δ)]
  have hsq_le : (1 - Real.exp (-lam k * δ)) ^ 2 ≤ (lam k * δ) ^ θ := by
    have h1 : (1 - Real.exp (-lam k * δ)) ^ 2 ≤ 1 - Real.exp (-lam k * δ) := by
      nlinarith
    have h2 : 1 - Real.exp (-(lam k * δ)) ≤ (lam k * δ) ^ θ :=
      one_sub_exp_neg_le_rpow hθ hlamδ
    have hneg : -(lam k * δ) = -lam k * δ := by ring
    rw [hneg] at h2
    exact h1.trans h2
  have hterm1 : (1 - Real.exp (-lam k * δ)) ^ 2 * modalHeatVariance lam q s k ≤
      (q k / (2 * lam k)) * (lam k * δ) ^ θ := by
    calc (1 - Real.exp (-lam k * δ)) ^ 2 * modalHeatVariance lam q s k
      _ ≤ (lam k * δ) ^ θ * stationaryModalHeatVariance lam q k :=
        mul_le_mul hsq_le (modalHeatVariance_le_stationaryModalHeatVariance s hk_pos (hq k))
          (modalHeatVariance_nonneg s hk_pos (hq k)) (Real.rpow_nonneg hlamδ θ)
      _ = (q k / (2 * lam k)) * (lam k * δ) ^ θ := by
        rw [stationaryModalHeatVariance_apply, mul_comm]
  have hterm2 : modalHeatVariance lam q (t - s) k ≤
      (q k / (2 * lam k)) * ((2 : ℝ) ^ θ * (lam k * δ) ^ θ) := by
    rw [modalHeatVariance_apply, NNReal.coe_sub hst]
    change q k * (1 - Real.exp (-2 * lam k * δ)) / (2 * lam k) ≤ _
    have hexp2 : 1 - Real.exp (-2 * (lam k * δ)) ≤ (2 : ℝ) ^ θ * (lam k * δ) ^ θ :=
      one_sub_exp_neg_two_mul_le_rpow hθ hlamδ
    have hexp2' : 1 - Real.exp (-2 * lam k * δ) ≤ (2 : ℝ) ^ θ * (lam k * δ) ^ θ := by
      simpa only [mul_assoc] using hexp2
    calc q k * (1 - Real.exp (-2 * lam k * δ)) / (2 * lam k)
      _ ≤ q k * ((2 : ℝ) ^ θ * (lam k * δ) ^ θ) / (2 * lam k) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp2' (hq k)
      _ = (q k / (2 * lam k)) * ((2 : ℝ) ^ θ * (lam k * δ) ^ θ) := by ring
  have halg : (q k / (2 * lam k)) * (lam k * δ) ^ θ +
      (q k / (2 * lam k)) * ((2 : ℝ) ^ θ * (lam k * δ) ^ θ) =
      spectralHolderConst θ * δ ^ θ * (q k * (lam k) ^ (θ - 1)) := by
    rw [Real.mul_rpow hk_pos.le hδ, spectralHolderConst_def]
    have hlam_pow : (lam k) ^ θ / lam k = (lam k) ^ (θ - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (lam k), ← Real.rpow_add hk_pos, sub_eq_add_neg]
    calc (q k / (2 * lam k)) * ((lam k) ^ θ * δ ^ θ) +
          (q k / (2 * lam k)) * ((2 : ℝ) ^ θ * ((lam k) ^ θ * δ ^ θ))
      _ = ((1 + (2 : ℝ) ^ θ) / 2) * δ ^ θ * (q k * ((lam k) ^ θ / lam k)) := by ring
      _ = ((1 + (2 : ℝ) ^ θ) / 2) * δ ^ θ * (q k * (lam k) ^ (θ - 1)) := by rw [hlam_pow]
  exact (add_le_add hterm1 hterm2).trans_eq halg

/-- Summability of the modal temporal increment variance series when
$\sum_{k=0}^\infty q_k \lambda_k^{\theta - 1} < \infty$ ($\theta \in (0, 1]$, $0 \le s \le t$). -/
theorem summable_modalHeatIncrement {lam q : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hlam : ∀ k, 0 < lam k) (hq : ∀ k, 0 ≤ q k)
    (hsum : Summable (fun k ↦ q k * (lam k) ^ (θ - 1))) {s t : ℝ≥0} (hst : s ≤ t) :
    Summable (fun k ↦ (1 - Real.exp (-lam k * ((t : ℝ) - s))) ^ 2 * modalHeatVariance lam q s k +
      modalHeatVariance lam q (t - s) k) :=
  Summable.of_nonneg_of_le
    (fun k ↦ add_nonneg (mul_nonneg (sq_nonneg _) (modalHeatVariance_nonneg s (hlam k) (hq k)))
      (modalHeatVariance_nonneg (t - s) (hlam k) (hq k)))
    (modalHeatIncrement_term_le hθ hlam hq hst)
    (hsum.mul_left (spectralHolderConst θ * ((t : ℝ) - s) ^ θ))

/-- Fractional temporal increment bound for modal stochastic heat variances: for
$\theta \in (0, 1]$,
$\lambda_k > 0$, $q_k \ge 0$, $\sum_{k=0}^\infty q_k \lambda_k^{\theta - 1} < \infty$, and
$0 \le s \le t$,
$\sum_{k=0}^\infty \bigl((1 - e^{-\lambda_k(t-s)})^2 v_k(s) + v_k(t - s)\bigr)
\le C_\theta (t - s)^\theta \sum_{k=0}^\infty q_k \lambda_k^{\theta - 1}$. -/
theorem tsum_modalHeatIncrement_le {lam q : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hlam : ∀ k, 0 < lam k) (hq : ∀ k, 0 ≤ q k)
    (hsum : Summable (fun k ↦ q k * (lam k) ^ (θ - 1))) {s t : ℝ≥0} (hst : s ≤ t) :
    (∑' k : ℕ, ((1 - Real.exp (-lam k * ((t : ℝ) - s))) ^ 2 * modalHeatVariance lam q s k +
      modalHeatVariance lam q (t - s) k)) ≤
      spectralHolderConst θ * ((t : ℝ) - s) ^ θ * ∑' k : ℕ, q k * (lam k) ^ (θ - 1) := by
  calc ∑' k : ℕ, ((1 - Real.exp (-lam k * ((t : ℝ) - s))) ^ 2 * modalHeatVariance lam q s k +
        modalHeatVariance lam q (t - s) k)
    _ ≤ ∑' k : ℕ, spectralHolderConst θ * ((t : ℝ) - s) ^ θ * (q k * (lam k) ^ (θ - 1)) :=
      (summable_modalHeatIncrement hθ hlam hq hsum hst).tsum_le_tsum
        (modalHeatIncrement_term_le hθ hlam hq hst)
        (hsum.mul_left (spectralHolderConst θ * ((t : ℝ) - s) ^ θ))
    _ = spectralHolderConst θ * ((t : ℝ) - s) ^ θ * ∑' k : ℕ, q k * (lam k) ^ (θ - 1) :=
      tsum_mul_left

/-- Gaussian hypercontractive even-moment bound for Hilbert-space linear observables: if
$X_t - X_s$ has a centered Gaussian Borel law on $H$ with
$\mathbb{E}[\Vert X_t - X_s \Vert_H^2] \le K |t - s|^\theta$, then for every $h \in H$ and
$m \in \mathbb{N}$,
$\mathbb{E}[|\langle h, X_t - X_s \rangle_H|^{2m}]
\le (2m - 1)!! (K \Vert h \Vert_H^2)^m |t - s|^{m\theta}$. -/
theorem integral_abs_inner_sub_pow_two_mul_le {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → H}
    {K θ : ℝ}
    (hX_gauss : ∀ s t, IsGaussian (P.map (X t - X s)))
    (hX_mean : ∀ s t (L : StrongDual ℝ H), (P.map (X t - X s))[L] = 0)
    (hX_memLp : ∀ s t, MemLp (X t - X s) 2 P)
    (hX_bound : ∀ s t, ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂P ≤ K * |(t : ℝ) - s| ^ θ)
    (h : H) (m : ℕ) (s t : ℝ≥0) :
    ∫ ω, |⟪h, X t ω - X s ω⟫_ℝ| ^ (2 * m) ∂P ≤
      ((2 * m - 1 : ℕ)‼ : ℝ) * (K * ‖h‖ ^ 2) ^ m * |(t : ℝ) - s| ^ ((m : ℝ) * θ) := by
  let L : StrongDual ℝ H := innerSL ℝ h
  let μ : Measure H := P.map (X t - X s)
  have : IsGaussian μ := hX_gauss s t
  have hdiff_meas : AEStronglyMeasurable (X t - X s) P := (hX_memLp s t).aestronglyMeasurable
  have hL_mean : μ[L] = 0 := hX_mean s t L
  have hmap_L : μ.map L = gaussianReal 0 (Var[L; μ]).toNNReal := by
    have h1 := IsGaussian.map_eq_gaussianReal (μ := μ) L
    rwa [hL_mean] at h1
  have hint_eq : (∫ ω, |⟪h, X t ω - X s ω⟫_ℝ| ^ (2 * m) ∂P) =
      (Var[L; μ]) ^ m * (2 * m - 1 : ℕ)‼ := by
    have heven : (fun ω ↦ |⟪h, X t ω - X s ω⟫_ℝ| ^ (2 * m)) =
        fun ω ↦ (L ((X t - X s) ω)) ^ (2 * m) := by
      ext ω; simp [L, pow_mul, sq_abs]
    rw [heven]
    have hpull : (∫ ω, (L ((X t - X s) ω)) ^ (2 * m) ∂P) = ∫ z, (L z) ^ (2 * m) ∂μ :=
      (integral_map hdiff_meas.aemeasurable
        (((continuous_pow (2 * m)).comp L.continuous).aestronglyMeasurable)).symm
    have hpull2 : (∫ z, (L z) ^ (2 * m) ∂μ) = ∫ x : ℝ, (x - 0) ^ (2 * m) ∂(μ.map L) := by
      have hsub0 : (fun x : ℝ ↦ x ^ (2 * m)) = fun x : ℝ ↦ (x - 0) ^ (2 * m) := by
        ext x; simp
      rw [← integral_map L.continuous.measurable.aemeasurable
        ((continuous_pow (2 * m)).aestronglyMeasurable), hsub0]
    rw [hpull, hpull2, hmap_L, TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal,
      Real.coe_toNNReal _ (variance_nonneg L μ)]
  rw [hint_eq]
  have hvar_le : Var[L; μ] ≤ (K * ‖h‖ ^ 2) * |(t : ℝ) - s| ^ θ := by
    have hvar_eq : Var[L; μ] = ∫ z, (L z) ^ 2 ∂μ := by
      rw [variance_eq_sub (IsGaussian.memLp_dual μ L 2 (by simp)), hL_mean]
      simp
    have hvar_P : (∫ z, (L z) ^ 2 ∂μ) = ∫ ω, ⟪h, X t ω - X s ω⟫_ℝ ^ 2 ∂P :=
      integral_map hdiff_meas.aemeasurable
        (((continuous_pow 2).comp L.continuous).aestronglyMeasurable)
    rw [hvar_eq, hvar_P]
    have hInt1 : Integrable (fun ω ↦ ⟪h, X t ω - X s ω⟫_ℝ ^ 2) P := by
      have hLpL : MemLp (fun ω ↦ L ((X t - X s) ω)) 2 P := L.comp_memLp' (hX_memLp s t)
      simpa only [L, Pi.sub_apply, innerSL_apply_apply, Real.norm_eq_abs, sq_abs] using
        hLpL.integrable_norm_pow two_ne_zero
    have hInt2 : Integrable (fun ω ↦ ‖h‖ ^ 2 * ‖X t ω - X s ω‖ ^ 2) P := by
      simpa only [Pi.sub_apply] using
        ((hX_memLp s t).integrable_norm_pow two_ne_zero).const_mul (‖h‖ ^ 2)
    have hcs : ∫ ω, ⟪h, X t ω - X s ω⟫_ℝ ^ 2 ∂P ≤ ∫ ω, ‖h‖ ^ 2 * ‖X t ω - X s ω‖ ^ 2 ∂P := by
      refine integral_mono hInt1 hInt2 fun ω ↦ ?_
      have h1 := abs_real_inner_le_norm h (X t ω - X s ω)
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc ∫ ω, ⟪h, X t ω - X s ω⟫_ℝ ^ 2 ∂P
      _ ≤ ∫ ω, ‖h‖ ^ 2 * ‖X t ω - X s ω‖ ^ 2 ∂P := hcs
      _ = ‖h‖ ^ 2 * ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ ‖h‖ ^ 2 * (K * |(t : ℝ) - s| ^ θ) :=
        mul_le_mul_of_nonneg_left (hX_bound s t) (sq_nonneg _)
      _ = (K * ‖h‖ ^ 2) * |(t : ℝ) - s| ^ θ := by ring
  have hpow : (Var[L; μ]) ^ m ≤ (K * ‖h‖ ^ 2) ^ m * (|(t : ℝ) - s| ^ θ) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (variance_nonneg L μ) hvar_le m
  have hrpow : (|(t : ℝ) - s| ^ θ) ^ m = |(t : ℝ) - s| ^ ((m : ℝ) * θ) := by
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (abs_nonneg _), mul_comm]
  calc (Var[L; μ]) ^ m * (2 * m - 1 : ℕ)‼
    _ ≤ ((K * ‖h‖ ^ 2) ^ m * (|(t : ℝ) - s| ^ θ) ^ m) * (2 * m - 1 : ℕ)‼ :=
      mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
    _ = ((2 * m - 1 : ℕ)‼ : ℝ) * (K * ‖h‖ ^ 2) ^ m * |(t : ℝ) - s| ^ ((m : ℝ) * θ) := by
      rw [hrpow]; ring

/-- Kolmogorov continuity condition for linear observables
$Y_t(\omega) = \langle h, X_t(\omega) \rangle_H$: under centered Gaussian increments with
$\mathbb{E}[\Vert X_t - X_s \Vert_H^2] \le K |t - s|^\theta$ ($\theta \in (0, 1]$, $K \ge 0$),
$(Y_t)_{t \ge 0}$ satisfies `ProbabilityTheory.IsKolmogorovProcess` with exponents $(2m, m\theta)$
for every integer $m \ge 1$. -/
theorem isKolmogorovProcess_inner_of_isGaussian_sub {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → H}
    (hX_meas : ∀ t, Measurable (X t))
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    (hX_gauss : ∀ s t, IsGaussian (P.map (X t - X s)))
    (hX_mean : ∀ s t (L : StrongDual ℝ H), (P.map (X t - X s))[L] = 0)
    (hX_memLp : ∀ s t, MemLp (X t - X s) 2 P)
    (hX_bound : ∀ s t, ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂P ≤ K * |(t : ℝ) - s| ^ θ)
    (h : H) {m : ℕ} (hm : 1 ≤ m) :
    IsKolmogorovProcess (fun t ω ↦ ⟪h, X t ω⟫_ℝ) P (2 * m) ((m : ℝ) * θ)
      ⟨((2 * m - 1 : ℕ)‼ : ℝ) * (K * ‖h‖ ^ 2) ^ m, by positivity⟩ := by
  let M : ℝ≥0 := ⟨((2 * m - 1 : ℕ)‼ : ℝ) * (K * ‖h‖ ^ 2) ^ m, by positivity⟩
  have hp_pos : (0 : ℝ) < 2 * m := by positivity
  have hq_pos : (0 : ℝ) < (m : ℝ) * θ := mul_pos (Nat.cast_pos.mpr hm) hθ.1
  refine IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun s ↦ (innerSL ℝ h).continuous.measurable.comp (hX_meas s)) (fun s t ↦ ?_) hp_pos hq_pos
  let L : StrongDual ℝ H := innerSL ℝ h
  let μ : Measure H := P.map (X t - X s)
  have : IsGaussian μ := hX_gauss s t
  have h2m_ne : (2 * m : ℕ) ≠ 0 := by omega
  have h2m_top : ((2 * m : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (2 * m)
  have hInt_pow : Integrable (fun ω ↦ |⟪h, X t ω - X s ω⟫_ℝ| ^ (2 * m)) P := by
    have hdiff_meas : AEMeasurable (X t - X s) P := (hX_memLp s t).aestronglyMeasurable.aemeasurable
    have hint_L : Integrable (fun z : H ↦ |L z| ^ (2 * m)) μ := by
      simpa only [Real.norm_eq_abs] using
        (IsGaussian.memLp_dual μ L ((2 * m : ℕ) : ℝ≥0∞) h2m_top).integrable_norm_pow h2m_ne
    simpa only [Function.comp_def, Pi.sub_apply, L, innerSL_apply_apply] using
      hint_L.comp_aemeasurable hdiff_meas
  have hlhs : (∫⁻ ω, edist ⟪h, X s ω⟫_ℝ ⟪h, X t ω⟫_ℝ ^ (2 * (m : ℝ)) ∂P) =
      ENNReal.ofReal (∫ ω, |⟪h, X t ω - X s ω⟫_ℝ| ^ (2 * m) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt_pow (ae_of_all _ fun _ ↦ by positivity)]
    refine lintegral_congr fun ω ↦ ?_
    rw [edist_comm, edist_dist, Real.dist_eq, ← inner_sub_right]
    have hcast : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _)]
  have hrhs : (M : ℝ≥0∞) * edist s t ^ ((m : ℝ) * θ) =
      ENNReal.ofReal (((2 * m - 1 : ℕ)‼ : ℝ) * (K * ‖h‖ ^ 2) ^ m *
        |(t : ℝ) - s| ^ ((m : ℝ) * θ)) := by
    have hed : edist s t = ENNReal.ofReal |(t : ℝ) - s| := by
      rw [edist_comm, edist_dist, NNReal.dist_eq]
    have hM_eq : (M : ℝ≥0∞) = ENNReal.ofReal (((2 * m - 1 : ℕ)‼ : ℝ) * (K * ‖h‖ ^ 2) ^ m) := by
      symm
      exact ENNReal.ofReal_eq_coe_nnreal (by positivity)
    rw [hed, hM_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [hlhs, hrhs]
  exact ENNReal.ofReal_le_ofReal
    (integral_abs_inner_sub_pow_two_mul_le hX_gauss hX_mean hX_memLp hX_bound h m s t)

/-- Sharp fractional spectral summability threshold for the one-dimensional Sturm–Liouville
Dirichlet Laplacian $\lambda_k = \pi^2 (k + 1)^2 / \ell^2$ on $(0, \ell)$ ($\ell > 0$) under
cylindrical white noise ($q_k = 1$): $\sum_{k=0}^\infty \lambda_k^{\theta - 1} < \infty$ if and only
if $\theta < 1 / 2$. -/
theorem summable_rpow_dirichletLaplacian_iff {ℓ θ : ℝ} (hℓ : 0 < ℓ) :
    Summable (fun k : ℕ ↦ (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 / ℓ ^ 2) ^ (θ - 1)) ↔ θ < 1 / 2 := by
  have hc_pos : 0 < Real.pi ^ 2 / ℓ ^ 2 := by positivity
  have heq : (fun k : ℕ ↦ (Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 / ℓ ^ 2) ^ (θ - 1)) =
      fun k : ℕ ↦ (Real.pi ^ 2 / ℓ ^ 2) ^ (θ - 1) * (((k + 1 : ℕ) : ℝ) ^ (2 - 2 * θ))⁻¹ := by
    ext k
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have hmul : Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 / ℓ ^ 2 =
        (Real.pi ^ 2 / ℓ ^ 2) * ((k : ℝ) + 1) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; ring
    rw [hmul, Real.mul_rpow hc_pos.le (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_mul hk_pos.le, Nat.cast_add, Nat.cast_one, ← Real.rpow_neg hk_pos.le]
    congr 2
    ring
  rw [heq, summable_mul_left_iff (Real.rpow_pos_of_pos hc_pos _).ne',
    summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 - 2 * θ))⁻¹) 1,
    Real.summable_nat_rpow_inv]
  constructor <;> intro h <;> linarith

/-- Supercritical Kolmogorov–Chentsov temporal regularity witness on $(0, \ell)$ ($\ell > 0$):
every target temporal Hölder exponent $\beta \in (0, 1/4)$ is realized by choosing
$\theta \in (2\beta, 1/2)$ (for which the Dirichlet white-noise spectral sum
$\sum_{k=0}^\infty \lambda_k^{\theta - 1}$ converges) and an integer moment half-order $m \ge 1$
such that $m\theta > 1$ and $(m\theta - 1) / (2m) > \beta$, whereas at $\theta = 1/2$ the spectral
noise sum diverges (`spectralNoiseSum ... (1/2) = ∞`). -/
theorem exists_kolmogorov_supercritical_dirichletLaplacian_witness {ℓ β : ℝ}
    (hℓ : 0 < ℓ) (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    let lam : ℕ → ℝ := fun k ↦ Real.pi ^ 2 * ((k : ℝ) + 1) ^ 2 / ℓ ^ 2
    (∃ θ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ m : ℕ, 1 ≤ m ∧
      Summable (fun k ↦ (lam k) ^ (θ - 1)) ∧
      spectralNoiseSum lam (fun _ ↦ 1) θ ≠ ∞ ∧
      1 < (m : ℝ) * θ ∧
      β < ((m : ℝ) * θ - 1) / (2 * (m : ℝ))) ∧
    spectralNoiseSum lam (fun _ ↦ 1) (1 / 2) = ∞ := by
  intro lam
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k ↦ by dsimp [lam]; positivity
  refine ⟨?_, ?_⟩
  · let θ : ℝ := (2 * β + 1 / 2) / 2
    have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      dsimp [θ]; constructor <;> linarith [hβ.1, hβ.2]
    have hgap : 0 < θ - 2 * β := by dsimp [θ]; linarith [hβ.2]
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (1 / θ) (1 / (θ - 2 * β)))
    have hm_ge1 : 1 ≤ m := by
      have h1_lt : (1 : ℝ) < m := by
        have h1_div : (1 : ℝ) < 1 / θ := one_lt_div hθ_mem.1 |>.mpr (by linarith [hθ_mem.2])
        exact h1_div.trans ((le_max_left _ _).trans_lt hm_gt)
      exact_mod_cast h1_lt.le
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hsum_θ : Summable (fun k ↦ (lam k) ^ (θ - 1)) :=
      (summable_rpow_dirichletLaplacian_iff hℓ).mpr hθ_mem.2
    have hsum_q : Summable (fun k ↦ (1 : ℝ) * (lam k) ^ (θ - 1)) := by simpa using hsum_θ
    have hne_top : spectralNoiseSum lam (fun _ ↦ 1) θ ≠ ∞ :=
      (spectralNoiseSum_ne_top_iff_summable θ hlam_pos (fun _ ↦ zero_le_one)).mpr hsum_q
    have hmθ_gt1 : 1 < (m : ℝ) * θ := by
      have hlt : 1 / θ < (m : ℝ) := (le_max_left _ _).trans_lt hm_gt
      exact (div_lt_iff₀ hθ_mem.1).mp hlt
    have hholder : β < ((m : ℝ) * θ - 1) / (2 * (m : ℝ)) := by
      have hlt : 1 / (θ - 2 * β) < (m : ℝ) := (le_max_right _ _).trans_lt hm_gt
      have h1 : 1 < (m : ℝ) * (θ - 2 * β) := (div_lt_iff₀ hgap).mp hlt
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact ⟨θ, hθ_mem, m, hm_ge1, hsum_θ, hne_top, hmθ_gt1, hholder⟩
  · by_contra hne
    have hsum := (spectralNoiseSum_ne_top_iff_summable (1 / 2) hlam_pos
      (fun _ ↦ zero_le_one)).mp hne
    have hsum' : Summable (fun k ↦ (lam k) ^ ((1 / 2 : ℝ) - 1)) := by simpa using hsum
    have hlt := (summable_rpow_dirichletLaplacian_iff (ℓ := ℓ) (θ := 1 / 2) hℓ).mp hsum'
    linarith

/-- Concrete `[Nontrivial]` Hilbert-space witness on `EuclideanSpace ℝ (Fin 2)`:
under $\mathbb{P} = \mathcal{N}(0, 1)$ on $\Omega = \mathbb{R}$, the non-constant process
$X_t(\omega) = \min(t, 1) \omega e_0$ has centered Gaussian increments satisfying
$\mathbb{E}[\Vert X_t - X_s \Vert^2] \le |t - s|$ ($\theta = 1$, $K = 1$), and its first-mode
observable satisfies `ProbabilityTheory.IsKolmogorovProcess` with supercritical exponents $(4, 2)$
while having strictly positive increment variance at $t = 1$. -/
theorem exists_nontrivial_hilbert_kolmogorov_process_witness :
    ∃ (P : Measure ℝ) (X : ℝ≥0 → ℝ → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      (∀ t, Measurable (X t)) ∧
      (∀ s t, IsGaussian (P.map (X t - X s))) ∧
      (∀ s t (L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))), (P.map (X t - X s))[L] = 0) ∧
      (∀ s t, MemLp (X t - X s) 2 P) ∧
      (∀ s t, ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂P ≤ 1 * |(t : ℝ) - s| ^ (1 : ℝ)) ∧
      IsKolmogorovProcess
        (fun t ω ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), X t ω⟫_ℝ) P 4 2 3 ∧
      0 < ∫ ω, ‖X 1 ω - X 0 ω‖ ^ 2 ∂P := by
  let P : Measure ℝ := gaussianReal 0 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let timeClip : ℝ≥0 → ℝ := fun t ↦ min (t : ℝ) 1
  let A : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun c ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (c • e₀)
  let X : ℝ≥0 → ℝ → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ A (timeClip t) ω
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hclip_Icc : ∀ t : ℝ≥0, timeClip t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ↦ ⟨le_min t.val_nonneg zero_le_one, min_le_right _ _⟩
  have hsub_eq : ∀ s t : ℝ≥0, X t - X s = A (timeClip t - timeClip s) := by
    intro s t; ext ω i
    simp only [Pi.sub_apply, X, A, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hmeas : ∀ t : ℝ≥0, Measurable (X t) := fun t ↦ (A (timeClip t)).continuous.measurable
  have hgauss : ∀ s t : ℝ≥0, IsGaussian (P.map (X t - X s)) := fun s t ↦ by
    rw [hsub_eq s t]
    exact isGaussian_map (μ := P) (A (timeClip t - timeClip s))
  have hmean : ∀ s t (L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      (P.map (X t - X s))[L] = 0 := by
    intro s t L
    rw [hsub_eq s t, integral_map (A (timeClip t - timeClip s)).continuous.measurable.aemeasurable
      L.continuous.aestronglyMeasurable]
    change ∫ ω : ℝ, (L.comp (A (timeClip t - timeClip s))) ω ∂(gaussianReal 0 1) = 0
    rw [integral_continuousLinearMap_gaussianReal, map_zero]
  have hmemLp : ∀ s t : ℝ≥0, MemLp (X t - X s) 2 P := fun s t ↦ by
    rw [hsub_eq s t]
    exact (A (timeClip t - timeClip s)).comp_memLp' (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hint_sq : ∫ ω : ℝ, ω ^ 2 ∂P = 1 := by
    simpa [P] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hnorm_diff : ∀ s t : ℝ≥0, ∀ ω : ℝ,
      ‖X t ω - X s ω‖ ^ 2 = (timeClip t - timeClip s) ^ 2 * ω ^ 2 := fun s t ω ↦ by
    change ‖(X t - X s) ω‖ ^ 2 = _
    rw [hsub_eq s t]
    simp only [A, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, he₀_norm, mul_one, mul_pow, sq_abs]
    ring
  have hbound : ∀ s t : ℝ≥0, ∫ ω, ‖X t ω - X s ω‖ ^ 2 ∂P ≤ 1 * |(t : ℝ) - s| ^ (1 : ℝ) := by
    intro s t
    simp_rw [hnorm_diff s t]
    rw [integral_const_mul, hint_sq, mul_one, one_mul, Real.rpow_one,
      ← sq_abs (timeClip t - timeClip s)]
    have hle1 : |timeClip t - timeClip s| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [(hclip_Icc t).2, (hclip_Icc s).1],
        by linarith [(hclip_Icc s).2, (hclip_Icc t).1]⟩
    have hsq : |timeClip t - timeClip s| ^ 2 ≤ |timeClip t - timeClip s| := by
      nlinarith [abs_nonneg (timeClip t - timeClip s)]
    have hlip : |timeClip t - timeClip s| ≤ |(t : ℝ) - s| := by
      simpa [timeClip] using abs_min_sub_min_le_max (t : ℝ) 1 (s : ℝ) 1
    exact hsq.trans hlip
  have hkol := isKolmogorovProcess_inner_of_isGaussian_sub hmeas zero_le_one
    ⟨zero_lt_one, le_rfl⟩ hgauss hmean hmemLp hbound e₀ (m := 2) (by norm_num)
  have hkol' : IsKolmogorovProcess (fun t ω ↦ ⟪e₀, X t ω⟫_ℝ) P 4 2 3 := by
    have hp : (2 : ℝ) * (2 : ℕ) = 4 := by norm_num
    have hq : ((2 : ℕ) : ℝ) * 1 = 2 := by norm_num
    have hM : (⟨((2 * 2 - 1 : ℕ)‼ : ℝ) * (1 * ‖e₀‖ ^ 2) ^ 2, by positivity⟩ : ℝ≥0) = 3 := by
      apply Nonneg.val_injective
      change (((2 * 2 - 1 : ℕ)‼ : ℝ) * (1 * ‖e₀‖ ^ 2) ^ 2) = (3 : ℝ)
      norm_num [Nat.doubleFactorial, he₀_norm]
    rwa [hp, hq, hM] at hkol
  have hpos_var : 0 < ∫ ω, ‖X 1 ω - X 0 ω‖ ^ 2 ∂P := by
    simp_rw [hnorm_diff 0 1]
    rw [integral_const_mul, hint_sq, mul_one]
    norm_num [timeClip]
  exact ⟨P, X, inferInstance, hmeas, hgauss, hmean, hmemLp, hbound, hkol', hpos_var⟩

end TemporalRegularityAndKolmogorov

end ProbabilityTheory
