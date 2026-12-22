module

public import PaperLib.Statistics.TimeSeries.Autocovariance
public import PaperLib.Statistics.TimeSeries.GaussianLinearProcess
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Simple Exponential Smoothing and Trend-Stationary Tracking

This module develops trend-stationary stochastic processes (`ProbabilityTheory.IsTrendStationary`),
recursive Simple Exponential Smoothing (SES) filters (`ProbabilityTheory.sesFilter` and the
$1$-indexed delayed estimator `ProbabilityTheory.sesSeqFromOne`), the asymptotic smoothing variance
(`ProbabilityTheory.sesAsymptoticVariance`), deterministic summation-by-parts bias bounds,
unconditional finite-horizon noise variance convergence, asymptotic mean-square tracking bounds,
and sharpness for Gaussian linear-trend processes with $\mathrm{AR}(1)$ innovations.

## Main declarations

- `ProbabilityTheory.IsTrendStationary`: trend-stationarity of $X : \mathbb{Z} \to \Omega \to
  \mathbb{R}$ around a deterministic trend $m : \mathbb{Z} \to \mathbb{R}$, with
  `isTrendStationary_def`, `isTrendStationary_iff`, and moment, covariance, shift, and constant
  closure API.
- `ProbabilityTheory.sesFilter`: recursive Simple Exponential Smoothing filter
  $S_{t + 1} = (1 - \alpha) S_t + \alpha x_t$ initialized at $S_0 = s_0$, together with
  closed-form geometric convolution, constant-input, and linearity identities.
- `ProbabilityTheory.sesSeqFromOne`: $1$-indexed delayed SES estimator initialized at $x_1$.
- `ProbabilityTheory.sesAsymptoticVariance`: asymptotic smoothing variance
  $\frac{\alpha}{2 - \alpha} \gamma(0) + \frac{2\alpha}{2 - \alpha}
  \sum_{k = 0}^{\infty} \gamma(k + 1) (1 - \alpha)^{k + 1}$.
- `ProbabilityTheory.sesFilter_sub_eq_sum_diff`, `ProbabilityTheory.abs_sesFilter_sub_le`:
  deterministic summation-by-parts bias identity and uniform increment bound.
- `ProbabilityTheory.IsWeaklyStationary.summable_autocovariance_mul_pow`,
  `ProbabilityTheory.IsWeaklyStationary.variance_sesNoise_eq`,
  `ProbabilityTheory.IsWeaklyStationary.tendsto_variance_sesNoise`: geometric autocovariance
  summability, exact finite-horizon Toeplitz variance formula, and convergence to
  `ProbabilityTheory.sesAsymptoticVariance`.
- `ProbabilityTheory.IsTrendStationary.memLp_sesFilter`,
  `ProbabilityTheory.IsTrendStationary.limsup_sesFilter_sub_sq_le`,
  `ProbabilityTheory.IsTrendStationary.eventually_sesFilter_sub_sq_lt`,
  `ProbabilityTheory.IsTrendStationary.limsup_sesSeqFromOne_sub_sq_le`: $L^2$ stability and
  asymptotic mean-square tracking bounds for general $L^2$ initializations and $1$-indexed
  delayed estimators.
- `ProbabilityTheory.ses_gaussianLinearTrend_canonical_witness`: sharpness of the tracking bound
  for Gaussian linear-trend processes on `(ℤ → ℝ, stdGaussianSeqMeasure)`.

## References

* Enrico Bernardi, Alberto Lanconelli, Christopher S. A. Lauria, *A Novel Theoretical Framework
  for Exponential Smoothing*, arXiv:2403.04345 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter
open scoped ProbabilityTheory Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### Trend-stationary processes -/

section TrendStationary

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A discrete-time real-valued stochastic process $X : \mathbb{Z} \to \Omega \to \mathbb{R}$ is
trend-stationary around a deterministic trend $m : \mathbb{Z} \to \mathbb{R}$ under $\mu$ if
the centered fluctuation process $\varepsilon_t(\omega) = X_t(\omega) - m_t$ is weakly stationary
with zero expectation at time $0$ (and hence at all times $t \in \mathbb{Z}$). -/
@[expose] def IsTrendStationary (X : ℤ → Ω → ℝ) (m : ℤ → ℝ) (μ : Measure Ω) : Prop :=
  IsWeaklyStationary (fun t ω ↦ X t ω - m t) μ ∧ ∫ ω, (X 0 ω - m 0) ∂μ = 0

/-- Definitional equality for `ProbabilityTheory.IsTrendStationary`. -/
lemma isTrendStationary_def (X : ℤ → Ω → ℝ) (m : ℤ → ℝ) (μ : Measure Ω) :
    IsTrendStationary X m μ =
      (IsWeaklyStationary (fun t ω ↦ X t ω - m t) μ ∧ ∫ ω, (X 0 ω - m 0) ∂μ = 0) :=
  rfl

/-- Unfolding equivalence characterizing `ProbabilityTheory.IsTrendStationary`. -/
@[simp, grind =]
lemma isTrendStationary_iff {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {μ : Measure Ω} :
    IsTrendStationary X m μ ↔
      IsWeaklyStationary (fun t ω ↦ X t ω - m t) μ ∧ ∫ ω, (X 0 ω - m 0) ∂μ = 0 :=
  Iff.rfl

/-- The fluctuation process $t \mapsto X_t - m_t$ of a trend-stationary process is weakly
stationary. -/
lemma IsTrendStationary.isWeaklyStationary {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {μ : Measure Ω}
    (hX : IsTrendStationary X m μ) :
    IsWeaklyStationary (fun t ω ↦ X t ω - m t) μ :=
  hX.1

/-- Every coordinate of the fluctuation process $t \mapsto X_t - m_t$ belongs to $L^2(\mu)$. -/
lemma IsTrendStationary.noise_memLp {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {μ : Measure Ω}
    (hX : IsTrendStationary X m μ) (t : ℤ) :
    MemLp (fun ω ↦ X t ω - m t) 2 μ :=
  hX.isWeaklyStationary.memLp t

/-- Every coordinate $X_t$ of a trend-stationary process on a finite measure space belongs to
$L^2(\mu)$. -/
lemma IsTrendStationary.memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ) (t : ℤ) :
    MemLp (X t) 2 μ := by
  have heq : X t = (fun ω ↦ X t ω - m t) + fun _ ↦ m t := by
    ext ω
    simp
  rw [heq]
  exact (hX.noise_memLp t).add (memLp_const (m t))

/-- Every coordinate of the fluctuation process $t \mapsto X_t - m_t$ has zero expectation under
$\mu$. -/
lemma IsTrendStationary.integral_noise_eq_zero {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {μ : Measure Ω}
    (hX : IsTrendStationary X m μ) (t : ℤ) :
    ∫ ω, (X t ω - m t) ∂μ = 0 :=
  (hX.isWeaklyStationary.integral_eq t).trans hX.2

/-- On a probability space, a trend-stationary process $X$ has expectation $\int X_t \, d\mu = m_t$
at every time $t \in \mathbb{Z}$. -/
lemma IsTrendStationary.integral_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ) (t : ℤ) :
    ∫ ω, X t ω ∂μ = m t := by
  have h1 : Integrable (fun ω ↦ X t ω - m t) μ :=
    (hX.noise_memLp t).integrable one_le_two
  have h2 : Integrable (fun _ : Ω ↦ m t) μ := integrable_const (m t)
  have heq : ∫ ω, X t ω ∂μ = (∫ ω, (X t ω - m t) ∂μ) + ∫ _ : Ω, m t ∂μ := by
    rw [← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  rw [heq, hX.integral_noise_eq_zero t, zero_add, integral_const, probReal_univ, one_smul]

/-- On a probability space, the covariance $\mathrm{Cov}_\mu(X_t, X_s)$ of a trend-stationary
process equals the lag-$(t - s)$ autocovariance of its fluctuation process $X - m$. -/
theorem IsTrendStationary.cov_eq_autocovariance {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ) (t s : ℤ) :
    cov[X t, X s; μ] = autocovariance (fun u ω ↦ X u ω - m u) μ (t - s) := by
  have ht : Integrable (fun ω ↦ X t ω - m t) μ :=
    (hX.noise_memLp t).integrable one_le_two
  have hs : Integrable (fun ω ↦ X s ω - m s) μ :=
    (hX.noise_memLp s).integrable one_le_two
  have hXt : X t = fun ω ↦ (X t ω - m t) + m t := by ext ω; ring
  have hXs : X s = fun ω ↦ (X s ω - m s) + m s := by ext ω; ring
  rw [hXt, hXs, covariance_add_const_left ht, covariance_add_const_right hs]
  exact hX.isWeaklyStationary.cov_eq_autocovariance t s

/-- Evenness of the fluctuation autocovariance $\gamma_{X - m}(-h) = \gamma_{X - m}(h)$ for a
trend-stationary process. -/
theorem IsTrendStationary.autocovariance_neg {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {μ : Measure Ω}
    (hX : IsTrendStationary X m μ) (h : ℤ) :
    autocovariance (fun u ω ↦ X u ω - m u) μ (-h) =
      autocovariance (fun u ω ↦ X u ω - m u) μ h :=
  hX.isWeaklyStationary.autocovariance_neg h

/-- Lag Cauchy–Schwarz domination $|\gamma_{X - m}(h)| \le \gamma_{X - m}(0)$ for a
trend-stationary process on a finite measure space. -/
theorem IsTrendStationary.abs_autocovariance_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ) (h : ℤ) :
    |autocovariance (fun u ω ↦ X u ω - m u) μ h| ≤
      autocovariance (fun u ω ↦ X u ω - m u) μ 0 :=
  hX.isWeaklyStationary.abs_autocovariance_le h

/-- Trend-stationarity is preserved under deterministic time shifts $t \mapsto (X_{t + k},
m_{t + k})$. -/
theorem IsTrendStationary.shift {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {μ : Measure Ω}
    (hX : IsTrendStationary X m μ) (k : ℤ) :
    IsTrendStationary (fun t ↦ X (t + k)) (fun t ↦ m (t + k)) μ := by
  refine ⟨?_, ?_⟩
  · simpa using hX.isWeaklyStationary.shift k
  · simpa using hX.integral_noise_eq_zero (0 + k)

/-- Every centered weakly stationary process is trend-stationary around the zero trend. -/
theorem IsTrendStationary.of_isWeaklyStationary_zero_mean {ε : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hε : IsWeaklyStationary ε μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0) :
    IsTrendStationary ε 0 μ := by
  simpa [isTrendStationary_iff] using ⟨hε, hmean⟩

/-- Adding a deterministic trend $m : \mathbb{Z} \to \mathbb{R}$ to a centered weakly stationary
process $\varepsilon$ yields a trend-stationary process around $m$. -/
theorem IsTrendStationary.of_add_isWeaklyStationary {ε : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hε : IsWeaklyStationary ε μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0) (m : ℤ → ℝ) :
    IsTrendStationary (fun t ω ↦ m t + ε t ω) m μ := by
  simpa [isTrendStationary_iff] using ⟨hε, hmean⟩

/-- Every deterministic constant process on a probability space is trend-stationary around the
corresponding constant trend. -/
theorem IsTrendStationary.const {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    IsTrendStationary (Function.const ℤ (Function.const Ω c)) (Function.const ℤ c) μ := by
  refine ⟨?_, by simp⟩
  convert IsWeaklyStationary.const (μ := μ) 0 using 1
  ext t ω
  simp

end TrendStationary

/-! ### Simple Exponential Smoothing filters and asymptotic variance -/

section SESFilters

/-- Recursive Simple Exponential Smoothing (SES) filter driven by a sequence $x : \mathbb{N} \to
\mathbb{R}$ with smoothing parameter $\alpha \in \mathbb{R}$ and initial state $s_0 \in \mathbb{R}$:
$S_0 = s_0$ and $S_{t + 1} = (1 - \alpha) S_t + \alpha x_t$. -/
@[expose] def sesFilter (α s₀ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => s₀
  | t + 1 => (1 - α) * sesFilter α s₀ x t + α * x t

/-- Definitional characterization of `ProbabilityTheory.sesFilter`. -/
lemma sesFilter_def (α s₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    sesFilter α s₀ x t = match t with
      | 0 => s₀
      | k + 1 => (1 - α) * sesFilter α s₀ x k + α * x k := by
  cases t <;> rfl

/-- Initial value `sesFilter α s₀ x 0 = s₀`. -/
@[simp, grind =]
lemma sesFilter_zero (α s₀ : ℝ) (x : ℕ → ℝ) :
    sesFilter α s₀ x 0 = s₀ := rfl

/-- One-step recursion `sesFilter α s₀ x (t + 1) = (1 - α) * sesFilter α s₀ x t + α * x t`. -/
@[simp, grind =]
lemma sesFilter_succ (α s₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    sesFilter α s₀ x (t + 1) = (1 - α) * sesFilter α s₀ x t + α * x t := rfl

/-- Error-correction form of the SES recursion:
$S_{t + 1} = S_t + \alpha (x_t - S_t)$. -/
lemma sesFilter_eq_add_mul_sub (α s₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    sesFilter α s₀ x (t + 1) = sesFilter α s₀ x t + α * (x t - sesFilter α s₀ x t) := by
  rw [sesFilter_succ]
  ring

/-- Closed-form geometric convolution representation of `ProbabilityTheory.sesFilter`:
$S_t = (1 - \alpha)^t s_0 + \alpha \sum_{j = 0}^{t - 1} (1 - \alpha)^{t - 1 - j} x_j$. -/
theorem sesFilter_eq_sum (α s₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    sesFilter α s₀ x t =
      (1 - α) ^ t * s₀ + α * ∑ j ∈ Finset.range t, (1 - α) ^ (t - 1 - j) * x j := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsum :
        (1 - α) * (α * ∑ j ∈ Finset.range t, (1 - α) ^ (t - 1 - j) * x j) =
          α * ∑ j ∈ Finset.range t, (1 - α) ^ (t + 1 - 1 - j) * x j := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < t := Finset.mem_range.mp hj
      rw [show t + 1 - 1 - j = (t - 1 - j) + 1 by omega, pow_succ']
      ring
    rw [sesFilter_succ, ih, mul_add, hsum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    ring

/-- Evaluation of `ProbabilityTheory.sesFilter` on a constant input sequence $x_t \equiv c$:
$S_t = (1 - \alpha)^t s_0 + (1 - (1 - \alpha)^t) c$. -/
theorem sesFilter_const (α s₀ c : ℝ) (t : ℕ) :
    sesFilter α s₀ (fun _ ↦ c) t = (1 - α) ^ t * s₀ + (1 - (1 - α) ^ t) * c := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sesFilter_succ, ih, pow_succ']
    ring

/-- Additivity of `ProbabilityTheory.sesFilter` in the pair `(s₀, x)`. -/
lemma sesFilter_add (α s₀ s₁ : ℝ) (x y : ℕ → ℝ) (t : ℕ) :
    sesFilter α (s₀ + s₁) (x + y) t = sesFilter α s₀ x t + sesFilter α s₁ y t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sesFilter_succ, Pi.add_apply, ih]
    ring

/-- Scalar homogeneity of `ProbabilityTheory.sesFilter` in the pair `(s₀, x)`. -/
lemma sesFilter_smul (α c s₀ : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    sesFilter α (c * s₀) (c • x) t = c * sesFilter α s₀ x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sesFilter_succ, Pi.smul_apply, smul_eq_mul, ih]
    ring

/-- Delayed $1$-indexed Simple Exponential Smoothing sequence initialized at $x_1$:
$\hat{m}_0 = \hat{m}_1 = x_1$ and $\hat{m}_{t + 1} = (1 - \alpha) \hat{m}_t + \alpha x_t$
for all $t \ge 1$. -/
@[expose] def sesSeqFromOne (α : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 1
  | t + 1 => sesFilter α (x 1) (fun k ↦ x (k + 1)) t

/-- Definitional characterization of `ProbabilityTheory.sesSeqFromOne`. -/
lemma sesSeqFromOne_def (α : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    sesSeqFromOne α x t = match t with
      | 0 => x 1
      | k + 1 => sesFilter α (x 1) (fun j ↦ x (j + 1)) k := by
  cases t <;> rfl

/-- Evaluation of `ProbabilityTheory.sesSeqFromOne` at index $0$. -/
@[simp, grind =]
lemma sesSeqFromOne_zero (α : ℝ) (x : ℕ → ℝ) :
    sesSeqFromOne α x 0 = x 1 := rfl

/-- Evaluation of `ProbabilityTheory.sesSeqFromOne` at index $1$. -/
@[simp, grind =]
lemma sesSeqFromOne_one (α : ℝ) (x : ℕ → ℝ) :
    sesSeqFromOne α x 1 = x 1 := rfl

/-- One-step recursion for `ProbabilityTheory.sesSeqFromOne` at positive indices $t \ge 1$:
$\hat{m}_{t + 1} = (1 - \alpha) \hat{m}_t + \alpha x_t$. -/
lemma sesSeqFromOne_succ_of_pos (α : ℝ) (x : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    sesSeqFromOne α x (t + 1) = (1 - α) * sesSeqFromOne α x t + α * x t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Shift relation identifying `sesSeqFromOne α x (t + 1)` with `sesFilter` on the shifted
sequence $k \mapsto x_{k + 1}$ initialized at $x_1$. -/
lemma sesSeqFromOne_succ_eq_sesFilter (α : ℝ) (x : ℕ → ℝ) (t : ℕ) :
    sesSeqFromOne α x (t + 1) = sesFilter α (x 1) (fun k ↦ x (k + 1)) t :=
  rfl

/-- Closed-form geometric convolution representation of `ProbabilityTheory.sesSeqFromOne` for all
indices $t \ge 1$:
$\hat{m}_t = (1 - \alpha)^{t - 1} x_1 + \alpha \sum_{j = 1}^{t - 1} (1 - \alpha)^{t - 1 - j} x_j$.
-/
theorem sesSeqFromOne_eq_sum (α : ℝ) (x : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    sesSeqFromOne α x t =
      (1 - α) ^ (t - 1) * x 1 +
        α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * x j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [sesSeqFromOne_succ_eq_sesFilter, sesFilter_eq_sum]
  simp only [Nat.add_sub_cancel]
  congr 2
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
    (fun a _ b _ hab ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
      by have := Finset.mem_Ico.mp hj; omega⟩)
    (fun j _ ↦ by congr 2; omega)

/-- Asymptotic smoothing variance $\sigma_{\mathrm{SES}}^2(\gamma, \alpha) :=
\frac{\alpha}{2 - \alpha} \gamma(0) + \frac{2\alpha}{2 - \alpha}
\sum_{k = 0}^{\infty} \gamma(k + 1) (1 - \alpha)^{k + 1}$ associated with an autocovariance
sequence $\gamma : \mathbb{Z} \to \mathbb{R}$ and smoothing parameter $\alpha \in (0, 1]$. -/
@[expose] noncomputable def sesAsymptoticVariance (γ : ℤ → ℝ) (α : ℝ) : ℝ :=
  α / (2 - α) * γ 0 + 2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)

/-- Definitional equality for `ProbabilityTheory.sesAsymptoticVariance`. -/
lemma sesAsymptoticVariance_def (γ : ℤ → ℝ) (α : ℝ) :
    sesAsymptoticVariance γ α =
      α / (2 - α) * γ 0 + 2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1) :=
  rfl

end SESFilters

/-! ### Deterministic bias identity and Lipschitz trend bound -/

section DeterministicBias

/-- **Summation-by-parts deterministic tracking bias identity.** For every $\alpha, s_0 \in
\mathbb{R}$, sequence $m : \mathbb{N} \to \mathbb{R}$, and $t \in \mathbb{N}$,
$$S_{t + 1}^{(m)} - m_t = (1 - \alpha)^{t + 1}(s_0 - m_0) -
\sum_{h = 0}^{t - 1} (1 - \alpha)^{t - h} (m_{h + 1} - m_h).$$ -/
theorem sesFilter_sub_eq_sum_diff (α s₀ : ℝ) (m : ℕ → ℝ) (t : ℕ) :
    sesFilter α s₀ m (t + 1) - m t =
      (1 - α) ^ (t + 1) * (s₀ - m 0) -
        ∑ h ∈ Finset.range t, (1 - α) ^ (t - h) * (m (h + 1) - m h) := by
  induction t with
  | zero =>
    simp only [sesFilter_succ, sesFilter_zero, zero_add, pow_one, Finset.range_zero,
      Finset.sum_empty, sub_zero]
    ring
  | succ t ih =>
    have hstep : sesFilter α s₀ m (t + 2) - m (t + 1) =
        (1 - α) * (sesFilter α s₀ m (t + 1) - m t) -
          (1 - α) * (m (t + 1) - m t) := by
      rw [sesFilter_succ]
      ring
    rw [hstep, ih, Finset.sum_range_succ]
    have hpow : ∀ h ∈ Finset.range t,
        (1 - α) * ((1 - α) ^ (t - h) * (m (h + 1) - m h)) =
          (1 - α) ^ (t + 1 - h) * (m (h + 1) - m h) := by
      intro h hh
      have hh_lt : h < t := Finset.mem_range.mp hh
      rw [show t + 1 - h = (t - h) + 1 by omega, pow_succ']
      ring
    rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl hpow]
    simp only [Nat.add_sub_cancel_left, pow_one]
    ring

private lemma sum_range_one_sub_pow_sub {α : ℝ} (hα0 : α ≠ 0) (t : ℕ) :
    ∑ h ∈ Finset.range t, (1 - α) ^ (t - h) = ((1 - α) / α) * (1 - (1 - α) ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hpow : ∀ h ∈ Finset.range t,
        (1 - α) ^ (t + 1 - h) = (1 - α) * (1 - α) ^ (t - h) := by
      intro h hh
      have hh_lt : h < t := Finset.mem_range.mp hh
      rw [show t + 1 - h = (t - h) + 1 by omega, pow_succ']
    rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, ih]
    simp only [Nat.add_sub_cancel_left, pow_one]
    field_simp [hα0]
    ring

/-- **Finite-sample deterministic Lipschitz bias bound.** For $0 < \alpha < 1$ and $K \ge 0$, if
$|m_{h + 1} - m_h| \le K$ for all $h < t$, then
$$|S_{t + 1}^{(m)} - m_t| \le (1 - \alpha)^{t + 1}|s_0 - m_0| +
K \frac{1 - \alpha}{\alpha}\bigl(1 - (1 - \alpha)^t\bigr).$$ -/
theorem abs_sesFilter_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s₀ : ℝ) (m : ℕ → ℝ)
    {K : ℝ} (hK0 : 0 ≤ K) {t : ℕ} (hm : ∀ h < t, |m (h + 1) - m h| ≤ K) :
    |sesFilter α s₀ m (t + 1) - m t| ≤
      (1 - α) ^ (t + 1) * |s₀ - m 0| + K * ((1 - α) / α) * (1 - (1 - α) ^ t) := by
  have h1α : 0 ≤ 1 - α := by linarith
  rw [sesFilter_sub_eq_sum_diff]
  have hsum_le :
      |∑ h ∈ Finset.range t, (1 - α) ^ (t - h) * (m (h + 1) - m h)| ≤
        K * ((1 - α) / α) * (1 - (1 - α) ^ t) := by
    have hterm : ∀ h ∈ Finset.range t,
        |(1 - α) ^ (t - h) * (m (h + 1) - m h)| ≤ K * (1 - α) ^ (t - h) := by
      intro h hh
      rw [abs_mul, abs_pow, abs_of_nonneg h1α, mul_comm]
      exact mul_le_mul_of_nonneg_right (hm h (Finset.mem_range.mp hh)) (pow_nonneg h1α _)
    have hsum_eq : ∑ h ∈ Finset.range t, (1 - α) ^ (t - h) =
        ((1 - α) / α) * (1 - (1 - α) ^ t) :=
      sum_range_one_sub_pow_sub hα0.ne' t
    calc |∑ h ∈ Finset.range t, (1 - α) ^ (t - h) * (m (h + 1) - m h)|
        ≤ ∑ h ∈ Finset.range t, |(1 - α) ^ (t - h) * (m (h + 1) - m h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Finset.range t, K * (1 - α) ^ (t - h) := Finset.sum_le_sum hterm
      _ = K * ∑ h ∈ Finset.range t, (1 - α) ^ (t - h) := (Finset.mul_sum _ _ _).symm
      _ ≤ K * (((1 - α) / α) * (1 - (1 - α) ^ t)) :=
          mul_le_mul_of_nonneg_left hsum_eq.le hK0
      _ = K * ((1 - α) / α) * (1 - (1 - α) ^ t) := (mul_assoc _ _ _).symm
  calc |(1 - α) ^ (t + 1) * (s₀ - m 0) -
          ∑ h ∈ Finset.range t, (1 - α) ^ (t - h) * (m (h + 1) - m h)|
      ≤ |(1 - α) ^ (t + 1) * (s₀ - m 0)| +
          |∑ h ∈ Finset.range t, (1 - α) ^ (t - h) * (m (h + 1) - m h)| := abs_sub _ _
    _ = (1 - α) ^ (t + 1) * |s₀ - m 0| +
          |∑ h ∈ Finset.range t, (1 - α) ^ (t - h) * (m (h + 1) - m h)| := by
        rw [abs_mul, abs_pow, abs_of_nonneg h1α]
    _ ≤ (1 - α) ^ (t + 1) * |s₀ - m 0| + K * ((1 - α) / α) * (1 - (1 - α) ^ t) := by
        gcongr

end DeterministicBias

/-! ### Geometric autocovariance summability and noise filter variance -/

section NoiseVariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Geometric autocovariance summability.** For every weakly stationary process $\varepsilon$ on a
finite measure space and every smoothing parameter $0 < \alpha < 1$, the geometrically damped lag
autocovariances $k \mapsto \gamma_\varepsilon(k + 1) (1 - \alpha)^{k + 1}$ are summable. -/
theorem IsWeaklyStationary.summable_autocovariance_mul_pow {μ : Measure Ω} [IsFiniteMeasure μ]
    {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Summable (fun k : ℕ ↦ autocovariance ε μ (k + 1 : ℤ) * (1 - α) ^ (k + 1)) := by
  have h1α0 : 0 ≤ 1 - α := by linarith
  have h1α1 : 1 - α < 1 := by linarith
  have hgeom : Summable (fun k : ℕ ↦ autocovariance ε μ 0 * ((1 - α) * (1 - α) ^ k)) :=
    ((summable_geometric_of_lt_one h1α0 h1α1).mul_left (1 - α)).mul_left
      (autocovariance ε μ 0)
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h1α0, pow_succ']
  gcongr
  exact hε.abs_autocovariance_le (k + 1 : ℤ)

private lemma sum_range_sq_split (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, f j k =
      (∑ k ∈ Finset.range n, f k k) +
        ∑ d ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - d), (f k (k + d) + f (k + d) k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∀ j ∈ Finset.range n,
        (∑ k ∈ Finset.range (n + 1), f j k) = (∑ k ∈ Finset.range n, f j k) + f j n :=
      fun j _ ↦ Finset.sum_range_succ (f j) n
    have hcol : ∑ k ∈ Finset.range n, (f k n + f n k) =
        ∑ d ∈ Finset.Ico 1 (n + 1), (f (n - d) n + f n (n - d)) := by
      refine Finset.sum_bij (fun k _ ↦ n - k)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hk; omega,
          by have := Finset.mem_range.mp hk; omega⟩)
        (fun a ha b hb hab ↦ by
          have ha' := Finset.mem_range.mp ha
          have hb' := Finset.mem_range.mp hb
          omega)
        (fun d hd ↦ ⟨n - d, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hd; omega),
          by have := Finset.mem_Ico.mp hd; omega⟩)
        (fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          rw [show n - (n - k) = k by omega])
    have hext : ∑ d ∈ Finset.Ico 1 n,
          ∑ k ∈ Finset.range (n - d), (f k (k + d) + f (k + d) k) =
        ∑ d ∈ Finset.Ico 1 (n + 1),
          ∑ k ∈ Finset.range (n - d), (f k (k + d) + f (k + d) k) := by
      have hsub : Finset.Ico 1 n ⊆ Finset.Ico 1 (n + 1) :=
        Finset.Ico_subset_Ico_right (Nat.le_succ n)
      refine Finset.sum_subset hsub fun d hd hdn ↦ ?_
      have hdn_eq : d = n := by
        simp only [Finset.mem_Ico, not_and, not_lt] at hd hdn
        omega
      subst hdn_eq
      simp
    have hcomb :
        (∑ d ∈ Finset.Ico 1 (n + 1),
            ∑ k ∈ Finset.range (n - d), (f k (k + d) + f (k + d) k)) +
          ∑ d ∈ Finset.Ico 1 (n + 1), (f (n - d) n + f n (n - d)) =
          ∑ d ∈ Finset.Ico 1 (n + 1),
            ∑ k ∈ Finset.range (n + 1 - d), (f k (k + d) + f (k + d) k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
      have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hd).2
      rw [show n + 1 - d = (n - d) + 1 by omega, Finset.sum_range_succ,
        show n - d + d = n by omega]
    calc ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), f j k
        = (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n + 1), f j k) +
            ∑ k ∈ Finset.range (n + 1), f n k := Finset.sum_range_succ _ n
      _ = (∑ j ∈ Finset.range n, ((∑ k ∈ Finset.range n, f j k) + f j n)) +
            ((∑ k ∈ Finset.range n, f n k) + f n n) := by
          rw [Finset.sum_congr rfl hrow, Finset.sum_range_succ]
      _ = (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, f j k) + f n n +
            ∑ k ∈ Finset.range n, (f k n + f n k) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          ring
      _ = (∑ k ∈ Finset.range n, f k k) + f n n +
            ((∑ d ∈ Finset.Ico 1 (n + 1),
                ∑ k ∈ Finset.range (n - d), (f k (k + d) + f (k + d) k)) +
              ∑ d ∈ Finset.Ico 1 (n + 1), (f (n - d) n + f n (n - d))) := by
          rw [ih, hext, hcol]
          ring
      _ = (∑ k ∈ Finset.range (n + 1), f k k) +
            ∑ d ∈ Finset.Ico 1 (n + 1),
              ∑ k ∈ Finset.range (n + 1 - d), (f k (k + d) + f (k + d) k) := by
          rw [Finset.sum_range_succ, hcomb]

/-- Expectation of the exponentially weighted noise filter vanishes when $\varepsilon$ is centered
weakly stationary. -/
lemma IsWeaklyStationary.integral_sesNoise_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0)
    (α : ℝ) (t : ℕ) :
    ∫ ω, α * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ k * ε ((t : ℤ) - k) ω ∂μ = 0 := by
  rw [integral_const_mul, integral_finsetSum]
  · simp only [integral_const_mul, (hε.integral_eq _).trans hmean, mul_zero,
      Finset.sum_const_zero]
  · intro k _
    exact ((hε.memLp _).const_mul _).integrable one_le_two

/-- **Exact finite-horizon Toeplitz variance identity for the SES noise filter.** For a centered
weakly stationary process $\varepsilon$ on a probability space and $0 < \alpha < 1$,
$$\mathrm{Var}\!\left(\alpha \sum_{k = 0}^{t} (1 - \alpha)^k \varepsilon_{t - k}\right) =
\frac{\alpha}{2 - \alpha}\bigl(1 - (1 - \alpha)^{2(t + 1)}\bigr)\gamma_\varepsilon(0) +
\frac{2\alpha}{2 - \alpha} \sum_{d = 1}^{t} \gamma_\varepsilon(d)(1 - \alpha)^d
\bigl(1 - (1 - \alpha)^{2(t + 1 - d)}\bigr).$$ -/
theorem IsWeaklyStationary.variance_sesNoise_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℕ) :
    Var[fun ω ↦ α * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ k * ε ((t : ℤ) - k) ω; μ] =
      α / (2 - α) * (1 - (1 - α) ^ (2 * (t + 1))) * autocovariance ε μ 0 +
        2 * α / (2 - α) * ∑ d ∈ Finset.Ico 1 (t + 1),
          autocovariance ε μ (d : ℤ) * (1 - α) ^ d * (1 - (1 - α) ^ (2 * (t + 1 - d))) := by
  let V : Ω → ℝ := fun ω ↦ α * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ k * ε ((t : ℤ) - k) ω
  have hV_mem : MemLp V 2 μ := by
    have hsum : V = ∑ k ∈ Finset.range (t + 1),
        fun ω ↦ (α * (1 - α) ^ k) * ε ((t : ℤ) - k) ω := by
      ext ω
      simp only [V, Finset.sum_apply, Finset.mul_sum, mul_assoc]
    rw [hsum]
    exact memLp_finsetSum' (Finset.range (t + 1)) fun k _ ↦ (hε.memLp _).const_mul _
  have hV_mean : ∫ ω, V ω ∂μ = 0 := hε.integral_sesNoise_eq_zero hmean α t
  have hvar_sq : Var[V; μ] = ∫ ω, (V ω) ^ 2 ∂μ := by
    rw [variance_eq_sub hV_mem, hV_mean]
    simp [Pi.pow_apply]
  have hint : ∀ j ∈ Finset.range (t + 1), ∀ k ∈ Finset.range (t + 1),
      Integrable (fun ω ↦ ((1 - α) ^ j * ε ((t : ℤ) - j) ω) *
        ((1 - α) ^ k * ε ((t : ℤ) - k) ω)) μ :=
    fun j _ k _ ↦ ((hε.memLp _).const_mul _).integrable_mul ((hε.memLp _).const_mul _)
  have hcov_int : ∀ j k : ℕ,
      ∫ ω, ε ((t : ℤ) - j) ω * ε ((t : ℤ) - k) ω ∂μ =
        autocovariance ε μ ((k : ℤ) - (j : ℤ)) := fun j k ↦ by
    have hc := covariance_eq_sub (hε.memLp ((t : ℤ) - j)) (hε.memLp ((t : ℤ) - k))
    have hj0 : ∫ ω, ε ((t : ℤ) - j) ω ∂μ = 0 := (hε.integral_eq _).trans hmean
    have hk0 : ∫ ω, ε ((t : ℤ) - k) ω ∂μ = 0 := (hε.integral_eq _).trans hmean
    have hmul : (ε ((t : ℤ) - j) * ε ((t : ℤ) - k)) =
        fun ω ↦ ε ((t : ℤ) - j) ω * ε ((t : ℤ) - k) ω := rfl
    rw [hj0, hk0, mul_zero, sub_zero, hmul] at hc
    rw [← hc, hε.cov_eq_autocovariance]
    congr 1
    ring
  have hsq_expand : Var[V; μ] =
      α ^ 2 * ∑ j ∈ Finset.range (t + 1), ∑ k ∈ Finset.range (t + 1),
        (1 - α) ^ j * (1 - α) ^ k * autocovariance ε μ ((k : ℤ) - (j : ℤ)) := by
    rw [hvar_sq]
    have hVsq : (fun ω ↦ (V ω) ^ 2) = fun ω ↦
        α ^ 2 * ∑ j ∈ Finset.range (t + 1), ∑ k ∈ Finset.range (t + 1),
          ((1 - α) ^ j * ε ((t : ℤ) - j) ω) * ((1 - α) ^ k * ε ((t : ℤ) - k) ω) := by
      ext ω
      dsimp only [V]
      rw [sq, show ∀ a S : ℝ, (a * S) * (a * S) = a ^ 2 * (S * S) from fun a S ↦ by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    rw [hVsq, integral_const_mul,
      integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ hint j hj k hk]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun k hk ↦ hint j hj k hk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun ω ↦ ((1 - α) ^ j * ε ((t : ℤ) - j) ω) *
          ((1 - α) ^ k * ε ((t : ℤ) - k) ω)) =
        fun ω ↦ ((1 - α) ^ j * (1 - α) ^ k) *
          (ε ((t : ℤ) - j) ω * ε ((t : ℤ) - k) ω) := by
      ext ω
      ring
    rw [hmul, integral_const_mul, hcov_int]
  rw [hsq_expand, sum_range_sq_split (t + 1)]
  have hr2_ne : (1 - α) ^ 2 ≠ 1 := by nlinarith
  have hden_ne : (1 - α) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_ne
  have h2α_ne : 2 - α ≠ 0 := by linarith
  have hdiag :
      α ^ 2 * (∑ k ∈ Finset.range (t + 1),
          (1 - α) ^ k * (1 - α) ^ k * autocovariance ε μ ((k : ℤ) - (k : ℤ))) =
        α / (2 - α) * (1 - (1 - α) ^ (2 * (t + 1))) * autocovariance ε μ 0 := by
    have hterm : ∀ k : ℕ, (1 - α) ^ k * (1 - α) ^ k * autocovariance ε μ ((k : ℤ) - (k : ℤ)) =
        ((1 - α) ^ 2) ^ k * autocovariance ε μ 0 := fun k ↦ by
      rw [sub_self, ← pow_add, show k + k = 2 * k by omega, pow_mul]
    simp_rw [hterm, ← Finset.sum_mul, geom_sum_eq hr2_ne, ← pow_mul]
    field_simp [hα0.ne', h2α_ne, hden_ne]
    ring
  have hoff :
      α ^ 2 * (∑ d ∈ Finset.Ico 1 (t + 1), ∑ k ∈ Finset.range (t + 1 - d),
          ((1 - α) ^ k * (1 - α) ^ (k + d) * autocovariance ε μ (((k + d : ℕ) : ℤ) - (k : ℤ)) +
           (1 - α) ^ (k + d) * (1 - α) ^ k *
             autocovariance ε μ ((k : ℤ) - ((k + d : ℕ) : ℤ)))) =
        2 * α / (2 - α) * ∑ d ∈ Finset.Ico 1 (t + 1),
          autocovariance ε μ (d : ℤ) * (1 - α) ^ d * (1 - (1 - α) ^ (2 * (t + 1 - d))) := by
    have hinner : ∀ d ∈ Finset.Ico 1 (t + 1),
        (∑ k ∈ Finset.range (t + 1 - d),
          ((1 - α) ^ k * (1 - α) ^ (k + d) * autocovariance ε μ (((k + d : ℕ) : ℤ) - (k : ℤ)) +
           (1 - α) ^ (k + d) * (1 - α) ^ k *
             autocovariance ε μ ((k : ℤ) - ((k + d : ℕ) : ℤ)))) =
          2 * autocovariance ε μ (d : ℤ) * (1 - α) ^ d *
            ((((1 - α) ^ 2) ^ (t + 1 - d) - 1) / ((1 - α) ^ 2 - 1)) := by
      intro d _
      have hterm : ∀ k : ℕ,
          (1 - α) ^ k * (1 - α) ^ (k + d) * autocovariance ε μ (((k + d : ℕ) : ℤ) - (k : ℤ)) +
            (1 - α) ^ (k + d) * (1 - α) ^ k *
              autocovariance ε μ ((k : ℤ) - ((k + d : ℕ) : ℤ)) =
          (2 * autocovariance ε μ (d : ℤ) * (1 - α) ^ d) * ((1 - α) ^ 2) ^ k := fun k ↦ by
        rw [show ((k + d : ℕ) : ℤ) - (k : ℤ) = (d : ℤ) by omega,
          show (k : ℤ) - ((k + d : ℕ) : ℤ) = -(d : ℤ) by omega,
          hε.autocovariance_neg (d : ℤ), ← pow_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq hr2_ne]
    rw [Finset.sum_congr rfl hinner, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← pow_mul]
    field_simp [hα0.ne', h2α_ne, hden_ne]
    ring
  rw [mul_add, hdiag, hoff]

/-- **Convergence of finite-horizon SES noise variance to the asymptotic smoothing variance.**
For every centered weakly stationary process $\varepsilon$ on a probability space and every $0 <
\alpha < 1$,
$$\lim_{t \to \infty} \mathrm{Var}\!\left(\alpha \sum_{k = 0}^{t} (1 - \alpha)^k
\varepsilon_{t - k}\right) = \sigma_{\mathrm{SES}}^2(\gamma_\varepsilon, \alpha).$$ -/
theorem IsWeaklyStationary.tendsto_variance_sesNoise {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto
      (fun t : ℕ ↦
        Var[fun ω ↦ α * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ k * ε ((t : ℤ) - k) ω; μ])
      atTop (𝓝 (sesAsymptoticVariance (autocovariance ε μ) α)) := by
  simp_rw [hε.variance_sesNoise_eq hmean hα0 hα1]
  rw [sesAsymptoticVariance_def]
  have hr2_0 : 0 ≤ (1 - α) ^ 2 := sq_nonneg (1 - α)
  have hr2_1 : (1 - α) ^ 2 < 1 := by nlinarith
  have hdiag : Tendsto
      (fun t : ℕ ↦ α / (2 - α) * (1 - (1 - α) ^ (2 * (t + 1))) * autocovariance ε μ 0)
      atTop (𝓝 (α / (2 - α) * autocovariance ε μ 0)) := by
    have hpow : Tendsto (fun t : ℕ ↦ (1 - α) ^ (2 * (t + 1))) atTop (𝓝 0) := by
      simp_rw [pow_mul]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_0 hr2_1).comp (tendsto_add_atTop_nat 1)
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul
      (α / (2 - α))).mul_const (autocovariance ε μ 0)
  let F : ℕ → ℕ → ℝ := fun t k ↦
    if k < t then
      autocovariance ε μ (k + 1 : ℤ) * (1 - α) ^ (k + 1) * (1 - (1 - α) ^ (2 * (t - k)))
    else 0
  have hsum_eq : ∀ t : ℕ,
      (∑ d ∈ Finset.Ico 1 (t + 1),
        autocovariance ε μ (d : ℤ) * (1 - α) ^ d * (1 - (1 - α) ^ (2 * (t + 1 - d)))) =
      ∑' k : ℕ, F t k := fun t ↦ by
    have htsum : ∑' k : ℕ, F t k = ∑ k ∈ Finset.range t, F t k :=
      tsum_eq_sum fun k hk ↦ ite_eq_right (Finset.mem_range.not.mp hk)
    rw [htsum]
    refine Finset.sum_bij (fun d _ ↦ d - 1)
      (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hd; omega))
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Ico.mp ha
        have hb' := Finset.mem_Ico.mp hb
        omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by omega⟩)
      (fun d hd ↦ ?_)
    have hd' := Finset.mem_Ico.mp hd
    have hk_lt : d - 1 < t := by omega
    dsimp only [F]
    rw [ite_eq_left hk_lt]
    have h1 : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by omega
    have h2 : d - 1 + 1 = d := by omega
    have h3 : t + 1 - d = t - (d - 1) := by omega
    rw [h1, h2, h3]
  have hbound_sum :
      Summable (fun k : ℕ ↦ |autocovariance ε μ (k + 1 : ℤ) * (1 - α) ^ (k + 1)|) :=
    (hε.summable_autocovariance_mul_pow hα0 hα1).abs
  have hdom : Tendsto (fun t : ℕ ↦ ∑' k : ℕ, F t k) atTop
      (𝓝 (∑' k : ℕ, autocovariance ε μ (k + 1 : ℤ) * (1 - α) ^ (k + 1))) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k ↦ ?_)
      (Eventually.of_forall fun t k ↦ ?_)
    · have hpow : Tendsto (fun t : ℕ ↦ (1 - α) ^ (2 * (t - k))) atTop (𝓝 0) := by
        simp_rw [pow_mul]
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_0 hr2_1).comp (tendsto_sub_atTop_nat k)
      have hlin : Tendsto
          (fun t : ℕ ↦
            autocovariance ε μ (k + 1 : ℤ) * (1 - α) ^ (k + 1) * (1 - (1 - α) ^ (2 * (t - k))))
          atTop (𝓝 (autocovariance ε μ (k + 1 : ℤ) * (1 - α) ^ (k + 1))) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul
          (autocovariance ε μ (k + 1 : ℤ) * (1 - α) ^ (k + 1))
      refine hlin.congr' ?_
      filter_upwards [eventually_gt_atTop k] with t ht
      exact (ite_eq_left ht).symm
    · dsimp only [F]
      split_ifs with hlt
      · have h0 : 0 ≤ 1 - (1 - α) ^ (2 * (t - k)) := by
          rw [sub_nonneg, pow_mul]
          exact pow_le_one₀ hr2_0 hr2_1.le
        have h1 : 1 - (1 - α) ^ (2 * (t - k)) ≤ 1 :=
          sub_le_self 1 (pow_nonneg (by linarith) _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        exact mul_le_of_le_one_right (abs_nonneg _) h1
      · rw [Real.norm_eq_abs, abs_zero]
        exact abs_nonneg _
  simp_rw [hsum_eq]
  exact hdiag.add (hdom.const_mul (2 * α / (2 - α)))

end NoiseVariance

/-! ### Mean-square trend tracking for Simple Exponential Smoothing -/

section MeanSquareTracking

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For every trend-stationary process $X$ on a finite measure space and every square-integrable
initial state $S_0 \in L^2(\mu)$, every iterate of `ProbabilityTheory.sesFilter` belongs to
$L^2(\mu)$. -/
theorem IsTrendStationary.memLp_sesFilter {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ) (α : ℝ)
    {S₀ : Ω → ℝ} (hS₀ : MemLp S₀ 2 μ) (t : ℕ) :
    MemLp (fun ω ↦ sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) t) 2 μ := by
  induction t with
  | zero => simpa using hS₀
  | succ t ih =>
    have heq : (fun ω ↦ sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1)) =
        (1 - α) • (fun ω ↦ sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) t) + α • X (t : ℤ) := by
      ext ω
      simp [sesFilter_succ]
    rw [heq]
    exact (ih.const_smul (1 - α)).add ((hX.memLp (t : ℤ)).const_smul α)

private lemma IsTrendStationary.exists_sesFilter_mse_decomp {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ)
    {S₀ : Ω → ℝ} (hS₀ : MemLp S₀ 2 μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ W : ℕ → ℝ,
      (∀ t : ℕ,
        ∫ ω, (sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2 ∂μ =
          (sesFilter α (∫ ω, S₀ ω ∂μ) (fun k ↦ m (k : ℤ)) (t + 1) - m (t : ℤ)) ^ 2 + W t) ∧
      Tendsto W atTop
        (𝓝 (sesAsymptoticVariance (autocovariance (fun t ω ↦ X t ω - m t) μ) α)) := by
  let ε : ℤ → Ω → ℝ := fun u ω ↦ X u ω - m u
  let s₀ : ℝ := ∫ ω, S₀ ω ∂μ
  let mNat : ℕ → ℝ := fun k ↦ m (k : ℤ)
  let b : ℕ → ℝ := fun t ↦ sesFilter α s₀ mNat (t + 1) - mNat t
  let U : ℕ → Ω → ℝ := fun t ω ↦ (1 - α) ^ (t + 1) * (S₀ ω - s₀)
  let V : ℕ → Ω → ℝ := fun t ω ↦
    α * ∑ k ∈ Finset.range (t + 1), (1 - α) ^ k * ε ((t : ℤ) - k) ω
  let W : ℕ → ℝ := fun t ↦ ∫ ω, (U t ω + V t ω) ^ 2 ∂μ
  have hS₀_cent : MemLp (fun ω ↦ S₀ ω - s₀) 2 μ := hS₀.sub (memLp_const s₀)
  have hV_mem : ∀ t : ℕ, MemLp (V t) 2 μ := fun t ↦ by
    have hsum : V t = ∑ k ∈ Finset.range (t + 1),
        fun ω ↦ (α * (1 - α) ^ k) * ε ((t : ℤ) - k) ω := by
      ext ω
      simp only [V, Finset.sum_apply, Finset.mul_sum, mul_assoc]
    rw [hsum]
    exact memLp_finsetSum' (Finset.range (t + 1)) fun k _ ↦ (hX.noise_memLp _).const_mul _
  refine ⟨W, fun t ↦ ?_, ?_⟩
  · have hdecomp : ∀ ω : Ω,
        sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ) =
          b t + (U t ω + V t ω) := fun ω ↦ by
      rw [sesFilter_eq_sum]
      have hm_sum : sesFilter α s₀ mNat (t + 1) =
          (1 - α) ^ (t + 1) * s₀ +
            α * ∑ j ∈ Finset.range (t + 1), (1 - α) ^ (t - j) * m (j : ℤ) := by
        rw [sesFilter_eq_sum]
        rfl
      have hV_eq : V t ω =
          α * ∑ j ∈ Finset.range (t + 1), (1 - α) ^ (t - j) * ε (j : ℤ) ω := by
        dsimp only [V]
        congr 1
        rw [← Finset.sum_range_reflect (fun j ↦ (1 - α) ^ (t - j) * ε (j : ℤ) ω) (t + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < t + 1 := Finset.mem_range.mp hk
        rw [show t + 1 - 1 - k = t - k by omega, show t - (t - k) = k by omega,
          show ((t - k : ℕ) : ℤ) = (t : ℤ) - (k : ℤ) by omega]
      have hX_split :
          (∑ j ∈ Finset.range (t + 1), (1 - α) ^ (t + 1 - 1 - j) * X (j : ℤ) ω) =
            (∑ j ∈ Finset.range (t + 1), (1 - α) ^ (t - j) * m (j : ℤ)) +
              ∑ j ∈ Finset.range (t + 1), (1 - α) ^ (t - j) * ε (j : ℤ) ω := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [ε]
        rw [show t + 1 - 1 - j = t - j by omega]
        ring
      dsimp only [b, mNat, U]
      rw [hm_sum, hV_eq, hX_split]
      ring
    have hU_mem : MemLp (U t) 2 μ := hS₀_cent.const_mul ((1 - α) ^ (t + 1))
    have hUV_mem : MemLp (fun ω ↦ U t ω + V t ω) 2 μ := hU_mem.add (hV_mem t)
    have hU_int : ∫ ω, U t ω ∂μ = 0 := by
      dsimp only [U]
      rw [integral_const_mul, integral_sub (hS₀.integrable one_le_two) (integrable_const s₀),
        integral_const, probReal_univ, one_smul]
      simp [s₀]
    have hV_int : ∫ ω, V t ω ∂μ = 0 :=
      hX.isWeaklyStationary.integral_sesNoise_eq_zero hX.2 α t
    have hUV_int : ∫ ω, (U t ω + V t ω) ∂μ = 0 := by
      rw [integral_add (hU_mem.integrable one_le_two) ((hV_mem t).integrable one_le_two), hU_int,
        hV_int, add_zero]
    have hlin_int : Integrable (fun ω ↦ 2 * b t * (U t ω + V t ω)) μ :=
      (hUV_mem.integrable one_le_two).const_mul (2 * b t)
    calc ∫ ω, (sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2 ∂μ
        = ∫ ω, ((b t) ^ 2 + 2 * b t * (U t ω + V t ω) + (U t ω + V t ω) ^ 2) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [hdecomp ω]
          ring
      _ = (∫ ω, ((b t) ^ 2 + 2 * b t * (U t ω + V t ω)) ∂μ) + W t :=
          integral_add ((integrable_const _).add hlin_int) hUV_mem.integrable_sq
      _ = (b t) ^ 2 + 0 + W t := by
          rw [integral_add (integrable_const _) hlin_int, integral_const, probReal_univ, one_smul,
            integral_const_mul, hUV_int, mul_zero]
      _ = (sesFilter α (∫ ω, S₀ ω ∂μ) (fun k ↦ m (k : ℤ)) (t + 1) - m (t : ℤ)) ^ 2 + W t := by
          rw [add_zero]
  · have h1α0 : 0 ≤ 1 - α := by linarith
    have h1α1 : 1 - α < 1 := by linarith
    have hr2_0 : 0 ≤ (1 - α) ^ 2 := sq_nonneg (1 - α)
    have hr2_1 : (1 - α) ^ 2 < 1 := by nlinarith
    let C₀ : ℝ := ∫ ω, (S₀ ω - s₀) ^ 2 ∂μ
    have hU2_lim : Tendsto (fun t : ℕ ↦ ∫ ω, (U t ω) ^ 2 ∂μ) atTop (𝓝 0) := by
      have heq : (fun t : ℕ ↦ ∫ ω, (U t ω) ^ 2 ∂μ) =
          fun t : ℕ ↦ ((1 - α) ^ 2) ^ (t + 1) * C₀ := by
        ext t
        have hfun : (fun ω ↦ (U t ω) ^ 2) =
            fun ω ↦ ((1 - α) ^ 2) ^ (t + 1) * (S₀ ω - s₀) ^ 2 := by
          ext ω
          dsimp only [U]
          rw [mul_pow, ← pow_mul, mul_comm (t + 1) 2, pow_mul]
        rw [hfun, integral_const_mul]
      rw [heq]
      have hpow : Tendsto (fun t : ℕ ↦ ((1 - α) ^ 2) ^ (t + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_0 hr2_1).comp (tendsto_add_atTop_nat 1)
      simpa using hpow.mul_const C₀
    have hV2_eq : ∀ t : ℕ, ∫ ω, (V t ω) ^ 2 ∂μ = Var[V t; μ] := fun t ↦ by
      rw [variance_eq_sub (hV_mem t), hX.isWeaklyStationary.integral_sesNoise_eq_zero hX.2 α t]
      simp [Pi.pow_apply]
    have hV2_lim : Tendsto (fun t : ℕ ↦ ∫ ω, (V t ω) ^ 2 ∂μ) atTop
        (𝓝 (sesAsymptoticVariance (autocovariance ε μ) α)) := by
      simp_rw [hV2_eq]
      exact hX.isWeaklyStationary.tendsto_variance_sesNoise hX.2 hα0 hα1
    have hUV_lim : Tendsto (fun t : ℕ ↦ ∫ ω, U t ω * V t ω ∂μ) atTop (𝓝 0) := by
      let B : ℕ → ℝ := fun t ↦ (1 - α) ^ (t + 1) * ((C₀ + ∫ ω, (V t ω) ^ 2 ∂μ) / 2)
      have hB_lim : Tendsto B atTop (𝓝 0) := by
        have hpow : Tendsto (fun t : ℕ ↦ (1 - α) ^ (t + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one h1α0 h1α1).comp (tendsto_add_atTop_nat 1)
        have hsum_lim : Tendsto (fun t : ℕ ↦ (C₀ + ∫ ω, (V t ω) ^ 2 ∂μ) / 2) atTop
            (𝓝 ((C₀ + sesAsymptoticVariance (autocovariance ε μ) α) / 2)) :=
          (hV2_lim.const_add C₀).div_const 2
        simpa using hpow.mul hsum_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hB_lim.neg) hB_lim
        (fun t ↦ ?_) (fun t ↦ ?_) <;>
      · have hprod_int : Integrable (fun ω ↦ (S₀ ω - s₀) * V t ω) μ :=
          hS₀_cent.integrable_mul (hV_mem t)
        have hpt : ∀ ω : Ω, |(S₀ ω - s₀) * V t ω| ≤
            ((S₀ ω - s₀) ^ 2 + (V t ω) ^ 2) / 2 := fun ω ↦ by
          rw [abs_mul]
          linarith [two_mul_le_add_sq |S₀ ω - s₀| |V t ω|, sq_abs (S₀ ω - s₀), sq_abs (V t ω)]
        have habs_le : |∫ ω, (S₀ ω - s₀) * V t ω ∂μ| ≤
            (C₀ + ∫ ω, (V t ω) ^ 2 ∂μ) / 2 := by
          refine abs_integral_le_integral_abs.trans ?_
          refine (integral_mono hprod_int.abs
            ((hS₀_cent.integrable_sq.add (hV_mem t).integrable_sq).div_const 2) hpt).trans ?_
          rw [integral_div]
          simp only [Pi.add_apply]
          rw [integral_add hS₀_cent.integrable_sq (hV_mem t).integrable_sq]
        have hUV_eq : ∫ ω, U t ω * V t ω ∂μ =
            (1 - α) ^ (t + 1) * ∫ ω, (S₀ ω - s₀) * V t ω ∂μ := by
          have hfun : (fun ω ↦ U t ω * V t ω) =
              fun ω ↦ (1 - α) ^ (t + 1) * ((S₀ ω - s₀) * V t ω) := by
            ext ω
            dsimp only [U]
            ring
          rw [hfun, integral_const_mul]
        have hmul_le : |(1 - α) ^ (t + 1) * ∫ ω, (S₀ ω - s₀) * V t ω ∂μ| ≤ B t := by
          rw [abs_mul, abs_pow, abs_of_nonneg h1α0]
          exact mul_le_mul_of_nonneg_left habs_le (pow_nonneg h1α0 _)
        rw [hUV_eq]
        first | exact (abs_le.mp hmul_le).1 | exact (abs_le.mp hmul_le).2
    have hW_eq : ∀ t : ℕ,
        W t = (∫ ω, (U t ω) ^ 2 ∂μ) + 2 * (∫ ω, U t ω * V t ω ∂μ) +
          ∫ ω, (V t ω) ^ 2 ∂μ := fun t ↦ by
      have hU_mem : MemLp (U t) 2 μ := hS₀_cent.const_mul ((1 - α) ^ (t + 1))
      have hcross_int : Integrable (fun ω ↦ 2 * (U t ω * V t ω)) μ :=
        (hU_mem.integrable_mul (hV_mem t)).const_mul 2
      calc W t
          = ∫ ω, ((U t ω) ^ 2 + 2 * (U t ω * V t ω) + (V t ω) ^ 2) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
        _ = (∫ ω, ((U t ω) ^ 2 + 2 * (U t ω * V t ω)) ∂μ) + ∫ ω, (V t ω) ^ 2 ∂μ :=
            integral_add (hU_mem.integrable_sq.add hcross_int) (hV_mem t).integrable_sq
        _ = (∫ ω, (U t ω) ^ 2 ∂μ) + 2 * (∫ ω, U t ω * V t ω ∂μ) +
              ∫ ω, (V t ω) ^ 2 ∂μ := by
            rw [integral_add hU_mem.integrable_sq hcross_int, integral_const_mul]
    have hW_fun : W = fun t ↦
        (∫ ω, (U t ω) ^ 2 ∂μ) + 2 * (∫ ω, U t ω * V t ω ∂μ) + ∫ ω, (V t ω) ^ 2 ∂μ :=
      funext hW_eq
    rw [hW_fun]
    have hlim := (hU2_lim.add (hUV_lim.const_mul 2)).add hV2_lim
    rw [mul_zero, add_zero, zero_add] at hlim
    exact hlim

private lemma IsTrendStationary.exists_tendsto_sesFilter_sub_sq_bound {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ)
    {S₀ : Ω → ℝ} (hS₀ : MemLp S₀ 2 μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t : ℕ, |m (t + 1 : ℤ) - m (t : ℤ)| ≤ K) :
    ∃ g : ℕ → ℝ,
      (∀ t : ℕ,
        ∫ ω, (sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2 ∂μ ≤ g t) ∧
      Tendsto g atTop
        (𝓝 (sesAsymptoticVariance (autocovariance (fun t ω ↦ X t ω - m t) μ) α +
          (1 - α) ^ 2 / α ^ 2 * K ^ 2)) := by
  obtain ⟨W, hW_eq, hW_lim⟩ := hX.exists_sesFilter_mse_decomp hS₀ hα0 hα1
  let s₀ : ℝ := ∫ ω, S₀ ω ∂μ
  let mNat : ℕ → ℝ := fun k ↦ m (k : ℤ)
  let R : ℕ → ℝ := fun t ↦ (1 - α) ^ (t + 1) * |s₀ - m 0| + K * ((1 - α) / α)
  refine ⟨fun t ↦ (R t) ^ 2 + W t, fun t ↦ ?_, ?_⟩
  · have habs := abs_sesFilter_sub_le hα0 hα1 s₀ mNat hK0
      (t := t) (fun h _ ↦ by simpa [mNat] using hK h)
    have h1_le : 1 - (1 - α) ^ t ≤ 1 := sub_le_self 1 (pow_nonneg (by linarith) t)
    have hK_nonneg : 0 ≤ K * ((1 - α) / α) := mul_nonneg hK0 (div_nonneg (by linarith) hα0.le)
    have hmul_le : K * ((1 - α) / α) * (1 - (1 - α) ^ t) ≤ K * ((1 - α) / α) := by
      simpa using mul_le_mul_of_nonneg_left h1_le hK_nonneg
    have hb_le : |sesFilter α s₀ mNat (t + 1) - mNat t| ≤ R t :=
      habs.trans (add_le_add le_rfl hmul_le)
    have hb_sq : (sesFilter α s₀ mNat (t + 1) - mNat t) ^ 2 ≤ (R t) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb_le 2
    rw [hW_eq t]
    exact add_le_add hb_sq le_rfl
  · have h1α0 : 0 ≤ 1 - α := by linarith
    have h1α1 : 1 - α < 1 := by linarith
    have hR_lim : Tendsto R atTop (𝓝 (K * ((1 - α) / α))) := by
      have hpow : Tendsto (fun t : ℕ ↦ (1 - α) ^ (t + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1α0 h1α1).comp (tendsto_add_atTop_nat 1)
      simpa [R] using (hpow.mul_const |s₀ - m 0|).add_const (K * ((1 - α) / α))
    have hR2_lim : Tendsto (fun t : ℕ ↦ (R t) ^ 2) atTop
        (𝓝 ((1 - α) ^ 2 / α ^ 2 * K ^ 2)) := by
      have heq : (K * ((1 - α) / α)) ^ 2 = (1 - α) ^ 2 / α ^ 2 * K ^ 2 := by ring
      rw [← heq]
      exact hR_lim.pow 2
    rw [add_comm]
    exact hR2_lim.add hW_lim

/-- **Asymptotic mean-square tracking bound for Simple Exponential Smoothing.** For a
trend-stationary process $X = m + \varepsilon$ on a probability space with uniform trend increment
bound $|m_{t + 1} - m_t| \le K$ ($t \in \mathbb{N}$), smoothing parameter $0 < \alpha < 1$, and
any square-integrable initialization $S_0 \in L^2(\mu)$,
$$\limsup_{t \to \infty} \mathbb{E}\bigl[(S_{t + 1} - m_t)^2\bigr] \le
\sigma_{\mathrm{SES}}^2(\gamma_\varepsilon, \alpha) + \frac{(1 - \alpha)^2}{\alpha^2} K^2.$$ -/
theorem IsTrendStationary.limsup_sesFilter_sub_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ) {S₀ : Ω → ℝ} (hS₀ : MemLp S₀ 2 μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t : ℕ, |m (t + 1 : ℤ) - m (t : ℤ)| ≤ K) :
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω, (sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2 ∂μ)
      atTop ≤
      sesAsymptoticVariance (autocovariance (fun t ω ↦ X t ω - m t) μ) α +
        (1 - α) ^ 2 / α ^ 2 * K ^ 2 := by
  obtain ⟨g, hle, hg⟩ := hX.exists_tendsto_sesFilter_sub_sq_bound hS₀ hα0 hα1 hK0 hK
  have hcob : atTop.IsCoboundedUnder (· ≤ ·)
      (fun t : ℕ ↦
        ∫ ω, (sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2 ∂μ) :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  exact (Filter.limsup_le_limsup (Eventually.of_forall hle) hcob hg.isBoundedUnder_le).trans
    hg.limsup_eq.le

/-- **Eventual $\varepsilon$-tight mean-square tracking bound for Simple Exponential Smoothing.**
Under the hypotheses of `ProbabilityTheory.IsTrendStationary.limsup_sesFilter_sub_sq_le`, for
every $\varepsilon > 0$, eventually as $t \to \infty$,
$$\mathbb{E}\bigl[(S_{t + 1} - m_t)^2\bigr] <
\sigma_{\mathrm{SES}}^2(\gamma_\varepsilon, \alpha) +
\frac{(1 - \alpha)^2}{\alpha^2} K^2 + \varepsilon.$$ -/
theorem IsTrendStationary.eventually_sesFilter_sub_sq_lt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ) {S₀ : Ω → ℝ} (hS₀ : MemLp S₀ 2 μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t : ℕ, |m (t + 1 : ℤ) - m (t : ℤ)| ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop,
      ∫ ω, (sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2 ∂μ <
        sesAsymptoticVariance (autocovariance (fun t ω ↦ X t ω - m t) μ) α +
          (1 - α) ^ 2 / α ^ 2 * K ^ 2 + ε := by
  obtain ⟨g, hle, hg⟩ := hX.exists_tendsto_sesFilter_sub_sq_bound hS₀ hα0 hα1 hK0 hK
  filter_upwards [hg.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with t ht
  exact (hle t).trans_lt ht

/-- **Asymptotic mean-square tracking bound for the $1$-indexed delayed SES estimator.** For a
trend-stationary process $X = m + \varepsilon$ on a probability space with $|m_{t + 1} - m_t| \le K$
for all $t \ge 1$ and smoothing parameter $0 < \alpha < 1$, the $1$-indexed delayed estimator
`ProbabilityTheory.sesSeqFromOne` initialized at $X_1$ satisfies
$$\limsup_{t \to \infty} \mathbb{E}\bigl[(\hat{m}_{t + 1} - m_t)^2\bigr] \le
\sigma_{\mathrm{SES}}^2(\gamma_\varepsilon, \alpha) + \frac{(1 - \alpha)^2}{\alpha^2} K^2.$$ -/
theorem IsTrendStationary.limsup_sesSeqFromOne_sub_sq_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} (hX : IsTrendStationary X m μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t : ℕ, 1 ≤ t → |m (t + 1 : ℤ) - m (t : ℤ)| ≤ K) :
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω, (sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2 ∂μ)
      atTop ≤
      sesAsymptoticVariance (autocovariance (fun t ω ↦ X t ω - m t) μ) α +
        (1 - α) ^ 2 / α ^ 2 * K ^ 2 := by
  rw [← Filter.limsup_nat_add
    (fun t : ℕ ↦ ∫ ω, (sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2 ∂μ) 1]
  have hshift := hX.shift 1
  have hS₀ : MemLp (fun ω ↦ X 1 ω) 2 μ := hX.memLp 1
  have hK' : ∀ t : ℕ, |m ((t + 1 : ℕ) + 1 : ℤ) - m ((t + 1 : ℕ) : ℤ)| ≤ K := fun t ↦ by
    simpa [add_assoc] using hK (t + 1) (by omega)
  have hbound := hshift.limsup_sesFilter_sub_sq_le hS₀ hα0 hα1 hK0 hK'
  have hcov : autocovariance (fun t ω ↦ X (t + 1) ω - m (t + 1)) μ =
      autocovariance (fun t ω ↦ X t ω - m t) μ := by
    ext h
    rw [autocovariance_apply, autocovariance_apply, hX.isWeaklyStationary.cov_eq (h + 1) (0 + 1),
      show h + 1 - (0 + 1) = h by omega]
  rw [hcov] at hbound
  exact hbound

end MeanSquareTracking

/-! ### Sharpness for Gaussian linear-trend processes -/

section NonVacuityWitness

/-- Geometric causal filter $a_j = \sigma \rho^j$ ($j \in \mathbb{N}$) defining a stationary
causal Gaussian $\mathrm{AR}(1)$ innovation process on `(ℤ → ℝ, stdGaussianSeqMeasure)`. -/
@[expose] def arOneFilter (σ ρ : ℝ) (j : ℕ) : ℝ := σ * ρ ^ j

/-- Definitional equality for `ProbabilityTheory.arOneFilter`. -/
lemma arOneFilter_def (σ ρ : ℝ) (j : ℕ) : arOneFilter σ ρ j = σ * ρ ^ j := rfl

/-- Evaluation lemma for `ProbabilityTheory.arOneFilter`. -/
@[simp, grind =]
lemma arOneFilter_apply (σ ρ : ℝ) (j : ℕ) : arOneFilter σ ρ j = σ * ρ ^ j := rfl

/-- Square-summability of `ProbabilityTheory.arOneFilter` whenever $|\rho| < 1$. -/
theorem summable_sq_arOneFilter (σ : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) :
    Summable (fun j : ℕ ↦ (arOneFilter σ ρ j) ^ 2) := by
  have hρ2_0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_1 : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
  have hgeom : Summable (fun j : ℕ ↦ σ ^ 2 * (ρ ^ 2) ^ j) :=
    (summable_geometric_of_lt_one hρ2_0 hρ2_1).mul_left (σ ^ 2)
  refine hgeom.congr fun j ↦ ?_
  rw [arOneFilter_apply, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 j]

/-- Exact autocovariance formula
$\gamma(h) = \frac{\sigma^2}{1 - \rho^2} \rho^{|h|}$ for the stationary Gaussian $\mathrm{AR}(1)$
process `gaussianLinearProcess (arOneFilter σ ρ)` on `(ℤ → ℝ, stdGaussianSeqMeasure)`. -/
theorem autocovariance_arOneGaussian (σ : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) (h : ℤ) :
    autocovariance (gaussianLinearProcess (arOneFilter σ ρ)) stdGaussianSeqMeasure h =
      σ ^ 2 / (1 - ρ ^ 2) * ρ ^ h.natAbs := by
  rw [autocovariance_apply, covariance_gaussianLinearProcess_eq (summable_sq_arOneFilter σ hρ) h 0,
    zero_sub, Int.natAbs_neg]
  have hρ2_0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_1 : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
  have hterm : (fun j : ℕ ↦ arOneFilter σ ρ j * arOneFilter σ ρ (j + h.natAbs)) =
      fun j : ℕ ↦ (σ ^ 2 * ρ ^ h.natAbs) * (ρ ^ 2) ^ j := by
    ext j
    simp only [arOneFilter_apply, pow_add, ← pow_mul]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hρ2_0 hρ2_1]
  ring

/-- Stationarity and zero-mean trend-stationarity of the Gaussian linear-trend process
$X_t = m_0 + \beta t + G_{a, t}$ with $a_j = \sigma \rho^j$ ($|\rho| < 1$) on
`(ℤ → ℝ, stdGaussianSeqMeasure)`. -/
theorem isTrendStationary_gaussianLinearTrend (σ : ℝ) {ρ : ℝ} (hρ : |ρ| < 1) (m₀ β : ℝ) :
    IsTrendStationary
      (fun t ω ↦ m₀ + β * (t : ℝ) + gaussianLinearProcess (arOneFilter σ ρ) t ω)
      (fun t : ℤ ↦ m₀ + β * (t : ℝ))
      stdGaussianSeqMeasure := by
  have ha := summable_sq_arOneFilter σ hρ
  have hws :
      IsWeaklyStationary (gaussianLinearProcess (arOneFilter σ ρ)) stdGaussianSeqMeasure := by
    refine ⟨fun t ↦ memLp_two_gaussianLinearProcess ha t, fun t ↦ ?_, fun t s ↦ ?_⟩
    · rw [integral_gaussianLinearProcess_eq_zero ha t,
        integral_gaussianLinearProcess_eq_zero ha 0]
    · rw [covariance_gaussianLinearProcess_eq ha t s,
        covariance_gaussianLinearProcess_eq ha (t - s) 0, zero_sub, Int.natAbs_neg,
        ← Int.natAbs_neg (s - t), neg_sub]
  exact IsTrendStationary.of_add_isWeaklyStationary hws
    (integral_gaussianLinearProcess_eq_zero ha 0) (fun t : ℤ ↦ m₀ + β * (t : ℝ))

/-- Closed-form evaluation and strict positivity of the asymptotic smoothing variance
$\sigma_{\mathrm{SES}}^2(\gamma, \alpha)$ for the Gaussian $\mathrm{AR}(1)$ innovation process
with $\sigma > 0$, $|\rho| < 1$, and $0 < \alpha < 1$. -/
theorem sesAsymptoticVariance_arOneGaussian {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : |ρ| < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sesAsymptoticVariance
        (autocovariance (gaussianLinearProcess (arOneFilter σ ρ)) stdGaussianSeqMeasure) α =
      α * (1 + ρ * (1 - α)) / ((2 - α) * (1 - ρ * (1 - α))) * (σ ^ 2 / (1 - ρ ^ 2)) ∧
    0 < sesAsymptoticVariance
      (autocovariance (gaussianLinearProcess (arOneFilter σ ρ)) stdGaussianSeqMeasure) α := by
  rw [sesAsymptoticVariance_def]
  simp_rw [autocovariance_arOneGaussian σ hρ]
  simp only [Int.natAbs_zero, pow_zero, mul_one]
  have hnat : ∀ k : ℕ, ((k : ℤ) + 1).natAbs = k + 1 := fun k ↦ by omega
  simp_rw [hnat]
  have hr_abs : |ρ * (1 - α)| < 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - α)]
    nlinarith [abs_nonneg ρ]
  have htsum :
      (∑' k : ℕ, σ ^ 2 / (1 - ρ ^ 2) * ρ ^ (k + 1) * (1 - α) ^ (k + 1)) =
        σ ^ 2 / (1 - ρ ^ 2) * (ρ * (1 - α) / (1 - ρ * (1 - α))) := by
    have hterm : (fun k : ℕ ↦ σ ^ 2 / (1 - ρ ^ 2) * ρ ^ (k + 1) * (1 - α) ^ (k + 1)) =
        fun k : ℕ ↦ (σ ^ 2 / (1 - ρ ^ 2) * (ρ * (1 - α))) * (ρ * (1 - α)) ^ k := by
      ext k
      rw [mul_pow, pow_succ', pow_succ']
      ring
    rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one (by simpa using hr_abs)]
    ring
  have h2α : 2 - α ≠ 0 := by linarith
  have h1r : 1 - ρ * (1 - α) ≠ 0 := by
    linarith [(abs_lt.mp hr_abs).2]
  have heq :
      α / (2 - α) * (σ ^ 2 / (1 - ρ ^ 2)) +
        2 * α / (2 - α) *
          (∑' k : ℕ, σ ^ 2 / (1 - ρ ^ 2) * ρ ^ (k + 1) * (1 - α) ^ (k + 1)) =
      α * (1 + ρ * (1 - α)) / ((2 - α) * (1 - ρ * (1 - α))) * (σ ^ 2 / (1 - ρ ^ 2)) := by
    rw [htsum]
    field_simp [h2α, h1r]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have h2α_pos : 0 < 2 - α := by linarith
  have hnum : 0 < 1 + ρ * (1 - α) := by linarith [(abs_lt.mp hr_abs).1]
  have hden : 0 < 1 - ρ * (1 - α) := by linarith [(abs_lt.mp hr_abs).2]
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  positivity

private lemma tendsto_sesFilter_linear_bias_sq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (s₀ a β : ℝ) :
    Tendsto
      (fun t : ℕ ↦ (sesFilter α s₀ (fun k : ℕ ↦ a + β * (k : ℝ)) (t + 1) -
        (a + β * (t : ℝ))) ^ 2)
      atTop (𝓝 ((1 - α) ^ 2 / α ^ 2 * |β| ^ 2)) := by
  let mNat : ℕ → ℝ := fun k ↦ a + β * (k : ℝ)
  have hb_eq : ∀ t : ℕ, sesFilter α s₀ mNat (t + 1) - mNat t =
      (1 - α) ^ (t + 1) * (s₀ - a) - β * ((1 - α) / α * (1 - (1 - α) ^ t)) := fun t ↦ by
    rw [sesFilter_sub_eq_sum_diff]
    have hdiff : ∀ h : ℕ, mNat (h + 1) - mNat h = β := fun h ↦ by
      dsimp only [mNat]
      push_cast
      ring
    simp_rw [hdiff, ← Finset.sum_mul, sum_range_one_sub_pow_sub hα0.ne' t]
    dsimp only [mNat]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring
  have h1α0 : 0 ≤ 1 - α := by linarith
  have h1α1 : 1 - α < 1 := by linarith
  have hb_lim : Tendsto (fun t : ℕ ↦ sesFilter α s₀ mNat (t + 1) - mNat t) atTop
      (𝓝 (-β * ((1 - α) / α))) := by
    simp_rw [hb_eq]
    have hpow1 : Tendsto (fun t : ℕ ↦ (1 - α) ^ (t + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1α0 h1α1).comp (tendsto_add_atTop_nat 1)
    have hpow0 : Tendsto (fun t : ℕ ↦ (1 - α) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1α0 h1α1
    simpa using (hpow1.mul_const (s₀ - a)).sub
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).const_mul ((1 - α) / α)).const_mul β)
  have heq : (-β * ((1 - α) / α)) ^ 2 = (1 - α) ^ 2 / α ^ 2 * |β| ^ 2 := by
    rw [mul_pow, neg_sq, sq_abs]
    ring
  rw [← heq]
  exact hb_lim.pow 2

/-- **Exact sharpness of the SES mean-square tracking bound on a Gaussian linear trend.**
For $\sigma > 0$, $|\rho| < 1$, $m_0, \beta \in \mathbb{R}$, $0 < \alpha < 1$, and any $S_0 \in
L^2(\text{stdGaussianSeqMeasure})$, the finite-horizon mean-square error converges to the exact
upper bound $\sigma_{\mathrm{SES}}^2(\gamma, \alpha) + \frac{(1 - \alpha)^2}{\alpha^2} \beta^2$.
-/
theorem tendsto_sesFilter_sub_sq_gaussianLinearTrend (σ : ℝ) {ρ : ℝ} (hρ : |ρ| < 1)
    (m₀ β : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S₀ : (ℤ → ℝ) → ℝ} (hS₀ : MemLp S₀ 2 stdGaussianSeqMeasure) :
    Tendsto
      (fun t : ℕ ↦
        ∫ ω,
          (sesFilter α (S₀ ω)
            (fun k ↦ m₀ + β * (k : ℝ) + gaussianLinearProcess (arOneFilter σ ρ) (k : ℤ) ω)
            (t + 1) - (m₀ + β * (t : ℝ))) ^ 2 ∂stdGaussianSeqMeasure)
      atTop
      (𝓝 (sesAsymptoticVariance
          (autocovariance (gaussianLinearProcess (arOneFilter σ ρ)) stdGaussianSeqMeasure) α +
        (1 - α) ^ 2 / α ^ 2 * |β| ^ 2)) := by
  let X : ℤ → (ℤ → ℝ) → ℝ :=
    fun t ω ↦ m₀ + β * (t : ℝ) + gaussianLinearProcess (arOneFilter σ ρ) t ω
  let m : ℤ → ℝ := fun t ↦ m₀ + β * (t : ℝ)
  have hX := isTrendStationary_gaussianLinearTrend σ hρ m₀ β
  obtain ⟨W, hW_eq, hW_lim⟩ := hX.exists_sesFilter_mse_decomp hS₀ hα0 hα1
  let s₀ : ℝ := ∫ ω, S₀ ω ∂stdGaussianSeqMeasure
  have hb2_lim := tendsto_sesFilter_linear_bias_sq hα0 hα1 s₀ m₀ β
  have hcov_eq : autocovariance (fun t ω ↦ X t ω - m t) stdGaussianSeqMeasure =
      autocovariance (gaussianLinearProcess (arOneFilter σ ρ)) stdGaussianSeqMeasure := by
    congr 1
    ext t ω
    dsimp only [X, m]
    ring
  rw [hcov_eq] at hW_lim
  have hfun_eq :
      (fun t : ℕ ↦
        ∫ ω, (sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2
          ∂stdGaussianSeqMeasure) =
      fun t : ℕ ↦ (sesFilter α s₀ (fun k : ℕ ↦ m₀ + β * (k : ℝ)) (t + 1) -
        (m₀ + β * (t : ℝ))) ^ 2 + W t :=
    funext hW_eq
  change Tendsto
    (fun t : ℕ ↦
      ∫ ω, (sesFilter α (S₀ ω) (fun k ↦ X (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2
        ∂stdGaussianSeqMeasure)
    atTop _
  rw [hfun_eq, add_comm]
  exact hb2_lim.add hW_lim

/-- **Exact sharpness of the $1$-indexed delayed SES tracking bound on a Gaussian linear trend.**
-/
theorem tendsto_sesSeqFromOne_sub_sq_gaussianLinearTrend (σ : ℝ) {ρ : ℝ} (hρ : |ρ| < 1)
    (m₀ β : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto
      (fun t : ℕ ↦
        ∫ ω,
          (sesSeqFromOne α
            (fun k ↦ m₀ + β * (k : ℝ) + gaussianLinearProcess (arOneFilter σ ρ) (k : ℤ) ω)
            (t + 1) - (m₀ + β * (t : ℝ))) ^ 2 ∂stdGaussianSeqMeasure)
      atTop
      (𝓝 (sesAsymptoticVariance
          (autocovariance (gaussianLinearProcess (arOneFilter σ ρ)) stdGaussianSeqMeasure) α +
        (1 - α) ^ 2 / α ^ 2 * |β| ^ 2)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let X : ℤ → (ℤ → ℝ) → ℝ :=
    fun t ω ↦ m₀ + β * (t : ℝ) + gaussianLinearProcess (arOneFilter σ ρ) t ω
  let m : ℤ → ℝ := fun t ↦ m₀ + β * (t : ℝ)
  have hX : IsTrendStationary X m stdGaussianSeqMeasure :=
    isTrendStationary_gaussianLinearTrend σ hρ m₀ β
  have hshift : IsTrendStationary (fun t ↦ X (t + 1)) (fun t ↦ m (t + 1)) stdGaussianSeqMeasure :=
    hX.shift 1
  have hS₀ : MemLp (fun ω ↦ X 1 ω) 2 stdGaussianSeqMeasure := hX.memLp 1
  obtain ⟨W, hW_eq, hW_lim⟩ := hshift.exists_sesFilter_mse_decomp hS₀ hα0 hα1
  let s₀ : ℝ := ∫ ω, X 1 ω ∂stdGaussianSeqMeasure
  have hb2_lim := tendsto_sesFilter_linear_bias_sq hα0 hα1 s₀ (m₀ + β) β
  have hcov_eq : autocovariance (fun t ω ↦ X (t + 1) ω - m (t + 1)) stdGaussianSeqMeasure =
      autocovariance (gaussianLinearProcess (arOneFilter σ ρ)) stdGaussianSeqMeasure := by
    ext h
    rw [autocovariance_apply, autocovariance_apply,
      hX.isWeaklyStationary.cov_eq (h + 1) (0 + 1), show h + 1 - (0 + 1) = h by omega]
    congr 1 <;> ext ω <;> (dsimp only [X, m]; ring)
  rw [hcov_eq] at hW_lim
  have hint_eq : ∀ t : ℕ,
      ∫ ω,
        (sesSeqFromOne α
          (fun k ↦ m₀ + β * (k : ℝ) + gaussianLinearProcess (arOneFilter σ ρ) (k : ℤ) ω)
          (t + 1 + 1) - (m₀ + β * ((t + 1 : ℕ) : ℝ))) ^ 2 ∂stdGaussianSeqMeasure =
      (sesFilter α s₀ (fun k : ℕ ↦ (m₀ + β) + β * (k : ℝ)) (t + 1) -
        ((m₀ + β) + β * (t : ℝ))) ^ 2 + W t := fun t ↦ by
    have heq_integrand :
        (fun ω ↦
          (sesSeqFromOne α
            (fun k ↦ m₀ + β * (k : ℝ) + gaussianLinearProcess (arOneFilter σ ρ) (k : ℤ) ω)
            (t + 1 + 1) - (m₀ + β * ((t + 1 : ℕ) : ℝ))) ^ 2) =
        fun ω ↦ (sesFilter α (X (1 : ℤ) ω) (fun k ↦ X ((k : ℤ) + 1) ω) (t + 1) -
          m ((t : ℤ) + 1)) ^ 2 := by
      ext ω
      rw [sesSeqFromOne_succ_eq_sesFilter]
      have hm_eq : m₀ + β * ((t + 1 : ℕ) : ℝ) = m ((t : ℤ) + 1) := by
        dsimp only [m]
        push_cast
        ring
      have harg_eq :
          (fun k : ℕ ↦ m₀ + β * ((k + 1 : ℕ) : ℝ) +
            gaussianLinearProcess (arOneFilter σ ρ) ((k + 1 : ℕ) : ℤ) ω) =
          fun k : ℕ ↦ X ((k : ℤ) + 1) ω := by
        ext k
        dsimp only [X]
        have hk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
        rw [hk]
        push_cast
        ring
      have hs0_eq :
          m₀ + β * ((1 : ℕ) : ℝ) + gaussianLinearProcess (arOneFilter σ ρ) ((1 : ℕ) : ℤ) ω =
            X (1 : ℤ) ω := by
        dsimp only [X]
        norm_num
      rw [hm_eq, harg_eq, hs0_eq]
    rw [heq_integrand, hW_eq t]
    have hmNat_eq : (fun k : ℕ ↦ m ((k : ℤ) + 1)) = fun k : ℕ ↦ (m₀ + β) + β * (k : ℝ) := by
      ext k
      dsimp only [m]
      push_cast
      ring
    have hm_t_eq : m ((t : ℤ) + 1) = (m₀ + β) + β * (t : ℝ) := by
      dsimp only [m]
      push_cast
      ring
    rw [hmNat_eq, hm_t_eq]
  simp_rw [hint_eq]
  have hlim := hb2_lim.add hW_lim
  rw [add_comm ((1 - α) ^ 2 / α ^ 2 * |β| ^ 2)] at hlim
  exact hlim

/-- **Canonical non-vacuity and sharpness witness for Simple Exponential Smoothing.**
On the nontrivial two-sided i.i.d. standard Gaussian sequence space `(ℤ → ℝ, stdGaussianSeqMeasure)`
with parameters $(\sigma, \rho, m_0, \beta, \alpha) = (1, 1/2, 0, 1, 1/2)$, the process $X_t = t +
G_{a, t}$ ($a_j = 2^{-j}$) is trend-stationary with Lipschitz constant $K = 1$, asymptotic
smoothing variance $\sigma_{\mathrm{SES}}^2(\gamma, 1/2) = 20 / 27$, and exact limiting mean-square
tracking error $47 / 27$ for both general $L^2$ initializations and the $1$-indexed delayed
estimator. -/
theorem ses_gaussianLinearTrend_canonical_witness :
    Nontrivial (ℤ → ℝ) ∧
    IsProbabilityMeasure stdGaussianSeqMeasure ∧
    IsTrendStationary
      (fun (t : ℤ) ω ↦ (t : ℝ) + gaussianLinearProcess (arOneFilter 1 (1 / 2)) t ω)
      (fun t : ℤ ↦ (t : ℝ))
      stdGaussianSeqMeasure ∧
    sesAsymptoticVariance
      (autocovariance (gaussianLinearProcess (arOneFilter 1 (1 / 2))) stdGaussianSeqMeasure)
      (1 / 2) = 20 / 27 ∧
    Tendsto
      (fun t : ℕ ↦
        ∫ ω,
          (sesSeqFromOne (1 / 2)
            (fun k ↦ (k : ℝ) + gaussianLinearProcess (arOneFilter 1 (1 / 2)) (k : ℤ) ω)
            (t + 1) - (t : ℝ)) ^ 2 ∂stdGaussianSeqMeasure)
      atTop (𝓝 (47 / 27)) := by
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hts : IsTrendStationary
      (fun (t : ℤ) ω ↦ (t : ℝ) + gaussianLinearProcess (arOneFilter 1 (1 / 2)) t ω)
      (fun t : ℤ ↦ (t : ℝ))
      stdGaussianSeqMeasure := by
    simpa using isTrendStationary_gaussianLinearTrend 1 hρ 0 1
  have hvar : sesAsymptoticVariance
      (autocovariance (gaussianLinearProcess (arOneFilter 1 (1 / 2))) stdGaussianSeqMeasure)
      (1 / 2) = 20 / 27 := by
    have hv := (sesAsymptoticVariance_arOneGaussian (by norm_num : (0 : ℝ) < 1) hρ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).1
    norm_num at hv
    exact hv
  have hlim : Tendsto
      (fun t : ℕ ↦
        ∫ ω,
          (sesSeqFromOne (1 / 2)
            (fun k ↦ (k : ℝ) + gaussianLinearProcess (arOneFilter 1 (1 / 2)) (k : ℤ) ω)
            (t + 1) - (t : ℝ)) ^ 2 ∂stdGaussianSeqMeasure)
      atTop (𝓝 (47 / 27)) := by
    have hl := tendsto_sesSeqFromOne_sub_sq_gaussianLinearTrend 1 hρ 0 1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hval : sesAsymptoticVariance
          (autocovariance (gaussianLinearProcess (arOneFilter 1 (1 / 2))) stdGaussianSeqMeasure)
          (1 / 2) +
        (1 - (1 / 2 : ℝ)) ^ 2 / (1 / 2 : ℝ) ^ 2 * |(1 : ℝ)| ^ 2 = 47 / 27 := by
      rw [hvar]
      norm_num
    rw [hval] at hl
    simpa using hl
  exact ⟨inferInstance, inferInstance, hts, hvar, hlim⟩

end NonVacuityWitness

end ProbabilityTheory
