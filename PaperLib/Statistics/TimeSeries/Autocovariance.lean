module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Bochner.Herglotz

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Weakly Stationary Processes, Autocovariance, Spectral Representation, and Long-Run Variance

This module develops the foundational second-order theory of discrete-time weakly stationary
stochastic processes $X : \mathbb{Z} \to \Omega \to \mathbb{R}$, their autocovariance sequences,
Herglotz spectral representation on the unit circle, Cesàro partial-sum asymptotics for the
long-run variance, and finite-sample Bartlett kernel nonnegativity:

- Weak stationarity (`ProbabilityTheory.IsWeaklyStationary`), lag-$h$ autocovariance
  (`ProbabilityTheory.autocovariance`), and long-run variance
  (`ProbabilityTheory.longRunVariance`), together with shift, affine, scaling, and negation
  closure laws.
- Symmetry, origin nonnegativity, lag Cauchy–Schwarz bound, real Toeplitz quadratic-form identity
  and nonnegativity, complexified positive definiteness (`TauCeti.IsPositiveDefiniteSub`), and the
  Herglotz spectral measure representation on `Circle`.
- Exact finite-sample Fejér partial-sum variance identities (two-sided and folded one-sided),
  dominated-convergence Cesàro limit to `ProbabilityTheory.longRunVariance`, nonnegativity, and
  symmetric series decomposition under absolute summability.
- Finite-sample empirical autocovariance (`ProbabilityTheory.sampleAutocov`), Bartlett kernel
  long-run variance estimator (`ProbabilityTheory.bartlettLongRunVar`), zero-padded sample
  extension (`ProbabilityTheory.extendSampleZero`), the exact windowed block-sum of squares
  identity, and universal deterministic nonnegativity.
- Nontrivial probability-space separation witnesses distinguishing weakly stationary processes
  with strictly positive variance from $L^2$ processes with drifting mean and centered $L^2$
  processes with heteroskedastic variance.

## Main declarations

- `ProbabilityTheory.IsWeaklyStationary`: weak (second-order) stationarity of $X : \mathbb{Z} \to
  \Omega \to \mathbb{R}$ with respect to $\mu$.
- `ProbabilityTheory.autocovariance`: lag-$h$ autocovariance $\gamma(h) = \mathrm{Cov}(X_h, X_0)$.
- `ProbabilityTheory.longRunVariance`: two-sided series $\sum_{h \in \mathbb{Z}} \gamma(h)$.
- `ProbabilityTheory.IsWeaklyStationary.isPositiveDefiniteSub_autocovariance`: positive
  definiteness of $h \mapsto (\gamma(h) : \mathbb{C})$ on $\mathbb{Z}$.
- `ProbabilityTheory.IsWeaklyStationary.exists_spectral_measure`: Herglotz spectral representation
  $\gamma(h) = \int_{\mathbb{T}} z^h \, d\nu(z)$ for a finite positive measure $\nu$ on `Circle`.
- `ProbabilityTheory.IsWeaklyStationary.variance_sum_range_div_eq_sum_Icc`,
  `ProbabilityTheory.IsWeaklyStationary.tendsto_variance_sum_range_div`: Fejér partial-sum
  variance identity and Cesàro convergence to `ProbabilityTheory.longRunVariance`.
- `ProbabilityTheory.sampleAutocov`, `ProbabilityTheory.bartlettLongRunVar`,
  `ProbabilityTheory.mul_bartlettLongRunVar_eq_sum_sq`,
  `ProbabilityTheory.bartlettLongRunVar_nonneg`: Bartlett kernel long-run variance estimator,
  windowed block-sum identity, and universal nonnegativity.

## References

* Dhrubajyoti Ghosh, Tucker McElroy, Soumendra Lahiri, *Polyspectral Mean Estimation of General
  Nonlinear Processes*, arXiv:2410.15187 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ComplexConjugate Filter Finset MeasureTheory
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Weakly stationary processes, autocovariance, and long-run variance -/

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A discrete-time real-valued stochastic process $X : \mathbb{Z} \to \Omega \to \mathbb{R}$ is
weakly stationary with respect to a measure $\mu$ if every coordinate $X_t$ belongs to $L^2(\mu)$,
the expectation $\int X_t \, d\mu$ is constant in $t$, and the covariance
$\mathrm{Cov}_\mu(X_t, X_s)$ depends only on the lag $t - s$. -/
def IsWeaklyStationary (X : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, MemLp (X t) 2 μ) ∧
    (∀ t : ℤ, ∫ ω, X t ω ∂μ = ∫ ω, X 0 ω ∂μ) ∧
    (∀ t s : ℤ, cov[X t, X s; μ] = cov[X (t - s), X 0; μ])

/-- Definitional equality for `ProbabilityTheory.IsWeaklyStationary`. -/
lemma isWeaklyStationary_def (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    IsWeaklyStationary X μ =
      ((∀ t : ℤ, MemLp (X t) 2 μ) ∧
        (∀ t : ℤ, ∫ ω, X t ω ∂μ = ∫ ω, X 0 ω ∂μ) ∧
        (∀ t s : ℤ, cov[X t, X s; μ] = cov[X (t - s), X 0; μ])) := rfl

/-- Unfolding equivalence characterizing `ProbabilityTheory.IsWeaklyStationary`. -/
@[grind =]
lemma isWeaklyStationary_iff {X : ℤ → Ω → ℝ} {μ : Measure Ω} :
    IsWeaklyStationary X μ ↔
      (∀ t : ℤ, MemLp (X t) 2 μ) ∧
        (∀ t : ℤ, ∫ ω, X t ω ∂μ = ∫ ω, X 0 ω ∂μ) ∧
        (∀ t s : ℤ, cov[X t, X s; μ] = cov[X (t - s), X 0; μ]) := Iff.rfl

/-- Every coordinate of a weakly stationary process belongs to $L^2(\mu)$. -/
lemma IsWeaklyStationary.memLp {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (t : ℤ) : MemLp (X t) 2 μ := hX.1 t

/-- A weakly stationary process has constant expectation $\int X_t \, d\mu = \int X_0 \, d\mu$. -/
lemma IsWeaklyStationary.integral_eq {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (t : ℤ) : ∫ ω, X t ω ∂μ = ∫ ω, X 0 ω ∂μ := hX.2.1 t

/-- A weakly stationary process has shift-invariant covariance
$\mathrm{Cov}_\mu(X_t, X_s) = \mathrm{Cov}_\mu(X_{t - s}, X_0)$. -/
lemma IsWeaklyStationary.cov_eq {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (t s : ℤ) :
    cov[X t, X s; μ] = cov[X (t - s), X 0; μ] := hX.2.2 t s

/-- Weak stationarity is preserved under deterministic time shifts $t \mapsto X_{t + k}$. -/
theorem IsWeaklyStationary.shift {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (k : ℤ) :
    IsWeaklyStationary (fun t ↦ X (t + k)) μ := by
  refine ⟨fun t ↦ hX.memLp (t + k), fun t ↦ ?_, fun t s ↦ ?_⟩
  · exact (hX.integral_eq (t + k)).trans (hX.integral_eq (0 + k)).symm
  · calc cov[X (t + k), X (s + k); μ]
        = cov[X ((t + k) - (s + k)), X 0; μ] := hX.cov_eq (t + k) (s + k)
      _ = cov[X (((t - s) + k) - (0 + k)), X 0; μ] := by ring_nf
      _ = cov[X ((t - s) + k), X (0 + k); μ] := (hX.cov_eq ((t - s) + k) (0 + k)).symm

/-- Weak stationarity is preserved under scalar multiplication $c \bullet X$. -/
theorem IsWeaklyStationary.smul {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (c : ℝ) :
    IsWeaklyStationary (c • X) μ := by
  refine ⟨fun t ↦ (hX.memLp t).const_smul c, fun t ↦ ?_, fun t s ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hX.integral_eq t]
  · simp only [Pi.smul_apply]
    rw [covariance_smul_left, covariance_smul_right, hX.cov_eq t s,
      ← covariance_smul_right, ← covariance_smul_left]

/-- Weak stationarity is preserved under negation $-X$. -/
theorem IsWeaklyStationary.neg {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) :
    IsWeaklyStationary (-X) μ := by
  simpa using hX.smul (-1 : ℝ)

/-- The lag-$h$ autocovariance $\gamma_X(h) = \mathrm{Cov}_\mu(X_h, X_0)$ of a discrete-time
real-valued process $X : \mathbb{Z} \to \Omega \to \mathbb{R}$. -/
noncomputable def autocovariance (X : ℤ → Ω → ℝ) (μ : Measure Ω) (h : ℤ) : ℝ :=
  cov[X h, X 0; μ]

/-- Function-level definitional equality for `ProbabilityTheory.autocovariance`. -/
lemma autocovariance_def (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    autocovariance X μ = fun h ↦ cov[X h, X 0; μ] := rfl

/-- Pointwise evaluation of `ProbabilityTheory.autocovariance` at lag $h$. -/
@[simp, grind =]
lemma autocovariance_apply (X : ℤ → Ω → ℝ) (μ : Measure Ω) (h : ℤ) :
    autocovariance X μ h = cov[X h, X 0; μ] := rfl

/-- The autocovariance sequence of the identically zero process vanishes at every lag. -/
lemma autocovariance_zero_process (μ : Measure Ω) (h : ℤ) :
    autocovariance 0 μ h = 0 := by simp

/-- Negating a process leaves its autocovariance sequence unchanged. -/
lemma autocovariance_neg_process (X : ℤ → Ω → ℝ) (μ : Measure Ω) (h : ℤ) :
    autocovariance (-X) μ h = autocovariance X μ h := by simp

/-- For a weakly stationary process, $\mathrm{Cov}_\mu(X_t, X_s) = \gamma_X(t - s)$. -/
theorem IsWeaklyStationary.cov_eq_autocovariance {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (t s : ℤ) :
    cov[X t, X s; μ] = autocovariance X μ (t - s) := hX.cov_eq t s

/-- For a weakly stationary process, $\mathrm{Cov}_\mu(X_t, X_{t - h}) = \gamma_X(h)$. -/
theorem IsWeaklyStationary.cov_sub_eq_autocovariance {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (t h : ℤ) :
    cov[X t, X (t - h); μ] = autocovariance X μ h := by
  rw [hX.cov_eq_autocovariance, sub_sub_cancel]

/-- For a weakly stationary process, the lag-$0$ autocovariance equals the marginal variance
$\mathrm{Var}_\mu(X_t)$ at every time $t \in \mathbb{Z}$. -/
theorem IsWeaklyStationary.autocovariance_zero_eq_variance {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (t : ℤ) :
    autocovariance X μ 0 = Var[X t; μ] := by
  have hcov : cov[X t, X t; μ] = autocovariance X μ 0 := by
    simpa using hX.cov_eq_autocovariance t t
  rw [← hcov, covariance_self (hX.memLp t).aemeasurable]

/-- The long-run variance $\sum_{h \in \mathbb{Z}} \gamma_X(h)$ of a discrete-time process
$X : \mathbb{Z} \to \Omega \to \mathbb{R}$ with respect to $\mu$. -/
noncomputable def longRunVariance (X : ℤ → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ∑' h : ℤ, autocovariance X μ h

/-- Definitional equality for `ProbabilityTheory.longRunVariance`. -/
lemma longRunVariance_def (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    longRunVariance X μ = ∑' h : ℤ, autocovariance X μ h := rfl

/-- The lag-$0$ autocovariance $\gamma_X(0) = \mathrm{Cov}_\mu(X_0, X_0)$ is always nonnegative. -/
theorem autocovariance_zero_nonneg (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    0 ≤ autocovariance X μ 0 := by
  rw [autocovariance_apply, covariance]
  exact integral_nonneg fun ω ↦ mul_self_nonneg (X 0 ω - μ[X 0])

/-- The autocovariance sequence of a weakly stationary process is an even function on
$\mathbb{Z}$: $\gamma_X(-h) = \gamma_X(h)$. -/
@[grind =]
theorem IsWeaklyStationary.autocovariance_neg {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (h : ℤ) :
    autocovariance X μ (-h) = autocovariance X μ h := by
  calc autocovariance X μ (-h)
      = autocovariance X μ (0 - h) := by rw [zero_sub]
    _ = cov[X 0, X h; μ] := (hX.cov_eq_autocovariance 0 h).symm
    _ = cov[X h, X 0; μ] := covariance_comm _ _
    _ = autocovariance X μ h := rfl

/-- For a weakly stationary process, $\gamma_X(t - s) = \gamma_X(s - t)$. -/
theorem IsWeaklyStationary.autocovariance_sub_comm {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (t s : ℤ) :
    autocovariance X μ (t - s) = autocovariance X μ (s - t) := by
  rw [← neg_sub s t, hX.autocovariance_neg]

end Definitions

section ProbabilityClosure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Adding a deterministic constant $c$ to every coordinate of a weakly stationary process on a
probability space preserves weak stationarity. -/
theorem IsWeaklyStationary.add_const {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) (c : ℝ) :
    IsWeaklyStationary (fun t ω ↦ X t ω + c) μ := by
  have hint (t : ℤ) : Integrable (X t) μ := (hX.memLp t).integrable one_le_two
  refine ⟨fun t ↦ (hX.memLp t).add (memLp_const c), fun t ↦ ?_, fun t s ↦ ?_⟩
  · rw [integral_add (hint t) (integrable_const c), integral_add (hint 0) (integrable_const c),
      hX.integral_eq t]
  · rw [covariance_add_const_left (hint t), covariance_add_const_right (hint s),
      covariance_add_const_left (hint (t - s)), covariance_add_const_right (hint 0),
      hX.cov_eq t s]

/-- Adding a constant $c$ on a probability space preserves `autocovariance` for $L^2$ processes. -/
theorem autocovariance_add_const {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, MemLp (X t) 2 μ) (c : ℝ)
    (h : ℤ) : autocovariance (fun t ω ↦ X t ω + c) μ h = autocovariance X μ h := by
  rw [autocovariance_apply, autocovariance_apply,
    covariance_add_const_left ((hX h).integrable one_le_two),
    covariance_add_const_right ((hX 0).integrable one_le_two)]

/-- Adding a constant $c$ on a probability space preserves `longRunVariance` for $L^2$ processes. -/
theorem longRunVariance_add_const {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, MemLp (X t) 2 μ) (c : ℝ) :
    longRunVariance (fun t ω ↦ X t ω + c) μ = longRunVariance X μ := by
  simp_rw [longRunVariance_def, autocovariance_add_const hX c]

/-- Centering a weakly stationary process on a probability space by subtracting $\int X_0 \, d\mu$
preserves weak stationarity. -/
theorem IsWeaklyStationary.sub_mean {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X μ) :
    IsWeaklyStationary (fun t ω ↦ X t ω - ∫ ω', X 0 ω' ∂μ) μ := by
  simpa only [sub_eq_add_neg] using hX.add_const (-(∫ ω', X 0 ω' ∂μ))

/-- The centered process $t \mapsto X_t - \int X_0 \, d\mu$ of a weakly stationary process on a
probability space has zero expectation at every time $t \in \mathbb{Z}$. -/
theorem IsWeaklyStationary.integral_sub_mean {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X μ)
    (t : ℤ) : ∫ ω, (X t ω - ∫ ω', X 0 ω' ∂μ) ∂μ = 0 := by
  rw [integral_sub ((hX.memLp t).integrable one_le_two) (integrable_const _), hX.integral_eq t,
    integral_const, probReal_univ, one_smul, sub_self]

/-- Centering a weakly stationary process on a probability space preserves `autocovariance`. -/
theorem IsWeaklyStationary.autocovariance_sub_mean {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X μ)
    (h : ℤ) : autocovariance (fun t ω ↦ X t ω - ∫ ω', X 0 ω' ∂μ) μ h = autocovariance X μ h := by
  simpa only [sub_eq_add_neg] using autocovariance_add_const hX.memLp (-(∫ ω', X 0 ω' ∂μ)) h

/-- Centering a weakly stationary process on a probability space preserves `longRunVariance`. -/
theorem IsWeaklyStationary.longRunVariance_sub_mean {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) :
    longRunVariance (fun t ω ↦ X t ω - ∫ ω', X 0 ω' ∂μ) μ = longRunVariance X μ := by
  simpa only [sub_eq_add_neg] using longRunVariance_add_const hX.memLp (-(∫ ω', X 0 ω' ∂μ))

/-- Every deterministic constant process on a probability space is weakly stationary. -/
theorem IsWeaklyStationary.const (c : ℝ) :
    IsWeaklyStationary (Function.const ℤ (Function.const Ω c)) μ :=
  ⟨fun _ ↦ memLp_const c, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The autocovariance sequence of a constant process on a probability space vanishes. -/
lemma autocovariance_const (c : ℝ) (h : ℤ) :
    autocovariance (Function.const ℤ (Function.const Ω c)) μ h = 0 :=
  covariance_const_left c

end ProbabilityClosure

/-! ### Symmetry, positive definiteness, and Herglotz spectral representation -/

section PositiveDefiniteAndHerglotz

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Lag Cauchy–Schwarz inequality for a weakly stationary process on a finite measure space:
$|\gamma_X(h)| \le \gamma_X(0)$ for every lag $h \in \mathbb{Z}$. -/
theorem IsWeaklyStationary.abs_autocovariance_le {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) (h : ℤ) :
    |autocovariance X μ h| ≤ autocovariance X μ 0 := by
  have h_add : 0 ≤ Var[X h + X 0; μ] := variance_nonneg _ _
  rw [variance_add (hX.memLp h) (hX.memLp 0), ← hX.autocovariance_zero_eq_variance h,
    ← hX.autocovariance_zero_eq_variance 0, ← autocovariance_apply] at h_add
  have h_sub : 0 ≤ Var[X h - X 0; μ] := variance_nonneg _ _
  rw [variance_sub (hX.memLp h) (hX.memLp 0), ← hX.autocovariance_zero_eq_variance h,
    ← hX.autocovariance_zero_eq_variance 0, ← autocovariance_apply] at h_sub
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Real Toeplitz quadratic-form identity: for any finite family of time indices $t : \iota \to
\mathbb{Z}$ and real weights $c : \iota \to \mathbb{R}$, the autocovariance quadratic form equals
the variance of $\sum_i c_i X_{t_i}$. -/
theorem IsWeaklyStationary.sum_mul_autocovariance_sub_eq_variance {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) {ι : Type*} [Fintype ι] (t : ι → ℤ) (c : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, c i * c j * autocovariance X μ (t i - t j) =
      Var[∑ i : ι, fun ω ↦ c i * X (t i) ω; μ] := by
  rw [variance_sum (fun i ↦ (hX.memLp (t i)).const_mul (c i))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right,
    hX.cov_eq_autocovariance (t i) (t j), mul_assoc]

/-- Nonnegativity of the real Toeplitz autocovariance quadratic form for any finite family of
time indices $t : \iota \to \mathbb{Z}$ and weights $c : \iota \to \mathbb{R}$. -/
theorem IsWeaklyStationary.sum_mul_autocovariance_sub_nonneg {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) {ι : Type*} [Fintype ι] (t : ι → ℤ) (c : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * autocovariance X μ (t i - t j) := by
  rw [hX.sum_mul_autocovariance_sub_eq_variance t c]
  exact variance_nonneg _ _

/-- The complexified autocovariance sequence $h \mapsto (\gamma_X(h) : \mathbb{C})$ of a weakly
stationary process is positive definite on the additive group $\mathbb{Z}$. -/
theorem IsWeaklyStationary.isPositiveDefiniteSub_autocovariance {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) :
    TauCeti.IsPositiveDefiniteSub (fun h : ℤ ↦ (autocovariance X μ h : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro m c v
  have hcross :
      ∑ i : Fin m, ∑ j : Fin m, (c i).im * (c j).re * autocovariance X μ (v i - v j) =
        ∑ i : Fin m, ∑ j : Fin m, (c i).re * (c j).im * autocovariance X μ (v i - v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hX.autocovariance_sub_comm (v j) (v i)]
    ring
  have hexpand :
      ∑ i : Fin m, ∑ j : Fin m, c i * conj (c j) * (autocovariance X μ (v i - v j) : ℂ) =
        (((∑ i : Fin m, ∑ j : Fin m, (c i).re * (c j).re * autocovariance X μ (v i - v j)) +
          ∑ i : Fin m, ∑ j : Fin m, (c i).im * (c j).im * autocovariance X μ (v i - v j) : ℝ) :
          ℂ) := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_im, mul_zero, sub_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [Complex.im_sum, Complex.ofReal_im, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, mul_zero, zero_add, mul_neg]
      have hsub :
          ∑ x : Fin m, ∑ x_1 : Fin m,
              (-((c x).re * (c x_1).im) + (c x).im * (c x_1).re) *
                autocovariance X μ (v x - v x_1) =
            (∑ i : Fin m, ∑ j : Fin m, (c i).im * (c j).re * autocovariance X μ (v i - v j)) -
              ∑ i : Fin m, ∑ j : Fin m, (c i).re * (c j).im * autocovariance X μ (v i - v j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub, hcross, sub_self]
  rw [hexpand]
  exact Complex.nonneg_iff.mpr
    ⟨add_nonneg (hX.sum_mul_autocovariance_sub_nonneg v fun i ↦ (c i).re)
      (hX.sum_mul_autocovariance_sub_nonneg v fun i ↦ (c i).im), rfl⟩

/-- **Herglotz spectral representation for weakly stationary processes.** For every weakly
stationary process $X$ on a finite measure space, there exists a finite positive measure $\nu$ on
the unit circle `Circle` whose Fourier–Stieltjes moments recover the autocovariance sequence:
$(\gamma_X(h) : \mathbb{C}) = \int_{\mathbb{T}} z^h \, d\nu(z)$ for all $h \in \mathbb{Z}$. -/
theorem IsWeaklyStationary.exists_spectral_measure {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) :
    ∃ ν : Measure Circle, IsFiniteMeasure ν ∧
      ∀ h : ℤ, (autocovariance X μ h : ℂ) = ∫ z : Circle, (z : ℂ) ^ h ∂ν :=
  TauCeti.exists_isFiniteMeasure_integral_zpow_eq
    (fun h : ℤ ↦ (autocovariance X μ h : ℂ)) hX.isPositiveDefiniteSub_autocovariance

end PositiveDefiniteAndHerglotz

/-! ### Cesàro partial-sum variance identity and long-run variance asymptotics -/

section DiagonalCountHelper

/-- The number of index pairs $(a, b) \in \{0, \dots, m - 1\}^2$ at lag $a - b = h$ is
$m - |h|$ (clamped to $0$ in $\mathbb{N}$ when $m \le |h|$). -/
private lemma card_filter_sub_eq (m : ℕ) (h : ℤ) :
    #{p ∈ range m ×ˢ range m | (p.1 : ℤ) - (p.2 : ℤ) = h} = m - h.natAbs := by
  rcases le_or_gt 0 h with hh | hh
  · rw [← card_range (m - h.natAbs)]
    symm
    refine card_bij (fun k _ ↦ (k + h.natAbs, k)) (fun k hk ↦ ?_) (fun a _ b _ hab ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [mem_range] at hk
      simp only [mem_filter, mem_product, mem_range]
      omega
    · exact (Prod.mk.inj hab).2
    · simp only [mem_filter, mem_product, mem_range] at hp
      exact ⟨p.2, mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
  · rw [← card_range (m - h.natAbs)]
    symm
    refine card_bij (fun k _ ↦ (k, k + h.natAbs)) (fun k hk ↦ ?_) (fun a _ b _ hab ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [mem_range] at hk
      simp only [mem_filter, mem_product, mem_range]
      omega
    · exact (Prod.mk.inj hab).1
    · simp only [mem_filter, mem_product, mem_range] at hp
      exact ⟨p.1, mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩

/-- Folding a symmetric integer sum over $[-(n - 1), n - 1]$ for an even function $g : \mathbb{Z}
\to \mathbb{R}$ when $n > 0$. -/
private lemma sum_Icc_even_eq_zero_add_two_sum_Ico {n : ℕ} (hn : 0 < n) {g : ℤ → ℝ}
    (hg : ∀ h : ℤ, g (-h) = g h) :
    ∑ h ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ), g h =
      g 0 + 2 * ∑ h ∈ Finset.Ico 1 n, g (h : ℤ) := by
  have hdisj₁ : Disjoint (Finset.Icc (-(n - 1 : ℤ)) (-1)) ({0} : Finset ℤ) := by
    simp only [Finset.disjoint_left, mem_Icc, mem_singleton]
    omega
  have hdisj₂ :
      Disjoint (Finset.Icc (-(n - 1 : ℤ)) (-1) ∪ {0}) (Finset.Icc (1 : ℤ) (n - 1 : ℤ)) := by
    simp only [Finset.disjoint_left, mem_union, mem_Icc, mem_singleton]
    omega
  have hunion :
      Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) =
        (Finset.Icc (-(n - 1 : ℤ)) (-1) ∪ {0}) ∪ Finset.Icc (1 : ℤ) (n - 1 : ℤ) := by
    ext x
    simp only [mem_Icc, mem_union, mem_singleton]
    omega
  have hpos :
      ∑ h ∈ Finset.Icc (1 : ℤ) (n - 1 : ℤ), g h = ∑ k ∈ Finset.Ico 1 n, g (k : ℤ) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ)) (fun k hk ↦ ?_) (fun a _ b _ hab ↦ by omega)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [mem_Ico] at hk
      simp only [mem_Icc]
      omega
    · simp only [mem_Icc] at hx
      exact ⟨x.natAbs, mem_Ico.mpr (by omega), by omega⟩
  have hneg :
      ∑ h ∈ Finset.Icc (-(n - 1 : ℤ)) (-1), g h = ∑ k ∈ Finset.Ico 1 n, g (k : ℤ) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ -(k : ℤ)) (fun k hk ↦ ?_) (fun a _ b _ hab ↦ by omega)
      (fun x hx ↦ ?_) (fun k _ ↦ (hg (k : ℤ)).symm)
    · simp only [mem_Ico] at hk
      simp only [mem_Icc]
      omega
    · simp only [mem_Icc] at hx
      exact ⟨x.natAbs, mem_Ico.mpr (by omega), by omega⟩
  rw [hunion, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁, Finset.sum_singleton, hneg, hpos]
  ring

end DiagonalCountHelper

section CesaroLongRunVariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Symmetric series decomposition of `ProbabilityTheory.longRunVariance` for any weakly
stationary process with summable autocovariance sequence:
$\sum_{h \in \mathbb{Z}} \gamma_X(h) = \gamma_X(0) + 2 \sum_{h = 0}^{\infty} \gamma_X(h + 1)$. -/
theorem IsWeaklyStationary.longRunVariance_eq_add_two_tsum {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsWeaklyStationary X μ) (hsum : Summable (autocovariance X μ)) :
    longRunVariance X μ =
      autocovariance X μ 0 + 2 * ∑' h : ℕ, autocovariance X μ ((h : ℤ) + 1) := by
  have hf₁ : Summable fun h : ℕ ↦ autocovariance X μ ((h : ℤ) + 1) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have hf₂ : Summable fun h : ℕ ↦ autocovariance X μ (-((h : ℤ) + 1)) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  rw [longRunVariance_def, tsum_of_add_one_of_neg_add_one hf₁ hf₂]
  simp only [hX.autocovariance_neg]
  ring

section FiniteMeasure

variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Exact finite-sample Fejér partial-sum variance identity.** For a weakly stationary process
$X$ on a finite measure space and every sample size $n > 0$,
$\mathrm{Var}_\mu(\sum_{t = 0}^{n - 1} X_t) / n = \sum_{h = -(n - 1)}^{n - 1} (1 - |h| / n)
\gamma_X(h)$. -/
theorem IsWeaklyStationary.variance_sum_range_div_eq_sum_Icc {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) {n : ℕ} (hn : 0 < n) :
    (Var[∑ t ∈ Finset.range n, X (t : ℤ); μ]) / (n : ℝ) =
      ∑ h ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
        (1 - (h.natAbs : ℝ) / (n : ℝ)) * autocovariance X μ h := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [variance_sum' (X := fun t : ℕ ↦ X (t : ℤ)) (fun t _ ↦ hX.memLp (t : ℤ))]
  have hcov :
      ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, cov[X (t : ℤ), X (s : ℤ); μ] =
        ∑ p ∈ Finset.range n ×ˢ Finset.range n, autocovariance X μ ((p.1 : ℤ) - (p.2 : ℤ)) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun s _ ↦ hX.cov_eq_autocovariance (t : ℤ) (s : ℤ)
  have hmaps :
      ∀ p ∈ Finset.range n ×ˢ Finset.range n,
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) := by
    intro p hp
    simp only [mem_product, mem_range] at hp
    simp only [mem_Icc]
    omega
  rw [hcov, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hle : h.natAbs ≤ n := by
    simp only [mem_Icc] at hh
    omega
  have hfib :
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
          (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = h),
        autocovariance X μ ((p.1 : ℤ) - (p.2 : ℤ)) =
          ((n - h.natAbs : ℕ) : ℝ) * autocovariance X μ h := by
    calc ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
            (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = h),
          autocovariance X μ ((p.1 : ℤ) - (p.2 : ℤ))
        = ∑ _p ∈ (Finset.range n ×ˢ Finset.range n).filter
            (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = h), autocovariance X μ h := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ = ((n - h.natAbs : ℕ) : ℝ) * autocovariance X μ h := by
          rw [Finset.sum_const, card_filter_sub_eq, nsmul_eq_mul]
  rw [hfib, Nat.cast_sub hle, mul_div_right_comm, sub_div, div_self hn0]

/-- **Folded one-sided Fejér partial-sum variance identity.** For a weakly stationary process $X$
on a finite measure space and every sample size $n > 0$,
$\mathrm{Var}_\mu(\sum_{t = 0}^{n - 1} X_t) / n = \gamma_X(0) + 2 \sum_{h = 1}^{n - 1}
(1 - h / n) \gamma_X(h)$. -/
theorem IsWeaklyStationary.variance_sum_range_div_eq_add_two_sum_Ico {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) {n : ℕ} (hn : 0 < n) :
    (Var[∑ t ∈ Finset.range n, X (t : ℤ); μ]) / (n : ℝ) =
      autocovariance X μ 0 +
        2 * ∑ h ∈ Finset.Ico 1 n, (1 - (h : ℝ) / (n : ℝ)) * autocovariance X μ (h : ℤ) := by
  rw [hX.variance_sum_range_div_eq_sum_Icc hn,
    sum_Icc_even_eq_zero_add_two_sum_Ico hn
      (g := fun h : ℤ ↦ (1 - (h.natAbs : ℝ) / (n : ℝ)) * autocovariance X μ h)]
  · simp only [Int.natAbs_zero, CharP.cast_eq_zero, zero_div, sub_zero, one_mul,
      Int.natAbs_natCast]
  · intro h
    simp only [Int.natAbs_neg, hX.autocovariance_neg]

/-- **Cesàro limit to the long-run variance.** Under absolute summability
$\sum_{h \in \mathbb{Z}} |\gamma_X(h)| < \infty$, the normalized partial-sum variance
$\mathrm{Var}_\mu(\sum_{t = 0}^{n - 1} X_t) / n$ converges to `ProbabilityTheory.longRunVariance`
as $n \to \infty$. -/
theorem IsWeaklyStationary.tendsto_variance_sum_range_div {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) (hsum : Summable (fun h : ℤ ↦ |autocovariance X μ h|)) :
    Filter.Tendsto (fun n : ℕ ↦ (Var[∑ t ∈ Finset.range n, X (t : ℤ); μ]) / (n : ℝ))
      Filter.atTop (nhds (longRunVariance X μ)) := by
  let F : ℕ → ℤ → ℝ := fun n h ↦
    if h.natAbs < n then (1 - (h.natAbs : ℝ) / (n : ℝ)) * autocovariance X μ h else 0
  have hdom : Filter.Tendsto (fun n : ℕ ↦ ∑' h : ℤ, F n h) Filter.atTop
      (nhds (longRunVariance X μ)) := by
    rw [longRunVariance_def]
    refine tendsto_tsum_of_dominated_convergence hsum (fun h ↦ ?_)
      (Eventually.of_forall fun n h ↦ ?_)
    · have hdiv : Filter.Tendsto (fun n : ℕ ↦ (h.natAbs : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (h.natAbs : ℝ)
      have hlin : Filter.Tendsto
          (fun n : ℕ ↦ (1 - (h.natAbs : ℝ) / (n : ℝ)) * autocovariance X μ h)
          Filter.atTop (nhds (autocovariance X μ h)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).mul_const
          (autocovariance X μ h)
      refine hlin.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop h.natAbs] with n hn
      exact (ite_eq_left hn).symm
    · dsimp only [F]
      split_ifs with hlt
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hlt)
        have h1 : 0 ≤ 1 - (h.natAbs : ℝ) / (n : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]
          exact Nat.cast_le.mpr hlt.le
        have h2 : 1 - (h.natAbs : ℝ) / (n : ℝ) ≤ 1 :=
          sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
        exact mul_le_of_le_one_left (abs_nonneg _) h2
      · simp
  refine hdom.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have htsum : ∑' h : ℤ, F n h =
      ∑ h ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ), F n h := by
    refine tsum_eq_sum fun h hh ↦ ?_
    have hge : ¬ h.natAbs < n := by
      simp only [mem_Icc] at hh
      omega
    exact ite_eq_right hge
  rw [htsum, hX.variance_sum_range_div_eq_sum_Icc hn]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hlt : h.natAbs < n := by
    simp only [mem_Icc] at hh
    omega
  exact ite_eq_left hlt

/-- For a weakly stationary process on a finite measure space with absolutely summable
autocovariance sequence, the long-run variance is nonnegative: $0 \le \sum_{h \in \mathbb{Z}}
\gamma_X(h)$. -/
theorem IsWeaklyStationary.longRunVariance_nonneg {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) (hsum : Summable (fun h : ℤ ↦ |autocovariance X μ h|)) :
    0 ≤ longRunVariance X μ :=
  ge_of_tendsto' (hX.tendsto_variance_sum_range_div hsum) fun n ↦
    div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg n)

end FiniteMeasure

end CesaroLongRunVariance

/-! ### Finite-sample empirical autocovariance and Bartlett long-run variance estimator -/

section BartlettEstimator

/-- The uncentered lag-$h$ empirical autocovariance
$\hat{\gamma}_n(h) = n^{-1} \sum_{i - j = h} x_i x_j$ of a finite sample $x : \mathrm{Fin}\, n \to
\mathbb{R}$. -/
noncomputable def sampleAutocov {n : ℕ} (x : Fin n → ℝ) (h : ℤ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = h), x p.1 * x p.2

/-- Definitional equality for `ProbabilityTheory.sampleAutocov`. -/
lemma sampleAutocov_def {n : ℕ} (x : Fin n → ℝ) :
    sampleAutocov x = fun h : ℤ ↦
      (n : ℝ)⁻¹ * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = h), x p.1 * x p.2 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.sampleAutocov` at lag $h$. -/
@[grind =]
lemma sampleAutocov_apply {n : ℕ} (x : Fin n → ℝ) (h : ℤ) :
    sampleAutocov x h =
      (n : ℝ)⁻¹ * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = h), x p.1 * x p.2 := rfl

/-- Evenness of the empirical autocovariance: $\hat{\gamma}_n(-h) = \hat{\gamma}_n(h)$. -/
@[simp, grind =]
theorem sampleAutocov_neg {n : ℕ} (x : Fin n → ℝ) (h : ℤ) :
    sampleAutocov x (-h) = sampleAutocov x h := by
  simp only [sampleAutocov_apply]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
    (fun a _ b _ hab ↦ Prod.swap_injective hab)
    (fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩)
    (fun p _ ↦ mul_comm (x p.1) (x p.2))
  · simp only [mem_filter, mem_product, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    omega
  · simp only [mem_filter, mem_product, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    omega

/-- The empirical autocovariance vanishes for lags satisfying $n \le |h|$. -/
theorem sampleAutocov_eq_zero_of_le_natAbs {n : ℕ} (x : Fin n → ℝ) {h : ℤ}
    (hh : n ≤ h.natAbs) : sampleAutocov x h = 0 := by
  rw [sampleAutocov_apply]
  have hfilter :
      (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = h) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hsub
    have hp1 : p.1.val < n := p.1.isLt
    have hp2 : p.2.val < n := p.2.isLt
    omega
  rw [hfilter, Finset.sum_empty, mul_zero]

/-- The Bartlett kernel (Newey–West) long-run variance estimator at bandwidth $b \in \mathbb{N}$:
$\hat{\Omega}_{n, b} = \sum_{h = -b}^{b} (1 - |h| / (b + 1)) \hat{\gamma}_n(h)$. -/
noncomputable def bartlettLongRunVar {n : ℕ} (x : Fin n → ℝ) (b : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
    (1 - (h.natAbs : ℝ) / ((b : ℝ) + 1)) * sampleAutocov x h

/-- Definitional equality for `ProbabilityTheory.bartlettLongRunVar`. -/
lemma bartlettLongRunVar_def {n : ℕ} (x : Fin n → ℝ) (b : ℕ) :
    bartlettLongRunVar x b =
      ∑ h ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
        (1 - (h.natAbs : ℝ) / ((b : ℝ) + 1)) * sampleAutocov x h := rfl

/-- Extension of a finite sample $x : \mathrm{Fin}\, n \to \mathbb{R}$ to $\mathbb{Z}$ by zero
outside $\{0, \dots, n - 1\}$. -/
def extendSampleZero {n : ℕ} (x : Fin n → ℝ) (t : ℤ) : ℝ :=
  if ht : 0 ≤ t ∧ t < (n : ℤ) then x ⟨t.natAbs, by omega⟩ else 0

/-- Definitional equality for `ProbabilityTheory.extendSampleZero`. -/
lemma extendSampleZero_def {n : ℕ} (x : Fin n → ℝ) (t : ℤ) :
    extendSampleZero x t =
      if ht : 0 ≤ t ∧ t < (n : ℤ) then x ⟨t.natAbs, by omega⟩ else 0 := rfl

/-- Evaluating `extendSampleZero x` at an in-range index `(i : ℤ)` for `i : Fin n` recovers
`x i`. -/
@[simp, grind =]
lemma extendSampleZero_natCast {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    extendSampleZero x (i : ℤ) = x i := by
  have hi : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (n : ℤ) := ⟨Nat.cast_nonneg i.val, Nat.cast_lt.mpr i.isLt⟩
  rw [extendSampleZero_def, dite_eq_left hi]
  rfl

/-- Evaluating `extendSampleZero x` at a negative index `t < 0` yields `0`. -/
@[simp, grind =]
lemma extendSampleZero_of_lt_zero {n : ℕ} (x : Fin n → ℝ) {t : ℤ} (ht : t < 0) :
    extendSampleZero x t = 0 := by
  rw [extendSampleZero_def, dite_eq_right (by omega)]

/-- Evaluating `extendSampleZero x` at an out-of-range index `(n : ℤ) ≤ t` yields `0`. -/
@[simp, grind =]
lemma extendSampleZero_of_le {n : ℕ} (x : Fin n → ℝ) {t : ℤ} (ht : (n : ℤ) ≤ t) :
    extendSampleZero x t = 0 := by
  rw [extendSampleZero_def, dite_eq_right (by omega)]

private lemma extendSampleZero_eq_sum_ite {n : ℕ} (x : Fin n → ℝ) (t : ℤ) :
    extendSampleZero x t = ∑ i : Fin n, if (i : ℤ) = t then x i else 0 := by
  by_cases ht : 0 ≤ t ∧ t < (n : ℤ)
  · let i₀ : Fin n := ⟨t.natAbs, by omega⟩
    have hi₀ : (i₀ : ℤ) = t := by
      change (t.natAbs : ℤ) = t
      omega
    rw [extendSampleZero_def, dite_eq_left ht,
      Finset.sum_eq_single i₀ (fun j _ hj ↦ ite_eq_right fun hjt ↦ hj ?_)
        (fun hmem ↦ (hmem (mem_univ _)).elim),
      ite_eq_left hi₀]
    exact Fin.ext (by omega)
  · rw [extendSampleZero_def, dite_eq_right ht]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hit ↦ ht ?_
    have hi := i.isLt
    omega

/-- **Windowed block-sum of squares identity for the Bartlett kernel estimator.** For every
positive sample size $n > 0$, bandwidth $b \in \mathbb{N}$, and sample $x : \mathrm{Fin}\, n \to
\mathbb{R}$, rescaling $\hat{\Omega}_{n, b}$ by $n (b + 1)$ yields the sum of squared moving
block sums of length $b + 1$ of the zero-padded sample. -/
theorem mul_bartlettLongRunVar_eq_sum_sq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (b : ℕ) :
    (n : ℝ) * ((b : ℝ) + 1) * bartlettLongRunVar x b =
      ∑ s ∈ Finset.Icc (-(b : ℤ)) ((n : ℤ) - 1),
        (∑ r ∈ Finset.range (b + 1), extendSampleZero x (s + (r : ℤ))) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb0 : (b : ℝ) + 1 ≠ 0 := by positivity
  -- Step 1: Express the LHS as a double sum over `(i, j) : Fin n × Fin n` weighted by
  -- `((b + 1 - |i - j| : ℕ) : ℝ)`.
  have hlhs :
      (n : ℝ) * ((b : ℝ) + 1) * bartlettLongRunVar x b =
        ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (((b + 1 - ((p.1 : ℤ) - (p.2 : ℤ)).natAbs : ℕ) : ℝ)) * (x p.1 * x p.2) := by
    rw [bartlettLongRunVar_def, Finset.mul_sum]
    have hterm :
        ∑ h ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
            (n : ℝ) * ((b : ℝ) + 1) *
              ((1 - (h.natAbs : ℝ) / ((b : ℝ) + 1)) * sampleAutocov x h) =
          ∑ h ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
            ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
                (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = h),
              (((b + 1 - ((p.1 : ℤ) - (p.2 : ℤ)).natAbs : ℕ) : ℝ)) * (x p.1 * x p.2) := by
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hle : h.natAbs ≤ b + 1 := by
        simp only [mem_Icc] at hh
        omega
      have hcoef :
          (n : ℝ) * ((b : ℝ) + 1) * ((1 - (h.natAbs : ℝ) / ((b : ℝ) + 1)) * (n : ℝ)⁻¹) =
            ((b + 1 - h.natAbs : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        field_simp [hn0, hb0]
      let S_h := ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = h), x p.1 * x p.2
      have hassoc :
          (n : ℝ) * ((b : ℝ) + 1) * ((1 - (h.natAbs : ℝ) / ((b : ℝ) + 1)) * ((n : ℝ)⁻¹ * S_h)) =
            ((n : ℝ) * ((b : ℝ) + 1) * ((1 - (h.natAbs : ℝ) / ((b : ℝ) + 1)) * (n : ℝ)⁻¹)) * S_h :=
        by ring
      rw [sampleAutocov_apply, hassoc, hcoef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hterm]
    let S := (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(b : ℤ)) (b : ℤ))
    have hmaps : ∀ p ∈ S, (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(b : ℤ)) (b : ℤ) :=
      fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hfib :
        ∑ h ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
            ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
                (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = h),
              (((b + 1 - ((p.1 : ℤ) - (p.2 : ℤ)).natAbs : ℕ) : ℝ)) * (x p.1 * x p.2) =
          ∑ p ∈ S, (((b + 1 - ((p.1 : ℤ) - (p.2 : ℤ)).natAbs : ℕ) : ℝ)) * (x p.1 * x p.2) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      congr 1
      ext p
      simp only [S, mem_filter, mem_product, mem_univ, true_and]
      exact ⟨fun hp ↦ ⟨hp ▸ hh, hp⟩, fun hp ↦ hp.2⟩
    rw [hfib]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpS ↦ ?_
    simp only [S, mem_filter, mem_product, mem_univ, true_and, mem_Icc] at hpS
    have hzero : b + 1 - ((p.1 : ℤ) - (p.2 : ℤ)).natAbs = 0 := by omega
    simp [hzero]
  -- Step 2: Expand the RHS block-sum squares and collapse the shift sum via `sum_eq_single`.
  rw [hlhs]
  symm
  calc ∑ s ∈ Finset.Icc (-(b : ℤ)) ((n : ℤ) - 1),
        (∑ r ∈ Finset.range (b + 1), extendSampleZero x (s + (r : ℤ))) ^ 2
      = ∑ s ∈ Finset.Icc (-(b : ℤ)) ((n : ℤ) - 1),
          ∑ rq ∈ Finset.range (b + 1) ×ˢ Finset.range (b + 1),
            extendSampleZero x (s + (rq.1 : ℤ)) * extendSampleZero x (s + (rq.2 : ℤ)) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    _ = ∑ rq ∈ Finset.range (b + 1) ×ˢ Finset.range (b + 1),
          ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
            ∑ s ∈ Finset.Icc (-(b : ℤ)) ((n : ℤ) - 1),
              (if (p.1 : ℤ) = s + (rq.1 : ℤ) ∧ (p.2 : ℤ) = s + (rq.2 : ℤ)
                then x p.1 * x p.2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rq _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [extendSampleZero_eq_sum_ite, extendSampleZero_eq_sum_ite,
          Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp_all
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          ∑ rq ∈ Finset.range (b + 1) ×ˢ Finset.range (b + 1),
            if (rq.1 : ℤ) - (rq.2 : ℤ) = (p.1 : ℤ) - (p.2 : ℤ) then x p.1 * x p.2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun rq hrq ↦ ?_
        simp only [mem_product, mem_range] at hrq
        have hp1 := p.1.isLt
        have hs_mem : (p.1 : ℤ) - (rq.1 : ℤ) ∈ Finset.Icc (-(b : ℤ)) ((n : ℤ) - 1) := by
          simp only [mem_Icc]
          omega
        rw [Finset.sum_eq_single ((p.1 : ℤ) - (rq.1 : ℤ))
          (fun s _ hs ↦ ite_eq_right fun hcond ↦ hs (by omega))
          (fun hnot ↦ (hnot hs_mem).elim)]
        by_cases hlag : (rq.1 : ℤ) - (rq.2 : ℤ) = (p.1 : ℤ) - (p.2 : ℤ)
        · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hlag]
        · rw [ite_eq_right (by omega), ite_eq_right hlag]
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (((b + 1 - ((p.1 : ℤ) - (p.2 : ℤ)).natAbs : ℕ) : ℝ)) * (x p.1 * x p.2) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const,
          card_filter_sub_eq (b + 1) ((p.1 : ℤ) - (p.2 : ℤ)), nsmul_eq_mul]

/-- **Universal deterministic nonnegativity of the Bartlett long-run variance estimator.**
For every sample size $n \in \mathbb{N}$, bandwidth $b \in \mathbb{N}$, and finite sample
$x : \mathrm{Fin}\, n \to \mathbb{R}$, we have $0 \le \hat{\Omega}_{n, b}$. -/
theorem bartlettLongRunVar_nonneg {n : ℕ} (x : Fin n → ℝ) (b : ℕ) :
    0 ≤ bartlettLongRunVar x b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bartlettLongRunVar_def, sampleAutocov_apply]
  · have hpos : 0 < (n : ℝ) * ((b : ℝ) + 1) := by positivity
    have hmul : 0 ≤ (n : ℝ) * ((b : ℝ) + 1) * bartlettLongRunVar x b := by
      rw [mul_bartlettLongRunVar_eq_sum_sq hn x b]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right hmul hpos

end BartlettEstimator

/-! ### Nontrivial positive and negative separation witnesses -/

section SeparationWitnesses

/-- The fair-coin probability measure $\frac{1}{2} \delta_{\mathrm{true}} + \frac{1}{2}
\delta_{\mathrm{false}}$ on `Bool`. -/
private noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp [fairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma memLp_bool_of_isFiniteMeasure (f : Bool → ℝ) (ν : Measure Bool)
    [IsFiniteMeasure ν] : MemLp f 2 ν :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (max |f true| |f false|) <|
    Eventually.of_forall fun b ↦ by cases b <;> simp [Real.norm_eq_abs]

private lemma memLp_fairCoinMeasure (f : Bool → ℝ) : MemLp f 2 fairCoinMeasure :=
  memLp_bool_of_isFiniteMeasure f fairCoinMeasure

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (f true + f false) / 2 := by
  have hhalf : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
  have hint_t : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := by
    rw [hhalf]
    exact (memLp_bool_of_isFiniteMeasure f ((2⁻¹ : ℝ≥0) • Measure.dirac true)).integrable
      one_le_two
  have hint_f : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := by
    rw [hhalf]
    exact (memLp_bool_of_isFiniteMeasure f ((2⁻¹ : ℝ≥0) • Measure.dirac false)).integrable
      one_le_two
  rw [fairCoinMeasure, integral_add_measure hint_t hint_f,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma covariance_rademacherSign_self :
    cov[rademacherSign, rademacherSign; fairCoinMeasure] = 1 := by
  rw [covariance, integral_fairCoinMeasure, integral_fairCoinMeasure]
  norm_num [rademacherSign]

/-- **Positive separation witness.** There exists a nontrivial probability space $(\Omega, \mu)$
and a weakly stationary process $X : \mathbb{Z} \to \Omega \to \mathbb{R}$ with lag-$0$
autocovariance $\gamma_X(0) = 1 > 0$. -/
theorem exists_nontrivial_isWeaklyStationary_pos_autocovariance :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        IsWeaklyStationary X μ ∧ autocovariance X μ 0 = 1 ∧ 0 < autocovariance X μ 0 := by
  refine ⟨Bool, inferInstance, fairCoinMeasure, fun _ ↦ rademacherSign,
    inferInstance, inferInstance, ?_, covariance_rademacherSign_self, ?_⟩
  · exact ⟨fun _ ↦ memLp_fairCoinMeasure rademacherSign, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rw [autocovariance_apply, covariance_rademacherSign_self]
    exact zero_lt_one

/-- **Negative separation witness (drifting mean with shift-invariant covariance).** There exists a
nontrivial probability space $(\Omega, \mu)$ and an $L^2(\mu)$ process $X : \mathbb{Z} \to \Omega
\to \mathbb{R}$ whose covariance is shift-invariant ($\mathrm{Cov}_\mu(X_t, X_s) =
\mathrm{Cov}_\mu(X_{t - s}, X_0)$ for all $t, s \in \mathbb{Z}$), yet whose mean drifts
($\int X_1 \, d\mu = 1 \ne 0 = \int X_0 \, d\mu$), hence failing weak stationarity. -/
theorem exists_nontrivial_memLp_not_isWeaklyStationary_of_mean :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧ (∀ t : ℤ, MemLp (X t) 2 μ) ∧
        (∀ t s : ℤ, cov[X t, X s; μ] = cov[X (t - s), X 0; μ]) ∧
        (∫ ω, X 1 ω ∂μ = 1 ∧ ∫ ω, X 0 ω ∂μ = 0) ∧
        (∃ t : ℤ, ∫ ω, X t ω ∂μ ≠ ∫ ω, X 0 ω ∂μ) ∧ ¬ IsWeaklyStationary X μ := by
  let X : ℤ → Bool → ℝ := fun t b ↦ (t : ℝ) + rademacherSign b
  have hint : Integrable rademacherSign fairCoinMeasure :=
    (memLp_fairCoinMeasure rademacherSign).integrable one_le_two
  have h1 : ∫ b, X 1 b ∂fairCoinMeasure = 1 := by
    rw [integral_fairCoinMeasure]; norm_num [X, rademacherSign]
  have h0 : ∫ b, X 0 b ∂fairCoinMeasure = 0 := by
    rw [integral_fairCoinMeasure]; norm_num [X, rademacherSign]
  refine ⟨Bool, inferInstance, fairCoinMeasure, X, inferInstance, inferInstance,
    fun t ↦ memLp_fairCoinMeasure (X t), fun t s ↦ ?_, ⟨h1, h0⟩,
    ⟨1, by rw [h1, h0]; exact one_ne_zero⟩,
    fun hstat ↦ one_ne_zero (h1.symm.trans ((hstat.integral_eq 1).trans h0))⟩
  rw [covariance_const_add_left hint (t : ℝ), covariance_const_add_right hint (s : ℝ),
    covariance_const_add_left hint ((t - s : ℤ) : ℝ), covariance_const_add_right hint ((0 : ℤ) : ℝ)]

/-- **Negative separation witness (centered heteroskedastic variance).** There exists a nontrivial
probability space $(\Omega, \mu)$ and a centered $L^2(\mu)$ process $X : \mathbb{Z} \to \Omega \to
\mathbb{R}$ ($\int X_t \, d\mu = 0$ for all $t \in \mathbb{Z}$) with time-varying variance
$\mathrm{Var}_\mu(X_t) = (|t| + 1)^2$, hence failing weak stationarity. -/
theorem exists_nontrivial_centered_memLp_not_isWeaklyStationary :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧ (∀ t : ℤ, MemLp (X t) 2 μ) ∧
        (∀ t : ℤ, ∫ ω, X t ω ∂μ = 0) ∧
        (∀ t : ℤ, Var[X t; μ] = ((t.natAbs : ℝ) + 1) ^ 2) ∧ ¬ IsWeaklyStationary X μ := by
  let X : ℤ → Bool → ℝ := fun t b ↦ ((t.natAbs : ℝ) + 1) * rademacherSign b
  have hvar (t : ℤ) : Var[X t; fairCoinMeasure] = ((t.natAbs : ℝ) + 1) ^ 2 := by
    rw [← covariance_self (memLp_fairCoinMeasure (X t)).aemeasurable]
    change cov[fun b ↦ ((t.natAbs : ℝ) + 1) * rademacherSign b,
      fun b ↦ ((t.natAbs : ℝ) + 1) * rademacherSign b; fairCoinMeasure] = _
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_rademacherSign_self]
    ring
  refine ⟨Bool, inferInstance, fairCoinMeasure, X, inferInstance, inferInstance,
    fun t ↦ memLp_fairCoinMeasure (X t), fun t ↦ ?_, hvar, fun hstat ↦ ?_⟩
  · rw [integral_fairCoinMeasure]
    simp only [X, rademacherSign, Bool.false_eq_true, ↓reduceIte]
    ring
  · have h1 := (hstat.autocovariance_zero_eq_variance 1).symm.trans
      (hstat.autocovariance_zero_eq_variance 0)
    rw [hvar 1, hvar 0] at h1
    norm_num at h1

end SeparationWitnesses

end ProbabilityTheory
