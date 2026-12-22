/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.KacMurdockSzego
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import PaperLib.Statistics.TimeSeries.GaussianLinearProcess
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Stationary Causal Gaussian AR(1) Processes

This module constructs and analyzes the stationary causal first-order autoregressive (`AR(1)`)
Gaussian process
$$X_t(\omega) = \sum_{j = 0}^{\infty} \lambda^j \omega_{t - j} \qquad (|\lambda| < 1)$$
on the canonical two-sided i.i.d. standard Gaussian innovation space
`(ℤ → ℝ, stdGaussianSeqMeasure)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.ar1Filter`, `ProbabilityTheory.ar1GaussianProcess`,
  `ProbabilityTheory.ar1GaussianBlock`: the geometric impulse-response filter `j ↦ λ^j`, the
  stationary causal Gaussian `AR(1)` process, and finite contiguous length-`N` blocks
  `(X_{t₀ + i})_{0 ≤ i < N}` in `EuclideanSpace ℝ (Fin N)`, each with `_def` and
  `@[simp, grind =]` `_apply` API lemmas.
* `ProbabilityTheory.summable_sq_ar1Filter`, `ProbabilityTheory.tsum_sq_ar1Filter`,
  `ProbabilityTheory.tsum_mul_shift_ar1Filter`: square-summability and exact geometric
  autocorrelation sums for `|λ| < 1`.
* `ProbabilityTheory.linearPartialSum_ar1Filter_succ`,
  `ProbabilityTheory.ar1GaussianProcess_succ_ae`: finite-truncation shift identity and the
  almost-sure `AR(1)` recurrence `X_{t + 1} = λ X_t + ω_{t + 1}`.
* `ProbabilityTheory.measurable_innovationFiltration_ar1GaussianProcess`,
  `ProbabilityTheory.measurable_ar1GaussianProcess`,
  `ProbabilityTheory.measurable_ar1GaussianBlock`,
  `ProbabilityTheory.memLp_two_ar1GaussianProcess`,
  `ProbabilityTheory.integral_ar1GaussianProcess_eq_zero`,
  `ProbabilityTheory.variance_ar1GaussianProcess`,
  `ProbabilityTheory.integral_sq_ar1GaussianProcess`,
  `ProbabilityTheory.covariance_ar1GaussianProcess`,
  `ProbabilityTheory.integral_mul_ar1GaussianProcess`,
  `ProbabilityTheory.isWeaklyStationary_ar1GaussianProcess`,
  `ProbabilityTheory.autocovariance_ar1GaussianProcess`: measurability, $L^2$ regularity,
  exact moments, weak stationarity, and geometric autocovariance
  `γ(h) = (1 - λ²)⁻¹ λ^{|h|}`.
* `ProbabilityTheory.hasLaw_ar1GaussianProcess`,
  `ProbabilityTheory.hasLaw_ar1GaussianBlock`,
  `ProbabilityTheory.multivariateGaussian_kmsCovMatrix_eq_map_sqrt`,
  `ProbabilityTheory.hasLaw_kmsCovSqrt_mul_stdGaussian`: univariate Gaussian law, finite-block
  multivariate Gaussian law with Kac–Murdock–Szegő covariance matrix `Matrix.kmsCovMatrix N λ`,
  and exact pushforward representation via `CFC.sqrt (Matrix.kmsCovMatrix N λ)`.

## References

* Hugo J. Bello, *Granger causality test for heteroskedastic and structural-break time series
  using generalized least squares*, arXiv:2301.03085 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Topology Real
open scoped ENNReal NNReal BigOperators ProbabilityTheory Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### 1. Definitions -/

section Definitions

/-- Geometric causal impulse-response filter $a_j(\lambda) = \lambda^j$ of an `AR(1)` process. -/
@[expose]
def ar1Filter (lam : ℝ) (j : ℕ) : ℝ :=
  lam ^ j

/-- Definitional expansion of `ProbabilityTheory.ar1Filter`. -/
lemma ar1Filter_def (lam : ℝ) : ar1Filter lam = fun j : ℕ ↦ lam ^ j := rfl

/-- Evaluation formula for `ProbabilityTheory.ar1Filter`. -/
@[simp, grind =]
lemma ar1Filter_apply (lam : ℝ) (j : ℕ) : ar1Filter lam j = lam ^ j := rfl

/-- Stationary causal Gaussian `AR(1)` process
$X_t(\omega) = \sum_{j = 0}^{\infty} \lambda^j \omega_{t - j}$ defined via
`ProbabilityTheory.gaussianLinearProcess` on the two-sided i.i.d. standard Gaussian space. -/
@[expose]
noncomputable def ar1GaussianProcess (lam : ℝ) (t : ℤ) (ω : ℤ → ℝ) : ℝ :=
  gaussianLinearProcess (ar1Filter lam) t ω

/-- Definitional expansion of `ProbabilityTheory.ar1GaussianProcess`. -/
lemma ar1GaussianProcess_def (lam : ℝ) (t : ℤ) :
    ar1GaussianProcess lam t = gaussianLinearProcess (ar1Filter lam) t := rfl

/-- Evaluation formula for `ProbabilityTheory.ar1GaussianProcess`. -/
@[simp, grind =]
lemma ar1GaussianProcess_apply (lam : ℝ) (t : ℤ) (ω : ℤ → ℝ) :
    ar1GaussianProcess lam t ω = gaussianLinearProcess (ar1Filter lam) t ω := rfl

/-- Contiguous length-`N` block `(X_{t₀}, X_{t₀ + 1}, …, X_{t₀ + N - 1})` of the stationary
Gaussian `AR(1)` process, valued in `EuclideanSpace ℝ (Fin N)`. -/
@[expose]
noncomputable def ar1GaussianBlock (lam : ℝ) (t₀ : ℤ) (N : ℕ) (ω : ℤ → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ ar1GaussianProcess lam (t₀ + (i : ℤ)) ω

/-- Definitional expansion of `ProbabilityTheory.ar1GaussianBlock`. -/
lemma ar1GaussianBlock_def (lam : ℝ) (t₀ : ℤ) (N : ℕ) :
    ar1GaussianBlock lam t₀ N =
      fun ω ↦ WithLp.toLp 2 fun i : Fin N ↦ ar1GaussianProcess lam (t₀ + (i : ℤ)) ω := rfl

/-- Coordinate evaluation formula for `ProbabilityTheory.ar1GaussianBlock`. -/
@[simp, grind =]
lemma ar1GaussianBlock_apply (lam : ℝ) (t₀ : ℤ) (N : ℕ) (ω : ℤ → ℝ) (i : Fin N) :
    ar1GaussianBlock lam t₀ N ω i = ar1GaussianProcess lam (t₀ + (i : ℤ)) ω := rfl

end Definitions

/-! ### 2. Filter summability and geometric series identities -/

section FilterSums

private lemma sq_lt_one_of_abs_lt_one {lam : ℝ} (hlam : |lam| < 1) : lam ^ 2 < 1 := by
  have h0 : 0 ≤ |lam| := abs_nonneg lam
  have hsq : |lam| ^ 2 < 1 := by nlinarith
  simpa [sq_abs] using hsq

/-- For `|lam| < 1`, the geometric `AR(1)` filter `j ↦ lam ^ j` is square-summable. -/
theorem summable_sq_ar1Filter {lam : ℝ} (hlam : |lam| < 1) :
    Summable (fun j : ℕ ↦ (ar1Filter lam j) ^ 2) := by
  have hfun : (fun j : ℕ ↦ (ar1Filter lam j) ^ 2) = fun j : ℕ ↦ (lam ^ 2) ^ j := by
    ext j
    rw [ar1Filter_apply, ← pow_mul, ← pow_mul, mul_comm]
  rw [hfun]
  exact summable_geometric_of_lt_one (sq_nonneg lam) (sq_lt_one_of_abs_lt_one hlam)

/-- For `|lam| < 1`, the squared $\ell^2$ norm of `ar1Filter lam` equals `(1 - lam ^ 2)⁻¹`. -/
theorem tsum_sq_ar1Filter {lam : ℝ} (hlam : |lam| < 1) :
    ∑' j : ℕ, (ar1Filter lam j) ^ 2 = (1 - lam ^ 2)⁻¹ := by
  have hfun : (fun j : ℕ ↦ (ar1Filter lam j) ^ 2) = fun j : ℕ ↦ (lam ^ 2) ^ j := by
    ext j
    rw [ar1Filter_apply, ← pow_mul, ← pow_mul, mul_comm]
  rw [hfun]
  exact tsum_geometric_of_lt_one (sq_nonneg lam) (sq_lt_one_of_abs_lt_one hlam)

/-- For `|lam| < 1` and lag `k : ℕ`, the shifted inner product of `ar1Filter lam` satisfies
$\sum_{j = 0}^{\infty} \lambda^j \lambda^{j + k} = (1 - \lambda^2)^{-1} \lambda^k$. -/
theorem tsum_mul_shift_ar1Filter {lam : ℝ} (hlam : |lam| < 1) (k : ℕ) :
    ∑' j : ℕ, ar1Filter lam j * ar1Filter lam (j + k) = (1 - lam ^ 2)⁻¹ * lam ^ k := by
  have hfun :
      (fun j : ℕ ↦ ar1Filter lam j * ar1Filter lam (j + k)) =
        fun j : ℕ ↦ (ar1Filter lam j) ^ 2 * lam ^ k := by
    ext j
    rw [ar1Filter_apply, ar1Filter_apply, pow_add]
    ring
  rw [hfun, tsum_mul_right, tsum_sq_ar1Filter hlam]

end FilterSums

/-! ### 3. Almost-sure AR(1) recurrence -/

section Recurrence

/-- Exact one-step recurrence for the finite causal partial sums of `ar1Filter lam`:
$S_{t + 1, N + 1}(\omega) = \lambda S_{t, N}(\omega) + \omega_{t + 1}$. -/
theorem linearPartialSum_ar1Filter_succ (lam : ℝ) (t : ℤ) (N : ℕ) (ω : ℤ → ℝ) :
    linearPartialSum (ar1Filter lam) (t + 1) (N + 1) ω =
      lam * linearPartialSum (ar1Filter lam) t N ω + ω (t + 1) := by
  rw [linearPartialSum_apply, linearPartialSum_apply, Finset.sum_range_succ', Finset.mul_sum]
  have h0 : ar1Filter lam 0 * ω (t + 1 - ((0 : ℕ) : ℤ)) = ω (t + 1) := by
    simp [ar1Filter_apply]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : t + 1 - ((j + 1 : ℕ) : ℤ) = t - (j : ℤ) := by push_cast; ring
  rw [ar1Filter_apply, ar1Filter_apply, hidx, pow_succ']
  ring

/-- For `|lam| < 1`, the stationary causal Gaussian `AR(1)` process satisfies the almost-sure
recurrence $X_{t + 1}(\omega) = \lambda X_t(\omega) + \omega_{t + 1}$ under
`stdGaussianSeqMeasure`. -/
theorem ar1GaussianProcess_succ_ae {lam : ℝ} (hlam : |lam| < 1) (t : ℤ) :
    ar1GaussianProcess lam (t + 1) =ᵐ[stdGaussianSeqMeasure]
      fun ω ↦ lam * ar1GaussianProcess lam t ω + ω (t + 1) := by
  have ha := summable_sq_ar1Filter hlam
  have h1 := ae_tendsto_linearPartialSum ha (t + 1)
  have h2 := ae_tendsto_linearPartialSum ha t
  filter_upwards [h1, h2] with ω hω1 hω2
  have hshift :
      Tendsto (fun N ↦ linearPartialSum (ar1Filter lam) (t + 1) (N + 1) ω)
        atTop (𝓝 (ar1GaussianProcess lam (t + 1) ω)) := by
    simpa only [ar1GaussianProcess_apply] using (tendsto_add_atTop_iff_nat 1).mpr hω1
  have hrhs :
      Tendsto (fun N ↦ lam * linearPartialSum (ar1Filter lam) t N ω + ω (t + 1))
        atTop (𝓝 (lam * ar1GaussianProcess lam t ω + ω (t + 1))) := by
    simpa only [ar1GaussianProcess_apply] using (hω2.const_mul lam).add_const (ω (t + 1))
  have heq :
      (fun N ↦ linearPartialSum (ar1Filter lam) (t + 1) (N + 1) ω) =
        fun N ↦ lam * linearPartialSum (ar1Filter lam) t N ω + ω (t + 1) := by
    ext N
    exact linearPartialSum_ar1Filter_succ lam t N ω
  rw [heq] at hshift
  exact tendsto_nhds_unique hshift hrhs

end Recurrence

/-! ### 4. Measurability, moments, autocovariance, and weak stationarity -/

section MomentsAndStationarity

/-- Exact $\mathcal{F}_t$-measurability of `ar1GaussianProcess lam t` with respect to the
canonical innovation filtration `innovationFiltration ℝ t`. -/
theorem measurable_innovationFiltration_ar1GaussianProcess (lam : ℝ) (t : ℤ) :
    Measurable[innovationFiltration ℝ t] (ar1GaussianProcess lam t) :=
  measurable_innovationFiltration_gaussianLinearProcess (ar1Filter lam) t

/-- Measurability of `ar1GaussianProcess lam t`. -/
theorem measurable_ar1GaussianProcess (lam : ℝ) (t : ℤ) :
    Measurable (ar1GaussianProcess lam t) :=
  measurable_gaussianLinearProcess (ar1Filter lam) t

/-- Measurability of the contiguous finite block `ar1GaussianBlock lam t₀ N`. -/
theorem measurable_ar1GaussianBlock (lam : ℝ) (t₀ : ℤ) (N : ℕ) :
    Measurable (ar1GaussianBlock lam t₀ N) := by
  rw [ar1GaussianBlock_def]
  exact (WithLp.measurable_toLp 2 (Fin N → ℝ)).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_ar1GaussianProcess lam (t₀ + (i : ℤ)))

/-- For `|lam| < 1`, every time coordinate `ar1GaussianProcess lam t` lies in $L^2$. -/
theorem memLp_two_ar1GaussianProcess {lam : ℝ} (hlam : |lam| < 1) (t : ℤ) :
    MemLp (ar1GaussianProcess lam t) 2 stdGaussianSeqMeasure :=
  memLp_two_gaussianLinearProcess (summable_sq_ar1Filter hlam) t

/-- For `|lam| < 1`, `ar1GaussianProcess lam t` has mean zero. -/
theorem integral_ar1GaussianProcess_eq_zero {lam : ℝ} (hlam : |lam| < 1) (t : ℤ) :
    ∫ ω, ar1GaussianProcess lam t ω ∂stdGaussianSeqMeasure = 0 :=
  integral_gaussianLinearProcess_eq_zero (summable_sq_ar1Filter hlam) t

/-- For `|lam| < 1`, the variance of `ar1GaussianProcess lam t` is `(1 - lam ^ 2)⁻¹`. -/
theorem variance_ar1GaussianProcess {lam : ℝ} (hlam : |lam| < 1) (t : ℤ) :
    Var[ar1GaussianProcess lam t; stdGaussianSeqMeasure] = (1 - lam ^ 2)⁻¹ := by
  rw [ar1GaussianProcess_def, variance_gaussianLinearProcess_eq (summable_sq_ar1Filter hlam) t,
    tsum_sq_ar1Filter hlam]

/-- For `|lam| < 1`, the second moment of `ar1GaussianProcess lam t` is `(1 - lam ^ 2)⁻¹`. -/
theorem integral_sq_ar1GaussianProcess {lam : ℝ} (hlam : |lam| < 1) (t : ℤ) :
    ∫ ω, (ar1GaussianProcess lam t ω) ^ 2 ∂stdGaussianSeqMeasure = (1 - lam ^ 2)⁻¹ := by
  have hvar := variance_eq_sub (memLp_two_ar1GaussianProcess hlam t)
  rw [variance_ar1GaussianProcess hlam t, integral_ar1GaussianProcess_eq_zero hlam t] at hvar
  simpa using hvar.symm

/-- For `|lam| < 1`, the covariance between times `s` and `t` is
`(1 - lam ^ 2)⁻¹ * lam ^ (t - s).natAbs`. -/
theorem covariance_ar1GaussianProcess {lam : ℝ} (hlam : |lam| < 1) (s t : ℤ) :
    cov[ar1GaussianProcess lam s, ar1GaussianProcess lam t; stdGaussianSeqMeasure] =
      (1 - lam ^ 2)⁻¹ * lam ^ (t - s).natAbs := by
  rw [ar1GaussianProcess_def, ar1GaussianProcess_def,
    covariance_gaussianLinearProcess_eq (summable_sq_ar1Filter hlam) s t,
    tsum_mul_shift_ar1Filter hlam]

/-- For `|lam| < 1`, the mixed second moment $\mathbb{E}[X_s X_t]$ equals
`(1 - lam ^ 2)⁻¹ * lam ^ (t - s).natAbs`. -/
theorem integral_mul_ar1GaussianProcess {lam : ℝ} (hlam : |lam| < 1) (s t : ℤ) :
    ∫ ω, ar1GaussianProcess lam s ω * ar1GaussianProcess lam t ω ∂stdGaussianSeqMeasure =
      (1 - lam ^ 2)⁻¹ * lam ^ (t - s).natAbs := by
  have hcov :=
    covariance_eq_sub (memLp_two_ar1GaussianProcess hlam s) (memLp_two_ar1GaussianProcess hlam t)
  rw [covariance_ar1GaussianProcess hlam s t, integral_ar1GaussianProcess_eq_zero hlam s,
    integral_ar1GaussianProcess_eq_zero hlam t] at hcov
  simpa using hcov.symm

/-- For `|lam| < 1`, `ar1GaussianProcess lam` is weakly stationary under
`stdGaussianSeqMeasure`. -/
theorem isWeaklyStationary_ar1GaussianProcess {lam : ℝ} (hlam : |lam| < 1) :
    IsWeaklyStationary (ar1GaussianProcess lam) stdGaussianSeqMeasure := by
  rw [isWeaklyStationary_iff]
  refine ⟨memLp_two_ar1GaussianProcess hlam, fun t ↦ ?_, fun t s ↦ ?_⟩
  · rw [integral_ar1GaussianProcess_eq_zero hlam t, integral_ar1GaussianProcess_eq_zero hlam 0]
  · rw [covariance_ar1GaussianProcess hlam t s, covariance_ar1GaussianProcess hlam (t - s) 0]
    congr 2
    rw [zero_sub, Int.natAbs_neg, ← Int.natAbs_neg (s - t), neg_sub]

/-- For `|lam| < 1`, the lag-`h` autocovariance of `ar1GaussianProcess lam` is
`(1 - lam ^ 2)⁻¹ * lam ^ h.natAbs`. -/
theorem autocovariance_ar1GaussianProcess {lam : ℝ} (hlam : |lam| < 1) (h : ℤ) :
    autocovariance (ar1GaussianProcess lam) stdGaussianSeqMeasure h =
      (1 - lam ^ 2)⁻¹ * lam ^ h.natAbs := by
  rw [autocovariance_apply, covariance_ar1GaussianProcess hlam h 0, zero_sub, Int.natAbs_neg]

end MomentsAndStationarity

/-! ### 5. Gaussian laws and Kac–Murdock–Szegő square-root representation -/

section GaussianLaws

/-- For `|lam| < 1`, each coordinate `ar1GaussianProcess lam t` has the centered univariate
Gaussian law `gaussianReal 0 ⟨(1 - lam ^ 2)⁻¹, _⟩`. -/
theorem hasLaw_ar1GaussianProcess {lam : ℝ} (hlam : |lam| < 1) (t : ℤ) :
    HasLaw (ar1GaussianProcess lam t)
      (gaussianReal 0 ⟨(1 - lam ^ 2)⁻¹,
        inv_nonneg.mpr (sub_nonneg.mpr (by nlinarith [abs_nonneg lam, sq_abs lam]))⟩)
      stdGaussianSeqMeasure := by
  have hlaw := hasLaw_gaussianLinearProcess (summable_sq_ar1Filter hlam) t
  have hvar :
      (⟨∑' j : ℕ, (ar1Filter lam j) ^ 2, tsum_nonneg fun _ ↦ sq_nonneg _⟩ : ℝ≥0) =
        ⟨(1 - lam ^ 2)⁻¹,
          inv_nonneg.mpr (sub_nonneg.mpr (by nlinarith [abs_nonneg lam, sq_abs lam]))⟩ := by
    ext
    exact tsum_sq_ar1Filter hlam
  rw [hvar] at hlaw
  exact hlaw

/-- For `|lam| < 1`, every contiguous length-`N` block `ar1GaussianBlock lam t₀ N` has the
centered multivariate Gaussian law `multivariateGaussian 0 (Matrix.kmsCovMatrix N lam)` whose
covariance matrix is the Kac–Murdock–Szegő covariance matrix. -/
theorem hasLaw_ar1GaussianBlock {lam : ℝ} (hlam : |lam| < 1) (t₀ : ℤ) (N : ℕ) :
    HasLaw (ar1GaussianBlock lam t₀ N)
      (multivariateGaussian 0 (Matrix.kmsCovMatrix N lam))
      stdGaussianSeqMeasure := by
  have hlaw :=
    hasLaw_fintype_gaussianLinearProcess (summable_sq_ar1Filter hlam)
      (fun i : Fin N ↦ t₀ + (i : ℤ))
  have hmat :
      (Matrix.of fun i j : Fin N ↦
        cov[gaussianLinearProcess (ar1Filter lam) (t₀ + (i : ℤ)),
          gaussianLinearProcess (ar1Filter lam) (t₀ + (j : ℤ)); stdGaussianSeqMeasure]) =
        Matrix.kmsCovMatrix N lam := by
    ext i j
    rw [Matrix.of_apply, Matrix.kmsCovMatrix_apply, ← ar1GaussianProcess_def,
      ← ar1GaussianProcess_def, covariance_ar1GaussianProcess hlam]
    congr 2
    have hsub : (t₀ + (j : ℤ)) - (t₀ + (i : ℤ)) = -((i : ℤ) - (j : ℤ)) := by ring
    rw [hsub, Int.natAbs_neg]
  rw [hmat] at hlaw
  exact hlaw

/-- Pushforward representation of `multivariateGaussian 0 (Matrix.kmsCovMatrix N lam)` as the
image of the standard Gaussian measure on `EuclideanSpace ℝ (Fin N)` under the symmetric
square-root operator `CFC.sqrt (Matrix.kmsCovMatrix N lam)`. (Mathematically meaningful for
`|lam| < 1`, where `Matrix.kmsCovMatrix N lam` is positive semidefinite.) -/
theorem multivariateGaussian_kmsCovMatrix_eq_map_sqrt (N : ℕ) (lam : ℝ) :
    multivariateGaussian 0 (Matrix.kmsCovMatrix N lam) =
      (stdGaussian (EuclideanSpace ℝ (Fin N))).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.kmsCovMatrix N lam))) :=
  TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt (Matrix.kmsCovMatrix N lam)

/-- Applying the symmetric square root `CFC.sqrt (Matrix.kmsCovMatrix N lam)` to any standard
Gaussian vector `g` on `EuclideanSpace ℝ (Fin N)` produces a random vector with law
`multivariateGaussian 0 (Matrix.kmsCovMatrix N lam)`. (For `|lam| < 1`,
`Matrix.kmsCovMatrix N lam` is positive semidefinite and this is the covariance matrix of
`ar1GaussianBlock lam t₀ N`.) -/
theorem hasLaw_kmsCovSqrt_mul_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {lam : ℝ} {g : Ω → EuclideanSpace ℝ (Fin N)}
    (hg : HasLaw g (stdGaussian (EuclideanSpace ℝ (Fin N))) P) :
    HasLaw
      (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.kmsCovMatrix N lam)) (g ω))
      (multivariateGaussian 0 (Matrix.kmsCovMatrix N lam)) P :=
  HasLaw.comp
    ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.kmsCovMatrix N lam))).continuous.measurable
      |>.aemeasurable, (multivariateGaussian_kmsCovMatrix_eq_map_sqrt N lam).symm⟩
    hg

end GaussianLaws

end ProbabilityTheory
