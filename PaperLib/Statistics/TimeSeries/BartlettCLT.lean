module

public import PaperLib.Probability.CentralLimitTheorem.MDependentCLT
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.TimeSeries.CausalARMA

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sample Autocovariances, Bartlett Covariance Matrices, and Fourth-Moment Truncation Bounds

This module defines sample autocovariances, sample autocorrelations, and Bartlett's asymptotic
covariance matrices for causal linear processes $X_t = \sum_{j=0}^\infty \psi_j Z_{t-j}$ driven by
zero-mean i.i.d. innovations $\{Z_t\}_{t \in \mathbb{Z}}$ with finite fourth moment and
$\ell^1$-summable filter coefficients $\sum_{j=0}^\infty |\psi_j| < \infty$ (Brockwell and Davis,
*Time Series: Theory and Methods*, Chapter 7), and establishes the $L^4$ truncation stability and
finite-horizon covariance sum identity used in
`PaperLib.Statistics.TimeSeries.SampleAutocovarianceCLT`:

1. **Sample autocovariances, sample autocorrelations, and Bartlett covariance matrices**:
   - Sample autocovariances $\hat{\gamma}_N(h) = N^{-1} \sum_{t=1}^{N-h} X_t X_{t+h}$
     (`ProbabilityTheory.linearSampleAutocov`) and sample autocorrelations
     $\hat{\rho}_N(h) = \hat{\gamma}_N(h) / \hat{\gamma}_N(0)$
     (`ProbabilityTheory.linearSampleAutocorr`).
   - Asymptotic sample autocovariance covariance matrix $V$
     (`ProbabilityTheory.bartlettAutocovCovMatrix`) and Bartlett's autocorrelation asymptotic
     covariance matrix $W$ (`ProbabilityTheory.bartlettAutocorrCovMatrix`), together with symmetry
     and positive semidefiniteness of $W$ and symmetry of $V$.
2. **$L^4$ stability, summability, and finite-$M$ truncation covariance identity**:
   - $L^4$ norm bound and `MemLp 4` stability for $\ell^1$ causal linear processes
     (`ProbabilityTheory.eLpNorm_causalLinearProcess_four_le`), absolute and square summability of
     their autocovariances (`ProbabilityTheory.summable_abs_autocovariance_causalLinearProcess`,
     `ProbabilityTheory.summable_sq_autocovariance_causalLinearProcess`), integer-stationarity and
     $(M + K)$-dependence of the truncated lag-product vector
     (`ProbabilityTheory.isIntStationaryProcess_truncLagVec`,
     `ProbabilityTheory.isMDependentProcess_truncLagVec`), and the exact finite-horizon covariance
     sum identity (`ProbabilityTheory.sum_cov_truncLagVec_entry_eq`).

## Main declarations

- `ProbabilityTheory.linearSampleAutocov`, `ProbabilityTheory.linearSampleAutocorr`: sample
  autocovariance and sample autocorrelation estimators for $\mathbb{Z}$-indexed processes.
- `ProbabilityTheory.bartlettAutocovCovMatrix`, `ProbabilityTheory.bartlettAutocorrCovMatrix`:
  asymptotic covariance matrices for sample autocovariances and sample autocorrelations.
- `ProbabilityTheory.isSymm_bartlettAutocorrCovMatrix`,
  `ProbabilityTheory.posSemidef_bartlettAutocorrCovMatrix`,
  `ProbabilityTheory.isSymm_bartlettAutocovCovMatrix`: symmetry and positive semidefiniteness
  properties of Bartlett covariance matrices.
- `ProbabilityTheory.eLpNorm_causalLinearProcess_four_le`,
  `ProbabilityTheory.summable_abs_autocovariance_causalLinearProcess`,
  `ProbabilityTheory.summable_sq_autocovariance_causalLinearProcess`,
  `ProbabilityTheory.isIntStationaryProcess_truncLagVec`,
  `ProbabilityTheory.isMDependentProcess_truncLagVec`,
  `ProbabilityTheory.sum_cov_truncLagVec_entry_eq`: $L^4$ stability, autocovariance summability,
  and finite-$M$ moving-average truncation covariance sum identity.

## References

* Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi, *Autocovariance Estimation in the
  Presence of Changepoints*, arXiv:2102.10669 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Sample Autocovariances, Sample Autocorrelations, and Bartlett Matrices -/

section Definitions

/-- Sample autocovariance at lag $h \in \mathbb{N}$ for sample size $N \in \mathbb{N}$:
$$\hat{\gamma}_N(h) = \frac{1}{N} \sum_{t = 1}^{N - h} X_t X_{t + h}.$$ -/
@[expose] noncomputable def linearSampleAutocov {Ω : Type*} (X : ℤ → Ω → ℝ) (N : ℕ) (h : ℕ)
    (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ)), X t ω * X (t + (h : ℤ)) ω

/-- Function-level definitional equality for `ProbabilityTheory.linearSampleAutocov`. -/
lemma linearSampleAutocov_def {Ω : Type*} (X : ℤ → Ω → ℝ) (N : ℕ) (h : ℕ) :
    linearSampleAutocov X N h =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ)),
        X t ω * X (t + (h : ℤ)) ω :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.linearSampleAutocov`. -/
@[simp, grind =]
lemma linearSampleAutocov_apply {Ω : Type*} (X : ℤ → Ω → ℝ) (N : ℕ) (h : ℕ) (ω : Ω) :
    linearSampleAutocov X N h ω =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ)),
        X t ω * X (t + (h : ℤ)) ω :=
  rfl

/-- Sample autocorrelation at lag $h \in \mathbb{N}$ for sample size $N \in \mathbb{N}$:
$$\hat{\rho}_N(h) = \frac{\hat{\gamma}_N(h)}{\hat{\gamma}_N(0)}.$$ -/
@[expose] noncomputable def linearSampleAutocorr {Ω : Type*} (X : ℤ → Ω → ℝ) (N : ℕ) (h : ℕ)
    (ω : Ω) : ℝ :=
  linearSampleAutocov X N h ω / linearSampleAutocov X N 0 ω

/-- Function-level definitional equality for `ProbabilityTheory.linearSampleAutocorr`. -/
lemma linearSampleAutocorr_def {Ω : Type*} (X : ℤ → Ω → ℝ) (N : ℕ) (h : ℕ) :
    linearSampleAutocorr X N h =
      fun ω ↦ linearSampleAutocov X N h ω / linearSampleAutocov X N 0 ω :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.linearSampleAutocorr`. -/
@[simp, grind =]
lemma linearSampleAutocorr_apply {Ω : Type*} (X : ℤ → Ω → ℝ) (N : ℕ) (h : ℕ) (ω : Ω) :
    linearSampleAutocorr X N h ω = linearSampleAutocov X N h ω / linearSampleAutocov X N 0 ω :=
  rfl

/-- Whenever the sample variance $\hat{\gamma}_N(0)(\omega)$ is nonzero, the lag-$0$ sample
autocorrelation equals $1$. -/
lemma linearSampleAutocorr_zero_of_ne_zero {Ω : Type*} (X : ℤ → Ω → ℝ) (N : ℕ) {ω : Ω}
    (h0 : linearSampleAutocov X N 0 ω ≠ 0) :
    linearSampleAutocorr X N 0 ω = 1 :=
  div_self h0

/-- Asymptotic sample autocovariance covariance matrix $V \in \mathbb{R}^{(K+1) \times (K+1)}$
(Brockwell and Davis, Theorem 7.2.1):
$$V_{i,j} = (\eta - 3)\gamma(i)\gamma(j) +
  \sum_{r \in \mathbb{Z}} \bigl(\gamma(r)\gamma(r - i + j) + \gamma(r + j)\gamma(r - i)\bigr).$$ -/
@[expose] noncomputable def bartlettAutocovCovMatrix (K : ℕ) (γ : ℤ → ℝ) (η : ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun i j : Fin (K + 1) ↦
    (η - 3) * γ (i : ℤ) * γ (j : ℤ) +
      ∑' r : ℤ, (γ r * γ (r - (i : ℤ) + (j : ℤ)) + γ (r + (j : ℤ)) * γ (r - (i : ℤ)))

/-- Definitional equality for `ProbabilityTheory.bartlettAutocovCovMatrix`. -/
lemma bartlettAutocovCovMatrix_def (K : ℕ) (γ : ℤ → ℝ) (η : ℝ) :
    bartlettAutocovCovMatrix K γ η =
      Matrix.of fun i j : Fin (K + 1) ↦
        (η - 3) * γ (i : ℤ) * γ (j : ℤ) +
          ∑' r : ℤ, (γ r * γ (r - (i : ℤ) + (j : ℤ)) + γ (r + (j : ℤ)) * γ (r - (i : ℤ))) :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.bartlettAutocovCovMatrix`. -/
@[simp, grind =]
lemma bartlettAutocovCovMatrix_apply (K : ℕ) (γ : ℤ → ℝ) (η : ℝ) (i j : Fin (K + 1)) :
    bartlettAutocovCovMatrix K γ η i j =
      (η - 3) * γ (i : ℤ) * γ (j : ℤ) +
        ∑' r : ℤ, (γ r * γ (r - (i : ℤ) + (j : ℤ)) + γ (r + (j : ℤ)) * γ (r - (i : ℤ))) :=
  rfl

/-- Bartlett's asymptotic sample autocorrelation covariance matrix
$W \in \mathbb{R}^{K \times K}$ (Brockwell and Davis, Theorem 7.2.2):
$$W_{i,j} = \sum_{u = 0}^{\infty}
  \bigl(\rho(u + 1 + i + 1) + \rho(u + 1 - (i + 1)) - 2\rho(i + 1)\rho(u + 1)\bigr)
  \bigl(\rho(u + 1 + j + 1) + \rho(u + 1 - (j + 1)) - 2\rho(j + 1)\rho(u + 1)\bigr).$$ -/
@[expose] noncomputable def bartlettAutocorrCovMatrix (K : ℕ) (ρ : ℤ → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j : Fin K ↦
    ∑' u : ℕ,
      (ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) + ρ ((u : ℤ) + 1 - ((i : ℤ) + 1)) -
        2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1)) *
      (ρ ((u : ℤ) + 1 + ((j : ℤ) + 1)) + ρ ((u : ℤ) + 1 - ((j : ℤ) + 1)) -
        2 * ρ ((j : ℤ) + 1) * ρ ((u : ℤ) + 1))

/-- Definitional equality for `ProbabilityTheory.bartlettAutocorrCovMatrix`. -/
lemma bartlettAutocorrCovMatrix_def (K : ℕ) (ρ : ℤ → ℝ) :
    bartlettAutocorrCovMatrix K ρ =
      Matrix.of fun i j : Fin K ↦
        ∑' u : ℕ,
          (ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) + ρ ((u : ℤ) + 1 - ((i : ℤ) + 1)) -
            2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1)) *
          (ρ ((u : ℤ) + 1 + ((j : ℤ) + 1)) + ρ ((u : ℤ) + 1 - ((j : ℤ) + 1)) -
            2 * ρ ((j : ℤ) + 1) * ρ ((u : ℤ) + 1)) :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.bartlettAutocorrCovMatrix`. -/
@[simp, grind =]
lemma bartlettAutocorrCovMatrix_apply (K : ℕ) (ρ : ℤ → ℝ) (i j : Fin K) :
    bartlettAutocorrCovMatrix K ρ i j =
      ∑' u : ℕ,
        (ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) + ρ ((u : ℤ) + 1 - ((i : ℤ) + 1)) -
          2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1)) *
        (ρ ((u : ℤ) + 1 + ((j : ℤ) + 1)) + ρ ((u : ℤ) + 1 - ((j : ℤ) + 1)) -
          2 * ρ ((j : ℤ) + 1) * ρ ((u : ℤ) + 1)) :=
  rfl

end Definitions

/-! ### 2. Symmetry and Positive Semidefiniteness of Bartlett Covariance Matrices -/

section MatrixProperties

private def bartlettAutocorrWeight {K : ℕ} (ρ : ℤ → ℝ) (i : Fin K) (u : ℕ) : ℝ :=
  ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) + ρ ((u : ℤ) + 1 - ((i : ℤ) + 1)) -
    2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1)

private lemma summable_sq_bartlettAutocorrWeight {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : Summable (fun h : ℤ ↦ ρ h ^ 2)) (i : Fin K) :
    Summable (fun u : ℕ ↦ bartlettAutocorrWeight ρ i u ^ 2) := by
  have h1 : Summable (fun u : ℕ ↦ ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) ^ 2) :=
    hρ.comp_injective fun u v h ↦ by simp only [add_left_inj, Nat.cast_inj] at h; exact h
  have h2 : Summable (fun u : ℕ ↦ ρ ((u : ℤ) + 1 - ((i : ℤ) + 1)) ^ 2) :=
    hρ.comp_injective fun u v h ↦ by
      simp only [sub_left_inj, add_left_inj, Nat.cast_inj] at h; exact h
  have h3 : Summable (fun u : ℕ ↦ (2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1)) ^ 2) := by
    have hbase : Summable (fun u : ℕ ↦ ρ ((u : ℤ) + 1) ^ 2) :=
      hρ.comp_injective fun u v h ↦ by simp only [add_left_inj, Nat.cast_inj] at h; exact h
    convert hbase.mul_left ((2 * ρ ((i : ℤ) + 1)) ^ 2) using 1
    ext u; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun u ↦ ?_)
    (((h1.add h2).add h3).mul_left 3)
  dsimp only [bartlettAutocorrWeight]
  nlinarith [sq_nonneg (ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) - ρ ((u : ℤ) + 1 - ((i : ℤ) + 1))),
    sq_nonneg (ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) + 2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1)),
    sq_nonneg (ρ ((u : ℤ) + 1 - ((i : ℤ) + 1)) + 2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1))]

private lemma summable_mul_bartlettAutocorrWeight {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : Summable (fun h : ℤ ↦ ρ h ^ 2)) (i j : Fin K) :
    Summable (fun u : ℕ ↦ bartlettAutocorrWeight ρ i u * bartlettAutocorrWeight ρ j u) := by
  refine Summable.of_norm_bounded (((summable_sq_bartlettAutocorrWeight hρ i).add
    (summable_sq_bartlettAutocorrWeight hρ j)).mul_left (1 / 2)) fun u ↦ ?_
  rw [Real.norm_eq_abs]
  rcases le_or_gt 0 (bartlettAutocorrWeight ρ i u * bartlettAutocorrWeight ρ j u) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (bartlettAutocorrWeight ρ i u - bartlettAutocorrWeight ρ j u)]
  · rw [abs_of_neg h]
    nlinarith [sq_nonneg (bartlettAutocorrWeight ρ i u + bartlettAutocorrWeight ρ j u)]

/-- Bartlett's asymptotic sample autocorrelation covariance matrix
`ProbabilityTheory.bartlettAutocorrCovMatrix K ρ` is always symmetric. -/
theorem isSymm_bartlettAutocorrCovMatrix (K : ℕ) (ρ : ℤ → ℝ) :
    (bartlettAutocorrCovMatrix K ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, bartlettAutocorrCovMatrix_apply]
  exact tsum_congr fun u ↦ mul_comm _ _

/-- For any square-summable autocorrelation sequence $\rho : \mathbb{Z} \to \mathbb{R}$,
Bartlett's asymptotic covariance matrix `ProbabilityTheory.bartlettAutocorrCovMatrix K ρ` is
positive semidefinite. -/
theorem posSemidef_bartlettAutocorrCovMatrix (K : ℕ) {ρ : ℤ → ℝ}
    (hρ : Summable (fun h : ℤ ↦ ρ h ^ 2)) :
    (bartlettAutocorrCovMatrix K ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_bartlettAutocorrCovMatrix K ρ)
    fun x ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, bartlettAutocorrCovMatrix_apply]
  have hsum : ∀ i j : Fin K,
      Summable (fun u : ℕ ↦ x i * (x j * (bartlettAutocorrWeight ρ i u *
        bartlettAutocorrWeight ρ j u))) := fun i j ↦
    ((summable_mul_bartlettAutocorrWeight hρ i j).mul_left (x j)).mul_left (x i)
  have hinner : ∀ i : Fin K,
      (∑ j : Fin K, x j * ∑' u : ℕ, bartlettAutocorrWeight ρ i u * bartlettAutocorrWeight ρ j u) =
        ∑' u : ℕ, ∑ j : Fin K, x j * (bartlettAutocorrWeight ρ i u *
          bartlettAutocorrWeight ρ j u) := by
    intro i
    have hmul : ∀ j : Fin K,
        x j * ∑' u : ℕ, bartlettAutocorrWeight ρ i u * bartlettAutocorrWeight ρ j u =
          ∑' u : ℕ, x j * (bartlettAutocorrWeight ρ i u * bartlettAutocorrWeight ρ j u) :=
      fun j ↦ tsum_mul_left.symm
    simp_rw [hmul]
    exact (Summable.tsum_finsetSum fun j _ ↦
      (summable_mul_bartlettAutocorrWeight hρ i j).mul_left (x j)).symm
  change 0 ≤ ∑ i : Fin K, x i * ∑ j : Fin K,
    (∑' u : ℕ, bartlettAutocorrWeight ρ i u * bartlettAutocorrWeight ρ j u) * x j
  simp_rw [mul_comm _ (x _), hinner, ← tsum_mul_left, Finset.mul_sum]
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hsum i j]
  refine tsum_nonneg fun u ↦ ?_
  have hsq :
      (∑ i : Fin K, ∑ j : Fin K,
        x i * (x j * (bartlettAutocorrWeight ρ i u * bartlettAutocorrWeight ρ j u))) =
      (∑ i : Fin K, x i * bartlettAutocorrWeight ρ i u) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact sq_nonneg _

private lemma summable_mul_shift_int {γ : ℤ → ℝ} (hγ2 : Summable (fun r : ℤ ↦ γ r ^ 2))
    (a b : ℤ) : Summable (fun r : ℤ ↦ γ (r + a) * γ (r + b)) := by
  have ha : Summable (fun r : ℤ ↦ γ (r + a) ^ 2) :=
    hγ2.comp_injective fun r s h ↦ add_right_cancel h
  have hb : Summable (fun r : ℤ ↦ γ (r + b) ^ 2) :=
    hγ2.comp_injective fun r s h ↦ add_right_cancel h
  refine Summable.of_norm_bounded ((ha.add hb).mul_left (1 / 2)) fun r ↦ ?_
  rw [Real.norm_eq_abs]
  rcases le_or_gt 0 (γ (r + a) * γ (r + b)) with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (γ (r + a) - γ (r + b))]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (γ (r + a) + γ (r + b))]

/-- For any even, square-summable sequence $\gamma : \mathbb{Z} \to \mathbb{R}$ and any
$\eta \in \mathbb{R}$, the asymptotic sample autocovariance matrix
`ProbabilityTheory.bartlettAutocovCovMatrix K γ η` is symmetric. -/
theorem isSymm_bartlettAutocovCovMatrix (K : ℕ) {γ : ℤ → ℝ}
    (heven : ∀ h : ℤ, γ (-h) = γ h) (hγ2 : Summable (fun r : ℤ ↦ γ r ^ 2)) (η : ℝ) :
    (bartlettAutocovCovMatrix K γ η).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, bartlettAutocovCovMatrix_apply]
  have hs1 (a b : Fin (K + 1)) :
      Summable (fun r : ℤ ↦ γ r * γ (r - (a : ℤ) + (b : ℤ))) := by
    simpa [sub_eq_add_neg, add_assoc] using summable_mul_shift_int hγ2 0 (-(a : ℤ) + (b : ℤ))
  have hs2 (a b : Fin (K + 1)) :
      Summable (fun r : ℤ ↦ γ (r + (b : ℤ)) * γ (r - (a : ℤ))) := by
    simpa [sub_eq_add_neg] using summable_mul_shift_int hγ2 (b : ℤ) (-(a : ℤ))
  rw [(hs1 j i).tsum_add (hs2 j i), (hs1 i j).tsum_add (hs2 i j)]
  have hterm1 :
      (∑' r : ℤ, γ r * γ (r - (j : ℤ) + (i : ℤ))) =
        ∑' r : ℤ, γ r * γ (r - (i : ℤ) + (j : ℤ)) := by
    rw [← (Equiv.addRight ((j : ℤ) - (i : ℤ))).tsum_eq
      (fun r : ℤ ↦ γ r * γ (r - (j : ℤ) + (i : ℤ)))]
    refine tsum_congr fun r ↦ ?_
    simp only [Equiv.coe_addRight]
    have hidx : r + ((j : ℤ) - (i : ℤ)) - (j : ℤ) + (i : ℤ) = r := by ring
    rw [hidx, mul_comm]
    congr 2; ring
  have hterm2 :
      (∑' r : ℤ, γ (r + (i : ℤ)) * γ (r - (j : ℤ))) =
        ∑' r : ℤ, γ (r + (j : ℤ)) * γ (r - (i : ℤ)) := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun r : ℤ ↦ γ (r + (i : ℤ)) * γ (r - (j : ℤ)))]
    refine tsum_congr fun r ↦ ?_
    simp only [Equiv.neg_apply]
    have h1 : -r + (i : ℤ) = -(r - (i : ℤ)) := by ring
    have h2 : -r - (j : ℤ) = -(r + (j : ℤ)) := by ring
    rw [h1, h2, heven, heven, mul_comm]
  rw [hterm1, hterm2]
  ring

end MatrixProperties

/-! ### 3. Fourth-Moment Product Expectations and $L^4$ Stability of Causal Linear Processes -/

section IIDFourthMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma iid_memLp_four {Z : ℤ → Ω → ℝ}
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (hZ_mem4 : MemLp (Z 0) 4 μ) (t : ℤ) :
    MemLp (Z t) 4 μ :=
  (hZ_ident t).symm.memLp_snd hZ_mem4

private lemma iid_memLp_two {Z : ℤ → Ω → ℝ}
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (hZ_mem4 : MemLp (Z 0) 4 μ) (t : ℤ) :
    MemLp (Z t) 2 μ :=
  (iid_memLp_four hZ_ident hZ_mem4 t).mono_exponent (by norm_num)

private lemma iid_isWhiteNoise {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ) :
    IsWhiteNoise Z σSq μ := by
  refine ⟨iid_memLp_two hZ_ident hZ_mem4, fun t ↦ ?_, fun t ↦ ?_, fun t s hts ↦ ?_⟩
  · exact (hZ_ident t).integral_eq.trans hZ_mean
  · exact (hZ_ident t).variance_eq.trans hZ_var
  · exact (hZ_indep.indepFun hts).covariance_eq_zero
      (iid_memLp_two hZ_ident hZ_mem4 t) (iid_memLp_two hZ_ident hZ_mem4 s)

omit [IsProbabilityMeasure μ] in
private lemma iid_integral_pow_four_eq {Z : ℤ → Ω → ℝ}
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (t : ℤ) :
    ∫ ω, (Z t ω) ^ 4 ∂μ = ∫ ω, (Z 0 ω) ^ 4 ∂μ :=
  ((hZ_ident t).comp (measurable_id.pow_const 4)).integral_eq

omit [IsProbabilityMeasure μ] in
private lemma memLp_two_sq_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun ω ↦ f ω ^ 2) 2 μ := by
  change MemLp (f ^ 2) 2 μ
  rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)]
  have h4 : Integrable (fun ω ↦ ‖f ω‖ ^ (4 : ℝ≥0∞).toReal) μ :=
    hf.integrable_norm_rpow (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at h4
  refine h4.congr (.of_forall fun ω ↦ ?_)
  have habs : |f ω| ^ (4 : ℕ) = (f ω ^ 2) ^ 2 := by
    calc |f ω| ^ (4 : ℕ) = (|f ω| ^ 2) ^ 2 := by ring
      _ = (f ω ^ 2) ^ 2 := by rw [sq_abs]
  exact_mod_cast habs

private lemma iid_sq_le_integral_pow_four {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ) :
    σSq ^ 2 ≤ ∫ ω, (Z 0 ω) ^ 4 ∂μ := by
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have h2 : ∫ ω, (Z 0 ω) ^ 2 ∂μ = σSq := hWN.integral_sq_eq 0
  have h4int : Integrable (fun ω ↦ (Z 0 ω) ^ 4) μ := by
    have hsq2 := (memLp_two_sq_of_memLp_four hZ_mem4).integrable_sq
    exact hsq2.congr (.of_forall fun ω ↦ by ring)
  have h2int : Integrable (fun ω ↦ (Z 0 ω) ^ 2) μ := (hWN.memLp 0).integrable_sq
  have hdiff_nn : 0 ≤ ∫ ω, ((Z 0 ω) ^ 2 - σSq) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp :
      ∫ ω, ((Z 0 ω) ^ 2 - σSq) ^ 2 ∂μ =
        (∫ ω, (Z 0 ω) ^ 4 ∂μ) - 2 * σSq * (∫ ω, (Z 0 ω) ^ 2 ∂μ) + σSq ^ 2 := by
    have heq : (fun ω ↦ (Z 0 ω ^ 2 - σSq) ^ 2) =
        fun ω ↦ (Z 0 ω ^ 4 - 2 * σSq * Z 0 ω ^ 2) + σSq ^ 2 := by
      ext ω; ring
    have hsub1 : Integrable (fun ω ↦ Z 0 ω ^ 4 - 2 * σSq * Z 0 ω ^ 2) μ :=
      h4int.sub (h2int.const_mul _)
    rw [heq, integral_add hsub1 (integrable_const _),
      integral_sub h4int (h2int.const_mul _), integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hexp, h2] at hdiff_nn
  linarith

omit [IsProbabilityMeasure μ] in
private lemma measurable_iid_sq_mul_sq_integral {Z' : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ'_indep : iIndepFun Z' μ)
    (hZ'_mem2 : ∀ t : ℤ, MemLp (Z' t) 2 μ) (hZ'_sq : ∀ t : ℤ, ∫ ω, (Z' t ω) ^ 2 ∂μ = σSq)
    {a b : ℤ} (hab : a ≠ b) :
    ∫ ω, (Z' a ω) ^ 2 * (Z' b ω) ^ 2 ∂μ = σSq ^ 2 := by
  have hind : IndepFun (fun ω ↦ (Z' a ω) ^ 2) (fun ω ↦ (Z' b ω) ^ 2) μ :=
    (hZ'_indep.indepFun hab).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  rw [hind.integral_fun_mul_eq_mul_integral (hZ'_mem2 a).integrable_sq.aestronglyMeasurable
    (hZ'_mem2 b).integrable_sq.aestronglyMeasurable, hZ'_sq a, hZ'_sq b, sq]

private lemma measurable_iid_pow_three_mul_integral {Z' : ℤ → Ω → ℝ}
    (hZ'_meas : ∀ t : ℤ, Measurable (Z' t)) (hZ'_indep : iIndepFun Z' μ)
    (hZ'_mem4 : ∀ t : ℤ, MemLp (Z' t) 4 μ) (hZ'_mean : ∀ t : ℤ, ∫ ω, Z' t ω ∂μ = 0)
    {a b : ℤ} (hab : a ≠ b) :
    ∫ ω, (Z' a ω) ^ 3 * Z' b ω ∂μ = 0 := by
  have hind : IndepFun (fun ω ↦ (Z' a ω) ^ 3) (Z' b) μ :=
    (hZ'_indep.indepFun hab).comp (measurable_id.pow_const 3) measurable_id
  have h3ae : AEStronglyMeasurable (fun ω ↦ (Z' a ω) ^ 3) μ :=
    ((hZ'_meas a).pow_const 3).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral h3ae
    ((hZ'_mem4 b).integrable (by norm_num)).aestronglyMeasurable, hZ'_mean b, mul_zero]

omit [IsProbabilityMeasure μ] in
private lemma measurable_iid_single_mul_triple_integral {Z' : ℤ → Ω → ℝ}
    (hZ'_meas : ∀ t : ℤ, Measurable (Z' t)) (hZ'_indep : iIndepFun Z' μ)
    (hZ'_mean : ∀ t : ℤ, ∫ ω, Z' t ω ∂μ = 0)
    {x u v w : ℤ} (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) :
    ∫ ω, Z' x ω * (Z' u ω * Z' v ω * Z' w ω) ∂μ = 0 := by
  have hdisj : Disjoint ({x} : Set ℤ) ({u, v, w} : Set ℤ) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at ht1 ht2
    omega
  have hind_sigma := TauCeti.Probability.indep_blockSigma_of_disjoint hZ'_indep hZ'_meas hdisj
  have hmx : Measurable[TauCeti.Probability.blockSigma Z' ({x} : Set ℤ)] (Z' x) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton x)
  have hmu : Measurable[TauCeti.Probability.blockSigma Z' ({u, v, w} : Set ℤ)] (Z' u) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
  have hmv : Measurable[TauCeti.Probability.blockSigma Z' ({u, v, w} : Set ℤ)] (Z' v) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
  have hmw : Measurable[TauCeti.Probability.blockSigma Z' ({u, v, w} : Set ℤ)] (Z' w) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (by simp)
  have hind : IndepFun (Z' x) (fun ω ↦ Z' u ω * Z' v ω * Z' w ω) μ :=
    indep_of_indep_of_le hind_sigma hmx.comap_le ((hmu.mul hmv).mul hmw).comap_le
  rw [hind.integral_fun_mul_eq_mul_integral ((hZ'_meas x).aestronglyMeasurable)
    (((hZ'_meas u).mul (hZ'_meas v)).mul (hZ'_meas w)).aestronglyMeasurable,
    hZ'_mean x, zero_mul]

private lemma iid_integral_mul_four_eq {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    (a b c d : ℤ) :
    ∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ =
      ((∫ ω, (Z 0 ω) ^ 4 ∂μ) - 3 * σSq ^ 2) *
        (if a = b ∧ b = c ∧ c = d then 1 else 0) +
      σSq ^ 2 *
        ((if a = b ∧ c = d then 1 else 0) +
          (if a = c ∧ b = d then 1 else 0) +
          (if a = d ∧ b = c then 1 else 0)) := by
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  let Z' : ℤ → Ω → ℝ := fun t ↦ ((hZ_ident t).aemeasurable_fst).mk (Z t)
  have hZ'_meas : ∀ t : ℤ, Measurable (Z' t) :=
    fun t ↦ ((hZ_ident t).aemeasurable_fst).measurable_mk
  have hZ'_ae : ∀ t : ℤ, Z t =ᵐ[μ] Z' t := fun t ↦ ((hZ_ident t).aemeasurable_fst).ae_eq_mk
  have hZ'_indep : iIndepFun Z' μ := (iIndepFun_congr hZ'_ae).mp hZ_indep
  have hZ'_mem4 : ∀ t : ℤ, MemLp (Z' t) 4 μ := fun t ↦
    (iid_memLp_four hZ_ident hZ_mem4 t).ae_eq (hZ'_ae t)
  have hZ'_mem2 : ∀ t : ℤ, MemLp (Z' t) 2 μ := fun t ↦
    (iid_memLp_two hZ_ident hZ_mem4 t).ae_eq (hZ'_ae t)
  have hZ'_mean : ∀ t : ℤ, ∫ ω, Z' t ω ∂μ = 0 := fun t ↦ by
    rw [← integral_congr_ae (hZ'_ae t), hWN.integral_eq_zero t]
  have hZ'_sq : ∀ t : ℤ, ∫ ω, (Z' t ω) ^ 2 ∂μ = σSq := fun t ↦ by
    have hae2 : (fun ω ↦ (Z t ω) ^ 2) =ᵐ[μ] fun ω ↦ (Z' t ω) ^ 2 := by
      filter_upwards [hZ'_ae t] with ω hω; simp [hω]
    rw [← integral_congr_ae hae2, hWN.integral_sq_eq t]
  have hZ'_pow4 : ∀ t : ℤ, ∫ ω, (Z' t ω) ^ 4 ∂μ = ∫ ω, (Z 0 ω) ^ 4 ∂μ := fun t ↦ by
    have hae4 : (fun ω ↦ (Z t ω) ^ 4) =ᵐ[μ] fun ω ↦ (Z' t ω) ^ 4 := by
      filter_upwards [hZ'_ae t] with ω hω; simp [hω]
    rw [← integral_congr_ae hae4, iid_integral_pow_four_eq hZ_ident t]
  have hcongr : ∫ ω, Z a ω * Z b ω * Z c ω * Z d ω ∂μ =
      ∫ ω, Z' a ω * Z' b ω * Z' c ω * Z' d ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hZ'_ae a, hZ'_ae b, hZ'_ae c, hZ'_ae d] with ω ha hb hc hd
    simp [ha, hb, hc, hd]
  rw [hcongr]
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c
      · subst hac
        have h4 : (fun ω ↦ Z' a ω * Z' a ω * Z' a ω * Z' a ω) = fun ω ↦ (Z' a ω) ^ 4 := by
          ext ω; ring
        rw [h4, hZ'_pow4 a]
        split_ifs <;> first | omega | ring
      · have h22 : (fun ω ↦ Z' a ω * Z' a ω * Z' c ω * Z' c ω) =
            fun ω ↦ (Z' a ω) ^ 2 * (Z' c ω) ^ 2 := by ext ω; ring
        rw [h22, measurable_iid_sq_mul_sq_integral hZ'_indep hZ'_mem2 hZ'_sq hac]
        split_ifs <;> first | omega | ring
    · by_cases hca : c = a
      · subst hca
        have h31 : (fun ω ↦ Z' c ω * Z' c ω * Z' c ω * Z' d ω) =
            fun ω ↦ (Z' c ω) ^ 3 * Z' d ω := by ext ω; ring
        rw [h31, measurable_iid_pow_three_mul_integral hZ'_meas hZ'_indep hZ'_mem4 hZ'_mean hcd]
        split_ifs <;> first | omega | ring
      · by_cases hda : d = a
        · subst hda
          have h31 : (fun ω ↦ Z' d ω * Z' d ω * Z' c ω * Z' d ω) =
              fun ω ↦ (Z' d ω) ^ 3 * Z' c ω := by ext ω; ring
          rw [h31, measurable_iid_pow_three_mul_integral hZ'_meas hZ'_indep hZ'_mem4 hZ'_mean
            (Ne.symm hcd)]
          split_ifs <;> first | omega | ring
        · have h13 : (fun ω ↦ Z' a ω * Z' a ω * Z' c ω * Z' d ω) =
              fun ω ↦ Z' c ω * (Z' a ω * Z' a ω * Z' d ω) := by ext ω; ring
          rw [h13, measurable_iid_single_mul_triple_integral hZ'_meas hZ'_indep hZ'_mean
            hca hca hcd]
          split_ifs <;> first | omega | ring
  · by_cases hcd : c = d
    · subst hcd
      by_cases hca : c = a
      · subst hca
        have h31 : (fun ω ↦ Z' c ω * Z' b ω * Z' c ω * Z' c ω) =
            fun ω ↦ (Z' c ω) ^ 3 * Z' b ω := by ext ω; ring
        rw [h31, measurable_iid_pow_three_mul_integral hZ'_meas hZ'_indep hZ'_mem4 hZ'_mean hab]
        split_ifs <;> first | omega | ring
      · by_cases hcb : c = b
        · subst hcb
          have h31 : (fun ω ↦ Z' a ω * Z' c ω * Z' c ω * Z' c ω) =
              fun ω ↦ (Z' c ω) ^ 3 * Z' a ω := by ext ω; ring
          rw [h31, measurable_iid_pow_three_mul_integral hZ'_meas hZ'_indep hZ'_mem4 hZ'_mean
            (Ne.symm hab)]
          split_ifs <;> first | omega | ring
        · have h13 : (fun ω ↦ Z' a ω * Z' b ω * Z' c ω * Z' c ω) =
              fun ω ↦ Z' a ω * (Z' b ω * Z' c ω * Z' c ω) := by ext ω; ring
          rw [h13, measurable_iid_single_mul_triple_integral hZ'_meas hZ'_indep hZ'_mean
            hab (Ne.symm hca) (Ne.symm hca)]
          split_ifs <;> first | omega | ring
    · by_cases hac_bd : a = c ∧ b = d
      · rcases hac_bd with ⟨rfl, rfl⟩
        have h22 : (fun ω ↦ Z' a ω * Z' b ω * Z' a ω * Z' b ω) =
            fun ω ↦ (Z' a ω) ^ 2 * (Z' b ω) ^ 2 := by ext ω; ring
        rw [h22, measurable_iid_sq_mul_sq_integral hZ'_indep hZ'_mem2 hZ'_sq hab]
        split_ifs <;> first | omega | ring
      · by_cases had_bc : a = d ∧ b = c
        · rcases had_bc with ⟨rfl, rfl⟩
          have h22 : (fun ω ↦ Z' a ω * Z' b ω * Z' b ω * Z' a ω) =
              fun ω ↦ (Z' a ω) ^ 2 * (Z' b ω) ^ 2 := by ext ω; ring
          rw [h22, measurable_iid_sq_mul_sq_integral hZ'_indep hZ'_mem2 hZ'_sq hab]
          split_ifs <;> first | omega | ring
        · by_cases ha_other : a ≠ c ∧ a ≠ d
          · have h13 : (fun ω ↦ Z' a ω * Z' b ω * Z' c ω * Z' d ω) =
                fun ω ↦ Z' a ω * (Z' b ω * Z' c ω * Z' d ω) := by ext ω; ring
            rw [h13, measurable_iid_single_mul_triple_integral hZ'_meas hZ'_indep hZ'_mean
              hab ha_other.1 ha_other.2]
            split_ifs <;> first | omega | ring
          · have hb_other : b ≠ a ∧ b ≠ c ∧ b ≠ d := by
              refine ⟨Ne.symm hab, ?_, ?_⟩
              · intro hbc; apply ha_other; refine ⟨by omega, ?_⟩
                intro had; exact had_bc ⟨had, hbc⟩
              · intro hbd; apply ha_other; refine ⟨?_, by omega⟩
                intro hac; exact hac_bd ⟨hac, hbd⟩
            have h13 : (fun ω ↦ Z' a ω * Z' b ω * Z' c ω * Z' d ω) =
                fun ω ↦ Z' b ω * (Z' a ω * Z' c ω * Z' d ω) := by ext ω; ring
            rw [h13, measurable_iid_single_mul_triple_integral hZ'_meas hZ'_indep hZ'_mean
              hb_other.1 hb_other.2.1 hb_other.2.2]
            split_ifs <;> first | omega | ring

omit [IsProbabilityMeasure μ] in
private lemma memLp_two_mul_of_memLp_four {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  change MemLp (f * g) 2 μ
  rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
  have h4f : Integrable (fun ω ↦ (f ω ^ 2) ^ 2) μ :=
    (memLp_two_sq_of_memLp_four hf).integrable_sq
  have h4g : Integrable (fun ω ↦ (g ω ^ 2) ^ 2) μ :=
    (memLp_two_sq_of_memLp_four hg).integrable_sq
  refine ((h4f.add h4g).mul_const (1 / 2)).mono'
    ((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).pow 2) (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Pi.mul_apply, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2)]

private lemma iid_cov_mul_eq {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    (a b c d : ℤ) :
    cov[fun ω ↦ Z a ω * Z b ω, fun ω ↦ Z c ω * Z d ω; μ] =
      ((∫ ω, (Z 0 ω) ^ 4 ∂μ) - 3 * σSq ^ 2) *
        (if a = b ∧ b = c ∧ c = d then 1 else 0) +
      σSq ^ 2 *
        ((if a = c ∧ b = d then 1 else 0) +
          (if a = d ∧ b = c then 1 else 0)) := by
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hab_mem : MemLp (fun ω ↦ Z a ω * Z b ω) 2 μ :=
    memLp_two_mul_of_memLp_four (iid_memLp_four hZ_ident hZ_mem4 a)
      (iid_memLp_four hZ_ident hZ_mem4 b)
  have hcd_mem : MemLp (fun ω ↦ Z c ω * Z d ω) 2 μ :=
    memLp_two_mul_of_memLp_four (iid_memLp_four hZ_ident hZ_mem4 c)
      (iid_memLp_four hZ_ident hZ_mem4 d)
  have heab : ∫ ω, Z a ω * Z b ω ∂μ = if a = b then σSq else 0 := by
    split_ifs with h
    · subst h
      have hsq : (fun ω ↦ Z a ω * Z a ω) = fun ω ↦ (Z a ω) ^ 2 := by ext ω; ring
      rw [hsq, hWN.integral_sq_eq a]
    · exact hWN.integral_mul_eq_zero h
  have hecd : ∫ ω, Z c ω * Z d ω ∂μ = if c = d then σSq else 0 := by
    split_ifs with h
    · subst h
      have hsq : (fun ω ↦ Z c ω * Z c ω) = fun ω ↦ (Z c ω) ^ 2 := by ext ω; ring
      rw [hsq, hWN.integral_sq_eq c]
    · exact hWN.integral_mul_eq_zero h
  rw [covariance_eq_sub hab_mem hcd_mem]
  have hprod : (fun ω ↦ (Z a ω * Z b ω) * (Z c ω * Z d ω)) =
      fun ω ↦ Z a ω * Z b ω * Z c ω * Z d ω := by ext ω; ring
  change (∫ ω, (Z a ω * Z b ω) * (Z c ω * Z d ω) ∂μ) -
    (∫ ω, Z a ω * Z b ω ∂μ) * (∫ ω, Z c ω * Z d ω ∂μ) = _
  rw [hprod, iid_integral_mul_four_eq hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 a b c d, heab, hecd]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]; ring

end IIDFourthMoment

/-! ### 4. Truncated Moving-Average Processes, $L^4$ Bounds, and Finite-$M$ Covariance -/

section TruncationAndBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Moving-average truncation filter keeping coefficients `ψ j` for `j ≤ M`. -/
def maTruncFilter (ψ : ℕ → ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  if j ≤ M then ψ j else 0

/-- Function-level definitional equality for `ProbabilityTheory.maTruncFilter`. -/
lemma maTruncFilter_def (ψ : ℕ → ℝ) (M : ℕ) :
    maTruncFilter ψ M = fun j : ℕ ↦ if j ≤ M then ψ j else 0 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.maTruncFilter`. -/
@[simp, grind =]
lemma maTruncFilter_apply (ψ : ℕ → ℝ) (M j : ℕ) :
    maTruncFilter ψ M j = if j ≤ M then ψ j else 0 := by
  rfl

/-- Tail filter keeping coefficients `ψ j` for `M < j`. -/
def tailFilter (ψ : ℕ → ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  if M < j then ψ j else 0

/-- Function-level definitional equality for `ProbabilityTheory.tailFilter`. -/
lemma tailFilter_def (ψ : ℕ → ℝ) (M : ℕ) :
    tailFilter ψ M = fun j : ℕ ↦ if M < j then ψ j else 0 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.tailFilter`. -/
@[simp, grind =]
lemma tailFilter_apply (ψ : ℕ → ℝ) (M j : ℕ) :
    tailFilter ψ M j = if M < j then ψ j else 0 := by
  rfl

/-- The moving-average truncation filter `maTruncFilter ψ M` is always $\ell^1$-summable. -/
lemma summable_abs_maTruncFilter (ψ : ℕ → ℝ) (M : ℕ) :
    Summable (fun j : ℕ ↦ |maTruncFilter ψ M j|) := by
  refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun j hj ↦ ?_
  have hgt : ¬ j ≤ M := by simp only [Finset.mem_range] at hj; omega
  simp [maTruncFilter, hgt]

/-- The tail filter `tailFilter ψ M` is $\ell^1$-summable whenever `ψ` is. -/
lemma summable_abs_tailFilter {ψ : ℕ → ℝ} (hψ : Summable (fun j : ℕ ↦ |ψ j|)) (M : ℕ) :
    Summable (fun j : ℕ ↦ |tailFilter ψ M j|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hψ
  dsimp only [tailFilter]
  split_ifs <;> simp

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Finite-sum representation of `causalLinearProcess (maTruncFilter ψ M) Z`. -/
lemma causalLinearProcess_maTruncFilter_eq (ψ : ℕ → ℝ) (Z : ℤ → Ω → ℝ) (M : ℕ) (t : ℤ)
    (ω : Ω) :
    causalLinearProcess (maTruncFilter ψ M) Z t ω =
      ∑ j ∈ Finset.range (M + 1), ψ j * Z (t - (j : ℤ)) ω := by
  rw [causalLinearProcess_apply, tsum_eq_sum (s := Finset.range (M + 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ M := by simp only [Finset.mem_range] at hj; omega
    simp [maTruncFilter, hle]
  · intro j hj
    have hgt : ¬ j ≤ M := by simp only [Finset.mem_range] at hj; omega
    simp [maTruncFilter, hgt]

/-- Uniform $L^4$ norm bound and `MemLp 4` stability for any $\ell^1$ causal linear process driven
by i.i.d. finite-fourth-moment innovations. -/
theorem eLpNorm_causalLinearProcess_four_le {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun j : ℕ ↦ |ψ j|)) (t : ℤ) :
    eLpNorm (causalLinearProcess ψ Z t) 4 μ ≤
      (∑' j : ℕ, ENNReal.ofReal |ψ j|) * eLpNorm (Z 0) 4 μ ∧
      MemLp (causalLinearProcess ψ Z t) 4 μ := by
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hZ4 : ∀ s : ℤ, MemLp (Z s) 4 μ := iid_memLp_four hZ_ident hZ_mem4
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ j ∈ Finset.range N, ψ j * Z (t - (j : ℤ)) ω
  have hS_aesm : ∀ N, AEStronglyMeasurable (S N) μ := fun N ↦
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun j _ ↦
      (hZ4 _).aestronglyMeasurable.const_mul _
  have hS_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ S N ω) atTop (𝓝 (causalLinearProcess ψ Z t ω)) := by
    filter_upwards [hWN.ae_summable_mul_lag hψ t] with ω hω
    exact hω.hasSum.tendsto_sum_nat
  have hlim_aesm : AEStronglyMeasurable (causalLinearProcess ψ Z t) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hS_aesm hS_lim
  have hsum_top : (∑' j : ℕ, ENNReal.ofReal |ψ j|) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hψ]
    exact ENNReal.ofReal_lt_top
  have hS_norm : ∀ N : ℕ, eLpNorm (S N) 4 μ ≤
      (∑' j : ℕ, ENNReal.ofReal |ψ j|) * eLpNorm (Z 0) 4 μ := by
    intro N
    have hS_eq : S N = ∑ j ∈ Finset.range N, fun ω ↦ ψ j * Z (t - (j : ℤ)) ω := by
      ext ω; simp [S]
    rw [hS_eq]
    calc eLpNorm (∑ j ∈ Finset.range N, fun ω ↦ ψ j * Z (t - (j : ℤ)) ω) 4 μ
        ≤ ∑ j ∈ Finset.range N, eLpNorm (fun ω ↦ ψ j * Z (t - (j : ℤ)) ω) 4 μ :=
          eLpNorm_sum_le (by norm_num)
      _ = ∑ j ∈ Finset.range N, ENNReal.ofReal |ψ j| * eLpNorm (Z 0) 4 μ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change eLpNorm (ψ j • Z (t - (j : ℤ))) 4 μ = _
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, ((hZ_ident _).symm.eLpNorm_eq 4).symm]
      _ = (∑ j ∈ Finset.range N, ENNReal.ofReal |ψ j|) * eLpNorm (Z 0) 4 μ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' j : ℕ, ENNReal.ofReal |ψ j|) * eLpNorm (Z 0) 4 μ := by
          gcongr
          exact sum_le_tsum _
  have hfatou : eLpNorm (causalLinearProcess ψ Z t) 4 μ ≤
      (∑' j : ℕ, ENNReal.ofReal |ψ j|) * eLpNorm (Z 0) 4 μ := by
    refine (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm hS_aesm _ hlim_aesm hS_lim).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      rcases eventually_atTop.mp hb with ⟨N, hN⟩
      exact (hN N le_rfl).trans (hS_norm N)
  exact ⟨hfatou, memLp_iff_eLpNorm_of_isFiniteMeasure.mpr <|
    lt_of_le_of_lt hfatou (ENNReal.mul_lt_top hsum_top hZ_mem4.eLpNorm_lt_top)⟩

/-- Almost-sure decomposition of a causal linear process minus its order-$M$ moving-average
truncation into the tail linear process. -/
lemma causalLinearProcess_sub_maTrunc_ae {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun j : ℕ ↦ |ψ j|)) (M : ℕ) (t : ℤ) :
    (fun ω ↦ causalLinearProcess ψ Z t ω - causalLinearProcess (maTruncFilter ψ M) Z t ω) =ᵐ[μ]
      causalLinearProcess (tailFilter ψ M) Z t := by
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  filter_upwards [hWN.ae_summable_mul_lag hψ t,
    hWN.ae_summable_mul_lag (summable_abs_maTruncFilter ψ M) t] with ω h1 h2
  rw [causalLinearProcess_apply, causalLinearProcess_apply, causalLinearProcess_apply,
    ← h1.tsum_sub h2]
  refine tsum_congr fun j ↦ ?_
  dsimp only [tailFilter, maTruncFilter]
  split_ifs with hgt hle <;> first | omega | ring

/-- Absolute summability of the autocovariance function of an $\ell^1$ causal linear process. -/
theorem summable_abs_autocovariance_causalLinearProcess {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {ψ : ℕ → ℝ} (hψ : Summable (fun j : ℕ ↦ |ψ j|)) :
    Summable (fun h : ℤ ↦ |autocovariance (causalLinearProcess ψ Z) μ h|) := by
  have hsum_k : ∀ m : ℕ, Summable (fun k : ℕ ↦ |ψ k| * |ψ (k + m)|) := fun m ↦
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hψ.le_tsum (k + m) fun _ _ ↦ abs_nonneg _)
        (abs_nonneg _))
      (hψ.mul_right _)
  have hnn : Summable (fun m : ℕ ↦ ∑' k : ℕ, |ψ k| * |ψ (k + m)|) := by
    refine summable_of_sum_range_le (c := (∑' j : ℕ, |ψ j|) ^ 2)
      (fun m ↦ tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) fun N ↦ ?_
    rw [← Summable.tsum_finsetSum fun m _ ↦ hsum_k m, sq, ← hψ.tsum_mul_right]
    refine (summable_sum fun m _ ↦ hsum_k m).tsum_le_tsum (fun k ↦ ?_) (hψ.mul_right _)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hmap : (∑ m ∈ Finset.range N, |ψ (k + m)|) =
        ∑ j ∈ (Finset.range N).image (fun m ↦ k + m), |ψ j| := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      dsimp only at hab
      omega
    rw [hmap]
    exact hψ.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
  have hnat : Summable (fun m : ℕ ↦ |autocovariance (causalLinearProcess ψ Z) μ (m : ℤ)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) (hnn.mul_left σSq)
    rw [hZ.autocovariance_causalLinearProcess_eq hψ (m : ℤ), Int.natAbs_natCast, abs_mul,
      abs_of_nonneg hZ.sigmaSq_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ hZ.sigmaSq_nonneg
    have h1 := norm_tsum_le_tsum_norm (f := fun k : ℕ ↦ ψ k * ψ (k + m))
      (by simpa only [Real.norm_eq_abs, abs_mul] using hsum_k m)
    simpa only [Real.norm_eq_abs, abs_mul] using h1
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  have hws := hZ.isWeaklyStationary_causalLinearProcess hψ
  refine hnat.congr fun m ↦ ?_
  rw [hws.autocovariance_neg (m : ℤ)]

/-- Square-summability of the autocovariance function of an $\ell^1$ causal linear process. -/
theorem summable_sq_autocovariance_causalLinearProcess {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {ψ : ℕ → ℝ} (hψ : Summable (fun j : ℕ ↦ |ψ j|)) :
    Summable (fun h : ℤ ↦ autocovariance (causalLinearProcess ψ Z) μ h ^ 2) := by
  have hws := hZ.isWeaklyStationary_causalLinearProcess hψ
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun h ↦ ?_)
    ((summable_abs_autocovariance_causalLinearProcess hZ hψ).mul_left
      (autocovariance (causalLinearProcess ψ Z) μ 0))
  have habs := hws.abs_autocovariance_le h
  calc autocovariance (causalLinearProcess ψ Z) μ h ^ 2
      = |autocovariance (causalLinearProcess ψ Z) μ h| *
          |autocovariance (causalLinearProcess ψ Z) μ h| := by rw [← sq_abs, sq]
    _ ≤ autocovariance (causalLinearProcess ψ Z) μ 0 *
          |autocovariance (causalLinearProcess ψ Z) μ h| :=
        mul_le_mul_of_nonneg_right habs (abs_nonneg _)

/-- Centered lag-product vector $(X^{(M)}_t X^{(M)}_{t+i} - \gamma_M(i))_{i=0}^K$ for the
order-$M$ moving-average truncation $X^{(M)}$. -/
noncomputable def truncLagVec (ψ : ℕ → ℝ) (Z : ℤ → Ω → ℝ) (μ : Measure Ω)
    (M K : ℕ) (t : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin (K + 1)) :=
  WithLp.toLp 2 fun i : Fin (K + 1) ↦
    causalLinearProcess (maTruncFilter ψ M) Z t ω *
      causalLinearProcess (maTruncFilter ψ M) Z (t + (i : ℤ)) ω -
      autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (i : ℤ)

/-- Function-level definitional equality for `ProbabilityTheory.truncLagVec`. -/
lemma truncLagVec_def (ψ : ℕ → ℝ) (Z : ℤ → Ω → ℝ) (μ : Measure Ω)
    (M K : ℕ) (t : ℤ) :
    truncLagVec ψ Z μ M K t = fun ω ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
      causalLinearProcess (maTruncFilter ψ M) Z t ω *
        causalLinearProcess (maTruncFilter ψ M) Z (t + (i : ℤ)) ω -
        autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (i : ℤ) := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.truncLagVec`. -/
@[simp, grind =]
lemma truncLagVec_apply (ψ : ℕ → ℝ) (Z : ℤ → Ω → ℝ) (μ : Measure Ω)
    (M K : ℕ) (t : ℤ) (ω : Ω) (i : Fin (K + 1)) :
    truncLagVec ψ Z μ M K t ω i =
      causalLinearProcess (maTruncFilter ψ M) Z t ω *
        causalLinearProcess (maTruncFilter ψ M) Z (t + (i : ℤ)) ω -
        autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (i : ℤ) := by
  rfl

/-- Integer shift-stationarity of `truncLagVec` when the driving innovations are i.i.d. -/
lemma isIntStationaryProcess_truncLagVec {Z : ℤ → Ω → ℝ}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t)) (hZ_indep : iIndepFun Z μ)
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (ψ : ℕ → ℝ) (M K : ℕ) :
    IsIntStationaryProcess (truncLagVec ψ Z μ M K) μ := by
  let P0 : Measure ℝ := μ.map (Z 0)
  have hP0 : IsProbabilityMeasure P0 :=
    ⟨by rw [Measure.map_apply (hZ_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap_pi : μ.map (fun ω t ↦ Z t ω) = Measure.infinitePi (fun _ : ℤ ↦ P0) := by
    rw [hZ_indep.map_fun_eq_infinitePi_map hZ_meas,
      show (fun t : ℤ ↦ μ.map (Z t)) = fun _ : ℤ ↦ P0 from funext fun t ↦ (hZ_ident t).map_eq]
  let Φ : (ℤ → ℝ) → ℤ → EuclideanSpace ℝ (Fin (K + 1)) := fun z t ↦
    WithLp.toLp 2 fun i : Fin (K + 1) ↦
      (∑ j ∈ Finset.range (M + 1), ψ j * z (t - (j : ℤ))) *
        (∑ j ∈ Finset.range (M + 1), ψ j * z (t + (i : ℤ) - (j : ℤ))) -
        autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (i : ℤ)
  have hΦ_meas : Measurable Φ := by
    refine Measurable.of_eval fun t ↦
      (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
    have hm1 : Measurable fun z : ℤ → ℝ ↦ ∑ j ∈ Finset.range (M + 1), ψ j * z (t - (j : ℤ)) :=
      Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply _)
    have hm2 : Measurable fun z : ℤ → ℝ ↦
        ∑ j ∈ Finset.range (M + 1), ψ j * z (t + (i : ℤ) - (j : ℤ)) :=
      Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply _)
    exact (hm1.mul hm2).sub measurable_const
  have hcomp_eq : (fun ω t ↦ truncLagVec ψ Z μ M K t ω) = Φ ∘ (fun ω t ↦ Z t ω) := by
    ext ω t i
    simp only [Function.comp_apply, Φ, truncLagVec, WithLp.ofLp_toLp]
    rw [causalLinearProcess_maTruncFilter_eq, causalLinearProcess_maTruncFilter_eq]
  have hshift_comm : Φ ∘ intShift ℝ = intShift (EuclideanSpace ℝ (Fin (K + 1))) ∘ Φ := by
    ext z t i
    simp only [Function.comp_apply, Φ, intShift_apply, WithLp.ofLp_toLp]
    have hidx1 : ∀ j : ℕ, t - (j : ℤ) + 1 = t + 1 - (j : ℤ) := fun _ ↦ by ring
    have hidx2 : ∀ j : ℕ, t + (i : ℤ) - (j : ℤ) + 1 = t + 1 + (i : ℤ) - (j : ℤ) := fun _ ↦ by ring
    simp_rw [hidx1, hidx2]
  have hZ_path : Measurable (fun ω t ↦ Z t ω) := Measurable.of_eval hZ_meas
  have hΦt_meas : ∀ t : ℤ, Measurable (fun z : ℤ → ℝ ↦ Φ z t) :=
    fun t ↦ (measurable_pi_apply t).comp (f := Φ) hΦ_meas
  rw [isIntStationaryProcess_iff]
  refine ⟨fun t ↦ ?_, ⟨measurable_intShift, ?_⟩⟩
  · have ht_eq : truncLagVec ψ Z μ M K t = (fun z : ℤ → ℝ ↦ Φ z t) ∘ (fun ω s ↦ Z s ω) :=
      funext fun ω ↦ congr_fun (congr_fun hcomp_eq ω) t
    rw [ht_eq]
    exact ((hΦt_meas t).comp hZ_path).aemeasurable
  · rw [hcomp_eq, ← Measure.map_map hΦ_meas hZ_path, hmap_pi,
      Measure.map_map measurable_intShift hΦ_meas, ← hshift_comm,
      ← Measure.map_map hΦ_meas measurable_intShift,
      (measurePreserving_intShift_infinitePi_const P0).map_eq]

omit [IsProbabilityMeasure μ] in
/-- $(M + K)$-dependence of `truncLagVec` when the driving innovations are independent. -/
lemma isMDependentProcess_truncLagVec {Z : ℤ → Ω → ℝ}
    (hZ_meas : ∀ t : ℤ, Measurable (Z t)) (hZ_indep : iIndepFun Z μ)
    (ψ : ℕ → ℝ) (M K : ℕ) :
    IsMDependentProcess (truncLagVec ψ Z μ M K) μ (M + K) := by
  rw [isMDependentProcess_iff]
  intro a b c d _ _ hsep
  have hsub (u v : ℤ) :
      TauCeti.Probability.blockSigma (truncLagVec ψ Z μ M K) (Set.Icc u v) ≤
        TauCeti.Probability.blockSigma Z (Set.Icc (u - (M : ℤ)) (v + (K : ℤ))) := by
    rw [TauCeti.Probability.blockSigma_le_iff]
    intro t ht
    simp only [Set.mem_Icc] at ht
    let 𝓕 := TauCeti.Probability.blockSigma Z (Set.Icc (u - (M : ℤ)) (v + (K : ℤ)))
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
    have hm1 : Measurable[𝓕] (causalLinearProcess (maTruncFilter ψ M) Z t) := by
      have heq : causalLinearProcess (maTruncFilter ψ M) Z t =
          fun ω ↦ ∑ j ∈ Finset.range (M + 1), ψ j * Z (t - (j : ℤ)) ω := by
        ext ω; exact causalLinearProcess_maTruncFilter_eq ψ Z M t ω
      rw [heq]
      refine Finset.measurable_fun_sum _ fun j hj ↦ measurable_const.mul ?_
      have hjM : j ≤ M := by simp only [Finset.mem_range] at hj; omega
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hm2 : Measurable[𝓕] (causalLinearProcess (maTruncFilter ψ M) Z (t + (i : ℤ))) := by
      have heq : causalLinearProcess (maTruncFilter ψ M) Z (t + (i : ℤ)) =
          fun ω ↦ ∑ j ∈ Finset.range (M + 1), ψ j * Z (t + (i : ℤ) - (j : ℤ)) ω := by
        ext ω; exact causalLinearProcess_maTruncFilter_eq ψ Z M (t + (i : ℤ)) ω
      rw [heq]
      refine Finset.measurable_fun_sum _ fun j hj ↦ measurable_const.mul ?_
      have hjM : j ≤ M := by simp only [Finset.mem_range] at hj; omega
      have hiK : (i : ℤ) ≤ (K : ℤ) := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp i.isLt)
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact (hm1.mul hm2).sub measurable_const
  have hdisj : Disjoint (Set.Icc (a - (M : ℤ)) (b + (K : ℤ)))
      (Set.Icc (c - (M : ℤ)) (d + (K : ℤ))) := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    simp only [Set.mem_Icc] at hs1 hs2
    omega
  exact indep_of_indep_of_le
    (TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep hZ_meas hdisj)
    (hsub a b) (hsub c d)

private lemma autocovariance_maTrunc_eq_sum {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (ψ : ℕ → ℝ) (M : ℕ) (h : ℤ) :
    autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ h =
      σSq * ∑ k ∈ Finset.range (M + 1), ψ k * maTruncFilter ψ M (k + h.natAbs) := by
  rw [hZ.autocovariance_causalLinearProcess_eq (summable_abs_maTruncFilter ψ M) h]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (M + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := by simp only [Finset.mem_range] at hk; omega
    simp [maTruncFilter, hkM]
  · intro k hk
    have hkM : ¬ k ≤ M := by simp only [Finset.mem_range] at hk; omega
    simp [maTruncFilter, hkM]

private lemma autocovariance_maTrunc_eq_zero_of_lt {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (ψ : ℕ → ℝ) (M : ℕ) {h : ℤ} (hh : (M : ℤ) < |h|) :
    autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ h = 0 := by
  rw [autocovariance_maTrunc_eq_sum hZ ψ M h]
  have hzero : ∀ k ∈ Finset.range (M + 1), ψ k * maTruncFilter ψ M (k + h.natAbs) = 0 := by
    intro k hk
    have hkM : k ≤ M := by simp only [Finset.mem_range] at hk; omega
    have hgt : ¬ k + h.natAbs ≤ M := by
      rcases le_or_gt 0 h with hpos | hneg
      · rw [abs_of_nonneg hpos] at hh; omega
      · rw [abs_of_neg hneg] at hh; omega
    simp [maTruncFilter, hgt]
  rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Exact finite-horizon autocovariance sum identity for the order-$M$ moving-average truncation,
identifying the long-run covariance matrix of `truncLagVec` with
`bartlettAutocovCovMatrix K γ_M η`. -/
theorem sum_cov_truncLagVec_entry_eq {Z : ℤ → Ω → ℝ} {σSq η : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hη : (∫ ω, (Z 0 ω) ^ 4 ∂μ) - 3 * σSq ^ 2 = (η - 3) * σSq ^ 2)
    (ψ : ℕ → ℝ) (M K : ℕ) (i j : Fin (K + 1)) :
    ∑ r ∈ Finset.Icc (-(M + K : ℤ)) ((M + K : ℤ)),
      cov[fun ω ↦ truncLagVec ψ Z μ M K r ω i, fun ω ↦ truncLagVec ψ Z μ M K 0 ω j; μ] =
    bartlettAutocovCovMatrix K
      (autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ) η i j := by
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  let XM := causalLinearProcess (maTruncFilter ψ M) Z
  let γM := autocovariance XM μ
  have hXM4 : ∀ t : ℤ, MemLp (XM t) 4 μ := fun t ↦
    (eLpNorm_causalLinearProcess_four_le hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_maTruncFilter ψ M) t).2
  have hprod_mem2 : ∀ t l : ℤ, MemLp (fun ω ↦ XM t ω * XM l ω) 2 μ := fun t l ↦
    memLp_two_mul_of_memLp_four (hXM4 t) (hXM4 l)
  have hcov_drop : ∀ r : ℤ,
      cov[fun ω ↦ truncLagVec ψ Z μ M K r ω i, fun ω ↦ truncLagVec ψ Z μ M K 0 ω j; μ] =
        cov[fun ω ↦ XM r ω * XM (r + (i : ℤ)) ω, fun ω ↦ XM 0 ω * XM (j : ℤ) ω; μ] := by
    intro r
    have hL : (fun ω ↦ truncLagVec ψ Z μ M K r ω i) =
        (fun ω ↦ XM r ω * XM (r + (i : ℤ)) ω) - fun _ ↦ γM (i : ℤ) := by
      ext ω; simp [truncLagVec, XM, γM]
    have hR : (fun ω ↦ truncLagVec ψ Z μ M K 0 ω j) =
        (fun ω ↦ XM 0 ω * XM (j : ℤ) ω) - fun _ ↦ γM (j : ℤ) := by
      ext ω; simp [truncLagVec, XM, γM]
    rw [hL, hR]
    have hmR : MemLp ((fun ω ↦ XM 0 ω * XM (j : ℤ) ω) - fun _ ↦ γM (j : ℤ)) 2 μ :=
      (hprod_mem2 0 (j : ℤ)).sub (memLp_const _)
    rw [covariance_sub_left (hprod_mem2 r (r + (i : ℤ))) (memLp_const _) hmR,
      covariance_sub_right (hprod_mem2 r (r + (i : ℤ))) (hprod_mem2 0 (j : ℤ)) (memLp_const _),
      covariance_sub_right (memLp_const _) (hprod_mem2 0 (j : ℤ)) (memLp_const _)]
    simp
  simp_rw [hcov_drop]
  have hcov_expand : ∀ r : ℤ,
      cov[fun ω ↦ XM r ω * XM (r + (i : ℤ)) ω, fun ω ↦ XM 0 ω * XM (j : ℤ) ω; μ] =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        ∑ c ∈ Finset.range (M + 1), ∑ d ∈ Finset.range (M + 1),
          (ψ a * ψ b * ψ c * ψ d) *
            cov[fun ω ↦ Z (r - (a : ℤ)) ω * Z (r + (i : ℤ) - (b : ℤ)) ω,
                fun ω ↦ Z (0 - (c : ℤ)) ω * Z ((j : ℤ) - (d : ℤ)) ω; μ] := by
    intro r
    have hprodL : (fun ω ↦ XM r ω * XM (r + (i : ℤ)) ω) =
        fun ω ↦ ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (ψ p.1 * ψ p.2) * (Z (r - (p.1 : ℤ)) ω * Z (r + (i : ℤ) - (p.2 : ℤ)) ω) := by
      ext ω
      simp only [XM, causalLinearProcess_maTruncFilter_eq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hprodR : (fun ω ↦ XM 0 ω * XM (j : ℤ) ω) =
        fun ω ↦ ∑ q ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (ψ q.1 * ψ q.2) * (Z (0 - (q.1 : ℤ)) ω * Z ((j : ℤ) - (q.2 : ℤ)) ω) := by
      ext ω
      simp only [XM, causalLinearProcess_maTruncFilter_eq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    have hmemZ : ∀ u v : ℤ, MemLp (fun ω ↦ Z u ω * Z v ω) 2 μ := fun u v ↦
      memLp_two_mul_of_memLp_four (iid_memLp_four hZ_ident hZ_mem4 u)
        (iid_memLp_four hZ_ident hZ_mem4 v)
    rw [hprodL, hprodR, covariance_fun_sum_fun_sum'
      (fun p _ ↦ (hmemZ _ _).const_mul _) (fun q _ ↦ (hmemZ _ _).const_mul _)]
    simp_rw [Finset.sum_product, covariance_const_mul_left, covariance_const_mul_right]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  simp_rw [hcov_expand, iid_cov_mul_eq hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4, hη]
  let S_r := Finset.Icc (-(M + K : ℤ)) ((M + K : ℤ))
  let R_M := Finset.range (M + 1)
  have hswap :
      (∑ r ∈ S_r, ∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
        (ψ a * ψ b * ψ c * ψ d) *
          ((η - 3) * σSq ^ 2 *
            (if r - (a : ℤ) = r + (i : ℤ) - (b : ℤ) ∧
              r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ) ∧ 0 - (c : ℤ) = (j : ℤ) - (d : ℤ)
              then 1 else 0) +
           σSq ^ 2 *
            ((if r - (a : ℤ) = 0 - (c : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = (j : ℤ) - (d : ℤ)
              then 1 else 0) +
             (if r - (a : ℤ) = (j : ℤ) - (d : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ)
              then 1 else 0)))) =
      (∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M, (ψ a * ψ b * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
        ∑ r ∈ S_r, if r - (a : ℤ) = r + (i : ℤ) - (b : ℤ) ∧
          r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ) ∧ 0 - (c : ℤ) = (j : ℤ) - (d : ℤ) then 1 else 0) +
      (∑ r ∈ S_r, ∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
        (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
          if r - (a : ℤ) = 0 - (c : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = (j : ℤ) - (d : ℤ)
          then 1 else 0) +
      (∑ r ∈ S_r, ∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
        (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
          if r - (a : ℤ) = (j : ℤ) - (d : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ)
          then 1 else 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ by ring
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hswap, bartlettAutocovCovMatrix_apply]
  have hpart1 :
      (∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M, (ψ a * ψ b * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
        ∑ r ∈ S_r, if r - (a : ℤ) = r + (i : ℤ) - (b : ℤ) ∧
          r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ) ∧ 0 - (c : ℤ) = (j : ℤ) - (d : ℤ) then 1 else 0) =
      (η - 3) * γM (i : ℤ) * γM (j : ℤ) := by
    have hinner_r : ∀ a ∈ R_M, ∀ b ∈ R_M, ∀ c ∈ R_M, ∀ d ∈ R_M,
        (∑ r ∈ S_r, if r - (a : ℤ) = r + (i : ℤ) - (b : ℤ) ∧
          r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ) ∧ 0 - (c : ℤ) = (j : ℤ) - (d : ℤ)
          then 1 else (0 : ℝ)) =
        if b = a + i.val ∧ d = c + j.val then 1 else 0 := by
      intro a ha b hb c hc d hd
      have haM : a ≤ M := by simp only [R_M, Finset.mem_range] at ha; omega
      have hbM : b ≤ M := by simp only [R_M, Finset.mem_range] at hb; omega
      have hcM : c ≤ M := by simp only [R_M, Finset.mem_range] at hc; omega
      have hdM : d ≤ M := by simp only [R_M, Finset.mem_range] at hd; omega
      split_ifs with hbd
      · rcases hbd with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single ((a : ℤ) - (c : ℤ))]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd (by push_cast; omega) h
        · intro r _ hr_ne
          exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hr_ne
        · intro hmem
          exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
      · refine Finset.sum_eq_zero fun r _ ↦ ?_
        exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ hbd
    have hsum_bd :
        (∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M, (ψ a * ψ b * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
          if b = a + i.val ∧ d = c + j.val then 1 else 0) =
        (η - 3) * (σSq * ∑ a ∈ R_M, ψ a * maTruncFilter ψ M (a + i.val)) *
          (σSq * ∑ c ∈ R_M, ψ c * maTruncFilter ψ M (c + j.val)) := by
      have hfactor : ∀ a ∈ R_M, ∀ c ∈ R_M,
          (∑ b ∈ R_M, ∑ d ∈ R_M, (ψ a * ψ b * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
            if b = a + i.val ∧ d = c + j.val then 1 else 0) =
          (η - 3) * (σSq * (ψ a * maTruncFilter ψ M (a + i.val))) *
            (σSq * (ψ c * maTruncFilter ψ M (c + j.val))) := by
        intro a _ c _
        by_cases hai : a + i.val ≤ M
        · rw [Finset.sum_eq_single (a + i.val)]
          · by_cases hcj : c + j.val ≤ M
            · rw [Finset.sum_eq_single (c + j.val)]
              · simp [maTruncFilter, hai, hcj]; ring
              · intro d _ hd_ne; simp [hd_ne]
              · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
            · have hzero : ∀ d ∈ R_M, (ψ a * ψ (a + i.val) * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
                  (if a + i.val = a + i.val ∧ d = c + j.val then 1 else 0) = 0 := by
                intro d hd
                have hdM : d ≤ M := by simp only [R_M, Finset.mem_range] at hd; omega
                simp [show d ≠ c + j.val by omega]
              rw [Finset.sum_eq_zero hzero]
              simp [maTruncFilter, hcj]
          · intro b _ hb_ne
            refine Finset.sum_eq_zero fun d _ ↦ ?_
            simp [hb_ne]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · have hzero : ∀ b ∈ R_M, ∀ d ∈ R_M, (ψ a * ψ b * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
              (if b = a + i.val ∧ d = c + j.val then 1 else 0) = 0 := by
            intro b hb d _
            have hbM : b ≤ M := by simp only [R_M, Finset.mem_range] at hb; omega
            simp [show b ≠ a + i.val by omega]
          rw [Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun d hd ↦ hzero b hb d hd]
          simp [maTruncFilter, hai]
      calc ∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
              (ψ a * ψ b * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
              if b = a + i.val ∧ d = c + j.val then 1 else 0
        _ = ∑ a ∈ R_M, ∑ c ∈ R_M, ∑ b ∈ R_M, ∑ d ∈ R_M,
              (ψ a * ψ b * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
              if b = a + i.val ∧ d = c + j.val then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
        _ = ∑ a ∈ R_M, ∑ c ∈ R_M,
              (η - 3) * (σSq * (ψ a * maTruncFilter ψ M (a + i.val))) *
                (σSq * (ψ c * maTruncFilter ψ M (c + j.val))) :=
            Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun c hc ↦ hfactor a ha c hc
        _ = (η - 3) * (σSq * ∑ a ∈ R_M, ψ a * maTruncFilter ψ M (a + i.val)) *
              (σSq * ∑ c ∈ R_M, ψ c * maTruncFilter ψ M (c + j.val)) := by
            have hr1 : ∀ a ∈ R_M, (∑ c ∈ R_M,
                (η - 3) * (σSq * (ψ a * maTruncFilter ψ M (a + i.val))) *
                  (σSq * (ψ c * maTruncFilter ψ M (c + j.val)))) =
                ((η - 3) * (σSq * (ψ a * maTruncFilter ψ M (a + i.val)))) *
                  (σSq * ∑ c ∈ R_M, ψ c * maTruncFilter ψ M (c + j.val)) := fun a _ ↦ by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
            rw [Finset.sum_congr rfl hr1, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    calc ∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
            (ψ a * ψ b * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
            ∑ r ∈ S_r, if r - (a : ℤ) = r + (i : ℤ) - (b : ℤ) ∧
              r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ) ∧ 0 - (c : ℤ) = (j : ℤ) - (d : ℤ) then 1 else 0
      _ = ∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
            (ψ a * ψ b * ψ c * ψ d) * ((η - 3) * σSq ^ 2) *
            if b = a + i.val ∧ d = c + j.val then 1 else 0 := by
          refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
            Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun d hd ↦ ?_
          rw [hinner_r a ha b hb c hc d hd]
      _ = (η - 3) * γM (i : ℤ) * γM (j : ℤ) := by
          dsimp only [γM, XM]
          rw [hsum_bd, autocovariance_maTrunc_eq_sum hWN ψ M (i : ℤ),
            autocovariance_maTrunc_eq_sum hWN ψ M (j : ℤ), Int.natAbs_natCast, Int.natAbs_natCast]
  have hlag_prod : ∀ u v : ℤ,
      (∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M, (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
        if u - (a : ℤ) = 0 - (c : ℤ) ∧ v - (b : ℤ) = 0 - (d : ℤ) then 1 else 0) =
      γM u * γM v := by
    intro u v
    have hfactor : ∀ a ∈ R_M, ∀ b ∈ R_M,
        (∑ c ∈ R_M, ∑ d ∈ R_M, (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
          if u - (a : ℤ) = 0 - (c : ℤ) ∧ v - (b : ℤ) = 0 - (d : ℤ) then 1 else 0) =
        (σSq * (ψ a * if 0 ≤ (a : ℤ) - u ∧ (a : ℤ) - u ≤ (M : ℤ)
          then ψ ((a : ℤ) - u).toNat else 0)) *
        (σSq * (ψ b * if 0 ≤ (b : ℤ) - v ∧ (b : ℤ) - v ≤ (M : ℤ)
          then ψ ((b : ℤ) - v).toNat else 0)) := by
      intro a _ b _
      by_cases hau : 0 ≤ (a : ℤ) - u ∧ (a : ℤ) - u ≤ (M : ℤ)
      · rw [Finset.sum_eq_single ((a : ℤ) - u).toNat]
        · by_cases hbv : 0 ≤ (b : ℤ) - v ∧ (b : ℤ) - v ≤ (M : ℤ)
          · rw [Finset.sum_eq_single ((b : ℤ) - v).toNat]
            · have h1 : u - (a : ℤ) = 0 - (((a : ℤ) - u).toNat : ℤ) := by
                rw [Int.toNat_of_nonneg hau.1]; ring
              have h2 : v - (b : ℤ) = 0 - (((b : ℤ) - v).toNat : ℤ) := by
                rw [Int.toNat_of_nonneg hbv.1]; ring
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hau h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hbv h)]
              ring
            · intro d _ hd_ne
              have hne : ¬ v - (b : ℤ) = 0 - (d : ℤ) := by
                intro heq; apply hd_ne
                have : (d : ℤ) = (b : ℤ) - v := by omega
                exact Int.ofNat.inj (this.trans (Int.toNat_of_nonneg hbv.1).symm)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hne), mul_zero]
            · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
          · have hzero : ∀ d ∈ R_M, (ψ a * ψ b * ψ ((a : ℤ) - u).toNat * ψ d) * σSq ^ 2 *
                (if u - (a : ℤ) = 0 - (((a : ℤ) - u).toNat : ℤ) ∧
                  v - (b : ℤ) = 0 - (d : ℤ) then 1 else 0) = 0 := by
              intro d hd
              have hdM : d ≤ M := by simp only [R_M, Finset.mem_range] at hd; omega
              have hne : ¬ v - (b : ℤ) = 0 - (d : ℤ) := by omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hne), mul_zero]
            rw [Finset.sum_eq_zero hzero, ite_eq_right_iff.mpr (fun h ↦ absurd h hbv)]
            ring
        · intro c _ hc_ne
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          have hne : ¬ u - (a : ℤ) = 0 - (c : ℤ) := by
            intro heq; apply hc_ne
            have : (c : ℤ) = (a : ℤ) - u := by omega
            exact Int.ofNat.inj (this.trans (Int.toNat_of_nonneg hau.1).symm)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne), mul_zero]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · have hzero : ∀ c ∈ R_M, ∀ d ∈ R_M, (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
            (if u - (a : ℤ) = 0 - (c : ℤ) ∧ v - (b : ℤ) = 0 - (d : ℤ) then 1 else 0) = 0 := by
          intro c hc d _
          have hcM : c ≤ M := by simp only [R_M, Finset.mem_range] at hc; omega
          have hne : ¬ u - (a : ℤ) = 0 - (c : ℤ) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne), mul_zero]
        rw [Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun d hd ↦ hzero c hc d hd,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hau)]
        ring
    have hside_nat (wn : ℕ) :
        (σSq * ∑ a ∈ R_M, ψ a *
          if 0 ≤ (a : ℤ) - (wn : ℤ) ∧ (a : ℤ) - (wn : ℤ) ≤ (M : ℤ)
          then ψ ((a : ℤ) - (wn : ℤ)).toNat else 0) = γM (wn : ℤ) := by
      dsimp only [γM, XM]
      rw [autocovariance_maTrunc_eq_sum hWN ψ M (wn : ℤ), Int.natAbs_natCast]
      congr 1
      have hsplit : (∑ a ∈ R_M, ψ a *
          if 0 ≤ (a : ℤ) - (wn : ℤ) ∧ (a : ℤ) - (wn : ℤ) ≤ (M : ℤ)
          then ψ ((a : ℤ) - (wn : ℤ)).toNat else 0) =
          ∑ a ∈ R_M, if wn ≤ a then ψ a * ψ (a - wn) else 0 := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have haM : a ≤ M := by simp only [R_M, Finset.mem_range] at ha; omega
        split_ifs with h1 h2
        · have hto : ((a : ℤ) - (wn : ℤ)).toNat = a - wn := by omega
          rw [hto]
        · omega
        · omega
        · simp
      rw [hsplit]
      by_cases hwn : wn ≤ M
      · have hL : (∑ a ∈ R_M, if wn ≤ a then ψ a * ψ (a - wn) else 0) =
            ∑ k ∈ Finset.range (M + 1 - wn), ψ (k + wn) * ψ k := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun a _ ↦ a - wn) ?_ ?_ ?_ ?_
          · intro a ha
            simp only [R_M, Finset.mem_filter, Finset.mem_range] at ha ⊢
            omega
          · intro a₁ ha₁ a₂ ha₂ heq
            simp only [R_M, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
            omega
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨k + wn, ?_, by omega⟩
            simp only [R_M, Finset.mem_filter, Finset.mem_range]
            omega
          · intro a ha
            simp only [R_M, Finset.mem_filter, Finset.mem_range] at ha
            have : a - wn + wn = a := by omega
            rw [this]
        have hR : (∑ k ∈ Finset.range (M + 1 - wn), ψ k * maTruncFilter ψ M (k + wn)) =
            ∑ k ∈ R_M, ψ k * maTruncFilter ψ M (k + wn) := by
          refine Finset.sum_subset (Finset.range_mono (by omega : M + 1 - wn ≤ M + 1)) ?_
          intro k _ hnot
          simp only [Finset.mem_range] at hnot
          simp [maTruncFilter, show ¬ k + wn ≤ M by omega]
        have hR' : (∑ k ∈ Finset.range (M + 1 - wn), ψ k * maTruncFilter ψ M (k + wn)) =
            ∑ k ∈ Finset.range (M + 1 - wn), ψ (k + wn) * ψ k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [Finset.mem_range] at hk
          simp only [maTruncFilter, show k + wn ≤ M by omega, ↓reduceIte]
          ring
        rw [hL, ← hR', hR]
      · have hL : (∑ a ∈ R_M, if wn ≤ a then ψ a * ψ (a - wn) else 0) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have haM : a ≤ M := by simp only [R_M, Finset.mem_range] at ha; omega
          simp [show ¬ wn ≤ a by omega]
        have hR : (∑ k ∈ R_M, ψ k * maTruncFilter ψ M (k + wn)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [maTruncFilter, show ¬ k + wn ≤ M by omega]
        rw [hL, hR]
    have hside (w : ℤ) :
        (σSq * ∑ a ∈ R_M, ψ a *
          if 0 ≤ (a : ℤ) - w ∧ (a : ℤ) - w ≤ (M : ℤ) then ψ ((a : ℤ) - w).toNat else 0) = γM w := by
      rcases le_or_gt 0 w with hw | hw
      · have hnat : (w.natAbs : ℤ) = w := Int.natAbs_of_nonneg hw
        rw [← hnat]
        exact hside_nat w.natAbs
      · have hws := hWN.isWeaklyStationary_causalLinearProcess (summable_abs_maTruncFilter ψ M)
        have hγ : γM w = γM (-w) := (hws.autocovariance_neg w).symm
        rw [hγ]
        have hnat : ((-w).natAbs : ℤ) = -w := Int.natAbs_of_nonneg (by omega)
        have hrew : ∀ a : ℕ, (a : ℤ) - w = (a : ℤ) + ((-w).natAbs : ℤ) := fun a ↦ by omega
        simp_rw [hrew]
        rw [← hnat]
        generalize (-w).natAbs = wn
        dsimp only [γM, XM]
        rw [autocovariance_maTrunc_eq_sum hWN ψ M (wn : ℤ), Int.natAbs_natCast]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [maTruncFilter]
        split_ifs with h1 h2
        · congr 2
        · omega
        · omega
        · rfl
    rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hfactor a ha b hb]
    have hprod_sum :
        (∑ a ∈ R_M, ∑ b ∈ R_M,
          (σSq * (ψ a * if 0 ≤ (a : ℤ) - u ∧ (a : ℤ) - u ≤ (M : ℤ)
            then ψ ((a : ℤ) - u).toNat else 0)) *
          (σSq * (ψ b * if 0 ≤ (b : ℤ) - v ∧ (b : ℤ) - v ≤ (M : ℤ)
            then ψ ((b : ℤ) - v).toNat else 0))) =
        (σSq * ∑ a ∈ R_M, ψ a * if 0 ≤ (a : ℤ) - u ∧ (a : ℤ) - u ≤ (M : ℤ)
          then ψ ((a : ℤ) - u).toNat else 0) *
        (σSq * ∑ b ∈ R_M, ψ b * if 0 ≤ (b : ℤ) - v ∧ (b : ℤ) - v ≤ (M : ℤ)
          then ψ ((b : ℤ) - v).toNat else 0) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hprod_sum, hside u, hside v]
  have hpart2 :
      (∑ r ∈ S_r, ∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
        (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
          if r - (a : ℤ) = 0 - (c : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = (j : ℤ) - (d : ℤ)
          then 1 else 0) =
      ∑' r : ℤ, γM r * γM (r - (i : ℤ) + (j : ℤ)) := by
    have hterm : ∀ r : ℤ,
        (∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
          (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
            if r - (a : ℤ) = 0 - (c : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = (j : ℤ) - (d : ℤ)
            then 1 else 0) =
        γM r * γM (r + (i : ℤ) - (j : ℤ)) := by
      intro r
      have hcond : ∀ b d : ℕ,
          (r + (i : ℤ) - (b : ℤ) = (j : ℤ) - (d : ℤ)) ↔
            (r + (i : ℤ) - (j : ℤ) - (b : ℤ) = 0 - (d : ℤ)) := by
        intro b d
        generalize (i : ℤ) = iz
        generalize (j : ℤ) = jz
        omega
      simp_rw [hcond]
      exact hlag_prod r (r + (i : ℤ) - (j : ℤ))
    simp_rw [hterm]
    rw [tsum_eq_sum (s := S_r)]
    · refine Finset.sum_bij (fun r _ ↦ -r) (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ by omega)
        (fun b hb ↦ ⟨-b, ?_, by ring⟩) (fun r _ ↦ ?_)
      · simp only [S_r, Finset.mem_Icc] at hr ⊢; omega
      · simp only [S_r, Finset.mem_Icc] at hb ⊢; omega
      · dsimp only [γM, XM]
        have hws := hWN.isWeaklyStationary_causalLinearProcess (summable_abs_maTruncFilter ψ M)
        rw [← hws.autocovariance_neg r, ← hws.autocovariance_neg (r + (i : ℤ) - (j : ℤ))]
        congr 2; ring
    · intro r hr
      have hgt : (M : ℤ) < |r| := by
        simp only [S_r, Finset.mem_Icc] at hr
        rcases le_or_gt 0 r with hpos | hneg
        · rw [abs_of_nonneg hpos]; omega
        · rw [abs_of_neg hneg]; omega
      dsimp only [γM, XM]
      rw [autocovariance_maTrunc_eq_zero_of_lt hWN ψ M hgt, zero_mul]
  have hpart3 :
      (∑ r ∈ S_r, ∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
        (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
          if r - (a : ℤ) = (j : ℤ) - (d : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ)
          then 1 else 0) =
      ∑' r : ℤ, γM (r + (j : ℤ)) * γM (r - (i : ℤ)) := by
    have hterm : ∀ r : ℤ,
        (∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
          (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
            if r - (a : ℤ) = (j : ℤ) - (d : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ)
            then 1 else 0) =
        γM (r - (j : ℤ)) * γM (r + (i : ℤ)) := by
      intro r
      have hcomm :
          (∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
            (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
              if r - (a : ℤ) = (j : ℤ) - (d : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ)
              then 1 else 0) =
          (∑ a ∈ R_M, ∑ b ∈ R_M, ∑ c ∈ R_M, ∑ d ∈ R_M,
            (ψ a * ψ b * ψ c * ψ d) * σSq ^ 2 *
              if r - (j : ℤ) - (a : ℤ) = 0 - (c : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = 0 - (d : ℤ)
              then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have heq : (r - (a : ℤ) = (j : ℤ) - (d : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ)) ↔
            (r - (j : ℤ) - (a : ℤ) = 0 - (d : ℤ) ∧ r + (i : ℤ) - (b : ℤ) = 0 - (c : ℤ)) := by
          set iz : ℕ := i.val
          set jz : ℕ := j.val
          omega
        simp only [heq]; ring
      rw [hcomm, hlag_prod (r - (j : ℤ)) (r + (i : ℤ))]
    rw [tsum_eq_sum (s := S_r)]
    · simp_rw [hterm]
      refine Finset.sum_bij (fun r _ ↦ -r) (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ by omega)
        (fun b hb ↦ ⟨-b, ?_, by ring⟩) (fun r _ ↦ ?_)
      · simp only [S_r, Finset.mem_Icc] at hr ⊢; omega
      · simp only [S_r, Finset.mem_Icc] at hb ⊢; omega
      · dsimp only [γM, XM]
        have hws := hWN.isWeaklyStationary_causalLinearProcess (summable_abs_maTruncFilter ψ M)
        rw [← hws.autocovariance_neg (-r + (j : ℤ)), ← hws.autocovariance_neg (-r - (i : ℤ))]
        congr 2 <;> ring
    · intro r hr
      have hgt : (M : ℤ) < |r + (j : ℤ)| := by
        simp only [S_r, Finset.mem_Icc] at hr
        have hjK : (j : ℤ) ≤ (K : ℤ) := by omega
        rcases le_or_gt 0 (r + (j : ℤ)) with hpos | hneg
        · rw [abs_of_nonneg hpos]; omega
        · rw [abs_of_neg hneg]; omega
      dsimp only [γM, XM]
      rw [autocovariance_maTrunc_eq_zero_of_lt hWN ψ M hgt, zero_mul]
  rw [hpart1, hpart2, hpart3]
  dsimp only [γM, XM]
  have hs1 : Summable (fun r : ℤ ↦
      autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ r *
        autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (r - (i : ℤ) + (j : ℤ))) := by
    simpa [sub_eq_add_neg, add_assoc] using summable_mul_shift_int
      (summable_sq_autocovariance_causalLinearProcess hWN (summable_abs_maTruncFilter ψ M))
      0 (-(i : ℤ) + (j : ℤ))
  have hs2 : Summable (fun r : ℤ ↦
      autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (r + (j : ℤ)) *
        autocovariance (causalLinearProcess (maTruncFilter ψ M) Z) μ (r - (i : ℤ))) := by
    simpa [sub_eq_add_neg] using summable_mul_shift_int
      (summable_sq_autocovariance_causalLinearProcess hWN (summable_abs_maTruncFilter ψ M))
      (j : ℤ) (-(i : ℤ))
  rw [hs1.tsum_add hs2]
  ring

end TruncationAndBounds

end ProbabilityTheory
