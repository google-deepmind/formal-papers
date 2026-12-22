module

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic

/-!
# Multi-Level Monte Carlo Cost, Variance, and Giles Optimal Sample Allocation

This module develops computational cost, total variance, theoretical MSE, and Giles's optimal
sample allocation for Multi-Level Monte Carlo (MLMC) estimators:
- Total computational cost (`ProbabilityTheory.mlmcTotalCost`), total MLMC variance
  (`ProbabilityTheory.mlmcTotalVariance`), theoretical MLMC MSE
  (`ProbabilityTheory.mlmcTheoreticalMSE`), and tolerance acceptability
  (`ProbabilityTheory.IsAcceptableMLMCMSE`), together with bridges to
  `ProbabilityTheory.randomMLMCEstimator`.
- Giles continuous and discrete ceiling sample allocations
  (`ProbabilityTheory.mlmcOptimalSampleReal`, `ProbabilityTheory.mlmcOptimalSampleCount`),
  unweighted ratio-sum allocations (`ProbabilityTheory.mlmcRatioSampleReal`,
  `ProbabilityTheory.mlmcRatioSampleCount`), exact variance attainment, discrete ceiling bounds,
  global Cauchy--Schwarz cost optimality, and the non-unit-cost ratio-sum counterexample.

## Main declarations

- `ProbabilityTheory.mlmcTotalCost`, `ProbabilityTheory.mlmcTotalVariance`,
  `ProbabilityTheory.mlmcTheoreticalMSE`, `ProbabilityTheory.IsAcceptableMLMCMSE`,
  `ProbabilityTheory.mlmcOptimalSampleReal`, `ProbabilityTheory.mlmcOptimalSampleCount`,
  `ProbabilityTheory.mlmcRatioSampleReal`, `ProbabilityTheory.mlmcRatioSampleCount`,
  `ProbabilityTheory.mlmcTotalVariance_mlmcOptimalSampleReal_eq`,
  `ProbabilityTheory.mlmcTotalCost_mlmcOptimalSampleReal_eq`,
  `ProbabilityTheory.mlmcTotalVariance_mlmcOptimalSampleCount_le`,
  `ProbabilityTheory.mlmcTotalCost_mlmcOptimalSampleCount_le`,
  `ProbabilityTheory.sq_sum_sqrt_mul_le_mlmcTotalVariance_mul_mlmcTotalCost`,
  `ProbabilityTheory.mlmcTotalCost_mlmcOptimalSampleReal_le`

## References

* Daniel Schaden, Elisabeth Ullmann, *Asymptotic Analysis of Multilevel Best Linear Unbiased
  Estimators*, arXiv:2012.03658 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

section CostVarianceAndGilesAllocation

open Finset MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The total computational cost $\mathcal{C}_L(n, C) = \sum_{\ell=0}^{L-1} n_\ell C_\ell$. -/
noncomputable def mlmcTotalCost (L : ℕ) (n C : ℕ → ℝ) : ℝ :=
  ∑ ℓ ∈ range L, n ℓ * C ℓ

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcTotalCost`. -/
@[simp, grind =]
lemma mlmcTotalCost_apply (L : ℕ) (n C : ℕ → ℝ) :
    mlmcTotalCost L n C = ∑ ℓ ∈ range L, n ℓ * C ℓ := rfl

/-- The total MLMC variance functional
$\mathcal{V}_L(n, V) = \sum_{\ell=0}^{L-1} V_\ell / n_\ell$. -/
noncomputable def mlmcTotalVariance (L : ℕ) (n V : ℕ → ℝ) : ℝ :=
  ∑ ℓ ∈ range L, V ℓ / n ℓ

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcTotalVariance`. -/
@[simp, grind =]
lemma mlmcTotalVariance_apply (L : ℕ) (n V : ℕ → ℝ) :
    mlmcTotalVariance L n V = ∑ ℓ ∈ range L, V ℓ / n ℓ := rfl

/-- The theoretical MLMC MSE functional
$\mathrm{MSE}^{\mathrm{ML}}_L(n, V, B) = \mathcal{V}_L(n, V) + B^2$. -/
noncomputable def mlmcTheoreticalMSE (L : ℕ) (n V : ℕ → ℝ) (B : ℝ) : ℝ :=
  mlmcTotalVariance L n V + B ^ 2

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcTheoreticalMSE`. -/
@[simp, grind =]
lemma mlmcTheoreticalMSE_apply (L : ℕ) (n V : ℕ → ℝ) (B : ℝ) :
    mlmcTheoreticalMSE L n V B = mlmcTotalVariance L n V + B ^ 2 := rfl

/-- Predicate stating that an integer sample allocation $N : \mathbb{N} \to \mathbb{N}$ achieves
$\varepsilon$-acceptable theoretical MLMC MSE:
$\mathrm{MSE}^{\mathrm{ML}}_L(N, V, B) < \varepsilon$. -/
def IsAcceptableMLMCMSE (L : ℕ) (N : ℕ → ℕ) (V : ℕ → ℝ) (B ε : ℝ) : Prop :=
  mlmcTheoreticalMSE L (fun ℓ ↦ (N ℓ : ℝ)) V B < ε

/-- Definitional characterization of `ProbabilityTheory.IsAcceptableMLMCMSE` via
`ProbabilityTheory.mlmcTheoreticalMSE`. -/
lemma isAcceptableMLMCMSE_def (L : ℕ) (N : ℕ → ℕ) (V : ℕ → ℝ) (B ε : ℝ) :
    IsAcceptableMLMCMSE L N V B ε ↔ mlmcTheoreticalMSE L (fun ℓ ↦ (N ℓ : ℝ)) V B < ε := Iff.rfl

/-- Expanded sum characterization of `ProbabilityTheory.IsAcceptableMLMCMSE`. -/
@[simp, grind =]
lemma isAcceptableMLMCMSE_iff (L : ℕ) (N : ℕ → ℕ) (V : ℕ → ℝ) (B ε : ℝ) :
    IsAcceptableMLMCMSE L N V B ε ↔ (∑ ℓ ∈ range L, V ℓ / (N ℓ : ℝ)) + B ^ 2 < ε := Iff.rfl

/-- Under pairwise independent $L^2(\mu)$ level samples with variances $V_\ell$, the variance of
`ProbabilityTheory.randomMLMCEstimator` equals `ProbabilityTheory.mlmcTotalVariance`. -/
theorem variance_randomMLMCEstimator_eq_mlmcTotalVariance
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ}
    (hN : ∀ ℓ < L, 0 < N ℓ)
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hvar : ∀ ℓ < L, ∀ n < N ℓ, variance (Y ℓ n) μ = V ℓ) :
    variance (randomMLMCEstimator L N Y) μ = mlmcTotalVariance L (fun ℓ ↦ (N ℓ : ℝ)) V := by
  rw [variance_randomMLMCEstimator_eq hN hmem hindep hvar, mlmcTotalVariance_apply]

/-- Bundled theoretical-MSE form of the measure-theoretic MLMC Mean Squared Error identity. -/
theorem meanSquaredError_randomMLMCEstimator_eq_mlmcTheoreticalMSE [IsProbabilityMeasure μ]
    {L : ℕ} {N : ℕ → ℕ} {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {V : ℕ → ℝ}
    (hL : 1 ≤ L) (hN : ∀ ℓ < L, 0 < N ℓ)
    (hintQHat : ∀ ℓ < L, Integrable (qHat ℓ) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ < L, ∀ n < N ℓ, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ < L, ∀ n < N ℓ, variance (Y ℓ n) μ = V ℓ) :
    meanSquaredError (randomMLMCEstimator L N Y) (∫ ω, Q ω ∂μ) μ =
      mlmcTheoreticalMSE L (fun ℓ ↦ (N ℓ : ℝ)) V (∫ ω, (qHat (L - 1) ω - Q ω) ∂μ) := by
  rw [meanSquaredError_randomMLMCEstimator_eq hL hN hintQHat hintQ hmem hindep hmean hvar,
    mlmcTheoreticalMSE_apply, mlmcTotalVariance_apply]

/-- The continuous Giles optimal sample allocation at level $\ell$:
$n_\ell^*(L, \varepsilon, V, C) = \frac{2}{\varepsilon}\sqrt{V_\ell / C_\ell}
\sum_{k=0}^{L-1} \sqrt{V_k C_k}$. -/
noncomputable def mlmcOptimalSampleReal (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (2 / ε) * Real.sqrt (V ℓ / C ℓ) * ∑ k ∈ range L, Real.sqrt (V k * C k)

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcOptimalSampleReal`. -/
@[simp, grind =]
lemma mlmcOptimalSampleReal_apply (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) :
    mlmcOptimalSampleReal L ε V C ℓ =
      (2 / ε) * Real.sqrt (V ℓ / C ℓ) * ∑ k ∈ range L, Real.sqrt (V k * C k) := rfl

/-- The discrete ceiling Giles optimal sample count
$N_{\ell,\mathrm{opt}}(L, \varepsilon, V, C) = \lceil n_\ell^*(L, \varepsilon, V, C) \rceil_+$. -/
noncomputable def mlmcOptimalSampleCount (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) : ℕ :=
  ⌈mlmcOptimalSampleReal L ε V C ℓ⌉₊

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcOptimalSampleCount`. -/
@[simp, grind =]
lemma mlmcOptimalSampleCount_apply (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) :
    mlmcOptimalSampleCount L ε V C ℓ = ⌈mlmcOptimalSampleReal L ε V C ℓ⌉₊ := rfl

/-- The unweighted ratio-sum continuous sample allocation
$n_{\ell,\mathrm{ratio}}^*(L, \varepsilon, V, C) =
\frac{2}{\varepsilon}\sqrt{V_\ell / C_\ell} \sum_{k=0}^{L-1} \sqrt{V_k / C_k}$. -/
noncomputable def mlmcRatioSampleReal (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (2 / ε) * Real.sqrt (V ℓ / C ℓ) * ∑ k ∈ range L, Real.sqrt (V k / C k)

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcRatioSampleReal`. -/
@[simp, grind =]
lemma mlmcRatioSampleReal_apply (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) :
    mlmcRatioSampleReal L ε V C ℓ =
      (2 / ε) * Real.sqrt (V ℓ / C ℓ) * ∑ k ∈ range L, Real.sqrt (V k / C k) := rfl

/-- The discrete integer ceiling of the unweighted ratio-sum sample allocation
$N_{\ell,\mathrm{ratio}}(L, \varepsilon, V, C) =
\lceil n_{\ell,\mathrm{ratio}}^*(L, \varepsilon, V, C) \rceil_+$. -/
noncomputable def mlmcRatioSampleCount (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) : ℕ :=
  ⌈mlmcRatioSampleReal L ε V C ℓ⌉₊

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcRatioSampleCount`. -/
@[simp, grind =]
lemma mlmcRatioSampleCount_apply (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) :
    mlmcRatioSampleCount L ε V C ℓ = ⌈mlmcRatioSampleReal L ε V C ℓ⌉₊ := rfl

/-- Tolerance splitting for `ProbabilityTheory.mlmcTheoreticalMSE`: if total variance and squared
bias are each strictly below $\varepsilon / 2$, then theoretical MSE is strictly below
$\varepsilon$. -/
theorem mlmcTheoreticalMSE_lt_of_half_lt {L : ℕ} {n V : ℕ → ℝ} {B ε : ℝ}
    (hvar : mlmcTotalVariance L n V < ε / 2) (hbias : B ^ 2 < ε / 2) :
    mlmcTheoreticalMSE L n V B < ε := by
  rw [mlmcTheoreticalMSE_apply]; linarith

/-- Tolerance splitting for `ProbabilityTheory.IsAcceptableMLMCMSE`: if
$\mathcal{V}_L(N, V) < \varepsilon / 2$ and $B^2 < \varepsilon / 2$, then $N$ achieves
$\varepsilon$-acceptable MLMC MSE. -/
theorem isAcceptableMLMCMSE_of_half_lt {L : ℕ} {N : ℕ → ℕ} {V : ℕ → ℝ} {B ε : ℝ}
    (hvar : mlmcTotalVariance L (fun ℓ ↦ (N ℓ : ℝ)) V < ε / 2) (hbias : B ^ 2 < ε / 2) :
    IsAcceptableMLMCMSE L N V B ε :=
  mlmcTheoreticalMSE_lt_of_half_lt hvar hbias

/-- Positive witness for `ProbabilityTheory.IsAcceptableMLMCMSE` on $L = 2$ with $V_\ell = 1$,
$B = 1 / 2$, and $\varepsilon = 1$, achieved by $N_\ell = 4$. -/
theorem exists_isAcceptableMLMCMSE :
    ∃ N : ℕ → ℕ, IsAcceptableMLMCMSE 2 N (fun _ ↦ 1) (1 / 2) 1 := by
  refine ⟨fun _ ↦ 4, ?_⟩
  rw [isAcceptableMLMCMSE_iff, sum_range_succ, sum_range_one]; norm_num

/-- Negative non-tautology witness for `ProbabilityTheory.IsAcceptableMLMCMSE` on $L = 2$ with
$V_\ell = 1$, $B = 1 / 2$, and $\varepsilon = 1$, violated by $N_\ell = 2$. -/
theorem exists_not_isAcceptableMLMCMSE :
    ∃ N : ℕ → ℕ, ¬ IsAcceptableMLMCMSE 2 N (fun _ ↦ 1) (1 / 2) 1 := by
  refine ⟨fun _ ↦ 2, ?_⟩
  rw [isAcceptableMLMCMSE_iff, sum_range_succ, sum_range_one]; norm_num

/-- Nonnegativity of `ProbabilityTheory.mlmcTotalCost` for nonnegative sample sizes and costs. -/
theorem mlmcTotalCost_nonneg {L : ℕ} {n C : ℕ → ℝ}
    (hn : ∀ ℓ < L, 0 ≤ n ℓ) (hC : ∀ ℓ < L, 0 ≤ C ℓ) :
    0 ≤ mlmcTotalCost L n C := by
  rw [mlmcTotalCost_apply]
  exact sum_nonneg fun ℓ hℓ ↦ mul_nonneg (hn ℓ (mem_range.mp hℓ)) (hC ℓ (mem_range.mp hℓ))

/-- Nonnegativity of `ProbabilityTheory.mlmcTotalVariance` for nonnegative sample sizes and
variances. -/
theorem mlmcTotalVariance_nonneg {L : ℕ} {n V : ℕ → ℝ}
    (hn : ∀ ℓ < L, 0 ≤ n ℓ) (hV : ∀ ℓ < L, 0 ≤ V ℓ) :
    0 ≤ mlmcTotalVariance L n V := by
  rw [mlmcTotalVariance_apply]
  exact sum_nonneg fun ℓ hℓ ↦ div_nonneg (hV ℓ (mem_range.mp hℓ)) (hn ℓ (mem_range.mp hℓ))

private lemma sum_sqrt_mul_pos {L : ℕ} (hL : 1 ≤ L) {V C : ℕ → ℝ}
    (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) :
    0 < ∑ k ∈ range L, Real.sqrt (V k * C k) := by
  refine sum_pos (fun k hk ↦ ?_) (nonempty_range_iff.mpr (by omega))
  rw [mem_range] at hk
  exact Real.sqrt_pos.mpr (mul_pos (hV k hk) (hC k hk))

/-- Nonnegativity of `ProbabilityTheory.mlmcOptimalSampleReal` for $\varepsilon \ge 0$. -/
theorem mlmcOptimalSampleReal_nonneg (L : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (V C : ℕ → ℝ) (ℓ : ℕ) :
    0 ≤ mlmcOptimalSampleReal L ε V C ℓ := by
  rw [mlmcOptimalSampleReal_apply]
  refine mul_nonneg (mul_nonneg (div_nonneg zero_le_two hε) (Real.sqrt_nonneg _)) ?_
  exact sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Strict positivity of `ProbabilityTheory.mlmcOptimalSampleReal` when $L \ge 1$,
$\varepsilon > 0$, and $V_k > 0, C_k > 0$ for all $0 \le k < L$. -/
theorem mlmcOptimalSampleReal_pos {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) {ℓ : ℕ} (hℓ : ℓ < L) :
    0 < mlmcOptimalSampleReal L ε V C ℓ := by
  rw [mlmcOptimalSampleReal_apply]
  have h1 : 0 < 2 / ε := div_pos zero_lt_two hε
  have h2 : 0 < Real.sqrt (V ℓ / C ℓ) := Real.sqrt_pos.mpr (div_pos (hV ℓ hℓ) (hC ℓ hℓ))
  exact mul_pos (mul_pos h1 h2) (sum_sqrt_mul_pos hL hV hC)

/-- Exact variance attainment of the continuous Giles optimal sample allocation: for $L \ge 1$,
$\varepsilon > 0$, and $V_\ell > 0, C_\ell > 0$ ($0 \le \ell < L$),
$\mathcal{V}_L(n^*(L, \varepsilon, V, C), V) = \varepsilon / 2$. -/
theorem mlmcTotalVariance_mlmcOptimalSampleReal_eq {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 < V ℓ) (hC : ∀ ℓ < L, 0 < C ℓ) :
    mlmcTotalVariance L (mlmcOptimalSampleReal L ε V C) V = ε / 2 := by
  rw [mlmcTotalVariance_apply]
  have hS_ne : ∑ k ∈ range L, Real.sqrt (V k * C k) ≠ 0 := (sum_sqrt_mul_pos hL hV hC).ne'
  have h_term : ∀ ℓ ∈ range L,
      V ℓ / mlmcOptimalSampleReal L ε V C ℓ =
        (ε / 2 / ∑ k ∈ range L, Real.sqrt (V k * C k)) * Real.sqrt (V ℓ * C ℓ) := by
    intro ℓ hℓ
    rw [mem_range] at hℓ
    have hVℓ : 0 < V ℓ := hV ℓ hℓ
    have hCℓ : 0 < C ℓ := hC ℓ hℓ
    have h_opt_ne : mlmcOptimalSampleReal L ε V C ℓ ≠ 0 :=
      (mlmcOptimalSampleReal_pos hL hε hV hC hℓ).ne'
    have h_prod : Real.sqrt (V ℓ / C ℓ) * Real.sqrt (V ℓ * C ℓ) = V ℓ := by
      rw [← Real.sqrt_mul (div_nonneg hVℓ.le hCℓ.le)]
      have h_eq : V ℓ / C ℓ * (V ℓ * C ℓ) = (V ℓ) ^ 2 := by field_simp [hCℓ.ne']
      rw [h_eq, Real.sqrt_sq hVℓ.le]
    rw [div_eq_iff h_opt_ne, mlmcOptimalSampleReal_apply]
    calc V ℓ
        = Real.sqrt (V ℓ / C ℓ) * Real.sqrt (V ℓ * C ℓ) := h_prod.symm
      _ = (ε / 2 / ∑ k ∈ range L, Real.sqrt (V k * C k)) * Real.sqrt (V ℓ * C ℓ) *
            (2 / ε * Real.sqrt (V ℓ / C ℓ) * ∑ k ∈ range L, Real.sqrt (V k * C k)) := by
        have hε_ne : ε ≠ 0 := hε.ne'
        field_simp [hε_ne, hS_ne]
  rw [sum_congr rfl h_term, ← mul_sum]
  exact div_mul_cancel₀ (ε / 2) hS_ne

/-- Closed-form total computational cost of the continuous Giles optimal sample allocation when
$V_\ell \ge 0$ and $C_\ell \ge 0$ for $0 \le \ell < L$:
$\mathcal{C}_L(n^*(L, \varepsilon, V, C), C) =
\frac{2}{\varepsilon}(\sum_{\ell=0}^{L-1} \sqrt{V_\ell C_\ell})^2$. -/
theorem mlmcTotalCost_mlmcOptimalSampleReal_eq {L : ℕ} (ε : ℝ) {V C : ℕ → ℝ}
    (hV : ∀ ℓ < L, 0 ≤ V ℓ) (hC : ∀ ℓ < L, 0 ≤ C ℓ) :
    mlmcTotalCost L (mlmcOptimalSampleReal L ε V C) C =
      (2 / ε) * (∑ ℓ ∈ range L, Real.sqrt (V ℓ * C ℓ)) ^ 2 := by
  rw [mlmcTotalCost_apply]
  have h_term : ∀ ℓ ∈ range L,
      mlmcOptimalSampleReal L ε V C ℓ * C ℓ =
        (2 / ε * ∑ k ∈ range L, Real.sqrt (V k * C k)) * Real.sqrt (V ℓ * C ℓ) := by
    intro ℓ hℓ
    rw [mem_range] at hℓ
    have hVℓ : 0 ≤ V ℓ := hV ℓ hℓ
    have h_sqrt : Real.sqrt (V ℓ / C ℓ) * C ℓ = Real.sqrt (V ℓ * C ℓ) := by
      rcases eq_or_lt_of_le (hC ℓ hℓ) with hC0 | hCℓ
      · rw [← hC0, mul_zero, mul_zero, Real.sqrt_zero]
      · calc Real.sqrt (V ℓ / C ℓ) * C ℓ
            = Real.sqrt (V ℓ / C ℓ) * Real.sqrt ((C ℓ) ^ 2) := by rw [Real.sqrt_sq hCℓ.le]
          _ = Real.sqrt (V ℓ / C ℓ * (C ℓ) ^ 2) := by
            rw [← Real.sqrt_mul (div_nonneg hVℓ hCℓ.le)]
          _ = Real.sqrt (V ℓ * C ℓ) := by congr 1; field_simp [hCℓ.ne']
    rw [mlmcOptimalSampleReal_apply]
    calc 2 / ε * Real.sqrt (V ℓ / C ℓ) * (∑ k ∈ range L, Real.sqrt (V k * C k)) * C ℓ
        = 2 / ε * (∑ k ∈ range L, Real.sqrt (V k * C k)) *
            (Real.sqrt (V ℓ / C ℓ) * C ℓ) := by ring
      _ = 2 / ε * (∑ k ∈ range L, Real.sqrt (V k * C k)) * Real.sqrt (V ℓ * C ℓ) := by
        rw [h_sqrt]
  rw [sum_congr rfl h_term, ← mul_sum]
  ring

/-- Strict positivity $N_{\ell,\mathrm{opt}}(L, \varepsilon, V, C) \ge 1$ for $0 \le \ell < L$ when
$L \ge 1$, $\varepsilon > 0$, and $V_k > 0, C_k > 0$. -/
theorem mlmcOptimalSampleCount_pos {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ k < L, 0 < V k) (hC : ∀ k < L, 0 < C k) {ℓ : ℕ} (hℓ : ℓ < L) :
    1 ≤ mlmcOptimalSampleCount L ε V C ℓ :=
  Nat.ceil_pos.mpr (mlmcOptimalSampleReal_pos hL hε hV hC hℓ)

/-- Lower bound $n_\ell^*(L, \varepsilon, V, C) \le N_{\ell,\mathrm{opt}}(L, \varepsilon, V, C)$. -/
theorem mlmcOptimalSampleReal_le_mlmcOptimalSampleCount (L : ℕ) (ε : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) :
    mlmcOptimalSampleReal L ε V C ℓ ≤ (mlmcOptimalSampleCount L ε V C ℓ : ℝ) :=
  Nat.le_ceil _

/-- Upper bound $N_{\ell,\mathrm{opt}}(L, \varepsilon, V, C) \le n_\ell^*(L, \varepsilon, V, C) + 1$
when $\varepsilon \ge 0$. -/
theorem mlmcOptimalSampleCount_le_add_one (L : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (V C : ℕ → ℝ) (ℓ : ℕ) :
    (mlmcOptimalSampleCount L ε V C ℓ : ℝ) ≤ mlmcOptimalSampleReal L ε V C ℓ + 1 :=
  (Nat.ceil_lt_add_one (mlmcOptimalSampleReal_nonneg L hε V C ℓ)).le

/-- Discrete ceiling variance bound: for $L \ge 1$, $\varepsilon > 0$, and $V_\ell > 0, C_\ell > 0$,
$\mathcal{V}_L(N_{\mathrm{opt}}(L, \varepsilon, V, C), V) \le \varepsilon / 2$. -/
theorem mlmcTotalVariance_mlmcOptimalSampleCount_le {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 < V ℓ) (hC : ∀ ℓ < L, 0 < C ℓ) :
    mlmcTotalVariance L (fun ℓ ↦ (mlmcOptimalSampleCount L ε V C ℓ : ℝ)) V ≤ ε / 2 := by
  rw [← mlmcTotalVariance_mlmcOptimalSampleReal_eq hL hε hV hC, mlmcTotalVariance_apply,
    mlmcTotalVariance_apply]
  refine sum_le_sum fun ℓ hℓ ↦ ?_
  rw [mem_range] at hℓ
  exact div_le_div_of_nonneg_left (hV ℓ hℓ).le
    (mlmcOptimalSampleReal_pos hL hε hV hC hℓ)
    (mlmcOptimalSampleReal_le_mlmcOptimalSampleCount L ε V C ℓ)

/-- Discrete ceiling total cost upper bound: for $\varepsilon \ge 0$ and
$V_\ell \ge 0, C_\ell \ge 0$,
$\mathcal{C}_L(N_{\mathrm{opt}}(L, \varepsilon, V, C), C) \le
\frac{2}{\varepsilon}(\sum_{\ell=0}^{L-1} \sqrt{V_\ell C_\ell})^2 + \sum_{\ell=0}^{L-1} C_\ell$. -/
theorem mlmcTotalCost_mlmcOptimalSampleCount_le {L : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 ≤ V ℓ) (hC : ∀ ℓ < L, 0 ≤ C ℓ) :
    mlmcTotalCost L (fun ℓ ↦ (mlmcOptimalSampleCount L ε V C ℓ : ℝ)) C ≤
      (2 / ε) * (∑ ℓ ∈ range L, Real.sqrt (V ℓ * C ℓ)) ^ 2 + ∑ ℓ ∈ range L, C ℓ := by
  rw [← mlmcTotalCost_mlmcOptimalSampleReal_eq ε hV hC, mlmcTotalCost_apply, mlmcTotalCost_apply,
    ← sum_add_distrib]
  refine sum_le_sum fun ℓ hℓ ↦ ?_
  rw [mem_range] at hℓ
  calc (mlmcOptimalSampleCount L ε V C ℓ : ℝ) * C ℓ
      ≤ (mlmcOptimalSampleReal L ε V C ℓ + 1) * C ℓ :=
        mul_le_mul_of_nonneg_right (mlmcOptimalSampleCount_le_add_one L hε V C ℓ) (hC ℓ hℓ)
    _ = mlmcOptimalSampleReal L ε V C ℓ * C ℓ + C ℓ := by ring

/-- Acceptability of the discrete Giles allocation `ProbabilityTheory.mlmcOptimalSampleCount` when
$B^2 < \varepsilon / 2$. -/
theorem isAcceptableMLMCMSE_mlmcOptimalSampleCount_of_bias_sq_lt
    {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 < V ℓ) (hC : ∀ ℓ < L, 0 < C ℓ)
    {B : ℝ} (hbias : B ^ 2 < ε / 2) :
    IsAcceptableMLMCMSE L (mlmcOptimalSampleCount L ε V C) V B ε := by
  rw [isAcceptableMLMCMSE_iff, ← mlmcTotalVariance_apply]
  have hvar := mlmcTotalVariance_mlmcOptimalSampleCount_le hL hε hV hC
  linarith

/-- End-to-end probability-space MSE bound $\le \varepsilon$ for
`ProbabilityTheory.randomMLMCEstimator` under `ProbabilityTheory.mlmcOptimalSampleCount` when
$(\int_\Omega (\widehat{Q}_{L-1} - Q)\,\mathrm{d}\mu)^2 \le \varepsilon / 2$. -/
theorem meanSquaredError_randomMLMCEstimator_mlmcOptimalSampleCount_le [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 < V ℓ) (hC : ∀ ℓ < L, 0 < C ℓ)
    {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ}
    (hintQHat : ∀ ℓ < L, Integrable (qHat ℓ) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ ℓ < L, ∀ n < mlmcOptimalSampleCount L ε V C ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (mlmcOptimalSampleCount L ε V C ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ < L, ∀ n < mlmcOptimalSampleCount L ε V C ℓ,
      ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ < L, ∀ n < mlmcOptimalSampleCount L ε V C ℓ, variance (Y ℓ n) μ = V ℓ)
    (hbias : (∫ ω, (qHat (L - 1) ω - Q ω) ∂μ) ^ 2 ≤ ε / 2) :
    meanSquaredError (randomMLMCEstimator L (mlmcOptimalSampleCount L ε V C) Y)
      (∫ ω, Q ω ∂μ) μ ≤ ε := by
  have hN : ∀ ℓ < L, 0 < mlmcOptimalSampleCount L ε V C ℓ :=
    fun ℓ hℓ ↦ mlmcOptimalSampleCount_pos hL hε hV hC hℓ
  rw [meanSquaredError_randomMLMCEstimator_eq hL hN hintQHat hintQ hmem hindep hmean hvar,
    ← mlmcTotalVariance_apply]
  have hvar_le := mlmcTotalVariance_mlmcOptimalSampleCount_le hL hε hV hC
  linarith

/-- Cauchy--Schwarz lower bound on the variance--cost product: for $V_\ell \ge 0$, $C_\ell \ge 0$,
and $n_\ell > 0$ ($0 \le \ell < L$),
$(\sum_{\ell=0}^{L-1} \sqrt{V_\ell C_\ell})^2 \le \mathcal{V}_L(n, V)\,\mathcal{C}_L(n, C)$. -/
theorem sq_sum_sqrt_mul_le_mlmcTotalVariance_mul_mlmcTotalCost {L : ℕ} {n V C : ℕ → ℝ}
    (hV : ∀ ℓ < L, 0 ≤ V ℓ) (hC : ∀ ℓ < L, 0 ≤ C ℓ) (hn : ∀ ℓ < L, 0 < n ℓ) :
    (∑ ℓ ∈ range L, Real.sqrt (V ℓ * C ℓ)) ^ 2 ≤
      mlmcTotalVariance L n V * mlmcTotalCost L n C := by
  rw [mlmcTotalVariance_apply, mlmcTotalCost_apply]
  have h_cs := sum_mul_sq_le_sq_mul_sq (range L)
    (fun ℓ ↦ Real.sqrt (V ℓ / n ℓ)) (fun ℓ ↦ Real.sqrt (n ℓ * C ℓ))
  have h_lhs : ∑ ℓ ∈ range L, Real.sqrt (V ℓ / n ℓ) * Real.sqrt (n ℓ * C ℓ) =
      ∑ ℓ ∈ range L, Real.sqrt (V ℓ * C ℓ) := by
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_range] at hℓ
    have hnℓ : 0 < n ℓ := hn ℓ hℓ
    rw [← Real.sqrt_mul (div_nonneg (hV ℓ hℓ) hnℓ.le)]
    congr 1; field_simp [hnℓ.ne']
  have h_rhs1 : ∑ ℓ ∈ range L, Real.sqrt (V ℓ / n ℓ) ^ 2 = ∑ ℓ ∈ range L, V ℓ / n ℓ := by
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_range] at hℓ
    exact Real.sq_sqrt (div_nonneg (hV ℓ hℓ) (hn ℓ hℓ).le)
  have h_rhs2 : ∑ ℓ ∈ range L, Real.sqrt (n ℓ * C ℓ) ^ 2 = ∑ ℓ ∈ range L, n ℓ * C ℓ := by
    refine sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [mem_range] at hℓ
    exact Real.sq_sqrt (mul_nonneg (hn ℓ hℓ).le (hC ℓ hℓ))
  rw [h_lhs, h_rhs1, h_rhs2] at h_cs
  exact h_cs

/-- Global cost optimality of the continuous Giles sample allocation: for any positive allocation
$n_\ell > 0$ ($0 \le \ell < L$) with $\mathcal{V}_L(n, V) \le \varepsilon / 2$ ($\varepsilon > 0$),
$\mathcal{C}_L(n^*(L, \varepsilon, V, C), C) \le \mathcal{C}_L(n, C)$. -/
theorem mlmcTotalCost_mlmcOptimalSampleReal_le {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {n V C : ℕ → ℝ} (hV : ∀ ℓ < L, 0 ≤ V ℓ) (hC : ∀ ℓ < L, 0 ≤ C ℓ) (hn : ∀ ℓ < L, 0 < n ℓ)
    (hvar : mlmcTotalVariance L n V ≤ ε / 2) :
    mlmcTotalCost L (mlmcOptimalSampleReal L ε V C) C ≤ mlmcTotalCost L n C := by
  rw [mlmcTotalCost_mlmcOptimalSampleReal_eq ε hV hC]
  have h_cs := sq_sum_sqrt_mul_le_mlmcTotalVariance_mul_mlmcTotalCost hV hC hn
  have h_cost_nonneg : 0 ≤ mlmcTotalCost L n C :=
    mlmcTotalCost_nonneg (fun ℓ hℓ ↦ (hn ℓ hℓ).le) hC
  have h_prod : mlmcTotalVariance L n V * mlmcTotalCost L n C ≤ (ε / 2) * mlmcTotalCost L n C :=
    mul_le_mul_of_nonneg_right hvar h_cost_nonneg
  have h_comb : (∑ ℓ ∈ range L, Real.sqrt (V ℓ * C ℓ)) ^ 2 ≤ (ε / 2) * mlmcTotalCost L n C :=
    h_cs.trans h_prod
  have h2ε : 0 ≤ 2 / ε := div_nonneg zero_le_two hε.le
  calc (2 / ε) * (∑ ℓ ∈ range L, Real.sqrt (V ℓ * C ℓ)) ^ 2
      ≤ (2 / ε) * ((ε / 2) * mlmcTotalCost L n C) := mul_le_mul_of_nonneg_left h_comb h2ε
    _ = mlmcTotalCost L n C := by field_simp [hε.ne']

/-- Unit-cost coincidence: when $C_k = 1$ for all $0 \le k < L$,
`ProbabilityTheory.mlmcRatioSampleReal` coincides with `ProbabilityTheory.mlmcOptimalSampleReal`. -/
theorem mlmcRatioSampleReal_eq_mlmcOptimalSampleReal_of_unit_cost {L : ℕ} (ε : ℝ) (V : ℕ → ℝ)
    {C : ℕ → ℝ} (hC : ∀ k < L, C k = 1) (ℓ : ℕ) :
    mlmcRatioSampleReal L ε V C ℓ = mlmcOptimalSampleReal L ε V C ℓ := by
  simp only [mlmcRatioSampleReal_apply, mlmcOptimalSampleReal_apply]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [hC k hk, div_one, mul_one]

/-- Unit-cost coincidence for the discrete ceiling sample counts: when $C_k = 1$ for $0 \le k < L$,
`ProbabilityTheory.mlmcRatioSampleCount` coincides with
`ProbabilityTheory.mlmcOptimalSampleCount`. -/
theorem mlmcRatioSampleCount_eq_mlmcOptimalSampleCount_of_unit_cost {L : ℕ} (ε : ℝ) (V : ℕ → ℝ)
    {C : ℕ → ℝ} (hC : ∀ k < L, C k = 1) (ℓ : ℕ) :
    mlmcRatioSampleCount L ε V C ℓ = mlmcOptimalSampleCount L ε V C ℓ := by
  rw [mlmcRatioSampleCount_apply, mlmcOptimalSampleCount_apply,
    mlmcRatioSampleReal_eq_mlmcOptimalSampleReal_of_unit_cost ε V hC ℓ]

/-- Exact evaluation of the non-unit-cost ratio-sum counterexample: at $L = 1$, $\varepsilon = 2$,
$V_0 = 1$, and $C_0 = 4$, the unweighted ratio-sum allocation yields total variance equal to $4$. -/
theorem mlmcTotalVariance_mlmcRatioSampleReal_counterexample_eq :
    mlmcTotalVariance 1 (mlmcRatioSampleReal 1 2 (fun _ ↦ 1) (fun _ ↦ 4)) (fun _ ↦ 1) = 4 := by
  simp only [mlmcTotalVariance_apply, mlmcRatioSampleReal_apply, sum_range_one]
  have h14 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  rw [h14, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Non-unit-cost counterexample for the unweighted ratio-sum allocation: at $L = 1$,
$\varepsilon = 2$, $V_0 = 1$, and $C_0 = 4$, the unweighted ratio-sum allocation yields total
variance $4 > 1 = \varepsilon / 2$. -/
theorem mlmcTotalVariance_mlmcRatioSampleReal_gt_half_eps_counterexample :
    (2 : ℝ) / 2 <
      mlmcTotalVariance 1 (mlmcRatioSampleReal 1 2 (fun _ ↦ 1) (fun _ ↦ 4)) (fun _ ↦ 1) := by
  rw [mlmcTotalVariance_mlmcRatioSampleReal_counterexample_eq]
  norm_num

end ProbabilityTheory

end CostVarianceAndGilesAllocation
