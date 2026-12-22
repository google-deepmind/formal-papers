module

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Multi-Level Quasi-Monte Carlo Estimators, Hölder Allocation, and KSSSU Complexity

This module develops Multi-Level Quasi-Monte Carlo (MLQMC) estimators with `R ≥ 1` independent
randomizations and general Randomized Quasi-Monte Carlo (RQMC) variance decay exponent `λ > 1`,
together with Hölder-optimal sample allocations, the Kuo–Scheichl–Schwab–Sloan–Ullmann (KSSSU
2017) three-regime asymptotic complexity theorem, its sharpness counterexample under the weaker
Monte Carlo exponent condition, level-0 retention criteria, and $L^2$ control-variate variance lower
bounds:

1. **MLQMC estimator, cost, variance, and MSE**: `QMC.mlqmcEstimate`, `QMC.mlqmcTotalCost`,
   `QMC.mlqmcTotalCostReal`, `QMC.mlqmcLambdaVariance`, `QMC.IsValidAcceptableMLQMCMSE`
   (strengthening `QMC.IsAcceptableMLQMCMSE` with non-degeneracy), and the probability-space
   Mean Squared Error bound `QMC.meanSquaredError_mlqmcEstimate_le`.
2. **Hölder-optimal sample allocation**: `QMC.mlqmcHolderSum`, `QMC.mlqmcOptimalSampleReal`,
   `QMC.mlqmcOptimalSampleCount`, exact variance attainment
   (`QMC.mlqmcLambdaVariance_mlqmcOptimalSampleReal_eq`), closed-form continuous work
   (`QMC.mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq`), ceiling bounds
   (`QMC.mlqmcLambdaVariance_mlqmcOptimalSampleCount_le`,
   `QMC.mlqmcTotalCost_mlqmcOptimalSampleCount_le`), and global Hölder cost optimality
   (`QMC.mlqmcTotalCostReal_mlqmcOptimalSampleReal_le`).
3. **KSSSU 3-regime asymptotic complexity & sharpness**: `QMC.IsMLQMCAssumptions` with the sharp
   exponent condition `α ≥ (1 / 2) * min β (λ * χ)`, the three asymptotic complexity bounds
   (`QMC.mlqmcTotalCost_optimal_bound_of_mul_lt`,
   `QMC.mlqmcTotalCost_optimal_bound_of_eq_mul`,
   `QMC.mlqmcTotalCost_optimal_bound_of_lt_mul`), and the sharpness counterexample
   `QMC.exists_mlqmc_discrete_cost_exceeds_under_weak_alpha` showing that replacing
   `min β (λ * χ)` by `min β χ` violates the `O(tol ^ (-2 / λ))` rate.
4. **Level-0 retention & $L^2$ control-variate lower bound**: `QMC.mlmcRetainLevelZero_mlqmc_iff`,
   its optimal-work equivalence `QMC.mlmcRetainLevelZero_mlqmc_cost_iff`, a control-variate
   retention-flip witness, and `QMC.sqrt_variance_sub_ge_sub_sqrt_variance`.

## Main declarations

- `QMC.mlqmcEstimate`, `QMC.mlqmcTotalCost`, `QMC.mlqmcTotalCostReal`,
  `QMC.mlqmcLambdaVariance`, `QMC.IsValidAcceptableMLQMCMSE`, `QMC.IsAcceptableMLQMCMSE`,
  `QMC.meanSquaredError_mlqmcEstimate_le`
- `QMC.mlqmcHolderSum`, `QMC.mlqmcOptimalSampleReal`, `QMC.mlqmcOptimalSampleCount`,
  `QMC.mlqmcOptimalSampleReal_pos`, `QMC.mlqmcOptimalSampleCount_pos`,
  `QMC.mlqmcLambdaVariance_mlqmcOptimalSampleReal_eq`,
  `QMC.mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq`,
  `QMC.mlqmcLambdaVariance_mlqmcOptimalSampleCount_le`,
  `QMC.mlqmcTotalCost_mlqmcOptimalSampleCount_le`,
  `QMC.mlqmcTotalCostReal_mlqmcOptimalSampleReal_le`
- `QMC.IsMLQMCAssumptions`, `QMC.mlqmcTotalCost_optimal_bound_of_mul_lt`,
  `QMC.mlqmcTotalCost_optimal_bound_of_eq_mul`, `QMC.mlqmcTotalCost_optimal_bound_of_lt_mul`,
  `QMC.exists_mlqmc_discrete_cost_exceeds_under_weak_alpha`
- `QMC.mlmcRetainLevelZero_mlqmc_iff`, `QMC.mlmcRetainLevelZero_mlqmc_cost_iff`,
  `QMC.sqrt_variance_sub_ge_sub_sqrt_variance`

## References

* Joakim Beck, Yang Liu, Erik von Schwerin, Raúl Tempone, *Goal-Oriented Adaptive Finite Element
  Multilevel Quasi-Monte Carlo*, arXiv:2508.02925 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section MLQMCEstimatorAndVariance

open Finset MeasureTheory ProbabilityTheory

namespace QMC

/-- The $K$-level MLQMC estimator averaged over $R$ independent randomizations at each level:
$\widehat{Q}^{\mathrm{MLQMC}}_{K, R}(I) = \sum_{k=0}^{K-1} R^{-1} \sum_{r=0}^{R-1} I_{k, r}$. -/
noncomputable def mlqmcEstimate (K R : ℕ) (I : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range K, (R : ℝ)⁻¹ * ∑ r ∈ range R, I k r

/-- Definitional expansion of `QMC.mlqmcEstimate`. -/
lemma mlqmcEstimate_def (K R : ℕ) (I : ℕ → ℕ → ℝ) :
    mlqmcEstimate K R I = ∑ k ∈ range K, (R : ℝ)⁻¹ * ∑ r ∈ range R, I k r := rfl

/-- Definitional evaluation formula for `QMC.mlqmcEstimate`. -/
lemma mlqmcEstimate_apply (K R : ℕ) (I : ℕ → ℕ → ℝ) :
    mlqmcEstimate K R I = ∑ k ∈ range K, (R : ℝ)⁻¹ * ∑ r ∈ range R, I k r := rfl

/-- Bridge expressing `QMC.mlqmcEstimate` as the level sum of empirical means
`ProbabilityTheory.mcSampleMean`. -/
theorem mlqmcEstimate_eq_sum_mcSampleMean (K R : ℕ) (I : ℕ → ℕ → ℝ) :
    mlqmcEstimate K R I = ∑ k ∈ range K, mcSampleMean R (I k) := rfl

/-- Evaluating `QMC.mlqmcEstimate` with `K = 0` levels yields `0`. -/
@[simp]
lemma mlqmcEstimate_zero_left (R : ℕ) (I : ℕ → ℕ → ℝ) : mlqmcEstimate 0 R I = 0 := by
  simp [mlqmcEstimate_apply]

/-- Evaluating `QMC.mlqmcEstimate` with `R = 0` randomizations yields `0`. -/
lemma mlqmcEstimate_zero_right (K : ℕ) (I : ℕ → ℕ → ℝ) : mlqmcEstimate K 0 I = 0 := by
  simp [mlqmcEstimate_apply]

/-- Total computational cost of a discrete MLQMC allocation $N : \mathbb{N} \to \mathbb{N}$
with $R$ randomizations and level costs $C : \mathbb{N} \to \mathbb{R}$:
$W(K, R, N, C) = R \sum_{k=0}^{K-1} N_k C_k$. -/
noncomputable def mlqmcTotalCost (K R : ℕ) (N : ℕ → ℕ) (C : ℕ → ℝ) : ℝ :=
  (R : ℝ) * ∑ k ∈ range K, (N k : ℝ) * C k

/-- Definitional expansion of `QMC.mlqmcTotalCost`. -/
lemma mlqmcTotalCost_def (K R : ℕ) (N : ℕ → ℕ) (C : ℕ → ℝ) :
    mlqmcTotalCost K R N C = (R : ℝ) * ∑ k ∈ range K, (N k : ℝ) * C k := rfl

/-- Definitional evaluation formula for `QMC.mlqmcTotalCost`. -/
@[simp, grind =]
lemma mlqmcTotalCost_apply (K R : ℕ) (N : ℕ → ℕ) (C : ℕ → ℝ) :
    mlqmcTotalCost K R N C = (R : ℝ) * ∑ k ∈ range K, (N k : ℝ) * C k := rfl

/-- Total computational cost of a continuous real MLQMC allocation $n : \mathbb{N} \to \mathbb{R}$
with $R$ randomizations and level costs $C : \mathbb{N} \to \mathbb{R}$:
$W_{\mathbb{R}}(K, R, n, C) = R \sum_{k=0}^{K-1} n_k C_k$. -/
noncomputable def mlqmcTotalCostReal (K R : ℕ) (n C : ℕ → ℝ) : ℝ :=
  (R : ℝ) * ∑ k ∈ range K, n k * C k

/-- Definitional expansion of `QMC.mlqmcTotalCostReal`. -/
lemma mlqmcTotalCostReal_def (K R : ℕ) (n C : ℕ → ℝ) :
    mlqmcTotalCostReal K R n C = (R : ℝ) * ∑ k ∈ range K, n k * C k := rfl

/-- Definitional evaluation formula for `QMC.mlqmcTotalCostReal`. -/
@[simp, grind =]
lemma mlqmcTotalCostReal_apply (K R : ℕ) (n C : ℕ → ℝ) :
    mlqmcTotalCostReal K R n C = (R : ℝ) * ∑ k ∈ range K, n k * C k := rfl

/-- Bridge identifying `QMC.mlqmcTotalCost` with `QMC.mlqmcTotalCostReal` on coerced counts. -/
theorem mlqmcTotalCost_eq_mlqmcTotalCostReal (K R : ℕ) (N : ℕ → ℕ) (C : ℕ → ℝ) :
    mlqmcTotalCost K R N C = mlqmcTotalCostReal K R (fun k ↦ (N k : ℝ)) C := rfl

/-- Nonnegativity of `QMC.mlqmcTotalCostReal` for nonnegative continuous allocations and costs. -/
theorem mlqmcTotalCostReal_nonneg {K : ℕ} (R : ℕ) {n C : ℕ → ℝ}
    (hn : ∀ k < K, 0 ≤ n k) (hC : ∀ k < K, 0 ≤ C k) :
    0 ≤ mlqmcTotalCostReal K R n C := by
  rw [mlqmcTotalCostReal_apply]
  exact mul_nonneg (Nat.cast_nonneg R)
    (sum_nonneg fun k hk ↦ mul_nonneg (hn k (mem_range.mp hk)) (hC k (mem_range.mp hk)))

/-- Nonnegativity of `QMC.mlqmcTotalCost` for nonnegative level costs. -/
theorem mlqmcTotalCost_nonneg {K : ℕ} (R : ℕ) (N : ℕ → ℕ) {C : ℕ → ℝ}
    (hC : ∀ k < K, 0 ≤ C k) :
    0 ≤ mlqmcTotalCost K R N C :=
  mlqmcTotalCostReal_nonneg R (fun k _ ↦ Nat.cast_nonneg (N k)) hC

/-- The MLQMC variance bound functional with RQMC convergence exponent $\lambda$:
$\mathcal{V}_{K, R, \lambda}(n, V) = R^{-1} \sum_{k=0}^{K-1} V_k / n_k^\lambda$. -/
noncomputable def mlqmcLambdaVariance (K R : ℕ) (lam : ℝ) (n V : ℕ → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ k ∈ range K, V k / (n k) ^ lam

/-- Definitional expansion of `QMC.mlqmcLambdaVariance`. -/
lemma mlqmcLambdaVariance_def (K R : ℕ) (lam : ℝ) (n V : ℕ → ℝ) :
    mlqmcLambdaVariance K R lam n V = (R : ℝ)⁻¹ * ∑ k ∈ range K, V k / (n k) ^ lam := rfl

/-- Definitional evaluation formula for `QMC.mlqmcLambdaVariance`. -/
@[simp, grind =]
lemma mlqmcLambdaVariance_apply (K R : ℕ) (lam : ℝ) (n V : ℕ → ℝ) :
    mlqmcLambdaVariance K R lam n V = (R : ℝ)⁻¹ * ∑ k ∈ range K, V k / (n k) ^ lam := rfl

/-- Nonnegativity of `QMC.mlqmcLambdaVariance` for nonnegative sample allocations and variances. -/
theorem mlqmcLambdaVariance_nonneg {K : ℕ} (R : ℕ) (lam : ℝ) {n V : ℕ → ℝ}
    (hn : ∀ k < K, 0 ≤ n k) (hV : ∀ k < K, 0 ≤ V k) :
    0 ≤ mlqmcLambdaVariance K R lam n V := by
  rw [mlqmcLambdaVariance_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R))
    (sum_nonneg fun k hk ↦ div_nonneg (hV k (mem_range.mp hk))
      (Real.rpow_nonneg (hn k (mem_range.mp hk)) lam))

/-- Predicate stating that an integer sample allocation $N : \mathbb{N} \to \mathbb{N}$ achieves
$\varepsilon$-acceptable MLQMC MSE with bias $B$:
$\mathcal{V}_{K, R, \lambda}(N, V) + B^2 < \varepsilon$. -/
def IsAcceptableMLQMCMSE (K R : ℕ) (lam : ℝ) (N : ℕ → ℕ) (V : ℕ → ℝ) (B eps : ℝ) : Prop :=
  mlqmcLambdaVariance K R lam (fun k ↦ (N k : ℝ)) V + B ^ 2 < eps

/-- Definitional characterization of `QMC.IsAcceptableMLQMCMSE`. -/
lemma isAcceptableMLQMCMSE_def (K R : ℕ) (lam : ℝ) (N : ℕ → ℕ) (V : ℕ → ℝ) (B eps : ℝ) :
    IsAcceptableMLQMCMSE K R lam N V B eps ↔
      mlqmcLambdaVariance K R lam (fun k ↦ (N k : ℝ)) V + B ^ 2 < eps := Iff.rfl

/-- Expanded sum characterization of `QMC.IsAcceptableMLQMCMSE`. -/
@[simp, grind =]
lemma isAcceptableMLQMCMSE_iff (K R : ℕ) (lam : ℝ) (N : ℕ → ℕ) (V : ℕ → ℝ) (B eps : ℝ) :
    IsAcceptableMLQMCMSE K R lam N V B eps ↔
      (R : ℝ)⁻¹ * (∑ k ∈ range K, V k / (N k : ℝ) ^ lam) + B ^ 2 < eps := Iff.rfl

/-- Tolerance splitting for `QMC.IsAcceptableMLQMCMSE`: if the variance bound and squared bias are
each strictly below $\varepsilon / 2$, then $N$ achieves $\varepsilon$-acceptable MLQMC MSE. -/
theorem isAcceptableMLQMCMSE_of_half_lt {K R : ℕ} {lam : ℝ} {N : ℕ → ℕ} {V : ℕ → ℝ} {B eps : ℝ}
    (hvar : mlqmcLambdaVariance K R lam (fun k ↦ (N k : ℝ)) V < eps / 2)
    (hbias : B ^ 2 < eps / 2) :
    IsAcceptableMLQMCMSE K R lam N V B eps := by
  rw [isAcceptableMLQMCMSE_def]; linarith

/-- Positive witness for `QMC.IsAcceptableMLQMCMSE` on $K = 2$, $R = 2$, $\lambda = 2$,
$V_k = 1$, $B = 1 / 2$, and $\varepsilon = 1$, achieved by $N_k = 2$. -/
theorem exists_isAcceptableMLQMCMSE :
    ∃ N : ℕ → ℕ, IsAcceptableMLQMCMSE 2 2 2 N (fun _ ↦ 1) (1 / 2) 1 := by
  refine ⟨fun _ ↦ 2, ?_⟩
  rw [isAcceptableMLQMCMSE_iff, sum_range_succ, sum_range_one]; norm_num

/-- Negative non-tautology witness for `QMC.IsAcceptableMLQMCMSE` on $K = 2$, $R = 2$,
$\lambda = 2$, $V_k = 1$, $B = 1 / 2$, and $\varepsilon = 1$, violated by $N_k = 1$. -/
theorem exists_not_isAcceptableMLQMCMSE :
    ∃ N : ℕ → ℕ, ¬ IsAcceptableMLQMCMSE 2 2 2 N (fun _ ↦ 1) (1 / 2) 1 := by
  refine ⟨fun _ ↦ 1, ?_⟩
  rw [isAcceptableMLQMCMSE_iff, sum_range_succ, sum_range_one]; norm_num

private lemma mlqmcEstimate_eq_sum_product {Ω : Type*} (K R : ℕ) (I : ℕ → ℕ → Ω → ℝ) :
    (fun ω ↦ mlqmcEstimate K R (fun k r ↦ I k r ω)) =
      ∑ p ∈ range K ×ˢ range R, ((R : ℝ)⁻¹ • I p.1 p.2) := by
  ext ω
  simp [mlqmcEstimate_apply, sum_product, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- $L^p(P)$ closure of `QMC.mlqmcEstimate` for integrable/$L^p$ randomized level estimates. -/
theorem memLp_mlqmcEstimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K R : ℕ} {I : ℕ → ℕ → Ω → ℝ} {p : ENNReal}
    (hmem : ∀ k < K, ∀ r < R, MemLp (I k r) p P) :
    MemLp (fun ω ↦ mlqmcEstimate K R (fun k r ↦ I k r ω)) p P := by
  rw [mlqmcEstimate_eq_sum_product]
  refine memLp_finsetSum' _ fun q hq ↦ ?_
  rw [mem_product, mem_range, mem_range] at hq
  exact (hmem q.1 hq.1 q.2 hq.2).const_smul _

/-- Bochner integrability of `QMC.mlqmcEstimate`. -/
theorem integrable_mlqmcEstimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K R : ℕ} {I : ℕ → ℕ → Ω → ℝ}
    (hint : ∀ k < K, ∀ r < R, Integrable (I k r) P) :
    Integrable (fun ω ↦ mlqmcEstimate K R (fun k r ↦ I k r ω)) P := by
  rw [mlqmcEstimate_eq_sum_product]
  refine integrable_finsetSum' _ fun q hq ↦ ?_
  rw [mem_product, mem_range, mem_range] at hq
  exact (hint q.1 hq.1 q.2 hq.2).smul _

/-- Expectation telescoping identity for `QMC.mlqmcEstimate` when each randomized level estimator
has expectation equal to $\int_\Omega \Delta_k \widehat{Q}\,\mathrm{d}P$. -/
theorem integral_mlqmcEstimate_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    {I : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ}
    (hintQHat : ∀ k < K, Integrable (qHat k) P)
    (hintI : ∀ k < K, ∀ r < R, Integrable (I k r) P)
    (hmean : ∀ k < K, ∀ r < R, ∫ ω, I k r ω ∂P = ∫ ω, mlmcLevelDiff qHat k ω ∂P) :
    ∫ ω, mlqmcEstimate K R (fun k r ↦ I k r ω) ∂P = ∫ ω, qHat (K - 1) ω ∂P := by
  simp only [mlqmcEstimate_apply]
  rw [integral_finsetSum, integral_sum_mlmcLevelDiff_eq hK hintQHat]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [integral_const_mul, integral_finsetSum]
    · have h_inner : ∑ r ∈ range R, ∫ ω, I k r ω ∂P =
          ∑ _r ∈ range R, ∫ ω, mlmcLevelDiff qHat k ω ∂P :=
        sum_congr rfl fun r hr ↦ hmean k hk r (mem_range.mp hr)
      rw [h_inner, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hR0]
    · intro r hr; exact hintI k hk r (mem_range.mp hr)
  · intro k hk
    rw [mem_range] at hk
    exact (integrable_finsetSum _ fun r hr ↦ hintI k hk r (mem_range.mp hr)).const_mul _

/-- Variance upper bound for `QMC.mlqmcEstimate` under pairwise independent $L^2(P)$ randomized
level estimators satisfying $\mathrm{Var}_P(I_{k, r}) \le V_k / N_k^\lambda$. -/
theorem variance_mlqmcEstimate_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K R : ℕ} (hR : 1 ≤ R) {I : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ} {N : ℕ → ℕ} {lam : ℝ}
    (hmem : ∀ k < K, ∀ r < R, MemLp (I k r) 2 P)
    (hindep : (↑(range K ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
      (fun p q ↦ IndepFun (I p.1 p.2) (I q.1 q.2) P))
    (hvar : ∀ k < K, ∀ r < R, variance (I k r) P ≤ V k / (N k : ℝ) ^ lam) :
    variance (fun ω ↦ mlqmcEstimate K R (fun k r ↦ I k r ω)) P ≤
      mlqmcLambdaVariance K R lam (fun k ↦ (N k : ℝ)) V := by
  rw [mlqmcEstimate_eq_sum_product, IndepFun.variance_sum]
  · rw [sum_product, mlqmcLambdaVariance_apply, mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    rw [mem_range] at hk
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h_le : ∑ r ∈ range R, variance ((R : ℝ)⁻¹ • I k r) P ≤
        ∑ _r ∈ range R, ((R : ℝ)⁻¹) ^ 2 * (V k / (N k : ℝ) ^ lam) := by
      refine sum_le_sum fun r hr ↦ ?_
      rw [variance_smul]
      exact mul_le_mul_of_nonneg_left (hvar k hk r (mem_range.mp hr)) (sq_nonneg _)
    refine h_le.trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp [hR0]
  · intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    exact (hmem p.1 hp.1 p.2 hp.2).const_smul _
  · intro p hp q hq hpq
    exact (hindep hp hq hpq).comp (measurable_const_smul (R : ℝ)⁻¹)
      (measurable_const_smul (R : ℝ)⁻¹)

/-- Probability-space Mean Squared Error bound for `QMC.mlqmcEstimate`: under pairwise
independent $L^2(P)$ randomized level estimates across $\{0, \dots, K - 1\} \times
\{0, \dots, R - 1\}$ with unbiased level-difference expectations and variances
$\mathrm{Var}_P(I_{k, r}) \le V_k / N_k^\lambda$,
$\mathrm{MSE}(\widehat{Q}^{\mathrm{MLQMC}}_{K, R}(I), \mathbb{E}_P[Q]; P) \le
\mathcal{V}_{K, R, \lambda}(N, V) + (\mathbb{E}_P[\widehat{Q}_{K-1} - Q])^2$. -/
theorem meanSquaredError_mlqmcEstimate_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    {I : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {V : ℕ → ℝ} {N : ℕ → ℕ} {lam : ℝ}
    (hintQHat : ∀ k < K, Integrable (qHat k) P) (hintQ : Integrable Q P)
    (hmem : ∀ k < K, ∀ r < R, MemLp (I k r) 2 P)
    (hindep : (↑(range K ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
      (fun p q ↦ IndepFun (I p.1 p.2) (I q.1 q.2) P))
    (hmean : ∀ k < K, ∀ r < R,
      ∫ ω, I k r ω ∂P = ∫ ω, mlmcLevelDiff qHat k ω ∂P)
    (hvar : ∀ k < K, ∀ r < R, variance (I k r) P ≤ V k / (N k : ℝ) ^ lam) :
    meanSquaredError (fun ω ↦ mlqmcEstimate K R (fun k r ↦ I k r ω)) (∫ ω, Q ω ∂P) P ≤
      mlqmcLambdaVariance K R lam (fun k ↦ (N k : ℝ)) V +
        (∫ ω, (qHat (K - 1) ω - Q ω) ∂P) ^ 2 := by
  have hintI : ∀ k < K, ∀ r < R, Integrable (I k r) P :=
    fun k hk r hr ↦ (hmem k hk r hr).integrable one_le_two
  have hmem_est := memLp_mlqmcEstimate (p := 2) hmem
  have hint_est : Integrable (fun ω ↦ mlqmcEstimate K R (fun k r ↦ I k r ω)) P :=
    integrable_mlqmcEstimate hintI
  rw [meanSquaredError_integral_eq_variance_add_integral_sub_sq hmem_est hintQ]
  have h_bias : ∫ ω, ((fun ω ↦ mlqmcEstimate K R (fun k r ↦ I k r ω)) ω - Q ω) ∂P =
      ∫ ω, (qHat (K - 1) ω - Q ω) ∂P := by
    rw [integral_sub hint_est hintQ, integral_mlqmcEstimate_eq hK hR hintQHat hintI hmean,
      ← integral_sub (hintQHat (K - 1) (by omega)) hintQ]
  rw [h_bias]
  exact add_le_add_left (variance_mlqmcEstimate_le hR hmem hindep hvar) _

end QMC

end MLQMCEstimatorAndVariance

section HolderOptimalAllocation

open Finset MeasureTheory ProbabilityTheory

namespace QMC

/-- The Hölder-weighted level sum for MLQMC optimal sample allocation:
$S_{K, \lambda}(V, C) = \sum_{k=0}^{K-1} V_k^{1 / (\lambda + 1)} C_k^{\lambda / (\lambda + 1)}$. -/
noncomputable def mlqmcHolderSum (K : ℕ) (lam : ℝ) (V C : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range K, (V k) ^ (1 / (lam + 1)) * (C k) ^ (lam / (lam + 1))

/-- Definitional expansion of `QMC.mlqmcHolderSum`. -/
lemma mlqmcHolderSum_def (K : ℕ) (lam : ℝ) (V C : ℕ → ℝ) :
    mlqmcHolderSum K lam V C =
      ∑ k ∈ range K, (V k) ^ (1 / (lam + 1)) * (C k) ^ (lam / (lam + 1)) := rfl

/-- Definitional evaluation formula for `QMC.mlqmcHolderSum`. -/
@[simp, grind =]
lemma mlqmcHolderSum_apply (K : ℕ) (lam : ℝ) (V C : ℕ → ℝ) :
    mlqmcHolderSum K lam V C =
      ∑ k ∈ range K, (V k) ^ (1 / (lam + 1)) * (C k) ^ (lam / (lam + 1)) := rfl

/-- Nonnegativity of `QMC.mlqmcHolderSum` for nonnegative level variances and costs. -/
theorem mlqmcHolderSum_nonneg {K : ℕ} (lam : ℝ) {V C : ℕ → ℝ}
    (hV : ∀ k < K, 0 ≤ V k) (hC : ∀ k < K, 0 ≤ C k) :
    0 ≤ mlqmcHolderSum K lam V C := by
  rw [mlqmcHolderSum_apply]
  exact sum_nonneg fun k hk ↦ mul_nonneg (Real.rpow_nonneg (hV k (mem_range.mp hk)) _)
    (Real.rpow_nonneg (hC k (mem_range.mp hk)) _)

/-- Strict positivity of `QMC.mlqmcHolderSum` when $K \ge 1$ and $V_k, C_k > 0$. -/
theorem mlqmcHolderSum_pos {K : ℕ} (hK : 1 ≤ K) (lam : ℝ) {V C : ℕ → ℝ}
    (hV : ∀ k < K, 0 < V k) (hC : ∀ k < K, 0 < C k) :
    0 < mlqmcHolderSum K lam V C := by
  rw [mlqmcHolderSum_apply]
  refine sum_pos (fun k hk ↦ ?_) (nonempty_range_iff.mpr (by omega))
  exact mul_pos (Real.rpow_pos_of_pos (hV k (mem_range.mp hk)) _)
    (Real.rpow_pos_of_pos (hC k (mem_range.mp hk)) _)

/-- The continuous Hölder-optimal MLQMC sample allocation at level $k$:
$n_k^*(K, R, \varepsilon, \lambda, V, C) =
\left(\frac{2\,S_{K, \lambda}(V, C)}{R\,\varepsilon}\right)^{1/\lambda}
\left(\frac{V_k}{C_k}\right)^{1/(\lambda + 1)}$. -/
noncomputable def mlqmcOptimalSampleReal (K R : ℕ) (eps lam : ℝ) (V C : ℕ → ℝ) (k : ℕ) : ℝ :=
  (2 * mlqmcHolderSum K lam V C / ((R : ℝ) * eps)) ^ (1 / lam) *
    (V k / C k) ^ (1 / (lam + 1))

/-- Definitional expansion of `QMC.mlqmcOptimalSampleReal`. -/
lemma mlqmcOptimalSampleReal_def (K R : ℕ) (eps lam : ℝ) (V C : ℕ → ℝ) (k : ℕ) :
    mlqmcOptimalSampleReal K R eps lam V C k =
      (2 * mlqmcHolderSum K lam V C / ((R : ℝ) * eps)) ^ (1 / lam) *
        (V k / C k) ^ (1 / (lam + 1)) := rfl

/-- Definitional evaluation formula for `QMC.mlqmcOptimalSampleReal`. -/
@[simp, grind =]
lemma mlqmcOptimalSampleReal_apply (K R : ℕ) (eps lam : ℝ) (V C : ℕ → ℝ) (k : ℕ) :
    mlqmcOptimalSampleReal K R eps lam V C k =
      (2 * mlqmcHolderSum K lam V C / ((R : ℝ) * eps)) ^ (1 / lam) *
        (V k / C k) ^ (1 / (lam + 1)) := rfl

/-- The discrete ceiling Hölder-optimal MLQMC sample count at level $k$:
$N_{k, \mathrm{opt}}(K, R, \varepsilon, \lambda, V, C) =
\lceil n_k^*(K, R, \varepsilon, \lambda, V, C) \rceil_+$. -/
noncomputable def mlqmcOptimalSampleCount (K R : ℕ) (eps lam : ℝ) (V C : ℕ → ℝ) (k : ℕ) : ℕ :=
  ⌈mlqmcOptimalSampleReal K R eps lam V C k⌉₊

/-- Definitional expansion of `QMC.mlqmcOptimalSampleCount`. -/
lemma mlqmcOptimalSampleCount_def (K R : ℕ) (eps lam : ℝ) (V C : ℕ → ℝ) (k : ℕ) :
    mlqmcOptimalSampleCount K R eps lam V C k =
      ⌈mlqmcOptimalSampleReal K R eps lam V C k⌉₊ := rfl

/-- Definitional evaluation formula for `QMC.mlqmcOptimalSampleCount`. -/
@[simp, grind =]
lemma mlqmcOptimalSampleCount_apply (K R : ℕ) (eps lam : ℝ) (V C : ℕ → ℝ) (k : ℕ) :
    mlqmcOptimalSampleCount K R eps lam V C k =
      ⌈mlqmcOptimalSampleReal K R eps lam V C k⌉₊ := rfl

/-- Nonnegativity of `QMC.mlqmcOptimalSampleReal` for nonnegative tolerance, variances, and
costs. -/
theorem mlqmcOptimalSampleReal_nonneg {K : ℕ} (R : ℕ) {eps : ℝ} (heps : 0 ≤ eps) (lam : ℝ)
    {V C : ℕ → ℝ} (hV : ∀ j < K, 0 ≤ V j) (hC : ∀ j < K, 0 ≤ C j) {k : ℕ}
    (hVk : 0 ≤ V k) (hCk : 0 ≤ C k) :
    0 ≤ mlqmcOptimalSampleReal K R eps lam V C k := by
  rw [mlqmcOptimalSampleReal_apply]
  have hS : 0 ≤ mlqmcHolderSum K lam V C := mlqmcHolderSum_nonneg lam hV hC
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_two hS)
    (mul_nonneg (Nat.cast_nonneg R) heps)) _) (Real.rpow_nonneg (div_nonneg hVk hCk) _)

/-- Strict positivity of `QMC.mlqmcOptimalSampleReal` when $K \ge 1$, $R \ge 1$, $\varepsilon > 0$,
and $V_j, C_j > 0$ for all $0 \le j < K$. -/
theorem mlqmcOptimalSampleReal_pos {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) {eps : ℝ} (heps : 0 < eps)
    (lam : ℝ) {V C : ℕ → ℝ} (hV : ∀ j < K, 0 < V j) (hC : ∀ j < K, 0 < C j)
    {k : ℕ} (hk : k < K) :
    0 < mlqmcOptimalSampleReal K R eps lam V C k := by
  rw [mlqmcOptimalSampleReal_apply]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS : 0 < mlqmcHolderSum K lam V C := mlqmcHolderSum_pos hK lam hV hC
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos zero_lt_two hS) (mul_pos hR_pos heps)) _)
    (Real.rpow_pos_of_pos (div_pos (hV k hk) (hC k hk)) _)

/-- Strict positivity $N_{k, \mathrm{opt}}(K, R, \varepsilon, \lambda, V, C) \ge 1$ when $K \ge 1$,
$R \ge 1$, $\varepsilon > 0$, and $V_j, C_j > 0$ for all $0 \le j < K$. -/
theorem mlqmcOptimalSampleCount_pos {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) {eps : ℝ} (heps : 0 < eps)
    (lam : ℝ) {V C : ℕ → ℝ} (hV : ∀ j < K, 0 < V j) (hC : ∀ j < K, 0 < C j)
    {k : ℕ} (hk : k < K) :
    1 ≤ mlqmcOptimalSampleCount K R eps lam V C k :=
  Nat.ceil_pos.mpr (mlqmcOptimalSampleReal_pos hK hR heps lam hV hC hk)

/-- Lower bound $n_k^* \le N_{k, \mathrm{opt}}$. -/
theorem mlqmcOptimalSampleReal_le_mlqmcOptimalSampleCount (K R : ℕ) (eps lam : ℝ)
    (V C : ℕ → ℝ) (k : ℕ) :
    mlqmcOptimalSampleReal K R eps lam V C k ≤
      (mlqmcOptimalSampleCount K R eps lam V C k : ℝ) :=
  Nat.le_ceil _

/-- Upper bound $N_{k, \mathrm{opt}} \le n_k^* + 1$ for nonnegative tolerance, variances, and
costs. -/
theorem mlqmcOptimalSampleCount_le_add_one {K : ℕ} (R : ℕ) {eps : ℝ} (heps : 0 ≤ eps) (lam : ℝ)
    {V C : ℕ → ℝ} (hV : ∀ j < K, 0 ≤ V j) (hC : ∀ j < K, 0 ≤ C j) {k : ℕ}
    (hVk : 0 ≤ V k) (hCk : 0 ≤ C k) :
    (mlqmcOptimalSampleCount K R eps lam V C k : ℝ) ≤
      mlqmcOptimalSampleReal K R eps lam V C k + 1 :=
  (Nat.ceil_lt_add_one (mlqmcOptimalSampleReal_nonneg R heps lam hV hC hVk hCk)).le

private lemma mul_inv_rpow_eq_rpow_sub {x y : ℝ} (hx : 0 < x) :
    x * (x⁻¹) ^ y = x ^ (1 - y) := by
  rw [← Real.rpow_neg_one x, ← Real.rpow_mul hx.le]
  conv_lhs => lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  congr 1; ring

/-- Exact variance attainment of the continuous Hölder-optimal MLQMC allocation: for $K \ge 1$,
$R \ge 1$, $\varepsilon > 0$, $\lambda > 0$, and $V_k, C_k > 0$ ($0 \le k < K$),
$\mathcal{V}_{K, R, \lambda}(n^*(K, R, \varepsilon, \lambda, V, C), V) = \varepsilon / 2$. -/
theorem mlqmcLambdaVariance_mlqmcOptimalSampleReal_eq {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam) {V C : ℕ → ℝ}
    (hV : ∀ k < K, 0 < V k) (hC : ∀ k < K, 0 < C k) :
    mlqmcLambdaVariance K R lam (mlqmcOptimalSampleReal K R eps lam V C) V = eps / 2 := by
  rw [mlqmcLambdaVariance_apply]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : 0 < mlqmcHolderSum K lam V C := mlqmcHolderSum_pos hK lam hV hC
  let M : ℝ := 2 * mlqmcHolderSum K lam V C / ((R : ℝ) * eps)
  have hM_pos : 0 < M := div_pos (mul_pos zero_lt_two hS_pos) (mul_pos hR_pos heps)
  have hlam1_ne : lam + 1 ≠ 0 := by linarith
  have h_term : ∀ k ∈ range K,
      V k / (mlqmcOptimalSampleReal K R eps lam V C k) ^ lam =
        M⁻¹ * (V k ^ (1 / (lam + 1)) * C k ^ (lam / (lam + 1))) := by
    intro k hk
    rw [mem_range] at hk
    have hVk : 0 < V k := hV k hk
    have hCk : 0 < C k := hC k hk
    have hVC_nonneg : 0 ≤ V k / C k := div_nonneg hVk.le hCk.le
    have h_pow : (mlqmcOptimalSampleReal K R eps lam V C k) ^ lam =
        M * V k ^ (lam / (lam + 1)) / C k ^ (lam / (lam + 1)) := by
      rw [mlqmcOptimalSampleReal_apply]
      change (M ^ (1 / lam) * (V k / C k) ^ (1 / (lam + 1))) ^ lam = _
      rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg hVC_nonneg _),
        ← Real.rpow_mul hM_pos.le, one_div_mul_cancel hlam.ne', Real.rpow_one,
        ← Real.rpow_mul hVC_nonneg, Real.div_rpow hVk.le hCk.le]
      rw [show 1 / (lam + 1) * lam = lam / (lam + 1) by ring, mul_div_assoc']
    have h_vsplit : V k / V k ^ (lam / (lam + 1)) = V k ^ (1 / (lam + 1)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (V k)]
      rw [← Real.rpow_sub hVk]
      congr 1; field_simp [hlam1_ne]; ring
    rw [h_pow]
    have h1 : V k ^ (lam / (lam + 1)) ≠ 0 := (Real.rpow_pos_of_pos hVk _).ne'
    have h2 : C k ^ (lam / (lam + 1)) ≠ 0 := (Real.rpow_pos_of_pos hCk _).ne'
    calc V k / (M * V k ^ (lam / (lam + 1)) / C k ^ (lam / (lam + 1)))
        = M⁻¹ * (V k / V k ^ (lam / (lam + 1))) * C k ^ (lam / (lam + 1)) := by
          field_simp [hM_pos.ne', h1, h2]
      _ = M⁻¹ * (V k ^ (1 / (lam + 1)) * C k ^ (lam / (lam + 1))) := by
          rw [h_vsplit, mul_assoc]
  rw [sum_congr rfl h_term, ← mul_sum, ← mlqmcHolderSum_apply]
  change (R : ℝ)⁻¹ * (M⁻¹ * mlqmcHolderSum K lam V C) = eps / 2
  dsimp only [M]
  field_simp [hR_pos.ne', hS_pos.ne', heps.ne']

/-- Closed-form total computational cost of the continuous Hölder-optimal MLQMC allocation for
$\lambda > 0$ and $V_k, C_k \ge 0$ ($0 \le k < K$). -/
theorem mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq {K : ℕ} (R : ℕ) (eps : ℝ) {lam : ℝ}
    (hlam : 0 < lam) {V C : ℕ → ℝ} (hV : ∀ k < K, 0 ≤ V k) (hC : ∀ k < K, 0 ≤ C k) :
    mlqmcTotalCostReal K R (mlqmcOptimalSampleReal K R eps lam V C) C =
      (R : ℝ) * (2 * mlqmcHolderSum K lam V C / ((R : ℝ) * eps)) ^ (1 / lam) *
        mlqmcHolderSum K lam V C := by
  rw [mlqmcTotalCostReal_apply]
  have hlam1_ne : lam + 1 ≠ 0 := by linarith
  have h_term : ∀ k ∈ range K,
      mlqmcOptimalSampleReal K R eps lam V C k * C k =
        (2 * mlqmcHolderSum K lam V C / ((R : ℝ) * eps)) ^ (1 / lam) *
          (V k ^ (1 / (lam + 1)) * C k ^ (lam / (lam + 1))) := by
    intro k hk
    rw [mem_range] at hk
    have hVk : 0 ≤ V k := hV k hk
    have hCk : 0 ≤ C k := hC k hk
    rw [mlqmcOptimalSampleReal_apply, mul_assoc]
    congr 1
    rcases eq_or_lt_of_le hCk with hC0 | hCk_pos
    · rw [← hC0, mul_zero, Real.zero_rpow (div_ne_zero hlam.ne' hlam1_ne), mul_zero]
    · rw [Real.div_rpow hVk hCk_pos.le]
      have h_csplit : C k / C k ^ (1 / (lam + 1)) = C k ^ (lam / (lam + 1)) := by
        conv_lhs => lhs; rw [← Real.rpow_one (C k)]
        rw [← Real.rpow_sub hCk_pos]
        congr 1; field_simp [hlam1_ne]; ring
      calc V k ^ (1 / (lam + 1)) / C k ^ (1 / (lam + 1)) * C k
          = V k ^ (1 / (lam + 1)) * (C k / C k ^ (1 / (lam + 1))) := by ring
        _ = V k ^ (1 / (lam + 1)) * C k ^ (lam / (lam + 1)) := by rw [h_csplit]
  rw [sum_congr rfl h_term, ← mul_sum, ← mlqmcHolderSum_apply]
  ring

/-- Power-factored closed-form continuous cost when $R \ge 1$ and $\varepsilon > 0$:
$W_{\mathbb{R}}(K, R, n^*, C) =
R^{1 - 1/\lambda} (2 / \varepsilon)^{1/\lambda} S_{K, \lambda}(V, C)^{(\lambda + 1)/\lambda}$. -/
theorem mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq_rpow {K R : ℕ} (hR : 1 ≤ R)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam) {V C : ℕ → ℝ}
    (hV : ∀ k < K, 0 ≤ V k) (hC : ∀ k < K, 0 ≤ C k) :
    mlqmcTotalCostReal K R (mlqmcOptimalSampleReal K R eps lam V C) C =
      (R : ℝ) ^ (1 - 1 / lam) * (2 / eps) ^ (1 / lam) *
        mlqmcHolderSum K lam V C ^ ((lam + 1) / lam) := by
  rw [mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq R eps hlam hV hC]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS : 0 ≤ mlqmcHolderSum K lam V C := mlqmcHolderSum_nonneg lam hV hC
  have h_quot : 2 * mlqmcHolderSum K lam V C / ((R : ℝ) * eps) =
      (R : ℝ)⁻¹ * (2 / eps) * mlqmcHolderSum K lam V C := by
    field_simp [hR_pos.ne', heps.ne']
  rw [h_quot, Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hR_pos.le)
      (div_nonneg zero_le_two heps.le)) hS,
    Real.mul_rpow (inv_nonneg.mpr hR_pos.le) (div_nonneg zero_le_two heps.le)]
  have h_Spow : mlqmcHolderSum K lam V C ^ (1 / lam) * mlqmcHolderSum K lam V C =
      mlqmcHolderSum K lam V C ^ ((lam + 1) / lam) := by
    have hsum_exp : 1 / lam + 1 = (lam + 1) / lam := by field_simp [hlam.ne']; ring
    conv_lhs => rhs; rw [← Real.rpow_one (mlqmcHolderSum K lam V C)]
    rw [← Real.rpow_add' hS (by rw [hsum_exp]; exact div_ne_zero (by linarith) hlam.ne'), hsum_exp]
  calc (R : ℝ) * ((R : ℝ)⁻¹ ^ (1 / lam) * (2 / eps) ^ (1 / lam) *
          mlqmcHolderSum K lam V C ^ (1 / lam)) * mlqmcHolderSum K lam V C
      = ((R : ℝ) * (R : ℝ)⁻¹ ^ (1 / lam)) * (2 / eps) ^ (1 / lam) *
          (mlqmcHolderSum K lam V C ^ (1 / lam) * mlqmcHolderSum K lam V C) := by ring
    _ = (R : ℝ) ^ (1 - 1 / lam) * (2 / eps) ^ (1 / lam) *
          mlqmcHolderSum K lam V C ^ ((lam + 1) / lam) := by
        rw [mul_inv_rpow_eq_rpow_sub hR_pos, h_Spow]

/-- Discrete ceiling variance bound: for $K \ge 1$, $R \ge 1$, $\varepsilon > 0$, $\lambda > 0$,
and $V_k, C_k > 0$ ($0 \le k < K$),
$\mathcal{V}_{K, R, \lambda}(N_{\mathrm{opt}}(K, R, \varepsilon, \lambda, V, C), V) \le
\varepsilon / 2$. -/
theorem mlqmcLambdaVariance_mlqmcOptimalSampleCount_le {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam) {V C : ℕ → ℝ}
    (hV : ∀ k < K, 0 < V k) (hC : ∀ k < K, 0 < C k) :
    mlqmcLambdaVariance K R lam (fun k ↦ (mlqmcOptimalSampleCount K R eps lam V C k : ℝ)) V ≤
      eps / 2 := by
  rw [← mlqmcLambdaVariance_mlqmcOptimalSampleReal_eq hK hR heps hlam hV hC,
    mlqmcLambdaVariance_apply, mlqmcLambdaVariance_apply]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk ↦ ?_) (inv_nonneg.mpr (Nat.cast_nonneg R))
  rw [mem_range] at hk
  have hn_pos : 0 < mlqmcOptimalSampleReal K R eps lam V C k :=
    mlqmcOptimalSampleReal_pos hK hR heps lam hV hC hk
  have h_pow : (mlqmcOptimalSampleReal K R eps lam V C k) ^ lam ≤
      ((mlqmcOptimalSampleCount K R eps lam V C k : ℝ)) ^ lam :=
    Real.rpow_le_rpow hn_pos.le
      (mlqmcOptimalSampleReal_le_mlqmcOptimalSampleCount K R eps lam V C k) hlam.le
  exact div_le_div_of_nonneg_left (hV k hk).le (Real.rpow_pos_of_pos hn_pos lam) h_pow

/-- Discrete ceiling total cost upper bound: for $\varepsilon \ge 0$, $\lambda > 0$, and
$V_k, C_k \ge 0$ ($0 \le k < K$),
$W(K, R, N_{\mathrm{opt}}, C) \le W_{\mathbb{R}}(K, R, n^*, C) + R \sum_{k=0}^{K-1} C_k$. -/
theorem mlqmcTotalCost_mlqmcOptimalSampleCount_le {K : ℕ} (R : ℕ) {eps lam : ℝ}
    (heps : 0 ≤ eps) (hlam : 0 < lam) {V C : ℕ → ℝ}
    (hV : ∀ k < K, 0 ≤ V k) (hC : ∀ k < K, 0 ≤ C k) :
    mlqmcTotalCost K R (mlqmcOptimalSampleCount K R eps lam V C) C ≤
      (R : ℝ) * (2 * mlqmcHolderSum K lam V C / ((R : ℝ) * eps)) ^ (1 / lam) *
          mlqmcHolderSum K lam V C +
        (R : ℝ) * ∑ k ∈ range K, C k := by
  rw [← mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq R eps hlam hV hC, mlqmcTotalCost_apply,
    mlqmcTotalCostReal_apply, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk ↦ ?_) (Nat.cast_nonneg R)
  rw [mem_range] at hk
  calc (mlqmcOptimalSampleCount K R eps lam V C k : ℝ) * C k
      ≤ (mlqmcOptimalSampleReal K R eps lam V C k + 1) * C k :=
        mul_le_mul_of_nonneg_right
          (mlqmcOptimalSampleCount_le_add_one R heps lam hV hC (hV k hk) (hC k hk)) (hC k hk)
    _ = mlqmcOptimalSampleReal K R eps lam V C k * C k + C k := by ring

/-- Acceptability of the discrete Hölder-optimal MLQMC allocation when $B^2 < \varepsilon / 2$. -/
theorem isAcceptableMLQMCMSE_mlqmcOptimalSampleCount_of_bias_sq_lt
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam)
    {V C : ℕ → ℝ} (hV : ∀ k < K, 0 < V k) (hC : ∀ k < K, 0 < C k)
    {B : ℝ} (hbias : B ^ 2 < eps / 2) :
    IsAcceptableMLQMCMSE K R lam (mlqmcOptimalSampleCount K R eps lam V C) V B eps := by
  rw [isAcceptableMLQMCMSE_def]
  have hvar := mlqmcLambdaVariance_mlqmcOptimalSampleCount_le hK hR heps hlam hV hC
  linarith

/-- End-to-end probability-space MSE bound $\le \varepsilon$ for `QMC.mlqmcEstimate` under the
discrete Hölder-optimal allocation `QMC.mlqmcOptimalSampleCount` when
$(\int_\Omega (\widehat{Q}_{K-1} - Q)\,\mathrm{d}P)^2 \le \varepsilon / 2$. -/
theorem meanSquaredError_mlqmcEstimate_mlqmcOptimalSampleCount_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam)
    {V C : ℕ → ℝ} (hV : ∀ k < K, 0 < V k) (hC : ∀ k < K, 0 < C k)
    {I : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ}
    (hintQHat : ∀ k < K, Integrable (qHat k) P) (hintQ : Integrable Q P)
    (hmem : ∀ k < K, ∀ r < R, MemLp (I k r) 2 P)
    (hindep : (↑(range K ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
      (fun p q ↦ IndepFun (I p.1 p.2) (I q.1 q.2) P))
    (hmean : ∀ k < K, ∀ r < R, ∫ ω, I k r ω ∂P = ∫ ω, mlmcLevelDiff qHat k ω ∂P)
    (hvar : ∀ k < K, ∀ r < R,
      variance (I k r) P ≤ V k / (mlqmcOptimalSampleCount K R eps lam V C k : ℝ) ^ lam)
    (hbias : (∫ ω, (qHat (K - 1) ω - Q ω) ∂P) ^ 2 ≤ eps / 2) :
    meanSquaredError (fun ω ↦ mlqmcEstimate K R (fun k r ↦ I k r ω)) (∫ ω, Q ω ∂P) P ≤ eps := by
  have h_mse := meanSquaredError_mlqmcEstimate_le hK hR hintQHat hintQ hmem hindep hmean hvar
  have h_var := mlqmcLambdaVariance_mlqmcOptimalSampleCount_le hK hR heps hlam hV hC
  linarith

/-- Hölder lower bound on the variance-cost product for arbitrary $\lambda > 0$:
$R\,S_{K, \lambda}(V, C)^{(\lambda + 1)/\lambda} \le
(R\,\mathcal{V}_{K, R, \lambda}(n, V))^{1/\lambda}\,W_{\mathbb{R}}(K, R, n, C)$. -/
theorem rpow_mlqmcHolderSum_le_mlqmcLambdaVariance_mul_mlqmcTotalCostReal
    {K R : ℕ} (hR : 1 ≤ R) {lam : ℝ} (hlam : 0 < lam) {n V C : ℕ → ℝ}
    (hV : ∀ k < K, 0 ≤ V k) (hC : ∀ k < K, 0 ≤ C k) (hn : ∀ k < K, 0 < n k) :
    (R : ℝ) * mlqmcHolderSum K lam V C ^ ((lam + 1) / lam) ≤
      ((R : ℝ) * mlqmcLambdaVariance K R lam n V) ^ (1 / lam) *
        mlqmcTotalCostReal K R n C := by
  have hlam1_ne : lam + 1 ≠ 0 := by linarith
  have hpq : Real.HolderConjugate (lam + 1) ((lam + 1) / lam) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp [hlam.ne', hlam1_ne]; ring
  let f : ℕ → ℝ := fun k ↦ (V k / (n k) ^ lam) ^ (1 / (lam + 1))
  let g : ℕ → ℝ := fun k ↦ (n k * C k) ^ (lam / (lam + 1))
  have hf_nonneg : ∀ k ∈ range K, 0 ≤ f k := fun k hk ↦
    Real.rpow_nonneg (div_nonneg (hV k (mem_range.mp hk))
      (Real.rpow_nonneg (hn k (mem_range.mp hk)).le lam)) _
  have hg_nonneg : ∀ k ∈ range K, 0 ≤ g k := fun k hk ↦
    Real.rpow_nonneg (mul_nonneg (hn k (mem_range.mp hk)).le (hC k (mem_range.mp hk))) _
  have h_holder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := range K) hpq hf_nonneg hg_nonneg
  have h_lhs : ∑ k ∈ range K, f k * g k = mlqmcHolderSum K lam V C := by
    rw [mlqmcHolderSum_apply]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have hnk := hn k hk
    have hnk_ne : (n k) ^ (lam / (lam + 1)) ≠ 0 := (Real.rpow_pos_of_pos hnk _).ne'
    dsimp only [f, g]
    rw [Real.div_rpow (hV k hk) (Real.rpow_nonneg hnk.le lam), ← Real.rpow_mul hnk.le,
      Real.mul_rpow hnk.le (hC k hk), show lam * (1 / (lam + 1)) = lam / (lam + 1) by ring]
    field_simp [hnk_ne]
  have h_rhs1 : ∑ k ∈ range K, f k ^ (lam + 1) = ∑ k ∈ range K, V k / (n k) ^ lam :=
    sum_congr rfl fun k hk ↦ by
      rw [mem_range] at hk
      dsimp only [f]
      rw [← Real.rpow_mul (div_nonneg (hV k hk) (Real.rpow_nonneg (hn k hk).le lam)),
        one_div_mul_cancel hlam1_ne, Real.rpow_one]
  have h_rhs2 : ∑ k ∈ range K, g k ^ ((lam + 1) / lam) = ∑ k ∈ range K, n k * C k :=
    sum_congr rfl fun k hk ↦ by
      rw [mem_range] at hk
      dsimp only [g]
      rw [← Real.rpow_mul (mul_nonneg (hn k hk).le (hC k hk)),
        show lam / (lam + 1) * ((lam + 1) / lam) = 1 by field_simp [hlam.ne', hlam1_ne],
        Real.rpow_one]
  have h_inv_q : 1 / ((lam + 1) / lam) = lam / (lam + 1) := by field_simp [hlam1_ne]
  rw [h_lhs, h_rhs1, h_rhs2, h_inv_q] at h_holder
  have h_sum1_nonneg : 0 ≤ ∑ k ∈ range K, V k / (n k) ^ lam := sum_nonneg fun k hk ↦
    div_nonneg (hV k (mem_range.mp hk)) (Real.rpow_nonneg (hn k (mem_range.mp hk)).le lam)
  have h_sum2_nonneg : 0 ≤ ∑ k ∈ range K, n k * C k := sum_nonneg fun k hk ↦
    mul_nonneg (hn k (mem_range.mp hk)).le (hC k (mem_range.mp hk))
  have h_raised := Real.rpow_le_rpow (mlqmcHolderSum_nonneg lam hV hC) h_holder
    (show (0 : ℝ) ≤ (lam + 1) / lam by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg h_sum1_nonneg _) (Real.rpow_nonneg h_sum2_nonneg _),
    ← Real.rpow_mul h_sum1_nonneg, ← Real.rpow_mul h_sum2_nonneg,
    show 1 / (lam + 1) * ((lam + 1) / lam) = 1 / lam by field_simp [hlam1_ne],
    show lam / (lam + 1) * ((lam + 1) / lam) = 1 by field_simp [hlam.ne', hlam1_ne],
    Real.rpow_one] at h_raised
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_var_eq : (R : ℝ) * mlqmcLambdaVariance K R lam n V = ∑ k ∈ range K, V k / (n k) ^ lam := by
    rw [mlqmcLambdaVariance_apply, mul_inv_cancel_left₀ hR_pos.ne']
  rw [← h_var_eq] at h_raised
  calc (R : ℝ) * mlqmcHolderSum K lam V C ^ ((lam + 1) / lam)
      ≤ (R : ℝ) * (((R : ℝ) * mlqmcLambdaVariance K R lam n V) ^ (1 / lam) *
          ∑ k ∈ range K, n k * C k) := mul_le_mul_of_nonneg_left h_raised hR_pos.le
    _ = ((R : ℝ) * mlqmcLambdaVariance K R lam n V) ^ (1 / lam) * mlqmcTotalCostReal K R n C := by
        rw [mlqmcTotalCostReal_apply]; ring

/-- Global Hölder cost optimality of `QMC.mlqmcOptimalSampleReal`: among all positive allocations
$n_k > 0$ ($0 \le k < K$) satisfying $\mathcal{V}_{K, R, \lambda}(n, V) \le \varepsilon / 2$,
`QMC.mlqmcOptimalSampleReal` minimizes total computational cost `QMC.mlqmcTotalCostReal`. -/
theorem mlqmcTotalCostReal_mlqmcOptimalSampleReal_le {K R : ℕ} (hR : 1 ≤ R)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam) {n V C : ℕ → ℝ}
    (hV : ∀ k < K, 0 ≤ V k) (hC : ∀ k < K, 0 ≤ C k) (hn : ∀ k < K, 0 < n k)
    (hvar : mlqmcLambdaVariance K R lam n V ≤ eps / 2) :
    mlqmcTotalCostReal K R (mlqmcOptimalSampleReal K R eps lam V C) C ≤
      mlqmcTotalCostReal K R n C := by
  rw [mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq_rpow hR heps hlam hV hC]
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_prod := rpow_mlqmcHolderSum_le_mlqmcLambdaVariance_mul_mlqmcTotalCostReal
    hR hlam hV hC hn
  have h_var_nonneg : 0 ≤ (R : ℝ) * mlqmcLambdaVariance K R lam n V :=
    mul_nonneg hR_pos.le (mlqmcLambdaVariance_nonneg R lam (fun k hk ↦ (hn k hk).le) hV)
  have h_cost_nonneg : 0 ≤ mlqmcTotalCostReal K R n C :=
    mlqmcTotalCostReal_nonneg R (fun k hk ↦ (hn k hk).le) hC
  have h_rpow_var : ((R : ℝ) * mlqmcLambdaVariance K R lam n V) ^ (1 / lam) ≤
      ((R : ℝ) * eps / 2) ^ (1 / lam) :=
    Real.rpow_le_rpow h_var_nonneg (by linarith [mul_le_mul_of_nonneg_left hvar hR_pos.le])
      (by positivity)
  have h_comb := h_prod.trans (mul_le_mul_of_nonneg_right h_rpow_var h_cost_nonneg)
  have h_coeff_pos : 0 < ((R : ℝ) * eps / 2) ^ (1 / lam) := by positivity
  have h_div := mul_le_mul_of_nonneg_left h_comb (inv_nonneg.mpr h_coeff_pos.le)
  have h_inv_eq : (((R : ℝ) * eps / 2) ^ (1 / lam))⁻¹ =
      (R : ℝ)⁻¹ ^ (1 / lam) * (2 / eps) ^ (1 / lam) := by
    rw [← Real.inv_rpow (by positivity), inv_div,
      show 2 / ((R : ℝ) * eps) = (R : ℝ)⁻¹ * (2 / eps) by field_simp [hR_pos.ne', heps.ne'],
      Real.mul_rpow (inv_nonneg.mpr hR_pos.le) (div_nonneg zero_le_two heps.le)]
  rw [inv_mul_cancel_left₀ h_coeff_pos.ne'] at h_div
  rw [h_inv_eq] at h_div
  calc (R : ℝ) ^ (1 - 1 / lam) * (2 / eps) ^ (1 / lam) *
        mlqmcHolderSum K lam V C ^ ((lam + 1) / lam)
      = ((R : ℝ)⁻¹ ^ (1 / lam) * (R : ℝ)) * (2 / eps) ^ (1 / lam) *
          mlqmcHolderSum K lam V C ^ ((lam + 1) / lam) := by
        rw [mul_comm ((R : ℝ)⁻¹ ^ (1 / lam)) (R : ℝ), mul_inv_rpow_eq_rpow_sub hR_pos]
    _ = ((R : ℝ)⁻¹ ^ (1 / lam) * (2 / eps) ^ (1 / lam)) *
          ((R : ℝ) * mlqmcHolderSum K lam V C ^ ((lam + 1) / lam)) := by ring
    _ ≤ mlqmcTotalCostReal K R n C := h_div

end QMC

end HolderOptimalAllocation

section KSSSUComplexityAndSharpness

open Finset

namespace QMC

/-- Standing KSSSU (2017) assumptions for Multi-Level Quasi-Monte Carlo complexity analysis,
with bias decay rate $\alpha$, level-variance decay rate $\beta$, work-growth rate $\chi$, RQMC
convergence exponent $\lambda > 1$, and the sharp coupling condition
$\alpha \ge \frac{1}{2} \min(\beta, \lambda \chi)$. -/
def IsMLQMCAssumptions (α β χ lam c₁ c₂ c₃ : ℝ) (B V C : ℕ → ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < χ ∧ 1 < lam ∧ (1 / 2 : ℝ) * min β (lam * χ) ≤ α ∧
  0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
  (∀ k, |B k| ≤ c₁ * (2 : ℝ) ^ (-α * (k : ℝ))) ∧
  (∀ k, 0 < V k ∧ V k ≤ c₂ * (2 : ℝ) ^ (-β * (k : ℝ))) ∧
  (∀ k, 0 < C k ∧ C k ≤ c₃ * (2 : ℝ) ^ (χ * (k : ℝ)))

/-- Definitional characterization of `QMC.IsMLQMCAssumptions`. -/
lemma isMLQMCAssumptions_def (α β χ lam c₁ c₂ c₃ : ℝ) (B V C : ℕ → ℝ) :
    IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B V C ↔
      0 < α ∧ 0 < β ∧ 0 < χ ∧ 1 < lam ∧ (1 / 2 : ℝ) * min β (lam * χ) ≤ α ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      (∀ k, |B k| ≤ c₁ * (2 : ℝ) ^ (-α * (k : ℝ))) ∧
      (∀ k, 0 < V k ∧ V k ≤ c₂ * (2 : ℝ) ^ (-β * (k : ℝ))) ∧
      (∀ k, 0 < C k ∧ C k ≤ c₃ * (2 : ℝ) ^ (χ * (k : ℝ))) := Iff.rfl

private lemma isMLQMCAssumptions_exp_witness {α β χ lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hχ : 0 < χ) (hlam : 1 < lam)
    (hmin : (1 / 2 : ℝ) * min β (lam * χ) ≤ α) :
    IsMLQMCAssumptions α β χ lam 1 1 1
      (fun k ↦ (2 : ℝ) ^ (-α * (k : ℝ)))
      (fun k ↦ (2 : ℝ) ^ (-β * (k : ℝ)))
      (fun k ↦ (2 : ℝ) ^ (χ * (k : ℝ))) :=
  ⟨hα, hβ, hχ, hlam, hmin, one_pos, one_pos, one_pos,
    fun k ↦ by rw [one_mul, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)],
    fun k ↦ ⟨Real.rpow_pos_of_pos zero_lt_two _, by rw [one_mul]⟩,
    fun k ↦ ⟨Real.rpow_pos_of_pos zero_lt_two _, by rw [one_mul]⟩⟩

/-- Non-vacuity witness for `QMC.IsMLQMCAssumptions` in the optimal regime $\lambda \chi < \beta$
($\alpha = 1, \beta = 3, \chi = 1, \lambda = 2$). -/
theorem exists_isMLQMCAssumptions_mul_lt :
    ∃ α β χ lam c₁ c₂ c₃ B V C,
      IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B V C ∧ lam * χ < β :=
  ⟨1, 3, 1, 2, 1, 1, 1, _, _, _,
    isMLQMCAssumptions_exp_witness one_pos (by norm_num) one_pos one_lt_two (by norm_num),
    by norm_num⟩

/-- Non-vacuity witness for `QMC.IsMLQMCAssumptions` in the borderline regime $\beta = \lambda \chi$
($\alpha = 1, \beta = 2, \chi = 1, \lambda = 2$). -/
theorem exists_isMLQMCAssumptions_eq_mul :
    ∃ α β χ lam c₁ c₂ c₃ B V C,
      IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B V C ∧ β = lam * χ :=
  ⟨1, 2, 1, 2, 1, 1, 1, _, _, _,
    isMLQMCAssumptions_exp_witness one_pos two_pos one_pos one_lt_two (by norm_num),
    by norm_num⟩

/-- Non-vacuity witness for `QMC.IsMLQMCAssumptions` in the cost-dominated regime
$\beta < \lambda \chi$ ($\alpha = 1 / 2, \beta = 1, \chi = 1, \lambda = 2$). -/
theorem exists_isMLQMCAssumptions_lt_mul :
    ∃ α β χ lam c₁ c₂ c₃ B V C,
      IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B V C ∧ β < lam * χ :=
  ⟨1 / 2, 1, 1, 2, 1, 1, 1, _, _, _,
    isMLQMCAssumptions_exp_witness (by norm_num) one_pos one_pos one_lt_two (by norm_num),
    by norm_num⟩

/-- Bias bound at the KSSSU truncation level
$K = \lceil \log_2(2 c_1 / \mathrm{tol}) / \alpha \rceil_+$: $|B_K| \le \mathrm{tol} / 2$. -/
theorem mlqmc_bias_le_half_tol {α c₁ tol : ℝ} (hα : 0 < α) (hc₁ : 0 < c₁) (htol : 0 < tol)
    {B : ℕ → ℝ} (hB : ∀ k, |B k| ≤ c₁ * (2 : ℝ) ^ (-α * (k : ℝ))) :
    |B ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊| ≤ tol / 2 := by
  let K : ℕ := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
  have hlog_le : Real.logb 2 (2 * c₁ / tol) ≤ α * (K : ℝ) := by
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.logb 2 (2 * c₁ / tol) / α)) hα.le
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  have hpow : (2 : ℝ) ^ (-α * (K : ℝ)) ≤ (2 : ℝ) ^ (-Real.logb 2 (2 * c₁ / tol)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h2log : (2 : ℝ) ^ (-Real.logb 2 (2 * c₁ / tol)) = tol / (2 * c₁) := by
    rw [Real.rpow_neg zero_le_two,
      Real.rpow_logb zero_lt_two (by norm_num) (by positivity), inv_div]
  calc |B K| ≤ c₁ * (2 : ℝ) ^ (-α * (K : ℝ)) := hB K
    _ ≤ c₁ * (tol / (2 * c₁)) := mul_le_mul_of_nonneg_left (h2log ▸ hpow) hc₁.le
    _ = tol / 2 := by field_simp [hc₁.ne']

/-- Acceptability of the KSSSU truncation and discrete Hölder-optimal sample allocation for
tolerance $\mathrm{tol}^2$ under `QMC.IsMLQMCAssumptions`. -/
theorem isAcceptableMLQMCMSE_ksssu {α β χ lam c₁ c₂ c₃ : ℝ} {B V C : ℕ → ℝ}
    (hA : IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B V C)
    {R : ℕ} (hR : 1 ≤ R) {tol : ℝ} (htol : 0 < tol) :
    let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
    IsAcceptableMLQMCMSE (K + 1) R lam
      (mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam V C) V (B K) (tol ^ 2) := by
  rcases hA with ⟨hα, _, _, hlam, _, hc₁, _, _, hB, hV, hC⟩
  intro K
  rw [isAcceptableMLQMCMSE_def]
  have h_var := mlqmcLambdaVariance_mlqmcOptimalSampleCount_le
    (Nat.succ_pos K) hR (sq_pos_of_pos htol) (zero_lt_one.trans hlam)
    (fun k _ ↦ (hV k).1) (fun k _ ↦ (hC k).1)
  have h_bias : (B K) ^ 2 ≤ (tol / 2) ^ 2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg (B K)) (mlqmc_bias_le_half_tol hα hc₁ htol hB) 2
  have htol2 : 0 < tol ^ 2 := sq_pos_of_pos htol
  linarith

private lemma ksssu_two_rpow_mul_level_le {α c₁ δ tol₀ : ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (hδ : 0 < δ) (htol₀_pos : 0 < tol₀) :
    ∃ D > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) tol₀,
      (2 : ℝ) ^ (δ * (⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊ : ℝ)) ≤ D * tol ^ (-δ / α) := by
  let D : ℝ := max (tol₀ ^ (δ / α)) ((2 : ℝ) ^ δ * (2 * c₁) ^ (δ / α))
  refine ⟨D, lt_of_lt_of_le (Real.rpow_pos_of_pos htol₀_pos _) (le_max_left _ _), fun tol htol ↦ ?_⟩
  have htol_pos : 0 < tol := htol.1
  let x : ℝ := Real.logb 2 (2 * c₁ / tol) / α
  let K : ℕ := ⌈x⌉₊
  rcases le_or_gt x 0 with hx | hx
  · have hK0 : K = 0 := Nat.ceil_eq_zero.mpr hx
    have hrpow_le : tol₀ ^ (-δ / α) ≤ tol ^ (-δ / α) :=
      Real.rpow_le_rpow_of_nonpos htol_pos htol.2.le
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hα.le)
    have h_id : tol₀ ^ (δ / α) * tol₀ ^ (-δ / α) = 1 := by
      rw [← Real.rpow_add htol₀_pos, show δ / α + -δ / α = 0 by ring, Real.rpow_zero]
    calc (2 : ℝ) ^ (δ * (K : ℝ)) = 1 := by simp [hK0]
      _ ≤ tol₀ ^ (δ / α) * tol ^ (-δ / α) :=
          h_id ▸ mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_pos_of_pos htol₀_pos _).le
      _ ≤ D * tol ^ (-δ / α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg htol_pos.le _)
  · have hpow1 : (2 : ℝ) ^ (δ * (K : ℝ)) ≤ (2 : ℝ) ^ (δ * x + δ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.ceil_lt_add_one hx.le])
    have h2x : (2 : ℝ) ^ (δ * x) = (2 * c₁) ^ (δ / α) * tol ^ (-δ / α) := by
      rw [show δ * x = Real.logb 2 (2 * c₁ / tol) * (δ / α) by dsimp only [x]; ring,
        Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) (by positivity),
        Real.div_rpow (mul_pos zero_lt_two hc₁).le htol_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg htol_pos.le, neg_div]
    calc (2 : ℝ) ^ (δ * (K : ℝ)) ≤ (2 : ℝ) ^ (δ * x + δ) := hpow1
      _ = ((2 : ℝ) ^ δ * (2 * c₁) ^ (δ / α)) * tol ^ (-δ / α) := by
          rw [Real.rpow_add zero_lt_two, h2x]; ring
      _ ≤ D * tol ^ (-δ / α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg htol_pos.le _)

private lemma ksssu_level_add_one_le_mul_log {α c₁ tol₀ : ℝ}
    (hα : 0 < α) (hc₁ : 0 < c₁) (htol₀_pos : 0 < tol₀) (htol₀_lt : tol₀ < 1) :
    ∃ A > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) tol₀,
      (⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊ : ℝ) + 1 ≤ A * Real.log (tol⁻¹) := by
  let L₀ : ℝ := Real.log (tol₀⁻¹)
  have hL₀_pos : 0 < L₀ := Real.log_pos ((one_lt_inv₀ htol₀_pos).mpr htol₀_lt)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let A : ℝ := (|Real.log (2 * c₁)| / L₀ + 1) / (α * Real.log 2) + 2 / L₀
  refine ⟨A, by positivity, fun tol htol ↦ ?_⟩
  have htol_pos : 0 < tol := htol.1
  have hL_ge : L₀ ≤ Real.log (tol⁻¹) :=
    Real.log_le_log (inv_pos.mpr htol₀_pos) ((inv_lt_inv₀ htol₀_pos htol_pos).mpr htol.2).le
  have hL_pos : 0 < Real.log (tol⁻¹) := lt_of_lt_of_le hL₀_pos hL_ge
  have h1_le : 1 ≤ Real.log (tol⁻¹) / L₀ := (one_le_div hL₀_pos).mpr hL_ge
  have h_term2 : (2 : ℝ) ≤ (2 / L₀) * Real.log (tol⁻¹) := by
    rw [show (2 / L₀) * Real.log (tol⁻¹) = 2 * (Real.log (tol⁻¹) / L₀) by ring]; linarith
  let x : ℝ := Real.logb 2 (2 * c₁ / tol) / α
  let K : ℕ := ⌈x⌉₊
  rcases le_or_gt x 0 with hx | hx
  · have hK0 : K = 0 := Nat.ceil_eq_zero.mpr hx
    have h_leA : 2 / L₀ ≤ A := by
      dsimp only [A]
      linarith [show 0 ≤ (|Real.log (2 * c₁)| / L₀ + 1) / (α * Real.log 2) by positivity]
    calc (K : ℝ) + 1 = 1 := by simp [hK0]
      _ ≤ (2 / L₀) * Real.log (tol⁻¹) := by linarith
      _ ≤ A * Real.log (tol⁻¹) := mul_le_mul_of_nonneg_right h_leA hL_pos.le
  · have h_log_split : Real.logb 2 (2 * c₁ / tol) =
        (Real.log (2 * c₁) + Real.log (tol⁻¹)) / Real.log 2 := by
      rw [Real.logb, Real.log_div (mul_pos zero_lt_two hc₁).ne' htol_pos.ne', Real.log_inv]; ring
    have hx_eq : x = (Real.log (2 * c₁) + Real.log (tol⁻¹)) / (α * Real.log 2) := by
      dsimp only [x]; rw [h_log_split, div_div, mul_comm (Real.log 2) α]
    have h_abs : Real.log (2 * c₁) ≤ (|Real.log (2 * c₁)| / L₀) * Real.log (tol⁻¹) :=
      calc Real.log (2 * c₁) ≤ |Real.log (2 * c₁)| * 1 := by simpa using le_abs_self _
        _ ≤ |Real.log (2 * c₁)| * (Real.log (tol⁻¹) / L₀) :=
            mul_le_mul_of_nonneg_left h1_le (abs_nonneg _)
        _ = (|Real.log (2 * c₁)| / L₀) * Real.log (tol⁻¹) := by ring
    have h_term1 : x ≤ ((|Real.log (2 * c₁)| / L₀ + 1) / (α * Real.log 2)) *
        Real.log (tol⁻¹) := by
      rw [hx_eq, div_le_iff₀ (mul_pos hα hlog2_pos)]
      calc Real.log (2 * c₁) + Real.log (tol⁻¹)
          ≤ (|Real.log (2 * c₁)| / L₀ + 1) * Real.log (tol⁻¹) := by linarith
        _ = (|Real.log (2 * c₁)| / L₀ + 1) / (α * Real.log 2) * Real.log (tol⁻¹) *
              (α * Real.log 2) := by field_simp [hα.ne', hlog2_pos.ne']
    calc (K : ℝ) + 1 ≤ x + 2 := by linarith [Nat.ceil_lt_add_one hx.le]
      _ ≤ A * Real.log (tol⁻¹) := by dsimp only [A]; linarith

private lemma ksssu_geom_sum_gt_one_le {q : ℝ} (hq : 1 < q) (K : ℕ) :
    ∑ k ∈ range (K + 1), q ^ k ≤ (q / (q - 1)) * q ^ K := by
  rw [geom_sum_eq hq.ne' (K + 1)]
  refine (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hq).le).trans_eq ?_
  rw [pow_succ']; ring

private lemma ksssu_tol_ceil_rpow_le {α β χ lam tol : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hreg : lam * χ ≤ β)
    (hmin : (1 / 2 : ℝ) * min β (lam * χ) ≤ α) (htol_pos : 0 < tol) (htol_lt : tol < 1) :
    tol ^ (-χ / α) ≤ tol ^ (-2 / lam) := by
  rw [min_eq_right hreg] at hmin
  refine Real.rpow_le_rpow_of_exponent_ge htol_pos htol_lt.le ?_
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hα hlam]
  linarith

private lemma ksssu_work_split_le {α β χ lam c₁ c₂ c₃ : ℝ} {B V C : ℕ → ℝ}
    (hA : IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B V C)
    {R : ℕ} (hR : 1 ≤ R) {tol₀ : ℝ} (htol₀_pos : 0 < tol₀) :
    ∃ C_ceil > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) tol₀,
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      let M_vc := c₂ ^ (1 / (lam + 1)) * c₃ ^ (lam / (lam + 1))
      let q := (2 : ℝ) ^ ((lam * χ - β) / (lam + 1))
      mlqmcTotalCost (K + 1) R (mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam V C) C ≤
        (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) * tol ^ (-2 / lam) *
            (M_vc * ∑ k ∈ range (K + 1), q ^ k) ^ ((lam + 1) / lam) +
          C_ceil * tol ^ (-χ / α) := by
  rcases hA with ⟨hα, _, hχ, hlam, _, hc₁, hc₂, hc₃, _, hV, hC⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨D_χ, hDχ_pos, hDχ⟩ := ksssu_two_rpow_mul_level_le hα hc₁ hχ htol₀_pos
  let q_c : ℝ := (2 : ℝ) ^ χ
  have hqc_gt_one : 1 < q_c := by simpa [q_c] using Real.one_lt_rpow one_lt_two hχ
  have hqc_sub_pos : 0 < q_c - 1 := sub_pos.mpr hqc_gt_one
  let C_ceil : ℝ := (R : ℝ) * c₃ * (q_c / (q_c - 1)) * D_χ
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨C_ceil, by positivity, fun tol htol ↦ ?_⟩
  have htol_pos : 0 < tol := htol.1
  let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
  let M_vc := c₂ ^ (1 / (lam + 1)) * c₃ ^ (lam / (lam + 1))
  let q := (2 : ℝ) ^ ((lam * χ - β) / (lam + 1))
  have hV0 : ∀ k < K + 1, 0 ≤ V k := fun k _ ↦ (hV k).1.le
  have hC0 : ∀ k < K + 1, 0 ≤ C k := fun k _ ↦ (hC k).1.le
  have h_split := mlqmcTotalCost_mlqmcOptimalSampleCount_le (K := K + 1) R
    (sq_nonneg tol) hlam_pos hV0 hC0
  rw [← mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq R (tol ^ 2) hlam_pos hV0 hC0,
    mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq_rpow hR (sq_pos_of_pos htol_pos)
      hlam_pos hV0 hC0] at h_split
  have h_tol_pow : (2 / tol ^ 2) ^ (1 / lam) = (2 : ℝ) ^ (1 / lam) * tol ^ (-2 / lam) := by
    rw [show 2 / tol ^ 2 = 2 * tol ^ (-2 : ℝ) by
        rw [Real.rpow_neg htol_pos.le, Real.rpow_two, div_eq_mul_inv],
      Real.mul_rpow zero_le_two (Real.rpow_nonneg htol_pos.le _), ← Real.rpow_mul htol_pos.le]
    congr 2; ring
  have h_holder_le : mlqmcHolderSum (K + 1) lam V C ≤ M_vc * ∑ k ∈ range (K + 1), q ^ k := by
    rw [mlqmcHolderSum_apply, mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    have hkV := Real.rpow_le_rpow (hV k).1.le (hV k).2 (show 0 ≤ 1 / (lam + 1) by positivity)
    have hkC := Real.rpow_le_rpow (hC k).1.le (hC k).2 (show 0 ≤ lam / (lam + 1) by positivity)
    calc V k ^ (1 / (lam + 1)) * C k ^ (lam / (lam + 1))
        ≤ (c₂ * (2 : ℝ) ^ (-β * (k : ℝ))) ^ (1 / (lam + 1)) *
            (c₃ * (2 : ℝ) ^ (χ * (k : ℝ))) ^ (lam / (lam + 1)) :=
          mul_le_mul hkV hkC (Real.rpow_nonneg (hC k).1.le _) (by positivity)
      _ = M_vc * ((2 : ℝ) ^ ((-β * (k : ℝ)) * (1 / (lam + 1))) *
            (2 : ℝ) ^ ((χ * (k : ℝ)) * (lam / (lam + 1)))) := by
          rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg zero_le_two _),
            Real.mul_rpow hc₃.le (Real.rpow_nonneg zero_le_two _),
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
          dsimp only [M_vc]; ring
      _ = M_vc * q ^ k := by
          congr 1
          rw [← Real.rpow_add zero_lt_two]
          dsimp only [q]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((lam * χ - β) / (lam + 1))) k,
            ← Real.rpow_mul zero_le_two]
          congr 1; field_simp [(by linarith : lam + 1 ≠ 0)]; ring
  have h_holder_rpow := Real.rpow_le_rpow (mlqmcHolderSum_nonneg lam hV0 hC0)
    h_holder_le (show 0 ≤ (lam + 1) / lam by positivity)
  have h_main_le : (R : ℝ) ^ (1 - 1 / lam) * (2 / tol ^ 2) ^ (1 / lam) *
      mlqmcHolderSum (K + 1) lam V C ^ ((lam + 1) / lam) ≤
      (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) * tol ^ (-2 / lam) *
        (M_vc * ∑ k ∈ range (K + 1), q ^ k) ^ ((lam + 1) / lam) := by
    rw [h_tol_pow, ← mul_assoc ((R : ℝ) ^ (1 - 1 / lam))]
    exact mul_le_mul_of_nonneg_left h_holder_rpow (by positivity)
  have h_sumC_le : ∑ k ∈ range (K + 1), C k ≤ c₃ * ∑ k ∈ range (K + 1), q_c ^ k := by
    rw [mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    dsimp only [q_c]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ χ) k, ← Real.rpow_mul zero_le_two]
    exact (hC k).2
  have h_geomC : ∑ k ∈ range (K + 1), q_c ^ k ≤ (q_c / (q_c - 1)) * (2 : ℝ) ^ (χ * (K : ℝ)) := by
    have h_pow : q_c ^ K = (2 : ℝ) ^ (χ * (K : ℝ)) := by
      dsimp only [q_c]; rw [← Real.rpow_natCast ((2 : ℝ) ^ χ) K, ← Real.rpow_mul zero_le_two]
    exact h_pow ▸ ksssu_geom_sum_gt_one_le hqc_gt_one K
  have h_ceil_le : (R : ℝ) * ∑ k ∈ range (K + 1), C k ≤ C_ceil * tol ^ (-χ / α) := by
    calc (R : ℝ) * ∑ k ∈ range (K + 1), C k
        ≤ (R : ℝ) * (c₃ * ((q_c / (q_c - 1)) * (2 : ℝ) ^ (χ * (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (h_sumC_le.trans (mul_le_mul_of_nonneg_left h_geomC hc₃.le)) hR_pos.le
      _ ≤ (R : ℝ) * (c₃ * ((q_c / (q_c - 1)) * (D_χ * tol ^ (-χ / α)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hDχ tol htol) (by positivity)) hc₃.le) hR_pos.le
      _ = C_ceil * tol ^ (-χ / α) := by dsimp only [C_ceil]; ring
  linarith

/-- **KSSSU MLQMC Complexity Theorem, Regime 1 ($\lambda \chi < \beta$)**:
under `QMC.IsMLQMCAssumptions` with $\lambda \chi < \beta$, the discrete Hölder-optimal MLQMC
work at bias level $K = \lceil \log_2(2 c_1 / \mathrm{tol}) / \alpha \rceil_+$ satisfies
$W(\mathrm{tol}) \le C_0\,\mathrm{tol}^{-2 / \lambda}$ for all
$\mathrm{tol} \in (0, \mathrm{tol}_0)$ ($0 < \mathrm{tol}_0 < 1$). -/
theorem mlqmcTotalCost_optimal_bound_of_mul_lt
    {α β χ lam c₁ c₂ c₃ : ℝ} {B V C : ℕ → ℝ}
    (hA : IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B V C)
    (hreg : lam * χ < β) {R : ℕ} (hR : 1 ≤ R)
    {tol₀ : ℝ} (htol₀_pos : 0 < tol₀) (htol₀_lt : tol₀ < 1) :
    ∃ C₀ > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) tol₀,
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      mlqmcTotalCost (K + 1) R
        (mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam V C) C ≤
          C₀ * tol ^ (-2 / lam) := by
  have h_ass := hA
  rcases hA with ⟨hα, _, _, hlam, halpha_min, _, hc₂, hc₃, _, _, _⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨C_ceil, hCceil_pos, h_split⟩ := ksssu_work_split_le h_ass hR htol₀_pos
  let M_vc : ℝ := c₂ ^ (1 / (lam + 1)) * c₃ ^ (lam / (lam + 1))
  let q : ℝ := (2 : ℝ) ^ ((lam * χ - β) / (lam + 1))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt_one : q < 1 := by
    simpa [q] using Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (div_neg_of_neg_of_pos (sub_neg.mpr hreg) (by linarith))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let C_main : ℝ := (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) *
    (M_vc / (1 - q)) ^ ((lam + 1) / lam)
  refine ⟨C_main + C_ceil, by positivity, fun tol htol ↦ ?_⟩
  have htol_pos : 0 < tol := htol.1
  let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
  have h_geom : ∑ k ∈ range (K + 1), q ^ k ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq_lt_one.ne (K + 1),
      show (q ^ (K + 1) - 1) / (q - 1) = (1 - q ^ (K + 1)) / (1 - q) by
        field_simp [sub_ne_zero.mpr hq_lt_one.ne, h1q_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq_pos.le _)) h1q_pos.le
  have h_sum_rpow : (M_vc * ∑ k ∈ range (K + 1), q ^ k) ^ ((lam + 1) / lam) ≤
      (M_vc / (1 - q)) ^ ((lam + 1) / lam) := by
    refine Real.rpow_le_rpow (mul_nonneg (by positivity)
        (sum_nonneg fun _ _ ↦ pow_nonneg hq_pos.le _)) ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left h_geom (by positivity)).trans_eq (by ring)
  have h_tol_ceil := ksssu_tol_ceil_rpow_le hα hlam_pos hreg.le halpha_min
    htol.1 (htol.2.trans htol₀_lt)
  have h1 := h_split tol htol
  have h2 : (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) * tol ^ (-2 / lam) *
      (M_vc * ∑ k ∈ range (K + 1), q ^ k) ^ ((lam + 1) / lam) ≤ C_main * tol ^ (-2 / lam) :=
    (mul_le_mul_of_nonneg_left h_sum_rpow (by positivity)).trans_eq (by dsimp only [C_main]; ring)
  have h3 := mul_le_mul_of_nonneg_left h_tol_ceil hCceil_pos.le
  linarith

/-- **KSSSU MLQMC Complexity Theorem, Regime 2 ($\beta = \lambda \chi$)**:
under `QMC.IsMLQMCAssumptions` with $\beta = \lambda \chi$, the discrete Hölder-optimal MLQMC
work at bias level $K = \lceil \log_2(2 c_1 / \mathrm{tol}) / \alpha \rceil_+$ satisfies
$W(\mathrm{tol}) \le C_0\,\mathrm{tol}^{-2 / \lambda} (\log(\mathrm{tol}^{-1}))^{1 / \lambda + 1}$
for all $\mathrm{tol} \in (0, \mathrm{tol}_0)$ ($0 < \mathrm{tol}_0 < 1$). -/
theorem mlqmcTotalCost_optimal_bound_of_eq_mul
    {α β χ lam c₁ c₂ c₃ : ℝ} {B V C : ℕ → ℝ}
    (hA : IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B V C)
    (hreg : β = lam * χ) {R : ℕ} (hR : 1 ≤ R)
    {tol₀ : ℝ} (htol₀_pos : 0 < tol₀) (htol₀_lt : tol₀ < 1) :
    ∃ C₀ > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) tol₀,
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      mlqmcTotalCost (K + 1) R
        (mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam V C) C ≤
          C₀ * tol ^ (-2 / lam) * (Real.log (tol⁻¹)) ^ (1 / lam + 1) := by
  have h_ass := hA
  rcases hA with ⟨hα, _, _, hlam, halpha_min, hc₁, hc₂, hc₃, _, _, _⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨C_ceil, hCceil_pos, h_split⟩ := ksssu_work_split_le h_ass hR htol₀_pos
  obtain ⟨A, hA_pos, hA_bound⟩ := ksssu_level_add_one_le_mul_log hα hc₁ htol₀_pos htol₀_lt
  let M_vc : ℝ := c₂ ^ (1 / (lam + 1)) * c₃ ^ (lam / (lam + 1))
  let L₀ : ℝ := Real.log (tol₀⁻¹)
  have hL₀_pos : 0 < L₀ := Real.log_pos ((one_lt_inv₀ htol₀_pos).mpr htol₀_lt)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_exp_eq : (lam + 1) / lam = 1 / lam + 1 := by field_simp [hlam_pos.ne']; ring
  let C_main : ℝ := (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) *
    (M_vc * A) ^ (1 / lam + 1)
  refine ⟨C_main + C_ceil * L₀ ^ (-(1 / lam + 1)), by positivity, fun tol htol ↦ ?_⟩
  have htol_pos : 0 < tol := htol.1
  let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
  have hL_ge : L₀ ≤ Real.log (tol⁻¹) :=
    Real.log_le_log (inv_pos.mpr htol₀_pos) ((inv_lt_inv₀ htol₀_pos htol.1).mpr htol.2).le
  have hL_pos : 0 < Real.log (tol⁻¹) := lt_of_lt_of_le hL₀_pos hL_ge
  have hq_one : (2 : ℝ) ^ ((lam * χ - β) / (lam + 1)) = 1 := by
    rw [hreg, sub_self, zero_div, Real.rpow_zero]
  have h_sum_rpow : (M_vc * ∑ k ∈ range (K + 1), ((2 : ℝ) ^ ((lam * χ - β) / (lam + 1))) ^ k) ^
      ((lam + 1) / lam) ≤ (M_vc * A) ^ (1 / lam + 1) * (Real.log (tol⁻¹)) ^ (1 / lam + 1) := by
    simp only [hq_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one]
    rw [h_exp_eq]
    have hMvc_nn : 0 ≤ M_vc := by dsimp only [M_vc]; positivity
    have h_mul : M_vc * ((K : ℝ) + 1) ≤ (M_vc * A) * Real.log (tol⁻¹) :=
      (mul_le_mul_of_nonneg_left (hA_bound tol htol) hMvc_nn).trans_eq (by ring)
    exact (Real.rpow_le_rpow (mul_nonneg hMvc_nn (by positivity)) h_mul
      (by positivity)).trans_eq (Real.mul_rpow (mul_nonneg hMvc_nn hA_pos.le) hL_pos.le)
  have h_tol_ceil := ksssu_tol_ceil_rpow_le hα hlam_pos hreg.ge halpha_min
    htol.1 (htol.2.trans htol₀_lt)
  have h_one_le_log : 1 ≤ L₀ ^ (-(1 / lam + 1)) * (Real.log (tol⁻¹)) ^ (1 / lam + 1) := by
    have h_id : L₀ ^ (-(1 / lam + 1)) * L₀ ^ (1 / lam + 1) = 1 := by
      rw [← Real.rpow_add hL₀_pos, neg_add_cancel, Real.rpow_zero]
    conv_lhs => rw [← h_id]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hL₀_pos.le hL_ge (show (0 : ℝ) ≤ 1 / lam + 1 by positivity))
      (Real.rpow_pos_of_pos hL₀_pos (-(1 / lam + 1))).le
  have h1 := h_split tol htol
  have h2 : (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) * tol ^ (-2 / lam) *
      (M_vc * ∑ k ∈ range (K + 1), ((2 : ℝ) ^ ((lam * χ - β) / (lam + 1))) ^ k) ^
        ((lam + 1) / lam) ≤
      C_main * tol ^ (-2 / lam) * (Real.log (tol⁻¹)) ^ (1 / lam + 1) :=
    (mul_le_mul_of_nonneg_left h_sum_rpow (by positivity)).trans_eq (by dsimp only [C_main]; ring)
  have h3 : C_ceil * tol ^ (-χ / α) ≤
      (C_ceil * L₀ ^ (-(1 / lam + 1))) * tol ^ (-2 / lam) *
        (Real.log (tol⁻¹)) ^ (1 / lam + 1) := by
    calc C_ceil * tol ^ (-χ / α)
        ≤ C_ceil * tol ^ (-2 / lam) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left h_tol_ceil hCceil_pos.le
      _ ≤ C_ceil * tol ^ (-2 / lam) *
            (L₀ ^ (-(1 / lam + 1)) * (Real.log (tol⁻¹)) ^ (1 / lam + 1)) :=
          mul_le_mul_of_nonneg_left h_one_le_log (by positivity)
      _ = (C_ceil * L₀ ^ (-(1 / lam + 1))) * tol ^ (-2 / lam) *
            (Real.log (tol⁻¹)) ^ (1 / lam + 1) := by ring
  linarith

/-- **KSSSU MLQMC Complexity Theorem, Regime 3 ($\beta < \lambda \chi$)**:
under `QMC.IsMLQMCAssumptions` with $\beta < \lambda \chi$, the discrete Hölder-optimal MLQMC
work at bias level $K = \lceil \log_2(2 c_1 / \mathrm{tol}) / \alpha \rceil_+$ satisfies
$W(\mathrm{tol}) \le C_0\,\mathrm{tol}^{-2 / \lambda - (\lambda \chi - \beta) / (\alpha \lambda)}$
for all $\mathrm{tol} \in (0, \mathrm{tol}_0)$ ($0 < \mathrm{tol}_0 < 1$). -/
theorem mlqmcTotalCost_optimal_bound_of_lt_mul
    {α β χ lam c₁ c₂ c₃ : ℝ} {B V C : ℕ → ℝ}
    (hA : IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B V C)
    (hreg : β < lam * χ) {R : ℕ} (hR : 1 ≤ R)
    {tol₀ : ℝ} (htol₀_pos : 0 < tol₀) (htol₀_lt : tol₀ < 1) :
    ∃ C₀ > 0, ∀ tol ∈ Set.Ioo (0 : ℝ) tol₀,
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      mlqmcTotalCost (K + 1) R
        (mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam V C) C ≤
          C₀ * tol ^ (-2 / lam - (lam * χ - β) / (α * lam)) := by
  have h_ass := hA
  rcases hA with ⟨hα, _, _, hlam, halpha_min, hc₁, hc₂, hc₃, _, _, _⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨C_ceil, hCceil_pos, h_split⟩ := ksssu_work_split_le h_ass hR htol₀_pos
  let δ : ℝ := (lam * χ - β) / lam
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hreg) hlam_pos
  obtain ⟨D_δ, hDδ_pos, hDδ⟩ := ksssu_two_rpow_mul_level_le hα hc₁ hδ_pos htol₀_pos
  let M_vc : ℝ := c₂ ^ (1 / (lam + 1)) * c₃ ^ (lam / (lam + 1))
  let q : ℝ := (2 : ℝ) ^ ((lam * χ - β) / (lam + 1))
  have hq_gt_one : 1 < q := by
    simpa [q] using Real.one_lt_rpow one_lt_two (div_pos (sub_pos.mpr hreg) (by linarith))
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let C_main : ℝ := (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) *
    (M_vc * (q / (q - 1))) ^ ((lam + 1) / lam) * D_δ
  refine ⟨C_main + C_ceil, by positivity, fun tol htol ↦ ?_⟩
  have htol_pos : 0 < tol := htol.1
  let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
  have h_qK_rpow : (q ^ K) ^ ((lam + 1) / lam) = (2 : ℝ) ^ (δ * (K : ℝ)) := by
    dsimp only [q, δ]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((lam * χ - β) / (lam + 1))) K,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
    congr 1; field_simp [(by linarith : lam + 1 ≠ 0), hlam_pos.ne']
  have h_sum_rpow : (M_vc * ∑ k ∈ range (K + 1), q ^ k) ^ ((lam + 1) / lam) ≤
      (M_vc * (q / (q - 1))) ^ ((lam + 1) / lam) * (D_δ * tol ^ (-δ / α)) := by
    have h_inner : M_vc * ∑ k ∈ range (K + 1), q ^ k ≤ (M_vc * (q / (q - 1))) * q ^ K :=
      (mul_le_mul_of_nonneg_left (ksssu_geom_sum_gt_one_le hq_gt_one K) (by positivity)).trans_eq
        (by ring)
    calc (M_vc * ∑ k ∈ range (K + 1), q ^ k) ^ ((lam + 1) / lam)
        ≤ ((M_vc * (q / (q - 1))) * q ^ K) ^ ((lam + 1) / lam) :=
          Real.rpow_le_rpow (mul_nonneg (by positivity)
            (sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _)) h_inner (by positivity)
      _ = (M_vc * (q / (q - 1))) ^ ((lam + 1) / lam) * (2 : ℝ) ^ (δ * (K : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (pow_nonneg (by linarith) _), h_qK_rpow]
      _ ≤ (M_vc * (q / (q - 1))) ^ ((lam + 1) / lam) * (D_δ * tol ^ (-δ / α)) :=
          mul_le_mul_of_nonneg_left (hDδ tol htol) (by positivity)
  have h_tol_comb : tol ^ (-2 / lam) * tol ^ (-δ / α) =
      tol ^ (-2 / lam - (lam * χ - β) / (α * lam)) := by
    rw [← Real.rpow_add htol.1]
    congr 1; dsimp only [δ]; field_simp [hα.ne', hlam_pos.ne']; ring
  have h_exp_le : -2 / lam - (lam * χ - β) / (α * lam) ≤ -χ / α := by
    rw [min_eq_left hreg.le] at halpha_min
    have h_diff : -χ / α - (-2 / lam - (lam * χ - β) / (α * lam)) = (2 * α - β) / (α * lam) := by
      field_simp [hα.ne', hlam_pos.ne']; ring
    linarith [div_nonneg (show 0 ≤ 2 * α - β by linarith) (mul_pos hα hlam_pos).le]
  have h_tol_ceil := Real.rpow_le_rpow_of_exponent_ge htol.1 (htol.2.trans htol₀_lt).le h_exp_le
  have h1 := h_split tol htol
  have h2 : (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) * tol ^ (-2 / lam) *
      (M_vc * ∑ k ∈ range (K + 1), q ^ k) ^ ((lam + 1) / lam) ≤
      C_main * tol ^ (-2 / lam - (lam * χ - β) / (α * lam)) := by
    calc (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) * tol ^ (-2 / lam) *
          (M_vc * ∑ k ∈ range (K + 1), q ^ k) ^ ((lam + 1) / lam)
        ≤ (R : ℝ) ^ (1 - 1 / lam) * (2 : ℝ) ^ (1 / lam) * tol ^ (-2 / lam) *
            ((M_vc * (q / (q - 1))) ^ ((lam + 1) / lam) * (D_δ * tol ^ (-δ / α))) :=
          mul_le_mul_of_nonneg_left h_sum_rpow (by positivity)
      _ = C_main * (tol ^ (-2 / lam) * tol ^ (-δ / α)) := by dsimp only [C_main]; ring
      _ = C_main * tol ^ (-2 / lam - (lam * χ - β) / (α * lam)) := by rw [h_tol_comb]
  have h3 := mul_le_mul_of_nonneg_left h_tol_ceil hCceil_pos.le
  linarith

/-- **Sharpness Counterexample for the KSSSU Exponent Condition**:
With $\alpha = 1/2$, $\beta = 3$, $\chi = 1$, $\lambda = 2$, $B_k = 2^{-\alpha k}$,
$V_k = 2^{-\beta k}$, and $C_k = 2^{\chi k}$:
1. The weaker Monte Carlo condition $\frac{1}{2}\min(\beta, \chi) = \frac{1}{2} \le \alpha$ holds
   and $\lambda \chi = 2 < 3 = \beta$.
2. `QMC.IsMLQMCAssumptions` fails because $\frac{1}{2}\min(\beta, \lambda \chi) = 1 > \alpha$.
3. For every $\mathrm{tol} \in (0, 1)$, any truncation level $K$ achieving
   $|B_K| \le \mathrm{tol} / \sqrt{2}$, any $R \ge 1$, and any sample allocation $N$ with
   $N_K \ge 1$ satisfies $W(K + 1, R, N, C) \ge 2\,\mathrm{tol}^{-2}$, precluding any
   $O(\mathrm{tol}^{-2 / \lambda}) = O(\mathrm{tol}^{-1})$ complexity bound. -/
theorem exists_mlqmc_discrete_cost_exceeds_under_weak_alpha :
    let α : ℝ := 1 / 2
    let β : ℝ := 3
    let χ : ℝ := 1
    let lam : ℝ := 2
    let B : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-α * (k : ℝ))
    let V : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-β * (k : ℝ))
    let C : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (χ * (k : ℝ))
    (1 / 2 : ℝ) * min β χ ≤ α ∧
    lam * χ < β ∧
    ¬ IsMLQMCAssumptions α β χ lam 1 1 1 B V C ∧
    ∀ tol ∈ Set.Ioo (0 : ℝ) 1, ∀ (K R : ℕ) (N : ℕ → ℕ),
      1 ≤ R → 1 ≤ N K → |B K| ≤ tol / Real.sqrt 2 →
        2 * tol ^ (-2 : ℝ) ≤ mlqmcTotalCost (K + 1) R N C := by
  intro α β χ lam B V C
  refine ⟨by norm_num [α, β, χ], by norm_num [β, χ, lam], ?_, ?_⟩
  · intro hA
    rcases hA with ⟨_, _, _, _, hmin, _⟩
    norm_num [α, β, χ, lam] at hmin
  · intro tol htol K R N hR hNK hBK
    have htol_pos : 0 < tol := htol.1
    have hBK_le : (2 : ℝ) ^ (-(K : ℝ) / 2) ≤ tol / Real.sqrt 2 := by
      dsimp only [B, α] at hBK
      rw [abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
        show -(1 / 2 : ℝ) * (K : ℝ) = -(K : ℝ) / 2 by ring] at hBK
      exact hBK
    have h_sq : ((2 : ℝ) ^ (-(K : ℝ) / 2)) ^ 2 ≤ (tol / Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg zero_le_two _) hBK_le 2
    rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two, show (-(K : ℝ) / 2) * 2 = -(K : ℝ) by ring,
      div_pow, Real.sq_sqrt zero_le_two, Real.rpow_neg zero_le_two] at h_sq
    have h_inv : 2 / tol ^ 2 ≤ (2 : ℝ) ^ (K : ℝ) := by
      have h_rec := (inv_le_inv₀ (div_pos (sq_pos_of_pos htol_pos) zero_lt_two)
        (inv_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _))).mpr h_sq
      simpa [inv_div, inv_inv] using h_rec
    have h_term_le : (2 : ℝ) ^ (K : ℝ) ≤ (N K : ℝ) * C K := by
      have hNK_ge : (1 : ℝ) ≤ (N K : ℝ) := by exact_mod_cast hNK
      dsimp only [C, χ]; rw [one_mul]
      exact (one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right hNK_ge (Real.rpow_nonneg zero_le_two _))
    have h_sum_ge : (N K : ℝ) * C K ≤ ∑ k ∈ range (K + 1), (N k : ℝ) * C k := by
      dsimp only [C]
      exact single_le_sum (f := fun k ↦ (N k : ℝ) * (2 : ℝ) ^ (χ * (k : ℝ)))
        (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg zero_le_two _))
        (mem_range.mpr (Nat.lt_succ_self K))
    have h_cost_ge : ∑ k ∈ range (K + 1), (N k : ℝ) * C k ≤ mlqmcTotalCost (K + 1) R N C := by
      rw [mlqmcTotalCost_apply]
      dsimp only [C]
      have h_sum_nn : 0 ≤ ∑ k ∈ range (K + 1), (N k : ℝ) * (2 : ℝ) ^ (χ * (k : ℝ)) :=
        sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg zero_le_two _)
      exact (one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hR) h_sum_nn)
    rw [Real.rpow_neg htol_pos.le, Real.rpow_two, ← div_eq_mul_inv]
    exact h_inv.trans (h_term_le.trans (h_sum_ge.trans h_cost_ge))

/-- Asymptotic violation corollary of `QMC.exists_mlqmc_discrete_cost_exceeds_under_weak_alpha`:
no constant $C_0 > 0$ can bound the required discrete MLQMC work by
$C_0\,\mathrm{tol}^{-2 / \lambda}$ for small $\mathrm{tol} \in (0, 1)$ under the weaker exponent
condition. -/
theorem exists_tol_mlqmc_discrete_cost_gt_under_weak_alpha {C₀ : ℝ} (hC₀ : 0 < C₀) :
    let α : ℝ := 1 / 2
    let lam : ℝ := 2
    let B : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-α * (k : ℝ))
    let C : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ ((1 : ℝ) * (k : ℝ))
    ∃ tol ∈ Set.Ioo (0 : ℝ) 1, ∀ (K R : ℕ) (N : ℕ → ℕ),
      1 ≤ R → 1 ≤ N K → |B K| ≤ tol / Real.sqrt 2 →
        C₀ * tol ^ (-2 / lam) < mlqmcTotalCost (K + 1) R N C := by
  intro α lam B C
  obtain ⟨_, _, _, h_lb⟩ := exists_mlqmc_discrete_cost_exceeds_under_weak_alpha
  let tol : ℝ := min (1 / 2) (1 / C₀)
  have htol_pos : 0 < tol := lt_min (by norm_num) (one_div_pos.mpr hC₀)
  have htol_lt : tol < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨tol, ⟨htol_pos, htol_lt⟩, fun K R N hR hNK hBK ↦ ?_⟩
  have h_cost := h_lb tol ⟨htol_pos, htol_lt⟩ K R N hR hNK hBK
  have hC₀_tol : C₀ * tol ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le).trans_eq (mul_one_div_cancel hC₀.ne')
  have h_strict : C₀ * tol ^ (-2 / lam) < 2 * tol ^ (-2 : ℝ) := by
    rw [show (-2 / lam : ℝ) = -1 by norm_num [lam], Real.rpow_neg_one,
      Real.rpow_neg htol_pos.le, Real.rpow_two]
    calc C₀ * tol⁻¹ = (C₀ * tol) * (tol ^ 2)⁻¹ := by field_simp [htol_pos.ne']
      _ ≤ 1 * (tol ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hC₀_tol (inv_nonneg.mpr (sq_nonneg tol))
      _ < 2 * (tol ^ 2)⁻¹ := by linarith [inv_pos.mpr (sq_pos_of_pos htol_pos)]
  exact h_strict.trans_le h_cost

end QMC

end KSSSUComplexityAndSharpness

section LevelZeroRetentionAndControlVariate

open Finset MeasureTheory ProbabilityTheory

namespace QMC

/-- Level-0 retention criterion for MLQMC: when $K \ge 2$, retaining level $0$ strictly reduces
`QMC.mlqmcHolderSum` compared to discarding level $0$ and using level $1$ directly (with
single-level variance $V_{1, \mathrm{single}}$) if and only if
$V_0^{1 / (\lambda + 1)} C_0^{\lambda / (\lambda + 1)} +
V_1^{1 / (\lambda + 1)} C_1^{\lambda / (\lambda + 1)} <
V_{1, \mathrm{single}}^{1 / (\lambda + 1)} C_1^{\lambda / (\lambda + 1)}$. -/
theorem mlmcRetainLevelZero_mlqmc_iff {K : ℕ} (hK : 2 ≤ K) (lam : ℝ) (V C : ℕ → ℝ)
    (V1_single : ℝ) :
    (V 0) ^ (1 / (lam + 1)) * (C 0) ^ (lam / (lam + 1)) +
        (V 1) ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1)) <
      V1_single ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1)) ↔
      mlqmcHolderSum K lam V C <
        mlqmcHolderSum (K - 1) lam (fun k ↦ if k = 0 then V1_single else V (k + 1))
          (fun k ↦ C (k + 1)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hK
  have hKm1 : K - 1 = m + 1 := by omega
  rw [hKm1, hm, mlqmcHolderSum_apply, mlqmcHolderSum_apply]
  have h_lhs : ∑ k ∈ range (m + 2), (V k) ^ (1 / (lam + 1)) * (C k) ^ (lam / (lam + 1)) =
      (∑ k ∈ range m, (V (k + 2)) ^ (1 / (lam + 1)) * (C (k + 2)) ^ (lam / (lam + 1))) +
        ((V 0) ^ (1 / (lam + 1)) * (C 0) ^ (lam / (lam + 1)) +
          (V 1) ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1))) := by
    rw [sum_range_succ', sum_range_succ']; ring
  have h_rhs : ∑ k ∈ range (m + 1),
        (if k = 0 then V1_single else V (k + 1)) ^ (1 / (lam + 1)) *
          (C (k + 1)) ^ (lam / (lam + 1)) =
      (∑ k ∈ range m, (V (k + 2)) ^ (1 / (lam + 1)) * (C (k + 2)) ^ (lam / (lam + 1))) +
        V1_single ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1)) := by
    rw [sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  rw [h_lhs, h_rhs]
  constructor <;> intro h <;> linarith

/-- Optimal continuous work equivalence for level-0 retention in MLQMC: when $K \ge 2$, $R \ge 1$,
$\varepsilon > 0$, $\lambda > 0$, $V_{1, \mathrm{single}} \ge 0$, and $V_k, C_k \ge 0$, retaining
level $0$ strictly reduces the continuous Hölder-optimal work `QMC.mlqmcTotalCostReal` if and only
if the level-0 retention inequality holds. -/
theorem mlmcRetainLevelZero_mlqmc_cost_iff {K R : ℕ} (hK : 2 ≤ K) (hR : 1 ≤ R)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam) {V C : ℕ → ℝ} {V1_single : ℝ}
    (hV : ∀ k < K, 0 ≤ V k) (hC : ∀ k < K, 0 ≤ C k) (hV1 : 0 ≤ V1_single) :
    (V 0) ^ (1 / (lam + 1)) * (C 0) ^ (lam / (lam + 1)) +
        (V 1) ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1)) <
      V1_single ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1)) ↔
      mlqmcTotalCostReal K R (mlqmcOptimalSampleReal K R eps lam V C) C <
        mlqmcTotalCostReal (K - 1) R
          (mlqmcOptimalSampleReal (K - 1) R eps lam
            (fun k ↦ if k = 0 then V1_single else V (k + 1)) (fun k ↦ C (k + 1)))
          (fun k ↦ C (k + 1)) := by
  let V' : ℕ → ℝ := fun k ↦ if k = 0 then V1_single else V (k + 1)
  let C' : ℕ → ℝ := fun k ↦ C (k + 1)
  have hV' : ∀ k < K - 1, 0 ≤ V' k := fun k hk ↦ by
    dsimp only [V']; split_ifs; exacts [hV1, hV (k + 1) (by omega)]
  have hC' : ∀ k < K - 1, 0 ≤ C' k := fun k hk ↦ hC (k + 1) (by omega)
  rw [mlmcRetainLevelZero_mlqmc_iff hK lam V C V1_single,
    mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq_rpow hR heps hlam hV hC,
    mlqmcTotalCostReal_mlqmcOptimalSampleReal_eq_rpow hR heps hlam hV' hC']
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mul_lt_mul_iff_right₀ (by positivity),
    Real.rpow_lt_rpow_iff (mlqmcHolderSum_nonneg lam hV hC)
      (mlqmcHolderSum_nonneg lam hV' hC') (div_pos (by linarith) hlam)]

/-- Concrete witness showing that introducing a level-0 control variate can reverse the MLQMC
level-0 retention decision: without a control variate (`K₀ = K₁ = 1`), retaining level $0$ is
strictly optimal, whereas with variance-reduction factors $K_0 = 1/8$, $K_1 = 1/64$
(at $\lambda = 2$, $V_0 = V_{1, \mathrm{single}} = 1$, $V_1 = 1/27$, $C_0 = 1$, $C_1 = 8$),
discarding level $0$ yields strictly smaller cost contribution. -/
theorem exists_control_variate_flips_levelZero_retention :
    let lam : ℝ := 2
    let V : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 / 27
    let C : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 8
    let V1_single : ℝ := 1
    let K₀ : ℝ := 1 / 8
    let K₁ : ℝ := 1 / 64
    (V 0) ^ (1 / (lam + 1)) * (C 0) ^ (lam / (lam + 1)) +
        (V 1) ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1)) <
      V1_single ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1)) ∧
    (K₁ * V1_single) ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1)) <
      (K₀ * V 0) ^ (1 / (lam + 1)) * (C 0) ^ (lam / (lam + 1)) +
        (V 1) ^ (1 / (lam + 1)) * (C 1) ^ (lam / (lam + 1)) := by
  intro lam V C V1_single K₀ K₁
  have h8_23 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num
  have h27_13 : (1 / 27 : ℝ) ^ (1 / 3 : ℝ) = 1 / 3 := by
    rw [show (1 / 27 : ℝ) = (1 / 3 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h8_13 : (1 / 8 : ℝ) ^ (1 / 3 : ℝ) = 1 / 2 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h64_13 : (1 / 64 : ℝ) ^ (1 / 3 : ℝ) = 1 / 4 := by
    rw [show (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]; norm_num
  dsimp only [V, C, V1_single, K₀, K₁, lam]
  norm_num [Real.one_rpow, h8_23, h27_13, h8_13, h64_13]

private lemma cov_le_sqrt_variance_mul_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    cov[U, V; P] ≤ Real.sqrt (variance U P) * Real.sqrt (variance V P) := by
  let a : ℝ := variance U P
  let b : ℝ := cov[U, V; P]
  let c : ℝ := variance V P
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * b * t + c := fun t ↦ by
    have h_eq : variance (t • U - V) P = t ^ 2 * a - 2 * b * t + c := by
      rw [variance_sub (hU.const_smul t) hV, variance_smul, covariance_smul_left]
      dsimp only [a, b, c]; ring
    linarith [variance_nonneg (t • U - V) P]
  have h_sq : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le (variance_nonneg U P) with ha0 | ha_pos
    · change 0 = a at ha0
      have hb0 : b = 0 := by
        by_contra hb_ne
        have h_bad := hquad ((c + 1) / (2 * b))
        rw [← ha0, show ((c + 1) / (2 * b)) ^ 2 * 0 - 2 * b * ((c + 1) / (2 * b)) + c = -1 by
          field_simp [hb_ne]; ring] at h_bad
        linarith
      rw [hb0, ← ha0]; norm_num
    · have h_at := hquad (b / a)
      rw [show (b / a) ^ 2 * a - 2 * b * (b / a) + c = c - b ^ 2 / a by
        field_simp [ha_pos.ne']; ring, sub_nonneg, div_le_iff₀ ha_pos] at h_at
      linarith
  calc b ≤ |b| := le_abs_self b
    _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt h_sq
    _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul (variance_nonneg U P) c

/-- Triangle inequality for standard deviations of $L^2(P)$ random variables on a finite measure
space: $\sqrt{\mathrm{Var}_P(U + V)} \le \sqrt{\mathrm{Var}_P(U)} + \sqrt{\mathrm{Var}_P(V)}$. -/
theorem sqrt_variance_add_le_add_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Real.sqrt (variance (U + V) P) ≤ Real.sqrt (variance U P) + Real.sqrt (variance V P) := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [variance_add hU hV, add_sq, Real.sq_sqrt (variance_nonneg U P),
    Real.sq_sqrt (variance_nonneg V P)]
  linarith [cov_le_sqrt_variance_mul_sqrt_variance hU hV]

/-- Reverse triangle inequality ($L^2$ control-variate variance lower bound): for
$X, Y \in L^2(P)$ on a finite measure space (in particular any probability space),
$\sqrt{\mathrm{Var}_P(X - Y)} \ge \sqrt{\mathrm{Var}_P(X)} - \sqrt{\mathrm{Var}_P(Y)}$. -/
theorem sqrt_variance_sub_ge_sub_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Real.sqrt (variance X P) - Real.sqrt (variance Y P) ≤ Real.sqrt (variance (X - Y) P) := by
  have h_tri := sqrt_variance_add_le_add_sqrt_variance (hX.sub hY) hY
  rw [show (X - Y) + Y = X by ext ω; simp] at h_tri
  linarith

end QMC

end LevelZeroRetentionAndControlVariate
