/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Estimation.QuantileRegression.ConvexArgminLimit
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Knight's Identity and Asymptotics of Linear Median Regression

This module proves Knight's (1998) exact check-loss identity and Koenker's (2005, Theorem 4.1)
asymptotic theory for linear median regression ($\tau = 1/2$) with i.i.d. errors:

## Main results

1. **Knight's Identity** (`PaperLib.Statistics.knightIdentity`): exact integral representation of
   $\frac{1}{2}(|u - t| - |u|)$ for all $u, t \in \mathbb{R}$.
2. **Median Regression Score Process** (`PaperLib.Statistics.medianScore`,
   `PaperLib.Statistics.integral_medianScore`, `PaperLib.Statistics.integral_quadForm_medianScore`,
   `PaperLib.Statistics.isTight_medianScore`,
   `PaperLib.Statistics.medianScore_tendstoInDistribution`): exact finite-sample mean and
   quadratic-form expectation, tightness in probability, and multivariate central limit theorem
   $W_n \xrightarrow{d} \mathcal{N}(0, \frac{1}{4} D_0)$.
3. **Locally Uniform Quadratic LAN Expansion** (`PaperLib.Statistics.medianLanObj`,
   `PaperLib.Statistics.convexOn_medianLanObj`,
   `PaperLib.Statistics.medianLanObj_tendstoInMeasure_pointwise`,
   `PaperLib.Statistics.medianLanObj_tendstoInMeasure_uniform`): pointwise-in-probability and
   locally uniform quadratic expansion of the scaled median-regression objective.
4. **Koenker (2005) Theorem 4.1** (`PaperLib.Statistics.koenker_median_bahadur_kiefer`,
   `PaperLib.Statistics.koenker_median_lan_at_argmin`): Bahadur--Kiefer representation
   $\sqrt{n}(\hat{\beta}_n - \beta) - D_1^{-1} W_n \to_P 0$ and random-minimizer LAN evaluation.
5. **Internal Non-Vacuity Check**: a `private` two-dimensional $\mathrm{Laplace}(0, 1)$
   linear-model witness on `Measure.infinitePi` verifying joint satisfiability of the hypotheses.

All theorems in this module are proved under standard Lean axioms.

## References

* K. Knight, *Limiting distributions for $L_1$ regression estimators under general conditions*,
  The Annals of Statistics (1998), `doi:10.1214/aos/1028144858`.
* R. Koenker, *Quantile Regression*, Cambridge University Press (2005),
  `doi:10.1017/cbo9780511754098`.
* R. R. Bahadur, *A Note on Quantiles in Large Samples*, The Annals of Mathematical Statistics
  (1966), `doi:10.1214/aoms/1177699450`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998),
  `doi:10.1017/cbo9780511802256`.
* Michele Lambardi di San Miniato, *Bias-reduced estimation of mean absolute deviation around
  the median*, arXiv:2210.03622 (2022) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.Statistics

public section

/-! ### Part 1: Knight's Identity -/

private lemma knight_remainder_eq (u t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      ((if u ≤ s then (1 : ℝ) else 0) - (if u ≤ 0 then (1 : ℝ) else 0))) =
      if 0 ≤ t then
        (if 0 < u ∧ u ≤ t then t - u else 0)
      else
        (if t < u ∧ u ≤ 0 then u - t else 0) := by
  by_cases ht : 0 ≤ t
  · rw [intervalIntegral.integral_of_le ht]
    simp only [ht, ↓reduceIte]
    by_cases hu0 : u ≤ 0
    · have hnot : ¬ (0 < u ∧ u ≤ t) := fun h ↦ not_lt_of_ge hu0 h.1
      simp only [hnot, ↓reduceIte]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hus : u ≤ s := le_trans hu0 hs.1.le
      simp [hu0, hus]
    · push Not at hu0
      by_cases hut : u ≤ t
      · simp only [hu0, hut, and_self, ↓reduceIte]
        have hEq : Set.EqOn
            (fun s : ℝ ↦ (if u ≤ s then (1 : ℝ) else 0) - (if u ≤ 0 then (1 : ℝ) else 0))
            ((Set.Icc u t).indicator (fun _ ↦ (1 : ℝ))) (Set.Ioc 0 t) := by
          intro s hs
          simp only [not_le_of_gt hu0, ↓reduceIte, sub_zero, Set.indicator_apply]
          by_cases hus : u ≤ s
          · simp [hus, hs.2]
          · simp [hus]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq,
          setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
        have hinter : Set.Ioc 0 t ∩ Set.Icc u t = Set.Icc u t :=
          Set.inter_eq_right.mpr fun s hs ↦ ⟨lt_of_lt_of_le hu0 hs.1, hs.2⟩
        rw [hinter, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      · push Not at hut
        have hnot : ¬ (0 < u ∧ u ≤ t) := fun h ↦ not_lt_of_ge h.2 hut
        simp only [hnot, ↓reduceIte]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have h1 : ¬ u ≤ s := not_le_of_gt (lt_of_le_of_lt hs.2 hut)
        have h2 : ¬ u ≤ 0 := not_le_of_gt hu0
        simp [h1, h2]
  · push Not at ht
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht.le]
    simp only [not_le_of_gt ht, ↓reduceIte]
    by_cases hu0 : u ≤ 0
    · by_cases htu : t < u
      · simp only [htu, hu0, and_self, ↓reduceIte]
        have hEq : Set.EqOn
            (fun s : ℝ ↦ (if u ≤ s then (1 : ℝ) else 0) - 1)
            ((Set.Ioo t u).indicator (fun _ ↦ (-1 : ℝ))) (Set.Ioc t 0) := by
          intro s hs
          simp only [Set.indicator_apply]
          by_cases hus : u ≤ s
          · have hnot : ¬ (t < s ∧ s < u) := fun h ↦ not_lt_of_ge hus h.2
            simp [hus, hnot]
          · push Not at hus
            have hnot : ¬ u ≤ s := not_le_of_gt hus
            simp [hnot, hs.1, hus]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq,
          setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
        have hinter : Set.Ioc t 0 ∩ Set.Ioo t u = Set.Ioo t u :=
          Set.inter_eq_right.mpr fun s hs ↦ ⟨hs.1, le_trans hs.2.le hu0⟩
        rw [hinter, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
        ring
      · push Not at htu
        have hnot : ¬ (t < u ∧ u ≤ 0) := fun h ↦ not_le_of_gt h.1 htu
        simp only [hnot, ↓reduceIte]
        have hzero : ∫ s in Set.Ioc t 0,
            ((if u ≤ s then (1 : ℝ) else 0) - (if u ≤ 0 then (1 : ℝ) else 0)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          have hus : u ≤ s := le_trans htu hs.1.le
          simp [hus, hu0]
        rw [hzero, neg_zero]
    · push Not at hu0
      have hnot : ¬ (t < u ∧ u ≤ 0) := fun h ↦ not_lt_of_ge h.2 hu0
      simp only [hnot, ↓reduceIte]
      have hzero : ∫ s in Set.Ioc t 0,
          ((if u ≤ s then (1 : ℝ) else 0) - (if u ≤ 0 then (1 : ℝ) else 0)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have h1 : ¬ u ≤ s := not_le_of_gt (lt_of_le_of_lt hs.2 hu0)
        have h2 : ¬ u ≤ 0 := not_le_of_gt hu0
        simp [h1, h2]
      rw [hzero, neg_zero]

private lemma knight_remainder_nonneg (u t : ℝ) :
    0 ≤ ∫ s in (0 : ℝ)..t,
      ((if u ≤ s then (1 : ℝ) else 0) - (if u ≤ 0 then (1 : ℝ) else 0)) := by
  rw [knight_remainder_eq]
  split_ifs with h1 h2 h3
  · linarith [h2.2]
  · exact le_rfl
  · linarith [h3.1]
  · exact le_rfl

private lemma knight_remainder_le_abs (u t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      ((if u ≤ s then (1 : ℝ) else 0) - (if u ≤ 0 then (1 : ℝ) else 0))) ≤ |t| := by
  rw [knight_remainder_eq]
  split_ifs with h1 h2 h3
  · rw [abs_of_nonneg h1]; linarith [h2.1]
  · exact abs_nonneg t
  · rw [abs_of_neg (not_le.mp h1)]; linarith [h3.2]
  · exact abs_nonneg t

/-- **Knight's (1998) Identity** for the $\tau = 1/2$ check-loss increment: for all
$u, t \in \mathbb{R}$,
$\frac{1}{2}(|u - t| - |u|) = -t(\frac{1}{2} - \mathbf{1}_{u \le 0}) +
\int_0^t (\mathbf{1}_{u \le s} - \mathbf{1}_{u \le 0})\, ds$. -/
theorem knightIdentity (u t : ℝ) :
    (1 / 2 : ℝ) * (|u - t| - |u|) =
      -t * ((1 / 2 : ℝ) - (if u ≤ 0 then (1 : ℝ) else 0)) +
        ∫ s in (0 : ℝ)..t,
          ((if u ≤ s then (1 : ℝ) else 0) - (if u ≤ 0 then (1 : ℝ) else 0)) := by
  rw [knight_remainder_eq]
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    by_cases hu0 : u ≤ 0
    · have hnot : ¬ (0 < u ∧ u ≤ t) := fun h ↦ not_lt_of_ge hu0 h.1
      simp only [hu0, hnot, ↓reduceIte]
      rw [abs_of_nonpos hu0, abs_of_nonpos (by linarith : u - t ≤ 0)]
      ring
    · push Not at hu0
      have hnot0 : ¬ u ≤ 0 := not_le_of_gt hu0
      simp only [hnot0, ↓reduceIte]
      rw [abs_of_pos hu0]
      by_cases hut : u ≤ t
      · simp only [hu0, hut, and_self, ↓reduceIte]
        rw [abs_of_nonpos (by linarith : u - t ≤ 0)]
        ring
      · push Not at hut
        have hnot : ¬ (0 < u ∧ u ≤ t) := fun h ↦ not_lt_of_ge h.2 hut
        simp only [hnot, ↓reduceIte]
        rw [abs_of_pos (by linarith : 0 < u - t)]
        ring
  · push Not at ht
    simp only [not_le_of_gt ht, ↓reduceIte]
    by_cases hu0 : u ≤ 0
    · simp only [hu0, ↓reduceIte]
      rw [abs_of_nonpos hu0]
      by_cases htu : t < u
      · simp only [htu, and_self, ↓reduceIte]
        rw [abs_of_pos (by linarith : 0 < u - t)]
        ring
      · push Not at htu
        simp only [not_lt_of_ge htu, false_and, ↓reduceIte]
        rw [abs_of_nonpos (by linarith : u - t ≤ 0)]
        ring
    · push Not at hu0
      have hnot0 : ¬ u ≤ 0 := not_le_of_gt hu0
      simp only [hnot0, and_false, ↓reduceIte]
      rw [abs_of_pos hu0, abs_of_pos (by linarith : 0 < u - t)]
      ring

/-! ### Part 2: Median Regression Score Vector -/

/-- Normalized median-regression score vector
$W_n(\omega) = n^{-1/2} \sum_{i < n} (\frac{1}{2} - \mathbf{1}_{\epsilon_i(\omega) \le 0}) x_i$. -/
noncomputable def medianScore {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  (Real.sqrt (n : ℝ))⁻¹ •
    ∑ i ∈ Finset.range n,
      ((1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)) • x i

/-- Definitional unfolding of `medianScore`. -/
theorem medianScore_def {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    medianScore n x ε ω =
      (Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n,
          ((1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)) • x i := by rfl

private lemma measurable_signIndicator {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) :
    Measurable (fun ω ↦ (1 / 2 : ℝ) - (if f ω ≤ 0 then (1 : ℝ) else 0)) := by
  have h1 : Measurable (fun ω ↦ if f ω ≤ 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le hf measurable_const) measurable_const measurable_const
  exact measurable_const.sub h1

/-- Measurability of the median-regression score vector `medianScore`. -/
theorem measurable_medianScore {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) {ε : ℕ → Ω → ℝ} (hε : ∀ i, Measurable (ε i)) :
    Measurable (medianScore n x ε) := by
  have hsum : Measurable (fun ω ↦ ∑ i ∈ Finset.range n,
      ((1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)) • x i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_signIndicator (hε i)).smul_const (x i)
  exact hsum.const_smul (Real.sqrt (n : ℝ))⁻¹

private lemma integral_signIndicator_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hmed : P.real {ω | f ω ≤ 0} = 1 / 2) :
    ∫ ω, ((1 / 2 : ℝ) - (if f ω ≤ 0 then (1 : ℝ) else 0)) ∂P = 0 := by
  have hset : MeasurableSet {ω | f ω ≤ 0} := measurableSet_le hf measurable_const
  have hind : (fun ω ↦ if f ω ≤ 0 then (1 : ℝ) else 0) =
      Set.indicator {ω | f ω ≤ 0} (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [Set.indicator_apply]
  have hint_ind : Integrable (fun ω ↦ if f ω ≤ 0 then (1 : ℝ) else 0) P := by
    rw [hind]; exact (integrable_const (1 : ℝ)).indicator hset
  rw [integral_sub (integrable_const _) hint_ind, integral_const, smul_eq_mul,
    probReal_univ, one_mul, hind, integral_indicator_const _ hset, smul_eq_mul, mul_one,
    hmed, sub_self]

private lemma signIndicator_sq (u : ℝ) :
    ((1 / 2 : ℝ) - (if u ≤ 0 then (1 : ℝ) else 0)) ^ 2 = 1 / 4 := by
  split_ifs <;> norm_num

private lemma inner_toEuclideanLin_eq_sum {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ∑ i : Fin p, (∑ j : Fin p, A i j * v j) * u i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (A.toEuclideanLin v) i = ∑ j : Fin p, A i j * v j := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
  change (A.toEuclideanLin v) i * u i = _
  rw [h]

private lemma vecMulVec_inner_eq_sq {p : ℕ} (v u : EuclideanSpace ℝ (Fin p)) :
    ⟪u, (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin u⟫_ℝ = ⟪v, u⟫_ℝ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum]
  simp only [Matrix.vecMulVec_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_mul_vecMulVec_eq_inner {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    (A * Matrix.vecMulVec v.ofLp v.ofLp).trace = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_mul_empiricalGram {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p)) :
    (A * ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (x i).ofLp (x i).ofLp)).trace =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ⟪x i, A.toEuclideanLin (x i)⟫_ℝ := by
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ trace_mul_vecMulVec_eq_inner A (x i)

private lemma inner_empiricalGram_eq {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin p)) :
    ⟪u, ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (x i).ofLp (x i).ofLp).toEuclideanLin u⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ⟪x i, u⟫_ℝ ^ 2 := by
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    real_inner_smul_right, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ vecMulVec_inner_eq_sq (x i) u

private lemma continuous_inner_toEuclideanLin {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦ ⟪u, M.toEuclideanLin u⟫_ℝ) := by
  have heq : (fun M : Matrix (Fin p) (Fin p) ℝ ↦ ⟪u, M.toEuclideanLin u⟫_ℝ) =
      fun M ↦ ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫_ℝ := by
    ext M; rw [Matrix.toEuclideanCLM_apply]
  rw [heq]
  exact continuous_const.inner
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin p)) u).continuous.comp
      (Matrix.continuous_toEuclideanCLM (ι := Fin p) (𝕜 := ℝ)))

private lemma continuous_matrix_trace {p : ℕ} :
    Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.trace) := by
  simp only [Matrix.trace, Matrix.diag]
  induction (Finset.univ : Finset (Fin p)) using Finset.cons_induction with
  | empty => simpa using (continuous_const : Continuous fun _ : Matrix (Fin p) (Fin p) ℝ ↦ (0 : ℝ))
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    have ha_cont : Continuous fun M : Matrix (Fin p) (Fin p) ℝ ↦ M a a :=
      (continuous_apply a).comp
        (continuous_apply a : Continuous fun M : Matrix (Fin p) (Fin p) ℝ ↦ M a)
    exact ha_cont.add ih

/-- Exact finite-sample zero expectation of the median-regression score vector:
$\mathbb{E}[W_n] = 0$. -/
theorem integral_medianScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) {ε : ℕ → Ω → ℝ}
    (hε : ∀ i, Measurable (ε i))
    (hmed : ∀ i, P.real {ω | ε i ω ≤ 0} = 1 / 2) :
    ∫ ω, medianScore n x ε ω ∂P = 0 := by
  simp only [medianScore_def, integral_smul]
  have hint : ∀ i ∈ Finset.range n,
      Integrable (fun ω ↦ ((1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)) • x i) P := by
    intro i _
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ ((1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)) • x i) P :=
      ((measurable_signIndicator (hε i)).smul_const (x i)).aestronglyMeasurable
    refine Integrable.of_bound hmeas ((1 / 2 : ℝ) * ‖x i‖) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |(1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)| = 1 / 2 := by
      split_ifs <;> norm_num
    rw [habs]
  rw [integral_finsetSum _ hint]
  have hzero : ∀ i ∈ Finset.range n,
      ∫ ω, ((1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)) • x i ∂P = 0 := by
    intro i _
    rw [integral_smul_const, integral_signIndicator_eq_zero (hε i) (hmed i), zero_smul]
  rw [Finset.sum_eq_zero hzero, smul_zero]

/-- Exact finite-sample expectation of any quadratic form in the median-regression score vector:
$\mathbb{E}[\langle W_n, A W_n \rangle] = \frac{1}{4 n} \sum_{i < n} \langle x_i, A x_i \rangle
= \frac{1}{4} \mathrm{tr}(A D_{0,n})$. -/
theorem integral_quadForm_medianScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) {ε : ℕ → Ω → ℝ}
    (A : Matrix (Fin p) (Fin p) ℝ)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hmed : ∀ i, P.real {ω | ε i ω ≤ 0} = 1 / 2) :
    ∫ ω, ⟪medianScore n x ε ω, A.toEuclideanLin (medianScore n x ε ω)⟫_ℝ ∂P =
      (1 / 4 : ℝ) * (A * ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
        Matrix.vecMulVec (x i).ofLp (x i).ofLp)).trace := by
  let s : ℕ → Ω → ℝ := fun i ω ↦ (1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)
  have hs_meas : ∀ i, Measurable (s i) := fun i ↦ measurable_signIndicator (hε i)
  have hs_abs : ∀ i ω, |s i ω| = 1 / 2 := fun i ω ↦ by simp only [s]; split_ifs <;> norm_num
  have hexpand : ∀ ω, ⟪medianScore n x ε ω, A.toEuclideanLin (medianScore n x ε ω)⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (s i ω * s j ω) * ⟪x i, A.toEuclideanLin (x j)⟫_ℝ := fun ω ↦ by
    have hinv_sq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    calc ⟪medianScore n x ε ω, A.toEuclideanLin (medianScore n x ε ω)⟫_ℝ
        = (Real.sqrt (n : ℝ))⁻¹ * ((Real.sqrt (n : ℝ))⁻¹ *
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              (s i ω * s j ω) * ⟪x i, A.toEuclideanLin (x j)⟫_ℝ) := by
          simp only [medianScore_def, map_smul, map_sum, real_inner_smul_left,
            real_inner_smul_right, sum_inner, inner_sum, s]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (s i ω * s j ω) * ⟪x i, A.toEuclideanLin (x j)⟫_ℝ := by
          rw [← mul_assoc, hinv_sq]
  simp_rw [hexpand]
  rw [integral_const_mul]
  have hint_ij : ∀ i j,
      Integrable (fun ω ↦ (s i ω * s j ω) * ⟪x i, A.toEuclideanLin (x j)⟫_ℝ) P :=
    fun i j ↦ Integrable.of_bound
      (((hs_meas i).mul (hs_meas j)).mul_const _).aestronglyMeasurable
      ((1 / 4 : ℝ) * |⟪x i, A.toEuclideanLin (x j)⟫_ℝ|)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, hs_abs i ω, hs_abs j ω]; norm_num)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  have hrow : ∀ i ∈ Finset.range n,
      ∫ ω, (∑ j ∈ Finset.range n, (s i ω * s j ω) * ⟪x i, A.toEuclideanLin (x j)⟫_ℝ) ∂P =
        (1 / 4 : ℝ) * ⟪x i, A.toEuclideanLin (x i)⟫_ℝ := by
    intro i hi
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    rw [Finset.sum_eq_single i]
    · have hsq : ∀ ω, (s i ω * s i ω) * ⟪x i, A.toEuclideanLin (x i)⟫_ℝ =
          (1 / 4 : ℝ) * ⟪x i, A.toEuclideanLin (x i)⟫_ℝ := fun ω ↦ by
        have h := signIndicator_sq (ε i ω)
        simp only [s, sq] at h ⊢
        rw [h]
      simp_rw [hsq]
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    · intro j _ hji
      rw [integral_mul_const]
      have hind_ij : IndepFun (s i) (s j) P :=
        (hindep.indepFun hji.symm).comp
          (measurable_signIndicator measurable_id) (measurable_signIndicator measurable_id)
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind_ij (hs_meas i).aestronglyMeasurable
        (hs_meas j).aestronglyMeasurable,
        integral_signIndicator_eq_zero (hε i) (hmed i), zero_mul, zero_mul]
    · intro hni; exact (hni hi).elim
  rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum, trace_mul_empiricalGram]
  ring

/-- Tightness in probability of the median-regression score vector `medianScore` whenever the
empirical Gram matrix converges. -/
theorem isTight_medianScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {ε : ℕ → Ω → ℝ}
    {D₀ : Matrix (Fin p) (Fin p) ℝ}
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hmed : ∀ i, P.real {ω | ε i ω ≤ 0} = 1 / 2)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀)) :
    ∀ γ : ℝ, 0 < γ → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, P.real {ω | M < ‖medianScore n x ε ω‖} ≤ γ := by
  have htr : Tendsto (fun n : ℕ ↦
      (1 / 4 : ℝ) * ((1 : Matrix (Fin p) (Fin p) ℝ) *
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)).trace)
      atTop (𝓝 ((1 / 4 : ℝ) * D₀.trace)) := by
    have hcont : Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (1 / 4 : ℝ) * M.trace) :=
      continuous_const.mul continuous_matrix_trace
    have hlim := (hcont.tendsto D₀).comp hD₀
    exact hlim.congr fun n ↦ by simp [one_mul]
  have hC_ev : ∀ᶠ n in atTop,
      ∫ ω, ‖medianScore n x ε ω‖ ^ 2 ∂P ≤ |(1 / 4 : ℝ) * D₀.trace| + 1 := by
    filter_upwards [(tendsto_order.mp htr).2 (|(1 / 4 : ℝ) * D₀.trace| + 1)
      (by linarith [le_abs_self ((1 / 4 : ℝ) * D₀.trace)])] with n hn
    have hnorm : ∫ ω, ‖medianScore n x ε ω‖ ^ 2 ∂P =
        ∫ ω, ⟪medianScore n x ε ω,
          (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (medianScore n x ε ω)⟫_ℝ ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      have h1 : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (medianScore n x ε ω) =
          medianScore n x ε ω := by
        ext i
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
        simp [Matrix.one_apply]
      dsimp only
      rw [h1, real_inner_self_eq_norm_sq]
    rw [hnorm, integral_quadForm_medianScore n x 1 hε hindep hmed]
    exact hn.le
  intro γ hγ
  set B : ℝ := |(1 / 4 : ℝ) * D₀.trace| + 1
  refine ⟨Real.sqrt (B / γ) + 1, by positivity, ?_⟩
  filter_upwards [hC_ev] with n hBn
  set M : ℝ := Real.sqrt (B / γ) + 1
  have hM_pos : 0 < M := by positivity
  have hM_sq : B / γ ≤ M ^ 2 := by
    have h1 : Real.sqrt (B / γ) ≤ M := by linarith
    have h2 : (Real.sqrt (B / γ)) ^ 2 ≤ M ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg (B / γ)]) h1
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hint : Integrable (fun ω ↦ ‖medianScore n x ε ω‖ ^ 2) P := by
    have hmeas : Measurable (fun ω ↦ ‖medianScore n x ε ω‖ ^ 2) :=
      ((continuous_pow 2).comp continuous_norm).measurable.comp (measurable_medianScore n x hε)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * ‖x i‖) ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖medianScore n x ε ω‖ ≤
        (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * ‖x i‖ := by
      simp only [medianScore_def, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |(1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)| = 1 / 2 := by
        split_ifs <;> norm_num
      rw [habs]
    exact sq_le_sq' (by linarith [norm_nonneg (medianScore n x ε ω)]) hle
  have hsub : {ω | M < ‖medianScore n x ε ω‖} ⊆ {ω | M ^ 2 ≤ ‖medianScore n x ε ω‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (sq_lt_sq' (by linarith) hω).le
  have hreal : M ^ 2 * P.real {ω | M ^ 2 ≤ ‖medianScore n x ε ω‖ ^ 2} ≤
      ∫ ω, ‖medianScore n x ε ω‖ ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ sq_nonneg ‖medianScore n x ε ω‖) hint (M ^ 2)
  have hle_M : P.real {ω | M < ‖medianScore n x ε ω‖} ≤ B / M ^ 2 := by
    rw [le_div_iff₀ (pow_pos hM_pos 2)]
    calc P.real {ω | M < ‖medianScore n x ε ω‖} * M ^ 2
        ≤ P.real {ω | M ^ 2 ≤ ‖medianScore n x ε ω‖ ^ 2} * M ^ 2 :=
          mul_le_mul_of_nonneg_right (measureReal_mono hsub) (sq_nonneg M)
      _ = M ^ 2 * P.real {ω | M ^ 2 ≤ ‖medianScore n x ε ω‖ ^ 2} := mul_comm _ _
      _ ≤ ∫ ω, ‖medianScore n x ε ω‖ ^ 2 ∂P := hreal
      _ ≤ B := hBn
  exact le_trans hle_M ((div_le_iff₀ (pow_pos hM_pos 2)).mpr (by
    have := (div_le_iff₀ hγ).mp hM_sq; linarith))

/-- **Multivariate CLT for the Median-Regression Score Vector**: under i.i.d. zero-median errors,
converging empirical Gram matrix $D_{0,n} \to D_0$ (`D₀.PosSemidef`), and the Noether condition
$\max_{i < n} \|x_i\| / \sqrt{n} \to 0$,
$W_n \xrightarrow{d} \mathcal{N}(0, \frac{1}{4} D_0)$. -/
theorem medianScore_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {ε : ℕ → Ω → ℝ}
    {D₀ : Matrix (Fin p) (Fin p) ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hD₀_psd : D₀.PosSemidef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hZ : HasLaw Z (multivariateGaussian 0 ((1 / 4 : ℝ) • D₀)) P') :
    TendstoInDistribution (fun n ω ↦ medianScore n x ε ω) atTop Z (fun _ ↦ P) P' := by
  have hS : ((1 / 4 : ℝ) • D₀).PosSemidef := hD₀_psd.smul (by norm_num)
  rw [tendstoInDistribution_multivariateGaussian_iff hS
    (fun n ↦ (measurable_medianScore n x hε).aemeasurable) hZ]
  intro u
  set v : ℝ≥0 :=
    ⟨u.ofLp ⬝ᵥ ((1 / 4 : ℝ) • D₀).mulVec u.ofLp, hS.dotProduct_mulVec_nonneg u.ofLp⟩
  let X : ℕ → Ω → ℝ := fun i ω ↦ 2 * ((1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0))
  let c : ℕ → ℕ → ℝ := fun n i ↦ ⟪x i, u⟫_ℝ / (2 * Real.sqrt (n : ℝ))
  have hX_eq : (fun n ω ↦ ⟪medianScore n x ε ω, u⟫_ℝ) =
      (fun n ω ↦ ∑ i ∈ Finset.range n, c n i * X i ω) := by
    ext n ω
    simp only [medianScore_def, real_inner_smul_left, sum_inner, c, X]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hX_eq, inner_zero_left]
  have hX0 : ∫ ω, X 0 ω ∂P = 0 := by
    simp only [X, integral_const_mul, integral_signIndicator_eq_zero (hε 0) hmed, mul_zero]
  have hX1 : ∫ ω, X 0 ω ^ 2 ∂P = 1 := by
    have hsq : ∀ ω, X 0 ω ^ 2 = 1 := fun ω ↦ by
      simp only [X]; split_ifs <;> norm_num
    simp_rw [hsq]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hX_meas_fn : Measurable (fun t : ℝ ↦ 2 * ((1 / 2 : ℝ) - (if t ≤ 0 then (1 : ℝ) else 0))) :=
    measurable_const.mul (measurable_signIndicator measurable_id)
  have hX_indep : iIndepFun X P := hindep.comp (fun _ ↦ _) (fun _ ↦ hX_meas_fn)
  have hX_ident : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦ (hident j).comp hX_meas_fn
  have hc_sq : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, c n i ^ 2) atTop (𝓝 (v : ℝ)) := by
    have hlim : Tendsto (fun n : ℕ ↦
        (1 / 4 : ℝ) * ⟪u, ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          Matrix.vecMulVec (x i).ofLp (x i).ofLp).toEuclideanLin u⟫_ℝ)
        atTop (𝓝 ((1 / 4 : ℝ) * ⟪u, D₀.toEuclideanLin u⟫_ℝ)) :=
      ((continuous_const.mul (continuous_inner_toEuclideanLin u)).tendsto D₀).comp hD₀
    have hv_eq : (1 / 4 : ℝ) * ⟪u, D₀.toEuclideanLin u⟫_ℝ = (v : ℝ) := by
      rw [inner_toEuclideanLin_eq_sum]
      change (1 / 4 : ℝ) * ∑ i : Fin p, (∑ j : Fin p, D₀ i j * u j) * u i =
        u.ofLp ⬝ᵥ ((1 / 4 : ℝ) • D₀).mulVec u.ofLp
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← hv_eq]
    refine hlim.congr fun n ↦ ?_
    rw [inner_empiricalGram_eq]
    have hsq_term : ∀ i, c n i ^ 2 = (1 / 4 : ℝ) * (n : ℝ)⁻¹ * ⟪x i, u⟫_ℝ ^ 2 := fun i ↦ by
      simp only [c, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    simp_rw [hsq_term, ← Finset.mul_sum]
    ring
  have hc_max : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, |c n i| ≤ η := by
    intro η hη
    have hden : 0 < ‖u‖ + 1 := by positivity
    filter_upwards [hNoether (2 * η / (‖u‖ + 1)) (by positivity)] with n hn i hi
    have hcs : |⟪x i, u⟫_ℝ| ≤ ‖x i‖ * ‖u‖ := abs_real_inner_le_norm (x i) u
    have hle : |c n i| ≤ (‖u‖ / 2) * (‖x i‖ / Real.sqrt (n : ℝ)) := by
      simp only [c, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h0 : 0 ≤ 2 * Real.sqrt (n : ℝ) := by positivity
      calc |⟪x i, u⟫_ℝ| / (2 * Real.sqrt (n : ℝ))
          ≤ (‖x i‖ * ‖u‖) / (2 * Real.sqrt (n : ℝ)) := div_le_div_of_nonneg_right hcs h0
        _ = (‖u‖ / 2) * (‖x i‖ / Real.sqrt (n : ℝ)) := by ring
    calc |c n i|
        ≤ (‖u‖ / 2) * (‖x i‖ / Real.sqrt (n : ℝ)) := hle
      _ ≤ (‖u‖ / 2) * (2 * η / (‖u‖ + 1)) :=
          mul_le_mul_of_nonneg_left (hn i hi) (by positivity)
      _ = (‖u‖ / (‖u‖ + 1)) * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right
          ((div_le_one hden).mpr (by linarith)) hη.le
      _ = η := one_mul η
  exact tendstoInDistribution_sum_mul_of_identDistrib (k := id) hX0 hX1 hX_indep hX_ident
    hc_sq hc_max ⟨aemeasurable_id, Measure.map_id⟩

/-! ### Part 3: Locally Uniform Quadratic LAN Expansion -/

/-- Scaled median-regression objective process in the local parameter
$\delta = \sqrt{n}(b - \beta)$:
$Z_n(\delta) = \frac{1}{2} \sum_{i < n} (|\gamma \epsilon_i - \langle x_i, n^{-1/2} \delta \rangle|
- |\gamma \epsilon_i|)$. -/
noncomputable def medianLanObj {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℝ) (ε : ℕ → Ω → ℝ)
    (δ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
    (|γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • δ⟫_ℝ| - |γ * ε i ω|)

/-- Definitional unfolding of `medianLanObj`. -/
theorem medianLanObj_def {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℝ) (ε : ℕ → Ω → ℝ)
    (δ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    medianLanObj n x γ ε δ ω =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
        (|γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • δ⟫_ℝ| - |γ * ε i ω|) := by rfl

/-- Sample-path convexity of `medianLanObj` in the local parameter $\delta$. -/
theorem convexOn_medianLanObj {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℝ) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    ConvexOn ℝ Set.univ (fun δ ↦ medianLanObj n x γ ε δ ω) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [medianLanObj_def, smul_eq_mul]
  have hrhs : a * ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
        (|γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • u⟫_ℝ| - |γ * ε i ω|)) +
      b * ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
        (|γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • v⟫_ℝ| - |γ * ε i ω|)) =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range n,
        (a * (|γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • u⟫_ℝ| - |γ * ε i ω|) +
          b * (|γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • v⟫_ℝ| - |γ * ε i ω|)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
  have hlin : γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • (a • u + b • v)⟫_ℝ =
      a * (γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • u⟫_ℝ) +
        b * (γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • v⟫_ℝ) := by
    simp only [smul_add, inner_add_right, smul_comm (Real.sqrt (n : ℝ))⁻¹,
      real_inner_smul_right]
    have h1 : γ * ε i ω = (a + b) * (γ * ε i ω) := by rw [hab, one_mul]
    linarith
  have htri : |γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • (a • u + b • v)⟫_ℝ| ≤
      a * |γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • u⟫_ℝ| +
        b * |γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • v⟫_ℝ| := by
    rw [hlin]
    calc |a * (γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • u⟫_ℝ) +
            b * (γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • v⟫_ℝ)|
        ≤ |a * (γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • u⟫_ℝ)| +
            |b * (γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • v⟫_ℝ)| := abs_add_le _ _
      _ = a * |γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • u⟫_ℝ| +
            b * |γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • v⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hab_abs : |γ * ε i ω| = a * |γ * ε i ω| + b * |γ * ε i ω| := by
    rw [← add_mul, hab, one_mul]
  linarith

private lemma measurable_knightRem {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (fun ω ↦ ∫ s in (0 : ℝ)..t,
      ((if f ω ≤ s then (1 : ℝ) else 0) - (if f ω ≤ 0 then (1 : ℝ) else 0))) := by
  have heq : (fun ω ↦ ∫ s in (0 : ℝ)..t,
      ((if f ω ≤ s then (1 : ℝ) else 0) - (if f ω ≤ 0 then (1 : ℝ) else 0))) =
      fun ω ↦ if 0 ≤ t then (if 0 < f ω ∧ f ω ≤ t then t - f ω else 0)
        else (if t < f ω ∧ f ω ≤ 0 then f ω - t else 0) := by
    ext ω; exact knight_remainder_eq (f ω) t
  rw [heq]
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    exact Measurable.ite ((measurableSet_lt measurable_const hf).inter
      (measurableSet_le hf measurable_const)) (measurable_const.sub hf) measurable_const
  · simp only [ht, ↓reduceIte]
    exact Measurable.ite ((measurableSet_lt measurable_const hf).inter
      (measurableSet_le hf measurable_const)) (hf.sub measurable_const) measurable_const

private lemma integral_knightRem_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ t : ℝ} (hγ : 0 < γ)
    {e : Ω → ℝ} (he : Measurable e) :
    ∫ ω, (∫ s in (0 : ℝ)..t,
      ((if γ * e ω ≤ s then (1 : ℝ) else 0) - (if γ * e ω ≤ 0 then (1 : ℝ) else 0))) ∂P =
      ∫ s in (0 : ℝ)..t, (P.real {ω | e ω ≤ s / γ} - P.real {ω | e ω ≤ 0}) := by
  let g : ℝ → Ω → ℝ := fun s ω ↦
    (if γ * e ω ≤ s then (1 : ℝ) else 0) - (if γ * e ω ≤ 0 then (1 : ℝ) else 0)
  have hg_meas : Measurable (Function.uncurry g) := by
    have h1 : Measurable (fun p : ℝ × Ω ↦ if γ * e p.2 ≤ p.1 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le (measurable_const.mul (he.comp measurable_snd))
        measurable_fst) measurable_const measurable_const
    have h2 : Measurable (fun p : ℝ × Ω ↦ if γ * e p.2 ≤ 0 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le (measurable_const.mul (he.comp measurable_snd))
        measurable_const) measurable_const measurable_const
    exact h1.sub h2
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hg_int :
      Integrable (Function.uncurry g) ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod P) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 2 (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [Function.uncurry, g]
    split_ifs <;> norm_num
  rw [← intervalIntegral_integral_swap hg_int]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hle_iff : ∀ s' : ℝ, {ω | γ * e ω ≤ s'} = {ω | e ω ≤ s' / γ} := fun s' ↦ by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [le_div_iff₀ hγ, mul_comm]
  have hint_ind : ∀ s' : ℝ,
      ∫ ω, (if γ * e ω ≤ s' then (1 : ℝ) else 0) ∂P = P.real {ω | e ω ≤ s' / γ} := fun s' ↦ by
    have hset : MeasurableSet {ω | γ * e ω ≤ s'} :=
      measurableSet_le (measurable_const.mul he) measurable_const
    have hind : (fun ω ↦ if γ * e ω ≤ s' then (1 : ℝ) else 0) =
        Set.indicator {ω | γ * e ω ≤ s'} (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    rw [hind, integral_indicator_const _ hset, smul_eq_mul, mul_one, hle_iff s']
  have hint_m : ∀ s' : ℝ, Integrable (fun ω ↦ if γ * e ω ≤ s' then (1 : ℝ) else 0) P := fun s' ↦ by
    have hset : MeasurableSet {ω | γ * e ω ≤ s'} :=
      measurableSet_le (measurable_const.mul he) measurable_const
    have hind : (fun ω ↦ if γ * e ω ≤ s' then (1 : ℝ) else 0) =
        Set.indicator {ω | γ * e ω ≤ s'} (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    rw [hind]; exact (integrable_const (1 : ℝ)).indicator hset
  change ∫ ω, ((if γ * e ω ≤ s then (1 : ℝ) else 0) - (if γ * e ω ≤ 0 then (1 : ℝ) else 0)) ∂P = _
  rw [integral_sub (hint_m s) (hint_m 0), hint_ind s, hint_ind 0, zero_div]

private lemma abs_integral_cdf_sub_quad_le {F : ℝ → ℝ} {f0 γ ε ρ t : ℝ}
    (hγ : 0 < γ) (hε : 0 ≤ ε) (ht : |t| ≤ γ * ρ)
    (hF_meas : Measurable F)
    (hF_approx : ∀ r : ℝ, |r| ≤ ρ → |F r - F 0 - f0 * r| ≤ ε * |r|) :
    |(∫ s in (0 : ℝ)..t, (F (s / γ) - F 0)) - (f0 / (2 * γ)) * t ^ 2| ≤
      (ε / (2 * γ)) * t ^ 2 := by
  have hlin : ∫ s in (0 : ℝ)..t, (f0 / γ) * s = (f0 / (2 * γ)) * t ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hF_int : IntervalIntegrable (fun s ↦ F (s / γ) - F 0) volume 0 t := by
    have hbd : ∀ s ∈ Set.uIcc (0 : ℝ) t, |F (s / γ) - F 0| ≤ (|f0| + ε) * ρ := by
      intro s hs
      have hs_abs : |s| ≤ |t| := by
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
      have hr : |s / γ| ≤ ρ := by
        rw [abs_div, abs_of_pos hγ, div_le_iff₀ hγ]; linarith
      have ha := hF_approx (s / γ) hr
      have htri : |F (s / γ) - F 0| ≤ |F (s / γ) - F 0 - f0 * (s / γ)| + |f0 * (s / γ)| := by
        simpa only [sub_add_cancel] using abs_add_le (F (s / γ) - F 0 - f0 * (s / γ)) (f0 * (s / γ))
      rw [abs_mul] at htri
      have h1 : |f0| * |s / γ| ≤ |f0| * ρ := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
      have h2 : ε * |s / γ| ≤ ε * ρ := mul_le_mul_of_nonneg_left hr hε
      linarith
    have hmeas : Measurable (fun s : ℝ ↦ F (s / γ) - F 0) :=
      (hF_meas.comp (measurable_id.div_const γ)).sub measurable_const
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
      hmeas.aestronglyMeasurable ((|f0| + ε) * ρ) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Real.norm_eq_abs]
    exact hbd s (Set.uIoc_subset_uIcc hs)
  have hlin_int : IntervalIntegrable (fun s : ℝ ↦ (f0 / γ) * s) volume 0 t :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 t
  rw [← hlin, ← intervalIntegral.integral_sub hF_int hlin_int]
  by_cases ht0 : 0 ≤ t
  · have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        ‖(F (s / γ) - F 0) - (f0 / γ) * s‖ ≤ (ε / γ) * s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hr : |s / γ| ≤ ρ := by
        rw [abs_div, abs_of_pos hγ, abs_of_nonneg hs0, div_le_iff₀ hγ]
        rw [abs_of_nonneg ht0] at ht; linarith [hs.2]
      have ha := hF_approx (s / γ) hr
      rw [abs_div, abs_of_pos hγ, abs_of_nonneg hs0] at ha
      rw [Real.norm_eq_abs]
      have heq1 : F (s / γ) - F 0 - f0 / γ * s = F (s / γ) - F 0 - f0 * (s / γ) := by ring
      rw [heq1]; linarith [show ε * (s / γ) = ε / γ * s by ring]
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht0
      (Eventually.of_forall hbound)
      ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 t)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_id] at hle
    linarith [show ε / γ * ((t ^ 2 - 0 ^ 2) / 2) = ε / (2 * γ) * t ^ 2 by ring]
  · push Not at ht0
    rw [intervalIntegral.integral_symm, abs_neg]
    have hbound : ∀ s ∈ Set.Ioc t (0 : ℝ),
        ‖(F (s / γ) - F 0) - (f0 / γ) * s‖ ≤ (ε / γ) * (-s) := by
      intro s hs
      have hs0 : s ≤ 0 := hs.2
      have hr : |s / γ| ≤ ρ := by
        rw [abs_div, abs_of_pos hγ, abs_of_nonpos hs0, div_le_iff₀ hγ]
        rw [abs_of_neg ht0] at ht; linarith [hs.1]
      have ha := hF_approx (s / γ) hr
      rw [abs_div, abs_of_pos hγ, abs_of_nonpos hs0] at ha
      rw [Real.norm_eq_abs]
      have heq1 : F (s / γ) - F 0 - f0 / γ * s = F (s / γ) - F 0 - f0 * (s / γ) := by ring
      rw [heq1]; linarith [show ε * (-s / γ) = ε / γ * -s by ring]
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht0.le
      (Eventually.of_forall hbound)
      ((continuous_const.mul continuous_neg).intervalIntegrable (μ := volume) t 0)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
      integral_id] at hle
    linarith [show ε / γ * -((0 ^ 2 - t ^ 2) / 2) = ε / (2 * γ) * t ^ 2 by ring]

/-- **Pointwise Quadratic LAN Expansion** for `medianLanObj`: for every fixed local perturbation
$\delta \in \mathbb{R}^p$,
$Z_n(\delta) + \langle \delta, W_n \rangle - \frac{1}{2} \langle \delta, D_1 \delta \rangle
\to_P 0$ where $D_1 = (f_0 / \gamma) D_0$. -/
theorem medianLanObj_tendstoInMeasure_pointwise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {ε : ℕ → Ω → ℝ}
    {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    (hγ : 0 < γ)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (δ : EuclideanSpace ℝ (Fin p)) :
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ ↦ P.real {ω | η < |medianLanObj n x γ ε δ ω -
        (-⟪δ, medianScore n x ε ω⟫_ℝ +
          (1 / 2 : ℝ) * ⟪δ, ((f0 / γ) • D₀).toEuclideanLin δ⟫_ℝ)|})
        atTop (𝓝 0) := by
  let F : ℝ → ℝ := fun s ↦ P.real {ω | ε 0 ω ≤ s}
  have hF_mono : Monotone F := fun a b hab ↦ measureReal_mono fun ω hω ↦ le_trans hω hab
  have hF_meas : Measurable F := hF_mono.measurable
  let t : ℕ → ℕ → ℝ := fun n i ↦ ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • δ⟫_ℝ
  let R : ℕ → ℕ → Ω → ℝ := fun n i ω ↦
    ∫ s in (0 : ℝ)..(t n i),
      ((if γ * ε i ω ≤ s then (1 : ℝ) else 0) - (if γ * ε i ω ≤ 0 then (1 : ℝ) else 0))
  let Z₂ : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, R n i ω
  have hdecomp : ∀ n ω, medianLanObj n x γ ε δ ω + ⟪δ, medianScore n x ε ω⟫_ℝ = Z₂ n ω := by
    intro n ω
    have h1 : medianLanObj n x γ ε δ ω =
        ∑ i ∈ Finset.range n,
          (-t n i * ((1 / 2 : ℝ) - (if γ * ε i ω ≤ 0 then (1 : ℝ) else 0)) + R n i ω) := by
      simp only [medianLanObj_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ knightIdentity (γ * ε i ω) (t n i)
    have hsign : ∀ i, (if γ * ε i ω ≤ 0 then (1 : ℝ) else 0) =
        (if ε i ω ≤ 0 then (1 : ℝ) else 0) := fun i ↦ by
      have hiff : γ * ε i ω ≤ 0 ↔ ε i ω ≤ 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
      simp only [hiff]
    have hscore : ⟪δ, medianScore n x ε ω⟫_ℝ =
        ∑ i ∈ Finset.range n,
          t n i * ((1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)) := by
      simp only [medianScore_def, real_inner_smul_right, inner_sum, t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_comm (x i) δ]; ring
    rw [h1, hscore, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsign i]; ring
  have hR_meas : ∀ n i, Measurable (R n i) := fun n i ↦
    measurable_knightRem (measurable_const.mul (hε i)) (t n i)
  have hR_nonneg : ∀ n i ω, 0 ≤ R n i ω := fun n i ω ↦
    knight_remainder_nonneg (γ * ε i ω) (t n i)
  have hR_le : ∀ n i ω, R n i ω ≤ |t n i| := fun n i ω ↦
    knight_remainder_le_abs (γ * ε i ω) (t n i)
  have hR_int : ∀ n i, Integrable (R n i) P := fun n i ↦
    Integrable.of_bound (hR_meas n i).aestronglyMeasurable |t n i|
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hR_nonneg n i ω)]; exact hR_le n i ω)
  have hR_exp : ∀ n i, ∫ ω, R n i ω ∂P = ∫ s in (0 : ℝ)..(t n i), (F (s / γ) - F 0) := by
    intro n i
    rw [integral_knightRem_eq hγ (hε i)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have heq : ∀ r : ℝ, P.real {ω | ε i ω ≤ r} = F r := fun r ↦ by
      have hm := (hident i).measure_mem_eq (measurableSet_Iic (a := r))
      simp only [F, Measure.real]
      exact congrArg ENNReal.toReal hm
    rw [heq (s / γ), heq 0]
  have ht_small : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, ∀ i < n, |t n i| ≤ ρ := by
    intro ρ hρ
    filter_upwards [hNoether (ρ / (‖δ‖ + 1)) (by positivity)] with n hn i hi
    have hle : |t n i| ≤ ‖δ‖ * (‖x i‖ / Real.sqrt (n : ℝ)) := by
      simp only [t, real_inner_smul_right, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      calc (Real.sqrt (n : ℝ))⁻¹ * |⟪x i, δ⟫_ℝ|
          ≤ (Real.sqrt (n : ℝ))⁻¹ * (‖x i‖ * ‖δ‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x i) δ) (by positivity)
        _ = ‖δ‖ * (‖x i‖ / Real.sqrt (n : ℝ)) := by ring
    calc |t n i|
        ≤ ‖δ‖ * (‖x i‖ / Real.sqrt (n : ℝ)) := hle
      _ ≤ ‖δ‖ * (ρ / (‖δ‖ + 1)) := mul_le_mul_of_nonneg_left (hn i hi) (norm_nonneg δ)
      _ = (‖δ‖ / (‖δ‖ + 1)) * ρ := by ring
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) hρ.le
      _ = ρ := one_mul ρ
  have hsum_t_sq : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, t n i ^ 2) atTop
      (𝓝 ⟪δ, D₀.toEuclideanLin δ⟫_ℝ) := by
    have hlim := ((continuous_inner_toEuclideanLin δ).tendsto D₀).comp hD₀
    refine hlim.congr fun n ↦ ?_
    change ⟪δ, ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
      Matrix.vecMulVec (x i).ofLp (x i).ofLp).toEuclideanLin δ⟫_ℝ = _
    rw [inner_empiricalGram_eq]
    have hterm : ∀ i, t n i ^ 2 = (n : ℝ)⁻¹ * ⟪x i, δ⟫_ℝ ^ 2 := fun i ↦ by
      simp only [t, real_inner_smul_right, mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [hterm, ← Finset.mul_sum]
  set qLim : ℝ := (1 / 2 : ℝ) * ⟪δ, ((f0 / γ) • D₀).toEuclideanLin δ⟫_ℝ
  have hqLim_eq : qLim = (f0 / (2 * γ)) * ⟪δ, D₀.toEuclideanLin δ⟫_ℝ := by
    simp only [qLim, map_smul, LinearMap.smul_apply, real_inner_smul_right]; ring
  have hExp_tendsto : Tendsto (fun n : ℕ ↦ ∫ ω, Z₂ n ω ∂P) atTop (𝓝 qLim) := by
    rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    set q₀ : ℝ := |⟪δ, D₀.toEuclideanLin δ⟫_ℝ| + 1
    have hq₀ : 0 < q₀ := by positivity
    set ε₁ : ℝ := ε₀ * γ / (2 * q₀)
    have hε₁ : 0 < ε₁ := by positivity
    have hslope := hasDerivAt_iff_tendsto_slope.mp hf0_deriv
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ε₁ hε₁
    have hF_approx : ∀ r : ℝ, |r| ≤ ρ / 2 → |F r - F 0 - f0 * r| ≤ ε₁ * |r| := by
      intro r hr
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hdist : dist r 0 < ρ := by
          rw [Real.dist_eq, sub_zero]; linarith
        have hlt := hρ (Set.mem_compl_singleton_iff.mpr hr0) hdist
        rw [slope_def_field, sub_zero, Real.dist_eq] at hlt
        have h1 : |F r - F 0 - f0 * r| = |(F r - F 0) / r - f0| * |r| := by
          rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hr0]
        rw [h1]
        exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg r)
    have hq_ev1 : ∀ᶠ n in atTop,
        |(f0 / (2 * γ)) * (∑ i ∈ Finset.range n, t n i ^ 2) - qLim| < ε₀ / 2 := by
      have h1 : Tendsto (fun n : ℕ ↦ (f0 / (2 * γ)) * ∑ i ∈ Finset.range n, t n i ^ 2)
          atTop (𝓝 qLim) := by
        rw [hqLim_eq]; exact hsum_t_sq.const_mul _
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h1 (ε₀ / 2) (by positivity)
      exact eventually_atTop.mpr ⟨N₁, fun n hn ↦ by simpa [Real.dist_eq] using hN₁ n hn⟩
    have hq_ev2 : ∀ᶠ n in atTop, ∑ i ∈ Finset.range n, t n i ^ 2 ≤ q₀ := by
      filter_upwards [(tendsto_order.mp hsum_t_sq).2 q₀
        (by linarith [le_abs_self ⟪δ, D₀.toEuclideanLin δ⟫_ℝ])] with n hn
      exact hn.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((ht_small (γ * (ρ / 2)) (by positivity)).and (hq_ev1.and hq_ev2))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨htn, hq1, hq2⟩ := hN n hn
    rw [Real.dist_eq]
    have hZ₂_exp : ∫ ω, Z₂ n ω ∂P = ∑ i ∈ Finset.range n, ∫ ω, R n i ω ∂P :=
      integral_finsetSum _ fun i _ ↦ hR_int n i
    rw [hZ₂_exp]
    have hdiff1 : |(∑ i ∈ Finset.range n, ∫ ω, R n i ω ∂P) -
        (f0 / (2 * γ)) * ∑ i ∈ Finset.range n, t n i ^ 2| ≤
        (ε₁ / (2 * γ)) * ∑ i ∈ Finset.range n, t n i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [hR_exp n i]
      exact abs_integral_cdf_sub_quad_le hγ hε₁.le (htn i (Finset.mem_range.mp hi))
        hF_meas hF_approx
    have hdiff2 : (ε₁ / (2 * γ)) * ∑ i ∈ Finset.range n, t n i ^ 2 ≤ ε₀ / 4 := by
      have h1 : (ε₁ / (2 * γ)) * ∑ i ∈ Finset.range n, t n i ^ 2 ≤ (ε₁ / (2 * γ)) * q₀ :=
        mul_le_mul_of_nonneg_left hq2 (by positivity)
      have h2 : (ε₁ / (2 * γ)) * q₀ = ε₀ / 4 := by
        simp only [ε₁]; field_simp [hγ.ne', hq₀.ne']; ring
      linarith
    have htri := abs_add_le
      ((∑ i ∈ Finset.range n, ∫ ω, R n i ω ∂P) - (f0 / (2 * γ)) * ∑ i ∈ Finset.range n, t n i ^ 2)
      ((f0 / (2 * γ)) * (∑ i ∈ Finset.range n, t n i ^ 2) - qLim)
    have hsimp : ((∑ i ∈ Finset.range n, ∫ ω, R n i ω ∂P) -
          (f0 / (2 * γ)) * ∑ i ∈ Finset.range n, t n i ^ 2) +
        ((f0 / (2 * γ)) * (∑ i ∈ Finset.range n, t n i ^ 2) - qLim) =
        (∑ i ∈ Finset.range n, ∫ ω, R n i ω ∂P) - qLim := by ring
    rw [hsimp] at htri
    linarith
  have hVar_tendsto : Tendsto (fun n : ℕ ↦
      ∫ ω, (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2 ∂P) atTop (𝓝 0) := by
    have hvar_eq : ∀ n : ℕ, ∫ ω, (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2 ∂P =
        ∑ i ∈ Finset.range n, ∫ ω, (R n i ω - ∫ ω', R n i ω' ∂P) ^ 2 ∂P := by
      intro n
      let cR : ℕ → Ω → ℝ := fun i ω ↦ R n i ω - ∫ ω', R n i ω' ∂P
      have hcR_meas : ∀ i, Measurable (cR i) := fun i ↦ (hR_meas n i).sub measurable_const
      have hcR_bd : ∀ i ω, |cR i ω| ≤ 2 * |t n i| := fun i ω ↦ by
        have h1 : |R n i ω| ≤ |t n i| := by
          rw [abs_of_nonneg (hR_nonneg n i ω)]; exact hR_le n i ω
        have h2 : |∫ ω', R n i ω' ∂P| ≤ |t n i| := by
          rw [abs_of_nonneg (integral_nonneg (hR_nonneg n i))]
          calc ∫ ω', R n i ω' ∂P ≤ ∫ _, |t n i| ∂P :=
                integral_mono (hR_int n i) (integrable_const _) (hR_le n i)
            _ = |t n i| := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
        calc |R n i ω - ∫ ω', R n i ω' ∂P|
            ≤ |R n i ω| + |∫ ω', R n i ω' ∂P| := abs_sub _ _
          _ ≤ 2 * |t n i| := by linarith
      have hcR_int : ∀ i j, Integrable (fun ω ↦ cR i ω * cR j ω) P := fun i j ↦
        Integrable.of_bound ((hcR_meas i).mul (hcR_meas j)).aestronglyMeasurable
          ((2 * |t n i|) * (2 * |t n j|)) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hcR_bd i ω) (hcR_bd j ω) (abs_nonneg _) (by positivity))
      have hcR_mean : ∀ i, ∫ ω, cR i ω ∂P = 0 := fun i ↦ by
        simp only [cR, integral_sub (hR_int n i) (integrable_const _), integral_const,
          smul_eq_mul, probReal_univ, one_mul, sub_self]
      have hZ₂_sub : ∀ ω, (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2 =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cR i ω * cR j ω := fun ω ↦ by
        have h1 : Z₂ n ω - ∫ ω', Z₂ n ω' ∂P = ∑ i ∈ Finset.range n, cR i ω := by
          simp only [Z₂, integral_finsetSum _ fun i _ ↦ hR_int n i, ← Finset.sum_sub_distrib, cR]
        rw [h1, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      simp_rw [hZ₂_sub]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hcR_int i j]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hcR_int i j, Finset.sum_eq_single i]
      · simp_rw [← sq]; rfl
      · intro j _ hji
        have hfn : ∀ k, Measurable (fun u : ℝ ↦
            (∫ s in (0 : ℝ)..(t n k),
              ((if γ * u ≤ s then (1 : ℝ) else 0) - (if γ * u ≤ 0 then (1 : ℝ) else 0))) -
              ∫ ω', R n k ω' ∂P) := fun k ↦
          (measurable_knightRem (measurable_const.mul measurable_id) (t n k)).sub measurable_const
        have hind_ij : IndepFun (cR i) (cR j) P :=
          (hindep.indepFun hji.symm).comp (hfn i) (hfn j)
        rw [IndepFun.integral_fun_mul_eq_mul_integral hind_ij (hcR_meas i).aestronglyMeasurable
          (hcR_meas j).aestronglyMeasurable, hcR_mean i, zero_mul]
      · intro hni; exact (hni hi).elim
    have hvar_le : ∀ (n : ℕ) (m : ℝ), (∀ i < n, |t n i| ≤ m) →
        ∫ ω, (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2 ∂P ≤ m * ∫ ω, Z₂ n ω ∂P := by
      intro n m hm
      rw [hvar_eq n, integral_finsetSum _ fun i _ ↦ hR_int n i, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hsq_int : Integrable (fun ω ↦ R n i ω ^ 2) P :=
        Integrable.of_bound ((hR_meas n i).pow_const 2).aestronglyMeasurable (|t n i| ^ 2)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_le_sq' (by linarith [hR_nonneg n i ω, hR_le n i ω]) (hR_le n i ω))
      have hle1 : ∫ ω, (R n i ω - ∫ ω', R n i ω' ∂P) ^ 2 ∂P ≤ ∫ ω, R n i ω ^ 2 ∂P := by
        set μi : ℝ := ∫ ω', R n i ω' ∂P
        have hexp : (fun ω ↦ (R n i ω - μi) ^ 2) =
            fun ω ↦ (R n i ω ^ 2 - (2 * μi) * R n i ω) + μi ^ 2 := by
          ext ω; ring
        have hadd : ∫ ω, ((R n i ω ^ 2 - (2 * μi) * R n i ω) + μi ^ 2) ∂P =
            (∫ ω, (R n i ω ^ 2 - (2 * μi) * R n i ω) ∂P) + ∫ _ω, μi ^ 2 ∂P :=
          integral_add (hsq_int.sub ((hR_int n i).const_mul (2 * μi))) (integrable_const _)
        have hsub : ∫ ω, (R n i ω ^ 2 - (2 * μi) * R n i ω) ∂P =
            (∫ ω, R n i ω ^ 2 ∂P) - ∫ ω, (2 * μi) * R n i ω ∂P :=
          integral_sub hsq_int ((hR_int n i).const_mul (2 * μi))
        rw [hexp, hadd, hsub, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
          one_mul]
        nlinarith [sq_nonneg μi]
      have hle2 : ∫ ω, R n i ω ^ 2 ∂P ≤ m * ∫ ω, R n i ω ∂P := by
        rw [← integral_const_mul]
        refine integral_mono hsq_int ((hR_int n i).const_mul m) fun ω ↦ ?_
        have h1 : R n i ω ≤ m := le_trans (hR_le n i ω) (hm i (Finset.mem_range.mp hi))
        nlinarith [hR_nonneg n i ω]
      exact le_trans hle1 hle2
    rw [Metric.tendsto_atTop]
    intro ε₀ hε₀
    set B : ℝ := |qLim| + 1
    have hB : 0 < B := by positivity
    have hExp_bd : ∀ᶠ n in atTop, ∫ ω, Z₂ n ω ∂P ≤ B := by
      filter_upwards [(tendsto_order.mp hExp_tendsto).2 B
        (by linarith [le_abs_self qLim])] with n hn
      exact hn.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((ht_small (ε₀ / (2 * B)) (by positivity)).and hExp_bd)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨htn, hEn⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have h1 := hvar_le n (ε₀ / (2 * B)) htn
    have h2 : (ε₀ / (2 * B)) * ∫ ω, Z₂ n ω ∂P ≤ (ε₀ / (2 * B)) * B :=
      mul_le_mul_of_nonneg_left hEn (by positivity)
    have h3 : (ε₀ / (2 * B)) * B = ε₀ / 2 := by field_simp [hB.ne']
    linarith
  intro η hη
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  have hExp_ev : ∀ᶠ n in atTop, |(∫ ω, Z₂ n ω ∂P) - qLim| ≤ η / 2 := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hExp_tendsto (η / 2) (by positivity)
    exact eventually_atTop.mpr ⟨N₁, fun n hn ↦ by simpa [Real.dist_eq] using (hN₁ n hn).le⟩
  have hVar_ev : ∀ᶠ n in atTop,
      ∫ ω, (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2 ∂P < ε₀ * (η / 2) ^ 2 := by
    filter_upwards [(tendsto_order.mp hVar_tendsto).2 (ε₀ * (η / 2) ^ 2) (by positivity)] with n hn
    exact hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hExp_ev.and hVar_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hEn, hVn⟩ := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | η < |medianLanObj n x γ ε δ ω -
      (-⟪δ, medianScore n x ε ω⟫_ℝ +
        (1 / 2 : ℝ) * ⟪δ, ((f0 / γ) • D₀).toEuclideanLin δ⟫_ℝ)|} ⊆
      {ω | (η / 2) ^ 2 ≤ (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hrew : medianLanObj n x γ ε δ ω -
        (-⟪δ, medianScore n x ε ω⟫_ℝ +
          (1 / 2 : ℝ) * ⟪δ, ((f0 / γ) • D₀).toEuclideanLin δ⟫_ℝ) =
        (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) + ((∫ ω', Z₂ n ω' ∂P) - qLim) := by
      have h := hdecomp n ω
      simp only [qLim]; linarith
    rw [hrew] at hω
    have htri := abs_add_le (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ((∫ ω', Z₂ n ω' ∂P) - qLim)
    have hgt : η / 2 < |Z₂ n ω - ∫ ω', Z₂ n ω' ∂P| := by linarith
    have hsq := sq_lt_sq' (by linarith [abs_nonneg (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P)]) hgt
    rw [sq_abs] at hsq
    exact hsq.le
  have hZ₂_sq_int : Integrable (fun ω ↦ (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2) P := by
    have hZ₂_meas : Measurable (Z₂ n) := Finset.measurable_sum _ fun i _ ↦ hR_meas n i
    set M_bd : ℝ := (∑ i ∈ Finset.range n, |t n i|) + |∫ ω', Z₂ n ω' ∂P|
    refine Integrable.of_bound
      ((hZ₂_meas.sub measurable_const).pow_const 2).aestronglyMeasurable (M_bd ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hZ₂_le : |Z₂ n ω| ≤ ∑ i ∈ Finset.range n, |t n i| := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hR_nonneg n i ω)]
      exact Finset.sum_le_sum fun i _ ↦ hR_le n i ω
    have habs : |Z₂ n ω - ∫ ω', Z₂ n ω' ∂P| ≤ M_bd :=
      le_trans (abs_sub _ _) (by linarith)
    have hsq := sq_le_sq' (by linarith [abs_nonneg (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P)]) habs
    rwa [sq_abs] at hsq
  have hreal : (η / 2) ^ 2 * P.real {ω | (η / 2) ^ 2 ≤ (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2} ≤
      ∫ ω, (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ sq_nonneg (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P)) hZ₂_sq_int ((η / 2) ^ 2)
  have hpos : 0 < (η / 2) ^ 2 := by positivity
  calc P.real {ω | η < |medianLanObj n x γ ε δ ω -
        (-⟪δ, medianScore n x ε ω⟫_ℝ +
          (1 / 2 : ℝ) * ⟪δ, ((f0 / γ) • D₀).toEuclideanLin δ⟫_ℝ)|}
      ≤ P.real {ω | (η / 2) ^ 2 ≤ (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2} := measureReal_mono hsub
    _ ≤ (∫ ω, (Z₂ n ω - ∫ ω', Z₂ n ω' ∂P) ^ 2 ∂P) / (η / 2) ^ 2 :=
        (le_div_iff₀ hpos).mpr (by linarith)
    _ < ε₀ := (div_lt_iff₀ hpos).mpr hVn

/-- **Locally Uniform Quadratic LAN Expansion** for `medianLanObj`: on every closed Euclidean ball
$\|\delta\| \le M$, the remainder in the quadratic LAN expansion vanishes uniformly in
probability. -/
theorem medianLanObj_tendstoInMeasure_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {ε : ℕ → Ω → ℝ}
    {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    (hγ : 0 < γ)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∃ δ : EuclideanSpace ℝ (Fin p), ‖δ‖ ≤ M ∧
      η < |medianLanObj n x γ ε δ ω -
        (-⟪δ, medianScore n x ε ω⟫_ℝ +
          (1 / 2 : ℝ) * ⟪δ, ((f0 / γ) • D₀).toEuclideanLin δ⟫_ℝ)|})
      atTop (𝓝 0) :=
  convex_quadratic_lan_uniform_on_closedBall
    (fun n ω ↦ convexOn_medianLanObj n x γ ε ω)
    (fun δ ↦ medianLanObj_tendstoInMeasure_pointwise hγ hε hindep hident hf0_deriv hD₀
      hNoether δ)
    hM hη

/-! ### Part 4: Koenker (2005) Theorem 4.1 -/

private lemma medianLanObj_min_of_l1_min {Ω : Type*} {p : ℕ} {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {ε : ℕ → Ω → ℝ} {βHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|)
    (ω : Ω) (δ : EuclideanSpace ℝ (Fin p)) :
    medianLanObj n x γ ε (Real.sqrt (n : ℝ) • (βHat ω - β)) ω ≤
      medianLanObj n x γ ε δ ω := by
  by_cases hn : n = 0
  · subst hn; simp [medianLanObj_def]
  · have hsq_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have h1 : ∀ i,
        γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • (Real.sqrt (n : ℝ) • (βHat ω - β))⟫_ℝ =
        ⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat ω⟫_ℝ := fun i ↦ by
      rw [inv_smul_smul₀ hsq_pos.ne', inner_sub_right]; ring
    have h2 : ∀ i, γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • δ⟫_ℝ =
        ⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, β + (Real.sqrt (n : ℝ))⁻¹ • δ⟫_ℝ := fun i ↦ by
      rw [inner_add_right]; ring
    simp only [medianLanObj_def]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simp_rw [Finset.sum_sub_distrib, h1, h2]
    linarith [hmin ω (β + (Real.sqrt (n : ℝ))⁻¹ • δ)]

/-- **Koenker (2005) Theorem 4.1 — Bahadur--Kiefer Representation** for linear median regression:
for any $\ell_1$-minimizer $\hat{\beta}_n$ of $\sum_{i < n} |Y_i - \langle x_i, b \rangle|$ in the
linear model $Y_i = \langle x_i, \beta \rangle + \gamma \epsilon_i$,
$\sqrt{n}(\hat{\beta}_n - \beta) - D_1^{-1} W_n \to_P 0$ where $D_1 = (f_0 / \gamma) D_0$. -/
theorem koenker_median_bahadur_kiefer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|) :
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ ↦ P.real {ω | η <
        ‖Real.sqrt (n : ℝ) • (βHat n ω - β) -
          (((f0 / γ) • D₀)⁻¹).toEuclideanLin (medianScore n x ε ω)‖})
        atTop (𝓝 0) := by
  have hmed_all : ∀ i, P.real {ω | ε i ω ≤ 0} = 1 / 2 := fun i ↦ by
    have hm := (hident i).measure_mem_eq (measurableSet_Iic (a := (0 : ℝ)))
    change (P (ε i ⁻¹' Set.Iic 0)).toReal = 1 / 2
    rw [hm]
    exact hmed
  exact (convex_argmin_tendstoInMeasure_exact
    (Z := fun n ω δ ↦ medianLanObj n x γ ε δ ω)
    (W := fun n ω ↦ medianScore n x ε ω)
    (A := (f0 / γ) • D₀)
    (δHat := fun n ω ↦ Real.sqrt (n : ℝ) • (βHat n ω - β))
    (fun n ω ↦ convexOn_medianLanObj n x γ ε ω)
    (isTight_medianScore hε hindep hmed_all hD₀)
    (hD₀_pos.smul (by positivity))
    (fun n ω ↦ medianLanObj_min_of_l1_min (hmin n) ω _)
    (fun δ ↦ medianLanObj_tendstoInMeasure_pointwise hγ hε hindep hident hf0_deriv hD₀
      hNoether δ)).1

/-- **Koenker (2005) Theorem 4.1 — Random-Minimizer LAN Evaluation**: evaluating the quadratic LAN
expansion of `medianLanObj` at the scaled $\ell_1$-minimizer $\hat{\delta}_n =
\sqrt{n}(\hat{\beta}_n - \beta)$ gives an $o_P(1)$ remainder. -/
theorem koenker_median_lan_at_argmin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|) :
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ ↦ P.real {ω | η <
        |medianLanObj n x γ ε (Real.sqrt (n : ℝ) • (βHat n ω - β)) ω -
          (-⟪Real.sqrt (n : ℝ) • (βHat n ω - β), medianScore n x ε ω⟫_ℝ +
            (1 / 2 : ℝ) * ⟪Real.sqrt (n : ℝ) • (βHat n ω - β),
              ((f0 / γ) • D₀).toEuclideanLin (Real.sqrt (n : ℝ) • (βHat n ω - β))⟫_ℝ)|})
        atTop (𝓝 0) := by
  have hmed_all : ∀ i, P.real {ω | ε i ω ≤ 0} = 1 / 2 := fun i ↦ by
    have hm := (hident i).measure_mem_eq (measurableSet_Iic (a := (0 : ℝ)))
    change (P (ε i ⁻¹' Set.Iic 0)).toReal = 1 / 2
    rw [hm]
    exact hmed
  exact (convex_argmin_tendstoInMeasure_exact
    (Z := fun n ω δ ↦ medianLanObj n x γ ε δ ω)
    (W := fun n ω ↦ medianScore n x ε ω)
    (A := (f0 / γ) • D₀)
    (δHat := fun n ω ↦ Real.sqrt (n : ℝ) • (βHat n ω - β))
    (fun n ω ↦ convexOn_medianLanObj n x γ ε ω)
    (isTight_medianScore hε hindep hmed_all hD₀)
    (hD₀_pos.smul (by positivity))
    (fun n ω ↦ medianLanObj_min_of_l1_min (hmin n) ω _)
    (fun δ ↦ medianLanObj_tendstoInMeasure_pointwise hγ hε hindep hident hf0_deriv hD₀
      hNoether δ)).2

/-! ### Part 5: Non-Vacuity Witness -/

private lemma hasDerivAt_laplace_cdf_zero :
    HasDerivAt (fun s : ℝ ↦ (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iic s))
      (1 / 2 : ℝ) 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  have heq : (fun s : ℝ ↦ (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iic s)) =
      fun s ↦ if s ≤ 0 then Real.exp s / 2 else 1 - Real.exp (-s) / 2 := by
    ext s
    by_cases hs : s ≤ 0
    · simp only [hs, ↓reduceIte]
      rw [TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le one_pos hs]
      simp
    · push Not at hs
      simp only [not_le_of_gt hs, ↓reduceIte]
      have hcompl : (Set.Iic s)ᶜ = Set.Ioi s := Set.compl_Iic
      have h1 : (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iic s) =
          1 - (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Ioi s) := by
        rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iic]
        ring
      rw [h1, TauCeti.Probability.measureReal_Ioi_laplaceMeasure one_pos hs.le]
      simp
  rw [heq, hasDerivAt_iff_tendsto_slope]
  have hleft : Tendsto (fun s : ℝ ↦ (Real.exp s / 2 - 1 / 2) / s) (𝓝[<] 0) (𝓝 (1 / 2)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp s / 2) (1 / 2) 0 := by
      simpa using (Real.hasDerivAt_exp (0 : ℝ)).div_const 2
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ)
        (show Set.Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun x hx ↦ ne_of_lt hx))
    refine h0.congr fun s ↦ ?_
    simp [slope_def_field]
  have hright : Tendsto (fun s : ℝ ↦ ((1 - Real.exp (-s) / 2) - 1 / 2) / s)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s) / 2) (1 / 2) 0 := by
      have hexp0 : HasDerivAt Real.exp 1 (-(0 : ℝ)) := by
        simpa using Real.hasDerivAt_exp (0 : ℝ)
      have h1 := (hexp0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).div_const 2
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
      convert h2 using 1
      · rfl
      · norm_num
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ)
        (show Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun x hx ↦ ne_of_gt hx))
    refine h0.congr fun s ↦ ?_
    simp only [slope_def_field, neg_zero, Real.exp_zero]
    ring
  rw [show (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by
    rw [← Set.Iio_union_Ioi, nhdsWithin_union]]
  refine Tendsto.sup ?_ ?_
  · refine hleft.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp [slope_def_field, hs.le]
  · refine hright.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [slope_def_field, not_le_of_gt hs]

/-- Concrete two-dimensional Laplace$(0, 1)$ linear-model witness satisfying all hypotheses of
`medianScore_tendstoInDistribution`, `koenker_median_bahadur_kiefer`, and
`koenker_median_lan_at_argmin` jointly on `(ℕ → ℝ, Measure.infinitePi)`. -/
private theorem exists_koenker_median_asymptotics_witness :
    let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
    let _ : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (D₀ : Matrix (Fin 2) (Fin 2) ℝ) (γ f0 : ℝ),
      0 < γ ∧ 0 < f0 ∧ D₀.PosDef ∧
      (∀ i, Measurable (fun ω : ℕ → ℝ ↦ ω i)) ∧
      iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) P ∧
      (∀ i, IdentDistrib (fun ω : ℕ → ℝ ↦ ω i) (fun ω : ℕ → ℝ ↦ ω 0) P P) ∧
      P.real {ω | ω 0 ≤ 0} = 1 / 2 ∧
      HasDerivAt (fun s : ℝ ↦ P.real {ω | ω 0 ≤ s}) f0 0 ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
        atTop (𝓝 D₀) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η) := by
  let μ : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_pos 0
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sqrt 2, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, Real.sqrt 2]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ if Even i then e0 else e1
  refine ⟨x, (1 : Matrix (Fin 2) (Fin 2) ℝ), 2, 1 / 2, by norm_num, by norm_num,
    Matrix.PosDef.one, fun i ↦ measurable_pi_apply i, iIndepFun_infinitePi fun _ ↦ measurable_id,
    fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0]
  · have hmap : P.real {ω : ℕ → ℝ | ω 0 ≤ 0} = μ.real (Set.Iic 0) := by
      have h1 : P.map (fun ω : ℕ → ℝ ↦ ω 0) = μ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
      rw [← h1, Measure.real, Measure.real, Measure.map_apply (measurable_pi_apply 0)
        measurableSet_Iic]
      rfl
    rw [hmap, TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le one_pos le_rfl]
    simp
  · have heq : (fun s : ℝ ↦ P.real {ω : ℕ → ℝ | ω 0 ≤ s}) = fun s ↦ μ.real (Set.Iic s) := by
      ext s
      have h1 : P.map (fun ω : ℕ → ℝ ↦ ω 0) = μ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
      rw [← h1, Measure.real, Measure.real, Measure.map_apply (measurable_pi_apply 0)
        measurableSet_Iic]
      rfl
    rw [heq]
    exact hasDerivAt_laplace_cdf_zero
  · refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    have hdiag0 : ∀ n : ℕ,
        ((∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 0 0) =
          (n : ℝ) + (if Odd n then 1 else 0) := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Matrix.add_apply, ih]
        by_cases hk : Even k
        · have hodd : Odd (k + 1) := hk.add_one
          have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
          simp [x, e0, hk, hodd, hnot, Matrix.vecMulVec_apply]; ring
        · have hev : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
          have hodd : Odd k := Nat.not_even_iff_odd.mp hk
          have hnot : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
          simp [x, e1, hk, hodd, hnot, Matrix.vecMulVec_apply]
    have hdiag1 : ∀ n : ℕ,
        ((∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 1 1) =
          (n : ℝ) - (if Odd n then 1 else 0) := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Matrix.add_apply, ih]
        by_cases hk : Even k
        · have hodd : Odd (k + 1) := hk.add_one
          have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
          simp [x, e0, hk, hodd, hnot, Matrix.vecMulVec_apply]
        · have hev : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
          have hodd : Odd k := Nat.not_even_iff_odd.mp hk
          have hnot : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
          simp [x, e1, hk, hodd, hnot, Matrix.vecMulVec_apply]; ring
    have hoff : ∀ n : ℕ, ∀ a' b' : Fin 2, a' ≠ b' →
        ((∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) a' b') = 0 := by
      intro n a' b' hab
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      fin_cases a' <;> fin_cases b' <;> simp [x, e0, e1, Matrix.vecMulVec_apply] at hab ⊢ <;>
        split_ifs <;> simp
    have hinv_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    fin_cases a <;> fin_cases b
    · have hfn : ∀ᶠ n : ℕ in atTop,
          (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 0 0) =
            1 + (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Matrix.smul_apply, smul_eq_mul, hdiag0 n]
        field_simp [hn0]
      refine Tendsto.congr' (hfn.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun n : ℕ ↦ (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> simp [Nat.cast_nonneg]) hinv_zero
      simpa using tendsto_const_nhds.add h1
    · change Tendsto (fun n : ℕ ↦
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 0 1)
        atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1))
      simp only [Matrix.smul_apply, smul_eq_mul, hoff _ 0 1 (by decide), mul_zero,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      exact tendsto_const_nhds
    · change Tendsto (fun n : ℕ ↦
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 1 0)
        atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0))
      simp only [Matrix.smul_apply, smul_eq_mul, hoff _ 1 0 (by decide), mul_zero,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      exact tendsto_const_nhds
    · have hfn : ∀ᶠ n : ℕ in atTop,
          (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp) 1 1) =
            1 - (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Matrix.smul_apply, smul_eq_mul, hdiag1 n]
        field_simp [hn0]
      refine Tendsto.congr' (hfn.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun n : ℕ ↦ (if Odd n then (1 : ℝ) else 0) * (n : ℝ)⁻¹) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ by split_ifs <;> positivity)
          (fun n ↦ by split_ifs <;> simp [Nat.cast_nonneg]) hinv_zero
      simpa using tendsto_const_nhds.sub h1
  · intro η hη
    have hnorm : ∀ i, ‖x i‖ = Real.sqrt 2 := fun i ↦ by
      have hsq : ‖x i‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [x, Fin.sum_univ_two, Real.norm_eq_abs]
        split_ifs <;> simp [e0, e1]
      nlinarith [norm_nonneg (x i), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg 2]
    have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul (Real.sqrt 2)
    filter_upwards [(tendsto_order.mp hlim).2 η hη] with n hn i _
    rw [hnorm i]
    exact hn.le

end

end PaperLib.Statistics
