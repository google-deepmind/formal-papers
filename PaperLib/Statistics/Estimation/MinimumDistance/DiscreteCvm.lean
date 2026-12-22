module

public import PaperLib.Statistics.Robust.Contamination
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Weighted Discrete Cramér–von Mises Processes and Hampel Influence Functions

This module develops normalized Lindeberg row-weight triangular arrays, the weighted discrete
empirical cumulative distribution discrepancy process and truncated discrete Cramér–von Mises
statistic on `ℕ`, their exact finite-sample second-order structure and Gaussian weak convergence
under weighted linear scores, and Hampel's gross-error contamination neighborhoods together with the
implicit-function influence representation and local second-order argmin theory for one-dimensional
$M$-estimators.

## Main declarations

* `PaperLib.ProbabilityTheory.meanRowWeight`,
  `PaperLib.ProbabilityTheory.IsNormalizedLindebergWeights`,
  `PaperLib.ProbabilityTheory.uniformRowWeight`,
  `PaperLib.ProbabilityTheory.isNormalizedLindebergWeights_uniformRowWeight`,
  `PaperLib.ProbabilityTheory.mul_meanRowWeight_uniformRowWeight_div_sqrt`: row-average weights,
  normalized Lindeberg weight arrays, uniform negligibility, and canonical $n^{-1/2}$ weights.
* `PaperLib.ProbabilityTheory.discreteEmpDiscrepancy`,
  `PaperLib.ProbabilityTheory.discreteCvmStat`, `PaperLib.ProbabilityTheory.discreteScoreCov`:
  weighted discrete empirical CDF discrepancy process, truncated discrete Cramér–von Mises
  statistic, and score covariance quadratic form.
* `PaperLib.ProbabilityTheory.integral_discreteEmpDiscrepancy_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_discreteEmpDiscrepancy_mul_eq`,
  `PaperLib.ProbabilityTheory.integral_discreteCvmStat_eq`,
  `PaperLib.ProbabilityTheory.integral_sq_sum_score_eq_discreteScoreCov`,
  `PaperLib.ProbabilityTheory.discreteScoreCov_nonneg`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_sum_mul_discreteEmpDiscrepancy`: exact
  finite-sample moments, covariance positivity, and weighted discrete empirical score central
  limit theorem.
* `PaperLib.ProbabilityTheory.grossErrorMeasure`,
  `PaperLib.ProbabilityTheory.HasHampelInfluenceAt`,
  `PaperLib.ProbabilityTheory.hampelInfluenceFun`,
  `PaperLib.ProbabilityTheory.hasHampelInfluenceAt_affine_integral`,
  `PaperLib.ProbabilityTheory.hasHampelInfluenceAt_of_estimatingEquation`,
  `PaperLib.ProbabilityTheory.exists_eventually_unique_minimizer_of_hasDerivAt_two`,
  `PaperLib.ProbabilityTheory.counterexample_hampel_zero_deriv`: Hampel gross-error contamination
  bridged to `ProbabilityTheory.contaminationNeighborhood`, right-hand Gâteaux influence
  functions, implicit one-dimensional $M$-estimator influence formula via `dslope`, local $C^2$
  argmin consistency and uniqueness, and singular-derivative sharpness counterexample.

## References

* H. L. Koul, *Weighted Empirical Processes in Dynamic Nonlinear Models*, Springer, 2002.
  DOI: `10.1007/978-1-4613-0055-7`.
* F. R. Hampel, E. M. Ronchetti, P. J. Rousseeuw, and W. A. Stahel,
  *Robust Statistics: The Approach Based on Influence Functions*, John Wiley & Sons, 1986.
  DOI: `10.1002/9781118186435`.
* P. J. Huber, *Robust Statistics*, John Wiley & Sons, 1981.
  DOI: `10.1002/0471725250`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998.
  DOI: `10.1017/cbo9780511802256`.
* F. R. Hampel, "The Influence Curve and Its Role in Robust Estimation",
  *Journal of the American Statistical Association*, 1974.
  DOI: `10.1080/01621459.1974.10482962`.
* Jiwoong Kim, *Estimation of the rate parameter of the probability distribution on the
  regression setup*, arXiv:2311.02858 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Private fold and measurability helpers -/

section Helpers

private lemma le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

private lemma fold_max_const_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) : s.fold max (0 : ℝ) (fun _ ↦ c) = c := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert _ t _ ih =>
    rw [Finset.fold_insert_idem]
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using max_eq_left hc
    · rw [ih ht, max_self]

private lemma measurable_nat_real (g : ℕ → ℝ) : Measurable g :=
  measurable_of_countable g

private lemma abs_centered_indicator_le (x k : ℕ) (u : ℝ) :
    |(if x ≤ k then (1 : ℝ) else 0) - u| ≤ 1 + |u| := by
  refine (abs_sub _ _).trans (add_le_add_left ?_ |u|)
  by_cases hx : x ≤ k <;> simp [hx]

private lemma integral_nat_le_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℕ} (hX₀ : AEMeasurable X₀ P) (k : ℕ) :
    ∫ ω, (if X₀ ω ≤ k then (1 : ℝ) else 0) ∂P = P.real {ω | X₀ ω ≤ k} := by
  have hs : NullMeasurableSet {ω | X₀ ω ≤ k} P :=
    hX₀.nullMeasurable measurableSet_Iic
  have hind : (fun ω ↦ if X₀ ω ≤ k then (1 : ℝ) else 0) =
      {ω | X₀ ω ≤ k}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : X₀ ω ≤ k <;> simp [hω]
  rw [hind, integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]

private lemma memLp_nat_score {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℕ} (hX₀ : AEMeasurable X₀ P) (g : ℕ → ℝ) (B : ℝ)
    (hB : ∀ x, |g x| ≤ B) : MemLp (fun ω ↦ g (X₀ ω)) 2 P :=
  MemLp.of_bound ((measurable_nat_real g).comp_aemeasurable hX₀).aestronglyMeasurable B
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB (X₀ ω))

private lemma memLp_centered_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℕ} (hX₀ : AEMeasurable X₀ P) (k : ℕ) (u : ℝ) :
    MemLp (fun ω ↦ (if X₀ ω ≤ k then (1 : ℝ) else 0) - u) 2 P :=
  memLp_nat_score hX₀ (fun x ↦ (if x ≤ k then (1 : ℝ) else 0) - u) (1 + |u|)
    fun x ↦ abs_centered_indicator_le x k u

end Helpers

/-! ### Normalized Lindeberg Row Weights -/

section LindebergWeights

/-- Row-wise arithmetic mean $n^{-1} \sum_{i=0}^{n-1} d_{n, i}$ of a triangular weight array
`d : ℕ → ℕ → ℝ` on row `n` (returning `0` at `n = 0` by totalized inversion). -/
noncomputable def meanRowWeight (d : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, d n i

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.meanRowWeight`. -/
theorem meanRowWeight_def (d : ℕ → ℕ → ℝ) (n : ℕ) :
    meanRowWeight d n = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, d n i := by rfl

@[simp, grind =]
theorem meanRowWeight_zero (d : ℕ → ℕ → ℝ) : meanRowWeight d 0 = 0 := by
  simp [meanRowWeight_def]

/-- Exact row-sum identity `(n : ℝ) * meanRowWeight d n = ∑ i ∈ Finset.range n, d n i` valid for
every `n : ℕ` (including `n = 0`). -/
theorem mul_meanRowWeight (d : ℕ → ℕ → ℝ) (n : ℕ) :
    (n : ℝ) * meanRowWeight d n = ∑ i ∈ Finset.range n, d n i := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [meanRowWeight_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- A triangular row-weight array `d : ℕ → ℕ → ℝ` satisfies `IsNormalizedLindebergWeights` if every
nonempty row `1 ≤ n` has unit $\ell^2$ norm $\sum_{i=0}^{n-1} d_{n, i}^2 = 1$ and the maximum
squared row weight $\max_{0 \le i < n} d_{n, i}^2$ converges to `0` as `n → ∞`. -/
def IsNormalizedLindebergWeights (d : ℕ → ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, d n i ^ 2 = 1) ∧
    Tendsto (fun n : ℕ ↦ (Finset.range n).fold max 0 (fun i ↦ d n i ^ 2)) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsNormalizedLindebergWeights`. -/
theorem isNormalizedLindebergWeights_def (d : ℕ → ℕ → ℝ) :
    IsNormalizedLindebergWeights d =
      ((∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, d n i ^ 2 = 1) ∧
        Tendsto (fun n : ℕ ↦ (Finset.range n).fold max 0 (fun i ↦ d n i ^ 2)) atTop (𝓝 0)) := by
  rfl

theorem isNormalizedLindebergWeights_iff {d : ℕ → ℕ → ℝ} :
    IsNormalizedLindebergWeights d ↔
      (∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, d n i ^ 2 = 1) ∧
        Tendsto (fun n : ℕ ↦ (Finset.range n).fold max 0 (fun i ↦ d n i ^ 2)) atTop (𝓝 0) := by
  rfl

/-- Unit squared-weight sum $\sum_{i=0}^{n-1} d_{n, i}^2 = 1$ on every nonempty row `1 ≤ n`. -/
theorem IsNormalizedLindebergWeights.sum_sq_eq_one {d : ℕ → ℕ → ℝ}
    (hd : IsNormalizedLindebergWeights d) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, d n i ^ 2 = 1 :=
  hd.1 n hn

/-- Asymptotic convergence $\sum_{i=0}^{n-1} d_{n, i}^2 \to 1$ as `n → ∞` for normalized Lindeberg
row weights. -/
theorem IsNormalizedLindebergWeights.tendsto_sum_sq {d : ℕ → ℕ → ℝ}
    (hd : IsNormalizedLindebergWeights d) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, d n i ^ 2) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hd.sum_sq_eq_one hn).symm

/-- Uniform asymptotic negligibility of normalized Lindeberg row weights: for every `ε > 0`,
eventually all active row weights satisfy `|d n i| ≤ ε` (`i < n`). -/
theorem IsNormalizedLindebergWeights.eventually_abs_le {d : ℕ → ℕ → ℝ}
    (hd : IsNormalizedLindebergWeights d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i < n, |d n i| ≤ ε := by
  filter_upwards [(tendsto_order.mp hd.2).2 (ε ^ 2) (sq_pos_of_pos hε)] with n hn i hi
  have hsq : |d n i| ^ 2 < ε ^ 2 := by
    rw [sq_abs]
    exact (le_fold_max_zero (f := fun j ↦ d n j ^ 2) (Finset.mem_range.mpr hi)).trans_lt hn
  by_contra hnot
  exact hsq.not_ge (pow_le_pow_left₀ hε.le (lt_of_not_ge hnot).le 2)

/-- Canonical equal-weight row array $d_{n, i} = n^{-1/2}$ on row `n`. -/
noncomputable def uniformRowWeight (n _ : ℕ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.uniformRowWeight`. -/
theorem uniformRowWeight_def (n i : ℕ) :
    uniformRowWeight n i = (Real.sqrt (n : ℝ))⁻¹ := by rfl

@[simp, grind =]
theorem uniformRowWeight_apply (n i : ℕ) :
    uniformRowWeight n i = (Real.sqrt (n : ℝ))⁻¹ := by rfl

/-- The canonical uniform weights $d_{n, i} = n^{-1/2}$ satisfy
`PaperLib.ProbabilityTheory.IsNormalizedLindebergWeights`. -/
theorem isNormalizedLindebergWeights_uniformRowWeight :
    IsNormalizedLindebergWeights uniformRowWeight := by
  rw [isNormalizedLindebergWeights_iff]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    simp only [uniformRowWeight_apply, inv_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  · have htend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    have hfun : (fun i : ℕ ↦ uniformRowWeight n i ^ 2) = fun _ ↦ (n : ℝ)⁻¹ := by
      ext _; simp [inv_pow, Real.sq_sqrt hn_pos.le]
    rw [hfun, fold_max_const_eq hne (inv_nonneg.mpr hn_pos.le)]

/-- For canonical uniform weights and `1 ≤ n`,
`(n : ℝ) * meanRowWeight uniformRowWeight n / √n = 1`. -/
theorem mul_meanRowWeight_uniformRowWeight_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * meanRowWeight uniformRowWeight n / Real.sqrt (n : ℝ) = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [mul_meanRowWeight]
  simp only [uniformRowWeight_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hn_pos.le,
    mul_inv_cancel₀ hn_pos.ne']

/-- Non-tautology witness: concentrating all row weight on index `0` (`d n 0 = 1`, `d n i = 0` for
`i ≠ 0`) satisfies $\sum_{i < n} d_{n, i}^2 = 1$ for all `1 ≤ n` yet fails
`PaperLib.ProbabilityTheory.IsNormalizedLindebergWeights`. -/
theorem not_isNormalizedLindebergWeights_single :
    (∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, (if i = 0 then (1 : ℝ) else 0) ^ 2 = 1) ∧
      ¬ IsNormalizedLindebergWeights (fun _ i ↦ if i = 0 then (1 : ℝ) else 0) := by
  refine ⟨fun n hn ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (fun habs ↦ (habs h0).elim)]
    norm_num
  · have hge : ∀ᶠ n : ℕ in atTop,
        (1 : ℝ) ≤ (Finset.range n).fold max 0 (fun i ↦ (if i = 0 then (1 : ℝ) else 0) ^ 2) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      calc
        (1 : ℝ) = (if (0 : ℕ) = 0 then (1 : ℝ) else 0) ^ 2 := by norm_num
        _ ≤ (Finset.range n).fold max 0 (fun i ↦ (if i = 0 then (1 : ℝ) else 0) ^ 2) :=
          le_fold_max_zero (f := fun i ↦ (if i = 0 then (1 : ℝ) else 0) ^ 2) h0
    linarith [ge_of_tendsto h.2 hge]

end LindebergWeights

/-! ### Weighted Discrete Empirical CDF Process & Cramér–von Mises Statistic -/

section DiscreteCvmDefs

/-- Weighted discrete empirical cumulative distribution discrepancy
$\sum_{i=0}^{n-1} d_{n, i} (\mathbf{1}\{X_i(\omega) \le k\} - F(k))$ at threshold `k : ℕ`. -/
noncomputable def discreteEmpDiscrepancy {Ω : Type*} (X : ℕ → Ω → ℕ) (d : ℕ → ℕ → ℝ)
    (F : ℕ → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, d n i * ((if X i ω ≤ k then (1 : ℝ) else 0) - F k)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.discreteEmpDiscrepancy`. -/
theorem discreteEmpDiscrepancy_def {Ω : Type*} (X : ℕ → Ω → ℕ) (d : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (n k : ℕ) (ω : Ω) :
    discreteEmpDiscrepancy X d F n k ω =
      ∑ i ∈ Finset.range n, d n i * ((if X i ω ≤ k then (1 : ℝ) else 0) - F k) := by rfl

@[simp, grind =]
theorem discreteEmpDiscrepancy_apply {Ω : Type*} (X : ℕ → Ω → ℕ) (d : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (n k : ℕ) (ω : Ω) :
    discreteEmpDiscrepancy X d F n k ω =
      ∑ i ∈ Finset.range n, d n i * ((if X i ω ≤ k then (1 : ℝ) else 0) - F k) := by rfl

/-- Centering shift identity relating the discrepancy at `F` to the discrepancy at `F₀` via
`PaperLib.ProbabilityTheory.meanRowWeight`. -/
theorem discreteEmpDiscrepancy_sub_eq {Ω : Type*} (X : ℕ → Ω → ℕ) (d : ℕ → ℕ → ℝ)
    (F F₀ : ℕ → ℝ) (n k : ℕ) (ω : Ω) :
    discreteEmpDiscrepancy X d F n k ω =
      discreteEmpDiscrepancy X d F₀ n k ω - (n : ℝ) * meanRowWeight d n * (F k - F₀ k) := by
  rw [discreteEmpDiscrepancy_def, discreteEmpDiscrepancy_def, mul_meanRowWeight, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Truncated weighted discrete Cramér–von Mises statistic
$\sum_{k=0}^{m} (\sum_{i=0}^{n-1} d_{n, i} (\mathbf{1}\{X_i(\omega) \le k\} - F(k)))^2$ over
`Finset.Iic m`. -/
noncomputable def discreteCvmStat {Ω : Type*} (m : ℕ) (X : ℕ → Ω → ℕ) (d : ℕ → ℕ → ℝ)
    (F : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Iic m, discreteEmpDiscrepancy X d F n k ω ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.discreteCvmStat`. -/
theorem discreteCvmStat_def {Ω : Type*} (m : ℕ) (X : ℕ → Ω → ℕ) (d : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    discreteCvmStat m X d F n ω = ∑ k ∈ Finset.Iic m, discreteEmpDiscrepancy X d F n k ω ^ 2 := by
  rfl

@[simp, grind =]
theorem discreteCvmStat_apply {Ω : Type*} (m : ℕ) (X : ℕ → Ω → ℕ) (d : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    discreteCvmStat m X d F n ω = ∑ k ∈ Finset.Iic m, discreteEmpDiscrepancy X d F n k ω ^ 2 := by
  rfl

/-- Unconditional nonnegativity of `PaperLib.ProbabilityTheory.discreteCvmStat`. -/
theorem discreteCvmStat_nonneg {Ω : Type*} (m : ℕ) (X : ℕ → Ω → ℕ) (d : ℕ → ℕ → ℝ) (F : ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    0 ≤ discreteCvmStat m X d F n ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Asymptotic score variance quadratic form
$\sum_{i=0}^m \sum_{j=0}^m c_i c_j (\min(F_0(i), F_0(j)) - F_0(i) F_0(j))$ on `{0, ..., m}`. -/
noncomputable def discreteScoreCov (m : ℕ) (F₀ c : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Iic m, ∑ j ∈ Finset.Iic m, c i * c j * (min (F₀ i) (F₀ j) - F₀ i * F₀ j)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.discreteScoreCov`. -/
theorem discreteScoreCov_def (m : ℕ) (F₀ c : ℕ → ℝ) :
    discreteScoreCov m F₀ c =
      ∑ i ∈ Finset.Iic m, ∑ j ∈ Finset.Iic m, c i * c j * (min (F₀ i) (F₀ j) - F₀ i * F₀ j) := by
  rfl

@[simp, grind =]
theorem discreteScoreCov_zero_right (m : ℕ) (F₀ : ℕ → ℝ) :
    discreteScoreCov m F₀ 0 = 0 := by
  simp [discreteScoreCov_def]

/-- Rewriting any finite linear combination of weighted discrete empirical discrepancies as a
row-weighted sum of single-observation scores. -/
theorem sum_mul_discreteEmpDiscrepancy_eq {Ω : Type*} (m : ℕ) (X : ℕ → Ω → ℕ)
    (d : ℕ → ℕ → ℝ) (F₀ c : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.Iic m, c k * discreteEmpDiscrepancy X d F₀ n k ω =
      ∑ i ∈ Finset.range n, d n i *
        ∑ k ∈ Finset.Iic m, c k * ((if X i ω ≤ k then (1 : ℝ) else 0) - F₀ k) := by
  simp only [discreteEmpDiscrepancy_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end DiscreteCvmDefs

/-! ### Exact Finite-Sample Moments, Score Covariance, and Weighted Empirical Score CLT -/

section DiscreteCvmMomentsAndCLT

private lemma min_cdf_eq_of_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X₀ : Ω → ℕ} {F₀ : ℕ → ℝ}
    (hF₀ : ∀ k ≤ m, F₀ k = P.real {ω | X₀ ω ≤ k}) {j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) :
    F₀ (min j k) = min (F₀ j) (F₀ k) := by
  rcases le_total j k with hjk | hkj
  · have hmono : F₀ j ≤ F₀ k := by
      rw [hF₀ j hj, hF₀ k hk]
      exact measureReal_mono (fun _ hω ↦ le_trans hω hjk) (measure_ne_top P _)
    rw [min_eq_left hjk, min_eq_left hmono]
  · have hmono : F₀ k ≤ F₀ j := by
      rw [hF₀ k hk, hF₀ j hj]
      exact measureReal_mono (fun _ hω ↦ le_trans hω hkj) (measure_ne_top P _)
    rw [min_eq_right hkj, min_eq_right hmono]

private lemma integral_centered_indicator_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X₀ : Ω → ℕ} {F₀ : ℕ → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hF₀ : ∀ k ≤ m, F₀ k = P.real {ω | X₀ ω ≤ k}) {k : ℕ} (hk : k ≤ m) :
    ∫ ω, ((if X₀ ω ≤ k then (1 : ℝ) else 0) - F₀ k) ∂P = 0 := by
  have hint : Integrable (fun ω ↦ if X₀ ω ≤ k then (1 : ℝ) else 0) P :=
    (memLp_centered_indicator hX₀ k 0).integrable one_le_two |>.congr
      (.of_forall fun _ ↦ sub_zero _)
  rw [integral_sub hint (integrable_const _), integral_nat_le_indicator hX₀ k, integral_const,
    probReal_univ, smul_eq_mul, one_mul, ← hF₀ k hk, sub_self]

private lemma integral_centered_indicator_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X₀ : Ω → ℕ} {F₀ : ℕ → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hF₀ : ∀ l ≤ m, F₀ l = P.real {ω | X₀ ω ≤ l}) {j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) :
    ∫ ω, ((if X₀ ω ≤ j then (1 : ℝ) else 0) - F₀ j) *
        ((if X₀ ω ≤ k then (1 : ℝ) else 0) - F₀ k) ∂P =
      min (F₀ j) (F₀ k) - F₀ j * F₀ k := by
  let I : ℕ → Ω → ℝ := fun l ω ↦ if X₀ ω ≤ l then (1 : ℝ) else 0
  have hI_int : ∀ l, Integrable (I l) P := fun l ↦
    (memLp_centered_indicator hX₀ l 0).integrable one_le_two |>.congr
      (.of_forall fun _ ↦ sub_zero _)
  have hexpand : (fun ω ↦ (I j ω - F₀ j) * (I k ω - F₀ k)) =
      fun ω ↦ (I (min j k) ω - F₀ k * I j ω) - (F₀ j * I k ω - F₀ j * F₀ k) := by
    ext ω; dsimp only [I]
    by_cases hωj : X₀ ω ≤ j <;> by_cases hωk : X₀ ω ≤ k <;> simp [hωj, hωk] <;> ring
  have h1 : Integrable (fun ω ↦ I (min j k) ω - F₀ k * I j ω) P :=
    (hI_int (min j k)).sub ((hI_int j).const_mul _)
  have h2 : Integrable (fun ω ↦ F₀ j * I k ω - F₀ j * F₀ k) P :=
    ((hI_int k).const_mul _).sub (integrable_const _)
  change ∫ ω, (I j ω - F₀ j) * (I k ω - F₀ k) ∂P = min (F₀ j) (F₀ k) - F₀ j * F₀ k
  rw [hexpand, integral_sub h1 h2, integral_sub (hI_int (min j k)) ((hI_int j).const_mul _),
    integral_sub ((hI_int k).const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  dsimp only [I]
  rw [integral_nat_le_indicator hX₀ (min j k), integral_nat_le_indicator hX₀ j,
    integral_nat_le_indicator hX₀ k, ← hF₀ (min j k) (min_le_of_left_le hj), ← hF₀ j hj,
    ← hF₀ k hk, min_cdf_eq_of_measureReal hF₀ hj hk]
  ring

/-- Nonnegativity of `PaperLib.ProbabilityTheory.discreteScoreCov m F₀ c` whenever `F₀` is
monotone on `{0, ..., m}` and takes values in `[0, 1]`. -/
theorem discreteScoreCov_nonneg {m : ℕ} {F₀ : ℕ → ℝ} (hmono : MonotoneOn F₀ (Set.Iic m))
    (hmem : ∀ k ≤ m, F₀ k ∈ Set.Icc 0 1) (c : ℕ → ℝ) :
    0 ≤ discreteScoreCov m F₀ c := by
  let p : ℕ → ℝ := fun r ↦
    if r = 0 then F₀ 0
    else if r ≤ m then F₀ r - F₀ (r - 1)
    else 1 - F₀ m
  have hp_nonneg : ∀ r ∈ Finset.Iic (m + 1), 0 ≤ p r := fun r _ ↦ by
    dsimp only [p]
    split_ifs with hr0 hle
    · exact (hmem 0 (Nat.zero_le m)).1
    · exact sub_nonneg.mpr (hmono (Nat.sub_le r 1 |>.trans hle) hle (Nat.sub_le r 1))
    · exact sub_nonneg.mpr (hmem m le_rfl).2
  have hsum_Iic : ∀ k ≤ m, ∑ r ∈ Finset.Iic k, p r = F₀ k := by
    intro k hk
    induction k with
    | zero =>
      have h0 : Finset.Iic (0 : ℕ) = {0} := by ext r; simp
      rw [h0, Finset.sum_singleton]; simp [p]
    | succ k ih =>
      have hIic : Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) := by
        ext r; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
      rw [hIic, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hk)]
      have hpk : p (k + 1) = F₀ (k + 1) - F₀ k := by
        dsimp only [p]
        simp [hk]
      rw [hpk]; ring
  have hsum_all : ∑ r ∈ Finset.Iic (m + 1), p r = 1 := by
    have hIic : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
      ext r; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hIic, Finset.sum_insert (by simp), hsum_Iic m le_rfl]
    have hpm : p (m + 1) = 1 - F₀ m := by
      dsimp only [p]
      have hnot : ¬ m + 1 ≤ m := by omega
      simp [hnot]
    rw [hpm]; ring
  have hsum_ind : ∀ k ≤ m,
      ∑ r ∈ Finset.Iic (m + 1), p r * (if r ≤ k then (1 : ℝ) else 0) = F₀ k := fun k hk ↦ by
    have hite : ∀ r, p r * (if r ≤ k then (1 : ℝ) else 0) = if r ≤ k then p r else 0 := fun r ↦ by
      by_cases hr : r ≤ k <;> simp [hr]
    simp_rw [hite]
    rw [← Finset.sum_filter, ← hsum_Iic k hk]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp only [Finset.mem_filter, Finset.mem_Iic]; omega
  have heq : discreteScoreCov m F₀ c =
      ∑ r ∈ Finset.Iic (m + 1), p r *
        (∑ k ∈ Finset.Iic m, c k * ((if r ≤ k then (1 : ℝ) else 0) - F₀ k)) ^ 2 := by
    trans ∑ i ∈ Finset.Iic m, ∑ j ∈ Finset.Iic m, c i * c j *
      ∑ r ∈ Finset.Iic (m + 1), p r *
        (((if r ≤ i then (1 : ℝ) else 0) - F₀ i) * ((if r ≤ j then (1 : ℝ) else 0) - F₀ j))
    · rw [discreteScoreCov_def]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hi' : i ≤ m := Finset.mem_Iic.mp hi
      have hj' : j ≤ m := Finset.mem_Iic.mp hj
      congr 1
      have hmin_eq : min (F₀ i) (F₀ j) = F₀ (min i j) := by
        rcases le_total i j with hij | hji
        · rw [min_eq_left hij, min_eq_left (hmono hi' hj' hij)]
        · rw [min_eq_right hji, min_eq_right (hmono hj' hi' hji)]
      have hrew : ∀ r, p r *
          (((if r ≤ i then (1 : ℝ) else 0) - F₀ i) * ((if r ≤ j then (1 : ℝ) else 0) - F₀ j)) =
          p r * (if r ≤ min i j then (1 : ℝ) else 0) -
            F₀ j * (p r * (if r ≤ i then (1 : ℝ) else 0)) -
            F₀ i * (p r * (if r ≤ j then (1 : ℝ) else 0)) + F₀ i * F₀ j * p r := fun r ↦ by
        by_cases hri : r ≤ i <;> by_cases hrj : r ≤ j <;> simp [hri, hrj] <;> ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_ind (min i j) (min_le_of_left_le hi'), hsum_ind i hi', hsum_ind j hj', hsum_all,
        hmin_eq]
      ring
    · symm
      have hsq : ∀ r, p r *
            (∑ k ∈ Finset.Iic m, c k * ((if r ≤ k then (1 : ℝ) else 0) - F₀ k)) ^ 2 =
          ∑ i ∈ Finset.Iic m, ∑ j ∈ Finset.Iic m, c i * c j *
            (p r * (((if r ≤ i then (1 : ℝ) else 0) - F₀ i) *
              ((if r ≤ j then (1 : ℝ) else 0) - F₀ j))) := fun r ↦ by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [heq]
  exact Finset.sum_nonneg fun r hr ↦ mul_nonneg (hp_nonneg r hr) (sq_nonneg _)

/-- Nonnegativity of `PaperLib.ProbabilityTheory.discreteScoreCov m F₀ c` when `F₀` matches the
cumulative probabilities `P.real {ω | X₀ ω ≤ k}` of a discrete random variable `X₀` on
`{0, ..., m}`. -/
theorem discreteScoreCov_nonneg_of_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X₀ : Ω → ℕ} {F₀ : ℕ → ℝ}
    (hF₀ : ∀ k ≤ m, F₀ k = P.real {ω | X₀ ω ≤ k}) (c : ℕ → ℝ) :
    0 ≤ discreteScoreCov m F₀ c := by
  refine discreteScoreCov_nonneg (fun i hi j hj hij ↦ ?_) (fun k hk ↦ ?_) c
  · rw [hF₀ i hi, hF₀ j hj]
    exact measureReal_mono (fun _ hω ↦ le_trans hω hij) (measure_ne_top P _)
  · rw [hF₀ k hk]
    exact ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ⟩

/-- Unbiasedness (`𝔼[discreteEmpDiscrepancy X d F₀ n k] = 0`) at every threshold `k ≤ m` under
identically distributed observations with cumulative distribution `F₀` on `{0, ..., m}`. -/
theorem integral_discreteEmpDiscrepancy_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → ℕ} {F₀ : ℕ → ℝ}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hF₀ : ∀ k ≤ m, F₀ k = P.real {ω | X 0 ω ≤ k}) (d : ℕ → ℕ → ℝ) (n : ℕ) {k : ℕ}
    (hk : k ≤ m) :
    ∫ ω, discreteEmpDiscrepancy X d F₀ n k ω ∂P = 0 := by
  let g : ℕ → ℝ := fun x ↦ (if x ≤ k then (1 : ℝ) else 0) - F₀ k
  simp_rw [discreteEmpDiscrepancy_def]
  rw [integral_finsetSum _ fun i _ ↦
    ((memLp_centered_indicator (hident i).aemeasurable_fst k (F₀ k)).integrable
      one_le_two).const_mul (d n i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hid_g : IdentDistrib (fun ω ↦ g (X i ω)) (fun ω ↦ g (X 0 ω)) P P :=
    (hident i).comp (measurable_nat_real g)
  rw [integral_const_mul]
  change d n i * ∫ ω, g (X i ω) ∂P = 0
  rw [hid_g.integral_eq]
  dsimp only [g]
  rw [integral_centered_indicator_eq_zero (hident 0).aemeasurable_fst hF₀ hk, mul_zero]

/-- Exact finite-sample covariance
`∫ ω, discreteEmpDiscrepancy X d F₀ n j ω * discreteEmpDiscrepancy X d F₀ n k ω ∂P =
min (F₀ j) (F₀ k) - F₀ j * F₀ k` for `j ≤ m`, `k ≤ m` under independent identically distributed
observations and normalized row weights $\sum_{i=0}^{n-1} d_{n, i}^2 = 1$. -/
theorem integral_discreteEmpDiscrepancy_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → ℕ} {d : ℕ → ℕ → ℝ} {F₀ : ℕ → ℝ} {n j k : ℕ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hF₀ : ∀ l ≤ m, F₀ l = P.real {ω | X 0 ω ≤ l}) (hd : ∑ i ∈ Finset.range n, d n i ^ 2 = 1)
    (hj : j ≤ m) (hk : k ≤ m) :
    ∫ ω, discreteEmpDiscrepancy X d F₀ n j ω * discreteEmpDiscrepancy X d F₀ n k ω ∂P =
      min (F₀ j) (F₀ k) - F₀ j * F₀ k := by
  let gj : ℕ → ℝ := fun x ↦ (if x ≤ j then (1 : ℝ) else 0) - F₀ j
  let gk : ℕ → ℝ := fun x ↦ (if x ≤ k then (1 : ℝ) else 0) - F₀ k
  have hmem_j : ∀ i, MemLp (fun ω ↦ gj (X i ω)) 2 P := fun i ↦
    memLp_centered_indicator (hident i).aemeasurable_fst j (F₀ j)
  have hmem_k : ∀ i, MemLp (fun ω ↦ gk (X i ω)) 2 P := fun i ↦
    memLp_centered_indicator (hident i).aemeasurable_fst k (F₀ k)
  have hint_prod : ∀ i i', Integrable
      (fun ω ↦ (d n i * gj (X i ω)) * (d n i' * gk (X i' ω))) P := fun i i' ↦
    ((hmem_j i).const_mul (d n i)).integrable_mul ((hmem_k i').const_mul (d n i'))
  have hexpand : (fun ω ↦ discreteEmpDiscrepancy X d F₀ n j ω *
        discreteEmpDiscrepancy X d F₀ n k ω) =
      fun ω ↦ ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range n,
        (d n i * gj (X i ω)) * (d n i' * gk (X i' ω)) := by
    ext ω
    simp only [discreteEmpDiscrepancy_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hexpand,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun i' _ ↦ hint_prod i i']
  have hinner : ∀ i ∈ Finset.range n,
      ∫ ω, (∑ i' ∈ Finset.range n, (d n i * gj (X i ω)) * (d n i' * gk (X i' ω))) ∂P =
        d n i ^ 2 * (min (F₀ j) (F₀ k) - F₀ j * F₀ k) := fun i hi ↦ by
    rw [integral_finsetSum _ fun i' _ ↦ hint_prod i i',
      Finset.sum_eq_single i (fun i' _ hii' ↦ ?_) (fun habs ↦ (habs hi).elim)]
    · have hid_jk : IdentDistrib (fun ω ↦ gj (X i ω) * gk (X i ω))
          (fun ω ↦ gj (X 0 ω) * gk (X 0 ω)) P P :=
        (hident i).comp ((measurable_nat_real gj).mul (measurable_nat_real gk))
      have hrew : (fun ω ↦ (d n i * gj (X i ω)) * (d n i * gk (X i ω))) =
          fun ω ↦ d n i ^ 2 * (gj (X i ω) * gk (X i ω)) := by ext _; ring
      rw [hrew, integral_const_mul, hid_jk.integral_eq]
      dsimp only [gj, gk]
      rw [integral_centered_indicator_mul_eq (hident 0).aemeasurable_fst hF₀ hj hk]
    · have hind_ii' : IndepFun (fun ω ↦ d n i * gj (X i ω)) (fun ω ↦ d n i' * gk (X i' ω)) P :=
        (hindep.indepFun hii'.symm).comp
          (measurable_const.mul (measurable_nat_real gj))
          (measurable_const.mul (measurable_nat_real gk))
      rw [hind_ii'.integral_fun_mul_eq_mul_integral
        ((hmem_j i).const_mul (d n i)).aestronglyMeasurable
        ((hmem_k i').const_mul (d n i')).aestronglyMeasurable]
      have hid_j : IdentDistrib (fun ω ↦ gj (X i ω)) (fun ω ↦ gj (X 0 ω)) P P :=
        (hident i).comp (measurable_nat_real gj)
      rw [integral_const_mul, hid_j.integral_eq]
      dsimp only [gj]
      rw [integral_centered_indicator_eq_zero (hident 0).aemeasurable_fst hF₀ hj, mul_zero,
        zero_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hd, one_mul]

/-- Exact finite-sample covariance under `PaperLib.ProbabilityTheory.IsNormalizedLindebergWeights`
for `1 ≤ n`. -/
theorem IsNormalizedLindebergWeights.integral_discreteEmpDiscrepancy_mul_eq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → ℕ}
    {d : ℕ → ℕ → ℝ} {F₀ : ℕ → ℝ} {n j k : ℕ} (hd : IsNormalizedLindebergWeights d)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hF₀ : ∀ l ≤ m, F₀ l = P.real {ω | X 0 ω ≤ l}) (hn : 1 ≤ n) (hj : j ≤ m) (hk : k ≤ m) :
    ∫ ω, discreteEmpDiscrepancy X d F₀ n j ω * discreteEmpDiscrepancy X d F₀ n k ω ∂P =
      min (F₀ j) (F₀ k) - F₀ j * F₀ k :=
  PaperLib.ProbabilityTheory.integral_discreteEmpDiscrepancy_mul_eq hindep hident hF₀
    (hd.sum_sq_eq_one hn) hj hk

/-- Exact finite-sample expectation
`∫ ω, discreteCvmStat m X d F₀ n ω ∂P = ∑ k ∈ Finset.Iic m, F₀ k * (1 - F₀ k)` under independent
identically distributed observations and normalized row weights
$\sum_{i=0}^{n-1} d_{n, i}^2 = 1$. -/
theorem integral_discreteCvmStat_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → ℕ} {d : ℕ → ℕ → ℝ} {F₀ : ℕ → ℝ} {n : ℕ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hF₀ : ∀ k ≤ m, F₀ k = P.real {ω | X 0 ω ≤ k}) (hd : ∑ i ∈ Finset.range n, d n i ^ 2 = 1) :
    ∫ ω, discreteCvmStat m X d F₀ n ω ∂P = ∑ k ∈ Finset.Iic m, F₀ k * (1 - F₀ k) := by
  have hmem_disc : ∀ k, MemLp (discreteEmpDiscrepancy X d F₀ n k) 2 P := fun k ↦ by
    have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.range n,
        d n i * ((if X i ω ≤ k then (1 : ℝ) else 0) - F₀ k)) 2 P :=
      memLp_finsetSum (Finset.range n) fun i _ ↦
        (memLp_centered_indicator (hident i).aemeasurable_fst k (F₀ k)).const_mul (d n i)
    exact hsum.ae_eq (.of_forall fun ω ↦ (discreteEmpDiscrepancy_def X d F₀ n k ω).symm)
  simp_rw [discreteCvmStat_def]
  rw [integral_finsetSum _ fun k _ ↦ (hmem_disc k).integrable_sq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Finset.mem_Iic.mp hk
  simp_rw [sq]
  rw [integral_discreteEmpDiscrepancy_mul_eq hindep hident hF₀ hd hk_le hk_le, min_self]
  ring

/-- Exact finite-sample expectation of `PaperLib.ProbabilityTheory.discreteCvmStat` under
`PaperLib.ProbabilityTheory.IsNormalizedLindebergWeights` for `1 ≤ n`. -/
theorem IsNormalizedLindebergWeights.integral_discreteCvmStat_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → ℕ} {d : ℕ → ℕ → ℝ}
    {F₀ : ℕ → ℝ} {n : ℕ} (hd : IsNormalizedLindebergWeights d) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hF₀ : ∀ k ≤ m, F₀ k = P.real {ω | X 0 ω ≤ k})
    (hn : 1 ≤ n) :
    ∫ ω, discreteCvmStat m X d F₀ n ω ∂P = ∑ k ∈ Finset.Iic m, F₀ k * (1 - F₀ k) :=
  PaperLib.ProbabilityTheory.integral_discreteCvmStat_eq hindep hident hF₀ (hd.sum_sq_eq_one hn)

/-- Second moment of a single-observation linear score
$\sum_{k=0}^m c_k (\mathbf{1}\{X_0 \le k\} - F_0(k))$ equals
`PaperLib.ProbabilityTheory.discreteScoreCov m F₀ c`. -/
theorem integral_sq_sum_score_eq_discreteScoreCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X₀ : Ω → ℕ} {F₀ : ℕ → ℝ} (hX₀ : AEMeasurable X₀ P)
    (hF₀ : ∀ k ≤ m, F₀ k = P.real {ω | X₀ ω ≤ k}) (c : ℕ → ℝ) :
    ∫ ω, (∑ k ∈ Finset.Iic m, c k * ((if X₀ ω ≤ k then (1 : ℝ) else 0) - F₀ k)) ^ 2 ∂P =
      discreteScoreCov m F₀ c := by
  let g : ℕ → ℕ → ℝ := fun k x ↦ c k * ((if x ≤ k then (1 : ℝ) else 0) - F₀ k)
  have hmem : ∀ k, MemLp (fun ω ↦ g k (X₀ ω)) 2 P := fun k ↦
    (memLp_centered_indicator hX₀ k (F₀ k)).const_mul (c k)
  have hint_prod : ∀ i j, Integrable (fun ω ↦ g i (X₀ ω) * g j (X₀ ω)) P := fun i j ↦
    (hmem i).integrable_mul (hmem j)
  have hexpand :
      (fun ω ↦ (∑ k ∈ Finset.Iic m, c k * ((if X₀ ω ≤ k then (1 : ℝ) else 0) - F₀ k)) ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.Iic m, ∑ j ∈ Finset.Iic m, g i (X₀ ω) * g j (X₀ ω) := by
    ext ω
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hexpand,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j,
    discreteScoreCov_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_prod i j]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hrew : (fun ω ↦ g i (X₀ ω) * g j (X₀ ω)) = fun ω ↦ c i * c j *
      (((if X₀ ω ≤ i then (1 : ℝ) else 0) - F₀ i) *
        ((if X₀ ω ≤ j then (1 : ℝ) else 0) - F₀ j)) := by
    ext _; dsimp only [g]; ring
  rw [hrew, integral_const_mul,
    integral_centered_indicator_mul_eq hX₀ hF₀ (Finset.mem_Iic.mp hi) (Finset.mem_Iic.mp hj)]

/-- **Weighted Discrete Empirical Score Central Limit Theorem**: for independent identically
distributed `ℕ`-valued observations `X` with cumulative distribution `F₀` on `{0, ..., m}`,
normalized Lindeberg row weights `d`, and scaling sequence `a n → s`, the scaled linear empirical
score `a n * ∑ k ∈ Finset.Iic m, c k * discreteEmpDiscrepancy X d F₀ n k ω` converges in
distribution to `gaussianReal 0 (s ^ 2 * discreteScoreCov m F₀ c)`. -/
theorem tendstoInDistribution_sum_mul_discreteEmpDiscrepancy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {m : ℕ} {X : ℕ → Ω → ℕ} {d : ℕ → ℕ → ℝ} {F₀ c : ℕ → ℝ}
    {a : ℕ → ℝ} {s : ℝ} {Z : Ω' → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hF₀ : ∀ k ≤ m, F₀ k = P.real {ω | X 0 ω ≤ k})
    (hd : IsNormalizedLindebergWeights d) (ha : Tendsto a atTop (𝓝 s))
    (hZ : HasLaw Z (gaussianReal 0 ⟨s ^ 2 * discreteScoreCov m F₀ c,
      mul_nonneg (sq_nonneg s) (discreteScoreCov_nonneg_of_measureReal hF₀ c)⟩) P') :
    TendstoInDistribution
      (fun n ω ↦ a n * ∑ k ∈ Finset.Iic m, c k * discreteEmpDiscrepancy X d F₀ n k ω)
      atTop Z (fun _ ↦ P) P' := by
  let v : ℝ≥0 := ⟨s ^ 2 * discreteScoreCov m F₀ c,
    mul_nonneg (sq_nonneg s) (discreteScoreCov_nonneg_of_measureReal hF₀ c)⟩
  let g : ℕ → ℝ := fun x ↦ ∑ k ∈ Finset.Iic m, c k * ((if x ≤ k then (1 : ℝ) else 0) - F₀ k)
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  let B : ℝ := ∑ k ∈ Finset.Iic m, |c k| * (1 + |F₀ k|)
  have hg_bd : ∀ x, |g x| ≤ B := fun x ↦ by
    dsimp only [g, B]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_centered_indicator_le x k (F₀ k)) (abs_nonneg _)
  have hY0_mem : MemLp (Y 0) 2 P :=
    memLp_nat_score (hident 0).aemeasurable_fst g B hg_bd
  have hident_Y : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (hident i).comp (measurable_nat_real g)
  have hindep_Y : iIndepFun Y P :=
    hindep.comp (fun _ ↦ g) (fun _ ↦ measurable_nat_real g)
  have hY0_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    dsimp only [Y, g]
    rw [integral_finsetSum _ fun k _ ↦
      ((memLp_centered_indicator (hident 0).aemeasurable_fst k (F₀ k)).integrable
        one_le_two).const_mul (c k)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_const_mul,
      integral_centered_indicator_eq_zero (hident 0).aemeasurable_fst hF₀ (Finset.mem_Iic.mp hk),
      mul_zero]
  have hY0_sq : ∫ ω, Y 0 ω ^ 2 ∂P = discreteScoreCov m F₀ c :=
    integral_sq_sum_score_eq_discreteScoreCov (hident 0).aemeasurable_fst hF₀ c
  have hw_sq : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (a n * d n i) ^ 2) atTop (𝓝 (s ^ 2)) := by
    have hrew : (fun n ↦ ∑ i ∈ Finset.range n, (a n * d n i) ^ 2) =
        fun n ↦ a n ^ 2 * ∑ i ∈ Finset.range n, d n i ^ 2 := by
      ext n; simp_rw [mul_pow]; rw [← Finset.mul_sum]
    rw [hrew]
    simpa using (ha.pow 2).mul hd.tendsto_sum_sq
  have hw_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i < n, |a n * d n i| ≤ ε := fun ε hε ↦ by
    let M : ℝ := |s| + 1
    have hM_pos : 0 < M := by positivity
    have ha_lt : ∀ᶠ n in atTop, |a n| < M := by
      filter_upwards [(Metric.tendsto_nhds.mp ha) 1 zero_lt_one] with n hn
      rw [Real.dist_eq] at hn
      dsimp only [M]
      linarith [abs_sub_abs_le_abs_sub (a n) s]
    filter_upwards [ha_lt, hd.eventually_abs_le (div_pos hε hM_pos)] with n ha_n hd_n i hi
    rw [abs_mul]
    calc
      |a n| * |d n i| ≤ M * (ε / M) :=
        mul_le_mul ha_n.le (hd_n i hi) (abs_nonneg _) hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hlind : IsLindebergArray (fun n i ω ↦ (a n * d n i) * Y i ω) id (fun _ ↦ P) :=
    isLindebergArray_mul_of_identDistrib hY0_mem hident_Y hw_sq hw_max
  have hsum_rew :
      (fun n ω ↦ a n * ∑ k ∈ Finset.Iic m, c k * discreteEmpDiscrepancy X d F₀ n k ω) =
        fun n ω ↦ ∑ i ∈ Finset.range n, (a n * d n i) * Y i ω := by
    ext n ω
    rw [sum_mul_discreteEmpDiscrepancy_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Y, g]; ring
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (id n), ∫ ω, ((a n * d n j) * Y j ω) ^ 2 ∂P)
      atTop (𝓝 (v : ℝ)) := by
    change Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, ((a n * d n i) * Y i ω) ^ 2 ∂P)
      atTop (𝓝 (s ^ 2 * discreteScoreCov m F₀ c))
    refine (hw_sq.mul_const (discreteScoreCov m F₀ c)).congr fun n ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hid_sq : IdentDistrib (fun ω ↦ Y i ω ^ 2) (fun ω ↦ Y 0 ω ^ 2) P P :=
      (hident_Y i).comp (u := fun y : ℝ ↦ y ^ 2) (by fun_prop)
    simp_rw [mul_pow, integral_const_mul, hid_sq.integral_eq, hY0_sq]
  rw [hsum_rew]
  exact hlind.tendstoInDistribution_sum
    (fun n ↦ (hindep_Y.restrict (Finset.range n)).comp
      (fun i y ↦ (a n * d n i.val) * y) (fun _ ↦ by fun_prop))
    (fun n i _ ↦ by rw [integral_const_mul, (hident_Y i).integral_eq, hY0_mean, mul_zero])
    hvar hZ

end DiscreteCvmMomentsAndCLT

/-! ### Hampel's Gross-Error Contamination & Implicit 1D $M$-Estimator Influence Function -/

section HampelInfluence

/-- Hampel's point-mass gross-error contamination measure
$(1 - \nu) P_0 + \nu \delta_z$ on a measurable space `𝒳`. -/
noncomputable def grossErrorMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] (P₀ : Measure 𝒳) (z : 𝒳)
    (ν : ℝ) : Measure 𝒳 :=
  ENNReal.ofReal (1 - ν) • P₀ + ENNReal.ofReal ν • Measure.dirac z

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.grossErrorMeasure`. -/
theorem grossErrorMeasure_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P₀ : Measure 𝒳) (z : 𝒳)
    (ν : ℝ) :
    grossErrorMeasure P₀ z ν =
      ENNReal.ofReal (1 - ν) • P₀ + ENNReal.ofReal ν • Measure.dirac z := by rfl

@[simp, grind =]
theorem grossErrorMeasure_zero {𝒳 : Type*} [MeasurableSpace 𝒳] (P₀ : Measure 𝒳) (z : 𝒳) :
    grossErrorMeasure P₀ z 0 = P₀ := by
  simp [grossErrorMeasure_def]

@[simp, grind =]
theorem grossErrorMeasure_one {𝒳 : Type*} [MeasurableSpace 𝒳] (P₀ : Measure 𝒳) (z : 𝒳) :
    grossErrorMeasure P₀ z 1 = Measure.dirac z := by
  simp [grossErrorMeasure_def]

/-- For a probability measure `P₀` and contamination weight `ν ∈ Set.Icc 0 1`,
`grossErrorMeasure P₀ z ν` is a probability measure. -/
theorem isProbabilityMeasure_grossErrorMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] (P₀ : Measure 𝒳)
    [IsProbabilityMeasure P₀] (z : 𝒳) {ν : ℝ} (hν : ν ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (grossErrorMeasure P₀ z ν) := by
  refine ⟨?_⟩
  rw [grossErrorMeasure_def]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hν.2) hν.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Every gross-error contamination `grossErrorMeasure P₀ z ν` with `ν ∈ Set.Icc 0 1` belongs to
Huber's contamination neighborhood `ProbabilityTheory.contaminationNeighborhood ν P₀`. -/
theorem grossErrorMeasure_mem_contaminationNeighborhood {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P₀ : Measure 𝒳) [IsProbabilityMeasure P₀] (z : 𝒳) {ν : ℝ} (hν : ν ∈ Set.Icc 0 1) :
    grossErrorMeasure P₀ z ν ∈ contaminationNeighborhood ν P₀ := by
  rw [mem_contaminationNeighborhood_iff]
  exact ⟨isProbabilityMeasure_grossErrorMeasure P₀ z hν, Measure.dirac z, inferInstance,
    grossErrorMeasure_def P₀ z ν⟩

/-- Real-valued probability evaluation of `PaperLib.ProbabilityTheory.grossErrorMeasure` on a
measurable set `s` for `ν ∈ Set.Icc 0 1`. -/
theorem grossErrorMeasure_real_apply {𝒳 : Type*} [MeasurableSpace 𝒳] (P₀ : Measure 𝒳)
    [IsProbabilityMeasure P₀] (z : 𝒳) {ν : ℝ} (hν : ν ∈ Set.Icc 0 1) {s : Set 𝒳}
    (hs : MeasurableSet s) [Decidable (z ∈ s)] :
    (grossErrorMeasure P₀ z ν).real s =
      (1 - ν) * P₀.real s + ν * (if z ∈ s then 1 else 0) := by
  rw [Measure.real, grossErrorMeasure_def]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₀ s))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Measure.dirac z) s)),
    Measure.dirac_apply' z hs, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hν.2), ENNReal.toReal_ofReal hν.1]
  congr 1
  congr 1
  by_cases hz : z ∈ s <;> simp [hz]

/-- Indicator-form real-valued probability evaluation of
`PaperLib.ProbabilityTheory.grossErrorMeasure` on a measurable set `s` for `ν ∈ Set.Icc 0 1`
(requiring no `Decidable (z ∈ s)` instance). -/
theorem grossErrorMeasure_real_apply_indicator {𝒳 : Type*} [MeasurableSpace 𝒳] (P₀ : Measure 𝒳)
    [IsProbabilityMeasure P₀] (z : 𝒳) {ν : ℝ} (hν : ν ∈ Set.Icc 0 1) {s : Set 𝒳}
    (hs : MeasurableSet s) :
    (grossErrorMeasure P₀ z ν).real s =
      (1 - ν) * P₀.real s + ν * s.indicator (1 : 𝒳 → ℝ) z := by
  classical
  rw [grossErrorMeasure_real_apply P₀ z hν hs]
  congr 2

/-- Bochner integral against `PaperLib.ProbabilityTheory.grossErrorMeasure` for `ν ∈ Set.Icc 0 1`
and a measurable `P₀`-integrable real function `g`. -/
theorem integral_grossErrorMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] (P₀ : Measure 𝒳) (z : 𝒳)
    {ν : ℝ} (hν : ν ∈ Set.Icc 0 1) {g : 𝒳 → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable g P₀) :
    ∫ x, g x ∂(grossErrorMeasure P₀ z ν) = (1 - ν) * ∫ x, g x ∂P₀ + ν * g z := by
  have hdirac_int : Integrable g (Measure.dirac z) :=
    (integrable_const (g z)).congr (ae_eq_dirac' hg_meas).symm
  rw [grossErrorMeasure_def,
    integral_add_measure (hg_int.smul_measure ENNReal.ofReal_ne_top)
      (hdirac_int.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac' g z hg_meas.stronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hν.2), ENNReal.toReal_ofReal hν.1, smul_eq_mul,
    smul_eq_mul]

/-- On spaces with measurable singletons (`ℝ`, `ℕ`, etc.), `integral_grossErrorMeasure` holds for
every `P₀`-integrable function `g : 𝒳 → ℝ` without requiring global measurability of `g`. -/
theorem integral_grossErrorMeasure_of_measurableSingleton {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (P₀ : Measure 𝒳) (z : 𝒳) {ν : ℝ} (hν : ν ∈ Set.Icc 0 1)
    {g : 𝒳 → ℝ} (hg_int : Integrable g P₀) :
    ∫ x, g x ∂(grossErrorMeasure P₀ z ν) = (1 - ν) * ∫ x, g x ∂P₀ + ν * g z := by
  have hdirac_int : Integrable g (Measure.dirac z) :=
    (integrable_const (g z)).congr (ae_eq_dirac g).symm
  rw [grossErrorMeasure_def,
    integral_add_measure (hg_int.smul_measure ENNReal.ofReal_ne_top)
      (hdirac_int.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hν.2), ENNReal.toReal_ofReal hν.1, smul_eq_mul,
    smul_eq_mul]

/-- Right-hand Gâteaux differentiability of a statistical functional `T : Measure 𝒳 → ℝ` at `P₀` in
the direction of a point-mass contamination at `z`, with influence value `val`. -/
def HasHampelInfluenceAt {𝒳 : Type*} [MeasurableSpace 𝒳] (T : Measure 𝒳 → ℝ) (P₀ : Measure 𝒳)
    (z : 𝒳) (val : ℝ) : Prop :=
  Tendsto (fun ν : ℝ ↦ (T (grossErrorMeasure P₀ z ν) - T P₀) / ν) (𝓝[>] 0) (𝓝 val)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.HasHampelInfluenceAt`. -/
theorem hasHampelInfluenceAt_def {𝒳 : Type*} [MeasurableSpace 𝒳] (T : Measure 𝒳 → ℝ)
    (P₀ : Measure 𝒳) (z : 𝒳) (val : ℝ) :
    HasHampelInfluenceAt T P₀ z val =
      Tendsto (fun ν : ℝ ↦ (T (grossErrorMeasure P₀ z ν) - T P₀) / ν) (𝓝[>] 0) (𝓝 val) := by rfl

@[simp, grind =]
theorem hasHampelInfluenceAt_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Measure 𝒳 → ℝ}
    {P₀ : Measure 𝒳} {z : 𝒳} {val : ℝ} :
    HasHampelInfluenceAt T P₀ z val ↔
      Tendsto (fun ν : ℝ ↦ (T (grossErrorMeasure P₀ z ν) - T P₀) / ν) (𝓝[>] 0) (𝓝 val) := by
  rfl

/-- Hampel's influence function $\mathrm{IF}(z; T, P_0)$, defined as the right-hand derivative
`derivWithin (fun ν ↦ T (grossErrorMeasure P₀ z ν)) (Set.Ici 0) 0`. -/
noncomputable def hampelInfluenceFun {𝒳 : Type*} [MeasurableSpace 𝒳] (T : Measure 𝒳 → ℝ)
    (P₀ : Measure 𝒳) (z : 𝒳) : ℝ :=
  derivWithin (fun ν : ℝ ↦ T (grossErrorMeasure P₀ z ν)) (Set.Ici 0) 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hampelInfluenceFun`. -/
theorem hampelInfluenceFun_def {𝒳 : Type*} [MeasurableSpace 𝒳] (T : Measure 𝒳 → ℝ)
    (P₀ : Measure 𝒳) (z : 𝒳) :
    hampelInfluenceFun T P₀ z =
      derivWithin (fun ν : ℝ ↦ T (grossErrorMeasure P₀ z ν)) (Set.Ici 0) 0 := by rfl

/-- If `HasHampelInfluenceAt T P₀ z val`, then `hampelInfluenceFun T P₀ z = val`. -/
theorem HasHampelInfluenceAt.hampelInfluenceFun_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {T : Measure 𝒳 → ℝ} {P₀ : Measure 𝒳} {z : 𝒳} {val : ℝ}
    (h : HasHampelInfluenceAt T P₀ z val) :
    hampelInfluenceFun T P₀ z = val := by
  let f : ℝ → ℝ := fun ν ↦ T (grossErrorMeasure P₀ z ν)
  have hIoi : HasDerivWithinAt f val (Set.Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    exact h.congr fun ν ↦ by simp [f, slope_def_field]
  rw [hampelInfluenceFun_def]
  exact hIoi.Ici_of_Ioi.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Any affine integral statistical functional `Q ↦ α * (∫ x, g x ∂Q) + β` has Hampel influence
`α * (g z - ∫ x, g x ∂P₀)` at `P₀` whenever `g` is measurable and `P₀`-integrable. -/
theorem hasHampelInfluenceAt_affine_integral {𝒳 : Type*} [MeasurableSpace 𝒳] (P₀ : Measure 𝒳)
    (z : 𝒳) (α β : ℝ) {g : 𝒳 → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g P₀) :
    HasHampelInfluenceAt (fun Q : Measure 𝒳 ↦ α * (∫ x, g x ∂Q) + β) P₀ z
      (α * (g z - ∫ x, g x ∂P₀)) := by
  rw [hasHampelInfluenceAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
  rw [integral_grossErrorMeasure P₀ z ⟨hν.1.le, hν.2.le⟩ hg_meas hg_int]
  have hν_ne : ν ≠ 0 := hν.1.ne'
  field_simp [hν_ne]
  ring

/-- Any statistical functional `T` agreeing on probability measures with `α * (∫ x, g x ∂Q) + β` has
Hampel influence `α * (g z - ∫ x, g x ∂P₀)` at a probability measure `P₀`. -/
theorem hasHampelInfluenceAt_of_eq_affine_integral {𝒳 : Type*} [MeasurableSpace 𝒳]
    {T : Measure 𝒳 → ℝ} (P₀ : Measure 𝒳) [IsProbabilityMeasure P₀] (z : 𝒳) (α β : ℝ) {g : 𝒳 → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable g P₀)
    (hT : ∀ Q : Measure 𝒳, IsProbabilityMeasure Q → T Q = α * (∫ x, g x ∂Q) + β) :
    HasHampelInfluenceAt T P₀ z (α * (g z - ∫ x, g x ∂P₀)) := by
  rw [hasHampelInfluenceAt_iff]
  refine (hasHampelInfluenceAt_affine_integral P₀ z α β hg_meas hg_int).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
  have hprob : IsProbabilityMeasure (grossErrorMeasure P₀ z ν) :=
    isProbabilityMeasure_grossErrorMeasure P₀ z ⟨hν.1.le, hν.2.le⟩
  rw [hT (grossErrorMeasure P₀ z ν) hprob, hT P₀ inferInstance]

/-- **Implicit 1D $M$-estimator influence theorem**: if `Ψ₀ θ = ∫ x, ψ x θ ∂P₀` vanishes at
`θ₀ = T P₀` with nonzero derivative `D₀ ≠ 0`, `ψ z` is continuous at `θ₀`, the contaminated
functional `T (grossErrorMeasure P₀ z ν)` converges to `θ₀` as `ν → 0⁺`, and eventually satisfies
`(1 - ν) * Ψ₀ (T (grossErrorMeasure P₀ z ν)) + ν * ψ z (T (grossErrorMeasure P₀ z ν)) = 0`, then
`HasHampelInfluenceAt T P₀ z (- D₀⁻¹ * ψ z θ₀)`. -/
theorem hasHampelInfluenceAt_of_estimatingEquation {𝒳 : Type*} [MeasurableSpace 𝒳]
    {T : Measure 𝒳 → ℝ} {P₀ : Measure 𝒳} {z : 𝒳} {ψ : 𝒳 → ℝ → ℝ} {θ₀ D₀ : ℝ}
    (hT0 : T P₀ = θ₀) (hΨ0 : (∫ x, ψ x θ₀ ∂P₀) = 0)
    (hderiv : HasDerivAt (fun θ ↦ ∫ x, ψ x θ ∂P₀) D₀ θ₀) (hD0 : D₀ ≠ 0)
    (hcont : ContinuousAt (ψ z) θ₀)
    (htend : Tendsto (fun ν : ℝ ↦ T (grossErrorMeasure P₀ z ν)) (𝓝[>] 0) (𝓝 θ₀))
    (heq : ∀ᶠ ν in 𝓝[>] 0,
      (1 - ν) * (∫ x, ψ x (T (grossErrorMeasure P₀ z ν)) ∂P₀) +
        ν * ψ z (T (grossErrorMeasure P₀ z ν)) = 0) :
    HasHampelInfluenceAt T P₀ z (-D₀⁻¹ * ψ z θ₀) := by
  let Ψ₀ : ℝ → ℝ := fun θ ↦ ∫ x, ψ x θ ∂P₀
  let θhat : ℝ → ℝ := fun ν ↦ T (grossErrorMeasure P₀ z ν)
  have hdslope_same : dslope Ψ₀ θ₀ θ₀ = D₀ := by
    rw [dslope_same, hderiv.deriv]
  have hdslope_cont : ContinuousAt (dslope Ψ₀ θ₀) θ₀ :=
    continuousAt_dslope_same.mpr hderiv.differentiableAt
  have hdslope_tend : Tendsto (fun ν : ℝ ↦ (1 - ν) * dslope Ψ₀ θ₀ (θhat ν)) (𝓝[>] 0) (𝓝 D₀) := by
    have h1 : Tendsto (fun ν : ℝ ↦ 1 - ν) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      (continuous_const.sub continuous_id).continuousWithinAt
    have hmul := h1.mul (hdslope_cont.tendsto.comp htend)
    rwa [sub_zero, one_mul, hdslope_same] at hmul
  have hdslope_ne : ∀ᶠ ν in 𝓝[>] 0, (1 - ν) * dslope Ψ₀ θ₀ (θhat ν) ≠ 0 :=
    hdslope_tend.eventually_ne hD0
  have hrhs_tend : Tendsto
      (fun ν : ℝ ↦ -((1 - ν) * dslope Ψ₀ θ₀ (θhat ν))⁻¹ * ψ z (θhat ν))
      (𝓝[>] 0) (𝓝 (-D₀⁻¹ * ψ z θ₀)) :=
    ((hdslope_tend.inv₀ hD0).neg).mul (hcont.tendsto.comp htend)
  rw [hasHampelInfluenceAt_iff]
  refine hrhs_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hdslope_ne, heq] with ν (hν_pos : 0 < ν) hden hν_eq
  have hΨ_factor : Ψ₀ (θhat ν) = (θhat ν - θ₀) * dslope Ψ₀ θ₀ (θhat ν) := by
    simpa [smul_eq_mul] using (sub_smul_dslope_of_zero (f := Ψ₀) hΨ0 (θhat ν)).symm
  have hlin : (θhat ν - θ₀) * ((1 - ν) * dslope Ψ₀ θ₀ (θhat ν)) = -ν * ψ z (θhat ν) := by
    have hsub : (1 - ν) * Ψ₀ (θhat ν) + ν * ψ z (θhat ν) = 0 := hν_eq
    rw [hΨ_factor] at hsub
    linarith
  have hν_ne : ν ≠ 0 := hν_pos.ne'
  symm
  dsimp only [θhat] at hlin ⊢
  rw [hT0, div_eq_iff hν_ne]
  calc
    T (grossErrorMeasure P₀ z ν) - θ₀ =
        ((T (grossErrorMeasure P₀ z ν) - θ₀) * ((1 - ν) * dslope Ψ₀ θ₀ (θhat ν))) *
          ((1 - ν) * dslope Ψ₀ θ₀ (θhat ν))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hden, mul_one]
    _ = (-ν * ψ z (θhat ν)) * ((1 - ν) * dslope Ψ₀ θ₀ (θhat ν))⁻¹ := by rw [hlin]
    _ = -((1 - ν) * dslope Ψ₀ θ₀ (θhat ν))⁻¹ * ψ z (θhat ν) * ν := by ring

/-- **Local $C^2$ consistency, interior stationarity, and strict uniqueness of perturbed compact
minimizers**: if `M 0` is continuous on `[a, b]` (`a < θ₀ < b`) with unique strict global minimizer
`θ₀`, `M ν` converges uniformly to `M 0` on `[a, b]` as `ν → 0⁺`, and `M ν` has positive second
derivative `M'' ν ≥ γ > 0` on a closed subinterval `[θ₀ - r, θ₀ + r] ⊆ (a, b)` for `ν` near `0` in
`[0, ∞)`, then any family `θ_hat` eventually minimizing `M ν` on `[a, b]` converges to `θ₀` as
`ν → 0⁺` and eventually lies in `(a, b)`, solves `M' ν (θ_hat ν) = 0`, and strictly minimizes `M ν`
across all of `[a, b]`. -/
theorem exists_eventually_unique_minimizer_of_hasDerivAt_two {a θ₀ b : ℝ} (ha : a < θ₀)
    (hb : θ₀ < b) {M M' M'' : ℝ → ℝ → ℝ}
    (huniq : ∀ θ ∈ Set.Icc a b, θ ≠ θ₀ → M 0 θ₀ < M 0 θ)
    (hcont : ContinuousOn (M 0) (Set.Icc a b))
    (hunif : ∀ ε > 0, ∀ᶠ ν in 𝓝[>] 0, ∀ θ ∈ Set.Icc a b, |M ν θ - M 0 θ| < ε)
    (hcurv : ∃ r > 0, Set.Icc (θ₀ - r) (θ₀ + r) ⊆ Set.Ioo a b ∧
      ∃ γ > 0, ∀ᶠ ν in 𝓝[≥] 0, ∀ θ ∈ Set.Icc (θ₀ - r) (θ₀ + r),
        HasDerivAt (M ν) (M' ν θ) θ ∧ HasDerivAt (M' ν) (M'' ν θ) θ ∧ γ ≤ M'' ν θ)
    {θ_hat : ℝ → ℝ}
    (hmin : ∀ᶠ ν in 𝓝[>] 0, θ_hat ν ∈ Set.Icc a b ∧ IsMinOn (M ν) (Set.Icc a b) (θ_hat ν)) :
    Tendsto θ_hat (𝓝[>] 0) (𝓝 θ₀) ∧
      ∀ᶠ ν in 𝓝[>] 0, θ_hat ν ∈ Set.Ioo a b ∧ M' ν (θ_hat ν) = 0 ∧
        ∀ θ ∈ Set.Icc a b, θ ≠ θ_hat ν → M ν (θ_hat ν) < M ν θ := by
  have hθ0_mem : θ₀ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  have hsep : ∀ {U : Set ℝ}, IsOpen U → θ₀ ∈ U →
      ∀ᶠ ν in 𝓝[>] 0, ∀ θ ∈ Set.Icc a b \ U, M ν θ₀ < M ν θ := by
    intro U hU hθ0U
    let K : Set ℝ := Set.Icc a b ∩ Uᶜ
    change ∀ᶠ ν in 𝓝[>] 0, ∀ θ ∈ K, M ν θ₀ < M ν θ
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · exact .of_forall fun _ θ hθ ↦ (Set.notMem_empty θ (hK_empty ▸ hθ)).elim
    · have hK_compact : IsCompact K := isCompact_Icc.inter_right hU.isClosed_compl
      obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ :=
        hK_compact.exists_isMinOn hK_ne (hcont.mono inter_subset_left)
      have hθ₁_ne : θ₁ ≠ θ₀ := fun h ↦ hθ₁_mem.2 (h ▸ hθ0U)
      have hgap : 0 < (M 0 θ₁ - M 0 θ₀) / 2 :=
        half_pos (sub_pos.mpr (huniq θ₁ hθ₁_mem.1 hθ₁_ne))
      filter_upwards [hunif _ hgap] with ν hν θ hθ
      have h1 : M ν θ₀ < M 0 θ₀ + (M 0 θ₁ - M 0 θ₀) / 2 := by
        linarith [(abs_lt.mp (hν θ₀ hθ0_mem)).2]
      have h2 : M 0 θ - (M 0 θ₁ - M 0 θ₀) / 2 < M ν θ := by
        linarith [(abs_lt.mp (hν θ hθ.1)).1]
      have h3 : M 0 θ₁ ≤ M 0 θ := hθ₁_min hθ
      linarith
  have htend : Tendsto θ_hat (𝓝[>] 0) (𝓝 θ₀) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hball := hsep Metric.isOpen_ball (Metric.mem_ball_self hδ)
    filter_upwards [hmin, hball] with ν ⟨hmem_ν, hmin_ν⟩ hsep_ν
    by_contra hnot
    exact (hsep_ν (θ_hat ν) ⟨hmem_ν, hnot⟩).not_ge (hmin_ν hθ0_mem)
  refine ⟨htend, ?_⟩
  obtain ⟨r, hr_pos, hIr_sub, γ, hγ_pos, hcurv_ev⟩ := hcurv
  have hcurv_gt : ∀ᶠ ν in 𝓝[>] 0, ∀ θ ∈ Set.Icc (θ₀ - r) (θ₀ + r),
      HasDerivAt (M ν) (M' ν θ) θ ∧ HasDerivAt (M' ν) (M'' ν θ) θ ∧ γ ≤ M'' ν θ :=
    nhdsWithin_mono 0 Set.Ioi_subset_Ici_self hcurv_ev
  have hθ_in_Ir : ∀ᶠ ν in 𝓝[>] 0, θ_hat ν ∈ Set.Ioo (θ₀ - r) (θ₀ + r) :=
    htend.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hout : ∀ᶠ ν in 𝓝[>] 0, ∀ θ ∈ Set.Icc a b \ Set.Ioo (θ₀ - r) (θ₀ + r), M ν θ₀ < M ν θ :=
    hsep isOpen_Ioo ⟨by linarith, by linarith⟩
  filter_upwards [hmin, hcurv_gt, hθ_in_Ir, hout] with ν ⟨_, hmin_ν⟩ hcurv_ν hθ_Ir hout_ν
  have hθ_Icc_r : θ_hat ν ∈ Set.Icc (θ₀ - r) (θ₀ + r) := Set.Ioo_subset_Icc_self hθ_Ir
  have hθ_Ioo : θ_hat ν ∈ Set.Ioo a b := hIr_sub hθ_Icc_r
  have hloc : IsLocalMin (M ν) (θ_hat ν) := hmin_ν.isLocalMin (Icc_mem_nhds hθ_Ioo.1 hθ_Ioo.2)
  have hf'_zero : M' ν (θ_hat ν) = 0 := hloc.hasDerivAt_eq_zero (hcurv_ν (θ_hat ν) hθ_Icc_r).1
  refine ⟨hθ_Ioo, hf'_zero, fun θ hθ_ab hθ_ne ↦ ?_⟩
  by_cases hθ_r : θ ∈ Set.Icc (θ₀ - r) (θ₀ + r)
  · have hM'_strict : StrictMonoOn (M' ν) (Set.Icc (θ₀ - r) (θ₀ + r)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht ↦ (hcurv_ν t ht).2.1.continuousAt.continuousWithinAt) fun t ht ↦ ?_
      have ht' : t ∈ Set.Icc (θ₀ - r) (θ₀ + r) := interior_subset ht
      rw [(hcurv_ν t ht').2.1.deriv]
      exact hγ_pos.trans_le (hcurv_ν t ht').2.2
    rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
    · have hanti : StrictAntiOn (M ν) (Set.Icc (θ₀ - r) (θ_hat ν)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun t ht ↦ (hcurv_ν t ⟨ht.1, ht.2.trans hθ_Icc_r.2⟩).1.continuousAt.continuousWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht_r : t ∈ Set.Icc (θ₀ - r) (θ₀ + r) := ⟨ht.1.le, ht.2.le.trans hθ_Icc_r.2⟩
        rw [(hcurv_ν t ht_r).1.deriv, ← hf'_zero]
        exact hM'_strict ht_r hθ_Icc_r ht.2
      exact hanti ⟨hθ_r.1, hlt.le⟩ ⟨hθ_Icc_r.1, le_rfl⟩ hlt
    · have hmono : StrictMonoOn (M ν) (Set.Icc (θ_hat ν) (θ₀ + r)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun t ht ↦ (hcurv_ν t ⟨hθ_Icc_r.1.trans ht.1, ht.2⟩).1.continuousAt.continuousWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        have ht_r : t ∈ Set.Icc (θ₀ - r) (θ₀ + r) := ⟨hθ_Icc_r.1.trans ht.1.le, ht.2.le⟩
        rw [(hcurv_ν t ht_r).1.deriv, ← hf'_zero]
        exact hM'_strict hθ_Icc_r ht_r ht.1
      exact hmono ⟨le_rfl, hθ_Icc_r.2⟩ ⟨hgt.le, hθ_r.2⟩ hgt
  · have hθ_not_Ioo : θ ∉ Set.Ioo (θ₀ - r) (θ₀ + r) :=
      fun h ↦ hθ_r (Set.Ioo_subset_Icc_self h)
    exact (hmin_ν hθ0_mem).trans_lt (hout_ν θ ⟨hθ_ab, hθ_not_Ioo⟩)

/-- **Existence and uniqueness of perturbed compact minimizers under local $C^2$ curvature**:
without assuming global continuity of `M ν` on `[a, b]`, the local differentiability of `M ν` on
`[θ₀ - r, θ₀ + r]` together with uniform convergence to `M 0` guarantees the existence of a family
`θ_hat : ℝ → ℝ` that eventually minimizes `M ν` on `[a, b]`, converges to `θ₀`, satisfies
`M' ν (θ_hat ν) = 0`, and is the unique global minimizer of `M ν` on `[a, b]`. -/
theorem exists_isMinOn_and_unique_minimizer_of_hasDerivAt_two {a θ₀ b : ℝ} (ha : a < θ₀)
    (hb : θ₀ < b) {M M' M'' : ℝ → ℝ → ℝ}
    (huniq : ∀ θ ∈ Set.Icc a b, θ ≠ θ₀ → M 0 θ₀ < M 0 θ)
    (hcont : ContinuousOn (M 0) (Set.Icc a b))
    (hunif : ∀ ε > 0, ∀ᶠ ν in 𝓝[>] 0, ∀ θ ∈ Set.Icc a b, |M ν θ - M 0 θ| < ε)
    (hcurv : ∃ r > 0, Set.Icc (θ₀ - r) (θ₀ + r) ⊆ Set.Ioo a b ∧
      ∃ γ > 0, ∀ᶠ ν in 𝓝[≥] 0, ∀ θ ∈ Set.Icc (θ₀ - r) (θ₀ + r),
        HasDerivAt (M ν) (M' ν θ) θ ∧ HasDerivAt (M' ν) (M'' ν θ) θ ∧ γ ≤ M'' ν θ) :
    ∃ θ_hat : ℝ → ℝ, Tendsto θ_hat (𝓝[>] 0) (𝓝 θ₀) ∧
      ∀ᶠ ν in 𝓝[>] 0, θ_hat ν ∈ Set.Ioo a b ∧ IsMinOn (M ν) (Set.Icc a b) (θ_hat ν) ∧
        M' ν (θ_hat ν) = 0 ∧ ∀ θ ∈ Set.Icc a b, θ ≠ θ_hat ν → M ν (θ_hat ν) < M ν θ := by
  classical
  obtain ⟨r, hr_pos, hIr_sub, γ, hγ_pos, hcurv_ev⟩ := hcurv
  let Ir : Set ℝ := Set.Icc (θ₀ - r) (θ₀ + r)
  let θ_hat : ℝ → ℝ := fun ν ↦
    if h : ∃ t ∈ Ir, IsMinOn (M ν) Ir t then Classical.choose h else θ₀
  have hθ0_Ir : θ₀ ∈ Ir := ⟨by linarith, by linarith⟩
  have hcurv_gt : ∀ᶠ ν in 𝓝[>] 0, ∀ θ ∈ Ir,
      HasDerivAt (M ν) (M' ν θ) θ ∧ HasDerivAt (M' ν) (M'' ν θ) θ ∧ γ ≤ M'' ν θ :=
    nhdsWithin_mono 0 Set.Ioi_subset_Ici_self hcurv_ev
  have hout : ∀ᶠ ν in 𝓝[>] 0, ∀ θ ∈ Set.Icc a b \ Ir, M ν θ₀ < M ν θ := by
    let K : Set ℝ := Set.Icc a b ∩ (Set.Ioo (θ₀ - r) (θ₀ + r))ᶜ
    have hK_ne : K.Nonempty :=
      ⟨a, ⟨le_rfl, (ha.trans hb).le⟩, fun ha_Ioo ↦
        (hIr_sub (Set.Ioo_subset_Icc_self ha_Ioo)).1.ne rfl⟩
    have hK_compact : IsCompact K := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
    obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ :=
      hK_compact.exists_isMinOn hK_ne (hcont.mono inter_subset_left)
    have hθ₁_ne : θ₁ ≠ θ₀ := fun h ↦ hθ₁_mem.2 (h ▸ ⟨by linarith, by linarith⟩)
    have hgap : 0 < (M 0 θ₁ - M 0 θ₀) / 2 :=
      half_pos (sub_pos.mpr (huniq θ₁ hθ₁_mem.1 hθ₁_ne))
    filter_upwards [hunif _ hgap] with ν hν θ hθ
    have hθ_K : θ ∈ K := ⟨hθ.1, fun hIoo ↦ hθ.2 (Set.Ioo_subset_Icc_self hIoo)⟩
    have h1 : M ν θ₀ < M 0 θ₀ + (M 0 θ₁ - M 0 θ₀) / 2 :=
      by linarith [(abs_lt.mp (hν θ₀ ⟨ha.le, hb.le⟩)).2]
    have h2 : M 0 θ - (M 0 θ₁ - M 0 θ₀) / 2 < M ν θ :=
      by linarith [(abs_lt.mp (hν θ hθ.1)).1]
    have h3 : M 0 θ₁ ≤ M 0 θ := hθ₁_min hθ_K
    linarith
  have hmin : ∀ᶠ ν in 𝓝[>] 0, θ_hat ν ∈ Set.Icc a b ∧ IsMinOn (M ν) (Set.Icc a b) (θ_hat ν) := by
    filter_upwards [hcurv_gt, hout] with ν hcurv_ν hout_ν
    have hcont_Ir : ContinuousOn (M ν) Ir :=
      fun t ht ↦ (hcurv_ν t ht).1.continuousAt.continuousWithinAt
    have hex : ∃ t ∈ Ir, IsMinOn (M ν) Ir t :=
      isCompact_Icc.exists_isMinOn ⟨θ₀, hθ0_Ir⟩ hcont_Ir
    obtain ⟨hmem_Ir, hmin_Ir⟩ := Classical.choose_spec hex
    have hval : θ_hat ν = Classical.choose hex := by simp [θ_hat, hex]
    rw [hval]
    refine ⟨Set.Ioo_subset_Icc_self (hIr_sub hmem_Ir), fun θ hθ ↦ ?_⟩
    by_cases hθ_Ir : θ ∈ Ir
    · exact hmin_Ir hθ_Ir
    · exact (hmin_Ir hθ0_Ir).trans (hout_ν θ ⟨hθ, hθ_Ir⟩).le
  obtain ⟨htend, hev⟩ := exists_eventually_unique_minimizer_of_hasDerivAt_two ha hb huniq hcont
    hunif ⟨r, hr_pos, hIr_sub, γ, hγ_pos, hcurv_ev⟩ hmin
  refine ⟨θ_hat, htend, ?_⟩
  filter_upwards [hmin, hev] with ν ⟨_, hmin_ν⟩ ⟨hIoo, hf', hstrict⟩
  exact ⟨hIoo, hmin_ν, hf', hstrict⟩

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Active discrete Bernoulli$(1/2)$ witness exercising
`PaperLib.ProbabilityTheory.hasHampelInfluenceAt_of_estimatingEquation` with non-vanishing Hampel
influence `1 / 2` at contamination point `z = 1`. -/
private theorem exists_bernoulli_hampelInfluence_witness :
    ∃ (P₀ : Measure ℝ) (T : Measure ℝ → ℝ),
      IsProbabilityMeasure P₀ ∧
      P₀ = grossErrorMeasure (Measure.dirac (0 : ℝ)) 1 (1 / 2) ∧
      (∀ Q, T Q = ∫ x, x ∂Q) ∧
      T P₀ = 1 / 2 ∧
      HasHampelInfluenceAt T P₀ 1 (1 / 2) ∧
      hampelInfluenceFun T P₀ 1 = 1 / 2 := by
  let P₀ : Measure ℝ := grossErrorMeasure (Measure.dirac (0 : ℝ)) 1 (1 / 2)
  let T : Measure ℝ → ℝ := fun Q ↦ ∫ x, x ∂Q
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_grossErrorMeasure (Measure.dirac (0 : ℝ)) 1 ⟨by norm_num, by norm_num⟩
  have hid_dirac0 : Integrable (fun x : ℝ ↦ x) (Measure.dirac (0 : ℝ)) :=
    (integrable_const (0 : ℝ)).congr (ae_eq_dirac' measurable_id').symm
  have hid_dirac1 : Integrable (fun x : ℝ ↦ x) (Measure.dirac (1 : ℝ)) :=
    (integrable_const (1 : ℝ)).congr (ae_eq_dirac' measurable_id').symm
  have hP₀_int_id : Integrable (fun x : ℝ ↦ x) P₀ := by
    dsimp only [P₀]
    rw [grossErrorMeasure_def]
    exact (hid_dirac0.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hid_dirac1.smul_measure ENNReal.ofReal_ne_top)
  have hTP₀ : T P₀ = 1 / 2 := by
    dsimp only [T, P₀]
    rw [integral_grossErrorMeasure (Measure.dirac (0 : ℝ)) 1 ⟨by norm_num, by norm_num⟩
      measurable_id' hid_dirac0, integral_dirac]
    norm_num
  let ψ : ℝ → ℝ → ℝ := fun x θ ↦ x - θ
  have hΨ_eq : ∀ θ : ℝ, (∫ x, ψ x θ ∂P₀) = 1 / 2 - θ := fun θ ↦ by
    dsimp only [ψ]
    rw [integral_sub hP₀_int_id (integrable_const θ), integral_const,
      @probReal_univ _ _ P₀ hP₀_prob, smul_eq_mul, one_mul]
    exact congrArg (· - θ) hTP₀
  have hΨ0 : (∫ x, ψ x (1 / 2) ∂P₀) = 0 := by rw [hΨ_eq]; norm_num
  have hderiv : HasDerivAt (fun θ ↦ ∫ x, ψ x θ ∂P₀) (-1) (1 / 2) := by
    simp_rw [hΨ_eq]
    exact ((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 / 2)).congr_deriv (by ring)
  have htend : Tendsto (fun ν : ℝ ↦ T (grossErrorMeasure P₀ 1 ν)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hcont : Tendsto (fun ν : ℝ ↦ (1 - ν) * (1 / 2 : ℝ) + ν * 1) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have h0 : Continuous fun ν : ℝ ↦ (1 - ν) * (1 / 2 : ℝ) + ν * 1 := by fun_prop
      simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
    dsimp only [T]
    rw [integral_grossErrorMeasure P₀ 1 ⟨hν.1.le, hν.2.le⟩ measurable_id' hP₀_int_id]
    exact congrArg (fun u ↦ (1 - ν) * u + ν * 1) hTP₀.symm
  have heq : ∀ᶠ ν in 𝓝[>] 0,
      (1 - ν) * (∫ x, ψ x (T (grossErrorMeasure P₀ 1 ν)) ∂P₀) +
        ν * ψ 1 (T (grossErrorMeasure P₀ 1 ν)) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
    rw [hΨ_eq]
    dsimp only [ψ, T]
    rw [integral_grossErrorMeasure P₀ 1 ⟨hν.1.le, hν.2.le⟩ measurable_id' hP₀_int_id]
    have hmean : ∫ x, x ∂P₀ = 1 / 2 := hTP₀
    rw [hmean]
    ring
  have hIF_raw := hasHampelInfluenceAt_of_estimatingEquation hTP₀ hΨ0 hderiv (by norm_num)
    ((continuous_const.sub continuous_id).continuousAt) htend heq
  have hIF : HasHampelInfluenceAt T P₀ 1 (1 / 2) := by
    convert hIF_raw using 1
    dsimp only [ψ]; norm_num
  exact ⟨P₀, T, hP₀_prob, rfl, fun _ ↦ rfl, hTP₀, hIF, hIF.hampelInfluenceFun_eq⟩

/-- **Singular-derivative sharpness counterexample**: for the cubic estimating function
`ψ x θ = x - θ ^ 3` under `P₀ = Measure.dirac 0` at `θ₀ = 0` and contamination point `z = 1`, the
population score `Ψ₀ θ = -θ ^ 3` is differentiable at `θ₀ = 0` with `D₀ = 0`, and the unique root
functional `T Q = (∫ x, x ∂Q) ^ ((1 : ℝ) / 3)` satisfies `T P₀ = 0`, `T (P_ν) = ν ^ (1 / 3) → 0`,
and `(1 - ν) * Ψ₀ (T P_ν) + ν * ψ 1 (T P_ν) = 0` for `ν ∈ (0, 1)`, yet `(T P_ν - T P₀) / ν → +∞`
as `ν → 0⁺`, so `T` has no finite Hampel influence at `(Measure.dirac 0, 1)`. -/
theorem counterexample_hampel_zero_deriv :
    ∃ (ψ : ℝ → ℝ → ℝ) (T : Measure ℝ → ℝ),
      (∀ x θ, ψ x θ = x - θ ^ 3) ∧
      (∀ ν ∈ Set.Icc (0 : ℝ) 1,
        T (grossErrorMeasure (Measure.dirac (0 : ℝ)) 1 ν) = ν ^ ((1 : ℝ) / 3)) ∧
      T (Measure.dirac (0 : ℝ)) = 0 ∧
      (∫ x, ψ x 0 ∂Measure.dirac (0 : ℝ)) = 0 ∧
      HasDerivAt (fun θ ↦ ∫ x, ψ x θ ∂Measure.dirac (0 : ℝ)) 0 0 ∧
      ContinuousAt (ψ 1) 0 ∧
      Tendsto (fun ν : ℝ ↦ T (grossErrorMeasure (Measure.dirac (0 : ℝ)) 1 ν)) (𝓝[>] 0) (𝓝 0) ∧
      (∀ᶠ ν in 𝓝[>] 0,
        (1 - ν) * (∫ x, ψ x (T (grossErrorMeasure (Measure.dirac (0 : ℝ)) 1 ν))
          ∂Measure.dirac (0 : ℝ)) +
          ν * ψ 1 (T (grossErrorMeasure (Measure.dirac (0 : ℝ)) 1 ν)) = 0) ∧
      Tendsto (fun ν : ℝ ↦
        (T (grossErrorMeasure (Measure.dirac (0 : ℝ)) 1 ν) - T (Measure.dirac (0 : ℝ))) / ν)
        (𝓝[>] 0) atTop ∧
      ¬ ∃ val : ℝ, HasHampelInfluenceAt T (Measure.dirac (0 : ℝ)) 1 val := by
  let P₀ : Measure ℝ := Measure.dirac (0 : ℝ)
  let ψ : ℝ → ℝ → ℝ := fun x θ ↦ x - θ ^ 3
  let T : Measure ℝ → ℝ := fun Q ↦ (∫ x, x ∂Q) ^ ((1 : ℝ) / 3)
  have hid_dirac0 : Integrable (fun x : ℝ ↦ x) P₀ :=
    (integrable_const (0 : ℝ)).congr (ae_eq_dirac' measurable_id').symm
  have hTP₀ : T P₀ = 0 := by
    dsimp only [T, P₀]
    rw [integral_dirac, Real.zero_rpow (by norm_num)]
  have hΨ_eq : ∀ θ : ℝ, (∫ x, ψ x θ ∂P₀) = -θ ^ 3 := fun θ ↦ by
    dsimp only [ψ, P₀]
    rw [integral_dirac]; ring
  have hΨ0 : (∫ x, ψ x 0 ∂P₀) = 0 := by rw [hΨ_eq]; norm_num
  have hderiv : HasDerivAt (fun θ ↦ ∫ x, ψ x θ ∂P₀) 0 0 := by
    simp_rw [hΨ_eq]
    have hp : HasDerivAt (fun θ : ℝ ↦ θ ^ 3) ((3 : ℝ) * (0 : ℝ) ^ 2) 0 := hasDerivAt_pow 3 (0 : ℝ)
    exact hp.neg.congr_deriv (by norm_num)
  have hT_eval : ∀ ν ∈ Set.Icc (0 : ℝ) 1,
      T (grossErrorMeasure P₀ 1 ν) = ν ^ ((1 : ℝ) / 3) := fun ν hν ↦ by
    dsimp only [T]
    rw [integral_grossErrorMeasure P₀ 1 hν measurable_id' hid_dirac0]
    dsimp only [P₀]
    rw [integral_dirac]
    ring_nf
  have htend : Tendsto (fun ν : ℝ ↦ T (grossErrorMeasure P₀ 1 ν)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ν : ℝ ↦ ν ^ ((1 : ℝ) / 3)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))
    have ht0 : Tendsto (fun ν : ℝ ↦ ν ^ ((1 : ℝ) / 3)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 3 ≠ 0)] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
    exact (hT_eval ν ⟨hν.1.le, hν.2.le⟩).symm
  have heq : ∀ᶠ ν in 𝓝[>] 0,
      (1 - ν) * (∫ x, ψ x (T (grossErrorMeasure P₀ 1 ν)) ∂P₀) +
        ν * ψ 1 (T (grossErrorMeasure P₀ 1 ν)) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
    rw [hΨ_eq, hT_eval ν ⟨hν.1.le, hν.2.le⟩]
    dsimp only [ψ]
    have hcube : (ν ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = ν := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hν.1.le]
      norm_num
    rw [hcube]
    ring
  have hslope_atTop :
      Tendsto (fun ν : ℝ ↦ (T (grossErrorMeasure P₀ 1 ν) - T P₀) / ν) (𝓝[>] 0) atTop := by
    have hrpow : Tendsto (fun ν : ℝ ↦ ν ^ (-(2 / 3 : ℝ))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by norm_num)
    refine hrpow.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
    symm
    rw [hT_eval ν ⟨hν.1.le, hν.2.le⟩, hTP₀, sub_zero, div_eq_mul_inv,
      ← Real.rpow_neg_one ν, ← Real.rpow_add hν.1]
    congr 1; norm_num
  refine ⟨ψ, T, fun _ _ ↦ rfl, hT_eval, hTP₀, hΨ0, hderiv,
    (continuous_const.sub (continuous_pow 3)).continuousAt, htend, heq, hslope_atTop, ?_⟩
  rintro ⟨val, hval⟩
  exact not_tendsto_nhds_of_tendsto_atTop hslope_atTop val hval

end HampelInfluence

end PaperLib.ProbabilityTheory
