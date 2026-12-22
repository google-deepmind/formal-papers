module

public import PaperLib.Probability.Filtering.BoltzmannGibbs
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Sampling
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Moments.Pi

/-!
# Sequential Monte Carlo Resampling Schemes

Cumulative simplex distributions and generalized inverse CDFs, multinomial, stratified, and
systematic resampling Markov kernels on `Convexity.StdSimplex ℝ≥0 (Fin (n + 1))`, $L^2$
consistency, exact variance identities, universal variance dominance of stratified over
multinomial resampling, unit count discrepancy and marginal count variance dominance of systematic
resampling, and explicit variance-inflation and $L^2$-inconsistency counterexamples for unshuffled
systematic resampling.

## Main declarations

All declarations live in `namespace PaperLib.ProbabilityTheory`:

- `simplexCumSum`, `simplexPrevCumSum`, `simplexInvCDF`, `simplexInvCDF_eq_iff`,
  `measurable_simplexInvCDF_uncurry`: cumulative weight sums and measurable generalized inverse
  CDF on the finite standard simplex.
- `simplexEval`, `offspringCount`, `resampledMean`,
  `resampledMean_eq_measureEval_empiricalMeasure`: simplex expectation, offspring count vector,
  and empirical average with `empiricalMeasureOfFintype` bridge.
- `multinomialResampleKernel`, `stratifiedResampleKernel`, `systematicResampleKernel`,
  `IsConsistentResamplingKernel`, `map_offspringCount_multinomialResampleKernel`: canonical
  resampling Markov kernels and $L^2$-consistency predicate.
- `variance_resampledMean_multinomialResampleKernel`,
  `mse_resampledMean_multinomialResampleKernel_le_osc`,
  `mse_resampledMean_multinomialResampleKernel_le_supNorm`,
  `variance_offspringCount_multinomialResampleKernel`,
  `isConsistentResamplingKernel_multinomial`: multinomial unbiasedness, variance,
  oscillation/supremum MSE bounds, count variance, and $L^2$ consistency.
- `stratifiedMarginalMeasure`, `average_stratifiedMarginalMeasure`,
  `variance_resampledMean_multinomialResampleKernel_sub_stratifiedResampleKernel`,
  `variance_resampledMean_stratifiedResampleKernel_le_multinomial`,
  `isConsistentResamplingKernel_stratified`: stratified marginal laws, exact variance-difference
  identity, universal variance dominance, and $L^2$ consistency.
- `integral_resampledMean_systematicResampleKernel`,
  `ae_abs_offspringCount_sub_le_one_systematicResampleKernel`,
  `variance_offspringCount_systematicResampleKernel_le_multinomial`,
  `systematicResampleKernel_var_gt_multinomial_example`,
  `systematicResampleKernel_alternating_mse_eq_one`,
  `not_exists_uniform_consistent_systematic`: systematic unbiasedness, unit count discrepancy,
  marginal count variance dominance, variance-inflation witness, and uniform $L^2$-consistency
  failure.

## References

* Xun Su, Jianming Huang, Yang Yusen, Zhongxi Fang, Hiroyuki Kasai, *Navigating the
  Exploration-Exploitation Tradeoff in Inference-Time Scaling of Diffusion Models*,
  arXiv:2508.12361 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Convexity Filter Finset Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### Cumulative Weight Sums and Generalized Inverse Distribution Function -/
section SimplexCDF

variable {n : ℕ}

/-- Cumulative weight sum $S_w(i) = \sum_{j \le i} w_j$ on the standard simplex. -/
noncomputable def simplexCumSum (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.Iic i, (w.weights j : ℝ)

/-- Definitional unfolding of `simplexCumSum`. -/
lemma simplexCumSum_def (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) :
    simplexCumSum w i = ∑ j ∈ Finset.Iic i, (w.weights j : ℝ) := by rfl

/-- Strictly preceding cumulative weight sum $S_w^-(i) = \sum_{j < i} w_j$ on the standard
simplex. -/
noncomputable def simplexPrevCumSum (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.Iio i, (w.weights j : ℝ)

/-- Definitional unfolding of `simplexPrevCumSum`. -/
lemma simplexPrevCumSum_def (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) :
    simplexPrevCumSum w i = ∑ j ∈ Finset.Iio i, (w.weights j : ℝ) := by rfl

/-- The cumulative weight sum at index $0$ equals $w_0$. -/
@[simp]
lemma simplexCumSum_zero (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    simplexCumSum w 0 = (w.weights 0 : ℝ) := by
  have hIic : Finset.Iic (0 : Fin (n + 1)) = {0} := by ext j; simp
  rw [simplexCumSum_def, hIic, Finset.sum_singleton]

/-- The cumulative weight sum at the last index equals $1$. -/
@[simp]
lemma simplexCumSum_last (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    simplexCumSum w (Fin.last n) = 1 := by
  have hIic : Finset.Iic (Fin.last n) = Finset.univ := by ext j; simp [Fin.le_last]
  rw [simplexCumSum_def, hIic]; exact w.sum_coe_weights

/-- The strictly preceding cumulative weight sum at index $0$ equals $0$. -/
@[simp]
lemma simplexPrevCumSum_zero (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    simplexPrevCumSum w 0 = 0 := by
  have hIio : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext j; simp
  rw [simplexPrevCumSum_def, hIio, Finset.sum_empty]

/-- Splitting identity $S_w^-(i) + w_i = S_w(i)$. -/
@[simp]
lemma simplexPrevCumSum_add_weight (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) :
    simplexPrevCumSum w i + (w.weights i : ℝ) = simplexCumSum w i := by
  rw [simplexPrevCumSum_def, simplexCumSum_def, Finset.Iic_eq_cons_Iio, Finset.sum_cons, add_comm]

/-- Difference identity $S_w(i) - S_w^-(i) = w_i$. -/
@[simp]
lemma simplexCumSum_sub_simplexPrevCumSum (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) :
    simplexCumSum w i - simplexPrevCumSum w i = (w.weights i : ℝ) := by
  linarith [simplexPrevCumSum_add_weight w i]

/-- Nonnegativity of `simplexPrevCumSum`. -/
lemma simplexPrevCumSum_nonneg (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) :
    0 ≤ simplexPrevCumSum w i :=
  Finset.sum_nonneg fun j _ ↦ (w.weights j).coe_nonneg

/-- Nonnegativity of `simplexCumSum`. -/
lemma simplexCumSum_nonneg (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) :
    0 ≤ simplexCumSum w i :=
  Finset.sum_nonneg fun j _ ↦ (w.weights j).coe_nonneg

/-- Monotonicity of `simplexCumSum` in the index. -/
lemma monotone_simplexCumSum (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    Monotone (simplexCumSum w) := fun _ _ hij ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hij)
    fun k _ _ ↦ (w.weights k).coe_nonneg

/-- Upper bound $S_w(i) \le 1$ on the cumulative weight sum. -/
lemma simplexCumSum_le_one (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) :
    simplexCumSum w i ≤ 1 :=
  (monotone_simplexCumSum w (Fin.le_last i)).trans_eq (simplexCumSum_last w)

/-- Inequality $S_w^-(i) \le S_w(i)$. -/
lemma simplexPrevCumSum_le_simplexCumSum (w : StdSimplex ℝ≥0 (Fin (n + 1))) (i : Fin (n + 1)) :
    simplexPrevCumSum w i ≤ simplexCumSum w i := by
  linarith [simplexPrevCumSum_add_weight w i, (w.weights i).coe_nonneg]

/-- For a nonzero index $i \neq 0$, $S_w^-(i) = S_w(i - 1)$. -/
lemma simplexPrevCumSum_eq_simplexCumSum_pred (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    {i : Fin (n + 1)} (hi : i ≠ 0) :
    simplexPrevCumSum w i = simplexCumSum w (i.pred hi).castSucc := by
  rw [simplexPrevCumSum_def, simplexCumSum_def]
  congr 1; ext k
  simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_pred]
  have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
  omega

/-- Generalized inverse distribution function $F_w^{-1}(u)$ on the standard simplex, defined on
$u \in [0, 1)$ as the least index $i$ with $u < S_w(i)$ and totalized to $0$ outside $[0, 1)$. -/
noncomputable def simplexInvCDF (w : StdSimplex ℝ≥0 (Fin (n + 1))) (u : ℝ) : Fin (n + 1) :=
  let _ := Classical.propDecidable
  if hu : u ∈ Set.Ico (0 : ℝ) 1 then
    (Finset.univ.filter fun i : Fin (n + 1) ↦ u < simplexCumSum w i).min'
      ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [simplexCumSum_last]; exact hu.2⟩⟩
  else 0

/-- Definitional unfolding of `simplexInvCDF`. -/
lemma simplexInvCDF_def (w : StdSimplex ℝ≥0 (Fin (n + 1))) (u : ℝ) :
    simplexInvCDF w u =
      let _ := Classical.propDecidable
      if hu : u ∈ Set.Ico (0 : ℝ) 1 then
        (Finset.univ.filter fun i : Fin (n + 1) ↦ u < simplexCumSum w i).min'
          ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [simplexCumSum_last]; exact hu.2⟩⟩
      else 0 := by rfl

/-- Outside $[0, 1)$, `simplexInvCDF` takes the totalized default value $0$. -/
@[simp]
lemma simplexInvCDF_of_notMem (w : StdSimplex ℝ≥0 (Fin (n + 1))) {u : ℝ}
    (hu : u ∉ Set.Ico (0 : ℝ) 1) :
    simplexInvCDF w u = 0 := by
  dsimp only [simplexInvCDF]; split_ifs; rfl

/-- Characterization of the generalized inverse CDF on $[0, 1)$: $F_w^{-1}(u) = i$ if and only
if $S_w^-(i) \le u < S_w(i)$. -/
theorem simplexInvCDF_eq_iff (w : StdSimplex ℝ≥0 (Fin (n + 1))) {u : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (i : Fin (n + 1)) :
    simplexInvCDF w u = i ↔ simplexPrevCumSum w i ≤ u ∧ u < simplexCumSum w i := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ u < simplexCumSum w j
  have hne : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [simplexCumSum_last]; exact hu.2⟩⟩
  have hdef : simplexInvCDF w u = S.min' hne := by dsimp only [simplexInvCDF]; split_ifs; rfl
  rw [hdef]
  constructor
  · intro hmin
    have hiS : i ∈ S := by rw [← hmin]; exact Finset.min'_mem S hne
    refine ⟨?_, (Finset.mem_filter.mp hiS).2⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [simplexPrevCumSum_zero]; exact hu.1
    · rw [simplexPrevCumSum_eq_simplexCumSum_pred w hi0]
      by_contra hnot
      have hle : S.min' hne ≤ (i.pred hi0).castSucc :=
        Finset.min'_le S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩)
      rw [hmin] at hle
      have hlt_pred : (i.pred hi0).castSucc < i := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
        have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
        omega
      exact absurd hle (not_le_of_gt hlt_pred)
  · rintro ⟨hprev, hlt⟩
    refine le_antisymm (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      (Finset.le_min' S hne i fun j hj ↦ ?_)
    have hj_lt : u < simplexCumSum w j := (Finset.mem_filter.mp hj).2
    by_contra hij
    have hji : j < i := lt_of_not_ge hij
    have hi0 : i ≠ 0 := Fin.ne_zero_of_lt hji
    have hjle : j ≤ (i.pred hi0).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
      have hjv : j.val < i.val := hji; omega
    have hcum : simplexCumSum w j ≤ simplexPrevCumSum w i := by
      rw [simplexPrevCumSum_eq_simplexCumSum_pred w hi0]; exact monotone_simplexCumSum w hjle
    linarith

private lemma measurable_simplexCumSum (i : Fin (n + 1)) :
    Measurable fun w : StdSimplex ℝ≥0 (Fin (n + 1)) ↦ simplexCumSum w i := by
  simp_rw [simplexCumSum_def]; fun_prop

private lemma measurable_simplexPrevCumSum (i : Fin (n + 1)) :
    Measurable fun w : StdSimplex ℝ≥0 (Fin (n + 1)) ↦ simplexPrevCumSum w i := by
  simp_rw [simplexPrevCumSum_def]; fun_prop

/-- Joint measurability of $(w, u) \mapsto F_w^{-1}(u)$ on the standard simplex times $\mathbb{R}$.
-/
@[fun_prop]
theorem measurable_simplexInvCDF_uncurry :
    Measurable fun p : StdSimplex ℝ≥0 (Fin (n + 1)) × ℝ ↦ simplexInvCDF p.1 p.2 := by
  refine measurable_to_countable' fun i ↦ ?_
  have hpre : (fun p : StdSimplex ℝ≥0 (Fin (n + 1)) × ℝ ↦ simplexInvCDF p.1 p.2) ⁻¹' {i} =
      ({p | p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ simplexPrevCumSum p.1 i ≤ p.2 ∧
          p.2 < simplexCumSum p.1 i} ∪
        {p | i = 0 ∧ p.2 ∉ Set.Ico (0 : ℝ) 1}) := by
    ext ⟨w, u⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hu : u ∈ Set.Ico (0 : ℝ) 1
    · simp [hu, simplexInvCDF_eq_iff w hu i]
    · simp [hu, eq_comm]
  rw [hpre]
  have hIco : MeasurableSet {p : StdSimplex ℝ≥0 (Fin (n + 1)) × ℝ | p.2 ∈ Set.Ico (0 : ℝ) 1} :=
    measurableSet_Ico.preimage measurable_snd
  have hprev : MeasurableSet
      {p : StdSimplex ℝ≥0 (Fin (n + 1)) × ℝ | simplexPrevCumSum p.1 i ≤ p.2} :=
    measurableSet_le ((measurable_simplexPrevCumSum i).comp measurable_fst) measurable_snd
  have hcum : MeasurableSet
      {p : StdSimplex ℝ≥0 (Fin (n + 1)) × ℝ | p.2 < simplexCumSum p.1 i} :=
    measurableSet_lt measurable_snd ((measurable_simplexCumSum i).comp measurable_fst)
  have h0 : MeasurableSet
      {p : StdSimplex ℝ≥0 (Fin (n + 1)) × ℝ | i = 0 ∧ p.2 ∉ Set.Ico (0 : ℝ) 1} := by
    by_cases hi : i = 0
    · convert hIco.compl using 1; ext p; simp [hi]
    · simp [hi]
  exact (hIco.inter (hprev.inter hcum)).union h0

/-- For a fixed simplex vector $w$, $u \mapsto F_w^{-1}(u)$ is measurable. -/
@[fun_prop]
lemma measurable_simplexInvCDF (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    Measurable (simplexInvCDF w) :=
  measurable_simplexInvCDF_uncurry.comp (measurable_const.prodMk measurable_id)

end SimplexCDF

/-! ### Simplex Expectation, Offspring Counts, and Resampled Means -/
section ResamplingStatistics

variable {n m : ℕ}

private lemma bddAbove_abs_finite {α : Type*} [Finite α] (f : α → ℝ) :
    BddAbove (Set.range fun x ↦ |f x|) :=
  (Set.finite_range _).bddAbove

/-- Weighted expectation $\mu_w(\varphi) = \sum_{i=0}^n w_i \varphi(i)$ of $\varphi$ under
simplex weights $w$. -/
def simplexEval (w : StdSimplex ℝ≥0 (Fin (n + 1))) (φ : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), (w.weights i : ℝ) * φ i

/-- Definitional unfolding of `simplexEval`. -/
lemma simplexEval_def (w : StdSimplex ℝ≥0 (Fin (n + 1))) (φ : Fin (n + 1) → ℝ) :
    simplexEval w φ = ∑ i : Fin (n + 1), (w.weights i : ℝ) * φ i := by rfl

/-- Evaluating a constant function against `simplexEval` returns that constant. -/
@[simp]
lemma simplexEval_const (w : StdSimplex ℝ≥0 (Fin (n + 1))) (c : ℝ) :
    simplexEval w (fun _ ↦ c) = c := by
  rw [simplexEval_def, ← Finset.sum_mul, w.sum_coe_weights, one_mul]

/-- Bridge between integration against `TauCeti.Probability.categoricalMeasure w` and
`simplexEval`. -/
@[simp]
lemma integral_categoricalMeasure_eq_simplexEval (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    ∫ i, φ i ∂(TauCeti.Probability.categoricalMeasure w) = simplexEval w φ := by
  rw [TauCeti.Probability.integral_categoricalMeasure, simplexEval_def]
  simp only [smul_eq_mul]

/-- Bridge between `measureEval` on `TauCeti.Probability.categoricalMeasure w` and `simplexEval`. -/
lemma measureEval_categoricalMeasure_eq_simplexEval (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    measureEval (TauCeti.Probability.categoricalMeasure w) φ = simplexEval w φ := by
  rw [measureEval_apply, integral_categoricalMeasure_eq_simplexEval]

/-- Offspring count $C_j(a) = \#\{k \in \{0, \dots, m\} : a_k = j\}$ for an ancestor vector
$a : \mathrm{Fin}\,(m + 1) \to \mathrm{Fin}\,(n + 1)$. -/
def offspringCount (a : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun k ↦ a k = j).card

/-- Definitional unfolding of `offspringCount`. -/
lemma offspringCount_def (a : Fin (m + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    offspringCount a j = (Finset.univ.filter fun k ↦ a k = j).card := by rfl

/-- Total offspring count conservation $\sum_{j=0}^n C_j(a) = m + 1$. -/
@[simp]
lemma sum_offspringCount (a : Fin (m + 1) → Fin (n + 1)) :
    ∑ j : Fin (n + 1), offspringCount a j = m + 1 := by
  simp only [offspringCount_def]
  simpa using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin (m + 1)))
    (Finset.univ : Finset (Fin (n + 1))) a

/-- Fiberwise summation identity $\sum_{j=0}^n C_j(a)\,\varphi(j) = \sum_{k=0}^m \varphi(a_k)$. -/
lemma sum_offspringCount_mul (a : Fin (m + 1) → Fin (n + 1)) (φ : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), (offspringCount a j : ℝ) * φ j = ∑ k : Fin (m + 1), φ (a k) := by
  simp only [offspringCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    Finset.sum_mul, one_mul]
  rw [← Finset.sum_fiberwise Finset.univ a (fun k ↦ φ (a k))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [(Finset.mem_filter.mp hk).2]

/-- Measurability of `offspringCount`. -/
@[fun_prop]
lemma measurable_offspringCount :
    Measurable (offspringCount : (Fin (m + 1) → Fin (n + 1)) → Fin (n + 1) → ℕ) :=
  measurable_of_countable _

/-- Resampled empirical mean $\widehat{\varphi}_{m+1}(a) = \frac{1}{m+1} \sum_{k=0}^m \varphi(a_k)$.
-/
noncomputable def resampledMean (a : Fin (m + 1) → Fin (n + 1)) (φ : Fin (n + 1) → ℝ) : ℝ :=
  ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (m + 1), φ (a k)

/-- Definitional unfolding of `resampledMean`. -/
lemma resampledMean_def (a : Fin (m + 1) → Fin (n + 1)) (φ : Fin (n + 1) → ℝ) :
    resampledMean a φ = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (m + 1), φ (a k) := by rfl

/-- Resampled mean of a constant function equals that constant. -/
@[simp]
lemma resampledMean_const (a : Fin (m + 1) → Fin (n + 1)) (c : ℝ) :
    resampledMean a (fun _ ↦ c) = c := by
  rw [resampledMean_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_mul]

/-- Bridge identifying `resampledMean a φ` with `measureEval` of `empiricalMeasureOfFintype a`. -/
lemma resampledMean_eq_measureEval_empiricalMeasure (a : Fin (m + 1) → Fin (n + 1))
    (φ : Fin (n + 1) → ℝ) :
    resampledMean a φ =
      measureEval (TauCeti.Probability.empiricalMeasureOfFintype a : Measure (Fin (n + 1))) φ := by
  rw [measureEval_apply,
    TauCeti.Probability.integral_empiricalMeasureOfFintype
      (measurable_of_countable φ).stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul, resampledMean_def]

/-- Expression of `resampledMean` in terms of offspring counts. -/
lemma resampledMean_eq_sum_offspringCount (a : Fin (m + 1) → Fin (n + 1))
    (φ : Fin (n + 1) → ℝ) :
    resampledMean a φ =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), (offspringCount a j : ℝ) * φ j := by
  rw [resampledMean_def, sum_offspringCount_mul]

/-- Measurability of `a ↦ resampledMean a φ`. -/
@[fun_prop]
lemma measurable_resampledMean (φ : Fin (n + 1) → ℝ) :
    Measurable fun a : Fin (m + 1) → Fin (n + 1) ↦ resampledMean a φ :=
  measurable_of_countable _

end ResamplingStatistics

/-! ### Resampling Markov Kernels and Consistency Predicate -/
section ResamplingKernels

private lemma memLp_two_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq (measurable_of_countable f).aestronglyMeasurable).2
    Integrable.of_finite

private lemma map_dirac_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (w : α) (μ : Measure β) [SFinite μ] {f : α × β → γ}
    (hf : Measurable f) :
    ((Measure.dirac w).prod μ).map f = μ.map (fun y ↦ f (w, y)) := by
  have hprod : (Measure.dirac w).prod μ = μ.map (Prod.mk w) := by
    ext s hs
    rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
      Measure.map_apply measurable_prodMk_left hs]
  rw [hprod, Measure.map_map hf measurable_prodMk_left]; rfl

/-- Multinomial resampling kernel $R^{\mathrm{mult}}_{n,m}(w) = \bigotimes_{k=0}^m \mathrm{Cat}(w)$.
-/
noncomputable def multinomialResampleKernel (n m : ℕ) :
    Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1)) where
  toFun w := Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.categoricalMeasure w
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    classical
    have hs_eq : (fun w : StdSimplex ℝ≥0 (Fin (n + 1)) ↦
        (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.categoricalMeasure w) s) =
        fun w ↦ ∑ a ∈ s.toFinset, ∏ k : Fin (m + 1), (w.weights (a k) : ℝ≥0∞) := by
      ext w
      calc
        (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.categoricalMeasure w) s
            = (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.categoricalMeasure w)
                (s.toFinset : Set (Fin (m + 1) → Fin (n + 1))) := by rw [Set.coe_toFinset]
        _ = ∑ a ∈ s.toFinset, (Measure.pi fun _ : Fin (m + 1) ↦
              TauCeti.Probability.categoricalMeasure w) {a} := sum_measure_singleton.symm
        _ = ∑ a ∈ s.toFinset, ∏ k : Fin (m + 1), (w.weights (a k) : ℝ≥0∞) := by
              simp [Measure.pi_singleton]
    rw [hs_eq]; fun_prop

/-- Evaluation of `multinomialResampleKernel` at a simplex weight vector $w$. -/
@[simp]
lemma multinomialResampleKernel_apply (n m : ℕ) (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    multinomialResampleKernel n m w =
      Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.categoricalMeasure w := by rfl

instance instIsMarkovKernelMultinomialResampleKernel (n m : ℕ) :
    IsMarkovKernel (multinomialResampleKernel n m) :=
  ⟨fun _ ↦ by rw [multinomialResampleKernel_apply]; infer_instance⟩

/-- Under multinomial resampling, the offspring count vector follows `multinomialMeasure (m + 1) w`.
-/
theorem map_offspringCount_multinomialResampleKernel (n m : ℕ)
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    (multinomialResampleKernel n m w).map offspringCount =
      TauCeti.Probability.multinomialMeasure (m + 1) w := by
  have hoff : (offspringCount : (Fin (m + 1) → Fin (n + 1)) → Fin (n + 1) → ℕ) =
      fun x i ↦ (Finset.univ.filter fun j ↦ x j = i).card := rfl
  rw [multinomialResampleKernel_apply, hoff]
  simpa only [Fintype.card_fin] using
    TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin (m + 1)) w

/-- Stratified resampling kernel $R^{\mathrm{strat}}_{n,m}$, pushing forward i.i.d.
$\mathrm{Unif}(0, 1)^{m+1}$ uniforms through $k \mapsto F_w^{-1}((k + v_k)/(m+1))$. -/
noncomputable def stratifiedResampleKernel (n m : ℕ) :
    Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1)) :=
  (Kernel.id ×ₖ Kernel.const _
      (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1)).map
    fun p (k : Fin (m + 1)) ↦ simplexInvCDF p.1 (((k.val : ℝ) + p.2 k) / (m + 1 : ℝ))

private lemma measurable_stratifiedResampleMap (n m : ℕ) :
    Measurable fun (p : StdSimplex ℝ≥0 (Fin (n + 1)) × (Fin (m + 1) → ℝ))
        (k : Fin (m + 1)) ↦ simplexInvCDF p.1 (((k.val : ℝ) + p.2 k) / (m + 1 : ℝ)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hg : Measurable fun p : StdSimplex ℝ≥0 (Fin (n + 1)) × (Fin (m + 1) → ℝ) ↦
      (p.1, ((k.val : ℝ) + p.2 k) / (m + 1 : ℝ)) :=
    measurable_fst.prodMk ((Measurable.comp ((measurable_const (a := (k.val : ℝ))).add
      measurable_id) ((measurable_pi_apply k).comp measurable_snd)).div_const _)
  simpa only [Function.comp_def] using measurable_simplexInvCDF_uncurry.comp hg

/-- Definitional unfolding of `stratifiedResampleKernel`. -/
lemma stratifiedResampleKernel_def (n m : ℕ) :
    stratifiedResampleKernel n m =
      (Kernel.id ×ₖ Kernel.const _
          (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1)).map
        fun p (k : Fin (m + 1)) ↦ simplexInvCDF p.1 (((k.val : ℝ) + p.2 k) / (m + 1 : ℝ)) := by rfl

instance instIsMarkovKernelStratifiedResampleKernel (n m : ℕ) :
    IsMarkovKernel (stratifiedResampleKernel n m) :=
  Kernel.IsMarkovKernel.map _ (measurable_stratifiedResampleMap n m)

/-- Evaluation of `stratifiedResampleKernel` as a pushforward of $\mathrm{Unif}(0, 1)^{m+1}$. -/
@[simp]
lemma stratifiedResampleKernel_apply (n m : ℕ) (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    stratifiedResampleKernel n m w =
      (Measure.pi fun _ : Fin (m + 1) ↦ TauCeti.Probability.uniformMeasure 0 1).map
        fun v (k : Fin (m + 1)) ↦ simplexInvCDF w (((k.val : ℝ) + v k) / (m + 1 : ℝ)) := by
  rw [stratifiedResampleKernel_def, Kernel.map_apply _ (measurable_stratifiedResampleMap n m),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  exact map_dirac_prod w _ (measurable_stratifiedResampleMap n m)

/-- Systematic resampling kernel $R^{\mathrm{syst}}_{n,m}$, pushing forward a single
$\mathrm{Unif}(0, 1)$ uniform through $k \mapsto F_w^{-1}((k + u)/(m+1))$. -/
noncomputable def systematicResampleKernel (n m : ℕ) :
    Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1)) :=
  (Kernel.id ×ₖ Kernel.const _ (TauCeti.Probability.uniformMeasure 0 1)).map
    fun p (k : Fin (m + 1)) ↦ simplexInvCDF p.1 (((k.val : ℝ) + p.2) / (m + 1 : ℝ))

private lemma measurable_systematicResampleMap (n m : ℕ) :
    Measurable fun (p : StdSimplex ℝ≥0 (Fin (n + 1)) × ℝ) (k : Fin (m + 1)) ↦
        simplexInvCDF p.1 (((k.val : ℝ) + p.2) / (m + 1 : ℝ)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hg : Measurable fun p : StdSimplex ℝ≥0 (Fin (n + 1)) × ℝ ↦
      (p.1, ((k.val : ℝ) + p.2) / (m + 1 : ℝ)) :=
    measurable_fst.prodMk ((Measurable.comp ((measurable_const (a := (k.val : ℝ))).add
      measurable_id) measurable_snd).div_const _)
  simpa only [Function.comp_def] using measurable_simplexInvCDF_uncurry.comp hg

/-- Definitional unfolding of `systematicResampleKernel`. -/
lemma systematicResampleKernel_def (n m : ℕ) :
    systematicResampleKernel n m =
      (Kernel.id ×ₖ Kernel.const _ (TauCeti.Probability.uniformMeasure 0 1)).map
        fun p (k : Fin (m + 1)) ↦ simplexInvCDF p.1 (((k.val : ℝ) + p.2) / (m + 1 : ℝ)) := by rfl

instance instIsMarkovKernelSystematicResampleKernel (n m : ℕ) :
    IsMarkovKernel (systematicResampleKernel n m) :=
  Kernel.IsMarkovKernel.map _ (measurable_systematicResampleMap n m)

/-- Evaluation of `systematicResampleKernel` as a pushforward of $\mathrm{Unif}(0, 1)$. -/
@[simp]
lemma systematicResampleKernel_apply (n m : ℕ) (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    systematicResampleKernel n m w =
      (TauCeti.Probability.uniformMeasure 0 1).map
        fun u (k : Fin (m + 1)) ↦ simplexInvCDF w (((k.val : ℝ) + u) / (m + 1 : ℝ)) := by
  rw [systematicResampleKernel_def, Kernel.map_apply _ (measurable_systematicResampleMap n m),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  exact map_dirac_prod w _ (measurable_systematicResampleMap n m)

/-- A Markov resampling kernel $R$ is $L^2$-consistent with constant $C \ge 0$ if it is unbiased
and satisfies $\mathbb{E}_{R(w)}[(\widehat{\varphi}_{m+1} - \mu_w(\varphi))^2] \le
C \|\varphi\|_\infty^2 / (m + 1)$. -/
@[expose] def IsConsistentResamplingKernel {n m : ℕ}
    (R : Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1)))
    (C : ℝ) : Prop :=
  IsMarkovKernel R ∧ 0 ≤ C ∧
    (∀ w (φ : Fin (n + 1) → ℝ), ∫ a, resampledMean a φ ∂(R w) = simplexEval w φ) ∧
    (∀ w (φ : Fin (n + 1) → ℝ),
      ∫ a, (resampledMean a φ - simplexEval w φ) ^ 2 ∂(R w) ≤
        C * (supNorm φ) ^ 2 / (m + 1 : ℝ))

/-- Definitional unfolding of `IsConsistentResamplingKernel`. -/
lemma isConsistentResamplingKernel_def {n m : ℕ}
    (R : Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1))) (C : ℝ) :
    IsConsistentResamplingKernel R C =
      (IsMarkovKernel R ∧ 0 ≤ C ∧
        (∀ w (φ : Fin (n + 1) → ℝ), ∫ a, resampledMean a φ ∂(R w) = simplexEval w φ) ∧
        (∀ w (φ : Fin (n + 1) → ℝ),
          ∫ a, (resampledMean a φ - simplexEval w φ) ^ 2 ∂(R w) ≤
            C * (supNorm φ) ^ 2 / (m + 1 : ℝ))) := rfl

/-- Characterization of `IsConsistentResamplingKernel` in terms of unbiasedness and the $L^2$
bound. -/
@[grind =]
lemma isConsistentResamplingKernel_iff {n m : ℕ}
    (R : Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1))) (C : ℝ) :
    IsConsistentResamplingKernel R C ↔
      IsMarkovKernel R ∧ 0 ≤ C ∧
        (∀ w (φ : Fin (n + 1) → ℝ), ∫ a, resampledMean a φ ∂(R w) = simplexEval w φ) ∧
        (∀ w (φ : Fin (n + 1) → ℝ),
          ∫ a, (resampledMean a φ - simplexEval w φ) ^ 2 ∂(R w) ≤
            C * (supNorm φ) ^ 2 / (m + 1 : ℝ)) := Iff.rfl

end ResamplingKernels

/-! ### Multinomial Resampling Variance, Consistency, and Count Moments -/
section MultinomialResampling

variable {n m : ℕ}

private lemma integral_resampledMean_eq_pi {μ : Fin (m + 1) → Measure (Fin (n + 1))}
    [∀ k, IsProbabilityMeasure (μ k)] (φ : Fin (n + 1) → ℝ) :
    ∫ a, resampledMean a φ ∂(Measure.pi μ) =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (m + 1), ∫ i, φ i ∂(μ k) := by
  simp_rw [resampledMean_def]
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ∫ a, φ (a k) ∂(Measure.pi μ) = ∫ i, φ i ∂((Measure.pi μ).map (Function.eval k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_countable φ).aestronglyMeasurable).symm
    _ = ∫ i, φ i ∂(μ k) := by rw [(measurePreserving_eval μ k).map_eq]

private lemma variance_resampledMean_eq_pi {μ : Fin (m + 1) → Measure (Fin (n + 1))}
    [∀ k, IsProbabilityMeasure (μ k)] (φ : Fin (n + 1) → ℝ) :
    variance (fun a ↦ resampledMean a φ) (Measure.pi μ) =
      (((m + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ∑ k : Fin (m + 1), variance φ (μ k) := by
  simp_rw [resampledMean_def]; rw [variance_const_mul]; congr 1
  have hfn : (fun a : Fin (m + 1) → Fin (n + 1) ↦ ∑ k : Fin (m + 1), φ (a k)) =
      ∑ k : Fin (m + 1), fun a ↦ φ (a k) := by ext a; simp
  rw [hfn, variance_sum_pi (μ := μ) (X := fun _ i ↦ φ i) (fun k ↦ memLp_two_of_finite (μ k) φ)]

/-- Multinomial resampling is exact-mean unbiased:
$\mathbb{E}_{R^{\mathrm{mult}}_{n,m}(w)}[\widehat{\varphi}_{m+1}] = \mu_w(\varphi)$. -/
theorem integral_resampledMean_multinomialResampleKernel (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    ∫ a, resampledMean a φ ∂(multinomialResampleKernel n m w) = simplexEval w φ := by
  rw [multinomialResampleKernel_apply, integral_resampledMean_eq_pi,
    Finset.sum_congr rfl (fun _ _ ↦ integral_categoricalMeasure_eq_simplexEval w φ),
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_mul]

/-- Exact variance of the resampled empirical mean under multinomial resampling:
$\mathrm{Var}_{R^{\mathrm{mult}}_{n,m}(w)}(\widehat{\varphi}_{m+1}) =
\frac{1}{m + 1} \mathrm{Var}_{\mathrm{Cat}(w)}(\varphi)$. -/
theorem variance_resampledMean_multinomialResampleKernel (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    variance (fun a ↦ resampledMean a φ) (multinomialResampleKernel n m w) =
      (m + 1 : ℝ)⁻¹ * variance φ (TauCeti.Probability.categoricalMeasure w) := by
  rw [multinomialResampleKernel_apply, variance_resampledMean_eq_pi, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  push_cast; have hne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Identification of multinomial mean-square error and variance for `resampledMean`. -/
lemma mse_resampledMean_multinomialResampleKernel_eq_variance
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) (φ : Fin (n + 1) → ℝ) :
    ∫ a, (resampledMean a φ - simplexEval w φ) ^ 2 ∂(multinomialResampleKernel n m w) =
      variance (fun a ↦ resampledMean a φ) (multinomialResampleKernel n m w) := by
  rw [variance_eq_integral (measurable_resampledMean φ).aemeasurable,
    integral_resampledMean_multinomialResampleKernel]

/-- Oscillation variance bound for a categorical law:
$\mathrm{Var}_{\mathrm{Cat}(w)}(\varphi) \le \mathrm{osc}(\varphi)^2 / 4$. -/
lemma variance_categoricalMeasure_le_osc (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    variance φ (TauCeti.Probability.categoricalMeasure w) ≤ (osc φ) ^ 2 / 4 := by
  let a := Finset.univ.inf' Finset.univ_nonempty φ
  let b := Finset.univ.sup' Finset.univ_nonempty φ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty φ
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
  have hmem : ∀ᵐ i ∂(TauCeti.Probability.categoricalMeasure w), φ i ∈ Set.Icc a b :=
    Filter.Eventually.of_forall fun i ↦
      ⟨Finset.inf'_le _ (Finset.mem_univ i), Finset.le_sup' _ (Finset.mem_univ i)⟩
  have hpop := variance_le_sq_of_bounded hmem (measurable_of_countable φ).aemeasurable
  have hba : 0 ≤ b - a := by
    have hle : a ≤ b :=
      (Finset.inf'_le φ (Finset.mem_univ 0)).trans (Finset.le_sup' φ (Finset.mem_univ 0))
    linarith
  have hosc : b - a ≤ osc φ := by
    rw [show b = φ i₁ from hi₁, show a = φ i₀ from hi₀]
    exact (le_abs_self _).trans (abs_sub_le_osc (Set.finite_range _).bddAbove i₁ i₀)
  calc
    variance φ (TauCeti.Probability.categoricalMeasure w) ≤ ((b - a) / 2) ^ 2 := hpop
    _ ≤ (osc φ / 2) ^ 2 := by gcongr
    _ = (osc φ) ^ 2 / 4 := by ring

/-- Oscillation-based mean-square error bound under multinomial resampling:
$\mathbb{E}[(\widehat{\varphi}_{m+1} - \mu_w(\varphi))^2] \le \mathrm{osc}(\varphi)^2 / (4(m+1))$.
-/
theorem mse_resampledMean_multinomialResampleKernel_le_osc (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    ∫ a, (resampledMean a φ - simplexEval w φ) ^ 2 ∂(multinomialResampleKernel n m w) ≤
      (osc φ) ^ 2 / (4 * (m + 1 : ℝ)) := by
  rw [mse_resampledMean_multinomialResampleKernel_eq_variance,
    variance_resampledMean_multinomialResampleKernel]
  have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  calc
    (m + 1 : ℝ)⁻¹ * variance φ (TauCeti.Probability.categoricalMeasure w)
        ≤ (m + 1 : ℝ)⁻¹ * ((osc φ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (variance_categoricalMeasure_le_osc w φ) (inv_nonneg.mpr hm.le)
    _ = (osc φ) ^ 2 / (4 * (m + 1 : ℝ)) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Supremum-norm mean-square error bound under multinomial resampling:
$\mathbb{E}[(\widehat{\varphi}_{m+1} - \mu_w(\varphi))^2] \le \|\varphi\|_\infty^2 / (m + 1)$. -/
theorem mse_resampledMean_multinomialResampleKernel_le_supNorm
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) (φ : Fin (n + 1) → ℝ) :
    ∫ a, (resampledMean a φ - simplexEval w φ) ^ 2 ∂(multinomialResampleKernel n m w) ≤
      (supNorm φ) ^ 2 / (m + 1 : ℝ) := by
  rw [mse_resampledMean_multinomialResampleKernel_eq_variance,
    variance_resampledMean_multinomialResampleKernel]
  have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hvar : variance φ (TauCeti.Probability.categoricalMeasure w) ≤ (supNorm φ) ^ 2 := by
    calc
      variance φ (TauCeti.Probability.categoricalMeasure w)
          ≤ ∫ i, φ i ^ 2 ∂(TauCeti.Probability.categoricalMeasure w) :=
        variance_le_expectation_sq (measurable_of_countable φ).aestronglyMeasurable
      _ = simplexEval w (fun i ↦ φ i ^ 2) := integral_categoricalMeasure_eq_simplexEval w _
      _ ≤ simplexEval w (fun _ ↦ (supNorm φ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (w.weights i).coe_nonneg
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (φ i))
          (abs_le_supNorm (bddAbove_abs_finite φ) i) 2
      _ = (supNorm φ) ^ 2 := simplexEval_const w _
  calc
    (m + 1 : ℝ)⁻¹ * variance φ (TauCeti.Probability.categoricalMeasure w)
        ≤ (m + 1 : ℝ)⁻¹ * (supNorm φ) ^ 2 :=
      mul_le_mul_of_nonneg_left hvar (inv_nonneg.mpr hm.le)
    _ = (supNorm φ) ^ 2 / (m + 1 : ℝ) := by ring

/-- Combined variance bound under multinomial resampling:
$\mathrm{Var}_{R^{\mathrm{mult}}_{n,m}(w)}(\widehat{\varphi}_{m+1}) \le
\min(\mathrm{osc}(\varphi)^2 / (4(m+1)), \|\varphi\|_\infty^2 / (m+1))$. -/
theorem variance_resampledMean_multinomialResampleKernel_le_min
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) (φ : Fin (n + 1) → ℝ) :
    variance (fun a ↦ resampledMean a φ) (multinomialResampleKernel n m w) ≤
      min ((osc φ) ^ 2 / (4 * (m + 1 : ℝ))) ((supNorm φ) ^ 2 / (m + 1 : ℝ)) := by
  rw [← mse_resampledMean_multinomialResampleKernel_eq_variance]
  exact le_min (mse_resampledMean_multinomialResampleKernel_le_osc w φ)
    (mse_resampledMean_multinomialResampleKernel_le_supNorm w φ)

/-- Marginal variance of the offspring count $C_j$ under multinomial resampling:
$\mathrm{Var}_{R^{\mathrm{mult}}_{n,m}(w)}(C_j) = (m + 1) w_j (1 - w_j)$. -/
theorem variance_offspringCount_multinomialResampleKernel (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (j : Fin (n + 1)) :
    variance (fun a ↦ (offspringCount a j : ℝ)) (multinomialResampleKernel n m w) =
      (m + 1 : ℝ) * (w.weights j : ℝ) * (1 - (w.weights j : ℝ)) := by
  have hmap : variance (fun a ↦ (offspringCount a j : ℝ)) (multinomialResampleKernel n m w) =
      variance (fun c : Fin (n + 1) → ℕ ↦ (c j : ℝ))
        (TauCeti.Probability.multinomialMeasure (m + 1) w) := by
    rw [← map_offspringCount_multinomialResampleKernel n m w, variance_map]
    · rfl
    · exact (measurable_of_countable _).aemeasurable
    · exact measurable_offspringCount.aemeasurable
  rw [hmap, ← covariance_self (measurable_of_countable _).aemeasurable,
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure]
  simp only [↓reduceIte]; push_cast; ring

/-- Multinomial resampling is $L^2$-consistent with constant $C = 1$. -/
theorem isConsistentResamplingKernel_multinomial (n m : ℕ) :
    IsConsistentResamplingKernel (multinomialResampleKernel n m) 1 :=
  ⟨inferInstance, zero_le_one, fun w φ ↦ integral_resampledMean_multinomialResampleKernel w φ,
    fun w φ ↦ by
      simpa only [one_mul] using mse_resampledMean_multinomialResampleKernel_le_supNorm w φ⟩

end MultinomialResampling

/-! ### Stratified Resampling Marginals, Variance Identity, and Dominance -/
section StratifiedResampling

variable {n m : ℕ}

/-- Marginal law $\nu_k$ of the $k$-th stratified (and systematic) resampled index
$F_w^{-1}((k + V)/(m + 1))$ for $V \sim \mathrm{Unif}(0, 1)$. -/
noncomputable def stratifiedMarginalMeasure (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (k : Fin (m + 1)) : Measure (Fin (n + 1)) :=
  (TauCeti.Probability.uniformMeasure 0 1).map
    fun v ↦ simplexInvCDF w (((k.val : ℝ) + v) / (m + 1 : ℝ))

/-- Definitional unfolding of `stratifiedMarginalMeasure`. -/
lemma stratifiedMarginalMeasure_def (w : StdSimplex ℝ≥0 (Fin (n + 1))) (k : Fin (m + 1)) :
    stratifiedMarginalMeasure w k =
      (TauCeti.Probability.uniformMeasure 0 1).map
        fun v ↦ simplexInvCDF w (((k.val : ℝ) + v) / (m + 1 : ℝ)) := by rfl

private lemma measurable_stratifiedSlice (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (k : Fin (m + 1)) :
    Measurable fun v : ℝ ↦ simplexInvCDF w (((k.val : ℝ) + v) / (m + 1 : ℝ)) :=
  (measurable_simplexInvCDF w).comp ((measurable_const.add measurable_id).div_const _)

instance instIsProbabilityMeasureStratifiedMarginalMeasure
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) (k : Fin (m + 1)) :
    IsProbabilityMeasure (stratifiedMarginalMeasure w k) :=
  ⟨by rw [stratifiedMarginalMeasure_def, Measure.map_apply (measurable_stratifiedSlice w k) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Under stratified resampling, the joint offspring law is the product of the marginal laws
$\nu_k$. -/
lemma stratifiedResampleKernel_apply_eq_pi (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    stratifiedResampleKernel n m w = Measure.pi (stratifiedMarginalMeasure w) := by
  rw [stratifiedResampleKernel_apply]
  have hpi := Measure.pi_map_pi (ι := Fin (m + 1))
    (μ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)
    (f := fun (k : Fin (m + 1)) v ↦ simplexInvCDF w (((k.val : ℝ) + v) / (m + 1 : ℝ)))
    (fun k ↦ (measurable_stratifiedSlice w k).aemeasurable)
  rw [hpi]
  rfl

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1, u ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : TauCeti.Probability.uniformMeasure 0 1 ({1} : Set ℝ) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]; simp
  have hne : ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1, u ≠ 1 := by
    rw [ae_iff]; convert h1 using 2; ext u; simp
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure, hne] with u hu hne1
  exact ⟨hu.1, lt_of_le_of_ne hu.2 hne1⟩

private lemma intervalIntegrable_comp_simplexInvCDF (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun u ↦ φ (simplexInvCDF w u)) volume a b := by
  rw [intervalIntegrable_iff, Set.uIoc]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((measurable_of_countable φ).comp (measurable_simplexInvCDF w)).aestronglyMeasurable
    (supNorm φ) (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_le_supNorm (bddAbove_abs_finite φ) _

private lemma volume_Ico_inter_Ioc_unit {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    volume (Set.Ico a b ∩ Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal (b - a) :=
  le_antisymm ((measure_mono (Set.inter_subset_left.trans Set.Ico_subset_Icc_self)).trans_eq
      Real.volume_Icc)
    (Real.volume_Ioo.symm.trans_le (measure_mono fun _ hu ↦
      ⟨⟨hu.1.le, hu.2⟩, ha.trans_lt hu.1, hu.2.le.trans hb⟩))

private lemma intervalIntegral_comp_simplexInvCDF_unit (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    ∫ u in (0 : ℝ)..1, φ (simplexInvCDF w u) = simplexEval w φ := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  let g : Fin (n + 1) → ℝ → ℝ := fun i u ↦
    (Set.Ico (simplexPrevCumSum w i) (simplexCumSum w i)).indicator (fun _ ↦ φ i) u
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      φ (simplexInvCDF w u) = ∑ i : Fin (n + 1), g i u := by
    have hIoo : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne1 : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by
        rw [ae_iff]; convert (Real.volume_singleton : volume ({1} : Set ℝ) = 0) using 2
        ext u; simp
      filter_upwards [hne1] with u hne hu; exact ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩
    filter_upwards [hIoo] with u hu
    have huIco : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    set j := simplexInvCDF w u
    have hj : u ∈ Set.Ico (simplexPrevCumSum w j) (simplexCumSum w j) :=
      (simplexInvCDF_eq_iff w huIco j).mp rfl
    symm; rw [Finset.sum_eq_single j]
    · simp only [g, Set.indicator_of_mem hj]
    · intro i _ hij
      have hnot : u ∉ Set.Ico (simplexPrevCumSum w i) (simplexCumSum w i) := fun hi ↦
        hij ((simplexInvCDF_eq_iff w huIco i).mpr hi).symm
      simp only [g, Set.indicator_of_notMem hnot]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hint_g (i : Fin (n + 1)) : Integrable (g i) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable |φ i| ?_
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ Set.Ico (simplexPrevCumSum w i) (simplexCumSum w i) <;> simp [g, hu]
  rw [integral_congr_ae hae, integral_finsetSum _ (fun i _ ↦ hint_g i), simplexEval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [g]
  rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    setIntegral_const, smul_eq_mul, measureReal_def,
    volume_Ico_inter_Ioc_unit (simplexPrevCumSum_nonneg w i) (simplexCumSum_le_one w i),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (simplexPrevCumSum_le_simplexCumSum w i)),
    simplexCumSum_sub_simplexPrevCumSum]

/-- Average marginal expectation identity under stratified resampling:
$\frac{1}{m + 1} \sum_{k=0}^m \int \varphi\,\mathrm{d}\nu_k = \mu_w(\varphi)$. -/
theorem average_integral_stratifiedMarginalMeasure (m : ℕ) (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    (m + 1 : ℝ)⁻¹ * ∑ k : Fin (m + 1), ∫ i, φ i ∂(stratifiedMarginalMeasure w k) =
      simplexEval w φ := by
  have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hterm (k : Fin (m + 1)) :
      (m + 1 : ℝ)⁻¹ * ∫ i, φ i ∂(stratifiedMarginalMeasure w k) =
        ∫ u in ((k.val : ℝ) / (m + 1 : ℝ))..(((k.val + 1 : ℕ) : ℝ) / (m + 1 : ℝ)),
          φ (simplexInvCDF w u) := by
    rw [stratifiedMarginalMeasure_def,
      integral_map (measurable_stratifiedSlice w k).aemeasurable
        (measurable_of_countable φ).aestronglyMeasurable,
      TauCeti.Probability.integral_uniformMeasure (a := 0) (b := 1) zero_le_one]
    simp only [sub_zero, inv_one, one_smul]
    have hadd_div : (fun v : ℝ ↦ φ (simplexInvCDF w (((k.val : ℝ) + v) / (m + 1 : ℝ)))) =
        fun v ↦ φ (simplexInvCDF w ((k.val : ℝ) / (m + 1 : ℝ) + v / (m + 1 : ℝ))) := by
      ext v; rw [add_div]
    rw [hadd_div]
    have hcov := intervalIntegral.inv_smul_integral_comp_add_div (a := (0 : ℝ)) (b := 1)
      (f := fun u ↦ φ (simplexInvCDF w u)) (m + 1 : ℝ) ((k.val : ℝ) / (m + 1 : ℝ))
    rw [smul_eq_mul] at hcov
    rw [hcov]
    congr 1 <;> [ring; (push_cast; ring)]
  rw [Finset.mul_sum]; simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    ∫ u in ((k : ℝ) / (m + 1 : ℝ))..(((k + 1 : ℕ) : ℝ) / (m + 1 : ℝ)),
      φ (simplexInvCDF w u))]
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) / (m + 1 : ℝ)) (n := m + 1)
    (fun k _ ↦ intervalIntegrable_comp_simplexInvCDF w φ _ _)]
  simp only [Nat.cast_zero, zero_div]
  rw [show ((m + 1 : ℕ) : ℝ) / (m + 1 : ℝ) = 1 by push_cast; exact div_self hm_ne]
  exact intervalIntegral_comp_simplexInvCDF_unit w φ

/-- Average marginal law identity for stratified resampling:
$\frac{1}{m + 1} \sum_{k=0}^m \nu_k = \mathrm{Cat}(w)$. -/
theorem average_stratifiedMarginalMeasure (m : ℕ) (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k : Fin (m + 1), stratifiedMarginalMeasure w k =
      TauCeti.Probability.categoricalMeasure w := by
  apply Measure.ext_of_singleton
  intro i
  let φ : Fin (n + 1) → ℝ := fun j ↦ if j = i then 1 else 0
  have havg := average_integral_stratifiedMarginalMeasure m w φ
  have hlhs : ((((m + 1 : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ k : Fin (m + 1), stratifiedMarginalMeasure w k).real {i}) =
      (m + 1 : ℝ)⁻¹ * ∑ k : Fin (m + 1), ∫ j, φ j ∂(stratifiedMarginalMeasure w k) := by
    rw [measureReal_def, _root_.smul_apply, smul_eq_mul, _root_.sum_apply,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun k _ ↦ measure_ne_top _ _)]
    push_cast; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hind : φ = Set.indicator {i} 1 := by
      ext j; by_cases hj : j = i <;> simp [φ, hj]
    rw [hind, integral_indicator_one (MeasurableSet.singleton i), measureReal_def]
  have hrhs : simplexEval w φ = (TauCeti.Probability.categoricalMeasure w).real {i} := by
    rw [simplexEval_def, TauCeti.Probability.categoricalMeasure_real_singleton,
      Finset.sum_eq_single i]
    · simp [φ]
    · intro j _ hj; simp [φ, hj]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hfin : ((((m + 1 : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ k : Fin (m + 1), stratifiedMarginalMeasure w k) {i}) ≠ ⊤ := by
    rw [_root_.smul_apply, smul_eq_mul, _root_.sum_apply]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp))
      (ENNReal.sum_lt_top.mpr (fun k _ ↦ measure_lt_top _ _)).ne
  refine (ENNReal.toReal_eq_toReal_iff' hfin (measure_ne_top _ _)).mp ?_
  change ((((m + 1 : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ k : Fin (m + 1), stratifiedMarginalMeasure w k).real {i}) =
    (TauCeti.Probability.categoricalMeasure w).real {i}
  rw [hlhs, havg, hrhs]

/-- Stratified resampling is exact-mean unbiased:
$\mathbb{E}_{R^{\mathrm{strat}}_{n,m}(w)}[\widehat{\varphi}_{m+1}] = \mu_w(\varphi)$. -/
theorem integral_resampledMean_stratifiedResampleKernel (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    ∫ a, resampledMean a φ ∂(stratifiedResampleKernel n m w) = simplexEval w φ := by
  rw [stratifiedResampleKernel_apply_eq_pi, integral_resampledMean_eq_pi]
  push_cast; exact average_integral_stratifiedMarginalMeasure m w φ

/-- Exact variance-difference identity between multinomial and stratified resampling:
$\mathrm{Var}_{R^{\mathrm{mult}}_{n,m}(w)}(\widehat{\varphi}_{m+1}) -
\mathrm{Var}_{R^{\mathrm{strat}}_{n,m}(w)}(\widehat{\varphi}_{m+1}) =
\frac{1}{(m+1)^2} \sum_{k=0}^m (\nu_k(\varphi) - \mu_w(\varphi))^2$. -/
theorem variance_resampledMean_multinomialResampleKernel_sub_stratifiedResampleKernel
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) (φ : Fin (n + 1) → ℝ) :
    variance (fun a ↦ resampledMean a φ) (multinomialResampleKernel n m w) -
        variance (fun a ↦ resampledMean a φ) (stratifiedResampleKernel n m w) =
      ((m + 1 : ℝ) ^ 2)⁻¹ *
        ∑ k : Fin (m + 1), (∫ i, φ i ∂stratifiedMarginalMeasure w k - simplexEval w φ) ^ 2 := by
  have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hvar_mult :
      variance (fun a ↦ resampledMean a φ) (multinomialResampleKernel n m w) =
        (m + 1 : ℝ)⁻¹ * (simplexEval w (fun i ↦ φ i ^ 2) - (simplexEval w φ) ^ 2) := by
    rw [variance_resampledMean_multinomialResampleKernel, variance_eq_sub (memLp_two_of_finite _ φ)]
    simp only [Pi.pow_apply, integral_categoricalMeasure_eq_simplexEval]
  have hvar_strat :
      variance (fun a ↦ resampledMean a φ) (stratifiedResampleKernel n m w) =
        (m + 1 : ℝ)⁻¹ * simplexEval w (fun i ↦ φ i ^ 2) -
          ((m + 1 : ℝ) ^ 2)⁻¹ *
            ∑ k : Fin (m + 1), (∫ i, φ i ∂stratifiedMarginalMeasure w k) ^ 2 := by
    rw [stratifiedResampleKernel_apply_eq_pi, variance_resampledMean_eq_pi]
    have hvk (k : Fin (m + 1)) :
        variance φ (stratifiedMarginalMeasure w k) =
          ∫ i, φ i ^ 2 ∂(stratifiedMarginalMeasure w k) -
            (∫ i, φ i ∂(stratifiedMarginalMeasure w k)) ^ 2 := by
      rw [variance_eq_sub (memLp_two_of_finite _ φ)]; rfl
    simp_rw [hvk, Finset.sum_sub_distrib, mul_sub]
    have hsq := average_integral_stratifiedMarginalMeasure m w (fun i ↦ φ i ^ 2)
    have hsq' : ((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 *
        ∑ k : Fin (m + 1), ∫ i, φ i ^ 2 ∂(stratifiedMarginalMeasure w k) =
        (m + 1 : ℝ)⁻¹ * simplexEval w (fun i ↦ φ i ^ 2) := by
      rw [← hsq]; push_cast; ring
    rw [hsq']; push_cast; rw [inv_pow]
  have hsum_mean :
      ∑ k : Fin (m + 1), ∫ i, φ i ∂stratifiedMarginalMeasure w k =
        (m + 1 : ℝ) * simplexEval w φ := by
    rw [← average_integral_stratifiedMarginalMeasure m w φ]; field_simp [hm_ne]
  have hsum_sq :
      ∑ k : Fin (m + 1), (∫ i, φ i ∂stratifiedMarginalMeasure w k - simplexEval w φ) ^ 2 =
        (∑ k : Fin (m + 1), (∫ i, φ i ∂stratifiedMarginalMeasure w k) ^ 2) -
          (m + 1 : ℝ) * (simplexEval w φ) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_mean]
    push_cast; ring
  rw [hvar_mult, hvar_strat, hsum_sq]; field_simp [hm_ne]; ring

/-- Universal variance dominance of stratified over multinomial resampling:
$\mathrm{Var}_{R^{\mathrm{strat}}_{n,m}(w)}(\widehat{\varphi}_{m+1}) \le
\mathrm{Var}_{R^{\mathrm{mult}}_{n,m}(w)}(\widehat{\varphi}_{m+1})$. -/
theorem variance_resampledMean_stratifiedResampleKernel_le_multinomial
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) (φ : Fin (n + 1) → ℝ) :
    variance (fun a ↦ resampledMean a φ) (stratifiedResampleKernel n m w) ≤
      variance (fun a ↦ resampledMean a φ) (multinomialResampleKernel n m w) := by
  have hdiff :=
    variance_resampledMean_multinomialResampleKernel_sub_stratifiedResampleKernel (m := m) w φ
  have hnonneg :
      0 ≤ ((m + 1 : ℝ) ^ 2)⁻¹ *
        ∑ k : Fin (m + 1), (∫ i, φ i ∂stratifiedMarginalMeasure w k - simplexEval w φ) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Stratified resampling is $L^2$-consistent with constant $C = 1$. -/
theorem isConsistentResamplingKernel_stratified (n m : ℕ) :
    IsConsistentResamplingKernel (stratifiedResampleKernel n m) 1 := by
  refine ⟨inferInstance, zero_le_one, fun w φ ↦ integral_resampledMean_stratifiedResampleKernel w φ,
    fun w φ ↦ ?_⟩
  have hmse_strat :
      ∫ a, (resampledMean a φ - simplexEval w φ) ^ 2 ∂(stratifiedResampleKernel n m w) =
        variance (fun a ↦ resampledMean a φ) (stratifiedResampleKernel n m w) := by
    rw [variance_eq_integral (measurable_resampledMean φ).aemeasurable,
      integral_resampledMean_stratifiedResampleKernel]
  rw [hmse_strat, one_mul]
  exact (variance_resampledMean_stratifiedResampleKernel_le_multinomial w φ).trans
    ((mse_resampledMean_multinomialResampleKernel_eq_variance w φ).symm.trans_le
      (mse_resampledMean_multinomialResampleKernel_le_supNorm w φ))

end StratifiedResampling

/-! ### Systematic Resampling Marginals, Count Discrepancy, and Counterexamples -/
section SystematicResampling

variable {n m : ℕ}

/-- Every coordinate marginal of systematic resampling equals `stratifiedMarginalMeasure w k`. -/
theorem map_eval_systematicResampleKernel (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (k : Fin (m + 1)) :
    (systematicResampleKernel n m w).map (fun a ↦ a k) = stratifiedMarginalMeasure w k := by
  rw [systematicResampleKernel_apply, Measure.map_map (measurable_pi_apply k) (by fun_prop),
    stratifiedMarginalMeasure_def]
  rfl

/-- Systematic resampling is exact-mean unbiased:
$\mathbb{E}_{R^{\mathrm{syst}}_{n,m}(w)}[\widehat{\varphi}_{m+1}] = \mu_w(\varphi)$. -/
theorem integral_resampledMean_systematicResampleKernel (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (φ : Fin (n + 1) → ℝ) :
    ∫ a, resampledMean a φ ∂(systematicResampleKernel n m w) = simplexEval w φ := by
  simp_rw [resampledMean_def]
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hterm (k : Fin (m + 1)) :
      ∫ a, φ (a k) ∂(systematicResampleKernel n m w) =
        ∫ i, φ i ∂(stratifiedMarginalMeasure w k) := by
    rw [← map_eval_systematicResampleKernel w k,
      integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_countable φ).aestronglyMeasurable]
  simp_rw [hterm]; push_cast; exact average_integral_stratifiedMarginalMeasure m w φ

private lemma systematic_coord_eq_iff (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (j : Fin (n + 1)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (k : Fin (m + 1)) :
    simplexInvCDF w (((k.val : ℝ) + u) / (m + 1 : ℝ)) = j ↔
      (m + 1 : ℝ) * simplexPrevCumSum w j ≤ (k.val : ℝ) + u ∧
        (k.val : ℝ) + u < (m + 1 : ℝ) * simplexCumSum w j := by
  have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
  have hkm : (k.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have huIco : ((k.val : ℝ) + u) / (m + 1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.1, hk0]) hm.le, (div_lt_one hm).mpr (by linarith [hu.2, hkm])⟩
  rw [simplexInvCDF_eq_iff w huIco j, le_div_iff₀ hm, div_lt_iff₀ hm, mul_comm _ (m + 1 : ℝ),
    mul_comm _ (m + 1 : ℝ)]

private lemma systematic_offspringCount_eq_card_Ico (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (j : Fin (n + 1)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let a := (m + 1 : ℝ) * simplexPrevCumSum w j
    let b := (m + 1 : ℝ) * simplexCumSum w j
    let A := Nat.floor a
    let B := Nat.floor b
    offspringCount (fun k : Fin (m + 1) ↦ simplexInvCDF w (((k.val : ℝ) + u) / (m + 1 : ℝ))) j =
      (Finset.Ico (if a - (A : ℝ) ≤ u then A else A + 1)
        (if u < b - (B : ℝ) then B + 1 else B)).card := by
  intro a b A B
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) (simplexPrevCumSum_nonneg w j)
  have hb0 : 0 ≤ b := mul_nonneg (by positivity) (simplexCumSum_nonneg w j)
  have hb_le : b ≤ (m + 1 : ℝ) := by
    have := mul_le_mul_of_nonneg_left (simplexCumSum_le_one w j) (by positivity : (0 : ℝ) ≤ m + 1)
    simpa only [mul_one] using this
  have hA_le : (A : ℝ) ≤ a := Nat.floor_le ha0
  have ha_lt : a < (A : ℝ) + 1 := Nat.lt_floor_add_one a
  have hB_le : (B : ℝ) ≤ b := Nat.floor_le hb0
  have hb_lt : b < (B : ℝ) + 1 := Nat.lt_floor_add_one b
  have hlow (k : ℕ) : a ≤ (k : ℝ) + u ↔ (if a - (A : ℝ) ≤ u then A else A + 1) ≤ k := by
    rcases lt_trichotomy k A with hkA | rfl | hkA
    · have hk_le : (k : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast hkA
      exact ⟨fun h ↦ absurd h (by linarith [hu.2]), fun h ↦ by split_ifs at h <;> omega⟩
    · by_cases hau : a - (A : ℝ) ≤ u <;> [simp [hau]; simp [hau]] <;> linarith
    · have hk_ge : (A : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkA
      exact ⟨fun _ ↦ by split_ifs <;> omega, fun _ ↦ by linarith [hu.1]⟩
  have hhigh (k : ℕ) : (k : ℝ) + u < b ↔ k < (if u < b - (B : ℝ) then B + 1 else B) := by
    rcases lt_trichotomy k B with hkB | rfl | hkB
    · have hk_le : (k : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hkB
      exact ⟨fun _ ↦ by split_ifs <;> omega, fun _ ↦ by linarith [hu.2]⟩
    · by_cases hub : u < b - (B : ℝ) <;> [simp [hub]; simp [hub]] <;> linarith
    · have hk_ge : (B : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkB
      exact ⟨fun h ↦ absurd h (by linarith [hu.1]), fun h ↦ by split_ifs at h <;> omega⟩
  rw [offspringCount_def]
  refine Finset.card_bij (fun k _ ↦ k.val) ?_ (fun _ _ _ _ heq ↦ Fin.ext heq) ?_
  · intro k hk
    have hcond := (systematic_coord_eq_iff w j hu k).mp (Finset.mem_filter.mp hk).2
    exact Finset.mem_Ico.mpr ⟨(hlow k.val).mp hcond.1, (hhigh k.val).mp hcond.2⟩
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hk_lt_real : (k : ℝ) < (m + 1 : ℝ) := by linarith [hu.1, hb_le, (hhigh k).mpr hk2]
    have hk_lt : k < m + 1 := by exact_mod_cast hk_lt_real
    refine ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact (systematic_coord_eq_iff w j hu ⟨k, hk_lt⟩).mpr ⟨(hlow k).mpr hk1, (hhigh k).mpr hk2⟩

private lemma systematic_offspringCount_mem_floor_pair (w : StdSimplex ℝ≥0 (Fin (n + 1)))
    (j : Fin (n + 1)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    let x := (m + 1 : ℝ) * (w.weights j : ℝ)
    let c := offspringCount
      (fun k : Fin (m + 1) ↦ simplexInvCDF w (((k.val : ℝ) + u) / (m + 1 : ℝ))) j
    c = Nat.floor x ∨ c = Nat.floor x + 1 := by
  intro x c
  let a := (m + 1 : ℝ) * simplexPrevCumSum w j
  let b := (m + 1 : ℝ) * simplexCumSum w j
  let A := Nat.floor a
  let B := Nat.floor b
  let α := a - (A : ℝ)
  let β := b - (B : ℝ)
  have ha0 : 0 ≤ a := mul_nonneg (by positivity) (simplexPrevCumSum_nonneg w j)
  have hb0 : 0 ≤ b := mul_nonneg (by positivity) (simplexCumSum_nonneg w j)
  have hab : a ≤ b :=
    mul_le_mul_of_nonneg_left (simplexPrevCumSum_le_simplexCumSum w j) (by positivity)
  have hAB : A ≤ B := Nat.floor_mono hab
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le ha0)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one a)
  have hβ0 : 0 ≤ β := sub_nonneg.mpr (Nat.floor_le hb0)
  have hβ1 : β < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one b)
  have hx_eq : x = b - a := by
    simp only [x, a, b]; rw [← mul_sub, simplexCumSum_sub_simplexPrevCumSum]
  have hc_eq : c = (if u < β then B + 1 else B) - (if α ≤ u then A else A + 1) := by
    change offspringCount _ j = _
    rw [systematic_offspringCount_eq_card_Ico w j hu, Nat.card_Ico]
  rw [hc_eq]
  by_cases hαβ : α ≤ β
  · have hfloor_x : Nat.floor x = B - A := by
      have hba : x = (β - α) + ((B - A : ℕ) : ℝ) := by
        rw [Nat.cast_sub hAB, hx_eq]; simp only [α, β]; ring
      rw [hba, Nat.floor_add_natCast (by linarith), Nat.floor_eq_zero.mpr (by linarith), zero_add]
    rw [hfloor_x]
    by_cases hub : u < β <;> by_cases hau : α ≤ u
    · right; simp only [hub, ↓reduceIte, hau]; omega
    · left; simp only [hub, ↓reduceIte, hau]; omega
    · left; simp only [hub, ↓reduceIte, hau]
    · exfalso; linarith
  · have hβα : β < α := lt_of_not_ge hαβ
    have hAB_lt : A < B := by
      rcases eq_or_lt_of_le hAB with h | h
      · exfalso; simp only [α, β, h] at hβα; linarith [hab]
      · exact h
    have hfloor_x : Nat.floor x = B - A - 1 := by
      have hba : x = (1 + β - α) + ((B - A - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.sub_pos_of_lt hAB_lt), Nat.cast_sub hAB, Nat.cast_one, hx_eq]
        simp only [α, β]; ring
      rw [hba, Nat.floor_add_natCast (by linarith), Nat.floor_eq_zero.mpr (by linarith), zero_add]
    rw [hfloor_x]
    by_cases hub : u < β <;> by_cases hau : α ≤ u
    · exfalso; linarith
    · right; simp only [hub, ↓reduceIte, hau]; omega
    · right; simp only [hub, ↓reduceIte, hau]; omega
    · left; simp only [hub, ↓reduceIte, hau]; omega

private lemma measurable_systematicSlice (w : StdSimplex ℝ≥0 (Fin (n + 1))) :
    Measurable fun u (k : Fin (m + 1)) ↦ simplexInvCDF w (((k.val : ℝ) + u) / (m + 1 : ℝ)) :=
  measurable_pi_iff.mpr fun _ ↦ (measurable_simplexInvCDF w).comp
    ((measurable_const.add measurable_id).div_const _)

/-- Unit count discrepancy under systematic resampling:
$|C_j(a) - (m + 1) w_j| \le 1$ almost surely. -/
theorem ae_abs_offspringCount_sub_le_one_systematicResampleKernel
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) (j : Fin (n + 1)) :
    ∀ᵐ a ∂(systematicResampleKernel n m w),
      |(offspringCount a j : ℝ) - (m + 1 : ℝ) * (w.weights j : ℝ)| ≤ 1 := by
  rw [systematicResampleKernel_apply,
    ae_map_iff (measurable_systematicSlice w).aemeasurable (Set.toFinite _).measurableSet]
  filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
  let x := (m + 1 : ℝ) * (w.weights j : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) (w.weights j).coe_nonneg
  have hfl_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
  have hlt_fl : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  rcases systematic_offspringCount_mem_floor_pair (m := m) w j hu with hc | hc
  · rw [hc]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [hc]; push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact marginal count variance under systematic resampling:
$\mathrm{Var}_{R^{\mathrm{syst}}_{n,m}(w)}(C_j) = \{ (m+1)w_j \} (1 - \{ (m+1)w_j \})$. -/
theorem variance_offspringCount_systematicResampleKernel_eq_fract
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) (j : Fin (n + 1)) :
    variance (fun a ↦ (offspringCount a j : ℝ)) (systematicResampleKernel n m w) =
      Int.fract ((m + 1 : ℝ) * (w.weights j : ℝ)) *
        (1 - Int.fract ((m + 1 : ℝ) * (w.weights j : ℝ))) := by
  let x := (m + 1 : ℝ) * (w.weights j : ℝ)
  let K := Nat.floor x
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) (w.weights j).coe_nonneg
  have hK_floor : ⌊x⌋ = (K : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le hx0, by exact_mod_cast Nat.lt_floor_add_one x⟩
  have hfract : Int.fract x = x - (K : ℝ) := by rw [Int.fract, hK_floor, Int.cast_natCast]
  let Y : (Fin (m + 1) → Fin (n + 1)) → ℝ := fun a ↦ (offspringCount a j : ℝ) - (K : ℝ)
  have hmean_c : ∫ a, (offspringCount a j : ℝ) ∂(systematicResampleKernel n m w) = x := by
    let φ : Fin (n + 1) → ℝ := fun i ↦ if i = j then 1 else 0
    have hoff_eq : (fun a : Fin (m + 1) → Fin (n + 1) ↦ (offspringCount a j : ℝ)) =
        fun a ↦ (m + 1 : ℝ) * resampledMean a φ := by
      ext a; rw [resampledMean_eq_sum_offspringCount]
      rw [show ∑ i : Fin (n + 1), (offspringCount a i : ℝ) * φ i =
        (offspringCount a j : ℝ) by simp [φ]]
      push_cast
      have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hoff_eq, integral_const_mul, integral_resampledMean_systematicResampleKernel,
      show simplexEval w φ = (w.weights j : ℝ) by simp [simplexEval_def, φ]]
  have hmeanY : ∫ a, Y a ∂(systematicResampleKernel n m w) = Int.fract x := by
    simp only [Y]
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul, hmean_c, hfract]
  have hae_sq : (fun a ↦ Y a ^ 2) =ᵐ[systematicResampleKernel n m w] Y := by
    have hae_u : ∀ᵐ a ∂(systematicResampleKernel n m w),
        (offspringCount a j : ℝ) = (K : ℝ) ∨ (offspringCount a j : ℝ) = (K : ℝ) + 1 := by
      rw [systematicResampleKernel_apply,
        ae_map_iff (measurable_systematicSlice w).aemeasurable (Set.toFinite _).measurableSet]
      filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
      rcases systematic_offspringCount_mem_floor_pair (m := m) w j hu with hc | hc
      · left; exact congrArg Nat.cast hc
      · right; rw [hc]; push_cast; rfl
    filter_upwards [hae_u] with a ha; rcases ha with ha | ha <;> simp [Y, ha]
  rw [← variance_sub_const (measurable_of_countable _).aestronglyMeasurable (K : ℝ),
    variance_eq_sub (memLp_two_of_finite _ Y)]
  simp only [Pi.pow_apply]; rw [integral_congr_ae hae_sq, hmeanY]; ring

private lemma fract_mul_one_sub_fract_le_binomial {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Int.fract ((N : ℝ) * p) * (1 - Int.fract ((N : ℝ) * p)) ≤ (N : ℝ) * p * (1 - p) := by
  let x := (N : ℝ) * p
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) hp0
  by_cases h1 : x ≤ 1
  · rcases eq_or_lt_of_le h1 with hx1 | hx1
    · have hfr : Int.fract x = 0 := by rw [hx1]; simp
      rw [hfr, zero_mul]; exact mul_nonneg hx0 (sub_nonneg.mpr hp1)
    · rw [Int.fract_eq_self.mpr ⟨hx0, hx1⟩]; refine mul_le_mul_of_nonneg_left (by nlinarith) hx0
  · by_cases h2 : (N : ℝ) * (1 - p) ≤ 1
    · by_cases hp_eq1 : p = 1
      · simp [hp_eq1]
      · have hp_lt1 : p < 1 := lt_of_le_of_ne hp1 hp_eq1
        have hy_pos : 0 < (N : ℝ) * (1 - p) := mul_pos (by positivity) (sub_pos.mpr hp_lt1)
        rcases eq_or_lt_of_le h2 with hy1 | hy1
        · have hxN : x = ((N - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hN, Nat.cast_one]; linarith
          rw [show Int.fract x = 0 by rw [hxN, Int.fract_natCast], zero_mul]
          exact mul_nonneg hx0 (sub_nonneg.mpr hp1)
        · have hfr : Int.fract x = 1 - (N : ℝ) * (1 - p) := by
            have hx_eq : x = ((N - 1 : ℕ) : ℝ) + (1 - (N : ℝ) * (1 - p)) := by
              rw [Nat.cast_sub hN, Nat.cast_one]; ring
            rw [hx_eq, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
          rw [hfr, show 1 - (1 - (N : ℝ) * (1 - p)) = (N : ℝ) * (1 - p) by ring]
          exact (mul_le_mul_of_nonneg_right (by nlinarith : 1 - (N : ℝ) * (1 - p) ≤ p)
            hy_pos.le).trans_eq (by ring)
    · have hx_gt : 1 < x := lt_of_not_ge h1
      have hy_gt : 1 < (N : ℝ) * (1 - p) := lt_of_not_ge h2
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
        have hlt : (2 : ℝ) < (N : ℝ) := by linarith
        exact_mod_cast (by exact_mod_cast hlt : 2 < N).le
      have hquad : Int.fract x * (1 - Int.fract x) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (Int.fract x - 1 / 2)]
      have hprod : 0 < (x - 1) * ((N : ℝ) * (1 - p) - 1) :=
        mul_pos (sub_pos.mpr hx_gt) (sub_pos.mpr hy_gt)
      have hexp : (N : ℝ) - 1 < (N : ℝ) * ((N : ℝ) * p * (1 - p)) := by nlinarith
      nlinarith

/-- Marginal count variance dominance of systematic over multinomial resampling:
$\mathrm{Var}_{R^{\mathrm{syst}}_{n,m}(w)}(C_j) \le
\mathrm{Var}_{R^{\mathrm{mult}}_{n,m}(w)}(C_j) = (m + 1) w_j (1 - w_j)$. -/
theorem variance_offspringCount_systematicResampleKernel_le_multinomial
    (w : StdSimplex ℝ≥0 (Fin (n + 1))) (j : Fin (n + 1)) :
    variance (fun a ↦ (offspringCount a j : ℝ)) (systematicResampleKernel n m w) ≤
      variance (fun a ↦ (offspringCount a j : ℝ)) (multinomialResampleKernel n m w) := by
  rw [variance_offspringCount_systematicResampleKernel_eq_fract,
    variance_offspringCount_multinomialResampleKernel]
  have hw0 : (0 : ℝ) ≤ (w.weights j : ℝ) := (w.weights j).coe_nonneg
  have hw1 : (w.weights j : ℝ) ≤ 1 := by exact_mod_cast w.weights_apply_le_one j
  simpa [Nat.cast_add, Nat.cast_one] using
    fract_mul_one_sub_fract_le_binomial (N := m + 1) (Nat.succ_pos m) hw0 hw1

/-- Explicit counterexample showing failure of universal variance dominance for unshuffled
systematic resampling: on `Fin 4` with weights $(1/8, 3/8, 1/8, 3/8)$ and alternating test
function $(1, -1, 1, -1)$, systematic variance is $1/4 > 3/16$ (multinomial variance). -/
theorem systematicResampleKernel_var_gt_multinomial_example :
    ∃ (w : StdSimplex ℝ≥0 (Fin 4)) (φ : Fin 4 → ℝ),
      (w.weights 0 : ℝ) = 1 / 8 ∧ (w.weights 1 : ℝ) = 3 / 8 ∧
      (w.weights 2 : ℝ) = 1 / 8 ∧ (w.weights 3 : ℝ) = 3 / 8 ∧
      φ = ![1, -1, 1, -1] ∧
      simplexEval w φ = -(1 / 2 : ℝ) ∧
      variance (fun a ↦ resampledMean a φ) (multinomialResampleKernel 3 3 w) = 3 / 16 ∧
      variance (fun a ↦ resampledMean a φ) (systematicResampleKernel 3 3 w) = 1 / 4 ∧
      variance (fun a ↦ resampledMean a φ) (multinomialResampleKernel 3 3 w) <
        variance (fun a ↦ resampledMean a φ) (systematicResampleKernel 3 3 w) := by
  let wf : Fin 4 → ℝ≥0 := ![1 / 8, 3 / 8, 1 / 8, 3 / 8]
  let w : StdSimplex ℝ≥0 (Fin 4) :=
    { weights := Finsupp.equivFunOnFinite.symm wf
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_four, wf,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num }
  let φ : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hw0 : (w.weights 0 : ℝ) = 1 / 8 := by simp [w, wf]
  have hw1 : (w.weights 1 : ℝ) = 3 / 8 := by simp [w, wf]
  have hw2 : (w.weights 2 : ℝ) = 1 / 8 := by simp [w, wf]
  have hw3 : (w.weights 3 : ℝ) = 3 / 8 := by simp [w, wf]
  have heval : simplexEval w φ = -(1 / 2 : ℝ) := by
    rw [simplexEval_def, Fin.sum_univ_four, hw0, hw1, hw2, hw3]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hmult :
      variance (fun a ↦ resampledMean a φ) (multinomialResampleKernel 3 3 w) = 3 / 16 := by
    rw [variance_resampledMean_multinomialResampleKernel, variance_eq_sub (memLp_two_of_finite _ φ)]
    simp only [Pi.pow_apply, integral_categoricalMeasure_eq_simplexEval]
    have heval2 : simplexEval w (fun i ↦ φ i ^ 2) = 1 := by
      rw [simplexEval_def, Fin.sum_univ_four, hw0, hw1, hw2, hw3]
      simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [heval2, heval]; norm_num
  have hsyst :
      variance (fun a ↦ resampledMean a φ) (systematicResampleKernel 3 3 w) = 1 / 4 := by
    rw [variance_eq_integral (measurable_resampledMean φ).aemeasurable,
      integral_resampledMean_systematicResampleKernel, systematicResampleKernel_apply,
      integral_map (by fun_prop) (measurable_of_countable _).aestronglyMeasurable]
    have hcs0 : simplexCumSum w 0 = 1 / 8 := by rw [simplexCumSum_zero, hw0]
    have hcs1 : simplexCumSum w 1 = 1 / 2 := by
      rw [simplexCumSum_def, show Finset.Iic (1 : Fin 4) = {0, 1} by decide,
        Finset.sum_pair (by decide), hw0, hw1]; norm_num
    have hcs2 : simplexCumSum w 2 = 5 / 8 := by
      rw [simplexCumSum_def, show Finset.Iic (2 : Fin 4) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), hw0, hw1, hw2]; norm_num
    have hcs3 : simplexCumSum w 3 = 1 := by simpa using simplexCumSum_last w
    have hae : ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1,
        (resampledMean (fun k : Fin 4 ↦ simplexInvCDF w (((k.val : ℝ) + u) / ((3 : ℕ) + 1 : ℝ)))
          φ - simplexEval w φ) ^ 2 = (1 / 4 : ℝ) := by
      filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
      have hmem (k : Fin 4) : ((k.val : ℝ) + u) / ((3 : ℕ) + 1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        fin_cases k <;> exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hcdf {k j : Fin 4} (hlo : simplexPrevCumSum w j ≤ ((k.val : ℝ) + u) / ((3 : ℕ) + 1 : ℝ))
          (hhi : ((k.val : ℝ) + u) / ((3 : ℕ) + 1 : ℝ) < simplexCumSum w j) :
          simplexInvCDF w (((k.val : ℝ) + u) / ((3 : ℕ) + 1 : ℝ)) = j :=
        (simplexInvCDF_eq_iff w (hmem k) j).mpr ⟨hlo, hhi⟩
      have hp1 : simplexPrevCumSum w 1 = 1 / 8 := by linarith [simplexPrevCumSum_add_weight w 1]
      have hp2 : simplexPrevCumSum w 2 = 1 / 2 := by linarith [simplexPrevCumSum_add_weight w 2]
      have hp3 : simplexPrevCumSum w 3 = 5 / 8 := by linarith [simplexPrevCumSum_add_weight w 3]
      by_cases hu_half : u < 1 / 2
      · rw [resampledMean_def, Fin.sum_univ_four,
          hcdf (k := 0) (j := 0) (by simp; linarith [hu.1]) (by simp [hcs0]; linarith),
          hcdf (k := 1) (j := 1) (by simp [hp1]; linarith [hu.1]) (by simp [hcs1]; linarith),
          hcdf (k := 2) (j := 2) (by simp [hp2]; linarith [hu.1]) (by simp [hcs2]; linarith),
          hcdf (k := 3) (j := 3) (by simp [hp3]; linarith [hu.1]) (by simp [hcs3]; linarith),
          heval]
        simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
      · have hge : 1 / 2 ≤ u := le_of_not_gt hu_half
        rw [resampledMean_def, Fin.sum_univ_four,
          hcdf (k := 0) (j := 1) (by simp [hp1]; linarith) (by simp [hcs1]; linarith [hu.2]),
          hcdf (k := 1) (j := 1) (by simp [hp1]; linarith) (by simp [hcs1]; linarith [hu.2]),
          hcdf (k := 2) (j := 3) (by simp [hp3]; linarith) (by simp [hcs3]; linarith [hu.2]),
          hcdf (k := 3) (j := 3) (by simp [hp3]; linarith) (by simp [hcs3]; linarith [hu.2]),
          heval]
        simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  exact ⟨w, φ, hw0, hw1, hw2, hw3, rfl, heval, hmult, hsyst, by rw [hmult, hsyst]; norm_num⟩

/-- Uniform probability simplex point on `Fin (2 * k + 2)`. -/
noncomputable def uniformEvenSimplex (k : ℕ) : StdSimplex ℝ≥0 (Fin (2 * k + 2)) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ ((2 * k + 2 : ℕ) : ℝ≥0)⁻¹
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- Definitional weight formula for `uniformEvenSimplex`. -/
@[simp]
lemma uniformEvenSimplex_weights (k : ℕ) (j : Fin (2 * k + 2)) :
    ((uniformEvenSimplex k).weights j : ℝ) = ((2 * k + 2 : ℕ) : ℝ)⁻¹ := by
  simp [uniformEvenSimplex]

private lemma simplexCumSum_uniformEvenSimplex (k : ℕ) (i : Fin (2 * k + 2)) :
    simplexCumSum (uniformEvenSimplex k) i = ((i.val + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ) := by
  rw [simplexCumSum_def]; simp_rw [uniformEvenSimplex_weights]
  rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, div_eq_mul_inv]

private lemma simplexPrevCumSum_uniformEvenSimplex (k : ℕ) (i : Fin (2 * k + 2)) :
    simplexPrevCumSum (uniformEvenSimplex k) i = (i.val : ℝ) / ((2 * k + 2 : ℕ) : ℝ) := by
  rw [simplexPrevCumSum_def]; simp_rw [uniformEvenSimplex_weights]
  rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, div_eq_mul_inv]

/-- Explicit counterexample family showing failure of $L^2$-consistency for systematic resampling:
for every $k \in \mathbb{N}$, on `Fin (2 * k + 2)` with uniform weights and alternating test
function $\varphi(j) = (-1)^j$, the target mean is $0$ while the systematic resampling MSE at
population size $k + 1$ equals $1$. -/
theorem systematicResampleKernel_alternating_mse_eq_one (k : ℕ) :
    let w := uniformEvenSimplex k
    let φ : Fin (2 * k + 2) → ℝ := fun j ↦ if j.val % 2 = 0 then 1 else -1
    simplexEval w φ = 0 ∧ supNorm φ = 1 ∧
      ∫ a, (resampledMean a φ - simplexEval w φ) ^ 2 ∂(systematicResampleKernel (2 * k + 1) k w) =
        1 := by
  intro w φ
  have heval : simplexEval w φ = 0 := by
    dsimp only [w]; rw [simplexEval_def]; simp_rw [uniformEvenSimplex_weights]
    rw [← Finset.mul_sum]
    have hsum0 : ∑ j : Fin (2 * k + 2), φ j = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j % 2 = 0 then (1 : ℝ) else -1)]
      clear w φ
      induction k with
      | zero => simp [Finset.sum_range_succ]
      | succ k ih =>
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
        simp [show (2 * k + 2) % 2 = 0 by omega, show (2 * k + 2 + 1) % 2 = 1 by omega]
    rw [hsum0, mul_zero]
  have hsup : supNorm φ = 1 := le_antisymm
    (supNorm_le_of_forall_abs_le fun j ↦ by by_cases hj : j.val % 2 = 0 <;> simp [φ, hj])
    (by simpa [φ] using abs_le_supNorm (bddAbove_abs_finite φ) (0 : Fin (2 * k + 2)))
  have hmse :
      ∫ a, (resampledMean a φ - simplexEval w φ) ^ 2 ∂(systematicResampleKernel (2 * k + 1) k w) =
        1 := by
    rw [systematicResampleKernel_apply,
      integral_map (by fun_prop) (measurable_of_countable _).aestronglyMeasurable]
    have hae : ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1,
        (resampledMean (fun r : Fin (k + 1) ↦ simplexInvCDF w (((r.val : ℝ) + u) / (k + 1 : ℝ)))
          φ - simplexEval w φ) ^ 2 = (1 : ℝ) := by
      filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
      have hM : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hmem (r : Fin (k + 1)) : ((r.val : ℝ) + u) / (k + 1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hu.1, (Nat.cast_nonneg r.val : (0 : ℝ) ≤ _)]) hk1.le,
          (div_lt_one hk1).mpr (by
            have hr : (r.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp r.isLt
            linarith [hu.2])⟩
      have hrew (r : Fin (k + 1)) :
          ((r.val : ℝ) + u) / (k + 1 : ℝ) =
            (2 * (r.val : ℝ) + 2 * u) / ((2 * k + 2 : ℕ) : ℝ) := by
        field_simp [hM.ne', hk1.ne']; push_cast; ring
      by_cases hu_half : u < 1 / 2
      · have hcoord (r : Fin (k + 1)) :
            φ (simplexInvCDF w (((r.val : ℝ) + u) / (k + 1 : ℝ))) = 1 := by
          let idx : Fin (2 * k + 2) := ⟨2 * r.val, by omega⟩
          have hidx : simplexInvCDF w (((r.val : ℝ) + u) / (k + 1 : ℝ)) = idx := by
            rw [simplexInvCDF_eq_iff w (hmem r) idx,
              simplexPrevCumSum_uniformEvenSimplex, simplexCumSum_uniformEvenSimplex, hrew]
            exact ⟨div_le_div_of_nonneg_right (by simp [idx]; linarith [hu.1]) hM.le,
              div_lt_div_of_pos_right (by simp [idx]; linarith) hM⟩
          rw [hidx]; simp [φ, show idx.val % 2 = 0 by simp [idx]]
        rw [heval, sub_zero, resampledMean_def, Finset.sum_congr rfl (fun r _ ↦ hcoord r),
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_pow]
      · have hge : 1 / 2 ≤ u := le_of_not_gt hu_half
        have hcoord (r : Fin (k + 1)) :
            φ (simplexInvCDF w (((r.val : ℝ) + u) / (k + 1 : ℝ))) = -1 := by
          let idx : Fin (2 * k + 2) := ⟨2 * r.val + 1, by omega⟩
          have hidx : simplexInvCDF w (((r.val : ℝ) + u) / (k + 1 : ℝ)) = idx := by
            rw [simplexInvCDF_eq_iff w (hmem r) idx,
              simplexPrevCumSum_uniformEvenSimplex, simplexCumSum_uniformEvenSimplex, hrew]
            exact ⟨div_le_div_of_nonneg_right (by simp [idx]; linarith) hM.le,
              div_lt_div_of_pos_right (by simp [idx]; linarith [hu.2]) hM⟩
          rw [hidx]; simp [φ, show idx.val % 2 = 1 by dsimp [idx]; omega]
        rw [heval, sub_zero, resampledMean_def, Finset.sum_congr rfl (fun r _ ↦ hcoord r),
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_neg_one, mul_neg,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), neg_one_sq]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  exact ⟨heval, hsup, hmse⟩

/-- Unshuffled systematic resampling admits no uniform $L^2$-consistency constant $C$ across all
$(n, m)$. -/
theorem not_exists_uniform_consistent_systematic :
    ¬ ∃ C : ℝ, ∀ n m : ℕ, IsConsistentResamplingKernel (systematicResampleKernel n m) C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  obtain ⟨_, hsup, hmse⟩ := systematicResampleKernel_alternating_mse_eq_one k
  have hbound := (hC (2 * k + 1) k).2.2.2 (uniformEvenSimplex k)
    (fun j ↦ if j.val % 2 = 0 then 1 else -1)
  rw [hmse, hsup, one_pow, mul_one] at hbound
  have hdiv : C / (k + 1 : ℝ) < 1 :=
    (div_lt_one (by positivity : (0 : ℝ) < k + 1)).mpr (by linarith)
  linarith

end SystematicResampling

end PaperLib.ProbabilityTheory
