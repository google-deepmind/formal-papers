/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.SetBernoulli.RiordanWarnke

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Weighted Janson–Riordan–Warnke Lower-Tail Inequalities

This module extends `PaperLib.Probability.Combinatorics.SetBernoulli.RiordanWarnke` and
`PaperLib.Probability.Combinatorics.SetBernoulli.Janson` from unweighted counts to real-weighted
sums $X_w(S) = \sum_{i \in s} w_i \mathbf{1}_{B_i \subseteq S}$ under `setBer(u, p)` over arbitrary
index types $\iota$ and $\alpha$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Weighted count, mean, and correlation sums**: `ProbabilityTheory.weightedJansonCount`,
   `ProbabilityTheory.weightedJansonMean`, `ProbabilityTheory.weightedJansonDelta`, and
   `ProbabilityTheory.weightedJansonDeltaBar`, with empty, zero-weight, unit-weight, homogeneity,
   positivity, monotonicity, measurability, integrability, expectation, power-sum, and
   diagonal-decomposition APIs.
2. **Weighted Laplace transform and lower-tail inequalities**: centered and uncentered Laplace
   bounds for $w_i \ge 0$ and $t \ge 0$, plus additive and multiplicative lower-tail bounds both for
   $\overline{\Delta}_w > 0$ and for any upper bound $\overline{\Delta}_w \le D$ ($D > 0$).
3. **Witnesses and sharpness**: `[Nontrivial]` heterogeneous-weight witness on `Fin 3` at $p = 1/2$,
   and `[Nontrivial]` negative-weight counterexamples on `Bool` refuting both bounds without
   $w_i \ge 0$ (even when $X_w \ge 0$ holds pointwise).

## Main definitions

* `ProbabilityTheory.weightedJansonCount`: weighted occurrence count
  $X_w(S) = \sum_{i \in s} w_i \mathbf{1}_{B_i \subseteq S}$.
* `ProbabilityTheory.weightedJansonMean`: expected weighted count
  $\mu_w = \sum_{i \in s} w_i \mathbb{P}_{u, p}(B_i \subseteq S)$.
* `ProbabilityTheory.weightedJansonDelta`: off-diagonal correlation sum
  $\Delta_w = \sum_{i \in s} \sum_{j \in s,\, j \ne i,\, B_i \cap B_j \ne \emptyset}
  w_i w_j \mathbb{P}_{u, p}(B_i \cup B_j \subseteq S)$.
* `ProbabilityTheory.weightedJansonDeltaBar`: full correlation sum including diagonal pairs
  $\overline{\Delta}_w = \sum_{i \in s} \sum_{j \in s,\, B_i \cap B_j \ne \emptyset}
  w_i w_j \mathbb{P}_{u, p}(B_i \cup B_j \subseteq S)$.

## Main results

* `ProbabilityTheory.integrable_weightedJansonCount_setBernoulli`,
  `ProbabilityTheory.integral_weightedJansonCount_setBernoulli`,
  `ProbabilityTheory.weightedJansonDeltaBar_eq_diag_add_weightedJansonDelta`,
  `ProbabilityTheory.weightedJansonDeltaBar_le_diag_add_weightedJansonDelta`: integrability,
  expectation, and diagonal correlation decompositions.
* `ProbabilityTheory.integrable_exp_neg_mul_weightedJansonCount_setBernoulli`,
  `ProbabilityTheory.integrable_exp_neg_mul_weightedJansonCount_sub_setBernoulli`,
  `ProbabilityTheory.integral_exp_neg_mul_weightedJansonCount_le`,
  `ProbabilityTheory.integral_exp_neg_mul_weightedJansonCount_sub_le`: weighted exponential
  integrability and uncentered/centered Laplace transform upper bounds for $w_i \ge 0$ and
  $t \ge 0$.
* `ProbabilityTheory.weightedJanson_lower_tail_le_of_le`,
  `ProbabilityTheory.weightedJanson_lower_tail_le`,
  `ProbabilityTheory.weightedJanson_lower_tail_one_sub_mul_le_of_le`,
  `ProbabilityTheory.weightedJanson_lower_tail_one_sub_mul_le`: additive and multiplicative weighted
  Janson–Riordan–Warnke lower-tail inequalities.
* `ProbabilityTheory.exists_nontrivial_weightedJanson_lower_tail_witness`,
  `ProbabilityTheory.exists_negative_weight_weightedJanson_counterexample`,
  `ProbabilityTheory.exists_nonneg_count_negative_weight_laplace_counterexample`: heterogeneous
  positive witness and negative-weight sharpness counterexamples.

## References

* S. Janson, *Poisson approximation for large deviations*, Random Structures & Algorithms **1**
  (1990), no. 2, 221–229, doi:10.1002/rsa.3240010209.
* S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, Wiley, 2000,
  doi:10.1002/9781118032718.
* S. Janson, *Large deviations for sums of partly dependent random variables*, Random Structures &
  Algorithms **24** (2004), no. 3, 234–248, doi:10.1002/rsa.20008.
* O. Riordan and L. Warnke, *The Janson inequalities for general up-sets*, Random Structures &
  Algorithms **46** (2015; first online 2013), no. 2, 391–395, doi:10.1002/rsa.20506.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* Simon Griffiths, Christoph Koch, Matheus Secco, *Deviation probabilities for arithmetic
  progressions and irregular discrete structures*, arXiv:2012.09280 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset

/-! ### 1. Weighted occurrence count, mean, and correlation sums -/

section WeightedJansonParameters

variable {ι α : Type*}

/-- Weighted occurrence count $X_w(S) = \sum_{i \in s} w_i \mathbf{1}_{B_i \subseteq S}$ of a
finite indexed family $(B_i)_{i \in s}$ of finite subsets of $\iota$ with real weights $w$. -/
@[expose] noncomputable def weightedJansonCount (s : Finset α) (w : α → ℝ) (B : α → Finset ι)
    (S : Set ι) : ℝ := ∑ i ∈ s, w i * subsetIndicator (B i) S

/-- Definitional expansion of `weightedJansonCount`. -/
theorem weightedJansonCount_def (s : Finset α) (w : α → ℝ) (B : α → Finset ι) (S : Set ι) :
    weightedJansonCount s w B S = ∑ i ∈ s, w i * subsetIndicator (B i) S := rfl

/-- For the empty index finset, `weightedJansonCount ∅ w B S = 0`. -/
@[simp, grind =] theorem weightedJansonCount_empty (w : α → ℝ) (B : α → Finset ι) (S : Set ι) :
    weightedJansonCount (∅ : Finset α) w B S = 0 := by simp [weightedJansonCount_def]

/-- For zero weights, `weightedJansonCount s 0 B S = 0`. -/
@[simp] theorem weightedJansonCount_zero_weight (s : Finset α) (B : α → Finset ι) (S : Set ι) :
    weightedJansonCount s 0 B S = 0 := by simp [weightedJansonCount_def]

/-- For unit weights `fun _ ↦ 1`, `weightedJansonCount` reduces to `jansonCount`. -/
@[simp] theorem weightedJansonCount_const_one (s : Finset α) (B : α → Finset ι) (S : Set ι) :
    weightedJansonCount s (fun _ ↦ 1) B S = jansonCount s B S := by
  simp [weightedJansonCount_def, jansonCount_def]

/-- Scaling the weight function by $c \in \mathbb{R}$ scales `weightedJansonCount` by $c$. -/
theorem weightedJansonCount_const_mul (c : ℝ) (s : Finset α) (w : α → ℝ) (B : α → Finset ι)
    (S : Set ι) :
    weightedJansonCount s (fun i ↦ c * w i) B S = c * weightedJansonCount s w B S := by
  simp only [weightedJansonCount_def, Finset.mul_sum, mul_assoc]

/-- `weightedJansonCount` depends on $w$ only through its values on $s$. -/
theorem weightedJansonCount_congr {s : Finset α} {w₁ w₂ : α → ℝ} (hw : ∀ i ∈ s, w₁ i = w₂ i)
    (B : α → Finset ι) (S : Set ι) :
    weightedJansonCount s w₁ B S = weightedJansonCount s w₂ B S :=
  Finset.sum_congr rfl fun i hi ↦ by rw [hw i hi]

/-- When all weights on $s$ are nonnegative, `weightedJansonCount s w B S` is nonnegative. -/
theorem weightedJansonCount_nonneg {s : Finset α} {w : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (B : α → Finset ι) (S : Set ι) : 0 ≤ weightedJansonCount s w B S :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (subsetIndicator_nonneg (B i) S)

/-- When all weights on $s$ are nonnegative, `weightedJansonCount s w B` is monotone in $S$. -/
theorem weightedJansonCount_mono_set {s : Finset α} {w : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (B : α → Finset ι) : Monotone (weightedJansonCount s w B) :=
  fun _ _ hS ↦ Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (subsetIndicator_mono (B i) hS) (hw i hi)

/-- `weightedJansonCount s w B` is measurable on `Set ι` for any real weights $w$. -/
@[fun_prop]
theorem measurable_weightedJansonCount (s : Finset α) (w : α → ℝ) (B : α → Finset ι) :
    Measurable (weightedJansonCount s w B) :=
  Finset.measurable_sum s fun i _ ↦ (measurable_subsetIndicator (B i)).const_mul (w i)

private lemma norm_weightedJansonCount_le (s : Finset α) (w : α → ℝ) (B : α → Finset ι)
    (S : Set ι) : ‖weightedJansonCount s w B S‖ ≤ ∑ i ∈ s, |w i| := by
  rw [weightedJansonCount_def]
  refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (subsetIndicator_nonneg (B i) S)]
  exact mul_le_of_le_one_right (abs_nonneg (w i)) (subsetIndicator_le_one (B i) S)

/-- `weightedJansonCount s w B` is integrable under `setBer(u, p)` for any real weights $w$. -/
theorem integrable_weightedJansonCount_setBernoulli (u : Set ι) (p : unitInterval)
    (s : Finset α) (w : α → ℝ) (B : α → Finset ι) :
    Integrable (weightedJansonCount s w B) setBer(u, p) :=
  Integrable.of_bound (measurable_weightedJansonCount s w B).aestronglyMeasurable
    (∑ i ∈ s, |w i|) (Filter.Eventually.of_forall (norm_weightedJansonCount_le s w B))

private lemma integrable_subsetIndicator_setBernoulli (u : Set ι) (p : unitInterval)
    (A : Finset ι) : Integrable (subsetIndicator A) setBer(u, p) := by
  rw [subsetIndicator_eq_indicator, integrable_indicator_iff (measurableSet_subset_finset A)]
  exact integrableOn_const (hs := measure_ne_top _ _)

/-- Expected weighted count $\mu_w = \sum_{i \in s} w_i \mathbb{P}_{u, p}(B_i \subseteq S)$ under
`setBer(u, p)`. -/
@[expose] noncomputable def weightedJansonMean (u : Set ι) (p : unitInterval) (s : Finset α)
    (w : α → ℝ) (B : α → Finset ι) : ℝ :=
  ∑ i ∈ s, w i * (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}

/-- Definitional expansion of `weightedJansonMean`. -/
theorem weightedJansonMean_def (u : Set ι) (p : unitInterval) (s : Finset α) (w : α → ℝ)
    (B : α → Finset ι) : weightedJansonMean u p s w B =
      ∑ i ∈ s, w i * (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S} := rfl

/-- For the empty index finset, `weightedJansonMean u p ∅ w B = 0`. -/
@[simp, grind =] theorem weightedJansonMean_empty (u : Set ι) (p : unitInterval) (w : α → ℝ)
    (B : α → Finset ι) : weightedJansonMean u p (∅ : Finset α) w B = 0 := by
  simp [weightedJansonMean_def]

/-- For zero weights, `weightedJansonMean u p s 0 B = 0`. -/
@[simp] theorem weightedJansonMean_zero_weight (u : Set ι) (p : unitInterval) (s : Finset α)
    (B : α → Finset ι) : weightedJansonMean u p s 0 B = 0 := by simp [weightedJansonMean_def]

/-- For unit weights `fun _ ↦ 1`, `weightedJansonMean` reduces to `jansonMean`. -/
@[simp] theorem weightedJansonMean_const_one (u : Set ι) (p : unitInterval) (s : Finset α)
    (B : α → Finset ι) : weightedJansonMean u p s (fun _ ↦ 1) B = jansonMean u p s B := by
  simp [weightedJansonMean_def, jansonMean_def]

/-- Scaling the weight function by $c \in \mathbb{R}$ scales `weightedJansonMean` by $c$. -/
theorem weightedJansonMean_const_mul (c : ℝ) (u : Set ι) (p : unitInterval) (s : Finset α)
    (w : α → ℝ) (B : α → Finset ι) :
    weightedJansonMean u p s (fun i ↦ c * w i) B = c * weightedJansonMean u p s w B := by
  simp only [weightedJansonMean_def, Finset.mul_sum, mul_assoc]

/-- `weightedJansonMean` depends on $w$ only through its values on $s$. -/
theorem weightedJansonMean_congr (u : Set ι) (p : unitInterval) {s : Finset α} {w₁ w₂ : α → ℝ}
    (hw : ∀ i ∈ s, w₁ i = w₂ i) (B : α → Finset ι) :
    weightedJansonMean u p s w₁ B = weightedJansonMean u p s w₂ B :=
  Finset.sum_congr rfl fun i hi ↦ by rw [hw i hi]

/-- When all weights on $s$ are nonnegative, `weightedJansonMean u p s w B` is nonnegative. -/
theorem weightedJansonMean_nonneg (u : Set ι) (p : unitInterval) {s : Finset α} {w : α → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (B : α → Finset ι) : 0 ≤ weightedJansonMean u p s w B :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) measureReal_nonneg

/-- When every $B_i \subseteq u$, `weightedJansonMean` evaluates to
$\sum_{i \in s} w_i p^{|B_i|}$. -/
theorem weightedJansonMean_eq_sum_pow {u : Set ι} (p : unitInterval) {s : Finset α} (w : α → ℝ)
    {B : α → Finset ι} (hBu : ∀ i ∈ s, (B i : Set ι) ⊆ u) :
    weightedJansonMean u p s w B = ∑ i ∈ s, w i * (p : ℝ) ^ #(B i) :=
  Finset.sum_congr rfl fun i hi ↦ by rw [setBernoulli_real_subset_finset p (hBu i hi)]

/-- Under `setBer(u, p)`, the expectation of `weightedJansonCount` equals `weightedJansonMean`. -/
theorem integral_weightedJansonCount_setBernoulli (u : Set ι) (p : unitInterval) (s : Finset α)
    (w : α → ℝ) (B : α → Finset ι) :
    ∫ S, weightedJansonCount s w B S ∂setBer(u, p) = weightedJansonMean u p s w B := by
  have hint : ∀ i ∈ s, Integrable (fun S ↦ w i * subsetIndicator (B i) S) setBer(u, p) :=
    fun i _ ↦ (integrable_subsetIndicator_setBernoulli u p (B i)).const_mul (w i)
  simp_rw [weightedJansonCount_def, weightedJansonMean_def]
  rw [integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, subsetIndicator_eq_indicator,
    integral_indicator_one (measurableSet_subset_finset (B i))]

/-- Weighted ordered-pair off-diagonal correlation sum
$\Delta_w = \sum_{i \in s} \sum_{j \in s,\, j \ne i,\, B_i \cap B_j \ne \emptyset}
w_i w_j \mathbb{P}_{u, p}(B_i \cup B_j \subseteq S)$. -/
@[expose] noncomputable def weightedJansonDelta (u : Set ι) (p : unitInterval) (s : Finset α)
    (w : α → ℝ) (B : α → Finset ι) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s, if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
    w i * w j * (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S} else 0

/-- Definitional expansion of `weightedJansonDelta`. -/
theorem weightedJansonDelta_def (u : Set ι) (p : unitInterval) (s : Finset α) (w : α → ℝ)
    (B : α → Finset ι) : weightedJansonDelta u p s w B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s, if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
        w i * w j * (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S}
      else 0 := by classical rfl

/-- For the empty index finset, `weightedJansonDelta u p ∅ w B = 0`. -/
@[simp, grind =] theorem weightedJansonDelta_empty (u : Set ι) (p : unitInterval) (w : α → ℝ)
    (B : α → Finset ι) : weightedJansonDelta u p (∅ : Finset α) w B = 0 := by
  classical simp [weightedJansonDelta_def]

/-- For zero weights, `weightedJansonDelta u p s 0 B = 0`. -/
@[simp] theorem weightedJansonDelta_zero_weight (u : Set ι) (p : unitInterval) (s : Finset α)
    (B : α → Finset ι) : weightedJansonDelta u p s 0 B = 0 := by
  classical simp [weightedJansonDelta_def]

/-- For unit weights `fun _ ↦ 1`, `weightedJansonDelta` reduces to `jansonDelta`. -/
@[simp] theorem weightedJansonDelta_const_one (u : Set ι) (p : unitInterval) (s : Finset α)
    (B : α → Finset ι) : weightedJansonDelta u p s (fun _ ↦ 1) B = jansonDelta u p s B := by
  classical simp [weightedJansonDelta_def, jansonDelta_def]

/-- Scaling the weight function by $c \in \mathbb{R}$ scales `weightedJansonDelta` by $c^2$. -/
theorem weightedJansonDelta_const_mul (c : ℝ) (u : Set ι) (p : unitInterval) (s : Finset α)
    (w : α → ℝ) (B : α → Finset ι) :
    weightedJansonDelta u p s (fun i ↦ c * w i) B = c ^ 2 * weightedJansonDelta u p s w B := by
  classical
  rw [weightedJansonDelta_def, weightedJansonDelta_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- `weightedJansonDelta` depends on $w$ only through its values on $s$. -/
theorem weightedJansonDelta_congr (u : Set ι) (p : unitInterval) {s : Finset α} {w₁ w₂ : α → ℝ}
    (hw : ∀ i ∈ s, w₁ i = w₂ i) (B : α → Finset ι) :
    weightedJansonDelta u p s w₁ B = weightedJansonDelta u p s w₂ B := by
  classical
  rw [weightedJansonDelta_def, weightedJansonDelta_def]
  exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by rw [hw i hi, hw j hj]

/-- When all weights on $s$ are nonnegative, `weightedJansonDelta u p s w B` is nonnegative. -/
theorem weightedJansonDelta_nonneg (u : Set ι) (p : unitInterval) {s : Finset α} {w : α → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (B : α → Finset ι) : 0 ≤ weightedJansonDelta u p s w B := by
  classical
  rw [weightedJansonDelta_def]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) measureReal_nonneg
  · exact le_rfl

/-- When every $B_i \subseteq u$, `weightedJansonDelta` evaluates to a power sum in $p$. -/
theorem weightedJansonDelta_eq_sum_pow [DecidableEq ι] {u : Set ι} (p : unitInterval)
    {s : Finset α} (w : α → ℝ) {B : α → Finset ι} (hBu : ∀ i ∈ s, (B i : Set ι) ⊆ u) :
    weightedJansonDelta u p s w B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then w i * w j * (p : ℝ) ^ #(B i ∪ B j) else 0 := by
  classical
  rw [weightedJansonDelta_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs
  · rw [← Finset.coe_union, setBernoulli_real_subset_finset p (by
      rw [Finset.coe_union]; exact Set.union_subset (hBu i hi) (hBu j hj))]
  · rfl

/-- Weighted full ordered-pair correlation sum including diagonal pairs,
$\overline{\Delta}_w = \sum_{i \in s} \sum_{j \in s,\, B_i \cap B_j \ne \emptyset}
w_i w_j \mathbb{P}_{u, p}(B_i \cup B_j \subseteq S)$. -/
@[expose] noncomputable def weightedJansonDeltaBar (u : Set ι) (p : unitInterval) (s : Finset α)
    (w : α → ℝ) (B : α → Finset ι) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s, if ¬ Disjoint (B i) (B j) then
    w i * w j * (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S} else 0

/-- Definitional expansion of `weightedJansonDeltaBar`. -/
theorem weightedJansonDeltaBar_def (u : Set ι) (p : unitInterval) (s : Finset α) (w : α → ℝ)
    (B : α → Finset ι) : weightedJansonDeltaBar u p s w B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s, if ¬ Disjoint (B i) (B j) then
        w i * w j * (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S}
      else 0 := by classical rfl

/-- For the empty index finset, `weightedJansonDeltaBar u p ∅ w B = 0`. -/
@[simp, grind =] theorem weightedJansonDeltaBar_empty (u : Set ι) (p : unitInterval) (w : α → ℝ)
    (B : α → Finset ι) : weightedJansonDeltaBar u p (∅ : Finset α) w B = 0 := by
  classical simp [weightedJansonDeltaBar_def]

/-- For zero weights, `weightedJansonDeltaBar u p s 0 B = 0`. -/
@[simp] theorem weightedJansonDeltaBar_zero_weight (u : Set ι) (p : unitInterval) (s : Finset α)
    (B : α → Finset ι) : weightedJansonDeltaBar u p s 0 B = 0 := by
  classical simp [weightedJansonDeltaBar_def]

/-- For unit weights `fun _ ↦ 1`, `weightedJansonDeltaBar` reduces to `jansonDeltaBar`. -/
@[simp] theorem weightedJansonDeltaBar_const_one (u : Set ι) (p : unitInterval) (s : Finset α)
    (B : α → Finset ι) :
    weightedJansonDeltaBar u p s (fun _ ↦ 1) B = jansonDeltaBar u p s B := by
  classical simp [weightedJansonDeltaBar_def, jansonDeltaBar_def]

/-- Scaling the weight function by $c \in \mathbb{R}$ scales `weightedJansonDeltaBar` by $c^2$. -/
theorem weightedJansonDeltaBar_const_mul (c : ℝ) (u : Set ι) (p : unitInterval) (s : Finset α)
    (w : α → ℝ) (B : α → Finset ι) :
    weightedJansonDeltaBar u p s (fun i ↦ c * w i) B =
      c ^ 2 * weightedJansonDeltaBar u p s w B := by
  classical
  rw [weightedJansonDeltaBar_def, weightedJansonDeltaBar_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- `weightedJansonDeltaBar` depends on $w$ only through its values on $s$. -/
theorem weightedJansonDeltaBar_congr (u : Set ι) (p : unitInterval) {s : Finset α} {w₁ w₂ : α → ℝ}
    (hw : ∀ i ∈ s, w₁ i = w₂ i) (B : α → Finset ι) :
    weightedJansonDeltaBar u p s w₁ B = weightedJansonDeltaBar u p s w₂ B := by
  classical
  rw [weightedJansonDeltaBar_def, weightedJansonDeltaBar_def]
  exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by rw [hw i hi, hw j hj]

/-- When all weights on $s$ are nonnegative, `weightedJansonDeltaBar u p s w B` is nonnegative. -/
theorem weightedJansonDeltaBar_nonneg (u : Set ι) (p : unitInterval) {s : Finset α} {w : α → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (B : α → Finset ι) : 0 ≤ weightedJansonDeltaBar u p s w B := by
  classical
  rw [weightedJansonDeltaBar_def]
  refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) measureReal_nonneg

/-- When every $B_i \subseteq u$, `weightedJansonDeltaBar` evaluates to a power sum in $p$. -/
theorem weightedJansonDeltaBar_eq_sum_pow [DecidableEq ι] {u : Set ι} (p : unitInterval)
    {s : Finset α} (w : α → ℝ) {B : α → Finset ι} (hBu : ∀ i ∈ s, (B i : Set ι) ⊆ u) :
    weightedJansonDeltaBar u p s w B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if ¬ Disjoint (B i) (B j) then w i * w j * (p : ℝ) ^ #(B i ∪ B j) else 0 := by
  classical
  rw [weightedJansonDeltaBar_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs
  · rfl
  · rw [← Finset.coe_union, setBernoulli_real_subset_finset p (by
      rw [Finset.coe_union]; exact Set.union_subset (hBu i hi) (hBu j hj))]

/-- When every $B_i$ ($i \in s$) is nonempty, `weightedJansonDeltaBar` decomposes into the
squared-weight diagonal sum plus `weightedJansonDelta`:
$\overline{\Delta}_w = \sum_{i \in s} w_i^2 \mathbb{P}_{u, p}(B_i \subseteq S) + \Delta_w$. -/
theorem weightedJansonDeltaBar_eq_diag_add_weightedJansonDelta (u : Set ι) (p : unitInterval)
    {s : Finset α} (w : α → ℝ) {B : α → Finset ι} (hB : ∀ i ∈ s, (B i).Nonempty) :
    weightedJansonDeltaBar u p s w B =
      (∑ i ∈ s, w i ^ 2 * (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}) +
        weightedJansonDelta u p s w B := by
  classical
  rw [weightedJansonDeltaBar_def, weightedJansonDelta_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  have hnd : ¬ Disjoint (B i) (B i) := fun hdj ↦ (hB i hi).ne_empty (disjoint_self.mp hdj)
  simp only [hnd, not_false_eq_true, ↓reduceIte, Set.union_self, sq, ne_self_iff_false,
    false_and, zero_add]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])

/-- For any family $(B_i)_{i \in s}$ and arbitrary real weights $w$, $\overline{\Delta}_w \le
\sum_{i \in s} w_i^2 \mathbb{P}_{u, p}(B_i \subseteq S) + \Delta_w$. -/
theorem weightedJansonDeltaBar_le_diag_add_weightedJansonDelta (u : Set ι) (p : unitInterval)
    (s : Finset α) (w : α → ℝ) (B : α → Finset ι) :
    weightedJansonDeltaBar u p s w B ≤
      (∑ i ∈ s, w i ^ 2 * (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}) +
        weightedJansonDelta u p s w B := by
  classical
  rw [weightedJansonDeltaBar_def, weightedJansonDelta_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  simp only [ne_self_iff_false, false_and, ↓reduceIte, zero_add, Set.union_self]
  refine add_le_add ?_ (le_of_eq <| Finset.sum_congr rfl fun j hj ↦ by
    simp [(Finset.mem_erase.mp hj).1])
  split_ifs
  · exact mul_nonneg (sq_nonneg (w i)) measureReal_nonneg
  · exact le_of_eq (by ring)

/-- When all weights on $s_2$ are nonnegative and $s_1 \subseteq s_2$, `weightedJansonDeltaBar` is
monotone in the index finset. -/
theorem weightedJansonDeltaBar_mono_finset (u : Set ι) (p : unitInterval) {s₁ s₂ : Finset α}
    (hs : s₁ ⊆ s₂) {w : α → ℝ} (hw : ∀ i ∈ s₂, 0 ≤ w i) (B : α → Finset ι) :
    weightedJansonDeltaBar u p s₁ w B ≤ weightedJansonDeltaBar u p s₂ w B := by
  classical
  rw [weightedJansonDeltaBar_def, weightedJansonDeltaBar_def]
  have hterm : ∀ i ∈ s₂, ∀ j ∈ s₂, 0 ≤ if ¬ Disjoint (B i) (B j) then
      w i * w j * (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S} else 0 :=
    fun i hi j hj ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) measureReal_nonneg
  exact (Finset.sum_le_sum fun i hi ↦
    Finset.sum_le_sum_of_subset_of_nonneg hs fun j hj _ ↦ hterm i (hs hi) j hj).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs fun i hi _ ↦
      Finset.sum_nonneg fun j hj ↦ hterm i hi j hj)

end WeightedJansonParameters

/-! ### 2. Weighted Laplace transform bounds and lower-tail deviation inequalities -/

section WeightedRiordanWarnkeLowerTail

/-- For any real weights $w$ and $t \in \mathbb{R}$, `S ↦ Real.exp (-t * weightedJansonCount ...)`
is integrable under `setBer(u, p)`. -/
theorem integrable_exp_neg_mul_weightedJansonCount_setBernoulli {ι α : Type*}
    (u : Set ι) (p : unitInterval) (s : Finset α) (w : α → ℝ) (B : α → Finset ι) (t : ℝ) :
    Integrable (fun S ↦ Real.exp (-t * weightedJansonCount s w B S)) setBer(u, p) := by
  refine Integrable.of_bound
    (((measurable_weightedJansonCount s w B).const_mul (-t)).exp).aestronglyMeasurable
    (Real.exp (|t| * ∑ i ∈ s, |w i|)) (Filter.Eventually.of_forall fun S ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
    rw [abs_mul, abs_neg, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_weightedJansonCount_le s w B S) (abs_nonneg t)

/-- For any real weights $w$ and $t \in \mathbb{R}$, the centered exponential of
`weightedJansonCount` is integrable under `setBer(u, p)`. -/
theorem integrable_exp_neg_mul_weightedJansonCount_sub_setBernoulli {ι α : Type*}
    (u : Set ι) (p : unitInterval) (s : Finset α) (w : α → ℝ) (B : α → Finset ι) (t : ℝ) :
    Integrable
      (fun S ↦ Real.exp (-t * (weightedJansonCount s w B S - weightedJansonMean u p s w B)))
      setBer(u, p) := by
  have heq : (fun S ↦
      Real.exp (-t * (weightedJansonCount s w B S - weightedJansonMean u p s w B))) =
      fun S ↦ Real.exp (t * weightedJansonMean u p s w B) *
        Real.exp (-t * weightedJansonCount s w B S) := by
    ext S; rw [← Real.exp_add]; congr 1; ring
  exact heq ▸ (integrable_exp_neg_mul_weightedJansonCount_setBernoulli u p s w B t).const_mul _

private lemma integral_subsetIndicator_mul_setBernoulli {ι : Type*} (u : Set ι) (p : unitInterval)
    (A : Finset ι) {f : Set ι → ℝ} (hf : Measurable f) :
    ∫ S, subsetIndicator A S * f S ∂setBer(u, p) =
      (setBer(u, p)).real {S : Set ι | (A : Set ι) ⊆ S} *
        ∫ S, f (S ∪ (A : Set ι)) ∂setBer(u, p) := by
  have hpt : ∀ S : Set ι,
      subsetIndicator A S * f S = subsetIndicator A S * f (S ∪ (A : Set ι)) := fun S ↦ by
    by_cases hAS : (A : Set ι) ⊆ S <;> [rw [Set.union_eq_left.mpr hAS]; simp [hAS]]
  have hind := indepFun_inter_setBernoulli u p (disjoint_compl_right (a := (A : Set ι)))
  have hcomp₁ : subsetIndicator A = (subsetIndicator A) ∘ (fun S : Set ι ↦ S ∩ (A : Set ι)) := by
    ext S; by_cases hAS : (A : Set ι) ⊆ S
    · rw [subsetIndicator_of_subset hAS, Function.comp_apply,
        subsetIndicator_of_subset (Set.subset_inter hAS Set.Subset.rfl)]
    · rw [subsetIndicator_of_not_subset hAS, Function.comp_apply,
        subsetIndicator_of_not_subset (fun h ↦ hAS (h.trans Set.inter_subset_left))]
  have hcomp₂ : (fun S : Set ι ↦ f (S ∪ (A : Set ι))) =
      (fun T : Set ι ↦ f (T ∪ (A : Set ι))) ∘ (fun S : Set ι ↦ S ∩ (A : Set ι)ᶜ) := by
    ext S; simp only [Function.comp_apply]; congr 1; ext x
    by_cases hx : x ∈ (A : Set ι) <;> simp [hx]
  have hind_fg : IndepFun (subsetIndicator A) (fun S : Set ι ↦ f (S ∪ (A : Set ι)))
      setBer(u, p) := by
    rw [hcomp₁, hcomp₂]
    exact hind.comp (measurable_subsetIndicator A) (hf.comp (measurable_id.union measurable_const))
  simp_rw [hpt]
  rw [hind_fg.integral_fun_mul_eq_mul_integral (measurable_subsetIndicator A).aestronglyMeasurable
      (hf.comp (measurable_id.union measurable_const)).aestronglyMeasurable,
    subsetIndicator_eq_indicator, integral_indicator_one (measurableSet_subset_finset A)]

private lemma weightedJanson_laplace_deriv_bound_finite {V α : Type*} [Finite V]
    (uV : Set V) (p : unitInterval) {s : Finset α} {w : α → ℝ} (B' : α → Finset V)
    (hw : ∀ i ∈ s, 0 ≤ w i) {t : ℝ} (ht : 0 ≤ t) :
    let X : Set V → ℝ := weightedJansonCount s w B'
    let ψ : ℝ := ∫ S, Real.exp (-t * X S) ∂setBer(uV, p)
    (weightedJansonMean uV p s w B' - t * weightedJansonDeltaBar uV p s w B') * ψ ≤
      ∫ S, X S * Real.exp (-t * X S) ∂setBer(uV, p) := by
  classical
  intro X ψ
  have hψ_nn : 0 ≤ ψ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  -- Step 1: Decompose the weighted exponential moment `∫ X e^{-t X}` via conditional expectation.
  have hrhs_split : ∫ S, X S * Real.exp (-t * X S) ∂setBer(uV, p) =
      ∑ i ∈ s, w i * ((setBer(uV, p)).real {S : Set V | (B' i : Set V) ⊆ S} *
        ∫ S, Real.exp (-t * X (S ∪ (B' i : Set V))) ∂setBer(uV, p)) := by
    have hsum_eq : (fun S : Set V ↦ X S * Real.exp (-t * X S)) =
        fun S ↦ ∑ i ∈ s, w i * (subsetIndicator (B' i) S * Real.exp (-t * X S)) := by
      ext S; simp only [X, weightedJansonCount_def, Finset.sum_mul, mul_assoc]
    rw [hsum_eq, integral_finsetSum s (fun _ _ ↦ Integrable.of_finite)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_subsetIndicator_mul_setBernoulli uV p (B' i)
      (((measurable_weightedJansonCount s w B').const_mul (-t)).exp)]
  -- Step 2: Express `(μ_w - t Δbar_w) ψ` in terms of the overlapping subsums `X₁ i`.
  let X₁ : α → Set V → ℝ := fun i S ↦
    ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)), w j * subsetIndicator (B' j) S
  have hX₁_meas : ∀ i : α, Measurable (X₁ i) := fun i ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_subsetIndicator (B' j)).const_mul (w j)
  have hμ_sub_eq : (weightedJansonMean uV p s w B' -
        t * weightedJansonDeltaBar uV p s w B') * ψ =
      ∑ i ∈ s, w i * ((setBer(uV, p)).real {S : Set V | (B' i : Set V) ⊆ S} *
        (ψ * (1 - t * ∫ S, X₁ i (S ∪ (B' i : Set V)) ∂setBer(uV, p)))) := by
    have hΔ_i : ∀ i ∈ s, w i * ((setBer(uV, p)).real {S : Set V | (B' i : Set V) ⊆ S} *
          ∫ S, X₁ i (S ∪ (B' i : Set V)) ∂setBer(uV, p)) =
        ∑ j ∈ s, if ¬ Disjoint (B' i) (B' j) then
          w i * w j * (setBer(uV, p)).real {S : Set V | (B' i : Set V) ∪ (B' j : Set V) ⊆ S}
        else 0 := fun i _ ↦ by
      rw [← integral_subsetIndicator_mul_setBernoulli uV p (B' i) (hX₁_meas i)]
      have hexp : (fun S : Set V ↦ subsetIndicator (B' i) S * X₁ i S) =
          fun S ↦ ∑ j ∈ s.filter (fun j ↦ ¬ Disjoint (B' i) (B' j)),
            w j * (subsetIndicator (B' i ∪ B' j) S * 1) := by
        ext S; simp only [X₁, Finset.mul_sum, mul_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : ((B' i ∪ B' j : Finset V) : Set V) ⊆ S
        · have hij' : (B' i : Set V) ∪ (B' j : Set V) ⊆ S := Finset.coe_union (B' i) (B' j) ▸ hij
          rw [subsetIndicator_of_subset (Set.subset_union_left.trans hij'),
            subsetIndicator_of_subset (Set.subset_union_right.trans hij'),
            subsetIndicator_of_subset hij]; ring
        · rw [subsetIndicator_of_not_subset hij, mul_zero]
          have hnot : ¬ ((B' i : Set V) ⊆ S ∧ (B' j : Set V) ⊆ S) := fun ⟨hi, hj⟩ ↦
            hij (Finset.coe_union (B' i) (B' j) ▸ Set.union_subset hi hj)
          by_cases hi : (B' i : Set V) ⊆ S
          · rw [subsetIndicator_of_not_subset (fun hj ↦ hnot ⟨hi, hj⟩)]; ring
          · rw [subsetIndicator_of_not_subset hi]; ring
      rw [hexp, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), Finset.mul_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rfl
      · rw [integral_const_mul,
          integral_subsetIndicator_mul_setBernoulli uV p (B' i ∪ B' j) measurable_const,
          integral_const, probReal_univ, smul_eq_mul, mul_one, Finset.coe_union]; ring
    calc (weightedJansonMean uV p s w B' - t * weightedJansonDeltaBar uV p s w B') * ψ
        = ∑ i ∈ s, (w i * (setBer(uV, p)).real {S : Set V | (B' i : Set V) ⊆ S} * ψ -
            t * (w i * ((setBer(uV, p)).real {S : Set V | (B' i : Set V) ⊆ S} *
              ∫ S, X₁ i (S ∪ (B' i : Set V)) ∂setBer(uV, p))) * ψ) := by
          simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [weightedJansonMean_def, weightedJansonDeltaBar_def, Finset.sum_congr rfl hΔ_i]; ring
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by ring
  -- Step 3: Split `X = X₀ + X₁ i` and apply the antitone Harris–FKG inequality termwise.
  rw [hrhs_split, hμ_sub_eq]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg) (hw i hi)
  let X₀ : Set V → ℝ := fun S ↦
    ∑ j ∈ s.filter (fun j ↦ Disjoint (B' i) (B' j)), w j * subsetIndicator (B' j) S
  have hX_split : ∀ S : Set V, X S = X₀ S + X₁ i S := fun S ↦ by
    simp only [X, weightedJansonCount_def, X₀, X₁]
    exact (Finset.sum_filter_add_sum_filter_not s (fun j ↦ Disjoint (B' i) (B' j)) _).symm
  have hX₀_union : ∀ S : Set V, X₀ (S ∪ (B' i : Set V)) = X₀ S := fun S ↦
    Finset.sum_congr rfl fun j hj ↦ by
      have hdj := Finset.disjoint_coe.mpr (Finset.mem_filter.mp hj).2
      have hiff : (B' j : Set V) ⊆ S ∪ (B' i : Set V) ↔ (B' j : Set V) ⊆ S :=
        ⟨fun h x hx ↦ (h hx).resolve_right (Set.disjoint_right.mp hdj hx),
          fun h ↦ h.trans Set.subset_union_left⟩
      by_cases hjS : (B' j : Set V) ⊆ S
      · rw [subsetIndicator_of_subset (hiff.mpr hjS), subsetIndicator_of_subset hjS]
      · rw [subsetIndicator_of_not_subset (mt hiff.mp hjS), subsetIndicator_of_not_subset hjS]
  have hanti₀ : Antitone (fun S : Set V ↦ Real.exp (-t * X₀ S)) := fun S₁ S₂ hS ↦ by
    have hm : X₀ S₁ ≤ X₀ S₂ := Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (subsetIndicator_mono (B' j) hS) (hw j (Finset.mem_filter.mp hj).1)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hanti₁ : Antitone (fun S : Set V ↦ Real.exp (-t * X₁ i (S ∪ (B' i : Set V)))) :=
    fun S₁ S₂ hS ↦ by
      have hm : X₁ i (S₁ ∪ (B' i : Set V)) ≤ X₁ i (S₂ ∪ (B' i : Set V)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (subsetIndicator_mono (B' j) (Set.union_subset_union_left _ hS))
          (hw j (Finset.mem_filter.mp hj).1)
      exact Real.exp_le_exp.mpr (by nlinarith)
  let A : ℝ := ∫ S, Real.exp (-t * X₀ S) ∂setBer(uV, p)
  let Bfac : ℝ := ∫ S, Real.exp (-t * X₁ i (S ∪ (B' i : Set V))) ∂setBer(uV, p)
  let mi : ℝ := ∫ S, X₁ i (S ∪ (B' i : Set V)) ∂setBer(uV, p)
  have hψ_le_A : ψ ≤ A := integral_mono Integrable.of_finite Integrable.of_finite fun S ↦ by
    have hX₁_nn : 0 ≤ X₁ i S := Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hw j (Finset.mem_filter.mp hj).1) (subsetIndicator_nonneg (B' j) S)
    exact Real.exp_le_exp.mpr (by nlinarith [hX_split S])
  have hBfac_nn : 0 ≤ Bfac := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hlin_le_Bfac : 1 - t * mi ≤ Bfac := by
    have h1 : 1 - t * mi = ∫ S, (1 - t * X₁ i (S ∪ (B' i : Set V))) ∂setBer(uV, p) := by
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
        smul_eq_mul, mul_one, integral_const_mul]
    exact h1 ▸ integral_mono Integrable.of_finite Integrable.of_finite fun S ↦ by
      linarith [Real.add_one_le_exp (-t * X₁ i (S ∪ (B' i : Set V)))]
  have hprod_le : ψ * (1 - t * mi) ≤ A * Bfac := by
    by_cases hpos : 0 ≤ 1 - t * mi
    · exact mul_le_mul hψ_le_A hlin_le_Bfac hpos (hψ_nn.trans hψ_le_A)
    · exact (mul_nonpos_of_nonneg_of_nonpos hψ_nn (le_of_not_ge hpos)).trans
        (mul_nonneg (hψ_nn.trans hψ_le_A) hBfac_nn)
  have hfkg : A * Bfac ≤ ∫ S, Real.exp (-t * X (S ∪ (B' i : Set V))) ∂setBer(uV, p) := by
    have hfac : (fun S : Set V ↦ Real.exp (-t * X (S ∪ (B' i : Set V)))) =
        fun S ↦ Real.exp (-t * X₀ S) * Real.exp (-t * X₁ i (S ∪ (B' i : Set V))) := by
      ext S; rw [hX_split (S ∪ (B' i : Set V)), hX₀_union S, mul_add, Real.exp_add]
    exact hfac ▸ integral_mul_ge_setBernoulli_of_antitone uV p hanti₀ hanti₁
  exact hprod_le.trans hfkg

private lemma weightedJanson_laplace_finite_le {V α : Type*} [Finite V]
    (uV : Set V) (p : unitInterval) {s : Finset α} {w : α → ℝ} (B' : α → Finset V)
    (hw : ∀ i ∈ s, 0 ≤ w i) {t : ℝ} (ht : 0 ≤ t) :
    ∫ S, Real.exp (-t * weightedJansonCount s w B' S) ∂setBer(uV, p) ≤
      Real.exp (-t * weightedJansonMean uV p s w B' +
        t ^ 2 * weightedJansonDeltaBar uV p s w B' / 2) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let X : Set V → ℝ := weightedJansonCount s w B'
  let μ : ℝ := weightedJansonMean uV p s w B'
  let Δbar : ℝ := weightedJansonDeltaBar uV p s w B'
  let ψ : ℝ → ℝ := fun x ↦ ∫ S, Real.exp (-x * X S) ∂setBer(uV, p)
  let h : ℝ → ℝ := fun x ↦ μ * x - Δbar * x ^ 2 / 2
  let g : ℝ → ℝ := fun x ↦ ψ x * Real.exp (h x)
  have hψ_sum : ψ = fun x ↦ ∑ S : Set V, (setBer(uV, p)).real {S} * Real.exp (-x * X S) := by
    ext x; dsimp only [ψ]; rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ
      (- ∫ S, X S * Real.exp (-x * X S) ∂setBer(uV, p)) x := fun x ↦ by
    rw [hψ_sum, integral_fintype Integrable.of_finite]
    convert (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Set V))) fun S _ ↦
      ((by simpa using (hasDerivAt_id x).neg.mul_const (X S) :
        HasDerivAt (fun y : ℝ ↦ -y * X S) (-X S) x).exp.const_mul
          ((setBer(uV, p)).real {S}))) using 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (μ - x * Δbar) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ μ * y) μ x := by simpa using (hasDerivAt_id x).const_mul μ
    have h2 : HasDerivAt (fun y : ℝ ↦ Δbar * y ^ 2 / 2) (x * Δbar) x := by
      convert (((hasDerivAt_pow 2 x).const_mul Δbar).div_const 2) using 1; ring
    exact h1.sub h2
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (((μ - x * Δbar) * ψ x - ∫ S, X S * Real.exp (-x * X S) ∂setBer(uV, p)) *
        Real.exp (h x)) x := fun x ↦ by
    convert (hψ_deriv x).mul ((hh_deriv x).exp) using 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hg_deriv x).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    linarith [weightedJanson_laplace_deriv_bound_finite uV p B' hw hx.le]
  have hgt : g t ≤ 1 := (hg_anti Set.self_mem_Ici ht ht).trans_eq (by simp [g, ψ, h, probReal_univ])
  have hmul := mul_le_mul_of_nonneg_right hgt (Real.exp_pos (-t * μ + t ^ 2 * Δbar / 2)).le
  have hcancel : Real.exp (h t) * Real.exp (-t * μ + t ^ 2 * Δbar / 2) = 1 := by
    rw [← Real.exp_add, show h t + (-t * μ + t ^ 2 * Δbar / 2) = 0 by simp only [h]; ring,
      Real.exp_zero]
  dsimp only [g] at hmul; rwa [mul_assoc, hcancel, mul_one, one_mul] at hmul

/-- **Weighted Janson–Riordan–Warnke Laplace transform bound (uncentered)**: for any index types
$\iota$ and $\alpha$, region $u \subseteq \iota$, $p \in [0, 1]$, finite indexed family
$(B_i)_{i \in s}$ of finite subsets of $\iota$, nonnegative weights $w_i \ge 0$ ($i \in s$), and
all $t \ge 0$,
$\mathbb{E}_{u, p}[\exp(-t X_w)] \le \exp(-t \mu_w + t^2 \overline{\Delta}_w / 2)$. -/
theorem integral_exp_neg_mul_weightedJansonCount_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    {s : Finset α} {w : α → ℝ} (B : α → Finset ι) (hw : ∀ i ∈ s, 0 ≤ w i) {t : ℝ} (ht : 0 ≤ t) :
    ∫ S, Real.exp (-t * weightedJansonCount s w B S) ∂setBer(u, p) ≤
      Real.exp (-t * weightedJansonMean u p s w B +
        t ^ 2 * weightedJansonDeltaBar u p s w B / 2) := by
  classical
  -- Step 1: Restrict to the finite support `V = ⋃ i ∈ s, B i` via injective preimage pullback.
  let V := {x : ι // x ∈ s.biUnion B}
  have : Finite V := (s.biUnion B).finite_toSet.to_subtype
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  let uV : Set V := Subtype.val ⁻¹' u
  have hmap :=
    map_preimage_setBernoulli_of_injective (Subtype.val_injective (p := (· ∈ s.biUnion B))) u p
  have hsub_iff : ∀ i ∈ s, ∀ S : Set ι,
      (B' i : Set V) ⊆ Subtype.val ⁻¹' S ↔ (B i : Set ι) ⊆ S := fun i hi S ↦ by
    simp only [B', Finset.coe_preimage, Set.subset_def, Set.mem_preimage]
    exact ⟨fun h x hx ↦ h ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩ hx, fun h v hv ↦ h v.val hv⟩
  have hdisj_iff : ∀ i ∈ s, ∀ j ∈ s, Disjoint (B' i) (B' j) ↔ Disjoint (B i) (B j) :=
    fun i hi _ _ ↦ by
      simp only [B', Finset.disjoint_left, Finset.mem_preimage]
      exact ⟨fun h x hxi hxj ↦ h (a := ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩⟩) hxi hxj,
        fun h _ hxi hxj ↦ h hxi hxj⟩
  -- Step 2: Transfer `weightedJansonCount`, `weightedJansonMean`, and `weightedJansonDeltaBar`
  -- to `V`.
  have hcount_pre : ∀ S : Set ι,
      weightedJansonCount s w B' (Subtype.val ⁻¹' S) = weightedJansonCount s w B S := fun S ↦ by
    simp only [weightedJansonCount_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hBi : (B i : Set ι) ⊆ S
    · rw [subsetIndicator_of_subset ((hsub_iff i hi S).mpr hBi), subsetIndicator_of_subset hBi]
    · rw [subsetIndicator_of_not_subset (mt (hsub_iff i hi S).mp hBi),
        subsetIndicator_of_not_subset hBi]
  have hint_eq : ∫ S, Real.exp (-t * weightedJansonCount s w B S) ∂setBer(u, p) =
      ∫ T, Real.exp (-t * weightedJansonCount s w B' T) ∂setBer(uV, p) := by
    have hfm : Measurable (fun T : Set V ↦ Real.exp (-t * weightedJansonCount s w B' T)) :=
      ((measurable_weightedJansonCount s w B').const_mul (-t)).exp
    rw [show setBer(uV, p) = setBer(u, p).map (Set.preimage Subtype.val) from hmap.symm,
      integral_map (measurable_preimage_set Subtype.val).aemeasurable hfm.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun S ↦ by dsimp only; rw [hcount_pre S])
  have hreal_pre : ∀ E : Set (Set V), MeasurableSet E →
      (setBer(uV, p)).real E =
        (setBer(u, p)).real (Set.preimage Subtype.val ⁻¹' E) := fun E hmE ↦ by
    rw [show setBer(uV, p) = setBer(u, p).map (Set.preimage Subtype.val) from hmap.symm,
      measureReal_def, Measure.map_apply (measurable_preimage_set Subtype.val) hmE,
      ← measureReal_def]
  have hμ_eq : weightedJansonMean u p s w B = weightedJansonMean uV p s w B' := by
    simp only [weightedJansonMean_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hreal_pre _ (measurableSet_subset_finset (B' i))]; congr 2; ext S
    exact (hsub_iff i hi S).symm
  have hΔ_eq : weightedJansonDeltaBar u p s w B = weightedJansonDeltaBar uV p s w B' := by
    rw [weightedJansonDeltaBar_def, weightedJansonDeltaBar_def]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hdj : Disjoint (B i) (B j)
    · simp [hdj, (hdisj_iff i hi j hj).mpr hdj]
    · have hdj' : ¬ Disjoint (B' i) (B' j) := mt (hdisj_iff i hi j hj).mp hdj
      rw [ite_eq_left hdj, ite_eq_left hdj', ← Finset.coe_union (B' i) (B' j),
        hreal_pre _ (measurableSet_subset_finset (B' i ∪ B' j))]
      congr 2; ext S
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.coe_union, Set.union_subset_iff]
      exact and_congr (hsub_iff i hi S).symm (hsub_iff j hj S).symm
  -- Step 3: Conclude by applying the finite-type Laplace bound on `V`.
  rw [hint_eq, hμ_eq, hΔ_eq]
  exact weightedJanson_laplace_finite_le uV p B' hw ht

/-- **Weighted Janson–Riordan–Warnke Laplace transform bound (centered)**: when $w_i \ge 0$ on $s$
and $t \ge 0$, $\mathbb{E}_{u, p}[\exp(-t (X_w - \mu_w))] \le \exp(t^2 \overline{\Delta}_w / 2)$. -/
theorem integral_exp_neg_mul_weightedJansonCount_sub_le {ι α : Type*} (u : Set ι)
    (p : unitInterval) {s : Finset α} {w : α → ℝ} (B : α → Finset ι)
    (hw : ∀ i ∈ s, 0 ≤ w i) {t : ℝ} (ht : 0 ≤ t) :
    ∫ S, Real.exp (-t * (weightedJansonCount s w B S - weightedJansonMean u p s w B))
        ∂setBer(u, p) ≤
      Real.exp (t ^ 2 * weightedJansonDeltaBar u p s w B / 2) := by
  have heq : (fun S : Set ι ↦
      Real.exp (-t * (weightedJansonCount s w B S - weightedJansonMean u p s w B))) =
      fun S ↦ Real.exp (t * weightedJansonMean u p s w B) *
        Real.exp (-t * weightedJansonCount s w B S) := by
    ext S; rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul]
  calc Real.exp (t * weightedJansonMean u p s w B) *
          ∫ S, Real.exp (-t * weightedJansonCount s w B S) ∂setBer(u, p)
      ≤ Real.exp (t * weightedJansonMean u p s w B) *
          Real.exp (-t * weightedJansonMean u p s w B +
            t ^ 2 * weightedJansonDeltaBar u p s w B / 2) :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_mul_weightedJansonCount_le u p B hw ht)
          (Real.exp_pos _).le
    _ = Real.exp (t ^ 2 * weightedJansonDeltaBar u p s w B / 2) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **Weighted Janson–Riordan–Warnke lower-tail inequality with upper-bounded
$\overline{\Delta}_w$**: if $w_i \ge 0$ for all $i \in s$, $a \ge 0$, $D > 0$, and
$\overline{\Delta}_w \le D$ (valid even when $\overline{\Delta}_w = 0$), then
$\mathbb{P}_{u, p}(X_w \le \mu_w - a) \le \exp(-a^2 / (2 D))$. -/
theorem weightedJanson_lower_tail_le_of_le {ι α : Type*} {u : Set ι} {p : unitInterval}
    {s : Finset α} {w : α → ℝ} {B : α → Finset ι}
    (hw : ∀ i ∈ s, 0 ≤ w i) {a : ℝ} (ha : 0 ≤ a) {D : ℝ} (hD : 0 < D)
    (hΔ : weightedJansonDeltaBar u p s w B ≤ D) :
    (setBer(u, p)).real {S : Set ι |
      weightedJansonCount s w B S ≤ weightedJansonMean u p s w B - a} ≤
      Real.exp (-a ^ 2 / (2 * D)) := by
  set μ := weightedJansonMean u p s w B
  set Δbar := weightedJansonDeltaBar u p s w B
  set t := a / D
  have ht : 0 ≤ t := div_nonneg ha hD.le
  let E : Set (Set ι) := {S : Set ι | weightedJansonCount s w B S ≤ μ - a}
  let f : Set ι → ℝ := fun S ↦ Real.exp (-t * (weightedJansonCount s w B S - μ))
  have hmE : MeasurableSet E :=
    measurableSet_le (measurable_weightedJansonCount s w B) measurable_const
  have hf_int : Integrable f setBer(u, p) :=
    integrable_exp_neg_mul_weightedJansonCount_sub_setBernoulli u p s w B t
  have hmarkov : Real.exp (t * a) * (setBer(u, p)).real E ≤ ∫ S, f S ∂setBer(u, p) := by
    have h1 : Real.exp (t * a) * (setBer(u, p)).real E ≤ ∫ S in E, f S ∂setBer(u, p) := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hf_int.integrableOn hmE fun S hS ↦ ?_
      exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred_eq.mp hS])
    exact h1.trans <| setIntegral_le_integral hf_int
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hΔ_exp : Real.exp (t ^ 2 * Δbar / 2) ≤ Real.exp (t ^ 2 * D / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  have hbound : Real.exp (t * a) * (setBer(u, p)).real E ≤ Real.exp (t ^ 2 * D / 2) :=
    hmarkov.trans ((integral_exp_neg_mul_weightedJansonCount_sub_le u p B hw ht).trans hΔ_exp)
  have hdiv := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-(t * a))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hdiv
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp only [t]; field_simp [hD.ne']; ring

/-- **Weighted Janson–Riordan–Warnke lower-tail deviation inequality (additive form)**: whenever
$w_i \ge 0$ for all $i \in s$, $a \ge 0$, and $\overline{\Delta}_w > 0$,
$\mathbb{P}_{u, p}(X_w \le \mu_w - a) \le \exp(-a^2 / (2 \overline{\Delta}_w))$. -/
theorem weightedJanson_lower_tail_le {ι α : Type*} {u : Set ι} {p : unitInterval}
    {s : Finset α} {w : α → ℝ} {B : α → Finset ι}
    (hw : ∀ i ∈ s, 0 ≤ w i) {a : ℝ} (ha : 0 ≤ a) (hΔ : 0 < weightedJansonDeltaBar u p s w B) :
    (setBer(u, p)).real {S : Set ι |
      weightedJansonCount s w B S ≤ weightedJansonMean u p s w B - a} ≤
      Real.exp (-a ^ 2 / (2 * weightedJansonDeltaBar u p s w B)) :=
  weightedJanson_lower_tail_le_of_le hw ha hΔ le_rfl

/-- **Weighted Janson–Riordan–Warnke multiplicative lower-tail inequality with upper-bounded
$\overline{\Delta}_w$**: if $w_i \ge 0$ for all $i \in s$, $\gamma \ge 0$, $D > 0$, and
$\overline{\Delta}_w \le D$, then
$\mathbb{P}_{u, p}(X_w \le (1 - \gamma)\mu_w) \le \exp(-(\gamma \mu_w)^2 / (2 D))$. -/
theorem weightedJanson_lower_tail_one_sub_mul_le_of_le {ι α : Type*} {u : Set ι}
    {p : unitInterval} {s : Finset α} {w : α → ℝ} {B : α → Finset ι}
    (hw : ∀ i ∈ s, 0 ≤ w i) {γ : ℝ} (hγ : 0 ≤ γ) {D : ℝ} (hD : 0 < D)
    (hΔ : weightedJansonDeltaBar u p s w B ≤ D) :
    (setBer(u, p)).real {S : Set ι |
      weightedJansonCount s w B S ≤ (1 - γ) * weightedJansonMean u p s w B} ≤
      Real.exp (-(γ * weightedJansonMean u p s w B) ^ 2 / (2 * D)) := by
  have hset : {S : Set ι |
      weightedJansonCount s w B S ≤ (1 - γ) * weightedJansonMean u p s w B} =
      {S : Set ι | weightedJansonCount s w B S ≤
        weightedJansonMean u p s w B - γ * weightedJansonMean u p s w B} := by
    ext S; simp only [Set.mem_ofPred_eq]; ring_nf
  exact hset ▸ weightedJanson_lower_tail_le_of_le hw
    (mul_nonneg hγ (weightedJansonMean_nonneg u p hw B)) hD hΔ

/-- **Weighted Janson–Riordan–Warnke lower-tail deviation inequality (multiplicative form)**:
whenever $w_i \ge 0$ for all $i \in s$, $\gamma \ge 0$, and $\overline{\Delta}_w > 0$,
$\mathbb{P}_{u, p}(X_w \le (1 - \gamma)\mu_w) \le
\exp(-(\gamma \mu_w)^2 / (2 \overline{\Delta}_w))$. -/
theorem weightedJanson_lower_tail_one_sub_mul_le {ι α : Type*} {u : Set ι} {p : unitInterval}
    {s : Finset α} {w : α → ℝ} {B : α → Finset ι}
    (hw : ∀ i ∈ s, 0 ≤ w i) {γ : ℝ} (hγ : 0 ≤ γ) (hΔ : 0 < weightedJansonDeltaBar u p s w B) :
    (setBer(u, p)).real {S : Set ι |
      weightedJansonCount s w B S ≤ (1 - γ) * weightedJansonMean u p s w B} ≤
      Real.exp (-(γ * weightedJansonMean u p s w B) ^ 2 /
        (2 * weightedJansonDeltaBar u p s w B)) :=
  weightedJanson_lower_tail_one_sub_mul_le_of_le hw hγ hΔ le_rfl

end WeightedRiordanWarnkeLowerTail

/-! ### 3. Nontrivial witnesses and negative-weight sharpness counterexamples -/

section WitnessesAndSharpness

/-- Concrete `[Nontrivial]` heterogeneous-weight positive witness for
`weightedJanson_lower_tail_le` on `Fin 3` at $p = 1/2$: for $B_0 = \{0, 1\}$ with weight $w_0 = 1$,
$B_1 = \{1, 2\}$ with weight $w_1 = 2$, and $a = 3/4$, one has $w_0 \ne w_1$, $\mu_w = 3/4$,
$\Delta_w = 1/2$, $\overline{\Delta}_w = 7/4 > 0$, $\mathbb{P}_{u, p}(X_w \le \mu_w - a) = 5/8$,
and $\exp(-a^2 / (2 \overline{\Delta}_w)) = e^{-9/56} < 1$. -/
theorem exists_nontrivial_weightedJanson_lower_tail_witness :
    ∃ (p : unitInterval) (w : Fin 2 → ℝ) (B : Fin 2 → Finset (Fin 3)) (a : ℝ),
      (∀ i, 0 < w i) ∧ w 0 ≠ w 1 ∧ 0 < a ∧
      weightedJansonMean (Set.univ : Set (Fin 3)) p Finset.univ w B = 3 / 4 ∧
      weightedJansonDelta (Set.univ : Set (Fin 3)) p Finset.univ w B = 1 / 2 ∧
      weightedJansonDeltaBar (Set.univ : Set (Fin 3)) p Finset.univ w B = 7 / 4 ∧
      (setBer((Set.univ : Set (Fin 3)), p)).real
          {S : Set (Fin 3) | weightedJansonCount Finset.univ w B S ≤
            weightedJansonMean (Set.univ : Set (Fin 3)) p Finset.univ w B - a} = 5 / 8 ∧
      Real.exp (-a ^ 2 /
        (2 * weightedJansonDeltaBar (Set.univ : Set (Fin 3)) p Finset.univ w B)) < 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let w : Fin 2 → ℝ := ![1, 2]
  let B : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
  have hB0_card : #(B 0) = 2 := by decide
  have hB1_card : #(B 1) = 2 := by decide
  have hB01_card : #(B 0 ∪ B 1) = 3 := by decide
  have hnd : ∀ i j : Fin 2, ¬ Disjoint (B i) (B j) := by decide
  have hu : ∀ i j : Fin 2, #(B i ∪ B j) = if i = j then 2 else 3 := by decide
  have hw_pos : ∀ i : Fin 2, 0 < w i := by intro i; fin_cases i <;> norm_num [w]
  have hμ : weightedJansonMean (Set.univ : Set (Fin 3)) half Finset.univ w B = 3 / 4 := by
    rw [weightedJansonMean_eq_sum_pow half w (fun _ _ ↦ Set.subset_univ _), Fin.sum_univ_two,
      hB0_card, hB1_card]; norm_num [w, half]
  have hΔ : weightedJansonDelta (Set.univ : Set (Fin 3)) half Finset.univ w B = 1 / 2 := by
    rw [weightedJansonDelta_eq_sum_pow half w (fun _ _ ↦ Set.subset_univ _)]
    classical
    simp only [hnd, not_false_eq_true, and_true, hu, Fin.sum_univ_two]; norm_num [w, half]
  have hΔbar : weightedJansonDeltaBar (Set.univ : Set (Fin 3)) half Finset.univ w B = 7 / 4 := by
    rw [weightedJansonDeltaBar_eq_sum_pow half w (fun _ _ ↦ Set.subset_univ _)]
    classical
    simp only [hnd, not_false_eq_true, ↓reduceIte, hu, Fin.sum_univ_two]; norm_num [w, half]
  refine ⟨half, w, B, 3 / 4, hw_pos, by norm_num [w], by norm_num, hμ, hΔ, hΔbar, ?_, ?_⟩
  · let E0 : Set (Set (Fin 3)) := {S | (B 0 : Set (Fin 3)) ⊆ S}
    let E1 : Set (Set (Fin 3)) := {S | (B 1 : Set (Fin 3)) ⊆ S}
    have hset : {S : Set (Fin 3) | weightedJansonCount Finset.univ w B S ≤
          weightedJansonMean (Set.univ : Set (Fin 3)) half Finset.univ w B - 3 / 4} =
        (E0 ∪ E1)ᶜ := by
      rw [hμ]; ext S
      simp only [Set.mem_ofPred_eq, sub_self, weightedJansonCount_def, Fin.sum_univ_two,
        Set.mem_compl_iff, Set.mem_union, E0, E1, not_or]
      by_cases h0 : (B 0 : Set (Fin 3)) ⊆ S <;> by_cases h1 : (B 1 : Set (Fin 3)) ⊆ S <;>
        simp [h0, h1, w]; norm_num
    have hE01 : E0 ∩ E1 = {S | ((B 0 ∪ B 1 : Finset (Fin 3)) : Set (Fin 3)) ⊆ S} := by
      ext S; simp [E0, E1, Finset.coe_union]
    have hinc := measureReal_union_add_inter (μ := setBer((Set.univ : Set (Fin 3)), half))
      (s := E0) (measurableSet_subset_finset (B 1))
    have hp0 : (setBer((Set.univ : Set (Fin 3)), half)).real E0 = 1 / 4 := by
      rw [setBernoulli_real_subset_finset half (Set.subset_univ _), hB0_card]; norm_num [half]
    have hp1 : (setBer((Set.univ : Set (Fin 3)), half)).real E1 = 1 / 4 := by
      rw [setBernoulli_real_subset_finset half (Set.subset_univ _), hB1_card]; norm_num [half]
    have hp01 : (setBer((Set.univ : Set (Fin 3)), half)).real (E0 ∩ E1) = 1 / 8 := by
      rw [hE01, setBernoulli_real_subset_finset half (Set.subset_univ _), hB01_card]
      norm_num [half]
    rw [hset, probReal_compl_eq_one_sub
      ((measurableSet_subset_finset (B 0)).union (measurableSet_subset_finset (B 1)))]; linarith
  · rw [hΔbar, Real.exp_lt_one_iff]; norm_num

/-- **Negative-weight sharpness counterexample on `Bool`**: with negative weight $w = -1$ on
$s = \{\mathrm{true}\}$, $B(b) = \{b\}$, and $p = 1/8$, one has $\overline{\Delta}_w = 1/8 > 0$,
yet both `integral_exp_neg_mul_weightedJansonCount_le` (at $t = 6 \ge 0$) and
`weightedJanson_lower_tail_le` (at $a = 7/8 \ge 0$) strictly fail. -/
theorem exists_negative_weight_weightedJanson_counterexample :
    ∃ (p : unitInterval) (s : Finset Bool) (w : Bool → ℝ) (B : Bool → Finset Bool) (t a : ℝ),
      w = (fun _ ↦ -1) ∧ 0 ≤ t ∧ 0 ≤ a ∧
      0 < weightedJansonDeltaBar (Set.univ : Set Bool) p s w B ∧
      Real.exp (-t * weightedJansonMean (Set.univ : Set Bool) p s w B +
          t ^ 2 * weightedJansonDeltaBar (Set.univ : Set Bool) p s w B / 2) <
        ∫ S, Real.exp (-t * weightedJansonCount s w B S) ∂setBer((Set.univ : Set Bool), p) ∧
      Real.exp (-a ^ 2 / (2 * weightedJansonDeltaBar (Set.univ : Set Bool) p s w B)) <
        (setBer((Set.univ : Set Bool), p)).real
          {S : Set Bool | weightedJansonCount s w B S ≤
            weightedJansonMean (Set.univ : Set Bool) p s w B - a} := by
  let p : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let s : Finset Bool := {true}
  let w : Bool → ℝ := fun _ ↦ -1
  let B : Bool → Finset Bool := fun b ↦ {b}
  have hB_card : #(B true) = 1 := by decide
  have hnd : ¬ Disjoint (B true) (B true) := by decide
  have hμ : weightedJansonMean (Set.univ : Set Bool) p s w B = -1 / 8 := by
    rw [weightedJansonMean_eq_sum_pow p w (fun _ _ ↦ Set.subset_univ _), Finset.sum_singleton,
      hB_card]; norm_num [w, p]
  have hΔbar : weightedJansonDeltaBar (Set.univ : Set Bool) p s w B = 1 / 8 := by
    rw [weightedJansonDeltaBar_eq_sum_pow p w (fun _ _ ↦ Set.subset_univ _)]
    classical
    rw [Finset.sum_singleton, Finset.sum_singleton, ite_eq_left hnd,
      Finset.union_self, hB_card]; norm_num [w, p]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
    have hexp3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    linarith
  refine ⟨p, s, w, B, 6, 7 / 8, rfl, by norm_num, by norm_num, by linarith, ?_, ?_⟩
  · have hfn : (fun S : Set Bool ↦ Real.exp (-6 * weightedJansonCount s w B S)) =
        fun S ↦ 1 + (Real.exp 6 - 1) * subsetIndicator (B true) S := by
      ext S; simp only [weightedJansonCount_def, s, Finset.sum_singleton, w]
      by_cases hS : (B true : Set Bool) ⊆ S <;> simp [hS]
    have hint_sub : Integrable (subsetIndicator (B true)) setBer((Set.univ : Set Bool), p) :=
      integrable_subsetIndicator_setBernoulli (Set.univ : Set Bool) p (B true)
    have hlhs : ∫ S, Real.exp (-6 * weightedJansonCount s w B S)
        ∂setBer((Set.univ : Set Bool), p) = Real.exp 6 / 8 + 7 / 8 := by
      rw [hfn, integral_add (integrable_const 1) (hint_sub.const_mul _), integral_const,
        probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
        integral_subsetIndicator_setBernoulli p (Set.subset_univ _), hB_card]
      norm_num [p]; ring
    have hrhs : Real.exp (-6 * weightedJansonMean (Set.univ : Set Bool) p s w B +
        6 ^ 2 * weightedJansonDeltaBar (Set.univ : Set Bool) p s w B / 2) = Real.exp 3 := by
      rw [hμ, hΔbar]; congr 1; norm_num
    have hexp6 : Real.exp 6 = (Real.exp 3) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hlhs, hrhs, hexp6]; nlinarith
  · have hset : {S : Set Bool | weightedJansonCount s w B S ≤
        weightedJansonMean (Set.univ : Set Bool) p s w B - 7 / 8} =
        {S : Set Bool | (B true : Set Bool) ⊆ S} := by
      rw [hμ]; ext S
      simp only [Set.mem_ofPred_eq, weightedJansonCount_def, s, Finset.sum_singleton, w]
      by_cases hS : (B true : Set Bool) ⊆ S <;> simp [hS] <;> norm_num
    have hprob : (setBer((Set.univ : Set Bool), p)).real
        {S : Set Bool | (B true : Set Bool) ⊆ S} = (8 : ℝ)⁻¹ := by
      rw [setBernoulli_real_subset_finset p (Set.subset_univ _), hB_card]; norm_num [p]
    have hΔbar_inv : weightedJansonDeltaBar (Set.univ : Set Bool) p s w B = (8 : ℝ)⁻¹ := by
      rw [hΔbar]; norm_num
    rw [hset, hprob, hΔbar_inv]
    have hlt_exp : (8 : ℝ) < Real.exp (49 / 16) :=
      he3.trans_lt (Real.exp_lt_exp.mpr (by norm_num))
    have heq_neg : (-(7 / 8 : ℝ) ^ 2 / (2 * (8 : ℝ)⁻¹)) = -(49 / 16 : ℝ) := by norm_num
    rw [heq_neg, Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hlt_exp

/-- **Pointwise-nonnegative negative-weight sharpness counterexample on `Bool` at $p = 1/2$**:
for $B = (\{\mathrm{false}\}, \{\mathrm{true}\}, \{\mathrm{false}, \mathrm{true}\},
\{\mathrm{false}, \mathrm{true}\})$ with weights $w = (1, 1, -1, -1)$ on `Bool` at $p = 1/2$,
$X_w(S) \in \{0, 1\}$ is nonnegative for every $S \subseteq \mathrm{Bool}$, yet at $t = 2 \ge 0$
`integral_exp_neg_mul_weightedJansonCount_le` strictly fails. -/
theorem exists_nonneg_count_negative_weight_laplace_counterexample :
    ∃ (p : unitInterval) (w : Fin 4 → ℝ) (B : Fin 4 → Finset Bool) (t : ℝ),
      (p : ℝ) = 1 / 2 ∧ (∃ i, w i = -1) ∧
      (∀ S : Set Bool, 0 ≤ weightedJansonCount Finset.univ w B S) ∧ 0 ≤ t ∧
      Real.exp (-t * weightedJansonMean (Set.univ : Set Bool) p Finset.univ w B +
          t ^ 2 * weightedJansonDeltaBar (Set.univ : Set Bool) p Finset.univ w B / 2) <
        ∫ S, Real.exp (-t * weightedJansonCount Finset.univ w B S)
          ∂setBer((Set.univ : Set Bool), p) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let w : Fin 4 → ℝ := ![1, 1, -1, -1]
  let B : Fin 4 → Finset Bool := ![{false}, {true}, {false, true}, {false, true}]
  have hX_dichot : ∀ S : Set Bool, weightedJansonCount Finset.univ w B S = 0 ∨
      weightedJansonCount Finset.univ w B S = 1 := fun S ↦ by
    rw [weightedJansonCount_def, Fin.sum_univ_four]; dsimp [w, B]
    by_cases h0 : false ∈ S <;> by_cases h1 : true ∈ S
    · rw [subsetIndicator_of_subset (by simp [h0]), subsetIndicator_of_subset (by simp [h1]),
        subsetIndicator_of_subset (by simp [Set.insert_subset_iff, h0, h1])]; norm_num
    · rw [subsetIndicator_of_subset (by simp [h0]), subsetIndicator_of_not_subset (by simp [h1]),
        subsetIndicator_of_not_subset (by simp [Set.insert_subset_iff, h1])]; norm_num
    · rw [subsetIndicator_of_not_subset (by simp [h0]), subsetIndicator_of_subset (by simp [h1]),
        subsetIndicator_of_not_subset (by simp [Set.insert_subset_iff, h0])]; norm_num
    · rw [subsetIndicator_of_not_subset (by simp [h0]),
        subsetIndicator_of_not_subset (by simp [h1]),
        subsetIndicator_of_not_subset (by simp [Set.insert_subset_iff, h0])]; norm_num
  have hX_nn : ∀ S : Set Bool, 0 ≤ weightedJansonCount Finset.univ w B S := fun S ↦ by
    rcases hX_dichot S with h | h <;> linarith
  have hc : ∀ i : Fin 4, #(B i) = if i = 0 ∨ i = 1 then 1 else 2 := by decide
  have hμ : weightedJansonMean (Set.univ : Set Bool) half Finset.univ w B = 1 / 2 := by
    rw [weightedJansonMean_eq_sum_pow half w (fun _ _ ↦ Set.subset_univ _)]
    simp only [hc, Fin.sum_univ_four]; norm_num [w, half]
  have hΔbar : weightedJansonDeltaBar (Set.univ : Set Bool) half Finset.univ w B = 0 := by
    rw [weightedJansonDeltaBar_eq_sum_pow half w (fun _ _ ↦ Set.subset_univ _)]
    classical
    have hdisj : ∀ i j : Fin 4, Disjoint (B i) (B j) ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) :=
      by decide
    have hcard : ∀ i j : Fin 4, #(B i ∪ B j) = if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 2 :=
      by decide
    simp only [hdisj, hcard, Fin.sum_univ_four]; norm_num [w, half]
  refine ⟨half, w, B, 2, rfl, ⟨2, rfl⟩, hX_nn, by norm_num, ?_⟩
  have hfn : (fun S : Set Bool ↦ Real.exp (-2 * weightedJansonCount Finset.univ w B S)) =
      fun S ↦ 1 + (Real.exp (-2) - 1) * weightedJansonCount Finset.univ w B S := by
    ext S; rcases hX_dichot S with hX | hX <;> rw [hX] <;> norm_num
  have hlhs : ∫ S, Real.exp (-2 * weightedJansonCount Finset.univ w B S)
      ∂setBer((Set.univ : Set Bool), half) = (1 + Real.exp (-2)) / 2 := by
    rw [hfn, integral_add (integrable_const 1)
        ((integrable_weightedJansonCount_setBernoulli _ _ _ _ _).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
      integral_weightedJansonCount_setBernoulli, hμ]; ring
  have hrhs : Real.exp (-2 * weightedJansonMean (Set.univ : Set Bool) half Finset.univ w B +
      2 ^ 2 * weightedJansonDeltaBar (Set.univ : Set Bool) half Finset.univ w B / 2) =
      Real.exp (-1) := by rw [hμ, hΔbar]; congr 1; norm_num
  have hexp2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; norm_num
  have hsq_pos : 0 < (1 - Real.exp (-1)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne.symm)
  rw [hlhs, hrhs, hexp2]; linarith

end WitnessesAndSharpness

end ProbabilityTheory
