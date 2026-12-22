module

public import Mathlib.Probability.Distributions.SetBernoulli
public import PaperLib.Probability.Combinatorics.SetBernoulli.HeterogeneousJanson

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic

/-!
# Janson's Lower-Tail Inequalities for Monotone Subset Families

This module develops Janson's lower-tail inequalities for finite monotone subset families on
Mathlib's set-Bernoulli measure `setBer(u, p)` over arbitrary index types `ι` by unifying them
with the inhomogeneous Bernoulli product theory in
`PaperLib.Probability.Combinatorics.SetBernoulli.HeterogeneousJanson`:

1. **Set-Bernoulli pushforward bridge and Janson parameters**:
   realization of `setBer(u, p)` as the pushforward of `bernoulliProdMeasure` with indicator
   parameter profile `fun i ↦ if i ∈ u then p else 0` along `ω ↦ {i | ω i = true}`, expected
   count `ProbabilityTheory.jansonMean`, off-diagonal correlation sum
   `ProbabilityTheory.jansonDelta`, their definitional, emptiness, nonnegativity, and power-sum
   API, and exact identifications with `ProbabilityTheory.prodJansonMean` and
   `ProbabilityTheory.prodJansonDelta`.
2. **Janson lower-tail inequalities**:
   the Harris–FKG lower bound, the Boppana–Spencer multiplicative upper bound, Janson's first
   exponential bound, the large-$\Delta$ random-subsampling bound, and the unified unconditional
   exponential bound, derived directly from the heterogeneous product-space bounds.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `ProbabilityTheory.map_trueSet_bernoulliProdMeasure_indicator_eq_setBernoulli`:
  pushforward identification of `setBer(u, p)` with `bernoulliProdMeasure`.
- `ProbabilityTheory.jansonMean`, `ProbabilityTheory.jansonMean_def`,
  `ProbabilityTheory.jansonMean_empty`, `ProbabilityTheory.jansonMean_nonneg`,
  `ProbabilityTheory.jansonMean_eq_sum_pow`, `ProbabilityTheory.jansonMean_eq_prodJansonMean`,
  `ProbabilityTheory.jansonMean_univ_eq_prodJansonMean`: expected subset count $\mu$ and its API.
- `ProbabilityTheory.jansonDelta`, `ProbabilityTheory.jansonDelta_def`,
  `ProbabilityTheory.jansonDelta_empty`, `ProbabilityTheory.jansonDelta_nonneg`,
  `ProbabilityTheory.jansonDelta_eq_sum_pow`, `ProbabilityTheory.jansonDelta_eq_prodJansonDelta`,
  `ProbabilityTheory.jansonDelta_univ_eq_prodJansonDelta`: off-diagonal correlation sum $\Delta$
  and its API.
- `ProbabilityTheory.janson_lower_bound`, `ProbabilityTheory.janson_boppana_spencer_le`,
  `ProbabilityTheory.janson_exp_sub_half_delta_le`,
  `ProbabilityTheory.janson_exp_sq_div_two_delta_le`, `ProbabilityTheory.janson_exp_sq_div_le`:
  Janson's lower-tail inequalities over arbitrary index types $\iota$.

## References

- T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Math. Proc. Cambridge Philos. Soc. 56 (1960), 13–20. DOI: 10.1017/S0305004100034241.
- R. Boppana and J. Spencer, *A useful elementary correlation inequality*,
  J. Combin. Theory Ser. A 50 (1989), 305–307. DOI: 10.1016/0097-3165(89)90022-8.
- S. Janson, *Poisson approximation for large deviations*,
  Random Structures Algorithms 1 (1990), 221–229. DOI: 10.1002/rsa.3240010209.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2000/2016.
  DOI: 10.1002/0471722154.
- S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, Wiley, 2000.
  DOI: 10.1002/9781118032718.
-/

public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset

/-! ### 1. Pushforward bridge and Janson parameters -/

section JansonLowerTail

/-- Pushing `bernoulliProdMeasure (fun i ↦ if i ∈ u then p else 0)` forward along
$\omega \mapsto \{i \in \iota \mid \omega_i = \mathrm{true}\}$ yields Mathlib's `setBer(u, p)`
over any index type $\iota$. -/
theorem map_trueSet_bernoulliProdMeasure_indicator_eq_setBernoulli {ι : Type*}
    (u : Set ι) [DecidablePred (· ∈ u)] (p : unitInterval) :
    (bernoulliProdMeasure (fun i : ι ↦ if i ∈ u then p else 0)).map
        (fun ω : ι → Bool ↦ {i : ι | ω i = true}) =
      setBer(u, p) := by
  rw [bernoulliProdMeasure_def, setBernoulli_eq_map]
  have hcomp : (fun ω : ι → Bool ↦ {i : ι | ω i = true}) =
      (fun q : ι → Prop ↦ {i : ι | q i}) ∘ (fun ω : ι → Bool ↦ fun i : ι ↦ ω i = true) := rfl
  have hm1 : Measurable (fun q : ι → Prop ↦ {i : ι | q i}) :=
    MeasurableEquiv.setOfPred.measurable
  have hm2 : Measurable (fun ω : ι → Bool ↦ fun i : ι ↦ ω i = true) :=
    Measurable.of_eval fun i ↦
      (measurable_of_countable (· = true)).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map hm1 hm2,
    Measure.infinitePi_map_pi _ (fun _ : ι ↦ measurable_of_countable (· = true))]
  congr 2 with i
  rw [map_bernoulliMeasure' true false (measurable_of_countable _) (if i ∈ u then p else 0)]
  by_cases hi : i ∈ u
  · simp [hi]
  · simp [hi, bernoulliMeasure_zero, bernoulliMeasure_self_eq_dirac]

private lemma setBernoulli_real_eq_bernoulliProdMeasure_indicator {ι : Type*}
    (u : Set ι) [DecidablePred (· ∈ u)] (p : unitInterval)
    {E : Set (Set ι)} (hmE : MeasurableSet E) :
    (setBer(u, p)).real E =
      (bernoulliProdMeasure (fun i : ι ↦ if i ∈ u then p else 0)).real
        ((fun ω : ι → Bool ↦ {i : ι | ω i = true}) ⁻¹' E) := by
  have hm : Measurable (fun ω : ι → Bool ↦ {i : ι | ω i = true}) :=
    MeasurableEquiv.setOfPred.measurable.comp
      (Measurable.of_eval fun i ↦ (measurable_of_countable (· = true)).comp (measurable_pi_apply i))
  rw [← map_trueSet_bernoulliProdMeasure_indicator_eq_setBernoulli u p,
    map_measureReal_apply hm hmE]

private lemma setBernoulli_real_subset_finset_eq_bernoulliProdMeasure {ι : Type*}
    (u : Set ι) [DecidablePred (· ∈ u)] (p : unitInterval) (B : Finset ι) :
    (setBer(u, p)).real {S : Set ι | (B : Set ι) ⊆ S} =
      (bernoulliProdMeasure (fun i : ι ↦ if i ∈ u then p else 0)).real
        {ω : ι → Bool | ∀ x ∈ B, ω x = true} :=
  setBernoulli_real_eq_bernoulliProdMeasure_indicator u p (measurableSet_subset_finset B)

private lemma setBernoulli_real_biInter_compl_subset_eq_bernoulliProdMeasure {ι α : Type*}
    (u : Set ι) [DecidablePred (· ∈ u)] (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) =
      (bernoulliProdMeasure (fun i : ι ↦ if i ∈ u then p else 0)).real
        (⋂ i ∈ s, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) := by
  rw [setBernoulli_real_eq_bernoulliProdMeasure_indicator u p
    (s.measurableSet_biInter fun i _ ↦ (measurableSet_subset_finset (B i)).compl)]
  congr 1; ext ω; simp [Set.subset_def]

/-- Expected count $\mu = \sum_{i \in s} \mathbb{P}_{u, p}(B_i \subseteq S)$ of occurring finite
subsets in Janson's inequality. -/
@[expose] noncomputable def jansonMean {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) : ℝ :=
  ∑ i ∈ s, (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}

/-- Definitional expansion of `jansonMean`. -/
theorem jansonMean_def {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    jansonMean u p s B = ∑ i ∈ s, (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S} := rfl

/-- For the empty index finset, `jansonMean u p ∅ B = 0`. -/
@[simp, grind =]
theorem jansonMean_empty {ι α : Type*} (u : Set ι) (p : unitInterval) (B : α → Finset ι) :
    jansonMean u p (∅ : Finset α) B = 0 := by simp [jansonMean_def]

/-- `jansonMean` is always nonnegative. -/
theorem jansonMean_nonneg {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    0 ≤ jansonMean u p s B :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- When every $B_i \subseteq u$, `jansonMean u p s B` evaluates to $\sum_{i \in s} p^{|B_i|}$. -/
theorem jansonMean_eq_sum_pow {ι α : Type*} {u : Set ι} (p : unitInterval)
    {s : Finset α} {B : α → Finset ι} (hBu : ∀ i ∈ s, (B i : Set ι) ⊆ u) :
    jansonMean u p s B = ∑ i ∈ s, (p : ℝ) ^ #(B i) :=
  Finset.sum_congr rfl fun i hi ↦ setBernoulli_real_subset_finset p (hBu i hi)

/-- Identification of `jansonMean` on `setBer(u, p)` with `prodJansonMean` for the coordinate
indicator profile $i \mapsto \mathbf{1}_{i \in u} p$. -/
theorem jansonMean_eq_prodJansonMean {ι α : Type*} (u : Set ι) [DecidablePred (· ∈ u)]
    (p : unitInterval) (s : Finset α) (B : α → Finset ι) :
    jansonMean u p s B =
      prodJansonMean (fun i : ι ↦ if i ∈ u then p else 0) s B := by
  rw [jansonMean_def, prodJansonMean_def]
  exact Finset.sum_congr rfl fun i _ ↦
    setBernoulli_real_subset_finset_eq_bernoulliProdMeasure u p (B i)

/-- On `Set.univ`, `jansonMean` agrees with `prodJansonMean` for the constant profile `p`. -/
theorem jansonMean_univ_eq_prodJansonMean {ι α : Type*} (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    jansonMean (Set.univ : Set ι) p s B = prodJansonMean (fun _ : ι ↦ p) s B := by
  classical
  simpa using jansonMean_eq_prodJansonMean (Set.univ : Set ι) p s B

/-- Janson's ordered-pair off-diagonal correlation sum
$\Delta = \sum_{i \in s} \sum_{j \in s,\, j \ne i,\, B_i \cap B_j \ne \emptyset}
\mathbb{P}_{u, p}(B_i \cup B_j \subseteq S)$. -/
@[expose] noncomputable def jansonDelta {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s,
    if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
      (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S}
    else 0

/-- Definitional expansion of `jansonDelta`. -/
theorem jansonDelta_def {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    jansonDelta u p s B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
          (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S}
        else 0 := by
  classical rfl

/-- For the empty index finset, `jansonDelta u p ∅ B = 0`. -/
@[simp, grind =]
theorem jansonDelta_empty {ι α : Type*} (u : Set ι) (p : unitInterval) (B : α → Finset ι) :
    jansonDelta u p (∅ : Finset α) B = 0 := by classical simp [jansonDelta_def]

/-- `jansonDelta` is always nonnegative. -/
theorem jansonDelta_nonneg {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    0 ≤ jansonDelta u p s B := by
  classical
  rw [jansonDelta_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact measureReal_nonneg; exact le_rfl]

/-- When every $B_i \subseteq u$, `jansonDelta u p s B` evaluates to
$\sum_{i \in s} \sum_{j \ne i,\, B_i \cap B_j \ne \emptyset} p^{|B_i \cup B_j|}$. -/
theorem jansonDelta_eq_sum_pow {ι α : Type*} [DecidableEq ι] {u : Set ι} (p : unitInterval)
    {s : Finset α} {B : α → Finset ι} (hBu : ∀ i ∈ s, (B i : Set ι) ⊆ u) :
    jansonDelta u p s B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then (p : ℝ) ^ #(B i ∪ B j) else 0 := by
  classical
  rw [jansonDelta_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs with hc
  · rw [← Finset.coe_union]
    exact setBernoulli_real_subset_finset p (by
      rw [Finset.coe_union]; exact Set.union_subset (hBu i hi) (hBu j hj))
  · rfl

/-- Identification of `jansonDelta` on `setBer(u, p)` with `prodJansonDelta` for the coordinate
indicator profile $i \mapsto \mathbf{1}_{i \in u} p$. -/
theorem jansonDelta_eq_prodJansonDelta {ι α : Type*} (u : Set ι) [DecidablePred (· ∈ u)]
    (p : unitInterval) (s : Finset α) (B : α → Finset ι) :
    jansonDelta u p s B =
      prodJansonDelta (fun i : ι ↦ if i ∈ u then p else 0) s B := by
  classical
  rw [jansonDelta_def, prodJansonDelta_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hc
  · rw [← Finset.coe_union (B i) (B j),
      setBernoulli_real_subset_finset_eq_bernoulliProdMeasure u p (B i ∪ B j)]
  · rfl

/-- On `Set.univ`, `jansonDelta` agrees with `prodJansonDelta` for the constant profile `p`. -/
theorem jansonDelta_univ_eq_prodJansonDelta {ι α : Type*} (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    jansonDelta (Set.univ : Set ι) p s B = prodJansonDelta (fun _ : ι ↦ p) s B := by
  classical
  simpa using jansonDelta_eq_prodJansonDelta (Set.univ : Set ι) p s B

/-! ### 2. Janson's lower-tail inequalities -/

/-- **Janson's inequality (1): Harris–FKG lower bound** over an arbitrary index type $\iota$. -/
theorem janson_lower_bound {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    ∏ i ∈ s, (1 - (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}) ≤
      (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) := by
  classical
  rw [setBernoulli_real_biInter_compl_subset_eq_bernoulliProdMeasure u p s B]
  simp_rw [setBernoulli_real_subset_finset_eq_bernoulliProdMeasure u p]
  exact prodJanson_lower_bound (fun i : ι ↦ if i ∈ u then p else 0) s B

/-- **Janson's inequality (2): Boppana–Spencer multiplicative upper bound** over an arbitrary
index type $\iota$. -/
theorem janson_boppana_spencer_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) {ε : ℝ} (hε : ε < 1)
    (hBε : ∀ i ∈ s, (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S} ≤ ε) :
    (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) ≤
      (∏ i ∈ s, (1 - (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S})) *
        Real.exp (jansonDelta u p s B / (2 * (1 - ε))) := by
  classical
  rw [setBernoulli_real_biInter_compl_subset_eq_bernoulliProdMeasure u p s B,
    jansonDelta_eq_prodJansonDelta u p s B]
  simp_rw [setBernoulli_real_subset_finset_eq_bernoulliProdMeasure u p]
  refine prodJanson_boppana_spencer_le (fun i : ι ↦ if i ∈ u then p else 0) s B hε ?_
  intro i hi
  rw [← setBernoulli_real_subset_finset_eq_bernoulliProdMeasure u p (B i)]
  exact hBε i hi

/-- **Janson's inequality (3): first exponential upper bound** over an arbitrary index type
$\iota$. -/
theorem janson_exp_sub_half_delta_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) ≤
      Real.exp (-jansonMean u p s B + jansonDelta u p s B / 2) := by
  classical
  rw [setBernoulli_real_biInter_compl_subset_eq_bernoulliProdMeasure u p s B,
    jansonMean_eq_prodJansonMean u p s B, jansonDelta_eq_prodJansonDelta u p s B]
  exact prodJanson_exp_sub_half_delta_le (fun i : ι ↦ if i ∈ u then p else 0) s B

/-- **Janson's inequality (4a): large-$\Delta$ subsampling bound** over an arbitrary index type
$\iota$. -/
theorem janson_exp_sq_div_two_delta_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι)
    (hΔ_pos : 0 < jansonDelta u p s B) (hμ_le : jansonMean u p s B ≤ jansonDelta u p s B) :
    (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) ≤
      Real.exp (-(jansonMean u p s B) ^ 2 / (2 * jansonDelta u p s B)) := by
  classical
  rw [setBernoulli_real_biInter_compl_subset_eq_bernoulliProdMeasure u p s B,
    jansonMean_eq_prodJansonMean u p s B, jansonDelta_eq_prodJansonDelta u p s B] at *
  exact prodJanson_exp_sq_div_two_delta_le (fun i : ι ↦ if i ∈ u then p else 0) s B hΔ_pos hμ_le

/-- **Janson's inequality (4b): unified unconditional exponential bound** over an arbitrary index
type $\iota$. -/
theorem janson_exp_sq_div_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) ≤
      Real.exp (-(jansonMean u p s B) ^ 2 / (2 * (jansonMean u p s B + jansonDelta u p s B))) := by
  classical
  rw [setBernoulli_real_biInter_compl_subset_eq_bernoulliProdMeasure u p s B,
    jansonMean_eq_prodJansonMean u p s B, jansonDelta_eq_prodJansonDelta u p s B]
  exact prodJanson_exp_sq_div_le (fun i : ι ↦ if i ∈ u then p else 0) s B

end JansonLowerTail

/-! ### 3. Non-vacuity and sharpness examples -/

section NonVacuityWitnesses

-- Positive strict-correlation Janson witness on `Fin 3` at `p = 1/2`: the overlapping pair
-- `B_0 = {0, 1}`, `B_1 = {1, 2}` satisfies `Δ = 1/4 > 0`, strict FKG inequality, and
-- Janson's upper bound `< 1`.
example :
    ∃ (p : unitInterval) (B : Fin 2 → Finset (Fin 3)),
      0 < jansonDelta Set.univ p Finset.univ B ∧
      (∏ i : Fin 2, (1 - (setBer((Set.univ : Set (Fin 3)), p)).real
          {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S})) <
        (setBer((Set.univ : Set (Fin 3)), p)).real
          (⋂ i : Fin 2, {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S}ᶜ) ∧
      Real.exp (-(jansonMean Set.univ p Finset.univ B) ^ 2 /
          (2 * (jansonMean Set.univ p Finset.univ B +
            jansonDelta Set.univ p Finset.univ B))) < 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let B : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
  have hB0_card : #(B 0) = 2 := by decide
  have hB1_card : #(B 1) = 2 := by decide
  have hB01_card : #(B 0 ∪ B 1) = 3 := by decide
  have hB10_card : #(B 1 ∪ B 0) = 3 := by decide
  have hnd01 : ¬ Disjoint (B 0) (B 1) := by decide
  have hnd10 : ¬ Disjoint (B 1) (B 0) := by decide
  have hμ : jansonMean (Set.univ : Set (Fin 3)) half Finset.univ B = 1 / 2 := by
    rw [jansonMean_eq_sum_pow half (fun _ _ ↦ Set.subset_univ _), Fin.sum_univ_two,
      hB0_card, hB1_card]
    norm_num [half]
  have hΔ : jansonDelta (Set.univ : Set (Fin 3)) half Finset.univ B = 1 / 4 := by
    rw [jansonDelta_eq_sum_pow half (fun _ _ ↦ Set.subset_univ _)]
    classical
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [ite_eq_right (by simp), ite_eq_left ⟨h10, hnd01⟩,
      ite_eq_left ⟨h01, hnd10⟩, ite_eq_right (by simp)]
    convert (by norm_num [half] : 0 + (half : ℝ) ^ 3 + ((half : ℝ) ^ 3 + 0) = 1 / 4) using 3
    exacts [congrArg ((half : ℝ) ^ ·) hB01_card, congrArg ((half : ℝ) ^ ·) hB10_card]
  refine ⟨half, B, by linarith, ?_, ?_⟩
  · have hlhs : (∏ i : Fin 2, (1 - (setBer((Set.univ : Set (Fin 3)), half)).real
        {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S})) = 9 / 16 := by
      rw [Fin.prod_univ_two, setBernoulli_real_subset_finset half (Set.subset_univ _),
        setBernoulli_real_subset_finset half (Set.subset_univ _), hB0_card, hB1_card]
      norm_num [half]
    let E0 : Set (Set (Fin 3)) := {S | (B 0 : Set (Fin 3)) ⊆ S}
    let E1 : Set (Set (Fin 3)) := {S | (B 1 : Set (Fin 3)) ⊆ S}
    have hm0 : MeasurableSet E0 := measurableSet_subset_finset (B 0)
    have hm1 : MeasurableSet E1 := measurableSet_subset_finset (B 1)
    have hinter_eq : (⋂ i : Fin 2, {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S}ᶜ) = (E0 ∪ E1)ᶜ := by
      ext S; simp [Fin.forall_fin_two, E0, E1]
    have hE01 : E0 ∩ E1 = {S | ((B 0 ∪ B 1 : Finset (Fin 3)) : Set (Fin 3)) ⊆ S} := by
      ext S; simp [E0, E1, Finset.coe_union]
    have hunion : (setBer((Set.univ : Set (Fin 3)), half)).real (E0 ∪ E1) = 3 / 8 := by
      have hinc := measureReal_union_add_inter (μ := setBer((Set.univ : Set (Fin 3)), half))
        (s := E0) hm1
      have hp0 : (setBer((Set.univ : Set (Fin 3)), half)).real E0 = 1 / 4 := by
        rw [setBernoulli_real_subset_finset half (Set.subset_univ _), hB0_card]; norm_num [half]
      have hp1 : (setBer((Set.univ : Set (Fin 3)), half)).real E1 = 1 / 4 := by
        rw [setBernoulli_real_subset_finset half (Set.subset_univ _), hB1_card]; norm_num [half]
      have hp01 : (setBer((Set.univ : Set (Fin 3)), half)).real (E0 ∩ E1) = 1 / 8 := by
        rw [hE01, setBernoulli_real_subset_finset half (Set.subset_univ _), hB01_card]
        norm_num [half]
      linarith
    have hrhs : (setBer((Set.univ : Set (Fin 3)), half)).real
        (⋂ i : Fin 2, {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S}ᶜ) = 5 / 8 := by
      rw [hinter_eq, probReal_compl_eq_one_sub (hm0.union hm1), hunion]; norm_num
    rw [hlhs, hrhs]; norm_num
  · rw [hμ, hΔ, Real.exp_lt_one_iff]; norm_num

-- Disjoint-subset witness on `Fin 2` at `p = 1/2`: for `B_0 = {0}` and `B_1 = {1}`,
-- `Δ = 0` and equality holds in the Harris–FKG lower bound.
example :
    ∃ (p : unitInterval) (B : Fin 2 → Finset (Fin 2)),
      0 < jansonMean Set.univ p Finset.univ B ∧
      jansonDelta Set.univ p Finset.univ B = 0 ∧
      (setBer((Set.univ : Set (Fin 2)), p)).real
          (⋂ i : Fin 2, {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S}ᶜ) =
        ∏ i : Fin 2, (1 - (setBer((Set.univ : Set (Fin 2)), p)).real
          {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S}) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let B : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hB0_card : #(B 0) = 1 := by decide
  have hB1_card : #(B 1) = 1 := by decide
  have hd01 : Disjoint (B 0) (B 1) := by decide
  have hμ : jansonMean (Set.univ : Set (Fin 2)) half Finset.univ B = 1 := by
    rw [jansonMean_eq_sum_pow half (fun _ _ ↦ Set.subset_univ _), Fin.sum_univ_two,
      hB0_card, hB1_card]; norm_num [half]
  have hΔ : jansonDelta (Set.univ : Set (Fin 2)) half Finset.univ B = 0 := by
    rw [jansonDelta_def]
    classical
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hd01, hd01.symm]
  refine ⟨half, B, by linarith, hΔ, ?_⟩
  have hlhs : (setBer((Set.univ : Set (Fin 2)), half)).real
      (⋂ i : Fin 2, {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S}ᶜ) = 1 / 4 := by
    have heq : (⋂ i : Fin 2, {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S}ᶜ) =
        {S : Set (Fin 2) | Disjoint (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) S} := by
      ext S; simp [Fin.forall_fin_two, B, Set.disjoint_left]
    have hc : #({0, 1} : Finset (Fin 2)) = 2 := by decide
    rw [heq, setBernoulli_real_disjoint_finset half (Set.subset_univ _), hc]; norm_num [half]
  have hrhs : (∏ i : Fin 2, (1 - (setBer((Set.univ : Set (Fin 2)), half)).real
      {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S})) = 1 / 4 := by
    rw [Fin.prod_univ_two, setBernoulli_real_subset_finset half (Set.subset_univ _),
      setBernoulli_real_subset_finset half (Set.subset_univ _), hB0_card, hB1_card]
    norm_num [half]
  rw [hlhs, hrhs]

end NonVacuityWitnesses

end ProbabilityTheory
