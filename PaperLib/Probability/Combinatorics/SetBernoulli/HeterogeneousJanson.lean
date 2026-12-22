module

public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Heterogeneous Janson Lower-Tail Inequalities on Bernoulli Product Spaces

This module develops Janson's lower-tail inequalities for finite monotone subset events on
inhomogeneous Bernoulli product measures `ProbabilityTheory.bernoulliProdMeasure p` over
arbitrary index types `ι`, following Janson (1990) and Alon–Spencer (2016, Theorem 8.1.2),
together with nontrivial heterogeneous correlation and sharpness witnesses:

1. **Heterogeneous Janson parameters and lower-tail inequalities**:
   expected count `ProbabilityTheory.prodJansonMean` and off-diagonal correlation sum
   `ProbabilityTheory.prodJansonDelta` with full definitional, emptiness, nonnegativity, and
   product-sum API; the Harris–FKG lower bound; the Boppana–Spencer multiplicative upper bound;
   Janson's first exponential bound; the large-$\Delta$ random-subsampling bound; and the unified
   unconditional exponential bound.
2. **Heterogeneous sharpness counterexample**:
   a heterogeneous witness on `Fin 4` demonstrating that the factor of $2$ in the denominator
   $2\Delta$ of `prodJanson_exp_sq_div_two_delta_le` cannot be removed even when $\mu \le \Delta$
   (accompanied by an internal strict-correlation example on `Fin 3`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `ProbabilityTheory.prodJansonMean`, `ProbabilityTheory.prodJansonMean_def`,
  `ProbabilityTheory.prodJansonMean_empty`, `ProbabilityTheory.prodJansonMean_nonneg`,
  `ProbabilityTheory.prodJansonMean_eq_sum_prod`: expected subset count $\mu$ and its API.
- `ProbabilityTheory.prodJansonDelta`, `ProbabilityTheory.prodJansonDelta_def`,
  `ProbabilityTheory.prodJansonDelta_empty`, `ProbabilityTheory.prodJansonDelta_nonneg`,
  `ProbabilityTheory.prodJansonDelta_eq_sum_prod`: off-diagonal correlation sum $\Delta$ and its
  API.
- `ProbabilityTheory.prodJanson_lower_bound`, `ProbabilityTheory.prodJanson_boppana_spencer_le`,
  `ProbabilityTheory.prodJanson_exp_sub_half_delta_le`,
  `ProbabilityTheory.prodJanson_exp_sq_div_two_delta_le`,
  `ProbabilityTheory.prodJanson_exp_sq_div_le`: heterogeneous Janson lower-tail inequalities over
  arbitrary index types $\iota$.
- `ProbabilityTheory.exists_nontrivial_heterogeneous_prodJanson_counterexample`: heterogeneous
  factor-of-two sharpness counterexample.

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
* Xiaoyu He, Jiaxi Nie, *Generalized Erdős-Rogers problems for hypergraphs*, arXiv:2504.03138
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset

/-! ### 1. Heterogeneous Janson parameters and cylinder helpers -/

section HeterogeneousJanson

private lemma measurableSet_forall_mem_finset {ι : Type*} (B : Finset ι) :
    MeasurableSet {ω : ι → Bool | ∀ x ∈ B, ω x = true} := by
  have heq : {ω : ι → Bool | ∀ x ∈ B, ω x = true} =
      ⋂ x ∈ B, {ω : ι → Bool | ω x = true} := by
    ext ω; simp
  rw [heq]
  exact B.measurableSet_biInter fun x _ ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply x)

private lemma isUpperSet_forall_mem_finset {ι : Type*} (B : Finset ι) :
    IsUpperSet {ω : ι → Bool | ∀ x ∈ B, ω x = true} :=
  fun _ _ hle hB x hx ↦ Bool.eq_true_of_true_le ((hB x hx) ▸ hle x)

private lemma bernoulliProdMeasure_real_forall_mem_finset {ι : Type*} (p : ι → unitInterval)
    (B : Finset ι) :
    (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B, ω x = true} =
      ∏ x ∈ B, (p x : ℝ) := by
  let S : Set ι := (B : Set ι)
  let allTrue : S → Bool := fun _ ↦ true
  have hpre : {ω : ι → Bool | ∀ x ∈ B, ω x = true} =
      S.domRestrict ⁻¹' ({allTrue} : Set (S → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Set.domRestrict_apply, Subtype.forall, allTrue]
    rfl
  have hmS : Measurable (S.domRestrict : (ι → Bool) → S → Bool) :=
    Measurable.of_eval fun x : S ↦ measurable_pi_apply (x : ι)
  have hm_sing : MeasurableSet ({allTrue} : Set (S → Bool)) := by
    let _ : Finite S := B.finite_toSet.to_subtype
    exact Set.Countable.measurableSet (Set.to_countable _)
  rw [hpre, ← map_measureReal_apply hmS hm_sing, map_domRestrict_bernoulliProdMeasure,
    bernoulliProdMeasure_real_singleton]
  simp only [allTrue, ↓reduceIte]
  exact Finset.prod_coe_sort B (fun x ↦ (p x : ℝ))

/-- Expected count
$\mu = \sum_{i \in s} \mathbb{P}_p(\forall x \in B_i,\, \omega_x = \mathrm{true})$
of occurring finite subset events under an inhomogeneous Bernoulli product measure. -/
noncomputable def prodJansonMean {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) : ℝ :=
  ∑ i ∈ s, (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i, ω x = true}

/-- Definitional expansion of `prodJansonMean`. -/
theorem prodJansonMean_def {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    prodJansonMean p s B =
      ∑ i ∈ s, (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i, ω x = true} := by
  rfl

/-- For the empty index finset, `prodJansonMean p ∅ B = 0`. -/
@[simp, grind =]
theorem prodJansonMean_empty {ι α : Type*} (p : ι → unitInterval) (B : α → Finset ι) :
    prodJansonMean p (∅ : Finset α) B = 0 := by
  simp [prodJansonMean_def]

/-- `prodJansonMean` is always nonnegative. -/
theorem prodJansonMean_nonneg {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    0 ≤ prodJansonMean p s B := by
  rw [prodJansonMean_def]
  exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- `prodJansonMean p s B` evaluates to $\sum_{i \in s} \prod_{x \in B_i} p_x$. -/
theorem prodJansonMean_eq_sum_prod {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    prodJansonMean p s B = ∑ i ∈ s, ∏ x ∈ B i, (p x : ℝ) := by
  rw [prodJansonMean_def]
  exact Finset.sum_congr rfl fun i _ ↦ bernoulliProdMeasure_real_forall_mem_finset p (B i)

/-- Heterogeneous Janson ordered-pair off-diagonal correlation sum
$\Delta = \sum_{i \in s} \sum_{j \in s,\, j \ne i,\, B_i \cap B_j \ne \emptyset}
\mathbb{P}_p(\forall x \in B_i \cup B_j,\, \omega_x = \mathrm{true})$. -/
noncomputable def prodJansonDelta {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s,
    if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
      (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i ∪ B j, ω x = true}
    else 0

/-- Definitional expansion of `prodJansonDelta`. -/
theorem prodJansonDelta_def {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    prodJansonDelta p s B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
          (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i ∪ B j, ω x = true}
        else 0 := by
  classical rfl

/-- For the empty index finset, `prodJansonDelta p ∅ B = 0`. -/
@[simp, grind =]
theorem prodJansonDelta_empty {ι α : Type*} (p : ι → unitInterval) (B : α → Finset ι) :
    prodJansonDelta p (∅ : Finset α) B = 0 := by
  classical simp [prodJansonDelta_def]

/-- `prodJansonDelta` is always nonnegative. -/
theorem prodJansonDelta_nonneg {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    0 ≤ prodJansonDelta p s B := by
  classical
  rw [prodJansonDelta_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact measureReal_nonneg; exact le_rfl]

/-- `prodJansonDelta p s B` evaluates to
$\sum_{i \in s} \sum_{j \ne i,\, B_i \cap B_j \ne \emptyset}
\prod_{x \in B_i \cup B_j} p_x$. -/
theorem prodJansonDelta_eq_sum_prod {ι α : Type*} [DecidableEq ι] (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    prodJansonDelta p s B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
          ∏ x ∈ B i ∪ B j, (p x : ℝ)
        else 0 := by
  classical
  rw [prodJansonDelta_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hc
  · rw [← bernoulliProdMeasure_real_forall_mem_finset p (B i ∪ B j)]
    congr 2; ext ω
    simp only [Finset.mem_union]
  · rfl

/-! ### 2. Finite-union reduction and Boppana–Spencer inductive step -/

private lemma ite_eq_of_true {α : Type*} {c : Prop} {inst : Decidable c} {a b : α} (hc : c) :
    @ite α c inst a b = a := by
  cases inst <;> [exact absurd hc ‹_›; rfl]

private lemma ite_eq_of_false {α : Type*} {c : Prop} {inst : Decidable c} {a b : α} (hc : ¬ c) :
    @ite α c inst a b = b := by
  cases inst <;> [rfl; exact absurd ‹_› hc]

private lemma pullback_to_finite_union {ι α : Type*} [DecidableEq ι]
    (p : ι → unitInterval) (s : Finset α) (B : α → Finset ι) :
    let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
    let pV : V → unitInterval := fun x ↦ p x
    let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
    (∀ i ∈ s, (bernoulliProdMeasure pV).real {η : V → Bool | ∀ x ∈ B' i, η x = true} =
        (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i, ω x = true}) ∧
      prodJansonMean pV s B' = prodJansonMean p s B ∧
      prodJansonDelta pV s B' = prodJansonDelta p s B ∧
      (bernoulliProdMeasure pV).real (⋂ i ∈ s, {η : V → Bool | ∀ x ∈ B' i, η x = true}ᶜ) =
        (bernoulliProdMeasure p).real (⋂ i ∈ s, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) := by
  classical
  let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
  let pV : V → unitInterval := fun x ↦ p x
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  have hmV : Measurable (V.domRestrict : (ι → Bool) → V → Bool) :=
    Measurable.of_eval fun x : V ↦ measurable_pi_apply (x : ι)
  have hmap : (bernoulliProdMeasure p).map V.domRestrict = bernoulliProdMeasure pV :=
    map_domRestrict_bernoulliProdMeasure p V
  have hreal_pre : ∀ E : Set (V → Bool), MeasurableSet E →
      (bernoulliProdMeasure pV).real E =
        (bernoulliProdMeasure p).real (V.domRestrict ⁻¹' E) := fun E hmE ↦ by
    rw [← hmap, map_measureReal_apply hmV hmE]
  have hsub_iff : ∀ i ∈ s, ∀ ω : ι → Bool,
      (∀ x ∈ B' i, V.domRestrict ω x = true) ↔ (∀ x ∈ B i, ω x = true) := fun i hi ω ↦ by
    simp only [B', Finset.mem_preimage, Set.domRestrict_apply, Subtype.forall]
    exact ⟨fun h x hx ↦ h x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)) hx,
      fun h x _ hx ↦ h x hx⟩
  have hdisj_iff : ∀ i ∈ s, ∀ j ∈ s, Disjoint (B' i) (B' j) ↔ Disjoint (B i) (B j) :=
    fun i hi _ _ ↦ by
      simp only [B', Finset.disjoint_left, Finset.mem_preimage, Subtype.forall]
      exact ⟨fun h x hxi hxj ↦
        h x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩)) hxi hxj,
        fun h _ _ hxi hxj ↦ h hxi hxj⟩
  have h1 : ∀ i ∈ s,
      (bernoulliProdMeasure pV).real {η : V → Bool | ∀ x ∈ B' i, η x = true} =
        (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i, ω x = true} := fun i hi ↦ by
    rw [hreal_pre _ (measurableSet_forall_mem_finset (B' i))]
    congr 1; ext ω; exact hsub_iff i hi ω
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [prodJansonMean_def, prodJansonMean_def]
    exact Finset.sum_congr rfl h1
  · rw [prodJansonDelta_def, prodJansonDelta_def]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hcond : (j ≠ i ∧ ¬ Disjoint (B' i) (B' j)) ↔ (j ≠ i ∧ ¬ Disjoint (B i) (B j)) :=
      and_congr_right fun _ ↦ not_congr (hdisj_iff i hi j hj)
    split_ifs with hc' hc
    · rw [hreal_pre _ (measurableSet_forall_mem_finset _)]
      congr 1; ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_union,
        Finset.mem_preimage, Set.domRestrict_apply, Subtype.forall]
      refine ⟨fun h x hx ↦ ?_, fun h x _ hx ↦ h x hx⟩
      rcases hx with hxi | hxj
      · exact h x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩)) (Or.inl hxi)
      · exact h x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩)) (Or.inr hxj)
    · exact False.elim (by tauto)
    · exact False.elim (by tauto)
    · rfl
  · rw [hreal_pre _ (s.measurableSet_biInter fun i _ ↦
      (measurableSet_forall_mem_finset (B' i)).compl)]
    congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact forall₂_congr fun i hi ↦ not_congr (hsub_iff i hi ω)

private lemma boppana_spencer_step_mul {ι α : Type*} [Countable ι] [DecidableEq ι]
    (p : ι → unitInterval) (t : Finset α) (B : α → Finset ι) (a : α) :
    (bernoulliProdMeasure p).real ({ω : ι → Bool | ∀ x ∈ B a, ω x = true}ᶜ ∩
        ⋂ j ∈ t, {ω : ι → Bool | ∀ x ∈ B j, ω x = true}ᶜ) ≤
      (bernoulliProdMeasure p).real (⋂ j ∈ t, {ω : ι → Bool | ∀ x ∈ B j, ω x = true}ᶜ) *
        (1 - (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B a, ω x = true} +
          ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B a) (B j)),
            (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B a ∪ B j, ω x = true}) := by
  let E : α → Set (ι → Bool) := fun j ↦ {ω : ι → Bool | ∀ x ∈ B j, ω x = true}
  let W : Set (ι → Bool) := ⋂ j ∈ t, (E j)ᶜ
  by_cases hW0 : (bernoulliProdMeasure p).real W = 0
  · rw [hW0, zero_mul]
    exact (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans_eq hW0
  · have hW_pos : 0 < (bernoulliProdMeasure p).real W :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hW0)
    let t₁ : Finset α := t.filter (fun j ↦ Disjoint (B a) (B j))
    let t₂ : Finset α := t.filter (fun j ↦ ¬ Disjoint (B a) (B j))
    let D₁ : Set (ι → Bool) := ⋂ j ∈ t₁, (E j)ᶜ
    let D₂ : Set (ι → Bool) := ⋂ j ∈ t₂, (E j)ᶜ
    have hmE : ∀ j, MeasurableSet (E j) := fun j ↦ measurableSet_forall_mem_finset (B j)
    have hmD₁ : MeasurableSet D₁ := t₁.measurableSet_biInter fun j _ ↦ (hmE j).compl
    have hmD₂ : MeasurableSet D₂ := t₂.measurableSet_biInter fun j _ ↦ (hmE j).compl
    have hWD : W = D₁ ∩ D₂ := by
      ext ω
      simp only [W, D₁, D₂, t₁, t₂, Set.mem_iInter, Finset.mem_filter, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j hj.1, fun j hj ↦ h j hj.1⟩,
        fun ⟨h1, h2⟩ j hj ↦
          if hdj : Disjoint (B a) (B j) then h1 j ⟨hj, hdj⟩ else h2 j ⟨hj, hdj⟩⟩
    have hW_le_D₁ : (bernoulliProdMeasure p).real W ≤ (bernoulliProdMeasure p).real D₁ :=
      measureReal_mono (hWD ▸ Set.inter_subset_left) (measure_ne_top _ _)
    have hpart : (bernoulliProdMeasure p).real ((E a)ᶜ ∩ W) +
        (bernoulliProdMeasure p).real (E a ∩ W) = (bernoulliProdMeasure p).real W := by
      rw [Set.inter_comm (E a)ᶜ W, Set.inter_comm (E a) W, ← Set.sdiff_eq]
      linarith [measureReal_inter_add_sdiff (μ := bernoulliProdMeasure p) (s := W) (hmE a)]
    have hdiff : E a ∩ D₁ = (E a ∩ W) ∪ ((E a ∩ D₁) ∩ D₂ᶜ) := by
      ext ω; simp only [hWD, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto
    have hdisj_union : Disjoint (E a ∩ W) ((E a ∩ D₁) ∩ D₂ᶜ) := by
      rw [Set.disjoint_left]; rintro ω ⟨_, hW⟩ ⟨_, hD₂c⟩; rw [hWD] at hW; exact hD₂c hW.2
    have hadd_ED₁ : (bernoulliProdMeasure p).real (E a ∩ D₁) =
        (bernoulliProdMeasure p).real (E a ∩ W) +
          (bernoulliProdMeasure p).real ((E a ∩ D₁) ∩ D₂ᶜ) := by
      conv_lhs => rw [hdiff]
      exact measureReal_union hdisj_union (((hmE a).inter hmD₁).inter hmD₂.compl)
    have hind_Ea_D₁ : (bernoulliProdMeasure p).real (E a ∩ D₁) =
        (bernoulliProdMeasure p).real (E a) * (bernoulliProdMeasure p).real D₁ := by
      let v₁ : Set ι := (B a : Set ι)
      let v₂ : Set ι := ⋃ j ∈ t₁, (B j : Set ι)
      have hv12 : Disjoint v₁ v₂ := Set.disjoint_iUnion₂_right.mpr
        fun j hj ↦ Finset.disjoint_coe.mpr (Finset.mem_filter.mp hj).2
      have hind := indepFun_domRestrict_bernoulliProdMeasure p hv12
      let B₁ : Finset v₁ := (B a).preimage Subtype.val Subtype.val_injective.injOn
      let B₂ : α → Finset v₂ := fun j ↦ (B j).preimage Subtype.val Subtype.val_injective.injOn
      let Ea' : Set (v₁ → Bool) := {ξ : v₁ → Bool | ∀ x ∈ B₁, ξ x = true}
      let D₁' : Set (v₂ → Bool) := ⋂ j ∈ t₁, {ξ : v₂ → Bool | ∀ x ∈ B₂ j, ξ x = true}ᶜ
      have hmEa' : MeasurableSet Ea' := measurableSet_forall_mem_finset B₁
      have hmD₁' : MeasurableSet D₁' :=
        t₁.measurableSet_biInter fun j _ ↦ (measurableSet_forall_mem_finset (B₂ j)).compl
      have hEa_pre : (fun ω : ι → Bool ↦ v₁.domRestrict ω) ⁻¹' Ea' = E a := by
        ext ω
        simp only [Ea', E, B₁, v₁, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_preimage,
          Set.domRestrict_apply, Subtype.forall]
        exact ⟨fun h x hx ↦ h x hx hx, fun h x _ hx ↦ h x hx⟩
      have hD₁_pre : (fun ω : ι → Bool ↦ v₂.domRestrict ω) ⁻¹' D₁' = D₁ := by
        ext ω
        simp only [D₁', D₁, E, B₂, v₂, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_ofPred_eq, Finset.mem_preimage, Set.domRestrict_apply, Subtype.forall]
        refine forall₂_congr fun j hj ↦ not_congr
          ⟨fun h x hx ↦ h x (Set.mem_biUnion hj hx) hx, fun h x _ hx ↦ h x hx⟩
      have hprob := hind.measure_inter_preimage_eq_mul Ea' D₁' hmEa' hmD₁'
      rw [hEa_pre, hD₁_pre] at hprob
      rw [measureReal_def, hprob, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hD₂c : (E a ∩ D₁) ∩ D₂ᶜ = ⋃ j ∈ t₂, ((E a ∩ E j) ∩ D₁) := by
      ext ω
      simp only [D₂, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter, not_forall,
        not_not, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨ha, h1⟩, j, hj, he⟩ ↦ ⟨j, hj, ⟨ha, he⟩, h1⟩,
        fun ⟨j, hj, ⟨ha, he⟩, h1⟩ ↦ ⟨⟨ha, h1⟩, j, hj, he⟩⟩
    have hunion_le : (bernoulliProdMeasure p).real ((E a ∩ D₁) ∩ D₂ᶜ) ≤
        ∑ j ∈ t₂, (bernoulliProdMeasure p).real ((E a ∩ E j) ∩ D₁) := by
      rw [hD₂c]; exact measureReal_biUnion_finset_le _ _
    have hfkg_each : ∀ j ∈ t₂,
        (bernoulliProdMeasure p).real ((E a ∩ E j) ∩ D₁) ≤
          (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B a ∪ B j, ω x = true} *
            (bernoulliProdMeasure p).real D₁ := fun j _ ↦ by
      have hEaEj : E a ∩ E j = {ω : ι → Bool | ∀ x ∈ B a ∪ B j, ω x = true} := by
        ext ω
        simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ x hx ↦ hx.elim (h1 x) (h2 x),
          fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩⟩
      rw [hEaEj]
      exact bernoulliProdMeasure_real_inter_le_mul_of_isUpperSet_of_isLowerSet p
        (isUpperSet_forall_mem_finset (B a ∪ B j))
        (isLowerSet_iInter₂ fun k _ ↦ (isUpperSet_forall_mem_finset (B k)).compl)
        (measurableSet_forall_mem_finset (B a ∪ B j)) hmD₁
    have hsum_le : (bernoulliProdMeasure p).real ((E a ∩ D₁) ∩ D₂ᶜ) ≤
        (∑ j ∈ t₂,
          (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B a ∪ B j, ω x = true}) *
          (bernoulliProdMeasure p).real D₁ :=
      hunion_le.trans ((Finset.sum_le_sum hfkg_each).trans (by rw [Finset.sum_mul]))
    set S₂ := ∑ j ∈ t₂,
      (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B a ∪ B j, ω x = true}
    by_cases hpos_diff : 0 ≤ (bernoulliProdMeasure p).real (E a) - S₂
    · have hlow_W : ((bernoulliProdMeasure p).real (E a) - S₂) *
          (bernoulliProdMeasure p).real W ≤
          (bernoulliProdMeasure p).real (E a ∩ W) :=
        (mul_le_mul_of_nonneg_left hW_le_D₁ hpos_diff).trans (by linarith)
      linarith
    · push Not at hpos_diff
      have hge1 : 1 ≤ 1 - (bernoulliProdMeasure p).real (E a) + S₂ := by linarith
      have hleW : (bernoulliProdMeasure p).real ((E a)ᶜ ∩ W) ≤
          (bernoulliProdMeasure p).real W :=
        measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      calc (bernoulliProdMeasure p).real ((E a)ᶜ ∩ W)
          ≤ (bernoulliProdMeasure p).real W * 1 := by linarith
        _ ≤ (bernoulliProdMeasure p).real W *
              (1 - (bernoulliProdMeasure p).real (E a) + S₂) :=
            mul_le_mul_of_nonneg_left hge1 hW_pos.le

private lemma prodJansonDelta_eq_sum_filter {ι α : Type*} [DecidableEq α] [DecidableEq ι]
    (p : ι → unitInterval) (s : Finset α) (B : α → Finset ι) :
    prodJansonDelta p s B =
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
        (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i ∪ B j, ω x = true} := by
  rw [prodJansonDelta_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hc
  · congr 2; ext ω; simp only [Finset.mem_union]
  · rfl

private lemma prodJansonDelta_insert_eq {ι α : Type*} [DecidableEq α] [DecidableEq ι]
    (p : ι → unitInterval) {a : α} {t : Finset α} (hat : a ∉ t) (B : α → Finset ι)
    {Sh : ℝ} (hSh : 2 * Sh = prodJansonDelta p t B) :
    2 * (Sh + ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B a) (B j)),
        (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B a ∪ B j, ω x = true}) =
      prodJansonDelta p (insert a t) B := by
  rw [prodJansonDelta_eq_sum_filter] at hSh ⊢
  simp_rw [Finset.sum_filter] at hSh ⊢
  rw [Finset.sum_insert hat, Finset.sum_insert hat]
  simp only [ne_self_iff_false, false_and, ↓reduceIte, zero_add]
  have ha_sum : (∑ j ∈ t, if j ≠ a ∧ ¬ Disjoint (B a) (B j) then
        (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B a ∪ B j, ω x = true} else 0) =
      ∑ j ∈ t, if ¬ Disjoint (B a) (B j) then
        (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B a ∪ B j, ω x = true} else 0 :=
    Finset.sum_congr rfl fun j hjt ↦ by
      have hne : j ≠ a := fun heq ↦ hat (heq ▸ hjt)
      simp [hne]
  have h_each : ∀ i ∈ t,
      (∑ j ∈ insert a t, if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
        (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i ∪ B j, ω x = true} else 0) =
      (∑ j ∈ t, if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
        (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i ∪ B j, ω x = true} else 0) +
      if ¬ Disjoint (B a) (B i) then
        (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B a ∪ B i, ω x = true} else 0 :=
    fun i hit ↦ by
      rw [Finset.sum_insert hat]
      have hne : a ≠ i := fun heq ↦ hat (heq ▸ hit)
      by_cases hdj : Disjoint (B a) (B i)
      · have hdj' : Disjoint (B i) (B a) := hdj.symm; simp [hdj, hdj']
      · have hdj' : ¬ Disjoint (B i) (B a) := fun h ↦ hdj h.symm
        simp [hne, hdj, hdj', Finset.union_comm (B i) (B a), add_comm]
  rw [ha_sum, Finset.sum_congr rfl h_each, Finset.sum_add_distrib]
  linarith

/-! ### 3. Heterogeneous Janson lower-tail inequalities -/

/-- **Heterogeneous Janson inequality (1): Harris–FKG lower bound** over an arbitrary index type
$\iota$. -/
theorem prodJanson_lower_bound {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    (∏ i ∈ s, (1 - (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i, ω x = true})) ≤
      (bernoulliProdMeasure p).real (⋂ i ∈ s, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) := by
  classical
  let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
  let _ : Finite V := (s.biUnion B).finite_toSet.to_subtype
  let pV : V → unitInterval := fun x ↦ p x
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  obtain ⟨h1, -, -, h4⟩ := pullback_to_finite_union p s B
  have hprod : ∏ i ∈ s, (1 - (bernoulliProdMeasure p).real
        {ω : ι → Bool | ∀ x ∈ B i, ω x = true}) =
      ∏ i ∈ s, (1 - (bernoulliProdMeasure pV).real
        {η : V → Bool | ∀ x ∈ B' i, η x = true}) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [h1 i hi]
  have hinter : (bernoulliProdMeasure pV).real
        (⋂ i ∈ s, {η : V → Bool | ∀ x ∈ B' i, η x = true}ᶜ) =
      1 - (bernoulliProdMeasure pV).real
        (⋃ i ∈ s, {η : V → Bool | ∀ x ∈ B' i, η x = true}) := by
    have hmU : MeasurableSet (⋃ i ∈ s, {η : V → Bool | ∀ x ∈ B' i, η x = true}) :=
      s.measurableSet_biUnion fun i _ ↦ measurableSet_forall_mem_finset (B' i)
    rw [← Set.compl_iUnion₂, probReal_compl_eq_one_sub hmU]
  rw [hprod, ← h4, hinter]
  exact prod_one_sub_le_one_sub_bernoulliProdMeasure_biUnion_of_isUpperSet pV s
    (fun i _ ↦ isUpperSet_forall_mem_finset (B' i))
    (fun i _ ↦ measurableSet_forall_mem_finset (B' i))

/-- **Heterogeneous Janson inequality (2): Boppana–Spencer multiplicative upper bound** over an
arbitrary index type $\iota$. -/
theorem prodJanson_boppana_spencer_le {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) {ε : ℝ} (hε : ε < 1)
    (hBε : ∀ i ∈ s, (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i, ω x = true} ≤ ε) :
    (bernoulliProdMeasure p).real (⋂ i ∈ s, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) ≤
      (∏ i ∈ s, (1 - (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i, ω x = true})) *
        Real.exp (prodJansonDelta p s B / (2 * (1 - ε))) := by
  classical
  let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
  let _ : Finite V := (s.biUnion B).finite_toSet.to_subtype
  let pV : V → unitInterval := fun x ↦ p x
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  obtain ⟨h1, -, h3, h4⟩ := pullback_to_finite_union p s B
  let E' : α → Set (V → Bool) := fun i ↦ {η : V → Bool | ∀ x ∈ B' i, η x = true}
  have hprod : ∏ i ∈ s, (1 - (bernoulliProdMeasure p).real
        {ω : ι → Bool | ∀ x ∈ B i, ω x = true}) =
      ∏ i ∈ s, (1 - (bernoulliProdMeasure pV).real (E' i)) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [h1 i hi]
  rw [← h4, hprod, ← h3]
  have hB'ε : ∀ i ∈ s, (bernoulliProdMeasure pV).real (E' i) ≤ ε :=
    fun i hi ↦ (h1 i hi).trans_le (hBε i hi)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have hind_finset : ∀ K : Finset α, K ⊆ s →
      ∃ S_half : ℝ, 2 * S_half = prodJansonDelta pV K B' ∧
        (bernoulliProdMeasure pV).real (⋂ i ∈ K, (E' i)ᶜ) ≤
          (∏ i ∈ K, (1 - (bernoulliProdMeasure pV).real (E' i))) *
            Real.exp (S_half / (1 - ε)) := by
    intro K
    induction K using Finset.induction with
    | empty => intro _; exact ⟨0, by simp, by simp [probReal_univ]⟩
    | insert a t hat ih =>
      intro hKt
      have ht_s : t ⊆ s := fun j hj ↦ hKt (Finset.mem_insert_of_mem hj)
      obtain ⟨Sh, hSh_eq, hSh_le⟩ := ih ht_s
      let stepSum : ℝ := ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B' a) (B' j)),
        (bernoulliProdMeasure pV).real {η : V → Bool | ∀ x ∈ B' a ∪ B' j, η x = true}
      refine ⟨Sh + stepSum, prodJansonDelta_insert_eq pV hat B' hSh_eq, ?_⟩
      let pa := (bernoulliProdMeasure pV).real (E' a)
      have h1pa_pos : 0 < 1 - pa := by linarith [hB'ε a (hKt (Finset.mem_insert_self a t))]
      have hstep_nn : 0 ≤ stepSum := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      have hfac_le : 1 - pa + stepSum ≤ (1 - pa) * Real.exp (stepSum / (1 - ε)) := by
        have hexp : 1 + stepSum / (1 - pa) ≤ Real.exp (stepSum / (1 - ε)) :=
          le_trans (by linarith [Real.add_one_le_exp (stepSum / (1 - pa))])
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hstep_nn h1ε
              (by linarith [hB'ε a (hKt (Finset.mem_insert_self a t))])))
        have hmul := mul_le_mul_of_nonneg_left hexp h1pa_pos.le
        rwa [show (1 - pa) * (1 + stepSum / (1 - pa)) = 1 - pa + stepSum by
          field_simp [h1pa_pos.ne']] at hmul
      rw [Finset.set_biInter_insert, Finset.prod_insert hat]
      calc (bernoulliProdMeasure pV).real ((E' a)ᶜ ∩ ⋂ i ∈ t, (E' i)ᶜ)
          ≤ (bernoulliProdMeasure pV).real (⋂ i ∈ t, (E' i)ᶜ) *
              (1 - pa + stepSum) := boppana_spencer_step_mul pV t B' a
        _ ≤ ((∏ i ∈ t, (1 - (bernoulliProdMeasure pV).real (E' i))) *
              Real.exp (Sh / (1 - ε))) * ((1 - pa) * Real.exp (stepSum / (1 - ε))) :=
            mul_le_mul hSh_le hfac_le (by linarith)
              (mul_nonneg (Finset.prod_nonneg fun i hi ↦
                sub_nonneg.mpr ((hB'ε i (ht_s hi)).trans hε.le)) (Real.exp_pos _).le)
        _ = ((1 - pa) * ∏ i ∈ t, (1 - (bernoulliProdMeasure pV).real (E' i))) *
              Real.exp ((Sh + stepSum) / (1 - ε)) := by rw [add_div, Real.exp_add]; ring
  obtain ⟨S_half, hSh_eq, hSh_le⟩ := hind_finset s Finset.Subset.rfl
  rwa [show S_half / (1 - ε) = prodJansonDelta pV s B' / (2 * (1 - ε)) by
    rw [← hSh_eq]; field_simp [h1ε.ne']] at hSh_le

/-- **Heterogeneous Janson inequality (3): first exponential upper bound** over an arbitrary index
type $\iota$. -/
theorem prodJanson_exp_sub_half_delta_le {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    (bernoulliProdMeasure p).real (⋂ i ∈ s, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) ≤
      Real.exp (-prodJansonMean p s B + prodJansonDelta p s B / 2) := by
  classical
  let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
  let _ : Finite V := (s.biUnion B).finite_toSet.to_subtype
  let pV : V → unitInterval := fun x ↦ p x
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  obtain ⟨-, h2, h3, h4⟩ := pullback_to_finite_union p s B
  rw [← h4, ← h2, ← h3]
  let E' : α → Set (V → Bool) := fun i ↦ {η : V → Bool | ∀ x ∈ B' i, η x = true}
  have hind_finset : ∀ K : Finset α,
      ∃ S_half : ℝ, 2 * S_half = prodJansonDelta pV K B' ∧
        (bernoulliProdMeasure pV).real (⋂ i ∈ K, (E' i)ᶜ) ≤
          Real.exp (-prodJansonMean pV K B' + S_half) := by
    intro K
    induction K using Finset.induction with
    | empty => exact ⟨0, by simp, by simp [probReal_univ]⟩
    | insert a t hat ih =>
      obtain ⟨Sh, hSh_eq, hSh_le⟩ := ih
      let stepSum : ℝ := ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B' a) (B' j)),
        (bernoulliProdMeasure pV).real {η : V → Bool | ∀ x ∈ B' a ∪ B' j, η x = true}
      refine ⟨Sh + stepSum, prodJansonDelta_insert_eq pV hat B' hSh_eq, ?_⟩
      let pa := (bernoulliProdMeasure pV).real (E' a)
      have hpa_le1 : pa ≤ 1 := measureReal_le_one
      have hstep_nn : 0 ≤ stepSum := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      have hfac_exp : 1 - pa + stepSum ≤ Real.exp (-pa + stepSum) := by
        linarith [Real.add_one_le_exp (-pa + stepSum)]
      rw [Finset.set_biInter_insert, prodJansonMean_def, Finset.sum_insert hat,
        ← prodJansonMean_def]
      calc (bernoulliProdMeasure pV).real ((E' a)ᶜ ∩ ⋂ i ∈ t, (E' i)ᶜ)
          ≤ (bernoulliProdMeasure pV).real (⋂ i ∈ t, (E' i)ᶜ) *
              (1 - pa + stepSum) := boppana_spencer_step_mul pV t B' a
        _ ≤ Real.exp (-prodJansonMean pV t B' + Sh) * Real.exp (-pa + stepSum) :=
            mul_le_mul hSh_le hfac_exp (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-(pa + prodJansonMean pV t B') + (Sh + stepSum)) := by
            rw [← Real.exp_add]; congr 1; ring
  obtain ⟨S_half, hSh_eq, hSh_le⟩ := hind_finset s
  rwa [show S_half = prodJansonDelta pV s B' / 2 by linarith] at hSh_le

private lemma exists_subset_subsample_le {α : Type*} (s : Finset α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : α → ℝ) (d : α → α → ℝ) :
    ∃ J ⊆ s,
      -(∑ i ∈ J, m i) +
          (by classical exact ∑ i ∈ J, ∑ j ∈ J with j ≠ i, d i j) / 2 ≤
        -q * (∑ i ∈ s, m i) +
          q ^ 2 * (by classical exact ∑ i ∈ s, ∑ j ∈ s with j ≠ i, d i j) / 2 := by
  classical
  let qI : unitInterval := ⟨q, hq0, hq1⟩
  let Pq : Measure (s → Bool) := bernoulliProdMeasure (fun _ : s ↦ qI)
  let ind1 : s → (s → Bool) → ℝ := fun x ω ↦ if ω x = true then 1 else 0
  let ind2 : s → s → (s → Bool) → ℝ := fun x y ω ↦ if ω x = true ∧ ω y = true then 1 else 0
  have h_ind1 : ∀ x : s, ∫ ω, ind1 x ω ∂Pq = q := fun x ↦ by
    have hm : MeasurableSet {ω : s → Bool | ω x = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply x)
    have heq : ind1 x = {ω : s → Bool | ω x = true}.indicator (1 : (s → Bool) → ℝ) := by
      ext ω; by_cases h : ω x = true <;> simp [ind1, h]
    rw [heq, integral_indicator_one hm]
    exact bernoulliProdMeasure_real_eval_true (fun _ : s ↦ qI) x
  have h_ind2 : ∀ x y : s, y ≠ x → ∫ ω, ind2 x y ω ∂Pq = q ^ 2 := fun x y hxy ↦ by
    have heq : ind2 x y =
        {ω : s → Bool | ∀ z ∈ ({x, y} : Finset s), ω z = true}.indicator
          (1 : (s → Bool) → ℝ) := by
      ext ω; by_cases hx : ω x = true <;> by_cases hy : ω y = true <;> simp [ind2, hx, hy]
    rw [heq, integral_indicator_one (measurableSet_forall_mem_finset _),
      bernoulliProdMeasure_real_forall_mem_finset, Finset.prod_pair hxy.symm]
    change q * q = q ^ 2; ring
  let Φ : (s → Bool) → ℝ := fun ω ↦
    -(∑ x : s, m x * ind1 x ω) +
      (∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * ind2 x y ω) / 2
  have hint_Φ : ∫ ω, Φ ω ∂Pq =
      -q * (∑ i ∈ s, m i) + q ^ 2 * (∑ i ∈ s, ∑ j ∈ s with j ≠ i, d i j) / 2 := by
    dsimp only [Φ]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_neg, integral_div,
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    congr 1
    · simp_rw [integral_const_mul, h_ind1, ← Finset.sum_mul, Finset.sum_coe_sort s]; ring
    · congr 1
      simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul]
      have h2 : (∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * ∫ ω, ind2 x y ω ∂Pq) =
          q ^ 2 * ∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y hy ↦ by
          rw [h_ind2 x y (Finset.mem_filter.mp hy).2, mul_comm]
      rw [h2]
      congr 1
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, Subtype.val_injective.ne hyx]
  obtain ⟨ω₀, -, hmin⟩ := Finset.exists_min_image Finset.univ Φ Finset.univ_nonempty
  have hω₀ : Φ ω₀ ≤ ∫ ω, Φ ω ∂Pq := by
    have hle : ∫ _, Φ ω₀ ∂Pq ≤ ∫ ω, Φ ω ∂Pq :=
      integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ hmin ω (Finset.mem_univ ω)
    simpa [probReal_univ] using hle
  let Jsub : Finset s := Finset.univ.filter (fun x : s ↦ ω₀ x = true)
  let J : Finset α := Jsub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJs : J ⊆ s := fun a ha ↦ by rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩; exact x.property
  refine ⟨J, hJs, ?_⟩
  have hval_eq : -(∑ i ∈ J, m i) + (∑ i ∈ J, ∑ j ∈ J with j ≠ i, d i j) / 2 = Φ ω₀ := by
    dsimp only [Φ, J, Jsub, ind1, ind2]
    congr 1
    · congr 1
      rw [Finset.sum_map, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [Function.Embedding.coeFn_mk]; split_ifs <;> ring
    · congr 1
      rw [Finset.sum_map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [Function.Embedding.coeFn_mk]
      cases hx : ω₀ x
      · simp
      · simp only [↓reduceIte, true_and]
        rw [Finset.sum_filter, Finset.sum_map, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [Function.Embedding.coeFn_mk]
        by_cases hyx : y = x
        · subst hyx; simp [hx]
        · have hval : (y : α) ≠ (x : α) := Subtype.val_injective.ne hyx
          cases hy : ω₀ y <;> simp [hyx, hval]
  rw [hval_eq, ← hint_Φ]
  exact hω₀

/-- **Heterogeneous Janson inequality (4a): large-$\Delta$ subsampling bound** over an arbitrary
index type $\iota$. -/
theorem prodJanson_exp_sq_div_two_delta_le {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι)
    (hΔ_pos : 0 < prodJansonDelta p s B) (hμ_le : prodJansonMean p s B ≤ prodJansonDelta p s B) :
    (bernoulliProdMeasure p).real (⋂ i ∈ s, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) ≤
      Real.exp (-(prodJansonMean p s B) ^ 2 / (2 * prodJansonDelta p s B)) := by
  classical
  set μ := prodJansonMean p s B
  set Δ := prodJansonDelta p s B
  let q : ℝ := μ / Δ
  have hq0 : 0 ≤ q := div_nonneg (prodJansonMean_nonneg p s B) hΔ_pos.le
  have hq1 : q ≤ 1 := (div_le_one hΔ_pos).mpr hμ_le
  let m : α → ℝ := fun i ↦ (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i, ω x = true}
  let d : α → α → ℝ := fun i j ↦
    if ¬ Disjoint (B i) (B j) then
      (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ x ∈ B i ∪ B j, ω x = true}
    else 0
  obtain ⟨J, hJs, hJ_le⟩ := exists_subset_subsample_le s hq0 hq1 m d
  have hd_eq : ∀ K : Finset α,
      (∑ i ∈ K, ∑ j ∈ K with j ≠ i, d i j) = prodJansonDelta p K B := fun K ↦ by
    rw [prodJansonDelta_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [d]; split_ifs with h1 h2 h3 <;> tauto
  have hm_eq : ∀ K : Finset α, (∑ i ∈ K, m i) = prodJansonMean p K B := fun K ↦ by
    rw [prodJansonMean_def]
  rw [hd_eq J, hd_eq s, hm_eq J, hm_eq s] at hJ_le
  have hq_opt : -q * μ + q ^ 2 * Δ / 2 = -μ ^ 2 / (2 * Δ) := by
    dsimp only [q]; field_simp [hΔ_pos.ne']; ring
  rw [hq_opt] at hJ_le
  have hmono : (bernoulliProdMeasure p).real (⋂ i ∈ s, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) ≤
      (bernoulliProdMeasure p).real (⋂ i ∈ J, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω; simp only [Set.mem_iInter] at hω ⊢
    exact fun i hi ↦ hω i (hJs hi)
  exact hmono.trans ((prodJanson_exp_sub_half_delta_le p J B).trans (Real.exp_le_exp.mpr hJ_le))

/-- **Heterogeneous Janson inequality (4b): unified unconditional exponential bound** over an
arbitrary index type $\iota$. -/
theorem prodJanson_exp_sq_div_le {ι α : Type*} (p : ι → unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    (bernoulliProdMeasure p).real (⋂ i ∈ s, {ω : ι → Bool | ∀ x ∈ B i, ω x = true}ᶜ) ≤
      Real.exp (-(prodJansonMean p s B) ^ 2 /
        (2 * (prodJansonMean p s B + prodJansonDelta p s B))) := by
  set μ := prodJansonMean p s B
  set Δ := prodJansonDelta p s B
  have hμ0 : 0 ≤ μ := prodJansonMean_nonneg p s B
  have hΔ0 : 0 ≤ Δ := prodJansonDelta_nonneg p s B
  by_cases hμ_zero : μ = 0
  · rw [hμ_zero]; simp
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ_zero)
    have hden_pos : 0 < 2 * (μ + Δ) := by positivity
    by_cases hle : μ ≤ Δ
    · have hΔ_pos : 0 < Δ := hμ_pos.trans_le hle
      refine (prodJanson_exp_sq_div_two_delta_le p s B hΔ_pos hle).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) (by linarith)
    · push Not at hle
      refine (prodJanson_exp_sub_half_delta_le p s B).trans (Real.exp_le_exp.mpr ?_)
      rw [le_div_iff₀ hden_pos]
      nlinarith [sq_nonneg (μ - Δ)]

end HeterogeneousJanson

/-! ### 4. Heterogeneous strict-correlation and sharpness witnesses -/

section NonVacuityWitnesses

-- Positive strict-correlation heterogeneous Janson witness on `Fin 3` with distinct coordinate
-- probabilities `p = (1/4, 1/2, 3/4)`: the overlapping pair `B_0 = {0, 1}`, `B_1 = {1, 2}`
-- satisfies `Δ = 3/16 > 0`, strict FKG gap `35/64 < 19/32`, and Janson's bound `< 1`.
example :
    ∃ (p : Fin 3 → unitInterval) (B : Fin 2 → Finset (Fin 3)),
      Function.Injective p ∧
      0 < prodJansonDelta p Finset.univ B ∧
      (∏ i : Fin 2, (1 - (bernoulliProdMeasure p).real
          {ω : Fin 3 → Bool | ∀ x ∈ B i, ω x = true})) <
        (bernoulliProdMeasure p).real
          (⋂ i : Fin 2, {ω : Fin 3 → Bool | ∀ x ∈ B i, ω x = true}ᶜ) ∧
      Real.exp (-(prodJansonMean p Finset.univ B) ^ 2 /
          (2 * (prodJansonMean p Finset.univ B +
            prodJansonDelta p Finset.univ B))) < 1 := by
  let p0 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p1 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p2 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let p : Fin 3 → unitInterval := ![p0, p1, p2]
  let B : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
  have hpinj : Function.Injective p := by
    intro i j hij
    have hval : (p i : ℝ) = (p j : ℝ) := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (dsimp [p, p0, p1, p2] at hval; norm_num at hval)
  have hnd01 : ¬ Disjoint (B 0) (B 1) := by decide
  have hnd10 : ¬ Disjoint (B 1) (B 0) := by decide
  have hP0 : (bernoulliProdMeasure p).real {ω : Fin 3 → Bool | ∀ x ∈ B 0, ω x = true} =
      1 / 8 := by
    rw [bernoulliProdMeasure_real_forall_mem_finset]; simp [B, p, p0, p1]; norm_num
  have hP1 : (bernoulliProdMeasure p).real {ω : Fin 3 → Bool | ∀ x ∈ B 1, ω x = true} =
      3 / 8 := by
    rw [bernoulliProdMeasure_real_forall_mem_finset]; simp [B, p, p1, p2]; norm_num
  have hP01 : (bernoulliProdMeasure p).real
      {ω : Fin 3 → Bool | ∀ x ∈ B 0 ∪ B 1, ω x = true} = 3 / 32 := by
    rw [bernoulliProdMeasure_real_forall_mem_finset,
      show B 0 ∪ B 1 = (Finset.univ : Finset (Fin 3)) from by decide, Fin.prod_univ_three]
    norm_num [p, p0, p1, p2]
  have hμ : prodJansonMean p Finset.univ B = 1 / 2 := by
    rw [prodJansonMean_def, Fin.sum_univ_two, hP0, hP1]; norm_num
  have hΔ : prodJansonDelta p Finset.univ B = 3 / 16 := by
    rw [prodJansonDelta_eq_sum_prod, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      ite_eq_of_false (fun h ↦ h.1 rfl), ite_eq_of_true ⟨by decide, hnd01⟩,
      ite_eq_of_true ⟨by decide, hnd10⟩, ite_eq_of_false (fun h ↦ h.1 rfl),
      show (B 0 ∪ B 1 : Finset (Fin 3)) = Finset.univ from by decide,
      show (B 1 ∪ B 0 : Finset (Fin 3)) = Finset.univ from by decide, Fin.prod_univ_three]
    norm_num [p, p0, p1, p2]
  refine ⟨p, B, hpinj, by linarith, ?_, ?_⟩
  · have hlhs : (∏ i : Fin 2, (1 - (bernoulliProdMeasure p).real
        {ω : Fin 3 → Bool | ∀ x ∈ B i, ω x = true})) = 35 / 64 := by
      rw [Fin.prod_univ_two, hP0, hP1]; norm_num
    let E0 : Set (Fin 3 → Bool) := {ω | ∀ x ∈ B 0, ω x = true}
    let E1 : Set (Fin 3 → Bool) := {ω | ∀ x ∈ B 1, ω x = true}
    have hm0 : MeasurableSet E0 := measurableSet_forall_mem_finset (B 0)
    have hm1 : MeasurableSet E1 := measurableSet_forall_mem_finset (B 1)
    have hinter_eq : (⋂ i : Fin 2, {ω : Fin 3 → Bool | ∀ x ∈ B i, ω x = true}ᶜ) =
        (E0 ∪ E1)ᶜ := by
      ext ω; simp [Fin.forall_fin_two, E0, E1]
    have hE01 : E0 ∩ E1 = {ω : Fin 3 → Bool | ∀ x ∈ B 0 ∪ B 1, ω x = true} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, E0, E1]
      exact ⟨fun ⟨h1, h2⟩ x hx ↦ hx.elim (h1 x) (h2 x),
        fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩⟩
    have hunion : (bernoulliProdMeasure p).real (E0 ∪ E1) = 13 / 32 := by
      have hinc := measureReal_union_add_inter (μ := bernoulliProdMeasure p) (s := E0) hm1
      rw [hP0, hP1, hE01, hP01] at hinc; linarith
    have hrhs : (bernoulliProdMeasure p).real
        (⋂ i : Fin 2, {ω : Fin 3 → Bool | ∀ x ∈ B i, ω x = true}ᶜ) = 19 / 32 := by
      rw [hinter_eq, probReal_compl_eq_one_sub (hm0.union hm1), hunion]; norm_num
    rw [hlhs, hrhs]; norm_num
  · rw [hμ, hΔ, Real.exp_lt_one_iff]; norm_num

/-- Sharpness witness for the factor of $2$ in `prodJanson_exp_sq_div_two_delta_le`: on
`Fin 4` with $p_0 = 1/2$, $p_1 = p_2 = p_3 = 9/10$, and $B = (\{0,1\}, \{0,2\}, \{0,3\})$,
we have $\mu = 27/20 \le \Delta = 243/100$, while the non-occurrence probability is
$1001/2000 > 1/2 > \exp(-3/4) = \exp(-\mu^2/\Delta)$. -/
theorem exists_nontrivial_heterogeneous_prodJanson_counterexample :
    ∃ (p : Fin 4 → unitInterval) (B : Fin 3 → Finset (Fin 4)),
      prodJansonMean p Finset.univ B = 27 / 20 ∧
      prodJansonDelta p Finset.univ B = 243 / 100 ∧
      prodJansonMean p Finset.univ B ≤ prodJansonDelta p Finset.univ B ∧
      Real.exp (-(prodJansonMean p Finset.univ B) ^ 2 / prodJansonDelta p Finset.univ B) <
        (bernoulliProdMeasure p).real
          (⋂ i : Fin 3, {ω : Fin 4 → Bool | ∀ x ∈ B i, ω x = true}ᶜ) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let nineTenths : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  let p : Fin 4 → unitInterval := ![half, nineTenths, nineTenths, nineTenths]
  let B : Fin 3 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 3}]
  have hμ : prodJansonMean p Finset.univ B = 27 / 20 := by
    rw [prodJansonMean_eq_sum_prod, Fin.sum_univ_three]
    have hB : ∀ i : Fin 3, ∏ x ∈ B i, (p x : ℝ) = 9 / 20 := fun i ↦ by
      fin_cases i <;> simp [B, p, half, nineTenths] <;> norm_num
    rw [hB 0, hB 1, hB 2]; norm_num
  have hΔ : prodJansonDelta p Finset.univ B = 243 / 100 := by
    rw [prodJansonDelta_eq_sum_prod]
    trans ∑ i : Fin 3, ∑ j : Fin 3, if j = i then (0 : ℝ) else 81 / 200
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      fin_cases i <;> fin_cases j <;>
        first
        | (rw [ite_eq_of_false (fun h ↦ h.1 rfl)]; simp)
        | (rw [ite_eq_of_true ⟨by decide, by decide⟩,
             ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))];
           simp [B, p, half, nineTenths]; norm_num)
    · simp [Fin.sum_univ_three]; norm_num
  refine ⟨p, B, hμ, hΔ, by linarith, ?_⟩
  let A₀ : Set (Fin 4 → Bool) := {ω | ω 0 = false}
  let ω₀ : Fin 4 → Bool := ![true, false, false, false]
  have hev_eq : (⋂ i : Fin 3, {ω : Fin 4 → Bool | ∀ x ∈ B i, ω x = true}ᶜ) = A₀ ∪ {ω₀} := by
    have hmem : ∀ i : Fin 3, (0 : Fin 4) ∈ B i ∧ i.succ ∈ B i := by decide
    have hsub : ∀ i : Fin 3, ∀ x ∈ B i, x = 0 ∨ x = i.succ := by decide
    ext ω
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_singleton_iff, A₀]
    constructor
    · intro h
      cases h0 : ω 0
      · exact Or.inl rfl
      · right
        have hsucc : ∀ i : Fin 3, ω i.succ = false := fun i ↦ by
          by_contra hb
          have hb' : ω i.succ = true := Bool.eq_true_of_not_eq_false hb
          exact h i fun x hx ↦ (hsub i x hx).elim (fun h1 ↦ h1 ▸ h0) (fun h2 ↦ h2 ▸ hb')
        exact funext (Fin.cases (by simp [ω₀, h0])
          (fun i ↦ by rw [hsucc i]; fin_cases i <;> rfl))
    · rintro (h0 | rfl) i hi
      · exact Bool.false_ne_true (h0 ▸ hi 0 (hmem i).1)
      · exact Bool.false_ne_true (by
          have hval := hi i.succ (hmem i).2
          fin_cases i <;> simp [ω₀] at hval)
  have hdisj : Disjoint A₀ {ω₀} :=
    Set.disjoint_singleton_right.mpr (by intro h; change ω₀ 0 = false at h; simp [ω₀] at h)
  have hA0_prob : (bernoulliProdMeasure p).real A₀ = 1 / 2 := by
    change (bernoulliProdMeasure p).real {ω : Fin 4 → Bool | ω 0 = false} = 1 / 2
    rw [bernoulliProdMeasure_real_eval_false]; norm_num [p, half]
  have hsing_prob : (bernoulliProdMeasure p).real {ω₀} = 1 / 2000 := by
    rw [bernoulliProdMeasure_real_singleton, Fin.prod_univ_four]
    simp [ω₀, p, half, nineTenths]; norm_num
  have hprob : (bernoulliProdMeasure p).real
      (⋂ i : Fin 3, {ω : Fin 4 → Bool | ∀ x ∈ B i, ω x = true}ᶜ) = 1001 / 2000 := by
    rw [hev_eq, measureReal_union hdisj (measurableSet_singleton ω₀), hA0_prob, hsing_prob]
    norm_num
  have hexp_gt : (2 : ℝ) < Real.exp (3 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 3
    have hval : ∑ k ∈ Finset.range 3, ((3 / 4 : ℝ) ^ k / (k.factorial : ℝ)) = 65 / 32 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hexp_lt : Real.exp (-(27 / 20 : ℝ) ^ 2 / (243 / 100)) < 1 / 2 := by
    rw [show -(27 / 20 : ℝ) ^ 2 / (243 / 100) = -(3 / 4 : ℝ) from by norm_num,
      Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  rw [hμ, hΔ, hprob]; linarith

end NonVacuityWitnesses

end ProbabilityTheory
