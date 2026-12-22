module

public import PaperLib.Probability.GroupTesting.InstanceLowerBounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Random $d$-Uniform Hypergraphs and Phase Transitions for Adaptive Group Testing

This module develops the finite binomial random $d$-uniform hypergraph model $G_r(n, d)$ on
`Fin n`, phase transitions for its expected edge count, dense-clique and sparse-regime
bounds, and averaged dense lower bounds, using only standard Lean axioms:

1. **Random $d$-uniform hypergraph $G_r(n, d)$**:
   `ProbabilityTheory.randomUniformHypergraphPMF`,
   `ProbabilityTheory.expected_card_randomUniformHypergraph`,
   `ProbabilityTheory.randomUniformHypergraph_disjoint_avoid_prob`,
   `ProbabilityTheory.randomUniformHypergraph_subset_prob`.
2. **Binomial bounds and expected edge-count phase transition**:
   `ProbabilityTheory.pow_div_le_choose`, `ProbabilityTheory.choose_le_exp_pow`,
   `ProbabilityTheory.expected_card_randomUniformHypergraph_ge_of_r_ge`,
   `ProbabilityTheory.expected_card_randomUniformHypergraph_le_of_r_le`,
   `ProbabilityTheory.expected_card_randomUniformHypergraph_linear_counterexample`,
   `ProbabilityTheory.tendsto_expected_card_randomUniformHypergraph_linear_counterexample`,
   `ProbabilityTheory.expected_card_randomUniformHypergraph_linear_le_of_ratio_le`,
   `ProbabilityTheory.expected_card_randomUniformHypergraph_linear_le_of_alpha_le`,
   `ProbabilityTheory.prob_nonempty_randomUniformHypergraph_le_expected_card`,
   `ProbabilityTheory.tendsto_prob_nonempty_randomUniformHypergraph_linear_zero`.
3. **Dense and sparse regimes of $G_r(n, d)$**:
   `ProbabilityTheory.dense_randomHypergraph_exists_clique_prob`,
   `ProbabilityTheory.dense_randomHypergraph_expected_lower_bound`,
   `ProbabilityTheory.dense_randomHypergraph_randomized_expected_lower_bound`,
   `ProbabilityTheory.sparse_randomHypergraph_fixed_subset_choose_prob`,
   `ProbabilityTheory.sparse_randomHypergraph_fixed_subset_prob`,
   `ProbabilityTheory.exists_subsetEdgeSet_card_le_iff_eq`,
   `ProbabilityTheory.sparse_randomHypergraph_bad_event_prob`,
   `ProbabilityTheory.sparse_randomHypergraph_bad_event_prob_of_r_le`,
   `ProbabilityTheory.sparse_randomHypergraph_mul_bad_event_prob_of_r_le`,
   `ProbabilityTheory.tendsto_sparse_randomHypergraph_bad_event_bound`,
   `ProbabilityTheory.tendsto_sparse_randomHypergraph_bad_event_prob_of_ratio_tendsto`,
   `ProbabilityTheory.exists_randomUniformHypergraph_witness`.

## References

* Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group Testing with General Correlation
  Using Hypergraphs*, arXiv:2412.17751 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal Topology
open Filter

namespace ProbabilityTheory

/-! ### Random $d$-uniform hypergraph $G_r(n, d)$ -/

section RandomHypergraph

private lemma sum_powerset_ite_prod_local {U : Type*} [DecidableEq U] (s : Finset U)
    (f g : U → ℝ) :
    ∑ e ∈ s.powerset, (∏ v ∈ s, if v ∈ e then f v else g v) = ∏ v ∈ s, (f v + g v) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hes : e ⊆ s := Finset.mem_powerset.mp he
  rw [← Finset.prod_filter_mul_prod_filter_not s (· ∈ e) (fun v ↦ if v ∈ e then f v else g v)]
  have hf : s.filter (· ∈ e) = e := by
    ext v; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hes h, h⟩⟩
  have hg : s.filter (· ∉ e) = s \ e := by ext v; simp [Finset.mem_sdiff]
  congr 1
  · calc ∏ v ∈ s.filter (· ∈ e), (if v ∈ e then f v else g v)
        = ∏ v ∈ s.filter (· ∈ e), f v :=
          Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      _ = ∏ v ∈ e, f v := by rw [hf]
  · calc ∏ v ∈ s.filter (· ∉ e), (if v ∈ e then f v else g v)
        = ∏ v ∈ s.filter (· ∉ e), g v :=
          Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      _ = ∏ v ∈ s \ e, g v := by rw [hg]

private lemma card_subtype_card_eq (n d : ℕ) :
    Fintype.card {e : Finset (Fin n) // e.card = d} = Nat.choose n d := by
  let eqv : {e : Finset (Fin n) // e.card = d} ≃
      ↥(Finset.powersetCard d (Finset.univ : Finset (Fin n))) :=
    ⟨fun u ↦ ⟨u.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.property⟩⟩,
     fun u ↦ ⟨u.val, (Finset.mem_powersetCard.mp u.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Binomial random $d$-uniform hypergraph model $G_r(n, d)$ on `Fin n`. -/
noncomputable def randomUniformHypergraphPMF (n d : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : PMF (Finset (Finset (Fin n))) :=
  (indepInfectionPMF (fun _ : {e : Finset (Fin n) // e.card = d} ↦ r)
    (fun _ ↦ ⟨hr0, hr1⟩)).map (fun A ↦ A.image Subtype.val)

/-- Definitional unfolding of `randomUniformHypergraphPMF`. -/
lemma randomUniformHypergraphPMF_def (n d : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    randomUniformHypergraphPMF n d r hr0 hr1 =
      (indepInfectionPMF (fun _ : {e : Finset (Fin n) // e.card = d} ↦ r)
        (fun _ ↦ ⟨hr0, hr1⟩)).map (fun A ↦ A.image Subtype.val) := by
  rw [randomUniformHypergraphPMF]

private lemma randomUniformHypergraphPMF_apply_of_subset (n d : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {E : Finset (Finset (Fin n))}
    (hE : E ⊆ Finset.powersetCard d Finset.univ) :
    randomUniformHypergraphPMF n d r hr0 hr1 E =
      indepInfectionPMF (fun _ : {e : Finset (Fin n) // e.card = d} ↦ r) (fun _ ↦ ⟨hr0, hr1⟩)
        (Finset.univ.filter (fun u : {e : Finset (Fin n) // e.card = d} ↦ u.val ∈ E)) := by
  let U := {e : Finset (Fin n) // e.card = d}
  let A₀ : Finset U := Finset.univ.filter (fun u : U ↦ u.val ∈ E)
  have hf_inj : Function.Injective (fun A : Finset U ↦ A.image Subtype.val) :=
    Finset.image_injective Subtype.val_injective
  have hfA₀ : A₀.image Subtype.val = E := by
    ext e; simp only [A₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hu, he⟩ ↦ he ▸ hu,
      fun he ↦ ⟨⟨e, (Finset.mem_powersetCard.mp (hE he)).2⟩, he, rfl⟩⟩
  rw [randomUniformHypergraphPMF_def, PMF.map_apply, tsum_fintype]
  have heq : ∀ A : Finset U, (E = A.image Subtype.val) ↔ (A = A₀) := fun A ↦ by
    rw [← hfA₀]; exact ⟨fun h ↦ (hf_inj h).symm, fun h ↦ by rw [h]⟩
  rw [Finset.sum_eq_single A₀]
  · split_ifs with h
    · rfl
    · exact absurd hfA₀.symm h
  · intro A _ hne
    split_ifs with h
    · exact absurd ((heq A).mp h) hne
    · rfl
  · intro hmem
    exact absurd (Finset.mem_univ A₀) hmem

/-- Outside `Finset.powersetCard d Finset.univ`, `randomUniformHypergraphPMF` assigns zero mass. -/
lemma randomUniformHypergraphPMF_apply_of_not_subset (n d : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {E : Finset (Finset (Fin n))}
    (hE : ¬ E ⊆ Finset.powersetCard d Finset.univ) :
    randomUniformHypergraphPMF n d r hr0 hr1 E = 0 := by
  rw [randomUniformHypergraphPMF_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  have hne : E ≠ A.image Subtype.val := fun h ↦ hE fun e he ↦ by
    rcases Finset.mem_image.mp (h ▸ he) with ⟨u, _, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.property⟩
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- Exact probability mass formula for `randomUniformHypergraphPMF` on $d$-uniform families. -/
lemma randomUniformHypergraphPMF_toReal_of_subset (n d : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {E : Finset (Finset (Fin n))}
    (hE : E ⊆ Finset.powersetCard d Finset.univ) :
    (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal =
      r ^ E.card * (1 - r) ^ (Nat.choose n d - E.card) := by
  let U := {e : Finset (Fin n) // e.card = d}
  let A₀ : Finset U := Finset.univ.filter (fun u : U ↦ u.val ∈ E)
  have hA₀_img : A₀.image Subtype.val = E := by
    ext e; simp only [A₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hu, he⟩ ↦ he ▸ hu,
      fun he ↦ ⟨⟨e, (Finset.mem_powersetCard.mp (hE he)).2⟩, he, rfl⟩⟩
  have hA₀_card : A₀.card = E.card := by
    rw [← hA₀_img, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [randomUniformHypergraphPMF_apply_of_subset n d r hr0 hr1 hE, indepInfectionPMF_toReal,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A₀)
      (fun u : U ↦ if u ∈ A₀ then r else 1 - r)]
  have hf : Finset.univ.filter (· ∈ A₀) = A₀ := by ext u; simp
  have hg : Finset.univ.filter (· ∉ A₀) = Finset.univ \ A₀ := by ext u; simp
  have h1 : ∏ u ∈ Finset.univ.filter (· ∈ A₀), (if u ∈ A₀ then r else 1 - r) = r ^ A₀.card :=
    calc ∏ u ∈ Finset.univ.filter (· ∈ A₀), (if u ∈ A₀ then r else 1 - r)
        = ∏ _u ∈ Finset.univ.filter (· ∈ A₀), r :=
          Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      _ = r ^ A₀.card := by rw [hf, Finset.prod_const]
  have h2 : ∏ u ∈ Finset.univ.filter (· ∉ A₀), (if u ∈ A₀ then r else 1 - r) =
      (1 - r) ^ (Fintype.card U - A₀.card) :=
    calc ∏ u ∈ Finset.univ.filter (· ∉ A₀), (if u ∈ A₀ then r else 1 - r)
        = ∏ _u ∈ Finset.univ.filter (· ∉ A₀), (1 - r) :=
          Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      _ = (1 - r) ^ (Fintype.card U - A₀.card) := by
          rw [hg, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ A₀),
            Finset.card_univ]
  rw [h1, h2, hA₀_card, card_subtype_card_eq]

/-- Complete `ℝ`-valued probability mass formula for `randomUniformHypergraphPMF`. -/
@[simp] theorem randomUniformHypergraphPMF_toReal (n d : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (E : Finset (Finset (Fin n))) :
    (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal =
      if E ⊆ Finset.powersetCard d Finset.univ then
        r ^ E.card * (1 - r) ^ (Nat.choose n d - E.card)
      else 0 := by
  by_cases hE : E ⊆ Finset.powersetCard d Finset.univ
  · simp [hE, randomUniformHypergraphPMF_toReal_of_subset n d r hr0 hr1 hE]
  · simp [hE, randomUniformHypergraphPMF_apply_of_not_subset n d r hr0 hr1 hE]

/-- Support of `randomUniformHypergraphPMF` is contained in the subsets of `powersetCard d univ`.
-/
theorem randomUniformHypergraphPMF_support_subset (n d : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (randomUniformHypergraphPMF n d r hr0 hr1).support ⊆
      {E : Finset (Finset (Fin n)) | E ⊆ Finset.powersetCard d Finset.univ} := fun _ hE ↦
  by_contra fun hnot ↦ hE (randomUniformHypergraphPMF_apply_of_not_subset n d r hr0 hr1 hnot)

/-- For `0 < r < 1`, the support of `randomUniformHypergraphPMF` consists of all subfamilies of
$d$-subsets of `Fin n`. -/
theorem randomUniformHypergraphPMF_support_eq (n d : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (randomUniformHypergraphPMF n d r hr0.le hr1.le).support =
      {E : Finset (Finset (Fin n)) | E ⊆ Finset.powersetCard d Finset.univ} := by
  ext E
  refine ⟨fun h ↦ randomUniformHypergraphPMF_support_subset n d r hr0.le hr1.le h, fun hE ↦ ?_⟩
  rw [PMF.mem_support_iff]
  intro h0
  have hr0' := congrArg ENNReal.toReal h0
  rw [randomUniformHypergraphPMF_toReal_of_subset n d r hr0.le hr1.le hE, ENNReal.toReal_zero]
    at hr0'
  linarith [mul_pos (pow_pos hr0 E.card)
    (pow_pos (by linarith : 0 < 1 - r) (Nat.choose n d - E.card))]

/-- Expected number of hyperedges in $G_r(n, d)$ equals `r * Nat.choose n d`. -/
theorem expected_card_randomUniformHypergraph (n d : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (E.card : ℝ) =
      r * (Nat.choose n d : ℝ) := by
  let U := {e : Finset (Fin n) // e.card = d}
  let p := indepInfectionPMF (fun _ : U ↦ r) (fun _ ↦ ⟨hr0, hr1⟩)
  let f : Finset U → Finset (Finset (Fin n)) := fun A ↦ A.image Subtype.val
  have hf_inj : Function.Injective f := Finset.image_injective Subtype.val_injective
  have hzero : ∀ E ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))),
      E ∉ Finset.univ.image f →
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (E.card : ℝ) = 0 := fun E _ hE ↦ by
    have hnot : ¬ E ⊆ Finset.powersetCard d Finset.univ := fun hsub ↦ hE <|
      Finset.mem_image.mpr ⟨Finset.univ.filter (fun u : U ↦ u.val ∈ E), Finset.mem_univ _, by
        ext e; simp only [f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hu, he⟩ ↦ he ▸ hu,
          fun he ↦ ⟨⟨e, (Finset.mem_powersetCard.mp (hsub he)).2⟩, he, rfl⟩⟩⟩
    rw [randomUniformHypergraphPMF_apply_of_not_subset n d r hr0 hr1 hnot, ENNReal.toReal_zero,
      zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
    Finset.sum_image fun _ _ _ _ h ↦ hf_inj h]
  have hterm : ∀ A : Finset U,
      (randomUniformHypergraphPMF n d r hr0 hr1 (f A)).toReal * ((f A).card : ℝ) =
        (p A).toReal * (A.card : ℝ) := fun A ↦ by
    have hsub : f A ⊆ Finset.powersetCard d Finset.univ := fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.property⟩
    have hA_filt : Finset.univ.filter (fun u : U ↦ u.val ∈ f A) = A := by
      ext u; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨_, hv, he⟩ ↦ Subtype.ext he ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
    rw [randomUniformHypergraphPMF_apply_of_subset n d r hr0 hr1 hsub, hA_filt,
      Finset.card_image_of_injective A Subtype.val_injective]
  rw [Finset.sum_congr rfl fun A _ ↦ hterm A, ← expectedInfections_eq_sum_card p,
    expectedInfections_indepInfectionPMF, Finset.sum_const, Finset.card_univ,
    card_subtype_card_eq, nsmul_eq_mul, mul_comm]

private lemma sum_powerset_indep_avoid {U ι : Type*} [DecidableEq U]
    (r : ℝ) (G : ι → Finset U) (s : Finset ι) (R : Finset U)
    (hR : ∀ i ∈ s, Disjoint R (G i))
    (hG : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (G i) (G j)) :
    ∑ A ∈ (R ∪ s.biUnion G).powerset,
        (if ∀ i ∈ s, ¬ G i ⊆ A then
          ∏ u ∈ R ∪ s.biUnion G, if u ∈ A then r else 1 - r else 0) =
      ∏ i ∈ s, (1 - r ^ (G i).card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte,
        Finset.biUnion_empty, Finset.union_empty, Finset.prod_empty]
      rw [sum_powerset_ite_prod_local]; simp [add_sub_cancel]
  | insert i s hi ih =>
      have hR_sub : ∀ j ∈ s, Disjoint R (G j) := fun j hj ↦ hR j (Finset.mem_insert_of_mem hj)
      have hG_sub : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ ≠ j₂ → Disjoint (G j₁) (G j₂) :=
        fun j₁ hj₁ j₂ hj₂ ↦ hG j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂)
      let T' := R ∪ s.biUnion G
      have hdisj : Disjoint (G i) T' := by
        rw [Finset.disjoint_left]; intro u huG huT
        rcases Finset.mem_union.mp huT with huR | huB
        · exact Finset.disjoint_left.mp (hR i (Finset.mem_insert_self i s)).symm huG huR
        · rcases Finset.mem_biUnion.mp huB with ⟨j, hj, huGj⟩
          exact Finset.disjoint_left.mp (hG i (Finset.mem_insert_self i s) j
            (Finset.mem_insert_of_mem hj) fun h ↦ hi (h ▸ hj)) huG huGj
      rw [show R ∪ (insert i s).biUnion G = G i ∪ T' by
        rw [Finset.biUnion_insert, Finset.union_left_comm]]
      have hbij :
          ∑ A ∈ (G i ∪ T').powerset,
              (if ∀ j ∈ insert i s, ¬ G j ⊆ A then
                ∏ u ∈ G i ∪ T', if u ∈ A then r else 1 - r else 0) =
            ∑ p ∈ (G i).powerset ×ˢ T'.powerset,
              (if p.1 ≠ G i then ∏ u ∈ G i, if u ∈ p.1 then r else 1 - r else 0) *
                (if ∀ j ∈ s, ¬ G j ⊆ p.2 then
                  ∏ u ∈ T', if u ∈ p.2 then r else 1 - r else 0) := by
        refine Finset.sum_bij' (fun A _ ↦ (A ∩ G i, A ∩ T')) (fun p _ ↦ p.1 ∪ p.2)
          (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
          (fun _ hp ↦ by
            have hp' := Finset.mem_product.mp hp
            exact Finset.mem_powerset.mpr (Finset.union_subset_union
              (Finset.mem_powerset.mp hp'.1) (Finset.mem_powerset.mp hp'.2)))
          (fun _ hA ↦ by
            rw [← Finset.inter_union_distrib_left]
            exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hA))
          (fun p hp ↦ by
            have hp1 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
            have hp2 := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
            ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
            · exact ⟨fun ⟨h, hg⟩ ↦ h.elim id fun h2 ↦ absurd hg (Finset.disjoint_right.mp hdisj
                (hp2 h2)), fun h ↦ ⟨Or.inl h, hp1 h⟩⟩
            · exact ⟨fun ⟨h, ht⟩ ↦ h.elim (fun h1 ↦ absurd (hp1 h1)
                (Finset.disjoint_right.mp hdisj ht)) id, fun h ↦ ⟨Or.inr h, hp2 h⟩⟩)
          (fun A _ ↦ ?_)
        have hprod : ∏ u ∈ G i ∪ T', (if u ∈ A then r else 1 - r) =
            (∏ u ∈ G i, if u ∈ A ∩ G i then r else 1 - r) *
              (∏ u ∈ T', if u ∈ A ∩ T' then r else 1 - r) := by
          rw [Finset.prod_union hdisj]
          exact congrArg₂ (· * ·)
            (Finset.prod_congr rfl fun u hu ↦ by simp [hu])
            (Finset.prod_congr rfl fun u hu ↦ by simp [hu])
        have hcond : (∀ j ∈ insert i s, ¬ G j ⊆ A) ↔
            (A ∩ G i ≠ G i ∧ ∀ j ∈ s, ¬ G j ⊆ A ∩ T') := by
          refine ⟨fun h ↦ ⟨fun heq ↦ h i (Finset.mem_insert_self i s)
              (heq ▸ Finset.inter_subset_left), fun j hj hsub ↦
              h j (Finset.mem_insert_of_mem hj) (hsub.trans Finset.inter_subset_left)⟩,
            fun ⟨h1, h2⟩ j hj hsub ↦ ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact h1 (Finset.Subset.antisymm Finset.inter_subset_right
              (Finset.subset_inter hsub le_rfl))
          · exact h2 j hjs (Finset.subset_inter hsub
              ((Finset.subset_biUnion_of_mem G hjs).trans Finset.subset_union_right))
        by_cases hc : ∀ j ∈ insert i s, ¬ G j ⊆ A
        · obtain ⟨hc1, hc2⟩ := hcond.mp hc
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, hprod,
            ite_eq_left_iff.mpr fun h ↦ absurd hc1 h, ite_eq_left_iff.mpr fun h ↦ absurd hc2 h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
          by_cases hc1 : A ∩ G i ≠ G i
          · have hc2 : ¬ ∀ j ∈ s, ¬ G j ⊆ A ∩ T' := fun h ↦ hc (hcond.mpr ⟨hc1, h⟩)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc2, mul_zero]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1, zero_mul]
      rw [hbij, Finset.sum_product]
      dsimp only
      have hfactor :
          (∑ x ∈ (G i).powerset, ∑ y ∈ T'.powerset,
              (if x ≠ G i then ∏ u ∈ G i, if u ∈ x then r else 1 - r else 0) *
                (if ∀ j ∈ s, ¬ G j ⊆ y then ∏ u ∈ T', if u ∈ y then r else 1 - r else 0)) =
            (∑ x ∈ (G i).powerset,
                if x ≠ G i then ∏ u ∈ G i, if u ∈ x then r else 1 - r else 0) *
              (∑ y ∈ T'.powerset,
                if ∀ j ∈ s, ¬ G j ⊆ y then ∏ u ∈ T', if u ∈ y then r else 1 - r else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hfactor]
      rw [ih hR_sub hG_sub, Finset.prod_insert hi]
      congr 1
      have hfull : ∑ A₁ ∈ (G i).powerset, (∏ u ∈ G i, if u ∈ A₁ then r else 1 - r) = 1 := by
        rw [sum_powerset_ite_prod_local]; simp [add_sub_cancel]
      have hsplit := Finset.add_sum_erase (G i).powerset
        (fun A₁ ↦ ∏ u ∈ G i, if u ∈ A₁ then r else 1 - r) (Finset.mem_powerset.mpr le_rfl)
      have hhead : (∏ u ∈ G i, if u ∈ G i then r else 1 - r) = r ^ (G i).card := by
        calc ∏ u ∈ G i, (if u ∈ G i then r else 1 - r) = ∏ _u ∈ G i, r :=
              Finset.prod_congr rfl fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h
          _ = r ^ (G i).card := Finset.prod_const _
      have htail : ∑ A₁ ∈ (G i).powerset,
            (if A₁ ≠ G i then ∏ u ∈ G i, if u ∈ A₁ then r else 1 - r else 0) =
          ∑ A₁ ∈ (G i).powerset.erase (G i), ∏ u ∈ G i, if u ∈ A₁ then r else 1 - r := by
        rw [← Finset.sum_filter]; congr 1; ext A₁; simp [Finset.mem_erase, and_comm]
      rw [htail]; linarith

/-- **Independent avoidance probability in $G_r(n, d)$**. -/
theorem randomUniformHypergraph_disjoint_avoid_prob {n d : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {ι : Type*} [Fintype ι]
    (F : ι → Finset (Finset (Fin n)))
    (hF_sub : ∀ i, F i ⊆ Finset.powersetCard d Finset.univ)
    (hF_disj : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    ∑ E : Finset (Finset (Fin n)),
        (if ∀ i, ¬ F i ⊆ E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) =
      ∏ i : ι, (1 - r ^ (F i).card) := by
  classical
  let U := {e : Finset (Fin n) // e.card = d}
  let f : Finset U → Finset (Finset (Fin n)) := fun A ↦ A.image Subtype.val
  let G : ι → Finset U := fun i ↦ Finset.univ.filter (fun u : U ↦ u.val ∈ F i)
  have hG_img : ∀ i, (G i).image Subtype.val = F i := fun i ↦ by
    ext e; simp only [G, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hu, he⟩ ↦ he ▸ hu,
      fun he ↦ ⟨⟨e, (Finset.mem_powersetCard.mp (hF_sub i he)).2⟩, he, rfl⟩⟩
  have hG_card : ∀ i, (G i).card = (F i).card := fun i ↦ by
    rw [← hG_img i, Finset.card_image_of_injective _ Subtype.val_injective]
  have hG_sub_iff : ∀ i (A : Finset U), F i ⊆ f A ↔ G i ⊆ A := fun i A ↦ by
    rw [← hG_img i]
    refine ⟨fun h u hu ↦ ?_, fun h ↦ Finset.image_subset_image h⟩
    rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hu)) with ⟨v, hv, hv_eq⟩
    exact Subtype.ext hv_eq ▸ hv
  have hG_disj : ∀ i j, i ≠ j → Disjoint (G i) (G j) := fun i j hij ↦ by
    rw [Finset.disjoint_left]; intro u hui huj
    exact Finset.disjoint_left.mp (hF_disj i j hij)
      (Finset.mem_filter.mp hui).2 (Finset.mem_filter.mp huj).2
  have hzero : ∀ E ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))),
      E ∉ Finset.univ.image f →
        (if ∀ i, ¬ F i ⊆ E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) =
          0 := fun E _ hE ↦ by
    have hnot : ¬ E ⊆ Finset.powersetCard d Finset.univ := fun hsub ↦ hE <|
      Finset.mem_image.mpr ⟨Finset.univ.filter (fun u : U ↦ u.val ∈ E), Finset.mem_univ _, by
        ext e; simp only [f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hu, he⟩ ↦ he ▸ hu,
          fun he ↦ ⟨⟨e, (Finset.mem_powersetCard.mp (hsub he)).2⟩, he, rfl⟩⟩⟩
    rw [randomUniformHypergraphPMF_apply_of_not_subset n d r hr0 hr1 hnot, ENNReal.toReal_zero]
    split_ifs <;> rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
    Finset.sum_image fun _ _ _ _ h ↦ Finset.image_injective Subtype.val_injective h]
  have hterm : ∀ A : Finset U,
      (if ∀ i, ¬ F i ⊆ f A then (randomUniformHypergraphPMF n d r hr0 hr1 (f A)).toReal else 0) =
        if ∀ i ∈ (Finset.univ : Finset ι), ¬ G i ⊆ A then
          ∏ u ∈ (Finset.univ : Finset U), if u ∈ A then r else 1 - r else 0 := fun A ↦ by
    have hsub : f A ⊆ Finset.powersetCard d Finset.univ := fun e he ↦ by
      rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.property⟩
    have hA_filt : Finset.univ.filter (fun u : U ↦ u.val ∈ f A) = A := by
      ext u; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨_, hv, he⟩ ↦ Subtype.ext he ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
    have hp_eq : (randomUniformHypergraphPMF n d r hr0 hr1 (f A)).toReal =
        ∏ u : U, if u ∈ A then r else 1 - r := by
      rw [randomUniformHypergraphPMF_apply_of_subset n d r hr0 hr1 hsub, hA_filt,
        indepInfectionPMF_toReal]
    have hcond : (∀ i, ¬ F i ⊆ f A) ↔ (∀ i ∈ (Finset.univ : Finset ι), ¬ G i ⊆ A) := by
      simp [hG_sub_iff]
    by_cases h1 : ∀ i, ¬ F i ⊆ f A
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hcond.mp h1) h, hp_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd (hcond.mpr h) h1]
  rw [Finset.sum_congr rfl fun A _ ↦ hterm A]
  let R : Finset U := Finset.univ \ (Finset.univ : Finset ι).biUnion G
  have hunion : R ∪ (Finset.univ : Finset ι).biUnion G = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have huniv_pow : (Finset.univ : Finset (Finset U)) =
      (R ∪ (Finset.univ : Finset ι).biUnion G).powerset := by rw [hunion]; ext A; simp
  have hcongr :
      ∑ A ∈ (R ∪ (Finset.univ : Finset ι).biUnion G).powerset,
          (if ∀ i ∈ (Finset.univ : Finset ι), ¬ G i ⊆ A then
            ∏ u ∈ (Finset.univ : Finset U), if u ∈ A then r else 1 - r else 0) =
        ∑ A ∈ (R ∪ (Finset.univ : Finset ι).biUnion G).powerset,
          (if ∀ i ∈ (Finset.univ : Finset ι), ¬ G i ⊆ A then
            ∏ u ∈ R ∪ (Finset.univ : Finset ι).biUnion G,
              if u ∈ A then r else 1 - r else 0) := by
    rw [hunion]
  rw [huniv_pow, hcongr]
  have hsum := sum_powerset_indep_avoid r G Finset.univ R
    (fun i _ ↦ Finset.disjoint_left.mpr fun _ huR huG ↦
      (Finset.mem_sdiff.mp huR).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, huG⟩))
    (fun i _ j _ ↦ hG_disj i j)
  calc ∑ A ∈ (R ∪ (Finset.univ : Finset ι).biUnion G).powerset,
        (if ∀ i ∈ (Finset.univ : Finset ι), ¬ G i ⊆ A then
          ∏ u ∈ R ∪ (Finset.univ : Finset ι).biUnion G,
            if u ∈ A then r else 1 - r else 0)
      = ∏ i : ι, (1 - r ^ (G i).card) := by convert hsum
    _ = ∏ i : ι, (1 - r ^ (F i).card) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hG_card i]

/-- Probability that a single set `F` of $d$-subsets is contained in $G_r(n, d)$. -/
theorem randomUniformHypergraph_subset_prob {n d : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (F : Finset (Finset (Fin n))) (hF : F ⊆ Finset.powersetCard d Finset.univ) :
    ∑ E : Finset (Finset (Fin n)),
        (if F ⊆ E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) =
      r ^ F.card := by
  have havoid := randomUniformHypergraph_disjoint_avoid_prob (n := n) (d := d) hr0 hr1
    (ι := PUnit.{1}) (fun _ ↦ F) (fun _ ↦ hF) fun i j hij ↦ by
      cases i; cases j; exact absurd rfl hij
  have havoid' : ∑ E : Finset (Finset (Fin n)),
      (if ¬ F ⊆ E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) =
      1 - r ^ F.card := by simpa using havoid
  have hsplit : (∑ E : Finset (Finset (Fin n)),
        if F ⊆ E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) +
      (∑ E : Finset (Finset (Fin n)),
        if ¬ F ⊆ E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← (randomUniformHypergraphPMF n d r hr0 hr1).sum_toReal_eq_one]
    exact Finset.sum_congr rfl fun E _ ↦ by by_cases h : F ⊆ E <;> simp [h]
  linarith

private lemma exp_nat_mul_eq (x : ℝ) (k : ℕ) : (Real.exp x) ^ k = Real.exp ((k : ℝ) * x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Real.exp_add]

/-- **Binomial lower bound**: for `1 ≤ d ≤ n`, `((n : ℝ) / (d : ℝ)) ^ d ≤ (Nat.choose n d : ℝ)`. -/
theorem pow_div_le_choose {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((n : ℝ) / (d : ℝ)) ^ d ≤ (Nat.choose n d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdesc_eq : (Nat.descFactorial n d : ℝ) = (d.factorial : ℝ) * (Nat.choose n d : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n d
  have hprod_eq : (Nat.descFactorial n d : ℝ) = ∏ k ∈ Finset.range d, ((n - k : ℕ) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range]; push_cast; rfl
  have hfact_prod : (d.factorial : ℝ) = ∏ k ∈ Finset.range d, ((d - k : ℕ) : ℝ) := by
    rw [← Nat.descFactorial_self d, Nat.descFactorial_eq_prod_range]; push_cast; rfl
  have hterm : ∀ k ∈ Finset.range d,
      (n : ℝ) / (d : ℝ) ≤ ((n - k : ℕ) : ℝ) / ((d - k : ℕ) : ℝ) := fun k hk ↦ by
    have hkd : k < d := Finset.mem_range.mp hk
    have hkn : k ≤ n := hkd.le.trans hdn
    have hdk_pos : (0 : ℝ) < ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - k)
    rw [div_le_div_iff₀ hd_pos hdk_pos]
    have hcast_d : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub hkd.le
    have hcast_n : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    rw [hcast_d, hcast_n]
    have hdn_real : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod_le_aux : ∀ s : Finset ℕ, (∀ k ∈ s, k < d) →
      ∏ _k ∈ s, ((n : ℝ) / (d : ℝ)) ≤
        ∏ k ∈ s, (((n - k : ℕ) : ℝ) / ((d - k : ℕ) : ℝ)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a (Finset.mem_range.mpr (hs a (Finset.mem_insert_self a s))))
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hprod_le := hprod_le_aux (Finset.range d) fun k hk ↦ Finset.mem_range.mp hk
  rw [Finset.prod_const, Finset.card_range, Finset.prod_div_distrib, ← hprod_eq, ← hfact_prod,
    hdesc_eq] at hprod_le
  have hfact_pos : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  refine hprod_le.trans_eq ?_
  field_simp [hfact_pos]

/-- **Binomial upper bound**: for `1 ≤ k`, `(Nat.choose n k : ℝ) ≤ (Real.exp 1 * n / k) ^ k`. -/
theorem choose_le_exp_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [exp_nat_mul_eq, mul_one]
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    rw [← hexp]
    exact (Finset.single_le_sum (fun j _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  have hfact_le : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) :=
    (div_le_iff₀ hfact_pos).mp hterm
  have h2 : (n : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, mul_pow, div_le_div_iff₀ hfact_pos (pow_pos hk_pos k)]
    calc (n : ℝ) ^ k * (k : ℝ) ^ k
        ≤ (n : ℝ) ^ k * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfact_le (pow_nonneg (Nat.cast_nonneg n) k)
      _ = (Real.exp 1) ^ k * (n : ℝ) ^ k * (k.factorial : ℝ) := by ring
  exact h1.trans h2

/-! ### Expected edge-count phase transition and linear-size threshold -/

/-- **Expected edge-count lower bound**: when `r ≥ C * (d / n) ^ (c_r * d)` and `1 ≤ d ≤ n`,
the expected number of hyperedges in $G_r(n, d)$ is at least `C * (n / d) ^ ((1 - c_r) * d)`. -/
theorem expected_card_randomUniformHypergraph_ge_of_r_ge {n d : ℕ} {r c_r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 1 ≤ d) (hdn : d ≤ n) (_hC : 0 ≤ C)
    (hr_lb : C * ((d : ℝ) / (n : ℝ)) ^ (c_r * (d : ℝ)) ≤ r) :
    C * ((n : ℝ) / (d : ℝ)) ^ ((1 - c_r) * (d : ℝ)) ≤
      ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (E.card : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hd.trans hdn
  have hnd_pos : 0 < (n : ℝ) / (d : ℝ) := div_pos hn_pos hd_pos
  have hinv : (d : ℝ) / (n : ℝ) = ((n : ℝ) / (d : ℝ))⁻¹ := by field_simp [hd_pos.ne', hn_pos.ne']
  rw [expected_card_randomUniformHypergraph]
  calc C * ((n : ℝ) / (d : ℝ)) ^ ((1 - c_r) * (d : ℝ))
      = C * (((n : ℝ) / (d : ℝ)) ^ (-(c_r * (d : ℝ))) *
          ((n : ℝ) / (d : ℝ)) ^ (d : ℝ)) := by
          rw [← Real.rpow_add hnd_pos]; congr 2; ring
    _ = C * ((d : ℝ) / (n : ℝ)) ^ (c_r * (d : ℝ)) * ((n : ℝ) / (d : ℝ)) ^ d := by
          rw [hinv, Real.inv_rpow hnd_pos.le, ← Real.rpow_neg hnd_pos.le,
            Real.rpow_natCast]; ring
    _ ≤ r * (Nat.choose n d : ℝ) :=
          mul_le_mul hr_lb (pow_div_le_choose hd hdn) (by positivity) hr0

/-- **Expected edge-count upper bound**: when `r ≤ C * (d / n) ^ (c_r * d)` and `1 ≤ d ≤ n`,
the expected number of hyperedges in $G_r(n, d)$ is at most `C * (exp 1 * (d / n) ^ (c_r - 1)) ^ d`.
-/
theorem expected_card_randomUniformHypergraph_le_of_r_le {n d : ℕ} {r c_r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 1 ≤ d) (hdn : d ≤ n) (hC : 0 ≤ C)
    (hr_ub : r ≤ C * ((d : ℝ) / (n : ℝ)) ^ (c_r * (d : ℝ))) :
    ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (E.card : ℝ) ≤
      C * (Real.exp 1 * ((d : ℝ) / (n : ℝ)) ^ (c_r - 1)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hd.trans hdn
  have hdn_pos : 0 < (d : ℝ) / (n : ℝ) := div_pos hd_pos hn_pos
  have hnd_eq : Real.exp 1 * (n : ℝ) / (d : ℝ) = Real.exp 1 * ((d : ℝ) / (n : ℝ))⁻¹ := by
    field_simp [hd_pos.ne', hn_pos.ne']
  have hrpow_id :
      ((d : ℝ) / (n : ℝ)) ^ (c_r * (d : ℝ)) * ((d : ℝ) / (n : ℝ)) ^ (-(d : ℝ)) =
        (((d : ℝ) / (n : ℝ)) ^ (c_r - 1)) ^ d := by
    rw [← Real.rpow_add hdn_pos, ← Real.rpow_natCast (((d : ℝ) / (n : ℝ)) ^ (c_r - 1)),
      ← Real.rpow_mul hdn_pos.le]
    congr 1; ring
  rw [expected_card_randomUniformHypergraph]
  calc r * (Nat.choose n d : ℝ)
      ≤ (C * ((d : ℝ) / (n : ℝ)) ^ (c_r * (d : ℝ))) * (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d :=
        mul_le_mul hr_ub (choose_le_exp_pow n hd) (Nat.cast_nonneg _)
          (mul_nonneg hC (Real.rpow_nonneg hdn_pos.le _))
    _ = C * (Real.exp 1) ^ d *
          (((d : ℝ) / (n : ℝ)) ^ (c_r * (d : ℝ)) * ((d : ℝ) / (n : ℝ)) ^ (-(d : ℝ))) := by
          rw [hnd_eq, mul_pow, inv_pow, ← Real.rpow_natCast ((d : ℝ) / (n : ℝ)),
            ← Real.rpow_neg hdn_pos.le]; ring
    _ = C * (Real.exp 1 * ((d : ℝ) / (n : ℝ)) ^ (c_r - 1)) ^ d := by
          rw [hrpow_id, mul_pow]; ring

/-- **Linear-size regime lower bound at `n = 2 * m`, `d = m`**: for `r = (1 / 2) ^ (m / 2)`,
the expected number of hyperedges satisfies `E[|E_r|] ≥ 2 ^ (m / 2)`. -/
theorem expected_card_randomUniformHypergraph_linear_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let r : ℝ := ((m : ℝ) / ((2 * m : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) * (m : ℝ))
    ∃ (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      (2 : ℝ) ^ ((m : ℝ) / 2) ≤
        ∑ E : Finset (Finset (Fin (2 * m))),
          (randomUniformHypergraphPMF (2 * m) m r hr0 hr1 E).toReal * (E.card : ℝ) := by
  intro r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hratio : (m : ℝ) / ((2 * m : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp [hm_pos.ne']
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by rw [hratio]; norm_num) _
  have hr1 : r ≤ 1 := by
    have hr_eq : r = (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) := by dsimp only [r]; rw [hratio]
    rw [hr_eq]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  refine ⟨hr0, hr1, ?_⟩
  have hge := expected_card_randomUniformHypergraph_ge_of_r_ge (n := 2 * m) (d := m)
    hr0 hr1 hm (by omega) (C := 1) (c_r := 1 / 2) (by norm_num)
    (by dsimp only [r]; rw [one_mul])
  have h2 : ((2 * m : ℕ) : ℝ) / (m : ℝ) = 2 := by push_cast; field_simp [hm_pos.ne']
  rw [one_mul, h2, show (1 - 1 / 2 : ℝ) * (m : ℝ) = (m : ℝ) / 2 by ring] at hge
  exact hge

/-- Divergence `E[|E_r|] → ∞` as `m → ∞` at `n = 2 * m`, `d = m`, and `r = (1 / 2) ^ (m / 2)`. -/
theorem tendsto_expected_card_randomUniformHypergraph_linear_counterexample :
    let r : ℕ → ℝ := fun m ↦ ((m : ℝ) / ((2 * m : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) * (m : ℝ))
    ∀ (hr0 : ∀ m, 0 ≤ r m) (hr1 : ∀ m, r m ≤ 1),
      Tendsto (fun m : ℕ ↦ ∑ E : Finset (Finset (Fin (2 * m))),
          (randomUniformHypergraphPMF (2 * m) m (r m) (hr0 m) (hr1 m) E).toReal * (E.card : ℝ))
        atTop atTop := by
  intro r hr0 hr1
  have hdiv : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ ((m : ℝ) / 2)) atTop atTop := by
    have hmul : Tendsto (fun m : ℕ ↦ (m : ℝ) / 2 * Real.log 2) atTop atTop :=
      Tendsto.atTop_mul_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))
        (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    have hexp := Real.tendsto_exp_atTop.comp hmul
    refine hexp.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨_, _, hge⟩ := expected_card_randomUniformHypergraph_linear_counterexample hm
  convert hge

/-- Linear-size upper bound from `d / n ≤ α` and `r ≤ C * (d / n) ^ (c_r * d)`. -/
theorem expected_card_randomUniformHypergraph_linear_le_of_ratio_le
    {n d : ℕ} {r α c_r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hd : 1 ≤ d) (hdn : d ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hd_le : (d : ℝ) ≤ α * (n : ℝ)) (hthr : Real.exp 1 * α ^ (c_r - 1) < 1)
    (hr_ub : r ≤ C * ((d : ℝ) / (n : ℝ)) ^ (c_r * (d : ℝ))) :
    ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (E.card : ℝ) ≤
      C * (Real.exp 1 * α ^ (c_r - 1)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hd.trans hdn
  have hratio_le : (d : ℝ) / (n : ℝ) ≤ α := (div_le_iff₀ hn_pos).mpr hd_le
  have hcr_gt : 1 < c_r := by
    by_contra hc
    have hle : c_r - 1 ≤ 0 := by linarith
    have hpow_ge : (1 : ℝ) ^ (c_r - 1) ≤ α ^ (c_r - 1) :=
      Real.rpow_le_rpow_of_nonpos hα0 hα1 hle
    rw [Real.one_rpow] at hpow_ge
    have he_gt : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith [mul_le_mul he_gt hpow_ge (by positivity) (by positivity)]
  have hbase_le : Real.exp 1 * ((d : ℝ) / (n : ℝ)) ^ (c_r - 1) ≤ Real.exp 1 * α ^ (c_r - 1) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hd_pos.le hn_pos.le) hratio_le (by linarith))
      (Real.exp_pos 1).le
  exact (expected_card_randomUniformHypergraph_le_of_r_le hr0 hr1 hd hdn hC hr_ub).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le d) hC)

/-- Linear-size upper bound from `α * n ≤ d` (in particular `d = α * n`) and
`r ≤ C * α ^ (c_r * d)`. -/
theorem expected_card_randomUniformHypergraph_linear_le_of_alpha_le
    {n d : ℕ} {r α c_r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hd : 1 ≤ d) (hα0 : 0 < α) (hC : 0 ≤ C)
    (hα_le : α * (n : ℝ) ≤ (d : ℝ))
    (hr_ub : r ≤ C * α ^ (c_r * (d : ℝ))) :
    ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (E.card : ℝ) ≤
      C * (Real.exp 1 * α ^ (c_r - 1)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_le : (n : ℝ) / (d : ℝ) ≤ α⁻¹ := by
    rw [div_le_iff₀ hd_pos]
    have hmul := mul_le_mul_of_nonneg_left hα_le (inv_nonneg.mpr hα0.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul] at hmul
    exact hmul
  have hrpow_id : α ^ (c_r * (d : ℝ)) * α ^ (-(d : ℝ)) = (α ^ (c_r - 1)) ^ d := by
    rw [← Real.rpow_add hα0, ← Real.rpow_natCast (α ^ (c_r - 1)), ← Real.rpow_mul hα0.le]
    congr 1; ring
  rw [expected_card_randomUniformHypergraph]
  calc r * (Nat.choose n d : ℝ)
      ≤ (C * α ^ (c_r * (d : ℝ))) * (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d :=
        mul_le_mul hr_ub (choose_le_exp_pow n hd) (Nat.cast_nonneg _)
          (mul_nonneg hC (Real.rpow_nonneg hα0.le _))
    _ ≤ (C * α ^ (c_r * (d : ℝ))) * (Real.exp 1 * α⁻¹) ^ d := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d)
          (mul_nonneg hC (Real.rpow_nonneg hα0.le _))
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hn_le (Real.exp_pos 1).le
    _ = C * (Real.exp 1) ^ d * (α ^ (c_r * (d : ℝ)) * α ^ (-(d : ℝ))) := by
        rw [mul_pow, inv_pow, ← Real.rpow_natCast α, ← Real.rpow_neg hα0.le]; ring
    _ = C * (Real.exp 1 * α ^ (c_r - 1)) ^ d := by
        rw [hrpow_id, mul_pow]; ring

/-- Markov bound on the nonemptiness probability `Pr(|E_r| ≥ 1) ≤ E[|E_r|]`. -/
theorem prob_nonempty_randomUniformHypergraph_le_expected_card (n d : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ E : Finset (Finset (Fin n)),
        (if 1 ≤ E.card then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
      ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal * (E.card : ℝ) := by
  refine Finset.sum_le_sum fun E _ ↦ ?_
  by_cases hE : 1 ≤ E.card
  · simp only [hE, ↓reduceIte]
    exact le_mul_of_one_le_right ENNReal.toReal_nonneg (by exact_mod_cast hE)
  · simp only [hE, ↓reduceIte]
    exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- Vanishing of the nonemptiness probability `Pr(|E_r| ≥ 1)` in the linear-size regime when
`Real.exp 1 * α ^ (c_r - 1) < 1`. -/
theorem tendsto_prob_nonempty_randomUniformHypergraph_linear_zero
    {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {r : ι → ℝ} {α c_r C : ℝ}
    (hα0 : 0 < α) (hC : 0 ≤ C) (hthr : Real.exp 1 * α ^ (c_r - 1) < 1)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hα_le : ∀ᶠ i in l, α * (n i : ℝ) ≤ (d i : ℝ))
    (hr_ub : ∀ᶠ i in l, r i ≤ C * α ^ (c_r * (d i : ℝ)))
    (hd_top : Tendsto d l atTop) :
    Tendsto (fun i ↦ ∑ E : Finset (Finset (Fin (n i))),
        if 1 ≤ E.card then (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal
        else 0) l (𝓝 0) := by
  let q := Real.exp 1 * α ^ (c_r - 1)
  have hq0 : 0 ≤ q := by positivity
  have hpow : Tendsto (fun i ↦ C * q ^ d i) l (𝓝 0) := by
    simpa using
      tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hthr).comp hd_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun i ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl) ?_
  filter_upwards [hd, hα_le, hr_ub] with i hdi hαi hri
  exact (prob_nonempty_randomUniformHypergraph_le_expected_card _ _ _ _ _).trans
    (expected_card_randomUniformHypergraph_linear_le_of_alpha_le (hr0 i) (hr1 i) hdi hα0 hC
      hαi hri)

/-! ### Dense and sparse regimes of $G_r(n, d)$ -/

/-- **Dense regime clique existence in $G_r(n, d)$**. -/
theorem dense_randomHypergraph_exists_clique_prob {n d : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 1 ≤ d) (_hdn : d + 1 ≤ n) :
    1 - Real.exp (-((n / (d + 1) : ℕ) : ℝ) * r ^ (d + 1)) ≤
      ∑ E : Finset (Finset (Fin n)),
        if ∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 := by
  classical
  let k : ℕ := n / (d + 1)
  have hkn : k * (d + 1) ≤ n := Nat.div_mul_le_self n (d + 1)
  let S : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.map
    ⟨fun j : Fin (d + 1) ↦ ⟨i.val * (d + 1) + j.val, by
      calc i.val * (d + 1) + j.val < i.val * (d + 1) + (d + 1) := by omega
        _ = (i.val + 1) * (d + 1) := by ring
        _ ≤ k * (d + 1) := Nat.mul_le_mul_right _ i.isLt
        _ ≤ n := hkn⟩,
     fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hS_card : ∀ i : Fin k, (S i).card = d + 1 := fun i ↦ by simp [S]
  have hS_disj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j) := fun i j hij ↦ by
    rw [Finset.disjoint_left]; intro v hvi hvj
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hvi hvj
    rcases hvi with ⟨a, ha⟩; rcases hvj with ⟨b, hb⟩
    have hval : i.val * (d + 1) + a.val = j.val * (d + 1) + b.val :=
      congrArg Fin.val (ha.trans hb.symm)
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
    · have ha' : a.val < d + 1 := a.isLt
      have h1 : i.val * (d + 1) + (d + 1) = (i.val + 1) * (d + 1) := by ring
      have h2 : (i.val + 1) * (d + 1) ≤ j.val * (d + 1) := Nat.mul_le_mul_right _ hlt
      omega
    · have hb' : b.val < d + 1 := b.isLt
      have h1 : j.val * (d + 1) + (d + 1) = (j.val + 1) * (d + 1) := by ring
      have h2 : (j.val + 1) * (d + 1) ≤ i.val * (d + 1) := Nat.mul_le_mul_right _ hgt
      omega
  let F : Fin k → Finset (Finset (Fin n)) := fun i ↦ Finset.powersetCard d (S i)
  have hF_card : ∀ i : Fin k, (F i).card = d + 1 := fun i ↦ by
    rw [Finset.card_powersetCard, hS_card i]
    have hch := Nat.choose_succ_right_eq (d + 1) d
    rw [Nat.choose_self, one_mul, show d + 1 - d = 1 by omega, mul_one] at hch
    exact hch.symm
  have hF_disj : ∀ i j : Fin k, i ≠ j → Disjoint (F i) (F j) := fun i j hij ↦ by
    rw [Finset.disjoint_left]; intro e hei hej
    have hei' := Finset.mem_powersetCard.mp hei
    have hej' := Finset.mem_powersetCard.mp hej
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact Finset.disjoint_left.mp (hS_disj i j hij) (hei'.1 hv) (hej'.1 hv)
  have havoid := randomUniformHypergraph_disjoint_avoid_prob (n := n) (d := d) hr0 hr1 F
    (fun i _ he ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.mem_powersetCard.mp he).2⟩)
    hF_disj
  have hprod : ∏ i : Fin k, (1 - r ^ (F i).card) = (1 - r ^ (d + 1)) ^ k := by
    rw [Finset.prod_congr rfl fun i _ ↦ by rw [hF_card i], Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hpow_le : (1 - r ^ (d + 1)) ^ k ≤ Real.exp (-((k : ℕ) : ℝ) * r ^ (d + 1)) := by
    have hr_le : r ^ (d + 1) ≤ 1 := pow_le_one₀ hr0 hr1
    have hbase_nn : 0 ≤ 1 - r ^ (d + 1) := by linarith
    calc (1 - r ^ (d + 1)) ^ k ≤ (Real.exp (-(r ^ (d + 1)))) ^ k :=
          pow_le_pow_left₀ hbase_nn (Real.one_sub_le_exp_neg (r ^ (d + 1))) k
      _ = Real.exp (-((k : ℕ) : ℝ) * r ^ (d + 1)) := by rw [exp_nat_mul_eq]; congr 1; ring
  have hcompl :
      1 - (∑ E : Finset (Finset (Fin n)), if ∀ i : Fin k, ¬ F i ⊆ E then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) =
        ∑ E : Finset (Finset (Fin n)), if ∃ i : Fin k, F i ⊆ E then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 := by
    have hpart :
        (∑ E : Finset (Finset (Fin n)), if ∀ i : Fin k, ¬ F i ⊆ E then
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) +
          (∑ E : Finset (Finset (Fin n)), if ∃ i : Fin k, F i ⊆ E then
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← (randomUniformHypergraphPMF n d r hr0 hr1).sum_toReal_eq_one]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      by_cases h : ∀ i : Fin k, ¬ F i ⊆ E
      · simp [h]
      · have hex : ∃ i : Fin k, F i ⊆ E := by push Not at h; exact h
        simp [h, hex]
    linarith
  have hgood_ge :
      (∑ E : Finset (Finset (Fin n)), if ∃ i : Fin k, F i ⊆ E then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
        ∑ E : Finset (Finset (Fin n)),
          if ∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E then
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 := by
    refine Finset.sum_le_sum fun E _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨i, hi⟩ := h1; exact absurd ⟨S i, hS_card i, hi⟩ h2
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have havoid' :
      ∑ E : Finset (Finset (Fin n)), (if ∀ i : Fin k, ¬ F i ⊆ E then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) =
        (1 - r ^ (d + 1)) ^ k := by
    convert havoid.trans hprod
  rw [havoid'] at hcompl
  dsimp only [k] at hpow_le
  linarith

/-- **Dense regime averaged lower bound (deterministic adaptive)**: averaging over $G_r(n, d)$,
if on every hypergraph `E` containing a `(d + 1)`-clique `S` the prior `prior E` is the uniform
distribution on `Finset.powersetCard d S` (which has `expectedInfections = d`) and `alg E` achieves
success probability at least `p_s ≥ 1 / (d + 1)`, then the expected test cost over $G_r(n, d)$ is
at least `(1 - exp(-⌊n / (d + 1)⌋ * r ^ (d + 1))) * (((d + 1) * p_s - 1) / 2)`. -/
theorem dense_randomHypergraph_expected_lower_bound {n d : ℕ} {r p_s : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (hp : 1 / ((d + 1 : ℕ) : ℝ) ≤ p_s)
    (alg : Finset (Finset (Fin n)) → QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n)))
    (prior : Finset (Finset (Fin n)) → PMF (Finset (Fin n)))
    (hprior : ∀ E, (∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E) →
      ∃ (S : Finset (Fin n)) (_hS : S.card = d + 1) (_hSE : Finset.powersetCard d S ⊆ E)
        (hne : (Finset.powersetCard d S).Nonempty),
        prior E = uniformEdgesPMF (Finset.powersetCard d S) hne)
    (hsucc : ∀ E, (∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E) →
      p_s ≤ hypergraphSuccessProb (prior E) (alg E)) :
    (1 - Real.exp (-((n / (d + 1) : ℕ) : ℝ) * r ^ (d + 1))) *
        ((((d + 1 : ℕ) : ℝ) * p_s - 1) / 2) ≤
      ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
          hypergraphExpectedCost (prior E) (alg E) := by
  classical
  let c : ℝ := (((d + 1 : ℕ) : ℝ) * p_s - 1) / 2
  have hc_nn : 0 ≤ c := by
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hmul := (div_le_iff₀' hd1_pos).mp hp
    dsimp only [c]; linarith
  have hclique := mul_le_mul_of_nonneg_right
    (dense_randomHypergraph_exists_clique_prob hr0 hr1 hd hdn) hc_nn
  rw [Finset.sum_mul] at hclique
  refine hclique.trans (Finset.sum_le_sum fun E _ ↦ ?_)
  by_cases hex : ∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E
  · simp only [hex, ↓reduceIte]
    obtain ⟨S, hS, _, hne, hpr⟩ := hprior E hex
    have hdisj : ∀ i j : PUnit, i ≠ j →
        Disjoint (Finset.powersetCard d S) (Finset.powersetCard d S) := fun i j hij ↦ by
      cases i; cases j; exact absurd rfl hij
    obtain ⟨hE', _, _, _, _, hdet⟩ := disjointCliques_uniform_adaptive_lower_bound
      (V := Fin n) (ι := PUnit.{1}) (d := d) (fun _ ↦ S) (fun _ ↦ hS) hdisj
    have hpmf_eq : uniformEdgesPMF
        (Finset.univ.biUnion fun _ : PUnit.{1} ↦ Finset.powersetCard d S) hE' =
        uniformEdgesPMF (Finset.powersetCard d S) hne := by
      ext e; simp [uniformEdgesPMF_apply]
    have hlb := hdet (alg E)
    rw [hpmf_eq, ← hpr] at hlb
    have hsuccE := hsucc E hex
    have hcost : c ≤ hypergraphExpectedCost (prior E) (alg E) := by
      have hm := mul_le_mul_of_nonneg_left hsuccE (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ))
      dsimp only [c]; linarith
    exact mul_le_mul_of_nonneg_left hcost ENNReal.toReal_nonneg
  · simp only [hex, ↓reduceIte, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (hypergraphExpectedCost_nonneg _ _)

/-- **Dense regime averaged lower bound (randomized adaptive)**: randomized counterpart of
`dense_randomHypergraph_expected_lower_bound`. -/
theorem dense_randomHypergraph_randomized_expected_lower_bound {n d : ℕ} {R : Type*} [Fintype R]
    {r p_s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    (hp : 1 / ((d + 1 : ℕ) : ℝ) ≤ p_s)
    (alg : Finset (Finset (Fin n)) → RandomizedGroupTest (Fin n) R)
    (prior : Finset (Finset (Fin n)) → PMF (Finset (Fin n)))
    (hprior : ∀ E, (∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E) →
      ∃ (S : Finset (Fin n)) (_hS : S.card = d + 1) (_hSE : Finset.powersetCard d S ⊆ E)
        (hne : (Finset.powersetCard d S).Nonempty),
        prior E = uniformEdgesPMF (Finset.powersetCard d S) hne)
    (hsucc : ∀ E, (∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E) →
      p_s ≤ (alg E).successProb (prior E)) :
    (1 - Real.exp (-((n / (d + 1) : ℕ) : ℝ) * r ^ (d + 1))) *
        ((((d + 1 : ℕ) : ℝ) * p_s - 1) / 2) ≤
      ∑ E : Finset (Finset (Fin n)),
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal *
          (alg E).expectedCost (prior E) := by
  classical
  let c : ℝ := (((d + 1 : ℕ) : ℝ) * p_s - 1) / 2
  have hc_nn : 0 ≤ c := by
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hmul := (div_le_iff₀' hd1_pos).mp hp
    dsimp only [c]; linarith
  have hclique := mul_le_mul_of_nonneg_right
    (dense_randomHypergraph_exists_clique_prob hr0 hr1 hd hdn) hc_nn
  rw [Finset.sum_mul] at hclique
  refine hclique.trans (Finset.sum_le_sum fun E _ ↦ ?_)
  by_cases hex : ∃ S : Finset (Fin n), S.card = d + 1 ∧ Finset.powersetCard d S ⊆ E
  · simp only [hex, ↓reduceIte]
    obtain ⟨S, hS, _, hne, hpr⟩ := hprior E hex
    have hdisj : ∀ i j : PUnit, i ≠ j →
        Disjoint (Finset.powersetCard d S) (Finset.powersetCard d S) := fun i j hij ↦ by
      cases i; cases j; exact absurd rfl hij
    obtain ⟨hE', _, _, _, _, hrand⟩ := disjointCliques_uniform_randomized_lower_bound
      (V := Fin n) (ι := PUnit.{1}) (R := R) (d := d) (fun _ ↦ S) (fun _ ↦ hS) hdisj
    have hpmf_eq : uniformEdgesPMF
        (Finset.univ.biUnion fun _ : PUnit.{1} ↦ Finset.powersetCard d S) hE' =
        uniformEdgesPMF (Finset.powersetCard d S) hne := by
      ext e; simp [uniformEdgesPMF_apply]
    have hlb := hrand (alg E)
    rw [hpmf_eq, ← hpr] at hlb
    have hsuccE := hsucc E hex
    have hcost : c ≤ (alg E).expectedCost (prior E) := by
      have hm := mul_le_mul_of_nonneg_left hsuccE (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ))
      dsimp only [c]; linarith
    exact mul_le_mul_of_nonneg_left hcost ENNReal.toReal_nonneg
  · simp only [hex, ↓reduceIte, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg ((alg E).expectedCost_nonneg _)

/-- Binomial union bound for a fixed vertex subset `S : Finset (Fin n)`. -/
theorem sparse_randomHypergraph_fixed_subset_choose_prob {n d c' : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (S : Finset (Fin n)) :
    ∑ E : Finset (Finset (Fin n)),
        (if c' ≤ (subsetEdgeSet E S).card then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
      (Nat.choose (Nat.choose S.card d) c' : ℝ) * r ^ c' := by
  classical
  let P_c := Finset.powersetCard c' (Finset.powersetCard d S)
  have hpt : ∀ E : Finset (Finset (Fin n)),
      (if c' ≤ (subsetEdgeSet E S).card then
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
        ∑ A ∈ P_c, if A ⊆ E then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 := fun E ↦ by
    by_cases hE_sub : E ⊆ Finset.powersetCard d Finset.univ
    · by_cases hc : c' ≤ (subsetEdgeSet E S).card
      · have hsub_ES : subsetEdgeSet E S ⊆ Finset.powersetCard d S := fun e he ↦
          Finset.mem_powersetCard.mpr ⟨((mem_subsetEdgeSet E S e).mp he).2,
            (Finset.mem_powersetCard.mp (hE_sub ((mem_subsetEdgeSet E S e).mp he).1)).2⟩
        obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hc
        have hAP : A ∈ P_c := Finset.mem_powersetCard.mpr ⟨hA_sub.trans hsub_ES, hA_card⟩
        have hAE : A ⊆ E := fun e he ↦ ((mem_subsetEdgeSet E S e).mp (hA_sub he)).1
        simp only [hc, ↓reduceIte]
        have hsing := Finset.single_le_sum
          (f := fun B ↦ if B ⊆ E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl) hAP
        simpa [hAE] using hsing
      · simp only [hc, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
    · have h0 : (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal = 0 := by
        rw [randomUniformHypergraphPMF_apply_of_not_subset n d r hr0 hr1 hE_sub,
          ENNReal.toReal_zero]
      simp [h0]
  calc ∑ E : Finset (Finset (Fin n)),
        (if c' ≤ (subsetEdgeSet E S).card then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0)
      ≤ ∑ E : Finset (Finset (Fin n)), ∑ A ∈ P_c,
          if A ⊆ E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 :=
        Finset.sum_le_sum fun E _ ↦ hpt E
    _ = ∑ A ∈ P_c, ∑ E : Finset (Finset (Fin n)),
          if A ⊆ E then (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 :=
            Finset.sum_comm
    _ = ∑ _A ∈ P_c, r ^ c' := by
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hA_mem := Finset.mem_powersetCard.mp hA
        rw [randomUniformHypergraph_subset_prob hr0 hr1 A fun e he ↦ Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp (hA_mem.1 he)).2⟩, hA_mem.2]
    _ = (Nat.choose (Nat.choose S.card d) c' : ℝ) * r ^ c' := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_powersetCard]

/-- Exponential-form probability upper bound for a fixed subset `S : Finset (Fin n)` with
`S.card ≤ ⌊d / (1 - 2c)⌋`. -/
theorem sparse_randomHypergraph_fixed_subset_prob {n d c' : ℕ} {c r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc' : 1 ≤ c') (hc1 : c < 1 / 2) (hd : 1 ≤ d)
    {S : Finset (Fin n)} (hS : S.card ≤ Nat.floor ((d : ℝ) / (1 - 2 * c))) :
    ∑ E : Finset (Finset (Fin n)),
        (if c' ≤ (subsetEdgeSet E S).card then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
      (Real.exp 1 / (c' : ℝ)) ^ c' *
        ((Real.exp 1 * (1 / (1 - 2 * c))) ^ d) ^ c' * r ^ c' := by
  have h12c : 0 < 1 - 2 * c := by linarith
  have hc'_pos : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast hc'
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hS_le : (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) :=
    (Nat.cast_le.mpr hS).trans (Nat.floor_le (div_nonneg hd_pos.le h12c.le))
  have hinner : (Nat.choose S.card d : ℝ) ≤ (Real.exp 1 * (1 / (1 - 2 * c))) ^ d := by
    have hbase : Real.exp 1 * (S.card : ℝ) / (d : ℝ) ≤ Real.exp 1 * (1 / (1 - 2 * c)) := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS_le (Real.exp_pos 1).le) hd_pos.le).trans_eq ?_
      field_simp [hd_pos.ne']
    exact (choose_le_exp_pow S.card hd).trans (pow_le_pow_left₀ (by positivity) hbase d)
  have houter : (Nat.choose (Nat.choose S.card d) c' : ℝ) ≤
      (Real.exp 1 / (c' : ℝ)) ^ c' * ((Real.exp 1 * (1 / (1 - 2 * c))) ^ d) ^ c' := by
    have hbase : Real.exp 1 * (Nat.choose S.card d : ℝ) / (c' : ℝ) ≤
        (Real.exp 1 / (c' : ℝ)) * ((Real.exp 1 * (1 / (1 - 2 * c))) ^ d) := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinner (Real.exp_pos 1).le) hc'_pos.le).trans_eq ?_
      ring
    calc (Nat.choose (Nat.choose S.card d) c' : ℝ)
        ≤ (Real.exp 1 * (Nat.choose S.card d : ℝ) / (c' : ℝ)) ^ c' :=
          choose_le_exp_pow (Nat.choose S.card d) hc'
      _ ≤ ((Real.exp 1 / (c' : ℝ)) * ((Real.exp 1 * (1 / (1 - 2 * c))) ^ d)) ^ c' :=
          pow_le_pow_left₀ (by positivity) hbase c'
      _ = (Real.exp 1 / (c' : ℝ)) ^ c' * ((Real.exp 1 * (1 / (1 - 2 * c))) ^ d) ^ c' :=
        mul_pow _ _ _
  exact (sparse_randomHypergraph_fixed_subset_choose_prob hr0 hr1 S).trans
    (mul_le_mul_of_nonneg_right houter (pow_nonneg hr0 c'))

/-- Monotonicity of subset edge counts under enlarging `S` to cardinality `k ≤ Fintype.card V`. -/
lemma exists_subsetEdgeSet_card_le_iff_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) {k c' : ℕ} (hk : k ≤ Fintype.card V) :
    (∃ S : Finset V, S.card ≤ k ∧ c' ≤ (subsetEdgeSet E S).card) ↔
      ∃ S : Finset V, S.card = k ∧ c' ≤ (subsetEdgeSet E S).card := by
  refine ⟨fun ⟨S, hSk, hcard⟩ ↦ ?_, fun ⟨S, hSk, hcard⟩ ↦ ⟨S, hSk.le, hcard⟩⟩
  obtain ⟨S', hSS', hS'k⟩ := Finset.exists_superset_card_eq hSk hk
  exact ⟨S', hS'k, hcard.trans (Finset.card_le_card fun e he ↦
    (mem_subsetEdgeSet E S' e).mpr ⟨((mem_subsetEdgeSet E S e).mp he).1,
      ((mem_subsetEdgeSet E S e).mp he).2.trans hSS'⟩)⟩

/-- **Sparse regime union bound** over all subsets of size at most `d / (1 - 2c)`. -/
theorem sparse_randomHypergraph_bad_event_prob {n d c' : ℕ} {c r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc' : 1 ≤ c') (hc0 : 0 < c) (hc1 : c < 1 / 2) (hd : 1 ≤ d)
    (hkn : Nat.floor ((d : ℝ) / (1 - 2 * c)) ≤ n) :
    let γ : ℝ := 1 / (1 - 2 * c)
    let ν : ℝ := (Real.exp 1 / (c' : ℝ)) ^ c'
    let κ : ℝ := Real.exp 1 * (Real.exp 1 / (1 - 2 * c)) ^ ((c' : ℝ) * (1 - 2 * c))
    ∑ E : Finset (Finset (Fin n)),
        (if ∃ S : Finset (Fin n),
            (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (subsetEdgeSet E S).card then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
      ν * (κ * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) * r ^ c' := by
  classical
  intro γ ν κ
  let k : ℕ := Nat.floor ((d : ℝ) / (1 - 2 * c))
  have h12c : 0 < 1 - 2 * c := by linarith
  have hγ_gt_one : 1 < γ := one_lt_one_div h12c (by linarith : 1 - 2 * c < 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdk : d ≤ k := Nat.le_floor (by
    simpa [γ, div_eq_mul_inv] using le_mul_of_one_le_right hd_pos.le hγ_gt_one.le)
  have hk1 : 1 ≤ k := hd.trans hdk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_le_real : (k : ℝ) ≤ γ * (d : ℝ) := by
    simpa [k, γ, div_eq_mul_inv, mul_comm] using Nat.floor_le (div_nonneg hd_pos.le h12c.le)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hk1.trans hkn
  let P_k : Finset (Finset (Fin n)) := Finset.powersetCard k Finset.univ
  have hevent_pt : ∀ E : Finset (Finset (Fin n)),
      (if ∃ S : Finset (Fin n),
          (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (subsetEdgeSet E S).card then
        (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
        ∑ S ∈ P_k, if c' ≤ (subsetEdgeSet E S).card then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 := fun E ↦ by
    by_cases hex : ∃ S : Finset (Fin n),
        (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (subsetEdgeSet E S).card
    · rcases hex with ⟨S₀, hSc, hE⟩
      obtain ⟨S, hSk, hES⟩ := (exists_subsetEdgeSet_card_le_iff_eq E (by simpa using hkn)).mp
        ⟨S₀, Nat.le_floor hSc, hE⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨S₀, hSc, hE⟩ h]
      have hsing := Finset.single_le_sum
        (f := fun T ↦ if c' ≤ (subsetEdgeSet E T).card then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0)
        (fun _ _ ↦ by split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl)
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSk⟩)
      simpa [hES] using hsing
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex]
      exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  have hsum_union :
      ∑ E : Finset (Finset (Fin n)),
          (if ∃ S : Finset (Fin n),
              (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (subsetEdgeSet E S).card then
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
        (Nat.choose n k : ℝ) * (ν * ((Real.exp 1 * γ) ^ d) ^ c' * r ^ c') := by
    calc
      ∑ E : Finset (Finset (Fin n)),
          (if ∃ S : Finset (Fin n),
              (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (subsetEdgeSet E S).card then
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0)
          ≤ ∑ E : Finset (Finset (Fin n)), ∑ S ∈ P_k,
              if c' ≤ (subsetEdgeSet E S).card then
                (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 :=
            Finset.sum_le_sum fun E _ ↦ hevent_pt E
      _ = ∑ S ∈ P_k, ∑ E : Finset (Finset (Fin n)),
              if c' ≤ (subsetEdgeSet E S).card then
                (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0 := Finset.sum_comm
      _ ≤ ∑ _S ∈ P_k, ν * ((Real.exp 1 * γ) ^ d) ^ c' * r ^ c' :=
            Finset.sum_le_sum fun S hS ↦ by
              simpa [ν, γ, one_div] using
                sparse_randomHypergraph_fixed_subset_prob hr0 hr1 hc' hc1 hd
                  ((Finset.mem_powersetCard.mp hS).2.le : S.card ≤ k)
      _ = (Nat.choose n k : ℝ) * (ν * ((Real.exp 1 * γ) ^ d) ^ c' * r ^ c') := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin]
  have he_gt_one : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbase_ge_one : 1 ≤ Real.exp 1 * (n : ℝ) / (k : ℝ) := by
    have hnk : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr (by exact_mod_cast hkn)
    calc (1 : ℝ) ≤ Real.exp 1 * 1 := by linarith
      _ ≤ Real.exp 1 * ((n : ℝ) / (k : ℝ)) := mul_le_mul_of_nonneg_left hnk (Real.exp_pos 1).le
      _ = Real.exp 1 * (n : ℝ) / (k : ℝ) := by ring
  have hbase_le : Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ Real.exp 1 * (n : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos 1).le hn_pos.le) hd_pos
      (by exact_mod_cast hdk)
  have hchoose_rpow : (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) :=
    calc (Nat.choose n k : ℝ)
        ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := choose_le_exp_pow n hk1
      _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
      _ ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ (γ * (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge_one hk_le_real
      _ ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
  have hκ_id :
      (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) * ((Real.exp 1 * γ) ^ d) ^ c' =
        (κ * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) := by
    have hκ_split : κ * (n : ℝ) / (d : ℝ) =
        (Real.exp 1 * (n : ℝ) / (d : ℝ)) * (Real.exp 1 * γ) ^ ((c' : ℝ) * (1 - 2 * c)) := by
      dsimp only [κ, γ]; rw [div_eq_mul_inv (Real.exp 1) (1 - 2 * c), one_div]; ring
    have hexp_eq : ((c' : ℝ) * (1 - 2 * c)) * (γ * (d : ℝ)) = (d : ℝ) * (c' : ℝ) := by
      dsimp only [γ]; field_simp [h12c.ne']
    have hexp_pow : (Real.exp 1 * γ) ^ (((c' : ℝ) * (1 - 2 * c)) * (γ * (d : ℝ))) =
        ((Real.exp 1 * γ) ^ d) ^ c' := by
      rw [hexp_eq, Real.rpow_mul (by positivity), Real.rpow_natCast, Real.rpow_natCast]
    rw [hκ_split, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      hexp_pow]
  exact hsum_union.trans <| (mul_le_mul_of_nonneg_right hchoose_rpow (by positivity)).trans_eq <| by
    calc (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) *
          (ν * ((Real.exp 1 * γ) ^ d) ^ c' * r ^ c')
        = ν * ((Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) *
            ((Real.exp 1 * γ) ^ d) ^ c') * r ^ c' := by ring
      _ = ν * (κ * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) * r ^ c' := by rw [hκ_id]

/-- Specialization of `sparse_randomHypergraph_bad_event_prob` when
`r ≤ C * (d / n) ^ (2 * d / (c' * (1 - 2 * c)))`. -/
theorem sparse_randomHypergraph_bad_event_prob_of_r_le {n d c' : ℕ} {c r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc' : 1 ≤ c') (hc0 : 0 < c) (hc1 : c < 1 / 2) (hd : 1 ≤ d)
    (hkn : Nat.floor ((d : ℝ) / (1 - 2 * c)) ≤ n) (_hC : 0 ≤ C)
    (hr_ub : r ≤ C * ((d : ℝ) / (n : ℝ)) ^ (2 * (d : ℝ) / ((c' : ℝ) * (1 - 2 * c)))) :
    let γ : ℝ := 1 / (1 - 2 * c)
    let ν : ℝ := (Real.exp 1 / (c' : ℝ)) ^ c'
    let κ : ℝ := Real.exp 1 * (Real.exp 1 / (1 - 2 * c)) ^ ((c' : ℝ) * (1 - 2 * c))
    ∑ E : Finset (Finset (Fin n)),
        (if ∃ S : Finset (Fin n),
            (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (subsetEdgeSet E S).card then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
      ν * C ^ c' * (κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) := by
  intro γ ν κ
  have h12c : 0 < 1 - 2 * c := by linarith
  have hγ_gt_one : 1 < γ := one_lt_one_div h12c (by linarith : 1 - 2 * c < 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc'_pos : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast hc'
  have hdk : d ≤ Nat.floor ((d : ℝ) / (1 - 2 * c)) := Nat.le_floor (by
    simpa [γ, div_eq_mul_inv] using le_mul_of_one_le_right hd_pos.le hγ_gt_one.le)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hd.trans hdk).trans hkn
  have hdn_pos : 0 < (d : ℝ) / (n : ℝ) := div_pos hd_pos hn_pos
  have hr_pow : r ^ c' ≤ C ^ c' * ((d : ℝ) / (n : ℝ)) ^ (2 * γ * (d : ℝ)) := by
    calc r ^ c'
        ≤ (C * ((d : ℝ) / (n : ℝ)) ^ (2 * (d : ℝ) / ((c' : ℝ) * (1 - 2 * c)))) ^ c' :=
          pow_le_pow_left₀ hr0 hr_ub c'
      _ = C ^ c' * ((d : ℝ) / (n : ℝ)) ^ (2 * γ * (d : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (((d : ℝ) / (n : ℝ)) ^ _),
            ← Real.rpow_mul hdn_pos.le]
          congr 2; dsimp only [γ]; field_simp [hc'_pos.ne', h12c.ne']
  have hcombine :
      (κ * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) * ((d : ℝ) / (n : ℝ)) ^ (2 * γ * (d : ℝ)) =
        (κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) := by
    have hnd_eq : κ * (n : ℝ) / (d : ℝ) = κ * ((d : ℝ) / (n : ℝ))⁻¹ := by
      field_simp [hd_pos.ne', hn_pos.ne']
    rw [hnd_eq, show κ * (d : ℝ) / (n : ℝ) = κ * ((d : ℝ) / (n : ℝ)) by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hdn_pos.le),
      Real.mul_rpow (by positivity) hdn_pos.le, Real.inv_rpow hdn_pos.le, mul_assoc]
    congr 1; rw [← Real.rpow_neg hdn_pos.le, ← Real.rpow_add hdn_pos]; congr 1; ring
  calc
    ∑ E : Finset (Finset (Fin n)),
        (if ∃ S : Finset (Fin n),
            (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (subsetEdgeSet E S).card then
          (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0)
        ≤ ν * (κ * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) * r ^ c' :=
          sparse_randomHypergraph_bad_event_prob hr0 hr1 hc' hc0 hc1 hd hkn
    _ ≤ ν * (κ * (n : ℝ) / (d : ℝ)) ^ (γ * (d : ℝ)) *
          (C ^ c' * ((d : ℝ) / (n : ℝ)) ^ (2 * γ * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hr_pow (by positivity)
    _ = ν * C ^ c' * (κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) := by rw [← hcombine]; ring

/-- Multiplying `sparse_randomHypergraph_bad_event_prob_of_r_le` by `γ * d` absorbs `d`. -/
theorem sparse_randomHypergraph_mul_bad_event_prob_of_r_le {n d c' : ℕ} {c r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc' : 1 ≤ c') (hc0 : 0 < c) (hc1 : c < 1 / 2) (hd : 1 ≤ d)
    (hkn : Nat.floor ((d : ℝ) / (1 - 2 * c)) ≤ n) (hC : 0 ≤ C)
    (hr_ub : r ≤ C * ((d : ℝ) / (n : ℝ)) ^ (2 * (d : ℝ) / ((c' : ℝ) * (1 - 2 * c)))) :
    let γ : ℝ := 1 / (1 - 2 * c)
    let ν : ℝ := (Real.exp 1 / (c' : ℝ)) ^ c'
    let κ : ℝ := Real.exp 1 * (Real.exp 1 / (1 - 2 * c)) ^ ((c' : ℝ) * (1 - 2 * c))
    γ * (d : ℝ) *
        (∑ E : Finset (Finset (Fin n)),
          if ∃ S : Finset (Fin n),
              (S.card : ℝ) ≤ (d : ℝ) / (1 - 2 * c) ∧ c' ≤ (subsetEdgeSet E S).card then
            (randomUniformHypergraphPMF n d r hr0 hr1 E).toReal else 0) ≤
      ν * C ^ c' * γ * (2 * κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) := by
  intro γ ν κ
  have h12c : 0 < 1 - 2 * c := by linarith
  have hγ_ge_one : 1 ≤ γ := (one_lt_one_div h12c (by linarith : 1 - 2 * c < 1)).le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdk : d ≤ Nat.floor ((d : ℝ) / (1 - 2 * c)) := Nat.le_floor (by
    simpa [γ, div_eq_mul_inv] using le_mul_of_one_le_right hd_pos.le hγ_ge_one)
  have _hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hd.trans hdk).trans hkn
  have hd_le_pow : (d : ℝ) ≤ (2 : ℝ) ^ (γ * (d : ℝ)) :=
    (by exact_mod_cast (Nat.lt_two_pow_self : d < 2 ^ d).le : (d : ℝ) ≤ (2 : ℝ) ^ d).trans
      ((Real.rpow_natCast 2 d).symm ▸
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_mul_of_one_le_left hd_pos.le hγ_ge_one))
  have hmul := mul_le_mul_of_nonneg_left
    (sparse_randomHypergraph_bad_event_prob_of_r_le hr0 hr1 hc' hc0 hc1 hd hkn hC hr_ub)
    (show 0 ≤ γ * (d : ℝ) by positivity)
  have h2 : (2 : ℝ) ^ (γ * (d : ℝ)) * (κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) =
      (2 * κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have hstep :
      γ * (d : ℝ) * (ν * C ^ c' * (κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ))) ≤
        ν * C ^ c' * γ * (2 * κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) :=
    calc γ * (d : ℝ) * (ν * C ^ c' * (κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)))
        = ν * C ^ c' * γ * ((d : ℝ) * (κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ))) := by ring
      _ ≤ ν * C ^ c' * γ *
            ((2 : ℝ) ^ (γ * (d : ℝ)) * (κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_le_pow (by positivity))
            (by positivity)
      _ = ν * C ^ c' * γ * (2 * κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)) := by rw [h2]
  exact hmul.trans hstep

/-- For fixed `d ≥ 1`, `c ∈ (0, 1/2)`, `c'`, and `C`, the upper bound in
`sparse_randomHypergraph_mul_bad_event_prob_of_r_le` tends to `0` as `n → ∞`. -/
theorem tendsto_sparse_randomHypergraph_bad_event_bound {d c' : ℕ} {c C : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (hd : 1 ≤ d) :
    let γ : ℝ := 1 / (1 - 2 * c)
    let ν : ℝ := (Real.exp 1 / (c' : ℝ)) ^ c'
    let κ : ℝ := Real.exp 1 * (Real.exp 1 / (1 - 2 * c)) ^ ((c' : ℝ) * (1 - 2 * c))
    Tendsto (fun n : ℕ ↦ ν * C ^ c' * γ * (2 * κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)))
      atTop (𝓝 0) := by
  intro γ ν κ
  have h12c : 0 < 1 - 2 * c := by linarith
  have hγ_ge_one : 1 ≤ γ := (one_lt_one_div h12c (by linarith : 1 - 2 * c < 1)).le
  have hγd_ge_one : 1 ≤ γ * (d : ℝ) :=
    one_le_mul_of_one_le_of_one_le hγ_ge_one (by exact_mod_cast hd)
  have hratio : Tendsto (fun n : ℕ ↦ 2 * κ * (d : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ ↦ (2 * κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hratio.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    exact Real.rpow_le_self_of_le_one (by positivity) hn hγd_ge_one
  simpa using (tendsto_const_nhds.mul hpow :
    Tendsto (fun n : ℕ ↦ ν * C ^ c' * γ * (2 * κ * (d : ℝ) / (n : ℝ)) ^ (γ * (d : ℝ)))
      atTop (𝓝 (ν * C ^ c' * γ * 0)))

/-- General asymptotic vanishing along any filter where `d / n → 0`. -/
theorem tendsto_sparse_randomHypergraph_bad_event_prob_of_ratio_tendsto
    {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {r : ι → ℝ} {c' : ℕ} {c C : ℝ}
    (hc' : 1 ≤ c') (hc0 : 0 < c) (hc1 : c < 1 / 2) (hC : 0 ≤ C)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hkn : ∀ᶠ i in l, Nat.floor ((d i : ℝ) / (1 - 2 * c)) ≤ n i)
    (hr_ub : ∀ᶠ i in l,
      r i ≤ C * ((d i : ℝ) / (n i : ℝ)) ^ (2 * (d i : ℝ) / ((c' : ℝ) * (1 - 2 * c))))
    (hratio : Tendsto (fun i ↦ (d i : ℝ) / (n i : ℝ)) l (𝓝 0)) :
    let γ : ℝ := 1 / (1 - 2 * c)
    Tendsto (fun i ↦ γ * (d i : ℝ) *
        ∑ E : Finset (Finset (Fin (n i))),
          if ∃ S : Finset (Fin (n i)),
              (S.card : ℝ) ≤ (d i : ℝ) / (1 - 2 * c) ∧ c' ≤ (subsetEdgeSet E S).card then
            (randomUniformHypergraphPMF (n i) (d i) (r i) (hr0 i) (hr1 i) E).toReal else 0)
      l (𝓝 0) := by
  intro γ
  let ν : ℝ := (Real.exp 1 / (c' : ℝ)) ^ c'
  let κ : ℝ := Real.exp 1 * (Real.exp 1 / (1 - 2 * c)) ^ ((c' : ℝ) * (1 - 2 * c))
  have h12c : 0 < 1 - 2 * c := by linarith
  have hγ_ge_one : 1 ≤ γ := (one_lt_one_div h12c (by linarith : 1 - 2 * c < 1)).le
  have hscaled : Tendsto (fun i ↦ 2 * κ * ((d i : ℝ) / (n i : ℝ))) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hratio
  have htop : Tendsto (fun i ↦ ν * C ^ c' * γ * (2 * κ * ((d i : ℝ) / (n i : ℝ)))) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hscaled
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun i ↦ mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl)) ?_
  filter_upwards [hd, hkn, hr_ub,
    hscaled.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hdi hkni hrubi hlei
  have hbound := sparse_randomHypergraph_mul_bad_event_prob_of_r_le (hr0 i) (hr1 i) hc' hc0 hc1
    hdi hkni hC hrubi
  have hrpow : (2 * κ * (d i : ℝ) / (n i : ℝ)) ^ (γ * (d i : ℝ)) ≤
      2 * κ * ((d i : ℝ) / (n i : ℝ)) := by
    rw [show 2 * κ * (d i : ℝ) / (n i : ℝ) = 2 * κ * ((d i : ℝ) / (n i : ℝ)) by ring]
    exact Real.rpow_le_self_of_le_one (by positivity) hlei
      (one_le_mul_of_one_le_of_one_le hγ_ge_one (by exact_mod_cast hdi))
  exact hbound.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))

/-! ### Non-degenerate witness -/

/-- Non-degenerate concrete witness for $G_r(n, d)$ with `n = 4`, `d = 2`, and `r = 1 / 2`. -/
theorem exists_randomUniformHypergraph_witness :
    ∃ (hr0 : (0 : ℝ) ≤ 1 / 2) (hr1 : (1 / 2 : ℝ) ≤ 1),
      let 𝒢 := randomUniformHypergraphPMF 4 2 (1 / 2) hr0 hr1
      (∑ E : Finset (Finset (Fin 4)), (𝒢 E).toReal * (E.card : ℝ)) = 3 ∧
      (𝒢.support = {E : Finset (Finset (Fin 4)) | E ⊆ Finset.powersetCard 2 Finset.univ}) ∧
      (0 : ℝ) < 1 - Real.exp (-((4 / (2 + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 + 1)) ∧
      1 - Real.exp (-((4 / (2 + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 + 1)) ≤
        ∑ E : Finset (Finset (Fin 4)),
          if ∃ S : Finset (Fin 4), S.card = 2 + 1 ∧ Finset.powersetCard 2 S ⊆ E then
            (𝒢 E).toReal else 0 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [expected_card_randomUniformHypergraph]
    norm_num [show Nat.choose 4 2 = 6 by decide]
  · exact randomUniformHypergraphPMF_support_eq 4 2 (by norm_num) (by norm_num)
  · have hneg : -((4 / (2 + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 + 1) < 0 := by
      rw [show 4 / (2 + 1) = 1 by decide]; norm_num
    linarith [Real.exp_lt_one_iff.mpr hneg]
  · exact dense_randomHypergraph_exists_clique_prob (by norm_num) (by norm_num)
      (by decide) (by decide)

end RandomHypergraph

end ProbabilityTheory
