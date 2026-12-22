/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth.Basic

/-!
# Twin-Width of Caterpillars, Caterpillar Forests, and Trees

This module characterizes the forests and trees of twin-width at most `1`: every caterpillar and
caterpillar forest has twin-width at most `1`, the 7-vertex subdivided claw `subdividedClaw` has
twin-width `2`, and every forest that is not a caterpillar forest contains an induced
`subdividedClaw`. Consequently, for every forest (finite or infinite), bounded twin-width `≤ 1`
is equivalent to being a caterpillar forest, and for every tree it is equivalent to being a
caterpillar.

## Main results

* **Caterpillars and caterpillar forests**: `SimpleGraph.IsCaterpillar.hasTrigraphTwwLe_one`,
  `SimpleGraph.IsCaterpillar.trigraphTww_le_one`,
  `SimpleGraph.IsCaterpillar.hasBoundedTwinWidth_one`,
  `SimpleGraph.IsCaterpillarForest.hasTrigraphTwwLe_one`,
  `SimpleGraph.IsCaterpillarForest.trigraphTww_le_one`,
  `SimpleGraph.IsCaterpillarForest.hasBoundedTwinWidth_one`.
* **Subdivided claw obstruction**: `SimpleGraph.hasTrigraphTwwLe_two_subdividedClaw`,
  `SimpleGraph.not_hasTrigraphTwwLe_one_subdividedClaw`, `SimpleGraph.trigraphTww_subdividedClaw`,
  `SimpleGraph.IsAcyclic.exists_embedding_subdividedClaw_of_not_isCaterpillarForest`,
  `SimpleGraph.IsTree.exists_embedding_subdividedClaw_of_not_isCaterpillar`.
* **Forest and tree characterizations**:
  `SimpleGraph.IsAcyclic.hasBoundedTwinWidth_one_iff_isCaterpillarForest`,
  `SimpleGraph.IsAcyclic.hasTrigraphTwwLe_one_iff_isCaterpillarForest`,
  `SimpleGraph.IsAcyclic.trigraphTww_le_one_iff_isCaterpillarForest`,
  `SimpleGraph.IsAcyclic.twinWidthInf_le_one_iff_isCaterpillarForest`,
  `SimpleGraph.IsTree.hasBoundedTwinWidth_one_iff_isCaterpillar`,
  `SimpleGraph.IsTree.hasTrigraphTwwLe_one_iff_isCaterpillar`,
  `SimpleGraph.IsTree.trigraphTww_le_one_iff_isCaterpillar`,
  `SimpleGraph.IsTree.twinWidthInf_le_one_iff_isCaterpillar`.
* **Path, star, and double-star witnesses**: `SimpleGraph.hasTrigraphTwwLe_one_pathGraph`,
  `SimpleGraph.trigraphTww_pathGraph_le_one`, `SimpleGraph.hasBoundedTwinWidth_one_pathGraph`,
  `SimpleGraph.trigraphTww_pathGraph_of_four_le`, `SimpleGraph.trigraphTww_starGraph`,
  `SimpleGraph.trigraphTww_doubleStar_le_one`, `SimpleGraph.trigraphTww_doubleStar`.

## References

* E. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, *Twin-width I: tractable FO model
  checking*, Proc. 61st IEEE Annual Symposium on Foundations of Computer Science (FOCS), 2020,
  pp. 601–612, `doi:10.1109/focs46700.2020.00062`.
* D. Král' and A. Lamaison, *Planar graph with twin-width seven*, European Journal of
  Combinatorics **123** (2023), 103749, `doi:10.1016/j.ejc.2023.103749`.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer, 2017,
  `doi:10.1007/978-3-662-53622-3`.
* Kajal Das, *On Ahn-Hendrey-Kim-Oum question for twin-width of graphs with 6 vertices*,
  arXiv:2309.05297 (2023) (source licensed under CC BY 4.0).

## Tags

twin-width, caterpillar, tree, forest, subdivided claw, contraction sequence
-/

public section

namespace SimpleGraph

/-! ### 1. Twin-Width of Caterpillars and Caterpillar Forests -/

section CaterpillarTwinWidth

universe u

private lemma card_subtype_ne_lt {V : Type u} [Finite V] (v : V) :
    Nat.card {x : V // x ≠ v} < Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

private lemma unionGraph_contract_eq_comap_of_subset {V : Type u} (T : Trigraph V) {a b : V}
    (hab : a ≠ b) (hsub : ∀ y : V, y ≠ a → T.unionGraph.Adj b y → T.unionGraph.Adj a y) :
    (T.contract hab).unionGraph = T.unionGraph.comap Subtype.val := by
  ext x y
  by_cases hx : x.val = a <;> by_cases hy : y.val = a
  · have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    subst hxy; simp
  · rw [Trigraph.unionGraph_adj, ← Trigraph.union_iff,
      Trigraph.contract_union_left hab hx hy, SimpleGraph.comap_adj, hx]
    exact ⟨fun h ↦ h.elim id (hsub y.val hy), Or.inl⟩
  · rw [SimpleGraph.adj_comm, Trigraph.unionGraph_adj, ← Trigraph.union_iff,
      Trigraph.contract_union_left hab hy hx, SimpleGraph.comap_adj, hy]
    exact ⟨fun h ↦ T.unionGraph.adj_symm (h.elim id (hsub x.val hx)),
      fun h ↦ Or.inl (T.unionGraph.adj_symm h)⟩
  · simp [hx, hy]

private lemma isCaterpillar_comap_compl_of_isLeaf {V : Type u} [Finite V] {G : SimpleGraph V}
    (hcat : G.IsCaterpillar) {v : V} (hv : G.IsLeaf v) :
    (G.comap (Subtype.val : {x : V // x ≠ v} → V)).IsCaterpillar := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hdeg : G.degree v = 1 := isLeaf_iff_degree_eq_one.mp hv
  have hind : (G.induce ({v}ᶜ : Set V)).IsCaterpillar :=
    ⟨⟨hcat.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg,
      hcat.isAcyclic.induce _⟩, hcat.isCaterpillarForest.induce _⟩
  let iso : G.comap (Subtype.val : {x : V // x ≠ v} → V) ≃g G.induce ({v}ᶜ : Set V) :=
    ⟨Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff.symm, Iff.rfl⟩
  exact iso.isCaterpillar_iff.mpr hind

private lemma isNonLeaf_val_of_comap {V : Type u} {G : SimpleGraph V} (p : V → Prop)
    {x : {z : V // p z}} (hx : (G.comap Subtype.val).IsNonLeaf x) : G.IsNonLeaf x.val :=
  let ⟨a, ha, b, hb, hab⟩ := hx
  ⟨a.val, ha, b.val, hb, fun h ↦ hab (Subtype.ext h)⟩

private lemma hasContractionSeq_one_of_caterpillar_invariant :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] [Nonempty V] (T : Trigraph V),
      Nat.card V = n → T.unionGraph.IsCaterpillar →
      (∃ a s : V, T.unionGraph.IsLeaf a ∧ T.unionGraph.Adj a s ∧
        (∀ x y : V, T.Red x y → x = a ∨ y = a) ∧
        (∀ w₁ w₂ : V, T.unionGraph.Adj s w₁ → T.unionGraph.Adj s w₂ →
          T.unionGraph.IsNonLeaf w₁ → T.unionGraph.IsNonLeaf w₂ → w₁ = w₂)) →
      T.HasContractionSeq 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ T hcard hcat ⟨a, s, ha_leaf, has_adj, hred_a, hs_uniq⟩
    by_cases h2 : Nat.card V ≤ 2
    · exact Trigraph.hasContractionSeq_of_card_le_add_one T (by omega)
    have h3 : 3 ≤ Nat.card V := by omega
    -- Step 1: Verify the current red degree is at most 1.
    have hbd : T.IsRedDegBounded 1 := fun v ↦ by
      refine ⟨Set.toFinite _, ?_⟩
      by_cases hva : v = a
      · subst hva
        have hsub : T.redNeighborSet v ⊆ {s} := fun w hw ↦ by
          rw [Trigraph.mem_redNeighborSet] at hw
          exact ha_leaf.eq_of_adj (Or.inr hw) has_adj
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      · have hsub : T.redNeighborSet v ⊆ {a} := fun w hw ↦ by
          rw [Trigraph.mem_redNeighborSet] at hw
          exact (hred_a v w hw).resolve_left hva
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    classical
    -- Case 1: The stem `s` has another leaf neighbor `b ≠ a`; contract `b` into `a`.
    by_cases hleaf_b : ∃ b : V, b ≠ a ∧ T.unionGraph.Adj s b ∧ T.unionGraph.IsLeaf b
    · obtain ⟨b, hba, hsb, hb_leaf⟩ := hleaf_b
      have hab : a ≠ b := hba.symm
      have hsb_ne : s ≠ b := T.unionGraph.ne_of_adj hsb
      let T' := T.contract hab
      have hne' : Nonempty {x : V // x ≠ b} := ⟨⟨a, hab⟩⟩
      have hunion' : T'.unionGraph = T.unionGraph.comap Subtype.val :=
        unionGraph_contract_eq_comap_of_subset T hab fun y _ hby ↦
          (hb_leaf.eq_of_adj hsb.symm hby).symm ▸ has_adj
      have hcat' : T'.unionGraph.IsCaterpillar :=
        hunion' ▸ isCaterpillar_comap_compl_of_isLeaf hcat hb_leaf
      refine .step hbd hab (ih (Nat.card {x : V // x ≠ b})
        (hcard ▸ card_subtype_ne_lt b) T' rfl hcat' ?_)
      refine ⟨⟨a, hab⟩, ⟨s, hsb_ne⟩, ?_, ?_, ?_, ?_⟩
      · rw [hunion']
        exact ⟨⟨s, hsb_ne⟩, has_adj, fun w hw ↦ Subtype.ext (ha_leaf.eq_of_adj hw has_adj)⟩
      · rw [hunion']; exact has_adj
      · intro x y hxy
        by_contra hnor; push Not at hnor
        have hx : x.val ≠ a := fun h ↦ hnor.1 (Subtype.ext h)
        have hy : y.val ≠ a := fun h ↦ hnor.2 (Subtype.ext h)
        rw [Trigraph.contract_red_other hab hx hy] at hxy
        exact (hred_a x.val y.val hxy).elim hx hy
      · intro w₁ w₂ hw₁ hw₂ hnl₁ hnl₂
        rw [hunion'] at hw₁ hw₂ hnl₁ hnl₂
        exact Subtype.ext (hs_uniq w₁.val w₂.val hw₁ hw₂
          (isNonLeaf_val_of_comap _ hnl₁) (isNonLeaf_val_of_comap _ hnl₂))
    -- Case 2: `a` is the unique leaf neighbor of `s`; contract `a` into `s` along the spine.
    · have hsa : s ≠ a := (T.unionGraph.ne_of_adj has_adj).symm
      have hs_nl : T.unionGraph.IsNonLeaf s :=
        hcat.isTree.connected.isNonLeaf_of_adj_isLeaf h3 has_adj.symm ha_leaf
      obtain ⟨t, ht_adj, hta⟩ := hs_nl.exists_ne a
      have hntV : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have ht_nl : T.unionGraph.IsNonLeaf t :=
        (isNonLeaf_iff_not_isLeaf hcat.isTree.connected).mpr fun htl ↦
          hleaf_b ⟨t, hta, ht_adj, htl⟩
      have hs_nbrs : ∀ w : V, T.unionGraph.Adj s w → w = a ∨ w = t := fun w hsw ↦ by
        by_cases hwa : w = a
        · exact Or.inl hwa
        · refine Or.inr (hs_uniq w t hsw ht_adj ?_ ht_nl)
          exact (isNonLeaf_iff_not_isLeaf hcat.isTree.connected).mpr fun hwl ↦
            hleaf_b ⟨w, hwa, hsw, hwl⟩
      let T' := T.contract hsa
      have hne' : Nonempty {x : V // x ≠ a} := ⟨⟨s, hsa⟩⟩
      have hunion' : T'.unionGraph = T.unionGraph.comap Subtype.val :=
        unionGraph_contract_eq_comap_of_subset T hsa fun y hys hay ↦
          absurd (ha_leaf.eq_of_adj has_adj hay).symm hys
      have hcat' : T'.unionGraph.IsCaterpillar :=
        hunion' ▸ isCaterpillar_comap_compl_of_isLeaf hcat ha_leaf
      refine .step hbd hsa (ih (Nat.card {x : V // x ≠ a})
        (hcard ▸ card_subtype_ne_lt a) T' rfl hcat' ?_)
      have hs'_leaf : T'.unionGraph.IsLeaf ⟨s, hsa⟩ := by
        rw [hunion']
        refine ⟨⟨t, hta⟩, ht_adj, fun w hw ↦ Subtype.ext ?_⟩
        exact (hs_nbrs w.val hw).resolve_left w.property
      refine ⟨⟨s, hsa⟩, ⟨t, hta⟩, hs'_leaf, ?_, ?_, ?_⟩
      · rw [hunion']; exact ht_adj
      · intro x y hxy
        by_contra hnor; push Not at hnor
        have hx : x.val ≠ s := fun h ↦ hnor.1 (Subtype.ext h)
        have hy : y.val ≠ s := fun h ↦ hnor.2 (Subtype.ext h)
        rw [Trigraph.contract_red_other hsa hx hy] at hxy
        exact (hred_a x.val y.val hxy).elim x.property y.property
      · intro w₁ w₂ hw₁ hw₂ hnl₁ hnl₂
        have hw₁_ne : w₁.val ≠ s := fun h ↦
          hnl₁.not_isLeaf ((show w₁ = ⟨s, hsa⟩ from Subtype.ext h).symm ▸ hs'_leaf)
        have hw₂_ne : w₂.val ≠ s := fun h ↦
          hnl₂.not_isLeaf ((show w₂ = ⟨s, hsa⟩ from Subtype.ext h).symm ▸ hs'_leaf)
        rw [hunion'] at hw₁ hw₂ hnl₁ hnl₂
        rcases hcat.isCaterpillarForest.2 t s w₁.val w₂.val
          (T.unionGraph.adj_symm ht_adj) hw₁ hw₂ hs_nl
          (isNonLeaf_val_of_comap _ hnl₁) (isNonLeaf_val_of_comap _ hnl₂) with h | h | h
        · exact absurd h.symm hw₁_ne
        · exact absurd h.symm hw₂_ne
        · exact Subtype.ext h

section

variable {V : Type*}

/-- Every finite caterpillar has twin-width at most `1`. -/
theorem IsCaterpillar.hasTrigraphTwwLe_one [Finite V] {G : SimpleGraph V} (hG : G.IsCaterpillar) :
    G.HasTrigraphTwwLe 1 := by
  have : Nonempty V := hG.isTree.connected.nonempty
  by_cases h2 : Nat.card V ≤ 2
  · exact hasTrigraphTwwLe_one_of_card_le_four (by omega) G
  have h3 : 3 ≤ Nat.card V := by omega
  have hntV : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hex : ∃ a s : V, G.IsLeaf a ∧ G.Adj a s ∧
      (∀ w₁ w₂ : V, G.Adj s w₁ → G.Adj s w₂ → G.IsNonLeaf w₁ → G.IsNonLeaf w₂ → w₁ = w₂) := by
    by_cases hnl : {u : V | G.IsNonLeaf u}.ncard ≤ 1
    · obtain ⟨s, hs_nl⟩ := hG.isTree.connected.exists_isNonLeaf h3
      have hpos : 0 < {u : V | G.IsNonLeaf u}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨s, hs_nl⟩
      obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp (by omega : {u : V | G.IsNonLeaf u}.ncard = 1)
      have hsub : ({u : V | G.IsNonLeaf u} : Set V).Subsingleton := by
        rw [hc]; exact Set.subsingleton_singleton
      obtain ⟨a, has⟩ := hs_nl.nonempty
      have hne : a ≠ s := (G.ne_of_adj has).symm
      have ha_leaf : G.IsLeaf a := by
        by_contra hna
        rw [← isNonLeaf_iff_not_isLeaf hG.isTree.connected] at hna
        exact hne (hsub hna hs_nl)
      exact ⟨a, s, ha_leaf, has.symm, fun w₁ w₂ _ _ hw₁ hw₂ ↦
        (hsub hw₁ hs_nl).trans (hsub hw₂ hs_nl).symm⟩
    · obtain ⟨s, t, _, hs_nl, _, huniq⟩ := hG.isTree.exists_isEndStemPair (by omega)
      obtain ⟨a, hsa, hat⟩ := hs_nl.exists_ne t
      have ha_leaf : G.IsLeaf a := by_contra fun hnal ↦
        hat (huniq a hsa ((isNonLeaf_iff_not_isLeaf hG.isTree.connected).mpr hnal))
      exact ⟨a, s, ha_leaf, hsa.symm,
        fun w₁ w₂ hsw₁ hsw₂ hw₁ hw₂ ↦ (huniq w₁ hsw₁ hw₁).trans (huniq w₂ hsw₂ hw₂).symm⟩
  obtain ⟨a, s, ha_leaf, has_adj, hs_uniq⟩ := hex
  exact hasContractionSeq_one_of_caterpillar_invariant (Nat.card V) G.toTrigraph rfl
    (by simpa using hG) ⟨a, s, by simpa using ha_leaf, by simpa using has_adj,
      fun _ _ h ↦ h.elim, by simpa using hs_uniq⟩

/-- Every finite caterpillar has `trigraphTww ≤ 1`. -/
theorem IsCaterpillar.trigraphTww_le_one [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsCaterpillar) : G.trigraphTww ≤ 1 :=
  trigraphTww_le_iff.mpr hG.hasTrigraphTwwLe_one

private lemma isCaterpillar_connectedComponent {G : SimpleGraph V} (hG : G.IsCaterpillarForest)
    (C : G.ConnectedComponent) : C.toSimpleGraph.IsCaterpillar := by
  have hiso : C.toSimpleGraph ≃g G.induce C.supp := ⟨Equiv.refl _, Iff.rfl⟩
  have hcf : C.toSimpleGraph.IsCaterpillarForest :=
    hiso.isCaterpillarForest_iff.mpr (hG.induce C.supp)
  exact ⟨⟨C.connected_toSimpleGraph, hcf.isAcyclic⟩, hcf⟩

/-- Every finite nonempty caterpillar forest has twin-width at most `1`. -/
theorem IsCaterpillarForest.hasTrigraphTwwLe_one [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsCaterpillarForest) : G.HasTrigraphTwwLe 1 :=
  HasTrigraphTwwLe.of_forall_connectedComponent fun C ↦
    (isCaterpillar_connectedComponent hG C).hasTrigraphTwwLe_one

/-- Every finite nonempty caterpillar forest has `trigraphTww ≤ 1`. -/
theorem IsCaterpillarForest.trigraphTww_le_one [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsCaterpillarForest) : G.trigraphTww ≤ 1 :=
  trigraphTww_le_iff.mpr hG.hasTrigraphTwwLe_one

/-- Every (possibly infinite) caterpillar forest has bounded twin-width `≤ 1`. -/
theorem IsCaterpillarForest.hasBoundedTwinWidth_one {G : SimpleGraph V}
    (hG : G.IsCaterpillarForest) : G.HasBoundedTwinWidth 1 := fun S hS ↦ by
  have : Finite (S : Set V) := S.finite_toSet
  have : Nonempty (S : Set V) := hS.to_subtype
  exact (hG.induce (S : Set V)).hasTrigraphTwwLe_one

/-- Every (possibly infinite) caterpillar has bounded twin-width `≤ 1`. -/
theorem IsCaterpillar.hasBoundedTwinWidth_one {G : SimpleGraph V} (hG : G.IsCaterpillar) :
    G.HasBoundedTwinWidth 1 :=
  hG.isCaterpillarForest.hasBoundedTwinWidth_one

end

end CaterpillarTwinWidth

/-! ### 2. The Subdivided Claw Obstruction -/

section SubdividedClawObstruction

private theorem checkFinSeq_subdividedClaw_two :
    Trigraph.checkFinSeq subdividedClaw.toTrigraph 2
      [(1, 4), (0, 1), (1, 3), (0, 1), (0, 1), (0, 1)] = true := by
  decide

/-- The 7-vertex subdivided claw has twin-width at most `2`. -/
theorem hasTrigraphTwwLe_two_subdividedClaw : subdividedClaw.HasTrigraphTwwLe 2 :=
  Trigraph.hasContractionSeq_of_checkFinSeq checkFinSeq_subdividedClaw_two

private theorem not_two_step_one_subdividedClaw :
    ∀ (u₁ v₁ : Fin 7) (h₁ : u₁ ≠ v₁),
      (∀ x : Fin 6, Trigraph.countPredFin 6
        (fun w ↦ decide ((subdividedClaw.toTrigraph.contractFin u₁ v₁ h₁).Red x w)) ≤ 1) →
      ∀ (u₂ v₂ : Fin 6) (h₂ : u₂ ≠ v₂),
        ¬ (∀ x : Fin 5, Trigraph.countPredFin 5
          (fun w ↦ decide
            (((subdividedClaw.toTrigraph.contractFin u₁ v₁ h₁).contractFin u₂ v₂ h₂).Red
              x w)) ≤ 1) := by
  decide

/-- The 7-vertex subdivided claw does not have twin-width at most `1`. -/
theorem not_hasTrigraphTwwLe_one_subdividedClaw : ¬ subdividedClaw.HasTrigraphTwwLe 1 := by
  intro h
  cases h with
  | single => exact absurd (Subsingleton.elim (0 : Fin 7) 1) (by decide)
  | @step _ _ _ _ u₁ v₁ h₁ hnext₁ =>
    let T₁ := subdividedClaw.toTrigraph.contractFin u₁ v₁ h₁
    have hseq₁ : T₁.HasContractionSeq 1 :=
      (subdividedClaw.toTrigraph.contractFinIso u₁ v₁ h₁).hasContractionSeq_iff.mpr hnext₁
    have hbd₁ : ∀ x : Fin 6,
        Trigraph.countPredFin 6 (fun w ↦ decide (T₁.Red x w)) ≤ 1 :=
      (Trigraph.isRedDegBounded_fin_iff T₁).mp hseq₁.isRedDegBounded
    cases hseq₁ with
    | single => exact absurd (Subsingleton.elim (0 : Fin 6) 1) (by decide)
    | @step _ _ _ _ u₂ v₂ h₂ hnext₂ =>
      let T₂ := T₁.contractFin u₂ v₂ h₂
      have hseq₂ : T₂.HasContractionSeq 1 :=
        (T₁.contractFinIso u₂ v₂ h₂).hasContractionSeq_iff.mpr hnext₂
      have hbd₂ : ∀ x : Fin 5,
          Trigraph.countPredFin 5 (fun w ↦ decide (T₂.Red x w)) ≤ 1 :=
        (Trigraph.isRedDegBounded_fin_iff T₂).mp hseq₂.isRedDegBounded
      exact not_two_step_one_subdividedClaw u₁ v₁ h₁ hbd₁ u₂ v₂ h₂ hbd₂

/-- The 7-vertex subdivided claw has `trigraphTww = 2`. -/
theorem trigraphTww_subdividedClaw : subdividedClaw.trigraphTww = 2 := by
  have hle : subdividedClaw.trigraphTww ≤ 2 :=
    trigraphTww_le_iff.mpr hasTrigraphTwwLe_two_subdividedClaw
  have hgt : ¬ subdividedClaw.trigraphTww ≤ 1 := fun h ↦
    not_hasTrigraphTwwLe_one_subdividedClaw (trigraphTww_le_iff.mp h)
  omega

end SubdividedClawObstruction

/-! ### 3. Induced Subdivided Claw in Non-Caterpillar Forests and Main Theorems -/

section TreeCharacterization

variable {V : Type*}

/-- Every forest (finite or infinite) that is not a caterpillar forest contains an induced
`subdividedClaw`. -/
theorem IsAcyclic.exists_embedding_subdividedClaw_of_not_isCaterpillarForest {G : SimpleGraph V}
    (hA : G.IsAcyclic) (hncf : ¬ G.IsCaterpillarForest) : Nonempty (subdividedClaw ↪g G) := by
  -- Step 1: Extract a branch vertex `v` with three non-leaf neighbors `u i` and second-hop `w i`.
  rw [isCaterpillarForest_iff] at hncf
  push Not at hncf
  obtain ⟨v, x₁, x₂, x₃, hx₁, hx₂, hx₃, hn₁, hn₂, hn₃, h12, h13, h23⟩ := hncf hA
  obtain ⟨y₁, hy₁, hy₁v⟩ := hn₁.exists_ne v
  obtain ⟨y₂, hy₂, hy₂v⟩ := hn₂.exists_ne v
  obtain ⟨y₃, hy₃, hy₃v⟩ := hn₃.exists_ne v
  let u : Fin 3 → V := ![x₁, x₂, x₃]
  let w : Fin 3 → V := ![y₁, y₂, y₃]
  have hu_adj : ∀ i : Fin 3, G.Adj v (u i) := fun i ↦ by fin_cases i <;> assumption
  have hw_adj : ∀ i : Fin 3, G.Adj (u i) (w i) := fun i ↦ by fin_cases i <;> assumption
  have hw_ne : ∀ i : Fin 3, w i ≠ v := fun i ↦ by fin_cases i <;> assumption
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [u]
  -- Step 2: Use path uniqueness in the acyclic graph `G` to prove distinctness and non-adjacency.
  let p₁ : ∀ i : Fin 3, G.Path v (u i) := fun i ↦
    ⟨Walk.cons (hu_adj i) .nil, by simp [Walk.cons_isPath_iff, G.ne_of_adj (hu_adj i)]⟩
  let p₂ : ∀ i : Fin 3, G.Path v (w i) := fun i ↦
    ⟨Walk.cons (hu_adj i) (Walk.cons (hw_adj i) .nil), by
      simp [Walk.cons_isPath_iff, (hw_ne i).symm, G.ne_of_adj (hu_adj i),
        G.ne_of_adj (hw_adj i)]⟩
  have hwu_ne : ∀ i j : Fin 3, w i ≠ u j := fun i j h ↦ by
    have hlen : ∀ {x : V} (q : G.Path v x), w i = x → q.val.length = 2 := by
      rintro x q rfl
      rw [(hA.subsingleton_path v (w i)).elim q (p₂ i)]
      simp [p₂]
    have h1 := hlen (p₁ j) h
    simp [p₁] at h1
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    have hsup : ∀ {x : V} (q : G.Path v x), w i = x → q.val.support = [v, u i, w i] := by
      rintro x q rfl
      rw [(hA.subsingleton_path v (w i)).elim q (p₂ i)]
      simp [p₂]
    have hs := hsup (p₂ j) hij
    exact hu_inj (Option.some.inj (congrArg (fun l : List V ↦ l[1]?) hs)).symm
  have hno_vw : ∀ i : Fin 3, ¬ G.Adj v (w i) := fun i hadj ↦ by
    let q : G.Path v (w i) :=
      ⟨Walk.cons hadj .nil, by simp [Walk.cons_isPath_iff, (hw_ne i).symm]⟩
    have hlen := congrArg (fun p : G.Path v (w i) ↦ p.val.length)
      ((hA.subsingleton_path v (w i)).elim q (p₂ i))
    simp [q, p₂] at hlen
  have hno_uu : ∀ i j : Fin 3, i ≠ j → ¬ G.Adj (u i) (u j) := fun i j hij hadj ↦ by
    let q : G.Path v (u j) :=
      ⟨Walk.cons (hu_adj i) (Walk.cons hadj .nil), by
        simp [Walk.cons_isPath_iff, G.ne_of_adj (hu_adj j), G.ne_of_adj (hu_adj i),
          G.ne_of_adj hadj]⟩
    have hlen := congrArg (fun p : G.Path v (u j) ↦ p.val.length)
      ((hA.subsingleton_path v (u j)).elim q (p₁ j))
    simp [q, p₁] at hlen
  have hno_uw : ∀ i j : Fin 3, i ≠ j → ¬ G.Adj (u i) (w j) := fun i j hij hadj ↦ by
    let q : G.Path v (w j) :=
      ⟨Walk.cons (hu_adj i) (Walk.cons hadj .nil), by
        simp [Walk.cons_isPath_iff, (hw_ne j).symm, G.ne_of_adj (hu_adj i), G.ne_of_adj hadj]⟩
    have hsup := congrArg (fun p : G.Path v (w j) ↦ p.val.support)
      ((hA.subsingleton_path v (w j)).elim q (p₂ j))
    exact hij (hu_inj (Option.some.inj (congrArg (fun l : List V ↦ l[1]?) hsup)))
  have hno_ww : ∀ i j : Fin 3, i ≠ j → ¬ G.Adj (w i) (w j) := fun i j hij hadj ↦ by
    let q : G.Path v (w j) :=
      ⟨Walk.cons (hu_adj i) (Walk.cons (hw_adj i) (Walk.cons hadj .nil)), by
        simp [Walk.cons_isPath_iff, (hw_ne i).symm, (hw_ne j).symm, (hwu_ne j i).symm,
          G.ne_of_adj (hu_adj i), G.ne_of_adj (hw_adj i), G.ne_of_adj hadj]⟩
    have hlen := congrArg (fun p : G.Path v (w j) ↦ p.val.length)
      ((hA.subsingleton_path v (w j)).elim q (p₂ j))
    simp [q, p₂] at hlen
  -- Step 3: Assemble the induced embedding `subdividedClaw ↪g G`.
  let f : Fin 7 → V
    | 0 => v | 1 => u 0 | 2 => u 1 | 3 => u 2 | 4 => w 0 | 5 => w 1 | 6 => w 2
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd hab (G.ne_of_adj (hu_adj _))
      | exact absurd hab.symm (G.ne_of_adj (hu_adj _))
      | exact absurd hab (hw_ne _).symm
      | exact absurd hab (hw_ne _)
      | exact absurd (hu_inj hab) (by decide)
      | exact absurd hab (hwu_ne _ _).symm
      | exact absurd hab (hwu_ne _ _)
      | exact absurd (hw_inj hab) (by decide)
  have hadj_iff : ∀ a b : Fin 7, G.Adj (f a) (f b) ↔ subdividedClaw.Adj a b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [f] <;>
      first
        | (refine iff_of_false G.irrefl ?_; decide)
        | (refine iff_of_true (hu_adj _) ?_; decide)
        | (refine iff_of_true (hu_adj _).symm ?_; decide)
        | (refine iff_of_true (hw_adj _) ?_; decide)
        | (refine iff_of_true (hw_adj _).symm ?_; decide)
        | (refine iff_of_false (hno_vw _) ?_; decide)
        | (refine iff_of_false (fun h ↦ hno_vw _ h.symm) ?_; decide)
        | (refine iff_of_false (hno_uu _ _ ?_) ?_ <;> decide)
        | (refine iff_of_false (hno_uw _ _ ?_) ?_ <;> decide)
        | (refine iff_of_false (fun h ↦ hno_uw _ _ ?_ h.symm) ?_ <;> decide)
        | (refine iff_of_false (hno_ww _ _ ?_) ?_ <;> decide)
  exact ⟨⟨⟨f, hf_inj⟩, fun {a b} ↦ hadj_iff a b⟩⟩

/-- Every non-caterpillar tree (finite or infinite) contains an induced `subdividedClaw`. -/
theorem IsTree.exists_embedding_subdividedClaw_of_not_isCaterpillar {G : SimpleGraph V}
    (hT : G.IsTree) (hnc : ¬ G.IsCaterpillar) : Nonempty (subdividedClaw ↪g G) :=
  hT.isAcyclic.exists_embedding_subdividedClaw_of_not_isCaterpillarForest fun hcf ↦ hnc ⟨hT, hcf⟩

/-- **Main characterization (arbitrary forests)**: a (possibly infinite) forest has bounded
twin-width `≤ 1` if and only if it is a caterpillar forest. -/
theorem IsAcyclic.hasBoundedTwinWidth_one_iff_isCaterpillarForest {G : SimpleGraph V}
    (hA : G.IsAcyclic) : G.HasBoundedTwinWidth 1 ↔ G.IsCaterpillarForest := by
  refine ⟨fun hbw ↦ ?_, fun hcf ↦ hcf.hasBoundedTwinWidth_one⟩
  by_contra hncf
  obtain ⟨emb⟩ := hA.exists_embedding_subdividedClaw_of_not_isCaterpillarForest hncf
  let S : Finset V := Finset.univ.map emb.toEmbedding
  have hS : S.Nonempty := ⟨emb 0, Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
  have hiso : subdividedClaw ≃g G.induce (S : Set V) :=
    ⟨(Equiv.ofInjective emb emb.injective).trans
        (Equiv.subtypeEquivRight fun _ ↦ by simp [S]),
      fun {a b} ↦ emb.map_rel_iff⟩
  exact not_hasTrigraphTwwLe_one_subdividedClaw (hiso.hasTrigraphTwwLe_iff.mpr (hbw S hS))

/-- **Main characterization (finite forests, `HasTrigraphTwwLe`)**: a finite nonempty forest has
twin-width at most `1` if and only if it is a caterpillar forest. -/
theorem IsAcyclic.hasTrigraphTwwLe_one_iff_isCaterpillarForest [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hA : G.IsAcyclic) : G.HasTrigraphTwwLe 1 ↔ G.IsCaterpillarForest := by
  rw [← hasBoundedTwinWidth_iff_hasTrigraphTwwLe]
  exact hA.hasBoundedTwinWidth_one_iff_isCaterpillarForest

/-- **Main characterization (finite forests, `trigraphTww`)**: a finite nonempty forest has
`trigraphTww ≤ 1` if and only if it is a caterpillar forest. -/
theorem IsAcyclic.trigraphTww_le_one_iff_isCaterpillarForest [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hA : G.IsAcyclic) : G.trigraphTww ≤ 1 ↔ G.IsCaterpillarForest := by
  rw [trigraphTww_le_iff]
  exact hA.hasTrigraphTwwLe_one_iff_isCaterpillarForest

/-- **Main characterization (`twinWidthInf`, arbitrary forests)**: an arbitrary forest has
`twinWidthInf ≤ 1` if and only if it is a caterpillar forest. -/
theorem IsAcyclic.twinWidthInf_le_one_iff_isCaterpillarForest {G : SimpleGraph V}
    (hA : G.IsAcyclic) : G.twinWidthInf ≤ 1 ↔ G.IsCaterpillarForest := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, twinWidthInf_le_coe_iff]
  exact hA.hasBoundedTwinWidth_one_iff_isCaterpillarForest

/-- **Main characterization (arbitrary trees)**: a (possibly infinite) tree has bounded
twin-width `≤ 1` if and only if it is a caterpillar. -/
theorem IsTree.hasBoundedTwinWidth_one_iff_isCaterpillar {G : SimpleGraph V} (hT : G.IsTree) :
    G.HasBoundedTwinWidth 1 ↔ G.IsCaterpillar :=
  hT.isAcyclic.hasBoundedTwinWidth_one_iff_isCaterpillarForest.trans
    ⟨fun hcf ↦ ⟨hT, hcf⟩, fun hcat ↦ hcat.isCaterpillarForest⟩

/-- **Main characterization (finite trees, `HasTrigraphTwwLe`)**: a finite tree has twin-width at
most `1` if and only if it is a caterpillar. -/
theorem IsTree.hasTrigraphTwwLe_one_iff_isCaterpillar [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : G.HasTrigraphTwwLe 1 ↔ G.IsCaterpillar := by
  have : Nonempty V := hT.connected.nonempty
  rw [← hasBoundedTwinWidth_iff_hasTrigraphTwwLe]
  exact hT.hasBoundedTwinWidth_one_iff_isCaterpillar

/-- **Main characterization (finite trees, `trigraphTww`)**: a finite tree has `trigraphTww ≤ 1` if
and only if it is a caterpillar. -/
theorem IsTree.trigraphTww_le_one_iff_isCaterpillar [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hT : G.IsTree) : G.trigraphTww ≤ 1 ↔ G.IsCaterpillar := by
  rw [trigraphTww_le_iff]
  exact hT.hasTrigraphTwwLe_one_iff_isCaterpillar

/-- **Main characterization (`twinWidthInf`)**: an arbitrary tree has `twinWidthInf ≤ 1` if and
only if it is a caterpillar. -/
theorem IsTree.twinWidthInf_le_one_iff_isCaterpillar {G : SimpleGraph V} (hT : G.IsTree) :
    G.twinWidthInf ≤ 1 ↔ G.IsCaterpillar := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, twinWidthInf_le_coe_iff]
  exact hT.hasBoundedTwinWidth_one_iff_isCaterpillar

end TreeCharacterization

/-! ### 4. Path, Star, and Double-Star Witnesses -/

section ConcreteWitnesses

private lemma trigraphTww_ne_zero_of_embedding_pathGraph_four {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (emb : pathGraph 4 ↪g G) : G.trigraphTww ≠ 0 := by
  let S : Set V := Set.range emb
  have hS : Nonempty S := ⟨⟨emb 0, 0, rfl⟩⟩
  have hiso : pathGraph 4 ≃g G.induce S :=
    ⟨Equiv.ofInjective emb emb.injective, fun {a b} ↦ emb.map_rel_iff⟩
  intro h0
  have h4 : (pathGraph 4).trigraphTww ≤ 0 := by
    simpa [hiso.trigraphTww_eq, h0] using G.trigraphTww_induce_le S
  exact not_hasTrigraphTwwLe_zero_pathGraph_four (trigraphTww_le_iff.mp h4)

/-- Every nonempty finite path graph `pathGraph n` has twin-width at most `1`. -/
theorem hasTrigraphTwwLe_one_pathGraph (n : ℕ) [NeZero n] : (pathGraph n).HasTrigraphTwwLe 1 :=
  (isCaterpillar_pathGraph (NeZero.ne n)).hasTrigraphTwwLe_one

/-- Every nonempty finite path graph `pathGraph n` satisfies `trigraphTww ≤ 1`. -/
theorem trigraphTww_pathGraph_le_one (n : ℕ) [NeZero n] : (pathGraph n).trigraphTww ≤ 1 :=
  (isCaterpillar_pathGraph (NeZero.ne n)).trigraphTww_le_one

/-- Every path graph `pathGraph n` (including `n = 0`) has bounded twin-width `≤ 1`. -/
theorem hasBoundedTwinWidth_one_pathGraph (n : ℕ) : (pathGraph n).HasBoundedTwinWidth 1 :=
  (isCaterpillarForest_pathGraph n).hasBoundedTwinWidth_one

/-- Every path graph on at least `4` vertices has exact `trigraphTww = 1`. -/
theorem trigraphTww_pathGraph_of_four_le (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    (pathGraph n).trigraphTww = 1 := by
  have hle : (pathGraph n).trigraphTww ≤ 1 := trigraphTww_pathGraph_le_one n
  have hne0 : (pathGraph n).trigraphTww ≠ 0 :=
    trigraphTww_ne_zero_of_embedding_pathGraph_four
      { toEmbedding := Fin.castLEEmb hn
        map_rel_iff' := fun {a b} ↦ by simp [pathGraph_adj] }
  omega

/-- Every finite star graph `starGraph r` has `trigraphTww = 0`. -/
theorem trigraphTww_starGraph {V : Type*} [Finite V] [Nonempty V] (r : V) :
    (starGraph r).trigraphTww = 0 := by
  classical
  let hiso : starGraph r ≃g completeBipartiteGraph Unit {x : V // x ≠ r} :=
    ⟨{ toFun := fun x ↦ if hx : x = r then .inl () else .inr ⟨x, hx⟩
       invFun | .inl () => r | .inr x => x.val
       left_inv := fun x ↦ by by_cases hx : x = r <;> simp [hx]
       right_inv | .inl () => by simp | .inr ⟨x, hx⟩ => by simp [hx] },
     fun {x y} ↦ by
       by_cases hx : x = r <;> by_cases hy : y = r <;> simp [hx, hy]; tauto⟩
  rw [hiso.trigraphTww_eq, trigraphTww_completeBipartiteGraph]

/-- Every double star `doubleStar m n` has `trigraphTww ≤ 1`. -/
theorem trigraphTww_doubleStar_le_one (m n : ℕ) : (doubleStar m n).trigraphTww ≤ 1 :=
  (isCaterpillar_doubleStar m n).trigraphTww_le_one

/-- Every double star `doubleStar m n` with `1 ≤ m` and `1 ≤ n` has exact `trigraphTww = 1`. -/
theorem trigraphTww_doubleStar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (doubleStar m n).trigraphTww = 1 := by
  have hle := trigraphTww_doubleStar_le_one m n
  let f : Fin 4 → Option (Fin m) ⊕ Option (Fin n)
    | 0 => .inl (some ⟨0, hm⟩) | 1 => .inl none | 2 => .inr none | 3 => .inr (some ⟨0, hn⟩)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hne0 : (doubleStar m n).trigraphTww ≠ 0 :=
    trigraphTww_ne_zero_of_embedding_pathGraph_four
      ⟨⟨f, hf_inj⟩, fun {a b} ↦ by fin_cases a <;> fin_cases b <;> simp [f, pathGraph_adj]⟩
  omega

end ConcreteWitnesses

end SimpleGraph
