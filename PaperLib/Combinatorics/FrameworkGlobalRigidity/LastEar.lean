module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.RelativeAdmissible

/-!
# Rigid-Subset Chord Deletion and Last-Ear Extraction

This module proves the first half of the Jackson–Jordán ear-decomposition machinery
(Jackson–Jordán, JCTB 2005, Section 4):

1. **Rigid-Subset Chord Deletion & No-Chord Lemma**:
   - `SimpleGraph.isMConnected_induce_edgeVertices`: inducing a rigidity-connected graph on its
     non-isolated vertices yields an $M$-connected graph.
   - `SimpleGraph.isMConnected_deleteEdges_of_rigid_subset`: deleting an edge `xy ∉ H` whose
     endpoints lie in `V(H)` for a rigidity-connected subgraph `H ≤ G` preserves `IsMConnected`.
   - `SimpleGraph.isMConnected_deleteEdges_finset_of_rigid_subset`: finite induction version.
   - `SimpleGraph.IsMinMConnected.adj_of_isRigidityConnected_le`: in a minimally $M$-connected
     graph, every rigidity-connected subgraph `H ≤ G` is an induced subgraph on `V(H)`.
2. **Last-Ear Extraction** (`exists_last_ear_of_isMinMConnected_not_circuit`):
   Given a minimally $M$-connected non-circuit `G`, edge `ab`, and vertex `c`, a maximum
   proper rigidity-connected subgraph `H < G` containing a circuit through `s(a, b)` and an
   edge at `c` satisfies `H ⊔ C = G` for a single circuit `C`, with `V_C ∩ V_H` critical in
   `C[V_C]` and `X := V_Hᶜ ⊆ V_C \ {a, b, c}`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

section ChordDeletion

private lemma rk_add_ge_of_isRigidityConnected [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.IsRigidityConnected 2)
    {X : Set (Sym2 V)} (hXE : X ⊆ H.edgeSet) (hXne : X.Nonempty)
    (hCne : (H.edgeSet \ X).Nonempty) :
    2 * (edgeVertices H.edgeFinset).card - 2 ≤
      (H.rigidityMatroid 2).rk X + (H.rigidityMatroid 2).rk (H.edgeSet \ X) := by
  classical
  let S := edgeVertices H.edgeFinset
  have hrig := isRigidOn_edgeVertices_of_isRigidityConnected hH
  have hrkH : (H.rigidityMatroid 2).rk H.edgeSet = 2 * S.card - 3 := by
    have hpre : Sym2.map (Subtype.val : ↥(S : Set V) → V) ⁻¹' H.edgeSet =
        (H.induce (S : Set V)).edgeSet := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b => simp [SimpleGraph.mem_edgeSet]
    have h1 := rk_eq_rk_induce_preimage (G := H) (W := (S : Set V)) Set.Subset.rfl
      fun e he u hu ↦ Finset.mem_coe.mpr (mem_edgeVertices.mpr ⟨e, mem_edgeFinset.mpr he, hu⟩)
    rw [hpre, ← (H.induce (S : Set V)).rigidityMatroid_ground 2, Matroid.rk_ground,
      ← rigidityRank_def] at h1
    exact h1.trans hrig.2.2
  have hpos := (Matroid.connected_iff_forall_tutteConn_pos.mp hH.2)
    (by rwa [H.rigidityMatroid_ground 2]) hXne (by rwa [H.rigidityMatroid_ground 2])
  have hadd := (H.rigidityMatroid 2).tutteConn_add_rank X
  rw [H.rigidityMatroid_ground 2, ← Matroid.rk_ground, H.rigidityMatroid_ground 2, hrkH] at hadd
  dsimp only [S] at hadd
  omega

/-- If `H` is rigidity-connected, then `H` induced on `edgeVertices H.edgeFinset` is
`IsMConnected`. -/
theorem isMConnected_induce_edgeVertices [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.IsRigidityConnected 2) :
    (H.induce (edgeVertices H.edgeFinset : Set V)).IsMConnected := by
  classical
  let S := edgeVertices H.edgeFinset
  let HS := H.induce (S : Set V)
  have hrig := isRigidOn_edgeVertices_of_isRigidityConnected hH
  have hcard : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  have h4 : 4 ≤ Fintype.card ↥(S : Set V) := hcard ▸ hrig.1
  have hno : ∀ u : ↥(S : Set V), ∃ w : ↥(S : Set V), HS.Adj u w := by
    intro u
    obtain ⟨e, he, hu⟩ := mem_edgeVertices.mp u.property
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : H.Adj a b := mem_edgeFinset.mp he
      have haS : a ∈ S := mem_edgeVertices.mpr ⟨s(a, b), he, by simp⟩
      have hbS : b ∈ S := mem_edgeVertices.mpr ⟨s(a, b), he, by simp⟩
      simp only [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨⟨b, hbS⟩, hab⟩
      · exact ⟨⟨a, haS⟩, hab.symm⟩
  rw [isMConnected_iff_rk_add_ge h4 hno]
  intro X hXE hXne hCne
  let f : Sym2 ↥(S : Set V) → Sym2 V := Sym2.map Subtype.val
  have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have hf_img : f '' HS.edgeSet = H.edgeSet := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.inductionOn with
        | _ x y =>
          have hxy : H.Adj x.val y.val := he'
          change s(x.val, y.val) = s(a, b) at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy
          · exact hxy.symm
      · intro hab
        have haS : a ∈ S := mem_edgeVertices.mpr ⟨s(a, b), mem_edgeFinset.mpr hab, by simp⟩
        have hbS : b ∈ S := mem_edgeVertices.mpr ⟨s(a, b), mem_edgeFinset.mpr hab, by simp⟩
        exact ⟨s(⟨a, haS⟩, ⟨b, hbS⟩), hab, rfl⟩
  have hX_sub : f '' X ⊆ H.edgeSet := by
    rw [← hf_img]; exact Set.image_mono hXE
  have hC_eq : f '' (HS.edgeSet \ X) = H.edgeSet \ (f '' X) := by
    rw [Set.image_sdiff hf_inj, hf_img]
  rw [rk_induce_eq_rk_image hXE, rk_induce_eq_rk_image Set.sdiff_subset, hC_eq, hcard]
  exact rk_add_ge_of_isRigidityConnected hH hX_sub (hXne.image f)
    (hC_eq ▸ hCne.image f)

/-- **Rigid-Subset Chord Deletion**: deleting an edge `s(x, y) ∉ H` whose endpoints both lie in
`edgeVertices H.edgeFinset` for a rigidity-connected subgraph `H ≤ G` preserves `IsMConnected`. -/
theorem isMConnected_deleteEdges_of_rigid_subset [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel H.Adj] (hG : G.IsMConnected) (hHG : H ≤ G) (hH : H.IsRigidityConnected 2)
    {x y : V} (hxyG : G.Adj x y) (hnotH : ¬ H.Adj x y)
    (hx : x ∈ edgeVertices H.edgeFinset) (hy : y ∈ edgeVertices H.edgeFinset) :
    (G.deleteEdges {s(x, y)}).IsMConnected := by
  classical
  let G' := G.deleteEdges {s(x, y)}
  let M := G.rigidityMatroid 2
  let S := edgeVertices H.edgeFinset
  have h4 : 4 ≤ Fintype.card V := hG.four_le_card
  have hG'_le : G' ≤ G := G.deleteEdges_le _
  have hH_le_G' : H ≤ G' := fun u v huv ↦ deleteEdges_adj.mpr ⟨hHG huv, fun heq ↦ by
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnotH huv
    · exact hnotH huv.symm⟩
  have hno : ∀ u : V, ∃ w : V, G'.Adj u w := by
    intro u
    by_cases huS : u ∈ S
    · obtain ⟨e, he, hue⟩ := mem_edgeVertices.mp huS
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : H.Adj a b := mem_edgeFinset.mp he
        simp only [Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        · exact ⟨b, hH_le_G' hab⟩
        · exact ⟨a, hH_le_G' hab.symm⟩
    · obtain ⟨w, huw⟩ := hG.2 u
      refine ⟨w, deleteEdges_adj.mpr ⟨huw, fun heq ↦ ?_⟩⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact huS hx
      · exact huS hy
  have hrig := isRigidOn_edgeVertices_of_isRigidityConnected hH
  have hS4 : 4 ≤ S.card := hrig.1
  have hrk_H_eq : ∀ F ⊆ H.edgeSet, M.rk F = (H.rigidityMatroid 2).rk F := fun F hF ↦ by
    rw [← rigidityMatroid_restrict_of_le hHG 2, Matroid.restrict_rk_eq _ hF]
  have hrk_G'_eq : ∀ F ⊆ G'.edgeSet, (G'.rigidityMatroid 2).rk F = M.rk F := fun F hF ↦ by
    rw [← rigidityMatroid_restrict_of_le hG'_le 2, Matroid.restrict_rk_eq _ hF]
  have hrk_HE : M.rk H.edgeSet = 2 * S.card - 3 := by
    rw [hrk_H_eq H.edgeSet Set.Subset.rfl]
    have hpre : Sym2.map (Subtype.val : ↥(S : Set V) → V) ⁻¹' H.edgeSet =
        (H.induce (S : Set V)).edgeSet := by
      ext e; induction e using Sym2.inductionOn with | _ a b => simp [SimpleGraph.mem_edgeSet]
    have h1 := rk_eq_rk_induce_preimage (G := H) (W := (S : Set V)) Set.Subset.rfl
      fun e he u hu ↦ Finset.mem_coe.mpr (mem_edgeVertices.mpr ⟨e, mem_edgeFinset.mpr he, hu⟩)
    rw [hpre, ← (H.induce (S : Set V)).rigidityMatroid_ground 2, Matroid.rk_ground,
      ← rigidityRank_def] at h1
    exact h1.trans hrig.2.2
  have hxy_cl : s(x, y) ∈ M.closure H.edgeSet := by
    obtain ⟨B, hB⟩ := M.exists_isBasis H.edgeSet
      (by rw [G.rigidityMatroid_ground 2]; exact edgeSet_mono hHG)
    have hB_card : B.ncard = 2 * S.card - 3 := by
      rw [← hrk_HE, hB.rk_eq_ncard]
    have hxy_notB : s(x, y) ∉ B := fun h ↦ hnotH (hB.subset h)
    have hxy_E : s(x, y) ∈ M.E := by rw [G.rigidityMatroid_ground 2]; exact hxyG
    have hxy_clB : s(x, y) ∈ M.closure B := by
      by_contra hnot
      have hind : M.Indep (insert s(x, y) B) :=
        (hB.indep.notMem_closure_iff_of_notMem hxy_notB hxy_E).mp hnot
      have hsub_ins : insert s(x, y) B ⊆ insert s(x, y) H.edgeSet :=
        Set.insert_subset_insert hB.subset
      have hrk_ins_le : M.rk (insert s(x, y) H.edgeSet) ≤ 2 * S.card - 3 :=
        rk_le_two_mul_card_sub_three (G := G)
          (Set.insert_subset hxyG (edgeSet_mono hHG)) (by omega) fun e he u hu ↦ by
            rcases Set.mem_insert_iff.mp he with rfl | heH
            · simp only [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
            · exact mem_edgeVertices.mpr ⟨e, mem_edgeFinset.mpr heH, hu⟩
      have hcard_ins : (insert s(x, y) B).ncard = B.ncard + 1 :=
        Set.ncard_insert_of_notMem hxy_notB (Set.toFinite B)
      have h1 : (insert s(x, y) B).ncard ≤ M.rk (insert s(x, y) H.edgeSet) := by
        rw [← hind.rk_eq_ncard]; exact M.rk_mono hsub_ins
      omega
    exact M.closure_subset_closure hB.subset hxy_clB
  have hG'_union : insert s(x, y) G'.edgeSet = G.edgeSet := by
    ext e
    simp only [Set.mem_insert_iff, G', edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨he, _⟩)
      · exact hxyG
      · exact he
    · intro he
      by_cases h : e = s(x, y)
      · exact Or.inl h
      · exact Or.inr ⟨he, h⟩
  have hrk_G' : M.rk G'.edgeSet = 2 * Fintype.card V - 3 := by
    have hcl : s(x, y) ∈ M.closure G'.edgeSet :=
      M.closure_subset_closure (edgeSet_mono hH_le_G') hxy_cl
    have heq := M.closure_insert_eq_of_mem_closure hcl
    rw [← M.rk_closure_eq, ← heq, M.rk_closure_eq, hG'_union,
      ← G.rigidityMatroid_ground 2, Matroid.rk_ground, ← rigidityRank_def]
    exact hG.rigidityRank_eq
  rw [isMConnected_iff_rk_add_ge h4 hno]
  intro F₁ hF₁ hF₁ne hF₂ne
  let F₂ := G'.edgeSet \ F₁
  rw [hrk_G'_eq F₁ hF₁, hrk_G'_eq F₂ Set.sdiff_subset]
  by_contra hlt
  have hsum_le : M.rk F₁ + M.rk F₂ ≤ 2 * Fintype.card V - 3 := by omega
  -- Extend bases B₁, B₂ of H.edgeSet ∩ F₁, H.edgeSet ∩ F₂ to bases I₁, I₂ of F₁, F₂
  have hF₁E : F₁ ⊆ M.E := by
    rw [G.rigidityMatroid_ground 2]; exact hF₁.trans (edgeSet_mono hG'_le)
  have hF₂E : F₂ ⊆ M.E := by
    rw [G.rigidityMatroid_ground 2]; exact Set.sdiff_subset.trans (edgeSet_mono hG'_le)
  obtain ⟨B₁, hB₁⟩ := M.exists_isBasis (H.edgeSet ∩ F₁) (Set.inter_subset_right.trans hF₁E)
  obtain ⟨B₂, hB₂⟩ := M.exists_isBasis (H.edgeSet ∩ F₂) (Set.inter_subset_right.trans hF₂E)
  obtain ⟨I₁, hI₁, hB₁I₁⟩ :=
    hB₁.indep.subset_isBasis_of_subset (hB₁.subset.trans Set.inter_subset_right) hF₁E
  obtain ⟨I₂, hI₂, hB₂I₂⟩ :=
    hB₂.indep.subset_isBasis_of_subset (hB₂.subset.trans Set.inter_subset_right) hF₂E
  have hdisjI : Disjoint I₁ I₂ :=
    Set.disjoint_of_subset hI₁.subset hI₂.subset disjoint_sdiff_self_right
  have hcl_G' : G'.edgeSet ⊆ M.closure (I₁ ∪ I₂) := by
    intro e he
    by_cases h1 : e ∈ F₁
    · exact M.closure_subset_closure Set.subset_union_left (hI₁.subset_closure h1)
    · exact M.closure_subset_closure Set.subset_union_right (hI₂.subset_closure ⟨he, h1⟩)
  have hcard_I : (I₁ ∪ I₂).ncard = M.rk F₁ + M.rk F₂ := by
    rw [Set.ncard_union_eq hdisjI (Set.toFinite I₁) (Set.toFinite I₂),
      hI₁.rk_eq_ncard, hI₂.rk_eq_ncard]
  have hrk_I_ge : 2 * Fintype.card V - 3 ≤ M.rk (I₁ ∪ I₂) := by
    rw [← hrk_G', ← M.rk_closure_eq (I₁ ∪ I₂)]
    exact M.rk_mono hcl_G'
  have hI_ind : M.Indep (I₁ ∪ I₂) := by
    obtain ⟨J, hJ⟩ := M.exists_isBasis (I₁ ∪ I₂) (Set.union_subset (hI₁.subset.trans hF₁E)
      (hI₂.subset.trans hF₂E))
    have hJ_card : J.ncard = (I₁ ∪ I₂).ncard := by
      have hle := Set.ncard_le_ncard hJ.subset (Set.toFinite _)
      rw [← hJ.rk_eq_ncard] at hle ⊢
      omega
    have hJ_eq : J = I₁ ∪ I₂ := Set.eq_of_subset_of_ncard_le hJ.subset hJ_card.ge (Set.toFinite _)
    exact hJ_eq ▸ hJ.indep
  have hB_ind : M.Indep (B₁ ∪ B₂) := hI_ind.subset (Set.union_subset_union hB₁I₁ hB₂I₂)
  have hdisjB : Disjoint B₁ B₂ := Set.disjoint_of_subset hB₁I₁ hB₂I₂ hdisjI
  have hH_rk_le : M.rk (H.edgeSet ∩ F₁) + M.rk (H.edgeSet ∩ F₂) ≤ 2 * S.card - 3 := by
    have hcard_B : (B₁ ∪ B₂).ncard = M.rk (H.edgeSet ∩ F₁) + M.rk (H.edgeSet ∩ F₂) := by
      rw [Set.ncard_union_eq hdisjB (Set.toFinite B₁) (Set.toFinite B₂),
        hB₁.rk_eq_ncard, hB₂.rk_eq_ncard]
    have hB_sub_H : B₁ ∪ B₂ ⊆ H.edgeSet :=
      Set.union_subset (hB₁.subset.trans Set.inter_subset_left)
        (hB₂.subset.trans Set.inter_subset_left)
    rw [← hcard_B, ← hB_ind.rk_eq_ncard, ← hrk_HE]
    exact M.rk_mono hB_sub_H
  -- Since H is rigidity-connected, either H.edgeSet ⊆ F₁ or H.edgeSet ⊆ F₂
  have hH_part : H.edgeSet \ (H.edgeSet ∩ F₁) = H.edgeSet ∩ F₂ := by
    ext e
    simp only [Set.mem_sdiff, Set.mem_inter_iff, F₂]
    exact ⟨fun ⟨heH, hnot⟩ ↦ ⟨heH, edgeSet_mono hH_le_G' heH, fun h1 ↦ hnot ⟨heH, h1⟩⟩,
      fun ⟨heH, _, hnot1⟩ ↦ ⟨heH, fun ⟨_, h1⟩ ↦ hnot1 h1⟩⟩
  have hside : H.edgeSet ⊆ F₁ ∨ H.edgeSet ⊆ F₂ := by
    by_contra hboth
    push Not at hboth
    have hne1 : (H.edgeSet ∩ F₁).Nonempty := by
      by_contra hem
      have heq : H.edgeSet ∩ F₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hem
      apply hboth.2
      intro e heH
      exact ⟨edgeSet_mono hH_le_G' heH, fun h1 ↦ by
        have : e ∈ (∅ : Set (Sym2 V)) := heq ▸ ⟨heH, h1⟩; exact this⟩
    have hne2 : (H.edgeSet \ (H.edgeSet ∩ F₁)).Nonempty := by
      rw [hH_part]
      by_contra hem
      have heq : H.edgeSet ∩ F₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp hem
      apply hboth.1
      intro e heH
      by_contra hnot1
      have : e ∈ (∅ : Set (Sym2 V)) := heq ▸ ⟨heH, edgeSet_mono hH_le_G' heH, hnot1⟩
      exact this
    have hge := rk_add_ge_of_isRigidityConnected hH Set.inter_subset_left hne1 hne2
    rw [hH_part, ← hrk_H_eq _ Set.inter_subset_left, ← hrk_H_eq _ Set.inter_subset_left] at hge
    dsimp only [S] at hH_rk_le
    omega
  have hxy_notG' : s(x, y) ∉ G'.edgeSet := fun h ↦ by
    rw [edgeSet_deleteEdges] at h; exact h.2 rfl
  rcases hside with hHF1 | hHF2
  · have hcl1 : s(x, y) ∈ M.closure F₁ := M.closure_subset_closure hHF1 hxy_cl
    have hrk1 : M.rk (insert s(x, y) F₁) = M.rk F₁ := by
      rw [← M.rk_closure_eq, M.closure_insert_eq_of_mem_closure hcl1, M.rk_closure_eq]
    have hdiff1 : G.edgeSet \ insert s(x, y) F₁ = F₂ := by
      ext e
      simp only [Set.mem_sdiff, Set.mem_insert_iff, F₂, ← hG'_union]
      constructor
      · rintro ⟨rfl | heG', hnot⟩
        · exact (hnot (Or.inl rfl)).elim
        · exact ⟨heG', fun h1 ↦ hnot (Or.inr h1)⟩
      · rintro ⟨heG', hnot1⟩
        exact ⟨Or.inr heG', fun h ↦ h.elim (fun heq ↦ hxy_notG' (heq ▸ heG')) hnot1⟩
    have hbd := (isMConnected_iff_rk_add_ge h4 hG.2).mp hG (insert s(x, y) F₁)
      (Set.insert_subset hxyG (hF₁.trans (edgeSet_mono hG'_le))) (Set.insert_nonempty _ _)
      (hdiff1 ▸ hF₂ne)
    rw [hdiff1] at hbd
    dsimp only [M] at hsum_le hrk1
    omega
  · have hcl2 : s(x, y) ∈ M.closure F₂ := M.closure_subset_closure hHF2 hxy_cl
    have hrk2 : M.rk (insert s(x, y) F₂) = M.rk F₂ := by
      rw [← M.rk_closure_eq, M.closure_insert_eq_of_mem_closure hcl2, M.rk_closure_eq]
    have hdiff2 : G.edgeSet \ F₁ = insert s(x, y) F₂ := by
      ext e
      simp only [Set.mem_sdiff, Set.mem_insert_iff, F₂, ← hG'_union]
      constructor
      · rintro ⟨rfl | heG', hnot1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨heG', hnot1⟩
      · rintro (rfl | ⟨heG', hnot1⟩)
        · exact ⟨Or.inl rfl, fun h1 ↦ hxy_notG' (hF₁ h1)⟩
        · exact ⟨Or.inr heG', hnot1⟩
    have hbd := (isMConnected_iff_rk_add_ge h4 hG.2).mp hG F₁
      (hF₁.trans (edgeSet_mono hG'_le)) hF₁ne (hdiff2 ▸ Set.insert_nonempty _ _)
    rw [hdiff2] at hbd
    dsimp only [M] at hsum_le hrk2
    omega

/-- Deleting any finite set `E` of non-`H` edges whose endpoints all lie in
`edgeVertices H.edgeFinset` (for a rigidity-connected `H ≤ G`) preserves `IsMConnected`. -/
theorem isMConnected_deleteEdges_finset_of_rigid_subset [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel H.Adj] (hG : G.IsMConnected) (hHG : H ≤ G) (hH : H.IsRigidityConnected 2)
    (E : Finset (Sym2 V)) (hE_notH : ∀ e ∈ E, e ∉ H.edgeSet)
    (hE_sub : ∀ e ∈ E, ∀ u ∈ e, u ∈ edgeVertices H.edgeFinset) :
    (G.deleteEdges (E : Set (Sym2 V))).IsMConnected := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa using hG
  | @insert e E' henot ih =>
    have hG1 : (G.deleteEdges (E' : Set (Sym2 V))).IsMConnected :=
      ih (fun f hf ↦ hE_notH f (Finset.mem_insert_of_mem hf))
        (fun f hf ↦ hE_sub f (Finset.mem_insert_of_mem hf))
    have hH_le1 : H ≤ G.deleteEdges (E' : Set (Sym2 V)) := fun u v huv ↦
      deleteEdges_adj.mpr ⟨hHG huv, fun hm ↦ hE_notH s(u, v) (Finset.mem_insert_of_mem hm) huv⟩
    have hdel_eq : G.deleteEdges ((insert e E' : Finset (Sym2 V)) : Set (Sym2 V)) =
        (G.deleteEdges (E' : Set (Sym2 V))).deleteEdges {e} := by
      ext u v
      simp only [deleteEdges_adj, Finset.coe_insert, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or]
      tauto
    rw [hdel_eq]
    by_cases heG1 : e ∈ (G.deleteEdges (E' : Set (Sym2 V))).edgeSet
    · induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy1 : (G.deleteEdges (E' : Set (Sym2 V))).Adj x y := heG1
        have hnotH : ¬ H.Adj x y := hE_notH s(x, y) (Finset.mem_insert_self _ _)
        have hx : x ∈ edgeVertices H.edgeFinset :=
          hE_sub s(x, y) (Finset.mem_insert_self _ _) x (by simp)
        have hy : y ∈ edgeVertices H.edgeFinset :=
          hE_sub s(x, y) (Finset.mem_insert_self _ _) y (by simp)
        exact isMConnected_deleteEdges_of_rigid_subset hG1 hH_le1 hH hxy1 hnotH hx hy
    · have heq : (G.deleteEdges (E' : Set (Sym2 V))).deleteEdges {e} =
          G.deleteEdges (E' : Set (Sym2 V)) := by
        ext u v
        simp only [deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro huv heq'
        exact heG1 (heq' ▸ (deleteEdges_adj.mpr huv : (G.deleteEdges (E' : Set (Sym2 V))).Adj u v))
      rwa [heq]

/-- **No-Chord Lemma**: in a minimally $M$-connected graph `G`, every rigidity-connected subgraph
`H ≤ G` is an induced subgraph on `edgeVertices H.edgeFinset`. -/
theorem IsMinMConnected.adj_of_isRigidityConnected_le [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel H.Adj] (hmin : G.IsMinMConnected) (hHG : H ≤ G) (hH : H.IsRigidityConnected 2)
    {x y : V} (hx : x ∈ edgeVertices H.edgeFinset) (hy : y ∈ edgeVertices H.edgeFinset)
    (hadj : G.Adj x y) : H.Adj x y := by
  by_contra hnotH
  exact hmin.2 s(x, y) hadj
    (isMConnected_deleteEdges_of_rigid_subset hmin.1 hHG hH hadj hnotH hx hy)

omit [Fintype V] in
private lemma isRigidityConnected_of_isCircuit [Finite V] {G : SimpleGraph V} {C : Set (Sym2 V)}
    (hC : (G.rigidityMatroid 2).IsCircuit C) :
    (SimpleGraph.fromEdgeSet C).IsRigidityConnected 2 := by
  classical
  have hCG : C ⊆ G.edgeSet := by
    rw [← G.rigidityMatroid_ground 2]; exact hC.subset_ground
  let H := SimpleGraph.fromEdgeSet C
  have hH_es : H.edgeSet = C := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
    rw [Set.disjoint_left]
    intro e he hd
    exact G.not_isDiag_of_mem_edgeSet (hCG he) hd
  have hHG : H ≤ G := fun u v huv ↦ by
    have : s(u, v) ∈ H.edgeSet := huv
    rw [hH_es] at this; exact hCG this
  let Cf := (Set.toFinite C).toFinset
  have hCf_coe : (Cf : Set (Sym2 V)) = C := Set.Finite.coe_toFinset _
  have hspec := @isCircuit_planar_spec V (Fintype.ofFinite V) _ G Cf (hCf_coe.symm ▸ hC)
  have hE2 : 2 ≤ Nat.card H.edgeSet := by
    rw [hH_es, ← hCf_coe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    omega
  refine ⟨hE2, Matroid.connected_iff_forall_circuitRel.mpr fun e he f hf ↦ ?_⟩
  rw [H.rigidityMatroid_ground 2, hH_es] at he hf
  have hC_H : (H.rigidityMatroid 2).IsCircuit C := by
    rw [← rigidityMatroid_restrict_of_le hHG 2, hH_es]
    exact (Matroid.restrict_isCircuit_iff (hR := hCG)).mpr ⟨hC, Set.Subset.rfl⟩
  exact hC_H.circuitRel he hf

end ChordDeletion

section LastEar

omit [Fintype V] in
private lemma isRigidityConnected_sup_of_common_edge [Finite V] {H₁ H₂ : SimpleGraph V}
    (h₁ : H₁.IsRigidityConnected 2) (h₂ : H₂.IsRigidityConnected 2)
    {u₁ u₂ : V} (hadj₁ : H₁.Adj u₁ u₂) (hadj₂ : H₂.Adj u₁ u₂) :
    (H₁ ⊔ H₂).IsRigidityConnected 2 := by
  cases nonempty_fintype V
  classical
  refine isRigidityConnected_sup_of_card_inter_ge_two h₁ h₂ ?_
  calc 2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hadj₁.ne).symm
    _ ≤ (edgeVertices H₁.edgeFinset ∩ edgeVertices H₂.edgeFinset).card := by
      refine Finset.card_le_card fun u hu ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨mem_edgeVertices.mpr ⟨s(u, u₂), mem_edgeFinset.mpr hadj₁, by simp⟩,
           mem_edgeVertices.mpr ⟨s(u, u₂), mem_edgeFinset.mpr hadj₂, by simp⟩⟩
      · exact Finset.mem_inter.mpr
          ⟨mem_edgeVertices.mpr ⟨s(u₁, u), mem_edgeFinset.mpr hadj₁, by simp⟩,
           mem_edgeVertices.mpr ⟨s(u₁, u), mem_edgeFinset.mpr hadj₂, by simp⟩⟩

private lemma isPlanarCircuit_induce_of_isCircuit [DecidableEq V] {G : SimpleGraph V}
    {Cf : Finset (Sym2 V)} (hC_circ : (G.rigidityMatroid 2).IsCircuit (Cf : Set (Sym2 V)))
    {C : SimpleGraph V} [DecidableRel C.Adj] (hC_ef : C.edgeFinset = Cf) :
    (C.induce (edgeVertices C.edgeFinset : Set V)).IsPlanarCircuit := by
  classical
  have hC_spec := isCircuit_planar_spec (G := G) (F := Cf) hC_circ
  dsimp only at hC_spec
  let V_C := edgeVertices C.edgeFinset
  have hVC_card : Fintype.card ↥(V_C : Set V) = V_C.card :=
    Fintype.card_of_subtype V_C fun _ ↦ Finset.mem_coe
  have hVC_eq : edgeVertices Cf = V_C := by simp [V_C, hC_ef]
  rw [hVC_eq] at hC_spec
  rw [isPlanarCircuit_iff_edgeFinsetOn]
  refine ⟨by rw [hVC_card]; exact hC_spec.1, ?_, ?_⟩
  · have hCV : C.edgeFinsetOn V_C = Cf := by
      ext e; induction e using Sym2.inductionOn with
      | _ x y =>
        rw [edgeFinsetOn_mk_mem, ← hC_ef, mem_edgeFinset]
        exact ⟨(·.1), fun h ↦ ⟨h, mem_edgeVertices.mpr ⟨s(x, y), mem_edgeFinset.mpr h, by simp⟩,
          mem_edgeVertices.mpr ⟨s(x, y), mem_edgeFinset.mpr h, by simp⟩⟩⟩
    have h1 := C.card_edgeFinsetOn_eq_natCard_induce V_C
    rw [Nat.card_eq_fintype_card, card_edgeSet, hCV] at h1
    rw [← h1, hVC_card]
    exact hC_spec.2.1
  · intro S hSne hS2
    let U : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hUcard : U.card = S.card := Finset.card_map _
    have hU_sub : U ⊆ V_C := fun u hu ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu; exact Finset.mem_coe.mp x.property
    have hU_ssub : U ⊂ V_C := Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, fun hUV ↦ hSne (by
      ext x; simp only [Finset.mem_univ, iff_true]
      have hxU : x.val ∈ U := by rw [hUV]; exact Finset.mem_coe.mp x.property
      obtain ⟨y, hyS, hyx⟩ := Finset.mem_map.mp hxU
      exact Subtype.ext hyx ▸ hyS)⟩
    have hS_eq : ((C.induce (V_C : Set V)).edgeFinsetOn S).card = (C.edgeFinsetOn U).card := by
      refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
          exact edgeFinsetOn_mk_mem.mpr ⟨hab,
            Finset.mem_map.mpr ⟨a, ha, rfl⟩, Finset.mem_map.mpr ⟨b, hb, rfl⟩⟩
      · intro _ _ _ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
          obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
          exact ⟨s(a', b'), edgeFinsetOn_mk_mem.mpr ⟨hab, ha', hb'⟩, rfl⟩
    have hU_ef_eq : C.edgeFinsetOn U = {e ∈ Cf | ∀ v ∈ e, v ∈ U} := by
      ext e; induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [edgeFinsetOn_mk_mem, Finset.mem_filter, ← hC_ef, mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    have h4' := hC_spec.2.2.1 U hU_ssub (by omega)
    rw [← hU_ef_eq] at h4'
    dsimp only [V_C] at hS_eq
    omega

private lemma card_sdiff_eq_of_maximal_ear [DecidableEq V] {G H C : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel C.Adj]
    (hmin : G.IsMinMConnected) (hHG : H ≤ G) (hCG : C ≤ G) (hHC_eq : H ⊔ C = G)
    (hH_rc : H.IsRigidityConnected 2)
    (hC_circ : (G.rigidityMatroid 2).IsCircuit C.edgeSet)
    {a b : V} (hHab : H.Adj a b) (hCab : C.Adj a b)
    {e_star : Sym2 V} (he_star_G : e_star ∈ G.edgeFinset) (he_star_notH : e_star ∉ H.edgeFinset)
    (hmax : ∀ F' : Finset (Sym2 V), H.edgeFinset ⊆ F' → F' ⊂ G.edgeFinset →
      (SimpleGraph.fromEdgeSet (F' : Set (Sym2 V))).IsRigidityConnected 2 →
      F'.card ≤ H.edgeFinset.card) :
    (C.edgeFinset \ H.edgeFinset).card = 2 * (edgeVertices H.edgeFinset)ᶜ.card + 1 := by
  classical
  let M := G.rigidityMatroid 2
  let F := H.edgeFinset
  let Cf := C.edgeFinset
  let V_H := edgeVertices F
  let X := V_Hᶜ
  have h4 := hmin.1.four_le_card
  have hF_subG : F ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (edgeSet_mono hHG (mem_edgeFinset.mp he))
  have hCf_subG : Cf ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (edgeSet_mono hCG (mem_edgeFinset.mp he))
  have hHrig := isRigidOn_edgeVertices_of_isRigidityConnected (H := H) hH_rc
  have hVH4 : 4 ≤ V_H.card := hHrig.1
  have hrkF : M.rk (F : Set (Sym2 V)) = 2 * V_H.card - 3 := by
    dsimp only [M, F]
    rw [coe_edgeFinset, ← Matroid.restrict_rk_eq (G.rigidityMatroid 2) Set.Subset.rfl,
      rigidityMatroid_restrict_of_le hHG 2]
    have hpre : Sym2.map (Subtype.val : ↥(V_H : Set V) → V) ⁻¹' H.edgeSet =
        (H.induce (V_H : Set V)).edgeSet := by
      ext e; induction e using Sym2.inductionOn with | _ x y => simp [SimpleGraph.mem_edgeSet]
    have h1 := rk_eq_rk_induce_preimage (G := H) (W := (V_H : Set V)) Set.Subset.rfl fun e he u hu ↦
      Finset.mem_coe.mpr (mem_edgeVertices.mpr ⟨e, mem_edgeFinset.mpr he, hu⟩)
    rw [hpre, ← (H.induce (V_H : Set V)).rigidityMatroid_ground 2, Matroid.rk_ground,
      ← rigidityRank_def] at h1
    exact h1.trans hHrig.2.2
  have hFE : (F : Set (Sym2 V)) ⊆ M.E := by
    rw [G.rigidityMatroid_ground 2]; exact fun e he ↦ mem_edgeFinset.mp (hF_subG he)
  obtain ⟨I_H, hIH⟩ := M.exists_isBasis (F : Set (Sym2 V)) hFE
  obtain ⟨I_G, hIG, hIH_sub⟩ := hIH.indep.subset_isBasis_of_subset
    (hIH.subset.trans hFE) Set.Subset.rfl
  let IH_fin := (Set.toFinite I_H).toFinset
  let IG_fin := (Set.toFinite I_G).toFinset
  have hIH_f : IH_fin.card = 2 * V_H.card - 3 := by
    dsimp only [IH_fin]
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← hIH.rk_eq_ncard, hrkF]
  have hIG_f : IG_fin.card = 2 * Fintype.card V - 3 := by
    dsimp only [IG_fin]
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← hIG.rk_eq_ncard, Matroid.rk_ground,
      ← rigidityRank_def]
    exact hmin.1.rigidityRank_eq
  have hIH_IG_sub : IH_fin ⊆ IG_fin := fun e he ↦
    (Set.Finite.mem_toFinset _).mpr (hIH_sub ((Set.Finite.mem_toFinset _).mp he))
  have hIG_inter_F : IG_fin ∩ F = IH_fin := by
    have hsub1 : IH_fin ⊆ IG_fin ∩ F := Finset.subset_inter hIH_IG_sub fun e he ↦
      Finset.mem_coe.mp (hIH.subset ((Set.Finite.mem_toFinset _).mp he))
    have hsub2 : ((IG_fin ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) := by
      rw [Finset.coe_inter]; exact Set.inter_subset_right
    have hind : M.Indep ((IG_fin ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) :=
      hIG.indep.subset
        (by rw [Finset.coe_inter, Set.Finite.coe_toFinset]; exact Set.inter_subset_left)
    have hcard_le : (IG_fin ∩ F).card ≤ IH_fin.card := by
      have h1 : ((IG_fin ∩ F : Finset (Sym2 V)) : Set (Sym2 V)).ncard ≤
          M.rk (F : Set (Sym2 V)) := by
        rw [← hind.rk_eq_ncard]; exact M.rk_mono hsub2
      rw [Set.ncard_coe_finset, hrkF] at h1; omega
    exact (Finset.eq_of_subset_of_card_le hsub1 hcard_le).symm
  have hCfF_eq : G.edgeFinset \ F = Cf \ F := by
    ext e; simp only [Finset.mem_sdiff, F, Cf, mem_edgeFinset]
    constructor
    · rintro ⟨heG, henotF⟩
      rw [← hHC_eq, edgeSet_sup] at heG
      exact ⟨heG.resolve_left henotF, henotF⟩
    · rintro ⟨heC, henotF⟩
      exact ⟨edgeSet_mono hCG heC, henotF⟩
  have hIG_diff_sub : IG_fin \ IH_fin ⊆ Cf \ F := by
    rw [← hCfF_eq]; intro e he
    obtain ⟨heIG, henotIH⟩ := Finset.mem_sdiff.mp he
    have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr
      (by rw [← G.rigidityMatroid_ground 2]; exact hIG.subset ((Set.Finite.mem_toFinset _).mp heIG))
    refine Finset.mem_sdiff.mpr ⟨heG, fun heF ↦ henotIH ?_⟩
    rw [← hIG_inter_F]; exact Finset.mem_inter.mpr ⟨heIG, heF⟩
  have hX_card : X.card + V_H.card = Fintype.card V := by
    dsimp only [X]; rw [Finset.card_compl]; have := Finset.card_le_univ V_H; omega
  have hIG_diff_card : (IG_fin \ IH_fin).card = 2 * X.card := by
    rw [Finset.card_sdiff_of_subset hIH_IG_sub]; omega
  have hdiff_ge : 2 * X.card + 1 ≤ (Cf \ F).card := by
    by_contra hlt
    have hle : (Cf \ F).card ≤ 2 * X.card := by omega
    have hGF_eq : G.edgeSet \ (F : Set (Sym2 V)) = ((Cf \ F : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [← hCfF_eq, Finset.coe_sdiff, G.coe_edgeFinset]
    have hrk_diff_le : M.rk (G.edgeSet \ (F : Set (Sym2 V))) ≤ (Cf \ F).card := by
      rw [hGF_eq]
      exact (M.rk_le_ncard (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset])
    have hF_ne : (F : Set (Sym2 V)).Nonempty := ⟨s(a, b), mem_edgeFinset.mpr hHab⟩
    have hC_ne : (G.edgeSet \ (F : Set (Sym2 V))).Nonempty :=
      ⟨e_star, mem_edgeFinset.mp he_star_G, he_star_notH⟩
    have hMbd := (isMConnected_iff_rk_add_ge h4 hmin.1.2).mp hmin.1 (F : Set (Sym2 V))
      (fun e he ↦ mem_edgeFinset.mp (hF_subG he)) hF_ne hC_ne
    dsimp only [M] at hrkF hrk_diff_le
    rw [hrkF] at hMbd
    omega
  have hdiff_le : (Cf \ F).card ≤ 2 * X.card + 1 := by
    by_contra hgt
    have h2 : 2 ≤ ((Cf \ F) \ IG_fin).card := by
      have hsub : (Cf \ F) \ IG_fin = (Cf \ F) \ (IG_fin \ IH_fin) := by
        ext e; simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨h4, _⟩ ↦ h3 h4⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun h4 ↦ h3 ⟨h4, fun h5 ↦
            h2 (Finset.mem_coe.mp (hIH.subset ((Set.Finite.mem_toFinset _).mp h5)))⟩⟩⟩
      rw [hsub, Finset.card_sdiff_of_subset hIG_diff_sub, hIG_diff_card]; omega
    obtain ⟨f₁, hf₁, f₂, hf₂, hf12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((Cf \ F) \ IG_fin).card)
    obtain ⟨hf₁_cf, hf₁_notIG⟩ := Finset.mem_sdiff.mp hf₁
    obtain ⟨hf₂_cf, hf₂_notIG⟩ := Finset.mem_sdiff.mp hf₂
    obtain ⟨hf₁_C, hf₁_notF⟩ := Finset.mem_sdiff.mp hf₁_cf
    obtain ⟨hf₂_C, hf₂_notF⟩ := Finset.mem_sdiff.mp hf₂_cf
    have hf₁_E : f₁ ∈ M.E := by
      rw [G.rigidityMatroid_ground 2]; exact mem_edgeFinset.mp (hCf_subG hf₁_C)
    have hf₁_notI : f₁ ∉ I_G := fun h ↦ hf₁_notIG ((Set.Finite.mem_toFinset _).mpr h)
    have hf₂_notI : f₂ ∉ I_G := fun h ↦ hf₂_notIG ((Set.Finite.mem_toFinset _).mpr h)
    have hIG_base : M.IsBase I_G := Matroid.isBasis_ground_iff.mp hIG
    let D_set := M.fundCircuit f₁ I_G
    have hD_circ : M.IsCircuit D_set := hIG_base.fundCircuit_isCircuit hf₁_E hf₁_notI
    have hf₁_D : f₁ ∈ D_set := M.mem_fundCircuit f₁ I_G
    have hD_sub_ins : D_set ⊆ insert f₁ I_G := M.fundCircuit_subset_insert f₁ I_G
    have hf₂_notD : f₂ ∉ D_set := fun h ↦ by
      rcases Set.mem_insert_iff.mp (hD_sub_ins h) with rfl | hI
      · exact hf12 rfl
      · exact hf₂_notI hI
    have hD_meet_F : (D_set ∩ (F : Set (Sym2 V))).Nonempty := by
      by_contra hem
      have hD_sub_C : D_set ⊆ C.edgeSet := by
        intro e heD
        have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr
          (by rw [← G.rigidityMatroid_ground 2]; exact hD_circ.subset_ground heD)
        have henotF : e ∉ F := fun heF ↦ hem ⟨e, heD, heF⟩
        have heCF : e ∈ Cf \ F := hCfF_eq ▸ Finset.mem_sdiff.mpr ⟨heG, henotF⟩
        exact mem_edgeFinset.mp (Finset.mem_sdiff.mp heCF).1
      have hDC_eq : D_set = C.edgeSet := hD_circ.eq_of_subset_isCircuit hC_circ hD_sub_C
      exact hem ⟨s(a, b), hDC_eq.symm ▸ hCab, mem_edgeFinset.mpr hHab⟩
    obtain ⟨em, hemD, hemF⟩ := hD_meet_F
    let Df := (Set.toFinite D_set).toFinset
    have hDf_coe : (Df : Set (Sym2 V)) = D_set := Set.Finite.coe_toFinset _
    let D := SimpleGraph.fromEdgeSet D_set
    have hD_es : D.edgeSet = D_set := by
      rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
      rw [Set.disjoint_left]; intro e he hd
      exact G.not_isDiag_of_mem_edgeSet
        (by rw [← G.rigidityMatroid_ground 2]; exact hD_circ.subset_ground he) hd
    have hD_rc : D.IsRigidityConnected 2 := isRigidityConnected_of_isCircuit hD_circ
    have hHD_rc : (H ⊔ D).IsRigidityConnected 2 := by
      induction em using Sym2.inductionOn with
      | _ u₁ u₂ =>
        have h1 : H.Adj u₁ u₂ := mem_edgeFinset.mp hemF
        have h2 : D.Adj u₁ u₂ := by
          have : s(u₁, u₂) ∈ D.edgeSet := hD_es ▸ hemD; exact this
        exact isRigidityConnected_sup_of_common_edge hH_rc hD_rc h1 h2
    have hDf_subG : Df ⊆ G.edgeFinset := fun e he ↦ by
      rw [mem_edgeFinset, ← G.rigidityMatroid_ground 2]
      exact hD_circ.subset_ground (hDf_coe ▸ he)
    have hFD_ssub : F ∪ Df ⊂ G.edgeFinset := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.union_subset hF_subG hDf_subG, fun heq ↦ by
        have hf₂_in : f₂ ∈ F ∪ Df := heq ▸ hCf_subG hf₂_C
        rcases Finset.mem_union.mp hf₂_in with h1 | h2
        · exact hf₂_notF h1
        · exact hf₂_notD (hDf_coe ▸ h2)⟩
    have hfrom : SimpleGraph.fromEdgeSet ((F ∪ Df : Finset (Sym2 V)) : Set (Sym2 V)) = H ⊔ D := by
      rw [Finset.coe_union, hDf_coe, ← hD_es, coe_edgeFinset, ← edgeSet_sup, fromEdgeSet_edgeSet]
    have hle := hmax (F ∪ Df) Finset.subset_union_left hFD_ssub (hfrom.symm ▸ hHD_rc)
    have hlt : F.card < (F ∪ Df).card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦
        hf₁_notF (h ▸ Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hf₁_D))⟩)
    dsimp only [F] at hle hlt; omega
  dsimp only [F, Cf, X, V_H] at hdiff_ge hdiff_le; omega

private lemma isCritical_inter_of_card_sdiff [DecidableEq V] {G H C : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel C.Adj]
    (hmin : G.IsMinMConnected) (hHG : H ≤ G) (hCG : C ≤ G)
    (hH_rc : H.IsRigidityConnected 2)
    (hC_circ : (G.rigidityMatroid 2).IsCircuit C.edgeSet)
    {a b : V} (hHab : H.Adj a b) (hCab : C.Adj a b)
    (hX_ne : (edgeVertices H.edgeFinset)ᶜ.Nonempty)
    (hX_sub_VC : (edgeVertices H.edgeFinset)ᶜ ⊆ edgeVertices C.edgeFinset)
    (hdiff_eq : (C.edgeFinset \ H.edgeFinset).card = 2 * (edgeVertices H.edgeFinset)ᶜ.card + 1) :
    (C.induce (edgeVertices C.edgeFinset : Set V)).IsCritical
      (Finset.univ.filter fun u : ↥(edgeVertices C.edgeFinset : Set V) ↦
        u.val ∈ edgeVertices H.edgeFinset) := by
  classical
  let V_H := edgeVertices H.edgeFinset
  let V_C := edgeVertices C.edgeFinset
  let X := V_Hᶜ
  let W : Finset V := V_C ∩ V_H
  let W_C : Finset ↥(V_C : Set V) := Finset.univ.filter fun u ↦ u.val ∈ V_H
  have hC_spec := isCircuit_planar_spec (G := G) (F := C.edgeFinset) (by rwa [coe_edgeFinset])
  have hmap : W_C.map ⟨Subtype.val, Subtype.val_injective⟩ = W := by
    ext u; simp only [Finset.mem_map, W_C, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, W, Finset.mem_inter]
    exact ⟨fun ⟨x, hxH, hxu⟩ ↦ ⟨hxu ▸ x.property, hxu ▸ hxH⟩, fun ⟨huC, huH⟩ ↦ ⟨⟨u, huC⟩, huH, rfl⟩⟩
  have hW_card : W.card = W_C.card := by rw [← hmap, Finset.card_map]
  have hVC_split : V_C.card = W.card + X.card := by
    have hu : W ∪ X = V_C := by
      ext u; simp only [Finset.mem_union, W, Finset.mem_inter, X, Finset.mem_compl]
      exact ⟨fun h ↦ h.elim (·.1) (fun hx ↦ hX_sub_VC (Finset.mem_compl.mpr hx)),
        fun huC ↦ if h : u ∈ V_H then Or.inl ⟨huC, h⟩ else Or.inr h⟩
    have hd : Disjoint W X := Finset.disjoint_left.mpr fun u huW huX ↦
      (Finset.mem_compl.mp huX) (Finset.mem_inter.mp huW).2
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hCf_inter_F : C.edgeFinset ∩ H.edgeFinset = C.edgeFinsetOn W := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_inter, edgeFinsetOn_mk_mem, W, mem_edgeFinset]
      constructor
      · rintro ⟨hCxy, hHxy⟩
        exact ⟨hCxy,
          ⟨mem_edgeVertices.mpr ⟨s(x, y), mem_edgeFinset.mpr hCxy, by simp⟩,
           mem_edgeVertices.mpr ⟨s(x, y), mem_edgeFinset.mpr hHxy, by simp⟩⟩,
          ⟨mem_edgeVertices.mpr ⟨s(x, y), mem_edgeFinset.mpr hCxy, by simp⟩,
           mem_edgeVertices.mpr ⟨s(x, y), mem_edgeFinset.mpr hHxy, by simp⟩⟩⟩
      · rintro ⟨hCxy, ⟨_, hxH⟩, ⟨_, hyH⟩⟩
        exact ⟨hCxy, hmin.adj_of_isRigidityConnected_le hHG hH_rc hxH hyH (hCG hCxy)⟩
  have hW2 : 2 ≤ W.card := by
    have hsub : ({a, b} : Finset V) ⊆ W := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨mem_edgeVertices.mpr ⟨s(u, b), mem_edgeFinset.mpr hCab, by simp⟩,
           mem_edgeVertices.mpr ⟨s(u, b), mem_edgeFinset.mpr hHab, by simp⟩⟩
      · exact Finset.mem_inter.mpr
          ⟨mem_edgeVertices.mpr ⟨s(a, u), mem_edgeFinset.mpr hCab, by simp⟩,
           mem_edgeVertices.mpr ⟨s(a, u), mem_edgeFinset.mpr hHab, by simp⟩⟩
    calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hHab.ne).symm
      _ ≤ W.card := Finset.card_le_card hsub
  have hCW_card : (C.edgeFinsetOn W).card = 2 * W.card - 3 := by
    have hsplit := Finset.card_sdiff_add_card_inter C.edgeFinset H.edgeFinset
    have hCf_card : C.edgeFinset.card = 2 * V_C.card - 2 := by
      dsimp only at hC_spec; exact hC_spec.2.1
    rw [hdiff_eq, hCf_inter_F, hCf_card] at hsplit
    dsimp only [X, V_H] at hVC_split
    omega
  have hWC_edges : ((C.induce (V_C : Set V)).edgeFinsetOn W_C).card =
      (C.edgeFinsetOn W).card := by
    rw [← hmap]
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hxy, hx, hy⟩ := edgeFinsetOn_mk_mem.mp he
        exact edgeFinsetOn_mk_mem.mpr ⟨hxy,
          Finset.mem_map.mpr ⟨x, hx, rfl⟩, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩
    · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hxy, hx, hy⟩ := edgeFinsetOn_mk_mem.mp he
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hy
        exact ⟨s(a', b'), edgeFinsetOn_mk_mem.mpr ⟨hxy, ha', hb'⟩, rfl⟩
  have hWC_ne : W_C ≠ Finset.univ := fun heq ↦ by
    obtain ⟨x, hxX⟩ := hX_ne
    have hx_in : (⟨x, hX_sub_VC hxX⟩ : ↥(V_C : Set V)) ∈ W_C := heq ▸ Finset.mem_univ _
    exact (Finset.mem_compl.mp hxX) (Finset.mem_filter.mp hx_in).2
  rw [isCritical_iff_edgeFinsetOn]
  dsimp only [W_C, V_H, V_C] at hW_card hWC_edges
  exact ⟨hWC_ne, by omega, by omega⟩

/-- **Last-Ear Existence**: if `G` is minimally $M$-connected and not a planar circuit, with
`G.Adj a b` and `c : V`, then `G = H ⊔ C` where `H, C ≤ G` are induced rigidity-connected
subgraphs on `V_H := edgeVertices H.edgeFinset` and `V_C := edgeVertices C.edgeFinset`,
`{a, b, c} ⊆ V_H`, `X := V_Hᶜ` is nonempty and `⊆ V_C`, `C[V_C]` is a planar circuit, and
`V_C ∩ V_H` is critical in `C[V_C]`. -/
theorem exists_last_ear_of_isMinMConnected_not_circuit [DecidableEq V] {G : SimpleGraph V}
    (hmin : G.IsMinMConnected) (hnotC : ¬ G.IsPlanarCircuit)
    {a b : V} (hab : G.Adj a b) (c : V) :
    ∃ H C : SimpleGraph V,
      H ≤ G ∧ C ≤ G ∧ H ⊔ C = G ∧
      H.IsRigidityConnected 2 ∧ C.IsRigidityConnected 2 ∧
      (∀ [DecidableRel H.Adj], a ∈ edgeVertices H.edgeFinset ∧ b ∈ edgeVertices H.edgeFinset ∧
        c ∈ edgeVertices H.edgeFinset ∧ (edgeVertices H.edgeFinset)ᶜ.Nonempty) ∧
      (∀ [DecidableRel H.Adj] [DecidableRel C.Adj],
        (edgeVertices H.edgeFinset)ᶜ ⊆ edgeVertices C.edgeFinset ∧
        (C.induce (edgeVertices C.edgeFinset : Set V)).IsPlanarCircuit ∧
        (C.induce (edgeVertices C.edgeFinset : Set V)).IsCritical
          (Finset.univ.filter fun u : ↥(edgeVertices C.edgeFinset : Set V) ↦
            u.val ∈ edgeVertices H.edgeFinset)) := by
  classical
  let M := G.rigidityMatroid 2
  obtain ⟨d, hcd, hne_e⟩ : ∃ d : V, G.Adj c d ∧ s(c, d) ≠ s(a, b) := by
    have hdegc : 3 ≤ (G.neighborFinset c).card := by
      rw [card_neighborFinset_eq_degree]; exact hmin.1.three_le_degree c
    obtain ⟨u₁, hu₁, hne1⟩ : ∃ u ∈ G.neighborFinset c, u ∉ ({a, b} : Finset V) := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card hall
      have h2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hab.ne
      omega
    have hcu : G.Adj c u₁ := (G.mem_neighborFinset c u₁).mp hu₁
    refine ⟨u₁, hcu, fun heq ↦ ?_⟩
    simp only [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact hne1 (h1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    · exact hne1 (h1.symm ▸ Finset.mem_insert_self a {b})
  have hrel0 : M.CircuitRel s(a, b) s(c, d) :=
    (Matroid.connected_iff_forall_circuitRel.mp hmin.1.1.2) s(a, b)
      (by rw [G.rigidityMatroid_ground 2]; exact hab) s(c, d)
      (by rw [G.rigidityMatroid_ground 2]; exact hcd)
  obtain ⟨C₀_set, hC₀_circ, hab_C₀, hcd_C₀⟩ := (Matroid.circuitRel_iff_of_ne hne_e.symm).mp hrel0
  let C₀ : Finset (Sym2 V) := (Set.toFinite C₀_set).toFinset
  have hC₀_coe : (C₀ : Set (Sym2 V)) = C₀_set := Set.Finite.coe_toFinset _
  have hab_C₀f : s(a, b) ∈ C₀ := (Set.Finite.mem_toFinset _).mpr hab_C₀
  have hcd_C₀f : s(c, d) ∈ C₀ := (Set.Finite.mem_toFinset _).mpr hcd_C₀
  have hC₀_sub : C₀ ⊆ G.edgeFinset := fun e he ↦ by
    rw [mem_edgeFinset, ← G.rigidityMatroid_ground 2]
    exact hC₀_circ.subset_ground (hC₀_coe ▸ he)
  have hC₀_ssub : C₀ ⊂ G.edgeFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hC₀_sub, fun heq ↦ hnotC ?_⟩
    have hGE_circ : M.IsCircuit (G.edgeFinset : Set (Sym2 V)) := by
      rw [← heq, hC₀_coe]; exact hC₀_circ
    have hsp := isCircuit_planar_spec hGE_circ
    dsimp only at hsp
    have hEV : edgeVertices G.edgeFinset = Finset.univ := edgeVertices_edgeFinset_eq_univ hmin.1.2
    rw [hEV, Finset.card_univ] at hsp
    rw [isPlanarCircuit_iff_edgeFinsetOn]
    refine ⟨hsp.1, hsp.2.1, fun U hUne hU2 ↦ ?_⟩
    have hUeq : G.edgeFinsetOn U = {e ∈ G.edgeFinset | ∀ v ∈ e, v ∈ U} := by
      ext e; induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [edgeFinsetOn_mk_mem, Finset.mem_filter, mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    rw [hUeq]; exact hsp.2.2.1 U (Finset.ssubset_univ_iff.mpr hUne) hU2
  let 𝒮 : Finset (Finset (Sym2 V)) :=
    G.edgeFinset.powerset.filter fun F ↦ C₀ ⊆ F ∧ F ⊂ G.edgeFinset ∧
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsRigidityConnected 2
  have hC₀_mem : C₀ ∈ 𝒮 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hC₀_sub, Finset.Subset.rfl, hC₀_ssub,
      hC₀_coe.symm ▸ isRigidityConnected_of_isCircuit hC₀_circ⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image 𝒮 Finset.card ⟨C₀, hC₀_mem⟩
  obtain ⟨hF_pow, hC₀_F, hF_ssub, hH_rc⟩ := Finset.mem_filter.mp hF_mem
  have hF_subG : F ⊆ G.edgeFinset := Finset.mem_powerset.mp hF_pow
  obtain ⟨H, hH_def⟩ : ∃ H : SimpleGraph V, H = SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) :=
    ⟨_, rfl⟩
  rw [← hH_def] at hH_rc
  have hH_es : H.edgeSet = (F : Set (Sym2 V)) := by
    rw [hH_def, edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
    rw [Set.disjoint_left]; intro e he hd
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hF_subG he)) hd
  have hHG : H ≤ G := fun u v huv ↦ by
    have : s(u, v) ∈ H.edgeSet := huv
    rw [hH_es] at this; exact mem_edgeFinset.mp (hF_subG this)
  obtain ⟨e_star, he_star_G, he_star_notF⟩ : ∃ e ∈ G.edgeFinset, e ∉ F := by
    by_contra hall; push Not at hall
    exact hF_ssub.ne (Finset.Subset.antisymm hF_subG hall)
  have hne_star : s(a, b) ≠ e_star := fun h ↦ he_star_notF (h ▸ hC₀_F hab_C₀f)
  have hrel_star : M.CircuitRel s(a, b) e_star :=
    (Matroid.connected_iff_forall_circuitRel.mp hmin.1.1.2) s(a, b)
      (by rw [G.rigidityMatroid_ground 2]; exact hab) e_star
      (by rw [G.rigidityMatroid_ground 2]; exact mem_edgeFinset.mp he_star_G)
  obtain ⟨C_set, hC_circ, hab_C, hstar_C⟩ := (Matroid.circuitRel_iff_of_ne hne_star).mp hrel_star
  let Cf : Finset (Sym2 V) := (Set.toFinite C_set).toFinset
  have hCf_coe : (Cf : Set (Sym2 V)) = C_set := Set.Finite.coe_toFinset _
  have hstar_Cf : e_star ∈ Cf := (Set.Finite.mem_toFinset _).mpr hstar_C
  have hCf_subG : Cf ⊆ G.edgeFinset := fun e he ↦ by
    rw [mem_edgeFinset, ← G.rigidityMatroid_ground 2]
    exact hC_circ.subset_ground (hCf_coe ▸ he)
  obtain ⟨C, hC_def⟩ : ∃ C : SimpleGraph V, C = SimpleGraph.fromEdgeSet C_set := ⟨_, rfl⟩
  have hC_es : C.edgeSet = C_set := by
    rw [hC_def, edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
    rw [Set.disjoint_left]; intro e he hd
    exact G.not_isDiag_of_mem_edgeSet
      (mem_edgeFinset.mp (hCf_subG ((Set.Finite.mem_toFinset _).mpr he))) hd
  have hCG : C ≤ G := fun u v huv ↦ by
    have : s(u, v) ∈ C.edgeSet := huv
    rw [hC_es] at this; exact mem_edgeFinset.mp (hCf_subG ((Set.Finite.mem_toFinset _).mpr this))
  have hC_rc : C.IsRigidityConnected 2 := hC_def.symm ▸ isRigidityConnected_of_isCircuit hC_circ
  have hHab : H.Adj a b := by
    have : s(a, b) ∈ H.edgeSet := hH_es ▸ hC₀_F hab_C₀f; exact this
  have hHcd : H.Adj c d := by
    have : s(c, d) ∈ H.edgeSet := hH_es ▸ hC₀_F hcd_C₀f; exact this
  have hCab : C.Adj a b := by
    have : s(a, b) ∈ C.edgeSet := hC_es ▸ hab_C; exact this
  have hHC_eq : H ⊔ C = G := by
    have hHC_rc : (H ⊔ C).IsRigidityConnected 2 :=
      isRigidityConnected_sup_of_common_edge hH_rc hC_rc hHab hCab
    have hHC_es : (H ⊔ C).edgeSet = ((F ∪ Cf : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [edgeSet_sup, hH_es, hC_es, Finset.coe_union, hCf_coe]
    have hFC_sub : F ∪ Cf ⊆ G.edgeFinset := Finset.union_subset hF_subG hCf_subG
    have hFC_eq : F ∪ Cf = G.edgeFinset := by
      by_contra hne
      have hmem : F ∪ Cf ∈ 𝒮 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFC_sub,
          hC₀_F.trans Finset.subset_union_left,
          Finset.ssubset_iff_subset_ne.mpr ⟨hFC_sub, hne⟩, ?_⟩
        have hfrom : SimpleGraph.fromEdgeSet ((F ∪ Cf : Finset (Sym2 V)) : Set (Sym2 V)) =
            H ⊔ C := by
          rw [← hHC_es, fromEdgeSet_edgeSet]
        rwa [hfrom]
      have hle := hF_max (F ∪ Cf) hmem
      have hlt : F.card < (F ∪ Cf).card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦
          he_star_notF (h ▸ Finset.mem_union_right _ hstar_Cf)⟩)
      omega
    ext u v
    simp only [← SimpleGraph.mem_edgeSet, hHC_es, hFC_eq, Finset.mem_coe, mem_edgeFinset]
  refine ⟨H, C, hHG, hCG, hHC_eq, hH_rc, hC_rc, ?_, ?_⟩
  · intro _
    have hH_ef : H.edgeFinset = F := by ext e; rw [mem_edgeFinset, hH_es, Finset.mem_coe]
    refine ⟨mem_edgeVertices.mpr ⟨s(a, b), mem_edgeFinset.mpr hHab, by simp⟩,
      mem_edgeVertices.mpr ⟨s(a, b), mem_edgeFinset.mpr hHab, by simp⟩,
      mem_edgeVertices.mpr ⟨s(c, d), mem_edgeFinset.mpr hHcd, by simp⟩, ?_⟩
    by_contra hem
    have hVH_univ : edgeVertices H.edgeFinset = Finset.univ := by
      rw [← compl_compl (edgeVertices H.edgeFinset),
        Finset.not_nonempty_iff_eq_empty.mp hem, Finset.compl_empty]
    have hHG_eq : H = G := le_antisymm hHG fun u v huv ↦
      hmin.adj_of_isRigidityConnected_le hHG hH_rc
        (hVH_univ ▸ Finset.mem_univ u) (hVH_univ ▸ Finset.mem_univ v) huv
    exact hF_ssub.ne (by ext e; rw [← hH_ef, mem_edgeFinset, mem_edgeFinset, hHG_eq])
  · intro _ _
    have hH_ef : H.edgeFinset = F := by ext e; rw [mem_edgeFinset, hH_es, Finset.mem_coe]
    have hC_ef : C.edgeFinset = Cf := by
      ext e; rw [mem_edgeFinset, hC_es, ← hCf_coe, Finset.mem_coe]
    have hX_ne : (edgeVertices H.edgeFinset)ᶜ.Nonempty := by
      by_contra hem
      have hVH_univ : edgeVertices H.edgeFinset = Finset.univ := by
        rw [← compl_compl (edgeVertices H.edgeFinset),
          Finset.not_nonempty_iff_eq_empty.mp hem, Finset.compl_empty]
      have hHG_eq : H = G := le_antisymm hHG fun u v huv ↦
        hmin.adj_of_isRigidityConnected_le hHG hH_rc
          (hVH_univ ▸ Finset.mem_univ u) (hVH_univ ▸ Finset.mem_univ v) huv
      exact hF_ssub.ne (by ext e; rw [← hH_ef, mem_edgeFinset, mem_edgeFinset, hHG_eq])
    have hX_sub_VC : (edgeVertices H.edgeFinset)ᶜ ⊆ edgeVertices C.edgeFinset := by
      intro u huX
      obtain ⟨w, huw⟩ := hmin.1.2 u
      have hnotH : ¬ H.Adj u w := fun h ↦
        (Finset.mem_compl.mp huX) (mem_edgeVertices.mpr ⟨s(u, w), mem_edgeFinset.mpr h, by simp⟩)
      have hCuw : C.Adj u w := (hHC_eq.symm ▸ huw).resolve_left hnotH
      exact mem_edgeVertices.mpr ⟨s(u, w), mem_edgeFinset.mpr hCuw, by simp⟩
    have hdiff_eq := card_sdiff_eq_of_maximal_ear hmin hHG hCG hHC_eq hH_rc
      (hC_es.symm ▸ hC_circ) hHab hCab he_star_G (hH_ef.symm ▸ he_star_notF)
      fun F' hHF' hF'ssub hF'rc ↦ by
        rw [hH_ef] at hHF' ⊢
        exact hF_max F' (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hF'ssub.1, hC₀_F.trans hHF', hF'ssub, hF'rc⟩)
    exact ⟨hX_sub_VC, isPlanarCircuit_induce_of_isCircuit (hCf_coe.symm ▸ hC_circ) hC_ef,
      isCritical_inter_of_card_sdiff hmin hHG hCG hH_rc (hC_es.symm ▸ hC_circ)
        hHab hCab hX_ne hX_sub_VC hdiff_eq⟩

end LastEar

end SimpleGraph
