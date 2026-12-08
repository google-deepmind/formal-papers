/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S5Part1Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM04.Patchwork.Stars
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S4
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM04.Patchwork.Menger

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S5Part1`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S5Part1Part1`.
-/

public section
namespace PaperLib.GraphMinor.GM18
open Hypergraph SimpleGraph
universe u v w
variable {α : Type u} {β : Type v} {Ω : Type w}

open Classical in
theorem isSeparation_placeSumStep_sdiff (P : UnlabeledPatchwork α β)
    {ℒ : Set (RootedHypergraph α β)} (hℒ : IsRootedLocation P.G ℒ)
    {S : Finset (RootedHypergraph α β)} {A₀ : RootedHypergraph α β}
    (hS : insert A₀ S ⊆ hℒ.finite.toFinset) (hnotMem : A₀ ∉ S) :
    have hS' : S ⊆ hℒ.finite.toFinset := (Finset.subset_insert A₀ S).trans hS
    (placeSumStepPatchwork P hℒ S hS').G.IsSeparation
      (placeNewEdgeSum A₀)
      (placeSumStepSide P.G hℒ S A₀) := by
  intro hS'
  have hA₀_fin : A₀ ∈ hℒ.finite.toFinset := hS (Finset.mem_insert_self A₀ S)
  have hA₀_ℒ : A₀ ∈ ℒ := hℒ.finite.mem_toFinset.1 hA₀_fin
  have hA₀_sdiff : A₀ ∈ hℒ.finite.toFinset \ S := Finset.mem_sdiff.2 ⟨hA₀_fin, hnotMem⟩
  have hle_amb_B := placeSumStepSide_le_ambient hℒ hS' A₀
  have hle_amb_A : (placeNewEdgeSum A₀).toHypergraph ≤ placeSumAmbient P.G hℒ :=
    placeNewEdgeSum_le_placeSumAmbient hℒ hA₀_ℒ
  have hInsert_erase : insert A₀ ((hℒ.finite.toFinset \ S).erase A₀) = hℒ.finite.toFinset \ S :=
    Finset.insert_erase hA₀_sdiff
  have hunion_eq :
      (placeNewEdgeSum A₀).toHypergraph ∪
        (placeSumStepSide P.G hℒ S A₀).toHypergraph =
      (placeSumStepHypergraph P.G hℒ S).toHypergraph := by
    change (placeNewEdgeSum A₀).toHypergraph ∪
      ((mapInlH _ (rootedLocationCore P.G ℒ) ∪
        biUnion (S.erase A₀) (fun A ↦ mapInlH _ A.toHypergraph)) ∪
        biUnion ((hℒ.finite.toFinset \ S).erase A₀) (fun A ↦ (placeNewEdgeSum A).toHypergraph)) =
      (mapInlH _ (rootedLocationCore P.G ℒ) ∪
        biUnion S (fun A ↦ mapInlH _ A.toHypergraph)) ∪
        biUnion (hℒ.finite.toFinset \ S) (fun A ↦ (placeNewEdgeSum A).toHypergraph)
    conv_rhs => rw [← hInsert_erase, biUnion_insert]
    rw [Finset.erase_eq_of_notMem hnotMem, ← GM10.union_assoc,
      GM10.union_comm (placeNewEdgeSum A₀).toHypergraph, GM10.union_assoc]
  have hA_le : (placeNewEdgeSum A₀).toHypergraph ≤
      (placeSumStepHypergraph P.G hℒ S).toHypergraph :=
    hunion_eq ▸ GM10.le_union_left hle_amb_A hle_amb_B
  have hB_le : (placeSumStepSide P.G hℒ S A₀).toHypergraph ≤
      (placeSumStepHypergraph P.G hℒ S).toHypergraph :=
    hunion_eq ▸ GM10.le_union_right hle_amb_A hle_amb_B
  have hdisjE : Disjoint (placeNewEdgeSum A₀).edgeSet
      (placeSumStepSide P.G hℒ S A₀).edgeSet := by
    rw [Set.disjoint_left]
    rintro _ rfl ((⟨_, _, hEq⟩ | he_S) | he_sdiff)
    · cases hEq
    · simp only [biUnion, Set.mem_iUnion, mapInlH, Set.mem_image, reduceCtorEq, and_false,
        exists_false] at he_S
    · simp only [biUnion, Set.mem_iUnion, placeNewEdgeSum, Set.mem_singleton_iff,
        Sum.inr.injEq] at he_sdiff
      rcases he_sdiff with ⟨A, hA_erase, rfl⟩
      exact Finset.ne_of_mem_erase hA_erase rfl
  have hroot_core : A₀.rootSet ⊆ (rootedLocationCore P.G ℒ).vertexSet :=
    mem_rootSet_subset_rootedLocationCore hℒ hA₀_ℒ
  have hcore_B : (rootedLocationCore P.G ℒ).vertexSet ⊆
      (placeSumStepSide P.G hℒ S A₀).vertexSet := fun _ hv ↦ Or.inl (Or.inl hv)
  refine ⟨⟨hA_le, hB_le, hunion_eq, Set.disjoint_iff_inter_eq_empty.1 hdisjE⟩, rfl, ?_⟩
  ext v
  change v ∈ A₀.rootSet ↔ v ∈ A₀.rootSet ∧ v ∈ (placeSumStepSide P.G hℒ S A₀).vertexSet
  exact ⟨fun hv ↦ ⟨hv, hcore_B (hroot_core hv)⟩, fun h ↦ h.1⟩

open Classical in
/-- Claim (1) in the proof of (5.4) (Graph Minors XVIII, Section 5, page 94):
`gr(P₁ | A_j) = gr(P₂ | A'_j)`, where `A_j` is `mapInlRooted _ A₀` in `P_{insert A₀ S}` and `A'_j`
is
`placeNewEdgeSum A₀` in `P_S`. -/
theorem lemma_5_4_claim_1 (P : UnlabeledPatchwork α β)
    {ℒ : Set (RootedHypergraph α β)} (hℒ : IsRootedLocation P.G ℒ)
    {S : Finset (RootedHypergraph α β)} {A₀ : RootedHypergraph α β}
    (hS : insert A₀ S ⊆ hℒ.finite.toFinset)
    (hS' : S ⊆ hℒ.finite.toFinset)
    (hnotMem : A₀ ∉ S) :
    feasibleGroupings
        ((placeSumStepPatchwork P hℒ (insert A₀ S) hS).restrict (mapInlRooted _ A₀)) =
      feasibleGroupings
        ((placeSumStepPatchwork P hℒ S hS').restrict (placeNewEdgeSum A₀)) := by
  have hA₀_fin : A₀ ∈ hℒ.finite.toFinset := hS (Finset.mem_insert_self A₀ S)
  have hA₀_ℒ : A₀ ∈ ℒ := hℒ.finite.mem_toFinset.1 hA₀_fin
  have hsep_ins := isSeparation_placeSumStep_insert P hℒ hS hnotMem
  have hsep_sd := isSeparation_placeSumStep_sdiff P hℒ hS hnotMem
  have h₁ : feasibleGroupings (P.restrict A₀) =
      feasibleGroupings
        ((placeSumStepPatchwork P hℒ (insert A₀ S) hS).restrict (mapInlRooted _ A₀)) := by
    refine feasibleGroupings_eq_of_edge_bij (P.restrict A₀)
      ((placeSumStepPatchwork P hℒ (insert A₀ S) hS).restrict (mapInlRooted _ A₀))
      Sum.inl rfl rfl rfl Sum.inl_injective.injOn ?_
    intro e he
    rw [(placeSumStepPatchwork P hℒ (insert A₀ S) hS).restrict_Δ hsep_ins.isSeparation.left_le
      ⟨e, he, rfl⟩, P.restrict_Δ (hℒ.isComplemented hA₀_ℒ).le he]
    rfl
  have h₂ : feasibleGroupings
      ((placeSumStepPatchwork P hℒ S hS').restrict (placeNewEdgeSum A₀)) =
      feasibleGroupings (P.restrict A₀) := by
    have hV : ((placeSumStepPatchwork P hℒ S hS').restrict (placeNewEdgeSum A₀)).G.vertexSet =
        ((placeSumStepPatchwork P hℒ S hS').restrict (placeNewEdgeSum A₀)).G.rootSet := rfl
    have hE : ((placeSumStepPatchwork P hℒ S hS').restrict (placeNewEdgeSum A₀)).G.edgeSet =
        {Sum.inr A₀} := rfl
    have hends : ((placeSumStepPatchwork P hℒ S hS').restrict (placeNewEdgeSum A₀)).G.ends
        (Sum.inr A₀) =
        ((placeSumStepPatchwork P hℒ S hS').restrict (placeNewEdgeSum A₀)).G.rootSet := by
      ext v
      change Sum.inr A₀ = Sum.inr A₀ ∧ v ∈ A₀.rootSet ↔ v ∈ A₀.rootSet
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
    refine GM04.Patch.ext rfl (Set.ext fun K ↦ ?_)
    change IsFeasibleGrouping
      ((placeSumStepPatchwork P hℒ S hS').restrict (placeNewEdgeSum A₀)) K ↔
      K ∈ feasibleGroupings (P.restrict A₀)
    rw [isFeasibleGrouping_singleEdge_iff hE hV hends K]
    change K ∈ (((placeSumStepPatchwork P hℒ S hS').restrict (placeNewEdgeSum A₀)).Δ
      (Sum.inr A₀)).groupings ↔ K ∈ (feasibleGroupings (P.restrict A₀)).groupings
    rw [(placeSumStepPatchwork P hℒ S hS').restrict_Δ hsep_sd.isSeparation.left_le
      (Set.mem_singleton _)]
    rfl
  rw [← h₁, h₂]

open Classical in
/-- By induction on `S ⊆ ℒ`, `feasibleGroupings (placeSumStepPatchwork P hℒ S hS)` equals
`feasibleGroupings (placeSumStepPatchwork P hℒ ∅ _)` (proof of (5.4), page 94). -/
theorem feasibleGroupings_placeSumStepPatchwork (P : UnlabeledPatchwork α β)
    {ℒ : Set (RootedHypergraph α β)} (hℒ : IsRootedLocation P.G ℒ)
    (S : Finset (RootedHypergraph α β)) (hS : S ⊆ hℒ.finite.toFinset) :
    feasibleGroupings (placeSumStepPatchwork P hℒ S hS) =
      feasibleGroupings (placeSumStepPatchwork P hℒ ∅ (Finset.empty_subset _)) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert A₀ S hnotMem ih =>
    have hS' : S ⊆ hℒ.finite.toFinset := (Finset.subset_insert A₀ S).trans hS
    rw [← ih hS']
    refine feasibleGroupings_eq_of_theorem_5_2
      (isSeparation_placeSumStep_insert P hℒ hS hnotMem)
      (isSeparation_placeSumStep_sdiff P hℒ hS hnotMem)
      rfl (fun _ _ ↦ rfl) (lemma_5_4_claim_1 P hℒ hS hS' hnotMem)

/-- **Graph Minors XVIII, (5.4)** (page 93):
"**5.4.** *Let $P = (G, \mu, \Delta)$ be a patchwork, let $\mathscr{L}$ be a rooted location in
$G$, and let $P' = (G', \mu', \Delta')$ be the heart of $(P, \mathscr{L})$. Then*
$$V(G) \setminus \bar{\pi}(G) = (V(G') \setminus \bar{\pi}(G')) \cup \bigcup_{A \in \mathscr{L}}
(V(A) \setminus \bar{\pi}(A)),$$
*and $gr(P) = gr(P')$.*" -/
theorem theorem_5_4_proof {P P' : UnlabeledPatchwork α β}
    {ℒ : Set (RootedHypergraph α β)} {newEdge : RootedHypergraph α β → β}
    (hP' : IsPatchworkHeart P ℒ newEdge P') :
    P.G.vertexSet \ P.G.rootSet =
      (P'.G.vertexSet \ P'.G.rootSet) ∪ (⋃ A ∈ ℒ, A.vertexSet \ A.rootSet) ∧
    feasibleGroupings P = feasibleGroupings P' := by
  classical
  have hℒ := hP'.isRootedLocation
  refine ⟨theorem_5_4_vertexSet hP', ?_⟩
  have h_top : feasibleGroupings P =
      feasibleGroupings (placeSumStepPatchwork P hℒ hℒ.finite.toFinset Finset.Subset.rfl) := by
    refine feasibleGroupings_eq_of_edge_bij P
      (placeSumStepPatchwork P hℒ hℒ.finite.toFinset Finset.Subset.rfl)
      Sum.inl ?_ rfl ?_ Sum.inl_injective.injOn (fun _ _ ↦ rfl)
    · rw [placeSumStepPatchwork_G]
      ext v
      change v ∈ P.G.vertexSet ↔
        (v ∈ (rootedLocationCore P.G ℒ).vertexSet ∨
          v ∈ (biUnion hℒ.finite.toFinset
            (fun A : RootedHypergraph α β ↦ mapInlH _ A.toHypergraph)).vertexSet) ∨
        v ∈ (biUnion (hℒ.finite.toFinset \ hℒ.finite.toFinset)
          (fun A : RootedHypergraph α β ↦ (placeNewEdgeSum A).toHypergraph)).vertexSet
      simp only [Finset.sdiff_self, biUnion, Finset.notMem_empty, Set.iUnion_of_empty,
        Set.iUnion_empty, Set.mem_empty_iff_false, or_false, Set.mem_iUnion,
        Set.Finite.mem_toFinset, mapInlH]
      constructor
      · intro hv
        by_cases hcore : v ∈ (rootedLocationCore P.G ℒ).vertexSet
        · exact Or.inl hcore
        · rw [mem_rootedLocationCore_vertexSet_iff hℒ, not_and, not_forall] at hcore
          rcases hcore hv with ⟨A, hA⟩
          rw [Classical.not_imp] at hA
          rcases hA with ⟨hA_ℒ, hA_imp⟩
          rw [Classical.not_imp] at hA_imp
          exact Or.inr ⟨A, hA_ℒ, hA_imp.1⟩
      · rintro (hcore | ⟨A, hA, hvA⟩)
        · exact ((mem_rootedLocationCore_vertexSet_iff hℒ).1 hcore).1
        · exact (hℒ.isComplemented hA).le.vertexSet_subset hvA
    · rw [placeSumStepPatchwork_G]
      ext e
      change e ∈ Sum.inl '' P.G.edgeSet ↔
        (e ∈ Sum.inl '' (rootedLocationCore P.G ℒ).edgeSet ∨
          e ∈ (biUnion hℒ.finite.toFinset
            (fun A : RootedHypergraph α β ↦ mapInlH _ A.toHypergraph)).edgeSet) ∨
        e ∈ (biUnion (hℒ.finite.toFinset \ hℒ.finite.toFinset)
          (fun A : RootedHypergraph α β ↦ (placeNewEdgeSum A).toHypergraph)).edgeSet
      simp only [Finset.sdiff_self, biUnion, Finset.notMem_empty, Set.iUnion_of_empty,
        Set.iUnion_empty, Set.mem_empty_iff_false, or_false, Set.mem_iUnion,
        Set.Finite.mem_toFinset, mapInlH, Set.mem_image]
      constructor
      · rintro ⟨e₀, he₀, rfl⟩
        by_cases hcore : e₀ ∈ (rootedLocationCore P.G ℒ).edgeSet
        · exact Or.inl ⟨e₀, hcore, rfl⟩
        · rw [mem_rootedLocationCore_edgeSet_iff, not_and, not_forall] at hcore
          rcases hcore he₀ with ⟨A, hA⟩
          rw [Classical.not_imp, not_not] at hA
          exact Or.inr ⟨A, hA.1, e₀, hA.2, rfl⟩
      · rintro (⟨e₀, hcore, rfl⟩ | ⟨A, hA, e₀, heA, rfl⟩)
        · exact ⟨e₀, (mem_rootedLocationCore_edgeSet_iff.1 hcore).1, rfl⟩
        · exact ⟨e₀, (hℒ.isComplemented hA).le.edgeSet_subset heA, rfl⟩
  have hE_bot : (placeSumStepHypergraph P.G hℒ ∅).edgeSet =
      (Sum.inl '' (rootedLocationCore P.G ℒ).edgeSet) ∪ (Sum.inr '' ℒ) := by
    ext e
    change (e ∈ Sum.inl '' (rootedLocationCore P.G ℒ).edgeSet ∨
        e ∈ (biUnion ∅
          (fun A : RootedHypergraph α β ↦ mapInlH _ A.toHypergraph)).edgeSet) ∨
      e ∈ (biUnion (hℒ.finite.toFinset \ ∅)
        (fun A : RootedHypergraph α β ↦ (placeNewEdgeSum A).toHypergraph)).edgeSet ↔
      e ∈ (Sum.inl '' (rootedLocationCore P.G ℒ).edgeSet) ∪ (Sum.inr '' ℒ)
    simp only [Finset.sdiff_empty, biUnion, Finset.notMem_empty, Set.iUnion_of_empty,
      Set.iUnion_empty, Set.mem_empty_iff_false, or_false, Set.mem_union, Set.mem_iUnion,
      Set.Finite.mem_toFinset, placeNewEdgeSum, Set.mem_singleton_iff, Set.mem_image]
    exact or_congr_right ⟨fun ⟨A, hA, hEq⟩ ↦ ⟨A, hA, hEq.symm⟩,
      fun ⟨A, hA, hEq⟩ ↦ ⟨A, hA, hEq.symm⟩⟩
  have h_bot : feasibleGroupings (placeSumStepPatchwork P hℒ ∅ (Finset.empty_subset _)) =
      feasibleGroupings P' := by
    refine feasibleGroupings_eq_of_edge_bij
      (placeSumStepPatchwork P hℒ ∅ (Finset.empty_subset _)) P'
      (Sum.elim id newEdge) ?_ ?_ ?_ ?_ ?_
    · rw [placeSumStepPatchwork_G, hP'.vertexSet_eq]
      ext v
      change (v ∈ (rootedLocationCore P.G ℒ).vertexSet ∨
          v ∈ (biUnion ∅
            (fun A : RootedHypergraph α β ↦ mapInlH _ A.toHypergraph)).vertexSet) ∨
        v ∈ (biUnion (hℒ.finite.toFinset \ ∅)
          (fun A : RootedHypergraph α β ↦ (placeNewEdgeSum A).toHypergraph)).vertexSet ↔
        v ∈ (rootedLocationCore P.G ℒ).vertexSet
      simp only [Finset.sdiff_empty, biUnion, Finset.notMem_empty, Set.iUnion_of_empty,
        Set.iUnion_empty, Set.mem_empty_iff_false, or_false, Set.mem_iUnion,
        Set.Finite.mem_toFinset, placeNewEdgeSum]
      refine ⟨?_, fun hv ↦ Or.inl hv⟩
      rintro (hv | ⟨A, hA, hvA⟩)
      · exact hv
      · exact mem_rootSet_subset_rootedLocationCore hℒ hA hvA
    · rw [placeSumStepPatchwork_G]
      ext v
      change v ∈ P.G.roots ↔ v ∈ P'.G.roots
      rw [hP'.roots_eq]
    · rw [placeSumStepPatchwork_G, hE_bot, hP'.edgeSet_eq, Set.image_union,
        ← Set.image_comp, ← Set.image_comp]
      change id '' (rootedLocationCore P.G ℒ).edgeSet ∪ newEdge '' ℒ = _
      rw [Set.image_id]
    · rw [placeSumStepPatchwork_G, hE_bot]
      rintro x (⟨e₁, he₁, rfl⟩ | ⟨A₁, hA₁, rfl⟩) y (⟨e₂, he₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩) hEq
      · exact congrArg Sum.inl hEq
      · exfalso
        change e₁ = newEdge A₂ at hEq
        exact hP'.newEdge_notMem_core hA₂ (hEq ▸ he₁)
      · exfalso
        change newEdge A₁ = e₂ at hEq
        exact hP'.newEdge_notMem_core hA₁ (hEq.symm ▸ he₂)
      · exact congrArg Sum.inr (hP'.injOn_newEdge hA₁ hA₂ hEq)
    · rw [placeSumStepPatchwork_G]
      intro x hx
      rw [hE_bot] at hx
      rcases hx with ⟨e₀, he₀, rfl⟩ | ⟨A, hA, rfl⟩
      · rw [placeSumStepPatchwork_Δ_inl]
        exact hP'.Δ_core he₀
      · rw [placeSumStepPatchwork_Δ_inr]
        exact hP'.Δ_newEdge hA
  rw [h_top, feasibleGroupings_placeSumStepPatchwork P hℒ hℒ.finite.toFinset Finset.Subset.rfl,
    h_bot]

end PaperLib.GraphMinor.GM18
end
