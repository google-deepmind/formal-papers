module

public import PaperLib.Combinatorics.MatchingEnumeration.MultigraphHosoya
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Union

import TauCeti.Combinatorics.Graph.Delete

/-!
# Multigraph Hosoya Index: Disjoint Unions, Components, and Pointed Wedges

This module extends `PaperLib.Combinatorics.MatchingEnumeration.MultigraphHosoya` with
multiplicativity of the Hosoya index `Z(G)` across vertex-disjoint compatible unions, connected
component factorization, pointed wedge-sum amalgamation formulas at a cut vertex `v₀`, and
hypothesis sharpness counterexamples.

## Main declarations

* `Graph.Compatible.hosoyaIndex_union_of_disjoint`: `Z(G ∪ H) = Z(G) · Z(H)` when `V(G) ∩ V(H) = ∅`.
* `Graph.hosoyaIndex_eq_prod_connectedComponent`: `Z(G) = ∏ C : G.ConnectedComponent, Z(C.1)`.
* `Graph.Compatible.deleteVerts_singleton_union_of_inter_subset_singleton`:
  `Z((G ∪ H) - {v₀}) = Z(G - {v₀}) · Z(H - {v₀})` when `V(G) ∩ V(H) ⊆ {v₀}`.
* `Graph.Compatible.satHosoyaIndex_union_of_inter_subset_singleton`:
  `Z_{\mathrm{sat}}(G ∪ H, v₀) =`
  `Z_{\mathrm{sat}}(G, v₀) Z(H - {v₀}) + Z(G - {v₀}) Z_{\mathrm{sat}}(H, v₀)`.
* `Graph.Compatible.hosoyaIndex_union_of_inter_subset_singleton`:
  `Z(G ∪ H) = Z(G) · Z(H - {v₀}) + Z(G - {v₀}) · Z_{\mathrm{sat}}(H, v₀)`.
* `Graph.hosoyaIndex_bouquet_singleton_ne_delete_add`,
  `Graph.hosoyaIndex_banana_two_ne_unweighted`: sharpness counterexamples showing the necessity of
  the non-loop and edge-multiplicity hypotheses in the deletion and neighbor-sum recurrences.

## References

* Takao Komatsu, *Asymmetric Circular Graph with Hosoya Index and Negative Continued Fractions*,
  arXiv:2105.08277 (2021) (source licensed under CC0 1.0).
-/

public section

open Set
open scoped Graph Finset

universe u v

namespace Graph

/-! ### 1. Disjoint Unions, Connected Components, and Pointed Wedge Amalgamation -/

section UnionComponentsWedge

variable {α : Type u} {β : Type v}

private theorem ncard_merge_compatible_matchings {G H : Graph α β}
    (h : G.Compatible H) (hE : Disjoint E(G) E(H))
    {𝒜 : Set (Set E(G))} {ℬ : Set (Set E(H))}
    (h𝒜 : 𝒜 ⊆ G.matchingSet) (hℬ : ℬ ⊆ H.matchingSet)
    (hsupp : ∀ M₁ ∈ 𝒜, ∀ M₂ ∈ ℬ, Disjoint (G.matchingSupport M₁) (H.matchingSupport M₂)) :
    {M ∈ h.union.matchingSet |
      (Set.inclusion h.left_le_union.edgeSet_mono ⁻¹' M) ∈ 𝒜 ∧
      (Set.inclusion h.right_le_union.edgeSet_mono ⁻¹' M) ∈ ℬ}.ncard =
      𝒜.ncard * ℬ.ncard := by
  let inclG : Set E(G) → Set E(h.union) := fun M ↦ Set.inclusion h.left_le_union.edgeSet_mono '' M
  let inclH : Set E(H) → Set E(h.union) := fun M ↦ Set.inclusion h.right_le_union.edgeSet_mono '' M
  let merge : Set E(G) × Set E(H) → Set E(h.union) := fun p ↦ inclG p.1 ∪ inclH p.2
  have hpreG (M₁ : Set E(G)) (M₂ : Set E(H)) :
      Set.inclusion h.left_le_union.edgeSet_mono ⁻¹' merge (M₁, M₂) = M₁ := by
    ext e
    have hnot : Set.inclusion h.left_le_union.edgeSet_mono e ∉ inclH M₂ := by
      rintro ⟨f, _, hf⟩
      exact Set.disjoint_left.mp hE e.property
        (congrArg (Subtype.val : E(h.union) → β) hf ▸ f.property)
    simp only [merge, inclG, mem_preimage, mem_union, mem_image, hnot, or_false]
    exact ⟨fun ⟨e', he', h'⟩ ↦ (Set.inclusion_injective _ h') ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩
  have hpreH (M₁ : Set E(G)) (M₂ : Set E(H)) :
      Set.inclusion h.right_le_union.edgeSet_mono ⁻¹' merge (M₁, M₂) = M₂ := by
    ext f
    have hnot : Set.inclusion h.right_le_union.edgeSet_mono f ∉ inclG M₁ := by
      rintro ⟨e, _, he⟩
      exact Set.disjoint_left.mp hE
        (congrArg (Subtype.val : E(h.union) → β) he ▸ e.property) f.property
    simp only [merge, inclH, mem_preimage, mem_union, mem_image, hnot, false_or]
    exact ⟨fun ⟨f', hf', h'⟩ ↦ (Set.inclusion_injective _ h') ▸ hf', fun hf ↦ ⟨f, hf, rfl⟩⟩
  have hinj : Function.Injective merge := by
    rintro ⟨M₁, N₁⟩ ⟨M₂, N₂⟩ heq
    exact Prod.ext
      (by rw [← hpreG M₁ N₁, ← hpreG M₂ N₂, heq])
      (by rw [← hpreH M₁ N₁, ← hpreH M₂ N₂, heq])
  have hsurj : merge '' (𝒜 ×ˢ ℬ) =
      {M ∈ h.union.matchingSet |
        (Set.inclusion h.left_le_union.edgeSet_mono ⁻¹' M) ∈ 𝒜 ∧
        (Set.inclusion h.right_le_union.edgeSet_mono ⁻¹' M) ∈ ℬ} := by
    ext M
    rw [mem_image]
    constructor
    · rintro ⟨⟨M₁, M₂⟩, ⟨hM₁, hM₂⟩, rfl⟩
      have hM₁' := ((mem_matchingSet_iff G M₁).mp (h𝒜 hM₁)).image_inclusion h.left_le_union
      have hM₂' := ((mem_matchingSet_iff H M₂).mp (hℬ hM₂)).image_inclusion h.right_le_union
      rw [mem_ofPred_eq, mem_matchingSet_iff, isMatching_def, hpreG, hpreH]
      refine ⟨⟨fun e he x hloop ↦ ?_, fun e he f hf hef x ⟨hex, hfx⟩ ↦ ?_⟩, hM₁, hM₂⟩
      · rcases (Set.mem_union _ _ _).mp he with he₁ | he₂
        · exact hM₁'.not_isLoopAt he₁ x hloop
        · exact hM₂'.not_isLoopAt he₂ x hloop
      · rcases (Set.mem_union _ _ _).mp he with he₁ | he₂
        · rcases (Set.mem_union _ _ _).mp hf with hf₁ | hf₂
          · exact (isMatching_def.mp hM₁').2 e he₁ f hf₁ hef x ⟨hex, hfx⟩
          · obtain ⟨e', he'M₁, rfl⟩ := he₁
            obtain ⟨f', hf'M₂, rfl⟩ := hf₂
            exact Set.disjoint_left.mp (hsupp M₁ hM₁ M₂ hM₂)
              ((mem_matchingSupport (G := G)).mpr
                ⟨e', he'M₁, hex.of_compatible h.left_le_union.compatible.symm e'.property⟩)
              ((mem_matchingSupport (G := H)).mpr
                ⟨f', hf'M₂, hfx.of_compatible h.right_le_union.compatible.symm f'.property⟩)
        · rcases (Set.mem_union _ _ _).mp hf with hf₁ | hf₂
          · obtain ⟨e', he'M₂, rfl⟩ := he₂
            obtain ⟨f', hf'M₁, rfl⟩ := hf₁
            exact Set.disjoint_left.mp (hsupp M₁ hM₁ M₂ hM₂)
              ((mem_matchingSupport (G := G)).mpr
                ⟨f', hf'M₁, hfx.of_compatible h.left_le_union.compatible.symm f'.property⟩)
              ((mem_matchingSupport (G := H)).mpr
                ⟨e', he'M₂, hex.of_compatible h.right_le_union.compatible.symm e'.property⟩)
          · exact (isMatching_def.mp hM₂').2 e he₂ f hf₂ hef x ⟨hex, hfx⟩
    · rintro ⟨_, hM₁, hM₂⟩
      refine ⟨(Set.inclusion h.left_le_union.edgeSet_mono ⁻¹' M,
        Set.inclusion h.right_le_union.edgeSet_mono ⁻¹' M), ⟨hM₁, hM₂⟩, ?_⟩
      ext e
      simp only [merge, inclG, inclH, mem_union, mem_image, mem_preimage]
      constructor
      · rintro (⟨e', he', rfl⟩ | ⟨f', hf', rfl⟩) <;> assumption
      · intro heM
        have heE : e.val ∈ E(G) ∪ E(H) := by
          simpa only [h.edgeSet_union] using e.property
        rcases heE with heG | heH
        · exact Or.inl ⟨⟨e.val, heG⟩, heM, rfl⟩
        · exact Or.inr ⟨⟨e.val, heH⟩, heM, rfl⟩
  rw [← hsurj, Set.ncard_image_of_injective _ hinj, Set.ncard_prod]

private theorem isMatching_preimage_left {G H : Graph α β} (h : G.Compatible H)
    {M : Set E(h.union)} (hM : h.union.IsMatching M) :
    G.IsMatching (Set.inclusion h.left_le_union.edgeSet_mono ⁻¹' M) := by
  rw [isMatching_def]
  refine ⟨fun f hf x hloop ↦ hM.not_isLoopAt hf x (hloop.mono h.left_le_union),
    fun f hf g hg hfg x ⟨hfx, hgx⟩ ↦ (isMatching_def.mp hM).2
      ⟨f.val, h.left_le_union.edgeSet_mono f.property⟩ hf
      ⟨g.val, h.left_le_union.edgeSet_mono g.property⟩ hg
      (fun h' ↦ hfg (Subtype.ext (congrArg (Subtype.val : E(h.union) → β) h'))) x
      ⟨hfx.mono h.left_le_union, hgx.mono h.left_le_union⟩⟩

private theorem isMatching_preimage_right {G H : Graph α β} (h : G.Compatible H)
    {M : Set E(h.union)} (hM : h.union.IsMatching M) :
    H.IsMatching (Set.inclusion h.right_le_union.edgeSet_mono ⁻¹' M) := by
  rw [isMatching_def]
  refine ⟨fun f hf x hloop ↦ hM.not_isLoopAt hf x (hloop.mono h.right_le_union),
    fun f hf g hg hfg x ⟨hfx, hgx⟩ ↦ (isMatching_def.mp hM).2
      ⟨f.val, h.right_le_union.edgeSet_mono f.property⟩ hf
      ⟨g.val, h.right_le_union.edgeSet_mono g.property⟩ hg
      (fun h' ↦ hfg (Subtype.ext (congrArg (Subtype.val : E(h.union) → β) h'))) x
      ⟨hfx.mono h.right_le_union, hgx.mono h.right_le_union⟩⟩

/-- Compatible union of vertex-disjoint multigraphs multiplies their Hosoya indices:
`Z(G ∪ H) = Z(G) · Z(H)`. -/
theorem Compatible.hosoyaIndex_union_of_disjoint {G H : Graph α β}
    (h : G.Compatible H) (hV : Disjoint V(G) V(H)) :
    h.union.hosoyaIndex = G.hosoyaIndex * H.hosoyaIndex := by
  have hE : Disjoint E(G) E(H) := by
    rw [Set.disjoint_left]
    intro e heG heH
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
    exact Set.disjoint_left.mp hV hxy.left_mem
      ((h.isLink_congr heG heH (x := x) (y := y)).mp hxy).left_mem
  have heq : h.union.matchingSet =
      {M ∈ h.union.matchingSet |
        (Set.inclusion h.left_le_union.edgeSet_mono ⁻¹' M) ∈ G.matchingSet ∧
        (Set.inclusion h.right_le_union.edgeSet_mono ⁻¹' M) ∈ H.matchingSet} := by
    ext M
    simp only [mem_matchingSet_iff, mem_ofPred_eq, iff_self_and]
    exact fun hM ↦ ⟨isMatching_preimage_left h hM, isMatching_preimage_right h hM⟩
  have hsupp : ∀ M₁ ∈ G.matchingSet, ∀ M₂ ∈ H.matchingSet,
      Disjoint (G.matchingSupport M₁) (H.matchingSupport M₂) :=
    fun _ _ _ _ ↦ hV.mono G.matchingSupport_subset_vertexSet H.matchingSupport_subset_vertexSet
  rw [hosoyaIndex_def, heq, ncard_merge_compatible_matchings h hE Subset.rfl Subset.rfl hsupp,
    hosoyaIndex_def, hosoyaIndex_def]

private def subgraphOfSimpleCompSet (G : Graph α β)
    (S : Finset G.toSimpleGraph.ConnectedComponent) : Graph α β :=
  G.induce (⋃ C ∈ S, G.connectedComponentVertexSet C)

/-- **Connected-component factorization**: the Hosoya index of a finite-vertex multigraph equals
the product of the Hosoya indices of its connected-component subgraphs. -/
theorem hosoyaIndex_eq_prod_connectedComponent (G : Graph α β) [Finite V(G)] :
    G.hosoyaIndex = ∏ᶠ C : G.ConnectedComponent, C.val.hosoyaIndex := by
  classical
  let instSCC : Fintype G.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  let instCC : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hprod : ∀ S : Finset G.toSimpleGraph.ConnectedComponent,
      (subgraphOfSimpleCompSet G S).hosoyaIndex =
        ∏ C ∈ S, (G.connectedComponentSubgraph C).hosoyaIndex := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have hempty : subgraphOfSimpleCompSet G ∅ = Graph.noEdge ∅ β := by
        apply Graph.ext <;> simp [subgraphOfSimpleCompSet]
      rw [hempty, hosoyaIndex_noEdge, Finset.prod_empty]
    | insert C S' hCS' ih =>
      let G₁ := G.connectedComponentSubgraph C
      let G₂ := subgraphOfSimpleCompSet G S'
      have hG₁le : G₁ ≤ G := G.connectedComponentSubgraph_le C
      have hG₂le : G₂ ≤ G := G.induce_le fun x hx ↦ by
        simp only [mem_iUnion, exists_prop] at hx
        obtain ⟨D, _, hxD⟩ := hx
        exact (mem_connectedComponentVertexSet_iff.mp hxD).1
      have hcomp : G₁.Compatible G₂ := Compatible.of_le_le hG₁le hG₂le
      have hVdisj : Disjoint V(G₁) V(G₂) := by
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        simp only [G₁, vertexSet_connectedComponentSubgraph,
          mem_connectedComponentVertexSet_iff] at hx₁
        simp only [G₂, subgraphOfSimpleCompSet, vertexSet_induce, mem_iUnion, exists_prop,
          mem_connectedComponentVertexSet_iff] at hx₂
        obtain ⟨_, hxC⟩ := hx₁
        obtain ⟨D, hDS', _, hxD⟩ := hx₂
        exact hCS' ((SimpleGraph.ConnectedComponent.eq_of_common_vertex hxC hxD) ▸ hDS')
      have hunion_eq : hcomp.union = subgraphOfSimpleCompSet G (insert C S') := by
        apply (Compatible.of_le_le (hcomp.union_le_iff.mpr ⟨hG₁le, hG₂le⟩)
          (G.induce_le fun x hx ↦ by
            simp only [mem_iUnion, exists_prop] at hx
            obtain ⟨D, _, hxD⟩ := hx
            exact (mem_connectedComponentVertexSet_iff.mp hxD).1)).ext
        · ext x
          simp only [Compatible.vertexSet_union, G₁, G₂, vertexSet_connectedComponentSubgraph,
            subgraphOfSimpleCompSet, vertexSet_induce, Finset.mem_insert,
            iUnion_iUnion_eq_or_left, mem_union]
        · ext e
          simp only [Compatible.edgeSet_union, mem_union, G₁, G₂,
            edgeSet_connectedComponentSubgraph, subgraphOfSimpleCompSet, edgeSet_induce,
            mem_ofPred_eq, Finset.mem_insert, iUnion_iUnion_eq_or_left]
          constructor
          · rintro (⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩)
            · exact ⟨x, y, hxy, Or.inl hx, Or.inl hy⟩
            · exact ⟨x, y, hxy, Or.inr hx, Or.inr hy⟩
          · rintro ⟨x, y, hxy, hx | hx, hy | hy⟩
            · exact Or.inl ⟨x, y, hxy, hx, hy⟩
            · obtain ⟨hxG, hxC⟩ := mem_connectedComponentVertexSet_iff.mp hx
              have hyC : G.toSimpleGraph.connectedComponentMk ⟨y, hxy.right_mem⟩ = C := by
                by_cases hxyeq : (⟨x, hxG⟩ : V(G)) = ⟨y, hxy.right_mem⟩
                · exact hxyeq ▸ hxC
                · have hadj : G.toSimpleGraph.Adj ⟨x, hxG⟩ ⟨y, hxy.right_mem⟩ := by
                    rw [toSimpleGraph_adj]
                    exact ⟨hxyeq, ⟨e, hxy⟩⟩
                  exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hxC
              exact Or.inl ⟨x, y, hxy, hx,
                mem_connectedComponentVertexSet_iff.mpr ⟨hxy.right_mem, hyC⟩⟩
            · obtain ⟨hyG, hyC⟩ := mem_connectedComponentVertexSet_iff.mp hy
              have hxC : G.toSimpleGraph.connectedComponentMk ⟨x, hxy.left_mem⟩ = C := by
                by_cases hxyeq : (⟨y, hyG⟩ : V(G)) = ⟨x, hxy.left_mem⟩
                · exact hxyeq ▸ hyC
                · have hadj : G.toSimpleGraph.Adj ⟨y, hyG⟩ ⟨x, hxy.left_mem⟩ := by
                    rw [toSimpleGraph_adj]
                    exact ⟨hxyeq, ⟨e, hxy.symm⟩⟩
                  exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hyC
              exact Or.inl ⟨x, y, hxy,
                mem_connectedComponentVertexSet_iff.mpr ⟨hxy.left_mem, hxC⟩, hy⟩
            · exact Or.inr ⟨x, y, hxy, hx, hy⟩
      rw [← hunion_eq, Compatible.hosoyaIndex_union_of_disjoint hcomp hVdisj,
        Finset.prod_insert hCS', ih]
  have huniv : subgraphOfSimpleCompSet G Finset.univ = G := by
    have hV : (⋃ C ∈ (Finset.univ : Finset G.toSimpleGraph.ConnectedComponent),
        G.connectedComponentVertexSet C) = V(G) := by
      ext x
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_connectedComponentVertexSet_iff]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx,
        fun hx ↦ ⟨G.toSimpleGraph.connectedComponentMk ⟨x, hx⟩, hx, rfl⟩⟩
    simp only [subgraphOfSimpleCompSet, hV, induce_vertexSet]
  conv_lhs => rw [← huniv, hprod Finset.univ]
  rw [@finprod_eq_prod_of_fintype _ _ _ instCC (fun C : G.ConnectedComponent ↦ C.val.hosoyaIndex)]
  refine (@Fintype.prod_equiv G.ConnectedComponent G.toSimpleGraph.ConnectedComponent ℕ
    instCC instSCC _ G.connectedComponentEquiv _ _ fun C ↦ ?_).symm
  rw [connectedComponentEquiv_apply, ← ConnectedComponent.coe_ofSimple,
    ConnectedComponent.ofSimple_toSimple]

/-- **Pointed wedge deletion at the cut vertex**: when `V(G) ∩ V(H) ⊆ {v₀}`, deleting `v₀`
from `G ∪ H` splits into vertex-disjoint components, so
`Z((G ∪ H) - {v₀}) = Z(G - {v₀}) · Z(H - {v₀})`. -/
theorem Compatible.deleteVerts_singleton_union_of_inter_subset_singleton
    {G H : Graph α β} (h : G.Compatible H) (v₀ : α)
    (hV : V(G) ∩ V(H) ⊆ {v₀}) :
    (h.union.deleteVerts {v₀}).hosoyaIndex =
      (G.deleteVerts {v₀}).hosoyaIndex * (H.deleteVerts {v₀}).hosoyaIndex := by
  have hcomp' : (G.deleteVerts {v₀}).Compatible (H.deleteVerts {v₀}) :=
    h.anti deleteVerts_le deleteVerts_le
  have hV' : Disjoint V(G.deleteVerts {v₀}) V(H.deleteVerts {v₀}) := by
    rw [Set.disjoint_left]
    intro x hxG hxH
    simp only [vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hxG hxH
    exact hxG.2 (hV ⟨hxG.1, hxH.1⟩)
  have hunion' : h.union.deleteVerts {v₀} = hcomp'.union := by
    apply Graph.ext
    · simp only [vertexSet_deleteVerts, h.vertexSet_union, hcomp'.vertexSet_union,
        Set.union_sdiff_distrib]
    · intro e x y
      simp only [deleteVerts_isLink, h.union_isLink, hcomp'.union_isLink]
      tauto
  rw [hunion', hcomp'.hosoyaIndex_union_of_disjoint hV']

private theorem deleteVerts_preimage_mem_image_right {G H : Graph α β} (h : G.Compatible H)
    (hE : Disjoint E(G) E(H)) {v₀ : α} {M : Set E(h.union)} (hM : h.union.IsMatching M)
    {e₀ : E(h.union)} (he₀M : e₀ ∈ M) (he₀G : e₀.val ∈ E(G)) (he₀v : G.Inc e₀.val v₀) :
    (Set.inclusion h.right_le_union.edgeSet_mono ⁻¹' M) ∈
      (fun N : Set E(H.deleteVerts {v₀}) ↦ Set.inclusion deleteVerts_le.edgeSet_mono '' N) ''
        (H.deleteVerts {v₀}).matchingSet := by
  let N : Set E(H.deleteVerts {v₀}) :=
    Set.inclusion (deleteVerts_le.trans h.right_le_union).edgeSet_mono ⁻¹' M
  have hN : N ∈ (H.deleteVerts {v₀}).matchingSet := by
    rw [mem_matchingSet_iff, isMatching_def]
    refine ⟨fun f hf x hloop ↦
        hM.not_isLoopAt hf x (hloop.mono (deleteVerts_le.trans h.right_le_union)),
      fun f hf g hg hfg x ⟨hfx, hgx⟩ ↦ (isMatching_def.mp hM).2
        ⟨f.val, (deleteVerts_le.trans h.right_le_union).edgeSet_mono f.property⟩ hf
        ⟨g.val, (deleteVerts_le.trans h.right_le_union).edgeSet_mono g.property⟩ hg
        (fun h' ↦ hfg (Subtype.ext (congrArg (Subtype.val : E(h.union) → β) h'))) x
        ⟨hfx.mono (deleteVerts_le.trans h.right_le_union),
          hgx.mono (deleteVerts_le.trans h.right_le_union)⟩⟩
  refine ⟨N, hN, ?_⟩
  ext f
  simp only [N, mem_image, mem_preimage]
  refine ⟨fun ⟨f', hf', hff'⟩ ↦ ?_, fun hfM ↦ ?_⟩
  · have hsub : f'.val = f.val := congrArg (Subtype.val : E(H) → β) hff'
    exact (Subtype.ext hsub :
      Set.inclusion (deleteVerts_le.trans h.right_le_union).edgeSet_mono f' =
        Set.inclusion h.right_le_union.edgeSet_mono f) ▸ hf'
  · obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet f.property
    have hxv : x ≠ v₀ := fun hx ↦ Set.disjoint_left.mp hE
      ((congrArg (Subtype.val : E(h.union) → β) (hM.eq_of_inc hfM he₀M
        (h.union_inc_iff.mpr (Or.inr (hx ▸ hxy.inc_left)))
        (h.union_inc_iff.mpr (Or.inl he₀v)))) ▸ he₀G) f.property
    have hyv : y ≠ v₀ := fun hy ↦ Set.disjoint_left.mp hE
      ((congrArg (Subtype.val : E(h.union) → β) (hM.eq_of_inc hfM he₀M
        (h.union_inc_iff.mpr (Or.inr (hy ▸ hxy.inc_right)))
        (h.union_inc_iff.mpr (Or.inl he₀v)))) ▸ he₀G) f.property
    have hfdel : f.val ∈ E(H.deleteVerts {v₀}) := by
      simp only [edgeSet_deleteVerts, mem_ofPred_eq]
      exact ⟨x, y, hxy, by simp [hxv], by simp [hyv]⟩
    exact ⟨⟨f.val, hfdel⟩, hfM, rfl⟩

private theorem deleteVerts_preimage_mem_image_left {G H : Graph α β} (h : G.Compatible H)
    (hE : Disjoint E(G) E(H)) {v₀ : α} {M : Set E(h.union)} (hM : h.union.IsMatching M)
    {e₀ : E(h.union)} (he₀M : e₀ ∈ M) (he₀H : e₀.val ∈ E(H)) (he₀v : H.Inc e₀.val v₀) :
    (Set.inclusion h.left_le_union.edgeSet_mono ⁻¹' M) ∈
      (fun N : Set E(G.deleteVerts {v₀}) ↦ Set.inclusion deleteVerts_le.edgeSet_mono '' N) ''
        (G.deleteVerts {v₀}).matchingSet := by
  let N : Set E(G.deleteVerts {v₀}) :=
    Set.inclusion (deleteVerts_le.trans h.left_le_union).edgeSet_mono ⁻¹' M
  have hN : N ∈ (G.deleteVerts {v₀}).matchingSet := by
    rw [mem_matchingSet_iff, isMatching_def]
    refine ⟨fun f hf x hloop ↦
        hM.not_isLoopAt hf x (hloop.mono (deleteVerts_le.trans h.left_le_union)),
      fun f hf g hg hfg x ⟨hfx, hgx⟩ ↦ (isMatching_def.mp hM).2
        ⟨f.val, (deleteVerts_le.trans h.left_le_union).edgeSet_mono f.property⟩ hf
        ⟨g.val, (deleteVerts_le.trans h.left_le_union).edgeSet_mono g.property⟩ hg
        (fun h' ↦ hfg (Subtype.ext (congrArg (Subtype.val : E(h.union) → β) h'))) x
        ⟨hfx.mono (deleteVerts_le.trans h.left_le_union),
          hgx.mono (deleteVerts_le.trans h.left_le_union)⟩⟩
  refine ⟨N, hN, ?_⟩
  ext f
  simp only [N, mem_image, mem_preimage]
  refine ⟨fun ⟨f', hf', hff'⟩ ↦ ?_, fun hfM ↦ ?_⟩
  · have hsub : f'.val = f.val := congrArg (Subtype.val : E(G) → β) hff'
    exact (Subtype.ext hsub : Set.inclusion (deleteVerts_le.trans h.left_le_union).edgeSet_mono f' =
      Set.inclusion h.left_le_union.edgeSet_mono f) ▸ hf'
  · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet f.property
    have hxv : x ≠ v₀ := fun hx ↦ Set.disjoint_left.mp hE f.property
      ((congrArg (Subtype.val : E(h.union) → β) (hM.eq_of_inc hfM he₀M
        (h.union_inc_iff.mpr (Or.inl (hx ▸ hxy.inc_left)))
        (h.union_inc_iff.mpr (Or.inr he₀v)))) ▸ he₀H)
    have hyv : y ≠ v₀ := fun hy ↦ Set.disjoint_left.mp hE f.property
      ((congrArg (Subtype.val : E(h.union) → β) (hM.eq_of_inc hfM he₀M
        (h.union_inc_iff.mpr (Or.inl (hy ▸ hxy.inc_right)))
        (h.union_inc_iff.mpr (Or.inr he₀v)))) ▸ he₀H)
    have hfdel : f.val ∈ E(G.deleteVerts {v₀}) := by
      simp only [edgeSet_deleteVerts, mem_ofPred_eq]
      exact ⟨x, y, hxy, by simp [hxv], by simp [hyv]⟩
    exact ⟨⟨f.val, hfdel⟩, hfM, rfl⟩

/-- **Pointed wedge vertex-saturated count**: when `V(G) ∩ V(H) ⊆ {v₀}` and
`Disjoint E(G) E(H)`, a matching saturating `v₀` in `G ∪ H` saturates `v₀` in either `G` or `H`
(exclusively), giving `Z_{\mathrm{sat}}(G ∪ H, v₀) =`
`Z_{\mathrm{sat}}(G, v₀) Z(H - {v₀}) + Z(G - {v₀}) Z_{\mathrm{sat}}(H, v₀)`. -/
theorem Compatible.satHosoyaIndex_union_of_inter_subset_singleton
    {G H : Graph α β} [Finite E(G)] [Finite E(H)] (h : G.Compatible H) (v₀ : α)
    (hV : V(G) ∩ V(H) ⊆ {v₀}) (hE : Disjoint E(G) E(H)) :
    h.union.satHosoyaIndex v₀ =
      G.satHosoyaIndex v₀ * (H.deleteVerts {v₀}).hosoyaIndex +
        (G.deleteVerts {v₀}).hosoyaIndex * H.satHosoyaIndex v₀ := by
  have hfinU : Finite E(h.union) := by
    rw [h.edgeSet_union]
    exact ((Set.finite_coe_iff.mp ‹Finite E(G)›).union
      (Set.finite_coe_iff.mp ‹Finite E(H)›)).to_subtype
  have hfinG' : Finite E(G.deleteVerts {v₀}) :=
    (Set.finite_coe_iff.mp ‹Finite E(G)›).subset deleteVerts_le.edgeSet_mono |>.to_subtype
  have hfinH' : Finite E(H.deleteVerts {v₀}) :=
    (Set.finite_coe_iff.mp ‹Finite E(H)›).subset deleteVerts_le.edgeSet_mono |>.to_subtype
  let S₁ : Set (Set E(h.union)) :=
    {M ∈ h.union.matchingSet | ∃ e ∈ M, e.val ∈ E(G) ∧ G.Inc e.val v₀}
  let S₂ : Set (Set E(h.union)) :=
    {M ∈ h.union.matchingSet | ∃ e ∈ M, e.val ∈ E(H) ∧ H.Inc e.val v₀}
  have hunion : S₁ ∪ S₂ = h.union.satMatchingSet v₀ := by
    ext M
    simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_matchingSet_iff, mem_satMatchingSet_iff,
      h.union_inc_iff]
    constructor
    · rintro (⟨hM, e, heM, _, hG⟩ | ⟨hM, e, heM, _, hH⟩)
      · exact ⟨hM, e, heM, Or.inl hG⟩
      · exact ⟨hM, e, heM, Or.inr hH⟩
    · rintro ⟨hM, e, heM, hG | hH⟩
      · exact Or.inl ⟨hM, e, heM, hG.edge_mem, hG⟩
      · exact Or.inr ⟨hM, e, heM, hH.edge_mem, hH⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro M ⟨hM, e, heM, heG, hevG⟩ ⟨_, f, hfM, hfH, hfvH⟩
    rw [mem_matchingSet_iff] at hM
    have hef : e = f := hM.eq_of_inc heM hfM
      (h.union_inc_iff.mpr (Or.inl hevG)) (h.union_inc_iff.mpr (Or.inr hfvH))
    exact Set.disjoint_left.mp hE heG (hef ▸ hfH)
  let ℬH : Set (Set E(H)) :=
    (fun N : Set E(H.deleteVerts {v₀}) ↦ Set.inclusion deleteVerts_le.edgeSet_mono '' N) ''
      (H.deleteVerts {v₀}).matchingSet
  let 𝒜G : Set (Set E(G)) :=
    (fun N : Set E(G.deleteVerts {v₀}) ↦ Set.inclusion deleteVerts_le.edgeSet_mono '' N) ''
      (G.deleteVerts {v₀}).matchingSet
  have hS₁eq : S₁ = {M ∈ h.union.matchingSet |
      (Set.inclusion h.left_le_union.edgeSet_mono ⁻¹' M) ∈ G.satMatchingSet v₀ ∧
      (Set.inclusion h.right_le_union.edgeSet_mono ⁻¹' M) ∈ ℬH} := by
    ext M
    simp only [S₁, mem_ofPred_eq, mem_matchingSet_iff, mem_satMatchingSet_iff]
    refine ⟨fun ⟨hM, e₀, he₀M, he₀G, he₀v⟩ ↦ ⟨hM, ⟨isMatching_preimage_left h hM,
      ⟨e₀.val, he₀G⟩, he₀M, he₀v⟩, deleteVerts_preimage_mem_image_right h hE hM he₀M he₀G he₀v⟩,
      fun ⟨hM, ⟨_, e₀, he₀M, he₀v⟩, _⟩ ↦
        ⟨hM, Set.inclusion h.left_le_union.edgeSet_mono e₀, he₀M, e₀.property, he₀v⟩⟩
  have hS₂eq : S₂ = {M ∈ h.union.matchingSet |
      (Set.inclusion h.left_le_union.edgeSet_mono ⁻¹' M) ∈ 𝒜G ∧
      (Set.inclusion h.right_le_union.edgeSet_mono ⁻¹' M) ∈ H.satMatchingSet v₀} := by
    ext M
    simp only [S₂, mem_ofPred_eq, mem_matchingSet_iff, mem_satMatchingSet_iff]
    refine ⟨fun ⟨hM, e₀, he₀M, he₀H, he₀v⟩ ↦ ⟨hM,
      deleteVerts_preimage_mem_image_left h hE hM he₀M he₀H he₀v,
      ⟨isMatching_preimage_right h hM, ⟨e₀.val, he₀H⟩, he₀M, he₀v⟩⟩,
      fun ⟨hM, _, ⟨_, e₀, he₀M, he₀v⟩⟩ ↦
        ⟨hM, Set.inclusion h.right_le_union.edgeSet_mono e₀, he₀M, e₀.property, he₀v⟩⟩
  have hS₁ : S₁.ncard = G.satHosoyaIndex v₀ * (H.deleteVerts {v₀}).hosoyaIndex := by
    rw [hS₁eq, ncard_merge_compatible_matchings h hE (G.satMatchingSet_subset_matchingSet v₀)
      (by rintro _ ⟨N, hN, rfl⟩
          exact (mem_matchingSet_iff H _).mpr
            (((mem_matchingSet_iff _ N).mp hN).image_inclusion deleteVerts_le)),
      satHosoyaIndex_def, hosoyaIndex_def, Set.ncard_image_of_injective _
        (Set.inclusion_injective deleteVerts_le.edgeSet_mono).image_injective]
    rintro M₁ _ _ ⟨N₂, _, rfl⟩
    rw [Set.disjoint_left]
    rintro x hx₁ hx₂
    rw [mem_matchingSupport] at hx₁ hx₂
    obtain ⟨e₁, _, he₁⟩ := hx₁
    obtain ⟨_, ⟨f₂, _, rfl⟩, hf₂⟩ := hx₂
    have hxH' : x ∈ V(H.deleteVerts {v₀}) :=
      (hf₂.of_compatible deleteVerts_le.compatible.symm f₂.property).vertex_mem
    rw [vertexSet_deleteVerts] at hxH'
    exact hxH'.2 (hV ⟨he₁.vertex_mem, hxH'.1⟩)
  have hS₂ : S₂.ncard = (G.deleteVerts {v₀}).hosoyaIndex * H.satHosoyaIndex v₀ := by
    rw [hS₂eq, ncard_merge_compatible_matchings h hE
      (by rintro _ ⟨N, hN, rfl⟩
          exact (mem_matchingSet_iff G _).mpr
            (((mem_matchingSet_iff _ N).mp hN).image_inclusion deleteVerts_le))
      (H.satMatchingSet_subset_matchingSet v₀),
      hosoyaIndex_def, satHosoyaIndex_def, Set.ncard_image_of_injective _
        (Set.inclusion_injective deleteVerts_le.edgeSet_mono).image_injective]
    rintro _ ⟨N₁, _, rfl⟩ M₂ _
    rw [Set.disjoint_left]
    rintro x hx₁ hx₂
    rw [mem_matchingSupport] at hx₁ hx₂
    obtain ⟨_, ⟨f₁, _, rfl⟩, hf₁⟩ := hx₁
    obtain ⟨e₂, _, he₂⟩ := hx₂
    have hxG' : x ∈ V(G.deleteVerts {v₀}) :=
      (hf₁.of_compatible deleteVerts_le.compatible.symm f₁.property).vertex_mem
    rw [vertexSet_deleteVerts] at hxG'
    exact hxG'.2 (hV ⟨hxG'.1, he₂.vertex_mem⟩)
  rw [satHosoyaIndex_def, ← hunion,
    Set.ncard_union_eq hdisj (h.union.finite_matchingSet.subset (fun _ h ↦ h.1))
      (h.union.finite_matchingSet.subset (fun _ h ↦ h.1)), hS₁, hS₂]

/-- **Pointed wedge amalgamation**: when `V(G) ∩ V(H) ⊆ {v₀}` and `Disjoint E(G) E(H)`,
`Z(G ∪ H) = Z(G) · Z(H - {v₀}) + Z(G - {v₀}) · Z_{\mathrm{sat}}(H, v₀)`. -/
theorem Compatible.hosoyaIndex_union_of_inter_subset_singleton
    {G H : Graph α β} [Finite E(G)] [Finite E(H)] (h : G.Compatible H) (v₀ : α)
    (hV : V(G) ∩ V(H) ⊆ {v₀}) (hE : Disjoint E(G) E(H)) :
    h.union.hosoyaIndex =
      G.hosoyaIndex * (H.deleteVerts {v₀}).hosoyaIndex +
        (G.deleteVerts {v₀}).hosoyaIndex * H.satHosoyaIndex v₀ := by
  have hfinU : Finite E(h.union) := by
    rw [h.edgeSet_union]
    exact ((Set.finite_coe_iff.mp ‹Finite E(G)›).union
      (Set.finite_coe_iff.mp ‹Finite E(H)›)).to_subtype
  rw [hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex h.union v₀,
    h.deleteVerts_singleton_union_of_inter_subset_singleton v₀ hV,
    h.satHosoyaIndex_union_of_inter_subset_singleton v₀ hV hE,
    hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex G v₀]
  ring

end UnionComponentsWedge

/-! ### 2. Hypothesis Sharpness Counterexamples -/

section Sharpness

variable {α : Type u} {β : Type v}

/-- Single-edge deletion fails at a self-loop (`u = v`): on a one-loop bouquet `B(v; {e})`,
`Z(G) = 1 ≠ 2 = Z(G - e) + Z(G - {v, v})`. -/
theorem hosoyaIndex_bouquet_singleton_ne_delete_add (v : α) (e : β) :
    (Graph.bouquet v {e}).hosoyaIndex ≠
      ((Graph.bouquet v {e}).deleteEdges {e}).hosoyaIndex +
        ((Graph.bouquet v {e}).deleteVerts {v, v}).hosoyaIndex := by
  have hdelE : (Graph.bouquet v {e}).deleteEdges {e} = Graph.noEdge {v} β := by
    rw [banana_deleteEdges, Set.sdiff_self, banana_empty, Set.pair_eq_singleton]
  have hdelV : (Graph.bouquet v {e}).deleteVerts {v, v} = Graph.noEdge ∅ β := by
    apply Graph.ext <;> simp
  rw [hosoyaIndex_bouquet, hdelE, hdelV, hosoyaIndex_noEdge, hosoyaIndex_noEdge]
  omega

/-- Unweighted neighbor summation fails on parallel edges: on a `2`-edge banana `B(u, v; {e₁, e₂})`
with `u ≠ v` and `e₁ ≠ e₂`, `Z(G) = 3 ≠ 2 = Z(G - {u}) + ∑_{w ∼ u} Z(G - {u, w})`. -/
theorem hosoyaIndex_banana_two_ne_unweighted {u v : α} (huv : u ≠ v) {e₁ e₂ : β} (he : e₁ ≠ e₂)
    (hfin : (V(Graph.banana u v {e₁, e₂}) ∩
      {w | (Graph.banana u v {e₁, e₂}).Adj u w}).Finite) :
    (Graph.banana u v {e₁, e₂}).hosoyaIndex ≠
      ((Graph.banana u v {e₁, e₂}).deleteVerts {u}).hosoyaIndex +
        ∑ w ∈ hfin.toFinset,
          ((Graph.banana u v {e₁, e₂}).deleteVerts {u, w}).hosoyaIndex := by
  classical
  have hG : (Graph.banana u v {e₁, e₂}).hosoyaIndex = 3 := by
    rw [hosoyaIndex_banana huv {e₁, e₂}, Set.ncard_pair he]
  have hdelU : (Graph.banana u v {e₁, e₂}).deleteVerts {u} = Graph.noEdge {v} β := by
    apply Graph.ext
    · simp [Set.pair_sdiff_left huv]
    · intro f x y
      simp only [deleteVerts_isLink, banana_isLink, mem_insert_iff, mem_singleton_iff,
        noEdge_isLink, iff_false, not_and]
      rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hx <;> simp at *
  have hnbr : hfin.toFinset = {v} := by
    ext w
    simp only [Set.Finite.mem_toFinset, mem_inter_iff, vertexSet_banana, mem_insert_iff,
      mem_singleton_iff, mem_ofPred_eq, banana_adj, insert_nonempty, true_and, Sym2.eq_iff, huv,
      false_and, or_false, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Or.inr h, h⟩⟩
  have hdelUV : (Graph.banana u v {e₁, e₂}).deleteVerts {u, v} = Graph.noEdge ∅ β := by
    apply Graph.ext
    · simp
    · intro f x y
      simp only [deleteVerts_isLink, banana_isLink, mem_insert_iff, mem_singleton_iff,
        noEdge_isLink, iff_false, not_and]
      tauto
  rw [hG, hdelU, hnbr, Finset.sum_singleton, hdelUV, hosoyaIndex_noEdge, hosoyaIndex_noEdge]
  omega

end Sharpness

end Graph
