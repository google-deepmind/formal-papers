module

public import PaperLib.Combinatorics.SimpleGraph.CliqueMinimalSeparator
public import PaperLib.Combinatorics.GraphConvexity.MonophonicStructure

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Monophonic Convexity and Clique Minimal Separators

This module connects monophonic (induced-path) convexity (`SimpleGraph.IsMonophonicConvex`) with
induced connected components, clique minimal separators, and clique separator decompositions
`(A, B, S)_G` on canonical `SimpleGraph` carriers.

## Main declarations

- `SimpleGraph.isMonophonicConvex_iff_forall_isConnectedComponentOf_isClique`
- `SimpleGraph.isMonophonicConvex_setClosedNeighborSet_of_isClique_externalNeighborSet`
- `SimpleGraph.IsCliqueSepDecomp.isMonophonicConvex_left_union_sep`
- `SimpleGraph.IsCliqueSepDecomp.isMonophonicConvex_right_union_sep`
- `SimpleGraph.IsMonophonicConvex.isMonophonicConvex_of_isConnectedComponentOf`
- `SimpleGraph.hasCliqueMinimalSeparatorIn_of_isMonophonicConvex_of_ssubset`
- `SimpleGraph.IsMonophonicConvex.exists_walk_support_subset_inter`
- `SimpleGraph.IsMonophonicConvex.isVertexSep_iff_induce`
- `SimpleGraph.IsMonophonicConvex.isMinVertexSep_iff_induce`
- `SimpleGraph.IsMonophonicConvex.exists_isCliqueSepDecomp_of_hasCliqueMinimalSeparatorIn`
- `SimpleGraph.IsMonophonicConvex.of_induce`

## References

* Pei Heng, Yi Sun, Jianhua Guo, *An efficient recursive decomposition algorithm for undirected
  graphs*, arXiv:2602.19189 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section ConvexSeparators

variable {V : Type*} {G : SimpleGraph V}

/-- Component-boundary clique characterization of monophonically convex subsets: `A ⊆ V` is
monophonically convex in `G` if and only if for every connected component `M` of `G[V \ A]`, its
external neighborhood `G.externalNeighborSet M` is a clique in `G`. -/
theorem isMonophonicConvex_iff_forall_isConnectedComponentOf_isClique {A : Set V} :
    G.IsMonophonicConvex A ↔
      ∀ M : Set V, IsConnectedComponentOf G Aᶜ M → G.IsClique (G.externalNeighborSet M) := by
  classical
  rw [G.isMonophonicConvex_iff_forall_component_isClique_innerFrontier A]
  refine ⟨fun h M hM ↦ ?_, fun h c ↦ ?_⟩
  · have hdisj : Disjoint A M := Set.disjoint_left.mpr fun _ hvA hvM ↦ hM.subset hvM hvA
    have hEq : G.innerFrontier A M = G.externalNeighborSet M := by
      rw [innerFrontier_eq_inter_externalNeighborSet hdisj]
      exact Set.inter_eq_right.mpr hM.externalNeighborSet_subset
    rw [← hEq]
    exact IsMonophonicConvex.isClique_innerFrontier_of_connected
      ((G.isMonophonicConvex_iff_forall_component_isClique_innerFrontier A).mpr h)
      hdisj hM.connected
  · obtain ⟨⟨x, hxAc⟩, hxc⟩ := Quot.exists_rep c
    let M := connectedComponentOf G Aᶜ x hxAc
    have hM : IsConnectedComponentOf G Aᶜ M :=
      isConnectedComponentOf_connectedComponentOf G Aᶜ hxAc
    have hMEq :
        M = {v : V | ∃ hv : v ∉ A, (G.induce Aᶜ).connectedComponentMk ⟨v, hv⟩ = c} := by
      ext v
      simp only [M, mem_connectedComponentOf_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      refine exists_congr fun hv ↦ ⟨fun hreach ↦ ?_, fun heq ↦ ?_⟩
      · exact (ConnectedComponent.eq.mpr hreach).symm.trans hxc
      · exact ConnectedComponent.eq.mp (hxc.trans heq.symm)
    have hdisj : Disjoint A M := Set.disjoint_left.mpr fun _ hvA hvM ↦ hM.subset hvM hvA
    have hEq : G.innerFrontier A M = G.externalNeighborSet M := by
      rw [innerFrontier_eq_inter_externalNeighborSet hdisj]
      exact Set.inter_eq_right.mpr hM.externalNeighborSet_subset
    rw [← hMEq, hEq]
    exact h M hM

/-- If the external neighborhood `G.externalNeighborSet M` of a vertex subset `M ⊆ V` is a clique in
`G`, then its closed neighborhood `G.setClosedNeighborSet M` is monophonically convex in `G`. -/
theorem isMonophonicConvex_setClosedNeighborSet_of_isClique_externalNeighborSet {M : Set V}
    (hM : G.IsClique (G.externalNeighborSet M)) :
    G.IsMonophonicConvex (G.setClosedNeighborSet M) := by
  rw [G.setClosedNeighborSet_eq_union_externalNeighborSet M]
  refine hM.isMonophonicConvex_union_of_isAntiCompleteBetween fun x hx y hy hadj ↦ ?_
  exact hy.1 ⟨fun hyM ↦ hy.2 hyM, x, hx, hadj⟩

/-- In a clique minimal separator decomposition `(A, B, S)_G`, `A ∪ S` is monophonically convex
in `G`. -/
theorem IsCliqueSepDecomp.isMonophonicConvex_left_union_sep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsMonophonicConvex (A ∪ S) :=
  h.isFullComponentOf.isMonophonicConvex_union_sep h.isClique

/-- In a clique minimal separator decomposition `(A, B, S)_G`, `B ∪ S` is monophonically convex
in `G`. -/
theorem IsCliqueSepDecomp.isMonophonicConvex_right_union_sep {A B S : Set V}
    (h : IsCliqueSepDecomp G A B S) : G.IsMonophonicConvex (B ∪ S) := by
  refine h.isClique.isMonophonicConvex_union_of_isAntiCompleteBetween fun x hx y hy hadj ↦ ?_
  have hyA : y ∈ A := by
    by_contra hyA
    exact hy.2 (h.eq_compl_sdiff ▸ ⟨hy.1, hyA⟩)
  exact h.isAntiCompleteBetween hyA hx hadj.symm

/-- Every connected component `C` of a monophonically convex subgraph `H` is itself
monophonically convex in `G`. -/
theorem IsMonophonicConvex.isMonophonicConvex_of_isConnectedComponentOf {H C : Set V}
    (hH : G.IsMonophonicConvex H) (hC : IsConnectedComponentOf G H C) :
    G.IsMonophonicConvex C := by
  rw [G.isMonophonicConvex_iff_forall_isInducedPath] at hH ⊢
  intro u v hu hv p hp z hz
  exact walk_support_mem_of_isAntiCompleteBetween hC.isAntiCompleteBetween p hu
    (fun w hw ↦ hH (hC.subset hu) (hC.subset hv) hp hw) z hz

/-- On a finite graph, if a monophonically convex subset `H` contains the closed neighborhood
`G.closedNeighborSet v` of some vertex `v` and satisfies `H ⊂ A`, then `G[A]` contains a clique
minimal separator. -/
theorem hasCliqueMinimalSeparatorIn_of_isMonophonicConvex_of_ssubset [Finite V] {v : V}
    {H A : Set V} (hH : G.IsMonophonicConvex H) (hv : G.closedNeighborSet v ⊆ H) (hHA : H ⊂ A) :
    HasCliqueMinimalSeparatorIn G A := by
  obtain ⟨x, hxA, hxHc⟩ := Set.exists_of_ssubset hHA
  let M := connectedComponentOf G Hᶜ x hxHc
  have hM : IsConnectedComponentOf G Hᶜ M :=
    isConnectedComponentOf_connectedComponentOf G Hᶜ hxHc
  have hxM : x ∈ M := self_mem_connectedComponentOf G Hᶜ hxHc
  let S := G.externalNeighborSet M
  have hS_clique : G.IsClique S :=
    (isMonophonicConvex_iff_forall_isConnectedComponentOf_isClique.mp hH) M hM
  have hSH : S ⊆ H := hM.externalNeighborSet_subset
  have hvH : v ∈ H := hv (G.self_mem_closedNeighborSet v)
  have hvA : v ∈ A := hHA.1 hvH
  have hvS : v ∉ S := fun ⟨_, m, hmM, hadj⟩ ↦ hM.subset hmM (hv (Or.inr hadj.symm))
  have hxS : x ∉ S := fun hxS ↦ hM.subset hxM (hSH hxS)
  let S₀ : Set A := Subtype.val ⁻¹' S
  have hsep₀ : (G.induce A).IsVertexSep ⟨x, hxA⟩ ⟨v, hvA⟩ S₀ := by
    refine SimpleGraph.isVertexSep_iff.mpr ⟨hxS, hvS, fun p ↦ ?_⟩
    by_contra! hp
    let pG : G.Walk x v := p.map (Embedding.induce A).toHom
    have hpG : ∀ w ∈ pG.support, w ∉ S := by
      intro w hw
      have hw_map : w ∈ (p.map (Embedding.induce A).toHom).support := hw
      rw [Walk.support_map, List.mem_map] at hw_map
      obtain ⟨z, hz, rfl⟩ := hw_map
      exact hp z hz
    have hstay : ∀ {a b : V} (q : G.Walk a b), a ∈ M → (∀ w ∈ q.support, w ∉ S) → b ∈ M := by
      intro a b q
      induction q with
      | nil => exact fun ha _ ↦ ha
      | @cons a c b hadj_ac r ih =>
        intro haM hq
        have hcM : c ∈ M := by
          by_contra hcnotM; exact hq c (by simp) ⟨hcnotM, a, haM, hadj_ac⟩
        exact ih hcM fun w hw ↦ hq w (List.mem_cons_of_mem a hw)
    exact hM.subset (hstay pG hxM hpG) hvH
  obtain ⟨S', hS'sub, hS'min⟩ :=
    (G.induce A).exists_subset_isMinVertexSep (Set.toFinite S₀) hsep₀
  exact hasCliqueMinimalSeparatorIn_iff.mpr
    ⟨S', isCliqueMinimalSeparator_iff.mpr ⟨⟨⟨x, hxA⟩, ⟨v, hvA⟩, hS'min⟩,
      fun _ ha _ hb hab ↦ hS_clique (hS'sub ha) (hS'sub hb) (Subtype.coe_ne_coe.mpr hab)⟩⟩

/-- If `H` is monophonically convex in `G` and `p : G.Walk u v` is a walk between `u, v ∈ H`, then
there exists a walk `q : G.Walk u v` whose support is contained in `p.support ∩ H`. -/
theorem IsMonophonicConvex.exists_walk_support_subset_inter {H : Set V}
    (hH : G.IsMonophonicConvex H) {u v : V} (hu : u ∈ H) (hv : v ∈ H) (p : G.Walk u v) :
    ∃ q : G.Walk u v, ∀ z ∈ q.support, z ∈ p.support ∧ z ∈ H := by
  let S : Set V := {w : V | w ∈ p.support}
  have hreach : (G.induce S).Reachable ⟨u, p.start_mem_support⟩ ⟨v, p.end_mem_support⟩ :=
    reachable_induce_iff.mpr ⟨p, fun _ hw ↦ hw⟩
  obtain ⟨q₀, hq₀, -⟩ := hreach.exists_isInducedPath_length_eq_dist
  let q : G.Walk u v := q₀.map (Embedding.induce S).toHom
  have hq : q.IsInducedPath := hq₀.map_embedding (Embedding.induce S)
  refine ⟨q, fun z hz ↦ ⟨?_, (G.isMonophonicConvex_iff_forall_isInducedPath.mp hH) hu hv hq hz⟩⟩
  have hz_map : z ∈ (q₀.map (Embedding.induce S).toHom).support := hz
  rw [Walk.support_map, List.mem_map] at hz_map
  obtain ⟨w, -, rfl⟩ := hz_map
  exact w.property

/-- If `H` is monophonically convex in `G`, then `Subtype.val '' S₀` separates `x.val` and `y.val`
in `G` if and only if `S₀` separates `x` and `y` in `G.induce H`. -/
theorem IsMonophonicConvex.isVertexSep_iff_induce {H : Set V}
    (hH : G.IsMonophonicConvex H) {x y : H} {S₀ : Set H} :
    G.IsVertexSep x.val y.val (Subtype.val '' S₀) ↔ (G.induce H).IsVertexSep x y S₀ := by
  simp only [SimpleGraph.isVertexSep_iff, Set.mem_image, Subtype.val_injective.eq_iff,
    exists_eq_right]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · obtain ⟨w, hw, z, hzS₀, hwz⟩ := h (p.map (Embedding.induce H).toHom)
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp (Walk.support_map (Embedding.induce H).toHom p ▸ hw)
    exact ⟨z', hz', Subtype.ext hwz.symm ▸ hzS₀⟩
  · obtain ⟨q, hq⟩ := hH.exists_walk_support_subset_inter x.property y.property p
    have hqH : ∀ z ∈ q.support, z ∈ H := fun z hz ↦ (hq z hz).2
    obtain ⟨w, hw, hwS₀⟩ := h (q.induce H hqH)
    exact ⟨w.val, (hq w.val (Walk.mem_support_of_mem_support_induce hqH hw)).1, w, hwS₀, rfl⟩

/-- If `H` is monophonically convex in `G`, then `Subtype.val '' S₀` is a minimal `x.val`–`y.val`
separator in `G` if and only if `S₀` is a minimal `x`–`y` separator in `G.induce H`. -/
theorem IsMonophonicConvex.isMinVertexSep_iff_induce {H : Set V}
    (hH : G.IsMonophonicConvex H) {x y : H} {S₀ : Set H} :
    G.IsMinVertexSep x.val y.val (Subtype.val '' S₀) ↔ (G.induce H).IsMinVertexSep x y S₀ := by
  simp only [SimpleGraph.isMinVertexSep_iff, hH.isVertexSep_iff_induce]
  refine and_congr_right fun _ ↦ ⟨fun h T₀ hT₀ hsep ↦ ?_, fun h T hT hsep ↦ ?_⟩
  · exact Set.image_injective.mpr Subtype.val_injective <|
      h (Set.image_mono hT₀) (hH.isVertexSep_iff_induce.mpr hsep)
  · have hpre : Subtype.val ⁻¹' T ⊆ S₀ := fun z hz ↦ by
      obtain ⟨w, hwS₀, hwz⟩ := hT hz; exact Subtype.ext hwz ▸ hwS₀
    have himg : Subtype.val '' (Subtype.val ⁻¹' T) = T :=
      Set.image_preimage_eq_iff.mpr (hT.trans (Set.image_subset_range _ _))
    rw [← himg, h hpre (hH.isVertexSep_iff_induce.mp (himg.symm ▸ hsep))]

/-- If `H` is monophonically convex in `G` and `G.induce H` has a clique minimal separator, then
there exists a clique minimal separator decomposition `(A, B, S)_G` of `G` with `S ⊆ H`,
`(A ∩ H).Nonempty`, and `(B ∩ H).Nonempty`. -/
theorem IsMonophonicConvex.exists_isCliqueSepDecomp_of_hasCliqueMinimalSeparatorIn {H : Set V}
    (hH : G.IsMonophonicConvex H) (hsep : HasCliqueMinimalSeparatorIn G H) :
    ∃ A B S : Set V,
      IsCliqueSepDecomp G A B S ∧ S ⊆ H ∧ (A ∩ H).Nonempty ∧ (B ∩ H).Nonempty := by
  obtain ⟨S₀, hS₀⟩ := hasCliqueMinimalSeparatorIn_iff.mp hsep
  obtain ⟨hS₀min, hcl₀⟩ := isCliqueMinimalSeparator_iff.mp hS₀
  obtain ⟨x, y, hmin₀⟩ := SimpleGraph.isMinimalSeparator_iff.mp hS₀min
  let S : Set V := Subtype.val '' S₀
  have hSH : S ⊆ H := by rintro _ ⟨z, -, rfl⟩; exact z.property
  have hmin : G.IsMinVertexSep x.val y.val S := hH.isMinVertexSep_iff_induce.mpr hmin₀
  have hcl : G.IsClique S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne; exact hcl₀ ha hb (Subtype.coe_ne_coe.mp hne)
  obtain ⟨Cu, Cv, hCu, hCv, hdisj, hxu, hyv⟩ :=
    SimpleGraph.isMinVertexSep_iff_exists_isFullComponentOf.mp hmin
  refine ⟨Cu, (Cu ∪ S)ᶜ, S,
    isCliqueSepDecomp_iff.mpr
      ⟨isCliqueMinimalSeparator_iff.mpr
        ⟨SimpleGraph.isMinimalSeparator_iff.mpr ⟨x.val, y.val, hmin⟩, hcl⟩, hCu, rfl⟩,
    hSH, ⟨x.val, hxu, x.property⟩,
    ⟨y.val, fun h ↦ h.elim (fun hyCu ↦ Set.disjoint_left.mp hdisj hyCu hyv) (hCv.1 hyv),
      y.property⟩⟩

/-- Transitivity of monophonic convexity under induced subgraphs: if `U` is monophonically convex
in `G` and `C ⊆ U` is monophonically convex in `G.induce U`, then `C` is monophonically convex in
`G`. -/
theorem IsMonophonicConvex.of_induce {U C : Set V} (hU : G.IsMonophonicConvex U) (hCU : C ⊆ U)
    (hC : (G.induce U).IsMonophonicConvex (Subtype.val ⁻¹' C)) : G.IsMonophonicConvex C := by
  rw [G.isMonophonicConvex_iff_forall_isInducedPath] at hU ⊢
  intro u v hu hv p hp z hz
  have hpU : ∀ w ∈ p.support, w ∈ U := fun w hw ↦ hU (hCU hu) (hCU hv) hp hw
  exact ((G.induce U).isMonophonicConvex_iff_forall_isInducedPath.mp hC) hu hv (hp.induce hpU)
    (mem_support_induce_of_mem_support (u := ⟨u, hCU hu⟩) (v := ⟨v, hCU hv⟩) hpU hz)

end ConvexSeparators

end SimpleGraph
