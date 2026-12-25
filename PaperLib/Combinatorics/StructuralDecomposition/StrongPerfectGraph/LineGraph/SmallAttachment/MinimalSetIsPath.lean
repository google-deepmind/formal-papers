/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.TypeStar

/-!
# A minimal nonlocal set is a path

Let `F` be a connected set whose attachments are not local, and let `F₀` be a minimal connected
subset with the same property. Some two attachments of `F₀` are already not local together. A path
between them with interior in `F₀` uses all of `F₀`, so `F₀` is the vertex set of an induced path,
and the attachments of this path without either of its ends are local.

## Main results

* `exists_path_of_minimal_nonlocal`: a set with nonlocal attachments contains a path with nonlocal
  attachments whose shortened paths have local attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V}

/-- Let `H` be bipartite and cyclically 3-connected. If a set `X` of edges of `H` is not local, then
there are two edges `x₁, x₂` in `X` such that `{x₁, x₂}` is not local.

Suppose every two edges of `X` form a local set, so they share a branch-vertex or a branch. If `X`
is not local, take an edge `x` of `X` on a branch `T`, an edge `y` of `X` off `T`, the branch-vertex
`c` that they share, and an edge `z` of `X` that misses `c`. Different branches share at most one
branch-vertex, so `x`, `y` and `z` lie on three different branches and pairwise share three
different branch-vertices. They form a triangle, which a bipartite graph does not have. -/
private theorem exists_pair_not_local_of_not_local
    (hc3 : CyclicallyThreeConnected H) (hbip : H.IsBipartite) {X : Set (Sym2 W)}
    (hXE : X ⊆ H.edgeSet) (hX : ¬ LocalForLineGraph H X) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ LocalForLineGraph H {x₁, x₂} := by
  by_contra! hpair
  -- two edges of `X` on different branches share a branch-vertex
  have hshare : ∀ {e f : Sym2 W} {S : List W}, e ∈ X → f ∈ X → IsBranch H S → e ∈ trackEdges S →
      f ∉ trackEdges S → ∃ c ∈ branchVertices H, c ∈ e ∧ c ∈ f := by
    intro e f S he hf hS heS hfS
    rcases hpair e he f hf with ⟨c, hc, h⟩ | ⟨q, hq, h⟩
    · exact ⟨c, hc, (h (Or.inl rfl)).2, (h (Or.inr rfl)).2⟩
    · exact absurd
        (hc3.trackEdges_eq_of_common_edge hq hS (h (Or.inl rfl)) heS ▸ h (Or.inr rfl))
        hfS
  obtain ⟨x, hx⟩ : X.Nonempty := by
    by_contra hne
    obtain ⟨m, J, hJ, ι, -⟩ := id hc3
    obtain ⟨u⟩ := hJ.nonempty
    exact hX (hc3.edgesAtBranchVertex_or_edgesInBranch_of_subset_incidenceSet (w := ι u)
      (Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.empty_subset _))
  obtain ⟨T, hT, hxT⟩ := hc3.exists_branch_of_mem_edgeSet (hXE hx)
  obtain ⟨y, hy, hyT⟩ : ∃ y ∈ X, y ∉ trackEdges T := by
    by_contra! h
    exact hX (Or.inr ⟨T, hT, h⟩)
  obtain ⟨S, hS, hyS⟩ := hc3.exists_branch_of_mem_edgeSet (hXE hy)
  obtain ⟨c, hc, hcx, hcy⟩ := hshare hx hy hT hxT hyT
  have honly : ∀ d, d ∈ T → d ∈ S → c = d := fun d hdT hdS => by
    by_contra hcd
    exact hyT (hc3.trackEdges_eq_of_two_common hS hT hcd
      (ends_mem_of_mem_trackEdges hyS hcy) hdS (ends_mem_of_mem_trackEdges hxT hcx) hdT ▸ hyS)
  obtain ⟨z, hz, hcz⟩ : ∃ z ∈ X, c ∉ z := by
    by_contra! h
    exact hX (Or.inl ⟨c, hc, fun e he => ⟨hXE he, h e he⟩⟩)
  by_cases hzT : z ∈ trackEdges T
  · obtain ⟨d, hd, hdz, hdy⟩ := hshare hz hy hT hzT hyT
    exact hcz (honly d (ends_mem_of_mem_trackEdges hzT hdz)
      (ends_mem_of_mem_trackEdges hyS hdy) ▸ hdz)
  obtain ⟨d, hd, hdx, hdz⟩ := hshare hx hz hT hxT hzT
  have hcd : c ≠ d := fun h => hcz (h ▸ hdz)
  by_cases hzS : z ∈ trackEdges S
  · exact hcd (honly d (ends_mem_of_mem_trackEdges hxT hdx) (ends_mem_of_mem_trackEdges hzS hdz))
  obtain ⟨e, -, hey, hez⟩ := hshare hy hz hS hyS hzS
  have hce : c ≠ e := fun h => hcz (h ▸ hez)
  have hde : d ≠ e := fun h => hcd (honly d (ends_mem_of_mem_trackEdges hxT hdx)
    (ends_mem_of_mem_trackEdges hyS (h ▸ hey)))
  obtain rfl := (Sym2.mem_and_mem_iff hcd).mp ⟨hcx, hdx⟩
  obtain rfl := (Sym2.mem_and_mem_iff hce).mp ⟨hcy, hey⟩
  obtain rfl := (Sym2.mem_and_mem_iff hde).mp ⟨hdz, hez⟩
  exact no_triangle_of_bipartite hbip (hXE hx) (hXE hz) (hXE hy)

/-- Let `L(H)` be an appearance of a 3-connected graph `J`, and let `F` be a connected set whose
attachments are not local. Then there is an induced path in `F` whose attachments are not local, but
become local when the first or the last vertex of the path is removed. -/
theorem exists_path_of_minimal_nonlocal [Finite V] [Finite U] (hJ : J.IsVertexConnected 3)
    (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K) {F : Set V}
    (hF : ConnectedSet G F)
    (hnotlocal : ¬ LocalForLineGraph H (edgePreimage φ (attachments G F K))) :
    ∃ (P : List V) (p₁ p₂ : V), IsPathFrom G P p₁ p₂ ∧ (∀ x ∈ P, x ∈ F) ∧
      ¬ LocalForLineGraph H (edgePreimage φ (attachments G {x | x ∈ P} K)) ∧
      LocalForLineGraph H (edgePreimage φ (attachments G ({x | x ∈ P} \ {p₂}) K)) ∧
      LocalForLineGraph H (edgePreimage φ (attachments G ({x | x ∈ P} \ {p₁}) K)) := by
  obtain ⟨F₀, hF₀F, hF₀⟩ := (Set.toFinite {F' | ConnectedSet G F' ∧
    ¬ LocalForLineGraph H (edgePreimage φ (attachments G F' K))}).exists_le_minimal
      ⟨hF, hnotlocal⟩
  have hlocal : ∀ {F₁ : Set V}, F₁ ⊆ F₀ → ConnectedSet G F₁ → F₁ ≠ F₀ →
      LocalForLineGraph H (edgePreimage φ (attachments G F₁ K)) := fun hsub hconn hne =>
    by_contra fun hcon => hne (hF₀.eq_of_subset ⟨hconn, hcon⟩ hsub)
  have hc3 := hsub.1.cyclicallyThreeConnected hJ
  -- two attachments of `F₀` that are not local together are different and nonadjacent
  obtain ⟨e, ⟨he, heatt⟩, f, ⟨hf, hfatt⟩, hpair⟩ :=
    exists_pair_not_local_of_not_local hc3 hsub.2
      edgePreimage_subset_edgeSet hF₀.prop.2
  have hmeet : ∀ c ∈ e, c ∉ f := fun c hc hc' =>
    hpair (hc3.edgesAtBranchVertex_or_edgesInBranch_of_subset_incidenceSet (w := c)
      (Set.insert_subset ⟨he, hc⟩ (Set.singleton_subset_iff.mpr ⟨hf, hc'⟩)))
  have hne : (φ ⟨e, he⟩ : V) ≠ (φ ⟨f, hf⟩ : V) := fun h =>
    hmeet _ e.out_fst_mem (edge_eq_of_apply_eq φ he hf h ▸ e.out_fst_mem)
  have hnadj : ¬ G.Adj (φ ⟨e, he⟩ : V) (φ ⟨f, hf⟩ : V) := fun h =>
    have ⟨_, w, hw, hw'⟩ := (adj_iff_edges_meet φ).mp h
    hmeet w hw hw'
  -- a path between them through `F₀` uses all of `F₀`
  obtain ⟨p, hp, h3, hint, hconn, he', hf'⟩ :=
    hF₀.prop.1.exists_path_interior_attached hne hnadj heatt.2 hfatt.2
  have hpF : {z | z ∈ interior p} = F₀ := by
    by_contra h
    exact hpair ((hlocal (F₁ := {z | z ∈ interior p}) hint hconn h).mono
      (Set.insert_subset ⟨he, heatt.1, he'⟩ (Set.singleton_subset_iff.mpr ⟨hf, hfatt.1, hf'⟩)))
  have hP := hp.isPathList.isPathFrom_interior h3
  have hshort : ∀ z ∈ interior p, ConnectedSet G ({x | x ∈ interior p} \ {z}) →
      LocalForLineGraph H (edgePreimage φ (attachments G ({x | x ∈ interior p} \ {z}) K)) :=
    fun z hz hc => hlocal (Set.sdiff_subset.trans hint) hc fun h =>
      (h.symm.subset (hint z hz)).2 rfl
  exact ⟨interior p, _, _, hP, fun x hx => hF₀F (hint x hx), hpF ▸ hF₀.prop.2,
    hshort _ hP.ends_mem.2 hP.connectedSet_sdiff_last,
    hshort _ hP.ends_mem.1 hP.connectedSet_sdiff_first⟩

end PaperLib.PerfectGraph
