/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.VertexAttachmentTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.SixOutcomes
import Mathlib.Tactic.TypeStar

/-!
# The case of a single vertex

This file proves the small attachment theorem when `F` is a single vertex `y` that is not major. The
edges of `H` sent to neighbours of `y` have no even track between them, so the theorem on edge sets
with no even track describes them. Each of its outcomes gives an alternative of
`PathAttachmentOutcome` for the one-vertex path.

## Main results

* `adj_singleton_of_two_stars`: a vertex that sees exactly two cliques is a path as in the first
  outcome
* `pathAttachmentOutcome_singleton`: the theorem for a single vertex that is not major

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
  {φ : H.lineGraph ≃g G.induce K} {y : V}

/-- If the edges sent to neighbours of `y` are the edges at `c₁` or `c₂`, then `y` is complete to
the cliques at `c₁` and `c₂` and has no other neighbours in the appearance. So the path with the
single vertex `y` attaches to the appearance as in the first outcome of `PathAttachmentOutcome`. -/
theorem adj_singleton_of_two_stars {c₁ c₂ : W}
    (hstars : edgePreimage φ (G.neighborSet y) = H.incidenceSet c₁ ∪ H.incidenceSet c₂) :
    (∀ x ∈ vertexStar φ c₁, G.Adj y x) ∧ (∀ x ∈ vertexStar φ c₂, G.Adj y x) ∧
      ∀ x ∈ [y], ∀ z ∈ K, G.Adj x z →
        (x = y ∧ z ∈ vertexStar φ c₁) ∨ (x = y ∧ z ∈ vertexStar φ c₂) := by
  have hadj : ∀ z ∈ K, G.Adj y z ↔ z ∈ vertexStar φ c₁ ∪ vertexStar φ c₂ := fun z hz => by
    rw [vertexStar, vertexStar, ← edgeImage_union, ← hstars, mem_edgeImage_edgePreimage hz,
      SimpleGraph.mem_neighborSet]
  refine ⟨fun x hx => (hadj x (edgeImage_subset hx)).mpr (Or.inl hx),
    fun x hx => (hadj x (edgeImage_subset hx)).mpr (Or.inr hx), fun x hx z hz hxz => ?_⟩
  obtain rfl := List.mem_singleton.mp hx
  exact ((hadj z hz).mp hxz).imp (fun h => ⟨rfl, h⟩) fun h => ⟨rfl, h⟩

/-- Suppose the edges sent to neighbours of `y` and the edges in `S` are the same off the track `q`.
Then a vertex of the appearance off the rung of `q` is a neighbour of `y` exactly when it is given
by an edge in `S`. -/
private theorem adj_iff_mem_edgeImage_of_notMem_rung {q : List W} (hq : IsTrackList H q)
    {S : Set (Sym2 W)}
    (hS : edgePreimage φ (G.neighborSet y) \ trackEdges q = S \ trackEdges q)
    {z : V} (hz : z ∈ K) (hzq : z ∉ trackRung φ q hq) : G.Adj y z ↔ z ∈ edgeImage φ S := by
  rw [← SimpleGraph.mem_neighborSet,
    ← mem_edgeImage_edgePreimage (φ := φ) (X := G.neighborSet y) hz]
  obtain ⟨e, he, rfl⟩ := exists_edge φ hz
  have heq : e ∉ trackEdges q := fun h =>
    hzq ((mem_trackRung_iff φ hq).mpr ((apply_mem_edgeImage_iff he).mpr h))
  rw [apply_mem_edgeImage_iff he, apply_mem_edgeImage_iff he]
  exact ⟨fun h => (hS.subset ⟨h, heq⟩).1, fun h => (hS.symm.subset ⟨h, heq⟩).1⟩

/-- Suppose that off the branch `q` from `b₁` to `b₂` the edges sent to neighbours of `y` are those
at `b₁`, and that not all edges sent to neighbours of `y` are at `b₁`. Then `y` attaches to the
branch in the first way of `BranchAlternatives`: it sees all of the clique at `b₁`, except possibly
the first vertex of the rung, and some other vertex of the rung. -/
private theorem branchAlternatives_of_star {q : List W} {b₁ b₂ : W}
    (hq : IsTrackFrom H q b₁ b₂) (h2 : 2 ≤ q.length)
    (hS : edgePreimage φ (G.neighborSet y) \ trackEdges q = H.incidenceSet b₁ \ trackEdges q)
    (hnot : ¬ edgePreimage φ (G.neighborSet y) ⊆ H.incidenceSet b₁) :
    BranchAlternatives G K (vertexStar φ b₁) (vertexStar φ b₂) (trackRung φ q hq.isTrackList)
      (firstRungVertex φ q hq.isTrackList h2) (lastRungVertex φ q hq.isTrackList h2) [y] y y := by
  have hoff : ∀ z ∈ K, z ∉ trackRung φ q hq.isTrackList → (G.Adj y z ↔ z ∈ vertexStar φ b₁) :=
    fun z hz hzR => adj_iff_mem_edgeImage_of_notMem_rung hq.isTrackList hS hz hzR
  have hfirst := star_inter_trackRung_first φ hq h2
  refine Or.inl ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx, hxr⟩
    exact (hoff x (vertexStar_subset hx) fun hxR => hxr (hfirst.subset ⟨hx, hxR⟩)).mpr hx
  · by_contra hcon
    refine hnot (edgePreimage_subset_iff.mpr ?_)
    rintro z ⟨hyz, hzK⟩
    by_cases hzR : z ∈ trackRung φ q hq.isTrackList
    · by_contra hz
      exact hcon ⟨z, ⟨hzR, fun h => hz (hfirst.symm.subset h).1⟩, hyz⟩
    · exact (hoff z hzK hzR).mp hyz
  · intro x hx z hz hzr hxz
    obtain rfl := List.mem_singleton.mp hx
    by_cases hzR : z ∈ trackRung φ q hq.isTrackList
    · exact Or.inr ⟨rfl, hzR, hzr⟩
    · exact Or.inl ⟨rfl, (hoff z hz hzR).mp hxz, hzr⟩

/-- Suppose that off the odd branch `q` from `b₁` to `b₂` the edges sent to neighbours of `y` are
those at `b₁` and `b₂`. Then `y` attaches to the branch in the third way of `BranchAlternatives`: it
sees all of the two cliques, except possibly the ends of the rung, and its other neighbours are on
the rung. -/
private theorem branchAlternatives_of_two_stars {q : List W} {b₁ b₂ : W}
    (hq : IsTrackFrom H q b₁ b₂) (h2 : 2 ≤ q.length) (hodd : Odd (pathLength q))
    (hS : edgePreimage φ (G.neighborSet y) \ trackEdges q =
      (H.incidenceSet b₁ ∪ H.incidenceSet b₂) \ trackEdges q) :
    BranchAlternatives G K (vertexStar φ b₁) (vertexStar φ b₂) (trackRung φ q hq.isTrackList)
      (firstRungVertex φ q hq.isTrackList h2) (lastRungVertex φ q hq.isTrackList h2) [y] y y := by
  have hoff : ∀ z ∈ K, z ∉ trackRung φ q hq.isTrackList →
      (G.Adj y z ↔ z ∈ vertexStar φ b₁ ∪ vertexStar φ b₂) := fun z hz hzR => by
    rw [vertexStar, vertexStar, ← edgeImage_union]
    exact adj_iff_mem_edgeImage_of_notMem_rung hq.isTrackList hS hz hzR
  refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_, even_pathLength_trackRung φ hq.isTrackList hodd⟩))
  · rintro x ⟨hx, hxr⟩
    refine (hoff x (Set.union_subset vertexStar_subset vertexStar_subset hx) fun hxR => ?_).mpr hx
    exact hxr (hx.imp
      (fun h => (star_inter_trackRung_first φ hq h2).subset ⟨h, hxR⟩)
      fun h => (star_inter_trackRung_last φ hq h2).subset ⟨h, hxR⟩)
  · intro z hz hyz
    by_cases hzR : z ∈ trackRung φ q hq.isTrackList
    · exact Or.inr hzR
    · exact Or.inl ((hoff z hz hzR).mp hyz)

/-- Let `L(H)` be an appearance of a 3-connected graph `J` in a Berge graph, and let `y` be a vertex
outside the appearance whose attachments are not local and which is not major. Then
`PathAttachmentOutcome` holds for the path with the single vertex `y`. -/
theorem pathAttachmentOutcome_singleton [Finite U] [Finite W] (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hsub : IsBipartiteSubdivision J H) (hyK : y ∉ K)
    (hnotlocal : ¬ LocalForLineGraph H (edgePreimage φ (attachments G {y} K)))
    (hnomajor : ¬ MajorForLineGraph G H K φ y) : PathAttachmentOutcome φ [y] y y := by
  rw [edgePreimage_attachments_singleton] at hnotlocal
  have hc3 := hsub.1.cyclicallyThreeConnected hJ
  have h2 : ∀ {q : List W}, IsBranch H q → 2 ≤ q.length :=
    hc3.two_le_length_of_isBranch
  -- a branch and the way `y` attaches to it give the second kind of outcome
  have hout : ∀ {q : List W} {b₁ b₂ : W} (hq : IsBranch H q)
      (hfrom : IsTrackFrom H q b₁ b₂),
      BranchAlternatives G K (vertexStar φ b₁) (vertexStar φ b₂) (trackRung φ q hfrom.isTrackList)
        (firstRungVertex φ q hfrom.isTrackList (h2 hq))
        (lastRungVertex φ q hfrom.isTrackList (h2 hq)) [y] y y →
      PathAttachmentOutcome φ [y] y y := fun {q b₁ b₂} hq hfrom h =>
    have ⟨hb₁, hb₂⟩ := hc3.branchEnds_mem_branchVertices hq hfrom
    Or.inr ⟨b₁, b₂, q, _, _, _, hb₁, hb₂, hq, hfrom,
      (trackRung_isPathFrom_ends φ hfrom (h2 hq)).isPathList,
      Set.ext fun _ => mem_trackRung_iff φ hfrom.isTrackList,
      star_inter_trackRung_first φ hfrom (h2 hq), star_inter_trackRung_last φ hfrom (h2 hq), h⟩
  obtain ⟨hsix, -⟩ := noEvenTrack_outcomes_and_count H hsub.2 hc3
    (edgePreimage φ (G.neighborSet y)) edgePreimage_subset_edgeSet
    (noEvenTrackBetweenEdges_of_vertex hG φ)
  rcases hsix with hsat | hloc | hloc | ⟨q, b₁, b₂, hq, hfrom, hdiff⟩ |
    ⟨q, b₁, b₂, hq, hfrom, hodd, hdiff⟩ | ⟨c₁, c₂, -, hnb, hstars⟩
  · exact (hnomajor ⟨hyK, hsat⟩).elim
  · exact absurd (Or.inl hloc) hnotlocal
  · exact absurd (Or.inr hloc) hnotlocal
  · exact hout hq hfrom (branchAlternatives_of_star hfrom (h2 hq) hdiff fun h =>
      hnotlocal (Or.inl ⟨b₁, (hc3.branchEnds_mem_branchVertices hq hfrom).1, h⟩))
  · exact hout hq hfrom (branchAlternatives_of_two_stars hfrom (h2 hq) hodd hdiff)
  · exact Or.inl ⟨c₁, c₂, hnb, adj_singleton_of_two_stars hstars⟩

end PaperLib.PerfectGraph
