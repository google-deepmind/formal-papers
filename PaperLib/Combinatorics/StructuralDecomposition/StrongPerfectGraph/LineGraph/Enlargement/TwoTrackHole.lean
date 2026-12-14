/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Two tracks with common ends give a hole

The edges of a track become the vertices of a path in the line graph. So two tracks with the same
ends, disjoint edges and no other common vertices give a hole in the line graph. This file shows
that if this line graph appears in a Berge graph, the two track lengths have an even sum.

## Main results

* `even_trackLength_add_of_common_ends`: the lengths have an even sum

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge and `φ` an isomorphism from `L(H)` to an induced subgraph of `G`. Let `p` and
`q` be tracks of `H` from `a` to `b` with disjoint edges, meeting only at `a` and `b`, with total
length at least four. Then the sum of their lengths is even. -/
theorem even_trackLength_add_of_common_ends {V W : Type*} {G : SimpleGraph V} (hG : IsBerge G)
    {H : SimpleGraph W} {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    {p q : List W} {a b : W} (hp : IsTrackFrom H p a b) (hq : IsTrackFrom H q a b)
    (hp2 : 2 ≤ p.length) (hq2 : 2 ≤ q.length)
    (hdisj : Disjoint (trackEdges p) (trackEdges q))
    (hmeet : ∀ z ∈ p, z ∈ q → z = a ∨ z = b)
    (hlen : 4 ≤ trackLength p + trackLength q) :
    Even (trackLength p + trackLength q) := by
  have edge_vertex : ∀ {r : List W} {e : Sym2 W}, e ∈ trackEdges r →
      ∀ z ∈ e, z ∈ r := by
    rintro r e ⟨i, hi, rfl⟩ z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact List.getElem_mem _
  have hdisjR : ∀ x ∈ trackRung φ p hp.isTrackList, x ∉ trackRung φ q hq.isTrackList := by
    intro x hx hy
    obtain ⟨e, he, hep, heq⟩ := (mem_trackRung_iff φ hp.isTrackList).mp hx
    obtain ⟨f, hf, hfq, hfeq⟩ := (mem_trackRung_iff φ hq.isTrackList).mp hy
    have hef : e = f := congrArg Subtype.val (φ.injective (Subtype.ext (heq.symm.trans hfeq)))
    exact Set.disjoint_left.mp hdisj hep (hef.symm ▸ hfq)
  have hcross : ∀ x ∈ trackRung φ p hp.isTrackList, ∀ y ∈ trackRung φ q hq.isTrackList,
      G.Adj x y ↔
        (x = firstRungVertex φ p hp.isTrackList hp2 ∧ y = firstRungVertex φ q hq.isTrackList hq2) ∨
        (x = lastRungVertex φ p hp.isTrackList hp2 ∧ y = lastRungVertex φ q hq.isTrackList hq2) :=
            by
    intro x hx y hy
    obtain ⟨e, he, hep, rfl⟩ := (mem_trackRung_iff φ hp.isTrackList).mp hx
    obtain ⟨f, hf, hfq, rfl⟩ := (mem_trackRung_iff φ hq.isTrackList).mp hy
    have hmap : G.Adj (φ ⟨e, he⟩ : V) (φ ⟨f, hf⟩ : V) ↔
        H.lineGraph.Adj ⟨e, he⟩ ⟨f, hf⟩ := φ.map_rel_iff
    rw [hmap, SimpleGraph.lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨_, z, hze, hzf⟩
      rcases hmeet z (edge_vertex hep z hze) (edge_vertex hfq z hzf) with rfl | rfl
      · left
        constructor
        · exact congrArg (fun t : H.edgeSet => (φ t : V))
            (Subtype.ext (edge_eq_firstTrackEdge hp hp2 hep hze))
        · exact congrArg (fun t : H.edgeSet => (φ t : V))
            (Subtype.ext (edge_eq_firstTrackEdge hq hq2 hfq hzf))
      · right
        constructor
        · exact congrArg (fun t : H.edgeSet => (φ t : V))
            (Subtype.ext (edge_eq_lastTrackEdge hp hp2 hep hze))
        · exact congrArg (fun t : H.edgeSet => (φ t : V))
            (Subtype.ext (edge_eq_lastTrackEdge hq hq2 hfq hzf))
    · intro h
      have hne : (⟨e, he⟩ : H.edgeSet) ≠ ⟨f, hf⟩ := by
        intro hh
        have hv : e = f := congrArg Subtype.val hh
        exact Set.disjoint_left.mp hdisj hep (hv.symm ▸ hfq)
      refine ⟨hne, ?_⟩
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have heq : e = firstTrackEdge p hp2 :=
          congrArg Subtype.val (φ.injective (Subtype.ext hx))
        have hfq : f = firstTrackEdge q hq2 :=
          congrArg Subtype.val (φ.injective (Subtype.ext hy))
        exact ⟨a, heq.symm ▸ firstTrackEdge_contains hp hp2,
          hfq.symm ▸ firstTrackEdge_contains hq hq2⟩
      · have heq : e = lastTrackEdge p hp2 :=
          congrArg Subtype.val (φ.injective (Subtype.ext hx))
        have hfq : f = lastTrackEdge q hq2 :=
          congrArg Subtype.val (φ.injective (Subtype.ext hy))
        exact ⟨b, heq.symm ▸ lastTrackEdge_contains hp hp2,
          hfq.symm ▸ lastTrackEdge_contains hq hq2⟩
  have hh := glue_hole (trackRung_isPathFrom_ends φ hp hp2)
    (isPathFrom_reverse (trackRung_isPathFrom_ends φ hq hq2))
    (by intro x hx; simpa only [List.mem_reverse] using hdisjR x hx)
    (by
      intro x hx y hy
      have h := hcross x hx y (List.mem_reverse.mp hy)
      simpa only [or_comm] using h)
    (by simpa only [List.length_reverse, trackRung_length] using hlen)
  simpa only [holeLength, List.length_append, List.length_reverse, trackRung_length]
    using hG.even_of_isHoleList hh

end PaperLib.PerfectGraph
