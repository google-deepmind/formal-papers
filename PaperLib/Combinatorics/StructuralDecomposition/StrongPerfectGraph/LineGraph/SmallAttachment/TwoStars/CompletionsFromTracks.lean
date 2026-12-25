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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.PairComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackThroughEdgeParts
import Mathlib.Tactic.TypeStar

/-!
# Tracks between the two branch-vertices

In the case of two branch-vertices `c₁` and `c₂`, a track of `H` to `c₂` gives a path of the
appearance. If `p₁` sees only its first vertex and `p₂` only its last vertex, this path closes into
a hole through `P`. The hole is even, so the parity of the number of vertices of `P` is known from
the colours of the two ends of the track in a 2-colouring of `H`.

This is applied to two tracks outside a set `D` that contains `c₁` and `c₂`. The first runs from
`c₁` to `c₂`. The second reaches `c₁` at its second vertex, and `p₁` sees its first edge but not its
second edge. The two tracks start at vertices of different colours, so they cannot both exist.
By the argument for tracks through prescribed edge parts, the second track exists, possibly with the
two sides exchanged, unless `p₁` sees all edges from `c₁` to vertices outside `D` and `p₂` sees all
edges from `c₂` to vertices outside `D`.

## Main results

* `StarStarContext.even_length_iff_of_connected`: the parity of `P`
* `StarStarContext.subset_seenNeighbours`: `p₁` and `p₂` see all edges from `c₁` and `c₂` to
  vertices outside `D`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V}
  {c₁ c₂ : W}

namespace StarStarContext

variable (h : StarStarContext J φ P p₁ p₂ c₁ c₂)
include h

/-- Let `T` be a track from `u` to `c₂` that does not use the edge `c₁c₂`. Suppose that `p₁` sees
the edge `f` of `T` at `u` and no other edge of `T`, and that `p₂` sees an edge `g` of `T`. Then `P`
has an even number of vertices exactly when `u` and `c₂` have the same colour. -/
private theorem even_length_iff {T : List W} {u : W} (hT : IsTrackFrom H T u c₂)
    (hno : s(c₁, c₂) ∉ trackEdges T) {f g : Sym2 W} (hf : f ∈ trackEdges T) (hg : g ∈ trackEdges T)
    (hfH : f ∈ H.edgeSet) (hgH : g ∈ H.edgeSet) (huf : u ∈ f) (hp₁ : G.Adj p₁ (φ ⟨f, hfH⟩))
    (hp₂ : G.Adj p₂ (φ ⟨g, hgH⟩)) (honly : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges T → G.Adj p₁ (φ ⟨e, he⟩) → e = f) (col : H.Coloring Bool) :
    Even P.length ↔ col u = col c₂ := by
  have h2 : 2 ≤ T.length := by
    obtain ⟨i, hi, -⟩ := hf
    omega
  have hc₁ := (h.mem_of_first_adj hfH hp₁).2
  have hc₂ := (h.mem_of_last_adj hgH hp₂).2
  have hboth : ∀ e ∈ trackEdges T, c₁ ∈ e → c₂ ∉ e := fun e he h₁ h₂ =>
    hno ((Sym2.mem_and_mem_iff h.stars_ne).mp ⟨h₁, h₂⟩ ▸ he)
  have hR := trackRung_isPathFrom_ends φ hT h2
  rw [← (apply_eq_firstRungVertex_iff hT h2 hfH hf).mpr huf,
    ← (apply_eq_lastRungVertex_iff hT h2 hgH hg).mpr hc₂] at hR
  have hmem := fun x => mem_trackRung_iff φ hT.isTrackList (x := x)
  have heven := h.even_of_pathCompletion ⟨hR, trackRung_subset_K φ T hT.isTrackList, hp₁, hp₂,
    fun x hx hadj => ?_, fun x hx hadj => ?_, fun x hx hxs => ?_, fun hfg => ?_⟩
  · rw [trackRung_length, Nat.even_add] at heven
    exact heven.symm.trans (hT.even_pathLength_iff col)
  · obtain ⟨e, he, heT, rfl⟩ := (hmem x).mp hx
    exact apply_eq_of_edge_eq φ he hfH (honly e he heT hadj)
  · obtain ⟨e, he, heT, rfl⟩ := (hmem x).mp hx
    exact apply_eq_of_edge_eq φ he hgH
      (hT.edge_eq_of_last_mem heT hg (h.mem_of_last_adj he hadj).2 hc₂)
  · obtain ⟨e, he, heT, rfl⟩ := (hmem x).mp hx
    exact hboth e heT ((apply_mem_vertexStar_iff he).mp hxs.1) ((apply_mem_vertexStar_iff he).mp
      hxs.2)
  · exact hboth f hf hc₁ (edge_eq_of_apply_eq φ hfH hgH hfg ▸ hc₂)

variable {D : Set W} (hc₁ : c₁ ∈ D) (hc₂ : c₂ ∈ D) (hconn : ConnectedSet H Dᶜ)
include hc₁ hc₂ hconn

/-- In the setting of `StarStarContext`, let `D` contain `c₁` and `c₂`, and let the vertices outside
`D` form a connected set. If `p₁` sees an edge from `c₁` to a vertex outside `D` and `p₂` sees an
edge from `c₂` to a vertex outside `D`, then `P` has an even number of vertices exactly when `c₁`
and `c₂` have the same colour in a 2-colouring of `H`. -/
theorem even_length_iff_of_connected (h₁ : (seenNeighbours φ p₁ c₁ \ D).Nonempty)
    (h₂ : (seenNeighbours φ p₂ c₂ \ D).Nonempty) (col : H.Coloring Bool) :
    Even P.length ↔ col c₁ = col c₂ := by
  obtain ⟨a, ⟨ha, hpa⟩, haD⟩ := h₁
  obtain ⟨b, ⟨hb, hpb⟩, hbD⟩ := h₂
  obtain ⟨Q, hQ, hQD⟩ := hconn.exists_isTrackFrom haD hbD
  have hT := hQ.cons_concat ((SimpleGraph.mem_edgeSet _).mp ha)
    ((SimpleGraph.mem_edgeSet _).mp hb).symm (fun hc => hQD _ hc hc₁) (fun hc => hQD _ hc hc₂)
    h.stars_ne
  have hE := (trackEdges_cons_concat hQ.head?_eq hQ.getLast?_eq (u := c₁) (v := c₂)).superset
  have hfT := hE (Or.inl rfl)
  refine h.even_length_iff hT (hT.ends_edge_notMem ?_) hfT
    (hE (Or.inr (Or.inl Sym2.eq_swap))) ha hb (Sym2.mem_mk_left _ _) hpa hpb
    (fun e he heT hadj => hT.edge_eq_of_first_mem heT hfT (h.mem_of_first_adj he hadj).2
      (Sym2.mem_mk_left _ _)) col
  have := List.length_pos_of_ne_nil hQ.ne_nil
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

/-- Let `D` contain `c₁` and `c₂`, and let the vertices outside `D` form a connected set. Suppose
`p₁` sees the edge from `c₁` to a vertex `x` outside `D`, does not see the edge from `c₁` to `y`,
and `p₂` sees the edge from `c₂` to `z`. Then `y` does not reach `z` without passing through `D` or
`x`. -/
private theorem not_reachableIn {x y z : W} (hx : x ∈ seenNeighbours φ p₁ c₁) (hxD : x ∉ D)
    (hy : H.Adj c₁ y) (hy₁ : y ∉ seenNeighbours φ p₁ c₁) (hz : z ∈ seenNeighbours φ p₂ c₂) :
    ¬ ReachableIn H (Dᶜ \ {x}) y z := by
  intro hr
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite h.isBipartite
  have hpar := h.even_length_iff_of_connected hc₁ hc₂ hconn ⟨x, hx, hxD⟩ ⟨z, hz, hr.mem_right.1⟩ col
  obtain ⟨hx, hpx⟩ := hx
  obtain ⟨hz, hpz⟩ := hz
  have hadj := (SimpleGraph.mem_edgeSet _).mp hx
  obtain ⟨Q, hQ, hQD, hT⟩ := hr.exists_track_through hc₁ hc₂ h.stars_ne hadj hxD hy
    ((SimpleGraph.mem_edgeSet _).mp hz)
  have hE : trackEdges (x :: c₁ :: (Q ++ [c₂])) =
      insert s(c₁, x) (insert s(c₁, y) (insert s(z, c₂) (trackEdges Q))) := by
    rw [trackEdges_cons_cons, trackEdges_cons_concat hQ.head?_eq hQ.getLast?_eq, Sym2.eq_swap]
  -- the only edges of the track at `c₁` are `c₁x` and `c₁y`
  have hat : ∀ e ∈ trackEdges (x :: c₁ :: (Q ++ [c₂])), c₁ ∈ e → e = s(c₁, x) ∨ e = s(c₁, y) := by
    intro e he hce
    rcases hE.subset he with rfl | rfl | rfl | heQ
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (Sym2.mem_iff.mp hce).elim (fun hc => (hr.mem_right.1 (hc ▸ hc₁)).elim)
        fun hc => (h.stars_ne hc).elim
    · exact (hQD c₁ (ends_mem_of_mem_trackEdges heQ hce) hc₁).elim
  have hpar' := h.even_length_iff hT (fun hno => ?_) (hE.superset (Or.inl rfl))
    (hE.superset (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))) hx hz (Sym2.mem_mk_right _ _) hpx hpz
    (fun e he heT hadj' => (hat e heT (h.mem_of_first_adj he hadj').2).resolve_right ?_) col
  · have hbool : ∀ a b c : Bool, (a = c ↔ b = c) → a = b := by decide
    exact col.valid hadj (hbool _ _ _ (hpar.symm.trans hpar'))
  · rcases hat _ hno (Sym2.mem_mk_left _ _) with hc | hc
    · exact hxD (Sym2.congr_right.mp hc ▸ hc₂)
    · exact hr.mem_left.1 (Sym2.congr_right.mp hc ▸ hc₂)
  · rintro rfl
    exact hy₁ ⟨he, hadj'⟩

/-- In the setting of `StarStarContext`, let `D` contain `c₁` and `c₂`, let no other vertex of `D`
have a neighbour outside `D`, and let the vertices outside `D` form a connected set. For `i = 1, 2`,
let `Xᵢ` be the set of vertices `x` outside `D` such that `pᵢ` sees the edge `cᵢx`. Suppose that
`X₁` and `X₂` are nonempty and that `X₁ ∪ X₂` has at least two members. Then `p₁` sees all edges
from `c₁` to vertices outside `D`, and `p₂` sees all edges from `c₂` to vertices outside `D`. -/
theorem subset_seenNeighbours [Finite U] [Finite W]
    (hD : ∀ d ∈ D, ∀ v ∉ D, H.Adj d v → d = c₁ ∨ d = c₂)
    (h₁ : (seenNeighbours φ p₁ c₁ \ D).Nonempty) (h₂ : (seenNeighbours φ p₂ c₂ \ D).Nonempty)
    (hlarge : (seenNeighbours φ p₁ c₁ \ D ∪ seenNeighbours φ p₂ c₂ \ D).Nontrivial) :
    H.neighborSet c₁ \ D ⊆ seenNeighbours φ p₁ c₁ ∧
      H.neighborSet c₂ \ D ⊆ seenNeighbours φ p₂ c₂ := by
  by_contra hcon
  have hY : ∃ y ∉ D, H.Adj c₁ y ∧ y ∉ seenNeighbours φ p₁ c₁ \ D ∨
      H.Adj c₂ y ∧ y ∉ seenNeighbours φ p₂ c₂ \ D := by
    rcases not_and_or.mp hcon with hs | hs <;> obtain ⟨y, hy, hys⟩ := Set.not_subset.mp hs
    exacts [⟨y, hy.2, Or.inl ⟨hy.1, fun hc => hys hc.1⟩⟩,
      ⟨y, hy.2, Or.inr ⟨hy.1, fun hc => hys hc.1⟩⟩]
  have hcompl : ∀ {p c x}, x ∈ seenNeighbours φ p c \ D → ConnectedSet H ({c, x} : Set W)ᶜ :=
    fun ⟨⟨hx, _⟩, _⟩ => h.cyclicallyThreeConnected.connectedSet_compl_pair_of_adj hx
  rcases exists_reachableIn_through_parts hD hc₁ hc₂ h.stars_ne hconn
    (Set.sdiff_subset_compl _ _) (Set.sdiff_subset_compl _ _) h₁ h₂ hlarge (fun _ => hcompl)
    (fun _ => hcompl) hY with
    ⟨x, hx, z, hz, y, hy, hy₁, hr⟩ | ⟨x, hx, z, hz, y, hy, hy₁, hr⟩
  · exact h.not_reachableIn hc₁ hc₂ hconn hx.1 hx.2 hy (fun hc => hy₁ ⟨hc, hr.mem_left.1⟩) hz.1 hr
  · exact h.reverse.not_reachableIn hc₂ hc₁ hconn hx.1 hx.2 hy
      (fun hc => hy₁ ⟨hc, hr.mem_left.1⟩) hz.1 hr

end StarStarContext

end PaperLib.PerfectGraph
