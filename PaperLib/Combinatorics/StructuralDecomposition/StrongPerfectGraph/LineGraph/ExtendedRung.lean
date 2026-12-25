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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# The rung of a track with one more edge at each end

An appearance turns a track of `H` into a path of `G`, which is called its rung. This file describes
the path that is obtained when the track is made longer by one edge at each end. The internal
vertices of this path are the vertices given to the edges of the track. In the applications the two
new edges are complete to a set of vertices, while the edges of the track are not, and then the
theorem of Roussel and Rubio applies to the path.

## Main results

* `adj_iff_mem_of_notMem`: the neighbours of the vertex of an edge
* `exists_isPathFrom_of_track`: the path of a track with one more edge at each end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V} {M : List W}
  {a c x y : W}

/-- The edges of a track with one more vertex at the front. -/
private theorem trackEdges_cons (hM : IsTrackFrom H M x y) (a : W) :
    trackEdges (a :: M) = insert s(a, x) (trackEdges M) := by
  obtain ⟨M, rfl⟩ := List.head?_eq_some_iff.mp hM.head?_eq
  exact trackEdges_cons_cons a x M

/-- The vertex of an edge `ax` is adjacent to the vertex of an edge that does not contain `a`
exactly when that edge contains `x`. -/
theorem adj_iff_mem_of_notMem (φ : H.lineGraph ≃g G.induce K) (ha : s(a, x) ∈ H.edgeSet)
    {e : H.edgeSet} (hae : a ∉ (e : Sym2 W)) :
    G.Adj (φ ⟨s(a, x), ha⟩) (φ e) ↔ x ∈ (e : Sym2 W) := by
  refine (adj_iff_edges_meet φ).trans ⟨?_, fun h => ⟨fun hc => hae (hc ▸ Sym2.mem_mk_left _ _), x,
    Sym2.mem_mk_right _ _, h⟩⟩
  rintro ⟨-, w, hw, hwe⟩
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  exacts [(hae hwe).elim, hwe]

/-- Let `M` be a track of `H` from `x` to `y`, and let `ax` and `yc` be edges of `H` whose other
ends `a` and `c` are different and not on `M`. Then `G` has a path from the vertex of `ax` to the
vertex of `yc` whose internal vertices are the vertices of the edges of `M`. -/
theorem exists_isPathFrom_of_track (φ : H.lineGraph ≃g G.induce K) (hM : IsTrackFrom H M x y)
    (ha : s(a, x) ∈ H.edgeSet) (hc : s(y, c) ∈ H.edgeSet) (haM : a ∉ M) (hcM : c ∉ M)
    (hac : a ≠ c) :
    ∃ P, IsPathFrom G P (φ ⟨s(a, x), ha⟩) (φ ⟨s(y, c), hc⟩) ∧ pathLength P = pathLength M + 1 ∧
      ∀ w, w ∈ interior P ↔ w ∈ edgeImage φ (trackEdges M) := by
  have hMc := hM.concat hc hcM
  have hP := hMc.cons ha (by simp [haM, hac])
  have hlen := List.length_pos_of_ne_nil hM.ne_nil
  have h2 : 2 ≤ (a :: (M ++ [c])).length := by simp
  have hE : trackEdges (a :: (M ++ [c])) = insert s(a, x) (insert s(y, c) (trackEdges M)) := by
    rw [trackEdges_cons hMc, ← trackEdges_reverse (M ++ [c]), List.reverse_append,
      List.reverse_singleton, List.singleton_append, trackEdges_cons hM.reverse,
      trackEdges_reverse, Sym2.eq_swap (a := c)]
  have haE : s(a, x) ∉ trackEdges M := fun h => haM (ends_mem_of_mem_trackEdges h (by simp))
  have hcE : s(y, c) ∉ trackEdges M := fun h => hcM (ends_mem_of_mem_trackEdges h (by simp))
  have h := trackRung_isPathFrom_ends φ hP h2
  rw [← (apply_eq_firstRungVertex_iff hP h2 ha (by simp [hE])).mpr (Sym2.mem_mk_left _ _),
    ← (apply_eq_lastRungVertex_iff hP h2 hc (by simp [hE])).mpr (Sym2.mem_mk_right _ _)] at h
  refine ⟨_, h, by grind [pathLength, trackRung_length], fun w => ?_⟩
  rw [h.mem_interior_iff, mem_trackRung_iff, hE]
  constructor
  · rintro ⟨⟨e, he, rfl | rfl | heM, rfl⟩, h₁, h₂⟩
    exacts [(h₁ rfl).elim, (h₂ rfl).elim, ⟨e, he, heM, rfl⟩]
  · rintro ⟨e, he, heM, rfl⟩
    exact ⟨⟨e, he, Or.inr (Or.inr heM), rfl⟩, fun h => haE (edge_eq_of_apply_eq φ he ha h ▸ heM),
      fun h => hcE (edge_eq_of_apply_eq φ he hc h ▸ heM)⟩

end PaperLib.PerfectGraph
