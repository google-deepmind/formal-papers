/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Triangles in a subdivision

Let `H` be a subdivision of `J`. A triangle of `H` cannot use an internal vertex of a track, because
then all its edges would lie on this track. So its vertices are images of three vertices of `J`, and
its edges are tracks of length one.

## Main results

* `IsSubdivisionWith.exists_of_triangle`: a triangle of `H` comes from a triangle of `J`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- An edge of a list joins the entries at two consecutive positions. -/
private theorem exists_getElem_of_mem_trackEdges {q : List W} {x y : W}
    (h : s(x, y) ∈ trackEdges q) : ∃ (i j : ℕ) (hi : i < q.length) (hj : j < q.length),
      x = q[i] ∧ y = q[j] ∧ (j = i + 1 ∨ i = j + 1) := by
  obtain ⟨i, hi, he⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨i, i + 1, by omega, hi, rfl, rfl, Or.inl rfl⟩,
    ⟨i + 1, i, hi, by omega, rfl, rfl, Or.inr rfl⟩]

/-- A vertex `a` of a triangle of a subdivision is the image of a vertex of the subdivided graph. If
`a` were an internal vertex of a track, then the three edges of the triangle would lie on this
track. -/
private theorem IsSubdivisionWith.mem_range_of_triangle (hS : IsSubdivisionWith J H ι T) {a b c : W}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) : ∃ u, a = ι u := by
  refine (hS.cover a).resolve_right ?_
  rintro ⟨u, v, huv, ha⟩
  have hedge : ∀ {x}, H.Adj a x → s(a, x) ∈ trackEdges (T u v) := by
    intro x hx
    obtain ⟨p, q, hpq, he⟩ := hS.adj_iff.mp hx
    have h : s(u, v) = s(p, q) := by
      by_contra hne
      exact hS.disj u v p q huv hpq hne a ha (mem_of_mem_trackEdges he).1
    rwa [← hS.toSubdivWitness.trackEdges_eq_of_sym2_eq huv h]
  have hb := hedge hab
  have hc := hedge hac
  have hbc' : s(b, c) ∈ trackEdges (T u v) := by
    obtain ⟨p, q, hpq, he⟩ := hS.adj_iff.mp hbc
    have h := hS.toSubdivWitness.same_original_edge_of_two_common huv hpq hbc.ne
      (mem_of_mem_trackEdges hb).2 (mem_of_mem_trackEdges hc).2 (mem_of_mem_trackEdges he).1
      (mem_of_mem_trackEdges he).2
    rwa [← hS.toSubdivWitness.trackEdges_eq_of_sym2_eq huv h]
  have hnd := (hS.track u v huv).nodup
  obtain ⟨i, j, hi, hj, rfl, rfl, hij⟩ := exists_getElem_of_mem_trackEdges hb
  obtain ⟨i', k, hi', hk, h, rfl, hik⟩ := exists_getElem_of_mem_trackEdges hc
  obtain ⟨j', k', hj', hk', h', h'', hjk⟩ := exists_getElem_of_mem_trackEdges hbc'
  rw [hnd.getElem_inj_iff] at h h' h''
  omega

/-- Let `H` be a subdivision of `J`. If `H` has a triangle, then there are three pairwise adjacent
vertices `u, v, w` of `J` whose three tracks have length one. -/
theorem IsSubdivisionWith.exists_of_triangle (hS : IsSubdivisionWith J H ι T) {a b c : W}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hac : H.Adj a c) :
    ∃ u v w, J.Adj u v ∧ J.Adj v w ∧ J.Adj w u ∧ (T u v).length = 2 ∧ (T v w).length = 2 ∧
      (T w u).length = 2 := by
  obtain ⟨u, rfl⟩ := hS.mem_range_of_triangle hab hac hbc
  obtain ⟨v, rfl⟩ := hS.mem_range_of_triangle hab.symm hbc hac
  obtain ⟨w, rfl⟩ := hS.mem_range_of_triangle hac.symm hbc.symm hab
  exact ⟨u, v, w, hS.adj_of_adj_branchVertices hab, hS.adj_of_adj_branchVertices hbc,
    hS.adj_of_adj_branchVertices hac.symm, hS.length_track_eq_two_of_adj hab,
    hS.length_track_eq_two_of_adj hbc, hS.length_track_eq_two_of_adj hac.symm⟩

end PaperLib.PerfectGraph
