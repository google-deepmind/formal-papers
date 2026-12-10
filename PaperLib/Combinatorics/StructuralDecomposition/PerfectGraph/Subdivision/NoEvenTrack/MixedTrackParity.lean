/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.MinimalWindow
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# A forbidden track outside a window

When the window ends `c₁, c₂` lie on different sides of the bipartition, this file rules out a track
that avoids the window edges, has its first edge in `X` and its second edge outside `X` at `c₁`, and
ends at `c₂` with an edge in `X`. Such a track would be even, of length at least four, with only its
end edges in `X`.

## Main results

* `no_first_second_last_track`: no track leaves and enters the window ends as forbidden

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- The two edges on either side of an internal track vertex have only that vertex in common. -/
private theorem second_vertex_of_incident_edges {H : SimpleGraph W} {q : List W}
    (hq : IsTrackList H q) (hlen : 3 ≤ q.length) {c : W}
    (hfirst : c ∈ s(q[0], q[1])) (hsecond : c ∈ s(q[1], q[2])) : q[1] = c := by
  classical
  rcases Sym2.mem_iff.mp hfirst with h | h
  · rcases Sym2.mem_iff.mp hsecond with h' | h'
    · exact h'.symm
    · have heq := hq.2.1.getElem_inj_iff.mp (h.symm.trans h')
      omega
  · exact h.symm

omit [DecidableEq W] [Fintype W] in
/-- This is the edge bookkeeping for a track outside `C` between its two ends. -/
private theorem clean_outside_track {H : SimpleGraph W} {X : Set (Sym2 W)} {C q : List W}
    {c₁ c₂ : W} (hq : IsTrackFrom H q c₁ c₂) (hlen : 2 ≤ q.length)
    (houtside : X \ trackEdges C ⊆ incidentEdges H c₁ ∪ incidentEdges H c₂)
    (havoid : Disjoint (trackEdges q) (trackEdges C)) :
    ∀ e ∈ trackEdges q, e ≠ s(q[0], q[1]) →
      e ≠ s(q[q.length - 2], q[q.length - 1]) → e ∉ X := by
  intro e he hfirst hlast heX
  have heC : e ∉ trackEdges C := fun h => Set.disjoint_left.mp havoid he h
  rcases houtside ⟨heX, heC⟩ with h | h
  · apply hfirst
    exact head_edge_unique hq.1 hlen he (by rw [track_head hq]; exact h.2)
  · apply hlast
    have hc₂ : q[q.length - 1]'(by omega) = c₂ := by
      have hlast := hq.2.2
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some_injective _ hlast
    have heq := last_edge_unique hq.1 hlen he (by rw [hc₂]; exact h.2)
    rw [getElem_eq_of_index_eq q (by omega : q.length - 2 + 1 = q.length - 1)] at heq
    exact heq

omit [DecidableEq W] [Fintype W] in
/-- A track outside `C` between same-side ends with both end edges in `X` has length two. -/
private theorem same_biparity_track_short {H : SimpleGraph W} {X : Set (Sym2 W)}
    {C q : List W} {c₁ c₂ : W} (hnotrack : NoEvenTrackBetweenEdges H X)
    (hsame : SameBiparity H c₁ c₂) (hq : IsTrackFrom H q c₁ c₂)
    (hlen : 2 ≤ q.length)
    (hfirst : s(q[0], q[1]) ∈ X)
    (hlast : s(q[q.length - 2], q[q.length - 1]) ∈ X)
    (houtside : X \ trackEdges C ⊆ incidentEdges H c₁ ∪ incidentEdges H c₂)
    (havoid : Disjoint (trackEdges q) (trackEdges C)) : q.length = 3 := by
  have heven := hsame q hq
  have hclean := clean_outside_track hq hlen houtside havoid
  have hsmall : q.length < 5 := by
    by_contra h
    exact hnotrack ⟨q, by omega, hq.1, heven, hfirst, hlast, hclean⟩
  rw [trackLength, Nat.even_iff] at heven
  omega

omit [DecidableEq W] [Fintype W] in
/-- Let `c₁, c₂` lie on different sides of the bipartition, and suppose every edge of `X` outside
`C` is at `c₁` or `c₂`. Then no track avoiding the edges of `C` has its first edge in `X` at `c₁`,
its second edge at `c₁` outside `X`, and its last edge in `X` ending at `c₂`. Such a track would be
an even track between edges of `X`. -/
theorem no_first_second_last_track [Finite W] {H : SimpleGraph W} {X : Set (Sym2 W)}
    {C : List W} {c₁ c₂ : W} (hnotrack : NoEvenTrackBetweenEdges H X)
    (hdiff : DifferentBiparity H c₁ c₂)
    (houtside : X \ trackEdges C ⊆ incidentEdges H c₁ ∪ incidentEdges H c₂)
    {q : List W} (hlen : 3 ≤ q.length) (hq : IsTrackList H q)
    (havoid : Disjoint (trackEdges q) (trackEdges C))
    (hfirst : s(q[0], q[1]) ∈ markedEdgesOffTrack H X C c₁)
    (hsecond : s(q[1], q[2]) ∈ unmarkedEdgesOffTrack H X C c₁)
    (hlast : q.getLast? = some c₂)
    (hend : s(q[q.length - 2], q[q.length - 1]) ∈ markedEdgesOffTrack H X C c₂) : False := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨⟨⟨-, hfirst_mem⟩, hfirst_X⟩, -⟩ := hfirst
  obtain ⟨⟨⟨-, hsecond_mem⟩, hsecond_nX⟩, -⟩ := hsecond
  obtain ⟨⟨-, hend_X⟩, -⟩ := hend
  have hc₁ : q[1]'(by omega) = c₁ :=
    second_vertex_of_incident_edges hq hlen hfirst_mem hsecond_mem
  have hc₂ : q[q.length - 1]'(by omega) = c₂ := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some_injective _ hlast
  have htail : IsTrackFrom H (trackSlice q 1 (q.length - 1)) c₁ c₂ := by
    have h := isTrackFrom_trackSlice hq (by omega : q.length - 1 < q.length)
      (by omega : 1 ≤ q.length - 1)
    rwa [hc₁, hc₂] at h
  have hodd := hdiff _ htail
  rw [trackLength, length_trackSlice q (by omega : q.length - 1 < q.length)
    (by omega : 1 ≤ q.length - 1), Nat.odd_iff] at hodd
  have heven : Even (trackLength q) := by
    rw [trackLength, Nat.even_iff]
    omega
  have hne3 : q.length ≠ 3 := by
    intro h3
    have hlastedge : s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) =
        s(q[1]'(by omega), q[2]'(by omega)) := by
      rw [getElem_eq_of_index_eq q (by omega : q.length - 2 = 1),
        getElem_eq_of_index_eq q (by omega : q.length - 1 = 2)]
    exact hsecond_nX (hlastedge ▸ hend_X)
  have hlong : 5 ≤ q.length := by omega
  apply hnotrack
  refine ⟨q, hlong, hq, heven, hfirst_X, hend_X, ?_⟩
  intro e he hnefirst hnelast heX
  have heC : e ∉ trackEdges C := fun h => Set.disjoint_left.mp havoid he h
  rcases houtside ⟨heX, heC⟩ with h | h
  · obtain ⟨k, hk, rfl⟩ := he
    have hmem : q[1]'(by omega) ∈ s(q[k]'(by omega), q[k + 1]'hk) := by
      rw [hc₁]
      exact h.2
    rcases Sym2.mem_iff.mp hmem with hmem | hmem
    · have hidx := hq.2.1.getElem_inj_iff.mp hmem
      have hk1 : k = 1 := by omega
      subst k
      exact hsecond_nX heX
    · have hidx := hq.2.1.getElem_inj_iff.mp hmem
      have hk0 : k = 0 := by omega
      subst k
      exact hnefirst rfl
  · apply hnelast
    have heq := last_edge_unique hq (by omega) he (by rw [hc₂]; exact h.2)
    rw [getElem_eq_of_index_eq q (by omega : q.length - 2 + 1 = q.length - 1)] at heq
    exact heq

end PaperLib.PerfectGraph
