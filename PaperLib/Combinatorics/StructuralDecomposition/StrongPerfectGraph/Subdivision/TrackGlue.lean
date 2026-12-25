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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# Gluing tracks and adding vertices at their ends

If `P` is a track from `a` to `r` and `Q` a track from `r` to `b`, and they meet only at `r`, then
`P` followed by `Q` without its first vertex is a track from `a` to `b`. Tracks need not be induced,
so no condition on edges between `P` and `Q` is needed. With a track of one edge as one of the two
pieces this adds a new vertex at an end of a track. The file also gives the edges of the longer
track.

## Main results

* `IsTrackFrom.append_tail`: two tracks meeting only at a common end form a track
* `IsTrackFrom.trackEdges_append_tail`: the edges of this track
* `IsTrackFrom.exists_join`: its length, edges and vertices
* `IsTrackFrom.concat`, `IsTrackFrom.cons`, `IsTrackFrom.cons_concat`: a new vertex at the last end,
  at the first end, or at both ends of a track

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-- If `P` is a track from `a` to `r`, `Q` is a track from `r` to `b`, and `P` and `Q` share only
`r`, then `P ++ Q.tail` is a track from `a` to `b`. -/
theorem IsTrackFrom.append_tail {P Q : List W} {a r b : W} (hP : IsTrackFrom H P a r)
    (hQ : IsTrackFrom H Q r b) (hcommon : ∀ z ∈ P, z ∈ Q → z = r) :
    IsTrackFrom H (P ++ Q.tail) a b := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hQ.head?_eq
  obtain ⟨hrt, hnd⟩ := List.nodup_cons.mp hQ.nodup
  obtain ⟨hr, hch⟩ := List.isChain_cons.mp hQ.isTrackList.isChain
  refine ⟨isTrackList_iff_isChain.mpr ⟨by simp [hP.ne_nil], ?_, ?_⟩, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hP.nodup, hnd, ?_⟩
    rintro x hx _ hy rfl
    exact hrt (hcommon x hx (List.mem_cons_of_mem r hy) ▸ hy)
  · refine List.isChain_append.mpr ⟨hP.isTrackList.isChain, hch, fun x hx y hy => ?_⟩
    rw [Option.mem_def, hP.getLast?_eq] at hx
    exact Option.some_injective _ hx ▸ hr y hy
  · rw [List.head?_append, hP.head?_eq, Option.some_or]
  · rw [List.tail_cons, List.getLast?_append, hP.getLast?_eq, Option.or_some, ← List.getLast?_cons,
      hQ.getLast?_eq]

/-- If `P` is a track from `a` to `r` and `Q` is a track from `r` to `b`, then the edges of
`P ++ Q.tail` are the edges of `P` and the edges of `Q`. -/
theorem IsTrackFrom.trackEdges_append_tail {P Q : List W} {a r b : W} (hP : IsTrackFrom H P a r)
    (hQ : IsTrackFrom H Q r b) : trackEdges (P ++ Q.tail) = trackEdges P ∪ trackEdges Q := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hP.getLast?_eq
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hQ.head?_eq
  rw [List.tail_cons, List.append_assoc, List.singleton_append, trackEdges_append_cons]

/-- A track from `a` to `r` and a track from `r` to `b` that share only `r` form a track from `a` to
`b`. This gives its length, its edges and its vertices. -/
theorem IsTrackFrom.exists_join {P Q : List W} {a r b : W} (hP : IsTrackFrom H P a r)
    (hQ : IsTrackFrom H Q r b) (hcommon : ∀ w ∈ P, w ∈ Q → w = r) :
    ∃ q : List W, IsTrackFrom H q a b ∧ pathLength q = pathLength P + pathLength Q ∧
      trackEdges q = trackEdges P ∪ trackEdges Q ∧ ∀ w, w ∈ q ↔ w ∈ P ∨ w ∈ Q := by
  refine ⟨_, hP.append_tail hQ hcommon, ?_, hP.trackEdges_append_tail hQ, fun w => ?_⟩
  · have := List.length_pos_of_ne_nil hP.ne_nil
    simp only [pathLength, List.length_append, List.length_tail]
    omega
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hQ.head?_eq
    have := List.mem_of_getLast? hP.getLast?_eq
    simp only [List.mem_append, List.tail_cons, List.mem_cons]
    exact ⟨Or.imp_right Or.inr, Or.rec Or.inl (Or.imp_left fun h => h ▸ this)⟩

/-- Adding a new vertex adjacent to the last vertex of a track gives a longer track. -/
theorem IsTrackFrom.concat {q : List W} {a b x : W}
    (hq : IsTrackFrom H q a b) (hadj : H.Adj b x) (hx : x ∉ q) :
    IsTrackFrom H (q ++ [x]) a x :=
  hq.append_tail (isTrackFrom_pair hadj) fun z hz hzb =>
    (by simpa using hzb : z = b ∨ z = x).resolve_right fun h => hx (h ▸ hz)

/-- Adding a new vertex adjacent to the first vertex of a track gives a longer track. -/
theorem IsTrackFrom.cons {q : List W} {a b x : W}
    (hq : IsTrackFrom H q a b) (hadj : H.Adj x a) (hx : x ∉ q) :
    IsTrackFrom H (x :: q) x b := by
  have h := (isTrackFrom_pair hadj).append_tail hq fun z hz hzq =>
    (by simpa using hz : z = x ∨ z = a).resolve_left fun h => hx (h ▸ hzq)
  rwa [List.cons_append, List.singleton_append, List.cons_head?_tail hq.head?_eq] at h

/-- Adding a new vertex at each end of a track gives a longer track. -/
theorem IsTrackFrom.cons_concat {q : List W} {a b u v : W} (hq : IsTrackFrom H q a b)
    (hu : H.Adj u a) (hv : H.Adj b v) (hun : u ∉ q) (hvn : v ∉ q) (huv : u ≠ v) :
    IsTrackFrom H (u :: (q ++ [v])) u v :=
  (hq.concat hv hvn).cons hu (by simp [hun, huv])

end PaperLib.PerfectGraph
