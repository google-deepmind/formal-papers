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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Expanding the edges of a track

Suppose that a branch map `ι` and tracks `T` place a subdivision of `J` inside `H`, as in
`SubdivWitness`. Replacing each edge `uv` of a track of `J` by the track `T u v` gives a track of
`H` between the images of the ends. This file proves this, and shows that two tracks of `J` with
common ends that otherwise do not meet still do not meet after expansion, as long as one of them
does not use the edge joining the two ends.

## Main definitions

* `expandTracks`: replacing edges by tracks

## Main results

* `SubdivWitness.isTrackFrom_expandTracks`: the expansion of a track is a track
* `SubdivWitness.expandTracks_reverse`: the expansion of a reversed walk
* `SubdivWitness.mem_expandTracks`, `SubdivWitness.map_mem_expandTracks`: the vertices of the
  expansion
* `SubdivWitness.mem_trackEdges_expandTracks`: the edges of the expansion
* `SubdivWitness.expandTracks_meet_only_ends`: expanded tracks meet only at their ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- Replace each edge `xy` of a list of vertices of `J` by the track `T x y`, and join the results
at their common ends. -/
@[expose] def expandTracks (ι : U → W) (T : U → U → List W) : List U → List W
  | [] => []
  | [x] => [ι x]
  | x :: y :: rest => (T x y).dropLast ++ expandTracks ι T (y :: rest)

/-- The expansion of a walk of `J` starts at the image of its first vertex. -/
private theorem expandTracks_head? (hS : SubdivWitness J H ι T) {x : U} {t : List U}
    (hch : List.IsChain J.Adj (x :: t)) : (expandTracks ι T (x :: t)).head? = some (ι x) := by
  cases t with
  | nil => rfl
  | cons y rest =>
    obtain ⟨c, l, hl, -⟩ :=
      (hS.track x y hch.rel).exists_eq_cons_cons (hS.inj.ne hch.rel.ne)
    simp [expandTracks, hl]

private theorem expandTracks_ne_nil (ι : U → W) (T : U → U → List W) :
    ∀ {p : List U}, p ≠ [] → expandTracks ι T p ≠ []
  | [], h => absurd rfl h
  | [_], _ => List.cons_ne_nil _ _
  | _ :: y :: rest, _ =>
    List.append_ne_nil_of_right_ne_nil _ (expandTracks_ne_nil ι T (List.cons_ne_nil y rest))

/-- A vertex `z` of a list of vertices of `J` cuts its expansion into the expansions of the two
parts of the list. -/
private theorem expandTracks_append_cons (ι : U → W) (T : U → U → List W) (l t : List U) (z : U) :
    expandTracks ι T (l ++ z :: t) =
      (expandTracks ι T (l ++ [z])).dropLast ++ expandTracks ι T (z :: t) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp [expandTracks]
    | cons y l =>
      have hne := expandTracks_ne_nil ι T (List.cons_ne_nil y (l ++ [z]))
      simp only [List.cons_append, expandTracks] at ih ⊢
      rw [ih, List.dropLast_append_of_ne_nil hne, List.append_assoc]

/-- Expanding `x :: y :: rest` gives the full track `T x y` followed by the expansion of `y :: rest`
without its first vertex. -/
private theorem expandTracks_cons_cons_full (hS : SubdivWitness J H ι T) (x y : U) (rest : List U)
    (hxy : J.Adj x y) (hch : List.IsChain J.Adj (y :: rest)) :
    expandTracks ι T (x :: y :: rest) = T x y ++ (expandTracks ι T (y :: rest)).tail := by
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp (expandTracks_head? hS hch)
  rw [expandTracks, ht, List.tail_cons, ← List.singleton_append, ← List.append_assoc,
    List.dropLast_append_getLast? _ (hS.track x y hxy).getLast?_eq]

/-- Expanding the edge `ab` gives the track `T a b`. -/
theorem SubdivWitness.expandTracks_pair (hS : SubdivWitness J H ι T) {a b : U} (hab : J.Adj a b) :
    expandTracks ι T [a, b] = T a b := by
  simpa [expandTracks] using expandTracks_cons_cons_full hS a b [] hab (List.isChain_singleton b)

/-- Reversing a walk of `J` reverses its expansion. -/
theorem SubdivWitness.expandTracks_reverse (hS : SubdivWitness J H ι T) {p : List U}
    (hch : List.IsChain J.Adj p) :
    expandTracks ι T p.reverse = (expandTracks ι T p).reverse := by
  induction p with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y rest =>
      have hyx := expandTracks_cons_cons_full hS y x [] hch.rel.symm (List.isChain_singleton x)
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        expandTracks_append_cons, ← List.reverse_cons, ih hch.tail, hyx, hS.rev x y hch.rel,
        expandTracks_cons_cons_full hS x y rest hch.rel hch.tail, List.reverse_append,
        List.dropLast_reverse]
      simp [expandTracks]

/-- The image of a vertex of a walk of `J` is on the expansion. -/
theorem SubdivWitness.map_mem_expandTracks (hS : SubdivWitness J H ι T) {p : List U}
    (hch : List.IsChain J.Adj p) {x : U} (hx : x ∈ p) : ι x ∈ expandTracks ι T p := by
  obtain ⟨l, t, rfl⟩ := List.append_of_mem hx
  rw [expandTracks_append_cons]
  exact List.mem_append_right _ (List.mem_of_mem_head? (expandTracks_head? hS hch.right_of_append))

/-- Every vertex of the expansion is the image of a vertex of the track, or an internal vertex of
the track `T x y` of one of its edges `xy`. -/
theorem SubdivWitness.mem_expandTracks (hS : SubdivWitness J H ι T) {p : List U}
    (hch : List.IsChain J.Adj p) {w : W} (hw : w ∈ expandTracks ι T p) :
    (∃ x ∈ p, w = ι x) ∨
      ∃ x y : U, s(x, y) ∈ trackEdges p ∧ J.Adj x y ∧ w ∈ interior (T x y) := by
  induction p with
  | nil => simp [expandTracks] at hw
  | cons x t ih =>
    cases t with
    | nil => exact Or.inl ⟨x, by simp, by simpa [expandTracks] using hw⟩
    | cons y rest =>
      rw [trackEdges_cons_cons]
      rcases List.mem_append.mp hw with hw | hw
      · rcases (hS.track x y hch.rel).eq_or_eq_or_mem_interior
          (List.dropLast_subset _ hw) with h | h | h
        · exact Or.inl ⟨x, by simp, h⟩
        · exact Or.inl ⟨y, by simp, h⟩
        · exact Or.inr ⟨x, y, Or.inl rfl, hch.rel, h⟩
      · exact (ih hch.tail hw).imp (fun ⟨z, hz, h⟩ => ⟨z, List.mem_cons_of_mem x hz, h⟩)
          fun ⟨z, z', he, h⟩ => ⟨z, z', Or.inr he, h⟩

/-- Expanding a track of `J` from `a` to `b` gives a track of `H` from `ι a` to `ι b`. -/
theorem SubdivWitness.isTrackFrom_expandTracks (hS : SubdivWitness J H ι T) {p : List U} {a b : U}
    (hp : IsTrackFrom J p a b) : IsTrackFrom H (expandTracks ι T p) (ι a) (ι b) := by
  induction p generalizing a with
  | nil => exact absurd rfl hp.ne_nil
  | cons x t ih =>
    obtain rfl : x = a := by simpa using hp.head?_eq
    cases t with
    | nil =>
      obtain rfl : x = b := by simpa using hp.getLast?_eq
      exact ⟨isTrackList_iff_isChain.mpr (by simp [expandTracks]), rfl, rfl⟩
    | cons y rest =>
      have hch := hp.isTrackList.isChain
      have hx : x ∉ y :: rest := (List.nodup_cons.mp hp.nodup).1
      rw [expandTracks_cons_cons_full hS x y rest hch.rel hch.tail]
      refine (hS.track x y hch.rel).append_tail (ih hp.tail) fun z hz hz' => ?_
      rcases hS.mem_expandTracks hch.tail hz' with ⟨u, hu, rfl⟩ | ⟨u, v, he, huv, hint⟩
      · exact congrArg ι ((hS.eq_or_eq_of_mem hch.rel hz).resolve_left fun h => hx (h ▸ hu))
      · refine absurd hz (hS.disj u v x y huv hch.rel (fun h => hx ?_) z hint)
        exact ends_mem_of_mem_trackEdges he (h ▸ Sym2.mem_mk_left x y)

/-- The edges of the expansion of a walk of `J` are the edges of the tracks `T x y` for the edges
`xy` of the walk. -/
theorem SubdivWitness.mem_trackEdges_expandTracks (hS : SubdivWitness J H ι T) {p : List U}
    (hch : List.IsChain J.Adj p) {e : Sym2 W} : e ∈ trackEdges (expandTracks ι T p) ↔
      ∃ x y, s(x, y) ∈ trackEdges p ∧ J.Adj x y ∧ e ∈ trackEdges (T x y) := by
  induction p with
  | nil => simp [expandTracks, trackEdges]
  | cons x t ih =>
    cases t with
    | nil => simp [expandTracks, trackEdges_singleton]
    | cons y rest =>
      obtain ⟨r, hr⟩ := List.head?_eq_some_iff.mp (expandTracks_head? hS hch.tail)
      rw [expandTracks, hr, trackEdges_append_cons, ← hr,
        List.dropLast_append_getLast? _ (hS.track x y hch.rel).getLast?_eq, Set.mem_union,
        ih hch.tail, trackEdges_cons_cons]
      constructor
      · rintro (he | ⟨u, v, huv, h⟩)
        exacts [⟨x, y, Or.inl rfl, hch.rel, he⟩, ⟨u, v, Or.inr huv, h⟩]
      · rintro ⟨u, v, huv | huv, h, he⟩
        exacts [Or.inl (hS.trackEdges_eq_of_sym2_eq h huv ▸ he), Or.inr ⟨u, v, huv, h, he⟩]

/-- Let two tracks of `J` from `a` to `b` meet only at `a` and `b`. Their expansions meet only at
`ι a` and `ι b`, unless both tracks are the edge `ab`. -/
theorem SubdivWitness.expandTracks_meet_only_ends (hS : SubdivWitness J H ι T) {p q : List U}
    {a b : U} (hp : IsTrackFrom J p a b) (hq : IsTrackFrom J q a b)
    (hmeet : ∀ z ∈ p, z ∈ q → z = a ∨ z = b)
    (havoid : s(a, b) ∉ trackEdges p ∨ s(a, b) ∉ trackEdges q) :
    ∀ w ∈ expandTracks ι T p, w ∈ expandTracks ι T q → w = ι a ∨ w = ι b := by
  intro w hwp hwq
  rcases hS.mem_expandTracks hp.isTrackList.isChain hwp with
      ⟨x, hxp, hwx⟩ | ⟨x, y, hxyp, hxy, hwint⟩ <;>
    rcases hS.mem_expandTracks hq.isTrackList.isChain hwq with
      ⟨x', hxq, hwx'⟩ | ⟨x', y', hxyq, hxy', hwint'⟩
  · obtain rfl : x = x' := hS.inj (hwx.symm.trans hwx')
    exact hwx ▸ (hmeet x hxp hxq).imp (congrArg ι) (congrArg ι)
  · exact absurd ⟨x, hwx.symm⟩ (hS.new x' y' hxy' w hwint')
  · exact absurd ⟨x', hwx'.symm⟩ (hS.new x y hxy w hwint)
  · -- both tracks use the edge `xy`, so this edge is `ab`
    have he : s(x, y) = s(x', y') := by
      by_contra hne
      exact hS.disj x y x' y' hxy hxy' hne w hwint (interior_subset hwint')
    rw [← he] at hxyq
    have hends : ∀ z ∈ s(x, y), z ∈ s(a, b) := fun z hz => Sym2.mem_iff.mpr
      (hmeet z (ends_mem_of_mem_trackEdges hxyp hz) (ends_mem_of_mem_trackEdges hxyq hz))
    have hab : s(a, b) = s(x, y) := (Sym2.mem_and_mem_iff hxy.ne).mp
      ⟨hends x (Sym2.mem_mk_left x y), hends y (Sym2.mem_mk_right x y)⟩
    exact absurd havoid (not_or.mpr ⟨not_not.mpr (hab ▸ hxyp), not_not.mpr (hab ▸ hxyq)⟩)

/-- The expansion of a track of `J` has at least as many vertices as the track. -/
theorem SubdivWitness.length_le_expandTracks (hS : SubdivWitness J H ι T) {p : List U}
    (hch : List.IsChain J.Adj p) : p.length ≤ (expandTracks ι T p).length := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    cases t with
    | nil => exact le_rfl
    | cons b rest =>
      have h := hS.two_le_track_length hch.rel
      have h' := ih hch.tail
      rw [expandTracks, List.length_append, List.length_dropLast]
      simp only [List.length_cons] at h' ⊢
      omega

end PaperLib.PerfectGraph
