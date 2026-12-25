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
import Mathlib.Tactic.TypeStar

/-!
# The tracks of a subdivision

Suppose that a branch map `ι` and tracks `T` place a subdivision of `J` inside `H`, as in
`SubdivWitness`. Each edge `uv` of `J` then has a track `T u v` of `H` from `ι u` to `ι v`, and the
tracks of two different edges meet only in their ends. This file proves these facts and what follows
from them about the vertices and edges on the tracks.

## Main results

* `SubdivWitness.eq_or_eq_of_mem`: the image of a vertex is on the tracks of its edges only
* `SubdivWitness.eq_end_of_mem_two_tracks`: two different tracks can only meet in the image of a
  common end
* `SubdivWitness.same_original_edge_of_two_common`, `SubdivWitness.trackEdges_disjoint`: the tracks
  of two different edges have at most one common vertex and no common edge
* `IsSubdivisionWith.edge_at_embedded_vertex`: every edge at `ι u` lies on a track that starts at
  `ι u`
* `IsSubdivisionWith.mem_trackEdges_of_mem_interior`: every edge at an internal vertex of a track
  lies on this track
* `SubdivWitness.map`: a subdivision inside `H` is one inside every graph that contains `H`
* `SubdivWitness.isSubdivisionWith`: when the branch-vertices and the tracks contain all of `H`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- Each track of a subdivision has at least two vertices. -/
theorem SubdivWitness.two_le_track_length (hS : SubdivWitness J H ι T) {u v : U} (huv : J.Adj u v) :
    2 ≤ (T u v).length := by
  have h := hS.len u v huv
  rw [pathLength] at h
  omega

/-- If the image of a vertex `w` of `J` lies on the track `T u v`, then `w` is `u` or `v`. -/
theorem SubdivWitness.eq_or_eq_of_mem (hS : SubdivWitness J H ι T) {u v w : U} (huv : J.Adj u v)
    (hw : ι w ∈ T u v) : w = u ∨ w = v :=
  ((hS.track u v huv).eq_or_eq_of_notMem_interior hw fun h => hS.new u v huv _ h ⟨w, rfl⟩).imp
    (fun h => hS.inj h) fun h => hS.inj h

/-- The tracks `T u v` and `T u' v'` have the same vertices when `uv` and `u'v'` are the same edge
of `J`. -/
theorem SubdivWitness.mem_track_of_sym2_eq (hS : SubdivWitness J H ι T) {u v u' v' : U}
    (huv : J.Adj u v) (h : s(u, v) = s(u', v')) {w : W} (hw : w ∈ T u v) : w ∈ T u' v' := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hw
  · rw [hS.rev _ _ huv]
    exact List.mem_reverse.mpr hw

/-- The tracks `T u v` and `T u' v'` have the same edges when `uv` and `u'v'` are the same edge of
`J`. -/
theorem SubdivWitness.trackEdges_eq_of_sym2_eq (hS : SubdivWitness J H ι T) {u v u' v' : U}
    (huv : J.Adj u v) (h : s(u, v) = s(u', v')) : trackEdges (T u' v') = trackEdges (T u v) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [hS.rev _ _ huv, trackEdges_reverse]

/-- Two different tracks can only meet in the image of a common end. -/
theorem SubdivWitness.eq_end_of_mem_two_tracks (hS : SubdivWitness J H ι T) {u v p q : U}
    (huv : J.Adj u v) (hpq : J.Adj p q) (hne : s(u, v) ≠ s(p, q)) {z : W} (hz : z ∈ T u v)
    (hz' : z ∈ T p q) : ∃ r, z = ι r ∧ (r = u ∨ r = v) ∧ (r = p ∨ r = q) := by
  have hint : z ∉ interior (T u v) := fun h => hS.disj u v p q huv hpq hne z h hz'
  obtain ⟨r, hr, rfl⟩ : ∃ r, (r = u ∨ r = v) ∧ z = ι r := by
    rcases (hS.track u v huv).eq_or_eq_of_notMem_interior hz hint with h | h
    exacts [⟨u, Or.inl rfl, h⟩, ⟨v, Or.inr rfl, h⟩]
  exact ⟨r, rfl, hr, hS.eq_or_eq_of_mem hpq hz'⟩

/-- Two subdividing tracks with two common vertices belong to the same edge of `J`. -/
theorem SubdivWitness.same_original_edge_of_two_common (hS : SubdivWitness J H ι T) {a b c d : U}
    (hab : J.Adj a b) (hcd : J.Adj c d) {x y : W} (hxy : x ≠ y) (hxab : x ∈ T a b)
    (hyab : y ∈ T a b) (hxcd : x ∈ T c d) (hycd : y ∈ T c d) : s(a, b) = s(c, d) := by
  by_contra hne
  obtain ⟨u, rfl, hu, hu'⟩ := hS.eq_end_of_mem_two_tracks hab hcd hne hxab hxcd
  obtain ⟨v, rfl, hv, hv'⟩ := hS.eq_end_of_mem_two_tracks hab hcd hne hyab hycd
  have huv : u ≠ v := fun h => hxy (congrArg ι h)
  simp only [← Sym2.mem_iff] at hu hu' hv hv'
  exact hne (((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩).trans
    ((Sym2.mem_and_mem_iff huv).mp ⟨hu', hv'⟩).symm)

/-- If the tracks that a subdivision attaches to two edges of `J` have a common edge, then the two
edges of `J` are equal. The reason is that the ends of the common edge lie on both tracks. -/
theorem SubdivWitness.trackEdges_disjoint (hS : SubdivWitness J H ι T)
    (u v u' v' : U) (huv : J.Adj u v) (hu'v' : J.Adj u' v')
    (f : Sym2 W) (hf1 : f ∈ trackEdges (T u v)) (hf2 : f ∈ trackEdges (T u' v')) :
    s(u, v) = s(u', v') := by
  induction f using Sym2.ind with
  | _ x y =>
    have hxy : H.Adj x y := (hS.track u v huv).isTrackList.trackEdges_subset_edgeSet hf1
    obtain ⟨hx, hy⟩ := mem_of_mem_trackEdges hf1
    obtain ⟨hx', hy'⟩ := mem_of_mem_trackEdges hf2
    exact hS.same_original_edge_of_two_common huv hu'v' hxy.ne hx hy hx' hy'

/-- Every edge of a subdivision at the image `ι x` of a vertex `x` lies on the track of an edge of
`J` at `x`. -/
theorem IsSubdivisionWith.edge_at_embedded_vertex (hS : IsSubdivisionWith J H ι T) {x : U}
    {e : Sym2 W} (he : e ∈ H.edgeSet) (hxe : ι x ∈ e) :
    ∃ y : U, J.Adj x y ∧ e ∈ trackEdges (T x y) := by
  obtain ⟨p, q, hpq, heT⟩ := hS.mem_edgeSet_iff.mp he
  rcases hS.eq_or_eq_of_mem hpq (ends_mem_of_mem_trackEdges heT hxe) with rfl | rfl
  · exact ⟨q, hpq, heT⟩
  · exact ⟨p, hpq.symm, by rwa [hS.rev p x hpq, trackEdges_reverse]⟩

/-- Every edge of a subdivision at an internal vertex of the track `T u v` lies on this track. -/
theorem IsSubdivisionWith.mem_trackEdges_of_mem_interior (hS : IsSubdivisionWith J H ι T) {u v : U}
    (huv : J.Adj u v) {w : W} (hw : w ∈ interior (T u v)) {e : Sym2 W} (he : e ∈ H.edgeSet)
    (hwe : w ∈ e) : e ∈ trackEdges (T u v) := by
  obtain ⟨u', v', hu'v', h⟩ := hS.mem_edgeSet_iff.mp he
  have hsame : s(u', v') = s(u, v) := by_contra fun hne =>
    hS.disj u v u' v' huv hu'v' (Ne.symm hne) w hw (ends_mem_of_mem_trackEdges h hwe)
  exact (hS.toSubdivWitness.trackEdges_eq_of_sym2_eq hu'v' hsame).ge h

/-- A subdivision of a finite graph is finite, since every vertex is a branch-vertex or lies on one
of the finitely many tracks. -/
theorem IsSubdivisionWith.finite [Finite U] (hS : IsSubdivisionWith J H ι T) : Finite W := by
  refine Set.finite_univ_iff.mp (((Set.finite_range ι).union (Set.finite_iUnion fun u =>
    Set.finite_iUnion fun v => (T u v).finite_toSet)).subset fun x _ => ?_)
  rcases hS.cover x with ⟨u, rfl⟩ | ⟨u, v, -, hx⟩
  · exact Or.inl ⟨u, rfl⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
      ⟨v, List.tail_subset _ (List.dropLast_subset _ hx)⟩⟩)

/-- An injective map from `H` to `D` that keeps adjacency sends a subdivision of `J` inside `H` to
one inside `D`. -/
theorem SubdivWitness.map {Z : Type*} {D : SimpleGraph Z} (hS : SubdivWitness J H ι T) {f : W → Z}
    (hinj : Function.Injective f) (hf : ∀ x y, H.Adj x y → D.Adj (f x) (f y)) :
    SubdivWitness J D (f ∘ ι) (fun u v => (T u v).map f) where
  inj := hinj.comp hS.inj
  track u v huv := (hS.track u v huv).map hinj hf
  len u v huv := by simpa only [pathLength, List.length_map] using hS.len u v huv
  rev u v huv := by rw [hS.rev u v huv, List.map_reverse]
  disj u v u' v' huv huv' hne w hw := by
    rw [interior_map] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_map_of_injective hinj]
    exact hS.disj u v u' v' huv huv' hne x hx
  new u v huv w hw := by
    rw [interior_map] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact fun ⟨a, ha⟩ => hS.new u v huv x hx ⟨a, hinj ha⟩

/-- If the branch-vertices and the tracks contain all vertices and edges of `H`, then `H` is a
subdivision of `J`. -/
theorem SubdivWitness.isSubdivisionWith (hS : SubdivWitness J H ι T)
    (hcover : ∀ w, w ∈ Set.range ι ∨ ∃ u v, J.Adj u v ∧ w ∈ T u v)
    (hedges : ∀ e ∈ H.edgeSet, ∃ u v, J.Adj u v ∧ e ∈ trackEdges (T u v)) :
    IsSubdivisionWith J H ι T where
  toSubdivWitness := hS
  cover w := by
    rcases hcover w with ⟨u, rfl⟩ | ⟨u, v, huv, hw⟩
    · exact Or.inl ⟨u, rfl⟩
    · rcases (hS.track u v huv).eq_or_eq_or_mem_interior hw with rfl | rfl | hw
      exacts [Or.inl ⟨u, rfl⟩, Or.inl ⟨v, rfl⟩, Or.inr ⟨u, v, huv, hw⟩]
  edges := by
    ext e
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨hedges e, fun ⟨u, v, huv, he⟩ =>
      (hS.track u v huv).isTrackList.trackEdges_subset_edgeSet he⟩

end PaperLib.PerfectGraph
