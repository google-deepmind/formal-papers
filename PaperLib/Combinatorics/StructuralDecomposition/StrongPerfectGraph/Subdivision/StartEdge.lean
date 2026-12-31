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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar

/-!
# The first edges of the tracks of a subdivision

Let `H` be a subdivision of `J` with branch map `ι` and tracks `T`. The edges of `H` at the vertex
`ι u` are the first edges of the tracks `T u v`, one for each neighbour `v` of `u` in `J`. This file
names these edges and shows when two of them meet. So a question about the edges of `H` at its
branch-vertices becomes a question about `J` and the lengths of the tracks.

## Main definitions

* `startEdge`: the edge of `H` at `ι u` on the track `T u v`
* `StartsMeet`: the ways in which two such edges at different vertices can meet

## Main results

* `IsSubdivisionWith.exists_eq_startEdge`: the edges at `ι u` are the edges `startEdge ι T u v`
* `SubdivWitness.startEdge_injective`: different neighbours of `u` give different edges
* `SubdivWitness.eq_of_mem_startEdge`: when `ι p` is an end of `startEdge ι T u v`
* `SubdivWitness.startsMeet_of_meetEdges`: when two edges `startEdge ι T p q` and
  `startEdge ι T u v` meet
* `SubdivWitness.exists_startEdge_eq`: the far end of such an edge lies on no other track at `ι u`
* `SubdivWitness.exists_middle_of_length_two`: the two edges of a track of length two
* `SubdivWitness.exists_track_through_startEdge`: a track of `J` with two edges gives a track of `H`
  that contains both first edges
* `SubdivWitness.exists_parity`: the vertices of `J` have two colours that determine the parities of
  the lengths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
  {u v p q : U}

/-- The edge of `H` at `ι u` on the track `T u v` of a subdivision. The value is meant for adjacent
`u` and `v`, when the track has a second vertex. -/
@[expose] def startEdge (ι : U → W) (T : U → U → List W) (u v : U) : Sym2 W :=
  s(ι u, (T u v).getD 1 (ι v))

/-- The edge `startEdge ι T u v` contains `ι u`. -/
theorem mem_startEdge : ι u ∈ startEdge ι T u v := Sym2.mem_mk_left _ _

/-- The second vertex of a track of length one is the image of its last vertex. For a longer track
it is an internal vertex. -/
private theorem second_cases (hS : SubdivWitness J H ι T) (huv : J.Adj u v) :
    (pathLength (T u v) = 1 ∧ (T u v).getD 1 (ι v) = ι v) ∨
      2 ≤ pathLength (T u v) ∧ (T u v).getD 1 (ι v) ∈ interior (T u v) := by
  have h2 := hS.two_le_track_length huv
  rw [List.getD_eq_getElem _ _ h2]
  rcases h2.eq_or_lt with h | h
  · exact Or.inl ⟨by rw [pathLength, ← h], (hS.track u v huv).getElem_one_of_length_two h.symm⟩
  · exact Or.inr ⟨by rw [pathLength]; omega, getElem_mem_interior le_rfl h⟩

/-- The edge `startEdge ι T u v` is the first edge of the track `T u v`. -/
private theorem startEdge_eq_firstTrackEdge (hS : SubdivWitness J H ι T) (huv : J.Adj u v)
    (h2 : 2 ≤ (T u v).length) : startEdge ι T u v = firstTrackEdge (T u v) h2 := by
  rw [startEdge, firstTrackEdge, List.getD_eq_getElem _ _ h2,
    (hS.track u v huv).getElem_zero (by omega)]

/-- The edge `startEdge ι T u v` lies on the track `T u v`. -/
theorem SubdivWitness.startEdge_mem_trackEdges (hS : SubdivWitness J H ι T) (huv : J.Adj u v) :
    startEdge ι T u v ∈ trackEdges (T u v) :=
  startEdge_eq_firstTrackEdge hS huv (hS.two_le_track_length huv) ▸ firstTrackEdge_mem_trackEdges _

/-- The edge `startEdge ι T u v` is an edge of `H` at `ι u`. -/
theorem SubdivWitness.startEdge_mem_incidenceSet (hS : SubdivWitness J H ι T) (huv : J.Adj u v) :
    startEdge ι T u v ∈ H.incidenceSet (ι u) :=
  ⟨(hS.track u v huv).isTrackList.trackEdges_subset_edgeSet (hS.startEdge_mem_trackEdges huv),
    mem_startEdge⟩

/-- The only edge of the track `T u v` at `ι u` is `startEdge ι T u v`. -/
theorem SubdivWitness.eq_startEdge_of_mem (hS : SubdivWitness J H ι T) (huv : J.Adj u v)
    {e : Sym2 W} (he : e ∈ trackEdges (T u v)) (hu : ι u ∈ e) : e = startEdge ι T u v :=
  (hS.track u v huv).edge_eq_of_first_mem he (hS.startEdge_mem_trackEdges huv) hu mem_startEdge

/-- Every edge of `H` at `ι u` is the first edge of the track to a neighbour of `u`. -/
theorem IsSubdivisionWith.exists_eq_startEdge (hS : IsSubdivisionWith J H ι T) {e : Sym2 W}
    (he : e ∈ H.incidenceSet (ι u)) : ∃ v, J.Adj u v ∧ e = startEdge ι T u v := by
  obtain ⟨v, huv, hev⟩ := hS.edge_at_embedded_vertex he.1 he.2
  exact ⟨v, huv, hS.toSubdivWitness.eq_startEdge_of_mem huv hev he.2⟩

/-- Different neighbours of `u` give different edges at `ι u`. -/
theorem SubdivWitness.startEdge_injective (hS : SubdivWitness J H ι T) {w : U} (huv : J.Adj u v)
    (huw : J.Adj u w) (h : startEdge ι T u v = startEdge ι T u w) : v = w :=
  Sym2.congr_right.mp (hS.trackEdges_disjoint u v u w huv huw _ (hS.startEdge_mem_trackEdges huv)
    (h ▸ hS.startEdge_mem_trackEdges huw))

/-- The two tracks of an edge of `J` have the same length. -/
theorem SubdivWitness.pathLength_track_comm (hS : SubdivWitness J H ι T) (huv : J.Adj u v) :
    pathLength (T v u) = pathLength (T u v) := by
  rw [hS.rev u v huv, pathLength, pathLength, List.length_reverse]

/-- A track of length one has only one edge, and this edge joins the images of its two ends. -/
theorem SubdivWitness.startEdge_eq_of_length_one (hS : SubdivWitness J H ι T) (huv : J.Adj u v)
    (h1 : pathLength (T u v) = 1) : startEdge ι T u v = s(ι u, ι v) := by
  rcases second_cases hS huv with ⟨-, h⟩ | ⟨h, -⟩
  · rw [startEdge, h]
  · omega

/-- A track of length one gives the same edge at both ends. -/
theorem SubdivWitness.startEdge_comm (hS : SubdivWitness J H ι T) (huv : J.Adj u v)
    (h1 : pathLength (T u v) = 1) : startEdge ι T v u = startEdge ι T u v := by
  rw [hS.startEdge_eq_of_length_one huv h1, hS.startEdge_eq_of_length_one huv.symm
    ((hS.pathLength_track_comm huv).trans h1), Sym2.eq_swap]

/-- If `ι p` is an end of `startEdge ι T u v`, then `p = u`, or `p = v` and the track has length
one. -/
theorem SubdivWitness.eq_of_mem_startEdge (hS : SubdivWitness J H ι T) (huv : J.Adj u v)
    (hp : ι p ∈ startEdge ι T u v) : p = u ∨ p = v ∧ pathLength (T u v) = 1 := by
  rcases Sym2.mem_iff.mp hp with h | h
  · exact Or.inl (hS.inj h)
  rcases second_cases hS huv with ⟨h1, h'⟩ | ⟨-, h'⟩
  · exact Or.inr ⟨hS.inj (h.trans h'), h1⟩
  · exact (hS.new u v huv _ h' ⟨p, h⟩).elim

/-- For `p ≠ u`, this describes when the first edge of `T p q` meets the first edge of `T u v`.
Either one of the two tracks is a single edge that ends at the start of the other track, or both are
single edges with the same far end, or the two edges are the two halves of a track of length two. -/
@[expose] def StartsMeet (T : U → U → List W) (p q u v : U) : Prop :=
  (p = v ∧ pathLength (T u v) = 1) ∨ (q = u ∧ pathLength (T p q) = 1) ∨
    (q = v ∧ pathLength (T p q) = 1 ∧ pathLength (T u v) = 1) ∨
    (p = v ∧ q = u ∧ pathLength (T u v) = 2)

/-- If `startEdge ι T p q` meets `startEdge ι T u v` and `p ≠ u`, then `StartsMeet` holds. -/
theorem SubdivWitness.startsMeet_of_meetEdges (hS : SubdivWitness J H ι T) (huv : J.Adj u v)
    (hpq : J.Adj p q) (hpu : p ≠ u) (h : MeetEdges (startEdge ι T p q) (startEdge ι T u v)) :
    StartsMeet T p q u v := by
  obtain ⟨z, hz, hz'⟩ : ∃ z, z ∈ startEdge ι T p q ∧ z ∈ startEdge ι T u v := by
    simpa [MeetEdges, DisjointEdges] using h
  rcases Sym2.mem_iff.mp hz with rfl | hz
  · exact Or.inl ((hS.eq_of_mem_startEdge huv hz').resolve_left hpu)
  rcases Sym2.mem_iff.mp hz' with rfl | hz'
  · exact Or.inr (Or.inl (((hS.eq_of_mem_startEdge hpq
      (Sym2.mem_iff.mpr (Or.inr hz))).resolve_left hpu.symm).imp_left Eq.symm))
  rcases second_cases hS hpq with ⟨h1, hq⟩ | ⟨h2, hq⟩ <;>
    rcases second_cases hS huv with ⟨h1', hv⟩ | ⟨h2', hv⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hS.inj (hq.symm.trans (hz.symm.trans (hz'.trans hv))), h1, h1'⟩))
  · exact (hS.new u v huv _ hv ⟨q, by rw [← hq, ← hz, ← hz']⟩).elim
  · exact (hS.new p q hpq _ hq ⟨v, by rw [← hv, ← hz, ← hz']⟩).elim
  · have hmem : z ∈ interior (T u v) := hz' ▸ hv
    have hs : s(u, v) = s(p, q) := by_contra fun hne =>
      hS.disj u v p q huv hpq hne z hmem (interior_subset (hz ▸ hq))
    obtain ⟨rfl, rfl⟩ : p = v ∧ q = u := by
      rcases Sym2.eq_iff.mp hs with ⟨h, -⟩ | ⟨h, h'⟩
      exacts [(hpu h.symm).elim, ⟨h'.symm, h.symm⟩]
    have hlen := hS.pathLength_track_comm huv
    simp only [pathLength] at h2 h2' hlen
    have hz2 : z = (T q p)[1] := hz'.trans (List.getD_eq_getElem _ _ (by omega))
    have hz3 : z = (T q p)[(T q p).length - 1 - 1] := by
      rw [hz, List.getD_eq_getElem _ _ (by omega)]
      simp only [hS.rev q p huv, List.getElem_reverse]
    have := (hS.track q p huv).nodup.getElem_inj_iff.mp (hz2.symm.trans hz3)
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by rw [pathLength]; omega⟩))

/-- The two edges of a track of length two meet in its middle vertex. -/
theorem SubdivWitness.exists_middle_of_length_two (hS : SubdivWitness J H ι T) (huv : J.Adj u v)
    (h2 : pathLength (T u v) = 2) :
    ∃ m, startEdge ι T u v = s(ι u, m) ∧ startEdge ι T v u = s(ι v, m) := by
  refine ⟨(T u v).getD 1 (ι v), rfl, ?_⟩
  rw [pathLength] at h2
  rw [startEdge, hS.rev u v huv, List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
    List.getD_eq_getElem _ _ (by omega), List.getElem_reverse,
    getElem_congr_idx (by omega : (T u v).length - 1 - 1 = 1)]

/-- The edge `startEdge ι T u v` joins `ι u` to a vertex that lies on no track from `ι u` to another
branch-vertex. -/
theorem SubdivWitness.exists_startEdge_eq (hS : SubdivWitness J H ι T) (huv : J.Adj u v) :
    ∃ a, startEdge ι T u v = s(ι u, a) ∧ H.Adj (ι u) a ∧ ∀ w, J.Adj u w → w ≠ v → a ∉ T u w := by
  refine ⟨_, rfl, (hS.startEdge_mem_incidenceSet huv).1, fun w huw hwv ha => ?_⟩
  obtain ⟨r, hr, h₁, h₂⟩ := hS.eq_end_of_mem_two_tracks huw huv (hwv ∘ Sym2.congr_right.mp) ha
    (ends_mem_of_mem_trackEdges (hS.startEdge_mem_trackEdges huv) (Sym2.mem_mk_right _ _))
  obtain rfl : r = u := by
    rcases h₂ with h₂ | rfl
    exacts [h₂, h₁.resolve_right hwv.symm]
  exact (hS.startEdge_mem_incidenceSet huv).1.ne hr.symm

/-- Let `v` be adjacent to `u` and `w` in `J`. Then some track of `H` from `ι u` contains the first
edges of `T u v` and of `T v w`, and all its vertices lie on `T u v` or on the first edge of
`T v w`. -/
theorem SubdivWitness.exists_track_through_startEdge (hS : SubdivWitness J H ι T) {w : U}
    (huv : J.Adj u v) (hvw : J.Adj v w) :
    ∃ (P : List W) (z : W), IsTrackFrom H P (ι u) z ∧ startEdge ι T v w ∈ trackEdges P ∧
      startEdge ι T u v ∈ trackEdges P ∧ ∀ x ∈ P, x ∈ T u v ∨ x ∈ startEdge ι T v w := by
  have huvE := hS.startEdge_mem_trackEdges huv
  by_cases hw : w = u
  · subst hw
    refine ⟨T w v, ι v, hS.track w v huv, ?_, huvE, fun x hx => Or.inl hx⟩
    rw [← trackEdges_reverse, ← hS.rev w v huv]
    exact hS.startEdge_mem_trackEdges hvw
  obtain ⟨a, ha, hadj, hnot⟩ := hS.exists_startEdge_eq hvw
  have haT : a ∉ T u v := by
    simpa [hS.rev v u huv.symm] using hnot u huv.symm (Ne.symm hw)
  obtain ⟨P, hP, -, hE, hmem⟩ := (hS.track u v huv).exists_join (isTrackFrom_pair hadj)
    fun z hz hz' => (List.mem_pair.mp hz').resolve_right (by rintro rfl; exact haT hz)
  rw [trackEdges_pair, ← ha] at hE
  refine ⟨P, a, hP, hE ▸ Or.inr rfl, hE ▸ Or.inl huvE, fun x hx => ?_⟩
  exact ((hmem x).mp hx).imp_right fun h => ha ▸ Sym2.mem_iff.mpr (List.mem_pair.mp h)

/-- In a bipartite subdivision the vertices of `J` have two colours such that the track of an edge
has even length exactly when its two ends have the same colour. The set `c` is one of the two
classes. -/
theorem SubdivWitness.exists_parity (hS : SubdivWitness J H ι T) (hH : H.IsBipartite) :
    ∃ c : U → Prop, ∀ u v, J.Adj u v → (pathLength (T u v) % 2 = 0 ↔ (c u ↔ c v)) := by
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hH
  exact ⟨fun u => col (ι u), fun u v huv => by
    rw [← Nat.even_iff, (hS.track u v huv).even_pathLength_iff col, Bool.eq_iff_iff]⟩

/-! ### Example -/

/-- In the triangle with every track a single edge, the first edge of the track from `1` to `2`
meets the first edge of the track from `0` to `1`. -/
example : StartsMeet (fun u v : Fin 3 => [u, v]) 1 2 0 1 := Or.inl ⟨rfl, rfl⟩

end PaperLib.PerfectGraph
