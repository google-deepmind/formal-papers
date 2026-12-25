/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.AuxiliaryGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.RestrictTo
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Odd holes and antiholes of the auxiliary graph

Let `X` and `Y` be sets complete to each other in a Berge graph, let `Y` be anticonnected, and let
`P` be a list of vertices, such as a path. Let `T` be the set of `Y`-complete vertices of `P`. The
auxiliary graph keeps the vertices of `V(P) ∪ X` and adds one new vertex, adjacent exactly to
`X ∪ T`. So all neighbours of the new vertex are `Y`-complete.

An odd hole or an odd antihole of this graph contains the new vertex, because the kept part of the
graph is Berge. This file deletes the new vertex and combines the rest with the set `Y`. An odd
antihole gives an odd antipath through `Y` between two adjacent vertices of `P`, and an odd hole
gives a path between two vertices of `Y` that runs along `P`.

## Main results

* `seven_le_length_of_odd_hole`: without odd antiholes, odd holes have length at least seven
* `exists_antipath_of_odd_antihole_auxGraph`: the case of an odd antihole
* `exists_path_of_odd_hole_auxGraph`: the case of an odd hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statements 2.9 and 2.11)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Listing a hole of length five in the order `0, 2, 4, 1, 3` gives a hole of the complement. -/
private theorem isHoleList_compl_of_length_five {K : SimpleGraph V} {c : List V}
    (hc : IsHoleList K c) (h5 : c.length = 5) :
    IsHoleList Kᶜ [c[0], c[2], c[4], c[1], c[3]] := by
  obtain ⟨_, hnd, hadj⟩ := hc
  refine ⟨by simp, by simp [hnd.getElem_inj_iff], fun i j hi hj => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [SimpleGraph.compl_adj, hnd.getElem_inj_iff, hadj, h5]

/-- If a graph has no odd antihole, then each of its odd holes has length at least seven, since a
hole of length five is also an antihole. -/
theorem seven_le_length_of_odd_hole {H : SimpleGraph V}
    (hanti : ∀ D : List V, IsHoleList Hᶜ D → Even D.length) {C : List V} (hC : IsHoleList H C)
    (hodd : Odd C.length) : 7 ≤ C.length := by
  have h4 := hC.four_le_length
  have h5 : C.length ≠ 5 := fun h5 => by
    have := hanti _ (isHoleList_compl_of_length_five hC h5)
    rw [Nat.even_iff] at this
    simp only [List.length_cons, List.length_nil] at this
    omega
  obtain ⟨k, hk⟩ := hodd
  omega

variable {G : SimpleGraph V} {X Y T : Set V} {p : List V}

/-- Let `G` be Berge, let `Y` be anticonnected and complete to `X`, and let `T` be the set of
`Y`-complete vertices of `P`. If the auxiliary graph has an odd antihole, then there are adjacent
vertices `u, v` of `P` outside `T` joined by an odd antipath with interior in `Y`. Moreover every
vertex of `T` is adjacent to `u` or to `v`. -/
theorem exists_antipath_of_odd_antihole_auxGraph (hG : IsBerge G) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y) (hTp : ∀ w ∈ T, w ∈ p)
    (hYT : ∀ w ∈ p, (VertexComplete G w Y ↔ w ∈ T)) {D : List (Option V)}
    (hD : IsHoleList (completePairAuxGraph G p X (X ∪ T))ᶜ D) (hodd : Odd D.length) :
    ∃ (R : List V) (u v : V), IsAntipathFrom G R u v ∧ (∀ z ∈ interior R, z ∈ Y) ∧
      Odd (pathLength R) ∧ (u ∈ p ∧ u ∉ T) ∧ (v ∈ p ∧ v ∉ T) ∧ G.Adj u v ∧
      ∀ z ∈ T, G.Adj z u ∨ G.Adj z v := by
  have hnew : none ∈ D := by_contra fun h => Nat.not_even_iff_odd.mpr hodd
    (even_length_of_attachCliqueGraph_antihole (isBerge_spanningCoe_induce hG) hD h)
  have h5 : 5 ≤ D.length := by
    have := hD.four_le_length
    obtain ⟨k, hk⟩ := hodd
    omega
  -- deleting the new vertex leaves an odd antipath `Q` with interior in `X ∪ T`
  obtain ⟨Q, u, v, hQ', hQlen, hu, hv, hadj', hQint⟩ :=
    hD.exists_antipath_of_attachCliqueGraph_compl (G := completePairRestrict G p X)
      (S := X ∪ T) hnew
  obtain ⟨hadj, huW, hvW⟩ := spanningCoe_induce_adj.mp hadj'
  have hup : u ∈ p := huW.resolve_right fun h => hu (Or.inl h)
  have hvp : v ∈ p := hvW.resolve_right fun h => hv (Or.inl h)
  have huT : u ∉ T := fun h => hu (Or.inr h)
  have hvT : v ∉ T := fun h => hv (Or.inr h)
  have hQ : IsAntipathFrom G Q u v := by
    refine (isAntipathFrom_iff_of_subset fun z hz => ?_).mp hQ'
    rcases hQ'.eq_or_eq_or_mem_interior hz with rfl | rfl | h
    · exact huW
    · exact hvW
    · exact (hQint z h).elim Or.inr fun hzT => Or.inl (hTp z hzT)
  -- a second antipath runs through `Y`, and it is odd as well
  obtain ⟨R, hR, hRint⟩ := hYa.exists_antipath_interior_in (mt (hYT u hup).mp huT)
    (mt (hYT v hvp).mp hvT)
  have hcY : G.IsCompleteBetween (X ∪ T) Y := fun z hz y hy =>
    hz.elim (fun h => hcompl h hy) fun h => (hYT z (hTp z h)).mpr h y hy
  have hRodd : Odd (pathLength R) := by
    have hsum := even_add_pathLength_of_two_antipaths hG hcY hadj hR hRint hQ hQint
    rw [pathLength.eq_1 Q, Nat.even_iff] at hsum
    rw [Nat.odd_iff] at hodd ⊢
    omega
  refine ⟨R, u, v, hR, hRint, hRodd, ⟨hup, huT⟩, ⟨hvp, hvT⟩, hadj, fun z hz => ?_⟩
  by_contra hcon
  obtain ⟨hzu, hzv⟩ := not_or.mp hcon
  exact Nat.not_even_iff_odd.mpr hRodd (even_pathLength_of_witness hG hadj
    ((hYT z (hTp z hz)).mpr hz) hzu hzv hR hRint)

/-- Let `G` be Berge, let `X` and `Y` be complete to each other, let `Y` be anticonnected, and let
`T` be the set of `Y`-complete vertices of `P`. If the auxiliary graph has an odd hole of length at
least seven, then there is a path `y₁-M-y₂` with `y₁, y₂ ∈ Y`, where `M` has an even number of
vertices, all of them on `P` and outside `T`. Moreover every vertex of `T` has a neighbour on
`M`. -/
theorem exists_path_of_odd_hole_auxGraph [Finite V] (hG : IsBerge G)
    (hYa : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y)
    (hTp : ∀ w ∈ T, w ∈ p) (hYT : ∀ w ∈ p, (VertexComplete G w Y ↔ w ∈ T)) {C : List (Option V)}
    (hC : IsHoleList (completePairAuxGraph G p X (X ∪ T)) C) (hodd : Odd C.length)
    (h7 : 7 ≤ C.length) :
    ∃ (M : List V) (y₁ y₂ : V), y₁ ∈ Y ∧ y₂ ∈ Y ∧ IsPathFrom G (y₁ :: (M ++ [y₂])) y₁ y₂ ∧
      IsPathList G M ∧ Even M.length ∧ (∀ z ∈ M, z ∈ p ∧ z ∉ T) ∧
      ∀ z ∈ T, ∃ w ∈ M, G.Adj z w := by
  have hnew : none ∈ C := by_contra fun h => Nat.not_even_iff_odd.mpr hodd
    (even_length_of_attachCliqueGraph_hole (isBerge_spanningCoe_induce hG) hC h)
  -- deleting the new vertex leaves an odd path `Q` whose ends are its only `Y`-complete vertices
  obtain ⟨Q, q₁, q₂, hQ', hQlen, hq₁, hq₂, hQint'⟩ := hC.exists_path_of_attachCliqueGraph
    (G := completePairRestrict G p X) (S := X ∪ T) hnew
  have hQW : ∀ z ∈ Q, z ∈ {w | w ∈ p} ∪ X :=
    hQ'.isPathList.mem_of_restrict (by omega)
  have hQ : IsPathFrom G Q q₁ q₂ := (isPathFrom_iff_of_subset hQW).mp hQ'
  have hQint : ∀ z ∈ interior Q, z ∈ p ∧ z ∉ T := fun z hz =>
    ⟨(hQW z (interior_subset hz)).resolve_right fun h => hQint' z hz (Or.inl h),
      fun h => hQint' z hz (Or.inr h)⟩
  have hcY : ∀ z ∈ X ∪ T, VertexComplete G z Y := fun z hz =>
    hz.elim (fun h => hcompl h) fun h => (hYT z (hTp z h)).mpr h
  have hQpl := pathLength.eq_1 Q
  have hQodd : Odd (pathLength Q) := by
    rw [Nat.odd_iff] at hodd ⊢
    omega
  -- the Roussel–Rubio lemma gives a leap in `Y`
  obtain ⟨y₁, hy₁, y₂, hy₂, hleap⟩ := exists_leap_of_long_odd_path hG hQ hQodd (by omega) hYa
    (fun w hw hwY => (hQint w hw).2 ((hYT w (hQint w hw).1).mp hwY)) (hcY q₁ hq₁) (hcY q₂ hq₂)
  have hR := hleap.isPathFrom
  refine ⟨interior Q, y₁, y₂, hy₁, hy₂, hR, (hQ.isPathList.isPathFrom_interior
    (by omega)).isPathList, ?_, hQint, fun z hz => ?_⟩
  · rw [length_interior]
    rw [Nat.odd_iff] at hodd
    rw [Nat.even_iff]
    omega
  · have hz' := (hYT z (hTp z hz)).mpr hz
    obtain ⟨w, hw, hadj⟩ := exists_adj_interior_of_odd_pathLength hG hR hleap.not_adj
      (hz' y₁ hy₁) (hz' y₂ hy₂) (by rwa [hleap.pathLength_eq])
    exact ⟨w, by simpa [interior] using hw, hadj⟩

/-- On a path with at least five vertices, no edge has both a neighbour of the first vertex and a
neighbour of the last vertex among its two ends. -/
theorem IsPathFrom.not_both_ends_adj_edge {p₁ pn u v : V} (hp : IsPathFrom G p p₁ pn)
    (h5 : 5 ≤ p.length) (hu : u ∈ p) (hv : v ∈ p) (hadj : G.Adj u v) :
    ¬ ((G.Adj p₁ u ∨ G.Adj p₁ v) ∧ (G.Adj pn u ∨ G.Adj pn v)) := by
  rintro ⟨h₁, hn⟩
  have h0 : p[0]'(by omega) = p₁ := hp.getElem_zero
  have hl : p[p.length - 1]'(by omega) = pn := hp.getElem_last
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hij := (hp.adj_iff hi hj).mp hadj
  have hadj₁ : ∀ (k : ℕ) (hk : k < p.length), G.Adj p₁ (p[k]'hk) → k = 1 := fun k hk h => by
    have := (hp.adj_iff (i := 0) (j := k) (by omega) hk).mp (by rwa [h0])
    omega
  have hadjn : ∀ (k : ℕ) (hk : k < p.length), G.Adj pn (p[k]'hk) → k + 2 = p.length :=
    fun k hk h => by
      have := (hp.adj_iff (i := p.length - 1) (j := k) (by omega) hk).mp (by rwa [hl])
      omega
  have h1 := h₁.imp (hadj₁ i hi) (hadj₁ j hj)
  have h2 := hn.imp (hadjn i hi) (hadjn j hj)
  omega

end PaperLib.PerfectGraph
