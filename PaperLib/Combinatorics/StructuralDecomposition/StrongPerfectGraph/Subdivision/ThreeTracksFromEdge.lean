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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TwoDisjointTracks
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation
import Mathlib.Tactic.TypeStar

/-!
# Tracks that close an edge to a cycle

This file shows that in a 3-connected graph, two adjacent vertices `u` and `v` are joined by a
further track with a prescribed first edge and a prescribed last edge. They are also joined by two
further tracks with prescribed first edges, so that `uv` and the two tracks meet only at their ends.
So any two edges at a vertex `u` are the first edges of two of three tracks from `u` to a neighbour
`v` of `u`, where the edge `uv` is one of the three tracks.

## Main results

* `exists_two_tracks_beside_edge`: the two tracks
* `exists_track_of_first_and_last_edge`: a track with given first and last edges
* `exists_three_tracks_of_two_edges`: three tracks through two given edges at a vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.1)
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `u` and `v` be vertices of a 3-connected graph `J`, and let `x` and `y` be distinct
neighbours of `u` other than `v`. Then there are two tracks from `u` to `v` whose second vertices
are `x` and `y` and that meet only at `u` and `v`. The graph without `u` is 2-connected, so it has
tracks from `v` to `x` and to `y` that meet only at `v`. -/
theorem exists_two_tracks_beside_edge {U : Type*} [Finite U] {J : SimpleGraph U}
    (hJ : J.IsVertexConnected 3) {u v x y : U} (huv : u ≠ v) (hx : J.Adj u x) (hy : J.Adj u y)
    (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y) :
    ∃ P Q : List U, IsTrackFrom J (u :: P) u v ∧ IsTrackFrom J (u :: Q) u v ∧
      P.head? = some x ∧ Q.head? = some y ∧ ∀ z ∈ P, z ∈ Q → z = v := by
  have h2 : (J.induce {u}ᶜ).IsVertexConnected 2 := by
    refine SimpleGraph.IsVertexConnected.induce_compl (Set.finite_singleton u) ?_
    rw [Set.encard_singleton]
    exact hJ
  have hne : ∀ {a b : U} (ha : a ∈ ({u}ᶜ : Set U)) (hb : b ∈ ({u}ᶜ : Set U)), a ≠ b →
      (⟨a, ha⟩ : ({u}ᶜ : Set U)) ≠ ⟨b, hb⟩ := fun _ _ h h' => h (congrArg Subtype.val h')
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_two_tracks_to_pair h2 (hne hx.ne' hy.ne' hxy)
    (hne huv.symm hx.ne' hxv.symm) (hne huv.symm hy.ne' hyv.symm)
  have lift : ∀ {R : List ({u}ᶜ : Set U)} {w : ({u}ᶜ : Set U)}, J.Adj u w →
      IsTrackFrom (J.induce {u}ᶜ) R ⟨v, huv.symm⟩ w →
      IsTrackFrom J (u :: (R.map Subtype.val).reverse) u v ∧
        (R.map Subtype.val).reverse.head? = some w.val := by
    intro R w hw hR
    have h := IsTrackFrom.reverse (hR.map Subtype.val_injective fun _ _ h => h)
    refine ⟨h.cons hw fun hu => ?_, h.head?_eq⟩
    obtain ⟨z, -, hz⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
    exact z.property hz
  refine ⟨_, _, (lift hx hP).1, (lift hy hQ).1, (lift hx hP).2, (lift hy hQ).2, fun z hzP hzQ => ?_⟩
  obtain ⟨z₁, h₁, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hzP)
  obtain ⟨z₂, h₂, h⟩ := List.mem_map.mp (List.mem_reverse.mp hzQ)
  exact congrArg Subtype.val (hPQ z₁ h₁ (Subtype.ext h ▸ h₂))

/-- Let `uv`, `ux` and `vy` be edges of a 3-connected graph `J`, where `x ≠ v` and `y ≠ u`. Then
`ux` and `vy` are edges of a track from `u` to `v` that does not use the edge `uv`. The graph
without `u` and `v` is connected, so it has a track from `x` to `y`. -/
theorem exists_track_of_first_and_last_edge {U : Type*} [Finite U] {J : SimpleGraph U}
    (hJ : J.IsVertexConnected 3) {u v x y : U} (huv : J.Adj u v) (hx : J.Adj u x) (hy : J.Adj v y)
    (hxv : x ≠ v) (hyu : y ≠ u) :
    ∃ q, IsTrackFrom J q u v ∧ s(u, x) ∈ trackEdges q ∧ s(v, y) ∈ trackEdges q ∧
      s(u, v) ∉ trackEdges q := by
  obtain ⟨D, hD, hDuv⟩ := ConnectedSet.exists_isTrackFrom
    (hJ.connected_induce_compl_pair u v).preconnected
    (show x ∈ ({u, v} : Set U)ᶜ from not_or.mpr ⟨hx.ne', hxv⟩)
    (show y ∈ ({u, v} : Set U)ᶜ from not_or.mpr ⟨hyu, hy.ne'⟩)
  have hvD : v ∉ D := fun h => hDuv v h (Or.inr rfl)
  have huD : u ∉ D ++ [v] := fun h => (List.mem_append.mp h).elim (fun h => hDuv u h (Or.inl rfl))
    fun h => huv.ne (List.mem_singleton.mp h)
  have hq := (hD.concat hy.symm hvD).cons hx huD
  have hux : s(u, x) ∈ trackEdges (u :: (D ++ [v])) := mem_trackEdges_cons_of_head?
    (by rw [List.head?_append, hD.head?_eq]; rfl)
  refine ⟨_, hq, hux, ?_, fun h => hxv (Sym2.congr_right.mp (hq.edge_eq_of_first_mem h hux
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))).symm⟩
  rw [← trackEdges_reverse, show (u :: (D ++ [v])).reverse = v :: (D.reverse ++ [u]) by simp]
  refine mem_trackEdges_cons_of_head? ?_
  rw [List.head?_append, List.head?_reverse, hD.getLast?_eq]
  rfl

/-- Let `ux`, `uy` and `uv` be edges of a 3-connected graph `J`, where `x ≠ y`. One of `x` and `y`
may be `v`. Then there are three tracks from `u` to `v` that have pairwise no common edge and meet
only at their ends, such that `ux` is an edge of the first track, `uy` is an edge of the second
track, and one of the three tracks is the edge `uv`. -/
theorem exists_three_tracks_of_two_edges {U : Type*} [Finite U] {J : SimpleGraph U}
    (hJ : J.IsVertexConnected 3) {u v x y : U} (huv : J.Adj u v) (hx : J.Adj u x) (hy : J.Adj u y)
    (hxy : x ≠ y) :
    ∃ p : Fin 3 → List U, (∀ i, IsTrackFrom J (p i) u v) ∧
      (∀ i j, i ≠ j → Disjoint (trackEdges (p i)) (trackEdges (p j))) ∧
      (∀ i j, i ≠ j → ∀ z ∈ p i, z ∈ p j → z = u ∨ z = v) ∧ s(u, x) ∈ trackEdges (p 0) ∧
      s(u, y) ∈ trackEdges (p 1) ∧ ∃ i, p i = [u, v] := by
  -- if `x` and `y` are not `v`, then the edge `uv` is the third track
  have key : ∀ {x y}, J.Adj u x → J.Adj u y → x ≠ v → y ≠ v → x ≠ y →
      ∃ p : Fin 3 → List U, (∀ i, IsTrackFrom J (p i) u v) ∧
        (∀ i j, i ≠ j → Disjoint (trackEdges (p i)) (trackEdges (p j))) ∧
        (∀ i j, i ≠ j → ∀ z ∈ p i, z ∈ p j → z = u ∨ z = v) ∧ s(u, x) ∈ trackEdges (p 0) ∧
        s(u, y) ∈ trackEdges (p 1) ∧ p 2 = [u, v] := by
    intro x y hx hy hxv hyv hxy
    obtain ⟨P, Q, hP, hQ, hPx, hQy, hPQ⟩ :=
      exists_two_tracks_beside_edge hJ huv.ne hx hy hxv hyv hxy
    have hoff : ∀ {R : List U} {w : U}, IsTrackFrom J (u :: R) u v → R.head? = some w → w ≠ v →
        s(u, v) ∉ trackEdges (u :: R) := fun hR hw hne h =>
      hne (Sym2.congr_right.mp (hR.edge_eq_of_first_mem h (mem_trackEdges_cons_of_head? hw)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))).symm
    have hPQ' : ∀ z ∈ u :: P, z ∈ u :: Q → z = u ∨ z = v := fun z hz hz' =>
      (List.mem_cons.mp hz).elim Or.inl fun h =>
        (List.mem_cons.mp hz').elim Or.inl fun h' => Or.inr (hPQ z h h')
    have huv' : ∀ {R : List U}, ∀ z ∈ R, z ∈ [u, v] → z = u ∨ z = v := fun z _ hz =>
      List.mem_pair.mp hz
    have h01 := disjoint_trackEdges_of_common_ends hP.nodup (hoff hP hPx hxv) hPQ'
    have h02 := disjoint_trackEdges_of_common_ends hP.nodup (hoff hP hPx hxv) (huv' (R := u :: P))
    have h12 := disjoint_trackEdges_of_common_ends hQ.nodup (hoff hQ hQy hyv) (huv' (R := u :: Q))
    refine ⟨![u :: P, u :: Q, [u, v]], ?_, ?_, ?_, mem_trackEdges_cons_of_head? hPx,
      mem_trackEdges_cons_of_head? hQy, rfl⟩
    · intro i
      fin_cases i
      exacts [hP, hQ, isTrackFrom_pair huv]
    · intro i j hij
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, h01, h02, h01.symm, absurd rfl hij, h12, h02.symm, h12.symm,
        absurd rfl hij]
    · intro i j hij z hz hz'
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hPQ' z hz hz', huv' z hz hz', hPQ' z hz' hz, absurd rfl hij,
        huv' z hz hz', huv' z hz' hz, huv' z hz' hz, absurd rfl hij]
  -- otherwise we take a third neighbour of `u` and change the order of the tracks
  by_cases hxv : x = v
  · subst hxv
    obtain ⟨w, hw, hwx, hwy⟩ := hJ.exists_adj_ne_ne u x y
    obtain ⟨p, hp, hedges, hmeet, hpy, -, h2⟩ := key hy hw hxy.symm hwx hwy.symm
    have hσ : Function.Injective ![(2 : Fin 3), 0, 1] := by decide
    refine ⟨p ∘ ![2, 0, 1], fun i => hp _, fun i j hij => hedges _ _ (hσ.ne hij),
      fun i j hij => hmeet _ _ (hσ.ne hij),
      show s(u, x) ∈ trackEdges (p 2) from ?_, hpy, 0, h2⟩
    rw [h2, trackEdges_pair, Set.mem_singleton_iff]
  by_cases hyv : y = v
  · subst hyv
    obtain ⟨w, hw, hwx, hwy⟩ := hJ.exists_adj_ne_ne u x y
    obtain ⟨p, hp, hedges, hmeet, hpx, -, h2⟩ := key hx hw hxy hwy hwx.symm
    have hσ : Function.Injective ![(0 : Fin 3), 2, 1] := by decide
    refine ⟨p ∘ ![0, 2, 1], fun i => hp _, fun i j hij => hedges _ _ (hσ.ne hij),
      fun i j hij => hmeet _ _ (hσ.ne hij), hpx,
      show s(u, y) ∈ trackEdges (p 2) from ?_, 1, h2⟩
    rw [h2, trackEdges_pair, Set.mem_singleton_iff]
  obtain ⟨p, hp, hedges, hmeet, hpx, hpy, h2⟩ := key hx hy hxv hyv hxy
  exact ⟨p, hp, hedges, hmeet, hpx, hpy, 2, h2⟩

end PaperLib.PerfectGraph
