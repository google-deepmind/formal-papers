/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.EvenCaseProperties
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Edges at penultimate vertices of even tracks

When the antipath `Q` is even, this file proves `PenultimateIncidence`. For each of `X`, `X ∪ X₁`,
`X ∪ X₂`, and each even track of length at least four whose end edges are in the set and internal
edges are not, every edge of the set meets a penultimate vertex of the track.

## Main results

* `penultimateIncidence_of_extraEdgesMeet`: extra edges meeting give the penultimate incidence

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Equal indices yield equal elements of a list. -/
private theorem geq {α : Type*} (l : List α) {i j : ℕ} (h : i = j) (hi : i < l.length)
    (hj : j < l.length) : l[i]'hi = l[j]'hj := by subst h; rfl

/-- Equal edges give equal elements of the edge-set subtype. -/
private theorem edge_subtype_congr {W : Type*} {H : SimpleGraph W} {e f : Sym2 W}
    (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet) (h : e = f) :
    (⟨e, he⟩ : ↥H.edgeSet) = ⟨f, hf⟩ := Subtype.ext h

/-- In a Berge graph, any `Y'`-complete edge `g` meets some internal edge of an odd-length track
whose end edges are `Y'`-complete and internal edges are not. -/
private theorem two_two_track
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    (Y' : Set V) (hY'anti : AnticonnectedSet G Y')
    (hY'K : ∀ y ∈ Y', y ∉ K)
    (T : List (Fin n)) (hT : IsTrackList H T) (h5 : 5 ≤ T.length)
    (hpar : T.length % 2 = 1)
    (h0 : s(T[0]'(by omega), T[1]'(by omega)) ∈ completeEdges G H K φ Y')
    (hlast : s(T[T.length - 2]'(by omega), T[T.length - 1]'(by omega))
      ∈ completeEdges G H K φ Y')
    (hint : ∀ i : ℕ, 1 ≤ i → ∀ _hi : i + 2 < T.length,
      s(T[i]'(by omega), T[i + 1]'(by omega)) ∉ completeEdges G H K φ Y')
    (g : Sym2 (Fin n)) (hg : g ∈ completeEdges G H K φ Y') :
    ∃ i : ℕ, 1 ≤ i ∧ ∃ _hi : i + 2 < T.length,
      MeetEdges g s(T[i]'(by omega), T[i + 1]'(by omega)) := by
  have := Fintype.ofFinite V
  classical
  set p : List V := trackRung φ T hT with hpdef
  have hlen : p.length = T.length - 1 := by simp [hpdef, trackRung_length, trackLength]
  have hplen : 4 ≤ p.length := by omega
  have hval : ∀ (i : ℕ) (hi : i < p.length) (hi' : i + 1 < T.length)
      (he : s(T[i]'(by omega), T[i + 1]'hi') ∈ H.edgeSet),
      p[i]'hi = (φ ⟨s(T[i]'(by omega), T[i + 1]'hi'), he⟩ : V) :=
    fun i hi hi' he => trackRung_getElem φ T hT i hi hi' he
  have hpath : IsPathList G p := trackRung_isPathList φ T hT (by simp only [trackLength]; omega)
  have hpfrom : IsPathFrom G p (p[0]'(by omega)) (p[p.length - 1]'(by omega)) :=
    ⟨hpath, by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < p.length by omega)],
      by rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (show p.length - 1 < p.length by omega)]⟩
  have hend0 : VertexComplete G (p[0]'(by omega)) Y' := by
    obtain ⟨he, hc⟩ := h0; rwa [hval 0 (by omega) (by omega) he]
  have hendl : VertexComplete G (p[p.length - 1]'(by omega)) Y' := by
    obtain ⟨he, hc⟩ := hlast
    have hek : s(T[p.length - 1]'(by omega), T[p.length - 1 + 1]'(by omega)) ∈ H.edgeSet :=
      trackEdge_mem_edgeSet hT (p.length - 1) (by omega)
    have hEq : s(T[p.length - 1]'(by omega), T[p.length - 1 + 1]'(by omega)) =
        s(T[T.length - 2]'(by omega), T[T.length - 1]'(by omega)) := by
      have h1 : T[p.length - 1]'(by omega) = T[T.length - 2]'(by omega) :=
        geq T (by omega) (by omega) (by omega)
      have h2 : T[p.length - 1 + 1]'(by omega) = T[T.length - 1]'(by omega) :=
        geq T (by omega) (by omega) (by omega)
      rw [h1, h2]
    rw [hval (p.length - 1) (by omega) (by omega) hek, edge_subtype_congr hek he hEq]; exact hc
  have hnotc : ∀ (i : ℕ) (hi : i < p.length), 1 ≤ i → i + 1 < p.length →
      ¬ VertexComplete G (p[i]'hi) Y' := fun i hi hi1 hi2 hcon => by
    refine hint i hi1 (by omega) ⟨trackEdge_mem_edgeSet hT i (by omega), ?_⟩
    rwa [hval i hi (by omega) (trackEdge_mem_edgeSet hT i (by omega))] at hcon
  have hpY : ∀ w ∈ p, w ∉ Y' := fun w hw hwY => hY'K w hwY (trackRung_subset_K φ T hT w hw)
  have hnoedge : ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G Y' u v := by
    rintro ⟨u, hu, v, hv, hadj, hcu, hcv⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    rcases (path_adj_iff hpath hi hj).mp hadj with h | h
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact hnotc j hj (by omega) (by omega) hcv
      · exact hnotc i hi hipos (by omega) hcu
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact hnotc i hi (by omega) (by omega) hcu
      · exact hnotc j hj hjpos (by omega) hcv
  have hoddp : Odd (pathLength p) := by rw [pathLength, hlen]; exact Nat.odd_iff.mpr (by omega)
  obtain ⟨hge, hgc⟩ := hg
  obtain ⟨w, hwint, hwadj⟩ :=
    exists_interior_adj_of_vertexComplete G hG Y' hY'anti p (p[0]'(by omega))
      (p[p.length - 1]'(by omega)) hpfrom hpY hoddp hend0 hendl hnoedge
      (↑(φ ⟨g, hge⟩) : V) hgc
  obtain ⟨hwp, hw0, hwl⟩ := (mem_interior_iff_of_pathFrom hpfrom).mp hwint
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hwp
  have hk0 : k ≠ 0 := fun h => by subst h; exact hw0 rfl
  have hkl : k ≠ p.length - 1 := fun h => by subst h; exact hwl rfl
  refine ⟨k, by omega, by omega, fun hdisj => ?_⟩
  have hek : s(T[k]'(by omega), T[k + 1]'(by omega)) ∈ H.edgeSet :=
    trackEdge_mem_edgeSet hT k (by omega)
  rw [hval k hk (by omega) hek] at hwadj
  obtain ⟨-, z, hz₁, hz₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (φ.map_adj_iff.mp hwadj)
  exact hdisj z ⟨hz₁, hz₂⟩

/-! ### Two ways to reach a contradiction -/

section Shapes

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}

/-- Indices of a `Nodup` list are determined by their entries. -/
private theorem idx_eq {P : List (Fin n)} (hnd : P.Nodup) {i j : ℕ} (hi : i < P.length)
    (hj : j < P.length) (h : P[i]'hi = P[j]'hj) : i = j := hnd.getElem_inj_iff.mp h

/-- Two edges of a track meet only when their indices are within one of each other. -/
private theorem meet_indices {P : List (Fin n)} (hnd : P.Nodup) {i j : ℕ}
    (hi : i + 1 < P.length) (hj : j + 1 < P.length)
    (hmeet : MeetEdges (s(P[i]'(by omega), P[i + 1]'hi)) (s(P[j]'(by omega), P[j + 1]'hj))) :
    j ≤ i + 1 ∧ i ≤ j + 1 := by
  by_contra hcon
  refine hmeet ?_
  intro w ⟨hw1, hw2⟩
  have h1 : w = P[i]'(by omega) ∨ w = P[i + 1]'hi := by simpa using hw1
  have h2 : w = P[j]'(by omega) ∨ w = P[j + 1]'hj := by simpa using hw2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · have := idx_eq hnd (by omega) (by omega) h2; omega
  · have := idx_eq hnd (by omega) (by omega) h2; omega
  · have := idx_eq hnd (by omega) (by omega) h2; omega
  · have := idx_eq hnd (by omega) (by omega) h2; omega

omit [DecidableEq V] [Fintype V] in
/-- A `Y''`-complete edge disjoint from all internal edges of an odd track with `Y''`-complete
end edges yields a contradiction. -/
private theorem far_edge_contra [Finite V] (hG : IsBerge G)
    (Y'' : Set V) (hanti : AnticonnectedSet G Y'') (hYK : ∀ y ∈ Y'', y ∉ K)
    (T : List (Fin n)) (hT : IsTrackList H T) (h5 : 5 ≤ T.length)
    (hpar : T.length % 2 = 1)
    (h0 : s(T[0]'(by omega), T[1]'(by omega)) ∈ completeEdges G H K φ Y'')
    (hl : s(T[T.length - 2]'(by omega), T[T.length - 1]'(by omega))
      ∈ completeEdges G H K φ Y'')
    (hint : ∀ i : ℕ, 1 ≤ i → ∀ _hi : i + 2 < T.length,
      s(T[i]'(by omega), T[i + 1]'(by omega)) ∉ completeEdges G H K φ Y'')
    (g : Sym2 (Fin n)) (hg : g ∈ completeEdges G H K φ Y'')
    (hfar : ∀ i : ℕ, 1 ≤ i → ∀ _hi : i + 2 < T.length,
      ¬ MeetEdges g (s(T[i]'(by omega), T[i + 1]'(by omega)))) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, hi1, hi2, hmeet⟩ :=
    two_two_track G hG φ Y'' hanti hYK T hT h5 hpar h0 hl hint g hg
  exact hfar i hi1 hi2 hmeet

omit [DecidableEq V] [Fintype V] in
/-- **The prefix-jump contradiction.** -/
private theorem prefix_jump_contra [Finite V] (hG : IsBerge G)
    (Y2 : Set V) (hanti : AnticonnectedSet G Y2) (hYK : ∀ y ∈ Y2, y ∉ K)
    (P : List (Fin n)) (hP : IsTrackList H P) (hPlen : 5 ≤ P.length)
    (he0 : s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y2)
    (hel : s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega))
      ∈ completeEdges G H K φ Y2)
    (hint : ∀ m : ℕ, 1 ≤ m → ∀ _hm : m + 2 < P.length,
      s(P[m]'(by omega), P[m + 1]'(by omega)) ∉ completeEdges G H K φ Y2)
    (a : ℕ) (ha3 : 3 ≤ a) (haodd : a % 2 = 1) (haP : a + 3 ≤ P.length)
    (z : Fin n) (hadj : H.Adj (P[a]'(by omega)) z)
    (hz : ∀ k : ℕ, ∀ _hk : k < P.length, k ≤ a → P[k]'(by omega) ≠ z)
    (hfz : s(P[a]'(by omega), z) ∈ completeEdges G H K φ Y2) : False := by
  have := Fintype.ofFinite V
  classical
  have hnd : P.Nodup := hP.nodup
  have hslen : (trackSlice P 0 a).length = a + 1 := by
    have := length_trackSlice P (show a < P.length by omega) (Nat.zero_le a)
    omega
  have hsget : ∀ (k : ℕ) (hk : k < (trackSlice P 0 a).length) (hk' : k < P.length),
      (trackSlice P 0 a)[k]'hk = P[k]'hk' := by
    intro k hk hk'
    rw [getElem_trackSlice P hk (show 0 + k < P.length by omega)]
    exact geq P (by omega) _ _
  have hsfrom : IsTrackFrom H (trackSlice P 0 a) (P[0]'(by omega)) (P[a]'(by omega)) :=
    isTrackFrom_trackSlice hP (show a < P.length by omega) (Nat.zero_le a)
  have hznot : z ∉ trackSlice P 0 a := by
    intro hzs
    obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hzs
    exact hz k (by omega) (by omega) ((hsget k hk (by omega)).symm.trans hkz)
  have hTfrom : IsTrackFrom H (trackSlice P 0 a ++ [z]) (P[0]'(by omega)) z :=
    isTrackFrom_concat hsfrom hadj hznot
  have hTlen : (trackSlice P 0 a ++ [z]).length = a + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hslen]
  have hTget : ∀ (k : ℕ) (hk : k < (trackSlice P 0 a ++ [z]).length)
      (hk' : k < P.length), k ≤ a → (trackSlice P 0 a ++ [z])[k]'hk = P[k]'hk' := by
    intro k hk hk' hka
    rw [List.getElem_append_left (show k < (trackSlice P 0 a).length by omega)]
    exact hsget k (by omega) hk'
  have hTlast : (trackSlice P 0 a ++ [z])[a + 1]'(by omega) = z := by
    rw [List.getElem_append_right (show (trackSlice P 0 a).length ≤ a + 1 by omega)]
    simp only [hslen]
    norm_num
  refine far_edge_contra hG Y2 hanti hYK (trackSlice P 0 a ++ [z]) hTfrom.isTrackList
    (by omega) (by omega) ?_ ?_ ?_
    (s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega))) hel ?_
  · rw [hTget 0 (by omega) (by omega) (by omega), hTget 1 (by omega) (by omega) (by omega)]
    exact he0
  · rw [geq (trackSlice P 0 a ++ [z])
        (show (trackSlice P 0 a ++ [z]).length - 2 = a by omega) (by omega) (by omega),
      geq (trackSlice P 0 a ++ [z])
        (show (trackSlice P 0 a ++ [z]).length - 1 = a + 1 by omega) (by omega) (by omega),
      hTget a (by omega) (by omega) (by omega), hTlast]
    exact hfz
  · intro m hm1 hm2
    rw [hTget m (by omega) (by omega) (by omega),
      hTget (m + 1) (by omega) (by omega) (by omega)]
    exact hint m hm1 (by omega)
  · intro m hm1 hm2 hmeet
    rw [hTget m (by omega) (by omega) (by omega),
      hTget (m + 1) (by omega) (by omega) (by omega)] at hmeet
    have hmeet' : MeetEdges (s(P[P.length - 2]'(by omega), P[(P.length - 2) + 1]'(by omega)))
        (s(P[m]'(by omega), P[m + 1]'(by omega))) := by
      rw [geq P (show (P.length - 2) + 1 = P.length - 1 by omega)
        (show (P.length - 2) + 1 < P.length by omega) (show P.length - 1 < P.length by omega)]
      exact hmeet
    have := meet_indices hnd (show P.length - 2 + 1 < P.length by omega)
      (show m + 1 < P.length by omega) hmeet'
    omega

/-! ### Reversing the track -/

/-- Indexing into a reversed list reverses the index. -/
private theorem rev_get (P : List (Fin n)) {k : ℕ} (h : k < P.reverse.length)
    (h' : P.length - 1 - k < P.length) : P.reverse[k]'h = P[P.length - 1 - k]'h' := by
  simp [List.getElem_reverse]

omit [Fintype V] [DecidableEq V] in
/-- Reversing a track keeps the hypotheses on its end edges and internal edges. -/
private theorem rev_pkg (Y2 : Set V)
    (P : List (Fin n)) (hP : IsTrackList H P) (hPlen : 5 ≤ P.length)
    (he0 : s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y2)
    (hel : s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega))
      ∈ completeEdges G H K φ Y2)
    (hint : ∀ m : ℕ, 1 ≤ m → ∀ _hm : m + 2 < P.length,
      s(P[m]'(by omega), P[m + 1]'(by omega)) ∉ completeEdges G H K φ Y2) :
    IsTrackList H P.reverse ∧ 5 ≤ P.reverse.length ∧
      s(P.reverse[0]'(by simp only [List.length_reverse]; omega),
        P.reverse[1]'(by simp only [List.length_reverse]; omega))
        ∈ completeEdges G H K φ Y2 ∧
      s(P.reverse[P.reverse.length - 2]'(by simp only [List.length_reverse]; omega),
        P.reverse[P.reverse.length - 1]'(by simp only [List.length_reverse]; omega))
        ∈ completeEdges G H K φ Y2 ∧
      (∀ m : ℕ, 1 ≤ m → ∀ _hm : m + 2 < P.reverse.length,
        s(P.reverse[m]'(by omega), P.reverse[m + 1]'(by omega))
          ∉ completeEdges G H K φ Y2) := by
  have hrlen : P.reverse.length = P.length := by simp
  refine ⟨isTrackList_reverse hP, by omega, ?_, ?_, ?_⟩
  · rw [rev_get P (by simp only [List.length_reverse]; omega) (show P.length - 1 - 0 < P.length by
      omega), rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - 1 < P.length by omega),
      geq P (show P.length - 1 - 0 = P.length - 1 by omega) (by omega) (by omega),
      geq P (show P.length - 1 - 1 = P.length - 2 by omega) (by omega) (by omega),
      Sym2.eq_swap]
    exact hel
  · rw [rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - (P.reverse.length - 2) < P.length by omega),
      rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - (P.reverse.length - 1) < P.length by omega),
      geq P (show P.length - 1 - (P.reverse.length - 2) = 1 by omega) (by omega) (by omega),
      geq P (show P.length - 1 - (P.reverse.length - 1) = 0 by omega) (by omega) (by omega),
      Sym2.eq_swap]
    exact he0
  · intro m hm1 hm2
    rw [rev_get P (by omega) (show P.length - 1 - m < P.length by omega),
      rev_get P (by omega) (show P.length - 1 - (m + 1) < P.length by omega),
      geq P (show P.length - 1 - (m + 1) = P.length - 2 - m by omega) (by omega) (by omega),
      geq P (show P.length - 1 - m = (P.length - 2 - m) + 1 by omega) (by omega) (by omega),
      Sym2.eq_swap]
    exact hint (P.length - 2 - m) (by omega) (by omega)

omit [DecidableEq V] [Fintype V] in
/-- **The suffix-jump contradiction** — `prefix_jump_contra` read on the reversed track. -/
private theorem suffix_jump_contra [Finite V] (hG : IsBerge G)
    (Y2 : Set V) (hanti : AnticonnectedSet G Y2) (hYK : ∀ y ∈ Y2, y ∉ K)
    (P : List (Fin n)) (hP : IsTrackList H P) (hPlen : 5 ≤ P.length)
    (he0 : s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y2)
    (hel : s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega))
      ∈ completeEdges G H K φ Y2)
    (hint : ∀ m : ℕ, 1 ≤ m → ∀ _hm : m + 2 < P.length,
      s(P[m]'(by omega), P[m + 1]'(by omega)) ∉ completeEdges G H K φ Y2)
    (b : ℕ) (hb : b + 4 ≤ P.length) (hb2 : 2 ≤ b)
    (hbodd : (P.length - 1 - b) % 2 = 1)
    (z : Fin n) (hadj : H.Adj (P[b]'(by omega)) z)
    (hz : ∀ k : ℕ, ∀ _hk : k < P.length, b ≤ k → P[k]'(by omega) ≠ z)
    (hfz : s(P[b]'(by omega), z) ∈ completeEdges G H K φ Y2) : False := by
  classical
  have := Fintype.ofFinite V
  have hrlen : P.reverse.length = P.length := by simp
  obtain ⟨hRT, hRlen, hRe0, hRel, hRint⟩ := rev_pkg Y2 P hP hPlen he0 hel hint
  have hRb : P.reverse[P.length - 1 - b]'(by simp only [List.length_reverse]; omega)
      = P[b]'(by omega) := by
    rw [rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - (P.length - 1 - b) < P.length by omega)]
    exact geq P (by omega) _ _
  refine prefix_jump_contra hG Y2 hanti hYK P.reverse hRT hRlen hRe0 hRel hRint
    (P.length - 1 - b) (by omega) hbodd (by omega) z ?_ ?_ ?_
  · rw [hRb]; exact hadj
  · intro k hk hka
    rw [rev_get P hk (show P.length - 1 - k < P.length by omega)]
    exact hz (P.length - 1 - k) (by omega) (by simp only [List.length_reverse] at hk; omega)
  · rw [hRb]; exact hfz

/-! ### The sub-track contradiction

Let `a ≥ 4` be even, and suppose the first and the `a`-th edges of the track are `Y'`-complete
and the edges between them are not. Then every `Y'`-complete edge `g` meets one of the edges between
them, by `two_two_track` applied to the first `a + 1` vertices of the track. Here `Y'` is
`Y \ {y₁}` or `Y \ {y₂}`, since the far end of the path lies in `X₁` or in `X₂`. -/

omit [DecidableEq V] [Fintype V] in
private theorem prefix_sub_contra [Finite V] (hG : IsBerge G)
    (Y2 : Set V) (hanti : AnticonnectedSet G Y2) (hYK : ∀ y ∈ Y2, y ∉ K)
    (P : List (Fin n)) (hP : IsTrackList H P)
    (a : ℕ) (ha4 : 4 ≤ a) (haeven : a % 2 = 0) (haP : a + 1 ≤ P.length)
    (he0 : s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y2)
    (hea : s(P[a - 1]'(by omega), P[a]'(by omega)) ∈ completeEdges G H K φ Y2)
    (hint : ∀ m : ℕ, 1 ≤ m → ∀ _hm : m + 2 ≤ a,
      s(P[m]'(by omega), P[m + 1]'(by omega)) ∉ completeEdges G H K φ Y2)
    (g : Sym2 (Fin n)) (hg : g ∈ completeEdges G H K φ Y2)
    (hfar : ∀ m : ℕ, 1 ≤ m → ∀ _hm : m + 2 ≤ a,
      ¬ MeetEdges g (s(P[m]'(by omega), P[m + 1]'(by omega)))) : False := by
  classical
  have := Fintype.ofFinite V
  have hslen : (trackSlice P 0 a).length = a + 1 := by
    have := length_trackSlice P (show a < P.length by omega) (Nat.zero_le a)
    omega
  have hsget : ∀ (k : ℕ) (hk : k < (trackSlice P 0 a).length) (hk' : k < P.length),
      (trackSlice P 0 a)[k]'hk = P[k]'hk' := by
    intro k hk hk'
    rw [getElem_trackSlice P hk (show 0 + k < P.length by omega)]
    exact geq P (by omega) _ _
  have hsfrom : IsTrackFrom H (trackSlice P 0 a) (P[0]'(by omega)) (P[a]'(by omega)) :=
    isTrackFrom_trackSlice hP (show a < P.length by omega) (Nat.zero_le a)
  refine far_edge_contra hG Y2 hanti hYK (trackSlice P 0 a) hsfrom.isTrackList
    (by omega) (by omega) ?_ ?_ ?_ g hg ?_
  · rw [hsget 0 (by omega) (by omega), hsget 1 (by omega) (by omega)]
    exact he0
  · rw [geq (trackSlice P 0 a) (show (trackSlice P 0 a).length - 2 = a - 1 by omega)
      (by omega) (by omega),
      geq (trackSlice P 0 a) (show (trackSlice P 0 a).length - 1 = a by omega)
      (by omega) (by omega),
      hsget (a - 1) (by omega) (by omega), hsget a (by omega) (by omega)]
    exact hea
  · intro m hm1 hm2
    rw [hsget m (by omega) (by omega), hsget (m + 1) (by omega) (by omega)]
    exact hint m hm1 (by omega)
  · intro m hm1 hm2
    rw [hsget m (by omega) (by omega), hsget (m + 1) (by omega) (by omega)]
    exact hfar m hm1 (by omega)

omit [DecidableEq V] [Fintype V] in
private theorem suffix_sub_contra [Finite V] (hG : IsBerge G)
    (Y2 : Set V) (hanti : AnticonnectedSet G Y2) (hYK : ∀ y ∈ Y2, y ∉ K)
    (P : List (Fin n)) (hP : IsTrackList H P)
    (b : ℕ) (hb4 : b + 5 ≤ P.length) (hbeven : (P.length - 1 - b) % 2 = 0)
    (hel : s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega))
      ∈ completeEdges G H K φ Y2)
    (heb : s(P[b]'(by omega), P[b + 1]'(by omega)) ∈ completeEdges G H K φ Y2)
    (hint : ∀ m : ℕ, b + 1 ≤ m → ∀ _hm : m + 2 < P.length,
      s(P[m]'(by omega), P[m + 1]'(by omega)) ∉ completeEdges G H K φ Y2)
    (g : Sym2 (Fin n)) (hg : g ∈ completeEdges G H K φ Y2)
    (hfar : ∀ m : ℕ, b + 1 ≤ m → ∀ _hm : m + 2 < P.length,
      ¬ MeetEdges g (s(P[m]'(by omega), P[m + 1]'(by omega)))) : False := by
  classical
  have := Fintype.ofFinite V
  have hrlen : P.reverse.length = P.length := by simp
  refine prefix_sub_contra hG Y2 hanti hYK P.reverse (isTrackList_reverse hP)
    (P.length - 1 - b) (by omega) hbeven (by omega) ?_ ?_ ?_ g hg ?_
  · rw [rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - 0 < P.length by omega),
      rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - 1 < P.length by omega),
      geq P (show P.length - 1 - 0 = P.length - 1 by omega) (by omega) (by omega),
      geq P (show P.length - 1 - 1 = P.length - 2 by omega) (by omega) (by omega),
      Sym2.eq_swap]
    exact hel
  · rw [rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - (P.length - 1 - b - 1) < P.length by omega),
      rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - (P.length - 1 - b) < P.length by omega),
      geq P (show P.length - 1 - (P.length - 1 - b - 1) = b + 1 by omega) (by omega) (by omega),
      geq P (show P.length - 1 - (P.length - 1 - b) = b by omega) (by omega) (by omega),
      Sym2.eq_swap]
    exact heb
  · intro m hm1 hm2
    rw [rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - m < P.length by omega),
      rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - (m + 1) < P.length by omega),
      geq P (show P.length - 1 - (m + 1) = P.length - 2 - m by omega) (by omega) (by omega),
      geq P (show P.length - 1 - m = (P.length - 2 - m) + 1 by omega) (by omega) (by omega),
      Sym2.eq_swap]
    exact hint (P.length - 2 - m) (by omega) (by omega)
  · intro m hm1 hm2
    rw [rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - m < P.length by omega),
      rev_get P (by simp only [List.length_reverse]; omega)
      (show P.length - 1 - (m + 1) < P.length by omega),
      geq P (show P.length - 1 - (m + 1) = P.length - 2 - m by omega) (by omega) (by omega),
      geq P (show P.length - 1 - m = (P.length - 2 - m) + 1 by omega) (by omega) (by omega),
      Sym2.eq_swap]
    exact hfar (P.length - 2 - m) (by omega) (by omega)

/-! ### Bookkeeping around `X`, `X₁`, `X₂` -/

omit [Fintype V] [DecidableEq V] in
/-- `Z ⊆ Y` makes every `Y`-complete edge `Z`-complete. -/
private theorem CE_mono (Z Y : Set V) (hZ : Z ⊆ Y) :
    completeEdges G H K φ Y ⊆ completeEdges G H K φ Z := by
  rintro e ⟨he, hc⟩
  exact ⟨he, fun x hx => hc x (hZ hx)⟩

omit [DecidableEq V] [Fintype V] in
private theorem CE_diff_eq [Finite V] (Y : Set V) (y : V) :
    completeEdges G H K φ (Y \ {y})
      = completeEdges G H K φ Y ∪ extraEdges G H K φ Y y := by
  classical
  have := Fintype.ofFinite V
  rw [extraEdges, Set.union_sdiff_self]
  exact (Set.union_eq_self_of_subset_left (CE_mono (Y \ {y}) Y Set.sdiff_subset)).symm

omit [Fintype V] [DecidableEq V] in
private theorem anticonnected_diff_head {Y : Set V} {Q : List V} {u : V}
    (hp : IsPathList Gᶜ Q) (hhead : Q.head? = some u) (hlen : 1 < Q.length)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) : AnticonnectedSet G (Y \ {u}) := by
  have hset : {z : V | z ∈ Q.drop 1} = Y \ {u} := by
    obtain ⟨t, rfl⟩ : ∃ t : List V, Q = u :: t := by
      cases Q with
      | nil => simp at hhead
      | cons a t => exact ⟨t, by rw [Option.some.inj hhead]⟩
    have hnd := hp.nodup
    have hut : u ∉ t := by simpa using (List.nodup_cons.mp hnd).1
    ext z
    simp only [List.drop_succ_cons, List.drop_zero, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨(hQY z).mp (List.mem_cons_of_mem _ hz), fun h => hut (h ▸ hz)⟩
    · rintro ⟨hzY, hzu⟩
      rcases List.mem_cons.mp ((hQY z).mpr hzY) with h | h
      · exact absurd h hzu
      · exact h
  have := connectedSet_setOf_mem_of_isPathList
    (G := Gᶜ) (isPathList_drop hp (k := 1) hlen)
  rw [hset] at this
  exact this

/-- Three distinct neighbours make a branch-vertex. -/
private theorem branchVertex_of_three {v a b c : Fin n} (ha : H.Adj v a) (hb : H.Adj v b)
    (hc : H.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : v ∈ branchVertices H := by
  have hsub : ({a, b, c} : Set (Fin n)) ⊆ H.neighborSet v := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : ({a, b, c} : Set (Fin n)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
      Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  simpa [mem_branchVertices_iff, hcard] using hcard ▸ this

/-- A four-vertex induced path, from its six adjacency facts. -/
private theorem isPathList_quad {W : Type*} {D : SimpleGraph W} {a b c d : W}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d)
    (hac : ¬ D.Adj a c) (had : ¬ D.Adj a d) (hbd : ¬ D.Adj b d)
    (hnd : [a, b, c, d].Nodup) : IsPathList D [a, b, c, d] := by
  refine ⟨by simp, hnd, ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  have hca : ¬ D.Adj c a := fun h => hac h.symm
  have hda : ¬ D.Adj d a := fun h => had h.symm
  have hdb : ¬ D.Adj d b := fun h => hbd h.symm
  interval_cases i <;> interval_cases j <;>
    simp [hab, hbc, hcd, hac, had, hbd, hca, hda, hdb, hab.symm, hbc.symm, hcd.symm]

/-! ### The track has exactly four edges -/

omit [DecidableEq V] [Fintype V] in
/-- Deleting either endpoint of an antipath with distinct ends leaves an anticonnected set. -/
private theorem anticonnected_diff_ends {Y : Set V} {y₁ y₂ : V} {Q : List V}
    (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂) :
    y₁ ∈ Y ∧ y₂ ∈ Y ∧ AnticonnectedSet G (Y \ {y₁}) ∧ AnticonnectedSet G (Y \ {y₂}) := by
  have hy₁Y : y₁ ∈ Y := (hQY y₁).mp (List.mem_of_mem_head? hQ.head?_eq)
  have hy₂Y : y₂ ∈ Y := (hQY y₂).mp (List.mem_of_mem_getLast? hQ.getLast?_eq)
  have hQlen : 1 < Q.length := by
    by_contra hcon
    have h1 : Q.length = 1 := by
      rcases Nat.eq_zero_or_pos Q.length with h0 | h0
      · exact absurd (List.eq_nil_of_length_eq_zero h0) hQ.ne_nil
      · omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    have h₁ : y₁ ∈ Q := List.mem_of_mem_head? hQ.head?_eq
    have h₂ : y₂ ∈ Q := List.mem_of_mem_getLast? hQ.getLast?_eq
    rw [ha] at h₁ h₂
    exact hy ((List.eq_of_mem_singleton h₁).trans (List.eq_of_mem_singleton h₂).symm)
  refine ⟨hy₁Y, hy₂Y, anticonnected_diff_head hQ.isAntipathList hQ.head?_eq hQlen hQY, ?_⟩
  refine anticonnected_diff_head (Q := Q.reverse) (isPathList_reverse hQ.isAntipathList) ?_ ?_ ?_
  · rw [List.head?_reverse]; exact hQ.getLast?_eq
  · simpa using hQlen
  · intro v; rw [List.mem_reverse]; exact hQY v

omit [DecidableEq V] [Fintype V] in
/-- The four edges of a five-vertex track `P` produce a four-vertex antipath `[z2, z0, z3, z1]`
in `Gᶜ` inside `K`, with pairwise distinct vertices. -/
private theorem four_vertex_antipath_of_len_five
    {P : List (Fin n)} (hnd : P.Nodup) (hlen5 : P.length = 5)
    {he0e : s(P[0]'(by omega), P[1]'(by omega)) ∈ H.edgeSet}
    {he1e : s(P[1]'(by omega), P[2]'(by omega)) ∈ H.edgeSet}
    {he2e : s(P[2]'(by omega), P[3]'(by omega)) ∈ H.edgeSet}
    {he3e : s(P[3]'(by omega), P[4]'(by omega)) ∈ H.edgeSet} :
    let z0 : V := (↑(φ ⟨s(P[0]'(by omega), P[1]'(by omega)), he0e⟩) : V)
    let z1 : V := (↑(φ ⟨s(P[1]'(by omega), P[2]'(by omega)), he1e⟩) : V)
    let z2 : V := (↑(φ ⟨s(P[2]'(by omega), P[3]'(by omega)), he2e⟩) : V)
    let z3 : V := (↑(φ ⟨s(P[3]'(by omega), P[4]'(by omega)), he3e⟩) : V)
    IsPathFrom Gᶜ [z2, z0, z3, z1] z2 z1 ∧
      z2 ≠ z0 ∧ z2 ≠ z3 ∧ z2 ≠ z1 ∧ z0 ≠ z3 ∧ z0 ≠ z1 ∧ z3 ≠ z1 := by
  intro z0 z1 z2 z3
  have hdisjE : ∀ (i j : ℕ) (hi : i + 1 < P.length) (hj : j + 1 < P.length), i + 1 < j →
      DisjointEdges (s(P[i]'(by omega), P[i + 1]'hi)) (s(P[j]'(by omega), P[j + 1]'hj)) := by
    intro i j hi hj hij w ⟨hw1, hw2⟩
    have h1 : w = P[i]'(by omega) ∨ w = P[i + 1]'hi := by simpa using hw1
    have h2 : w = P[j]'(by omega) ∨ w = P[j + 1]'hj := by simpa using hw2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      (have := idx_eq hnd (by omega) (by omega) h; omega)
  have hneE : ∀ (i j : ℕ) (hi : i + 1 < P.length) (hj : j + 1 < P.length), i ≠ j →
      s(P[i]'(by omega), P[i + 1]'hi) ≠ s(P[j]'(by omega), P[j + 1]'hj) := by
    intro i j hi hj hij hcon
    rcases Sym2.eq_iff.mp hcon with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hij (idx_eq hnd (by omega) (by omega) h1)
    · have k1 := idx_eq hnd (show i < P.length by omega) (show j + 1 < P.length by omega) h1
      have k2 := idx_eq hnd (show i + 1 < P.length by omega) (show j < P.length by omega) h2
      omega
  have hGadj : ∀ (e f : Sym2 (Fin n)) (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet) (w : Fin n),
      e ≠ f → w ∈ e → w ∈ f → G.Adj (↑(φ ⟨e, he⟩) : V) (↑(φ ⟨f, hf⟩) : V) :=
    fun _ _ _ _ w hne hwe hwf => φ.map_adj_iff.mpr
      (SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun h => hne (congrArg Subtype.val h), w, hwe, hwf⟩)
  have hGnadj : ∀ (e f : Sym2 (Fin n)) (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet),
      DisjointEdges e f → ¬ G.Adj (↑(φ ⟨e, he⟩) : V) (↑(φ ⟨f, hf⟩) : V) := by
    intro _ _ _ _ hdisj hc
    obtain ⟨-, w, hw1, hw2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (φ.map_adj_iff.mp hc)
    exact hdisj w ⟨hw1, hw2⟩
  have hzneq : ∀ (e f : Sym2 (Fin n)) (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet), e ≠ f →
      (↑(φ ⟨e, he⟩) : V) ≠ (↑(φ ⟨f, hf⟩) : V) := fun _ _ _ _ hne hcon =>
    hne (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext hcon)))
  have hA23 : G.Adj z2 z3 := hGadj _ _ he2e he3e (P[3]'(by omega))
    (hneE 2 3 (by omega) (by omega) (by omega)) (by simp) (by simp)
  have hA21 : G.Adj z2 z1 := hGadj _ _ he2e he1e (P[2]'(by omega))
    (hneE 2 1 (by omega) (by omega) (by omega)) (by simp) (by simp)
  have hA01 : G.Adj z0 z1 := hGadj _ _ he0e he1e (P[1]'(by omega))
    (hneE 0 1 (by omega) (by omega) (by omega)) (by simp) (by simp)
  have hN20 : ¬ G.Adj z2 z0 :=
    hGnadj _ _ he2e he0e (fun w hw => hdisjE 0 2 (by omega) (by omega) (by omega) w ⟨hw.2, hw.1⟩)
  have hN03 : ¬ G.Adj z0 z3 := hGnadj _ _ he0e he3e (hdisjE 0 3 (by omega) (by omega) (by omega))
  have hN31 : ¬ G.Adj z3 z1 :=
    hGnadj _ _ he3e he1e (fun w hw => hdisjE 1 3 (by omega) (by omega) (by omega) w ⟨hw.2, hw.1⟩)
  have hD20 : z2 ≠ z0 := hzneq _ _ he2e he0e (hneE 2 0 (by omega) (by omega) (by omega))
  have hD23 : z2 ≠ z3 := hzneq _ _ he2e he3e (hneE 2 3 (by omega) (by omega) (by omega))
  have hD21 : z2 ≠ z1 := hzneq _ _ he2e he1e (hneE 2 1 (by omega) (by omega) (by omega))
  have hD03 : z0 ≠ z3 := hzneq _ _ he0e he3e (hneE 0 3 (by omega) (by omega) (by omega))
  have hD01 : z0 ≠ z1 := hzneq _ _ he0e he1e (hneE 0 1 (by omega) (by omega) (by omega))
  have hD31 : z3 ≠ z1 := hzneq _ _ he3e he1e (hneE 3 1 (by omega) (by omega) (by omega))
  refine ⟨⟨isPathList_quad ((G.compl_adj _ _).mpr ⟨hD20, hN20⟩)
    ((G.compl_adj _ _).mpr ⟨hD03, hN03⟩) ((G.compl_adj _ _).mpr ⟨hD31, hN31⟩)
    (fun h => ((G.compl_adj _ _).mp h).2 hA23) (fun h => ((G.compl_adj _ _).mp h).2 hA21)
    (fun h => ((G.compl_adj _ _).mp h).2 hA01) (by simp [hD20, hD23, hD21, hD03, hD01, hD31]),
    rfl, rfl⟩, hD20, hD23, hD21, hD03, hD01, hD31⟩

omit [DecidableEq V] [Fintype V] in
/-- A five-vertex track whose outer edges are `Y`-complete and inner edges lie in `X₁` and `X₂`
completes the even antipath `Q` into an odd antihole, contradicting that `G` is Berge. -/
private theorem false_of_len_five_extra_edges (hG : IsBerge G)
    {Y : Set V} (hYK : ∀ y ∈ Y, y ∉ K) {y₁ y₂ : V} {Q : List V}
    (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y)
    (hQeven : Even (pathLength Q)) {P : List (Fin n)} (hnd : P.Nodup) (hlen5 : P.length = 5)
    (E0 : s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y)
    (E1 : s(P[1]'(by omega), P[2]'(by omega)) ∈ extraEdges G H K φ Y y₁)
    (E2 : s(P[2]'(by omega), P[3]'(by omega)) ∈ extraEdges G H K φ Y y₂)
    (E3 : s(P[3]'(by omega), P[4]'(by omega)) ∈ completeEdges G H K φ Y) : False := by
  classical
  obtain ⟨he0e, hcp0⟩ := E0
  obtain ⟨⟨he1e, hcp1⟩, hn1⟩ := E1
  obtain ⟨⟨he2e, hcp2⟩, hn2⟩ := E2
  obtain ⟨he3e, hcp3⟩ := E3
  set z0 : V := (↑(φ ⟨s(P[0]'(by omega), P[1]'(by omega)), he0e⟩) : V)
  set z1 : V := (↑(φ ⟨s(P[1]'(by omega), P[2]'(by omega)), he1e⟩) : V)
  set z2 : V := (↑(φ ⟨s(P[2]'(by omega), P[3]'(by omega)), he2e⟩) : V)
  set z3 : V := (↑(φ ⟨s(P[3]'(by omega), P[4]'(by omega)), he3e⟩) : V)
  have hz0K : z0 ∈ K := (φ ⟨_, he0e⟩).2
  have hz1K : z1 ∈ K := (φ ⟨_, he1e⟩).2
  have hz2K : z2 ∈ K := (φ ⟨_, he2e⟩).2
  have hz3K : z3 ∈ K := (φ ⟨_, he3e⟩).2
  obtain ⟨hRpath, hD20, hD23, hD21, hD03, hD01, hD31⟩ :=
    four_vertex_antipath_of_len_five (φ := φ) hnd hlen5 (he0e := he0e) (he1e := he1e)
      (he2e := he2e) (he3e := he3e)
  have hn1' : ¬ G.Adj z1 y₁ := fun hcon => hn1 ⟨he1e, fun x hx =>
    if hxy : x = y₁ then hxy ▸ hcon else hcp1 x ⟨hx, by simpa using hxy⟩⟩
  have hn2' : ¬ G.Adj z2 y₂ := fun hcon => hn2 ⟨he2e, fun x hx =>
    if hxy : x = y₂ then hxy ▸ hcon else hcp2 x ⟨hx, by simpa using hxy⟩⟩
  have hdisjQ : ∀ x ∈ Q, x ∉ [z2, z0, z3, z1] := fun x hx hmem => by
    have hxK : x ∉ K := hYK x ((hQY x).mp hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hxK hz2K
    · exact hxK hz0K
    · exact hxK hz3K
    · exact hxK hz1K
  have hcross : ∀ x ∈ Q, ∀ y ∈ [z2, z0, z3, z1],
      (Gᶜ.Adj x y ↔ (x = y₂ ∧ y = z2) ∨ (x = y₁ ∧ y = z1)) := by
    intro x hx y hy
    have hxY : x ∈ Y := (hQY x).mp hx
    have hxK : x ∉ K := hYK x hxY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · by_cases hxy : x = y₂
      · subst hxy
        exact iff_of_true ((G.compl_adj _ _).mpr ⟨fun h => hxK (h ▸ hz2K), fun h => hn2' h.symm⟩)
          (Or.inl ⟨rfl, rfl⟩)
      · exact iff_of_false (fun hc => hc.2 (hcp2 x ⟨hxY, by simpa using hxy⟩).symm)
          (fun h => h.elim (fun h => hxy h.1) (fun h => hD21 h.2))
    · exact iff_of_false (fun hc => hc.2 (hcp0 x hxY).symm)
        (fun h => h.elim (fun h => hD20 h.2.symm) (fun h => hD01 h.2))
    · exact iff_of_false (fun hc => hc.2 (hcp3 x hxY).symm)
        (fun h => h.elim (fun h => hD23 h.2.symm) (fun h => hD31 h.2))
    · by_cases hxy : x = y₁
      · subst hxy
        exact iff_of_true ((G.compl_adj _ _).mpr ⟨fun h => hxK (h ▸ hz1K), fun h => hn1' h.symm⟩)
          (Or.inr ⟨rfl, rfl⟩)
      · exact iff_of_false (fun hc => hc.2 (hcp1 x ⟨hxY, by simpa using hxy⟩).symm)
          (fun h => h.elim (fun h => hD21 h.2.symm) (fun h => hxy h.1))
  have heven := hG.even_of_isHoleList_compl (glue_hole hQ hRpath hdisjQ hcross (by simp))
  simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at heven
  rw [Nat.even_iff] at heven
  have hQpos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQ.ne_nil
  have hple : Even (pathLength Q) := hQeven
  rw [pathLength, Nat.even_iff] at hple
  omega

omit [DecidableEq V] [Fintype V] in
/-- A track with `Y`-complete end edges, non-complete internal edges, and consecutive edges at an
even internal index `c` lying in `X₁` and `X₂` yields a contradiction. -/
private theorem endgame_contra [Finite V] (hG : IsBerge G)
    (Y : Set V) (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q))
    (h8 : ∀ h₁ h₂ : Sym2 (Fin n), h₁ ∈ extraEdges G H K φ Y y₁ →
      h₂ ∈ extraEdges G H K φ Y y₂ → MeetEdges h₁ h₂)
    (P : List (Fin n)) (hP : IsTrackList H P) (hPlen : 5 ≤ P.length)
    (hpar : P.length % 2 = 1)
    (he0 : s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y)
    (hel : s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega))
      ∈ completeEdges G H K φ Y)
    (hint : ∀ m : ℕ, 1 ≤ m → ∀ _hm : m + 2 < P.length,
      s(P[m]'(by omega), P[m + 1]'(by omega)) ∉ completeEdges G H K φ Y)
    (c : ℕ) (hc2 : 2 ≤ c) (hcP : c + 3 ≤ P.length) (hceven : c % 2 = 0)
    (hem : s(P[c - 1]'(by omega), P[c]'(by omega)) ∈ extraEdges G H K φ Y y₁)
    (hep : s(P[c]'(by omega), P[c + 1]'(by omega)) ∈ extraEdges G H K φ Y y₂) : False := by
  have := Fintype.ofFinite V
  classical
  have hnd : P.Nodup := hP.nodup
  obtain ⟨_, _, hanti₁, hanti₂⟩ := anticonnected_diff_ends hQ hQY hy
  have hYK : ∀ y ∈ Y, y ∉ K := fun y hy => (hYmajor y hy).1
  have hc : c = 2 := by
    by_contra hne
    refine prefix_sub_contra hG (Y \ {y₁}) hanti₁ (fun y hy => hYK y hy.1) P hP c (by omega)
      hceven (by omega) (CE_mono _ _ Set.sdiff_subset he0) (by rw [CE_diff_eq]; exact Or.inr hem)
      ?_ (s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)))
      (CE_mono _ _ Set.sdiff_subset hel) ?_
    · intro m hm1 hm2; rw [CE_diff_eq]
      rintro (h | h)
      · exact hint m hm1 (by omega) h
      · have := meet_indices hnd (show m + 1 < P.length by omega)
          (show c + 1 < P.length by omega) (h8 _ _ h hep); omega
    · intro m hm1 hm2 hmeet
      have hmeet' : MeetEdges (s(P[P.length - 2]'(by omega), P[(P.length - 2) + 1]'(by omega)))
          (s(P[m]'(by omega), P[m + 1]'(by omega))) := by
        rw [geq P (show (P.length - 2) + 1 = P.length - 1 by omega) (by omega) (by omega)]
        exact hmeet
      have := meet_indices hnd (show P.length - 2 + 1 < P.length by omega)
        (show m + 1 < P.length by omega) hmeet'; omega
  have hlen5 : P.length = 5 := by
    by_contra hne
    refine suffix_sub_contra hG (Y \ {y₂}) hanti₂ (fun y hy => hYK y hy.1) P hP c (by omega)
      (by omega) (CE_mono _ _ Set.sdiff_subset hel) (by rw [CE_diff_eq]; exact Or.inr hep)
      ?_ (s(P[0]'(by omega), P[1]'(by omega))) (CE_mono _ _ Set.sdiff_subset he0) ?_
    · intro m hm1 hm2; rw [CE_diff_eq]
      rintro (h | h)
      · exact hint m (by omega) (by omega) h
      · have hmeet' : MeetEdges (s(P[c - 1]'(by omega), P[(c - 1) + 1]'(by omega)))
            (s(P[m]'(by omega), P[m + 1]'(by omega))) := by
          rw [geq P (show (c - 1) + 1 = c by omega) (by omega) (by omega)]
          exact h8 _ _ hem h
        have := meet_indices hnd (show c - 1 + 1 < P.length by omega)
          (show m + 1 < P.length by omega) hmeet'; omega
    · intro m hm1 hm2 hmeet
      have := meet_indices hnd (show 0 + 1 < P.length by omega)
        (show m + 1 < P.length by omega) hmeet; omega
  refine false_of_len_five_extra_edges hG hYK hQ hQY hQeven hnd hlen5 he0 ?_ ?_ ?_
  · rw [geq P (show (1 : ℕ) = c - 1 by omega) (by omega) (by omega),
      geq P (show (2 : ℕ) = c by omega) (by omega) (by omega)]; exact hem
  · rw [geq P (show (2 : ℕ) = c by omega) (by omega) (by omega),
      geq P (show (3 : ℕ) = c + 1 by omega) (by omega) (by omega)]; exact hep
  · rw [geq P (show (3 : ℕ) = P.length - 2 by omega) (by omega) (by omega),
      geq P (show (4 : ℕ) = P.length - 1 by omega) (by omega) (by omega)]; exact hel

/-- If `a ∈ e` for an unordered pair `e`, then `e = s(a, b)` for some `b`. -/
private theorem sym2_mem_split {W : Type*} (a : W) (e : Sym2 W) : a ∈ e → ∃ b, e = s(a, b) := by
  induction e using Sym2.ind with
  | _ u v =>
    intro h
    rcases Sym2.mem_iff.mp h with rfl | rfl
    · exact ⟨v, rfl⟩
    · exact ⟨u, Sym2.eq_swap⟩

omit [DecidableEq V] [Fintype V] in
/-- A `Y'`-complete chord edge `f = s(P[i], P[j])` avoiding the two penultimate vertices of `P`
contradicts the prefix- or suffix-jump lemma. -/
private theorem false_of_chord_edge_on_track [Finite V] (hG : IsBerge G)
    (col : H.Coloring (Fin 2)) (Y' : Set V) (hY'anti : AnticonnectedSet G Y')
    (hY'K : ∀ y ∈ Y', y ∉ K) (P : List (Fin n)) (hP : IsTrackList H P) (hlen : 5 ≤ P.length)
    (hpar : P.length % 2 = 1)
    (he0 : s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y')
    (hel : s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)) ∈ completeEdges G H K φ Y')
    (hint : ∀ m : ℕ, 1 ≤ m → ∀ _hm : m + 2 < P.length,
      s(P[m]'(by omega), P[m + 1]'(by omega)) ∉ completeEdges G H K φ Y')
    {f : Sym2 (Fin n)} (hf : f ∈ completeEdges G H K φ Y')
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length) (hij : i < j)
    (hi1 : i ≠ 1) (hj1 : j ≠ 1) (hi2 : i ≠ P.length - 2) (hj2 : j ≠ P.length - 2)
    (hfij : f = s(P[i]'hi, P[j]'hj)) : False := by
  have hnd : P.Nodup := hP.nodup
  have hadjij : H.Adj (P[i]'hi) (P[j]'hj) :=
    (SimpleGraph.mem_edgeSet H).mp (hfij ▸ hf.1)
  have hcolne : (col (P[i]'hi) : ℕ) ≠ (col (P[j]'hj) : ℕ) := fun h =>
    col.valid hadjij (Fin.val_injective h)
  have hci := track_color col hP i hi (by omega)
  have hcj := track_color col hP j hj (by omega)
  have hi2' := (col (P[i]'hi)).isLt
  have hj2' := (col (P[j]'hj)).isLt
  have hparij : (j - i) % 2 = 1 := by omega
  rcases (by omega : i % 2 = 1 ∨ (P.length - 1 - j) % 2 = 1) with hodd | hodd
  · refine prefix_jump_contra hG Y' hY'anti hY'K P hP hlen he0 hel hint i (by omega) hodd
      (by omega) (P[j]'hj) hadjij (fun k' hk' hk'i hc => by
        have := idx_eq hnd hk' hj hc; omega) (by rw [← hfij]; exact hf)
  · refine suffix_jump_contra hG Y' hY'anti hY'K P hP hlen he0 hel hint j (by omega)
      (by omega) hodd (P[i]'hi) hadjij.symm (fun k' hk' hk'j hc => by
        have := idx_eq hnd hk' hi hc; omega) (by rw [Sym2.eq_swap, ← hfij]; exact hf)

omit [DecidableEq V] [Fintype V] in
/-- When a `Y'`-complete edge `s(P[c], z)` meets `P` only at an internal non-penultimate vertex
`P[c]`, the index `c` is even, `Y' = Y`, and the two incident edges of `P` split between `X₁` and
`X₂`. -/
private theorem false_of_pending_edge_on_track [Finite V] (hG : IsBerge G)
    (Y : Set V) (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂) (hQeven : Even (pathLength Q))
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂)
    (Y' : Set V) (hY'cases : Y' = Y ∨ Y' = Y \ {y₁} ∨ Y' = Y \ {y₂})
    (hY'anti : AnticonnectedSet G Y') (hY'K : ∀ y ∈ Y', y ∉ K)
    (P : List (Fin n)) (hP : IsTrackList H P) (hlen : 5 ≤ P.length) (hpar : P.length % 2 = 1)
    (he0 : s(P[0]'(by omega), P[1]'(by omega)) ∈ completeEdges G H K φ Y')
    (hel : s(P[P.length - 2]'(by omega), P[P.length - 1]'(by omega)) ∈ completeEdges G H K φ Y')
    (hint : ∀ m : ℕ, 1 ≤ m → ∀ _hm : m + 2 < P.length,
      s(P[m]'(by omega), P[m + 1]'(by omega)) ∉ completeEdges G H K φ Y')
    {c : ℕ} (hclt : c < P.length) (hc2 : 2 ≤ c) (hc3 : c + 3 ≤ P.length)
    {z : Fin n} (hzP : z ∉ P) (hadjz : H.Adj (P[c]'hclt) z)
    (hfCE : s(P[c]'hclt, z) ∈ completeEdges G H K φ Y') : False := by
  have := Fintype.ofFinite V
  classical
  have hnd : P.Nodup := hP.nodup
  obtain ⟨hy₁Y, hy₂Y, hanti₁, hanti₂⟩ := anticonnected_diff_ends hQ hQY hy
  have hzne : ∀ (k' : ℕ) (hk' : k' < P.length), P[k']'hk' ≠ z :=
    fun k' hk' hcon' => hzP (hcon' ▸ List.getElem_mem hk')
  have hceven : c % 2 = 0 := by
    by_contra hodd
    exact prefix_jump_contra hG Y' hY'anti hY'K P hP hlen he0 hel hint c (by omega)
      (by omega) (by omega) z hadjz (fun k' hk' _ => hzne k' hk') hfCE
  have hep0 : s(P[c]'hclt, P[c + 1]'(by omega)) ∉ completeEdges G H K φ Y' :=
    hint c (by omega) (by omega)
  have hem1 : s(P[c - 1]'(by omega), P[c]'hclt) ∉ completeEdges G H K φ Y' := by
    rw [geq P (show c = (c - 1) + 1 by omega) hclt (by omega)]
    exact hint (c - 1) (by omega) (by omega)
  have hadjm : H.Adj (P[c - 1]'(by omega)) (P[c]'hclt) := by
    have := hP.adj (c - 1) (by omega)
    rwa [geq P (show (c - 1) + 1 = c by omega) (by omega) hclt] at this
  have hadjp : H.Adj (P[c]'hclt) (P[c + 1]'(by omega)) := hP.adj c (by omega)
  have hbranch : (P[c]'hclt) ∈ branchVertices H :=
    branchVertex_of_three hadjm.symm hadjp hadjz
      (fun h => by have := idx_eq hnd (show c - 1 < P.length by omega)
                     (show c + 1 < P.length by omega) h; omega)
      (fun h => hzne (c - 1) (by omega) h) (fun h => hzne (c + 1) (by omega) h)
  have hIm : s(P[c - 1]'(by omega), P[c]'hclt) ∈ incidentEdges H (P[c]'hclt) :=
    ⟨(SimpleGraph.mem_edgeSet H).mpr hadjm, by simp⟩
  have hIp : s(P[c]'hclt, P[c + 1]'(by omega)) ∈ incidentEdges H (P[c]'hclt) :=
    ⟨(SimpleGraph.mem_edgeSet H).mpr hadjp, by simp⟩
  have hEne : s(P[c - 1]'(by omega), P[c]'hclt) ≠ s(P[c]'hclt, P[c + 1]'(by omega)) := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := idx_eq hnd (show c - 1 < P.length by omega) hclt h1; omega
    · have := idx_eq hnd (show c - 1 < P.length by omega) (show c + 1 < P.length by omega) h1; omega
  have hY'eq : Y' = Y := by
    have hsat : ∀ y : V, y ∈ Y → Y' = Y \ {y} → False := fun y hyY hY'y => by
      rw [hY'y] at hY'anti hem1 hep0
      exact hEne (hmin _ (Set.sdiff_singleton_ssubset.mpr hyY) hY'anti _ hbranch
        ⟨hIm, hem1⟩ ⟨hIp, hep0⟩)
    rcases hY'cases with h | h | h
    · exact h
    · exact (hsat y₁ hy₁Y h).elim
    · exact (hsat y₂ hy₂Y h).elim
  rw [hY'eq] at he0 hel hint hem1 hep0
  have hgetX : ∀ y : V, y ∈ Y → AnticonnectedSet G (Y \ {y}) →
      s(P[c - 1]'(by omega), P[c]'hclt) ∈ extraEdges G H K φ Y y ∨
      s(P[c]'hclt, P[c + 1]'(by omega)) ∈ extraEdges G H K φ Y y := fun y hyY hantiy => by
    by_contra hcon'
    obtain ⟨hm', hp'⟩ := not_or.mp hcon'
    exact hEne (hmin _ (Set.sdiff_singleton_ssubset.mpr hyY) hantiy _ hbranch
      ⟨hIm, fun hm => hm' ⟨hm, hem1⟩⟩ ⟨hIp, fun hp => hp' ⟨hp, hep0⟩⟩)
  obtain ⟨-, -, -, -, -, hdisj₁₂, -, -⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  rcases hgetX y₁ hy₁Y hanti₁ with h₁ | h₁ <;> rcases hgetX y₂ hy₂Y hanti₂ with h₂ | h₂
  · exact absurd h₂ (Set.disjoint_left.mp hdisj₁₂ h₁)
  · exact endgame_contra hG Y hYmajor y₁ y₂ Q hQ hQY hy hQeven h8 P hP hlen hpar
      he0 hel hint c hc2 hc3 hceven h₁ h₂
  · refine endgame_contra hG Y hYmajor y₂ y₁ Q.reverse (isPathFrom_reverse hQ)
      (fun v => by rw [List.mem_reverse]; exact hQY v) hy.symm
      (by rwa [pathLength_reverse])
      (fun a b ha hb hd => h8 b a hb ha (fun w hw => hd w ⟨hw.2, hw.1⟩))
      P hP hlen hpar he0 hel hint c hc2 hc3 hceven h₂ h₁
  · exact absurd h₂ (Set.disjoint_left.mp hdisj₁₂ h₁)

end Shapes

/-- When `Q` is even, `ExtraEdgesMeet` implies `PenultimateIncidence`. -/
theorem penultimateIncidence_of_extraEdgesMeet
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q))
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂) :
    PenultimateIncidence G H K φ Y y₁ y₂ := by
  have := Fintype.ofFinite V
  classical
  intro Y' hY'cases P hP hlen heven he0 hel hint f hf
  by_contra hcon
  obtain ⟨hb1, hbl⟩ := not_or.mp hcon
  have hpar : P.length % 2 = 1 := by rw [trackLength, Nat.even_iff] at heven; omega
  have hYK : ∀ y ∈ Y, y ∉ K := fun y hy' => (hYmajor y hy').1
  obtain ⟨_, _, hanti₁, hanti₂⟩ := anticonnected_diff_ends hQ hQY hy
  have hY'sub : Y' ⊆ Y := by
    rcases hY'cases with rfl | rfl | rfl
    · exact subset_rfl
    · exact Set.sdiff_subset
    · exact Set.sdiff_subset
  have hY'anti : AnticonnectedSet G Y' := by
    rcases hY'cases with rfl | rfl | rfl
    · exact hYanti
    · exact hanti₁
    · exact hanti₂
  have hY'K : ∀ y ∈ Y', y ∉ K := fun y hy' => hYK y (hY'sub hy')
  obtain ⟨k, hk1, hk2, hmeet⟩ :=
    two_two_track G hG φ Y' hY'anti hY'K P hP hlen hpar he0 hel hint f hf
  obtain ⟨w, hwf, hwe⟩ : ∃ w : Fin n, w ∈ f ∧ w ∈ s(P[k]'(by omega), P[k + 1]'(by omega)) := by
    by_contra hcon'; exact hmeet (fun w hw => hcon' ⟨w, hw⟩)
  obtain ⟨c, hclt, hc1, hc2, hcf⟩ : ∃ c : ℕ, ∃ hclt : c < P.length,
      1 ≤ c ∧ c + 2 ≤ P.length ∧ P[c]'hclt ∈ f := by
    have h2 : w = P[k]'(by omega) ∨ w = P[k + 1]'(by omega) := by simpa using hwe
    rcases h2 with rfl | rfl
    · exact ⟨k, by omega, hk1, by omega, hwf⟩
    · exact ⟨k + 1, by omega, by omega, by omega, hwf⟩
  have hcne1 : c ≠ 1 := by rintro rfl; exact hb1 hcf
  have hcnel : c ≠ P.length - 2 := by rintro rfl; exact hbl hcf
  obtain ⟨z, hfz⟩ := sym2_mem_split (P[c]'hclt) f hcf
  have hadjz : H.Adj (P[c]'hclt) z := (SimpleGraph.mem_edgeSet H).mp (hfz ▸ hf.1)
  have hfCE : s(P[c]'hclt, z) ∈ completeEdges G H K φ Y' := by rw [← hfz]; exact hf
  obtain ⟨col⟩ := hsub.2
  by_cases hzP : z ∈ P
  · obtain ⟨d, hd, hdz⟩ := List.mem_iff_getElem.mp hzP
    have hdc : d ≠ c := by rintro rfl; exact H.irrefl (hdz ▸ hadjz)
    have hd1 : d ≠ 1 := by rintro rfl; exact hb1 (by rw [hfz, hdz]; simp)
    have hd2 : d ≠ P.length - 2 := by rintro rfl; exact hbl (by rw [hfz, hdz]; simp)
    rcases Nat.lt_or_ge c d with hlt | hge
    · exact false_of_chord_edge_on_track hG col Y' hY'anti hY'K P hP hlen hpar he0 hel hint
        hf hclt hd hlt hcne1 hd1 hcnel hd2 (by rw [hfz, hdz])
    · exact false_of_chord_edge_on_track hG col Y' hY'anti hY'K P hP hlen hpar he0 hel hint
        hf hd hclt (by omega) hd1 hcne1 hd2 hcnel (by rw [hfz, hdz, Sym2.eq_swap])
  · exact false_of_pending_edge_on_track hG Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQeven h8 Y'
      hY'cases hY'anti hY'K P hP hlen hpar he0 hel hint hclt (by omega) (by omega) hzP hadjz hfCE

end PaperLib.PerfectGraph
