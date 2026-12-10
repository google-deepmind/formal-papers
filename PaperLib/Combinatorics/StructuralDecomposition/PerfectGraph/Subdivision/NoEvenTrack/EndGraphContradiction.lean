/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.EndGraphConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.CrossingEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.DeleteEdgeEndsConnected
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.InternalVertexTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.OuterVertexTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.TrackListFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Finishing the argument on the six ends

This file treats the configuration where `a k` is joined in `K` to `b k` and to `b j`, `a i` is
joined to `b k`, and there are no other edges of `K` at `a k` or `b k`. Since `A` is a largest
connected set and `H` minus the ends of `x k` is connected, some edge of `X` leaves a part of `A`.
This gives three tracks with a common end that contradict `no_three_marked_tracks_at_vertex`.

## Main results

* `false_of_endGraph_configuration`: the final configuration is impossible

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- A track in `H \ X` joining the two ends of a marked edge has at least three vertices. -/
private theorem length_ge_three_of_kAdj_marked {H : SimpleGraph W} {X : Set (Sym2 W)}
    {P3 : List W} {u v : W} (hP3t : IsTrackFrom (H.deleteEdges X) P3 u v)
    (huv : u ≠ v) (hX : s(u, v) ∈ X) : 3 ≤ P3.length := by
  have hP3ne : 0 < P3.length := List.length_pos_of_ne_nil hP3t.1.1
  have hP30 : P3[0]'hP3ne = u := getElem_zero_eq_of_head?_eq_some hP3t.2.1 hP3ne
  have hP3l : P3[P3.length - 1]'(by omega) = v :=
    getElem_length_sub_one_eq_of_getLast?_eq_some hP3t.2.2 hP3ne
  by_contra hc
  rcases Nat.lt_or_ge P3.length 2 with h1 | h1
  · refine huv ?_
    rw [← hP30, ← hP3l]
    exact getElem_eq_of_index_eq P3 (by omega) hP3ne (by omega)
  · refine edge_not_mem_of_delete hP3t.1 (n := 0) (by omega) ?_
    have e1 : P3[0 + 1]'(by omega) = v := by
      rw [← hP3l]
      exact getElem_eq_of_index_eq P3 (by omega) (by omega) (by omega)
    rw [hP30, e1]
    exact hX

omit [DecidableEq W] [Fintype W] in
/-- The component `S` of `A \ {a k, b k}` containing the interior of `P3` contains no terminal. -/
private theorem notMem_terminals_of_mem_interior_component [Finite W]
    {H : SimpleGraph W} {X : Set (Sym2 W)} {A S : Set W} {x : Fin 3 → Sym2 W}
    {a b : Fin 3 → W} (hs : EndGraphFacts H X A x a b) {k : Fin 3}
    {P3 : List W} (hP3t : IsTrackFrom (H.deleteEdges X) P3 (a k) (b k))
    (hP3A : ∀ z ∈ P3, z ∈ A)
    (hP3T : ∀ z ∈ P3, z ∈ Terminals x → z = a k ∨ z = b k)
    (hlen3 : 3 ≤ P3.length)
    (hSconn : ConnectedSet (H.deleteEdges X) S) (hs0S : P3[1]'(by omega) ∈ S)
    (hSA : ∀ z ∈ S, z ∈ A) (hakS : a k ∉ S) (hbkS : b k ∉ S) :
    ∀ z ∈ S, z ∉ Terminals x := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨⟨hP3ne_nil, hP3nd, -⟩, hP3head, hP3last⟩ := id hP3t
  have hP3ne : 0 < P3.length := List.length_pos_of_ne_nil hP3ne_nil
  have hP30 : P3[0]'hP3ne = a k := getElem_zero_eq_of_head?_eq_some hP3head hP3ne
  have hP3l : P3[P3.length - 1]'(by omega) = b k :=
    getElem_length_sub_one_eq_of_getLast?_eq_some hP3last hP3ne
  intro t0 ht0S ht0T
  obtain ⟨p, ⟨hpP3, hpS⟩, t, ⟨htS, htT⟩, R, hRt, hRS, hRcleanA, hRcleanB⟩ :=
    exists_track_meeting_sets_only_at_ends (H.deleteEdges X) S
      {z | z ∈ P3 ∧ z ∈ S} {z | z ∈ S ∧ z ∈ Terminals x} hSconn
      ⟨P3[1]'(by omega), List.getElem_mem (by omega), hs0S⟩ ⟨t0, ht0S, ht0T⟩
      (fun _ hz => hz.2) (fun _ hz => hz.1)
  obtain ⟨n, hn, hpn⟩ := List.mem_iff_getElem.mp hpP3
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have hpa : p = a k := by
        rw [← hpn, ← hP30]
        exact getElem_eq_of_index_eq P3 h hn hP3ne
      exact hakS (hpa ▸ hpS)
    · exact h
  have hnl : n < P3.length - 1 := by
    rcases lt_or_eq_of_le (by omega : n ≤ P3.length - 1) with h | h
    · exact h
    · exfalso
      have hpb : p = b k := by
        rw [← hpn, ← hP3l]
        exact getElem_eq_of_index_eq P3 h hn (by omega)
      exact hbkS (hpb ▸ hpS)
  have hPre : IsTrackFrom (H.deleteEdges X) (trackSlice P3 0 n) (a k) p := by
    have h := isTrackFrom_trackSlice (i := 0) (j := n) hP3t.1 hn (Nat.zero_le _)
    rwa [hP30, hpn] at h
  have hSuf : IsTrackFrom (H.deleteEdges X) (trackSlice P3 n (P3.length - 1)) p (b k) := by
    have h := isTrackFrom_trackSlice (i := n) (j := P3.length - 1) hP3t.1
      (by omega : P3.length - 1 < P3.length) (by omega)
    rwa [hP3l, hpn] at h
  have hcommon1 : ∀ z : W, z ∈ trackSlice P3 0 n → z ∈ R → z = p := fun z h1 h2 =>
    hRcleanA z h2 ⟨mem_of_mem_trackSlice h1, hRS z h2⟩
  have hcommon2 : ∀ z : W, z ∈ R.reverse → z ∈ trackSlice P3 n (P3.length - 1) → z = p :=
    fun z h1 h2 =>
      hRcleanA z (List.mem_reverse.mp h1) ⟨mem_of_mem_trackSlice h2, hRS z (List.mem_reverse.mp h1)⟩
  obtain ⟨hQ1, hQ1mem⟩ :=
    isTrackFrom_append_tail (H.deleteEdges X) (trackSlice P3 0 n) R (a k) p t hPre hRt hcommon1
  obtain ⟨hQ2, hQ2mem⟩ :=
    isTrackFrom_append_tail (H.deleteEdges X) R.reverse (trackSlice P3 n (P3.length - 1)) t p (b k)
      (isTrackFrom_reverse hRt) hSuf hcommon2
  have hbkPre : b k ∉ trackSlice P3 0 n := by
    intro h
    obtain ⟨r, hr, -, hrn, hrb⟩ := (mem_trackSlice_iff hn (Nat.zero_le n)).mp h
    have hrr : r = P3.length - 1 := hP3nd.getElem_inj_iff.mp (by rw [hrb, hP3l])
    omega
  have hakSuf : a k ∉ trackSlice P3 n (P3.length - 1) := by
    intro h
    obtain ⟨r, hr, hnr, -, hra⟩ :=
      (mem_trackSlice_iff (by omega : P3.length - 1 < P3.length) (by omega)).mp h
    have hrr : r = 0 := hP3nd.getElem_inj_iff.mp (by rw [hra, hP30])
    omega
  have hKleft : KAdj H X A x (a k) t := by
    refine ⟨trackSlice P3 0 n ++ R.tail, hQ1, ?_, ?_⟩
    · intro z hz
      rcases hQ1mem z hz with h | h
      · exact hP3A z (mem_of_mem_trackSlice h)
      · exact hSA z (hRS z h)
    · intro z hz hzT
      rcases hQ1mem z hz with h | h
      · rcases hP3T z (mem_of_mem_trackSlice h) hzT with h' | h'
        · exact Or.inl h'
        · exact absurd (h' ▸ h) hbkPre
      · exact Or.inr (hRcleanB z h ⟨hRS z h, hzT⟩)
  have hKright : KAdj H X A x t (b k) := by
    refine ⟨R.reverse ++ (trackSlice P3 n (P3.length - 1)).tail, hQ2, ?_, ?_⟩
    · intro z hz
      rcases hQ2mem z hz with h | h
      · exact hSA z (hRS z (List.mem_reverse.mp h))
      · exact hP3A z (mem_of_mem_trackSlice h)
    · intro z hz hzT
      rcases hQ2mem z hz with h | h
      · exact Or.inl (hRcleanB z (List.mem_reverse.mp h) ⟨hRS z (List.mem_reverse.mp h), hzT⟩)
      · rcases hP3T z (mem_of_mem_trackSlice h) hzT with h' | h'
        · exact absurd (h' ▸ h) hakSuf
        · exact Or.inr h'
  obtain ⟨m, rfl | rfl⟩ := terminal_cases hs htT
  · exact hs.hnoaa k m (Ne.symm fun h => hakS (h ▸ htS)) hKleft
  · exact hs.hnobb m k (fun h => hbkS (h ▸ htS)) hKright

omit [Fintype W] [DecidableEq W] in
/-- A track in `H \ X` inside `A` from a terminal `u` to one cut end `v`, avoiding the other cut
end `w`, is disjoint from any closed component `S ⊆ A \ {v, w}` that contains no terminal. -/
private theorem notMem_component_of_track_to_cut_end
    {H : SimpleGraph W} {X : Set (Sym2 W)} {A S : Set W} {x : Fin 3 → Sym2 W}
    {P : List W} {u v w : W}
    (hPt : IsTrackFrom (H.deleteEdges X) P u v) (hPA : ∀ z ∈ P, z ∈ A)
    (huT : u ∈ Terminals x) (hvT : v ∈ Terminals x) (hwP : w ∉ P)
    (hnoterm : ∀ z ∈ S, z ∉ Terminals x)
    (hSclose : ∀ p, p ∈ S → ∀ q, (q ∈ A ∧ q ≠ v ∧ q ≠ w) → (H.deleteEdges X).Adj p q → q ∈ S) :
    ∀ z ∈ P, z ∉ S := by
  obtain ⟨⟨hPne_nil, hPnd, -⟩, hPhead, hPlast⟩ := id hPt
  have hPne : 0 < P.length := List.length_pos_of_ne_nil hPne_nil
  have hP0 : P[0]'hPne = u := getElem_zero_eq_of_head?_eq_some hPhead hPne
  have hPl : P[P.length - 1]'(by omega) = v :=
    getElem_length_sub_one_eq_of_getLast?_eq_some hPlast hPne
  intro z hz hzS
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hz
  have hml : m ≠ P.length - 1 := by
    intro h
    refine hnoterm _ hzS ?_
    rw [getElem_eq_of_index_eq P h hm (by omega), hPl]
    exact hvT
  have hall : ∀ y : W, y ∈ (trackSlice P 0 m).reverse → y ∈ {z | z ∈ A ∧ z ≠ v ∧ z ≠ w} := by
    intro y hy
    obtain ⟨r, hr, -, hrm, rfl⟩ :=
      (mem_trackSlice_iff hm (Nat.zero_le m)).mp (List.mem_reverse.mp hy)
    refine ⟨hPA _ (List.getElem_mem hr), ?_, ?_⟩
    · intro hcon
      have hrr : r = P.length - 1 := hPnd.getElem_inj_iff.mp (by rw [hcon, hPl])
      omega
    · intro hcon
      exact hwP (hcon ▸ List.getElem_mem hr)
  have htr : IsTrackFrom (H.deleteEdges X) (trackSlice P 0 m).reverse (P[m]'hm) u := by
    have h := isTrackFrom_trackSlice (i := 0) (j := m) hPt.1 hm (Nat.zero_le _)
    rw [hP0] at h
    exact isTrackFrom_reverse h
  have huS : u ∈ S :=
    mem_of_track hSclose htr hall hzS u
      (by
        rw [List.mem_reverse]
        exact (mem_trackSlice_iff hm (Nat.zero_le m)).mpr ⟨0, hPne, le_rfl, Nat.zero_le m, hP0⟩)
  exact hnoterm _ huS huT

omit [DecidableEq W] [Fintype W] in
/-- Builds the maximal connected component `S` of `A \ {a k, b k}` containing the interior of
`P3`. -/
private theorem exists_interior_component_of_track [Finite W]
    {H : SimpleGraph W} {X : Set (Sym2 W)} {A : Set W} {a b : Fin 3 → W} {k : Fin 3}
    {P3 : List W} (hP3t : IsTrackFrom (H.deleteEdges X) P3 (a k) (b k))
    (hP3A : ∀ z ∈ P3, z ∈ A) (hlen3 : 3 ≤ P3.length) :
    ∃ S : Set W,
      S ⊆ {z | z ∈ A ∧ z ≠ a k ∧ z ≠ b k} ∧
      ConnectedSet (H.deleteEdges X) S ∧
      P3[1]'(by omega) ∈ S ∧
      (∀ p ∈ S, ∀ q, q ∈ A ∧ q ≠ a k ∧ q ≠ b k → (H.deleteEdges X).Adj p q → q ∈ S) ∧
      (∀ z ∈ P3, z = a k ∨ z = b k ∨ z ∈ S) := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨⟨hP3ne_nil, hP3nd, -⟩, hP3head, hP3last⟩ := id hP3t
  have hP3ne : 0 < P3.length := List.length_pos_of_ne_nil hP3ne_nil
  have hP30 : P3[0]'hP3ne = a k := getElem_zero_eq_of_head?_eq_some hP3head hP3ne
  have hP3l : P3[P3.length - 1]'(by omega) = b k :=
    getElem_length_sub_one_eq_of_getLast?_eq_some hP3last hP3ne
  have hindexB : ∀ (r : ℕ) (h : r < P3.length), 1 ≤ r → r ≤ P3.length - 2 →
      (P3[r]'h ∈ A ∧ P3[r]'h ≠ a k ∧ P3[r]'h ≠ b k) := by
    intro r h h1 h2
    refine ⟨hP3A _ (List.getElem_mem h), ?_, ?_⟩
    · rw [← hP30]; intro hcon; have := hP3nd.getElem_inj_iff.mp hcon; omega
    · rw [← hP3l]; intro hcon; have := hP3nd.getElem_inj_iff.mp hcon; omega
  set B : Set W := {z | z ∈ A ∧ z ≠ a k ∧ z ≠ b k}
  have hs0B : P3[1]'(by omega) ∈ B := hindexB 1 (by omega) le_rfl (by omega)
  obtain ⟨S, ⟨hSB, hSconn, hSmax⟩, hs0S⟩ := exists_isComponent_mem (H.deleteEdges X) B hs0B
  have hSclose : ∀ p, p ∈ S → ∀ q, q ∈ B → (H.deleteEdges X).Adj p q → q ∈ S := by
    intro p hp q hq hadj
    have hD : ConnectedSet (H.deleteEdges X) (S ∪ {q}) :=
      connectedSet_union_singleton hSconn ⟨p, hp, hadj.symm⟩
    have heq := hSmax (S ∪ {q}) Set.subset_union_left
      (Set.union_subset hSB (Set.singleton_subset_iff.mpr hq)) hD
    rw [← heq]; exact Or.inr rfl
  have hP3S : ∀ z ∈ P3, z = a k ∨ z = b k ∨ z ∈ S := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
    by_cases h0 : r = 0
    · exact Or.inl (by rw [← hP30]; exact getElem_eq_of_index_eq P3 h0 hr hP3ne)
    by_cases hl : r = P3.length - 1
    · exact Or.inr (Or.inl (by rw [← hP3l]; exact getElem_eq_of_index_eq P3 hl hr (by omega)))
    · right; right
      have htr : IsTrackFrom (H.deleteEdges X) (trackSlice P3 1 r)
          (P3[1]'(by omega)) (P3[r]'hr) := isTrackFrom_trackSlice hP3t.1 hr (by omega)
      have hall : ∀ y ∈ trackSlice P3 1 r, y ∈ B := by
        intro y hy
        obtain ⟨t, ht, h1t, htr', rfl⟩ := (mem_trackSlice_iff hr (by omega)).mp hy
        exact hindexB t ht h1t (by omega)
      exact mem_of_track hSclose htr hall hs0S _
        ((mem_trackSlice_iff hr (by omega)).mpr ⟨r, hr, by omega, le_rfl, rfl⟩)
  exact ⟨S, hSB, hSconn, hs0S, hSclose, hP3S⟩

omit [DecidableEq W] [Fintype W] in
/-- A marked crossing edge `s(sw, v)` leaving `S` contradicts the absence of three marked tracks. -/
private theorem false_of_crossing_edge_from_component [Finite W]
    {H : SimpleGraph W} {X : Set (Sym2 W)} {A S : Set W} {x : Fin 3 → Sym2 W}
    {a b : Fin 3 → W} (hxX : ∀ i, x i ∈ X) (hxE : ∀ i, x i ∈ H.edgeSet)
    (hs : EndGraphFacts H X A x a b)
    (hno_three_tracks :
      ¬ ∃ (c a₁ a₂ a₃ : W) (P₁ P₂ P₃ : List W)
          (_h₁ : 2 ≤ P₁.length) (_h₂ : 2 ≤ P₂.length) (_h₃ : 2 ≤ P₃.length),
        IsTrackFrom H P₁ c a₁ ∧ IsTrackFrom H P₂ c a₂ ∧ IsTrackFrom H P₃ c a₃ ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₂ → v = c) ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₃ → v = c) ∧
        (∀ v : W, v ∈ P₂ → v ∈ P₃ → v = c) ∧
        (∃ e ∈ trackEdges P₁, e ∈ X) ∧
        (∃ e ∈ trackEdges P₂, e ∈ X) ∧
        (∃ e ∈ trackEdges P₃, e ∈ X) ∧
        ((s(P₁[0], P₁[1]) ∉ X ∧ s(P₂[0], P₂[1]) ∉ X) ∨
         (s(P₁[0], P₁[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X) ∨
         (s(P₂[0], P₂[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X)))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {P1 P2 P3 : List W}
    (hP1t : IsTrackFrom (H.deleteEdges X) P1 (a i) (b k))
    (hP2t : IsTrackFrom (H.deleteEdges X) P2 (a k) (b j))
    (hP3t : IsTrackFrom (H.deleteEdges X) P3 (a k) (b k))
    (hP1T : ∀ z ∈ P1, z ∈ Terminals x → z = a i ∨ z = b k)
    (hP2T : ∀ z ∈ P2, z ∈ Terminals x → z = a k ∨ z = b j)
    (hlen3 : 3 ≤ P3.length) (hSconn : ConnectedSet (H.deleteEdges X) S)
    (hs0S : P3[1]'(by omega) ∈ S) (hakS : a k ∉ S) (hbkS : b k ∉ S)
    (hP3S : ∀ z ∈ P3, z = a k ∨ z = b k ∨ z ∈ S)
    (hnoterm : ∀ z ∈ S, z ∉ Terminals x) (hP1S : ∀ z ∈ P1, z ∉ S) (hP2S : ∀ z ∈ P2, z ∉ S)
    {sw v : W} (hswS : sw ∈ S) (hvS : v ∉ S) (hvak : v ≠ a k) (hvbk : v ≠ b k)
    (hadjsv : H.Adj sw v) (hXsv : s(sw, v) ∈ X) : False := by
  have := Fintype.ofFinite W
  classical
  have hadjk : H.Adj (a k) (b k) := by have h := hxE k; rw [hs.hab k] at h; exact h
  have hXk : s(a k, b k) ∈ X := by rw [← hs.hab k]; exact hxX k
  have hXk' : s(b k, a k) ∈ X := by rw [Sym2.eq_swap]; exact hXk
  obtain ⟨haa_ik, hab_ik, hba_ik, hbb_ik⟩ := hs.hdist i k hik
  obtain ⟨haa_jk, hab_jk, hba_jk, hbb_jk⟩ := hs.hdist j k hjk
  obtain ⟨haa_ij, hab_ij, hba_ij, hbb_ij⟩ := hs.hdist i j hij
  have hnotP1 : ∀ z : W, z ∈ Terminals x → z ≠ a i → z ≠ b k → z ∉ P1 := fun z hzT h1 h2 hzP =>
    (hP1T z hzP hzT).elim h1 h2
  have hnotP2 : ∀ z : W, z ∈ Terminals x → z ≠ a k → z ≠ b j → z ∉ P2 := fun z hzT h1 h2 hzP =>
    (hP2T z hzP hzT).elim h1 h2
  have hakP1 : a k ∉ P1 := hnotP1 (a k) (term_a hs k) haa_ik.symm (hs.hab_ne k)
  have hbiP1 : b i ∉ P1 := hnotP1 (b i) (term_b hs i) (hs.hab_ne i).symm hbb_ik
  have hbkP2 : b k ∉ P2 := hnotP2 (b k) (term_b hs k) (hs.hab_ne k).symm hbb_jk.symm
  have hajP2 : a j ∉ P2 := hnotP2 (a j) (term_a hs j) haa_jk (hs.hab_ne j)
  have hbiS : b i ∉ S := fun h => hnoterm _ h (term_b hs i)
  have hXi : s(a i, b i) ∈ X := by rw [← hs.hab i]; exact hxX i
  have hXj : s(b j, a j) ∈ X := by rw [Sym2.eq_swap, ← hs.hab j]; exact hxX j
  have hadji : H.Adj (a i) (b i) := by have h := hxE i; rw [hs.hab i] at h; exact h
  have hadjj : H.Adj (b j) (a j) := by have h := hxE j; rw [hs.hab j] at h; exact h.symm
  by_cases hvi : v = a i ∨ v = b i
  · have hvaj : v ≠ a j := by
      rcases hvi with rfl | rfl; exacts [haa_ij, hba_ij]
    have hvT : v ∈ Terminals x := by
      rcases hvi with rfl | rfl; exacts [term_a hs i, term_b hs i]
    have hvP2 : v ∉ P2 := hnotP2 v hvT hvak (by rcases hvi with rfl | rfl; exacts [hab_ij, hbb_ij])
    exact false_of_marked_edge_off_track H X hno_three_tracks
      (isTrackFrom_reverse hP2t) (isTrackFrom_reverse hP3t) hSconn hswS
      (fun z hz => hP2S z (List.mem_reverse.mp hz))
      (fun z hz => hP3S z (List.mem_reverse.mp hz))
      ⟨P3[1]'(by omega), by rw [List.mem_reverse]; exact List.getElem_mem (by omega), hs0S⟩
      hakS hbkS (fun h => hajP2 (List.mem_reverse.mp h)) (fun h => hnoterm _ h (term_a hs j))
      haa_jk hab_jk (fun h => hvP2 (List.mem_reverse.mp h)) hvS hvak hvbk hvaj
      (fun h => hbkP2 (List.mem_reverse.mp h)) hba_jk hXj hXk hXsv hadjj hadjk hadjsv
  · push Not at hvi
    obtain ⟨hvai, hvbi⟩ := hvi
    by_cases hvinP1 : v ∈ P1
    · obtain ⟨m, hm, hvm⟩ := List.mem_iff_getElem.mp hvinP1
      have hP1ne : 0 < P1.length := List.length_pos_of_ne_nil hP1t.1.1
      have hP10 : P1[0]'hP1ne = a i := getElem_zero_eq_of_head?_eq_some hP1t.2.1 hP1ne
      have hP1l : P1[P1.length - 1]'(by omega) = b k :=
        getElem_length_sub_one_eq_of_getLast?_eq_some hP1t.2.2 hP1ne
      have hm0 : m ≠ 0 := fun h =>
        hvai (by rw [← hvm, ← hP10]; exact getElem_eq_of_index_eq P1 h hm hP1ne)
      have hml : m ≠ P1.length - 1 := fun h =>
        hvbk (by rw [← hvm, ← hP1l]; exact getElem_eq_of_index_eq P1 h hm (by omega))
      exact false_of_marked_edge_at_internal_vertex H X hno_three_tracks
        hP1t (by omega : 1 ≤ m) (by omega : m + 1 < P1.length) hbiP1 hakP1 hba_ik
        (fun h => hP1S sw h hswS) (fun hc => hbiS (hc ▸ hswS)) (fun hc => hakS (hc ▸ hswS))
        hXi hXk' (by rw [hvm, Sym2.eq_swap]; exact hXsv) hadji hadjk.symm
        (by rw [hvm]; exact hadjsv.symm)
    · exact false_of_marked_edge_off_track H X hno_three_tracks
        hP1t hP3t hSconn hswS hP1S
        (fun z hz => by
          rcases hP3S z hz with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h))
        ⟨P3[1]'(by omega), List.getElem_mem (by omega), hs0S⟩
        hbkS hakS hbiP1 hbiS hbb_ik hba_ik hvinP1 hvS hvbk hvak hvbi hakP1 hab_ik
        hXi hXk' hXsv hadji hadjk.symm hadjsv

omit [DecidableEq W] [Fintype W] in
/-- Let `A` be a maximal connected set of `H` with the edges of `X` deleted, and let `x` be three
disjoint edges of `X` with ends as in `EndGraphFacts`. Suppose `K` has the edges `a k b k`, `a k b
j` and `a i b k`, and no other edge at `a k` or `b k`. If there are no three tracks as in
`no_three_marked_tracks_at_vertex`, then this situation is impossible. -/
theorem false_of_endGraph_configuration [Finite W]
    (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W))
    (A : Set W) (x : Fin 3 → Sym2 W) (a b : Fin 3 → W)
    (hconn : ConnectedSet (H.deleteEdges X) A)
    (hmaximal : ∀ D : Set W, A ⊆ D → ConnectedSet (H.deleteEdges X) D → D = A)
    (hxX : ∀ i, x i ∈ X) (hxE : ∀ i, x i ∈ H.edgeSet)
    (hs : EndGraphFacts H X A x a b)
    (hno_three_tracks :
      ¬ ∃ (c a₁ a₂ a₃ : W) (P₁ P₂ P₃ : List W)
          (_h₁ : 2 ≤ P₁.length) (_h₂ : 2 ≤ P₂.length) (_h₃ : 2 ≤ P₃.length),
        IsTrackFrom H P₁ c a₁ ∧ IsTrackFrom H P₂ c a₂ ∧ IsTrackFrom H P₃ c a₃ ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₂ → v = c) ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₃ → v = c) ∧
        (∀ v : W, v ∈ P₂ → v ∈ P₃ → v = c) ∧
        (∃ e ∈ trackEdges P₁, e ∈ X) ∧
        (∃ e ∈ trackEdges P₂, e ∈ X) ∧
        (∃ e ∈ trackEdges P₃, e ∈ X) ∧
        ((s(P₁[0], P₁[1]) ∉ X ∧ s(P₂[0], P₂[1]) ∉ X) ∨
         (s(P₁[0], P₁[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X) ∨
         (s(P₂[0], P₂[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X)))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hP₃ : KAdj H X A x (a k) (b k))
    (hP₂ : KAdj H X A x (a k) (b j))
    (hP₁ : KAdj H X A x (a i) (b k)) :
    False := by
  have := Fintype.ofFinite W
  classical
  have hadjk : H.Adj (a k) (b k) := by have h := hxE k; rw [hs.hab k] at h; exact h
  have hXk : s(a k, b k) ∈ X := by rw [← hs.hab k]; exact hxX k
  obtain ⟨haa_ik, -, hba_ik, hbb_ik⟩ := hs.hdist i k hik
  obtain ⟨-, -, -, hbb_jk⟩ := hs.hdist j k hjk
  obtain ⟨P3, hP3t, hP3A, hP3T⟩ := hP₃
  obtain ⟨P2, hP2t, hP2A, hP2T⟩ := hP₂
  obtain ⟨P1, hP1t, hP1A, hP1T⟩ := hP₁
  have hlen3 : 3 ≤ P3.length := length_ge_three_of_kAdj_marked hP3t (hs.hab_ne k) hXk
  obtain ⟨S, hSB, hSconn, hs0S, hSclose, hP3S⟩ :=
    exists_interior_component_of_track hP3t hP3A hlen3
  have hSA : ∀ z ∈ S, z ∈ A := fun z hz => (hSB hz).1
  have hSak : ∀ z ∈ S, z ≠ a k := fun z hz => (hSB hz).2.1
  have hSbk : ∀ z ∈ S, z ≠ b k := fun z hz => (hSB hz).2.2
  have hakS : a k ∉ S := fun h => hSak _ h rfl
  have hbkS : b k ∉ S := fun h => hSbk _ h rfl
  have hnoterm : ∀ z ∈ S, z ∉ Terminals x :=
    notMem_terminals_of_mem_interior_component hs hP3t hP3A hP3T hlen3 hSconn hs0S hSA hakS hbkS
  have hakP1 : a k ∉ P1 := fun hzP =>
    (hP1T (a k) hzP (term_a hs k)).elim haa_ik.symm (hs.hab_ne k)
  have hbkP2 : b k ∉ P2 := fun hzP =>
    (hP2T (b k) hzP (term_b hs k)).elim (hs.hab_ne k).symm hbb_jk.symm
  have hP1S : ∀ z ∈ P1, z ∉ S :=
    notMem_component_of_track_to_cut_end hP1t hP1A (term_a hs i) (term_b hs k) hakP1 hnoterm
      (fun p hp q ⟨hqA, hqbk, hqak⟩ => hSclose p hp q ⟨hqA, hqak, hqbk⟩)
  have hP2S : ∀ z ∈ P2, z ∉ S := fun z hz =>
    notMem_component_of_track_to_cut_end (isTrackFrom_reverse hP2t)
      (fun y hy => hP2A y (List.mem_reverse.mp hy)) (term_b hs j) (term_a hs k)
      (fun h => hbkP2 (List.mem_reverse.mp h)) hnoterm hSclose z (List.mem_reverse.mpr hz)
  have hUmem : ∀ z : W, z ≠ a k → z ≠ b k → z ∈ (({a k, b k} : Set W)ᶜ) := fun z h1 h2 => by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨h1, h2⟩
  have hUconn : ConnectedSet H (({a k, b k} : Set W)ᶜ) := connected_compl_edge H hc3 hadjk
  have hSU : S ⊆ (({a k, b k} : Set W)ᶜ) := fun z hz => hUmem z (hSak z hz) (hSbk z hz)
  have hbiS : b i ∉ S := fun h => hnoterm _ h (term_b hs i)
  obtain ⟨sw, hswS, v, hvU, hvS, hadjsv⟩ :=
    exists_crossing_edge H (({a k, b k} : Set W)ᶜ) S hUconn hSU hs0S
      (hUmem (b i) hba_ik hbb_ik) hbiS
  have ⟨hvak, hvbk⟩ : v ≠ a k ∧ v ≠ b k := by
    simpa only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hvU
  have hXsv : s(sw, v) ∈ X := by
    by_contra hnx
    have hGadj : (H.deleteEdges X).Adj sw v := SimpleGraph.deleteEdges_adj.mpr ⟨hadjsv, hnx⟩
    by_cases hvA : v ∈ A
    · exact hvS (hSclose sw hswS v ⟨hvA, hvak, hvbk⟩ hGadj)
    · have hD : ConnectedSet (H.deleteEdges X) (A ∪ {v}) :=
        connectedSet_union_singleton hconn ⟨sw, hSA sw hswS, hGadj.symm⟩
      have heq := hmaximal (A ∪ {v}) Set.subset_union_left hD
      exact hvA (by rw [← heq]; exact Or.inr rfl)
  exact false_of_crossing_edge_from_component hxX hxE hs hno_three_tracks hij hik hjk hP1t hP2t hP3t
    hP1T hP2T hlen3 hSconn hs0S hakS hbkS hP3S hnoterm hP1S hP2S hswS hvS hvak hvbk hadjsv hXsv

end PaperLib.PerfectGraph
