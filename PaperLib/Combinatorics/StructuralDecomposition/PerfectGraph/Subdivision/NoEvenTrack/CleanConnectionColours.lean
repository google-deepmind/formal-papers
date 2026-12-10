/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.EndGraphContradiction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.EndGraphDegree
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Clean connections between edges of `X`

A clean connection is a track with no edge in `X` from an end of one edge of `X` to an end of
another, containing no other end of either edge. This file shows that a clean connection between
disjoint edges of `X` joins vertices of different colours, since otherwise adding the two edges
gives a forbidden even track. It then reduces the statement about three disjoint edges to an
argument on their six ends.

## Main definitions

* `EndpointCleanConnection`: a track avoiding `X` between ends of two marked edges, meeting no other
  end

## Main results

* `endpointCleanConnection_different_color`: a clean connection joins vertices of different colours
* `some_marked_edge_internal`: some marked edge has both ends in the connected set
* `false_of_three_disjoint_marked_edges`: the argument on the six ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A track of `H` with the edges of `X` deleted, from the end `u` of `e` to the end `v` of `f`,
that contains no other end of `e` or `f`. -/
def EndpointCleanConnection (H : SimpleGraph W) (X : Set (Sym2 W))
    (e f : Sym2 W) (u v : W) (P : List W) : Prop :=
  IsTrackFrom (H.deleteEdges X) P u v ∧
    (∀ z ∈ P, z ∈ e → z = u) ∧
    (∀ z ∈ P, z ∈ f → z = v)

omit [Fintype W] [DecidableEq W] in
/-- Prepending `u'` and appending `v'` to a track in `H \ X` from `u` to `v` gives a track in `H`.
-/
private theorem isTrackList_cons_append_singleton
    {H : SimpleGraph W} {X : Set (Sym2 W)} {u u' v v' : W} {P : List W}
    (hP : IsTrackFrom (H.deleteEdges X) P u v)
    (heAdj : H.Adj u u') (hfAdj : H.Adj v v')
    (hu'v' : u' ≠ v') (hu'P : u' ∉ P) (hv'P : v' ∉ P) :
    IsTrackList H (u' :: (P ++ [v'])) := by
  obtain ⟨⟨-, hPnd, hPadj⟩, hPhead, hPlast⟩ := hP
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.nodup_append]
    refine ⟨?_, ⟨hPnd, by simp, ?_⟩⟩
    · intro hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hu'P hmem
      · exact hu'v' (by simpa using hmem)
    · intro z hz w hw hzw
      have hwv' : w = v' := by simpa using hw
      exact hv'P ((hzw.trans hwv') ▸ hz)
  · refine List.isChain_iff_getElem.mp ?_
    apply List.isChain_cons.mpr
    constructor
    · intro z hz
      rw [Option.mem_def, List.head?_append, hPhead] at hz
      rw [← Option.some_injective _ hz]
      exact heAdj.symm
    · apply List.isChain_append.mpr
      refine ⟨List.isChain_iff_getElem.mpr (fun i hi =>
          (SimpleGraph.deleteEdges_adj.mp (hPadj i hi)).1), List.isChain_singleton _, ?_⟩
      intro z hz w hw
      rw [Option.mem_def, hPlast] at hz
      simp only [Option.mem_def, List.head?_singleton, Option.some.injEq] at hw
      rw [← Option.some_injective _ hz, ← hw]
      exact hfAdj

omit [Fintype W] [DecidableEq W] in
/-- Appending `u'` at the start and `v'` at the end of a clean connection between `s(u, u')` and
`s(v, v')` yields a track of `H` whose first, last, and internal edges satisfy the expected `X`
conditions. -/
private theorem extended_track_of_clean_connection
    {H : SimpleGraph W} {X : Set (Sym2 W)} {u u' v v' : W} {P : List W}
    (heAdj : H.Adj u u') (hfAdj : H.Adj v v')
    (hef : DisjointEdges s(u, u') s(v, v'))
    (hP : EndpointCleanConnection H X s(u, u') s(v, v') u v P) :
    IsTrackList H (u' :: (P ++ [v'])) ∧
      (∀ h2 : 2 ≤ (u' :: (P ++ [v'])).length,
        s((u' :: (P ++ [v']))[0], (u' :: (P ++ [v']))[1]) = s(u, u')) ∧
      (∀ h2 : 2 ≤ (u' :: (P ++ [v'])).length,
        s((u' :: (P ++ [v']))[(u' :: (P ++ [v'])).length - 2],
          (u' :: (P ++ [v']))[(u' :: (P ++ [v'])).length - 1]) = s(v, v')) ∧
      (∀ g ∈ trackEdges (u' :: (P ++ [v'])), ∀ h2 : 2 ≤ (u' :: (P ++ [v'])).length,
        g ≠ s((u' :: (P ++ [v']))[0], (u' :: (P ++ [v']))[1]) →
        g ≠ s((u' :: (P ++ [v']))[(u' :: (P ++ [v'])).length - 2],
          (u' :: (P ++ [v']))[(u' :: (P ++ [v'])).length - 1]) → g ∉ X) := by
  classical
  obtain ⟨hPtrack, hPe, hPf⟩ := hP
  obtain ⟨⟨hPne, -, hPadj⟩, hPhead, hPlast⟩ := id hPtrack
  have huv : u ≠ v := fun h => hef u ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hu'v' : u' ≠ v' := fun h => hef u' ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
  have hPtwo : 2 ≤ P.length := by
    by_contra hbad
    have hone : P.length = 1 := by have := List.length_pos_of_ne_nil hPne; omega
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hone
    exact huv ((by simpa using hPhead : z = u).symm.trans (by simpa using hPlast : z = v))
  have hP0 : P[0]'(by omega) = u := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hPhead
    exact Option.some_injective _ hPhead
  have hPlastElem : P[P.length - 1]'(by omega) = v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hPlast
    exact Option.some_injective _ hPlast
  let T : List W := u' :: (P ++ [v'])
  have hTlen : T.length = P.length + 2 := by simp [T]
  have hTtrack : IsTrackList H T := isTrackList_cons_append_singleton hPtrack heAdj hfAdj hu'v'
    (fun h => heAdj.ne (hPe u' h (Sym2.mem_mk_right u u')).symm)
    (fun h => hfAdj.ne (hPf v' h (Sym2.mem_mk_right v v')).symm)
  have hTgetP : ∀ (k : ℕ) (hkT : k < T.length) (hk1 : 1 ≤ k) (hkP : k ≤ P.length),
      T[k]'hkT = P[k - 1]'(by omega) := fun k hkT hk1 hkP => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [T, List.getElem_cons_succ]; rw [List.getElem_append_left (by omega)]; congr 1
  refine ⟨hTtrack, ?_, ?_, ?_⟩
  · intro _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [List.getElem_append_left (by omega), hP0, Sym2.eq_swap]
  · intro _
    rw [hTgetP (T.length - 2) (by omega) (by omega) (by omega)]
    have hi : T.length - 2 - 1 = P.length - 1 := by omega
    simp only [hi, hPlastElem]
    have hlast : T[T.length - 1]'(by omega) = v' := by
      have hidx : T.length - 1 = P.length + 1 := by omega
      simp only [T, hidx, List.getElem_cons_succ]
      rw [List.getElem_append_right (le_refl _)]
      simp
    exact congrArg (s(v, ·)) hlast
  · intro g hgT _ hgne hgnf
    obtain ⟨k, hk, rfl⟩ := hgT
    have hkT : k + 1 < T.length := hk
    have hkpos : 0 < k := by
      by_contra h; have hk0 : k = 0 := by omega
      subst k; exact hgne rfl
    have hkbefore : k < T.length - 2 := by
      rcases (by omega : k ≤ T.length - 2).eq_or_lt with h | h
      · exfalso
        have helem0 : T[k]'(by omega) = T[T.length - 2]'(by omega) :=
          hTtrack.nodup.getElem_inj_iff.mpr h
        have helem : T[k + 1]'(by omega) = T[T.length - 1]'(by omega) :=
          hTtrack.nodup.getElem_inj_iff.mpr (by omega)
        exact hgnf (by rw [helem0, helem])
      · exact h
    rw [hTgetP k (by omega) (by omega) (by omega),
      hTgetP (k + 1) (by omega) (by omega) (by omega)]
    have hdel := hPadj (k - 1) (by omega)
    simpa only [(by omega : k + 1 - 1 = k - 1 + 1)] using (SimpleGraph.deleteEdges_adj.mp hdel).2

omit [Fintype W] [DecidableEq W] in
/-- A clean connection between two disjoint edges of `X` joins vertices of different colours.
Otherwise the two edges and the track would form an even track between edges of `X`. -/
theorem endpointCleanConnection_different_color
    (H : SimpleGraph W) (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet)
    (hnotrack : NoEvenTrackBetweenEdges H X) (col : H.Coloring Bool)
    {e f : Sym2 W} (heX : e ∈ X) (hfX : f ∈ X) (hef : DisjointEdges e f)
    {u v : W} (hu : u ∈ e) (hv : v ∈ f) {P : List W}
    (hP : EndpointCleanConnection H X e f u v P) : col u ≠ col v := by
  classical
  intro hcol
  obtain ⟨u', he⟩ := Sym2.mem_iff_exists.mp hu
  obtain ⟨v', hf⟩ := Sym2.mem_iff_exists.mp hv
  subst e
  subst f
  have heAdj : H.Adj u u' := hXE heX
  have hfAdj : H.Adj v v' := hXE hfX
  obtain ⟨⟨⟨hPne, hPnd, hPadj⟩, hPhead, hPlast⟩, -, -⟩ := id hP
  have hPH : IsTrackFrom H P u v :=
    ⟨⟨hPne, hPnd, fun i hi => (SimpleGraph.deleteEdges_adj.mp (hPadj i hi)).1⟩, hPhead, hPlast⟩
  have huv : u ≠ v := fun h =>
    hef u ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hPtwo : 2 ≤ P.length := by
    by_contra hbad
    have hone : P.length = 1 := by
      have hpos := List.length_pos_of_ne_nil hPne
      omega
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hone
    have hzu : z = u := by simpa using hPhead
    have hzv : z = v := by simpa using hPlast
    exact huv (hzu.symm.trans hzv)
  obtain ⟨hTtrack, hfirst, hlast, hmid⟩ :=
    extended_track_of_clean_connection heAdj hfAdj hef hP
  let T : List W := u' :: (P ++ [v'])
  have hTlen : T.length = P.length + 2 := by simp [T]
  have hevenP : Even (trackLength P) := (even_trackLength_iff col hPH).mpr hcol
  have hevenT : Even (trackLength T) := by
    have hlen : trackLength T = trackLength P + 2 := by
      rw [trackLength, hTlen, trackLength]
      omega
    rw [hlen]
    exact hevenP.add (by decide)
  have hTlarge : 5 ≤ T.length := by
    rw [hTlen]
    obtain ⟨k, hk⟩ := hevenP
    rw [trackLength] at hk
    omega
  have hT2 : 2 ≤ (u' :: (P ++ [v'])).length := by simp
  apply hnotrack
  refine ⟨u' :: (P ++ [v']), hTlarge, hTtrack, hevenT, ?_, ?_, ?_⟩
  · rw [hfirst hT2]
    exact heX
  · rw [hlast hT2]
    exact hfX
  · intro g hgT hgne hgnf
    exact hmid g hgT hT2 hgne hgnf

omit [DecidableEq W] [Fintype W] in
/-- If three pairwise disjoint marked edges meet one connected set and every clean connection
between different marked edges has opposite-coloured ends, then at least one marked edge has
both ends in the connected set.  This is the first consequence of the auxiliary graph `K`: if
each edge had only one end in the component, two of the three ends would have the same colour. -/
theorem some_marked_edge_internal [Finite W]
    (H : SimpleGraph W) (X : Set (Sym2 W)) (col : H.Coloring Bool)
    (x : Fin 3 → Sym2 W) (A : Set W)
    (hconn : ConnectedSet (H.deleteEdges X) A)
    (hmeet : ∀ i, ∃ v ∈ A, v ∈ x i)
    (hpair : ∀ i j, i ≠ j → ∀ u v P, u ∈ x i → v ∈ x j →
      EndpointCleanConnection H X (x i) (x j) u v P → col u ≠ col v) :
    ∃ i, ∀ v ∈ x i, v ∈ A := by
  have := Fintype.ofFinite W
  classical
  by_contra hnone
  push Not at hnone
  let u : Fin 3 → W := fun i => (hmeet i).choose
  have huA : ∀ i, u i ∈ A := fun i => (hmeet i).choose_spec.1
  have hux : ∀ i, u i ∈ x i := fun i => (hmeet i).choose_spec.2
  have huniq : ∀ i v, v ∈ A → v ∈ x i → v = u i := by
    intro i v hvA hvx
    obtain ⟨w, hiw⟩ := Sym2.mem_iff_exists.mp (hux i)
    have hwA : w ∉ A := by
      obtain ⟨wbad, hwbadx, hwbadA⟩ := hnone i
      rw [hiw] at hwbadx
      rcases Sym2.mem_iff.mp hwbadx with h | h
      · exact absurd (h ▸ huA i) hwbadA
      · rw [h] at hwbadA
        exact hwbadA
    rw [hiw] at hvx
    rcases Sym2.mem_iff.mp hvx with h | h
    · exact h
    · exact absurd (h ▸ hvA) hwA
  have same_absurd : ∀ i j, i ≠ j → col (u i) = col (u j) → False := by
    intro i j hij hsame
    obtain ⟨a, ha, b, hb, P, hP, hPA, -, -⟩ :=
      exists_track_meeting_sets_only_at_ends
        (H.deleteEdges X) A {u i} {u j} hconn
        ⟨u i, rfl⟩ ⟨u j, rfl⟩ (Set.singleton_subset_iff.mpr (huA i))
          (Set.singleton_subset_iff.mpr (huA j))
    have hai : a = u i := by simpa using ha
    have hbj : b = u j := by simpa using hb
    subst a
    subst b
    exact (hpair i j hij (u i) (u j) P (hux i) (hux j)
      ⟨hP, fun z hz hzx => huniq i z (hPA z hz) hzx,
        fun z hz hzx => huniq j z (hPA z hz) hzx⟩) hsame
  by_cases h01 : col (u 0) = col (u 1)
  · exact same_absurd 0 1 (by decide) h01
  by_cases h02 : col (u 0) = col (u 2)
  · exact same_absurd 0 2 (by decide) h02
  have h12 : col (u 1) = col (u 2) := by
    cases h0 : col (u 0) <;> cases h1 : col (u 1) <;> cases h2 : col (u 2) <;>
      simp_all
  exact same_absurd 1 2 (by decide) h12

omit [Fintype W] [DecidableEq W] in
/-- Each edge of a 2-coloured graph has one end coloured `true` and the other coloured `false`. -/
private theorem exists_bicolored_ends {H : SimpleGraph W} (col : H.Coloring Bool)
    {e : Sym2 W} (he : e ∈ H.edgeSet) :
    ∃ p q : W, e = s(p, q) ∧ col p = true ∧ col q = false := by
  induction e using Sym2.ind with
  | _ p q =>
    have hcne := col.valid he
    rcases Bool.eq_false_or_eq_true (col p) with hcp | hcp
    · refine ⟨p, q, rfl, hcp, ?_⟩
      rcases Bool.eq_false_or_eq_true (col q) with hcq | hcq
      · exact absurd (hcp.trans hcq.symm) hcne
      · exact hcq
    · refine ⟨q, p, Sym2.eq_swap, ?_, hcp⟩
      rcases Bool.eq_false_or_eq_true (col q) with hcq | hcq
      · exact hcq
      · exact absurd (hcp.trans hcq.symm) hcne

omit [DecidableEq W] [Fintype W] in
/-- Let `A` be connected in `H` with the edges of `X` deleted, and let three pairwise disjoint edges
of `X` meet `A`, one of them with both ends in `A`. Suppose every clean connection between different
marked edges joins vertices of different colours, and there are no three tracks as in
`no_three_marked_tracks_at_vertex`. Then this situation is impossible. -/
theorem false_of_three_disjoint_marked_edges [Finite W]
    (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W))
    (col : H.Coloring Bool) (x : Fin 3 → Sym2 W) (A : Set W)
    (hconn : ConnectedSet (H.deleteEdges X) A)
    (hxX : ∀ i, x i ∈ X)
    (hxE : ∀ i, x i ∈ H.edgeSet)
    (hdisj : ∀ i j, i ≠ j → DisjointEdges (x i) (x j))
    (hmeet : ∀ i, ∃ v ∈ A, v ∈ x i)
    (hpair : ∀ i j, i ≠ j → ∀ u v P, u ∈ x i → v ∈ x j →
      EndpointCleanConnection H X (x i) (x j) u v P → col u ≠ col v)
    (hno_three_tracks :
      ¬ ∃ (b a₁ a₂ a₃ : W) (P₁ P₂ P₃ : List W)
          (_h₁ : 2 ≤ P₁.length) (_h₂ : 2 ≤ P₂.length) (_h₃ : 2 ≤ P₃.length),
        IsTrackFrom H P₁ b a₁ ∧ IsTrackFrom H P₂ b a₂ ∧ IsTrackFrom H P₃ b a₃ ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₂ → v = b) ∧
        (∀ v : W, v ∈ P₁ → v ∈ P₃ → v = b) ∧
        (∀ v : W, v ∈ P₂ → v ∈ P₃ → v = b) ∧
        (∃ e ∈ trackEdges P₁, e ∈ X) ∧
        (∃ e ∈ trackEdges P₂, e ∈ X) ∧
        (∃ e ∈ trackEdges P₃, e ∈ X) ∧
        ((s(P₁[0], P₁[1]) ∉ X ∧ s(P₂[0], P₂[1]) ∉ X) ∨
         (s(P₁[0], P₁[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X) ∨
         (s(P₂[0], P₂[1]) ∉ X ∧ s(P₃[0], P₃[1]) ∉ X))) : False := by
  have := Fintype.ofFinite W
  classical
  -- Enlarge `A` to a maximal connected set `A'` in `H \ X`.
  obtain ⟨A', hAA', hmaxA⟩ := Set.Finite.exists_le_maximal
    (Set.toFinite {C : Set W | ConnectedSet (H.deleteEdges X) C}) hconn
  have hconn' : ConnectedSet (H.deleteEdges X) A' := hmaxA.1
  have hmaximal : ∀ D : Set W, A' ⊆ D → ConnectedSet (H.deleteEdges X) D → D = A' :=
    fun D hD hDc => Set.Subset.antisymm (hmaxA.2 hDc hD) hD
  -- Orient each marked edge so that `aa i` has colour `true` and `bb i` has colour `false`.
  choose aa bb hab hcolA hcolB using fun i => exists_bicolored_ends col (hxE i)
  have hax : ∀ i, aa i ∈ x i := fun i => by rw [hab i]; exact Sym2.mem_mk_left _ _
  have hbx : ∀ i, bb i ∈ x i := fun i => by rw [hab i]; exact Sym2.mem_mk_right _ _
  -- Build the auxiliary end-graph facts on `A'`.
  have hpair' : ∀ i j, i ≠ j → ∀ u v P, u ∈ x i → v ∈ x j →
      (IsTrackFrom (H.deleteEdges X) P u v ∧ (∀ z ∈ P, z ∈ x i → z = u) ∧
        (∀ z ∈ P, z ∈ x j → z = v)) → col u ≠ col v := hpair
  have hsetup : EndGraphFacts H X A' x aa bb := by
    refine ⟨hab, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      exact ⟨fun h => hdisj i j hij (aa i) ⟨hax i, h ▸ hax j⟩,
        fun h => hdisj i j hij (aa i) ⟨hax i, h ▸ hbx j⟩,
        fun h => hdisj i j hij (bb i) ⟨hbx i, h ▸ hax j⟩,
        fun h => hdisj i j hij (bb i) ⟨hbx i, h ▸ hbx j⟩⟩
    · intro i h
      have := hcolA i
      rw [h, hcolB i] at this
      exact Bool.noConfusion this
    · intro i j hij hadj
      have := kAdj_col_ne hdisj hpair' hij
        (hax i) (hax j) hadj
      exact this ((hcolA i).trans (hcolA j).symm)
    · intro i j hij hadj
      have := kAdj_col_ne hdisj hpair' hij
        (hbx i) (hbx j) hadj
      exact this ((hcolB i).trans (hcolB j).symm)
    · intro i j k hij hik hjk u v w hu hv hw h1 h2
      exact no_double_foreign
        H X A' x hxX hxE hdisj hno_three_tracks hij hik hjk hu hv hw h1 h2
    · intro i
      obtain ⟨v, hvA, hvx⟩ := hmeet i
      rw [hab i] at hvx
      rcases Sym2.mem_iff.mp hvx with h | h
      · exact Or.inl (h ▸ hAA' hvA)
      · exact Or.inr (h ▸ hAA' hvA)
    · intro u v hu hv huT hvT
      exact reach_of_mem_A H X A' x hconn' hu hv
          huT hvT
  obtain ⟨i, j, k, hij, hik, hjk, hown, hkj, hik'⟩ :=
    exists_config hsetup
  -- No other foreign edges of `K` can be incident with `aa k` or `bb k`.
  have hakn : ∀ m : Fin 3,
      KAdj H X A' x (aa k) (bb m) → m = k ∨ m =
          j := by
    intro m hm
    by_contra hcon
    push Not at hcon
    exact hsetup.hnd j m k (Ne.symm hcon.2) hjk hcon.1 (aa k) (bb j) (bb m)
      (hax k) (hbx j) (hbx m) hkj hm
  have hbkn : ∀ m : Fin 3,
      KAdj H X A' x (bb k) (aa m) → m = k ∨ m =
          i := by
    intro m hm
    by_contra hcon
    push Not at hcon
    exact hsetup.hnd i m k (Ne.symm hcon.2) hik hcon.1 (bb k) (aa i) (aa m)
      (hbx k) (hax i) (hax m)
      (kAdj_symm hik') hm
  exact false_of_endGraph_configuration H hc3 X A' x aa bb hconn'
      hmaximal
    hxX hxE hsetup hno_three_tracks hij hik hjk hown hkj hik'

end PaperLib.PerfectGraph
