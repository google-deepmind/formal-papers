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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.AuxiliaryEndGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.TrackListFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Ends in `A` lie in one component of the auxiliary graph

This file shows that any two ends of marked edges that lie in `A` are in the same component of `K`.
A track in `A` between them is cut at every end it passes through, and each piece is an edge of `K`.

## Main definitions

* `KAdjT`: adjacency in the auxiliary graph restricted to the six ends

## Main results

* `reach_of_mem_A`: ends in `A` lie in one component of the auxiliary graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Adjacency in `K` restricted to the six ends; its reflexive transitive closure captures
belonging to the same component of `K`. -/
@[expose] def KAdjT (H : SimpleGraph W) (X : Set (Sym2 W)) (A : Set W) (x : Fin 3 → Sym2 W)
    (u v : W) : Prop :=
  u ∈ Terminals x ∧ v ∈ Terminals x ∧ KAdj H X A x u v

omit [DecidableEq W] [Fintype W] in
/-- Strong induction on track length splitting a track in `A` into edges of `KAdjT`. -/
private theorem reach_aux [Finite W] (H : SimpleGraph W) (X : Set (Sym2 W)) (A : Set W)
    (x : Fin 3 → Sym2 W) :
    ∀ n : ℕ, ∀ P : List W, P.length ≤ n → ∀ u v : W,
      IsTrackFrom (H.deleteEdges X) P u v → (∀ z ∈ P, z ∈ A) →
      u ∈ Terminals x → v ∈ Terminals x →
      Relation.ReflTransGen (KAdjT H X A x) u v := by
  classical
  have := Fintype.ofFinite W
  intro n
  induction n with
  | zero =>
    intro P hlen u v hPt _ _ _
    exact absurd (List.length_pos_of_ne_nil hPt.1.1) (by omega)
  | succ n ih =>
    intro P hlen u v hPt hPA huT hvT
    by_cases hclean : ∀ z ∈ P, z ∈ Terminals x → z = u ∨ z = v
    · exact Relation.ReflTransGen.single ⟨huT, hvT, P, hPt, hPA, hclean⟩
    · push Not at hclean
      obtain ⟨z, hzP, hzT, hzuv⟩ := hclean
      have hzu : z ≠ u := hzuv.1
      have hzv : z ≠ v := hzuv.2
      have hPne : 0 < P.length := List.length_pos_of_ne_nil hPt.1.1
      have hP0 : P[0]'hPne = u := getElem_zero_eq_of_head?_eq_some hPt.2.1 hPne
      have hPl : P[P.length - 1]'(by omega) = v :=
          getElem_length_sub_one_eq_of_getLast?_eq_some hPt.2.2 hPne
      obtain ⟨r, hr, hrz⟩ := List.mem_iff_getElem.mp hzP
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h | h
        · refine absurd ?_ hzu
          rw [← hrz]
          exact (getElem_eq_of_index_eq
            P h hr hPne).trans hP0
        · exact h
      have hrl : r < P.length - 1 := by
        rcases lt_or_eq_of_le (by omega : r ≤ P.length - 1) with h | h
        · exact h
        · refine absurd ?_ hzv
          rw [← hrz]
          exact (getElem_eq_of_index_eq
            P h hr (by omega)).trans hPl
      have h1 : IsTrackFrom (H.deleteEdges X) (trackSlice P 0 r) u z := by
        have h := isTrackFrom_trackSlice (i := 0) (j := r) hPt.1 hr (Nat.zero_le _)
        rw [hP0, hrz] at h
        exact h
      have h2 : IsTrackFrom (H.deleteEdges X) (trackSlice P r (P.length - 1)) z v := by
        have h := isTrackFrom_trackSlice (i := r) (j := P.length - 1) hPt.1
          (by omega : P.length - 1 < P.length) (by omega)
        rw [hPl, hrz] at h
        exact h
      have hlen1 : (trackSlice P 0 r).length ≤ n := by
        have := length_trackSlice P hr (Nat.zero_le r)
        omega
      have hlen2 : (trackSlice P r (P.length - 1)).length ≤ n := by
        have := length_trackSlice P (by omega : P.length - 1 < P.length)
            (by omega : r ≤ P.length - 1)
        omega
      exact (ih _ hlen1 u z h1 (fun w hw => hPA w (mem_of_mem_trackSlice hw)) huT hzT).trans
        (ih _ hlen2 z v h2 (fun w hw => hPA w (mem_of_mem_trackSlice hw)) hzT hvT)

omit [DecidableEq W] [Fintype W] in
/-- Any two ends of marked edges lying in `A` are in the same component of `K`. -/
theorem reach_of_mem_A [Finite W] (H : SimpleGraph W) (X : Set (Sym2 W)) (A : Set W)
    (x : Fin 3 → Sym2 W) (hconn : ConnectedSet (H.deleteEdges X) A)
    {u v : W} (hu : u ∈ A) (hv : v ∈ A) (huT : u ∈ Terminals x) (hvT : v ∈ Terminals x) :
    Relation.ReflTransGen (KAdjT H X A x) u v := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨p, hp, q, hq, P, hPt, hPA, -, -⟩ :=
    exists_track_meeting_sets_only_at_ends
      (H.deleteEdges X) A {u} {v} hconn ⟨u, rfl⟩ ⟨v, rfl⟩
      (Set.singleton_subset_iff.mpr hu) (Set.singleton_subset_iff.mpr hv)
  have hpu : p = u := by simpa using hp
  have hqv : q = v := by simpa using hq
  subst hpu
  subst hqv
  exact reach_aux H X A x P.length P le_rfl p q hPt hPA huT hvT

end PaperLib.PerfectGraph
