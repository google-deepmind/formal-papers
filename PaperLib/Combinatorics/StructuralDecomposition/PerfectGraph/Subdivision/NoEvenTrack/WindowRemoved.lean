/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Removing the interior of a window

This file builds the graph obtained from `H` by deleting the edges and internal vertices of a track
`C`. It shows how edges and tracks of this smaller graph lift to `H`, and that every edge at an
internal vertex of a window lies in the window.

## Main definitions

* `Outside`: the vertices that are not internal to a track
* `outsideGraph`: the graph with the edges and internal vertices of a track removed

## Main results

* `lift_track`: a track of the smaller graph is a track of `H` avoiding the removed edges
* `internal_incident_subset`: edges at an internal vertex of a window lie in the window
* `no_common_end`: no vertex meets all edges of two nonempty stars at nonadjacent vertices of
  different colours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The vertices that remain when the interior of `C` is removed. -/
@[expose] def Outside (C : List W) : Set W := {v | v ∉ trackInterior C}

/-- The graph obtained from `H` by deleting the edges and internal vertices of `C`, on the vertex
type `Outside C`. -/
@[expose] def outsideGraph (H : SimpleGraph W) (C : List W) : SimpleGraph (Outside C) :=
  (H.deleteEdges (trackEdges C)).induce (Outside C)

omit [Fintype W] [DecidableEq W] in
/-- Neither end of a track is an internal vertex. -/
theorem ends_outside {H : SimpleGraph W} {C : List W} {c₁ c₂ : W}
    (hC : IsTrackFrom H C c₁ c₂) : c₁ ∈ Outside C ∧ c₂ ∈ Outside C := by
  obtain ⟨⟨hCne, hCnd, _⟩, _, hClast⟩ := id hC
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hCne
  have hh := track_head hC hpos
  have hl : C[C.length - 1]'(by omega) = c₂ := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hClast
    exact Option.some_injective _ hClast
  constructor
  · intro h
    obtain ⟨k, hk, hkc⟩ := (mem_trackInterior_iff C c₁).mp h
    have hi := hCnd.getElem_inj_iff.mp (hkc.trans hh.symm)
    omega
  · intro h
    obtain ⟨k, hk, hkc⟩ := (mem_trackInterior_iff C c₂).mp h
    have hi := hCnd.getElem_inj_iff.mp (hkc.trans hl.symm)
    omega

omit [DecidableEq W] [Fintype W] in
/-- Every edge at an internal vertex of the window is an edge of the window. -/
theorem internal_incident_subset [Finite W] {H : SimpleGraph W} {B : List W} (hB : IsBranch H B)
    {i j : ℕ} (hij : i < j) (hj : j < B.length) {w : W}
    (hw : w ∈ trackInterior (trackSlice B i j)) :
    incidentEdges H w ⊆ trackEdges (trackSlice B i j) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨⟨_, hnd, _⟩, _, _⟩ := id hB
  obtain ⟨k, hk, hik, hkj, hkw⟩ := (mem_trackInterior_trackSlice_iff hj (by omega)).mp hw
  intro e he
  have hk0 : 0 < k := by omega
  have hkL : k + 1 < B.length := by omega
  have heB := incidentEdges_internal_subset hB hk0 hkL (a := e) (by rwa [hkw])
  obtain ⟨l, hl, hel⟩ := heB
  have hmem : B[k]'hk ∈ s(B[l]'(by omega), B[l + 1]'hl) := by
    rw [hkw, ← hel]
    exact he.2
  have hkcase : k = l ∨ k = l + 1 := by
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact Or.inl (hnd.getElem_inj_iff.mp h)
    · exact Or.inr (hnd.getElem_inj_iff.mp h)
  have hlen := length_trackSlice B hj (le_of_lt hij)
  have hidx1 : i + (l - i) = l := by omega
  have hidx2 : i + (l - i + 1) = l + 1 := by omega
  refine ⟨l - i, by omega, ?_⟩
  rw [getElem_trackSlice B (by omega) (by omega), getElem_trackSlice B (by omega) (by omega),
    getElem_eq_of_index_eq B hidx1, getElem_eq_of_index_eq B hidx2]
  exact hel

omit [DecidableEq W] [Fintype W] in
/-- Edges outside the window have both ends among the remaining vertices. -/
theorem outside_edge_ends [Finite W] {H : SimpleGraph W} {B : List W} (hB : IsBranch H B)
    {i j : ℕ} (hij : i < j) (hj : j < B.length) {e : Sym2 W}
    (he : e ∈ H.edgeSet) (heC : e ∉ trackEdges (trackSlice B i j)) :
    ∀ w ∈ e, w ∈ Outside (trackSlice B i j) := by
  classical
  have := Fintype.ofFinite W
  intro w hw hint
  exact heC (internal_incident_subset hB hij hj hint ⟨he, hw⟩)

omit [DecidableEq W] [Fintype W] in
/-- An edge joining the two ends of the window must itself belong to the window. -/
theorem end_edge_in_window [Finite W] {H : SimpleGraph W} (hc3 : CyclicallyThreeConnected H)
    {B : List W} (hB : IsBranch H B) {i j : ℕ} (hij : i < j) (hj : j < B.length)
    (hadj : H.Adj B[i] B[j]) : s(B[i], B[j]) ∈ trackEdges (trackSlice B i j) := by
  classical
  have := Fintype.ofFinite W
  have hed : s(B[i], B[j]) ∈ trackEdges B := by
    by_cases hi : i = 0
    · by_cases hjend : j = B.length - 1
      · by_cases hlen : B.length = 2
        · have hij' : j = i + 1 := by omega
          refine ⟨i, by omega, ?_⟩
          rw [getElem_eq_of_index_eq B hij']
        · obtain ⟨n, J, hJ, hsub⟩ := hc3
          obtain ⟨_, _, _, hnadj⟩ := branchEnds_ne_and_not_adj
            J hJ H hsub B B[0] B[B.length - 1] hB
            (branch_from_ends hB (by omega)) (by unfold trackLength; omega)
          exact (hnadj (by simpa [hi, hjend] using hadj)).elim
      · exact incidentEdges_internal_subset hB (by omega) (by omega)
          ⟨hadj, Sym2.mem_mk_right _ _⟩
    · exact incidentEdges_internal_subset hB (by omega) (by omega)
        ⟨hadj, Sym2.mem_mk_left _ _⟩
  obtain ⟨k, hk, heq⟩ := hed
  obtain ⟨⟨_, hnd, _⟩, _, _⟩ := hB
  have hij' : j = i + 1 := by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hnd.getElem_inj_iff.mp h1
      have := hnd.getElem_inj_iff.mp h2
      omega
    · have := hnd.getElem_inj_iff.mp h1
      have := hnd.getElem_inj_iff.mp h2
      omega
  have hlen := length_trackSlice B hj (le_of_lt hij)
  have hidx1 : i + 0 = i := by omega
  have hidx2 : i + (0 + 1) = j := by omega
  refine ⟨0, by omega, ?_⟩
  rw [getElem_trackSlice B (by omega) (by omega), getElem_trackSlice B (by omega) (by omega),
    getElem_eq_of_index_eq B hidx1, getElem_eq_of_index_eq B hidx2]

omit [Fintype W] [DecidableEq W] in
/-- The incident edges of `H'`, read as edges of `H`. -/
theorem incident_lift_iff {H : SimpleGraph W} {C : List W} (c : Outside C)
    (e : Sym2 (Outside C)) :
    e ∈ incidentEdges (outsideGraph H C) c ↔
      Sym2.map Subtype.val e ∈ incidentEdges H c.val \ trackEdges C := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [incidentEdges, Set.mem_ofPred_eq, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
      outsideGraph, SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Sym2.map_mk,
      Sym2.mem_iff, Subtype.ext_iff]
    tauto

omit [Fintype W] [DecidableEq W] in
/-- An edge whose ends remain in the graph lifts to the induced vertex type. -/
theorem lift_edge {C : List W} {e : Sym2 W} (he : ∀ w ∈ e, w ∈ Outside C) :
    ∃ e' : Sym2 (Outside C), Sym2.map Subtype.val e' = e := by
  induction e using Sym2.ind with
  | _ u v =>
    exact ⟨s(⟨u, he u (by simp)⟩, ⟨v, he v (by simp)⟩), rfl⟩

omit [Fintype W] [DecidableEq W] in
/-- A track in `H'` lifts to a track of `H` using no edge of `C`. -/
theorem lift_track {H : SimpleGraph W} {C : List W} {q : List (Outside C)}
    (hq : IsTrackList (outsideGraph H C) q) :
    IsTrackList H (q.map Subtype.val) ∧
      Disjoint (trackEdges (q.map Subtype.val)) (trackEdges C) := by
  have hstep : ∀ k (hk : k + 1 < q.length),
      H.Adj (q[k]'(by omega)).val (q[k + 1]'hk).val ∧
      s((q[k]'(by omega)).val, (q[k + 1]'hk).val) ∉ trackEdges C := by
    intro k hk
    exact SimpleGraph.deleteEdges_adj.mp (hq.2.2 k hk)
  constructor
  · refine ⟨by intro h; exact hq.1 (List.map_eq_nil_iff.mp h), hq.2.1.map Subtype.val_injective, ?_⟩
    intro k hk
    simpa only [List.getElem_map] using (hstep k (by simpa using hk)).1
  · apply Set.disjoint_left.mpr
    rintro e ⟨k, hk, rfl⟩ heC
    apply (hstep k (by simpa using hk)).2
    simpa only [List.getElem_map] using heC

/-- Let `u, v` be nonadjacent vertices of different colours, and let `A₁` and `A₂` be nonempty sets
of edges at `u` and at `v`. Then no vertex meets every edge of `A₁ ∪ A₂`. -/
theorem no_common_end {U : Type*} {G : SimpleGraph U} (col : G.Coloring Bool)
    {u v : U} (hnadj : ¬ G.Adj u v) (hcol : col u ≠ col v)
    {A₁ A₂ : Set (Sym2 U)} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hsub₁ : A₁ ⊆ incidentEdges G u) (hsub₂ : A₂ ⊆ incidentEdges G v) :
    ¬ ∃ w, ∀ e ∈ A₁ ∪ A₂, w ∈ e := by
  rintro ⟨w, hw⟩
  obtain ⟨e₁, he₁⟩ := hA₁
  obtain ⟨e₂, he₂⟩ := hA₂
  have huv : u ≠ v := fun h => hcol (congrArg col h)
  have hwu : w ≠ u := by
    intro h
    have heq := (Sym2.mem_and_mem_iff huv).mp
      ⟨h ▸ hw e₂ (Or.inr he₂), (hsub₂ he₂).2⟩
    exact hnadj (by simpa [heq] using (hsub₂ he₂).1)
  have hwv : w ≠ v := by
    intro h
    have heq := (Sym2.mem_and_mem_iff huv).mp
      ⟨(hsub₁ he₁).2, h ▸ hw e₁ (Or.inl he₁)⟩
    exact hnadj (by simpa [heq] using (hsub₁ he₁).1)
  have heq₁ := (Sym2.mem_and_mem_iff hwu.symm).mp
    ⟨(hsub₁ he₁).2, hw e₁ (Or.inl he₁)⟩
  have heq₂ := (Sym2.mem_and_mem_iff hwv.symm).mp
    ⟨(hsub₂ he₂).2, hw e₂ (Or.inr he₂)⟩
  have hadj₁ : G.Adj u w := by simpa [heq₁] using (hsub₁ he₁).1
  have hadj₂ : G.Adj v w := by simpa [heq₂] using (hsub₂ he₂).1
  have hc₁ := col.valid hadj₁
  have hc₂ := col.valid hadj₂
  exact hcol (by cases hcu : col u <;> cases hcv : col v <;> cases hcw : col w <;> simp_all)

end PaperLib.PerfectGraph
