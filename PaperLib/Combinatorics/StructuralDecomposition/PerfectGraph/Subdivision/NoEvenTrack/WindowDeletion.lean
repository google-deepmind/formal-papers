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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowRemoved
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.DeleteEdgeEndsConnected
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowConnectivityTools
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Deleting a window keeps the rest connected

A window is a stretch of one branch, so only its two ends see its interior. Once one of these ends
is deleted, a walk that enters the window must leave through the same vertex, so it can be shortened
to avoid the window. This file uses this to prove the two connectivity facts about the graph with a
window removed.

## Main results

* `complement_connected`: the vertices off a window stay connected
* `complement_delete_incident_connected`: they stay connected after deleting the ends of an edge at
  the window

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Reading the window off the branch -/

omit [Fintype W] [DecidableEq W] in
/-- A vertex of the window which is not internal to it is one of its two ends. -/
private theorem end_of_mem_slice {B : List W} {i j : ℕ} (hij : i < j)
    (hj : j < B.length) {w : W} (hw : w ∈ trackSlice B i j)
    (hint : w ∉ trackInterior (trackSlice B i j)) : w = B[i]'(by omega) ∨ w = B[j]'hj := by
  obtain ⟨k, hk, hik, hkj, rfl⟩ := (mem_trackSlice_iff hj (by omega)).mp hw
  rcases Nat.lt_or_ge i k with hlt | hle
  · rcases Nat.lt_or_ge k j with hlt' | hge
    · exact absurd ((mem_trackInterior_trackSlice_iff hj (by omega)).mpr
        ⟨k, hk, hlt, hlt', rfl⟩) hint
    · exact Or.inr (getElem_eq_of_index_eq B (by omega) _ _)
  · exact Or.inl (getElem_eq_of_index_eq B (by omega) _ _)

omit [Fintype W] [DecidableEq W] in
/-- Both ends of an edge of the window lie on the window. -/
private theorem mem_slice_of_mem_trackEdges {B : List W} {i j : ℕ} {e : Sym2 W}
    (he : e ∈ trackEdges (trackSlice B i j)) {w : W} (hw : w ∈ e) : w ∈ trackSlice B i j := by
  obtain ⟨k, hk, rfl⟩ := he
  rcases Sym2.mem_iff.mp hw with h | h <;> rw [h] <;> exact List.getElem_mem _

/-! ### Collapsing an excursion into the window -/

omit [DecidableEq W] [Fintype W] in
/-- **Transporting a connection past the window.**

If every end of the window that survives the deletion of `P` is the same vertex `w₀`, then a
walk of `H` avoiding `P` collapses to a walk avoiding the whole window, in the graph with the
window's edges deleted. -/
private theorem window_transport [Finite W] (H : SimpleGraph W) {B : List W} (hB : IsBranch H B)
    {i j : ℕ} (hij : i < j) (hj : j < B.length) (P : Set W) (w₀ : W)
    (hw₀ : w₀ ∈ Outside (trackSlice B i j) \ P)
    (hends : ∀ t : W, (t = B[i]'(by omega) ∨ t = B[j]'hj) → t ∉ P → t = w₀)
    {a b : W} (ha : a ∈ Outside (trackSlice B i j) \ P) (hb : b ∈ Outside (trackSlice B i j) \ P)
    (h : ReachableIn H Pᶜ a b) :
    ReachableIn (H.deleteEdges (trackEdges (trackSlice B i j))) (Outside (trackSlice B i j) \ P) a
        b := by
  have := Fintype.ofFinite W
  classical
  set C := trackSlice B i j with hC
  set π : W → W := fun t => if t ∈ trackInterior C then w₀ else t with hπ
  have hmem : ∀ t ∈ Pᶜ, π t ∈ Outside C \ P := by
    intro t ht
    by_cases hti : t ∈ trackInterior C
    · simpa only [hπ, ite_eq_left hti] using hw₀
    · exact ⟨by simpa only [hπ, ite_eq_right hti, Outside, Set.mem_ofPred_eq] using hti,
        by simpa only [hπ, ite_eq_right hti, Set.mem_compl_iff] using ht⟩
  have hstep : ∀ c ∈ Pᶜ, ∀ t ∈ Pᶜ, H.Adj c t →
      π c = π t ∨ (H.deleteEdges (trackEdges C)).Adj (π c) (π t) := by
    intro c hc t ht hadj
    by_cases hci : c ∈ trackInterior C
    · -- an edge at an internal vertex of the window is an edge of the window
      have hsub := internal_incident_subset hB hij hj hci
      have hedge : s(c, t) ∈ trackEdges C := hsub ⟨hadj, Sym2.mem_mk_left _ _⟩
      have htC : t ∈ C := mem_slice_of_mem_trackEdges hedge (Sym2.mem_mk_right _ _)
      by_cases hti : t ∈ trackInterior C
      · left; simp only [hπ, ite_eq_left hci, ite_eq_left hti]
      · left
        have hte := hends t (end_of_mem_slice hij hj htC hti) ht
        simp only [hπ, ite_eq_left hci, ite_eq_right hti]
        exact hte.symm
    · by_cases hti : t ∈ trackInterior C
      · have hsub := internal_incident_subset hB hij hj hti
        have hedge : s(c, t) ∈ trackEdges C := hsub ⟨hadj, Sym2.mem_mk_right _ _⟩
        have hcC : c ∈ C := mem_slice_of_mem_trackEdges hedge (Sym2.mem_mk_left _ _)
        left
        have hce := hends c (end_of_mem_slice hij hj hcC hci) hc
        simp only [hπ, ite_eq_right hci, ite_eq_left hti]
        exact hce
      · right
        simp only [hπ, ite_eq_right hci, ite_eq_right hti]
        refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj, ?_⟩
        intro hedge
        have hcC : c ∈ C := mem_slice_of_mem_trackEdges hedge (Sym2.mem_mk_left _ _)
        have htC : t ∈ C := mem_slice_of_mem_trackEdges hedge (Sym2.mem_mk_right _ _)
        have h1 := hends c (end_of_mem_slice hij hj hcC hci) hc
        have h2 := hends t (end_of_mem_slice hij hj htC hti) ht
        exact hadj.ne (h1.trans h2.symm)
  have hrun := rchIn_map (H := H) (G := H.deleteEdges (trackEdges C)) π hmem hstep h
  have hai : a ∉ trackInterior C := ha.1
  have hbi : b ∉ trackInterior C := hb.1
  simpa only [hπ, ite_eq_right hai, ite_eq_right hbi] using hrun

/-! ### The exceptional piece lies inside the window -/

omit [DecidableEq W] [Fintype W] in
/-- If a branch-free piece survives the deletion of the two ends of the window, then it lies on
the branch `B` (there is only one branch through those two vertices) and, walking along `B`
away from the window, it would reach an end of `B`, which is a branch-vertex. -/
private theorem exceptional_subset [Finite W] (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H)
    {B : List W} (hB : IsBranch H B) {i j : ℕ} (hij : i < j) (hj : j < B.length)
    {E : Set W}
    (hEsub : E ⊆ ({B[i]'(by omega), B[j]'hj} : Set W)ᶜ)
    (hEcl : ∀ e ∈ E, ∀ w ∈ ({B[i]'(by omega), B[j]'hj} : Set W)ᶜ, H.Adj e w → w ∈ E)
    (hEnb : ∀ e ∈ E, e ∉ branchVertices H)
    (hEq : E.Nonempty → ∃ q : List W, IsBranch H q ∧
      E ∪ ({B[i]'(by omega), B[j]'hj} : Set W) ⊆ {v : W | v ∈ q}) :
    ∀ w ∈ E, w ∈ trackInterior (trackSlice B i j) := by
  have := Fintype.ofFinite W
  classical
  have hB2 : 2 ≤ B.length := by omega
  obtain ⟨⟨_, hnd, hadjB⟩, _, _⟩ := id hB
  have hBne : B[i]'(by omega) ≠ B[j]'hj := by
    intro h
    exact absurd (hnd.getElem_inj_iff.mp h) (by omega)
  -- the two ends of `B` are branch-vertices
  obtain ⟨n, J, hJ, hsubdiv⟩ := hc3
  have hc3' : CyclicallyThreeConnected H := ⟨n, J, hJ, hsubdiv⟩
  have hbv := branchEnds_mem_branchVertices
    J hJ H hsubdiv B (B[0]'(by omega)) (B[B.length - 1]'(by omega)) hB
    (branch_from_ends hB hB2)
    (by unfold trackLength; omega)
  intro w hw
  obtain ⟨q, hqb, hsub⟩ := hEq ⟨w, hw⟩
  have hiq : B[i]'(by omega) ∈ q := hsub (Or.inr (by left; rfl))
  have hjq : B[j]'hj ∈ q := hsub (Or.inr (by right; rfl))
  have hq2 : 2 ≤ q.length := by
    by_contra hcon
    interval_cases h : q.length
    · simp only [List.length_eq_zero_iff] at h
      rw [h] at hiq; simp at hiq
    · obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h
      rw [hz] at hiq hjq
      simp only [List.mem_singleton] at hiq hjq
      exact hBne (hiq.trans hjq.symm)
  have hEqE : trackEdges B = trackEdges q :=
    trackEdges_eq_of_two_common hc3' hB hqb hB2 hq2 hBne
      (List.getElem_mem _) (List.getElem_mem _) hiq hjq
  have hwB : w ∈ B := mem_of_trackEdges_eq hq2 hEqE.symm (hsub (Or.inl hw))
  obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hwB
  have hki : k ≠ i := by
    intro h
    refine hEsub hw ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inl (by rw [← hkw, getElem_eq_of_index_eq B h _ _])
  have hkj : k ≠ j := by
    intro h
    refine hEsub hw ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inr (by rw [← hkw, getElem_eq_of_index_eq B h _ _])
  -- membership of `B[m]` in the complement of the deleted pair, for `m` outside `[i, j]`
  have hcompl : ∀ (m : ℕ) (hm : m < B.length), m ≠ i → m ≠ j →
      B[m]'hm ∈ ({B[i]'(by omega), B[j]'hj} : Set W)ᶜ := by
    intro m hm hmi hmj hbad
    rcases hbad with h | h
    · exact hmi (hnd.getElem_inj_iff.mp h)
    · exact hmj (hnd.getElem_inj_iff.mp h)
  rcases Nat.lt_trichotomy k i with hlt | heq | hgt
  · exfalso
    have key : ∀ (d m : ℕ) (hm : m < B.length), m + d = k → B[m]'hm ∈ E := by
      intro d
      induction d with
      | zero =>
          intro m hm hmk
          rw [getElem_eq_of_index_eq B (by omega) hm hk, hkw]
          exact hw
      | succ e ih =>
          intro m hm hmk
          have hm1 : m + 1 < B.length := by omega
          have hprev : B[m + 1]'hm1 ∈ E := ih (m + 1) hm1 (by omega)
          exact hEcl _ hprev _ (hcompl m hm (by omega) (by omega)) (hadjB m hm1).symm
    exact hEnb _ (key k 0 (by omega) (by omega)) hbv.1
  · exact absurd heq hki
  · rcases Nat.lt_or_ge j k with hgt' | hle
    · exfalso
      have key : ∀ (d m : ℕ) (hm : m < B.length), k + d = m → B[m]'hm ∈ E := by
        intro d
        induction d with
        | zero =>
            intro m hm hmk
            rw [getElem_eq_of_index_eq B (by omega) hm hk, hkw]
            exact hw
        | succ e ih =>
            intro m hm hmk
            have hm1 : m - 1 < B.length := by omega
            have hprev : B[m - 1]'hm1 ∈ E := ih (m - 1) hm1 (by omega)
            have hm1' : m - 1 + 1 < B.length := by omega
            have hadj := hadjB (m - 1) hm1'
            rw [getElem_eq_of_index_eq B (by omega) hm1' hm] at hadj
            exact hEcl _ hprev _ (hcompl m hm (by omega) (by omega)) hadj
      exact hEnb _ (key (B.length - 1 - k) (B.length - 1) (by omega) (by omega)) hbv.2
    · exact (mem_trackInterior_trackSlice_iff hj (by omega)).mpr ⟨k, hk, hgt, by omega, hkw⟩

/-! ### The two connectivity statements -/

omit [DecidableEq W] [Fintype W] in
/-- In `H` with the edges of a stretch `C` of a branch deleted, the vertices not on `C` form a
connected set. -/
theorem complement_connected [Finite W] (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H)
    {B : List W} (hB : IsBranch H B) {i j : ℕ} (hij : i < j) (hj : j < B.length) :
    ConnectedSet (H.deleteEdges (trackEdges (trackSlice B i j)))
      (Outside (trackSlice B i j) \ {B[i]'(by omega), B[j]'hj}) := by
  have := Fintype.ofFinite W
  classical
  intro a b
  obtain ⟨E, hEsub, hEcl, hEnb, hEconn, hEbranch⟩ :=
    exists_exceptional hc3 (B[i]'(by omega)) (B[j]'hj)
  have hEint := exceptional_subset H hc3 hB hij hj hEsub hEcl hEnb hEbranch
  have hmem : ∀ z : W, z ∈ Outside (trackSlice B i j) \ ({B[i]'(by omega), B[j]'hj} : Set W) →
      z ∈ ({B[i]'(by omega), B[j]'hj} : Set W)ᶜ \ E := by
    intro z hz
    exact ⟨hz.2, fun hzE => hz.1 (hEint z hzE)⟩
  have hrch : ReachableIn H (({B[i]'(by omega), B[j]'hj} : Set W)ᶜ) (a : W) (b : W) :=
    hEconn _ (hmem _ a.2) _ (hmem _ b.2)
  have := window_transport H hB hij hj ({B[i]'(by omega), B[j]'hj} : Set W) (a : W)
    a.2
    (by
      intro t ht htP
      rcases ht with rfl | rfl
      · exact (htP (Or.inl rfl)).elim
      · exact (htP (Or.inr rfl)).elim)
    a.2 b.2 hrch
  exact this.choose_spec.choose_spec

omit [Fintype W] [DecidableEq W] in
/-- Neither end of the window is internal to it. -/
private theorem ends_outside_slice {B : List W} (hnd : B.Nodup) {i j : ℕ} (hij : i < j)
    (hj : j < B.length) :
    B[i]'(by omega) ∈ Outside (trackSlice B i j) ∧ B[j]'hj ∈ Outside (trackSlice B i j) := by
  constructor
  · intro hc
    obtain ⟨k, hk, hik, hkj, hkb⟩ := (mem_trackInterior_trackSlice_iff hj (by omega)).mp hc
    exact absurd (hnd.getElem_inj_iff.mp hkb) (by omega)
  · intro hc
    obtain ⟨k, hk, hik, hkj, hkb⟩ := (mem_trackInterior_trackSlice_iff hj (by omega)).mp hc
    exact absurd (hnd.getElem_inj_iff.mp hkb) (by omega)

omit [DecidableEq W] [Fintype W] in
/-- In `H` with the edges of a stretch `C` of a branch deleted, the vertices outside the interior of
`C`, other than the ends of an edge at an end of `C`, form a connected set. -/
theorem complement_delete_incident_connected [Finite W] (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H) {B : List W} (hB : IsBranch H B)
    {i j : ℕ} (hij : i < j) (hj : j < B.length) {u v : W}
    (hedge : s(u, v) ∈ incidentEdges H (B[i]'(by omega)) ∪ incidentEdges H (B[j]'hj)) :
    ConnectedSet (H.deleteEdges (trackEdges (trackSlice B i j)))
      (Outside (trackSlice B i j) \ {u, v}) := by
  have := Fintype.ofFinite W
  classical
  have hadj : H.Adj u v := by
    rcases hedge with h | h <;> exact h.1
  have hone : B[i]'(by omega) ∈ ({u, v} : Set W) ∨ B[j]'hj ∈ ({u, v} : Set W) := by
    rcases hedge with h | h
    · refine Or.inl ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Sym2.mem_iff.mp h.2
    · refine Or.inr ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Sym2.mem_iff.mp h.2
  have hconn := connected_compl_edge H
      hc3 hadj
  obtain ⟨⟨_, hnd, _⟩, _, _⟩ := id hB
  have houts := ends_outside_slice (B := B) hnd hij hj
  intro a b
  have hrch : ReachableIn H (({u, v} : Set W)ᶜ) (a : W) (b : W) :=
    ⟨a.2.2, b.2.2, hconn ⟨a, a.2.2⟩ ⟨b, b.2.2⟩⟩
  -- choose the surviving end of the window, if there is one
  have hchoice : ∃ w₀ : W, w₀ ∈ Outside (trackSlice B i j) \ ({u, v} : Set W) ∧
      ∀ t : W, (t = B[i]'(by omega) ∨ t = B[j]'hj) → t ∉ ({u, v} : Set W) → t = w₀ := by
    by_cases hi : B[i]'(by omega) ∈ ({u, v} : Set W)
    · by_cases hj' : B[j]'hj ∈ ({u, v} : Set W)
      · refine ⟨(a : W), a.2, ?_⟩
        rintro t (rfl | rfl) ht
        · exact absurd hi ht
        · exact absurd hj' ht
      · refine ⟨B[j]'hj, ⟨houts.2, hj'⟩, ?_⟩
        rintro t (rfl | rfl) ht
        · exact absurd hi ht
        · rfl
    · refine ⟨B[i]'(by omega), ⟨houts.1, hi⟩, ?_⟩
      rintro t (rfl | rfl) ht
      · rfl
      · rcases hone with h | h
        · exact absurd h hi
        · exact absurd h ht
  obtain ⟨w₀, hw₀, hends⟩ := hchoice
  exact (window_transport H hB hij hj ({u, v} : Set W) w₀ hw₀ hends a.2 b.2
    hrch).choose_spec.choose_spec

end PaperLib.PerfectGraph
