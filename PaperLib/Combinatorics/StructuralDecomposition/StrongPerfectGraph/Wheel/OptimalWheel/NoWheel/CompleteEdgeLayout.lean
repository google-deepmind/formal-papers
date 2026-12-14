/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.FewestCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteRuns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.FourCompleteEdges
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# The layout of the four complete edges

A wheel that is not odd and has exactly four `Y`-complete rim edges has them in two pairs of
consecutive edges. On cyclic positions, the complete edges are those at positions `k, k + 1, k + d,
k + d + 1`, with `2 ≤ d` and `d + 2 ≤ n`, where `n` is the rim length.

## Main results

* `exists_yEdge_layout`: the positions of the complete edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

/-- Running count of `Y`-complete rim edges starting from cyclic position `k`. -/
private noncomputable def runningYEdgeCount (G : SimpleGraph V) (Y : Set V) (C : List V)
    (k j : ℕ) : ℕ :=
  ∑ x ∈ Finset.range j, (if CycEdge G Y C (k + x) then 1 else 0)

/-- The running count at zero is zero. -/
private theorem runningYEdgeCount_zero (k : ℕ) : runningYEdgeCount G Y C k 0 = 0 := by
  simp only [runningYEdgeCount, Finset.range_zero, Finset.sum_empty]

/-- Stepping the running count adds `1` for a `Y`-complete edge and `0` otherwise. -/
private theorem runningYEdgeCount_succ (k j : ℕ) :
    runningYEdgeCount G Y C k (j + 1) =
      runningYEdgeCount G Y C k j + (if CycEdge G Y C (k + j) then 1 else 0) :=
  Finset.sum_range_succ _ _

/-- The running count is monotone in its length argument. -/
private theorem runningYEdgeCount_mono (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    runningYEdgeCount G Y C k a ≤ runningYEdgeCount G Y C k b := by
  refine Finset.sum_le_sum_of_subset ?_
  intro x hx
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hab)

/-- Over one full traversal of a hole with four `Y`-complete edges, the running count is `4`. -/
private theorem runningYEdgeCount_length (hC : IsHoleList G C) (h4 : yEdgeCount G Y C = 4)
    (k : ℕ) : runningYEdgeCount G Y C k C.length = 4 := by
  have h1 := cycCount_add (G := G) (Y := Y) (C := C) k C.length
  have h2 := cycCount_add_length (G := G) (Y := Y) (C := C) k
  have h3 : cycCount G Y C C.length = 4 := by
    rw [← yEdgeCount_eq_card hC]; exact h4
  dsimp only [runningYEdgeCount]
  omega

/-- If no position in `[a, b)` carries a `Y`-complete edge, then the running count is constant from
`a` to `b`. -/
private theorem runningYEdgeCount_eq_of_not_cycEdge (k a b : ℕ) (hab : a ≤ b)
    (hno : ∀ i, a ≤ i → i < b → ¬ CycEdge G Y C (k + i)) :
    runningYEdgeCount G Y C k b = runningYEdgeCount G Y C k a := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
  induction m with
  | zero => simp
  | succ q ih =>
    have hqe : ¬ CycEdge G Y C (k + (a + q)) := hno (a + q) (by omega) (by omega)
    rw [show a + (q + 1) = (a + q) + 1 from by omega, runningYEdgeCount_succ, ite_eq_right hqe,
      ih (by omega) (fun i h1 h2 => hno i h1 (by omega)), Nat.add_zero]

/-- When the maximal odd run starting at `k` has length `3`, the four `Y`-complete rim edges form
two pairs of consecutive edges separated by a gap. -/
private theorem exists_yEdge_layout_of_three_run (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    (hw : IsWheel G C Y) (hno : ¬ IsOddWheel G C Y) (h4 : yEdgeCount G Y C = 4) {k : ℕ}
    (hall : ∀ s : ℕ, s < 3 → CycVert G Y C (k + s))
    (hnext : ¬ CycVert G Y C (k + 3))
    (hprev : ¬ CycVert G Y C (k + (C.length - 1))) :
    ∃ d : ℕ, 2 ≤ d ∧ d + 2 ≤ C.length ∧
      ∀ i : ℕ, i < C.length →
        (CycEdge G Y C (k + i) ↔ (i = 0 ∨ i = 1 ∨ i = d ∨ i = d + 1)) := by
  have hg0 := runningYEdgeCount_zero (G := G) (Y := Y) (C := C) k
  have hgsucc := runningYEdgeCount_succ (G := G) (Y := Y) (C := C) k
  have hgn := runningYEdgeCount_length hC h4 k
  have he0 : CycEdge G Y C (k + 0) := cycEdge_of_run hC hall (t := 0) (by omega)
  have he1 : CycEdge G Y C (k + 1) := cycEdge_of_run hC hall (t := 1) (by omega)
  have hne2 : ¬ CycEdge G Y C (k + 2) := by
    intro h
    have hv := cycVert_succ_of_cycEdge hC h
    rw [show k + 2 + 1 = k + 3 from by omega] at hv
    exact hnext hv
  have hnelast : ¬ CycEdge G Y C (k + (C.length - 1)) :=
    fun h => hprev (cycVert_of_cycEdge hC h)
  have hg3 : runningYEdgeCount G Y C k 3 = 2 := by
    have e0 : runningYEdgeCount G Y C k 1 = runningYEdgeCount G Y C k 0 + 1 := by
      have h := hgsucc 0; rw [ite_eq_left he0] at h; exact h
    have e1 : runningYEdgeCount G Y C k 2 = runningYEdgeCount G Y C k 1 + 1 := by
      have h := hgsucc 1; rw [ite_eq_left he1] at h; exact h
    have e2 : runningYEdgeCount G Y C k 3 = runningYEdgeCount G Y C k 2 + 0 := by
      have h := hgsucc 2; rw [ite_eq_right hne2] at h; exact h
    omega
  have hgn1 : runningYEdgeCount G Y C k (C.length - 1) = 4 := by
    have e := hgsucc (C.length - 1)
    rw [ite_eq_right hnelast, show C.length - 1 + 1 = C.length from by omega] at e
    omega
  have hex : ∃ i : ℕ, 3 ≤ i ∧ i < C.length - 1 ∧ CycEdge G Y C (k + i) := by
    by_contra hcon
    push Not at hcon
    have hcc := runningYEdgeCount_eq_of_not_cycEdge (G := G) (Y := Y) (C := C) k 3
      (C.length - 1) (by omega) hcon
    omega
  obtain ⟨d, ⟨hd3, hdn, hde⟩, hdmin⟩ :
      ∃ d : ℕ, (3 ≤ d ∧ d < C.length - 1 ∧ CycEdge G Y C (k + d)) ∧
        ∀ i, i < d → ¬ (3 ≤ i ∧ i < C.length - 1 ∧ CycEdge G Y C (k + i)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hlow : ∀ i : ℕ, 2 ≤ i → i < d → ¬ CycEdge G Y C (k + i) := by
    intro i h2 hid
    rcases Nat.eq_or_lt_of_le h2 with h | h
    · rw [← h]; exact hne2
    · exact fun hce => hdmin i hid ⟨by omega, by omega, hce⟩
  have hgd : runningYEdgeCount G Y C k d = 2 := by
    rw [runningYEdgeCount_eq_of_not_cycEdge (G := G) (Y := Y) (C := C) k 3 d (by omega)
      (fun i h1 h2 => hlow i (by omega) h2), hg3]
  have hvd : CycVert G Y C (k + d) := cycVert_of_cycEdge hC hde
  have hvd1 : CycVert G Y C (k + d + 1) := cycVert_succ_of_cycEdge hC hde
  have hed1 : CycEdge G Y C (k + (d + 1)) := by
    by_contra hcon
    have hnv2 : ¬ CycVert G Y C (k + d + 2) := by
      intro h
      refine hcon ((cycEdge_iff hC).mpr ⟨?_, ?_⟩)
      · rw [show k + (d + 1) = k + d + 1 from by omega]; exact hvd1
      · rw [show k + (d + 1) + 1 = k + d + 2 from by omega]; exact h
    have hnvprev : ¬ CycVert G Y C (k + d + (C.length - 1)) := by
      intro h
      have h' : CycVert G Y C (k + (d - 1)) := by
        refine (cycVert_congr ?_).mp h
        rw [show k + d + (C.length - 1) = (k + (d - 1)) + C.length from by omega,
          Nat.add_mod_right]
      refine hlow (d - 1) (by omega) (by omega) ((cycEdge_iff hC).mpr ⟨h', ?_⟩)
      rw [show k + (d - 1) + 1 = k + d from by omega]; exact hvd
    have hallD : ∀ s : ℕ, s < 2 → CycVert G Y C (k + d + s) := by
      intro s hs
      interval_cases s
      · simpa using hvd
      · exact hvd1
    have hodd2 := run_length_odd hC hw hno (k := k + d) (L := 2) (by omega) (by omega) hallD
      hnv2 hnvprev
    omega
  have hgd2 : runningYEdgeCount G Y C k (d + 2) = 4 := by
    have e0 := hgsucc d; rw [ite_eq_left hde] at e0
    have e1 := hgsucc (d + 1); rw [ite_eq_left hed1] at e1
    rw [show d + 1 + 1 = d + 2 from by omega] at e1
    omega
  refine ⟨d, by omega, by omega, ?_⟩
  intro i hi
  constructor
  · intro hce
    by_contra hcon
    push Not at hcon
    obtain ⟨c0, c1, c2, c3⟩ := hcon
    rcases Nat.lt_or_ge i d with hid | hid
    · exact hlow i (by omega) hid hce
    · have h1 : runningYEdgeCount G Y C k (i + 1) = runningYEdgeCount G Y C k i + 1 := by
        rw [hgsucc i, ite_eq_left hce]
      have h2 := runningYEdgeCount_mono (G := G) (Y := Y) (C := C) k (by omega : d + 2 ≤ i)
      have h3 := runningYEdgeCount_mono (G := G) (Y := Y) (C := C) k (by omega : i + 1 ≤ C.length)
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact he0
    · exact he1
    · exact hde
    · exact hed1

/-- When the maximal odd run starting at `k` has length `5`, the four `Y`-complete rim edges are
the four consecutive positions `k, k + 1, k + 2, k + 3`. -/
private theorem exists_yEdge_layout_of_five_run (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    (h4 : yEdgeCount G Y C = 4) {k : ℕ}
    (hall : ∀ s : ℕ, s < 5 → CycVert G Y C (k + s)) :
    ∃ d : ℕ, 2 ≤ d ∧ d + 2 ≤ C.length ∧
      ∀ i : ℕ, i < C.length →
        (CycEdge G Y C (k + i) ↔ (i = 0 ∨ i = 1 ∨ i = d ∨ i = d + 1)) := by
  have hg0 := runningYEdgeCount_zero (G := G) (Y := Y) (C := C) k
  have hgsucc := runningYEdgeCount_succ (G := G) (Y := Y) (C := C) k
  have hgn := runningYEdgeCount_length hC h4 k
  have he0 : CycEdge G Y C (k + 0) := cycEdge_of_run hC hall (t := 0) (by omega)
  have he1 : CycEdge G Y C (k + 1) := cycEdge_of_run hC hall (t := 1) (by omega)
  have he2 : CycEdge G Y C (k + 2) := cycEdge_of_run hC hall (t := 2) (by omega)
  have he3 : CycEdge G Y C (k + 3) := cycEdge_of_run hC hall (t := 3) (by omega)
  have hg4 : runningYEdgeCount G Y C k 4 = 4 := by
    have e0 : runningYEdgeCount G Y C k 1 = runningYEdgeCount G Y C k 0 + 1 := by
      have h := hgsucc 0; rw [ite_eq_left he0] at h; exact h
    have e1 : runningYEdgeCount G Y C k 2 = runningYEdgeCount G Y C k 1 + 1 := by
      have h := hgsucc 1; rw [ite_eq_left he1] at h; exact h
    have e2 : runningYEdgeCount G Y C k 3 = runningYEdgeCount G Y C k 2 + 1 := by
      have h := hgsucc 2; rw [ite_eq_left he2] at h; exact h
    have e3 : runningYEdgeCount G Y C k 4 = runningYEdgeCount G Y C k 3 + 1 := by
      have h := hgsucc 3; rw [ite_eq_left he3] at h; exact h
    omega
  refine ⟨2, le_rfl, by omega, ?_⟩
  intro i hi
  constructor
  · intro hce
    by_contra hcon
    push Not at hcon
    obtain ⟨c0, c1, c2, c3⟩ := hcon
    have h1 : runningYEdgeCount G Y C k (i + 1) = runningYEdgeCount G Y C k i + 1 := by
      rw [hgsucc i, ite_eq_left hce]
    have h2 := runningYEdgeCount_mono (G := G) (Y := Y) (C := C) k (by omega : 4 ≤ i)
    have h3 := runningYEdgeCount_mono (G := G) (Y := Y) (C := C) k (by omega : i + 1 ≤ C.length)
    omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact he0
    · exact he1
    · exact he2
    · exact he3

/-- Let `(C, Y)` be a wheel that is not odd, on a hole of length `n ≥ 6`, with exactly four
`Y`-complete rim edges. Then there are `k` and `d` with `2 ≤ d` and `d + 2 ≤ n` such that the
`Y`-complete edges of the rim are exactly those at the cyclic positions `k, k + 1, k + d, k + d +
1`. -/
theorem exists_yEdge_layout (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    (hw : IsWheel G C Y) (hno : ¬ IsOddWheel G C Y)
    (h4 : yEdgeCount G Y C = 4) :
    ∃ k d : ℕ, 2 ≤ d ∧ d + 2 ≤ C.length ∧
      ∀ i : ℕ, i < C.length →
        (CycEdge G Y C (k + i) ↔ (i = 0 ∨ i = 1 ∨ i = d ∨ i = d + 1)) := by
  classical
  have hn : 0 < C.length := by omega
  obtain ⟨j, hj⟩ := exists_not_cycVert hC hn6 h4
  obtain ⟨m, hmlt, hme⟩ := exists_cycEdge (Y := Y) hC (by omega)
  have hmv : CycVert G Y C m := cycVert_of_cycEdge hC hme
  obtain ⟨k, L, hL1, hL2, hLodd, hall, hnext, hprev, t, htL, hteq⟩ :=
    exists_odd_run hC hw hno hmv hj
  have hedge : CycEdge G Y C (k + t) := (cycEdge_congr hteq).mpr hme
  have hL35 : L = 3 ∨ L = 5 :=
    run_length_eq_three_or_five hC h4 hL2 hLodd hall hnext htL hedge
  rcases hL35 with rfl | rfl
  · obtain ⟨d, hd⟩ := exists_yEdge_layout_of_three_run hC hn6 hw hno h4 hall hnext hprev
    exact ⟨k, d, hd⟩
  · obtain ⟨d, hd⟩ := exists_yEdge_layout_of_five_run hC hn6 h4 hall
    exact ⟨k, d, hd⟩

end PaperLib.PerfectGraph
