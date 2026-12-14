/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityCount
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Segment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import Mathlib.Tactic.TypeStar

/-!
# Complete edges and runs of complete vertices

For a hole `C`, the `m`-th cyclic edge joins the vertices at positions `m` and `m + 1` modulo `|C|`,
and `cycCount G Y C k` counts the `Y`-complete edges among the first `k` cyclic edges. A cyclic edge
is `Y`-complete exactly when the vertices at both of its positions are `Y`-complete. This file
proves this correspondence, and uses it to show that for a wheel that is not an odd wheel, every
maximal run of `Y`-complete positions has odd length.

## Main results

* `cycEdge_iff`: edges and positions
* `run_odd_of_not_isOddWheel`: runs have odd length

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

/-! ### Edges versus positions -/

/-- Two cyclically consecutive positions of a hole carry adjacent vertices. -/
theorem adj_of_succ_pos (hC : IsHoleList G C) (hn : 0 < C.length) (m : ℕ) :
    G.Adj (C[m % C.length]'(Nat.mod_lt _ hn)) (C[(m + 1) % C.length]'(Nat.mod_lt _ hn)) := by
  refine (hC.adj_iff (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)).mpr (Or.inl ?_)
  rw [Nat.mod_add_mod]

/-- The `m`-th cyclic edge of a hole is `Y`-complete exactly when the positions `m` and `m + 1` are
both `Y`-complete. -/
theorem cycEdge_iff (hC : IsHoleList G C) {m : ℕ} :
    CycEdge G Y C m ↔ (CycVert G Y C m ∧ CycVert G Y C (m + 1)) := by
  have hn : 0 < C.length := by have := hC.1; omega
  constructor
  · rintro ⟨u, v, hu, hv, hadj, hcu, hcv⟩
    exact ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩
  · rintro ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩
    refine ⟨u, v, hu, hv, ?_, hcu, hcv⟩
    have hue : (C[m % C.length]'(Nat.mod_lt _ hn)) = u := by
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hu
      exact Option.some_inj.mp hu
    have hve : (C[(m + 1) % C.length]'(Nat.mod_lt _ hn)) = v := by
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hv
      exact Option.some_inj.mp hv
    rw [← hue, ← hve]
    exact adj_of_succ_pos hC hn m

/-- A `Y`-complete edge gives a `Y`-complete vertex at its first end. -/
theorem cycVert_of_cycEdge (hC : IsHoleList G C) {m : ℕ} (h : CycEdge G Y C m) :
    CycVert G Y C m := ((cycEdge_iff hC).mp h).1

/-- A `Y`-complete edge gives a `Y`-complete vertex at its second end. -/
theorem cycVert_succ_of_cycEdge (hC : IsHoleList G C) {m : ℕ} (h : CycEdge G Y C m) :
    CycVert G Y C (m + 1) := ((cycEdge_iff hC).mp h).2

/-! ### The parity of a maximal run -/

/-- For a wheel that is not an odd wheel, no maximal run of `Y`-complete positions has even length.
A maximal run is a segment, and an odd segment has an even number of vertices. -/
theorem run_odd_of_not_isOddWheel (hC : IsHoleList G C)
    (hw : IsWheel G C Y) (hno : ¬ IsOddWheel G C Y)
    {k L : ℕ} (h1 : 1 ≤ L) (h2 : L + 1 ≤ C.length)
    (hall : ∀ t < L, CycVert G Y C (k + t))
    (hnext : ¬ CycVert G Y C (k + L))
    (hprev : ¬ CycVert G Y C (k + (C.length - 1))) :
    ¬ Even L := by
  intro hev
  have hlen : ((C.rotate k).take L).length = L := by
    simp only [List.length_take, List.length_rotate]
    omega
  refine hno ⟨hw, (C.rotate k).take L, isSegment_of_run hC h1 h2 hall hnext hprev, ?_⟩
  rw [odd_pathLength_iff_even_length (by rw [hlen]; exact h1), hlen]
  exact hev

/-- For a wheel that is not an odd wheel, every maximal run of `Y`-complete positions, of length `L`
with `L + 1 ≤ |C|`, has `L` odd. -/
theorem run_length_odd (hC : IsHoleList G C)
    (hw : IsWheel G C Y) (hno : ¬ IsOddWheel G C Y)
    {k L : ℕ} (h1 : 1 ≤ L) (h2 : L + 1 ≤ C.length)
    (hall : ∀ t < L, CycVert G Y C (k + t))
    (hnext : ¬ CycVert G Y C (k + L))
    (hprev : ¬ CycVert G Y C (k + (C.length - 1))) :
    L % 2 = 1 := by
  have := run_odd_of_not_isOddWheel hC hw hno h1 h2 hall hnext hprev
  rw [Nat.even_iff] at this
  omega

/-- For a wheel that is not an odd wheel, every `Y`-complete position lies in a maximal run of
`Y`-complete positions of odd length, as long as some position is not `Y`-complete. -/
theorem exists_odd_run (hC : IsHoleList G C) (hw : IsWheel G C Y) (hno : ¬ IsOddWheel G C Y)
    {i j : ℕ} (hi : CycVert G Y C i) (hj : ¬ CycVert G Y C j) :
    ∃ (k L : ℕ), 1 ≤ L ∧ L + 1 ≤ C.length ∧ L % 2 = 1 ∧
      (∀ t < L, CycVert G Y C (k + t)) ∧
      ¬ CycVert G Y C (k + L) ∧ ¬ CycVert G Y C (k + (C.length - 1)) ∧
      (∃ t < L, (k + t) % C.length = i % C.length) := by
  obtain ⟨k, L, h1, h2, hall, hnext, hprev, hcov⟩ := exists_run_of_cycVert hC hi hj
  exact ⟨k, L, h1, h2, run_length_odd hC hw hno h1 h2 hall hnext hprev, hall, hnext, hprev, hcov⟩

/-- A run of `Y`-complete positions of length `L` carries a `Y`-complete edge at each of its
first `L - 1` positions. -/
theorem cycEdge_of_run (hC : IsHoleList G C) {k L : ℕ}
    (hall : ∀ t < L, CycVert G Y C (k + t)) {t : ℕ} (ht : t + 1 < L) :
    CycEdge G Y C (k + t) := by
  refine (cycEdge_iff hC).mpr ⟨hall t (by omega), ?_⟩
  have e : k + t + 1 = k + (t + 1) := by omega
  rw [e]
  exact hall (t + 1) ht

/-- Conversely, the position just past the end of a maximal run carries no `Y`-complete
edge, and neither does the position just before its start. -/
theorem not_cycEdge_at_run_end (hC : IsHoleList G C) {k L : ℕ}
    (hnext : ¬ CycVert G Y C (k + L)) : ¬ CycEdge G Y C (k + L) :=
  fun h => hnext (cycVert_of_cycEdge hC h)

end PaperLib.PerfectGraph
