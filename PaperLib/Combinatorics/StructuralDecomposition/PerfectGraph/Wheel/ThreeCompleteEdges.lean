/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.FewestCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Three complete rim edges give a wheel

A wheel needs two disjoint `Y`-complete rim edges, but arguments usually only know how many there
are. Three edges that pairwise meet share a common end or form a triangle, and neither can happen
for edges of a hole of length at least four. This file shows that a hole of length at least six with
a nonempty anticonnected set `Y` off it and at least three `Y`-complete edges is a wheel.

## Main results

* `isWheel_of_three_yEdges`: three edges suffice

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Cyclic-successor arithmetic -/

/-- The cyclic successor of an index below `n`, with the `%` eliminated. -/
private theorem succ_mod_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  by_cases h : i + 1 = n
  · simp [h]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

/-- Characterizes cyclic succession modulo `n` without the `%` operator. -/
private theorem succ_iff {n x y : ℕ} (hx : x < n) (hy : y < n) :
    y = (x + 1) % n ↔ (y = x + 1 ∨ (x + 1 = n ∧ y = 0)) := by
  rw [succ_mod_eq hx]
  by_cases h : x + 1 = n
  · rw [ite_eq_left h]
    constructor
    · intro hy0; exact Or.inr ⟨h, hy0⟩
    · rintro (rfl | ⟨-, hy0⟩)
      · omega
      · exact hy0
  · rw [ite_eq_right h]
    constructor
    · intro he; exact Or.inl he
    · rintro (he | ⟨hcon, -⟩)
      · exact he
      · exact absurd hcon h

/-- The cyclic successor map is injective below `n`. -/
private theorem succ_mod_inj {n p q : ℕ} (hp : p < n) (hq : q < n)
    (h : (p + 1) % n = (q + 1) % n) : p = q := by
  rw [succ_mod_eq hp, succ_mod_eq hq] at h
  split_ifs at h <;> omega

/-- **The combinatorial core.**  Among three distinct indices of a cycle of length `≥ 4`, two
are not cyclically consecutive.  (Three pairwise cyclically-consecutive indices would be a
triangle in the cycle, which needs `n = 3`.) -/
private theorem exists_far_pair {n a b c : ℕ} (hn : 4 ≤ n)
    (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p q : ℕ, p < n ∧ q < n ∧ p ≠ q ∧
      q ≠ (p + 1) % n ∧ p ≠ (q + 1) % n ∧
      (p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) := by
  by_cases hab' : b = (a + 1) % n ∨ a = (b + 1) % n
  · by_cases hac' : c = (a + 1) % n ∨ a = (c + 1) % n
    · -- `b` and `c` are the two cyclic neighbours of `a`; they are not neighbours of each other
      rw [succ_iff ha hb, succ_iff hb ha] at hab'
      rw [succ_iff ha hc, succ_iff hc ha] at hac'
      refine ⟨b, c, hb, hc, hbc, ?_, ?_, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
      · intro hcon; rw [succ_iff hb hc] at hcon; omega
      · intro hcon; rw [succ_iff hc hb] at hcon; omega
    · exact ⟨a, c, ha, hc, hac, fun h => hac' (Or.inl h), fun h => hac' (Or.inr h),
        Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨a, b, ha, hb, hab, fun h => hab' (Or.inl h), fun h => hab' (Or.inr h),
      Or.inl rfl, Or.inr (Or.inl rfl)⟩

/-! ### From a cyclic edge to its two ends -/

/-- The cyclic edge `eₘ` of `C`, read as an `EdgeComplete` fact about the two vertices
`C[m % n]` and `C[(m+1) % n]`. -/
private theorem edgeComplete_of_cycEdge {G : SimpleGraph V} {Y : Set V} {C : List V}
    (hn : 0 < C.length) {m : ℕ} (h : CycEdge G Y C m) :
    EdgeComplete G Y (C[m % C.length]'(Nat.mod_lt _ hn))
      (C[(m + 1) % C.length]'(Nat.mod_lt _ hn)) := by
  obtain ⟨u, v, hu, hv, hec⟩ := h
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hu hv
  rw [Option.some_inj.mp hu, Option.some_inj.mp hv]
  exact hec

/-! ### The main lemma -/

/-- If `C` is a hole of length at least six, `Y` is a nonempty anticonnected set disjoint from `C`,
and at least three edges of `C` are `Y`-complete, then two of those edges are disjoint and `(C, Y)`
is a wheel. -/
theorem isWheel_of_three_yEdges [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hC : IsHoleList G C) (hlen : 6 ≤ holeLength C)
    (hY : Y.Nonempty) (hYanti : AnticonnectedSet G Y) (hCY : ∀ v ∈ C, v ∉ Y)
    (h3 : 3 ≤ yEdgeCount G Y C) :
    IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have hn4 : 4 ≤ C.length := hC.1
  have hn : 0 < C.length := by omega
  -- pass from the `Sym2` count to the cyclic-edge count
  rw [yEdgeCount, ncard_yEdges_eq_cycCount hC,
    cycCount] at h3
  -- three distinct cyclic edge-indices
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hmem : ∀ x : ℕ, x ∈ ({a, b, c} : Finset ℕ) → x < C.length ∧ CycEdge G Y C x := by
    intro x hx
    have := Finset.mem_filter.mp (hTsub hx)
    exact ⟨Finset.mem_range.mp this.1, this.2⟩
  obtain ⟨ha, hcea⟩ := hmem a (by simp)
  obtain ⟨hb, hceb⟩ := hmem b (by simp)
  obtain ⟨hc, hcec⟩ := hmem c (by simp)
  -- two of them are not cyclically consecutive
  obtain ⟨p, q, hp, hq, hpq, hqp1, hpq1, hpin, hqin⟩ := exists_far_pair hn4 ha hb hc hab hac hbc
  have hcep : CycEdge G Y C p := by
    rcases hpin with rfl | rfl | rfl
    exacts [hcea, hceb, hcec]
  have hceq : CycEdge G Y C q := by
    rcases hqin with rfl | rfl | rfl
    exacts [hcea, hceb, hcec]
  -- the four ends, as indices
  have hpm : p % C.length = p := Nat.mod_eq_of_lt hp
  have hqm : q % C.length = q := Nat.mod_eq_of_lt hq
  have hep := edgeComplete_of_cycEdge hn hcep
  have heq := edgeComplete_of_cycEdge hn hceq
  refine ⟨hC, hlen, hY, hYanti, hCY,
    C[p % C.length]'(Nat.mod_lt _ hn), C[(p + 1) % C.length]'(Nat.mod_lt _ hn),
    C[q % C.length]'(Nat.mod_lt _ hn), C[(q + 1) % C.length]'(Nat.mod_lt _ hn),
    List.getElem_mem _, List.getElem_mem _, List.getElem_mem _, List.getElem_mem _,
    hep, heq, ?_, ?_, ?_, ?_⟩
  · -- `C[p] ≠ C[q]`
    exact hole_ne_of_ne_index hC _ _ (by rw [hpm, hqm]; exact hpq)
  · -- `C[p] ≠ C[q+1]`
    exact hole_ne_of_ne_index hC _ _ (by rw [hpm]; exact hpq1)
  · -- `C[p+1] ≠ C[q]`
    exact hole_ne_of_ne_index hC _ _ (by rw [hqm]; exact fun h => hqp1 h.symm)
  · -- `C[p+1] ≠ C[q+1]`
    exact hole_ne_of_ne_index hC _ _ (fun h => hpq (succ_mod_inj hp hq h))

/-- If `C` is a hole of length at least six, `Y` is nonempty, anticonnected and disjoint from `C`,
and `(C, Y)` is not a wheel, then `C` has at most two `Y`-complete edges. -/
theorem yEdgeCount_le_two_of_not_isWheel [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hC : IsHoleList G C) (hlen : 6 ≤ holeLength C)
    (hY : Y.Nonempty) (hYanti : AnticonnectedSet G Y) (hCY : ∀ v ∈ C, v ∉ Y)
    (hnw : ¬ IsWheel G C Y) :
    yEdgeCount G Y C ≤ 2 := by
  classical
  have := Fintype.ofFinite V
  by_contra h
  exact hnw (isWheel_of_three_yEdges hC hlen hY hYanti hCY (by omega))

end PaperLib.PerfectGraph
