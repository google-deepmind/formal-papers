/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Swapping the first two terms

A wheel system stays a wheel system when `x₀` and `x₁` are swapped. The proof of the height-two
theorem uses this symmetry several times. This file shows that the hypothesis, the conclusion, good
sets and the induction hypothesis all transfer along the swap.

## Main definitions

* `swapFirstTwo`: the swapped sequence

## Main results

* `isWheelSystem_swapFirstTwo`: the swap is a wheel system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A wheel stays a wheel when its rim is replaced by a hole with the same vertices and the same
length. -/
theorem isWheel_congr {G : SimpleGraph V} {W : Set V} {C D : List V}
    (hD : IsHoleList G D) (hlen : C.length = D.length) (hmem : ∀ v : V, v ∈ D ↔ v ∈ C)
    (h : IsWheel G C W) : IsWheel G D W := by
  obtain ⟨-, hC6, hWne, hWanti, hWdisj, a, b, c, d, ha, hb, hc, hd, hab, hcd,
    hac, had, hbc, hbd⟩ := h
  refine ⟨hD, ?_, hWne, hWanti, ?_, a, b, c, d, (hmem a).mpr ha, (hmem b).mpr hb,
    (hmem c).mpr hc, (hmem d).mpr hd, hab, hcd, hac, had, hbc, hbd⟩
  · simpa [holeLength, ← hlen] using hC6
  · intro v hv
    exact hWdisj v ((hmem v).mp hv)

/-- The sequence `x₁, x₀, x₂, x₃, …`. -/
@[expose] def swapFirstTwo (x : ℕ → V) : ℕ → V :=
  fun n => if n = 0 then x 1 else if n = 1 then x 0 else x n

omit [Fintype V] [DecidableEq V] in
/-- The first term of the swapped sequence is `x₁`. -/
theorem swapFirstTwo_zero (x : ℕ → V) : swapFirstTwo x 0 = x 1 := by simp [swapFirstTwo]

omit [Fintype V] [DecidableEq V] in
/-- The second term of the swapped sequence is `x₀`. -/
theorem swapFirstTwo_one (x : ℕ → V) : swapFirstTwo x 1 = x 0 := by simp [swapFirstTwo]

omit [Fintype V] [DecidableEq V] in
/-- The swap does not change `x₂`. -/
theorem swapFirstTwo_two (x : ℕ → V) : swapFirstTwo x 2 = x 2 := by simp [swapFirstTwo]

omit [Fintype V] [DecidableEq V] in
private theorem sw_apply (x : ℕ → V) (n : ℕ) :
    swapFirstTwo x n = x (if n = 0 then 1 else if n = 1 then 0 else n) := by
  simp only [swapFirstTwo]; split_ifs <;> rfl

omit [DecidableEq V] [Fintype V] in
/-- Swapping twice gives the original sequence. -/
theorem swapFirstTwo_swapFirstTwo [Finite V] (x : ℕ → V) : swapFirstTwo (swapFirstTwo x) = x := by
  classical
  have := Fintype.ofFinite V
  funext n
  by_cases h0 : n = 0
  · subst h0; rw [swapFirstTwo_zero, swapFirstTwo_one]
  by_cases h1 : n = 1
  · subst h1; rw [swapFirstTwo_one, swapFirstTwo_zero]
  · rw [sw_apply, sw_apply]
    simp [h0, h1]

omit [DecidableEq V] [Fintype V] in
private theorem sw_X1 [Finite V] (x : ℕ → V) : wheelSystemX (swapFirstTwo x) 1 = wheelSystemX x
    1 := by
  classical
  have := Fintype.ofFinite V
  rw [wheelSystemX_one_eq_pair, wheelSystemX_one_eq_pair, swapFirstTwo_zero, swapFirstTwo_one]
  exact Set.pair_comm _ _

omit [DecidableEq V] [Fintype V] in
/-- The swap does not change `A₁`. -/
theorem wheelSystemA_one_swapFirstTwo [Finite V] (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ
    → V) :
    wheelSystemA G z A₀ (swapFirstTwo x) 1 = wheelSystemA G z A₀ x 1 := by
  classical
  have := Fintype.ofFinite V
  simp only [wheelSystemA, sw_X1]

omit [DecidableEq V] [Fintype V] in
/-- If `x₀, x₁, x₂` is a wheel system, so is `x₁, x₀, x₂`. -/
theorem isWheelSystem_swapFirstTwo [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) : IsWheelSystem G z A₀ (swapFirstTwo x) 2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨h1, hinj, hout, ⟨he0, he1, hnc⟩, hcond2, hcond3, hz⟩ := hws
  refine ⟨h1, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j hj k hk hjk
    rw [sw_apply, sw_apply] at hjk
    have := hinj _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) hjk
    split_ifs at this <;> omega
  · intro j hj
    rw [sw_apply]
    exact hout _ (by split_ifs <;> omega)
  · rw [swapFirstTwo_zero]; exact he1
  · rw [swapFirstTwo_one]; exact he0
  · intro a ha hcon
    refine hnc a ha ?_
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    refine hcon v ?_
    simp only [swapFirstTwo_zero, swapFirstTwo_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · intro i hi2 hi2'
    have hi : i = 2 := by omega
    subst hi
    obtain ⟨B, hB0, hBc, ⟨b, hbB, hadj⟩, hBz, hBX⟩ := hcond2 2 (by omega) (by omega)
    exact ⟨B, hB0, hBc, ⟨b, hbB, by rw [swapFirstTwo_two]; exact hadj⟩, hBz,
      by simp only [show (2 : ℕ) - 1 = 1 from rfl, sw_X1]; exact hBX⟩
  · intro i hi1 hi2
    interval_cases i
    · intro hcon
      refine hcond3 1 (by omega) (by omega) ?_
      intro v hv
      obtain ⟨j, hj, rfl⟩ := hv
      have hj0 : j = 0 := by omega
      subst hj0
      have h := hcon (swapFirstTwo x 0) ⟨0, le_rfl, rfl⟩
      rw [swapFirstTwo_zero, swapFirstTwo_one] at h
      exact h.symm
    · simp only [swapFirstTwo_two, show (2 : ℕ) - 1 = 1 from rfl, sw_X1]
      exact hcond3 2 (by omega) (by omega)
  · intro j hj
    rw [sw_apply]
    exact hz _ (by split_ifs <;> omega)

omit [DecidableEq V] [Fintype V] in
/-- The hypotheses of the height-two theorem transfer along the swap. -/
theorem heightTwoHypothesis_swapFirstTwo [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ
    → V} {Y : Set V}
    (h : HeightTwoHypothesis G z A₀ x Y) : HeightTwoHypothesis G z A₀ (swapFirstTwo x) Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hsub, hanti, h0, h1, h2, hnb⟩ := h
  refine ⟨?_, hanti, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨ha, hb, hc, hd⟩ := hsub w hw
    exact ⟨ha, by
        rw [swapFirstTwo_zero]; exact hc, by
          rw [swapFirstTwo_one]; exact hb, by rw [swapFirstTwo_two]; exact hd⟩
  · rw [swapFirstTwo_zero]; exact h1
  · rw [swapFirstTwo_one]; exact h0
  · rw [swapFirstTwo_two]; exact h2
  · intro w hw hnadj
    rw [swapFirstTwo_two] at hnadj
    rw [wheelSystemA_one_swapFirstTwo]
    exact hnb w hw hnadj

omit [DecidableEq V] [Fintype V] in
/-- The conclusion of the height-two theorem transfers along the swap. -/
theorem heightTwoConclusion_swapFirstTwo [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ
    → V} {Y : Set V}
    (h : HeightTwoConclusion G z A₀ x Y) : HeightTwoConclusion G z A₀ (swapFirstTwo x) Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hz, C, hW, h0, h1, hzC, hCsub⟩ := h
  refine ⟨hz, C, hW, by
      rw [swapFirstTwo_zero]; exact h1, by rw [swapFirstTwo_one]; exact h0, hzC, ?_⟩
  rw [swapFirstTwo_zero, swapFirstTwo_one, wheelSystemA_one_swapFirstTwo]
  intro v hv
  rcases hCsub hv with hh | hh
  · refine Or.inl ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh ⊢
    tauto
  · exact Or.inr hh

omit [DecidableEq V] [Fintype V] in
/-- A good set stays good after the swap. -/
theorem isGoodSet_swapFirstTwo [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y :
    Set V}
    {y : V} {A : Set V} (h : IsGoodSet G z A₀ x Y y A) : IsGoodSet G z A₀ (swapFirstTwo x) Y y
        A := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hsub, hconn, h0, h1, h2, hY, hy⟩ := h
  exact ⟨by
      rw [wheelSystemA_one_swapFirstTwo]; exact hsub, hconn, by rw [swapFirstTwo_zero]; exact h1,
    by rw [swapFirstTwo_one]; exact h0, by rw [swapFirstTwo_two]; exact h2,
    by simpa only [swapFirstTwo_two] using hY, hy⟩

omit [DecidableEq V] [Fintype V] in
/-- Both parts of the induction hypothesis of the height-two theorem transfer along the swap. -/
theorem heightTwoInduction_swapFirstTwo [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ
    → V} {Y : Set V}
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard) :
    (∀ Y' : Set V, Y'.ncard < Y.ncard →
      HeightTwoHypothesis G z A₀ (swapFirstTwo x) Y' → HeightTwoConclusion G z A₀ (swapFirstTwo
          x) Y') ∧
      HeightTwoInduction G Y.ncard := by
  classical
  have := Fintype.ofFinite V
  refine ⟨?_, ih.2⟩
  intro Y' hlt hH
  have hH' : HeightTwoHypothesis G z A₀ x Y' := by
    have hh := heightTwoHypothesis_swapFirstTwo hH
    rwa [swapFirstTwo_swapFirstTwo] at hh
  exact heightTwoConclusion_swapFirstTwo (ih.1 Y' hlt hH')

omit [DecidableEq V] [Fintype V] in
/-- A good set of minimum size keeps this property after the swap. -/
theorem isGoodSet_min_swapFirstTwo [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {Y : Set V}
    {y : V} {A : Set V}
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard) :
    ∀ B : Set V, IsGoodSet G z A₀ (swapFirstTwo x) Y y B → A.ncard ≤ B.ncard := by
  classical
  have := Fintype.ofFinite V
  intro B hB
  refine hAmin B ?_
  have hh := isGoodSet_swapFirstTwo hB
  rwa [swapFirstTwo_swapFirstTwo] at hh

end PaperLib.PerfectGraph
