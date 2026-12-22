/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Convergence of Uniform-Mesh Riemann Sums for Continuous Functions

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
that uniform-mesh Riemann sums of any continuous Banach-space-valued function `f : ℝ → E` on an
unordered compact interval `Set.uIcc a b` converge to the Bochner interval integral
`∫ x in a..b, f x`, together with left-endpoint, right-endpoint, and midpoint specializations.

## Main results

* `PaperLib.MeasureTheory.tendsto_uniformRiemannSum_of_continuousOn`: convergence of arbitrary
  tagged uniform-mesh Riemann sums `∑ j ∈ Finset.range N, ((b - a) / N) • f (ξ N j)` to
  `∫ x in a..b, f x` for `f` continuous on `Set.uIcc a b`.
* `PaperLib.MeasureTheory.tendsto_leftRiemannSum_of_continuousOn`: left-endpoint Riemann sum
  convergence.
* `PaperLib.MeasureTheory.tendsto_rightRiemannSum_of_continuousOn`: right-endpoint Riemann sum
  convergence.
* `PaperLib.MeasureTheory.tendsto_midpointRiemannSum_of_continuousOn`: midpoint Riemann sum
  convergence.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987, ISBN 0-07-100276-6.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007, ISBN 978-3-540-34513-8,
  `doi:10.1007/978-3-540-34514-5`.
* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).

## Tags

Riemann sum, Bochner integral, interval integral, uniform continuity, compact interval
-/

public section

namespace PaperLib.MeasureTheory

open Filter Set
open scoped Topology Interval

private noncomputable def uniformNode (a b : ℝ) (N j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (N : ℝ))

private lemma uniformNode_zero (a b : ℝ) (N : ℕ) : uniformNode a b N 0 = a := by
  simp [uniformNode]

private lemma uniformNode_self {a b : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    uniformNode a b N N = b := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [uniformNode]
  field_simp [hN0]
  ring

private lemma uniformNode_succ_sub (a b : ℝ) (N j : ℕ) :
    uniformNode a b N (j + 1) - uniformNode a b N j = (b - a) / (N : ℝ) := by
  simp only [uniformNode, Nat.cast_add, Nat.cast_one]
  ring

private lemma uniformNode_mem_uIcc {a b : ℝ} {N j : ℕ} (hN : 1 ≤ N) (hj : j ≤ N) :
    uniformNode a b N j ∈ Set.uIcc a b := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjN : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hratio0 : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg hj0 hNpos.le
  have hratio1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hjN
  have hmul : (j : ℝ) * ((b - a) / (N : ℝ)) = ((j : ℝ) / (N : ℝ)) * (b - a) := by ring
  rw [uniformNode, hmul, Set.mem_uIcc]
  rcases le_total a b with hab | hba
  · left
    have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
    constructor
    · linarith [mul_nonneg hratio0 hba0]
    · have hle : ((j : ℝ) / (N : ℝ)) * (b - a) ≤ 1 * (b - a) :=
        mul_le_mul_of_nonneg_right hratio1 hba0
      linarith
  · right
    have hab0 : b - a ≤ 0 := sub_nonpos.mpr hba
    constructor
    · have hle : 1 * (b - a) ≤ ((j : ℝ) / (N : ℝ)) * (b - a) :=
        mul_le_mul_of_nonpos_right hratio1 hab0
      linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos hratio0 hab0]

private lemma uniformCell_subset_uIcc (a b : ℝ) {N j : ℕ} (hN : 1 ≤ N) (hj : j < N) :
    Set.uIcc (uniformNode a b N j) (uniformNode a b N (j + 1)) ⊆ Set.uIcc a b :=
  Set.uIcc_subset_uIcc_iff_mem.mpr
    ⟨uniformNode_mem_uIcc hN hj.le, uniformNode_mem_uIcc hN hj⟩

private lemma abs_sub_le_cell_width {u v x y : ℝ}
    (hx : x ∈ Set.uIcc u v) (hy : y ∈ Set.uIcc u v) : |x - y| ≤ |v - u| := by
  rw [Set.mem_uIcc] at hx hy
  rcases le_total u v with huv | hvu
  · have hx' : u ≤ x ∧ x ≤ v := by
      rcases hx with h | ⟨h1, h2⟩
      · exact h
      · exact ⟨le_trans huv h1, le_trans h2 huv⟩
    have hy' : u ≤ y ∧ y ≤ v := by
      rcases hy with h | ⟨h1, h2⟩
      · exact h
      · exact ⟨le_trans huv h1, le_trans h2 huv⟩
    rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have hx' : v ≤ x ∧ x ≤ u := by
      rcases hx with ⟨h1, h2⟩ | h
      · exact ⟨le_trans hvu h1, le_trans h2 hvu⟩
      · exact h
    have hy' : v ≤ y ∧ y ≤ u := by
      rcases hy with ⟨h1, h2⟩ | h
      · exact ⟨le_trans hvu h1, le_trans h2 hvu⟩
      · exact h
    rw [abs_of_nonpos (sub_nonpos.mpr hvu), neg_sub]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Convergence of general uniform-mesh Riemann sums on an unordered compact interval `Set.uIcc a b`
for a continuous Banach-space-valued function `f : ℝ → E`. -/
theorem tendsto_uniformRiemannSum_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b))
    {ξ : ℕ → ℕ → ℝ}
    (hξ : ∀ N : ℕ, 1 ≤ N → ∀ j < N,
      ξ N j ∈ Set.uIcc (a + (j : ℝ) * ((b - a) / (N : ℝ)))
        (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)))) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, ((b - a) / (N : ℝ)) • f (ξ N j))
      Filter.atTop (nhds (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hden_pos : 0 < |b - a| + 1 := by positivity
  set η : ℝ := ε / (|b - a| + 1)
  have hη : 0 < η := div_pos hε hden_pos
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_uIcc.uniformContinuousOn_of_continuous hf) η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|b - a| / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_width_lt : |b - a| / (N : ℝ) < δ := by
    have h1 : |b - a| / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hNN₀)
    exact (div_lt_iff₀ hNpos).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hδ).mp h1)
  have hint : ∀ j < N,
      IntervalIntegrable f MeasureTheory.volume (uniformNode a b N j)
        (uniformNode a b N (j + 1)) := fun j hj ↦
    (hf.mono (uniformCell_subset_uIcc a b hN1 hj)).intervalIntegrable
  have hsum_int :
      ∑ j ∈ Finset.range N,
          ∫ x in uniformNode a b N j..uniformNode a b N (j + 1), f x =
        ∫ x in a..b, f x := by
    simpa only [uniformNode_zero, uniformNode_self hN1] using
      intervalIntegral.sum_integral_adjacent_intervals hint
  have hsum_diff :
      (∑ j ∈ Finset.range N, ((b - a) / (N : ℝ)) • f (ξ N j)) - ∫ x in a..b, f x =
        ∑ j ∈ Finset.range N,
          ∫ x in uniformNode a b N j..uniformNode a b N (j + 1), (f (ξ N j) - f x) := by
    rw [← hsum_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < N := Finset.mem_range.mp hj
    have hconst :
        ∫ _x in uniformNode a b N j..uniformNode a b N (j + 1), f (ξ N j) =
          ((b - a) / (N : ℝ)) • f (ξ N j) := by
      rw [intervalIntegral.integral_const, uniformNode_succ_sub]
    rw [← hconst, intervalIntegral.integral_sub intervalIntegrable_const (hint j hjlt)]
  have hterm : ∀ j ∈ Finset.range N,
      ‖∫ x in uniformNode a b N j..uniformNode a b N (j + 1), (f (ξ N j) - f x)‖ ≤
        η * (|b - a| / (N : ℝ)) := fun j hj ↦ by
    have hjlt : j < N := Finset.mem_range.mp hj
    have hsub := uniformCell_subset_uIcc a b hN1 hjlt
    have hξmem : ξ N j ∈ Set.uIcc (uniformNode a b N j) (uniformNode a b N (j + 1)) :=
      hξ N hN1 j hjlt
    have hbound : ∀ x ∈ Set.uIoc (uniformNode a b N j) (uniformNode a b N (j + 1)),
        ‖f (ξ N j) - f x‖ ≤ η := fun x hx ↦ by
      have hxcell : x ∈ Set.uIcc (uniformNode a b N j) (uniformNode a b N (j + 1)) :=
        Set.uIoc_subset_uIcc hx
      have hdist : dist (ξ N j) x < δ := by
        rw [Real.dist_eq]
        have hle := abs_sub_le_cell_width hξmem hxcell
        rw [uniformNode_succ_sub] at hle
        rw [abs_div, Nat.abs_cast] at hle
        exact lt_of_le_of_lt hle hN_width_lt
      have hlt := huc (ξ N j) (hsub hξmem) x (hsub hxcell) hdist
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [uniformNode_succ_sub, abs_div, Nat.abs_cast] at hint_le
    exact hint_le
  rw [dist_eq_norm, hsum_diff]
  calc
    ‖∑ j ∈ Finset.range N,
        ∫ x in uniformNode a b N j..uniformNode a b N (j + 1), (f (ξ N j) - f x)‖
      ≤ ∑ j ∈ Finset.range N,
          ‖∫ x in uniformNode a b N j..uniformNode a b N (j + 1), (f (ξ N j) - f x)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, η * (|b - a| / (N : ℝ)) := Finset.sum_le_sum hterm
    _ = (N : ℝ) * (η * (|b - a| / (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε * (|b - a| / (|b - a| + 1)) := by
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        dsimp only [η]
        field_simp [hNne]
    _ < ε := by
        have hfrac : |b - a| / (|b - a| + 1) < 1 := (div_lt_one hden_pos).mpr (lt_add_one _)
        nlinarith

/-- Convergence of left-endpoint uniform Riemann sums on `Set.uIcc a b` for a continuous
Banach-space-valued function `f : ℝ → E`. -/
theorem tendsto_leftRiemannSum_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((b - a) / (N : ℝ)) • f (a + (j : ℝ) * ((b - a) / (N : ℝ))))
      Filter.atTop (nhds (∫ x in a..b, f x)) :=
  tendsto_uniformRiemannSum_of_continuousOn hf (ξ := fun N j ↦ a + (j : ℝ) * ((b - a) / (N : ℝ)))
    (fun _ _ _ _ ↦ Set.left_mem_uIcc)

/-- Convergence of right-endpoint uniform Riemann sums on `Set.uIcc a b` for a continuous
Banach-space-valued function `f : ℝ → E`. -/
theorem tendsto_rightRiemannSum_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((b - a) / (N : ℝ)) • f (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ))))
      Filter.atTop (nhds (∫ x in a..b, f x)) :=
  tendsto_uniformRiemannSum_of_continuousOn hf
    (ξ := fun N j ↦ a + ((j + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)))
    (fun _ _ _ _ ↦ Set.right_mem_uIcc)

/-- Convergence of midpoint uniform Riemann sums on `Set.uIcc a b` for a continuous
Banach-space-valued function `f : ℝ → E`. -/
theorem tendsto_midpointRiemannSum_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((b - a) / (N : ℝ)) • f (a + ((j : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))))
      Filter.atTop (nhds (∫ x in a..b, f x)) := by
  refine tendsto_uniformRiemannSum_of_continuousOn hf
    (ξ := fun N j ↦ a + ((j : ℝ) + 1 / 2) * ((b - a) / (N : ℝ))) fun N _ j _ ↦ ?_
  set u : ℝ := a + (j : ℝ) * ((b - a) / (N : ℝ))
  set v : ℝ := a + ((j + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ))
  have hmid : a + ((j : ℝ) + 1 / 2) * ((b - a) / (N : ℝ)) = (u + v) / 2 := by
    simp only [u, v, Nat.cast_add, Nat.cast_one]
    ring
  rw [hmid, Set.mem_uIcc]
  rcases le_total u v with huv | hvu
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

example (f : ℝ → ℝ) (a b : ℝ) (hf : ContinuousOn f (Set.uIcc a b)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((b - a) / (N : ℝ)) * f (a + (j : ℝ) * ((b - a) / (N : ℝ))))
      Filter.atTop (nhds (∫ x in a..b, f x)) := by
  simpa only [smul_eq_mul] using tendsto_leftRiemannSum_of_continuousOn hf

end PaperLib.MeasureTheory
