/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity

/-!
# Whole-line squared-integral estimates by compact exhaustion

Monotone convergence removes the compact truncation without assuming global integrability.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set MeasureTheory
open scoped Interval ENNReal MeasureTheory

namespace PaperLib.EuclideanSpace.KovalevLine

/-- Pass from a finite integral of the square to its nonnegative integral. -/
private lemma lintegral_sq_le_on_symmetric_interval {h : ℝ → ℝ} {B : ℝ}
    (hh : Continuous h) (n : ℕ) (hb : (∫ y in -(n : ℝ)..(n : ℝ), h y ^ 2) ≤ B) :
    (∫⁻ y in Ioc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (h y ^ 2)) ≤ ENNReal.ofReal B := by
  have hab : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfi : Integrable (fun y ↦ h y ^ 2) (volume.restrict (Ioc (-(n : ℝ)) (n : ℝ))) :=
    ((hh.pow 2).intervalIntegrable (μ := volume) (-(n : ℝ)) (n : ℝ)).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (-(n : ℝ)) (n : ℝ))] (fun y ↦ h y ^ 2) :=
    Filter.Eventually.of_forall fun y ↦ sq_nonneg (h y)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hn]
  apply ENNReal.ofReal_le_ofReal
  simpa only [intervalIntegral.integral_of_le hab] using hb

theorem integrable_and_integral_sq_le_of_forall_intervals
    {h : ℝ → ℝ} {B : ℝ} (hh : Continuous h) (hB : 0 ≤ B)
    (hcompact : ∀ n : ℕ, (∫ y in -(n : ℝ)..(n : ℝ), h y ^ 2) ≤ B) :
    Integrable (fun y ↦ h y ^ 2) ∧ (∫ y : ℝ, h y ^ 2) ≤ B := by
  let κ : ℝ → ENNReal := fun y ↦ ENNReal.ofReal (h y ^ 2)
  let S : ℕ → Set ℝ := fun n ↦ Ioc (-(n : ℝ)) (n : ℝ)
  let F : ℕ → ℝ → ENNReal := fun n ↦ (S n).indicator κ
  have hκ : Measurable κ := (hh.pow 2).measurable.ennreal_ofReal
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_Ioc
  have hF (n : ℕ) : Measurable (F n) := hκ.indicator (hS n)
  have hmono : Monotone S := by
    intro m n hmn
    exact Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)
  have hFmono : Monotone F := by
    intro m n hmn y
    by_cases hy : y ∈ S m
    · have hny : y ∈ S n := hmono hmn hy
      simp [F, hy, hny]
    · have hz : F m y = 0 := by simp [F, hy]
      simpa only [hz] using (show 0 <= F n y from zero_le)
  have hcover (y : ℝ) : ∃ n : ℕ, y ∈ S n := by
    obtain ⟨n, hn⟩ := exists_nat_gt |y|
    exact ⟨n, lt_of_lt_of_le (neg_lt_neg hn) (neg_abs_le y), (le_abs_self y).trans hn.le⟩
  have hSup : (fun y ↦ ⨆ n, F n y) = κ := by
    funext y
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hy : y ∈ S n
      · simp [F, hy]
      · simp [F, hy]
    · obtain ⟨n, hn⟩ := hcover y
      calc
        κ y = F n y := by simp [F, hn]
        _ ≤ ⨆ n, F n y := le_iSup (fun n ↦ F n y) n
  have hbound (n : ℕ) : (∫⁻ y in S n, κ y) ≤ ENNReal.ofReal B := by
    simpa only [S, κ] using lintegral_sq_le_on_symmetric_interval hh n (hcompact n)
  have hlin : (∫⁻ y : ℝ, ENNReal.ofReal (h y ^ 2)) ≤ ENNReal.ofReal B := by
    change (∫⁻ y, κ y) ≤ ENNReal.ofReal B
    rw [← hSup, lintegral_iSup hF hFmono]
    apply iSup_le
    intro n
    change (∫⁻ y, (S n).indicator κ y) ≤ ENNReal.ofReal B
    rw [lintegral_indicator (hS n)]
    exact hbound n
  have hnonneg : 0 ≤ᵐ[volume] (fun y ↦ h y ^ 2) :=
    Filter.Eventually.of_forall fun y ↦ sq_nonneg (h y)
  have hfint : Integrable (fun y ↦ h y ^ 2) := by
    refine ⟨(hh.pow 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2 ?_⟩
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ofReal_integral_eq_lintegral_ofReal hfint hnonneg]
  exact hlin

end PaperLib.EuclideanSpace.KovalevLine
