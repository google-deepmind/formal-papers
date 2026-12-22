/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Complex Unit-Interval Neighborhoods

This module develops the real unit interval `[0, 1]` embedded in `ℂ` (`Complex.unitInterval`) and
its open `δ`-neighborhood `Complex.unitIntervalNbhd δ = {z : ℂ | infDist z unitInterval < δ}`:

* Exact nearest-point Euclidean distance formula (`Complex.infDist_unitInterval_eq`) and
  modulus bound (`Complex.norm_le_one_add_of_infDist_unitInterval_le`).
* Openness, convexity, monotonicity, and simple connectedness
  (`Complex.isOpen_unitIntervalNbhd`, `Complex.convex_unitIntervalNbhd`,
  `Complex.isSimplyConnected_unitIntervalNbhd`).

## Main declarations

* `Complex.unitInterval`, `Complex.unitInterval_def`, `Complex.mem_unitInterval_iff`,
  `Complex.zero_mem_unitInterval`, `Complex.one_mem_unitInterval`,
  `Complex.ofReal_mem_unitInterval`, `Complex.nonempty_unitInterval`, `Complex.convex_unitInterval`.
* `Complex.unitIntervalNbhd`, `Complex.unitIntervalNbhd_def`, `Complex.mem_unitIntervalNbhd_iff`,
  `Complex.infDist_unitInterval_eq`, `Complex.norm_le_one_add_of_infDist_unitInterval_le`,
  `Complex.isOpen_unitIntervalNbhd`, `Complex.convex_unitIntervalNbhd`,
  `Complex.unitInterval_subset_unitIntervalNbhd`, `Complex.zero_mem_unitIntervalNbhd`,
  `Complex.one_mem_unitIntervalNbhd`, `Complex.ofReal_mem_unitIntervalNbhd`,
  `Complex.unitIntervalNbhd_mono`, `Complex.mem_unitIntervalNbhd_of_infDist_le`,
  `Complex.isSimplyConnected_unitIntervalNbhd`.

## References

* Alexander Barvinok, *Computing the probability of intersection*, arXiv:2507.10329 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace Complex

/-- The real unit interval `[0, 1]` embedded in the complex plane `ℂ`. -/
@[expose] def unitInterval : Set ℂ := ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `Complex.unitInterval`. -/
lemma unitInterval_def : unitInterval = ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1 := rfl

/-- Membership characterization for `Complex.unitInterval`. -/
@[simp, grind =]
theorem mem_unitInterval_iff {z : ℂ} : z ∈ unitInterval ↔ 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = 0 := by
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    exact ⟨ht₀, ht₁, rfl⟩
  · rintro ⟨h₀, h₁, him⟩
    exact ⟨z.re, ⟨h₀, h₁⟩, Complex.ext rfl him.symm⟩

/-- `0` lies in `Complex.unitInterval`. -/
theorem zero_mem_unitInterval : (0 : ℂ) ∈ unitInterval :=
  ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩

/-- `1` lies in `Complex.unitInterval`. -/
theorem one_mem_unitInterval : (1 : ℂ) ∈ unitInterval :=
  ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩

/-- Every real number `t ∈ [0, 1]` coerced to `ℂ` lies in `Complex.unitInterval`. -/
theorem ofReal_mem_unitInterval {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (t : ℂ) ∈ unitInterval :=
  ⟨t, ht, rfl⟩

/-- `Complex.unitInterval` is nonempty. -/
theorem nonempty_unitInterval : unitInterval.Nonempty := ⟨0, zero_mem_unitInterval⟩

/-- `Complex.unitInterval` is a convex subset of `ℂ` over `ℝ`. -/
theorem convex_unitInterval : Convex ℝ unitInterval :=
  (convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap

/-- The open `δ`-neighborhood `{z : ℂ | infDist z unitInterval < δ}` of `[0, 1]` in `ℂ`. -/
@[expose] noncomputable def unitIntervalNbhd (δ : ℝ) : Set ℂ :=
  {z : ℂ | infDist z unitInterval < δ}

/-- Definitional unfolding of `Complex.unitIntervalNbhd`. -/
lemma unitIntervalNbhd_def (δ : ℝ) :
    unitIntervalNbhd δ = {z : ℂ | infDist z unitInterval < δ} := rfl

/-- Membership characterization for `Complex.unitIntervalNbhd`. -/
@[simp, grind =]
theorem mem_unitIntervalNbhd_iff {δ : ℝ} {z : ℂ} :
    z ∈ unitIntervalNbhd δ ↔ infDist z unitInterval < δ := Iff.rfl

/-- Exact Euclidean distance from any `z : ℂ` to `[0, 1] ⊆ ℂ`: the nearest point on `[0, 1]` is
`min (max z.re 0) 1`. -/
theorem infDist_unitInterval_eq (z : ℂ) :
    infDist z unitInterval = dist z ((min (max z.re 0) 1 : ℝ) : ℂ) := by
  let t₀ : ℝ := min (max z.re 0) 1
  have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  apply le_antisymm
  · exact infDist_le_dist_of_mem (ofReal_mem_unitInterval ht₀)
  · refine (le_infDist nonempty_unitInterval).mpr (fun w hw ↦ ?_)
    rcases mem_unitInterval_iff.mp hw with ⟨hw₀, hw₁, hwim⟩
    have hsq : (z.re - t₀) ^ 2 ≤ (z.re - w.re) ^ 2 := by
      rw [← sq_abs (z.re - t₀), ← sq_abs (z.re - w.re)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      dsimp only [t₀]
      rcases le_total z.re 0 with hz0 | hz0
      · rw [max_eq_right hz0, min_eq_left zero_le_one, abs_of_nonpos (sub_nonpos.mpr hz0)]
        have hle : z.re - w.re ≤ 0 := sub_nonpos.mpr (hz0.trans hw₀)
        rw [abs_of_nonpos hle]
        linarith
      · rcases le_total z.re 1 with hz1 | hz1
        · rw [max_eq_left hz0, min_eq_left hz1, sub_self, abs_zero]
          exact abs_nonneg _
        · rw [max_eq_left hz0, min_eq_right hz1, abs_of_nonneg (sub_nonneg.mpr hz1)]
          have hge : 0 ≤ z.re - w.re := sub_nonneg.mpr (hw₁.trans hz1)
          rw [abs_of_nonneg hge]
          linarith
    rw [Complex.dist_eq, Complex.dist_eq, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    calc
      ‖z - (t₀ : ℂ)‖ ^ 2 = (z.re - t₀) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        ring
      _ ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
        rw [hwim, sub_zero]
        exact add_le_add_left hsq _
      _ = ‖z - w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        ring

/-- Any `z : ℂ` with `infDist z unitInterval ≤ r` satisfies `‖z‖ ≤ 1 + r`. -/
theorem norm_le_one_add_of_infDist_unitInterval_le {z : ℂ} {r : ℝ}
    (hz : infDist z unitInterval ≤ r) : ‖z‖ ≤ 1 + r := by
  let t₀ : ℝ := min (max z.re 0) 1
  have ht₀_abs : |t₀| ≤ 1 := abs_le.mpr
    ⟨by linarith [le_min (le_max_right z.re 0) zero_le_one], min_le_right _ _⟩
  rw [infDist_unitInterval_eq] at hz
  calc
    ‖z‖ = ‖(z - (t₀ : ℂ)) + (t₀ : ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - (t₀ : ℂ)‖ + ‖(t₀ : ℂ)‖ := norm_add_le _ _
    _ = dist z (t₀ : ℂ) + |t₀| := by rw [← Complex.dist_eq, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ r + 1 := add_le_add hz ht₀_abs
    _ = 1 + r := add_comm _ _

/-- The open `δ`-neighborhood of `[0, 1]` is open in `ℂ`. -/
theorem isOpen_unitIntervalNbhd (δ : ℝ) : IsOpen (unitIntervalNbhd δ) :=
  isOpen_lt (continuous_infDist_pt unitInterval) continuous_const

/-- The open `δ`-neighborhood of `[0, 1]` is convex over `ℝ`. -/
theorem convex_unitIntervalNbhd (δ : ℝ) : Convex ℝ (unitIntervalNbhd δ) := by
  intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
  rcases (infDist_lt_iff nonempty_unitInterval).mp hx with ⟨a, ha, hxa⟩
  rcases (infDist_lt_iff nonempty_unitInterval).mp hy with ⟨b, hb, hyb⟩
  have hc : t₁ • a + t₂ • b ∈ unitInterval := convex_unitInterval ha hb ht₁ ht₂ hsum
  refine lt_of_le_of_lt (infDist_le_dist_of_mem hc) ?_
  have hnorm : dist (t₁ • x + t₂ • y) (t₁ • a + t₂ • b) ≤
      t₁ * dist x a + t₂ * dist y b := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hvec : (t₁ • x + t₂ • y) - (t₁ • a + t₂ • b) = t₁ • (x - a) + t₂ • (y - b) := by
      simp only [smul_sub]
      abel
    rw [hvec]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂, le_refl]
  refine hnorm.trans_lt ?_
  by_cases h1 : t₁ = 0
  · have h2 : t₂ = 1 := by linarith
    simp [h1, h2, hyb]
  · have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm h1)
    calc
      t₁ * dist x a + t₂ * dist y b < t₁ * δ + t₂ * δ :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxa ht1_pos)
          (mul_le_mul_of_nonneg_left hyb.le ht₂)
      _ = (t₁ + t₂) * δ := by ring
      _ = δ := by rw [hsum, one_mul]

/-- When `δ > 0`, `Complex.unitInterval` is contained in `Complex.unitIntervalNbhd δ`. -/
theorem unitInterval_subset_unitIntervalNbhd {δ : ℝ} (hδ : 0 < δ) :
    unitInterval ⊆ unitIntervalNbhd δ := fun _ hz ↦ by
  rw [mem_unitIntervalNbhd_iff, infDist_zero_of_mem hz]
  exact hδ

/-- `0` lies in `Complex.unitIntervalNbhd δ` whenever `0 < δ`. -/
theorem zero_mem_unitIntervalNbhd {δ : ℝ} (hδ : 0 < δ) : (0 : ℂ) ∈ unitIntervalNbhd δ :=
  unitInterval_subset_unitIntervalNbhd hδ zero_mem_unitInterval

/-- `1` lies in `Complex.unitIntervalNbhd δ` whenever `0 < δ`. -/
theorem one_mem_unitIntervalNbhd {δ : ℝ} (hδ : 0 < δ) : (1 : ℂ) ∈ unitIntervalNbhd δ :=
  unitInterval_subset_unitIntervalNbhd hδ one_mem_unitInterval

/-- For `t ∈ [0, 1]` and `0 < δ`, `(t : ℂ)` lies in `Complex.unitIntervalNbhd δ`. -/
theorem ofReal_mem_unitIntervalNbhd {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (t : ℂ) ∈ unitIntervalNbhd δ :=
  unitInterval_subset_unitIntervalNbhd hδ (ofReal_mem_unitInterval ht)

/-- Monotonicity of `Complex.unitIntervalNbhd` in `δ`. -/
theorem unitIntervalNbhd_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    unitIntervalNbhd δ₁ ⊆ unitIntervalNbhd δ₂ := fun _ hz ↦ lt_of_lt_of_le hz h

/-- Any point within closed distance `δ < δ'` of `[0, 1]` lies in `unitIntervalNbhd δ'`. -/
theorem mem_unitIntervalNbhd_of_infDist_le {δ δ' : ℝ} (h : δ < δ') {z : ℂ}
    (hz : infDist z unitInterval ≤ δ) : z ∈ unitIntervalNbhd δ' :=
  lt_of_le_of_lt hz h

/-- For `δ > 0`, `Complex.unitIntervalNbhd δ` is simply connected. -/
theorem isSimplyConnected_unitIntervalNbhd {δ : ℝ} (hδ : 0 < δ) :
    IsSimplyConnected (unitIntervalNbhd δ) := by
  have : ContractibleSpace (unitIntervalNbhd δ) :=
    (convex_unitIntervalNbhd δ).contractibleSpace ⟨0, zero_mem_unitIntervalNbhd hδ⟩
  exact SimplyConnectedSpace.ofContractible _

end Complex
