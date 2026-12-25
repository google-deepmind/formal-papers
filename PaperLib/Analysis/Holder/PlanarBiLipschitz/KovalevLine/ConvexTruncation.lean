/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth convex truncations

Twice integrate a continuous tent to construct smooth convex truncations for the strip
estimate.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set MeasureTheory
open scoped ContDiff Interval

namespace PaperLib.EuclideanSpace.KovalevLine

private def convexTent (ε t : ℝ) : ℝ := max 0 (min (t - ε) (2 * ε - t))

private lemma continuous_convexTent (ε : ℝ) : Continuous (convexTent ε) := by
  unfold convexTent
  exact continuous_const.max
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))

private lemma convexTent_nonneg (ε t : ℝ) : 0 ≤ convexTent ε t := le_max_left _ _

private lemma convexTent_eq_zero_of_le {ε t : ℝ} (ht : t ≤ ε) : convexTent ε t = 0 := by
  unfold convexTent
  rw [max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr ht))]

private lemma convexTent_eq_zero_of_ge {ε t : ℝ} (ht : 2 * ε ≤ t) :
    convexTent ε t = 0 := by
  unfold convexTent
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))]

private lemma convexTent_integral_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ t in 0..2 * ε, convexTent ε t := by
  apply intervalIntegral.integral_pos (by linarith) (continuous_convexTent ε).continuousOn
  · intro t _
    exact convexTent_nonneg ε t
  · refine ⟨3 * ε / 2, ⟨by linarith, by linarith⟩, ?_⟩
    unfold convexTent
    exact lt_of_lt_of_le (lt_min (by linarith) (by linarith)) (le_max_right _ _)

private lemma integral_zero_of_eqOn_uIcc {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ s ∈ uIcc a b, f s = 0) : (∫ s in a..b, f s) = 0 := by
  rw [intervalIntegral.integral_congr (show EqOn f (fun _ ↦ 0) (uIcc a b) from h)]
  simp

private lemma primitive_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in 0..t, f s) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- Normalize the continuous tent to a nonnegative integrable density of mass one. -/
private lemma exists_convex_density {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ t, 0 ≤ ρ t) ∧
      (∀ t ≤ ε, ρ t = 0) ∧ (∀ t ≥ 2 * ε, ρ t = 0) ∧
      (∫ t in 0..2 * ε, ρ t) = 1 := by
  let m : ℝ := ∫ t in 0..2 * ε, convexTent ε t
  have hm : 0 < m := by
    change 0 < ∫ t in 0..2 * ε, convexTent ε t
    exact convexTent_integral_pos hε
  let ρ : ℝ → ℝ := fun t ↦ m⁻¹ * convexTent ε t
  have hρ : Continuous ρ := continuous_const.mul (continuous_convexTent ε)
  have hρnonneg : ∀ t, 0 ≤ ρ t := fun t ↦
    mul_nonneg (inv_nonneg.mpr hm.le) (convexTent_nonneg ε t)
  have hρlo : ∀ t ≤ ε, ρ t = 0 := by
    intro t ht
    simp [ρ, convexTent_eq_zero_of_le ht]
  have hρhi : ∀ t ≥ 2 * ε, ρ t = 0 := by
    intro t ht
    simp [ρ, convexTent_eq_zero_of_ge ht]
  have hmass : (∫ t in 0..2 * ε, ρ t) = 1 := by
    change (∫ t in 0..2 * ε, m⁻¹ * convexTent ε t) = 1
    rw [intervalIntegral.integral_const_mul]
    change m⁻¹ * m = 1
    exact inv_mul_cancel₀ hm.ne'
  exact ⟨ρ, hρ, hρnonneg, hρlo, hρhi, hmass⟩

/-- Integrating a function between zero and one, equal to one past the cutoff,
gives the two-sided bound for the truncated coordinate. -/
private lemma convex_truncation_primitive_bounds {ε : ℝ} {v : ℝ → ℝ}
    (hε : 0 < ε) (hv : Continuous v) (hv1 : ∀ t ≥ 2 * ε, v t = 1)
    (hvbounds : ∀ t ≥ 0, 0 ≤ v t ∧ v t ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    let θ : ℝ → ℝ := fun x ↦ ∫ s in 0..x, v s
    0 ≤ θ t ∧ θ t ≤ t ∧ t - 2 * ε ≤ θ t := by
  dsimp only
  let θ : ℝ → ℝ := fun x ↦ ∫ s in 0..x, v s
  change 0 ≤ θ t ∧ θ t ≤ t ∧ t - 2 * ε ≤ θ t
  have hθnonneg : 0 ≤ θ t := intervalIntegral.integral_nonneg ht
    (fun s hs ↦ (hvbounds s hs.1).1)
  have hθupper : θ t ≤ t := by
    change (∫ s in 0..t, v s) ≤ t
    calc
      (∫ s in 0..t, v s) ≤ ∫ _ in 0..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht (hv.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun s hs ↦ (hvbounds s hs.1).2)
      _ = t := by simp
  refine ⟨hθnonneg, hθupper, ?_⟩
  by_cases ht' : t ≤ 2 * ε
  · exact (sub_nonpos.mpr ht').trans hθnonneg
  · have hle : 2 * ε ≤ t := le_of_not_ge ht'
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hv.intervalIntegrable 0 (2 * ε)) (hv.intervalIntegrable (2 * ε) t)
    have htail : (∫ s in 2 * ε..t, v s) = t - 2 * ε := by
      rw [intervalIntegral.integral_congr (show EqOn v (fun _ ↦ 1) (uIcc (2 * ε) t) from
        fun s hs ↦ hv1 s ((by simpa only [uIcc_of_le hle] using hs :
          s ∈ Icc (2 * ε) t).1))]
      simp
    rw [htail] at hsplit
    have hleft : 0 ≤ ∫ s in 0..2 * ε, v s :=
      intervalIntegral.integral_nonneg (by positivity) (fun s hs ↦ (hvbounds s hs.1).1)
    change (∫ s in 0..2 * ε, v s) + (t - 2 * ε) = θ t at hsplit
    linarith

/-- The primitive of a continuous nonnegative function is monotone. -/
private lemma primitive_monotone {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hρnonneg : ∀ t, 0 ≤ ρ t) (a b : ℝ) (hab : a ≤ b) :
    (∫ s in 0..a, ρ s) ≤ ∫ s in 0..b, ρ s := by
  have hnonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab hρnonneg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hρ.intervalIntegrable 0 a) (hρ.intervalIntegrable a b)
  linarith

/-- A smooth convex truncation, equal to zero on the entire lower region and
differing from the identity by at most 2ε on the nonnegative half-line. -/
theorem exists_convex_truncation {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 2 θ ∧
      (∀ t, 0 ≤ deriv (deriv θ) t) ∧
      (∀ t ≤ ε, θ t = 0) ∧
      (∀ t ≥ 0, 0 ≤ θ t ∧ θ t ≤ t ∧ t - 2 * ε ≤ θ t) := by
  obtain ⟨ρ, hρ, hρnonneg, hρlo, hρhi, hmass⟩ := exists_convex_density hε
  let v : ℝ → ℝ := fun t ↦ ∫ s in 0..t, ρ s
  have hvd : ∀ t, HasDerivAt v (ρ t) t := primitive_hasDerivAt hρ
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t ↦ (hvd t).continuousAt
  have hv0 : ∀ t ≤ ε, v t = 0 := by
    intro t ht
    apply integral_zero_of_eqOn_uIcc
    intro s hs
    apply hρlo
    exact (mem_uIcc.mp hs).elim (fun h ↦ h.2.trans ht) (fun h ↦ h.2.trans hε.le)
  have hv1 : ∀ t ≥ 2 * ε, v t = 1 := by
    intro t ht
    have hzero : (∫ s in 2 * ε..t, ρ s) = 0 := by
      apply integral_zero_of_eqOn_uIcc
      intro s hs
      exact hρhi s ((by simpa only [uIcc_of_le ht] using hs : s ∈ Icc (2 * ε) t).1)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hρ.intervalIntegrable 0 (2 * ε)) (hρ.intervalIntegrable (2 * ε) t)
    rw [hmass, hzero, add_zero] at hsplit
    exact hsplit.symm
  have hvmono (a b : ℝ) (hab : a ≤ b) : v a ≤ v b :=
    primitive_monotone hρ hρnonneg a b hab
  have hvbounds (t : ℝ) (ht : 0 ≤ t) : 0 ≤ v t ∧ v t ≤ 1 := by
    constructor
    · simpa [v] using intervalIntegral.integral_nonneg_of_forall (μ := volume) ht hρnonneg
    · by_cases ht' : t ≤ 2 * ε
      · exact (hvmono t (2 * ε) ht').trans_eq (hv1 _ le_rfl)
      · exact (hv1 t (le_of_not_ge ht')).le
  let θ : ℝ → ℝ := fun t ↦ ∫ s in 0..t, v s
  have hθd : ∀ t, HasDerivAt θ (v t) t := primitive_hasDerivAt hv
  have hdθ : deriv θ = v := funext fun t ↦ (hθd t).deriv
  have hdv : deriv v = ρ := funext fun t ↦ (hvd t).deriv
  have hvC1 : ContDiff ℝ 1 v := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hvd t).differentiableAt, by simpa [hdv] using hρ⟩
  have hθC2 : ContDiff ℝ 2 θ := by
    change ContDiff ℝ (1 + 1) θ
    rw [contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hθd t).differentiableAt, by simp, by simpa [hdθ] using hvC1⟩
  refine ⟨θ, hθC2, ?_, ?_, ?_⟩
  · rw [hdθ, hdv]
    exact hρnonneg
  · intro t ht
    apply integral_zero_of_eqOn_uIcc
    intro s hs
    apply hv0
    exact (mem_uIcc.mp hs).elim (fun h ↦ h.2.trans ht) (fun h ↦ h.2.trans hε.le)
  · exact fun t ht ↦ convex_truncation_primitive_bounds hε hv hv1 hvbounds t ht

end PaperLib.EuclideanSpace.KovalevLine
