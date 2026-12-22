/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.CircleRearrangement
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Baernstein–Taylor Riesz Rearrangement Inequality on the Circle

Establishes the Baernstein–Taylor Riesz rearrangement inequality on $[-\pi, \pi]$ for continuous
$2\pi$-periodic functions and continuous, $2\pi$-periodic, even kernels that are antitone on
$[0, \pi]$, via two-point circular polarization and Arzelà–Ascoli compactness. All results are
proved unconditionally under standard Lean axioms.

## Main declarations

* `MeasureTheory.integral_riesz_periodicSymmRearr_le`: Baernstein–Taylor Riesz rearrangement
  inequality on $[-\pi, \pi]$ for continuous $2\pi$-periodic functions and even antitone kernels.

## References

* Uyen Le, Dmitry E. Pelinovsky, *Green's function for the fractional KdV equation on the
  periodic domain via Mittag-Leffler's function*, arXiv:2101.02269 (2021) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal _root_.BoundedContinuousFunction

namespace MeasureTheory

open Filter MeasureTheory Real Set Topology

local instance instFactTwoPiPosCirclePolyaSzego : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private theorem volume_Icc_neg_pi_pi :
    volume (Set.Icc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul]

private theorem arccos_cos_eq_abs {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.arccos (Real.cos x) = |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, Real.arccos_cos h hx.2]
  · rw [abs_of_neg h, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [hx.1])]

private theorem arccos_cos_mem_Icc (x : ℝ) :
    Real.arccos (Real.cos x) ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

private theorem arccos_cos_le_abs (x : ℝ) : Real.arccos (Real.cos x) ≤ |x| := by
  by_cases h : |x| ≤ Real.pi
  · rw [arccos_cos_eq_abs (abs_le.mp h)]
  · push Not at h
    exact (Real.arccos_le_pi _).trans h.le

/-! ### Two-point polarization and Baernstein–Taylor Riesz rearrangement on the circle -/

section BaernsteinTaylorRiesz

private def pol (θ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if Real.cos (2 * θ - x) ≤ Real.cos x then max (g x) (g (2 * θ - x))
  else min (g x) (g (2 * θ - x))

private theorem cos_sub_cos_reflect (θ x : ℝ) :
    Real.cos x - Real.cos (2 * θ - x) = 2 * Real.sin θ * Real.sin (θ - x) := by
  have h : Real.cos x - Real.cos (2 * θ - x) =
      Real.cos (θ - (θ - x)) - Real.cos (θ + (θ - x)) := by
    congr 2 <;> ring
  rw [h, Real.cos_sub, Real.cos_add]
  ring

private theorem cos_sub_cos_reflect_pair (θ x y : ℝ) :
    Real.cos (x - y) - Real.cos (x - (2 * θ - y)) =
      2 * Real.sin (θ - x) * Real.sin (θ - y) := by
  have h : Real.cos (x - y) - Real.cos (x - (2 * θ - y)) =
      Real.cos ((θ - y) - (θ - x)) - Real.cos (-((θ - y) + (θ - x))) := by
    congr 2 <;> ring
  rw [h, Real.cos_neg, Real.cos_sub, Real.cos_add]
  ring

private theorem pol_periodic {θ : ℝ} {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (pol θ g) (2 * Real.pi) := by
  intro x
  simp only [pol]
  have hsub : 2 * θ - (x + 2 * Real.pi) = (2 * θ - x) - 2 * Real.pi := by ring
  have hcos1 : Real.cos (x + 2 * Real.pi) = Real.cos x := Real.cos_add_two_pi x
  have hcos2 : Real.cos (2 * θ - (x + 2 * Real.pi)) = Real.cos (2 * θ - x) := by
    rw [hsub, Real.cos_sub_two_pi]
  have hg1 : g (x + 2 * Real.pi) = g x := hg x
  have hg2 : g (2 * θ - (x + 2 * Real.pi)) = g (2 * θ - x) := by
    rw [hsub]
    simpa [sub_add_cancel] using (hg ((2 * θ - x) - 2 * Real.pi)).symm
  rw [hcos1, hcos2, hg1, hg2]

private theorem abs_max_sub_max_le (a a' b b' : ℝ) :
    |max a a' - max b b'| ≤ max |a - b| |a' - b'| := by
  rw [abs_le]
  constructor
  · rcases le_total b b' with h | h
    · rw [max_eq_right h]
      have : -|a' - b'| ≤ a' - b' := neg_abs_le _
      have : a' ≤ max a a' := le_max_right _ _
      have : |a' - b'| ≤ max |a - b| |a' - b'| := le_max_right _ _
      linarith
    · rw [max_eq_left h]
      have : -|a - b| ≤ a - b := neg_abs_le _
      have : a ≤ max a a' := le_max_left _ _
      have : |a - b| ≤ max |a - b| |a' - b'| := le_max_left _ _
      linarith
  · rcases le_total a a' with h | h
    · rw [max_eq_right h]
      have : a' - b' ≤ |a' - b'| := le_abs_self _
      have : b' ≤ max b b' := le_max_right _ _
      have : |a' - b'| ≤ max |a - b| |a' - b'| := le_max_right _ _
      linarith
    · rw [max_eq_left h]
      have : a - b ≤ |a - b| := le_abs_self _
      have : b ≤ max b b' := le_max_left _ _
      have : |a - b| ≤ max |a - b| |a' - b'| := le_max_left _ _
      linarith

private theorem abs_min_sub_min_le (a a' b b' : ℝ) :
    |min a a' - min b b'| ≤ max |a - b| |a' - b'| := by
  have h1 : min a a' = -max (-a) (-a') := by rw [← min_neg_neg]; simp
  have h2 : min b b' = -max (-b) (-b') := by rw [← min_neg_neg]; simp
  rw [h1, h2]
  have h3 : |-max (-a) (-a') - -max (-b) (-b')| = |max (-a) (-a') - max (-b) (-b')| := by
    rw [← abs_neg]; congr 1; ring
  rw [h3]
  refine (abs_max_sub_max_le (-a) (-a') (-b) (-b')).trans_eq ?_
  congr 1 <;> (rw [← abs_neg]; congr 1; ring)

private theorem abs_max_sub_min_le {a a' b b' ε : ℝ}
    (h1 : |a - b| ≤ ε) (h2 : |a - b'| ≤ ε) (h3 : |a' - b| ≤ ε) (h4 : |a' - b'| ≤ ε) :
    |max a a' - min b b'| ≤ ε := by
  rcases le_total a a' with ha | ha <;> rcases le_total b b' with hb | hb
  · rwa [max_eq_right ha, min_eq_left hb]
  · rwa [max_eq_right ha, min_eq_right hb]
  · rwa [max_eq_left ha, min_eq_left hb]
  · rwa [max_eq_left ha, min_eq_right hb]

private theorem pol_abs_sub_le (θ : ℝ) (g h : ℝ → ℝ) (x : ℝ) :
    |pol θ g x - pol θ h x| ≤ max |g x - h x| |g (2 * θ - x) - h (2 * θ - x)| := by
  simp only [pol]
  split_ifs
  · exact abs_max_sub_max_le _ _ _ _
  · exact abs_min_sub_min_le _ _ _ _

private theorem pol_mem_Icc {θ : ℝ} {g : ℝ → ℝ} {m M : ℝ}
    (hg : ∀ x, g x ∈ Set.Icc m M) (x : ℝ) :
    pol θ g x ∈ Set.Icc m M := by
  simp only [pol]
  split_ifs
  · exact ⟨(hg x).1.trans (le_max_left _ _), max_le (hg x).2 (hg (2 * θ - x)).2⟩
  · exact ⟨le_min (hg x).1 (hg (2 * θ - x)).1, (min_le_left _ _).trans (hg x).2⟩

private theorem pol_modulus {θ : ℝ} (hθ : 0 < Real.sin θ) {g : ℝ → ℝ} {δ ε : ℝ}
    (hmod : ∀ u v, Real.arccos (Real.cos (u - v)) < δ → |g u - g v| ≤ ε) :
    ∀ x y, Real.arccos (Real.cos (x - y)) < δ → |pol θ g x - pol θ g y| ≤ ε := by
  intro x y hxy
  have hrefl : Real.arccos (Real.cos ((2 * θ - x) - (2 * θ - y))) =
      Real.arccos (Real.cos (x - y)) := by
    have : (2 * θ - x) - (2 * θ - y) = -(x - y) := by ring
    rw [this, Real.cos_neg]
  simp only [pol]
  split_ifs with hx hy hy
  · refine (abs_max_sub_max_le _ _ _ _).trans (max_le (hmod x y hxy) ?_)
    exact hmod (2 * θ - x) (2 * θ - y) (by rwa [hrefl])
  · push Not at hy
    have hsx : 0 ≤ Real.sin (θ - x) := by
      have h := cos_sub_cos_reflect θ x
      nlinarith
    have hsy : Real.sin (θ - y) < 0 := by
      have h := cos_sub_cos_reflect θ y
      nlinarith
    have hcos_le : Real.cos (x - y) ≤ Real.cos (x - (2 * θ - y)) := by
      have h := cos_sub_cos_reflect_pair θ x y
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hsx hsy.le]
    have hd_cross1 : Real.arccos (Real.cos (x - (2 * θ - y))) < δ :=
      (Real.arccos_le_arccos hcos_le).trans_lt hxy
    have hd_cross2 : Real.arccos (Real.cos ((2 * θ - x) - y)) < δ := by
      have : (2 * θ - x) - y = -(x - (2 * θ - y)) := by ring
      rwa [this, Real.cos_neg]
    exact abs_max_sub_min_le (hmod x y hxy) (hmod x (2 * θ - y) hd_cross1)
      (hmod (2 * θ - x) y hd_cross2) (hmod (2 * θ - x) (2 * θ - y) (by rwa [hrefl]))
  · push Not at hx
    have hsx : Real.sin (θ - x) < 0 := by
      have h := cos_sub_cos_reflect θ x
      nlinarith
    have hsy : 0 ≤ Real.sin (θ - y) := by
      have h := cos_sub_cos_reflect θ y
      nlinarith
    have hcos_le : Real.cos (x - y) ≤ Real.cos (x - (2 * θ - y)) := by
      have h := cos_sub_cos_reflect_pair θ x y
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hsx.le hsy]
    have hd_cross1 : Real.arccos (Real.cos (x - (2 * θ - y))) < δ :=
      (Real.arccos_le_arccos hcos_le).trans_lt hxy
    have hd_cross2 : Real.arccos (Real.cos ((2 * θ - x) - y)) < δ := by
      have : (2 * θ - x) - y = -(x - (2 * θ - y)) := by ring
      rwa [this, Real.cos_neg]
    rw [← abs_neg, neg_sub]
    have h1 : |g y - g x| ≤ ε := by rw [← abs_neg, neg_sub]; exact hmod x y hxy
    have h2 : |g y - g (2 * θ - x)| ≤ ε := by
      rw [← abs_neg, neg_sub]; exact hmod (2 * θ - x) y hd_cross2
    have h3 : |g (2 * θ - y) - g x| ≤ ε := by
      rw [← abs_neg, neg_sub]; exact hmod x (2 * θ - y) hd_cross1
    have h4 : |g (2 * θ - y) - g (2 * θ - x)| ≤ ε := by
      rw [← abs_neg, neg_sub]; exact hmod (2 * θ - x) (2 * θ - y) (by rwa [hrefl])
    exact abs_max_sub_min_le h1 h2 h3 h4
  · refine (abs_min_sub_min_le _ _ _ _).trans (max_le (hmod x y hxy) ?_)
    exact hmod (2 * θ - x) (2 * θ - y) (by rwa [hrefl])

private theorem exists_arccos_cos_modulus {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v, Real.arccos (Real.cos (u - v)) < δ → |g u - g v| ≤ ε := by
  have huc : UniformContinuousOn g (Set.Icc (-2 * Real.pi) (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc ε hε
  refine ⟨δ, hδ, fun u v huv ↦ ?_⟩
  obtain ⟨k₁, hu'_mem0⟩ := exists_mem_Icc_neg_pi_pi_sub_two_pi_mul u
  set u' := u - 2 * Real.pi * k₁
  obtain ⟨k₂, hd_mem0⟩ := exists_mem_Icc_neg_pi_pi_sub_two_pi_mul (v - u)
  set d := (v - u) - 2 * Real.pi * k₂
  set v' := u' + d
  have hu'_mem : u' ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) :=
    ⟨by linarith [hu'_mem0.1, Real.pi_pos], by linarith [hu'_mem0.2, Real.pi_pos]⟩
  have hv'_mem : v' ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) :=
    ⟨by linarith [hu'_mem0.1, hd_mem0.1], by linarith [hu'_mem0.2, hd_mem0.2]⟩
  have hgu : g u = g u' := by
    have : u = u' + (k₁ : ℝ) * (2 * Real.pi) := by simp only [u']; ring
    rw [this]; exact hper.int_mul k₁ u'
  have hgv : g v = g v' := by
    have : v = v' + ((k₁ + k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; simp only [v', u', d]; ring
    rw [this]; exact hper.int_mul (k₁ + k₂) v'
  have hd_eq : |u' - v'| = Real.arccos (Real.cos (u - v)) := by
    have h1 : u' - v' = -d := by simp only [v']; ring
    rw [h1, abs_neg, ← arccos_cos_eq_abs hd_mem0]
    have h2 : u - v = -d + ((-k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; simp only [d]; ring
    rw [h2, Real.cos_periodic.int_mul (-k₂) (-d), Real.cos_neg]
  rw [hgu, hgv]
  have hlt := hdist u' hu'_mem v' hv'_mem (by rw [Real.dist_eq, hd_eq]; exact huv)
  rw [Real.dist_eq] at hlt
  exact hlt.le

private theorem pol_continuous {θ : ℝ} (hθ : 0 < Real.sin θ) {g : ℝ → ℝ}
    (hg : Continuous g) (hper : Function.Periodic g (2 * Real.pi)) :
    Continuous (pol θ g) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hmod⟩ := exists_arccos_cos_modulus hg hper (half_pos hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hlt : Real.arccos (Real.cos (y - x)) < δ := (arccos_cos_le_abs (y - x)).trans_lt hy
  exact (pol_modulus hθ hmod y x hlt).trans_lt (half_lt_self hε)

private theorem pol_fold_values {θ : ℝ} (hθ : 0 < Real.sin θ) (g : ℝ → ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) :
    pol θ g (θ - u) = max (g (θ - u)) (g (θ + u)) ∧
    pol θ g (θ + u) = min (g (θ - u)) (g (θ + u)) := by
  have hsinu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  constructor
  · simp only [pol]
    have h1 : 2 * θ - (θ - u) = θ + u := by ring
    have h2 : Real.cos (θ - u) - Real.cos (2 * θ - (θ - u)) =
        2 * Real.sin θ * Real.sin u := by
      have := cos_sub_cos_reflect θ (θ - u)
      simpa [sub_sub_cancel] using this
    have hle : Real.cos (2 * θ - (θ - u)) ≤ Real.cos (θ - u) := by nlinarith
    rw [h1] at hle ⊢
    simp only [hle, ↓reduceIte]
  · simp only [pol]
    have h1 : 2 * θ - (θ + u) = θ - u := by ring
    have h2 : Real.cos (θ + u) - Real.cos (2 * θ - (θ + u)) =
        -(2 * Real.sin θ * Real.sin u) := by
      have := cos_sub_cos_reflect θ (θ + u)
      have hsub : θ - (θ + u) = -u := by ring
      rw [hsub, Real.sin_neg] at this
      linarith
    have hlt : ¬ Real.cos (2 * θ - (θ + u)) ≤ Real.cos (θ + u) := by
      push Not; nlinarith
    rw [h1] at hlt ⊢
    simp only [hlt, ↓reduceIte, min_comm]

private theorem integral_Icc_eq_fold {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi))
    (hint : ∀ a b : ℝ, IntervalIntegrable h volume a b) (θ : ℝ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, h x =
      ∫ u in (0 : ℝ)..Real.pi, (h (θ - u) + h (θ + u)) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hshift : ∫ x in (-Real.pi)..Real.pi, h x = ∫ x in (θ - Real.pi)..(θ + Real.pi), h x := by
    have h1 := hper.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi)
    have hr1 : θ - Real.pi + 2 * Real.pi = θ + Real.pi := by ring
    have hr2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hr1, hr2] at h1
    exact h1.symm
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hint (θ - Real.pi) θ) (hint θ (θ + Real.pi))]
  have hleft : ∫ x in (θ - Real.pi)..θ, h x = ∫ u in (0 : ℝ)..Real.pi, h (θ - u) := by
    have := intervalIntegral.integral_comp_sub_left h θ (a := 0) (b := Real.pi)
    rw [sub_zero] at this
    exact this.symm
  have hright : ∫ x in θ..(θ + Real.pi), h x = ∫ u in (0 : ℝ)..Real.pi, h (θ + u) := by
    have := intervalIntegral.integral_comp_add_left h θ (a := 0) (b := Real.pi)
    rw [add_zero] at this
    exact this.symm
  rw [hleft, hright, ← intervalIntegral.integral_add]
  · have := ((hint (θ - Real.pi) θ).comp_sub_left θ).symm
    simpa [sub_sub_cancel] using this
  · have := (hint θ (θ + Real.pi)).comp_add_left θ
    simpa using this

private theorem integral_Icc_eq_fold_cont {h : ℝ → ℝ} (hh : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) (θ : ℝ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, h x =
      ∫ u in (0 : ℝ)..Real.pi, (h (θ - u) + h (θ + u)) :=
  integral_Icc_eq_fold hper (fun a b ↦ hh.intervalIntegrable a b) θ

private theorem pol_equimeasurable {θ : ℝ} (hθ : 0 < Real.sin θ) {g : ℝ → ℝ}
    (hg : Continuous g) (hper : Function.Periodic g (2 * Real.pi)) (t : ℝ) :
    volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < pol θ g z} =
      volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < g z} := by
  have hpol_cont : Continuous (pol θ g) := pol_continuous hθ hg hper
  have hpol_per : Function.Periodic (pol θ g) (2 * Real.pi) := pol_periodic hper
  set s₁ := {z : ℝ | t < pol θ g z}
  set s₂ := {z : ℝ | t < g z}
  have hs₁_meas : MeasurableSet s₁ := measurableSet_lt measurable_const hpol_cont.measurable
  have hs₂_meas : MeasurableSet s₂ := measurableSet_lt measurable_const hg.measurable
  have hper₁ : Function.Periodic (s₁.indicator fun _ ↦ (1 : ℝ)) (2 * Real.pi) := by
    intro x
    simp only [s₁, Set.indicator_apply, Set.mem_ofPred_eq, hpol_per x]
  have hper₂ : Function.Periodic (s₂.indicator fun _ ↦ (1 : ℝ)) (2 * Real.pi) := by
    intro x
    simp only [s₂, Set.indicator_apply, Set.mem_ofPred_eq, hper x]
  have hint₁ : ∀ a b : ℝ, IntervalIntegrable (s₁.indicator fun _ ↦ (1 : ℝ)) volume a b :=
    fun a b ↦ ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
      hs₁_meas, (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
      hs₁_meas⟩
  have hint₂ : ∀ a b : ℝ, IntervalIntegrable (s₂.indicator fun _ ↦ (1 : ℝ)) volume a b :=
    fun a b ↦ ⟨(integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
      hs₂_meas, (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator
      hs₂_meas⟩
  have heq_int : ∫ x in Set.Icc (-Real.pi) Real.pi, s₁.indicator (fun _ ↦ (1 : ℝ)) x =
      ∫ x in Set.Icc (-Real.pi) Real.pi, s₂.indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [integral_Icc_eq_fold hper₁ hint₁ θ, integral_Icc_eq_fold hper₂ hint₂ θ]
    refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun u hu ↦ ?_
    obtain ⟨hmax, hmin⟩ := pol_fold_values hθ g hu
    simp only [s₁, s₂, Set.indicator_apply, Set.mem_ofPred_eq, hmax, hmin]
    rcases le_total (g (θ - u)) (g (θ + u)) with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  have hvol₁ : ∫ x in Set.Icc (-Real.pi) Real.pi, s₁.indicator (fun _ ↦ (1 : ℝ)) x =
      (volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < pol θ g z}).toReal := by
    rw [integral_indicator hs₁_meas, setIntegral_const, smul_eq_mul, mul_one,
      MeasureTheory.measureReal_def, Measure.restrict_apply hs₁_meas, Set.inter_comm]
    rfl
  have hvol₂ : ∫ x in Set.Icc (-Real.pi) Real.pi, s₂.indicator (fun _ ↦ (1 : ℝ)) x =
      (volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < g z}).toReal := by
    rw [integral_indicator hs₂_meas, setIntegral_const, smul_eq_mul, mul_one,
      MeasureTheory.measureReal_def, Measure.restrict_apply hs₂_meas, Set.inter_comm]
    rfl
  rw [hvol₁, hvol₂] at heq_int
  have hfin₁ : volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < pol θ g z} ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun _ hz ↦ hz.1)
  have hfin₂ : volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < g z} ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun _ hz ↦ hz.1)
  exact (ENNReal.toReal_eq_toReal_iff' hfin₁ hfin₂).mp heq_int

private theorem pol_riesz_le {θ : ℝ} (hθ : 0 < Real.sin θ) {g K : ℝ → ℝ}
    (hg : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hK : Continuous K) (hK_per : Function.Periodic K (2 * Real.pi))
    (hK_even : ∀ x, K (-x) = K x) (hK_anti : AntitoneOn K (Set.Icc 0 Real.pi)) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
        g x * g y * K (x - y) ≤
      ∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
        pol θ g x * pol θ g y * K (x - y) := by
  have hpol_cont : Continuous (pol θ g) := pol_continuous hθ hg hg_per
  have hpol_per : Function.Periodic (pol θ g) (2 * Real.pi) := pol_periodic hg_per
  have hfold_double : ∀ (h : ℝ → ℝ), Continuous h → Function.Periodic h (2 * Real.pi) →
      ∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
          h x * h y * K (x - y) =
        ∫ u in (0 : ℝ)..Real.pi, ∫ v in (0 : ℝ)..Real.pi,
          ((h (θ - u) * h (θ - v) + h (θ + u) * h (θ + v)) * K (u - v) +
           (h (θ - u) * h (θ + v) + h (θ + u) * h (θ - v)) * K (u + v)) := by
    intro h hh hh_per
    have houter_cont : Continuous fun x ↦
        ∫ y in Set.Icc (-Real.pi) Real.pi, h x * h y * K (x - y) := by
      have hprod : Continuous fun p : ℝ × ℝ ↦ h p.1 * h p.2 * K (p.1 - p.2) :=
        ((hh.comp continuous_fst).mul (hh.comp continuous_snd)).mul
          (hK.comp (continuous_fst.sub continuous_snd))
      exact continuous_parametric_integral_of_continuous hprod isCompact_Icc
    have houter_per : Function.Periodic
        (fun x ↦ ∫ y in Set.Icc (-Real.pi) Real.pi, h x * h y * K (x - y)) (2 * Real.pi) := by
      intro x
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      have hKshift : K (x + 2 * Real.pi - y) = K (x - y) := by
        have : x + 2 * Real.pi - y = (x - y) + 2 * Real.pi := by ring
        rw [this, hK_per]
      rw [hh_per x, hKshift]
    rw [integral_Icc_eq_fold_cont houter_cont houter_per θ]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hinner : ∀ x : ℝ,
        ∫ y in Set.Icc (-Real.pi) Real.pi, h x * h y * K (x - y) =
          ∫ v in (0 : ℝ)..Real.pi,
            (h x * h (θ - v) * K (x - (θ - v)) + h x * h (θ + v) * K (x - (θ + v))) := by
      intro x
      have hc : Continuous fun y ↦ h x * h y * K (x - y) :=
        (continuous_const.mul hh).mul (hK.comp (continuous_const.sub continuous_id))
      have hp : Function.Periodic (fun y ↦ h x * h y * K (x - y)) (2 * Real.pi) := by
        intro y
        dsimp only [Function.Periodic]
        have hKs : K (x - (y + 2 * Real.pi)) = K (x - y) := by
          have : x - (y + 2 * Real.pi) = (x - y) - 2 * Real.pi := by ring
          rw [this]
          simpa [sub_add_cancel] using (hK_per ((x - y) - 2 * Real.pi)).symm
        rw [hh_per y, hKs]
      exact integral_Icc_eq_fold_cont hc hp θ
    rw [hinner (θ - u), hinner (θ + u), ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have hK1 : K ((θ - u) - (θ - v)) = K (u - v) := by
        have : (θ - u) - (θ - v) = -(u - v) := by ring
        rw [this, hK_even]
      have hK2 : K ((θ - u) - (θ + v)) = K (u + v) := by
        have : (θ - u) - (θ + v) = -(u + v) := by ring
        rw [this, hK_even]
      have hK3 : K ((θ + u) - (θ - v)) = K (u + v) := by
        have : (θ + u) - (θ - v) = u + v := by ring
        rw [this]
      have hK4 : K ((θ + u) - (θ + v)) = K (u - v) := by
        have : (θ + u) - (θ + v) = u - v := by ring
        rw [this]
      rw [hK1, hK2, hK3, hK4]
      ring
    · exact (by fun_prop : Continuous fun v ↦
        h (θ - u) * h (θ - v) * K (θ - u - (θ - v)) +
        h (θ - u) * h (θ + v) * K (θ - u - (θ + v))).intervalIntegrable 0 Real.pi
    · exact (by fun_prop : Continuous fun v ↦
        h (θ + u) * h (θ - v) * K (θ + u - (θ - v)) +
        h (θ + u) * h (θ + v) * K (θ + u - (θ + v))).intervalIntegrable 0 Real.pi
  rw [hfold_double g hg hg_per, hfold_double (pol θ g) hpol_cont hpol_per]
  have hint_outer : ∀ (h : ℝ → ℝ), Continuous h →
      IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..Real.pi,
        ((h (θ - u) * h (θ - v) + h (θ + u) * h (θ + v)) * K (u - v) +
         (h (θ - u) * h (θ + v) + h (θ + u) * h (θ - v)) * K (u + v))) volume 0 Real.pi := by
    intro h hh
    have hprod : Continuous fun p : ℝ × ℝ ↦
        (h (θ - p.1) * h (θ - p.2) + h (θ + p.1) * h (θ + p.2)) * K (p.1 - p.2) +
        (h (θ - p.1) * h (θ + p.2) + h (θ + p.1) * h (θ - p.2)) * K (p.1 + p.2) := by
      fun_prop
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hprod 0 Real.pi)
      |>.intervalIntegrable 0 Real.pi
  refine intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
    (hint_outer g hg) (hint_outer (pol θ g) hpol_cont) fun u hu ↦ ?_
  refine intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
    ((by fun_prop : Continuous fun v ↦
      (g (θ - u) * g (θ - v) + g (θ + u) * g (θ + v)) * K (u - v) +
        (g (θ - u) * g (θ + v) + g (θ + u) * g (θ - v)) * K (u + v)).intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous fun v ↦
      (pol θ g (θ - u) * pol θ g (θ - v) + pol θ g (θ + u) * pol θ g (θ + v)) * K (u - v) +
        (pol θ g (θ - u) * pol θ g (θ + v) + pol θ g (θ + u) * pol θ g (θ - v)) *
          K (u + v)).intervalIntegrable 0 Real.pi)
    fun v hv ↦ ?_
  obtain ⟨hAu, hA'u⟩ := pol_fold_values hθ g hu
  obtain ⟨hBv, hB'v⟩ := pol_fold_values hθ g hv
  rw [hAu, hA'u, hBv, hB'v]
  have hK_le : K (u + v) ≤ K (u - v) := by
    rw [even_periodic_eq_arccos_cos hK_per hK_even (u + v),
      even_periodic_eq_arccos_cos hK_per hK_even (u - v)]
    refine hK_anti (arccos_cos_mem_Icc _) (arccos_cos_mem_Icc _) (Real.arccos_le_arccos ?_)
    have hsinu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hsinv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
    rw [Real.cos_add, Real.cos_sub]
    nlinarith
  set a := g (θ - u); set a' := g (θ + u)
  set b := g (θ - v); set b' := g (θ + v)
  rcases le_total a a' with ha | ha <;> rcases le_total b b' with hb | hb
  · rw [max_eq_right ha, min_eq_left ha, max_eq_right hb, min_eq_left hb]
    linarith
  · rw [max_eq_right ha, min_eq_left ha, max_eq_left hb, min_eq_right hb]
    have hnn : 0 ≤ (a' - a) * (b - b') * (K (u - v) - K (u + v)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · rw [max_eq_left ha, min_eq_right ha, max_eq_right hb, min_eq_left hb]
    have hnn : 0 ≤ (a - a') * (b' - b) * (K (u - v) - K (u + v)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · rw [max_eq_left ha, min_eq_right ha, max_eq_left hb, min_eq_right hb]

private theorem pol_cos_lt {θ : ℝ} (hθ : 0 < Real.sin θ) {g : ℝ → ℝ}
    (hg : Continuous g) (hper : Function.Periodic g (2 * Real.pi))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo 0 Real.pi) (hlt : g (θ - u₀) < g (θ + u₀)) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, g x * Real.cos x <
      ∫ x in Set.Icc (-Real.pi) Real.pi, pol θ g x * Real.cos x := by
  have hpol_cont : Continuous (pol θ g) := pol_continuous hθ hg hper
  have hpol_per : Function.Periodic (pol θ g) (2 * Real.pi) := pol_periodic hper
  have hper1 : Function.Periodic (fun x ↦ g x * Real.cos x) (2 * Real.pi) := by
    intro x; dsimp only; rw [hper x, Real.cos_add_two_pi]
  have hper2 : Function.Periodic (fun x ↦ pol θ g x * Real.cos x) (2 * Real.pi) := by
    intro x; dsimp only; rw [hpol_per x, Real.cos_add_two_pi]
  rw [integral_Icc_eq_fold_cont (h := fun x ↦ g x * Real.cos x) (by fun_prop) hper1 θ,
    integral_Icc_eq_fold_cont (h := fun x ↦ pol θ g x * Real.cos x) (by fun_prop) hper2 θ]
  set F : ℝ → ℝ := fun u ↦
    (pol θ g (θ - u) * Real.cos (θ - u) + pol θ g (θ + u) * Real.cos (θ + u)) -
    (g (θ - u) * Real.cos (θ - u) + g (θ + u) * Real.cos (θ + u))
  have hF_cont : Continuous F := by fun_prop
  have hF_nn : ∀ u ∈ Set.Icc 0 Real.pi, 0 ≤ F u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu1
    · have hpol0 : pol θ g θ = g θ := by
        simp only [pol, show 2 * θ - θ = θ by ring, max_self, min_self, ite_self]
      simp [F, hpol0]
    · rcases eq_or_lt_of_le hu.2 with rfl | hu2
      · have hpi : g (θ - Real.pi) = g (θ + Real.pi) := by
          have : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
          rw [this, hper]
        have hpi2 : pol θ g (θ - Real.pi) = pol θ g (θ + Real.pi) := by
          have : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
          rw [this, hpol_per]
        have hpol_pi : pol θ g (θ - Real.pi) = g (θ - Real.pi) := by
          simp only [pol]
          have : 2 * θ - (θ - Real.pi) = θ + Real.pi := by ring
          rw [this, hpi]
          split_ifs <;> simp
        dsimp only [F]
        rw [← hpi2, hpol_pi, hpi]
        exact le_of_eq (by ring)
      · obtain ⟨hmax, hmin⟩ := pol_fold_values hθ g ⟨hu1, hu2⟩
        simp only [F, hmax, hmin]
        have hsinu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu1 hu2
        have hcos_pos : 0 < Real.cos (θ - u) - Real.cos (θ + u) := by
          have hcos_diff : Real.cos (θ - u) - Real.cos (θ + u) =
              2 * Real.sin θ * Real.sin u := by
            rw [Real.cos_sub, Real.cos_add]; ring
          rw [hcos_diff]; positivity
        rcases le_total (g (θ - u)) (g (θ + u)) with h | h
        · rw [max_eq_right h, min_eq_left h]
          have hfac : g (θ + u) * Real.cos (θ - u) + g (θ - u) * Real.cos (θ + u) -
              (g (θ - u) * Real.cos (θ - u) + g (θ + u) * Real.cos (θ + u)) =
              (g (θ + u) - g (θ - u)) * (Real.cos (θ - u) - Real.cos (θ + u)) := by ring
          rw [hfac]
          exact mul_nonneg (sub_nonneg.mpr h) hcos_pos.le
        · rw [max_eq_left h, min_eq_right h]
          exact le_of_eq (by ring)
  have hF_pos : 0 < F u₀ := by
    obtain ⟨hmax, hmin⟩ := pol_fold_values hθ g hu₀
    simp only [F, hmax, hmin, max_eq_right hlt.le, min_eq_left hlt.le]
    have hsinu : 0 < Real.sin u₀ := Real.sin_pos_of_pos_of_lt_pi hu₀.1 hu₀.2
    have hcos_pos : 0 < Real.cos (θ - u₀) - Real.cos (θ + u₀) := by
      have hcos_diff : Real.cos (θ - u₀) - Real.cos (θ + u₀) =
          2 * Real.sin θ * Real.sin u₀ := by
        rw [Real.cos_sub, Real.cos_add]; ring
      rw [hcos_diff]; positivity
    have hfac : g (θ + u₀) * Real.cos (θ - u₀) + g (θ - u₀) * Real.cos (θ + u₀) -
        (g (θ - u₀) * Real.cos (θ - u₀) + g (θ + u₀) * Real.cos (θ + u₀)) =
        (g (θ + u₀) - g (θ - u₀)) * (Real.cos (θ - u₀) - Real.cos (θ + u₀)) := by ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hlt) hcos_pos
  have hint_pos : 0 < ∫ u in (0 : ℝ)..Real.pi, F u :=
    intervalIntegral.integral_pos Real.pi_pos hF_cont.continuousOn
      (fun x hx ↦ hF_nn x (Set.Ioc_subset_Icc_self hx))
      ⟨u₀, Ioo_subset_Icc_self hu₀, hF_pos⟩
  have hsub : ∫ u in (0 : ℝ)..Real.pi, F u =
      (∫ u in (0 : ℝ)..Real.pi, (pol θ g (θ - u) * Real.cos (θ - u) +
        pol θ g (θ + u) * Real.cos (θ + u))) -
      (∫ u in (0 : ℝ)..Real.pi, (g (θ - u) * Real.cos (θ - u) +
        g (θ + u) * Real.cos (θ + u))) :=
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u ↦ pol θ g (θ - u) * Real.cos (θ - u) +
        pol θ g (θ + u) * Real.cos (θ + u)).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous fun u ↦ g (θ - u) * Real.cos (θ - u) +
        g (θ + u) * Real.cos (θ + u)).intervalIntegrable 0 Real.pi)
  linarith

private def ofPeriodicCont {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) : AddCircle (2 * Real.pi) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨Function.Periodic.lift hper,
      (QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff).mpr hg⟩

private def toPeriodicFun (φ : AddCircle (2 * Real.pi) →ᵇ ℝ) (x : ℝ) : ℝ :=
  φ (x : AddCircle (2 * Real.pi))

private theorem toPeriodicFun_continuous (φ : AddCircle (2 * Real.pi) →ᵇ ℝ) :
    Continuous (toPeriodicFun φ) :=
  φ.continuous.comp QuotientAddGroup.continuous_mk

private theorem toPeriodicFun_periodic (φ : AddCircle (2 * Real.pi) →ᵇ ℝ) :
    Function.Periodic (toPeriodicFun φ) (2 * Real.pi) := by
  intro x
  simp only [toPeriodicFun]
  congr 1
  exact AddCircle.coe_add_period (2 * Real.pi) x

private def polBCF {θ : ℝ} (hθ : 0 < Real.sin θ) (φ : AddCircle (2 * Real.pi) →ᵇ ℝ) :
    AddCircle (2 * Real.pi) →ᵇ ℝ :=
  ofPeriodicCont (pol_continuous hθ (toPeriodicFun_continuous φ) (toPeriodicFun_periodic φ))
    (pol_periodic (toPeriodicFun_periodic φ))

private theorem continuous_polBCF {θ : ℝ} (hθ : 0 < Real.sin θ) :
    Continuous (polBCF hθ) := by
  refine LipschitzWith.continuous (K := 1) fun φ ψ ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [BoundedContinuousFunction.dist_le dist_nonneg]
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [Real.dist_eq]
  change |pol θ (toPeriodicFun φ) x - pol θ (toPeriodicFun ψ) x| ≤ dist φ ψ
  refine (pol_abs_sub_le θ (toPeriodicFun φ) (toPeriodicFun ψ) x).trans (max_le ?_ ?_)
  · simpa [Real.dist_eq, toPeriodicFun] using
      BoundedContinuousFunction.dist_coe_le_dist (f := φ) (g := ψ) (x : AddCircle (2 * Real.pi))
  · simpa [Real.dist_eq, toPeriodicFun] using
      BoundedContinuousFunction.dist_coe_le_dist (f := φ) (g := ψ)
        ((2 * θ - x : ℝ) : AddCircle (2 * Real.pi))

private inductive PolOrbit (φ₀ : AddCircle (2 * Real.pi) →ᵇ ℝ) :
    (AddCircle (2 * Real.pi) →ᵇ ℝ) → Prop
  | base : PolOrbit φ₀ φ₀
  | step {φ} (hφ : PolOrbit φ₀ φ) {θ : ℝ} (hθ : 0 < Real.sin θ) : PolOrbit φ₀ (polBCF hθ φ)

private theorem even_antitone_of_pol_maximal {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi))
    (hmax : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ u ∈ Set.Ioo 0 Real.pi, g (θ + u) ≤ g (θ - u)) :
    (∀ x, g (-x) = g x) ∧ AntitoneOn g (Set.Icc 0 Real.pi) := by
  have hanti : AntitoneOn g (Set.Icc 0 Real.pi) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hθ : (x + y) / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hx.1], by linarith [hy.2]⟩
      have hu : (y - x) / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith [hx.1, hy.2]⟩
      have := hmax ((x + y) / 2) hθ ((y - x) / 2) hu
      have h1 : (x + y) / 2 + (y - x) / 2 = y := by ring
      have h2 : (x + y) / 2 - (y - x) / 2 = x := by ring
      rwa [h1, h2] at this
  have heven_Ioo : ∀ x ∈ Set.Ioo 0 Real.pi, g (-x) = g x := by
    intro x hx
    have hle1 : g x ≤ g (-x) := by
      have htend : Tendsto (fun n : ℕ ↦ g (x + (Real.pi - x) / (n + 2 : ℝ))) atTop (𝓝 (g x)) := by
        have harg : Tendsto (fun n : ℕ ↦ x + (Real.pi - x) / (n + 2 : ℝ)) atTop (𝓝 (x + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at harg
        exact (hg.tendsto x).comp harg
      refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
      set ε := (Real.pi - x) / (n + 2 : ℝ)
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr hx.2) (by positivity)
      have hε_lt : ε < Real.pi - x := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
        have : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [sub_pos.mpr hx.2]
      have hθ : ε / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith [hx.1]⟩
      have hu : x + ε / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hx.1], by linarith⟩
      have h := hmax (ε / 2) hθ (x + ε / 2) hu
      have h1 : ε / 2 + (x + ε / 2) = x + ε := by ring
      have h2 : ε / 2 - (x + ε / 2) = -x := by ring
      rwa [h1, h2] at h
    have hle2 : g (-x) ≤ g x := by
      have htend : Tendsto (fun n : ℕ ↦ g (-x - (Real.pi - x) / (n + 2 : ℝ))) atTop
          (𝓝 (g (-x))) := by
        have harg : Tendsto (fun n : ℕ ↦ -x - (Real.pi - x) / (n + 2 : ℝ)) atTop
            (𝓝 (-x - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [sub_zero] at harg
        exact (hg.tendsto (-x)).comp harg
      refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
      set ε := (Real.pi - x) / (n + 2 : ℝ)
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr hx.2) (by positivity)
      have hε_lt : ε < Real.pi - x := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
        have : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [sub_pos.mpr hx.2]
      have hθ : Real.pi - ε / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hx.1], by linarith⟩
      have hu : Real.pi - x - ε / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith [hx.1]⟩
      have h := hmax (Real.pi - ε / 2) hθ (Real.pi - x - ε / 2) hu
      have h1 : (Real.pi - ε / 2) + (Real.pi - x - ε / 2) = (-x - ε) + 2 * Real.pi := by ring
      have h2 : (Real.pi - ε / 2) - (Real.pi - x - ε / 2) = x := by ring
      rwa [h1, hper, h2] at h
    exact le_antisymm hle2 hle1
  have heven : ∀ x, g (-x) = g x := by
    intro x
    obtain ⟨k, hr_mem⟩ := exists_mem_Icc_neg_pi_pi_sub_two_pi_mul x
    set r := x - 2 * Real.pi * k
    have hx_eq : x = r + (k : ℝ) * (2 * Real.pi) := by simp only [r]; ring
    have hnx_eq : -x = -r + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; simp only [r]; ring
    have hgx : g x = g r := by
      rw [hx_eq]; exact hper.int_mul k r
    have hgnx : g (-x) = g (-r) := by
      rw [hnx_eq]; exact hper.int_mul (-k) (-r)
    rw [hgx, hgnx]
    rcases lt_trichotomy r 0 with hr | hr0 | hr
    · rcases eq_or_lt_of_le hr_mem.1 with hr_eq | hr_gt
      · rw [← hr_eq, neg_neg]
        have h1 := hper (-Real.pi)
        rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
      · exact (heven_Ioo (-r) ⟨by linarith, by linarith⟩).symm.trans (by rw [neg_neg])
    · rw [hr0, neg_zero]
    · rcases eq_or_lt_of_le hr_mem.2 with hr_eq | hr_lt
      · rw [hr_eq]
        have : Real.pi = -Real.pi + 2 * Real.pi := by ring
        conv_rhs => rw [this]
        rw [hper]
      · exact heven_Ioo r ⟨hr, hr_lt⟩
  exact ⟨heven, hanti⟩

/-- **Baernstein–Taylor Riesz rearrangement inequality on the circle**: for any continuous
`2π`-periodic function `f` and continuous, `2π`-periodic, even kernel `K` that is antitone on
`[0, π]`, replacing `f` by its periodic symmetric decreasing rearrangement `periodicSymmRearr f`
does not decrease the bilinear interaction integral on `[-π, π] × [-π, π]`. -/
theorem integral_riesz_periodicSymmRearr_le {f K : ℝ → ℝ}
    (hf : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hK : Continuous K) (hK_per : Function.Periodic K (2 * Real.pi))
    (hK_even : ∀ x, K (-x) = K x) (hK_anti : AntitoneOn K (Set.Icc 0 Real.pi)) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
        f x * f y * K (x - y) ≤
      ∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
        periodicSymmRearr f x * periodicSymmRearr f y * K (x - y) := by
  set φ₀ : AddCircle (2 * Real.pi) →ᵇ ℝ := ofPeriodicCont hf hf_per
  set ℱ₀ : Set (AddCircle (2 * Real.pi) →ᵇ ℝ) := {φ | PolOrbit φ₀ φ}
  set ℱ : Set (AddCircle (2 * Real.pi) →ᵇ ℝ) := closure ℱ₀
  have hcomp_f : IsCompact (f '' Set.Icc (-Real.pi) Real.pi) := isCompact_Icc.image hf
  obtain ⟨m, hm⟩ := hcomp_f.bddBelow
  obtain ⟨M, hM⟩ := hcomp_f.bddAbove
  have hf_mem_Icc : ∀ x, f x ∈ Set.Icc m M := by
    intro x
    obtain ⟨k, hr_mem⟩ := exists_mem_Icc_neg_pi_pi_sub_two_pi_mul x
    set r := x - 2 * Real.pi * k
    have hx_eq : x = r + (k : ℝ) * (2 * Real.pi) := by simp only [r]; ring
    have hfx : f x = f r := by rw [hx_eq]; exact hf_per.int_mul k r
    rw [hfx]
    exact ⟨hm ⟨r, hr_mem, rfl⟩, hM ⟨r, hr_mem, rfl⟩⟩
  have horbit_range : ∀ φ ∈ ℱ₀, ∀ x : AddCircle (2 * Real.pi), φ x ∈ Set.Icc m M := by
    intro φ hφ
    induction hφ with
    | base =>
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact hf_mem_Icc x
    | step _ hθ ih =>
      intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      exact pol_mem_Icc (fun y ↦ ih (y : AddCircle (2 * Real.pi))) x
  have horbit_mod : ∀ {δ ε : ℝ},
      (∀ u v, Real.arccos (Real.cos (u - v)) < δ → |f u - f v| ≤ ε) →
      ∀ φ ∈ ℱ₀, ∀ u v, Real.arccos (Real.cos (u - v)) < δ →
        |toPeriodicFun φ u - toPeriodicFun φ v| ≤ ε := by
    intro δ ε hmod φ hφ
    induction hφ with
    | base => exact hmod
    | step _ hθ ih => exact pol_modulus hθ ih
  have horbit_equi : ∀ φ ∈ ℱ₀, ∀ t : ℝ,
      volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < toPeriodicFun φ z} =
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z} := by
    intro φ hφ
    induction hφ with
    | base => intro t; rfl
    | step _ hθ ih =>
      intro t
      exact (pol_equimeasurable hθ (toPeriodicFun_continuous _)
        (toPeriodicFun_periodic _) t).trans (ih t)
  have horbit_riesz : ∀ φ ∈ ℱ₀,
      ∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
          f x * f y * K (x - y) ≤
        ∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
          toPeriodicFun φ x * toPeriodicFun φ y * K (x - y) := by
    intro φ hφ
    induction hφ with
    | base => exact le_rfl
    | step _ hθ ih =>
      exact ih.trans (pol_riesz_le hθ (toPeriodicFun_continuous _) (toPeriodicFun_periodic _)
        hK hK_per hK_even hK_anti)
  have hequicont : Equicontinuous (fun (φ : ℱ₀) ↦ (φ.val : AddCircle (2 * Real.pi) → ℝ)) := by
    intro z₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := exists_arccos_cos_modulus hf hf_per (half_pos hε)
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z₀
    have hper_d :
        Function.Periodic (fun x ↦ Real.arccos (Real.cos (x - x₀))) (2 * Real.pi) := by
      intro x
      dsimp only
      have : x + 2 * Real.pi - x₀ = (x - x₀) + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    let d : AddCircle (2 * Real.pi) → ℝ := Function.Periodic.lift hper_d
    have hd_cont : Continuous d :=
      (QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff).mpr
        (Real.continuous_arccos.comp
          (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
    have hd_zero : d (x₀ : AddCircle (2 * Real.pi)) = 0 := by
      change Real.arccos (Real.cos (x₀ - x₀)) = 0
      simp
    have hU : {z : AddCircle (2 * Real.pi) | d z < δ} ∈ 𝓝 (x₀ : AddCircle (2 * Real.pi)) :=
      (isOpen_lt hd_cont continuous_const).mem_nhds (by simpa [hd_zero] using hδ)
    filter_upwards [hU] with z hz φ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [Real.dist_eq, abs_sub_comm]
    exact (horbit_mod hmod φ.val φ.property x x₀ hz).trans_lt (half_lt_self hε)
  have hℱ_compact : IsCompact ℱ :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc m M) isCompact_Icc ℱ₀
      (fun φ x hφ ↦ horbit_range φ hφ x) hequicont
  have hℱ_nonempty : ℱ.Nonempty := ⟨φ₀, subset_closure PolOrbit.base⟩
  have hℱ_pol : ∀ {θ : ℝ} (hθ : 0 < Real.sin θ), ∀ φ ∈ ℱ, polBCF hθ φ ∈ ℱ := by
    intro θ hθ φ hφ
    have hsub : polBCF hθ '' ℱ₀ ⊆ ℱ₀ := by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact PolOrbit.step hψ hθ
    exact closure_mono hsub
      (image_closure_subset_closure_image (continuous_polBCF hθ) ⟨φ, hφ, rfl⟩)
  set J : (AddCircle (2 * Real.pi) →ᵇ ℝ) → ℝ :=
    fun φ ↦ ∫ x in Set.Icc (-Real.pi) Real.pi, toPeriodicFun φ x * Real.cos x
  have hJ_cont : Continuous J := by
    rw [Metric.continuous_iff]
    intro φ ε hε
    refine ⟨ε / (2 * Real.pi + 1), div_pos hε (by positivity), fun ψ hψ ↦ ?_⟩
    rw [Real.dist_eq]
    have hsub : J ψ - J φ =
        ∫ x in Set.Icc (-Real.pi) Real.pi,
          (toPeriodicFun ψ x - toPeriodicFun φ x) * Real.cos x := by
      have h1 : IntegrableOn (fun x ↦ toPeriodicFun ψ x * Real.cos x)
          (Set.Icc (-Real.pi) Real.pi) :=
        ((toPeriodicFun_continuous ψ).mul Real.continuous_cos).continuousOn.integrableOn_Icc
      have h2 : IntegrableOn (fun x ↦ toPeriodicFun φ x * Real.cos x)
          (Set.Icc (-Real.pi) Real.pi) :=
        ((toPeriodicFun_continuous φ).mul Real.continuous_cos).continuousOn.integrableOn_Icc
      rw [← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by ring
    rw [hsub]
    have hbound : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        ‖(toPeriodicFun ψ x - toPeriodicFun φ x) * Real.cos x‖ ≤ dist ψ φ := by
      intro x _
      rw [Real.norm_eq_abs, abs_mul]
      have hd_x : |toPeriodicFun ψ x - toPeriodicFun φ x| ≤ dist ψ φ := by
        simpa [Real.dist_eq, toPeriodicFun] using
          BoundedContinuousFunction.dist_coe_le_dist (f := ψ) (g := φ)
            (x : AddCircle (2 * Real.pi))
      calc |toPeriodicFun ψ x - toPeriodicFun φ x| * |Real.cos x|
          ≤ dist ψ φ * 1 := mul_le_mul hd_x (Real.abs_cos_le_one x) (abs_nonneg _) dist_nonneg
        _ = dist ψ φ := mul_one _
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (s := Set.Icc (-Real.pi) Real.pi) (C := dist ψ φ)
      (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_lt_top) hbound
    rw [Real.norm_eq_abs, MeasureTheory.measureReal_def, volume_Icc_neg_pi_pi,
      ENNReal.toReal_ofReal (by positivity)] at hnorm
    have hlt : dist ψ φ * (2 * Real.pi) < ε := by
      calc dist ψ φ * (2 * Real.pi)
          < (ε / (2 * Real.pi + 1)) * (2 * Real.pi) :=
            mul_lt_mul_of_pos_right hψ Real.two_pi_pos
        _ ≤ (ε / (2 * Real.pi + 1)) * (2 * Real.pi + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by positivity))
        _ = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  obtain ⟨φmax, hφmax_mem, hφmax_isMax⟩ :=
    hℱ_compact.exists_isMaxOn hℱ_nonempty hJ_cont.continuousOn
  set g₀ := toPeriodicFun φmax
  have hg₀_cont : Continuous g₀ := toPeriodicFun_continuous φmax
  have hg₀_per : Function.Periodic g₀ (2 * Real.pi) := toPeriodicFun_periodic φmax
  have hg₀_pol_max : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ u ∈ Set.Ioo 0 Real.pi,
      g₀ (θ + u) ≤ g₀ (θ - u) := by
    intro θ hθ u hu
    by_contra hlt
    push Not at hlt
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hstrict := pol_cos_lt hsin hg₀_cont hg₀_per hu hlt
    have hle := hφmax_isMax (hℱ_pol hsin φmax hφmax_mem)
    exact not_lt_of_ge hle hstrict
  obtain ⟨hg₀_even, hg₀_anti⟩ := even_antitone_of_pol_maximal hg₀_cont hg₀_per hg₀_pol_max
  have happrox : ∀ ε > 0, ∃ h : ℝ → ℝ,
      (∀ t, volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < h z} =
        volume {z ∈ Set.Icc (-Real.pi) Real.pi | t < f z}) ∧
      (∀ z, |h z - g₀ z| < ε) := by
    intro ε hε
    obtain ⟨ψ, hψ_mem, hψ_dist⟩ := Metric.mem_closure_iff.mp hφmax_mem ε hε
    refine ⟨toPeriodicFun ψ, horbit_equi ψ hψ_mem, fun z ↦ ?_⟩
    have hle := BoundedContinuousFunction.dist_coe_le_dist (f := ψ) (g := φmax)
      (z : AddCircle (2 * Real.pi))
    rw [dist_comm] at hψ_dist
    simpa [Real.dist_eq, toPeriodicFun, g₀] using hle.trans_lt hψ_dist
  have hg₀_eq : ∀ x, g₀ x = periodicSymmRearr f x := by
    intro x
    rw [← periodicSymmRearr_eq_self_of_even_antitone hg₀_cont hg₀_per hg₀_even hg₀_anti x,
      periodicSymmRearr_eq_of_approx_equimeasurable hf hg₀_cont happrox x]
  set R : (AddCircle (2 * Real.pi) →ᵇ ℝ) → ℝ := fun φ ↦
    ∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
      toPeriodicFun φ x * toPeriodicFun φ y * K (x - y)
  have hR_cont : Continuous R := by
    obtain ⟨CK, hCK⟩ := (isCompact_Icc (a := -2 * Real.pi) (b := 2 * Real.pi) |>.image
      (continuous_abs.comp hK)).bddAbove
    have hK_bdd : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ∀ y ∈ Set.Icc (-Real.pi) Real.pi,
        |K (x - y)| ≤ max 1 CK := by
      intro x hx y hy
      refine le_trans (hCK ⟨x - y, ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩, rfl⟩)
        (le_max_right _ _)
    set B := max 1 CK
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [Metric.continuous_iff]
    intro φ ε hε
    set L := (2 * ‖φ‖ + 1) * B * (2 * Real.pi) ^ 2 + 1
    have hL_pos : 0 < L := by positivity
    refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL_pos), fun ψ hψ ↦ ?_⟩
    have hψ1 : dist ψ φ < 1 := hψ.trans_le (min_le_left _ _)
    have hψ2 : dist ψ φ < ε / L := hψ.trans_le (min_le_right _ _)
    have hnorm_ψ : ‖ψ‖ ≤ ‖φ‖ + 1 := by
      have := norm_sub_norm_le ψ φ
      rw [← dist_eq_norm] at this
      linarith
    have hpt : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ∀ y ∈ Set.Icc (-Real.pi) Real.pi,
        |toPeriodicFun ψ x * toPeriodicFun ψ y * K (x - y) -
         toPeriodicFun φ x * toPeriodicFun φ y * K (x - y)| ≤
          (2 * ‖φ‖ + 1) * B * dist ψ φ := by
      intro x hx y hy
      have hrew : toPeriodicFun ψ x * toPeriodicFun ψ y * K (x - y) -
          toPeriodicFun φ x * toPeriodicFun φ y * K (x - y) =
          ((toPeriodicFun ψ x - toPeriodicFun φ x) * toPeriodicFun ψ y +
           toPeriodicFun φ x * (toPeriodicFun ψ y - toPeriodicFun φ y)) * K (x - y) := by ring
      rw [hrew, abs_mul]
      have hd1 : |toPeriodicFun ψ x - toPeriodicFun φ x| ≤ dist ψ φ := by
        simpa [Real.dist_eq, toPeriodicFun] using
          BoundedContinuousFunction.dist_coe_le_dist (f := ψ) (g := φ)
            (x : AddCircle (2 * Real.pi))
      have hd2 : |toPeriodicFun ψ y - toPeriodicFun φ y| ≤ dist ψ φ := by
        simpa [Real.dist_eq, toPeriodicFun] using
          BoundedContinuousFunction.dist_coe_le_dist (f := ψ) (g := φ)
            (y : AddCircle (2 * Real.pi))
      have hb1 : |toPeriodicFun ψ y| ≤ ‖φ‖ + 1 :=
        (BoundedContinuousFunction.norm_coe_le_norm ψ _).trans hnorm_ψ
      have hb2 : |toPeriodicFun φ x| ≤ ‖φ‖ :=
        BoundedContinuousFunction.norm_coe_le_norm φ _
      have htri : |(toPeriodicFun ψ x - toPeriodicFun φ x) * toPeriodicFun ψ y +
          toPeriodicFun φ x * (toPeriodicFun ψ y - toPeriodicFun φ y)| ≤
          (2 * ‖φ‖ + 1) * dist ψ φ := by
        calc _ ≤ |(toPeriodicFun ψ x - toPeriodicFun φ x) * toPeriodicFun ψ y| +
              |toPeriodicFun φ x * (toPeriodicFun ψ y - toPeriodicFun φ y)| := abs_add_le _ _
          _ = |toPeriodicFun ψ x - toPeriodicFun φ x| * |toPeriodicFun ψ y| +
              |toPeriodicFun φ x| * |toPeriodicFun ψ y - toPeriodicFun φ y| := by
                rw [abs_mul, abs_mul]
          _ ≤ dist ψ φ * (‖φ‖ + 1) + ‖φ‖ * dist ψ φ := by gcongr
          _ = (2 * ‖φ‖ + 1) * dist ψ φ := by ring
      calc _ ≤ ((2 * ‖φ‖ + 1) * dist ψ φ) * B :=
            mul_le_mul htri (hK_bdd x hx y hy) (abs_nonneg _) (by positivity)
        _ = (2 * ‖φ‖ + 1) * B * dist ψ φ := by ring
    have hinner_diff : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        |(∫ y in Set.Icc (-Real.pi) Real.pi,
            toPeriodicFun ψ x * toPeriodicFun ψ y * K (x - y)) -
         (∫ y in Set.Icc (-Real.pi) Real.pi,
            toPeriodicFun φ x * toPeriodicFun φ y * K (x - y))| ≤
          (2 * ‖φ‖ + 1) * B * dist ψ φ * (2 * Real.pi) := by
      intro x hx
      have hi1 : IntegrableOn (fun y ↦ toPeriodicFun ψ x * toPeriodicFun ψ y * K (x - y))
          (Set.Icc (-Real.pi) Real.pi) :=
        ((continuous_const.mul (toPeriodicFun_continuous ψ)).mul
          (hK.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_Icc
      have hi2 : IntegrableOn (fun y ↦ toPeriodicFun φ x * toPeriodicFun φ y * K (x - y))
          (Set.Icc (-Real.pi) Real.pi) :=
        ((continuous_const.mul (toPeriodicFun_continuous φ)).mul
          (hK.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_Icc
      rw [← integral_sub hi1 hi2]
      have hbd_y : ∀ y ∈ Set.Icc (-Real.pi) Real.pi,
          ‖toPeriodicFun ψ x * toPeriodicFun ψ y * K (x - y) -
            toPeriodicFun φ x * toPeriodicFun φ y * K (x - y)‖ ≤
            (2 * ‖φ‖ + 1) * B * dist ψ φ := by
        intro y hy
        rw [Real.norm_eq_abs]
        exact hpt x hx y hy
      have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (s := Set.Icc (-Real.pi) Real.pi) (C := (2 * ‖φ‖ + 1) * B * dist ψ φ)
        (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_lt_top) hbd_y
      rw [Real.norm_eq_abs, MeasureTheory.measureReal_def, volume_Icc_neg_pi_pi,
        ENNReal.toReal_ofReal (by positivity)] at hnorm
      exact hnorm
    have ho1 : IntegrableOn (fun x ↦ ∫ y in Set.Icc (-Real.pi) Real.pi,
        toPeriodicFun ψ x * toPeriodicFun ψ y * K (x - y)) (Set.Icc (-Real.pi) Real.pi) := by
      have hprod : Continuous fun p : ℝ × ℝ ↦
          toPeriodicFun ψ p.1 * toPeriodicFun ψ p.2 * K (p.1 - p.2) :=
        (((toPeriodicFun_continuous ψ).comp continuous_fst).mul
          ((toPeriodicFun_continuous ψ).comp continuous_snd)).mul
          (hK.comp (continuous_fst.sub continuous_snd))
      exact (continuous_parametric_integral_of_continuous hprod isCompact_Icc)
        |>.continuousOn.integrableOn_Icc
    have ho2 : IntegrableOn (fun x ↦ ∫ y in Set.Icc (-Real.pi) Real.pi,
        toPeriodicFun φ x * toPeriodicFun φ y * K (x - y)) (Set.Icc (-Real.pi) Real.pi) := by
      have hprod : Continuous fun p : ℝ × ℝ ↦
          toPeriodicFun φ p.1 * toPeriodicFun φ p.2 * K (p.1 - p.2) :=
        (((toPeriodicFun_continuous φ).comp continuous_fst).mul
          ((toPeriodicFun_continuous φ).comp continuous_snd)).mul
          (hK.comp (continuous_fst.sub continuous_snd))
      exact (continuous_parametric_integral_of_continuous hprod isCompact_Icc)
        |>.continuousOn.integrableOn_Icc
    rw [Real.dist_eq]
    change |(∫ x in Set.Icc (-Real.pi) Real.pi, _) - (∫ x in Set.Icc (-Real.pi) Real.pi, _)| < ε
    rw [← integral_sub ho1 ho2]
    have hbd_x : ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        ‖(∫ y in Set.Icc (-Real.pi) Real.pi,
            toPeriodicFun ψ x * toPeriodicFun ψ y * K (x - y)) -
          (∫ y in Set.Icc (-Real.pi) Real.pi,
            toPeriodicFun φ x * toPeriodicFun φ y * K (x - y))‖ ≤
          (2 * ‖φ‖ + 1) * B * dist ψ φ * (2 * Real.pi) := by
      intro x hx
      rw [Real.norm_eq_abs]
      exact hinner_diff x hx
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (s := Set.Icc (-Real.pi) Real.pi)
      (C := (2 * ‖φ‖ + 1) * B * dist ψ φ * (2 * Real.pi))
      (by rw [volume_Icc_neg_pi_pi]; exact ENNReal.ofReal_lt_top) hbd_x
    rw [Real.norm_eq_abs, MeasureTheory.measureReal_def, volume_Icc_neg_pi_pi,
      ENNReal.toReal_ofReal (by positivity)] at hnorm
    have hlt : ((2 * ‖φ‖ + 1) * B * dist ψ φ * (2 * Real.pi)) * (2 * Real.pi) < ε := by
      have hrew : ((2 * ‖φ‖ + 1) * B * dist ψ φ * (2 * Real.pi)) * (2 * Real.pi) =
          ((2 * ‖φ‖ + 1) * B * (2 * Real.pi) ^ 2) * dist ψ φ := by ring
      rw [hrew]
      calc ((2 * ‖φ‖ + 1) * B * (2 * Real.pi) ^ 2) * dist ψ φ
          ≤ L * dist ψ φ := mul_le_mul_of_nonneg_right (by simp only [L]; linarith) dist_nonneg
        _ < L * (ε / L) := mul_lt_mul_of_pos_left hψ2 hL_pos
        _ = ε := mul_div_cancel₀ ε hL_pos.ne'
    linarith
  have hclosed : IsClosed {φ : AddCircle (2 * Real.pi) →ᵇ ℝ | R φ₀ ≤ R φ} :=
    isClosed_le continuous_const hR_cont
  have hsub_R : ℱ₀ ⊆ {φ : AddCircle (2 * Real.pi) →ᵇ ℝ | R φ₀ ≤ R φ} := by
    intro φ hφ
    exact horbit_riesz φ hφ
  have hR_φmax : R φ₀ ≤ R φmax :=
    closure_minimal hsub_R hclosed hφmax_mem
  have hrew : R φmax = ∫ x in Set.Icc (-Real.pi) Real.pi, ∫ y in Set.Icc (-Real.pi) Real.pi,
      periodicSymmRearr f x * periodicSymmRearr f y * K (x - y) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    change g₀ x * g₀ y * K (x - y) = _
    rw [hg₀_eq x, hg₀_eq y]
  rw [← hrew]
  exact hR_φmax

end BaernsteinTaylorRiesz

end MeasureTheory
