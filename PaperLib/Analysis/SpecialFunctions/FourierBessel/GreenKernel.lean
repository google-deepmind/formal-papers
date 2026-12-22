/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.FourierBessel.Orthogonality
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.Lp.Operator.Compact
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint

/-!
# Real-Order Symmetric Liouville Green's Kernels and Compact Integral Operators

This module constructs the unified real-order family `Real.besselGreenKernel ν γ` (`ν ≥ 0`) of
globally continuous symmetric Liouville Sturm–Liouville Green's kernels on `[0, 1]²` (`γ = 0` for
Dirichlet `ν ≥ 0`, `γ = ν⁻¹` for Neumann `ν > 0`), proves its integral factorization, scaled Bessel
ladder integrals, and explicit Bessel eigenfunction identity, and realizes the associated integral
operator `Real.besselGreenOp ν γ` on `L²((0, 1), dr)` as an injective compact self-adjoint operator.

## Main declarations

* `Real.besselDirichletGreenKernel`, `Real.besselGreenKernel`, `Real.besselNeumannGreenKernel`:
  real-order symmetric Liouville Green's kernels on `[0, 1]²`.
* `Real.continuousOn_besselDirichletGreenKernel`, `Real.continuousOn_besselGreenKernel`,
  `Real.besselDirichletGreenKernel_eq_integral`, `Real.besselGreenKernel_eq_integral`:
  global continuity on `[0, 1]²` and integral factorizations on `(0, 1] × (0, 1]`.
* `Real.integral_rpow_add_one_mul_besselJ`, `Real.integral_rpow_neg_mul_besselJ_add_one`,
  `Real.integral_besselGreenKernel_mul_sqrt_mul_besselJ`: real-order scaled Bessel ladder integrals
  and explicit eigenfunction identity for `Real.besselGreenKernel`.
* `Real.besselGreenOp`, `Real.coeFn_besselGreenOp`, `Real.isCompactOperator_besselGreenOp`,
  `Real.isSymmetric_besselGreenOp`, `Real.ker_besselGreenOp_eq_bot`: the compact symmetric integral
  operator on `L²((0, 1), dr)` and its injectivity (`ker = ⊥`).

## References

* Nikolay Filonov, Michael Levitin, Iosif Polterovich, David A. Sher, *P\'olya's conjecture for
  Euclidean balls*, arXiv:2203.07696 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Real

/-! ### 1. Real-Order Symmetric Liouville Green's Kernels and Continuity on `[0, 1]²` -/

/-- The **Dirichlet Liouville Green's kernel** `K^{\mathrm{Dir}}_ν(r, s)` on `[0, 1]²` for real
orders `ν ≥ 0` (extended by `0` for `ν < 0` or outside `[0, 1]²`): `-√(r * s) * log (max r s)` for
`ν = 0`, and `(2 * ν)⁻¹ * √(r * s) * ((min r s / max r s)^ν - (r * s)^ν)` for `ν > 0`. -/
def besselDirichletGreenKernel (ν r s : ℝ) : ℝ :=
  if 0 ≤ ν ∧ r ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1 then
    if max r s = 0 then 0
    else if ν = 0 then -√(r * s) * log (max r s)
    else (1 / (2 * ν)) * √(r * s) * ((min r s / max r s) ^ ν - (r * s) ^ ν)
  else 0

/-- Defining equation for `Real.besselDirichletGreenKernel`. -/
theorem besselDirichletGreenKernel_def (ν r s : ℝ) :
    besselDirichletGreenKernel ν r s =
      if 0 ≤ ν ∧ r ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1 then
        if max r s = 0 then 0
        else if ν = 0 then -√(r * s) * log (max r s)
        else (1 / (2 * ν)) * √(r * s) * ((min r s / max r s) ^ ν - (r * s) ^ ν)
      else 0 :=
  rfl

/-- Unified real-order **Liouville Sturm–Liouville Green's kernel** `K_{ν, γ}(r, s)` on `[0, 1]²`
for `ν ≥ 0` (extended by `0` for `ν < 0` or outside `[0, 1]²`), equal to
`besselDirichletGreenKernel ν r s + γ * (r^ν * √r) * (s^ν * √s)` on `[0, 1]²`. -/
def besselGreenKernel (ν γ r s : ℝ) : ℝ :=
  if 0 ≤ ν ∧ r ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1 then
    besselDirichletGreenKernel ν r s + γ * (r ^ ν * √r) * (s ^ ν * √s)
  else 0

/-- Defining equation for `Real.besselGreenKernel`. -/
theorem besselGreenKernel_def (ν γ r s : ℝ) :
    besselGreenKernel ν γ r s =
      if 0 ≤ ν ∧ r ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1 then
        besselDirichletGreenKernel ν r s + γ * (r ^ ν * √r) * (s ^ ν * √s)
      else 0 :=
  rfl

/-- The **Neumann Liouville Green's kernel** `K^{\mathrm{Neu}}_ν := K_{ν, ν⁻¹}` for `ν > 0`
(guarded to `0` for `ν ≤ 0`). -/
def besselNeumannGreenKernel (ν r s : ℝ) : ℝ :=
  if 0 < ν then besselGreenKernel ν ν⁻¹ r s else 0

/-- Defining equation for `Real.besselNeumannGreenKernel`. -/
theorem besselNeumannGreenKernel_def (ν r s : ℝ) :
    besselNeumannGreenKernel ν r s = if 0 < ν then besselGreenKernel ν ν⁻¹ r s else 0 :=
  rfl

/-- For `ν > 0`, `Real.besselNeumannGreenKernel ν` equals `Real.besselGreenKernel ν ν⁻¹`. -/
theorem besselNeumannGreenKernel_of_pos {ν : ℝ} (hν : 0 < ν) (r s : ℝ) :
    besselNeumannGreenKernel ν r s = besselGreenKernel ν ν⁻¹ r s := by
  rw [besselNeumannGreenKernel_def, ite_eq_left hν]

@[simp, grind =]
theorem besselGreenKernel_zero_param (ν r s : ℝ) :
    besselGreenKernel ν 0 r s = besselDirichletGreenKernel ν r s := by
  by_cases h : 0 ≤ ν ∧ r ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1
  · rw [besselGreenKernel_def, ite_eq_left h]; ring
  · rw [besselGreenKernel_def, besselDirichletGreenKernel_def, ite_eq_right h, ite_eq_right h]

@[simp, grind =]
theorem besselDirichletGreenKernel_zero_left (ν s : ℝ) :
    besselDirichletGreenKernel ν 0 s = 0 := by
  simp [besselDirichletGreenKernel_def]

@[simp, grind =]
theorem besselDirichletGreenKernel_zero_right (ν r : ℝ) :
    besselDirichletGreenKernel ν r 0 = 0 := by
  simp [besselDirichletGreenKernel_def]

@[simp, grind =]
theorem besselDirichletGreenKernel_one_right (ν r : ℝ) :
    besselDirichletGreenKernel ν r 1 = 0 := by
  by_cases h : 0 ≤ ν ∧ r ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1
  · rw [besselDirichletGreenKernel_def, ite_eq_left h, max_eq_right h.2.1.2, min_eq_left h.2.1.2]
    simp
  · rw [besselDirichletGreenKernel_def, ite_eq_right h]

@[simp, grind =]
theorem besselDirichletGreenKernel_one_left (ν s : ℝ) :
    besselDirichletGreenKernel ν 1 s = 0 := by
  by_cases h : 0 ≤ ν ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1
  · rw [besselDirichletGreenKernel_def, ite_eq_left h, max_eq_left h.2.2.2, min_eq_right h.2.2.2]
    simp
  · rw [besselDirichletGreenKernel_def, ite_eq_right h]

/-- Symmetry `besselDirichletGreenKernel ν r s = besselDirichletGreenKernel ν s r`. -/
theorem besselDirichletGreenKernel_symm (ν r s : ℝ) :
    besselDirichletGreenKernel ν r s = besselDirichletGreenKernel ν s r := by
  simp only [besselDirichletGreenKernel_def, max_comm r s, min_comm r s, mul_comm r s]
  have hand : (0 ≤ ν ∧ r ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1) ↔
      (0 ≤ ν ∧ s ∈ Icc (0 : ℝ) 1 ∧ r ∈ Icc (0 : ℝ) 1) := by tauto
  simp only [hand]

/-- Symmetry `besselGreenKernel ν γ r s = besselGreenKernel ν γ s r`. -/
theorem besselGreenKernel_symm (ν γ r s : ℝ) :
    besselGreenKernel ν γ r s = besselGreenKernel ν γ s r := by
  by_cases h : 0 ≤ ν ∧ r ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1
  · have h' : 0 ≤ ν ∧ s ∈ Icc (0 : ℝ) 1 ∧ r ∈ Icc (0 : ℝ) 1 := ⟨h.1, h.2.2, h.2.1⟩
    rw [besselGreenKernel_def, besselGreenKernel_def, ite_eq_left h, ite_eq_left h',
      besselDirichletGreenKernel_symm ν r s]
    ring
  · have h' : ¬(0 ≤ ν ∧ s ∈ Icc (0 : ℝ) 1 ∧ r ∈ Icc (0 : ℝ) 1) := fun hs ↦
      h ⟨hs.1, hs.2.2, hs.2.1⟩
    rw [besselGreenKernel_def, besselGreenKernel_def, ite_eq_right h, ite_eq_right h']

/-- Symmetry `besselNeumannGreenKernel ν r s = besselNeumannGreenKernel ν s r`. -/
theorem besselNeumannGreenKernel_symm (ν r s : ℝ) :
    besselNeumannGreenKernel ν r s = besselNeumannGreenKernel ν s r := by
  simp only [besselNeumannGreenKernel_def, besselGreenKernel_symm ν ν⁻¹ r s]

private lemma besselGreenKernel_eq_zero_of_notMem (ν γ r s : ℝ)
    (h : (r, s) ∉ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    besselGreenKernel ν γ r s = 0 :=
  ite_eq_right fun hrs ↦ h ⟨hrs.2.1, hrs.2.2⟩

/-- Global continuity of `Real.besselDirichletGreenKernel ν` on `[0, 1]²`. -/
theorem continuousOn_besselDirichletGreenKernel (ν : ℝ) :
    ContinuousOn (uncurry (besselDirichletGreenKernel ν))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  by_cases hν : 0 ≤ ν
  · let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    let core : (ℝ × ℝ) → ℝ := fun p ↦
      if max p.1 p.2 = 0 then 0
      else if ν = 0 then -√(p.1 * p.2) * log (max p.1 p.2)
      else (1 / (2 * ν)) * √(p.1 * p.2) * ((min p.1 p.2 / max p.1 p.2) ^ ν - (p.1 * p.2) ^ ν)
    refine ContinuousOn.congr (f := core) (fun p hp ↦ ?_) fun p hp ↦ ?_
    · by_cases hp0 : max p.1 p.2 = 0
      · have h00 : p = (0, 0) := by
          ext
          · exact le_antisymm ((le_max_left p.1 p.2).trans hp0.le) hp.1.1
          · exact le_antisymm ((le_max_right p.1 p.2).trans hp0.le) hp.2.1
        subst h00
        rw [ContinuousWithinAt, show core (0, 0) = 0 by simp [core]]
        rcases hν.eq_or_lt with rfl | hν_pos
        · have hc : Continuous fun q : ℝ × ℝ ↦ 4 * √(√(max q.1 q.2)) ^ 3 := by fun_prop
          have htend : Tendsto (fun q : ℝ × ℝ ↦ 4 * √(√(max q.1 q.2)) ^ 3)
              (𝓝[S] (0, 0)) (𝓝 0) := by
            simpa using (hc.continuousAt.continuousWithinAt (s := S) (x := (0, 0))).tendsto
          refine squeeze_zero_norm'
            (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun q hq ↦ ?_)) htend
          dsimp only [core]
          by_cases hM0 : max q.1 q.2 = 0
          · simp [hM0]
          · rw [ite_eq_right hM0, ite_eq_left rfl]
            have hMpos : 0 < max q.1 q.2 :=
              lt_of_le_of_ne (hq.1.1.trans (le_max_left _ _)) (Ne.symm hM0)
            have hMle1 : max q.1 q.2 ≤ 1 := max_le hq.1.2 hq.2.2
            have hprod : q.1 * q.2 ≤ (max q.1 q.2) ^ 2 := by
              simpa [sq] using
                mul_le_mul (le_max_left q.1 q.2) (le_max_right q.1 q.2) hq.2.1 hMpos.le
            have hsqrt : √(q.1 * q.2) ≤ max q.1 q.2 :=
              (sqrt_le_sqrt hprod).trans (by rw [sqrt_sq hMpos.le])
            set s4 := √(√(max q.1 q.2))
            have hs4_pos : 0 < s4 := sqrt_pos.mpr (sqrt_pos.mpr hMpos)
            have hs4_pow : s4 ^ 4 = max q.1 q.2 := by
              have h2 : s4 ^ 2 = √(max q.1 q.2) := sq_sqrt (sqrt_nonneg _)
              calc s4 ^ 4 = (s4 ^ 2) ^ 2 := by ring
                _ = max q.1 q.2 := by rw [h2, sq_sqrt hMpos.le]
            have hlog_bd : -log (max q.1 q.2) ≤ 4 * s4⁻¹ := by
              have h1 : log (s4⁻¹) ≤ s4⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.mpr hs4_pos)
              have h2 : -log (max q.1 q.2) = 4 * log (s4⁻¹) := by
                rw [← hs4_pow, log_pow, log_inv]; ring
              linarith
            have hlog_nonpos : log (max q.1 q.2) ≤ 0 := log_nonpos hMpos.le hMle1
            rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [sqrt_nonneg (q.1 * q.2)])]
            calc -√(q.1 * q.2) * log (max q.1 q.2)
                = √(q.1 * q.2) * (-log (max q.1 q.2)) := by ring
              _ ≤ max q.1 q.2 * (4 * s4⁻¹) := mul_le_mul hsqrt hlog_bd (by linarith) hMpos.le
              _ = 4 * s4 ^ 3 := by rw [← hs4_pow]; field_simp [hs4_pos.ne']
        · have hc : Continuous fun q : ℝ × ℝ ↦ (1 / (2 * ν)) * √(q.1 * q.2) := by fun_prop
          have htend : Tendsto (fun q : ℝ × ℝ ↦ (1 / (2 * ν)) * √(q.1 * q.2))
              (𝓝[S] (0, 0)) (𝓝 0) := by
            simpa using (hc.continuousAt.continuousWithinAt (s := S) (x := (0, 0))).tendsto
          refine squeeze_zero_norm'
            (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun q hq ↦ ?_)) htend
          dsimp only [core]
          rw [ite_eq_right hν_pos.ne']
          split_ifs with hM0
          · rw [norm_zero]; positivity
          · have hMpos : 0 < max q.1 q.2 :=
              lt_of_le_of_ne (hq.1.1.trans (le_max_left _ _)) (Ne.symm hM0)
            have hrat0 : 0 ≤ (min q.1 q.2 / max q.1 q.2) ^ ν :=
              rpow_nonneg (div_nonneg (le_min hq.1.1 hq.2.1) hMpos.le) _
            have hrat1 : (min q.1 q.2 / max q.1 q.2) ^ ν ≤ 1 :=
              rpow_le_one (div_nonneg (le_min hq.1.1 hq.2.1) hMpos.le)
                ((div_le_one hMpos).mpr min_le_max) hν_pos.le
            have hpr0 : 0 ≤ (q.1 * q.2) ^ ν := rpow_nonneg (mul_nonneg hq.1.1 hq.2.1) _
            have hpr1 : (q.1 * q.2) ^ ν ≤ 1 :=
              rpow_le_one (mul_nonneg hq.1.1 hq.2.1)
                (by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]) hν_pos.le
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ (1 / (2 * ν)) * √(q.1 * q.2))]
            exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)
      · have hMpos : p ∈ {q : ℝ × ℝ | (0 : ℝ) < max q.1 q.2} :=
          lt_of_le_of_ne (hp.1.1.trans (le_max_left _ _)) (Ne.symm hp0)
        have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, max q.1 q.2 ≠ 0 :=
          eventually_of_mem
            ((isOpen_lt continuous_const (continuous_fst.max continuous_snd)).mem_nhds hMpos)
            fun _ hq ↦ hq.ne'
        refine ContinuousAt.continuousWithinAt ?_
        rcases hν.eq_or_lt with rfl | hν_pos
        · have hc : ContinuousAt (fun q : ℝ × ℝ ↦ -√(q.1 * q.2) * log (max q.1 q.2)) p :=
            ((continuous_sqrt.comp (continuous_fst.mul continuous_snd)).neg.continuousAt).mul
              (((continuous_fst.max continuous_snd).continuousAt).log hp0)
          exact hc.congr_of_eventuallyEq (hev.mono fun q hq ↦ by simp [core, hq])
        · have hc : ContinuousAt (fun q : ℝ × ℝ ↦
              (1 / (2 * ν)) * √(q.1 * q.2) *
                ((min q.1 q.2 / max q.1 q.2) ^ ν - (q.1 * q.2) ^ ν)) p :=
            (((continuous_const.mul
              (continuous_sqrt.comp (continuous_fst.mul continuous_snd))).continuousAt).mul
              ((((((continuous_fst.min continuous_snd).continuousAt).div
                ((continuous_fst.max continuous_snd).continuousAt) hp0).rpow_const
                  (Or.inr hν_pos.le)).sub
                (((continuous_fst.mul continuous_snd).rpow_const
                  fun _ ↦ Or.inr hν_pos.le).continuousAt))))
          exact hc.congr_of_eventuallyEq (hev.mono fun q hq ↦ by simp [core, hq, hν_pos.ne'])
    · simp [uncurry, besselDirichletGreenKernel_def, hν, hp.1, hp.2, core]
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by
      simp [uncurry, besselDirichletGreenKernel_def, hν]

/-- Global continuity of `Real.besselGreenKernel ν γ` on `[0, 1]²`. -/
theorem continuousOn_besselGreenKernel (ν γ : ℝ) :
    ContinuousOn (uncurry (besselGreenKernel ν γ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  by_cases hν : 0 ≤ ν
  · have hadd : ContinuousOn (fun p : ℝ × ℝ ↦
        uncurry (besselDirichletGreenKernel ν) p +
          γ * (p.1 ^ ν * √p.1) * (p.2 ^ ν * √p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (continuousOn_besselDirichletGreenKernel ν).add
        ((continuous_const.mul
          ((continuous_fst.rpow_const fun _ ↦ Or.inr hν).mul
            (continuous_sqrt.comp continuous_fst))).mul
          ((continuous_snd.rpow_const fun _ ↦ Or.inr hν).mul
            (continuous_sqrt.comp continuous_snd))).continuousOn
    exact hadd.congr fun p hp ↦ by simp [uncurry, besselGreenKernel_def, hν, hp.1, hp.2]
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by
      simp [uncurry, besselGreenKernel_def, hν]

/-- **Integral factorization of `Real.besselDirichletGreenKernel`** on `(0, 1] × (0, 1]` for
`ν ≥ 0`. -/
theorem besselDirichletGreenKernel_eq_integral {ν r s : ℝ} (hν : 0 ≤ ν)
    (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    besselDirichletGreenKernel ν r s =
      (r ^ ν * √r) * (s ^ ν * √s) * ∫ t in max r s..1, (t ^ (2 * ν + 1))⁻¹ := by
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  set M := max r s
  set m := min r s
  have hMpos : 0 < M := lt_max_of_lt_left hr.1
  have hMle1 : M ≤ 1 := max_le hr.2 hs.2
  have hmM : m * M = r * s := min_mul_max r s
  have hsqrt : √r * √s = √(r * s) := (sqrt_mul hr.1.le s).symm
  rw [besselDirichletGreenKernel_def, ite_eq_left ⟨hν, hrI, hsI⟩, ite_eq_right hMpos.ne']
  rcases hν.eq_or_lt with rfl | hν_pos
  · have hftc : (∫ t in M..1, (t ^ (2 * (0 : ℝ) + 1))⁻¹) = -log M := by
      have hd : ∀ t ∈ uIcc M 1, HasDerivAt log (t ^ (2 * (0 : ℝ) + 1))⁻¹ t := fun t ht ↦ by
        rw [uIcc_of_le hMle1] at ht
        simpa using hasDerivAt_log (hMpos.trans_le ht.1).ne'
      have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ (2 * (0 : ℝ) + 1))⁻¹) volume M 1 := by
        have heq : (fun t : ℝ ↦ (t ^ (2 * (0 : ℝ) + 1))⁻¹) = fun t ↦ t⁻¹ := by ext t; simp
        rw [heq]
        exact (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
          rw [uIcc_of_le hMle1] at ht
          exact (hMpos.trans_le ht.1).ne').intervalIntegrable
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [ite_eq_left rfl, hftc, rpow_zero, one_mul, rpow_zero, one_mul, ← hsqrt]
    dsimp only [M]; ring
  · rw [ite_eq_right hν_pos.ne']
    have hp_pos : 0 < 2 * ν := by positivity
    have hftc : (∫ t in M..1, (t ^ (2 * ν + 1))⁻¹) = (2 * ν)⁻¹ * ((M ^ (2 * ν))⁻¹ - 1) := by
      let F : ℝ → ℝ := fun t ↦ -((2 * ν)⁻¹ * t ^ (-(2 * ν)))
      have hd : ∀ t ∈ uIcc M 1, HasDerivAt F (t ^ (2 * ν + 1))⁻¹ t := fun t ht ↦ by
        rw [uIcc_of_le hMle1] at ht
        have ht_pos : 0 < t := hMpos.trans_le ht.1
        have h1 := ((hasDerivAt_rpow_const (x := t) (p := -(2 * ν))
          (Or.inl ht_pos.ne')).const_mul (2 * ν)⁻¹).neg
        refine h1.congr_deriv ?_
        have hexp : t ^ (-(2 * ν) - 1) = (t ^ (2 * ν + 1))⁻¹ := by
          rw [← rpow_neg ht_pos.le]; congr 1; ring
        rw [hexp]; field_simp [hp_pos.ne']
      have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ (2 * ν + 1))⁻¹) volume M 1 :=
        (ContinuousOn.inv₀ (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
          fun t ht ↦ by
            rw [uIcc_of_le hMle1] at ht
            exact (rpow_pos_of_pos (hMpos.trans_le ht.1) _).ne').intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      dsimp only [F]
      rw [one_rpow, rpow_neg hMpos.le]
      ring
    rw [hftc]
    have hrpow_rs : r ^ ν * s ^ ν = m ^ ν * M ^ ν := by
      rw [← mul_rpow hr.1.le hs.1.le, ← mul_rpow (le_min hr.1.le hs.1.le) hMpos.le, hmM]
    have hM2 : M ^ (2 * ν) = M ^ ν * M ^ ν := by
      rw [show 2 * ν = ν + ν by ring, rpow_add hMpos]
    have hMν_ne : M ^ ν ≠ 0 := (rpow_pos_of_pos hMpos ν).ne'
    calc (1 / (2 * ν)) * √(r * s) * ((m / M) ^ ν - (r * s) ^ ν)
        = (2 * ν)⁻¹ * √(r * s) * (m ^ ν * M ^ ν) * ((M ^ (2 * ν))⁻¹ - 1) := by
            rw [hM2, div_rpow (le_min hr.1.le hs.1.le) hMpos.le, ← hmM,
              mul_rpow (le_min hr.1.le hs.1.le) hMpos.le]
            dsimp only [m]
            field_simp [hMν_ne, hp_pos.ne']
      _ = (r ^ ν * √r) * (s ^ ν * √s) * ((2 * ν)⁻¹ * ((M ^ (2 * ν))⁻¹ - 1)) := by
            rw [← hrpow_rs, ← hsqrt]; ring

/-- **Integral factorization of `Real.besselGreenKernel`** on `(0, 1] × (0, 1]` for `ν ≥ 0`. -/
theorem besselGreenKernel_eq_integral {ν : ℝ} (hν : 0 ≤ ν) (γ : ℝ) {r s : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    besselGreenKernel ν γ r s =
      (r ^ ν * √r) * (s ^ ν * √s) * ((∫ t in max r s..1, (t ^ (2 * ν + 1))⁻¹) + γ) := by
  rw [besselGreenKernel_def, ite_eq_left ⟨hν, ⟨hr.1.le, hr.2⟩, ⟨hs.1.le, hs.2⟩⟩,
    besselDirichletGreenKernel_eq_integral hν hr hs]
  ring

/-- On `(0, 1)`, multiplying an integrable function by `s ^ ν * √s` (`ν ≥ 0`) preserves
integrability. -/
theorem integrable_rpow_mul_sqrt_mul {ν : ℝ} (hν : 0 ≤ ν) {w : ℝ → ℝ}
    (hw : Integrable w (volume.restrict (Ioo (0 : ℝ) 1))) :
    Integrable (fun s ↦ s ^ ν * √s * w s) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine hw.bdd_mul (c := 1)
    (((continuous_id.rpow_const fun _ ↦ Or.inr hν).mul continuous_sqrt).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hs.1.le ν) (sqrt_nonneg s))]
  exact (mul_le_of_le_one_left (sqrt_nonneg s) (rpow_le_one hs.1.le hs.2.le hν)).trans
    (sqrt_le_one.mpr hs.2.le)

/-- Row Fubini representation: for every `ν ≥ 0`, `w` integrable on `(0, 1)`, and `r ∈ (0, 1]`,
`∫ s in Ioo 0 1, K_{ν, γ}(r, s) * w s` factors as `(r ^ ν * √r)` times an iterated integral. -/
theorem integral_besselGreenKernel_mul_eq {ν : ℝ} (hν : 0 ≤ ν) (γ : ℝ) {w : ℝ → ℝ}
    (hw : Integrable w (volume.restrict (Ioo (0 : ℝ) 1))) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ s in Ioo (0 : ℝ) 1, besselGreenKernel ν γ r s * w s) =
      (r ^ ν * √r) *
        ((∫ t in r..1, (t ^ (2 * ν + 1))⁻¹ * ∫ s in (0 : ℝ)..t, s ^ ν * √s * w s) +
          γ * ∫ s in (0 : ℝ)..1, s ^ ν * √s * w s) := by
  set μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hsw : Integrable (fun s ↦ s ^ ν * √s * w s) μ := integrable_rpow_mul_sqrt_mul hν hw
  have hsplit : (∫ s, besselGreenKernel ν γ r s * w s ∂μ) =
      (∫ s, besselDirichletGreenKernel ν r s * w s ∂μ) +
        (r ^ ν * √r) * (γ * ∫ s in (0 : ℝ)..1, s ^ ν * √s * w s) := by
    have hint1 : Integrable (fun s ↦ besselDirichletGreenKernel ν r s * w s) μ := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (continuousOn_besselDirichletGreenKernel ν)
      refine hw.bdd_mul (c := M) ?_ ?_
      · exact (((continuousOn_besselDirichletGreenKernel ν).comp
          (continuous_const.prodMk continuous_id).continuousOn fun s (hs : s ∈ Ioo 0 1) ↦
            ⟨⟨hr.1.le, hr.2⟩, ⟨hs.1.le, hs.2.le⟩⟩).aestronglyMeasurable measurableSet_Ioo)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hM (r, s) ⟨⟨hr.1.le, hr.2⟩, ⟨hs.1.le, hs.2.le⟩⟩
    have hint2 : Integrable (fun s ↦ γ * (r ^ ν * √r) * (s ^ ν * √s * w s)) μ := hsw.const_mul _
    have hae : (fun s ↦ besselGreenKernel ν γ r s * w s) =ᵐ[μ]
        fun s ↦ besselDirichletGreenKernel ν r s * w s +
          γ * (r ^ ν * √r) * (s ^ ν * √s * w s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      show besselGreenKernel ν γ r s * w s =
        besselDirichletGreenKernel ν r s * w s + γ * (r ^ ν * √r) * (s ^ ν * √s * w s)
      rw [besselGreenKernel_def, ite_eq_left ⟨hν, ⟨hr.1.le, hr.2⟩, ⟨hs.1.le, hs.2.le⟩⟩]; ring
    rw [integral_congr_ae hae, integral_add hint1 hint2, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    ring
  rw [hsplit]
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | r ≤ p.2 ∧ p.1 ≤ p.2}
  have hEm : MeasurableSet E :=
    (isClosed_le continuous_const continuous_snd).measurableSet.inter
      (isClosed_le continuous_fst continuous_snd).measurableSet
  let H : ℝ → ℝ → ℝ := fun s t ↦
    E.indicator (fun p ↦ (r ^ ν * √r) * (p.2 ^ (2 * ν + 1))⁻¹ * (p.1 ^ ν * √p.1 * w p.1)) (s, t)
  have h2ν1 : 0 ≤ 2 * ν + 1 := by positivity
  have hH_meas : AEStronglyMeasurable (uncurry H) (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (r ^ ν * √r) * (p.2 ^ (2 * ν + 1))⁻¹)
        (μ.prod μ) := by
      rw [Measure.prod_restrict]
      refine (ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀
        (continuous_snd.rpow_const fun _ ↦ Or.inr h2ν1).continuousOn fun p hp ↦ ?_)
        ).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      exact (rpow_pos_of_pos hp.2.1 _).ne'
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ ν * √p.1 * w p.1) (μ.prod μ) :=
      hsw.aestronglyMeasurable.comp_fst
    exact (h1.mul h2).indicator hEm
  have hH_int : Integrable (uncurry H) (μ.prod μ) := by
    set C : ℝ := (r ^ ν * √r) * (r ^ (2 * ν + 1))⁻¹
    have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (rpow_nonneg hr.1.le ν) (sqrt_nonneg r))
      (inv_nonneg.mpr (rpow_nonneg hr.1.le _))
    have hdom : Integrable (fun p : ℝ × ℝ ↦ C * ‖p.1 ^ ν * √p.1 * w p.1‖) (μ.prod μ) :=
      (hsw.norm.const_mul C).comp_fst μ
    refine hdom.mono' hH_meas ?_
    have hae_prod : ∀ᵐ p ∂μ.prod μ, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae_prod] with p hp
    simp only [uncurry, H, Prod.mk.eta]
    by_cases hpE : p ∈ E
    · rw [indicator_of_mem hpE, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (rpow_nonneg hr.1.le ν) (sqrt_nonneg r)),
        abs_of_pos (inv_pos.mpr (rpow_pos_of_pos hp.2.1 _)), ← Real.norm_eq_abs]
      have hinv : (p.2 ^ (2 * ν + 1))⁻¹ ≤ (r ^ (2 * ν + 1))⁻¹ :=
        inv_anti₀ (rpow_pos_of_pos hr.1 _) (rpow_le_rpow hr.1.le hpE.1 h2ν1)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (mul_nonneg (rpow_nonneg hr.1.le ν) (sqrt_nonneg r)))
        (norm_nonneg _)
    · rw [indicator_of_notMem hpE, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
  have hfub := MeasureTheory.integral_integral_swap hH_int
  have hlhs : (∫ s, ∫ t, H s t ∂μ ∂μ) = ∫ s, besselDirichletGreenKernel ν r s * w s ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [besselDirichletGreenKernel_eq_integral hν hr ⟨hs.1, hs.2.le⟩,
      intervalIntegral.integral_of_le (max_le hr.2 hs.2.le), integral_Ioc_eq_integral_Ioo]
    have h1 : (∫ t in Ioo (0 : ℝ) 1, H s t) =
        ∫ t in Ioo (0 : ℝ) 1, (Ici (max r s)).indicator
          (fun t ↦ (r ^ ν * √r) * (s ^ ν * √s * w s) * (t ^ (2 * ν + 1))⁻¹) t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp only [H]
      by_cases hmt : max r s ≤ t
      · have hpE : (s, t) ∈ E := ⟨(le_max_left r s).trans hmt, (le_max_right r s).trans hmt⟩
        rw [indicator_of_mem hpE, indicator_of_mem hmt]; ring
      · have hpE : (s, t) ∉ E := fun h ↦ hmt (max_le h.1 h.2)
        rw [indicator_of_notMem hpE, indicator_of_notMem hmt]
    have hset : Ioo (0 : ℝ) 1 ∩ Ici (max r s) =ᵐ[volume] Ioo (max r s) 1 := by
      have hM0 : 0 < max r s := lt_max_of_lt_left hr.1
      have heq_set : Ioo (0 : ℝ) 1 ∩ Ici (max r s) = Ico (max r s) 1 := by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hM0.trans_le h1, h2⟩, h1⟩⟩
      exact heq_set ▸ Ioo_ae_eq_Ico.symm
    rw [h1, setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset,
      integral_const_mul]; ring
  have hrhs : (∫ t, ∫ s, H s t ∂μ ∂μ) =
      (r ^ ν * √r) * ∫ t in r..1, (t ^ (2 * ν + 1))⁻¹ * ∫ s in (0 : ℝ)..t, s ^ ν * √s * w s := by
    have hinner : ∀ t ∈ Ioo (0 : ℝ) 1, (∫ s, H s t ∂μ) =
        (Ici r).indicator (fun t ↦
          (r ^ ν * √r) * ((t ^ (2 * ν + 1))⁻¹ * ∫ s in (0 : ℝ)..t, s ^ ν * √s * w s)) t := by
      intro t ht
      by_cases hrt : r ≤ t
      · rw [indicator_of_mem hrt]
        have h1 : (∫ s in Ioo (0 : ℝ) 1, H s t) =
            ∫ s in Ioo (0 : ℝ) 1, (Iic t).indicator
              (fun s ↦ (r ^ ν * √r) * (t ^ (2 * ν + 1))⁻¹ * (s ^ ν * √s * w s)) s := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          dsimp only [H]
          by_cases hst : s ≤ t
          · have hpE : (s, t) ∈ E := ⟨hrt, hst⟩
            rw [indicator_of_mem hpE, indicator_of_mem hst]
          · have hpE : (s, t) ∉ E := fun h ↦ hst h.2
            rw [indicator_of_notMem hpE, indicator_of_notMem hst]
        have hset : Ioo (0 : ℝ) 1 ∩ Iic t = Ioc (0 : ℝ) t := by
          ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt ht.2⟩, h2⟩⟩
        rw [h1, setIntegral_indicator measurableSet_Iic, hset, integral_const_mul,
          ← intervalIntegral.integral_of_le ht.1.le]; ring
      · rw [indicator_of_notMem hrt]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
        dsimp only [H]
        have hpE : (s, t) ∉ E := fun h ↦ hrt h.1
        exact indicator_of_notMem hpE _
    have hset : Ioo (0 : ℝ) 1 ∩ Ici r =ᵐ[volume] Ioo r 1 := by
      have heq_set : Ioo (0 : ℝ) 1 ∩ Ici r = Ico r 1 := by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hr.1.trans_le h1, h2⟩, h1⟩⟩
      exact heq_set ▸ Ioo_ae_eq_Ico.symm
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_indicator measurableSet_Ici,
      setIntegral_congr_set hset, integral_const_mul, intervalIntegral.integral_of_le hr.2,
      integral_Ioc_eq_integral_Ioo]
  rw [← hlhs, hfub, hrhs]; ring

/-- Real-order scaled ladder integral
`∫ s in 0..t, s^(ν + 1) * J_ν(a * s) = (t^(ν + 1) / a) * J_{ν + 1}(a * t)` for `ν ≥ 0`, `a > 0`,
and `t ≥ 0`. -/
theorem integral_rpow_add_one_mul_besselJ {ν a t : ℝ} (hν : 0 ≤ ν) (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, s ^ (ν + 1) * besselJ ν (a * s)) =
      t ^ (ν + 1) / a * besselJ (ν + 1) (a * t) := by
  have hν1 : 0 < ν + 1 := by linarith
  let F : ℝ → ℝ := fun s ↦ s ^ (ν + 1) / a * besselJ (ν + 1) (a * s)
  have hF_cont : Continuous F :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hν1.le).div_const a).mul
      ((continuous_besselJ hν1.le).comp (continuous_const.mul continuous_id))
  have hg_cont : Continuous fun s : ℝ ↦ s ^ (ν + 1) * besselJ ν (a * s) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hν1.le).mul
      ((continuous_besselJ hν).comp (continuous_const.mul continuous_id))
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt F (s ^ (ν + 1) * besselJ ν (a * s)) s := fun s hs ↦ by
    have hpow := (hasDerivAt_rpow_const (x := s) (p := ν + 1) (Or.inl hs.1.ne')).div_const a
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    have hJ1 : HasDerivAt (fun u ↦ besselJ (ν + 1) (a * u))
        ((besselJ ν (a * s) - (ν + 1) / (a * s) * besselJ (ν + 1) (a * s)) * a) s :=
      (hasDerivAt_besselJ_add_one ν (mul_pos ha hs.1)).comp s hlin
    refine (hpow.fun_mul hJ1).congr_deriv ?_
    have hrp : s ^ (ν + 1 - 1) * s = s ^ (ν + 1) := by
      rw [← rpow_add_one hs.1.ne']; congr 1; ring
    field_simp [ha.ne', hs.1.ne']
    rw [mul_assoc (ν + 1) (s ^ (ν + 1 - 1)) s, hrp]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont.continuousOn hF_deriv
    (hg_cont.intervalIntegrable 0 t)]
  simp [F, zero_rpow hν1.ne']

/-- Companion real-order scaled ladder integral
`∫ t in r..1, (t ^ ν)⁻¹ * J_{ν + 1}(a * t) = ((r ^ ν)⁻¹ * J_ν(a * r) - J_ν(a)) / a` for `a > 0`
and `r ∈ (0, 1]`. -/
theorem integral_rpow_neg_mul_besselJ_add_one (ν : ℝ) {a r : ℝ} (ha : 0 < a)
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ t in r..1, (t ^ ν)⁻¹ * besselJ (ν + 1) (a * t)) =
      ((r ^ ν)⁻¹ * besselJ ν (a * r) - besselJ ν a) / a := by
  let F : ℝ → ℝ := fun t ↦ -(t ^ (-ν) * besselJ ν (a * t) / a)
  have hd : ∀ t ∈ uIcc r 1, HasDerivAt F ((t ^ ν)⁻¹ * besselJ (ν + 1) (a * t)) t := fun t ht ↦ by
    rw [uIcc_of_le hr.2] at ht
    have ht_pos : 0 < t := hr.1.trans_le ht.1
    have hpow := hasDerivAt_rpow_const (x := t) (p := -ν) (Or.inl ht_pos.ne')
    have hlin : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have hJ : HasDerivAt (fun u ↦ besselJ ν (a * u))
        ((ν / (a * t) * besselJ ν (a * t) - besselJ (ν + 1) (a * t)) * a) t :=
      (hasDerivAt_besselJ ν (mul_pos ha ht_pos)).comp t hlin
    refine (((hpow.fun_mul hJ).div_const a).fun_neg).congr_deriv ?_
    have hrp : t ^ (-ν - 1) * t = t ^ (-ν) := by
      rw [← rpow_add_one ht_pos.ne']; congr 1; ring
    rw [← rpow_neg ht_pos.le]
    field_simp [ha.ne', ht_pos.ne']
    rw [mul_assoc ν (t ^ (-ν - 1)) t, hrp]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ ν)⁻¹ * besselJ (ν + 1) (a * t)) volume r 1 := by
    refine (ContinuousOn.mul (ContinuousOn.inv₀
      (continuousOn_id.rpow_const fun t ht ↦ by
        rw [uIcc_of_le hr.2] at ht; exact Or.inl (hr.1.trans_le ht.1).ne')
      fun t ht ↦ by
        rw [uIcc_of_le hr.2] at ht; exact (rpow_pos_of_pos (hr.1.trans_le ht.1) ν).ne')
      (((contDiffOn_besselJ (ν + 1)).continuousOn).comp
        (continuous_const.mul continuous_id).continuousOn fun t ht ↦ by
          rw [uIcc_of_le hr.2] at ht; exact mul_pos ha (hr.1.trans_le ht.1))
      ).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp only [F]
  rw [one_rpow, one_mul, mul_one, rpow_neg hr.1.le]
  ring

/-- **Explicit Bessel eigenfunction identity** for `Real.besselGreenKernel`: for every `ν ≥ 0`,
`γ : ℝ`, `a > 0`, and `r ∈ (0, 1]`,
`∫ s in Ioo 0 1, K_{ν, γ}(r, s) * (√s * J_ν(a * s))` equals
`a⁻² * √r * J_ν(a * r) + (r^ν * √r) * ((γ / a) * J_{ν + 1}(a) - a⁻² * J_ν(a))`. -/
theorem integral_besselGreenKernel_mul_sqrt_mul_besselJ {ν : ℝ} (hν : 0 ≤ ν) (γ : ℝ) {a : ℝ}
    (ha : 0 < a) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ s in Ioo (0 : ℝ) 1, besselGreenKernel ν γ r s * (√s * besselJ ν (a * s))) =
      a⁻¹ ^ 2 * (√r * besselJ ν (a * r)) +
        (r ^ ν * √r) * (γ / a * besselJ (ν + 1) a - a⁻¹ ^ 2 * besselJ ν a) := by
  have hw : Integrable (fun s ↦ √s * besselJ ν (a * s))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hc : Continuous fun s : ℝ ↦ √s * besselJ ν (a * s) :=
      continuous_sqrt.mul ((continuous_besselJ hν).comp (continuous_const.mul continuous_id))
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_besselGreenKernel_mul_eq hν γ hw hr]
  have hA : ∀ t ≥ (0 : ℝ), (∫ s in (0 : ℝ)..t, s ^ ν * √s * (√s * besselJ ν (a * s))) =
      t ^ (ν + 1) / a * besselJ (ν + 1) (a * t) := fun t ht ↦ by
    rw [← integral_rpow_add_one_mul_besselJ hν ha ht]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp [zero_rpow (by linarith : ν + 1 ≠ 0)]
    · calc s ^ ν * √s * (√s * besselJ ν (a * s))
          = (s ^ ν * (√s * √s)) * besselJ ν (a * s) := by ring
        _ = s ^ (ν + 1) * besselJ ν (a * s) := by
            rw [mul_self_sqrt hs_pos.le, ← rpow_add_one hs_pos.ne']
  have hB : (∫ t in r..1,
        (t ^ (2 * ν + 1))⁻¹ * ∫ s in (0 : ℝ)..t, s ^ ν * √s * (√s * besselJ ν (a * s))) =
      a⁻¹ * ∫ t in r..1, (t ^ ν)⁻¹ * besselJ (ν + 1) (a * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hr.2] at ht
    have ht_pos : 0 < t := hr.1.trans_le ht.1
    have hsplit_pow : t ^ (2 * ν + 1) = t ^ ν * t ^ (ν + 1) := by
      rw [← rpow_add ht_pos]; congr 1; ring
    rw [hA t ht_pos.le, hsplit_pow]
    field_simp [ha.ne', (rpow_pos_of_pos ht_pos ν).ne', (rpow_pos_of_pos ht_pos (ν + 1)).ne']
  rw [hB, integral_rpow_neg_mul_besselJ_add_one ν ha hr, hA 1 zero_le_one]
  rw [one_rpow, one_div, mul_one]
  field_simp [ha.ne', (rpow_pos_of_pos hr.1 ν).ne']
  ring

/-! ### 2. Compact Self-Adjoint Integral Operator `Real.besselGreenOp` and Injectivity -/

/-- If an interval-integrable function has vanishing primitive on `[0, 1]`, it vanishes a.e. on
`(0, 1)`. -/
theorem ae_eq_zero_of_intervalIntegral_eq_zero {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, (∫ s in (0 : ℝ)..t, f s) = 0) :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), f r = 0 := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf.ae_hasDerivAt_integral] with r hr hrIoo
  have h1 : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (f r) r := by
    rw [uIcc_of_le zero_le_one] at hr
    exact hr ⟨hrIoo.1.le, hrIoo.2.le⟩ 0 ⟨le_rfl, zero_le_one⟩
  have h2 : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, f s) 0 r :=
    (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hrIoo.1 hrIoo.2) fun t ht ↦ hzero t ⟨ht.1.le, ht.2.le⟩)
  exact h1.unique h2

/-- Uniform Schur `L¹` bounds on `(0, 1)` for `Real.besselGreenKernel ν γ`. -/
theorem exists_schur_bounds_besselGreenKernel (ν γ : ℝ) :
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let K : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun r s ↦ ContinuousLinearMap.mul ℝ ℝ (besselGreenKernel ν γ r s)
    AEStronglyMeasurable (uncurry K) (μ.prod μ) ∧
      ∃ A : ℝ≥0, (∀ᵐ r ∂μ, ∫⁻ s, ‖K r s‖ₑ ∂μ ≤ A) ∧ (∀ᵐ s ∂μ, ∫⁻ r, ‖K r s‖ₑ ∂μ ≤ A) := by
  intro μ K
  have hK_cont : ContinuousOn (uncurry K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((ContinuousLinearMap.mul ℝ ℝ).continuous.comp_continuousOn
      (continuousOn_besselGreenKernel ν γ))
  have hK_meas : AEStronglyMeasurable (uncurry K) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact (hK_cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_cont
  set A : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hμ1 : μ univ = 1 := by simp [μ, Real.volume_Ioo]
  have hpt : ∀ r s : ℝ, ‖K r s‖ₑ ≤ A := fun r s ↦ by
    by_cases hp : (r, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact (ofReal_norm (K r s)).symm.trans_le
        (ENNReal.ofReal_le_ofReal ((hM (r, s) hp).trans (le_max_left M 0)))
    · simp [K, besselGreenKernel_eq_zero_of_notMem ν γ r s hp]
  refine ⟨hK_meas, A, Eventually.of_forall fun r ↦ ?_, Eventually.of_forall fun s ↦ ?_⟩
  · exact (lintegral_mono (hpt r)).trans_eq (by simp [hμ1])
  · exact (lintegral_mono fun r ↦ hpt r s).trans_eq (by simp [hμ1])

/-- The bounded Liouville Bessel Green integral operator `T_{ν, γ}` on `L²((0, 1), dr)` associated
to `Real.besselGreenKernel ν γ`. -/
def besselGreenOp (ν γ : ℝ) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  let h := exists_schur_bounds_besselGreenKernel ν γ
  TauCeti.integralOperatorLp
    (fun r s ↦ ContinuousLinearMap.mul ℝ ℝ (besselGreenKernel ν γ r s)) 2
    h.1 h.2.choose_spec.1 h.2.choose_spec.2

/-- Defining equation for `Real.besselGreenOp`. -/
theorem besselGreenOp_def (ν γ : ℝ) :
    besselGreenOp ν γ =
      let h := exists_schur_bounds_besselGreenKernel ν γ
      TauCeti.integralOperatorLp
        (fun r s ↦ ContinuousLinearMap.mul ℝ ℝ (besselGreenKernel ν γ r s)) 2
        h.1 h.2.choose_spec.1 h.2.choose_spec.2 :=
  rfl

/-- Almost-everywhere integral action of `Real.besselGreenOp ν γ` on `L²((0, 1), dr)`. -/
theorem coeFn_besselGreenOp (ν γ : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    besselGreenOp ν γ u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun r ↦ ∫ s in Ioo (0 : ℝ) 1, besselGreenKernel ν γ r s * u s :=
  TauCeti.coeFn_integralOperatorLp (𝕜 := ℝ)
    (K := fun r s ↦ ContinuousLinearMap.mul ℝ ℝ (besselGreenKernel ν γ r s)) (p := 2) u

/-- Compactness of `Real.besselGreenOp ν γ` on `L²((0, 1), dr)`. -/
theorem isCompactOperator_besselGreenOp (ν γ : ℝ) :
    IsCompactOperator (besselGreenOp ν γ) := by
  have hKc : ContinuousOn
      (uncurry fun r s ↦ ContinuousLinearMap.mul ℝ ℝ (besselGreenKernel ν γ r s))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (ContinuousLinearMap.mul ℝ ℝ).continuous.comp_continuousOn
      (continuousOn_besselGreenKernel ν γ)
  exact TauCeti.isCompactOperator_integralOperatorLp_of_continuousOn
    isCompact_Icc isCompact_Icc hKc fun r s hp ↦ by
      simp [besselGreenKernel_eq_zero_of_notMem ν γ r s hp]

/-- Symmetry (`LinearMap.IsSymmetric`) of `Real.besselGreenOp ν γ` on `L²((0, 1), dr)`. -/
theorem isSymmetric_besselGreenOp (ν γ : ℝ) :
    (besselGreenOp ν γ :
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).IsSymmetric := by
  intro u v
  dsimp only [ContinuousLinearMap.coe_coe]
  set h := exists_schur_bounds_besselGreenKernel ν γ
  rw [real_inner_comm (besselGreenOp ν γ v) u, besselGreenOp,
    TauCeti.inner_integralOperatorLp (𝕜 := ℝ) h.1 h.2.choose_spec.1 h.2.choose_spec.2 u v,
    TauCeti.inner_integralOperatorLp (𝕜 := ℝ) h.1 h.2.choose_spec.1 h.2.choose_spec.2 v u,
    ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [Prod.fst_swap, Prod.snd_swap, ContinuousLinearMap.mul_apply', RCLike.inner_apply,
    conj_trivial, besselGreenKernel_symm ν γ p.2 p.1]
  ring

/-- AM-GM / Cauchy–Schwarz growth bound `∫ s in 0..t, s ^ ν * √s * |w s| ≤ C * t ^ (ν + 1)`
on `[0, 1]` for every `ν ≥ 0` and `w ∈ L²((0, 1), dr)`. -/
theorem intervalIntegral_rpow_mul_sqrt_mul_abs_le {ν : ℝ} (hν : 0 ≤ ν)
    (w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, s ^ ν * √s * |w s|) ≤ C * t ^ (ν + 1) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hw_mem : MemLp w 2 μ := Lp.memLp w
  have hw2 : Integrable (fun s ↦ (w s) ^ 2) μ := hw_mem.integrable_sq
  have hw_abs : Integrable (fun s ↦ |w s|) μ := (hw_mem.integrable one_le_two).abs
  let C : ℝ := (1 + ∫ s, (w s) ^ 2 ∂μ) / 2
  have hint_nonneg : 0 ≤ ∫ s, (w s) ^ 2 ∂μ := integral_nonneg fun s ↦ sq_nonneg (w s)
  have hC0 : 0 ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [zero_rpow (by linarith : ν + 1 ≠ 0)]
  have hst_pt : ∀ s ∈ Ioo (0 : ℝ) t,
      s ^ ν * √s * |w s| ≤ (t ^ ν + t ^ (ν + 1) * (w s) ^ 2) / 2 := fun s hs ↦ by
    set q := t ^ ((ν + 1) / 2)
    have hq_pos : 0 < q := rpow_pos_of_pos ht_pos _
    have hq_sq : q ^ 2 = t ^ (ν + 1) := by
      dsimp only [q]
      rw [sq, ← rpow_add ht_pos]; congr 1; ring
    set u := s ^ ν * √s / q
    set v := q * |w s|
    have huv : u * v = s ^ ν * √s * |w s| := by
      dsimp only [u, v]; field_simp [hq_pos.ne']
    have hu_sq : u ^ 2 ≤ t ^ ν := by
      have hsq_s : (s ^ ν * √s) ^ 2 = s ^ (2 * ν + 1) := by
        rw [mul_pow, sq_sqrt hs.1.le, sq, ← rpow_add hs.1, ← rpow_add_one hs.1.ne']
        congr 1; ring
      rw [div_pow, hsq_s, hq_sq, div_le_iff₀ (rpow_pos_of_pos ht_pos _),
        ← rpow_add ht_pos, show ν + (ν + 1) = 2 * ν + 1 by ring]
      exact rpow_le_rpow hs.1.le hs.2.le (by positivity)
    have hv_sq : v ^ 2 = t ^ (ν + 1) * (w s) ^ 2 := by
      dsimp only [v]; rw [mul_pow, hq_sq, sq_abs]
    have hamgm : 2 * u * v ≤ u ^ 2 + v ^ 2 := two_mul_le_add_sq u v
    linarith [show 2 * u * v = 2 * (u * v) by ring]
  have hint_lhs : IntegrableOn (fun x ↦ x ^ ν * √x * |w x|) (Ioo (0 : ℝ) t) volume :=
    IntegrableOn.mono_set (integrable_rpow_mul_sqrt_mul hν hw_abs) (Ioo_subset_Ioo_right ht.2)
  have hint_w2 : IntegrableOn (fun x ↦ (w x) ^ 2) (Ioo (0 : ℝ) t) volume :=
    IntegrableOn.mono_set hw2 (Ioo_subset_Ioo_right ht.2)
  have hint_rhs : IntegrableOn (fun x ↦ (t ^ ν + t ^ (ν + 1) * (w x) ^ 2) / 2)
      (Ioo (0 : ℝ) t) volume :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add (hint_w2.const_mul _)).div_const 2
  rw [intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo hst_pt).trans ?_
  rw [integral_div, integral_add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (hint_w2.const_mul _), setIntegral_const, Real.volume_real_Ioo_of_le ht_pos.le, sub_zero,
    smul_eq_mul, mul_comm t (t ^ ν), ← rpow_add_one ht_pos.ne', integral_const_mul]
  have hmono : (∫ x in Ioo (0 : ℝ) t, (w x) ^ 2) ≤ ∫ s, (w s) ^ 2 ∂μ :=
    setIntegral_mono_set hw2 (Eventually.of_forall fun s ↦ sq_nonneg (w s))
      (Eventually.of_forall (Ioo_subset_Ioo_right ht.2))
  dsimp only [C]; nlinarith [rpow_pos_of_pos ht_pos (ν + 1)]

/-- Injectivity `ker (besselGreenOp ν γ) = ⊥` on `L²((0, 1), dr)` for every `ν ≥ 0` and `γ : ℝ`. -/
theorem ker_besselGreenOp_eq_bot {ν : ℝ} (hν : 0 ≤ ν) (γ : ℝ) :
    LinearMap.ker (besselGreenOp ν γ :
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
  have hw_int : Integrable w (volume.restrict (Ioo (0 : ℝ) 1)) := (Lp.memLp w).integrable one_le_two
  have hsw_int : IntervalIntegrable (fun s ↦ s ^ ν * √s * w s) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact integrable_rpow_mul_sqrt_mul hν hw_int
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, s ^ ν * √s * w s
  have hA_cont : ContinuousOn A (Icc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one] using
      (intervalIntegral.continuousOn_primitive_interval' hsw_int left_mem_uIcc)
  let g : ℝ → ℝ := fun t ↦ (t ^ (2 * ν + 1))⁻¹ * A t
  have hg_cont : ContinuousOn g (Ioc (0 : ℝ) 1) :=
    (ContinuousOn.inv₀ (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity))
      fun t (ht : t ∈ Ioc 0 1) ↦ (rpow_pos_of_pos ht.1 _).ne').mul
      (hA_cont.mono Ioc_subset_Icc_self)
  let U : ℝ → ℝ := fun r ↦ (∫ t in r..1, g t) + γ * A 1
  have hU_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt U (-g r) r := fun r hr ↦ by
    have hint : IntervalIntegrable g volume r 1 :=
      (hg_cont.mono (fun t ht ↦ by
        rw [uIcc_of_le hr.2.le] at ht; exact ⟨hr.1.trans_le ht.1, ht.2⟩)).intervalIntegrable
    have hc : ContinuousAt g r := (hg_cont.mono Ioo_subset_Ioc_self).continuousAt
      (Ioo_mem_nhds hr.1 hr.2)
    have hm : StronglyMeasurableAtFilter g (𝓝 r) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Ioc_self) r hr
    exact (intervalIntegral.integral_hasDerivAt_left hint hm hc).add_const (γ * A 1)
  have hU_ae0 : U =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [coeFn_besselGreenOp ν γ w,
      hw ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      ae_restrict_mem measurableSet_Ioo] with r hr1 hr0 hrm
    have hrow : (r ^ ν * √r) * U r = 0 := by
      rw [← integral_besselGreenKernel_mul_eq hν γ hw_int ⟨hrm.1, hrm.2.le⟩]
      exact hr1.symm.trans hr0
    exact (mul_eq_zero.mp hrow).resolve_left
      (mul_pos (rpow_pos_of_pos hrm.1 ν) (sqrt_pos.mpr hrm.1)).ne'
  have hU_cont : ContinuousOn U (Ioo (0 : ℝ) 1) := fun r hr ↦
    (hU_deriv r hr).continuousAt.continuousWithinAt
  have hU_eq0 : EqOn U (fun _ ↦ 0) (Ioo (0 : ℝ) 1) :=
    Measure.eqOn_Ioo_of_ae_eq (μ := volume) hU_ae0 hU_cont continuousOn_const
  have hA_Ioo0 : ∀ r ∈ Ioo (0 : ℝ) 1, A r = 0 := fun r hr ↦ by
    have hd0 : HasDerivAt U 0 r := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ hU_eq0 hs)
    have hg0 : g r = 0 := neg_eq_zero.mp ((hU_deriv r hr).unique hd0)
    exact (mul_eq_zero.mp hg0).resolve_left (inv_ne_zero (rpow_pos_of_pos hr.1 _).ne')
  have hA_Icc0 : ∀ t ∈ Icc (0 : ℝ) 1, A t = 0 := by
    have hA_ae : A =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hA_Ioo0 t ht
    exact Measure.eqOn_Icc_of_ae_eq (μ := volume) zero_ne_one hA_ae hA_cont continuousOn_const
  have hsw_ae0 := ae_eq_zero_of_intervalIntegral_eq_zero hsw_int hA_Icc0
  refine Lp.ext ?_
  filter_upwards [hsw_ae0, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
    ae_restrict_mem measurableSet_Ioo] with r hr0 hz hrm
  rw [hz, Pi.zero_apply]
  exact (mul_eq_zero.mp hr0).resolve_left
    (mul_pos (rpow_pos_of_pos hrm.1 ν) (sqrt_pos.mpr hrm.1)).ne'

end Real

end
