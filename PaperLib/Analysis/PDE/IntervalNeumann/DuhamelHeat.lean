/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IntervalNeumann.ReflectionHeat
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder

/-!
# Inhomogeneous 1D Neumann Duhamel Potential, `C^{2,1}` Bootstrap, and Mild Fixed Points

Develops the inhomogeneous one-dimensional Neumann Duhamel potential and mild Duhamel operator
`PDE.mildStep` on `[0, L]` (`0 < L`), global mild fixed-point solvability for finite-component
bounded Lipschitz reaction-diffusion systems, and the parabolic `C^{2,1}` bootstrap with uniform
`t ≥ a` (`t ≥ 1`) spatial derivative and temporal Hölder estimates:

* `PDE.mildStep`, `PDE.mildStep_eq_add_duhamel`, `PDE.mildStep_eq_add_duhamel_clamped`
* `PDE.neumannDuhamelPotential`, `PDE.mildStep_extendEvenPeriodic_eq`,
  `PDE.abs_neumannDuhamelPotential_le`
* `PDE.mild_system_global`, `PDE.mild_global_of_clamped`
* `PDE.mild_spatial_lipschitz`, `PDE.mild_c21_window`, `PDE.mild_component_c21_uniform`

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction Convolution Interval NNReal

/-! ### Section 1: Inhomogeneous 1D Neumann Duhamel Potential and Mild Duhamel Operator -/

section MildDuhamel

/-- Whole-space mild Duhamel operator with diffusivity `d` for initial datum `u₀` and forcing
`f`. -/
def mildStep (d : ℝ) (u₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  TauCeti.heatCauchyPotential u₀ (d * t) x +
    ∫ s in (0 : ℝ)..t, TauCeti.heatCauchyPotential (f s) (d * (t - s)) x

theorem mildStep_def (d : ℝ) (u₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    mildStep d u₀ f t x = TauCeti.heatCauchyPotential u₀ (d * t) x +
      ∫ s in (0 : ℝ)..t, TauCeti.heatCauchyPotential (f s) (d * (t - s)) x := by rfl

@[simp]
theorem mildStep_zero (d : ℝ) (u₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    mildStep d u₀ f 0 x = u₀ x := by simp [mildStep]

/-- Rescales `mildStep` to express the inhomogeneous integral as `TauCeti.heatDuhamelPotential`
at rescaled time `d * t` (`0 < d`, `0 ≤ t`). -/
theorem mildStep_eq_add_duhamel {d : ℝ} (hd : 0 < d) (u₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    mildStep d u₀ f t x = TauCeti.heatCauchyPotential u₀ (d * t) x +
      TauCeti.heatDuhamelPotential (fun τ y ↦ d⁻¹ * f (τ / d) y) (d * t) x := by
  rw [mildStep]; congr 1
  rw [TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential (mul_nonneg hd.le ht)]
  have heq : (fun τ ↦ TauCeti.heatCauchyPotential (fun y ↦ d⁻¹ * f (τ / d) y) (d * t - τ) x) =
      fun τ ↦ d⁻¹ * TauCeti.heatCauchyPotential (f (τ / d)) (d * t - τ) x := funext fun τ ↦ by
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.heatCauchyPotential_smul d⁻¹ (f (τ / d)) (d * t - τ) x
  rw [heq, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun τ ↦ TauCeti.heatCauchyPotential (f (τ / d)) (d * t - τ) x) (a := 0) (b := t) hd.ne'
  simp only [mul_zero, smul_eq_mul] at hcomp; rw [← hcomp]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [mul_div_cancel_left₀ s hd.ne', mul_sub]

/-- Time-clamped representation of `mildStep` on `[T₀, T₀ + T_max / d]` via
`TauCeti.heatDuhamelPotential`. -/
theorem mildStep_eq_add_duhamel_clamped {d T₀ T_max t : ℝ} (hd : 0 < d) (ht₀ : T₀ ≤ t)
    (ht : d * (t - T₀) ≤ T_max) (u₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    mildStep d u₀ (fun s y ↦ f y (T₀ + s)) (t - T₀) x =
      TauCeti.heatCauchyPotential u₀ (d * (t - T₀)) x +
      TauCeti.heatDuhamelPotential
        (fun τ y ↦ d⁻¹ * f y (T₀ + max 0 (min T_max τ) / d)) (d * (t - T₀)) x := by
  rw [mildStep_eq_add_duhamel hd _ _ (sub_nonneg.mpr ht₀) x]; congr 1
  rw [TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
  rw [uIoc_of_le (mul_nonneg hd.le (sub_nonneg.mpr ht₀))] at hr
  have hcl : max 0 (min T_max r) = r := by simp [min_eq_right (hr.2.trans ht), max_eq_right hr.1.le]
  have hs : (fun y ↦ d⁻¹ * f y (T₀ + r / d)) =
      fun y ↦ d⁻¹ * f y (T₀ + max 0 (min T_max r) / d) := funext fun _ ↦ by rw [hcl]
  rw [hs]

/-- Inhomogeneous one-dimensional Neumann Duhamel potential on `[0, L]` with diffusivity `d`,
defined by integrating the reflected Cauchy heat potential of `f s` over `[0, t]`. -/
def neumannDuhamelPotential (L d : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, TauCeti.heatCauchyPotential (extendEvenPeriodic L (f s)) (d * (t - s)) x

theorem neumannDuhamelPotential_def (L d : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    neumannDuhamelPotential L d f t x =
      ∫ s in (0 : ℝ)..t,
        TauCeti.heatCauchyPotential (extendEvenPeriodic L (f s)) (d * (t - s)) x := by rfl

@[simp]
theorem neumannDuhamelPotential_zero (L d : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) :
    neumannDuhamelPotential L d f 0 x = 0 := by simp [neumannDuhamelPotential]

@[simp]
theorem neumannDuhamelPotential_neg (L d : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    neumannDuhamelPotential L d f t (-x) = neumannDuhamelPotential L d f t x := by
  exact intervalIntegral.integral_congr fun s _ ↦
    heatCauchyPotential_even (extendEvenPeriodic_neg L (f s)) _ x

/-- The inhomogeneous Neumann Duhamel potential is `2 L`-periodic in `x`. -/
theorem neumannDuhamelPotential_add_two_mul (L d : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    neumannDuhamelPotential L d f t (x + 2 * L) = neumannDuhamelPotential L d f t x := by
  exact intervalIntegral.integral_congr fun s _ ↦
    heatCauchyPotential_add_period (2 * L) (extendEvenPeriodic_add_two_mul L (f s)) _ x

/-- The inhomogeneous Neumann Duhamel potential is symmetric across `x = L`. -/
theorem neumannDuhamelPotential_two_mul_sub (L d : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    neumannDuhamelPotential L d f t (2 * L - x) = neumannDuhamelPotential L d f t x := by
  rw [show 2 * L - x = -x + 2 * L by ring, neumannDuhamelPotential_add_two_mul,
    neumannDuhamelPotential_neg]

/-- Decomposition of `mildStep` on reflected data into `neumannHeatSemigroup` plus
`neumannDuhamelPotential`. -/
theorem mildStep_extendEvenPeriodic_eq (L d : ℝ) (u₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    mildStep d (extendEvenPeriodic L u₀) (fun s ↦ extendEvenPeriodic L (f s)) t x =
      neumannHeatSemigroup L d u₀ t x + neumannDuhamelPotential L d f t x := by
  rw [mildStep_def, neumannHeatSemigroup_def, neumannDuhamelPotential_def]

/-- Uniform supremum bound `|neumannDuhamelPotential L d f t x| ≤ t * M_f` (`0 < L`, `0 ≤ t`). -/
theorem abs_neumannDuhamelPotential_le {L d M_f t : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    {f : ℝ → ℝ → ℝ} (hf_bd : ∀ s ∈ Icc 0 t, ∀ y ∈ Icc 0 L, |f s y| ≤ M_f) (x : ℝ) :
    |neumannDuhamelPotential L d f t x| ≤ t * M_f := by
  rw [neumannDuhamelPotential_def, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le ht (g := fun _ ↦ M_f)
    (ae_of_all _ fun s hs ↦ TauCeti.norm_heatCauchyPotential_le
      (fun y ↦ by simpa [Real.norm_eq_abs] using
        abs_extendEvenPeriodic_le hL (hf_bd s ⟨hs.1.le, hs.2⟩) y) _ x)
    intervalIntegrable_const).trans_eq (by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])

private lemma intervalIntegrable_heatCauchyPotential {d M_f t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ → ℝ}
    (hf_c : Continuous (Function.uncurry f)) (hf_bd : ∀ s ∈ Icc 0 t, ∀ y, |f s y| ≤ M_f)
    (x : ℝ) :
    IntervalIntegrable (fun s ↦ TauCeti.heatCauchyPotential (f s) (d * (t - s)) x) volume 0 t := by
  let cl : ℝ → ℝ := fun s ↦ max 0 (min t s)
  let fc : ℝ → ℝ → ℝ := fun s y ↦ f (cl s) y
  have hfc : Continuous (Function.uncurry fc) :=
    hf_c.comp ((continuous_const.max (continuous_const.min continuous_id)).prodMap continuous_id)
  have hP := (heatCauchyPotential_continuous_param hfc
    (fun s y ↦ hf_bd (cl s) ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩ y) d).comp
    (continuous_id.prodMk ((continuous_const.sub continuous_id).prodMk continuous_const) :
      Continuous fun s : ℝ ↦ (s, t - s, x))
  exact (hP.intervalIntegrable 0 t).congr fun s hs ↦ by
    rw [uIoc_of_le ht] at hs; simp [fc, cl, min_eq_right hs.2, max_eq_right hs.1.le]

private lemma continuousOn_mildStep {d δ M₀ M_f : ℝ} (hδ : 0 ≤ δ) {u₀ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (hu₀ : Continuous u₀) (hM₀ : ∀ y, |u₀ y| ≤ M₀)
    (hf : Continuous (Function.uncurry f)) (hM_f : ∀ s ∈ Icc 0 δ, ∀ y, |f s y| ≤ M_f) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mildStep d u₀ f p.2 p.1) (Set.univ ×ˢ Icc 0 δ) := by
  let cl : ℝ → ℝ := fun s ↦ max 0 (min δ s)
  have hcl_eq : ∀ {s}, s ∈ Icc 0 δ → cl s = s := fun hs ↦ by
    simp [cl, min_eq_right hs.2, max_eq_right hs.1]
  have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  let fc : ℝ → ℝ → ℝ := fun s y ↦ f (cl s) y
  have hfc_bd : ∀ s y, |fc s y| ≤ M_f := fun s y ↦
    hM_f (cl s) ⟨le_max_left _ _, max_le hδ (min_le_left _ _)⟩ y
  have hP_c := heatCauchyPotential_continuous_param (f := fc)
    (hf.comp (hcl_c.prodMap continuous_id)) hfc_bd d
  have hC_c : Continuous fun p : ℝ × ℝ ↦ TauCeti.heatCauchyPotential u₀ (d * p.2) p.1 :=
    (TauCeti.continuous_heatCauchyPotential hu₀
      (fun y ↦ by simpa [Real.norm_eq_abs] using hM₀ y)).comp
      ((continuous_const.mul continuous_snd).prodMk continuous_fst)
  let G : ℝ × ℝ → ℝ → ℝ := fun p s ↦
    (Iic (cl p.2)).indicator (fun r ↦ TauCeti.heatCauchyPotential (fc r) (d * (cl p.2 - r)) p.1) s
  have hG_c : Continuous fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..δ, G p s := by
    rw [continuous_iff_continuousAt]; intro p₀
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M_f)
      (Eventually.of_forall fun p ↦ ((hP_c.comp (continuous_id.prodMk
        ((hcl_c.comp continuous_const |>.sub continuous_id).prodMk
          continuous_const))).stronglyMeasurable.indicator measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun s _ ↦ (norm_indicator_le_norm_self _ _).trans
        (by
          have hbd : ∀ y, ‖fc s y‖ ≤ M_f := fun y ↦ by
            simpa [Real.norm_eq_abs] using hfc_bd s y
          simpa [Real.norm_eq_abs] using
            TauCeti.norm_heatCauchyPotential_le (g := fc s) hbd (d * (cl p.2 - s)) p.1))
      intervalIntegrable_const ?_
    filter_upwards [Measure.ae_ne volume (cl p₀.2)] with s hs _
    rcases hs.lt_or_gt with hlt | hlt
    · exact ((hP_c.comp (continuous_const.prodMk (((hcl_c.comp continuous_snd).sub
        continuous_const).prodMk continuous_fst))).continuousAt).congr
        (((hcl_c.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hlt)).mono fun p hp ↦
          (indicator_of_mem (mem_Iic.mpr hp.le)
            (fun r ↦ TauCeti.heatCauchyPotential (fc r) (d * (cl p.2 - r)) p.1)).symm)
    · exact (continuousAt_const (x := p₀) (y := (0 : ℝ)) :
        ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p₀).congr
        (((hcl_c.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hlt)).mono fun p hp ↦
          (indicator_of_notMem (notMem_Iic.mpr hp)
            (fun r ↦ TauCeti.heatCauchyPotential (fc r) (d * (cl p.2 - r)) p.1)).symm)
  refine (hC_c.add hG_c).continuousOn.congr fun p hp ↦ ?_
  have ht := hp.2; dsimp only [Pi.add_apply, mildStep]
  have h1 : ∫ s in (0 : ℝ)..δ, G p s =
      ∫ s in (0 : ℝ)..p.2, TauCeti.heatCauchyPotential (fc s) (d * (p.2 - s)) p.1 := by
    rw [intervalIntegral.integral_of_le hδ, intervalIntegral.integral_of_le ht.1]
    simp only [G, hcl_eq ht]
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr ht.2]
  rw [h1]; refine congrArg (TauCeti.heatCauchyPotential u₀ (d * p.2) p.1 + ·)
    (intervalIntegral.integral_congr fun s hs ↦ ?_)
  rw [uIcc_of_le ht.1] at hs; simp [fc, hcl_eq ⟨hs.1, hs.2.trans ht.2⟩]

private lemma abs_mildStep_le {d M₀ M_f t : ℝ} (ht : 0 ≤ t) {u₀ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hu_bd : ∀ y, |u₀ y| ≤ M₀) (hf_bd : ∀ s ∈ Icc 0 t, ∀ y, |f s y| ≤ M_f) (x : ℝ) :
    |mildStep d u₀ f t x| ≤ M₀ + t * M_f := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le (g := u₀)
      (fun y ↦ by simpa [Real.norm_eq_abs] using hu_bd y) (d * t) x
  · rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le ht (g := fun _ ↦ M_f)
      (ae_of_all _ fun s hs ↦ TauCeti.norm_heatCauchyPotential_le (g := f s)
        (fun y ↦ by simpa [Real.norm_eq_abs] using hf_bd s ⟨hs.1.le, hs.2⟩ y) _ x)
      intervalIntegrable_const).trans_eq (by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])

private lemma mildStep_sub_le {d M_f D t : ℝ} (ht : 0 ≤ t) {u₀ : ℝ → ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁_c : Continuous (Function.uncurry f₁)) (hf₂_c : Continuous (Function.uncurry f₂))
    (hf₁_bd : ∀ s ∈ Icc 0 t, ∀ y, |f₁ s y| ≤ M_f) (hf₂_bd : ∀ s ∈ Icc 0 t, ∀ y, |f₂ s y| ≤ M_f)
    (hdiff : ∀ s ∈ Icc 0 t, ∀ y, |f₁ s y - f₂ s y| ≤ D) (x : ℝ) :
    |mildStep d u₀ f₁ t x - mildStep d u₀ f₂ t x| ≤ t * D := by
  dsimp only [mildStep]; rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (intervalIntegrable_heatCauchyPotential ht hf₁_c hf₁_bd x)
    (intervalIntegrable_heatCauchyPotential ht hf₂_c hf₂_bd x), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (g := fun _ ↦ D)
    (ae_of_all _ fun s hs ↦ ?_) intervalIntegrable_const).trans_eq
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
  have hsI : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
  have hneg := TauCeti.heatCauchyPotential_smul (-1 : ℝ) (f₂ s) (d * (t - s)) x
  rw [show ((-1 : ℝ) • f₂ s) = fun y ↦ -f₂ s y from funext fun _ ↦ by simp] at hneg
  have hadd := TauCeti.heatCauchyPotential_add (g₁ := f₁ s) (g₂ := fun y ↦ -f₂ s y)
    (hf₁_c.comp (continuous_const.prodMk continuous_id))
    (fun y ↦ by simpa [Real.norm_eq_abs] using hf₁_bd s hsI y)
    (hf₂_c.comp (continuous_const.prodMk continuous_id)).neg
    (fun y ↦ by simpa [Real.norm_eq_abs] using hf₂_bd s hsI y) (d * (t - s)) x
  rw [show f₁ s + (fun y ↦ -f₂ s y) = fun y ↦ f₁ s y - f₂ s y from
      funext fun _ ↦ (sub_eq_add_neg _ _).symm, hneg, neg_one_smul, ← sub_eq_add_neg] at hadd
  rw [← hadd]; exact TauCeti.norm_heatCauchyPotential_le
    (fun y ↦ by simpa [Real.norm_eq_abs] using hdiff s hsI y) _ x

private lemma mildStep_even_periodic {d L : ℝ} {u₀ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hu₀_even : ∀ x, u₀ (-x) = u₀ x) (hu₀_per : ∀ x, u₀ (x + 2 * L) = u₀ x)
    (hf_even : ∀ s x, f s (-x) = f s x) (hf_per : ∀ s x, f s (x + 2 * L) = f s x) (t : ℝ) :
    (∀ x, mildStep d u₀ f t (-x) = mildStep d u₀ f t x) ∧
    (∀ x, mildStep d u₀ f t (x + 2 * L) = mildStep d u₀ f t x) :=
  ⟨fun x ↦ by simp only [mildStep, heatCauchyPotential_even hu₀_even]
              exact congrArg (_ + ·) (intervalIntegral.integral_congr fun s _ ↦
                heatCauchyPotential_even (hf_even s) _ x),
   fun x ↦ by simp only [mildStep, heatCauchyPotential_add_period (2 * L) hu₀_per]
              exact congrArg (_ + ·) (intervalIntegral.integral_congr fun s _ ↦
                heatCauchyPotential_add_period (2 * L) (hf_per s) _ x)⟩

private lemma mildStep_split {d M₀ M_f t₁ t₂ : ℝ} (hd : 0 < d) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    {u₀ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} (hu₀ : Continuous u₀) (hM₀ : ∀ y, |u₀ y| ≤ M₀)
    (hf : Continuous (Function.uncurry f)) (hM_f : ∀ s ∈ Icc 0 t₂, ∀ y, |f s y| ≤ M_f) (x : ℝ) :
    mildStep d u₀ f t₂ x =
      mildStep d (fun y ↦ mildStep d u₀ f t₁ y) (fun s y ↦ f (t₁ + s) y) (t₂ - t₁) x := by
  rcases ht₁₂.eq_or_lt with rfl | ht₁₂_lt; · simp [mildStep_zero]
  rcases ht₁.eq_or_lt with rfl | ht₁_lt; · simp [mildStep_zero]
  let cl₂ : ℝ → ℝ := fun s ↦ max 0 (min t₂ s)
  let fc₂ : ℝ → ℝ → ℝ := fun s y ↦ f (cl₂ s) y
  have hP_cont := heatCauchyPotential_continuous_param (f := fc₂)
    (hf.comp ((continuous_const.max (continuous_const.min continuous_id)).prodMap continuous_id))
    (fun s y ↦ hM_f (cl₂ s) ⟨le_max_left _ _, max_le (ht₁.trans ht₁₂) (min_le_left _ _)⟩ y) d
  have hint_all := intervalIntegrable_heatCauchyPotential (d := d) (ht₁.trans ht₁₂) hf hM_f x
  have hτ : 0 < d * (t₂ - t₁) := mul_pos hd (sub_pos.mpr ht₁₂_lt)
  have hδ : 0 < d * t₁ := mul_pos hd ht₁_lt
  have hFubini : TauCeti.heatCauchyPotential
      (fun y ↦ ∫ s in (0 : ℝ)..t₁, TauCeti.heatCauchyPotential (f s) (d * (t₁ - s)) y)
      (d * (t₂ - t₁)) x =
      ∫ s in (0 : ℝ)..t₁, TauCeti.heatCauchyPotential (f s) (d * (t₂ - s)) x := by
    rw [TauCeti.heatCauchyPotential_eq_convolution _ hτ x,
      heatKernel_convolution_eq_integral_sub_1d]
    simp_rw [intervalIntegral.integral_of_le ht₁, integral_Ioc_eq_integral_Ioo]
    let G : ℝ × ℝ → ℝ := fun p ↦ TauCeti.heatKernel (d * (t₂ - t₁)) (x - p.1) *
      TauCeti.heatCauchyPotential (f p.2) (d * (t₁ - p.2)) p.1
    have hG_asm : AEStronglyMeasurable G (volume.prod (volume.restrict (Ioo 0 t₁))) :=
      ((TauCeti.contDiff_heatKernel (k := 0) (d * (t₂ - t₁))).continuous.comp
        (continuous_const.sub continuous_fst)).stronglyMeasurable.aestronglyMeasurable.mul
        ((hP_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          (p.2, t₁ - p.2, p.1))).aestronglyMeasurable.congr (by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae
            (ae_restrict_mem measurableSet_Ioo)] with p hp
          simp [fc₂, cl₂, min_eq_right (hp.2.le.trans ht₁₂), max_eq_right hp.1.le]))
    have hbd : ∀ y : ℝ, ∀ s ∈ Ioo 0 t₁,
        ‖G (y, s)‖ ≤ TauCeti.heatKernel (d * (t₂ - t₁)) (x - y) * M_f := fun y s hs ↦ by
      simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hτ (x - y))]
      have hfs : ∀ z, ‖f s z‖ ≤ M_f := fun z ↦ by
        simpa [Real.norm_eq_abs] using hM_f s ⟨hs.1.le, hs.2.le.trans ht₁₂⟩ z
      have hcp : |TauCeti.heatCauchyPotential (f s) (d * (t₁ - s)) y| ≤ M_f := by
        simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le hfs (d * (t₁ - s)) y
      exact mul_le_mul_of_nonneg_left hcp (TauCeti.heatKernel_pos hτ (x - y)).le
    have hG_y : ∀ y : ℝ, AEStronglyMeasurable (fun s ↦ G (y, s)) (volume.restrict (Ioo 0 t₁)) :=
      fun y ↦ ((continuous_const : Continuous fun _ : ℝ ↦
        TauCeti.heatKernel (d * (t₂ - t₁)) (x - y)).mul
          (hP_cont.comp (by fun_prop : Continuous fun s : ℝ ↦
            (s, t₁ - s, y)))).aestronglyMeasurable.congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            simp [G, fc₂, cl₂, min_eq_right (hs.2.le.trans ht₁₂), max_eq_right hs.1.le])
    have hG_int : Integrable G (volume.prod (volume.restrict (Ioo 0 t₁))) := by
      rw [integrable_prod_iff hG_asm]
      refine ⟨ae_of_all _ fun y ↦ (integrableOn_const measure_Ioo_lt_top.ne).mono' (hG_y y)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hbd y s hs),
        (((TauCeti.integrable_heatKernel hτ).comp_sub_left x).mul_const (M_f * t₁)).mono'
          (hG_asm.norm.integral_prod_right' (ν := volume.restrict (Ioo 0 t₁)))
          (ae_of_all _ fun y ↦ ?_)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (setIntegral_mono_on ((integrableOn_const measure_Ioo_lt_top.ne).mono' (hG_y y)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hbd y s hs)).norm
        (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
        (fun s hs ↦ hbd y s hs)).trans_eq
        (by rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal ht₁, smul_eq_mul]; ring)
    rw [show (∫ y : ℝ, TauCeti.heatKernel (d * (t₂ - t₁)) (x - y) *
        ∫ s in Ioo 0 t₁, TauCeti.heatCauchyPotential (f s) (d * (t₁ - s)) y) =
      ∫ y : ℝ, ∫ s in Ioo 0 t₁, G (y, s) from
      integral_congr_ae (ae_of_all _ fun _ ↦ (integral_const_mul _ _).symm),
      integral_integral_swap hG_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsem := heatCauchyPotential_add_time (hf.comp (continuous_const.prodMk
      continuous_id)).stronglyMeasurable (hM_f s ⟨hs.1.le, hs.2.le.trans ht₁₂⟩)
      (mul_pos hd (sub_pos.mpr hs.2)) hτ x
    rw [TauCeti.heatCauchyPotential_eq_convolution _ hτ x,
      heatKernel_convolution_eq_integral_sub_1d] at hsem
    rwa [show d * (t₁ - s) + d * (t₂ - t₁) = d * (t₂ - s) by ring] at hsem
  have h1_c : Continuous (TauCeti.heatCauchyPotential u₀ (d * t₁)) :=
    (TauCeti.continuous_heatCauchyPotential hu₀
      (fun y ↦ by simpa [Real.norm_eq_abs] using hM₀ y)).comp
      (continuous_const.prodMk continuous_id)
  have h2_c : Continuous
      (fun y ↦ ∫ s in (0 : ℝ)..t₁, TauCeti.heatCauchyPotential (f s) (d * (t₁ - s)) y) := by
    rw [show (fun y ↦ ∫ s in (0 : ℝ)..t₁, TauCeti.heatCauchyPotential (f s) (d * (t₁ - s)) y) =
        fun y ↦ mildStep d u₀ f t₁ y - TauCeti.heatCauchyPotential u₀ (d * t₁) y from
      funext fun _ ↦ by dsimp [mildStep]; ring]
    exact ((continuousOn_mildStep (d := d) ht₁ hu₀ hM₀ hf
      (fun s hs y ↦ hM_f s ⟨hs.1, hs.2.trans ht₁₂⟩ y)).comp_continuous
      (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, ht₁, le_rfl⟩).sub h1_c
  have hadd_cauchy := TauCeti.heatCauchyPotential_add h1_c
    (fun y ↦ TauCeti.norm_heatCauchyPotential_le
      (fun z ↦ by simpa [Real.norm_eq_abs] using hM₀ z) _ y)
    h2_c (fun y ↦ (intervalIntegral.norm_integral_le_of_norm_le ht₁ (g := fun _ ↦ M_f)
      (ae_of_all _ fun s hs ↦ TauCeti.norm_heatCauchyPotential_le (g := f s)
        (fun z ↦ by simpa [Real.norm_eq_abs] using hM_f s ⟨hs.1.le, hs.2.trans ht₁₂⟩ z) _ y)
      intervalIntegrable_const).trans_eq (by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm])) (d * (t₂ - t₁)) x
  have hshift : ∫ s in t₁..t₂, TauCeti.heatCauchyPotential (f s) (d * (t₂ - s)) x =
      ∫ s in (0 : ℝ)..(t₂ - t₁),
        TauCeti.heatCauchyPotential (f (t₁ + s)) (d * (t₂ - t₁ - s)) x := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (f := fun s ↦ TauCeti.heatCauchyPotential (f s) (d * (t₂ - s)) x) (a := 0) (b := t₂ - t₁) t₁
    simp only [add_zero, add_sub_cancel] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show t₂ - (t₁ + s) = t₂ - t₁ - s by ring]
  rw [mildStep, mildStep, show (fun y ↦ mildStep d u₀ f t₁ y) =
      TauCeti.heatCauchyPotential u₀ (d * t₁) +
        fun y ↦ ∫ s in (0 : ℝ)..t₁, TauCeti.heatCauchyPotential (f s) (d * (t₁ - s)) y from rfl,
    hadd_cauchy, heatCauchyPotential_add_time hu₀.stronglyMeasurable hM₀ hδ hτ x,
    show d * t₁ + d * (t₂ - t₁) = d * t₂ by ring, hFubini,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨ht₁, ht₁₂⟩)))
      (hint_all.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨ht₁, ht₁₂⟩))), hshift]
  ring

end MildDuhamel

/-! ### Section 2: Finite-Component Mild Fixed-Point Solver on `ℝ × [0, ∞)` -/

section MildFixedPoint

private lemma mild_local_step {ι : Type*} [Fintype ι] {L M_init B_F K_F : ℝ}
    (hL : 0 < L) (hB_F : 0 ≤ B_F) (hK_F : 0 ≤ K_F) {d : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    (hF_cont : ∀ i, Continuous (F i)) (hF_bd : ∀ i w, |F i w| ≤ B_F)
    (hF_lip : ∀ i w₁ w₂, |F i w₁ - F i w₂| ≤ K_F * dist w₁ w₂)
    {W_init : ℝ → ι → ℝ} (hW_c : Continuous W_init) (hW_bd : ∀ i y, |W_init y i| ≤ M_init)
    (hW_sym : (∀ x, W_init (-x) = W_init x) ∧ (∀ x, W_init (x + 2 * L) = W_init x)) :
    let δ : ℝ := 1 / (2 * (K_F + 1))
    ∃ W : ℝ → ℝ → ι → ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Set.univ ×ˢ Icc 0 δ) ∧
      (∀ t ∈ Icc 0 δ, ∀ i x, |W x t i| ≤ M_init + δ * B_F) ∧
      (∀ x, W x 0 = W_init x) ∧
      (∀ t ∈ Icc 0 δ, (∀ x, W (-x) t = W x t) ∧ (∀ x, W (x + 2 * L) t = W x t)) ∧
      (∀ t ∈ Icc 0 δ, ∀ i x,
        W x t i = mildStep (d i) (fun y ↦ W_init y i) (fun s y ↦ F i (W y s)) t x) := by
  intro δ; have hδ_pos : 0 < δ := by positivity
  let Kdom : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 δ; let clampT : ℝ → ℝ := fun s ↦ max 0 (min δ s)
  have hmem_dom : ∀ x s : ℝ, (foldEvenPeriodic L x, clampT s) ∈ Kdom := fun x s ↦
    ⟨foldEvenPeriodic_mem_Icc hL x, ⟨le_max_left _ _, max_le hδ_pos.le (min_le_left _ _)⟩⟩
  let ext : (Kdom →ᵇ (ι → ℝ)) → ℝ → ℝ → ι → ℝ := fun w s x ↦
    w ⟨(foldEvenPeriodic L x, clampT s), hmem_dom x s⟩
  have hext_cont : ∀ w : Kdom →ᵇ (ι → ℝ), Continuous (Function.uncurry (ext w)) := fun w ↦
    w.continuous.comp (Continuous.subtype_mk ((continuous_foldEvenPeriodic L).comp continuous_snd
      |>.prodMk ((continuous_const.max (continuous_const.min continuous_id)).comp
        continuous_fst)) _)
  let mkMild : (Kdom →ᵇ (ι → ℝ)) → ℝ → ℝ → ι → ℝ := fun w t x i ↦
    mildStep (d i) (fun y ↦ W_init y i) (fun s y ↦ F i (ext w s y)) t x
  have hext_comp : ∀ i (w : Kdom →ᵇ (ι → ℝ)),
      Continuous (Function.uncurry fun s y ↦ F i (ext w s y)) := fun i w ↦
    (hF_cont i).comp (hext_cont w)
  have hmkMild_cont :
      ∀ w : Kdom →ᵇ (ι → ℝ), Continuous fun p : Kdom ↦ mkMild w p.val.2 p.val.1 := fun w ↦
    continuous_pi fun i ↦ by
      have hc := continuousOn_mildStep (d := d i) hδ_pos.le ((continuous_apply i).comp hW_c)
        (hW_bd i) (hext_comp i w) (fun _ _ _ ↦ hF_bd i _)
      rw [continuousOn_iff_continuous_domRestrict] at hc
      exact hc.comp (Continuous.subtype_mk continuous_subtypeVal fun p : Kdom ↦ ⟨trivial,
        p.property.2⟩)
  let hcpt : CompactSpace Kdom := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let Φ : (Kdom →ᵇ (ι → ℝ)) → (Kdom →ᵇ (ι → ℝ)) := fun w ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun p : Kdom ↦ mkMild w p.val.2 p.val.1, hmkMild_cont w⟩
  have hΦ_lip : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]; intro p
    rw [BoundedContinuousFunction.mkOfCompact_apply, BoundedContinuousFunction.mkOfCompact_apply,
      dist_pi_le_iff (by positivity)]
    intro i; rw [Real.dist_eq]
    refine (mildStep_sub_le p.property.2.1 (hext_comp i w₁) (hext_comp i w₂) (fun _ _ _ ↦ hF_bd i _)
      (fun _ _ _ ↦ hF_bd i _) (fun s _ y ↦ (hF_lip i _ _).trans (mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.dist_coe_le_dist (f := w₁) (g := w₂)
          ⟨(foldEvenPeriodic L y, clampT s), hmem_dom y s⟩) hK_F)) p.val.1).trans ?_
    have hδK : p.val.2 * K_F ≤ 1 / 2 := (mul_le_mul_of_nonneg_right p.property.2.2 hK_F).trans
      (by dsimp [δ]; rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
          linarith)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hδK dist_nonneg
  let wstar : Kdom →ᵇ (ι → ℝ) := hΦ_lip.fixedPoint Φ
  have hwstar : Φ wstar = wstar := hΦ_lip.fixedPoint_isFixedPt
  let W : ℝ → ℝ → ι → ℝ := fun x t ↦ mkMild wstar t x
  have hW_sym' : ∀ t, (∀ x, W (-x) t = W x t) ∧ (∀ x, W (x + 2 * L) t = W x t) := fun t ↦ by
    have hi := fun i ↦ mildStep_even_periodic (d := d i) (L := L)
      (u₀ := fun y ↦ W_init y i) (f := fun s y ↦ F i (ext wstar s y))
      (fun x ↦ congrFun (hW_sym.1 x) i) (fun x ↦ congrFun (hW_sym.2 x) i)
      (fun s x ↦ by simp only [ext, foldEvenPeriodic_neg])
      (fun s x ↦ by simp only [ext, foldEvenPeriodic_add_two_mul]) t
    exact ⟨fun x ↦ funext fun i ↦ (hi i).1 x, fun x ↦ funext fun i ↦ (hi i).2 x⟩
  have heq_ext : ∀ s ∈ Icc 0 δ, ∀ x, W x s = ext wstar s x := fun s hs x ↦ funext fun i ↦ by
    have hs_cl : clampT s = s := by simp [clampT, min_eq_right hs.2, max_eq_right hs.1]
    have hpt := congrFun (congrArg (fun f : Kdom →ᵇ (ι → ℝ) ↦ f ⟨(foldEvenPeriodic L x, s),
      ⟨foldEvenPeriodic_mem_Icc hL x, hs⟩⟩) hwstar) i
    simp only [Φ, BoundedContinuousFunction.mkOfCompact_apply] at hpt
    rw [eq_comp_foldEvenPeriodic_of_even_periodic hL (h := fun y ↦ W y s i)
      (fun y ↦ congrFun ((hW_sym' s).1 y) i) (fun y ↦ congrFun ((hW_sym' s).2 y) i) x]
    simpa [W, ext, hs_cl] using hpt
  refine ⟨W, continuousOn_pi.mpr fun i ↦ continuousOn_mildStep (d := d i) hδ_pos.le
      ((continuous_apply i).comp hW_c) (hW_bd i) (hext_comp i wstar) (fun _ _ _ ↦ hF_bd i _),
    fun t ht i x ↦ (abs_mildStep_le ht.1 (hW_bd i) (fun _ _ _ ↦ hF_bd i _) x).trans
      (by nlinarith [ht.2]),
    fun x ↦ funext fun i ↦ mildStep_zero _ _ _ _, fun t _ ↦ hW_sym' t, fun t ht i x ↦ ?_⟩
  exact congrArg (TauCeti.heatCauchyPotential _ (d i * t) x + ·)
    (intervalIntegral.integral_congr fun s hs ↦ by
      dsimp only
      simp_rw [← heq_ext s ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩])

private structure MildPiece (ι : Type*) (L M₀ B_F K_F : ℝ) (d : ι → ℝ)
    (F : ι → (ι → ℝ) → ℝ) (k : ℕ) where
  (Wi : ℝ → ι → ℝ) (Ws : ℝ → ℝ → ι → ℝ) (Wi_c : Continuous Wi)
  Wi_bd : ∀ i y, |Wi y i| ≤ M₀ + (k : ℝ) * (1 / (2 * (K_F + 1))) * B_F
  Wi_sym : (∀ x, Wi (-x) = Wi x) ∧ (∀ x, Wi (x + 2 * L) = Wi x)
  Ws_c : ContinuousOn (fun p : ℝ × ℝ ↦ Ws p.1 p.2) (Set.univ ×ˢ Icc 0 (1 / (2 * (K_F + 1))))
  bd : ∀ t ∈ Icc 0 (1 / (2 * (K_F + 1))), ∀ i x,
    |Ws x t i| ≤ M₀ + ((k + 1 : ℕ) : ℝ) * (1 / (2 * (K_F + 1))) * B_F
  init : ∀ x, Ws x 0 = Wi x
  sym : ∀ t ∈ Icc 0 (1 / (2 * (K_F + 1))),
    (∀ x, Ws (-x) t = Ws x t) ∧ (∀ x, Ws (x + 2 * L) t = Ws x t)
  mild : ∀ t ∈ Icc 0 (1 / (2 * (K_F + 1))), ∀ i x,
    Ws x t i = mildStep (d i) (fun y ↦ Wi y i) (fun s y ↦ F i (Ws y s)) t x

private noncomputable def mkMildPiece {ι : Type*} [Fintype ι] {L M₀ B_F K_F : ℝ}
    (hL : 0 < L) (hB_F : 0 ≤ B_F) (hK_F : 0 ≤ K_F) {d : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    (hF_cont : ∀ i, Continuous (F i)) (hF_bd : ∀ i w, |F i w| ≤ B_F)
    (hF_lip : ∀ i w₁ w₂, |F i w₁ - F i w₂| ≤ K_F * dist w₁ w₂)
    (k : ℕ) {Wi : ℝ → ι → ℝ} (hc : Continuous Wi)
    (hb : ∀ i y, |Wi y i| ≤ M₀ + (k : ℝ) * (1 / (2 * (K_F + 1))) * B_F)
    (hs : (∀ x, Wi (-x) = Wi x) ∧ (∀ x, Wi (x + 2 * L) = Wi x)) :
    { P : MildPiece ι L M₀ B_F K_F d F k // P.Wi = Wi } :=
  let ex := mild_local_step hL hB_F hK_F hF_cont hF_bd hF_lip hc hb hs
  let h := Classical.choose_spec ex
  ⟨{ Wi := Wi, Ws := Classical.choose ex, Wi_c := hc, Wi_bd := hb, Wi_sym := hs, Ws_c := h.1,
     bd := fun t ht i x ↦ by
       rw [← show M₀ + (k : ℝ) * (1 / (2 * (K_F + 1))) * B_F + (1 / (2 * (K_F + 1))) * B_F =
         M₀ + ((k + 1 : ℕ) : ℝ) * (1 / (2 * (K_F + 1))) * B_F by push_cast; ring]
       exact h.2.1 t ht i x
     init := h.2.2.1, sym := h.2.2.2.1, mild := h.2.2.2.2 }, rfl⟩

/-- Global mild existence, continuity, local-in-time boundedness, even `2 L`-periodicity, and
semigroup restart identity on `ℝ × [0, ∞)` for finite-component bounded Lipschitz systems. -/
theorem mild_system_global {ι : Type*} [Fintype ι] {L M₀ B_F K_F : ℝ}
    (hL : 0 < L) (hM₀ : 0 ≤ M₀) (hB_F : 0 ≤ B_F) (hK_F : 0 ≤ K_F)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {F : ι → (ι → ℝ) → ℝ}
    (hF_cont : ∀ i, Continuous (F i)) (hF_bd : ∀ i w, |F i w| ≤ B_F)
    (hF_lip : ∀ i w₁ w₂, |F i w₁ - F i w₂| ≤ K_F * dist w₁ w₂)
    {W₀ : ℝ → ι → ℝ} (hW₀_c : Continuous W₀) (hW₀_bd : ∀ i y, |W₀ y i| ≤ M₀)
    (hW₀_sym : (∀ x, W₀ (-x) = W₀ x) ∧ (∀ x, W₀ (x + 2 * L) = W₀ x)) :
    ∃ W : ℝ → ℝ → ι → ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Set.univ ×ˢ Ici 0) ∧
      (∀ x, W x 0 = W₀ x) ∧
      (∀ T ≥ 0, ∃ M_T ≥ 0, ∀ t ∈ Icc 0 T, ∀ i x, |W x t i| ≤ M_T) ∧
      (∀ t ≥ 0, (∀ x, W (-x) t = W x t) ∧ (∀ x, W (x + 2 * L) t = W x t)) ∧
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → ∀ i x,
        W x t i = mildStep (d i) (fun y ↦ W y t₀ i)
          (fun s y ↦ F i (W y (t₀ + s))) (t - t₀) x) := by
  let δ : ℝ := 1 / (2 * (K_F + 1)); have hδ : 0 < δ := by positivity
  have hW₀_bd' : ∀ i y, |W₀ y i| ≤ M₀ + (0 : ℕ) * δ * B_F := by simpa using hW₀_bd
  let ch : ∀ k : ℕ, MildPiece ι L M₀ B_F K_F d F k := Nat.rec
    (mkMildPiece hL hB_F hK_F hF_cont hF_bd hF_lip 0 hW₀_c hW₀_bd' hW₀_sym).val
    (fun k prev ↦ (mkMildPiece hL hB_F hK_F hF_cont hF_bd hF_lip (k + 1)
      (prev.Ws_c.comp_continuous (continuous_id.prodMk (continuous_const (y := δ))) fun _ ↦
        ⟨trivial, hδ.le, le_rfl⟩)
      (prev.bd δ ⟨hδ.le, le_rfl⟩) (prev.sym δ ⟨hδ.le, le_rfl⟩)).val)
  have hch0 : (ch 0).Wi = W₀ :=
    (mkMildPiece hL hB_F hK_F hF_cont hF_bd hF_lip 0 hW₀_c hW₀_bd' hW₀_sym).property
  have hch_succ : ∀ k : ℕ, (ch (k + 1)).Wi = fun x ↦ (ch k).Ws x δ := fun k ↦
    (mkMildPiece hL hB_F hK_F hF_cont hF_bd hF_lip (k + 1) _ _ _).property
  let W : ℝ → ℝ → ι → ℝ := fun x t ↦ if t ≤ 0 then W₀ x else
    (ch (Nat.floor (t / δ))).Ws x (t - (Nat.floor (t / δ) : ℝ) * δ)
  have hW0 : ∀ x, W x 0 = W₀ x := fun x ↦ by simp [W]
  have hpiece : ∀ (k : ℕ) {t : ℝ}, (k : ℝ) * δ ≤ t → t ≤ ((k + 1 : ℕ) : ℝ) * δ → ∀ x,
      W x t = (ch k).Ws x (t - (k : ℝ) * δ) := fun k {t} hkt hkt1 x ↦ by
    rcases eq_or_lt_of_le hkt1 with rfl | hlt1
    · have hpos : 0 < ((k + 1 : ℕ) : ℝ) * δ := by positivity
      have hfl : Nat.floor ((((k + 1 : ℕ) : ℝ) * δ) / δ) = k + 1 := by
        rw [mul_div_cancel_right₀ _ hδ.ne', Nat.floor_natCast]
      have hWeq : W x (((k + 1 : ℕ) : ℝ) * δ) = (ch (k + 1)).Ws x 0 := by
        dsimp only [W]; rw [ite_eq_right_iff.mpr (fun h ↦ (h.not_gt hpos).elim), hfl]
        simp only [Nat.cast_add, Nat.cast_one, sub_self]
      rw [hWeq, (ch (k + 1)).init x, hch_succ k,
        show ((k + 1 : ℕ) : ℝ) * δ - (k : ℝ) * δ = δ by push_cast; ring]
    · rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg k) hδ.le |>.trans hkt) with ht0 | ht_pos
      · obtain rfl : k = 0 := by
          by_contra hne; have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          nlinarith
        rw [← ht0, hW0, show (0 : ℝ) - ((0 : ℕ) : ℝ) * δ = 0 by simp, (ch 0).init x, hch0]
      · have hfl : Nat.floor (t / δ) = k := (Nat.floor_eq_iff (div_nonneg ht_pos.le hδ.le)).mpr
          ⟨(le_div_iff₀ hδ).mpr hkt, (div_lt_iff₀ hδ).mpr (by simpa [Nat.cast_add] using hlt1)⟩
        dsimp only [W]; rw [ite_eq_right_iff.mpr (fun h ↦ (h.not_gt ht_pos).elim), hfl]
  have hcont_slab : ∀ N : ℕ, ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2)
      (Set.univ ×ˢ Icc 0 ((N : ℝ) * δ)) := fun N ↦ by
    induction N with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Icc_self]
      exact (hW₀_c.comp continuous_fst).continuousOn.congr fun p hp ↦ by
        have hp2 : p.2 = 0 := hp.2; simp [hp2, hW0]
    | succ k ih =>
      have hk_le : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
      rw [show (Set.univ ×ˢ Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) * δ)) =
          ((Set.univ : Set ℝ) ×ˢ Icc 0 ((k : ℝ) * δ)) ∪
            ((Set.univ : Set ℝ) ×ˢ Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)) from by
        ext p; simp only [mem_prod, mem_univ, true_and, mem_union, mem_Icc]
        exact ⟨fun h ↦ (le_total p.2 ((k : ℝ) * δ)).imp (fun h1 ↦ ⟨h.1, h1⟩) (fun h1 ↦ ⟨h1, h.2⟩),
          fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans hk_le⟩)
            (fun h1 ↦ ⟨(mul_nonneg (Nat.cast_nonneg k) hδ.le).trans h1.1, h1.2⟩)⟩]
      exact ih.union_of_isClosed (((ch k).Ws_c.comp (continuous_fst.prodMk
        (continuous_snd.sub continuous_const)).continuousOn
        (fun p (hp : p ∈ (Set.univ : Set ℝ) ×ˢ Icc ((k : ℝ) * δ) (((k + 1 : ℕ) : ℝ) * δ)) ↦
          ⟨trivial, sub_nonneg.mpr hp.2.1, by
            change p.2 - (k : ℝ) * δ ≤ δ; push_cast at hp; linarith [hp.2.2]⟩)).congr
        fun p hp ↦ hpiece k hp.2.1 hp.2.2 p.1)
        ((isClosed_univ (X := ℝ)).prod isClosed_Icc) ((isClosed_univ (X := ℝ)).prod isClosed_Icc)
  have hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Set.univ ×ˢ Ici 0) := fun p hp ↦ by
    let N : ℕ := Nat.floor (p.2 / δ) + 1
    have hpN : p.2 < (N : ℝ) * δ :=
      (div_lt_iff₀ hδ).mp (by push_cast [N]; exact Nat.lt_floor_add_one (p.2 / δ))
    exact (hcont_slab N p ⟨trivial, hp.2, hpN.le⟩).mono_of_mem_nhdsWithin (by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod univ_mem (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds hpN)))
  have hfl_bounds : ∀ {t : ℝ}, 0 ≤ t →
      (Nat.floor (t / δ) : ℝ) * δ ≤ t ∧ t ≤ ((Nat.floor (t / δ) + 1 : ℕ) : ℝ) * δ := fun {t} ht ↦
    ⟨(le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le)),
     ((div_lt_iff₀ hδ).mp (by push_cast; exact Nat.lt_floor_add_one (t / δ))).le⟩
  have hbd_all : ∀ T ≥ 0, ∃ M_T ≥ 0, ∀ t ∈ Icc 0 T, ∀ i x, |W x t i| ≤ M_T :=
    fun T hT ↦ ⟨M₀ + ((Nat.floor (T / δ) + 1 : ℕ) : ℝ) * δ * B_F, by positivity, fun t ht i x ↦ by
      obtain ⟨hk_le, ht_lt⟩ := hfl_bounds ht.1
      have hkN : ((Nat.floor (t / δ) + 1 : ℕ) : ℝ) ≤ (Nat.floor (T / δ) + 1 : ℕ) := by
        exact_mod_cast Nat.add_le_add_right
          (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hδ.le)) 1
      have hb := (ch (Nat.floor (t / δ))).bd _ ⟨sub_nonneg.mpr hk_le,
        by push_cast at ht_lt; linarith⟩ i x
      rw [hpiece _ hk_le ht_lt x]; exact hb.trans (by nlinarith [mul_nonneg hδ.le hB_F])⟩
  have hsym_all : ∀ t ≥ 0, (∀ x, W (-x) t = W x t) ∧ (∀ x, W (x + 2 * L) t = W x t) :=
    fun t ht ↦ by
      obtain ⟨hk_le, ht_lt⟩ := hfl_bounds ht
      have hs := (ch (Nat.floor (t / δ))).sym _ ⟨sub_nonneg.mpr hk_le,
        by push_cast at ht_lt; linarith⟩
      exact ⟨fun x ↦ by rw [hpiece _ hk_le ht_lt (-x), hpiece _ hk_le ht_lt x, hs.1 x],
        fun x ↦ by rw [hpiece _ hk_le ht_lt (x + 2 * L), hpiece _ hk_le ht_lt x, hs.2 x]⟩
  have hf_cont_global : ∀ i, Continuous (Function.uncurry fun s y ↦ F i (W y s)) := fun i ↦ by
    have hW_cl : Continuous fun p : ℝ × ℝ ↦ W p.2 (max 0 p.1) := continuousOn_univ.mp
      (hW_cont.comp (continuous_snd.prodMk (continuous_const.max continuous_fst)).continuousOn
        fun _ _ ↦ ⟨trivial, le_max_left _ _⟩)
    have heqW : (fun p : ℝ × ℝ ↦ W p.2 (max 0 p.1)) = fun p ↦ W p.2 p.1 := funext fun p ↦ by
      rcases le_total p.1 0 with h | h
      · simp [W, h]
      · simp [max_eq_right h]
    rw [heqW] at hW_cl; exact (hF_cont i).comp hW_cl
  have hmild0 : ∀ N : ℕ, ∀ t ∈ Icc 0 ((N : ℝ) * δ), ∀ i x,
      W x t i = mildStep (d i) (fun y ↦ W₀ y i) (fun s y ↦ F i (W y s)) t x := fun N ↦ by
    induction N with
    | zero =>
      intro t ht i x; obtain rfl : t = 0 := by simp at ht; linarith
      simp [hW0, mildStep_zero]
    | succ k ih =>
      intro t ht i x
      rcases le_or_gt t ((k : ℝ) * δ) with htk | htk; · exact ih t ⟨ht.1, htk⟩ i x
      have htk_le : (k : ℝ) * δ ≤ t := htk.le
      have hkm : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
      have hstep := (ch k).mild (t - (k : ℝ) * δ)
        ⟨sub_nonneg.mpr htk_le, by push_cast at ht; linarith [ht.2]⟩ i x
      have hW_k : (fun y ↦ W y ((k : ℝ) * δ)) = (ch k).Wi := funext fun y ↦ by
        simpa [sub_self, (ch k).init y] using hpiece k (le_refl _) (by push_cast; linarith) y
      have hstep' : mildStep (d i) (fun y ↦ (ch k).Wi y i)
          (fun s y ↦ F i ((ch k).Ws y s)) (t - (k : ℝ) * δ) x =
          mildStep (d i) (fun y ↦ (ch k).Wi y i)
            (fun s y ↦ F i (W y ((k : ℝ) * δ + s))) (t - (k : ℝ) * δ) x :=
        congrArg (TauCeti.heatCauchyPotential _ (d i * (t - (k : ℝ) * δ)) x + ·)
          (intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le (sub_nonneg.mpr htk_le)] at hs
            exact congrArg (fun g ↦ TauCeti.heatCauchyPotential g (d i * (t - (k : ℝ) * δ - s)) x)
              (funext fun y ↦ by
                have hp := hpiece k (t := (k : ℝ) * δ + s) (by linarith [hs.1])
                  (by push_cast at ht ⊢; linarith [hs.2, ht.2]) y
                rw [add_sub_cancel_left] at hp; dsimp only; rw [hp]))
      have hsplit := mildStep_split (hd i) hkm htk_le (continuous_pi_iff.mp hW₀_c i)
        (hW₀_bd i) (hf_cont_global i) (fun _ _ _ ↦ hF_bd i _) x
      rw [show (fun y ↦ mildStep (d i) (fun z ↦ W₀ z i) (fun s z ↦ F i (W z s)) ((k : ℝ) * δ) y) =
          fun y ↦ (ch k).Wi y i from funext fun y ↦
        (ih ((k : ℝ) * δ) ⟨hkm, le_rfl⟩ i y).symm.trans (congrFun (congrFun hW_k y) i)] at hsplit
      rw [hpiece k htk_le ht.2 x, hstep, hstep', ← hsplit]
  have hmild_all : ∀ t ≥ 0, ∀ i x,
      W x t i = mildStep (d i) (fun y ↦ W₀ y i) (fun s y ↦ F i (W y s)) t x := fun t ht i x ↦
    hmild0 (Nat.floor (t / δ) + 1) t ⟨ht, (hfl_bounds ht).2⟩ i x
  refine ⟨W, hW_cont, hW0, hbd_all, hsym_all, fun t₀ t ht₀ ht₀t i x ↦ ?_⟩
  have hs := mildStep_split (hd i) ht₀ ht₀t (continuous_pi_iff.mp hW₀_c i)
    (hW₀_bd i) (hf_cont_global i) (fun _ _ _ ↦ hF_bd i _) x
  rw [show (fun y ↦ mildStep (d i) (fun z ↦ W₀ z i) (fun s z ↦ F i (W z s)) t₀ y) =
      fun y ↦ W y t₀ i from funext fun y ↦ (hmild_all t₀ ht₀ i y).symm] at hs
  exact (hmild_all t (ht₀.trans ht₀t) i x).trans hs

/-- Two-component specialization of `PDE.mild_system_global` for globally bounded Lipschitz
nonlinearities `(F₁, F₂)`. -/
theorem mild_global_of_clamped {L d₁ d₂ M₀ B_F K_F : ℝ}
    (hL : 0 < L) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hM₀ : 0 ≤ M₀) (hB_F : 0 ≤ B_F) (hK_F : 0 ≤ K_F)
    {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF_cont : Continuous (Function.uncurry F₁) ∧ Continuous (Function.uncurry F₂))
    (hF_bd : ∀ u v, |F₁ u v| ≤ B_F ∧ |F₂ u v| ≤ B_F)
    (hF_lip : ∀ u v u' v',
      |F₁ u v - F₁ u' v'| ≤ K_F * max |u - u'| |v - v'| ∧
      |F₂ u v - F₂ u' v'| ≤ K_F * max |u - u'| |v - v'|)
    {u₀ v₀ : ℝ → ℝ} (hu₀_c : Continuous u₀) (hv₀_c : Continuous v₀)
    (hu₀_bd : ∀ y, |u₀ y| ≤ M₀) (hv₀_bd : ∀ y, |v₀ y| ≤ M₀)
    (hu₀_sym : (∀ x, u₀ (-x) = u₀ x) ∧ (∀ x, u₀ (x + 2 * L) = u₀ x))
    (hv₀_sym : (∀ x, v₀ (-x) = v₀ x) ∧ (∀ x, v₀ (x + 2 * L) = v₀ x)) :
    ∃ u v : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Set.univ ×ˢ Ici 0) ∧
      (∀ x, u x 0 = u₀ x ∧ v x 0 = v₀ x) ∧
      (∀ T ≥ 0, ∃ M_T ≥ 0, ∀ t ∈ Icc 0 T, ∀ x, |u x t| ≤ M_T ∧ |v x t| ≤ M_T) ∧
      (∀ t ≥ 0, (∀ x, u (-x) t = u x t) ∧ (∀ x, u (x + 2 * L) t = u x t)) ∧
      (∀ t ≥ 0, (∀ x, v (-x) t = v x t) ∧ (∀ x, v (x + 2 * L) t = v x t)) ∧
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → ∀ x,
        u x t = mildStep d₁ (fun y ↦ u y t₀) (fun s y ↦ F₁ (u y (t₀ + s)) (v y (t₀ + s)))
          (t - t₀) x ∧
        v x t = mildStep d₂ (fun y ↦ v y t₀) (fun s y ↦ F₂ (u y (t₀ + s)) (v y (t₀ + s)))
          (t - t₀) x) := by
  let d : Bool → ℝ := fun b ↦ if b then d₁ else d₂
  let F : Bool → (Bool → ℝ) → ℝ := fun b w ↦
    if b then F₁ (w true) (w false) else F₂ (w true) (w false)
  let W₀ : ℝ → Bool → ℝ := fun x b ↦ if b then u₀ x else v₀ x
  obtain ⟨W, hWc, hW0, hWbd, hWsym, hWmild⟩ := mild_system_global hL hM₀ hB_F hK_F
    (d := d) (fun b ↦ by cases b <;> assumption) (F := F)
    (fun b ↦ by
      have hpr : Continuous fun w : Bool → ℝ ↦ (w true, w false) :=
        (continuous_apply true).prodMk (continuous_apply false)
      cases b <;> dsimp only [F, Bool.false_eq_true, ↓reduceIte]
      · exact hF_cont.2.comp hpr
      · exact hF_cont.1.comp hpr)
    (fun b w ↦ by cases b; exacts [(hF_bd _ _).2, (hF_bd _ _).1])
    (fun b w₁ w₂ ↦ by
      have hm : max |w₁ true - w₂ true| |w₁ false - w₂ false| ≤ dist w₁ w₂ :=
        max_le (by simpa [Real.dist_eq] using dist_le_pi_dist w₁ w₂ true)
          (by simpa [Real.dist_eq] using dist_le_pi_dist w₁ w₂ false)
      cases b
      · exact ((hF_lip _ _ _ _).2).trans (mul_le_mul_of_nonneg_left hm hK_F)
      · exact ((hF_lip _ _ _ _).1).trans (mul_le_mul_of_nonneg_left hm hK_F))
    (W₀ := W₀) (continuous_pi fun b ↦ by cases b <;> assumption)
    (fun b y ↦ by cases b; exacts [hv₀_bd y, hu₀_bd y])
    ⟨fun x ↦ funext fun b ↦ by cases b; exacts [hv₀_sym.1 x, hu₀_sym.1 x],
     fun x ↦ funext fun b ↦ by cases b; exacts [hv₀_sym.2 x, hu₀_sym.2 x]⟩
  exact ⟨fun x t ↦ W x t true, fun x t ↦ W x t false,
    (continuousOn_pi.mp hWc true), (continuousOn_pi.mp hWc false),
    fun x ↦ ⟨congrFun (hW0 x) true, congrFun (hW0 x) false⟩,
    fun T hT ↦ let ⟨M_T, hM_T, hb⟩ := hWbd T hT
      ⟨M_T, hM_T, fun t ht x ↦ ⟨hb t ht true x, hb t ht false x⟩⟩,
    fun t ht ↦ ⟨fun x ↦ congrFun ((hWsym t ht).1 x) true,
      fun x ↦ congrFun ((hWsym t ht).2 x) true⟩,
    fun t ht ↦ ⟨fun x ↦ congrFun ((hWsym t ht).1 x) false,
      fun x ↦ congrFun ((hWsym t ht).2 x) false⟩,
    fun t₀ t ht₀ ht₀t x ↦ ⟨hWmild t₀ t ht₀ ht₀t true x, hWmild t₀ t ht₀ ht₀t false x⟩⟩

end MildFixedPoint

/-! ### Section 3: Mild-to-`C^{2,1}` Bootstrap and Uniform `t ≥ a` Estimates -/

section MildRegularity

/-- Spatial `C¹` and uniform Lipschitz smoothing for `mildStep` on `[a / 2, a]`. -/
theorem mild_spatial_lipschitz {d a M₀ M_f : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hM₀ : 0 ≤ M₀) (hM_f : 0 ≤ M_f) :
    ∃ L_x : ℝ≥0, ∀ {u_init : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t : ℝ},
      Continuous u_init → (∀ y, |u_init y| ≤ M₀) →
      Continuous (Function.uncurry f) → (∀ s ∈ Icc 0 t, ∀ y, |f s y| ≤ M_f) →
      a / 2 ≤ t → t ≤ a →
      ContDiff ℝ 1 (mildStep d u_init f t) ∧ LipschitzWith L_x (mildStep d u_init f t) := by
  let K₁ : ℝ := Classical.choose
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 1)
  have hK₁_spec := Classical.choose_spec
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 1)
  have hK₁_nn : 0 ≤ K₁ := (integral_nonneg fun _ ↦ norm_nonneg _).trans
    (by simpa [K₁] using hK₁_spec 1 one_pos)
  obtain ⟨K_d, hK_d⟩ := TauCeti.exists_norm_fderiv_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
  have hK_d_nn : 0 ≤ K_d := (norm_nonneg _).trans (by
    simpa using hK_d (f := fun _ _ ↦ (0 : ℝ)) (M := 1) (t := 1) stronglyMeasurable_const
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by norm_num) one_pos 0)
  let C_x : ℝ := K₁ * (d * (a / 2)) ^ (-1 / 2 : ℝ) * M₀ + K_d * (d⁻¹ * M_f) * √(d * a)
  have hC_x : 0 ≤ C_x := by positivity
  refine ⟨C_x.toNNReal, fun {u_init f t} hu₀ hbu₀ hf hbf hta htb ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (half_pos ha) hta
  have hdt_pos : 0 < d * t := mul_pos hd ht_pos
  let gc : ℝ → ℝ → ℝ := fun τ y ↦ d⁻¹ * f (max 0 (min (d * t) τ) / d) y
  have hgc_c : Continuous (Function.uncurry gc) := continuous_const.mul
    (hf.comp (((continuous_const.max (continuous_const.min continuous_id)).div_const d).prodMap
      continuous_id))
  have hgc_ae : ∀ᵐ τ ∂volume.restrict (Ioo 0 (d * t)), ∀ᵐ y : ℝ, ‖gc τ y‖ ≤ d⁻¹ * M_f :=
    ae_of_all _ fun τ ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd)]
      exact mul_le_mul_of_nonneg_left (hbf _ ⟨div_nonneg (le_max_left _ _) hd.le,
        (div_le_iff₀ hd).mpr (max_le (by positivity)
          ((min_le_left _ _).trans_eq (mul_comm d t)))⟩ y) (inv_nonneg.mpr hd.le)
  have heq : mildStep d u_init f t = fun x ↦ TauCeti.heatCauchyPotential u_init (d * t) x +
      TauCeti.heatDuhamelPotential gc (d * t) x := funext fun x ↦ by
    simpa [gc] using mildStep_eq_add_duhamel_clamped hd (T₀ := 0) (T_max := d * t)
      ht_pos.le (by linarith) u_init (fun y s ↦ f s y) x
  have hcd1 := contDiff_heatCauchyPotential_1d 1 hu₀ hbu₀ hdt_pos
  have hcd2 := TauCeti.contDiff_heatDuhamelPotential hgc_c.stronglyMeasurable hgc_ae hdt_pos
  rw [heq]; refine ⟨hcd1.add hcd2, lipschitzWith_of_nnNorm_fderiv_le
    ((hcd1.add hcd2).differentiable one_ne_zero) fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C_x hC_x]
  change ‖fderiv ℝ (fun y ↦ TauCeti.heatCauchyPotential u_init (d * t) y +
    TauCeti.heatDuhamelPotential gc (d * t) y) x‖ ≤ C_x
  rw [fderiv_fun_add (hcd1.differentiable one_ne_zero x) (hcd2.differentiable one_ne_zero x)]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_fderiv_heatCauchyPotential_le_1d hM₀ (mul_pos hd (half_pos ha))
      (mul_le_mul_of_nonneg_left hta hd.le) hu₀ hbu₀ x)
    ((hK_d hgc_c.stronglyMeasurable hgc_ae hdt_pos x).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left htb hd.le))
        (by positivity))))

/-- Shifted Duhamel `C^{2,1}` regularity and uniform spatial second-derivative bound on
`[T₀ + a / 2, T₀ + a]`. -/
theorem mild_c21_window {d a M_b B_F T₀ T_end : ℝ} {H_f : ℝ≥0}
    (hd : 0 < d) (ha : 0 < a) (hM_b : 0 ≤ M_b) (hT₀ : a / 2 ≤ T₀)
    (hT_end : T₀ + 3 / 2 * a ≤ T_end) {u f_src : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Ici 0))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f_src p.1 p.2) (Set.univ ×ˢ Ici 0))
    (hu_bd : ∀ t ∈ Icc 0 T_end, ∀ x, |u x t| ≤ M_b)
    (hf_bd : ∀ t ∈ Icc 0 T_end, ∀ x, |f_src x t| ≤ B_F)
    (hu_mild : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → ∀ x,
      u x t = mildStep d (fun y ↦ u y t₀) (fun s y ↦ f_src y (t₀ + s)) (t - t₀) x)
    (hf_lip : ∀ s ∈ Icc T₀ T_end, LipschitzWith H_f (fun y ↦ f_src y s)) :
    let T_max := d * (3 / 2 * a)
    let g : ℝ → ℝ → ℝ := fun τ y ↦ d⁻¹ * f_src y (T₀ + max 0 (min T_max τ) / d)
    (StronglyMeasurable (Function.uncurry g) ∧ (∀ τ y, ‖g τ y‖ ≤ d⁻¹ * B_F) ∧
      (∀ τ, HolderWith ((d⁻¹).toNNReal * H_f) 1 (g τ))) ∧
    (∀ τ ∈ Ioc 0 T_max, ContDiff ℝ 2 (TauCeti.heatCauchyPotential (fun z ↦ u z T₀) τ) ∧
      ContDiff ℝ 2 (TauCeti.heatDuhamelPotential g τ)) ∧
    ∀ s ∈ Icc (T₀ + a / 2) (T₀ + a), ContDiff ℝ 2 (fun y ↦ u y s) ∧
      (∀ x, HasDerivAt (u x) (d * deriv (deriv (fun y ↦ u y s)) x + f_src x s) s) ∧
      (∀ x, |deriv (deriv (fun y ↦ u y s)) x| ≤
        (Classical.choose (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 2)) *
          (d * (a / 2))⁻¹ * M_b +
        (Classical.choose (TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le
          (E := ℝ) (F := ℝ) zero_lt_one)) * ((d⁻¹).toNNReal * H_f : ℝ≥0) * √(d * a)) := by
  intro T_max g
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (half_pos ha) hT₀
  have hT_max : 0 < T_max := by dsimp [T_max]; positivity
  let H₁ : ℝ≥0 := (d⁻¹).toNNReal * H_f
  have hH₁_coe : (H₁ : ℝ) = d⁻¹ * H_f := by simp [H₁, Real.coe_toNNReal _ (inv_nonneg.mpr hd.le)]
  have hmem_T : ∀ τ, T₀ + max 0 (min T_max τ) / d ∈ Icc T₀ T_end := fun τ ↦
    ⟨by linarith [div_nonneg (le_max_left (0 : ℝ) (min T_max τ)) hd.le],
     by have : max 0 (min T_max τ) / d ≤ 3 / 2 * a := (div_le_iff₀ hd).mpr
          (max_le hT_max.le (min_le_left _ _) |>.trans_eq (by dsimp [T_max]; ring))
        linarith⟩
  have hg_c : Continuous (Function.uncurry g) := continuous_const.mul (continuousOn_univ.mp
    (hf_cont.comp (continuous_snd.prodMk (continuous_const.add
      ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_fst |>.div_const
        d))).continuousOn fun p _ ↦ ⟨trivial, hT₀_pos.le.trans (hmem_T p.1).1⟩))
  have hg_bd : ∀ τ y, ‖g τ y‖ ≤ d⁻¹ * B_F := fun τ y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd)]
    exact mul_le_mul_of_nonneg_left (hf_bd _ ⟨hT₀_pos.le.trans (hmem_T τ).1, (hmem_T τ).2⟩ y)
      (inv_nonneg.mpr hd.le)
  have hg_hol : ∀ τ, HolderWith H₁ 1 (g τ) := fun τ ↦ holderWith_one.mpr
    (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hd), hH₁_coe]
      have hfl := (hf_lip _ (hmem_T τ)).dist_le_mul y₁ y₂
      rw [Real.dist_eq, Real.dist_eq] at hfl
      calc d⁻¹ * |f_src y₁ _ - f_src y₂ _| ≤ d⁻¹ * ((H_f : ℝ) * |y₁ - y₂|) := by gcongr
        _ = d⁻¹ * H_f * |y₁ - y₂| := by ring)
  have huT₀_c : Continuous (fun z ↦ u z T₀) :=
    hu_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hT₀_pos.le⟩
  have huT₀_abs : ∀ z : ℝ, |u z T₀| ≤ M_b := hu_bd T₀ ⟨hT₀_pos.le, by linarith⟩
  have hcd_pair : ∀ τ ∈ Ioc 0 T_max,
      ContDiff ℝ 2 (TauCeti.heatCauchyPotential (fun z ↦ u z T₀) τ) ∧
      ContDiff ℝ 2 (TauCeti.heatDuhamelPotential g τ) := fun τ hτ ↦
    ⟨contDiff_heatCauchyPotential_1d 2 huT₀_c huT₀_abs hτ.1,
     TauCeti.contDiff_heatDuhamelPotential_of_holderWith hg_c.stronglyMeasurable
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ hg_bd _ _) (ae_of_all _ hg_hol) zero_lt_one hτ.1⟩
  have hu_rep : ∀ s' ∈ Ioo T₀ (T₀ + 3 / 2 * a), ∀ y,
      u y s' = TauCeti.heatCauchyPotential (fun z ↦ u z T₀) (d * (s' - T₀)) y +
        TauCeti.heatDuhamelPotential g (d * (s' - T₀)) y := fun s' hs' y ↦
    (hu_mild T₀ s' hT₀_pos.le hs'.1.le y).trans
      (mildStep_eq_add_duhamel_clamped hd hs'.1.le (by dsimp [T_max]; nlinarith [hs'.2]) _ _ y)
  refine ⟨⟨hg_c.stronglyMeasurable, hg_bd, hg_hol⟩, hcd_pair, fun s hs ↦ ?_⟩
  have hτ_pos : 0 < d * (s - T₀) := mul_pos hd (by linarith [hs.1])
  have hτ_lt : d * (s - T₀) < T_max := by dsimp [T_max]; nlinarith [hs.2]
  have hs_Ioo : s ∈ Ioo T₀ (T₀ + 3 / 2 * a) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hu_slice : (fun y ↦ u y s) = fun y ↦
      TauCeti.heatCauchyPotential (fun z ↦ u z T₀) (d * (s - T₀)) y +
        TauCeti.heatDuhamelPotential g (d * (s - T₀)) y := funext (hu_rep s hs_Ioo)
  obtain ⟨hcd1, hcd2⟩ := hcd_pair _ ⟨hτ_pos, hτ_lt.le⟩
  have hcd_u : ContDiff ℝ 2 (fun y ↦ u y s) := by rw [hu_slice]; exact hcd1.add hcd2
  refine ⟨hcd_u, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hs_lin : HasDerivAt (fun r : ℝ ↦ d * (r - T₀)) d s := by
      simpa using ((hasDerivAt_id s).sub_const T₀).const_mul d
    have hd1 := hasDerivAt_heatCauchyPotential_scaled hd hs_Ioo.1 huT₀_c huT₀_abs x
    have hd2 := (TauCeti.hasDerivAt_heatDuhamelPotential hg_c.stronglyMeasurable
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ hg_bd _ _) (ae_of_all _ hg_hol)
      zero_lt_one one_lt_two ⟨hτ_pos, hτ_lt⟩
      (hg_c.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousAt).comp s hs_lin
    have hsum := (hd1.add hd2).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2) fun r hr ↦ hu_rep r hr x)
    have hlap12 : Δ (fun y ↦ u y s) x =
        Δ (TauCeti.heatCauchyPotential (fun z ↦ u z T₀) (d * (s - T₀))) x +
          Δ (TauCeti.heatDuhamelPotential g (d * (s - T₀))) x := by
      rw [hu_slice]; exact hcd1.contDiffAt.laplacian_add hcd2.contDiffAt
    have hg_val : d * g (d * (s - T₀)) x = f_src x s := by
      dsimp only [g]; rw [min_eq_right hτ_lt.le, max_eq_right hτ_pos.le,
        mul_div_cancel_left₀ _ hd.ne', add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    refine hsum.congr_deriv ?_
    rw [← laplacian_eq_deriv_deriv
        ((hcd_u.fderiv_right (by norm_num)).differentiable one_ne_zero x),
      ← laplacian_eq_deriv_deriv
        ((hcd1.fderiv_right (by norm_num)).differentiable one_ne_zero x),
      hlap12, ← hg_val]; ring
  · rw [← norm_iteratedFDeriv_two_real ((hcd_u.fderiv_right (by norm_num)).differentiable
      one_ne_zero x), hu_slice, fun_iteratedFDeriv_add_apply hcd1.contDiffAt hcd2.contDiffAt]
    have hb1 := norm_iteratedFDeriv_two_heatCauchyPotential_le_1d (τ := d * (s - T₀)) hM_b
      (mul_pos hd (half_pos ha)) (by nlinarith [hs.1]) huT₀_c huT₀_abs x
    have hb2 : ‖iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g (d * (s - T₀))) x‖ ≤
        (Classical.choose (TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le
          (E := ℝ) (F := ℝ) zero_lt_one)) * ((d⁻¹).toNNReal * H_f : ℝ≥0) * √(d * a) := by
      have h1 := Classical.choose_spec
        (TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
          zero_lt_one) hg_c.stronglyMeasurable
        (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ hg_bd _ _) (ae_of_all _ hg_hol) hτ_pos x
      have h1' : ‖iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g (d * (s - T₀))) x‖ ≤
          (Classical.choose (TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le
            (E := ℝ) (F := ℝ) zero_lt_one)) * H₁ * √(d * (s - T₀)) := by
        rw [Real.sqrt_eq_rpow]; simpa using h1
      have hK_nn : 0 ≤ Classical.choose
          (TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
            zero_lt_one) := (norm_nonneg _).trans (by
        simpa using Classical.choose_spec
          (TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := ℝ) (F := ℝ)
            zero_lt_one) (f := fun _ _ ↦ (0 : ℝ)) (M := 1) (t := 1) (H := 1)
          stronglyMeasurable_const (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by norm_num)
          (ae_of_all _ fun _ _ _ ↦ by simp) one_pos 0)
      exact h1'.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by nlinarith [hs.2]))
        (by positivity))
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)

/-- Uniform-in-`t ≥ a` `C^{2,1}` bounds and uniform `(t - s) + √(t - s)` temporal Hölder
continuity of `u` and `∂_{xx} u` for a globally bounded mild component. -/
theorem mild_component_c21_uniform {d a M_b B_F : ℝ} {L_u H_f : ℝ≥0}
    (hd : 0 < d) (ha : 0 < a) (hM_b : 0 ≤ M_b) {u f_src : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Ici 0))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f_src p.1 p.2) (Set.univ ×ˢ Ici 0))
    (hu_bd : ∀ t ≥ 0, ∀ x, |u x t| ≤ M_b) (hf_bd : ∀ t ≥ 0, ∀ x, |f_src x t| ≤ B_F)
    (hu_mild : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → ∀ x,
      u x t = mildStep d (fun y ↦ u y t₀) (fun s y ↦ f_src y (t₀ + s)) (t - t₀) x)
    (hu_lip : ∀ s ≥ a / 2, LipschitzWith L_u (fun y ↦ u y s))
    (hf_lip : ∀ s ≥ a / 2, LipschitzWith H_f (fun y ↦ f_src y s)) :
    (∀ t ≥ a, ContDiff ℝ 2 (fun y ↦ u y t) ∧
      ∀ x, HasDerivAt (u x) (d * deriv (deriv (fun y ↦ u y t)) x + f_src x t) t) ∧
    ∃ B_reg C_t : ℝ, 0 < B_reg ∧ 0 ≤ C_t ∧
      (∀ t ≥ a, ∀ x, |u x t| ≤ B_reg ∧ |deriv (fun y ↦ u y t) x| ≤ B_reg ∧
        |deriv (deriv (fun y ↦ u y t)) x| ≤ B_reg ∧ |deriv (u x) t| ≤ B_reg) ∧
      (∀ s t, a ≤ s → s ≤ t → t - s ≤ a / 2 → ∀ x,
        |u x t - u x s| ≤ C_t * (t - s) ∧
        |deriv (deriv (fun y ↦ u y t)) x - deriv (deriv (fun y ↦ u y s)) x| ≤
          C_t * ((t - s) + √(t - s))) := by
  let K_sub : ℝ := Classical.choose
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := ℝ) 2 one_pos.le)
  have hK_sub_nn : 0 ≤ K_sub := (Classical.choose_spec
    (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le
      (E := ℝ) 2 one_pos.le)).1.le
  obtain ⟨C_ht, hC_ht⟩ :=
    TauCeti.exists_holderOnWith_iteratedFDeriv_two_heatDuhamelPotential (E := ℝ) (F := ℝ)
      zero_lt_one one_lt_two
  let H₁ : ℝ≥0 := (d⁻¹).toNNReal * H_f; let T_max : ℝ := d * (3 / 2 * a)
  let M_xx : ℝ :=
    (Classical.choose (TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 2)) *
      (d * (a / 2))⁻¹ * M_b +
    (Classical.choose (TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le
      (E := ℝ) (F := ℝ) zero_lt_one)) * (H₁ : ℝ) * √(d * a)
  let M_t : ℝ := d * M_xx + B_F
  let B_reg : ℝ := max (max M_b (L_u : ℝ)) (max M_xx M_t) + 1
  let C_xx : ℝ := (L_u : ℝ) * K_sub * d * (d * (a / 2)) ^ ((-3 : ℝ) / 2) + (C_ht * H₁ : ℝ≥0) * √d
  let C_t : ℝ := max M_t C_xx
  have hw := fun (T₀ : ℝ) (hT₀ : a / 2 ≤ T₀) ↦ mild_c21_window hd ha hM_b hT₀
    (le_refl (T₀ + 3 / 2 * a)) hu_cont hf_cont (fun t ht ↦ hu_bd t ht.1)
    (fun t ht ↦ hf_bd t ht.1) hu_mild (fun s hs ↦ hf_lip s (hT₀.trans hs.1))
  have hc21_all : ∀ t ≥ a, ContDiff ℝ 2 (fun y ↦ u y t) ∧
      ∀ x, HasDerivAt (u x) (d * deriv (deriv (fun y ↦ u y t)) x + f_src x t) t := fun t ht ↦
    let h := (hw (t - a / 2) (by linarith)).2.2 t ⟨by linarith, by linarith⟩; ⟨h.1, h.2.1⟩
  have hdt_bd : ∀ {r}, a ≤ r → ∀ x, |deriv (u x) r| ≤ M_t := fun {r} hr x ↦ by
    have h := (hw (r - a / 2) (by linarith)).2.2 r ⟨by linarith, by linarith⟩
    have hxx : |deriv (deriv (fun y ↦ u y r)) x| ≤ M_xx := by simpa only [M_xx, H₁] using h.2.2 x
    rw [(h.2.1 x).deriv]; exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_pos hd]; exact mul_le_mul_of_nonneg_left hxx hd.le)
      (hf_bd r (by linarith) x))
  refine ⟨hc21_all, B_reg, C_t, by positivity, by positivity, fun t ht x ↦ ?_,
    fun s t has hst hts x ↦ ?_⟩
  · have h := (hw (t - a / 2) (by linarith)).2.2 t ⟨by linarith, by linarith⟩
    have hxx : |deriv (deriv (fun y ↦ u y t)) x| ≤ M_xx := by simpa only [M_xx, H₁] using h.2.2 x
    have hx1 : |deriv (fun y ↦ u y t) x| ≤ L_u := by
      simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (hu_lip t (by linarith))
    have hdt := hdt_bd ht x; have h0 := hu_bd t (by linarith) x; dsimp only [B_reg]
    exact ⟨by linarith [le_max_left M_b (L_u : ℝ), le_max_left (max M_b (L_u : ℝ)) (max M_xx M_t)],
      by linarith [le_max_right M_b (L_u : ℝ), le_max_left (max M_b (L_u : ℝ)) (max M_xx M_t)],
      by linarith [le_max_left M_xx M_t, le_max_right (max M_b (L_u : ℝ)) (max M_xx M_t)],
      by linarith [le_max_right M_xx M_t, le_max_right (max M_b (L_u : ℝ)) (max M_xx M_t)]⟩
  · let T₀ : ℝ := s - a / 2
    obtain ⟨⟨hg_sm, hg_bd, hg_hol⟩, hcd_p, _⟩ := hw T₀ (by dsimp [T₀]; linarith)
    have hmvt : |u x t - u x s| ≤ M_t * (t - s) := by
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun r (hr : r ∈ Icc s t) ↦ ((hc21_all r (has.trans hr.1)).2 x).differentiableAt)
        (fun r (hr : r ∈ Icc s t) ↦ by simpa [Real.norm_eq_abs] using hdt_bd (has.trans hr.1) x)
        (convex_Icc s t) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hm
    refine ⟨hmvt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hst)), ?_⟩
    let τ_s : ℝ := d * (s - T₀); let τ_t : ℝ := d * (t - T₀)
    have hτ_s : τ_s = d * (a / 2) := by dsimp [τ_s, T₀]; ring
    have hτ_s_pos : 0 < τ_s := by rw [hτ_s]; positivity
    have hτ_st : τ_s ≤ τ_t := by dsimp [τ_s, τ_t]; nlinarith
    have hτ_t_le : τ_t ≤ T_max := by dsimp [τ_t, T₀, T_max]; nlinarith
    let g_cl : ℝ → ℝ → ℝ := fun r z ↦ d⁻¹ * f_src z (T₀ + max 0 (min T_max r) / d)
    have hT₀_nn : 0 ≤ T₀ := by dsimp [T₀]; linarith
    have hu_sl : ∀ {r τ}, T₀ ≤ r → τ = d * (r - T₀) → τ ≤ T_max →
        (fun y ↦ u y r) = fun y ↦ TauCeti.heatCauchyPotential (fun z ↦ u z T₀) τ y +
          TauCeti.heatDuhamelPotential g_cl τ y := fun {r τ} hr hτ hτm ↦ funext fun y ↦ by
      simpa [hτ, g_cl, show T₀ + d * (r - T₀) / d = r by field_simp [hd.ne']; ring] using
        (hu_mild T₀ r hT₀_nn hr y).trans (mildStep_eq_add_duhamel_clamped hd hr (hτ ▸ hτm) _ _ y)
    obtain ⟨hc1_t, hd_t⟩ := hcd_p τ_t ⟨hτ_s_pos.trans_le hτ_st, hτ_t_le⟩
    obtain ⟨hc1_s, hd_s⟩ := hcd_p τ_s ⟨hτ_s_pos, hτ_st.trans hτ_t_le⟩
    have hcd_s := (hc21_all s has).1; have hcd_t := (hc21_all t (has.trans hst)).1
    have hdiff_sub : ‖iteratedFDeriv ℝ 2 (fun y ↦ u y t) x -
        iteratedFDeriv ℝ 2 (fun y ↦ u y s) x‖ =
        |deriv (deriv (fun y ↦ u y t)) x - deriv (deriv (fun y ↦ u y s)) x| := by
      have h1 := norm_iteratedFDeriv_two_real
        (((hcd_t.sub hcd_s).fderiv_right (by norm_num)).differentiable one_ne_zero x)
      have h2 := fun_iteratedFDeriv_sub_apply (x := x) hcd_t.contDiffAt hcd_s.contDiffAt (i := 2)
      have hda : ∀ {w : ℝ → ℝ}, ContDiff ℝ 2 w → DifferentiableAt ℝ (deriv w) x := fun hw ↦ by
        simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
            ((hw.fderiv_right (by norm_num)).differentiable one_ne_zero x))
      have h3 : deriv (deriv (fun y ↦ u y t - u y s)) x =
          deriv (deriv (fun y ↦ u y t)) x - deriv (deriv (fun y ↦ u y s)) x := by
        rw [show deriv (fun y ↦ u y t - u y s) = fun y ↦ deriv (fun z ↦ u z t) y -
            deriv (fun z ↦ u z s) y from funext fun y ↦ deriv_sub
            (hcd_t.differentiable two_ne_zero y) (hcd_s.differentiable two_ne_zero y)]
        exact deriv_sub (hda hcd_t) (hda hcd_s)
      rw [← h2, h1, h3]
    rw [← hdiff_sub, hu_sl (by dsimp [T₀]; linarith) rfl hτ_t_le,
      hu_sl (by dsimp [T₀]; linarith) rfl (hτ_st.trans hτ_t_le),
      fun_iteratedFDeriv_add_apply hc1_t.contDiffAt hd_t.contDiffAt,
      fun_iteratedFDeriv_add_apply hc1_s.contDiffAt hd_s.contDiffAt,
      show (iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential (fun z ↦ u z T₀) τ_t) x +
            iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g_cl τ_t) x) -
          (iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential (fun z ↦ u z T₀) τ_s) x +
            iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g_cl τ_s) x) =
          (iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential (fun z ↦ u z T₀) τ_t) x -
            iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential (fun z ↦ u z T₀) τ_s) x) +
          (iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g_cl τ_t) x -
            iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g_cl τ_s) x) by abel]
    have hC_part :
        ‖iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential (fun z ↦ u z T₀) τ_t) x -
            iteratedFDeriv ℝ 2 (TauCeti.heatCauchyPotential (fun z ↦ u z T₀) τ_s) x‖ ≤
          (L_u : ℝ) * K_sub * d * (d * (a / 2)) ^ ((-3 : ℝ) / 2) * (t - s) := by
      have h1 := norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_1d hτ_s_pos hτ_st
        (by rw [hτ_s]; dsimp [τ_t, T₀]; nlinarith)
        (hu_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ ↦ ⟨trivial, hT₀_nn⟩) (hu_bd T₀ hT₀_nn)
        (hu_lip T₀ (by dsimp [T₀]; linarith)) x
      exact h1.trans_eq (by rw [show τ_t - τ_s = d * (t - s) by dsimp [τ_t, τ_s]; ring, hτ_s]; ring)
    have hD_part :
        ‖iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g_cl τ_t) x -
            iteratedFDeriv ℝ 2 (TauCeti.heatDuhamelPotential g_cl τ_s) x‖ ≤
          ((C_ht * H₁ : ℝ≥0) : ℝ) * √d * √(t - s) := by
      have hdist := (hC_ht (T := T_max) hg_sm (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦
        hg_bd _ _) (ae_of_all _ hg_hol) x).dist_le ⟨hτ_s_pos.le.trans hτ_st, hτ_t_le⟩
        ⟨hτ_s_pos.le, hτ_st.trans hτ_t_le⟩
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ_st),
        show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow,
        show τ_t - τ_s = d * (t - s) by dsimp [τ_t, τ_s]; ring, sqrt_mul hd.le] at hdist
      exact hdist.trans_eq (by ring)
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ (L_u : ℝ) * K_sub * d * (d * (a / 2)) ^ ((-3 : ℝ) / 2) * (t - s) +
            ((C_ht * H₁ : ℝ≥0) : ℝ) * √d * √(t - s) := add_le_add hC_part hD_part
      _ ≤ C_xx * (t - s) + C_xx * √(t - s) := add_le_add
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sub_nonneg.mpr hst))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sqrt_nonneg _))
      _ = C_xx * ((t - s) + √(t - s)) := by ring
      _ ≤ C_t * ((t - s) + √(t - s)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MildRegularity

end PDE

end
