/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.ArcFTC
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Order.Interval.Finite

/-!
# Axler's Logarithmic Conjugation Theorem

This module proves Axler's logarithmic conjugation theorem (Walsh 1929; Axler 1986) for
real-valued harmonic functions on finitely connected planar domains, under standard Lean axioms:

1. **Complex partial derivative**: `Complex.harmonicComplexPartial` defines `∂u/∂x - i ∂u/∂y`,
   proves its holomorphicity on harmonic domains, identifies it with `deriv f` when `u = Re f`
   locally, and computes it on logarithmic potentials `w ↦ Real.log ‖w - a‖`.
2. **Imaginary periods on contour cycles**: closed piecewise-`C¹` contour integrals and cycle
   integrals of `Complex.harmonicComplexPartial u` have zero real part, yielding the `ℤ`-linear
   normalized period `Complex.harmonicPeriod u C`.
3. **Homology reduction and flux weights**: if `a : Fin N → ℂ` hits every bounded connected
   component of `Ωᶜ`, vanishing of winding numbers at `a j` forces null-homology in `Ω`, and
   finite-dimensional `ℚ`-linear algebra produces real weights `c : Fin N → ℝ` cancelling all
   periods of `Complex.harmonicComplexPartial u`.
4. **Logarithmic conjugation, simply connected corollary, and annulus witness**:
   `Complex.exists_analyticOnNhd_re_add_log_norm_eq`, its `N = 0` specialization
   `Complex.exists_analyticOnNhd_re_eq_of_harmonicOnNhd_of_filledHull_subset`, and the
   non-vacuity witness `Complex.exists_not_re_analyticOnNhd_annulus`.

## Main declarations

* `Complex.harmonicComplexPartial`, `Complex.harmonicComplexPartial_def`,
  `Complex.differentiableOn_harmonicComplexPartial`,
  `Complex.continuousOn_harmonicComplexPartial`,
  `Complex.harmonicComplexPartial_re_eq_deriv`,
  `Complex.harmonicComplexPartial_log_norm_sub`.
* `Complex.intervalIntegral_harmonicComplexPartial_re_eq_sub`,
  `Complex.intervalIntegral_harmonicComplexPartial_re_eq_zero`,
  `Complex.cycleIntegral_harmonicComplexPartial_re_eq_zero`,
  `Complex.harmonicPeriod`, `Complex.cycleIntegral_harmonicComplexPartial_eq`.
* `Complex.isNullHomologous_of_forall_windingNumber_eq_zero`,
  `Complex.exists_fluxWeights_harmonicPeriod_eq`,
  `Complex.exists_analyticOnNhd_re_add_log_norm_eq`,
  `Complex.exists_analyticOnNhd_re_eq_of_harmonicOnNhd_of_filledHull_subset`,
  `Complex.exists_not_re_analyticOnNhd_annulus`.

## References

* Yuji Nakatsukasa, Lloyd N. Trefethen, *Applications of AAA rational approximation*,
  arXiv:2510.16237 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Complex

open Bornology InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.Contour
open scoped Topology

section ComplexPartial

/-- The complex partial derivative `∂u/∂x - i ∂u/∂y` of `u : ℂ → ℝ`, defined via `fderiv ℝ u`
as `fderiv ℝ u z 1 - Complex.I * fderiv ℝ u z Complex.I`. -/
def harmonicComplexPartial (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  fderiv ℝ u z 1 - Complex.I * fderiv ℝ u z Complex.I

/-- Definitional unfolding of `Complex.harmonicComplexPartial`. -/
theorem harmonicComplexPartial_def (u : ℂ → ℝ) (z : ℂ) :
    harmonicComplexPartial u z = fderiv ℝ u z 1 - Complex.I * fderiv ℝ u z Complex.I :=
  rfl

/-- If `u` is harmonic on `Ω`, then `Complex.harmonicComplexPartial u` is complex-differentiable
on `Ω`. -/
theorem differentiableOn_harmonicComplexPartial {u : ℂ → ℝ} {Ω : Set ℂ}
    (hu : HarmonicOnNhd u Ω) :
    DifferentiableOn ℂ (harmonicComplexPartial u) Ω :=
  fun z hz ↦ (HarmonicAt.differentiableAt_complex_partial (hu z hz)).differentiableWithinAt

/-- If `u` is harmonic on `Ω`, then `Complex.harmonicComplexPartial u` is continuous on `Ω`. -/
theorem continuousOn_harmonicComplexPartial {u : ℂ → ℝ} {Ω : Set ℂ}
    (hu : HarmonicOnNhd u Ω) :
    ContinuousOn (harmonicComplexPartial u) Ω :=
  (differentiableOn_harmonicComplexPartial hu).continuousOn

/-- At any point `z`, the directional derivative `fderiv ℝ u z v` equals
`(v * harmonicComplexPartial u z).re`. -/
private theorem fderiv_real_apply_eq_re_mul_harmonicComplexPartial (u : ℂ → ℝ) (z v : ℂ) :
    fderiv ℝ u z v = (v * harmonicComplexPartial u z).re := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp [harmonicComplexPartial, Complex.mul_re]

/-- If `f : ℂ → ℂ` is complex-differentiable at `z` and `(f ·).re` agrees with `u` near `z`, then
`Complex.harmonicComplexPartial u z = deriv f z`. -/
theorem harmonicComplexPartial_re_eq_deriv {f : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hfu : (fun w ↦ (f w).re) =ᶠ[𝓝 z] u) :
    harmonicComplexPartial u z = deriv f z := by
  have hfr : DifferentiableAt ℝ f z := hf.restrictScalars ℝ
  have hfderiv : fderiv ℝ u z = Complex.reCLM.comp (fderiv ℝ f z) := by
    rw [← hfu.fderiv_eq]
    exact (Complex.reCLM.hasFDerivAt.comp z hfr.hasFDerivAt).fderiv
  have hmap : ∀ v : ℂ, fderiv ℝ f z v = v * deriv f z := fun v ↦ by
    rw [hf.fderiv_restrictScalars (𝕜 := ℝ)]
    simp [hf.hasDerivAt.hasFDerivAt.fderiv]
  apply Complex.ext <;> simp [harmonicComplexPartial, hfderiv, hmap]

/-- Real Fréchet derivative of the logarithmic potential `w ↦ Real.log ‖w - a‖` away from `a`. -/
private theorem hasFDerivAt_log_norm_sub {a z : ℂ} (hza : z ≠ a) :
    HasFDerivAt (fun w ↦ Real.log ‖w - a‖)
      (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (z - a)⁻¹).restrictScalars ℝ)) z := by
  have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
  by_cases hslit : z - a ∈ Complex.slitPlane
  · have hL := (Complex.hasDerivAt_log hslit).comp z ((hasDerivAt_id z).sub_const a)
    rw [mul_one] at hL
    have hF := Complex.reCLM.hasFDerivAt.comp z (hL.hasFDerivAt.restrictScalars ℝ)
    have hre : (⇑Complex.reCLM ∘ Complex.log ∘ fun x ↦ id x - a) =
        fun w ↦ Real.log ‖w - a‖ := by
      ext w
      exact Complex.log_re (w - a)
    rwa [hre] at hF
  · have hslit_neg : -(z - a) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_not_le_zero]
      intro ⟨hle, him⟩
      have him0 : (z - a).im = 0 := by
        have hneg : (-(z - a)).im = 0 := him
        rwa [Complex.neg_im, neg_eq_zero] at hneg
      have hle' : 0 ≤ (z - a).re := by simpa using hle
      have hnot : ¬ (z - a).re ≤ 0 := by
        intro h
        exact hsub (Complex.ext (le_antisymm h hle') him0)
      rw [Complex.mem_slitPlane_iff] at hslit
      exact hslit (Or.inl (not_le.mp hnot))
    have hL := (Complex.hasDerivAt_log hslit_neg).comp z ((hasDerivAt_id z).sub_const a).neg
    have hval : (-(z - a))⁻¹ * (-1) = (z - a)⁻¹ := by
      field_simp [hsub]
    rw [hval] at hL
    have hF := Complex.reCLM.hasFDerivAt.comp z (hL.hasFDerivAt.restrictScalars ℝ)
    have hre : (⇑Complex.reCLM ∘ Complex.log ∘ (-fun x ↦ id x - a)) =
        fun w ↦ Real.log ‖w - a‖ := by
      ext w
      change (Complex.log (-(w - a))).re = Real.log ‖w - a‖
      rw [Complex.log_re, norm_neg]
    rwa [hre] at hF

/-- For `z ≠ a`, the complex partial derivative of `w ↦ Real.log ‖w - a‖` at `z` is
`(z - a)⁻¹`. -/
theorem harmonicComplexPartial_log_norm_sub {a z : ℂ} (hza : z ≠ a) :
    harmonicComplexPartial (fun w ↦ Real.log ‖w - a‖) z = (z - a)⁻¹ := by
  have hd := (hasFDerivAt_log_norm_sub hza).fderiv
  apply Complex.ext <;> simp [harmonicComplexPartial, hd]

end ComplexPartial

section Periods

private theorem intervalIntegral_harmonicComplexPartial_re_eq_sub_of_ac
    {u : ℂ → ℝ} {Ω : Set ℂ} (hu : HarmonicOnNhd u Ω)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγΩ : MapsTo γ (uIcc a b) Ω) :
    (∫ t in a..b, deriv γ t • harmonicComplexPartial u (γ t)).re = u (γ b) - u (γ a) := by
  have hint : IntervalIntegrable (fun t ↦ deriv γ t • harmonicComplexPartial u (γ t))
      volume a b :=
    hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo (continuousOn_harmonicComplexPartial hu) hγΩ
  have huγ : AbsolutelyContinuousOnInterval (u ∘ γ) a b := by
    refine hγ.comp_of_contDiffAt ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hu (γ t) (hγΩ ht)).1.of_le one_le_two
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
  refine huγ.integral_eq_sub_of_ae_hasDerivAt ?_
  filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  have htI := Set.uIoc_subset_uIcc hmem
  have hudiff : DifferentiableAt ℝ u (γ t) :=
    (hu (γ t) (hγΩ htI)).1.differentiableAt two_ne_zero
  have hcomp := hudiff.hasFDerivAt.comp_hasDerivAt t (ht htI).hasDerivAt
  rw [fderiv_real_apply_eq_re_mul_harmonicComplexPartial u (γ t) (deriv γ t)] at hcomp
  simpa only [Complex.reCLM_apply, smul_eq_mul] using hcomp

/-- Along a piecewise-`C¹` curve `γ` on `[[a, b]]` lying in an open harmonic domain `Ω` of `u`,
the real part of the contour integral of `Complex.harmonicComplexPartial u` equals
`u (γ b) - u (γ a)`. -/
theorem intervalIntegral_harmonicComplexPartial_re_eq_sub {u : ℂ → ℝ} {Ω : Set ℂ}
    (hu : HarmonicOnNhd u Ω) {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hγΩ : MapsTo γ (uIcc a b) Ω) :
    (∫ t in a..b, deriv γ t • harmonicComplexPartial u (γ t)).re = u (γ b) - u (γ a) :=
  intervalIntegral_harmonicComplexPartial_re_eq_sub_of_ac hu hγ.absolutelyContinuousOnInterval hγΩ

/-- Along a closed piecewise-`C¹` curve in `Ω`, the contour integral of
`Complex.harmonicComplexPartial u` has zero real part. -/
theorem intervalIntegral_harmonicComplexPartial_re_eq_zero {u : ℂ → ℝ} {Ω : Set ℂ}
    (hu : HarmonicOnNhd u Ω) {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hγΩ : MapsTo γ (uIcc a b) Ω) (hclosed : γ a = γ b) :
    (∫ t in a..b, deriv γ t • harmonicComplexPartial u (γ t)).re = 0 := by
  rw [intervalIntegral_harmonicComplexPartial_re_eq_sub hu hγ hγΩ, hclosed, sub_self]

/-- Along any contour cycle `C` supported in `Ω`, the cycle integral of
`Complex.harmonicComplexPartial u` has zero real part. -/
theorem cycleIntegral_harmonicComplexPartial_re_eq_zero {u : ℂ → ℝ} {Ω : Set ℂ}
    (hu : HarmonicOnNhd u Ω) {C : Cycle} (hC : Cycle.IsIn C Ω) :
    (Cycle.integral (harmonicComplexPartial u) C).re = 0 := by
  rw [Cycle.integral_eq_sum_support, Complex.re_sum]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  rw [zsmul_eq_mul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
  have hγΩ : MapsTo γ (uIcc γ.a γ.b) Ω := fun t ht ↦
    Cycle.isIn_iff.mp hC (Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, ht, rfl⟩)
  rw [intervalIntegral_harmonicComplexPartial_re_eq_sub_of_ac hu γ.absolutelyContinuousOnInterval
    hγΩ, γ.source_eq_target, sub_self, mul_zero]

/-- Normalized imaginary period `Re ((2πi)⁻¹ ∫_C (∂u/∂x - i ∂u/∂y) dz)` of a function `u`
along a contour cycle `C`. -/
def harmonicPeriod (u : ℂ → ℝ) (C : Cycle) : ℝ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral (harmonicComplexPartial u) C).re

/-- Definitional unfolding of `Complex.harmonicPeriod`. -/
theorem harmonicPeriod_def (u : ℂ → ℝ) (C : Cycle) :
    harmonicPeriod u C =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral (harmonicComplexPartial u) C).re :=
  rfl

@[simp]
theorem harmonicPeriod_zero (u : ℂ → ℝ) : harmonicPeriod u 0 = 0 := by
  simp [harmonicPeriod]

@[simp]
theorem harmonicPeriod_add (u : ℂ → ℝ) (C D : Cycle) :
    harmonicPeriod u (C + D) = harmonicPeriod u C + harmonicPeriod u D := by
  simp [harmonicPeriod, map_add, mul_add]

@[simp]
theorem harmonicPeriod_neg (u : ℂ → ℝ) (C : Cycle) :
    harmonicPeriod u (-C) = -harmonicPeriod u C := by
  simp [harmonicPeriod]

@[simp]
theorem harmonicPeriod_sub (u : ℂ → ℝ) (C D : Cycle) :
    harmonicPeriod u (C - D) = harmonicPeriod u C - harmonicPeriod u D := by
  simp [harmonicPeriod, map_sub, mul_sub]
  ring

@[simp]
theorem harmonicPeriod_zsmul (u : ℂ → ℝ) (n : ℤ) (C : Cycle) :
    harmonicPeriod u (n • C) = n * harmonicPeriod u C := by
  simp [harmonicPeriod, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, mul_left_comm]

/-- Additivity of `Complex.harmonicPeriod` over finite sums of cycles. -/
theorem harmonicPeriod_sum {ι : Type*} (u : ℂ → ℝ) (s : Finset ι) (C : ι → Cycle) :
    harmonicPeriod u (∑ i ∈ s, C i) = ∑ i ∈ s, harmonicPeriod u (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, harmonicPeriod_add, ih]

/-- For a harmonic function `u` on `Ω` and a cycle `C` in `Ω`, the cycle integral of
`Complex.harmonicComplexPartial u` equals `2πi * harmonicPeriod u C`. -/
theorem cycleIntegral_harmonicComplexPartial_eq {u : ℂ → ℝ} {Ω : Set ℂ}
    (hu : HarmonicOnNhd u Ω) {C : Cycle} (hC : Cycle.IsIn C Ω) :
    Cycle.integral (harmonicComplexPartial u) C =
      2 * (Real.pi : ℂ) * Complex.I * (harmonicPeriod u C : ℂ) := by
  have hre : (Cycle.integral (harmonicComplexPartial u) C).re = 0 :=
    cycleIntegral_harmonicComplexPartial_re_eq_zero hu hC
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set Ival := Cycle.integral (harmonicComplexPartial u) C with hIval
  have hI : Ival = (Ival.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  rw [harmonicPeriod, ← hIval, hI]
  have hquot : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((Ival.im : ℂ) * Complex.I) =
      ((Ival.im / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp [hpi]
  rw [hquot, Complex.ofReal_re]
  push_cast
  field_simp [hpi]

end Periods

section HomologyAndWeights

/-- **Homology reduction to representative points.** If a finite family `a : Fin N → ℂ` hits every
bounded connected component of `Ωᶜ`, then any cycle `C` in `Ω` whose winding numbers around all
`a j` vanish is null-homologous in `Ω`. -/
theorem isNullHomologous_of_forall_windingNumber_eq_zero {Ω : Set ℂ} {N : ℕ} {a : Fin N → ℂ}
    (hcomp : ∀ w ∈ Ωᶜ, ¬ IsBounded (connectedComponentIn Ωᶜ w) ∨
      ∃ j : Fin N, a j ∈ connectedComponentIn Ωᶜ w)
    {C : Cycle} (hC : Cycle.IsIn C Ω) (hwind : ∀ j : Fin N, Cycle.windingNumber (a j) C = 0) :
    Cycle.IsNullHomologous C Ω := by
  rw [Cycle.isNullHomologous_iff]
  intro w hw
  have hsub : connectedComponentIn Ωᶜ w ⊆ connectedComponentIn (Cycle.trace C)ᶜ w :=
    connectedComponentIn_mono w (compl_subset_compl.mpr (Cycle.isIn_iff.mp hC))
  rcases hcomp w hw with hunb | ⟨j, hj⟩
  · apply Cycle.windingNumber_eq_zero_of_unbounded_component
    intro hb
    exact hunb (hb.subset hsub)
  · rw [← Cycle.windingNumber_eq_of_mem_connectedComponentIn (hsub hj)]
    exact hwind j

/-- Additive subgroup of contour cycles whose trace lies in `Ω`. -/
private def cycleSubgroup (Ω : Set ℂ) : AddSubgroup Cycle where
  carrier := {C | Cycle.IsIn C Ω}
  zero_mem' := Cycle.IsIn.zero Ω
  add_mem' hC hD := hC.add hD
  neg_mem' hC := Cycle.isIn_neg_iff.mpr hC

/-- Integer-valued winding number of a cycle `C` about `z`, agreeing with `Cycle.windingNumber z C`
whenever `z ∉ Cycle.trace C`. -/
private def windingInt (z : ℂ) (C : Cycle) : ℤ :=
  Classical.epsilon fun n : ℤ ↦ Cycle.windingNumber z C = n

private theorem windingInt_cast_eq {z : ℂ} {C : Cycle} (hz : z ∉ Cycle.trace C) :
    (windingInt z C : ℂ) = Cycle.windingNumber z C :=
  (Classical.epsilon_spec (p := fun n : ℤ ↦ Cycle.windingNumber z C = n)
    (Cycle.exists_int_windingNumber_of_not_mem_trace C hz)).symm

private theorem windingInt_eq_of_cast {z : ℂ} {C : Cycle} (hz : z ∉ Cycle.trace C) {n : ℤ}
    (hn : Cycle.windingNumber z C = n) : windingInt z C = n := by
  apply Int.cast_injective (α := ℂ)
  rw [windingInt_cast_eq hz, hn]

private theorem windingInt_add {z : ℂ} {C D : Cycle} (hC : z ∉ Cycle.trace C)
    (hD : z ∉ Cycle.trace D) :
    windingInt z (C + D) = windingInt z C + windingInt z D := by
  have hCD : z ∉ Cycle.trace (C + D) := fun h ↦
    (Cycle.trace_add_subset C D h).elim hC hD
  apply windingInt_eq_of_cast hCD
  rw [map_add, ← windingInt_cast_eq hC, ← windingInt_cast_eq hD, Int.cast_add]

private theorem windingInt_sub {z : ℂ} {C D : Cycle} (hC : z ∉ Cycle.trace C)
    (hD : z ∉ Cycle.trace D) :
    windingInt z (C - D) = windingInt z C - windingInt z D := by
  have hDn : z ∉ Cycle.trace (-D) := by simpa using hD
  have hn : windingInt z (-D) = -windingInt z D := by
    apply windingInt_eq_of_cast hDn
    rw [map_neg, ← windingInt_cast_eq hD, Int.cast_neg]
  rw [sub_eq_add_neg, windingInt_add hC hDn, hn, sub_eq_add_neg]

private theorem windingInt_zsmul {z : ℂ} {C : Cycle} (hC : z ∉ Cycle.trace C) (m : ℤ) :
    windingInt z (m • C) = m * windingInt z C := by
  by_cases hm : m = 0
  · subst hm
    have h0 : z ∉ Cycle.trace (0 : Cycle) := by simp
    simpa [zero_zsmul] using windingInt_eq_of_cast h0 (by simp)
  · have hmC : z ∉ Cycle.trace (m • C) := by
      rwa [Cycle.trace_zsmul C hm]
    apply windingInt_eq_of_cast hmC
    rw [map_zsmul, ← windingInt_cast_eq hC, zsmul_eq_mul, Int.cast_mul]

private theorem windingInt_sum {ι : Type*} {z : ℂ} (s : Finset ι) (C : ι → Cycle)
    (hC : ∀ i ∈ s, z ∉ Cycle.trace (C i)) :
    windingInt z (∑ i ∈ s, C i) = ∑ i ∈ s, windingInt z (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : z ∉ Cycle.trace (0 : Cycle) := by simp
    simpa using windingInt_eq_of_cast h0 (by simp)
  | insert i s hi ih =>
    have his : z ∉ Cycle.trace (∑ k ∈ s, C k) := fun h ↦ by
      obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp (Cycle.trace_sum_subset s C h)
      exact hC k (Finset.mem_insert_of_mem hk) hzk
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      windingInt_add (hC i (Finset.mem_insert_self i s)) his,
      ih fun k hk ↦ hC k (Finset.mem_insert_of_mem hk)]

/-- Continuity on a set is preserved under finite sums. -/
private theorem continuousOn_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (K : Set ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Cycle integrals distribute over finite sums of functions continuous on the trace. -/
private theorem cycleIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (C : Cycle)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Cycle.trace C)) :
    Cycle.integral (fun z ↦ ∑ i ∈ s, f i z) C = ∑ i ∈ s, Cycle.integral (f i) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Cycle.integral_smul (0 : ℂ) (fun _ ↦ (0 : ℂ)) C
  | insert i s hi ih =>
    have hfs : ContinuousOn (fun z ↦ ∑ k ∈ s, f k z) (Cycle.trace C) :=
      continuousOn_sum s f (Cycle.trace C) fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert hi]
    rw [Cycle.integral_add (hf i (Finset.mem_insert_self i s)) hfs,
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- If `harmonicPeriod u C` equals `∑ j, c j * (Cycle.windingNumber (a j) C).re` on a cycle
`C` in `Ω`, then the cycle integral of `harmonicComplexPartial u - ∑ j, c j / (z - a j)`
vanishes. -/
private theorem cycleIntegral_sub_log_deriv_eq_zero {u : ℂ → ℝ} {Ω : Set ℂ} {N : ℕ}
    {a : Fin N → ℂ} (hu : HarmonicOnNhd u Ω) (ha : ∀ j, a j ∉ Ω) {c : Fin N → ℝ}
    {C : Cycle} (hC : Cycle.IsIn C Ω)
    (hper : harmonicPeriod u C = ∑ j : Fin N, c j * (Cycle.windingNumber (a j) C).re) :
    Cycle.integral (fun z ↦ harmonicComplexPartial u z - ∑ j : Fin N, (c j : ℂ) / (z - a j))
      C = 0 := by
  have haC : ∀ j : Fin N, a j ∉ Cycle.trace C := fun j h ↦ ha j (Cycle.isIn_iff.mp hC h)
  have hcont_u : ContinuousOn (harmonicComplexPartial u) (Cycle.trace C) :=
    (continuousOn_harmonicComplexPartial hu).mono (Cycle.isIn_iff.mp hC)
  have hcont_term : ∀ j : Fin N, ContinuousOn (fun z ↦ (c j : ℂ) / (z - a j)) (Cycle.trace C) :=
    fun j z hz ↦ by
      have hza : z - a j ≠ 0 := sub_ne_zero.mpr fun h ↦ ha j (h ▸ Cycle.isIn_iff.mp hC hz)
      exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        hza).continuousWithinAt
  have hcont_sum : ContinuousOn (fun z ↦ ∑ j : Fin N, (c j : ℂ) / (z - a j)) (Cycle.trace C) :=
    continuousOn_sum Finset.univ (fun j z ↦ (c j : ℂ) / (z - a j)) (Cycle.trace C)
      fun j _ ↦ hcont_term j
  rw [Cycle.integral_sub hcont_u hcont_sum,
    cycleIntegral_sum Finset.univ (fun j z ↦ (c j : ℂ) / (z - a j)) C fun j _ ↦ hcont_term j,
    cycleIntegral_harmonicComplexPartial_eq hu hC, hper]
  have hterm_int : ∀ j : Fin N,
      Cycle.integral (fun z ↦ (c j : ℂ) / (z - a j)) C =
        2 * (Real.pi : ℂ) * Complex.I * ((c j * (Cycle.windingNumber (a j) C).re : ℝ) : ℂ) := by
    intro j
    have heq : (fun z ↦ (c j : ℂ) / (z - a j)) = fun z ↦ (c j : ℂ) • (z - a j)⁻¹ := by
      ext z
      rw [smul_eq_mul, div_eq_mul_inv]
    rw [heq, Cycle.integral_smul, smul_eq_mul]
    have hwind := Cycle.windingNumber_eq_integral_of_not_mem_trace C (haC j)
    have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
    have hw_real : Cycle.windingNumber (a j) C = ((Cycle.windingNumber (a j) C).re : ℂ) := by
      rw [← windingInt_cast_eq (haC j)]
      simp
    have hint_w : Cycle.integral (fun z ↦ (z - a j)⁻¹) C =
        2 * (Real.pi : ℂ) * Complex.I * Cycle.windingNumber (a j) C := by
      rw [hwind, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    rw [hw_real] at hint_w
    rw [hint_w, Complex.ofReal_mul]
    ring
  simp_rw [hterm_int]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, sub_self]

/-- **Existence of logarithmic flux weights.** Given `u` harmonic on an open set `Ω` and points
`a : Fin N → ℂ` outside `Ω` hitting every bounded connected component of `Ωᶜ`, there exist
real weights `c : Fin N → ℝ` cancelling every period of `Complex.harmonicComplexPartial u` along
cycles in `Ω`. -/
theorem exists_fluxWeights_harmonicPeriod_eq {u : ℂ → ℝ} {Ω : Set ℂ} {N : ℕ} {a : Fin N → ℂ}
    (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω) (ha : ∀ j, a j ∉ Ω)
    (hcomp : ∀ w ∈ Ωᶜ, ¬ IsBounded (connectedComponentIn Ωᶜ w) ∨
      ∃ j : Fin N, a j ∈ connectedComponentIn Ωᶜ w) :
    ∃ c : Fin N → ℝ, ∀ C : Cycle, Cycle.IsIn C Ω →
      harmonicPeriod u C = ∑ j : Fin N, c j * (Cycle.windingNumber (a j) C).re ∧
      Cycle.integral (fun z ↦ harmonicComplexPartial u z - ∑ j : Fin N, (c j : ℂ) / (z - a j))
        C = 0 := by
  classical
  let W : cycleSubgroup Ω → Fin N → ℚ := fun C j ↦ (windingInt (a j) C.val : ℚ)
  let S : Submodule ℚ (Fin N → ℚ) := Submodule.span ℚ (Set.range W)
  obtain ⟨b, hb_mem, hb_span, hb_indep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range W)
  let d : ℕ := Module.finrank ℚ S
  choose C_basis hC_basis using hb_mem
  let B : Module.Basis (Fin d) ℚ (Submodule.span ℚ (Set.range b)) := Module.Basis.span hb_indep
  let φ₀ : Submodule.span ℚ (Set.range b) →ₗ[ℚ] ℝ :=
    B.constr ℚ fun i ↦ harmonicPeriod u (C_basis i).val
  obtain ⟨φ, hφ_ext⟩ := LinearMap.exists_extend φ₀
  have hφ_basis : ∀ i : Fin d, φ (W (C_basis i)) = harmonicPeriod u (C_basis i).val := fun i ↦ by
    have hBi : (B i : Fin N → ℚ) = W (C_basis i) := by
      rw [Module.Basis.coe_span_apply, hC_basis i]
    have hval := DFunLike.congr_fun hφ_ext (B i)
    simpa [φ₀, LinearMap.comp_apply, hBi] using hval
  let c : Fin N → ℝ := fun j ↦ φ (Pi.single j 1)
  have hφ_eval : ∀ v : Fin N → ℚ, φ v = ∑ j : Fin N, (v j : ℝ) * c j := fun v ↦ by
    have hv : ∑ j : Fin N, v j • Pi.single j (1 : ℚ) = v := by
      simpa [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℚ (Fin N)).sum_repr v
    conv_lhs => rw [← hv]
    simp only [map_sum, map_smul, Rat.smul_def, c]
  refine ⟨c, fun C hC ↦ ?_⟩
  let C_sub : cycleSubgroup Ω := ⟨C, hC⟩
  have hWC_mem : W C_sub ∈ Submodule.span ℚ (Set.range b) := by
    rw [hb_span]
    exact Submodule.subset_span ⟨C_sub, rfl⟩
  let q : Fin d → ℚ := fun i ↦ B.repr ⟨W C_sub, hWC_mem⟩ i
  have hWC_eq : W C_sub = ∑ i : Fin d, q i • W (C_basis i) := by
    have hsum := congrArg Subtype.val (B.sum_repr ⟨W C_sub, hWC_mem⟩)
    have hsub := map_sum (Submodule.span ℚ (Set.range b)).subtype
      (fun i ↦ B.repr ⟨W C_sub, hWC_mem⟩ i • B i) Finset.univ
    simp only [Submodule.coe_subtype, SetLike.val_smul, B, Module.Basis.coe_span_apply,
      ← hC_basis] at hsub
    exact hsum.symm.trans hsub
  let D : ℕ := ∏ i : Fin d, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let k : Fin d → ℤ := fun i ↦ (q i).num * ↑(D / (q i).den)
  have hk_eq : ∀ i : Fin d, ((k i : ℤ) : ℚ) = (D : ℚ) * q i := fun i ↦ by
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
    simp only [k, Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [← Rat.num_div_den (q i)]
    rw [← Nat.mul_div_cancel' hdvd, Nat.mul_div_cancel_left _ (q i).pos]
    push_cast
    field_simp [hden_ne]
  let S_sub : cycleSubgroup Ω := ∑ i : Fin d, k i • C_basis i
  let C'_sub : cycleSubgroup Ω := (D : ℤ) • C_sub - S_sub
  have hS_coe : S_sub.val = ∑ i : Fin d, k i • (C_basis i).val := by
    simp [S_sub]
  have hC'_coe : C'_sub.val = (D : ℤ) • C - S_sub.val := by
    simp [C'_sub, C_sub]
  have haC : ∀ j : Fin N, a j ∉ Cycle.trace C := fun j h ↦ ha j (Cycle.isIn_iff.mp hC h)
  have hwind_C' : ∀ j : Fin N, Cycle.windingNumber (a j) C'_sub.val = 0 := fun j ↦ by
    have haC_basis : ∀ i : Fin d, a j ∉ Cycle.trace (C_basis i).val := fun i h ↦
      ha j (Cycle.isIn_iff.mp (C_basis i).property h)
    have haDC : a j ∉ Cycle.trace ((D : ℤ) • C) := by
      rw [Cycle.trace_zsmul C (Int.natCast_ne_zero.mpr hD_pos.ne')]
      exact haC j
    have haS : a j ∉ Cycle.trace S_sub.val := fun h ↦ ha j (Cycle.isIn_iff.mp S_sub.property h)
    have h_basis_avoid : ∀ i ∈ Finset.univ, a j ∉ Cycle.trace (k i • (C_basis i).val) := fun i _ h ↦
      ha j (Cycle.isIn_iff.mp ((C_basis i).property.zsmul (k i)) h)
    have hw_int : windingInt (a j) C'_sub.val = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [hC'_coe, windingInt_sub haDC haS, windingInt_zsmul (haC j), hS_coe,
        windingInt_sum Finset.univ (fun i ↦ k i • (C_basis i).val) h_basis_avoid]
      simp_rw [fun i ↦ windingInt_zsmul (haC_basis i) (k i)]
      push_cast
      simp_rw [hk_eq]
      have hj := congrFun hWC_eq j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, W, C_sub] at hj
      rw [hj, Finset.mul_sum]
      simp only [mul_assoc, sub_self]
    have haC' : a j ∉ Cycle.trace C'_sub.val := fun h ↦ ha j (Cycle.isIn_iff.mp C'_sub.property h)
    rw [← windingInt_cast_eq haC', hw_int, Int.cast_zero]
  have hnull : Cycle.IsNullHomologous C'_sub.val Ω :=
    isNullHomologous_of_forall_windingNumber_eq_zero hcomp C'_sub.property hwind_C'
  have hint_zero : Cycle.integral (harmonicComplexPartial u) C'_sub.val = 0 :=
    Cycle.homologyCauchyTheorem hΩ C'_sub.property
      (differentiableOn_harmonicComplexPartial hu) hnull
  have hper_zero : harmonicPeriod u C'_sub.val = 0 := by
    simp [harmonicPeriod, hint_zero]
  have hper_eq : harmonicPeriod u C = ∑ j : Fin N, c j * (Cycle.windingNumber (a j) C).re := by
    rw [hC'_coe, harmonicPeriod_sub, harmonicPeriod_zsmul, hS_coe, harmonicPeriod_sum] at hper_zero
    simp_rw [harmonicPeriod_zsmul] at hper_zero
    push_cast at hper_zero
    have hD_per : (D : ℝ) * harmonicPeriod u C =
        ∑ i : Fin d, (k i : ℝ) * harmonicPeriod u (C_basis i).val := by
      linarith
    have hq_real : ∀ i : Fin d, (k i : ℝ) / (D : ℝ) = (q i : ℝ) := fun i ↦ by
      have hcast := congrArg (fun r : ℚ ↦ (r : ℝ)) (hk_eq i)
      push_cast at hcast
      rw [hcast, mul_div_cancel_left₀ _ hD_ne]
    have hper_q : harmonicPeriod u C =
      ∑ i : Fin d, (q i : ℝ) * harmonicPeriod u (C_basis i).val := by
      calc harmonicPeriod u C = ((D : ℝ) * harmonicPeriod u C) / (D : ℝ) := by
            rw [mul_div_cancel_left₀ _ hD_ne]
        _ = (∑ i : Fin d, (k i : ℝ) * harmonicPeriod u (C_basis i).val) / (D : ℝ) := by
            rw [hD_per]
        _ = ∑ i : Fin d, ((k i : ℝ) / (D : ℝ)) * harmonicPeriod u (C_basis i).val := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin d, (q i : ℝ) * harmonicPeriod u (C_basis i).val := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hq_real i]
    rw [hper_q]
    calc ∑ i : Fin d, (q i : ℝ) * harmonicPeriod u (C_basis i).val
        = ∑ i : Fin d, (q i : ℝ) * φ (W (C_basis i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hφ_basis i]
      _ = φ (∑ i : Fin d, q i • W (C_basis i)) := by
            simp [map_sum, map_smul, Rat.smul_def]
      _ = φ (W C_sub) := by rw [← hWC_eq]
      _ = ∑ j : Fin N, (W C_sub j : ℝ) * c j := hφ_eval (W C_sub)
      _ = ∑ j : Fin N, c j * (Cycle.windingNumber (a j) C).re := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hw_re : (W C_sub j : ℝ) = (Cycle.windingNumber (a j) C).re := by
              have hcast := windingInt_cast_eq (haC j)
              have hre := congrArg Complex.re hcast
              simpa [W, C_sub] using hre
            rw [hw_re, mul_comm]
  exact ⟨hper_eq, cycleIntegral_sub_log_deriv_eq_zero hu ha hC hper_eq⟩

end HomologyAndWeights

section MainTheorems

/-- **Axler's Logarithmic Conjugation Theorem.** Let `Ω ⊆ ℂ` be an open set, `u : ℂ → ℝ` be
harmonic on `Ω`, and `a : Fin N → ℂ` be points outside `Ω` such that every point of `Ωᶜ` either
lies in an unbounded connected component of `Ωᶜ` or in the same connected component of `Ωᶜ` as
some `a j`. Then there exist a holomorphic function `f : ℂ → ℂ` on `Ω` and real constants
`c : Fin N → ℝ` such that
`u z = (f z).re + ∑ j : Fin N, c j * Real.log ‖z - a j‖` for all `z ∈ Ω`. -/
theorem exists_analyticOnNhd_re_add_log_norm_eq
    {u : ℂ → ℝ} {Ω : Set ℂ} {N : ℕ} {a : Fin N → ℂ}
    (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω) (ha : ∀ j, a j ∉ Ω)
    (hcomp : ∀ w ∈ Ωᶜ, ¬ IsBounded (connectedComponentIn Ωᶜ w) ∨
      ∃ j : Fin N, a j ∈ connectedComponentIn Ωᶜ w) :
    ∃ (f : ℂ → ℂ) (c : Fin N → ℝ), AnalyticOnNhd ℂ f Ω ∧
      ∀ z ∈ Ω, u z = (f z).re + ∑ j : Fin N, c j * Real.log ‖z - a j‖ := by
  obtain ⟨c, hc⟩ := exists_fluxWeights_harmonicPeriod_eq hΩ hu ha hcomp
  let g : ℂ → ℂ := fun z ↦ harmonicComplexPartial u z - ∑ j : Fin N, (c j : ℂ) / (z - a j)
  have hg_diff : DifferentiableOn ℂ g Ω := by
    refine (differentiableOn_harmonicComplexPartial hu).sub
      (DifferentiableOn.fun_sum fun j _ z hz ↦ ?_)
    have hza : z - a j ≠ 0 := sub_ne_zero.mpr fun h ↦ ha j (h ▸ hz)
    exact ((differentiableAt_const _).div (differentiableAt_id.sub_const (a j))
      hza).differentiableWithinAt
  have hex : Complex.IsExactOn g Ω := by
    refine TauCeti.Contour.isExactOn_of_forall_closed_integral_eq_zero hΩ hg_diff.continuousOn
      fun γ a₀ b₀ hγ hγΩ hclosed ↦ ?_
    let C : Cycle := FreeAddCommGroup.of
      (AbsolutelyContinuousClosedCurve.of γ hγ.absolutelyContinuousOnInterval hclosed)
    have hC_in : Cycle.IsIn C Ω :=
      (Cycle.isIn_of_raw_iff γ hγ.absolutelyContinuousOnInterval hclosed Ω).mpr hγΩ
    rw [← Cycle.integral_of_raw γ hγ.absolutelyContinuousOnInterval hclosed g]
    exact (hc C hC_in).2
  obtain ⟨F, hF⟩ := hex
  let h : ℂ → ℝ := fun z ↦ u z - (F z).re - ∑ j : Fin N, c j * Real.log ‖z - a j‖
  have hh_deriv : ∀ z ∈ Ω, HasFDerivAt h 0 z := fun z hz ↦ by
    have hudiff : DifferentiableAt ℝ u z := (hu z hz).1.differentiableAt two_ne_zero
    have hF_re : HasFDerivAt (fun w ↦ (F w).re)
        (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (g z)).restrictScalars ℝ)) z :=
      Complex.reCLM.hasFDerivAt.comp z ((hF z hz).hasFDerivAt.restrictScalars ℝ)
    have hlog_sum : HasFDerivAt (fun w ↦ ∑ j : Fin N, c j * Real.log ‖w - a j‖)
        (∑ j : Fin N, c j • (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (z - a j)⁻¹).restrictScalars ℝ))) z := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hza : z ≠ a j := fun hza ↦ ha j (hza ▸ hz)
      have hmul : (fun w ↦ c j * Real.log ‖w - a j‖) = c j • fun w ↦ Real.log ‖w - a j‖ := rfl
      rw [hmul]
      exact (hasFDerivAt_log_norm_sub hza).const_smul (c j)
    have hsub := (hudiff.hasFDerivAt.sub hF_re).sub hlog_sum
    convert hsub using 1
    ext v
    simp only [zero_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Complex.reCLM_apply]
    rw [fderiv_real_apply_eq_re_mul_harmonicComplexPartial u z v]
    have hgv : (v * g z).re = (v * harmonicComplexPartial u z).re -
        ∑ j : Fin N, c j * (v * (z - a j)⁻¹).re := by
      simp only [g, mul_sub, Complex.sub_re, Finset.mul_sum, Complex.re_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hmul : v * ((c j : ℂ) / (z - a j)) = (c j : ℂ) * (v * (z - a j)⁻¹) := by ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  have hh_loc : ∀ z₀ ∈ Ω, ∀ᶠ w in 𝓝 z₀, h w = h z₀ := fun z₀ hz₀ ↦ by
    have hh_diff : DifferentiableOn ℝ h Ω :=
      fun z hz ↦ (hh_deriv z hz).differentiableAt.differentiableWithinAt
    have hh_fderiv : Ω.EqOn (fderiv ℝ h) 0 := fun z hz ↦ (hh_deriv z hz).fderiv
    have hopen := hΩ.isOpen_inter_preimage_of_fderiv_eq_zero hh_diff hh_fderiv {h z₀}
    exact Filter.eventually_of_mem (hopen.mem_nhds ⟨hz₀, rfl⟩) fun w hw ↦ hw.2
  let f : ℂ → ℂ := fun z ↦ F z + (h z : ℂ)
  have hf_diff : DifferentiableOn ℂ f Ω := fun z₀ hz₀ ↦ by
    have hloc : f =ᶠ[𝓝 z₀] fun z ↦ F z + (h z₀ : ℂ) := by
      filter_upwards [hh_loc z₀ hz₀] with w hw
      simp [f, hw]
    exact (((hF z₀ hz₀).differentiableAt.add_const (h z₀ : ℂ)).congr_of_eventuallyEq
      hloc).differentiableWithinAt
  refine ⟨f, c, hf_diff.analyticOnNhd hΩ, fun z hz ↦ ?_⟩
  simp only [f, h, Complex.add_re, Complex.ofReal_re]
  ring

/-- **Harmonic conjugates on planar domains without holes.** If `Ω ⊆ ℂ` is open and every
connected component of `Ωᶜ` is unbounded (`TauCeti.filledHull Ω ⊆ Ω`), then every real-valued
harmonic function on `Ω` is the real part of a holomorphic function on `Ω`. -/
theorem exists_analyticOnNhd_re_eq_of_harmonicOnNhd_of_filledHull_subset
    {u : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hUf : filledHull Ω ⊆ Ω)
    (hu : HarmonicOnNhd u Ω) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Ω ∧ ∀ z ∈ Ω, u z = (f z).re := by
  have hcomp : ∀ w ∈ Ωᶜ, ¬ IsBounded (connectedComponentIn Ωᶜ w) ∨
      ∃ j : Fin 0, Fin.elim0 j ∈ connectedComponentIn Ωᶜ w := fun w hw ↦
    Or.inl fun hb ↦ hw (hUf (TauCeti.mem_filledHull_iff.mpr hb))
  obtain ⟨f, _, hf, heq⟩ := exists_analyticOnNhd_re_add_log_norm_eq
    (a := (Fin.elim0 : Fin 0 → ℂ)) hΩ hu (fun j ↦ j.elim0) hcomp
  exact ⟨f, hf, fun z hz ↦ by simpa using heq z hz⟩

/-- **Non-vacuity witness on an annulus.** On `Ω = {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}`, `0 ∉ Ω` hits
the unique bounded complementary component, `z ↦ Real.log ‖z‖` is harmonic on `Ω`, and it is not
the real part of any holomorphic function on `Ω`, showing that the logarithmic terms in
`Complex.exists_analyticOnNhd_re_add_log_norm_eq` are genuinely needed. -/
theorem exists_not_re_analyticOnNhd_annulus :
    let Ω : Set ℂ := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}
    IsOpen Ω ∧
      (0 : ℂ) ∉ Ω ∧
      (∀ w ∈ Ωᶜ, ¬ IsBounded (connectedComponentIn Ωᶜ w) ∨
        (0 : ℂ) ∈ connectedComponentIn Ωᶜ w) ∧
      HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z‖) Ω ∧
      ¬ ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Ω ∧ ∀ z ∈ Ω, Real.log ‖z‖ = (f z).re := by
  intro Ω
  have hΩ : IsOpen Ω :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have h0 : (0 : ℂ) ∉ Ω := by
    intro h
    have : (1 : ℝ) < 0 := by simpa using h.1
    linarith
  have hcomp : ∀ w ∈ Ωᶜ, ¬ IsBounded (connectedComponentIn Ωᶜ w) ∨
      (0 : ℂ) ∈ connectedComponentIn Ωᶜ w := by
    intro w hw
    have hw' : ‖w‖ ≤ 1 ∨ 2 ≤ ‖w‖ := by
      by_contra hcon
      push Not at hcon
      exact hw hcon
    rcases hw' with hw1 | hw2
    · right
      have hsub : closedBall (0 : ℂ) 1 ⊆ Ωᶜ := fun z hz hΩz ↦ by
        rw [mem_closedBall, dist_zero_right] at hz
        exact absurd hΩz.1 (not_lt.mpr hz)
      have hcc : closedBall (0 : ℂ) 1 ⊆ connectedComponentIn Ωᶜ w :=
        (convex_closedBall (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
          (mem_closedBall.mpr (by simpa using hw1)) hsub
      exact hcc (mem_closedBall_self zero_le_one)
    · left
      let S : Set ℂ := {z : ℂ | 2 ≤ ‖z‖}
      have hS_eq : S = Complex.exp '' {s : ℂ | Real.log 2 ≤ s.re} := by
        ext z
        constructor
        · intro hz
          have hz0 : z ≠ 0 := by
            intro h
            have h2 : (2 : ℝ) ≤ ‖z‖ := hz
            rw [h, norm_zero] at h2
            linarith
          refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
          rw [Set.mem_ofPred_eq, Complex.log_re]
          exact Real.log_le_log (by norm_num) hz
        · rintro ⟨s, hs, rfl⟩
          rw [Set.mem_ofPred_eq, Complex.norm_exp]
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp s.re := Real.exp_le_exp.mpr hs
      have hconv : Convex ℝ {s : ℂ | Real.log 2 ≤ s.re} := by
        intro s₁ hs₁ s₂ hs₂ a b ha hb hab
        rw [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.real_smul,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        calc Real.log 2 = (a + b) * Real.log 2 := by rw [hab, one_mul]
          _ = a * Real.log 2 + b * Real.log 2 := by ring
          _ ≤ a * s₁.re + b * s₂.re :=
            add_le_add (mul_le_mul_of_nonneg_left hs₁ ha) (mul_le_mul_of_nonneg_left hs₂ hb)
      have hS_pre : IsPreconnected S := by
        rw [hS_eq]
        exact hconv.isPreconnected.image _ Complex.continuous_exp.continuousOn
      have hS_sub : S ⊆ Ωᶜ := fun z hz hΩz ↦ by
        have h2 : (2 : ℝ) ≤ ‖z‖ := hz
        linarith [hΩz.2]
      have hS_cc : S ⊆ connectedComponentIn Ωᶜ w :=
        hS_pre.subset_connectedComponentIn hw2 hS_sub
      intro hb
      obtain ⟨R, hR⟩ := hb.subset_ball (0 : ℂ)
      let n : ℕ := Nat.ceil (max R 2) + 1
      have hn2 : (2 : ℝ) ≤ n := by
        have : (2 : ℝ) ≤ max R 2 := le_max_right R 2
        have hn_ge : max R 2 + 1 ≤ (n : ℝ) := by
          simpa [n] using add_le_add_left (Nat.le_ceil (max R 2)) 1
        linarith
      have hmem : ((n : ℝ) : ℂ) ∈ S := by
        simp [S, hn2]
      have hlt : ‖((n : ℝ) : ℂ)‖ < R := by
        simpa [dist_zero_right] using hR (hS_cc hmem)
      have hn_gt : R < (n : ℝ) := by
        have : R ≤ max R 2 := le_max_left R 2
        have hn_ge : max R 2 + 1 ≤ (n : ℝ) := by
          simpa [n] using add_le_add_left (Nat.le_ceil (max R 2)) 1
        linarith
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)]
        at hlt
      linarith
  have hharm : HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z‖) Ω := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
    exact analyticAt_id.harmonicAt_log_norm hz0
  refine ⟨hΩ, h0, hcomp, hharm, ?_⟩
  rintro ⟨f, hf_an, hf_re⟩
  let γ : ℝ → ℂ := circleMap 0 (3 / 2)
  have hγ_mem : ∀ t : ℝ, γ t ∈ Ω := fun t ↦ by
    have hnorm : ‖γ t‖ = 3 / 2 := by
      simp [γ, circleMap]
    exact ⟨by linarith, by linarith⟩
  have hderiv_eq : ∀ z ∈ Ω, deriv f z = z⁻¹ := fun z hz ↦ by
    have hf_diff : DifferentiableAt ℂ f z := (hf_an z hz).differentiableAt
    have h_ev : (fun w ↦ (f w).re) =ᶠ[𝓝 z] fun w ↦ Real.log ‖w‖ := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact (hf_re w hw).symm
    have hz0 : z ≠ 0 := fun h ↦ h0 (h ▸ hz)
    have hp := harmonicComplexPartial_re_eq_deriv hf_diff h_ev
    have hlog := harmonicComplexPartial_log_norm_sub (a := 0) hz0
    simp only [sub_zero] at hlog
    rw [← hp, hlog]
  have hint_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv γ t • deriv f (γ t) = 0 := by
    refine TauCeti.Contour.integral_deriv_smul_comp_eq_zero_of_hasDerivAt_of_closed
      (G := f) ?_ ?_ ?_ ?_ ?_
    · exact (hf_an.continuousOn.comp (continuous_circleMap 0 (3 / 2)).continuousOn
        fun t _ ↦ hγ_mem t)
    · intro t _
      exact (differentiable_circleMap 0 (3 / 2) t)
    · intro t _
      exact ((hf_an (γ t) (hγ_mem t)).differentiableAt).hasDerivAt
    · have hcont_deriv : Continuous (fun t ↦ deriv f (γ t)) := by
        rw [continuous_iff_continuousAt]
        intro t
        have hf'_diff : DifferentiableAt ℂ (deriv f) (γ t) :=
          ((hf_an.differentiableOn.deriv hΩ) (γ t) (hγ_mem t)).differentiableAt
            (hΩ.mem_nhds (hγ_mem t))
        exact hf'_diff.continuousAt.comp (continuous_circleMap 0 (3 / 2)).continuousAt
      exact ((Complex.continuous_deriv_circleMap 0 (3 / 2)).smul hcont_deriv).intervalIntegrable _ _
    · simpa [γ] using (periodic_circleMap 0 (3 / 2) 0).symm
  have hint_inv : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv γ t • deriv f (γ t) =
      2 * (Real.pi : ℂ) * Complex.I := by
    have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv γ t • deriv f (γ t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 (3 / 2)) t /
          (circleMap 0 (3 / 2) t - 0) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [smul_eq_mul, hderiv_eq (γ t) (hγ_mem t), sub_zero, div_eq_mul_inv]
    rw [hcongr]
    have hwc := TauCeti.Contour.windingNumber_circle (c := 0) (r := 3 / 2) (by norm_num)
    have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
    rw [← mul_one (2 * (Real.pi : ℂ) * Complex.I), ← hwc, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  rw [hint_zero] at hint_inv
  exact Complex.two_pi_I_ne_zero hint_inv.symm

end MainTheorems

end Complex

end
