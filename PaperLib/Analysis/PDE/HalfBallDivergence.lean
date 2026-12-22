/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Geometry.Euclidean.Volume.Polar
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Divergence theorem and Green's first identity on a Euclidean half-ball

Let `E` be a finite-dimensional real inner product space of dimension `n ≥ 2`, `ν : E` a unit
vector, and `R > 0`. This module establishes the divergence theorem on the open half-ball
`B_R^+ = Metric.ball 0 R ∩ {x | 0 < ⟪x, ν⟫_ℝ}`, whose boundary splits into the curved
hemisphere `Metric.sphere 0 R ∩ {x | 0 < ⟪x, ν⟫_ℝ}` with outward unit normal `R⁻¹ • x` and the
flat equatorial disk `Metric.ball 0 R ∩ {x | ⟪x, ν⟫_ℝ = 0}` with outward unit normal `-ν`.

To reduce the half-ball divergence theorem to the global half-space divergence theorem
(`TauCeti.setIntegral_setOf_inner_lt_trace_fderiv`), we construct explicit Hestenes–Seeley
three-term reflection extensions of `C¹` and `C²` maps from the closed half-space
`{x | 0 ≤ ⟪x, ν⟫_ℝ}` to all of `E`, together with smooth radial and annular cutoffs carrying
explicit `C / R` gradient bounds. Applying the divergence theorem to `v • ∇u` and `g • x` yields
Green's first identity and the radial divergence identity on `B_R^+`.

## Main declarations

* `EllipticPDE.exists_contDiff_one_eqOn_closedHalfSpace`,
  `EllipticPDE.exists_contDiff_two_eqOn_closedHalfSpace`: global `C¹` and `C²` Hestenes–Seeley
  reflection extensions from a closed half-space `{x | 0 ≤ ⟪x, ν⟫_ℝ}`.
* `EllipticPDE.exists_smooth_radial_ball_cutoff`, `EllipticPDE.exists_annular_radial_cutoff`: smooth
  compactly supported radial and annular cutoffs with universal `C / R` gradient bounds.
* `EllipticPDE.integral_trace_fderiv_halfBall`: the divergence theorem on `B_R^+` for `C¹` vector
  fields on the closed half-space.
* `EllipticPDE.integral_mul_laplacian_halfBall`,
  `EllipticPDE.integral_mul_laplacian_halfBall_of_contDiff`: Green's first identity on `B_R^+`.
* `EllipticPDE.integral_inner_self_gradient_halfBall`: the radial divergence identity
  `∫_{B_R^+} ⟪x, ∇g x⟫ = -n ∫_{B_R^+} g + R ∫_{∂^+ B_R^+} g dμHE[n - 1]`.

## References

* Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi, *On the Classification of Stable Solutions of some
  elliptic equations in half-space*, arXiv:2107.04999 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff Gradient InnerProductSpace

namespace EllipticPDE

/-! ### Hestenes–Seeley half-space extensions -/

section HalfSpaceExtension

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The linear reflection/scaling map `x ↦ x + ((k - 1) * ⟪x, ν⟫_ℝ) • ν` across the hyperplane
`{x | ⟪x, ν⟫_ℝ = 0}`, scaling the normal component by `k` and fixing `{x | ⟪x, ν⟫_ℝ = 0}`. -/
private def halfSpaceReflectCLM (ν : E) (k : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E +
    ((k - 1) • (innerSL ℝ ν)).smulRight ν

private lemma halfSpaceReflectCLM_apply (ν : E) (k : ℝ) (x : E) :
    halfSpaceReflectCLM ν k x = x + ((k - 1) * ⟪x, ν⟫_ℝ) • ν := by
  simp [halfSpaceReflectCLM, real_inner_comm]

private lemma inner_halfSpaceReflectCLM {ν : E} (hν : ‖ν‖ = 1) (k : ℝ) (x : E) :
    ⟪halfSpaceReflectCLM ν k x, ν⟫_ℝ = k * ⟪x, ν⟫_ℝ := by
  rw [halfSpaceReflectCLM_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hν]
  ring

private lemma halfSpaceReflectCLM_of_inner_eq_zero {ν : E} (k : ℝ) {x : E}
    (hx : ⟪x, ν⟫_ℝ = 0) :
    halfSpaceReflectCLM ν k x = x := by
  simp [halfSpaceReflectCLM_apply, hx]

private lemma halfSpaceReflectCLM_decomp {ν : E} (k : ℝ) (v : E) :
    halfSpaceReflectCLM ν k v =
      (v - ⟪v, ν⟫_ℝ • ν) + (k * ⟪v, ν⟫_ℝ) • ν := by
  rw [halfSpaceReflectCLM_apply, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
  congr 2
  ring

private lemma convex_closedHalfSpace (ν : E) : Convex ℝ {x : E | 0 ≤ ⟪x, ν⟫_ℝ} := by
  intro x hx y hy a b ha hb _
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  positivity

private lemma uniqueDiffOn_closedHalfSpace {ν : E} (hν : ‖ν‖ = 1) :
    UniqueDiffOn ℝ {x : E | 0 ≤ ⟪x, ν⟫_ℝ} := by
  refine uniqueDiffOn_convex (convex_closedHalfSpace ν) ⟨ν, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset
    ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).mem_nhds ?_)
    (fun y hy ↦ mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le)
  simp [hν]

/-- Gluing two functions on the closed half-spaces `{0 ≤ ⟪x, ν⟫}` and `{⟪x, ν⟫ ≤ 0}` whose values
and derivatives match on the hyperplane `{⟪x, ν⟫ = 0}` yields a globally differentiable map. -/
private lemma hasFDerivAt_if_inner_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ν : E) {g₁ g₂ : E → H} {Dg₁ Dg₂ : E → E →L[ℝ] H}
    (hg₁ : ∀ x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ}, HasFDerivWithinAt g₁ (Dg₁ x) {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x)
    (hg₂ : ∀ x ∈ {y : E | ⟪y, ν⟫_ℝ ≤ 0}, HasFDerivWithinAt g₂ (Dg₂ x) {y : E | ⟪y, ν⟫_ℝ ≤ 0} x)
    (hval : ∀ x, ⟪x, ν⟫_ℝ = 0 → g₁ x = g₂ x)
    (hder : ∀ x, ⟪x, ν⟫_ℝ = 0 → Dg₁ x = Dg₂ x) (x : E) :
    HasFDerivAt (fun y ↦ if 0 ≤ ⟪y, ν⟫_ℝ then g₁ y else g₂ y)
      (if 0 ≤ ⟪x, ν⟫_ℝ then Dg₁ x else Dg₂ x) x := by
  rcases lt_trichotomy ⟪x, ν⟫_ℝ 0 with hx | hx | hx
  · simp only [ite_eq_right hx.not_ge]
    have hopen : IsOpen {y : E | ⟪y, ν⟫_ℝ < 0} :=
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hsub : {y : E | ⟪y, ν⟫_ℝ < 0} ⊆ {y : E | ⟪y, ν⟫_ℝ ≤ 0} :=
      fun _ hy ↦ mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le
    have h1 := ((hg₂ x (mem_ofPred_eq.mpr hx.le)).mono hsub).hasFDerivAt (hopen.mem_nhds hx)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact ite_eq_right hy.not_ge
  · have hx0 : 0 ≤ ⟪x, ν⟫_ℝ := hx.ge
    simp only [ite_eq_left hx0]
    have hpos : HasFDerivWithinAt (fun y ↦ if 0 ≤ ⟪y, ν⟫_ℝ then g₁ y else g₂ y)
        (Dg₁ x) {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x :=
      (hg₁ x (mem_ofPred_eq.mpr hx0)).congr (fun _ hy ↦ ite_eq_left hy) (ite_eq_left hx0)
    have hneg : HasFDerivWithinAt (fun y ↦ if 0 ≤ ⟪y, ν⟫_ℝ then g₁ y else g₂ y)
        (Dg₁ x) {y : E | ⟪y, ν⟫_ℝ ≤ 0} x := by
      rw [hder x hx]
      refine (hg₂ x (mem_ofPred_eq.mpr hx.le)).congr (fun y hy ↦ ?_) ?_
      · by_cases hy' : 0 ≤ ⟪y, ν⟫_ℝ
        · rw [ite_eq_left hy', hval y (le_antisymm hy hy')]
        · exact ite_eq_right hy'
      · rw [ite_eq_left hx0, hval x hx]
    have hunion : {y : E | 0 ≤ ⟪y, ν⟫_ℝ} ∪ {y : E | ⟪y, ν⟫_ℝ ≤ 0} = Set.univ := by
      ext y; simp [le_total 0 ⟪y, ν⟫_ℝ]
    simpa only [hunion, hasFDerivWithinAt_univ] using hpos.union hneg
  · simp only [ite_eq_left hx.le]
    have hopen : IsOpen {y : E | 0 < ⟪y, ν⟫_ℝ} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hsub : {y : E | 0 < ⟪y, ν⟫_ℝ} ⊆ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} :=
      fun _ hy ↦ mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le
    have h1 := ((hg₁ x (mem_ofPred_eq.mpr hx.le)).mono hsub).hasFDerivAt (hopen.mem_nhds hx)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact ite_eq_left hy.le

/-- Gluing two `C¹` functions on `{0 ≤ ⟪x, ν⟫}` and `{⟪x, ν⟫ ≤ 0}` with matching values and
derivatives on `{⟪x, ν⟫ = 0}` yields a globally `C¹` map. -/
private lemma contDiff_one_if_inner_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ν : E) {g₁ g₂ : E → H} {Dg₁ Dg₂ : E → E →L[ℝ] H}
    (hg₁ : ∀ x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ}, HasFDerivWithinAt g₁ (Dg₁ x) {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x)
    (hg₂ : ∀ x ∈ {y : E | ⟪y, ν⟫_ℝ ≤ 0}, HasFDerivWithinAt g₂ (Dg₂ x) {y : E | ⟪y, ν⟫_ℝ ≤ 0} x)
    (hDg₁ : ContinuousOn Dg₁ {y : E | 0 ≤ ⟪y, ν⟫_ℝ})
    (hDg₂ : ContinuousOn Dg₂ {y : E | ⟪y, ν⟫_ℝ ≤ 0})
    (hval : ∀ x, ⟪x, ν⟫_ℝ = 0 → g₁ x = g₂ x)
    (hder : ∀ x, ⟪x, ν⟫_ℝ = 0 → Dg₁ x = Dg₂ x) :
    ContDiff ℝ 1 (fun y ↦ if 0 ≤ ⟪y, ν⟫_ℝ then g₁ y else g₂ y) := by
  have hd := hasFDerivAt_if_inner_nonneg ν hg₁ hg₂ hval hder
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (fun y ↦ if 0 ≤ ⟪y, ν⟫_ℝ then g₁ y else g₂ y) =
      fun x ↦ if 0 ≤ ⟪x, ν⟫_ℝ then Dg₁ x else Dg₂ x := funext fun x ↦ (hd x).fderiv
  rw [hfeq, continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy ⟪x, ν⟫_ℝ 0 with hx | hx | hx
  · have hopen : IsOpen {y : E | ⟪y, ν⟫_ℝ < 0} :=
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hsub : {y : E | ⟪y, ν⟫_ℝ < 0} ⊆ {y : E | ⟪y, ν⟫_ℝ ≤ 0} :=
      fun _ hy ↦ mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le
    have h1 := (hDg₂ x (mem_ofPred_eq.mpr hx.le)).continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds hx) hsub)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact ite_eq_right hy.not_ge
  · have hx0 : 0 ≤ ⟪x, ν⟫_ℝ := hx.ge
    have hpos : ContinuousWithinAt (fun y ↦ if 0 ≤ ⟪y, ν⟫_ℝ then Dg₁ y else Dg₂ y)
        {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x :=
      (hDg₁ x (mem_ofPred_eq.mpr hx0)).congr (fun _ hy ↦ ite_eq_left hy) (ite_eq_left hx0)
    have hneg : ContinuousWithinAt (fun y ↦ if 0 ≤ ⟪y, ν⟫_ℝ then Dg₁ y else Dg₂ y)
        {y : E | ⟪y, ν⟫_ℝ ≤ 0} x := by
      refine (hDg₂ x (mem_ofPred_eq.mpr hx.le)).congr (fun y hy ↦ ?_) ?_
      · by_cases hy' : 0 ≤ ⟪y, ν⟫_ℝ
        · rw [ite_eq_left hy', hder y (le_antisymm hy hy')]
        · exact ite_eq_right hy'
      · rw [ite_eq_left hx0, hder x hx]
    have hunion : {y : E | 0 ≤ ⟪y, ν⟫_ℝ} ∪ {y : E | ⟪y, ν⟫_ℝ ≤ 0} = Set.univ := by
      ext y; simp [le_total 0 ⟪y, ν⟫_ℝ]
    have hu := hpos.union hneg
    rwa [hunion, continuousWithinAt_univ] at hu
  · have hopen : IsOpen {y : E | 0 < ⟪y, ν⟫_ℝ} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    have hsub : {y : E | 0 < ⟪y, ν⟫_ℝ} ⊆ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} :=
      fun _ hy ↦ mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le
    have h1 := (hDg₁ x (mem_ofPred_eq.mpr hx.le)).continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds hx) hsub)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact ite_eq_left hy.le

/-- First derivative of a reflected branch `x ↦ u (halfSpaceReflectCLM ν k x)` on `{⟪x, ν⟫ ≤ 0}`. -/
private def reflectBranchFDeriv (ν : E) (k : ℝ) (Du : E → E →L[ℝ] G) (x : E) : E →L[ℝ] G :=
  (Du (halfSpaceReflectCLM ν k x)).comp (halfSpaceReflectCLM ν k)

/-- Post-composition operator `L ↦ L.comp (halfSpaceReflectCLM ν k)` on `E →L[ℝ] G`. -/
private def postReflectCLM (ν : E) (k : ℝ) : (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E E G).flip (halfSpaceReflectCLM ν k)

/-- Second derivative of a reflected branch `x ↦ u (halfSpaceReflectCLM ν k x)`
on `{⟪x, ν⟫ ≤ 0}`. -/
private def reflectBranchSecondFDeriv (ν : E) (k : ℝ) (D2u : E → E →L[ℝ] E →L[ℝ] G) (x : E) :
    E →L[ℝ] E →L[ℝ] G :=
  (postReflectCLM ν k).comp ((D2u (halfSpaceReflectCLM ν k x)).comp (halfSpaceReflectCLM ν k))

private lemma reflectBranchSecondFDeriv_apply (ν : E) (k : ℝ) (D2u : E → E →L[ℝ] E →L[ℝ] G)
    (x v w : E) :
    reflectBranchSecondFDeriv ν k D2u x v w =
      D2u (halfSpaceReflectCLM ν k x) (halfSpaceReflectCLM ν k v) (halfSpaceReflectCLM ν k w) :=
  rfl

private lemma hasFDerivWithinAt_reflectBranch {ν : E} (hν : ‖ν‖ = 1) {k : ℝ} (hk : k ≤ 0)
    {u : E → G} {Du : E → E →L[ℝ] G}
    (hu : ∀ x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ}, HasFDerivWithinAt u (Du x) {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x)
    {x : E} (hx : x ∈ {y : E | ⟪y, ν⟫_ℝ ≤ 0}) :
    HasFDerivWithinAt (fun y ↦ u (halfSpaceReflectCLM ν k y))
      (reflectBranchFDeriv ν k Du x) {y : E | ⟪y, ν⟫_ℝ ≤ 0} x := by
  have hmaps :
      MapsTo (halfSpaceReflectCLM ν k) {y : E | ⟪y, ν⟫_ℝ ≤ 0} {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := by
    intro y hy
    simp only [mem_ofPred_eq, inner_halfSpaceReflectCLM hν]
    exact mul_nonneg_of_nonpos_of_nonpos hk hy
  exact (hu _ (hmaps hx)).comp x (halfSpaceReflectCLM ν k).hasFDerivWithinAt hmaps

private lemma hasFDerivWithinAt_reflectBranchFDeriv {ν : E} (hν : ‖ν‖ = 1) {k : ℝ} (hk : k ≤ 0)
    {Du : E → E →L[ℝ] G} {D2u : E → E →L[ℝ] E →L[ℝ] G}
    (hDu : ∀ x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ}, HasFDerivWithinAt Du (D2u x) {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x)
    {x : E} (hx : x ∈ {y : E | ⟪y, ν⟫_ℝ ≤ 0}) :
    HasFDerivWithinAt (reflectBranchFDeriv ν k Du)
      (reflectBranchSecondFDeriv ν k D2u x) {y : E | ⟪y, ν⟫_ℝ ≤ 0} x := by
  have hmaps :
      MapsTo (halfSpaceReflectCLM ν k) {y : E | ⟪y, ν⟫_ℝ ≤ 0} {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := by
    intro y hy
    simp only [mem_ofPred_eq, inner_halfSpaceReflectCLM hν]
    exact mul_nonneg_of_nonpos_of_nonpos hk hy
  have h1 : HasFDerivWithinAt (fun y ↦ Du (halfSpaceReflectCLM ν k y))
      ((D2u (halfSpaceReflectCLM ν k x)).comp (halfSpaceReflectCLM ν k))
      {y : E | ⟪y, ν⟫_ℝ ≤ 0} x :=
    (hDu _ (hmaps hx)).comp x (halfSpaceReflectCLM ν k).hasFDerivWithinAt hmaps
  exact (postReflectCLM ν k).hasFDerivAt.comp_hasFDerivWithinAt x h1

private lemma continuousOn_reflectBranchFDeriv {ν : E} (hν : ‖ν‖ = 1) {k : ℝ} (hk : k ≤ 0)
    {Du : E → E →L[ℝ] G} (hDu : ContinuousOn Du {y : E | 0 ≤ ⟪y, ν⟫_ℝ}) :
    ContinuousOn (reflectBranchFDeriv ν k Du) {y : E | ⟪y, ν⟫_ℝ ≤ 0} := by
  have hmaps :
      MapsTo (halfSpaceReflectCLM ν k) {y : E | ⟪y, ν⟫_ℝ ≤ 0} {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := by
    intro y hy
    simp only [mem_ofPred_eq, inner_halfSpaceReflectCLM hν]
    exact mul_nonneg_of_nonpos_of_nonpos hk hy
  exact (postReflectCLM ν k).continuous.comp_continuousOn
    (hDu.comp (halfSpaceReflectCLM ν k).continuous.continuousOn hmaps)

private lemma continuousOn_reflectBranchSecondFDeriv {ν : E} (hν : ‖ν‖ = 1) {k : ℝ} (hk : k ≤ 0)
    {D2u : E → E →L[ℝ] E →L[ℝ] G} (hD2u : ContinuousOn D2u {y : E | 0 ≤ ⟪y, ν⟫_ℝ}) :
    ContinuousOn (reflectBranchSecondFDeriv ν k D2u) {y : E | ⟪y, ν⟫_ℝ ≤ 0} := by
  have hmaps :
      MapsTo (halfSpaceReflectCLM ν k) {y : E | ⟪y, ν⟫_ℝ ≤ 0} {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := by
    intro y hy
    simp only [mem_ofPred_eq, inner_halfSpaceReflectCLM hν]
    exact mul_nonneg_of_nonpos_of_nonpos hk hy
  have hcomp : Continuous fun L : E →L[ℝ] E →L[ℝ] G ↦
      (postReflectCLM ν k).comp (L.comp (halfSpaceReflectCLM ν k)) :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] G) (E →L[ℝ] G) (postReflectCLM ν k)).continuous.comp
      ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] G)).flip (halfSpaceReflectCLM ν k)).continuous
  exact hcomp.comp_continuousOn (hD2u.comp (halfSpaceReflectCLM ν k).continuous.continuousOn hmaps)

/-- **Hestenes–Seeley `C¹` half-space extension.** Every `C¹` map on a closed half-space
`{x | 0 ≤ ⟪x, ν⟫_ℝ}` extends to a globally `C¹` map on `E`. -/
theorem exists_contDiff_one_eqOn_closedHalfSpace {ν : E} (hν : ‖ν‖ = 1) {u : E → G}
    (hu : ContDiffOn ℝ 1 u {x : E | 0 ≤ ⟪x, ν⟫_ℝ}) :
    ∃ uExt : E → G, ContDiff ℝ 1 uExt ∧ Set.EqOn uExt u {x : E | 0 ≤ ⟪x, ν⟫_ℝ} := by
  let Hpos := {x : E | 0 ≤ ⟪x, ν⟫_ℝ}
  have hudiff := uniqueDiffOn_closedHalfSpace hν
  let Du : E → E →L[ℝ] G := fderivWithin ℝ u Hpos
  have hu_fderiv : ∀ x ∈ Hpos, HasFDerivWithinAt u (Du x) Hpos x := fun x hx ↦
    ((hu.differentiableOn one_ne_zero) x hx).hasFDerivWithinAt
  have hDu_cont : ContinuousOn Du Hpos := hu.continuousOn_fderivWithin hudiff le_rfl
  let uneg : E → G := fun x ↦
    (3 : ℝ) • u (halfSpaceReflectCLM ν (-1) x) - (2 : ℝ) • u (halfSpaceReflectCLM ν (-2) x)
  refine ⟨fun x ↦ if 0 ≤ ⟪x, ν⟫_ℝ then u x else uneg x, ?_, fun x hx ↦ ite_eq_left hx⟩
  refine contDiff_one_if_inner_nonneg ν hu_fderiv
    (fun x hx ↦ ((hasFDerivWithinAt_reflectBranch hν (by norm_num) hu_fderiv hx).const_smul
      (3 : ℝ)).sub ((hasFDerivWithinAt_reflectBranch hν (by norm_num) hu_fderiv hx).const_smul
      (2 : ℝ)))
    hDu_cont
    (((continuousOn_reflectBranchFDeriv hν (by norm_num) hDu_cont).const_smul (3 : ℝ)).sub
      ((continuousOn_reflectBranchFDeriv hν (by norm_num) hDu_cont).const_smul (2 : ℝ)))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [uneg, halfSpaceReflectCLM_of_inner_eq_zero _ hx]
    module
  · ext v
    change Du x v = ((3 : ℝ) • reflectBranchFDeriv ν (-1) Du x -
      (2 : ℝ) • reflectBranchFDeriv ν (-2) Du x) v
    have hv : v = (v - ⟪v, ν⟫_ℝ • ν) + ⟪v, ν⟫_ℝ • ν := (sub_add_cancel v _).symm
    conv_lhs => rw [hv]
    simp only [reflectBranchFDeriv, halfSpaceReflectCLM_of_inner_eq_zero _ hx,
      sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      halfSpaceReflectCLM_decomp, map_add, map_smul]
    module

/-- **Hestenes–Seeley `C²` half-space extension.** Every `C²` map on a closed half-space
`{x | 0 ≤ ⟪x, ν⟫_ℝ}` extends to a globally `C²` map on `E` via the three-term reflection
`6 u(x_‖ - t ν) - 8 u(x_‖ - 2 t ν) + 3 u(x_‖ - 3 t ν)` for `t = ⟪x, ν⟫_ℝ < 0`. -/
theorem exists_contDiff_two_eqOn_closedHalfSpace {ν : E} (hν : ‖ν‖ = 1) {u : E → G}
    (hu : ContDiffOn ℝ 2 u {x : E | 0 ≤ ⟪x, ν⟫_ℝ}) :
    ∃ uExt : E → G, ContDiff ℝ 2 uExt ∧ Set.EqOn uExt u {x : E | 0 ≤ ⟪x, ν⟫_ℝ} := by
  let Hpos := {x : E | 0 ≤ ⟪x, ν⟫_ℝ}
  let Hneg := {x : E | ⟪x, ν⟫_ℝ ≤ 0}
  have hudiff := uniqueDiffOn_closedHalfSpace hν
  let Du : E → E →L[ℝ] G := fderivWithin ℝ u Hpos
  have hu_fderiv : ∀ x ∈ Hpos, HasFDerivWithinAt u (Du x) Hpos x := fun x hx ↦
    ((hu.differentiableOn (by norm_num)) x hx).hasFDerivWithinAt
  have hDu_cd : ContDiffOn ℝ 1 Du Hpos :=
    hu.fderivWithin hudiff (by norm_num)
  let D2u : E → E →L[ℝ] E →L[ℝ] G := fderivWithin ℝ Du Hpos
  have hDu_fderiv : ∀ x ∈ Hpos, HasFDerivWithinAt Du (D2u x) Hpos x := fun x hx ↦
    ((hDu_cd.differentiableOn one_ne_zero) x hx).hasFDerivWithinAt
  have hD2u_cont : ContinuousOn D2u Hpos := hDu_cd.continuousOn_fderivWithin hudiff le_rfl
  let uneg : E → G := fun x ↦
    (6 : ℝ) • u (halfSpaceReflectCLM ν (-1) x) -
      (8 : ℝ) • u (halfSpaceReflectCLM ν (-2) x) +
      (3 : ℝ) • u (halfSpaceReflectCLM ν (-3) x)
  let Duneg : E → E →L[ℝ] G := fun x ↦
    (6 : ℝ) • reflectBranchFDeriv ν (-1) Du x -
      (8 : ℝ) • reflectBranchFDeriv ν (-2) Du x +
      (3 : ℝ) • reflectBranchFDeriv ν (-3) Du x
  let D2uneg : E → E →L[ℝ] E →L[ℝ] G := fun x ↦
    (6 : ℝ) • reflectBranchSecondFDeriv ν (-1) D2u x -
      (8 : ℝ) • reflectBranchSecondFDeriv ν (-2) D2u x +
      (3 : ℝ) • reflectBranchSecondFDeriv ν (-3) D2u x
  have hval : ∀ x, ⟪x, ν⟫_ℝ = 0 → u x = uneg x := fun x hx ↦ by
    simp only [uneg, halfSpaceReflectCLM_of_inner_eq_zero _ hx]
    module
  have hder1 : ∀ x, ⟪x, ν⟫_ℝ = 0 → Du x = Duneg x := fun x hx ↦ by
    ext v
    change Du x v = ((6 : ℝ) • reflectBranchFDeriv ν (-1) Du x -
      (8 : ℝ) • reflectBranchFDeriv ν (-2) Du x +
      (3 : ℝ) • reflectBranchFDeriv ν (-3) Du x) v
    have hv : v = (v - ⟪v, ν⟫_ℝ • ν) + ⟪v, ν⟫_ℝ • ν := (sub_add_cancel v _).symm
    conv_lhs => rw [hv]
    simp only [reflectBranchFDeriv, halfSpaceReflectCLM_of_inner_eq_zero _ hx,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      halfSpaceReflectCLM_decomp, map_add, map_smul]
    module
  have hder2 : ∀ x, ⟪x, ν⟫_ℝ = 0 → D2u x = D2uneg x := fun x hx ↦ by
    ext v w
    change D2u x v w = ((6 : ℝ) • reflectBranchSecondFDeriv ν (-1) D2u x -
      (8 : ℝ) • reflectBranchSecondFDeriv ν (-2) D2u x +
      (3 : ℝ) • reflectBranchSecondFDeriv ν (-3) D2u x) v w
    have hv : v = (v - ⟪v, ν⟫_ℝ • ν) + ⟪v, ν⟫_ℝ • ν := (sub_add_cancel v _).symm
    have hw : w = (w - ⟪w, ν⟫_ℝ • ν) + ⟪w, ν⟫_ℝ • ν := (sub_add_cancel w _).symm
    conv_lhs => rw [hv, hw]
    simp only [reflectBranchSecondFDeriv_apply, halfSpaceReflectCLM_of_inner_eq_zero _ hx,
      add_apply, sub_apply, smul_apply, halfSpaceReflectCLM_decomp, map_add, map_smul]
    module
  have huneg_fderiv : ∀ x ∈ Hneg, HasFDerivWithinAt uneg (Duneg x) Hneg x := fun x hx ↦
    (((hasFDerivWithinAt_reflectBranch hν (by norm_num) hu_fderiv hx).const_smul (6 : ℝ)).sub
      ((hasFDerivWithinAt_reflectBranch hν (by norm_num) hu_fderiv hx).const_smul (8 : ℝ))).add
      ((hasFDerivWithinAt_reflectBranch hν (by norm_num) hu_fderiv hx).const_smul (3 : ℝ))
  have hDuneg_fderiv : ∀ x ∈ Hneg, HasFDerivWithinAt Duneg (D2uneg x) Hneg x := fun x hx ↦
    (((hasFDerivWithinAt_reflectBranchFDeriv hν (by norm_num) hDu_fderiv hx).const_smul (6 : ℝ)).sub
      ((hasFDerivWithinAt_reflectBranchFDeriv hν (by norm_num) hDu_fderiv hx).const_smul
        (8 : ℝ))).add
      ((hasFDerivWithinAt_reflectBranchFDeriv hν (by norm_num) hDu_fderiv hx).const_smul (3 : ℝ))
  have hD2uneg_cont : ContinuousOn D2uneg Hneg :=
    (((continuousOn_reflectBranchSecondFDeriv hν (by norm_num) hD2u_cont).const_smul (6 : ℝ)).sub
      ((continuousOn_reflectBranchSecondFDeriv hν (by norm_num) hD2u_cont).const_smul
        (8 : ℝ))).add
      ((continuousOn_reflectBranchSecondFDeriv hν (by norm_num) hD2u_cont).const_smul (3 : ℝ))
  let uExt : E → G := fun x ↦ if 0 ≤ ⟪x, ν⟫_ℝ then u x else uneg x
  let DuExt : E → E →L[ℝ] G := fun x ↦ if 0 ≤ ⟪x, ν⟫_ℝ then Du x else Duneg x
  have h1 := hasFDerivAt_if_inner_nonneg ν hu_fderiv huneg_fderiv hval hder1
  have h2 := contDiff_one_if_inner_nonneg ν hDu_fderiv hDuneg_fderiv hD2u_cont hD2uneg_cont
    hder1 hder2
  refine ⟨uExt, ?_, fun x hx ↦ ite_eq_left hx⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (h1 x).differentiableAt, by simp, ?_⟩
  have hfeq : fderiv ℝ uExt = DuExt := funext fun x ↦ (h1 x).fderiv
  rwa [hfeq]

end HalfSpaceExtension

/-! ### Smooth radial and annular cutoffs -/

section RadialCutoffs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Standard smooth radial ball cutoff `x ↦ Real.smoothTransition ((4 R² - ‖x‖²) / (3 R²))`. -/
private def radialBallProfile (R : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((4 * R ^ 2 - ‖x‖ ^ 2) / (3 * R ^ 2))

omit [FiniteDimensional ℝ E] in
private lemma radialBallProfile_contDiff (R : ℝ) :
    ContDiff ℝ ∞ (radialBallProfile R : E → ℝ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma radialBallProfile_range (R : ℝ) (x : E) :
    0 ≤ radialBallProfile R x ∧ radialBallProfile R x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma radialBallProfile_radial (R : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    radialBallProfile R x = radialBallProfile R y := by
  simp [radialBallProfile, h]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma radialBallProfile_eq_one {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    radialBallProfile R x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hden : 0 < 3 * R ^ 2 := by positivity
  rw [le_div_iff₀ hden, one_mul]
  nlinarith [norm_nonneg x]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma radialBallProfile_eq_zero {R : ℝ} (hR : 0 < R) {x : E} (hx : 2 * R ≤ ‖x‖) :
    radialBallProfile R x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hden : 0 < 3 * R ^ 2 := by positivity
  refine div_nonpos_of_nonpos_of_nonneg ?_ hden.le
  nlinarith [norm_nonneg x]

private lemma radialBallProfile_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialBallProfile R : E → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * R)) fun x hx ↦ ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  exact radialBallProfile_eq_zero hR hx.le

private lemma norm_gradient_radialBallProfile_le {L₁ : ℝ}
    (hL₁ : ∀ τ : ℝ, ‖deriv Real.smoothTransition τ‖ ≤ L₁)
    {R : ℝ} (hR : 0 < R) (x : E) :
    ‖gradient (radialBallProfile R) x‖ ≤ (4 * L₁ / 3) / R := by
  have hL₁0 : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  have hden : 0 < 3 * R ^ 2 := by positivity
  have hS : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hd : HasGradientAt (radialBallProfile R)
      ((-(2 / (3 * R ^ 2)) *
        deriv Real.smoothTransition ((4 * R ^ 2 - ‖x‖ ^ 2) / (3 * R ^ 2))) • x) x := by
    have haff : HasFDerivAt (fun τ : ℝ ↦ (4 * R ^ 2 - τ) / (3 * R ^ 2))
        (ContinuousLinearMap.toSpanSingleton ℝ (-1 / (3 * R ^ 2))) (‖x‖ ^ 2) :=
      (((hasDerivAt_id (‖x‖ ^ 2)).const_sub (4 * R ^ 2)).div_const (3 * R ^ 2)).hasFDerivAt
    have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2)
        ((InnerProductSpace.toDual ℝ E) (2 • x)) x := by
      have hsq : (fun y : E ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
      rw [hsq]
      refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
      ext w
      simp [real_inner_comm, two_smul]
    have hS_at : HasFDerivAt Real.smoothTransition
        (ContinuousLinearMap.toSpanSingleton ℝ
          (deriv Real.smoothTransition ((4 * R ^ 2 - ‖x‖ ^ 2) / (3 * R ^ 2))))
        ((4 * R ^ 2 - ‖x‖ ^ 2) / (3 * R ^ 2)) :=
      ((hS ((4 * R ^ 2 - ‖x‖ ^ 2) / (3 * R ^ 2))).hasDerivAt).hasFDerivAt
    have hgrad := ((hS_at.comp x (haff.comp x hnorm)).congr_fderiv
      (g' := (InnerProductSpace.toDual ℝ E)
        ((-(2 / (3 * R ^ 2)) *
          deriv Real.smoothTransition ((4 * R ^ 2 - ‖x‖ ^ 2) / (3 * R ^ 2))) • x)) ?_).hasGradientAt
    · simp only [LinearIsometryEquiv.symm_apply_apply] at hgrad
      exact hgrad
    · ext w
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, two_smul, inner_add_left,
        real_inner_smul_left]
      ring
  rw [hd.gradient]
  by_cases hx : 2 * R < ‖x‖
  · have hneg : (4 * R ^ 2 - ‖x‖ ^ 2) / (3 * R ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [norm_nonneg x]) hden
    rw [Real.smoothTransition.deriv_of_nonpos hneg.le, mul_zero, zero_smul, norm_zero]
    positivity
  · push Not at hx
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (div_pos two_pos hden)]
    have hder : |deriv Real.smoothTransition ((4 * R ^ 2 - ‖x‖ ^ 2) / (3 * R ^ 2))| ≤ L₁ := by
      simpa using hL₁ _
    calc 2 / (3 * R ^ 2) * |deriv Real.smoothTransition _| * ‖x‖
        ≤ 2 / (3 * R ^ 2) * L₁ * (2 * R) := by gcongr
      _ = (4 * L₁ / 3) / R := by field_simp; ring

/-- **Smooth radial cutoff on a ball.** There is a universal constant `C > 0` such that for
every `R > 0`, there is a smooth compactly supported radial cutoff `ψ : E → ℝ` with `0 ≤ ψ ≤ 1`,
`ψ x = 1` for `‖x‖ ≤ R`, `ψ x = 0` for `2 * R ≤ ‖x‖`, and `‖∇ψ x‖ ≤ C / R` everywhere. -/
theorem exists_smooth_radial_ball_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R →
      ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y) ∧
        (∀ x, ‖x‖ ≤ R → ψ x = 1) ∧
        (∀ x, 2 * R ≤ ‖x‖ → ψ x = 0) ∧
        (∀ x, ‖gradient ψ x‖ ≤ C / R) := by
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨max (4 * L₁ / 3) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {R} hR ↦ ?_⟩
  refine ⟨radialBallProfile R, radialBallProfile_contDiff R,
    radialBallProfile_hasCompactSupport hR, radialBallProfile_range R,
    fun _ _ h ↦ radialBallProfile_radial R h,
    fun _ hx ↦ radialBallProfile_eq_one hR hx,
    fun _ hx ↦ radialBallProfile_eq_zero hR hx,
    fun x ↦ (norm_gradient_radialBallProfile_le hL₁ hR x).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hR.le)⟩

/-- **Smooth annular radial cutoff.** There is a universal constant `C > 0` such that for all
`0 < R₀` and `2 * R₀ ≤ R`, there is a smooth compactly supported radial cutoff `ψ : E → ℝ` with
`0 ≤ ψ ≤ 1`, `ψ x = 1` on `{x | 2 * R₀ ≤ ‖x‖ ∧ ‖x‖ ≤ R}`, `ψ x = 0` on
`{x | ‖x‖ ≤ R₀ ∨ 2 * R ≤ ‖x‖}`, `‖∇ψ x‖ ≤ C / R` on `{x | R < ‖x‖ ∧ ‖x‖ < 2 * R}`, and
`‖∇ψ x‖ ≤ C / R₀` on `{x | R₀ < ‖x‖ ∧ ‖x‖ < 2 * R₀}`. -/
theorem exists_annular_radial_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ {R₀ R : ℝ}, 0 < R₀ → 2 * R₀ ≤ R →
      ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y) ∧
        (∀ x, 2 * R₀ ≤ ‖x‖ → ‖x‖ ≤ R → ψ x = 1) ∧
        (∀ x, ‖x‖ ≤ R₀ ∨ 2 * R ≤ ‖x‖ → ψ x = 0) ∧
        (∀ x, R < ‖x‖ → ‖x‖ < 2 * R → ‖gradient ψ x‖ ≤ C / R) ∧
        (∀ x, R₀ < ‖x‖ → ‖x‖ < 2 * R₀ → ‖gradient ψ x‖ ≤ C / R₀) := by
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  let C := max (4 * L₁ / 3) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {R₀ R} hR₀ hR₀R ↦ ?_⟩
  have hR : 0 < R := by linarith
  let ψ : E → ℝ := fun x ↦ (1 - radialBallProfile R₀ x) * radialBallProfile R x
  refine ⟨ψ,
    (contDiff_const.sub (radialBallProfile_contDiff R₀)).mul (radialBallProfile_contDiff R),
    (radialBallProfile_hasCompactSupport hR).mul_left, fun x ↦ ?_, fun x y h ↦ ?_,
    fun x hlo hhi ↦ ?_, fun x hx ↦ ?_, fun x hlo _ ↦ ?_, fun x _ hhi ↦ ?_⟩
  · obtain ⟨h0a, h1a⟩ := radialBallProfile_range R₀ x
    obtain ⟨h0b, h1b⟩ := radialBallProfile_range R x
    refine ⟨mul_nonneg (sub_nonneg.2 h1a) h0b, ?_⟩
    calc (1 - radialBallProfile R₀ x) * radialBallProfile R x
        ≤ 1 * 1 := mul_le_mul (sub_le_self 1 h0a) h1b h0b zero_le_one
      _ = 1 := one_mul 1
  · simp only [ψ, radialBallProfile_radial R₀ h, radialBallProfile_radial R h]
  · simp only [ψ, radialBallProfile_eq_zero hR₀ hlo, radialBallProfile_eq_one hR hhi,
      sub_zero, one_mul]
  · rcases hx with hle | hge
    · simp only [ψ, radialBallProfile_eq_one hR₀ hle, sub_self, zero_mul]
    · simp only [ψ, radialBallProfile_eq_zero hR hge, mul_zero]
  · have hev : ψ =ᶠ[𝓝 x] radialBallProfile R := by
      have hopen : IsOpen {y : E | 2 * R₀ < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (by linarith : 2 * R₀ < ‖x‖)] with y hy
      simp only [ψ, radialBallProfile_eq_zero hR₀ hy.le, sub_zero, one_mul]
    have hgrad : gradient ψ x = gradient (radialBallProfile R) x := by
      simp only [_root_.gradient, hev.fderiv_eq]
    rw [hgrad]
    exact (norm_gradient_radialBallProfile_le hL₁ hR x).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hR.le)
  · have hev : ψ =ᶠ[𝓝 x] fun y ↦ 1 - radialBallProfile R₀ y := by
      have hopen : IsOpen {y : E | ‖y‖ < R} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds (by linarith : ‖x‖ < R)] with y hy
      simp only [ψ, radialBallProfile_eq_one hR hy.le, mul_one]
    have hgrad : gradient ψ x = -gradient (radialBallProfile R₀) x := by
      simp only [_root_.gradient, hev.fderiv_eq, fderiv_const_sub, map_neg]
    rw [hgrad, norm_neg]
    exact (norm_gradient_radialBallProfile_le hL₁ hR₀ x).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hR₀.le)

end RadialCutoffs

/-! ### Divergence theorem on a Euclidean half-ball -/

section HalfBallDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One-dimensional radial shell cutoff `t ↦ Real.smoothTransition ((R - t) / ε)`, equal to `1`
for `t ≤ R - ε` and `0` for `t ≥ R`. -/
private def shellCutoff (R ε t : ℝ) : ℝ :=
  Real.smoothTransition ((R - t) / ε)

private lemma shellCutoff_contDiff (R ε : ℝ) : ContDiff ℝ ∞ (shellCutoff R ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)

private lemma shellCutoff_nonneg (R ε t : ℝ) : 0 ≤ shellCutoff R ε t :=
  Real.smoothTransition.nonneg _

private lemma shellCutoff_le_one (R ε t : ℝ) : shellCutoff R ε t ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma shellCutoff_eq_one {R ε t : ℝ} (hε : 0 < ε) (ht : t ≤ R - ε) :
    shellCutoff R ε t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ hε]
  linarith

private lemma shellCutoff_eq_zero {R ε t : ℝ} (hε : 0 < ε) (ht : R ≤ t) :
    shellCutoff R ε t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le

private lemma hasDerivAt_shellCutoff (R ε t : ℝ) :
    HasDerivAt (shellCutoff R ε)
      (deriv Real.smoothTransition ((R - t) / ε) * (-1 / ε)) t := by
  have hS : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have haff : HasDerivAt (fun s : ℝ ↦ (R - s) / ε) (-1 / ε) t := by
    simpa using ((hasDerivAt_id t).const_sub R).div_const ε
  exact (hS ((R - t) / ε)).hasDerivAt.comp t haff

private lemma deriv_shellCutoff_nonpos {R ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    deriv (shellCutoff R ε) t ≤ 0 := by
  rw [(hasDerivAt_shellCutoff R ε t).deriv]
  have hmono : 0 ≤ deriv Real.smoothTransition ((R - t) / ε) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hneg : -1 / ε ≤ 0 := by
    rw [neg_div, neg_nonpos]
    positivity
  exact mul_nonpos_of_nonneg_of_nonpos hmono hneg

private lemma deriv_shellCutoff_eq_zero_of_le {R ε t : ℝ} (hε : 0 < ε) (ht : t ≤ R - ε) :
    deriv (shellCutoff R ε) t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hev : shellCutoff R ε =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact shellCutoff_eq_one hε hs.le
    rw [hev.deriv_eq, deriv_const]
  · have hge : 0 ≤ deriv (shellCutoff R ε) (R - ε) := by
      have hlim : Tendsto (deriv (shellCutoff R ε)) (𝓝[<] (R - ε))
          (𝓝 (deriv (shellCutoff R ε) (R - ε))) :=
        ((shellCutoff_contDiff R ε).continuous_deriv (by simp)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine ge_of_tendsto hlim
        (eventually_of_mem self_mem_nhdsWithin fun s (hs : s < R - ε) ↦ ?_)
      have hev : shellCutoff R ε =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs] with u hu
        exact shellCutoff_eq_one hε hu.le
      rw [hev.deriv_eq, deriv_const]
    exact le_antisymm (deriv_shellCutoff_nonpos hε (R - ε)) hge

private lemma deriv_shellCutoff_eq_zero_of_ge {R ε t : ℝ} (hε : 0 < ε) (ht : R ≤ t) :
    deriv (shellCutoff R ε) t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hev : shellCutoff R ε =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hlt] with s hs
      exact shellCutoff_eq_zero hε hs.le
    rw [hev.deriv_eq, deriv_const]
  · have hge : 0 ≤ deriv (shellCutoff R ε) R := by
      have hlim : Tendsto (deriv (shellCutoff R ε)) (𝓝[>] R) (𝓝 (deriv (shellCutoff R ε) R)) :=
        ((shellCutoff_contDiff R ε).continuous_deriv (by simp)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun s (hs : R < s) ↦ ?_)
      have hev : shellCutoff R ε =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        exact shellCutoff_eq_zero hε hu.le
      rw [hev.deriv_eq, deriv_const]
    exact le_antisymm (deriv_shellCutoff_nonpos hε R) hge

private lemma integral_Ioo_deriv_shellCutoff {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ∫ r in Ioo 0 R, deriv (shellCutoff R ε) r = -1 := by
  have hR : 0 < R := hε.trans hεR
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((shellCutoff_contDiff R ε).differentiable (by simp) t).hasDerivAt)
      (((shellCutoff_contDiff R ε).continuous_deriv (by simp)).intervalIntegrable 0 R),
    shellCutoff_eq_zero hε le_rfl, shellCutoff_eq_one hε (by linarith)]
  ring

omit [FiniteDimensional ℝ E] in
private lemma contDiff_shellCutoff_norm {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ContDiff ℝ ∞ (fun x : E ↦ shellCutoff R ε ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hev : (fun y : E ↦ shellCutoff R ε ‖y‖) =ᶠ[𝓝 (0 : E)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sub_pos.2 hεR))] with y hy
      rw [mem_ball_zero_iff] at hy
      exact shellCutoff_eq_one hε hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (shellCutoff_contDiff R ε).contDiffAt.comp x (contDiffAt_norm ℝ hx)

omit [FiniteDimensional ℝ E] in
private lemma fderiv_shellCutoff_norm_apply {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) (x v : E) :
    fderiv ℝ (fun y : E ↦ shellCutoff R ε ‖y‖) x v =
      deriv (shellCutoff R ε) ‖x‖ * ⟪‖x‖⁻¹ • x, v⟫_ℝ := by
  by_cases hx : x = 0
  · subst hx
    have hev : (fun y : E ↦ shellCutoff R ε ‖y‖) =ᶠ[𝓝 (0 : E)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sub_pos.2 hεR))] with y hy
      rw [mem_ball_zero_iff] at hy
      exact shellCutoff_eq_one hε hy.le
    rw [hev.fderiv_eq]
    simp
  · have hnorm_sq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
      have hsq := hnorm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
      have hfun : (fun y : E ↦ √(‖y‖ ^ 2)) = (fun y : E ↦ ‖y‖) :=
        funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
      rw [hfun] at hsq
      refine hsq.congr_fderiv ?_
      ext y
      simp only [smul_apply, coe_innerSL_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        Real.sqrt_sq (norm_nonneg x), one_div]
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      field_simp
    have hcomp :=
      (((shellCutoff_contDiff R ε).differentiable (by simp) ‖x‖).hasDerivAt).comp_hasFDerivAt
        x hnorm
    rw [show (fun y : E ↦ shellCutoff R ε ‖y‖) = shellCutoff R ε ∘ norm from rfl, hcomp.fderiv]
    simp only [smul_apply, coe_innerSL_apply, smul_eq_mul, real_inner_smul_left]

private lemma hasCompactSupport_shellCutoff_norm_smul {R ε : ℝ} (hε : 0 < ε) (F : E → E) :
    HasCompactSupport (fun x : E ↦ shellCutoff R ε ‖x‖ • F x) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx ↦ ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  simp [shellCutoff_eq_zero hε hx.le]

/-- **Divergence of a radially cut-off vector field.** -/
private lemma trace_fderiv_shellCutoff_smul {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {F : E → E} (hF : ContDiff ℝ 1 F) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ shellCutoff R ε ‖y‖ • F y) x : E →ₗ[ℝ] E) =
      shellCutoff R ε ‖x‖ * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) +
        deriv (shellCutoff R ε) ‖x‖ * ⟪F x, ‖x‖⁻¹ • x⟫_ℝ := by
  have hη : DifferentiableAt ℝ (fun y : E ↦ shellCutoff R ε ‖y‖) x :=
    ((contDiff_shellCutoff_norm hε hεR).differentiable (by simp)) x
  have hFx : DifferentiableAt ℝ F x := (hF.differentiable one_ne_zero) x
  have hlin : (fderiv ℝ (fun y ↦ shellCutoff R ε ‖y‖ • F y) x : E →ₗ[ℝ] E) =
      (fderiv ℝ (fun y ↦ shellCutoff R ε ‖y‖) x : E →ₗ[ℝ] ℝ).smulRight (F x) +
        shellCutoff R ε ‖x‖ • (fderiv ℝ F x : E →ₗ[ℝ] E) := by
    ext v
    rw [fderiv_fun_smul hη hFx]
    simp [add_comm]
  rw [hlin, map_add, LinearMap.trace_smulRight, map_smul, smul_eq_mul]
  change (fderiv ℝ (fun y ↦ shellCutoff R ε ‖y‖) x) (F x) + _ = _
  rw [fderiv_shellCutoff_norm_apply hε hεR, real_inner_comm (F x), add_comm]

/-- Approximate identity on `(0, R)` against `-deriv (shellCutoff R ε)`. -/
private lemma tendsto_integral_Ioo_deriv_shellCutoff_mul {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0)) :
    Tendsto (fun n : ℕ ↦
        ∫ r in Ioo 0 R, deriv (shellCutoff R (R / ((n : ℝ) + 2))) r * g r)
      atTop (𝓝 (-g R)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hgR : ContinuousAt g R := hg_cont.continuousAt (Ioi_mem_nhds hR)
  obtain ⟨η, hη, hηg⟩ := Metric.continuousAt_iff.1 hgR (δ / 2) (half_pos hδ)
  obtain ⟨N, hN⟩ := exists_nat_gt (R / η)
  refine ⟨N, fun n hn ↦ ?_⟩
  let ε := R / ((n : ℝ) + 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεR : ε < R := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hεη : ε < η := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    have hlt : N < n + 2 := by omega
    have hN' : R / η < ((n + 2 : ℕ) : ℝ) := hN.trans (Nat.cast_lt.2 hlt)
    push_cast at hN'
    rw [div_lt_iff₀ hη] at hN'
    linarith
  have hint1 : IntegrableOn (fun r ↦ deriv (shellCutoff R ε) r * g r) (Ioo 0 R) := by
    have hsub : Icc (R - ε) R ⊆ Ioi 0 := fun r hr ↦ lt_of_lt_of_le (sub_pos.2 hεR) hr.1
    have hint_icc : IntegrableOn (fun r ↦ deriv (shellCutoff R ε) r * g r) (Icc (R - ε) R) :=
      (((shellCutoff_contDiff R ε).continuous_deriv (by simp)).continuousOn.mul
        (hg_cont.mono hsub)).integrableOn_compact isCompact_Icc
    refine (hint_icc.integrable_indicator measurableSet_Icc).integrableOn.congr_fun
      (fun r hr ↦ ?_) measurableSet_Ioo
    by_cases hmem : r ∈ Icc (R - ε) R
    · simp [indicator_of_mem hmem]
    · have hlt : r ≤ R - ε := by
        by_contra hgt
        exact hmem ⟨by linarith, hr.2.le⟩
      simp [indicator_of_notMem hmem, deriv_shellCutoff_eq_zero_of_le hε hlt]
  have hint2 : IntegrableOn (fun r ↦ deriv (shellCutoff R ε) r * g R) (Ioo 0 R) := by
    refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
    exact (((shellCutoff_contDiff R ε).continuous_deriv (by simp)).mul
      continuous_const).integrableOn_Ioc
  have hdiff : (∫ r in Ioo 0 R, deriv (shellCutoff R ε) r * g r) - (-g R) =
      ∫ r in Ioo 0 R, deriv (shellCutoff R ε) r * (g r - g R) := by
    have hconst : ∫ r in Ioo 0 R, deriv (shellCutoff R ε) r * g R = -g R := by
      rw [integral_mul_const, integral_Ioo_deriv_shellCutoff hε hεR]
      ring
    rw [← hconst, ← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    ring
  rw [Real.dist_eq, hdiff]
  have hint_sub : IntegrableOn (fun r ↦ deriv (shellCutoff R ε) r * (g r - g R)) (Ioo 0 R) :=
    (hint1.sub hint2).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioo
  have hint_bound : IntegrableOn (fun r ↦ (-deriv (shellCutoff R ε) r) * (δ / 2)) (Ioo 0 R) :=
    ((((shellCutoff_contDiff R ε).continuous_deriv (by simp)).neg.mul
      continuous_const).integrableOn_Ioc).mono_set Ioo_subset_Ioc_self
  calc ‖∫ r in Ioo 0 R, deriv (shellCutoff R ε) r * (g r - g R)‖
      ≤ ∫ r in Ioo 0 R, ‖deriv (shellCutoff R ε) r * (g r - g R)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioo 0 R, (-deriv (shellCutoff R ε) r) * (δ / 2) := by
        refine setIntegral_mono_on hint_sub.norm hint_bound measurableSet_Ioo fun r hr ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (deriv_shellCutoff_nonpos hε r)]
        by_cases hle : r ≤ R - ε
        · rw [deriv_shellCutoff_eq_zero_of_le hε hle, neg_zero, zero_mul, zero_mul]
        · push Not at hle
          have hdist : dist r R < η := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hr.2)]
            linarith
          exact mul_le_mul_of_nonneg_left (hηg hdist).le
            (neg_nonneg.2 (deriv_shellCutoff_nonpos hε r))
    _ = δ / 2 := by
        rw [integral_mul_const, integral_neg, integral_Ioo_deriv_shellCutoff hε hεR]
        ring
    _ < δ := half_lt_self hδ

section Measurable

variable [MeasurableSpace E] [BorelSpace E]

/-- Spherical flux slice `r ↦ ∫_{S_r ∩ {0 < ⟪x, ν⟫}} ⟪F x, r⁻¹ • x⟫ dμHE[n - 1]`, rewritten via
rescaling to the unit sphere so its continuity in `r > 0` follows from dominated convergence. -/
private def halfBallSphereFlux (ν : E) (F : E → E) (r : ℝ) : ℝ :=
  ∫ y in Metric.sphere (0 : E) r,
    {x : E | 0 < ⟪x, ν⟫_ℝ}.indicator (fun z ↦ ⟪F z, r⁻¹ • z⟫_ℝ) y
      ∂μHE[Module.finrank ℝ E - 1]

omit [FiniteDimensional ℝ E] in
private lemma halfBallSphereFlux_eq_mul_unitSphere (ν : E) (F : E → E) {r : ℝ} (hr : 0 < r) :
    halfBallSphereFlux ν F r =
      r ^ (Module.finrank ℝ E - 1) *
        ∫ u in Metric.sphere (0 : E) 1,
          {x : E | 0 < ⟪x, ν⟫_ℝ}.indicator (fun w ↦ ⟪F (r • w), w⟫_ℝ) u
            ∂μHE[Module.finrank ℝ E - 1] := by
  rw [halfBallSphereFlux,
    TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one
      (Module.finrank ℝ E - 1) (0 : E) hr,
    smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun u _ ↦ ?_
  simp only [zero_add, indicator, mem_ofPred_eq, real_inner_smul_left,
    mul_pos_iff_of_pos_left hr, inv_smul_smul₀ hr.ne']

private lemma continuousOn_halfBallSphereFlux (ν : E) {F : E → E} (hF : Continuous F) :
    ContinuousOn (halfBallSphereFlux ν F) (Ioi 0) := by
  intro r₀ (hr₀ : 0 < r₀)
  have hH_meas : MeasurableSet {x : E | 0 < ⟪x, ν⟫_ℝ} :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  let μS : Measure E := (μHE[Module.finrank ℝ E - 1] : Measure E).restrict (Metric.sphere (0 : E) 1)
  have hμS_fin : μS univ < ⊤ := by
    simp only [μS, Measure.restrict_apply_univ, TauCeti.euclideanHausdorffMeasure_sphere_zero_one]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top
  have : IsFiniteMeasure μS := ⟨hμS_fin⟩
  let Φ : ℝ → E → ℝ := fun r u ↦
    {x : E | 0 < ⟪x, ν⟫_ℝ}.indicator (fun w ↦ ⟪F (r • w), w⟫_ℝ) u
  have hΦ_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (Φ r) μS := by
    refine Filter.Eventually.of_forall fun r ↦ ?_
    have hc : Continuous fun w : E ↦ ⟪F (r • w), w⟫_ℝ :=
      (hF.comp (continuous_const.smul continuous_id)).inner continuous_id
    exact hc.aestronglyMeasurable.indicator hH_meas
  have hK : IsCompact (Metric.closedBall r₀ 1 ×ˢ Metric.sphere (0 : E) 1) :=
    (isCompact_closedBall r₀ 1).prod (isCompact_sphere (0 : E) 1)
  have hΦ_cont_all : ContinuousOn (fun p : ℝ × E ↦ ⟪F (p.1 • p.2), p.2⟫_ℝ)
      (Metric.closedBall r₀ 1 ×ˢ Metric.sphere (0 : E) 1) :=
    ((hF.comp (continuous_fst.smul continuous_snd)).inner continuous_snd).continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hΦ_cont_all
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hcont_int : ContinuousAt
      (fun r ↦ ∫ u in Metric.sphere (0 : E) 1, Φ r u ∂μHE[Module.finrank ℝ E - 1]) r₀ := by
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M')
      hΦ_meas ?_ (integrable_const M') ?_
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with r hr
      rw [ae_restrict_iff' isClosed_sphere.measurableSet]
      refine Filter.Eventually.of_forall fun u hu ↦ ?_
      have hle : ‖⟪F (r • u), u⟫_ℝ‖ ≤ M' :=
        (hM (r, u) ⟨ball_subset_closedBall hr, hu⟩).trans (le_max_left M 0)
      by_cases hmem : u ∈ {x : E | 0 < ⟪x, ν⟫_ℝ}
      · simpa only [Φ, indicator_of_mem hmem] using hle
      · simpa only [Φ, indicator_of_notMem hmem, norm_zero] using hM'_nonneg
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      by_cases hmem : u ∈ {x : E | 0 < ⟪x, ν⟫_ℝ}
      · simp only [Φ, indicator_of_mem hmem]
        exact ((hF.comp (continuous_id.smul continuous_const)).inner continuous_const).continuousAt
      · simp only [Φ, indicator_of_notMem hmem]
        exact continuousAt_const
  have hpow : ContinuousAt (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1)) r₀ :=
    (continuous_pow _).continuousAt
  refine (hpow.mul hcont_int).continuousWithinAt.congr
    (fun r hr ↦ halfBallSphereFlux_eq_mul_unitSphere ν F hr)
    (halfBallSphereFlux_eq_mul_unitSphere ν F hr₀)

/-- **Divergence theorem on a Euclidean half-ball.** For `dim E ≥ 2`, a unit vector `ν`, `R > 0`,
and a vector field `F : E → E` of class `C¹` on the closed half-space `{x | 0 ≤ ⟪x, ν⟫_ℝ}`, the
integral of `tr(DF)` over the open half-ball `B_R^+ = Metric.ball 0 R ∩ {x | 0 < ⟪x, ν⟫_ℝ}` equals
the flux through the curved hemisphere `Metric.sphere 0 R ∩ {x | 0 < ⟪x, ν⟫_ℝ}` with outward unit
normal `R⁻¹ • x` minus the flux through the flat disk `Metric.ball 0 R ∩ {x | ⟪x, ν⟫_ℝ = 0}` with
inward unit normal `ν`. -/
theorem integral_trace_fderiv_halfBall
    (hdim : 2 ≤ Module.finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    {F : E → E} (hF : ContDiffOn ℝ 1 F {x : E | 0 ≤ ⟪x, ν⟫_ℝ}) :
    ∫ x in Metric.ball (0 : E) R ∩ {x : E | 0 < ⟪x, ν⟫_ℝ},
        LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) =
      (∫ x in Metric.sphere (0 : E) R ∩ {x : E | 0 < ⟪x, ν⟫_ℝ},
        ⟪F x, R⁻¹ • x⟫_ℝ ∂μHE[Module.finrank ℝ E - 1]) -
      (∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
        ⟪F x, ν⟫_ℝ ∂μHE[Module.finrank ℝ E - 1]) := by
  have hE_pos : 0 < Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE_pos
  have hnegν : ‖-ν‖ = 1 := by simpa using hν
  obtain ⟨FExt, hFExt, hFExt_eq⟩ := exists_contDiff_one_eqOn_closedHalfSpace hν hF
  let H : Set E := {x : E | 0 < ⟪x, ν⟫_ℝ}
  have hH_open : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hH_meas : MeasurableSet H := hH_open.measurableSet
  have hH_eq_neg : H = {x : E | ⟪x, -ν⟫_ℝ < 0} := by
    ext x; simp [H, inner_neg_right]
  have hbd_eq_neg : {x : E | ⟪x, ν⟫_ℝ = 0} = {x : E | ⟪x, -ν⟫_ℝ = 0} := by
    ext x; simp [inner_neg_right]
  let ε : ℕ → ℝ := fun n ↦ R / ((n : ℝ) + 2)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε_lt (n : ℕ) : ε n < R := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc R = R * 1 := (mul_one R).symm
      _ < R * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left (by linarith) hR
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    dsimp [ε]
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ R * ((n : ℝ) + 2)⁻¹) atTop (𝓝 (R * 0)) :=
      tendsto_const_nhds.mul h1.inv_tendsto_atTop
    simpa only [div_eq_mul_inv, mul_zero] using h2
  let A : ℕ → ℝ := fun n ↦
    ∫ x in H, shellCutoff R (ε n) ‖x‖ * LinearMap.trace ℝ E (fderiv ℝ FExt x : E →ₗ[ℝ] E)
  let B : ℕ → ℝ := fun n ↦
    ∫ x in H, deriv (shellCutoff R (ε n)) ‖x‖ * ⟪FExt x, ‖x‖⁻¹ • x⟫_ℝ
  let C : ℕ → ℝ := fun n ↦
    -(∫ x in {x : E | ⟪x, ν⟫_ℝ = 0},
      shellCutoff R (ε n) ‖x‖ * ⟪FExt x, ν⟫_ℝ ∂μHE[Module.finrank ℝ E - 1])
  have htrace_cont : Continuous fun x : E ↦
      LinearMap.trace ℝ E (fderiv ℝ FExt x : E →ₗ[ℝ] E) := by
    let b := stdOrthonormalBasis ℝ E
    have hsum : (fun x : E ↦ LinearMap.trace ℝ E (fderiv ℝ FExt x : E →ₗ[ℝ] E)) =
        fun x ↦ ∑ i, ⟪b i, fderiv ℝ FExt x (b i)⟫_ℝ :=
      funext fun x ↦ LinearMap.trace_eq_sum_inner _ b
    rw [hsum]
    fun_prop
  -- Apply the half-space divergence theorem to `shellCutoff R (ε n) ‖x‖ • FExt x`.
  have hABC (n : ℕ) : A n + B n = C n := by
    let φ : E → E := fun x ↦ shellCutoff R (ε n) ‖x‖ • FExt x
    have hφ : ContDiff ℝ 1 φ :=
      ((contDiff_shellCutoff_norm (hε_pos n) (hε_lt n)).of_le (by simp)).smul hFExt
    have hφc : HasCompactSupport φ := hasCompactSupport_shellCutoff_norm_smul (hε_pos n) FExt
    have hdiv := TauCeti.setIntegral_setOf_inner_lt_trace_fderiv hnegν 0 hφ hφc
    rw [← hH_eq_neg, ← hbd_eq_neg] at hdiv
    have hsupp1 : HasCompactSupport fun x : E ↦
        shellCutoff R (ε n) ‖x‖ * LinearMap.trace ℝ E (fderiv ℝ FExt x : E →ₗ[ℝ] E) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx ↦ ?_
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      rw [shellCutoff_eq_zero (hε_pos n) hx.le, zero_mul]
    have hsupp2 : HasCompactSupport fun x : E ↦
        deriv (shellCutoff R (ε n)) ‖x‖ * ⟪FExt x, ‖x‖⁻¹ • x⟫_ℝ := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx ↦ ?_
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      rw [deriv_shellCutoff_eq_zero_of_ge (hε_pos n) hx.le, zero_mul]
    have hint1 : IntegrableOn (fun x : E ↦
        shellCutoff R (ε n) ‖x‖ * LinearMap.trace ℝ E (fderiv ℝ FExt x : E →ₗ[ℝ] E)) H :=
      (((shellCutoff_contDiff R (ε n)).continuous.comp continuous_norm).mul
        htrace_cont).integrable_of_hasCompactSupport hsupp1 |>.integrableOn
    have hint2 : IntegrableOn (fun x : E ↦
        deriv (shellCutoff R (ε n)) ‖x‖ * ⟪FExt x, ‖x‖⁻¹ • x⟫_ℝ) H := by
      have hcont : Continuous fun x : E ↦
          deriv (shellCutoff R (ε n)) ‖x‖ * ⟪FExt x, ‖x‖⁻¹ • x⟫_ℝ := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x = 0
        · subst hx
          have hev : (fun y : E ↦ deriv (shellCutoff R (ε n)) ‖y‖ * ⟪FExt y, ‖y‖⁻¹ • y⟫_ℝ) =ᶠ[𝓝 0]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sub_pos.2 (hε_lt n)))] with y hy
            rw [mem_ball_zero_iff] at hy
            rw [deriv_shellCutoff_eq_zero_of_le (hε_pos n) hy.le, zero_mul]
          exact continuousAt_const.congr_of_eventuallyEq hev
        · refine (((shellCutoff_contDiff R (ε n)).continuous_deriv (by simp)).continuousAt.comp
            continuous_norm.continuousAt).mul ?_
          exact hFExt.continuous.continuousAt.inner
            ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id)
      exact (hcont.integrable_of_hasCompactSupport hsupp2).integrableOn
    have hL : ∫ x in H, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) = A n + B n := by
      dsimp only [φ]
      simp_rw [trace_fderiv_shellCutoff_smul (hε_pos n) (hε_lt n) hFExt]
      exact integral_add hint1 hint2
    have hR_eq : ∫ x in {x : E | ⟪x, ν⟫_ℝ = 0},
        ⟪φ x, -ν⟫_ℝ ∂μHE[Module.finrank ℝ E - 1] = C n := by
      dsimp only [C, φ]
      simp only [inner_neg_right, real_inner_smul_left]
      rw [integral_neg]
    linarith [hdiv, hL, hR_eq]
  -- Limit of `A n`: dominated convergence on `Metric.ball 0 R ∩ H`.
  have hA_lim : Tendsto A atTop
      (𝓝 (∫ x in Metric.ball (0 : E) R ∩ H,
        LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E))) := by
    have hA_eq (n : ℕ) : A n = ∫ x in Metric.ball (0 : E) R ∩ H,
        shellCutoff R (ε n) ‖x‖ * LinearMap.trace ℝ E (fderiv ℝ FExt x : E →ₗ[ℝ] E) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hH_meas inter_subset_right
        fun x hx ↦ ?_
      have hnot_ball : R ≤ ‖x‖ := by
        by_contra hlt
        exact hx.2 ⟨mem_ball_zero_iff.2 (not_le.1 hlt), hx.1⟩
      rw [shellCutoff_eq_zero (hε_pos n) hnot_ball, zero_mul]
    have hA_fn : A = fun n ↦ ∫ x in Metric.ball (0 : E) R ∩ H,
        shellCutoff R (ε n) ‖x‖ * LinearMap.trace ℝ E (fderiv ℝ FExt x : E →ₗ[ℝ] E) :=
      funext hA_eq
    rw [hA_fn]
    have h_eq_F : ∫ x in Metric.ball (0 : E) R ∩ H,
        LinearMap.trace ℝ E (fderiv ℝ FExt x : E →ₗ[ℝ] E) =
        ∫ x in Metric.ball (0 : E) R ∩ H,
          LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) := by
      refine setIntegral_congr_fun (measurableSet_ball.inter hH_meas) fun x hx ↦ ?_
      have hev : FExt =ᶠ[𝓝 x] F := by
        filter_upwards [hH_open.mem_nhds hx.2] with y hy
        exact hFExt_eq (mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le)
      rw [hev.fderiv_eq]
    rw [← h_eq_F]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖LinearMap.trace ℝ E (fderiv ℝ FExt x : E →ₗ[ℝ] E)‖)
      (fun n ↦ ((((shellCutoff_contDiff R (ε n)).continuous.comp continuous_norm).mul
        htrace_cont).aestronglyMeasurable).restrict)
      ((htrace_cont.norm.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) R)).mono_set
        (inter_subset_left.trans ball_subset_closedBall))
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shellCutoff_nonneg R (ε n) ‖x‖),
        Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (shellCutoff_le_one R (ε n) ‖x‖)
    · rw [ae_restrict_iff' (measurableSet_ball.inter hH_meas)]
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx.1
      have hev : ∀ᶠ n in atTop, shellCutoff R (ε n) ‖x‖ = 1 := by
        have hlim : Tendsto (fun n ↦ R - ε n) atTop (𝓝 R) := by
          simpa using tendsto_const_nhds.sub hε_tendsto
        filter_upwards [hlim.eventually (Ioi_mem_nhds hxR)] with n hn
        exact shellCutoff_eq_one (hε_pos n) hn.le
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with n hn
      simp [hn]
  -- Limit of `B n`: polar decomposition and approximate identity on `(0, R)`.
  have hB_lim : Tendsto B atTop
      (𝓝 (-(∫ x in Metric.sphere (0 : E) R ∩ H,
        ⟪F x, R⁻¹ • x⟫_ℝ ∂μHE[Module.finrank ℝ E - 1]))) := by
    have hB_eq (n : ℕ) : B n =
        ∫ r in Ioo 0 R, deriv (shellCutoff R (ε n)) r * halfBallSphereFlux ν FExt r := by
      have hB_ball : B n = ∫ x in Metric.ball (0 : E) R,
          H.indicator (fun y ↦ deriv (shellCutoff R (ε n)) ‖y‖ * ⟪FExt y, ‖y‖⁻¹ • y⟫_ℝ) x := by
        dsimp only [B]
        rw [← integral_indicator hH_meas, ← integral_indicator measurableSet_ball]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hxB : x ∈ Metric.ball (0 : E) R
        · simp [indicator_of_mem hxB]
        · have hnot_ball : R ≤ ‖x‖ := not_lt.1 (by simpa [mem_ball_zero_iff] using hxB)
          rw [indicator_of_notMem hxB]
          by_cases hxH : x ∈ H
          · rw [indicator_of_mem hxH, deriv_shellCutoff_eq_zero_of_ge (hε_pos n) hnot_ball,
              zero_mul]
          · rw [indicator_of_notMem hxH]
      have hbound_n : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.ball (0 : E) R,
          ‖H.indicator
            (fun z ↦ deriv (shellCutoff R (ε n)) ‖z‖ * ⟪FExt z, ‖z‖⁻¹ • z⟫_ℝ) y‖ ≤ M := by
        obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
          (((shellCutoff_contDiff R (ε n)).continuous_deriv (by simp)).comp
            continuous_norm).continuousOn
        obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
          hFExt.continuous.continuousOn
        refine ⟨max M₁ 0 * max M₂ 0, by positivity, fun y hy ↦ ?_⟩
        by_cases hyH : y ∈ H
        · rw [indicator_of_mem hyH, Real.norm_eq_abs, abs_mul]
          have h1 : |deriv (shellCutoff R (ε n)) ‖y‖| ≤ max M₁ 0 := by
            have := hM₁ y (ball_subset_closedBall hy)
            rw [Real.norm_eq_abs] at this
            exact this.trans (le_max_left _ _)
          have h2 : |⟪FExt y, ‖y‖⁻¹ • y⟫_ℝ| ≤ max M₂ 0 := by
            refine (abs_real_inner_le_norm _ _).trans ?_
            have hny : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
              by_cases hy0 : ‖y‖ = 0
              · simp [hy0]
              · rw [inv_mul_cancel₀ hy0]
            calc ‖FExt y‖ * ‖‖y‖⁻¹ • y‖ ≤ max M₂ 0 * 1 :=
                  mul_le_mul ((hM₂ y (ball_subset_closedBall hy)).trans (le_max_left _ _))
                    hny (norm_nonneg _) (le_max_right _ _)
              _ = max M₂ 0 := mul_one _
          exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
        · simp [indicator_of_notMem hyH, mul_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0)]
      obtain ⟨Mn, hMn0, hMn⟩ := hbound_n
      have hint_ball : IntegrableOn (H.indicator (fun y ↦
          deriv (shellCutoff R (ε n)) ‖y‖ * ⟪FExt y, ‖y‖⁻¹ • y⟫_ℝ)) (Metric.ball (0 : E) R) := by
        refine IntegrableOn.of_bound measure_ball_lt_top ?_ Mn (ae_restrict_of_forall_mem
          measurableSet_ball hMn)
        have hm : Measurable (fun y : E ↦
            deriv (shellCutoff R (ε n)) ‖y‖ * ⟪FExt y, ‖y‖⁻¹ • y⟫_ℝ) := by
          have hm1 : Measurable fun y : E ↦ deriv (shellCutoff R (ε n)) ‖y‖ :=
            ((shellCutoff_contDiff R (ε n)).continuous_deriv (by simp)).measurable.comp
              continuous_norm.measurable
          have hm2 : Measurable fun y : E ↦ ⟪FExt y, ‖y‖⁻¹ • y⟫_ℝ :=
            (continuous_fst.inner continuous_snd).measurable.comp
              (hFExt.continuous.measurable.prodMk
                ((continuous_norm.measurable.inv).smul measurable_id))
          exact hm1.mul hm2
        exact (hm.indicator hH_meas).aestronglyMeasurable
      rw [hB_ball, TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : E) R hint_ball]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [halfBallSphereFlux, ← integral_const_mul]
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
      have hyr : ‖y‖ = r := by simpa [dist_zero_right] using hy
      by_cases hyH : y ∈ H
      · simp only [H, indicator_of_mem hyH, hyr]
      · simp only [H, indicator_of_notMem hyH, mul_zero]
    have hB_fn : B = fun n ↦
        ∫ r in Ioo 0 R, deriv (shellCutoff R (ε n)) r * halfBallSphereFlux ν FExt r :=
      funext hB_eq
    rw [hB_fn]
    have hg_eq : halfBallSphereFlux ν FExt R =
        ∫ x in Metric.sphere (0 : E) R ∩ H, ⟪F x, R⁻¹ • x⟫_ℝ ∂μHE[Module.finrank ℝ E - 1] := by
      have hH_eq : {x : E | 0 < ⟪x, ν⟫_ℝ} = H := rfl
      rw [halfBallSphereFlux, hH_eq, ← setIntegral_indicator hH_meas]
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x _ ↦ ?_
      by_cases hxH : x ∈ H
      · simp only [H, indicator_of_mem hxH,
          hFExt_eq (mem_ofPred_eq.mpr (mem_ofPred_eq.mp hxH).le)]
      · simp only [H, indicator_of_notMem hxH]
    rw [← hg_eq]
    exact tendsto_integral_Ioo_deriv_shellCutoff_mul hR
      (continuousOn_halfBallSphereFlux ν hFExt.continuous)
  -- Limit of `C n`: dominated convergence on the orthogonal complement `(ℝ ∙ ν)ᗮ`.
  have hC_lim : Tendsto C atTop
      (𝓝 (-(∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
        ⟪F x, ν⟫_ℝ ∂μHE[Module.finrank ℝ E - 1]))) := by
    let S_orth : Set (ℝ ∙ ν)ᗮ := {y : (ℝ ∙ ν)ᗮ | ‖(y : E)‖ < R}
    have hS_open : IsOpen S_orth :=
      isOpen_lt (continuous_norm.comp continuous_subtypeVal) continuous_const
    have hS_cpt : IsCompact {y : (ℝ ∙ ν)ᗮ | ‖(y : E)‖ ≤ R} := by
      rw [Metric.isCompact_iff_isClosed_bounded]
      refine ⟨isClosed_le (continuous_norm.comp continuous_subtypeVal) continuous_const, ?_⟩
      rw [isBounded_iff_forall_norm_le]
      exact ⟨R, fun y hy ↦ hy⟩
    have hC_eq (n : ℕ) : C n = -(∫ y in S_orth, shellCutoff R (ε n) ‖(y : E)‖ * ⟪FExt y, ν⟫_ℝ) := by
      dsimp [C]
      rw [TauCeti.setIntegral_setOf_inner_eq hν 0]
      simp only [zero_smul, zero_add]
      congr 1
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      have hge : R ≤ ‖(y : E)‖ := not_lt.1 hy
      rw [shellCutoff_eq_zero (hε_pos n) hge, zero_mul]
    have hC_fn : C = fun n ↦ -(∫ y in S_orth, shellCutoff R (ε n) ‖(y : E)‖ * ⟪FExt y, ν⟫_ℝ) :=
      funext hC_eq
    rw [hC_fn]
    have hC_rhs : ∫ y in S_orth, ⟪FExt y, ν⟫_ℝ =
        ∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
          ⟪F x, ν⟫_ℝ ∂μHE[Module.finrank ℝ E - 1] := by
      rw [inter_comm, ← setIntegral_indicator measurableSet_ball,
        TauCeti.setIntegral_setOf_inner_eq hν 0]
      simp only [zero_smul, zero_add]
      rw [← integral_indicator hS_open.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hyR : ‖(y : E)‖ < R
      · have hyB : (y : E) ∈ Metric.ball (0 : E) R := by simpa [mem_ball_zero_iff] using hyR
        have hyS : y ∈ S_orth := hyR
        have hy0 : ⟪(y : E), ν⟫_ℝ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.property
        rw [indicator_of_mem hyB, indicator_of_mem hyS, hFExt_eq (mem_ofPred_eq.mpr hy0.ge)]
      · have hyB : (y : E) ∉ Metric.ball (0 : E) R := by simpa [mem_ball_zero_iff] using hyR
        have hyS : y ∉ S_orth := hyR
        rw [indicator_of_notMem hyB, indicator_of_notMem hyS]
    rw [← hC_rhs]
    refine Tendsto.neg ?_
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y : (ℝ ∙ ν)ᗮ ↦ ‖⟪FExt y, ν⟫_ℝ‖)
      (fun n ↦ ((((shellCutoff_contDiff R (ε n)).continuous.comp
        (continuous_norm.comp continuous_subtypeVal)).mul
        ((hFExt.continuous.comp continuous_subtypeVal).inner
          continuous_const)).aestronglyMeasurable).restrict)
      ((((hFExt.continuous.comp continuous_subtypeVal).inner
        continuous_const).norm.continuousOn.integrableOn_compact hS_cpt).mono_set
        fun _ hy ↦ mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shellCutoff_nonneg R (ε n) ‖(y : E)‖),
        Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (shellCutoff_le_one R (ε n) ‖(y : E)‖)
    · rw [ae_restrict_iff' hS_open.measurableSet]
      refine Filter.Eventually.of_forall fun y (hy : ‖(y : E)‖ < R) ↦ ?_
      have hev : ∀ᶠ n in atTop, shellCutoff R (ε n) ‖(y : E)‖ = 1 := by
        have hlim : Tendsto (fun n ↦ R - ε n) atTop (𝓝 R) := by
          simpa using tendsto_const_nhds.sub hε_tendsto
        filter_upwards [hlim.eventually (Ioi_mem_nhds hy)] with n hn
        exact shellCutoff_eq_one (hε_pos n) hn.le
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with n hn
      simp [hn]
  have hsum : Tendsto (fun n ↦ A n + B n) atTop (𝓝
      ((∫ x in Metric.ball (0 : E) R ∩ H,
          LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)) +
        (-(∫ x in Metric.sphere (0 : E) R ∩ H,
          ⟪F x, R⁻¹ • x⟫_ℝ ∂μHE[Module.finrank ℝ E - 1])))) :=
    hA_lim.add hB_lim
  have hsum' : Tendsto (fun n ↦ A n + B n) atTop (𝓝
      (-(∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
        ⟪F x, ν⟫_ℝ ∂μHE[Module.finrank ℝ E - 1]))) :=
    hC_lim.congr fun n ↦ (hABC n).symm
  have heq := tendsto_nhds_unique hsum hsum'
  linarith

/-- **Green's first identity on a Euclidean half-ball.** For `dim E ≥ 2`, a unit vector `ν`,
`R > 0`, `u` of class `C²` on `{x | 0 ≤ ⟪x, ν⟫_ℝ}`, and `v` of class `C¹` on `{x | 0 ≤ ⟪x, ν⟫_ℝ}`,
the integral of `v Δu + ⟪∇v, ∇u⟫` over `B_R^+` equals the curved-hemisphere flux of
`v ⟪∇u, R⁻¹ • x⟫` minus the flat-disk flux of `v ∂_ν u`. -/
theorem integral_mul_laplacian_halfBall
    (hdim : 2 ≤ Module.finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u {x : E | 0 ≤ ⟪x, ν⟫_ℝ})
    (hv : ContDiffOn ℝ 1 v {x : E | 0 ≤ ⟪x, ν⟫_ℝ}) :
    ∫ x in Metric.ball (0 : E) R ∩ {x : E | 0 < ⟪x, ν⟫_ℝ},
        (v x * Δ u x + ⟪gradient v x, gradient u x⟫_ℝ) =
      (∫ x in Metric.sphere (0 : E) R ∩ {x : E | 0 < ⟪x, ν⟫_ℝ},
        v x * ⟪gradient u x, R⁻¹ • x⟫_ℝ ∂μHE[Module.finrank ℝ E - 1]) -
      (∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
        v x * fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x ν ∂μHE[Module.finrank ℝ E - 1]) := by
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_contDiff_two_eqOn_closedHalfSpace hν hu
  obtain ⟨vExt, hvExt, hvExt_eq⟩ := exists_contDiff_one_eqOn_closedHalfSpace hν hv
  let H : Set E := {x : E | 0 < ⟪x, ν⟫_ℝ}
  have hH_open : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hH_meas : MeasurableSet H := hH_open.measurableSet
  have hgrad_uExt : ContDiff ℝ 1 (gradient uExt) := by
    have hdu1 : ContDiff ℝ 1 (fderiv ℝ uExt) :=
      huExt.fderiv_right (by norm_num)
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp hdu1
  let F : E → E := fun x ↦ vExt x • gradient uExt x
  have hF : ContDiffOn ℝ 1 F {x : E | 0 ≤ ⟪x, ν⟫_ℝ} := (hvExt.smul hgrad_uExt).contDiffOn
  have hdiv := integral_trace_fderiv_halfBall hdim hν hR hF
  have htrace (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) =
        vExt x * Δ uExt x + ⟪gradient vExt x, gradient uExt x⟫_ℝ := by
    have hvx : DifferentiableAt ℝ vExt x := (hvExt.differentiable one_ne_zero) x
    have hux : DifferentiableAt ℝ (gradient uExt) x := (hgrad_uExt.differentiable one_ne_zero) x
    have hlin : (fderiv ℝ F x : E →ₗ[ℝ] E) =
        (fderiv ℝ vExt x : E →ₗ[ℝ] ℝ).smulRight (gradient uExt x) +
          vExt x • (fderiv ℝ (gradient uExt) x : E →ₗ[ℝ] E) := by
      ext w
      rw [fderiv_fun_smul hvx hux]
      simp [add_comm]
    have hlap : LinearMap.trace ℝ E (fderiv ℝ (gradient uExt) x : E →ₗ[ℝ] E) = Δ uExt x := by
      let b := stdOrthonormalBasis ℝ E
      rw [LinearMap.trace_eq_sum_inner _ b,
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
          ((huExt.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : (fun y : E ↦ ⟪b i, gradient uExt y⟫_ℝ) = fun y : E ↦ fderiv ℝ uExt y (b i) :=
        funext fun y ↦ by rw [real_inner_comm, inner_gradient_left]
      rw [← hbi, fderiv_inner_apply ℝ (differentiableAt_const (b i)) hux]
      simp
    rw [hlin, map_add, LinearMap.trace_smulRight, map_smul, smul_eq_mul, hlap]
    change (fderiv ℝ vExt x) (gradient uExt x) + _ = _
    rw [← inner_gradient_left, real_inner_comm (gradient uExt x), add_comm]
  have hL : ∫ x in Metric.ball (0 : E) R ∩ H,
      LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) =
      ∫ x in Metric.ball (0 : E) R ∩ H,
        (v x * Δ u x + ⟪gradient v x, gradient u x⟫_ℝ) := by
    refine setIntegral_congr_fun (measurableSet_ball.inter hH_meas) fun x hx ↦ ?_
    rw [htrace]
    have hx_nonneg : x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := mem_ofPred_eq.mpr (mem_ofPred_eq.mp hx.2).le
    have hev_u : uExt =ᶠ[𝓝 x] u := Filter.eventually_of_mem (hH_open.mem_nhds hx.2)
      fun _ hy ↦ huExt_eq (mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le)
    have hev_v : vExt =ᶠ[𝓝 x] v := Filter.eventually_of_mem (hH_open.mem_nhds hx.2)
      fun _ hy ↦ hvExt_eq (mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le)
    have hgu : gradient uExt x = gradient u x := by simp only [_root_.gradient, hev_u.fderiv_eq]
    have hgv : gradient vExt x = gradient v x := by simp only [_root_.gradient, hev_v.fderiv_eq]
    have hΔu : Δ uExt x = Δ u x := (laplacian_congr_nhds hev_u).eq_of_nhds
    rw [hvExt_eq hx_nonneg, hgu, hgv, hΔu]
  have hR1 : ∫ x in Metric.sphere (0 : E) R ∩ H,
      ⟪F x, R⁻¹ • x⟫_ℝ ∂μHE[Module.finrank ℝ E - 1] =
      ∫ x in Metric.sphere (0 : E) R ∩ H,
        v x * ⟪gradient u x, R⁻¹ • x⟫_ℝ ∂μHE[Module.finrank ℝ E - 1] := by
    refine setIntegral_congr_fun (isClosed_sphere.measurableSet.inter hH_meas) fun x hx ↦ ?_
    have hx_nonneg : x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := mem_ofPred_eq.mpr (mem_ofPred_eq.mp hx.2).le
    have hev_u : uExt =ᶠ[𝓝 x] u := Filter.eventually_of_mem (hH_open.mem_nhds hx.2)
      fun _ hy ↦ huExt_eq (mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le)
    have hgu : gradient uExt x = gradient u x := by simp only [_root_.gradient, hev_u.fderiv_eq]
    simp only [F, real_inner_smul_left, hvExt_eq hx_nonneg, hgu]
  have hudiff := uniqueDiffOn_closedHalfSpace hν
  have hR2 : ∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
      ⟪F x, ν⟫_ℝ ∂μHE[Module.finrank ℝ E - 1] =
      ∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
        v x * fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x ν ∂μHE[Module.finrank ℝ E - 1] := by
    have hmeas : MeasurableSet (Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0}) :=
      measurableSet_ball.inter
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    refine setIntegral_congr_fun hmeas fun x hx ↦ ?_
    have hx_eq0 : ⟪x, ν⟫_ℝ = 0 := mem_ofPred_eq.mp hx.2
    have hx0 : x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := mem_ofPred_eq.mpr hx_eq0.ge
    have hfd : fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x = fderiv ℝ uExt x := by
      have hcongr : fderivWithin ℝ uExt {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x =
          fderivWithin ℝ u {y : E | 0 ≤ ⟪y, ν⟫_ℝ} x :=
        fderivWithin_congr huExt_eq (huExt_eq hx0)
      rw [← hcongr,
        ((huExt.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hudiff x hx0)]
    simp only [F, real_inner_smul_left, hvExt_eq hx0, inner_gradient_left, hfd]
  rw [← hL, ← hR1, ← hR2]
  exact hdiv

/-- **Green's first identity on a half-ball for globally smooth functions.** When `u` is globally
`C²` on `E`, the flat-disk normal derivative coincides with `⟪gradient u x, ν⟫_ℝ`. -/
theorem integral_mul_laplacian_halfBall_of_contDiff
    (hdim : 2 ≤ Module.finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in Metric.ball (0 : E) R ∩ {x : E | 0 < ⟪x, ν⟫_ℝ},
        (v x * Δ u x + ⟪gradient v x, gradient u x⟫_ℝ) =
      (∫ x in Metric.sphere (0 : E) R ∩ {x : E | 0 < ⟪x, ν⟫_ℝ},
        v x * ⟪gradient u x, R⁻¹ • x⟫_ℝ ∂μHE[Module.finrank ℝ E - 1]) -
      (∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
        v x * ⟪gradient u x, ν⟫_ℝ ∂μHE[Module.finrank ℝ E - 1]) := by
  have hudiff := uniqueDiffOn_closedHalfSpace hν
  rw [integral_mul_laplacian_halfBall hdim hν hR hu.contDiffOn hv.contDiffOn]
  congr 1
  have hmeas : MeasurableSet (Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0}) :=
    measurableSet_ball.inter
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  refine setIntegral_congr_fun hmeas fun x hx ↦ ?_
  have hx_eq0 : ⟪x, ν⟫_ℝ = 0 := mem_ofPred_eq.mp hx.2
  have hx0 : x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := mem_ofPred_eq.mpr hx_eq0.ge
  rw [((hu.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (hudiff x hx0), inner_gradient_left]

/-- **Radial divergence identity on a Euclidean half-ball.** For `dim E ≥ 2`, a unit vector `ν`,
`R > 0`, and `g : E → ℝ` of class `C¹` on `{x | 0 ≤ ⟪x, ν⟫_ℝ}`, integrating `⟪x, ∇g x⟫_ℝ` over
`B_R^+` gives `-dim E * ∫_{B_R^+} g + R * ∫_{∂^+ B_R^+} g dμHE[n - 1]`. -/
theorem integral_inner_self_gradient_halfBall
    (hdim : 2 ≤ Module.finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R)
    {g : E → ℝ} (hg : ContDiffOn ℝ 1 g {x : E | 0 ≤ ⟪x, ν⟫_ℝ}) :
    ∫ x in Metric.ball (0 : E) R ∩ {x : E | 0 < ⟪x, ν⟫_ℝ}, ⟪x, gradient g x⟫_ℝ =
      -(Module.finrank ℝ E : ℝ) *
          (∫ x in Metric.ball (0 : E) R ∩ {x : E | 0 < ⟪x, ν⟫_ℝ}, g x) +
        R * (∫ x in Metric.sphere (0 : E) R ∩ {x : E | 0 < ⟪x, ν⟫_ℝ},
          g x ∂μHE[Module.finrank ℝ E - 1]) := by
  obtain ⟨gExt, hgExt, hgExt_eq⟩ := exists_contDiff_one_eqOn_closedHalfSpace hν hg
  let H : Set E := {x : E | 0 < ⟪x, ν⟫_ℝ}
  have hH_open : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hH_meas : MeasurableSet H := hH_open.measurableSet
  let F : E → E := fun x ↦ gExt x • x
  have hF : ContDiffOn ℝ 1 F {x : E | 0 ≤ ⟪x, ν⟫_ℝ} := (hgExt.smul contDiff_id).contDiffOn
  have hdiv := integral_trace_fderiv_halfBall hdim hν hR hF
  have htrace (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) =
        ⟪x, gradient gExt x⟫_ℝ + (Module.finrank ℝ E : ℝ) * gExt x := by
    have hgx : DifferentiableAt ℝ gExt x := (hgExt.differentiable one_ne_zero) x
    have hlin : (fderiv ℝ F x : E →ₗ[ℝ] E) =
        (fderiv ℝ gExt x : E →ₗ[ℝ] ℝ).smulRight x + gExt x • LinearMap.id := by
      ext w
      change (fderiv ℝ (fun y ↦ gExt y • id y) x) w = _
      rw [fderiv_fun_smul hgx (differentiableAt_id (x := x))]
      simp [add_comm]
    rw [hlin, map_add, LinearMap.trace_smulRight, map_smul, LinearMap.trace_id, smul_eq_mul]
    change (fderiv ℝ gExt x) x + _ = _
    rw [← inner_gradient_left, real_inner_comm (gradient gExt x), mul_comm]
  have hint_g : IntegrableOn g (Metric.ball (0 : E) R ∩ H) := by
    have hcongr : EqOn gExt g (Metric.ball (0 : E) R ∩ H) := fun _ hx ↦
      hgExt_eq (mem_ofPred_eq.mpr (mem_ofPred_eq.mp hx.2).le)
    exact ((hgExt.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) R)).mono_set
      (inter_subset_left.trans ball_subset_closedBall)).congr_fun hcongr
      (measurableSet_ball.inter hH_meas)
  have hint_grad : IntegrableOn (fun x : E ↦ ⟪x, gradient g x⟫_ℝ) (Metric.ball (0 : E) R ∩ H) := by
    have hcont : Continuous fun x : E ↦ ⟪x, gradient gExt x⟫_ℝ :=
      continuous_id.inner ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hgExt.continuous_fderiv one_ne_zero))
    have hcongr : EqOn (fun x : E ↦ ⟪x, gradient gExt x⟫_ℝ) (fun x : E ↦ ⟪x, gradient g x⟫_ℝ)
        (Metric.ball (0 : E) R ∩ H) := by
      intro x hx
      have hev : gExt =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hH_open.mem_nhds hx.2)
        fun _ hy ↦ hgExt_eq (mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le)
      simp only [_root_.gradient, hev.fderiv_eq]
    exact ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set
      (inter_subset_left.trans ball_subset_closedBall)).congr_fun hcongr
      (measurableSet_ball.inter hH_meas)
  have hL : ∫ x in Metric.ball (0 : E) R ∩ H,
      LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) =
      (∫ x in Metric.ball (0 : E) R ∩ H, ⟪x, gradient g x⟫_ℝ) +
        (Module.finrank ℝ E : ℝ) * (∫ x in Metric.ball (0 : E) R ∩ H, g x) := by
    have hcongr : ∫ x in Metric.ball (0 : E) R ∩ H,
        LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) =
        ∫ x in Metric.ball (0 : E) R ∩ H,
          (⟪x, gradient g x⟫_ℝ + (Module.finrank ℝ E : ℝ) * g x) := by
      refine setIntegral_congr_fun (measurableSet_ball.inter hH_meas) fun x hx ↦ ?_
      rw [htrace]
      have hx_nonneg : x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := mem_ofPred_eq.mpr (mem_ofPred_eq.mp hx.2).le
      have hev : gExt =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hH_open.mem_nhds hx.2)
        fun _ hy ↦ hgExt_eq (mem_ofPred_eq.mpr (mem_ofPred_eq.mp hy).le)
      have hgg : gradient gExt x = gradient g x := by simp only [_root_.gradient, hev.fderiv_eq]
      rw [hgg, hgExt_eq hx_nonneg]
    rw [hcongr, integral_add hint_grad (hint_g.const_mul _), integral_const_mul]
  have hR1 : ∫ x in Metric.sphere (0 : E) R ∩ H,
      ⟪F x, R⁻¹ • x⟫_ℝ ∂μHE[Module.finrank ℝ E - 1] =
      R * (∫ x in Metric.sphere (0 : E) R ∩ H, g x ∂μHE[Module.finrank ℝ E - 1]) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isClosed_sphere.measurableSet.inter hH_meas) fun x hx ↦ ?_
    have hnx : ‖x‖ = R := by simpa [dist_zero_right] using hx.1
    have hx_nonneg : x ∈ {y : E | 0 ≤ ⟪y, ν⟫_ℝ} := mem_ofPred_eq.mpr (mem_ofPred_eq.mp hx.2).le
    simp only [F, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hnx, hgExt_eq hx_nonneg]
    field_simp
  have hR2 : ∫ x in Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0},
      ⟪F x, ν⟫_ℝ ∂μHE[Module.finrank ℝ E - 1] = 0 := by
    have hmeas : MeasurableSet (Metric.ball (0 : E) R ∩ {x : E | ⟪x, ν⟫_ℝ = 0}) :=
      measurableSet_ball.inter
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx_eq0 : ⟪x, ν⟫_ℝ = 0 := mem_ofPred_eq.mp hx.2
    simp [F, real_inner_smul_left, hx_eq0]
  rw [hL, hR1, hR2, sub_zero] at hdiv
  linarith

end Measurable

end HalfBallDivergence

end EllipticPDE
