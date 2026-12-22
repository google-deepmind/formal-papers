/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
public import PaperLib.Probability.BrownianMotion.Planar.GaussianOverlap
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import TauCeti.Probability.BrownianMotion.Vector.Basic

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# Harmonic Measure on Jordan Domains and Planar Brownian Exit Laws

This module develops harmonic measure on planar Jordan domains `𝒰 ⊆ ℂ`, its conformal invariance,
the Poisson-type solution and uniqueness of the Dirichlet problem on `𝒰`, and the identification of
`jordanHarmonicMeasure 𝒰 z` with the exit distribution of planar Brownian motion from `𝒰`.

## Main declarations

* `Complex.complexToEuclidean2`, `Complex.harmonicOnNhd_comp_complexToEuclidean2_iff`,
  `Complex.harmonicOnNhd_comp_complexToEuclidean2_symm_iff`: isometric identification of `ℂ` with
  `EuclideanSpace ℝ (Fin 2)` and harmonicity transfer.
* `Complex.measurePreserving_const_mul_unitCircleMeasure`,
  `Complex.integral_const_mul_unitCircleMeasure`: rotational invariance of `unitCircleMeasure`.
* `Complex.IsCaratheodoryMap`, `Complex.IsCaratheodoryMap.exists`,
  `Complex.IsCaratheodoryMap.eqOn_const_mul`, `Complex.IsCaratheodoryMap.comp`: Carathéodory
  boundary-extending Riemann maps for Jordan domains and rotational uniqueness.
* `ProbabilityTheory.jordanHarmonicMeasure`,
  `ProbabilityTheory.jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap`,
  `ProbabilityTheory.isProbabilityMeasure_jordanHarmonicMeasure`,
  `ProbabilityTheory.ae_mem_frontier_jordanHarmonicMeasure`,
  `ProbabilityTheory.integral_jordanHarmonicMeasure_eq_unitCircleMeasure`,
  `ProbabilityTheory.integral_jordanHarmonicMeasure_eq_circleAverage`,
  `ProbabilityTheory.jordanHarmonicMeasure_map_of_conformal`: harmonic measure on Jordan domains
  and its conformal invariance.
* `ProbabilityTheory.harmonicOnNhd_integral_jordanHarmonicMeasure`,
  `ProbabilityTheory.continuousOn_integral_jordanHarmonicMeasure`,
  `ProbabilityTheory.tendsto_integral_jordanHarmonicMeasure_frontier`,
  `ProbabilityTheory.continuousOn_if_mem_integral_jordanHarmonicMeasure`,
  `ProbabilityTheory.eqOn_integral_jordanHarmonicMeasure_of_harmonicOnNhd`: Dirichlet problem
  representation and uniqueness on Jordan domains.
* `TauCeti.Probability.IsBrownianVector.map_stopped_firstExitTime_eq_jordanHarmonicMeasure`,
  `TauCeti.Probability.IsBrownianVector.integral_stopped_eq_of_harmonicOnNhd_jordan`:
  identification of planar Brownian exit distribution on Jordan domains with
  `jordanHarmonicMeasure`.
* `ProbabilityTheory.jordanHarmonicMeasure_ball_zero_one_zero`: unit-disk normalization witness.

## References

* Shannon Starr, Erik Wu, *Online minimum search for Brownian motion and the Cauchy process:
  Multiple approaches*, arXiv:2312.17705 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### 1. Identification of `ℂ` with `EuclideanSpace ℝ (Fin 2)` and Circle Rotations -/

section ComplexEuclideanAndRotation

/-- Canonical real linear isometry equivalence identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)`
via `z ↦ (z.re, z.im)`. -/
def complexToEuclidean2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- Definitional unfolding of `Complex.complexToEuclidean2`. -/
theorem complexToEuclidean2_def :
    complexToEuclidean2 = Complex.orthonormalBasisOneI.repr := by rfl

/-- Evaluation of `Complex.complexToEuclidean2` on `z : ℂ`. -/
@[simp, grind =]
theorem complexToEuclidean2_apply (z : ℂ) :
    complexToEuclidean2 z = WithLp.toLp 2 ![z.re, z.im] := by
  ext i
  fin_cases i <;> rfl

/-- Evaluation of `Complex.complexToEuclidean2.symm` on `x : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem complexToEuclidean2_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexToEuclidean2.symm x = (x 0 : ℂ) + (x 1 : ℂ) * I := by rfl

/-- Harmonicity on `ℂ` transfers across `Complex.complexToEuclidean2`. -/
theorem harmonicOnNhd_comp_complexToEuclidean2_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin 2) → F} {s : Set (EuclideanSpace ℝ (Fin 2))} :
    HarmonicOnNhd (f ∘ complexToEuclidean2) (complexToEuclidean2 ⁻¹' s) ↔ HarmonicOnNhd f s :=
  TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff complexToEuclidean2

/-- Harmonicity on `EuclideanSpace ℝ (Fin 2)` transfers across
`Complex.complexToEuclidean2.symm`. -/
theorem harmonicOnNhd_comp_complexToEuclidean2_symm_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℂ → F} {s : Set ℂ} :
    HarmonicOnNhd (f ∘ complexToEuclidean2.symm) (complexToEuclidean2 '' s) ↔
      HarmonicOnNhd f s := by
  have himg : complexToEuclidean2 '' s = complexToEuclidean2.symm ⁻¹' s := by
    ext x
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, complexToEuclidean2.symm_apply_apply],
      fun hx ↦ ⟨complexToEuclidean2.symm x, hx, complexToEuclidean2.apply_symm_apply x⟩⟩
  rw [himg]
  exact TauCeti.harmonicOnNhd_comp_linearIsometryEquiv_right_iff complexToEuclidean2.symm

private lemma unitCircleParam_add (α θ : ℝ) :
    unitCircleParam (α + θ) = unitCircleParam α * unitCircleParam θ := by
  rw [unitCircleParam_def, unitCircleParam_def, unitCircleParam_def, ← exp_add]
  congr 1; push_cast; ring

private lemma unitCircleParam_periodic : Function.Periodic unitCircleParam (2 * π) := fun θ ↦ by
  rw [unitCircleParam_def, unitCircleParam_def,
    show I * ((θ + 2 * π : ℝ) : ℂ) = I * (θ : ℂ) + 2 * π * I by push_cast; ring,
    exp_add, exp_two_pi_mul_I, mul_one]

private lemma unitCircleParam_arg_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    unitCircleParam u.arg = u := by
  rw [unitCircleParam_def, mul_comm]
  simpa [hu] using Complex.norm_mul_exp_arg_mul_I u

/-- Normalized arc-length measure `unitCircleMeasure` is invariant under unit-circle rotation
`z ↦ u * z`. -/
theorem measurePreserving_const_mul_unitCircleMeasure {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (u * ·) unitCircleMeasure unitCircleMeasure := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hmeas : Measurable (fun z : ℂ ↦ u * z) := (continuous_const.mul continuous_id).measurable
  refine ⟨hmeas, ?_⟩
  have := isProbabilityMeasure_unitCircleMeasure
  refine Measure.ext fun S hS ↦ ?_
  have hreal : (unitCircleMeasure.map (u * ·)).real S = unitCircleMeasure.real S := by
    let g : ℂ → ℝ := S.indicator 1
    rw [map_measureReal_apply hmeas hS]
    have h1 : unitCircleMeasure.real ((u * ·) ⁻¹' S) =
        ∫ z, g (u * z) ∂unitCircleMeasure := by
      rw [← integral_indicator_one (hmeas hS)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : u * z ∈ S <;> simp [g, hz]
    have h2 : unitCircleMeasure.real S = ∫ z, g z ∂unitCircleMeasure := by
      rw [← integral_indicator_one hS]
    rw [h1, h2, integral_unitCircleMeasure_eq, integral_unitCircleMeasure_eq, smul_eq_mul,
      smul_eq_mul]
    congr 1
    have hshift : (fun θ : ℝ ↦ g (u * unitCircleParam θ)) =
        fun θ ↦ g (unitCircleParam (u.arg + θ)) := by
      ext θ
      nth_rw 1 [← unitCircleParam_arg_of_norm_eq_one hu]
      rw [← unitCircleParam_add]
    have hper : Function.Periodic (fun θ : ℝ ↦ g (unitCircleParam θ)) (2 * π) := fun θ ↦ by
      simp [unitCircleParam_periodic θ]
    rw [hshift, intervalIntegral.integral_comp_add_left (fun θ ↦ g (unitCircleParam θ)) u.arg,
      add_zero]
    simpa using hper.intervalIntegral_add_eq u.arg 0
  rw [← ENNReal.ofReal_toReal (measure_ne_top (unitCircleMeasure.map (u * ·)) S),
    ← ENNReal.ofReal_toReal (measure_ne_top unitCircleMeasure S)]
  exact congrArg ENNReal.ofReal hreal

/-- Integrating against `unitCircleMeasure` is invariant under unit-circle rotation `z ↦ u * z`. -/
theorem integral_const_mul_unitCircleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ} (hu : ‖u‖ = 1) (f : ℂ → E) :
    ∫ z, f (u * z) ∂unitCircleMeasure = ∫ z, f z ∂unitCircleMeasure := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  exact (measurePreserving_const_mul_unitCircleMeasure hu).integral_comp
    (Homeomorph.mulLeft₀ u hu0).measurableEmbedding f

end ComplexEuclideanAndRotation

/-! ### 2. Carathéodory Boundary-Extending Riemann Maps -/

section CaratheodoryMap

/-- A **Carathéodory map** for `(𝒰, z)` is a holomorphic bijection `φ` from the unit disk
`ball 0 1` onto `𝒰` sending `0` to `z` that extends continuously and injectively to `closedBall 0 1`
and maps `sphere 0 1` bijectively onto `frontier 𝒰`. -/
def IsCaratheodoryMap (𝒰 : Set ℂ) (z : ℂ) (φ : ℂ → ℂ) : Prop :=
  ContinuousOn φ (closedBall 0 1) ∧ DifferentiableOn ℂ φ (ball 0 1) ∧
    BijOn φ (ball 0 1) 𝒰 ∧ InjOn φ (closedBall 0 1) ∧
    BijOn φ (sphere 0 1) (frontier 𝒰) ∧ φ 0 = z

/-- Definitional unfolding of `Complex.IsCaratheodoryMap`. -/
theorem isCaratheodoryMap_def (𝒰 : Set ℂ) (z : ℂ) (φ : ℂ → ℂ) :
    IsCaratheodoryMap 𝒰 z φ =
      (ContinuousOn φ (closedBall 0 1) ∧ DifferentiableOn ℂ φ (ball 0 1) ∧
        BijOn φ (ball 0 1) 𝒰 ∧ InjOn φ (closedBall 0 1) ∧
        BijOn φ (sphere 0 1) (frontier 𝒰) ∧ φ 0 = z) := by rfl

/-- Equivalence unfolding of `Complex.IsCaratheodoryMap`. -/
theorem isCaratheodoryMap_iff (𝒰 : Set ℂ) (z : ℂ) (φ : ℂ → ℂ) :
    IsCaratheodoryMap 𝒰 z φ ↔
      ContinuousOn φ (closedBall 0 1) ∧ DifferentiableOn ℂ φ (ball 0 1) ∧
        BijOn φ (ball 0 1) 𝒰 ∧ InjOn φ (closedBall 0 1) ∧
        BijOn φ (sphere 0 1) (frontier 𝒰) ∧ φ 0 = z := by rfl

theorem IsCaratheodoryMap.continuousOn {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) : ContinuousOn φ (closedBall 0 1) := hφ.1

theorem IsCaratheodoryMap.differentiableOn {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) : DifferentiableOn ℂ φ (ball 0 1) := hφ.2.1

theorem IsCaratheodoryMap.bijOn_ball {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) : BijOn φ (ball 0 1) 𝒰 := hφ.2.2.1

theorem IsCaratheodoryMap.injOn_closedBall {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) : InjOn φ (closedBall 0 1) := hφ.2.2.2.1

theorem IsCaratheodoryMap.bijOn_sphere {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) : BijOn φ (sphere 0 1) (frontier 𝒰) := hφ.2.2.2.2.1

theorem IsCaratheodoryMap.apply_zero {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) : φ 0 = z := hφ.2.2.2.2.2

theorem IsCaratheodoryMap.mem {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) : z ∈ 𝒰 := by
  rw [← hφ.apply_zero]
  exact hφ.bijOn_ball.mapsTo (mem_ball_self zero_lt_one)

/-- Any set admitting a Carathéodory map is a Jordan domain. -/
theorem IsCaratheodoryMap.isJordanDomain {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) : TauCeti.IsJordanDomain 𝒰 := by
  have himg : φ '' ball 0 1 = 𝒰 := hφ.bijOn_ball.image_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← himg]
    exact TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hφ.differentiableOn
      hφ.bijOn_ball.injOn
  · rw [← himg]
    exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩).image φ
      (hφ.continuousOn.mono ball_subset_closedBall)
  · have hcpt : IsCompact (φ '' closedBall 0 1) :=
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hφ.continuousOn
    exact hcpt.isBounded.subset (himg ▸ image_mono ball_subset_closedBall)
  · have hJsp : TauCeti.IsJordanCurve (sphere (0 : ℂ) 1) := by
      simpa [frontier_ball (0 : ℂ) one_ne_zero] using
        (TauCeti.isJordanDomain_ball (0 : ℂ) one_pos).isJordanCurve_frontier
    rw [← hφ.bijOn_sphere.image_eq]
    exact hJsp.image (hφ.continuousOn.mono sphere_subset_closedBall)
      (hφ.injOn_closedBall.mono sphere_subset_closedBall)

/-- A Carathéodory map sends `closedBall 0 1` bijectively onto `closure 𝒰`. -/
theorem IsCaratheodoryMap.bijOn_closure {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) : BijOn φ (closedBall 0 1) (closure 𝒰) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hφc : ContinuousOn φ (closure (ball (0 : ℂ) 1)) := hcl ▸ hφ.continuousOn
  have hφi : InjOn φ (closure (ball (0 : ℂ) 1)) := hcl ▸ hφ.injOn_closedBall
  simpa [hcl, hφ.bijOn_ball.image_eq] using
    TauCeti.bijOn_closure_closure_image (U := ball (0 : ℂ) 1) (F := φ) isBounded_ball hφc
      (fun _ _ ↦ rfl) hφi

/-- **Existence of a Carathéodory map** for every Jordan domain `𝒰` and interior point `z ∈ 𝒰`. -/
theorem IsCaratheodoryMap.exists {𝒰 : Set ℂ} (h𝒰 : TauCeti.IsJordanDomain 𝒰) {z : ℂ}
    (hz : z ∈ 𝒰) : ∃ φ : ℂ → ℂ, IsCaratheodoryMap 𝒰 z φ := by
  obtain ⟨φ, hφc, hφd, hφbij, hφ0, e, he⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
      h𝒰.isOpen h𝒰.isConnected h𝒰.isBounded h𝒰.isJordanCurve_frontier hz
  have hφinj : InjOn φ (closedBall 0 1) := fun x hx y hy hxy ↦ by
    have h1 : (e ⟨x, hx⟩ : ℂ) = (e ⟨y, hy⟩ : ℂ) := by rw [he, he]; exact hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext h1))
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr_eq : φ '' sphere 0 1 = frontier 𝒰 := by
    have h := TauCeti.image_frontier_eq_frontier_image (U := ball (0 : ℂ) 1) (f := φ) (F := φ)
      isOpen_ball isBounded_ball hφd hφbij.injOn (hcl ▸ hφc) (fun _ _ ↦ rfl)
    simpa [frontier_ball (0 : ℂ) one_ne_zero, hφbij.image_eq] using h
  have hφsp : BijOn φ (sphere 0 1) (frontier 𝒰) :=
    hfr_eq ▸ (hφinj.mono sphere_subset_closedBall).bijOn_image
  exact ⟨φ, hφc, hφd, hφbij, hφinj, hφsp, hφ0⟩

/-- **Uniqueness up to rotation**: any two Carathéodory maps for `(𝒰, z)` differ by precomposition
with a unit-circle rotation on `closedBall 0 1`. -/
theorem IsCaratheodoryMap.eqOn_const_mul {𝒰 : Set ℂ} {z : ℂ} {φ ψ : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) (hψ : IsCaratheodoryMap 𝒰 z ψ) :
    ∃ u : Circle, EqOn ψ (fun w ↦ φ ((u : ℂ) * w)) (closedBall 0 1) := by
  let f : ℂ → ℂ := Function.invFunOn φ (ball 0 1)
  let g : ℂ → ℂ := Function.invFunOn ψ (ball 0 1)
  have h𝒰o : IsOpen 𝒰 := hφ.isJordanDomain.isOpen
  have hf_diff : DifferentiableOn ℂ f 𝒰 := by
    rw [← hφ.bijOn_ball.image_eq]
    exact DifferentiableOn.invFunOn hφ.differentiableOn isOpen_ball hφ.bijOn_ball.injOn
  have hg_diff : DifferentiableOn ℂ g 𝒰 := by
    rw [← hψ.bijOn_ball.image_eq]
    exact DifferentiableOn.invFunOn hψ.differentiableOn isOpen_ball hψ.bijOn_ball.injOn
  have hf_img : f '' 𝒰 = ball 0 1 := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Function.invFunOn_mem (hφ.bijOn_ball.surjOn hx)
    · intro hw
      exact ⟨φ w, hφ.bijOn_ball.mapsTo hw, hφ.bijOn_ball.injOn.leftInvOn_invFunOn hw⟩
  have hg_img : g '' 𝒰 = ball 0 1 := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Function.invFunOn_mem (hψ.bijOn_ball.surjOn hx)
    · intro hw
      exact ⟨ψ w, hψ.bijOn_ball.mapsTo hw, hψ.bijOn_ball.injOn.leftInvOn_invFunOn hw⟩
  have hf_inj : InjOn f 𝒰 := fun x hx y hy hxy ↦ by
    have h1 := Function.invFunOn_eq (f := φ) (hφ.bijOn_ball.surjOn hx)
    have h2 := Function.invFunOn_eq (f := φ) (hφ.bijOn_ball.surjOn hy)
    dsimp only [f] at hxy
    rw [← h1, ← h2, hxy]
  have hg_inj : InjOn g 𝒰 := fun x hx y hy hxy ↦ by
    have h1 := Function.invFunOn_eq (f := ψ) (hψ.bijOn_ball.surjOn hx)
    have h2 := Function.invFunOn_eq (f := ψ) (hψ.bijOn_ball.surjOn hy)
    dsimp only [g] at hxy
    rw [← h1, ← h2, hxy]
  have hf0 : f z = 0 := by
    rw [← hφ.apply_zero]
    exact hφ.bijOn_ball.injOn.leftInvOn_invFunOn (mem_ball_self zero_lt_one)
  have hg0 : g z = 0 := by
    rw [← hψ.apply_zero]
    exact hψ.bijOn_ball.injOn.leftInvOn_invFunOn (mem_ball_self zero_lt_one)
  obtain ⟨u, hu⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero
    h𝒰o hg_diff hf_diff hg_inj hf_inj hg_img hf_img hφ.mem hg0 hf0
  refine ⟨u, ?_⟩
  have hball : EqOn ψ (fun w ↦ φ ((u : ℂ) * w)) (ball 0 1) := fun w hw ↦ by
    have hψw : ψ w ∈ 𝒰 := hψ.bijOn_ball.mapsTo hw
    have hfψ : f (ψ w) = (u : ℂ) * w := by
      have hgψ : g (ψ w) = w := hψ.bijOn_ball.injOn.leftInvOn_invFunOn hw
      simpa [hgψ] using hu hψw
    have hinv : φ (f (ψ w)) = ψ w := Function.invFunOn_eq (hφ.bijOn_ball.surjOn hψw)
    rw [← hinv, hfψ]
  have hcont_rhs : ContinuousOn (fun w ↦ φ ((u : ℂ) * w)) (closedBall 0 1) :=
    hφ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun w hw ↦ by
      simpa using mem_closedBall_zero_iff.mp hw
  intro w hw
  have hw_cl : w ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball (0 : ℂ) one_ne_zero]
  have : (𝓝[ball (0 : ℂ) 1] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw_cl
  have h1 : Tendsto ψ (𝓝[ball (0 : ℂ) 1] w) (𝓝 (ψ w)) :=
    (hψ.continuousOn w hw).mono_left (nhdsWithin_mono w ball_subset_closedBall)
  have h2 : Tendsto (fun ζ ↦ φ ((u : ℂ) * ζ)) (𝓝[ball (0 : ℂ) 1] w) (𝓝 (φ ((u : ℂ) * w))) :=
    (hcont_rhs w hw).mono_left (nhdsWithin_mono w ball_subset_closedBall)
  exact tendsto_nhds_unique
    (h1.congr' (eventually_nhdsWithin_of_forall fun _ hζ ↦ hball hζ)) h2

/-- **Conformal pushforward of a Carathéodory map**: composing with a biholomorphism `F : 𝒰 → 𝒱`
extending continuously to `closure 𝒰` yields a Carathéodory map for `(𝒱, F z)`. -/
theorem IsCaratheodoryMap.comp {𝒰 𝒱 : Set ℂ} {z : ℂ} {φ F : ℂ → ℂ}
    (hφ : IsCaratheodoryMap 𝒰 z φ) (h𝒱 : TauCeti.IsJordanDomain 𝒱)
    (hFc : ContinuousOn F (closure 𝒰)) (hFd : DifferentiableOn ℂ F 𝒰)
    (hFbij : BijOn F 𝒰 𝒱) : IsCaratheodoryMap 𝒱 (F z) (F ∘ φ) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hc : ContinuousOn (F ∘ φ) (closedBall 0 1) :=
    hFc.comp hφ.continuousOn hφ.bijOn_closure.mapsTo
  have hd : DifferentiableOn ℂ (F ∘ φ) (ball 0 1) :=
    hFd.comp hφ.differentiableOn hφ.bijOn_ball.mapsTo
  have hbij : BijOn (F ∘ φ) (ball 0 1) 𝒱 := hFbij.comp hφ.bijOn_ball
  have himg : (F ∘ φ) '' ball 0 1 = 𝒱 := hbij.image_eq
  have hinj : InjOn (F ∘ φ) (closedBall 0 1) :=
    TauCeti.injOn_closedBall_of_isJordanCurve_frontier hd hbij.injOn (himg.symm ▸ h𝒱.isBounded)
      (himg.symm ▸ h𝒱.isJordanCurve_frontier) hc (fun _ _ ↦ rfl)
  have hfr_eq : (F ∘ φ) '' sphere 0 1 = frontier 𝒱 := by
    have h := TauCeti.image_frontier_eq_frontier_image (U := ball (0 : ℂ) 1) (f := F ∘ φ)
      (F := F ∘ φ) isOpen_ball isBounded_ball hd hbij.injOn (hcl ▸ hc) (fun _ _ ↦ rfl)
    rw [frontier_ball (0 : ℂ) one_ne_zero, himg] at h
    exact h
  have hsp : BijOn (F ∘ φ) (sphere 0 1) (frontier 𝒱) :=
    hfr_eq ▸ (hinj.mono sphere_subset_closedBall).bijOn_image
  exact ⟨hc, hd, hbij, hinj, hsp, by simp [hφ.apply_zero]⟩

private lemma isCaratheodoryMap_moebius {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    IsCaratheodoryMap (ball (0 : ℂ) 1) w
      (fun u ↦ (u - (-w)) / (1 - (starRingEnd ℂ) (-w) * u)) := by
  let m : ℂ → ℂ := fun u ↦ (u - (-w)) / (1 - (starRingEnd ℂ) (-w) * u)
  have hw_norm : ‖-w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  have hden : ∀ u ∈ closedBall (0 : ℂ) 1, 1 - (starRingEnd ℂ) (-w) * u ≠ 0 := fun u hu ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hu) hw_norm
  have hc : ContinuousOn m (closedBall 0 1) :=
    (continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) hden
  have hd : DifferentiableOn ℂ m (ball 0 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hw_norm
  have hmaps : MapsTo m (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw_norm
  have hmaps_inv : MapsTo (fun u ↦ (u - w) / (1 - (starRingEnd ℂ) w * u))
      (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hw)
  have hleft : LeftInvOn (fun u ↦ (u - w) / (1 - (starRingEnd ℂ) w * u)) m (ball 0 1) := by
    simpa only [m, neg_neg] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hw_norm
  have hright : RightInvOn (fun u ↦ (u - w) / (1 - (starRingEnd ℂ) w * u)) m (ball 0 1) :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hw)
  have hbij : BijOn m (ball 0 1) (ball 0 1) := InvOn.bijOn ⟨hleft, hright⟩ hmaps hmaps_inv
  have hJ : TauCeti.IsJordanDomain (ball (0 : ℂ) 1) := TauCeti.isJordanDomain_ball 0 one_pos
  have himg : m '' ball 0 1 = ball 0 1 := hbij.image_eq
  have hinj : InjOn m (closedBall 0 1) :=
    TauCeti.injOn_closedBall_of_isJordanCurve_frontier hd hbij.injOn (himg.symm ▸ hJ.isBounded)
      (himg.symm ▸ hJ.isJordanCurve_frontier) hc (fun _ _ ↦ rfl)
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr_eq : m '' sphere 0 1 = frontier (ball (0 : ℂ) 1) := by
    have h := TauCeti.image_frontier_eq_frontier_image (U := ball (0 : ℂ) 1) (f := m) (F := m)
      isOpen_ball isBounded_ball hd hbij.injOn (hcl ▸ hc) (fun _ _ ↦ rfl)
    rw [frontier_ball (0 : ℂ) one_ne_zero, himg] at h
    simpa [frontier_ball (0 : ℂ) one_ne_zero] using h
  have hsp : BijOn m (sphere 0 1) (frontier (ball (0 : ℂ) 1)) :=
    hfr_eq ▸ (hinj.mono sphere_subset_closedBall).bijOn_image
  exact ⟨hc, hd, hbij, hinj, hsp, by simp⟩

/-- The identity map is a Carathéodory map for `(ball 0 1, 0)`. -/
theorem isCaratheodoryMap_id_ball_zero_one : IsCaratheodoryMap (ball (0 : ℂ) 1) 0 id := by
  refine ⟨continuousOn_id, differentiableOn_id, bijOn_id _, injOn_id _, ?_, rfl⟩
  rw [frontier_ball (0 : ℂ) one_ne_zero]
  exact bijOn_id _

end CaratheodoryMap

end Complex

namespace ProbabilityTheory

/-! ### 3. Jordan Harmonic Measure and Conformal Invariance -/

section JordanHarmonicMeasure

private lemma measurable_indicator_of_continuousOn_isClosed {E : Type*} [TopologicalSpace E]
    [Zero E] [MeasurableSpace E] [BorelSpace E] {s : Set ℂ} (hs : IsClosed s) {f : ℂ → E}
    (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let f_res : s → E := s.domRestrict f
  have hf_res : Continuous f_res := continuousOn_iff_continuous_domRestrict.mp hf
  have hm_sub : Measurable (fun w : ℂ ↦ (⟨if w ∈ s then w else x₀,
      by by_cases h : w ∈ s <;> simp [h, hx₀]⟩ : s)) :=
    Measurable.subtype_mk (measurable_id.ite hs.measurableSet measurable_const)
  have heq : s.indicator f =
      fun w ↦ if w ∈ s then f_res ⟨if w ∈ s then w else x₀,
        by by_cases h : w ∈ s <;> simp [h, hx₀]⟩ else 0 := by
    ext w
    by_cases h : w ∈ s <;> simp [f_res, h]
  rw [heq]
  exact (hf_res.measurable.comp hm_sub).ite hs.measurableSet measurable_const

private lemma aemeasurable_unitCircleMeasure_of_continuousOn {E : Type*} [TopologicalSpace E]
    [Zero E] [MeasurableSpace E] [BorelSpace E] {f : ℂ → E} (hf : ContinuousOn f (closedBall 0 1)) :
    AEMeasurable f Complex.unitCircleMeasure := by
  have hm : Measurable ((closedBall (0 : ℂ) 1).indicator f) :=
    measurable_indicator_of_continuousOn_isClosed isClosed_closedBall hf
  refine hm.aemeasurable.congr ?_
  filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
  exact Set.indicator_of_mem (sphere_subset_closedBall hw) f

/-- **Harmonic measure on a Jordan domain** `𝒰` with pole `z ∈ 𝒰`, defined as the pushforward of
normalized arc-length measure `Complex.unitCircleMeasure` under any Carathéodory map sending `0`
to `z` (and `0` outside `{z | TauCeti.IsJordanDomain 𝒰 ∧ z ∈ 𝒰}`). -/
def jordanHarmonicMeasure (𝒰 : Set ℂ) (z : ℂ) : Measure ℂ := by
  classical
  exact if h : TauCeti.IsJordanDomain 𝒰 ∧ z ∈ 𝒰 then
    Complex.unitCircleMeasure.map (Complex.IsCaratheodoryMap.exists h.1 h.2).choose
  else 0

/-- Outside `IsJordanDomain 𝒰 ∧ z ∈ 𝒰`, `jordanHarmonicMeasure 𝒰 z` vanishes. -/
theorem jordanHarmonicMeasure_eq_zero_of_not {𝒰 : Set ℂ} {z : ℂ}
    (h : ¬ (TauCeti.IsJordanDomain 𝒰 ∧ z ∈ 𝒰)) : jordanHarmonicMeasure 𝒰 z = 0 := by
  classical
  rw [jordanHarmonicMeasure]
  split_ifs
  rfl

/-- **Independence of the Carathéodory map**: for any Carathéodory map `φ` of `(𝒰, z)`,
`jordanHarmonicMeasure 𝒰 z = Complex.unitCircleMeasure.map φ`. -/
theorem jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : Complex.IsCaratheodoryMap 𝒰 z φ) :
    jordanHarmonicMeasure 𝒰 z = Complex.unitCircleMeasure.map φ := by
  have h𝒰 : TauCeti.IsJordanDomain 𝒰 := hφ.isJordanDomain
  have hz : z ∈ 𝒰 := hφ.mem
  classical
  rw [jordanHarmonicMeasure]
  split_ifs with h'
  swap
  · exact absurd ⟨h𝒰, hz⟩ h'
  let φ₀ := (Complex.IsCaratheodoryMap.exists h'.1 h'.2).choose
  have hφ₀ : Complex.IsCaratheodoryMap 𝒰 z φ₀ :=
    (Complex.IsCaratheodoryMap.exists h'.1 h'.2).choose_spec
  obtain ⟨u, hu⟩ := hφ₀.eqOn_const_mul hφ
  let φ₀' : ℂ → ℂ := (closedBall (0 : ℂ) 1).indicator φ₀
  have hφ₀'_meas : Measurable φ₀' :=
    measurable_indicator_of_continuousOn_isClosed isClosed_closedBall hφ₀.continuousOn
  have hφ_ae : φ =ᵐ[Complex.unitCircleMeasure] fun w ↦ φ₀' ((u : ℂ) * w) := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    have hw_cl : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
    have huw_cl : (u : ℂ) * w ∈ closedBall (0 : ℂ) 1 := by
      simpa using mem_closedBall_zero_iff.mp hw_cl
    rw [hu hw_cl]
    exact (Set.indicator_of_mem huw_cl φ₀).symm
  have hφ₀_ae : φ₀' =ᵐ[Complex.unitCircleMeasure] φ₀ := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    exact Set.indicator_of_mem (sphere_subset_closedBall hw) φ₀
  have hrot : Measurable (fun w : ℂ ↦ (u : ℂ) * w) :=
    (continuous_const.mul continuous_id).measurable
  have hcomp : (fun w ↦ φ₀' ((u : ℂ) * w)) = φ₀' ∘ (fun w ↦ (u : ℂ) * w) := rfl
  rw [Measure.map_congr hφ_ae, hcomp, ← Measure.map_map hφ₀'_meas hrot,
    (Complex.measurePreserving_const_mul_unitCircleMeasure (Circle.norm_coe u)).map_eq,
    Measure.map_congr hφ₀_ae]

/-- `jordanHarmonicMeasure 𝒰 z` is a probability measure whenever `𝒰` is a Jordan domain and
`z ∈ 𝒰`. -/
theorem isProbabilityMeasure_jordanHarmonicMeasure {𝒰 : Set ℂ} (h𝒰 : TauCeti.IsJordanDomain 𝒰)
    {z : ℂ} (hz : z ∈ 𝒰) : IsProbabilityMeasure (jordanHarmonicMeasure 𝒰 z) := by
  obtain ⟨φ, hφ⟩ := Complex.IsCaratheodoryMap.exists h𝒰 hz
  rw [jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap hφ]
  have := Complex.isProbabilityMeasure_unitCircleMeasure
  exact ⟨by
    rw [Measure.map_apply_of_aemeasurable
        (aemeasurable_unitCircleMeasure_of_continuousOn hφ.continuousOn) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- `jordanHarmonicMeasure 𝒰 z` is supported on `frontier 𝒰`. -/
theorem ae_mem_frontier_jordanHarmonicMeasure {𝒰 : Set ℂ} (h𝒰 : TauCeti.IsJordanDomain 𝒰)
    {z : ℂ} (hz : z ∈ 𝒰) : ∀ᵐ ζ ∂jordanHarmonicMeasure 𝒰 z, ζ ∈ frontier 𝒰 := by
  obtain ⟨φ, hφ⟩ := Complex.IsCaratheodoryMap.exists h𝒰 hz
  rw [jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap hφ, ae_iff]
  change (Complex.unitCircleMeasure.map φ) (frontier 𝒰)ᶜ = 0
  rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_unitCircleMeasure_of_continuousOn hφ.continuousOn)
      isClosed_frontier.measurableSet.compl]
  refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.mp Complex.ae_mem_unitCircleSet)
  intro hsp
  exact hw (hφ.bijOn_sphere.mapsTo hsp)

private lemma aestronglyMeasurable_jordanHarmonicMeasure_iff {F : Type*} [TopologicalSpace F]
    {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ} (hφ : Complex.IsCaratheodoryMap 𝒰 z φ) {f : ℂ → F} :
    AEStronglyMeasurable f (jordanHarmonicMeasure 𝒰 z) ↔
      AEStronglyMeasurable (fun w ↦ f (φ w)) Complex.unitCircleMeasure := by
  classical
  rw [jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap hφ]
  have hφ_ae := aemeasurable_unitCircleMeasure_of_continuousOn hφ.continuousOn
  refine ⟨fun hf ↦ hf.comp_aemeasurable hφ_ae, fun hf ↦ ?_⟩
  let g : ℂ → ℂ := Function.invFunOn φ (closedBall 0 1)
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hφc : ContinuousOn φ (closure (ball (0 : ℂ) 1)) := hcl ▸ hφ.continuousOn
  have hφi : InjOn φ (closure (ball (0 : ℂ) 1)) := hcl ▸ hφ.injOn_closedBall
  let he := TauCeti.closureHomeomorph (U := ball (0 : ℂ) 1) (F := φ) isBounded_ball hφc
    (fun _ _ ↦ rfl) hφi
  have hg_cont : ContinuousOn g (closure 𝒰) := by
    have hinv : ContinuousOn (fun y : ℂ ↦ if h : y ∈ closure 𝒰 then
        (he.symm ⟨y, by rwa [hφ.bijOn_ball.image_eq]⟩ : ℂ) else 0) (closure 𝒰) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun y : closure 𝒰 ↦
          (he.symm ⟨y.val, by have := y.property; rwa [hφ.bijOn_ball.image_eq]⟩ : ℂ)) :=
        continuous_subtypeVal.comp (he.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtypeVal _))
      exact hc.congr fun y ↦ by simp
    refine hinv.congr fun y hy ↦ ?_
    have hmem : y ∈ closure (φ '' ball 0 1) := by rwa [hφ.bijOn_ball.image_eq]
    have hsym := TauCeti.coe_closureHomeomorph_symm_apply (U := ball (0 : ℂ) 1) (F := φ)
      isBounded_ball hφc (fun _ _ ↦ rfl) hφi ⟨y, hmem⟩
    dsimp only
    split_ifs
    simpa [g, hcl] using hsym.symm
  let g' : ℂ → ℂ := (closure 𝒰).indicator g
  have hg'_meas : Measurable g' :=
    measurable_indicator_of_continuousOn_isClosed isClosed_closure hg_cont
  let φ' : ℂ → ℂ := (closedBall (0 : ℂ) 1).indicator φ
  have hφ'_meas : Measurable φ' :=
    measurable_indicator_of_continuousOn_isClosed isClosed_closedBall hφ.continuousOn
  have hφ'_ae : φ' =ᵐ[Complex.unitCircleMeasure] φ := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    exact Set.indicator_of_mem (sphere_subset_closedBall hw) φ
  have hg'_comp_ae : (fun w ↦ g' (φ' w)) =ᵐ[Complex.unitCircleMeasure] id := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    have hw_cl : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
    have hφw_cl : φ w ∈ closure 𝒰 := hφ.bijOn_closure.mapsTo hw_cl
    dsimp only [φ', g']
    rw [Set.indicator_of_mem hw_cl φ, Set.indicator_of_mem hφw_cl g]
    exact hφ.injOn_closedBall.leftInvOn_invFunOn hw_cl
  have hmp : MeasurePreserving g' (Complex.unitCircleMeasure.map φ) Complex.unitCircleMeasure := by
    refine ⟨hg'_meas, ?_⟩
    rw [← Measure.map_congr hφ'_ae, Measure.map_map hg'_meas hφ'_meas]
    change Complex.unitCircleMeasure.map (fun w ↦ g' (φ' w)) = Complex.unitCircleMeasure
    rw [Measure.map_congr hg'_comp_ae, Measure.map_id]
  have hcomp := hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  refine hcomp.congr ?_
  have hfr_ae : ∀ᵐ ζ ∂(Complex.unitCircleMeasure.map φ), ζ ∈ frontier 𝒰 := by
    rw [← jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap hφ]
    exact ae_mem_frontier_jordanHarmonicMeasure hφ.isJordanDomain hφ.mem
  filter_upwards [hfr_ae] with ζ hζ
  have hζ_cl : ζ ∈ closure 𝒰 := frontier_subset_closure hζ
  have h_ex : ∃ w ∈ closedBall (0 : ℂ) 1, φ w = ζ := hφ.bijOn_closure.surjOn hζ_cl
  change f (φ (g' ζ)) = f ζ
  dsimp only [g']
  rw [Set.indicator_of_mem hζ_cl]
  simp only [g, Function.invFunOn_eq h_ex]

/-- Unconditional Bochner integral formula for `jordanHarmonicMeasure` in terms of
`Complex.unitCircleMeasure` and any Carathéodory map `φ`. -/
theorem integral_jordanHarmonicMeasure_eq_unitCircleMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ} (hφ : Complex.IsCaratheodoryMap 𝒰 z φ)
    (f : ℂ → E) :
    ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z = ∫ w, f (φ w) ∂Complex.unitCircleMeasure := by
  by_cases hsm : AEStronglyMeasurable f (jordanHarmonicMeasure 𝒰 z)
  · have hφ_ae := aemeasurable_unitCircleMeasure_of_continuousOn hφ.continuousOn
    rw [jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap hφ] at hsm ⊢
    exact integral_map hφ_ae hsm
  · have hsm' : ¬ AEStronglyMeasurable (fun w ↦ f (φ w)) Complex.unitCircleMeasure :=
      fun h ↦ hsm ((aestronglyMeasurable_jordanHarmonicMeasure_iff hφ).mpr h)
    rw [integral_undef (fun hi ↦ hsm hi.aestronglyMeasurable),
      integral_undef (fun hi ↦ hsm' hi.aestronglyMeasurable)]

/-- Unconditional integral formula for `jordanHarmonicMeasure` as an average along `∂𝔻` under any
Carathéodory map `φ`. -/
theorem integral_jordanHarmonicMeasure_eq_circleAverage {𝒰 : Set ℂ} {z : ℂ} {φ : ℂ → ℂ}
    (hφ : Complex.IsCaratheodoryMap 𝒰 z φ) (f : ℂ → ℝ) :
    ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f (φ (Complex.unitCircleParam θ)) := by
  rw [integral_jordanHarmonicMeasure_eq_unitCircleMeasure hφ f,
    Complex.integral_unitCircleMeasure_eq, smul_eq_mul]

/-- **Conformal invariance of Jordan harmonic measure**: if `F` maps a Jordan domain `𝒰`
biholomorphically onto a Jordan domain `𝒱` and extends continuously to `closure 𝒰`, then the
pushforward of `jordanHarmonicMeasure 𝒰 z` under `F` equals `jordanHarmonicMeasure 𝒱 (F z)`. -/
theorem jordanHarmonicMeasure_map_of_conformal {𝒰 𝒱 : Set ℂ} {F : ℂ → ℂ} {z : ℂ}
    (h𝒰 : TauCeti.IsJordanDomain 𝒰) (h𝒱 : TauCeti.IsJordanDomain 𝒱) (hz : z ∈ 𝒰)
    (hFc : ContinuousOn F (closure 𝒰)) (hFd : DifferentiableOn ℂ F 𝒰)
    (hFbij : BijOn F 𝒰 𝒱) :
    (jordanHarmonicMeasure 𝒰 z).map F = jordanHarmonicMeasure 𝒱 (F z) := by
  obtain ⟨φ, hφ⟩ := Complex.IsCaratheodoryMap.exists h𝒰 hz
  have hFφ : Complex.IsCaratheodoryMap 𝒱 (F z) (F ∘ φ) :=
    hφ.comp h𝒱 hFc hFd hFbij
  rw [jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap hφ,
    jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap hFφ]
  let F' : ℂ → ℂ := (closure 𝒰).indicator F
  have hF'_meas : Measurable F' :=
    measurable_indicator_of_continuousOn_isClosed isClosed_closure hFc
  let φ' : ℂ → ℂ := (closedBall (0 : ℂ) 1).indicator φ
  have hφ'_meas : Measurable φ' :=
    measurable_indicator_of_continuousOn_isClosed isClosed_closedBall hφ.continuousOn
  have hF'_ae : F' =ᵐ[Complex.unitCircleMeasure.map φ] F := by
    rw [← jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap hφ]
    filter_upwards [ae_mem_frontier_jordanHarmonicMeasure h𝒰 hz] with ζ hζ
    exact Set.indicator_of_mem (frontier_subset_closure hζ) F
  have hφ'_ae : φ' =ᵐ[Complex.unitCircleMeasure] φ := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    exact Set.indicator_of_mem (sphere_subset_closedBall hw) φ
  have hcomp_ae : (fun w ↦ F' (φ' w)) =ᵐ[Complex.unitCircleMeasure] (F ∘ φ) := by
    filter_upwards [Complex.ae_mem_unitCircleSet] with w hw
    have hw_cl : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
    have hφw_cl : φ w ∈ closure 𝒰 := hφ.bijOn_closure.mapsTo hw_cl
    dsimp only [φ', F']
    rw [Set.indicator_of_mem hw_cl φ, Set.indicator_of_mem hφw_cl F]
    rfl
  rw [← Measure.map_congr hF'_ae, ← Measure.map_congr hφ'_ae, Measure.map_map hF'_meas hφ'_meas]
  exact Measure.map_congr hcomp_ae

end JordanHarmonicMeasure

/-! ### 4. Dirichlet Problem and 2D Brownian Exit Law on Jordan Domains -/

section DirichletAndBrownianExit

private lemma harmonicAt_comp_analyticAt {f : ℂ → ℝ} {g : ℂ → ℂ} {x : ℂ}
    (hf : HarmonicAt f (g x)) (hg : AnalyticAt ℂ g x) : HarmonicAt (f ∘ g) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) (g x) hf
  obtain ⟨F, hF, hFeq⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun y hy ↦ hball hy)
  have hev : (f ∘ g) =ᶠ[𝓝 x] fun y ↦ (F (g y)).re := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (ball_mem_nhds (g x) hr)] with y hy
    exact (hFeq hy).symm
  exact (harmonicAt_congr_nhds hev).mpr
    ((hF (g x) (mem_ball_self hr)).comp hg).harmonicAt_re

private lemma harmonicOnNhd_comp_differentiableOn {f : ℂ → ℝ} {g : ℂ → ℂ} {U V : Set ℂ}
    (hVo : IsOpen V) (hf : HarmonicOnNhd f U) (hg : DifferentiableOn ℂ g V)
    (hmaps : MapsTo g V U) : HarmonicOnNhd (f ∘ g) V := fun x hx ↦
  harmonicAt_comp_analyticAt (hf (g x) (hmaps hx)) (hg.analyticAt (hVo.mem_nhds hx))

private lemma integral_jordanHarmonicMeasure_eq_planarPoissonIntegral {𝒰 : Set ℂ} {z₀ z : ℂ}
    {φ : ℂ → ℂ} (hφ : Complex.IsCaratheodoryMap 𝒰 z₀ φ) {f : ℂ → ℝ}
    (hf : ContinuousOn f (frontier 𝒰)) (hz : z ∈ 𝒰) :
    ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z =
      TauCeti.planarPoissonIntegral (f ∘ φ) 0 1 (Function.invFunOn φ (ball 0 1) z) := by
  have h𝒰 : TauCeti.IsJordanDomain 𝒰 := hφ.isJordanDomain
  let g : ℂ → ℝ := f ∘ φ
  have hg_cont : ContinuousOn g (sphere (0 : ℂ) 1) :=
    hf.comp (hφ.continuousOn.mono sphere_subset_closedBall) hφ.bijOn_sphere.mapsTo
  have hg_cont' : ContinuousOn g (sphere (0 : ℂ) |(1 : ℝ)|) := by rwa [abs_one]
  have hg_ci : CircleIntegrable g 0 1 := hg_cont'.circleIntegrable'
  classical
  let u : ℂ → ℝ := fun ζ ↦
    if ζ ∈ sphere (0 : ℂ) 1 then g ζ else TauCeti.planarPoissonIntegral g 0 1 ζ
  have hu_harm : HarmonicOnNhd u (ball (0 : ℂ) 1) := by
    have hP : HarmonicOnNhd (TauCeti.planarPoissonIntegral g 0 1) (sphere (0 : ℂ) 1)ᶜ := by
      simpa only [abs_one] using TauCeti.harmonicOnNhd_planarPoissonIntegral hg_ci
    intro ζ hζ
    have hmem : (sphere (0 : ℂ) 1)ᶜ ∈ 𝓝 ζ :=
      isClosed_sphere.isOpen_compl.mem_nhds fun hsp ↦
        (mem_ball_zero_iff.mp hζ).ne (mem_sphere_zero_iff_norm.mp hsp)
    have hev : u =ᶠ[𝓝 ζ] TauCeti.planarPoissonIntegral g 0 1 := by
      filter_upwards [hmem] with η hη
      exact ite_eq_right hη
    exact (harmonicAt_congr_nhds hev).mpr (hP ζ (mem_of_mem_nhds hmem))
  have hu_cont : ContinuousOn u (closedBall (0 : ℂ) 1) := by
    rw [← ball_union_sphere]
    intro ζ hζ
    rcases hζ with hζ | hζ
    · exact ((hu_harm ζ hζ).1.continuousAt).continuousWithinAt
    · have huζ : u ζ = g ζ := ite_eq_left hζ
      refine continuousWithinAt_union.2 ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, huζ]
        have hζ' : ζ ∈ sphere (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
        have htend : Tendsto (TauCeti.planarPoissonIntegral g 0 1) (𝓝[ball 0 1] ζ) (𝓝 (g ζ)) := by
          have ht := TauCeti.tendsto_planarPoissonIntegral hg_cont' hζ'
          rwa [abs_one] at ht
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η hη
        have hnot : η ∉ sphere (0 : ℂ) 1 := fun hsp ↦
          (mem_ball_zero_iff.mp hη).ne (mem_sphere_zero_iff_norm.mp hsp)
        exact (ite_eq_right hnot).symm
      · exact (hg_cont ζ hζ).congr (fun η hη ↦ ite_eq_left hη) huζ
  let w : ℂ := Function.invFunOn φ (ball 0 1) z
  have hw_ball : w ∈ ball (0 : ℂ) 1 := Function.invFunOn_mem (hφ.bijOn_ball.surjOn hz)
  have hφw : φ w = z := Function.invFunOn_eq (hφ.bijOn_ball.surjOn hz)
  let m : ℂ → ℂ := fun ζ ↦ (ζ - (-w)) / (1 - (starRingEnd ℂ) (-w) * ζ)
  have hm_car : Complex.IsCaratheodoryMap (ball (0 : ℂ) 1) w m :=
    Complex.isCaratheodoryMap_moebius hw_ball
  have hφm_car : Complex.IsCaratheodoryMap 𝒰 z (φ ∘ m) := by
    rw [← hφw]
    have hφ_cl : ContinuousOn φ (closure (ball (0 : ℂ) 1)) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hφ.continuousOn
    exact hm_car.comp h𝒰 hφ_cl hφ.differentiableOn hφ.bijOn_ball
  have hum_hc : HarmonicContOnCl (u ∘ m) (ball (0 : ℂ) 1) := by
    refine ⟨harmonicOnNhd_comp_differentiableOn isOpen_ball hu_harm hm_car.differentiableOn
        hm_car.bijOn_ball.mapsTo, ?_⟩
    have hu_cont' : ContinuousOn u (closure (ball (0 : ℂ) 1)) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hu_cont'.comp hm_car.continuousOn hm_car.bijOn_closure.mapsTo
  have hpoisson := hum_hc.circleAverage_poissonKernel_smul (mem_ball_self zero_lt_one)
  have hkernel_eq : Real.circleAverage (poissonKernel 0 0 • (u ∘ m)) 0 1 =
      Real.circleAverage (f ∘ (φ ∘ m)) 0 1 := by
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hζ_sp : ζ ∈ sphere (0 : ℂ) 1 := by simpa using hζ
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ_sp
    have hK : poissonKernel 0 0 ζ = 1 := by
      simp [poissonKernel_def, hζ_norm]
    have hmζ_sp : m ζ ∈ sphere (0 : ℂ) 1 := by
      simpa [frontier_ball (0 : ℂ) one_ne_zero] using hm_car.bijOn_sphere.mapsTo hζ_sp
    change poissonKernel 0 0 ζ * u (m ζ) = f (φ (m ζ))
    rw [hK, one_mul]
    dsimp only [u]
    rw [ite_eq_left hmζ_sp]
    rfl
  have hm0 : (u ∘ m) 0 = TauCeti.planarPoissonIntegral g 0 1 w := by
    have hw_not : w ∉ sphere (0 : ℂ) 1 := fun hsp ↦
      (mem_ball_zero_iff.mp hw_ball).ne (mem_sphere_zero_iff_norm.mp hsp)
    dsimp only [Function.comp_apply, u]
    rw [hm_car.apply_zero, ite_eq_right hw_not]
  rw [hkernel_eq] at hpoisson
  have havg : Real.circleAverage (f ∘ (φ ∘ m)) 0 1 =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f ((φ ∘ m) (Complex.unitCircleParam θ)) := by
    simp only [Real.circleAverage_def, smul_eq_mul, Function.comp_apply]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Complex.unitCircleParam_eq_circleMap]
  rw [integral_jordanHarmonicMeasure_eq_circleAverage hφm_car f, ← havg, hpoisson, hm0]

/-- For continuous boundary data `f` on `frontier 𝒰`, `z ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z`
is harmonic on `𝒰`. -/
theorem harmonicOnNhd_integral_jordanHarmonicMeasure {𝒰 : Set ℂ} (h𝒰 : TauCeti.IsJordanDomain 𝒰)
    {f : ℂ → ℝ} (hf : ContinuousOn f (frontier 𝒰)) :
    HarmonicOnNhd (fun z ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z) 𝒰 := by
  obtain ⟨φ, hφ⟩ := Complex.IsCaratheodoryMap.exists h𝒰 h𝒰.nonempty.some_mem
  let g : ℂ → ℝ := f ∘ φ
  have hg_cont : ContinuousOn g (sphere (0 : ℂ) 1) :=
    hf.comp (hφ.continuousOn.mono sphere_subset_closedBall) hφ.bijOn_sphere.mapsTo
  have hg_cont' : ContinuousOn g (sphere (0 : ℂ) |(1 : ℝ)|) := by rwa [abs_one]
  have hg_ci : CircleIntegrable g 0 1 := hg_cont'.circleIntegrable'
  have hP : HarmonicOnNhd (TauCeti.planarPoissonIntegral g 0 1) (ball (0 : ℂ) 1) := by
    have hP0 : HarmonicOnNhd (TauCeti.planarPoissonIntegral g 0 1) (sphere (0 : ℂ) 1)ᶜ := by
      simpa only [abs_one] using TauCeti.harmonicOnNhd_planarPoissonIntegral hg_ci
    exact hP0.mono fun w hw hsp ↦ (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hsp)
  let φ_inv : ℂ → ℂ := Function.invFunOn φ (ball 0 1)
  have hφ_inv_diff : DifferentiableOn ℂ φ_inv 𝒰 := by
    rw [← hφ.bijOn_ball.image_eq]
    exact DifferentiableOn.invFunOn hφ.differentiableOn isOpen_ball hφ.bijOn_ball.injOn
  have hφ_inv_maps : MapsTo φ_inv 𝒰 (ball 0 1) := fun z hz ↦
    Function.invFunOn_mem (hφ.bijOn_ball.surjOn hz)
  have hcomp : HarmonicOnNhd (TauCeti.planarPoissonIntegral g 0 1 ∘ φ_inv) 𝒰 :=
    harmonicOnNhd_comp_differentiableOn h𝒰.isOpen hP hφ_inv_diff hφ_inv_maps
  intro z hz
  have hev : (fun w ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 w) =ᶠ[𝓝 z]
      (TauCeti.planarPoissonIntegral g 0 1 ∘ φ_inv) := by
    filter_upwards [h𝒰.isOpen.mem_nhds hz] with w hw
    exact integral_jordanHarmonicMeasure_eq_planarPoissonIntegral hφ hf hw
  exact (harmonicAt_congr_nhds hev).mpr (hcomp z hz)

/-- For continuous boundary data `f` on `frontier 𝒰`, `z ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z`
is continuous on `𝒰`. -/
theorem continuousOn_integral_jordanHarmonicMeasure {𝒰 : Set ℂ} (h𝒰 : TauCeti.IsJordanDomain 𝒰)
    {f : ℂ → ℝ} (hf : ContinuousOn f (frontier 𝒰)) :
    ContinuousOn (fun z ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z) 𝒰 :=
  (harmonicOnNhd_integral_jordanHarmonicMeasure h𝒰 hf).contDiffOn.continuousOn

/-- **Boundary attainment for Jordan harmonic measure**: for continuous boundary data `f` on
`frontier 𝒰` and `ζ ∈ frontier 𝒰`, `∫ ξ, f ξ ∂jordanHarmonicMeasure 𝒰 z → f ζ` as `z → ζ`
within `𝒰`. -/
theorem tendsto_integral_jordanHarmonicMeasure_frontier {𝒰 : Set ℂ}
    (h𝒰 : TauCeti.IsJordanDomain 𝒰) {f : ℂ → ℝ} (hf : ContinuousOn f (frontier 𝒰))
    {ζ : ℂ} (hζ : ζ ∈ frontier 𝒰) :
    Tendsto (fun z ↦ ∫ ξ, f ξ ∂jordanHarmonicMeasure 𝒰 z) (𝓝[𝒰] ζ) (𝓝 (f ζ)) := by
  obtain ⟨φ, hφ⟩ := Complex.IsCaratheodoryMap.exists h𝒰 h𝒰.nonempty.some_mem
  obtain ⟨w₀, hw₀_sp, hw₀_eq⟩ := hφ.bijOn_sphere.surjOn hζ
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hφc : ContinuousOn φ (closure (ball (0 : ℂ) 1)) := hcl ▸ hφ.continuousOn
  have hφi : InjOn φ (closure (ball (0 : ℂ) 1)) := hcl ▸ hφ.injOn_closedBall
  let he := TauCeti.closureHomeomorph (U := ball (0 : ℂ) 1) (f := φ) (F := φ) isBounded_ball hφc
    (fun _ _ ↦ rfl) hφi
  have he_apply (x : closure (ball (0 : ℂ) 1)) : (he x : ℂ) = φ x :=
    TauCeti.coe_closureHomeomorph_apply isBounded_ball hφc (fun _ _ ↦ rfl) hφi x
  let φ_inv : ℂ → ℂ := Function.invFunOn φ (ball 0 1)
  have hw₀_cl : w₀ ∈ closure (ball (0 : ℂ) 1) := hcl ▸ sphere_subset_closedBall hw₀_sp
  have hζ_cl : ζ ∈ closure (φ '' ball 0 1) := by
    rw [hφ.bijOn_ball.image_eq]
    exact frontier_subset_closure hζ
  have he_symm_ζ : (he.symm ⟨ζ, hζ_cl⟩ : ℂ) = w₀ := by
    have h1 : he ⟨w₀, hw₀_cl⟩ = ⟨ζ, hζ_cl⟩ := Subtype.ext <| by
      rw [he_apply]
      exact hw₀_eq
    simpa using (congrArg Subtype.val (congrArg he.symm h1)).symm
  have htend_inv : Tendsto φ_inv (𝓝[𝒰] ζ) (𝓝[ball 0 1] w₀) := by
    classical
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont_sub : Continuous (fun y : closure (φ '' ball 0 1) ↦ (he.symm y : ℂ)) :=
        continuous_subtypeVal.comp he.symm.continuous
      have hcont_at : Tendsto (fun z : ℂ ↦ if h : z ∈ closure (φ '' ball 0 1) then
          (he.symm ⟨z, h⟩ : ℂ) else 0) (𝓝[𝒰] ζ) (𝓝 w₀) := by
        have hcont_on : ContinuousOn (fun z : ℂ ↦ if h : z ∈ closure (φ '' ball 0 1) then
            (he.symm ⟨z, h⟩ : ℂ) else 0) (closure (φ '' ball 0 1)) := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact hcont_sub.congr fun y ↦ by
            have hy2 : y.val ∈ closure (φ '' ball 0 1) := y.property
            change (he.symm y : ℂ) =
              if h : y.val ∈ closure (φ '' ball 0 1) then (he.symm ⟨y.val, h⟩ : ℂ) else 0
            split_ifs
            rfl
        have hsub : 𝒰 ⊆ closure (φ '' ball 0 1) := by
          rw [hφ.bijOn_ball.image_eq]
          exact subset_closure
        have ht := (hcont_on ζ hζ_cl).mono_left (nhdsWithin_mono ζ hsub)
        have hval : (fun z : ℂ ↦ if h : z ∈ closure (φ '' ball 0 1) then
            (he.symm ⟨z, h⟩ : ℂ) else 0) ζ = w₀ := by
          dsimp only
          split_ifs
          exact he_symm_ζ
        rwa [hval] at ht
      refine hcont_at.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_cl : z ∈ closure (φ '' ball 0 1) := by
        rw [hφ.bijOn_ball.image_eq]
        exact subset_closure hz
      have hdite : (if h : z ∈ closure (φ '' ball 0 1) then
          (he.symm ⟨z, h⟩ : ℂ) else 0) = (he.symm ⟨z, hz_cl⟩ : ℂ) := by
        split_ifs
        rfl
      rw [hdite]
      have hmem_ball : φ_inv z ∈ ball 0 1 := Function.invFunOn_mem (hφ.bijOn_ball.surjOn hz)
      have he_eq : he ⟨φ_inv z, hcl ▸ ball_subset_closedBall hmem_ball⟩ = ⟨z, hz_cl⟩ :=
        Subtype.ext <| by
          rw [he_apply]
          exact Function.invFunOn_eq (hφ.bijOn_ball.surjOn hz)
      simpa using (congrArg Subtype.val (congrArg he.symm he_eq)).symm
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact Function.invFunOn_mem (hφ.bijOn_ball.surjOn hz)
  have hg_cont : ContinuousOn (f ∘ φ) (sphere (0 : ℂ) 1) :=
    hf.comp (hφ.continuousOn.mono sphere_subset_closedBall) hφ.bijOn_sphere.mapsTo
  have hg_cont' : ContinuousOn (f ∘ φ) (sphere (0 : ℂ) |(1 : ℝ)|) := by rwa [abs_one]
  have hw₀' : w₀ ∈ sphere (0 : ℂ) |(1 : ℝ)| := by rwa [abs_one]
  have htend_P : Tendsto (TauCeti.planarPoissonIntegral (f ∘ φ) 0 1) (𝓝[ball 0 1] w₀)
      (𝓝 ((f ∘ φ) w₀)) := by
    have ht := TauCeti.tendsto_planarPoissonIntegral hg_cont' hw₀'
    rwa [abs_one] at ht
  have htend_comp := htend_P.comp htend_inv
  have hval : (f ∘ φ) w₀ = f ζ := congrArg f hw₀_eq
  rw [hval] at htend_comp
  refine htend_comp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (integral_jordanHarmonicMeasure_eq_planarPoissonIntegral hφ hf hz).symm

/-- Extending `z ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z` by `f` on `frontier 𝒰` is continuous on
`closure 𝒰`. -/
theorem continuousOn_if_mem_integral_jordanHarmonicMeasure {𝒰 : Set ℂ}
    (h𝒰 : TauCeti.IsJordanDomain 𝒰) {f : ℂ → ℝ} (hf : ContinuousOn f (frontier 𝒰))
    [DecidablePred (· ∈ 𝒰)] :
    ContinuousOn (fun z ↦ if z ∈ 𝒰 then ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z else f z)
      (closure 𝒰) := by
  have hcl_eq : 𝒰 ∪ frontier 𝒰 = closure 𝒰 := by
    rw [h𝒰.isOpen.frontier_eq]
    exact Set.union_sdiff_cancel subset_closure
  rw [← hcl_eq]
  intro z hz
  rcases hz with hz | hz
  · have hmem : 𝒰 ∈ 𝓝 z := h𝒰.isOpen.mem_nhds hz
    have hev : (fun w ↦ if w ∈ 𝒰 then ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 w else f w) =ᶠ[𝓝 z]
        fun w ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 w := by
      filter_upwards [hmem] with w hw
      exact ite_eq_left hw
    exact (((harmonicOnNhd_integral_jordanHarmonicMeasure h𝒰 hf z hz).1.continuousAt).congr
      hev.symm).continuousWithinAt
  · have hz_not : z ∉ 𝒰 := (h𝒰.isOpen.frontier_eq ▸ hz).2
    have hval : (if z ∈ 𝒰 then ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z else f z) = f z :=
      ite_eq_right hz_not
    refine continuousWithinAt_union.2 ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, hval]
      refine (tendsto_integral_jordanHarmonicMeasure_frontier h𝒰 hf hz).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (ite_eq_left hw).symm
    · refine (hf z hz).congr (fun w hw ↦ ?_) hval
      have hw_not : w ∉ 𝒰 := (h𝒰.isOpen.frontier_eq ▸ hw).2
      exact ite_eq_right hw_not

/-- **Uniqueness of the Dirichlet problem on Jordan domains**: any function `u` harmonic on `𝒰`,
continuous on `closure 𝒰`, and matching `f` on `frontier 𝒰` equals
`z ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z` on `𝒰`. -/
theorem eqOn_integral_jordanHarmonicMeasure_of_harmonicOnNhd {𝒰 : Set ℂ}
    (h𝒰 : TauCeti.IsJordanDomain 𝒰) {u f : ℂ → ℝ} (hu_harm : HarmonicOnNhd u 𝒰)
    (hu_cont : ContinuousOn u (closure 𝒰)) (hu_bdry : EqOn u f (frontier 𝒰)) :
    EqOn u (fun z ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z) 𝒰 := by
  obtain ⟨φ, hφ⟩ := Complex.IsCaratheodoryMap.exists h𝒰 h𝒰.nonempty.some_mem
  have huf_cont : ContinuousOn f (frontier 𝒰) :=
    (hu_cont.mono frontier_subset_closure).congr fun z hz ↦ (hu_bdry hz).symm
  have hcomp_hc : HarmonicContOnCl (u ∘ φ) (ball (0 : ℂ) 1) := by
    refine ⟨harmonicOnNhd_comp_differentiableOn isOpen_ball hu_harm hφ.differentiableOn
        hφ.bijOn_ball.mapsTo, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hu_cont.comp hφ.continuousOn hφ.bijOn_closure.mapsTo
  intro z hz
  let w : ℂ := Function.invFunOn φ (ball 0 1) z
  have hw_ball : w ∈ ball (0 : ℂ) 1 := Function.invFunOn_mem (hφ.bijOn_ball.surjOn hz)
  have hφw : φ w = z := Function.invFunOn_eq (hφ.bijOn_ball.surjOn hz)
  have hrep := hcomp_hc.circleAverage_poissonKernel_smul hw_ball
  have hsphere : Real.circleAverage (poissonKernel 0 w • (u ∘ φ)) 0 1 =
      Real.circleAverage (poissonKernel 0 w • (f ∘ φ)) 0 1 := by
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hζ_sp : ζ ∈ sphere (0 : ℂ) 1 := by simpa using hζ
    change poissonKernel 0 w ζ * u (φ ζ) = poissonKernel 0 w ζ * f (φ ζ)
    rw [hu_bdry (hφ.bijOn_sphere.mapsTo hζ_sp)]
  rw [hsphere] at hrep
  have hP : TauCeti.planarPoissonIntegral (f ∘ φ) 0 1 w = u z := by
    rw [TauCeti.planarPoissonIntegral_def, hrep]
    exact congrArg u hφw
  rw [← hP]
  exact (integral_jordanHarmonicMeasure_eq_planarPoissonIntegral hφ huf_cont hz).symm

end DirichletAndBrownianExit

end ProbabilityTheory

namespace TauCeti.Probability

section BrownianExit

/-- **Brownian exit law from a Jordan domain**: for a 2D independent Brownian motion
`W : Fin 2 → ℝ≥0 → Ω → ℝ` under `P`, a Jordan domain `𝒰 ⊆ ℂ`, and an interior starting point
`z ∈ 𝒰`, the exit distribution of `X t ω := z + Complex.complexToEuclidean2.symm (planarBM W t ω)`
from `𝒰` equals `jordanHarmonicMeasure 𝒰 z`. -/
theorem IsBrownianVector.map_stopped_firstExitTime_eq_jordanHarmonicMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianVector W P) {𝒰 : Set ℂ} (h𝒰 : TauCeti.IsJordanDomain 𝒰) {z : ℂ}
    (hz : z ∈ 𝒰) :
    P.map (fun ω ↦ z + Complex.complexToEuclidean2.symm (planarBM W
      ((firstExitTime (fun t ω' ↦ z + Complex.complexToEuclidean2.symm (planarBM W t ω'))
        𝒰 ω).untopD 0) ω)) = jordanHarmonicMeasure 𝒰 z := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, hW'_meas, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let zE : EuclideanSpace ℝ (Fin 2) := Complex.complexToEuclidean2 z
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := euclideanDisplacedProcess zE W'
  let X : ℝ≥0 → Ω → ℂ := fun t ω ↦ Complex.complexToEuclidean2.symm (Y t ω)
  let Xorig : ℝ≥0 → Ω → ℂ := fun t ω ↦ z + Complex.complexToEuclidean2.symm (planarBM W t ω)
  let 𝒰E : Set (EuclideanSpace ℝ (Fin 2)) := Complex.complexToEuclidean2 '' 𝒰
  have h𝒰E_open : IsOpen 𝒰E := Complex.complexToEuclidean2.toHomeomorph.isOpen_image.mpr h𝒰.isOpen
  have h𝒰E_bdd : Bornology.IsBounded 𝒰E :=
    Complex.complexToEuclidean2.lipschitzWith.isBounded_image h𝒰.isBounded
  have hY_cont : ∀ ω, Continuous (Y · ω) :=
    fun ω ↦ continuous_euclideanDisplacedProcess zE fun i ↦ hW'_cont i ω
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ Complex.complexToEuclidean2.symm.continuous.comp (hY_cont ω)
  have hY_zero : ∀ ω, Y 0 ω = zE :=
    fun ω ↦ euclideanDisplacedProcess_zero_of_eq_zero zE fun i ↦ hW'_zero i ω
  have hX_zero : ∀ ω, X 0 ω = z := fun ω ↦ by simp [X, hY_zero ω, zE]
  have hY_adp : Adapted ℱ Y := adapted_euclideanDisplacedProcess zE fun i ↦ hW'_filt.2.2.1 i
  have hX_adp : Adapted ℱ X := fun t ↦ Complex.complexToEuclidean2.symm.continuous.measurable.comp
    (hY_adp t)
  have hτ_eq : firstExitTime X 𝒰 = firstExitTime Y 𝒰E := by
    ext1 ω
    simp only [firstExitTime_apply]
    congr 1
    ext t
    have heq : ∀ r : ℝ≥0, X r ω ∉ 𝒰 ↔ Y r ω ∉ 𝒰E := fun r ↦ by
      simp only [X, 𝒰E, mem_image]
      constructor
      · intro h ⟨c, hc, hce⟩
        apply h
        have hc' : c = Complex.complexToEuclidean2.symm (Y r ω) := by
          rw [← hce, Complex.complexToEuclidean2.symm_apply_apply]
        rwa [← hc']
      · intro h hc
        exact h ⟨_, hc, Complex.complexToEuclidean2.apply_symm_apply _⟩
    simp_rw [heq]
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X 𝒰
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont h𝒰.isOpen
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ := by
    dsimp only [τ]
    rw [hτ_eq]
    exact hW'_ind.ae_firstExitTime_lt_top_of_isBounded zE h𝒰E_bdd
  let Z : Ω → ℂ := fun ω ↦ X ((τ ω).untopD 0) ω
  have hZ_meas : Measurable Z :=
    (measurable_stopped_untopD hX_adp hX_cont hτ_st).mono hτ_st.measurableSpace_le le_rfl
  have hae_Z : (fun ω ↦ Xorig ((firstExitTime Xorig 𝒰 ω).untopD 0) ω) =ᵐ[P] Z := by
    filter_upwards [hWW'] with ω hω
    have hpath : ∀ t, Xorig t ω = X t ω := fun t ↦ by
      have hYt : Y t ω = Complex.complexToEuclidean2 z + planarBM W t ω := by
        ext i
        simp [Y, zE, euclideanDisplacedProcess_apply, planarBM_apply, hω i t]
      simp only [X, Xorig, hYt, map_add, Complex.complexToEuclidean2.symm_apply_apply]
    have htime : firstExitTime Xorig 𝒰 ω = τ ω := by
      simp only [τ, firstExitTime_apply]
      simp_rw [hpath]
    simp only [Z, htime, hpath]
  change P.map (fun ω ↦ Xorig ((firstExitTime Xorig 𝒰 ω).untopD 0) ω) = jordanHarmonicMeasure 𝒰 z
  rw [Measure.map_congr hae_Z]
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZ_meas .univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (jordanHarmonicMeasure 𝒰 z) :=
    isProbabilityMeasure_jordanHarmonicMeasure h𝒰 hz
  let μ₁ : FiniteMeasure ℂ := ⟨P.map Z, inferInstance⟩
  let μ₂ : FiniteMeasure ℂ := ⟨jordanHarmonicMeasure 𝒰 z, inferInstance⟩
  suffices hμ : μ₁ = μ₂ from congrArg FiniteMeasure.toMeasure hμ
  refine FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
  change ∫ w, f w ∂P.map Z = ∫ w, f w ∂jordanHarmonicMeasure 𝒰 z
  rw [integral_map hZ_meas.aemeasurable f.continuous.aestronglyMeasurable]
  classical
  let ψ : ℂ → ℝ := fun w ↦ if w ∈ 𝒰 then ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 w else f w
  have hψ_harm : HarmonicOnNhd ψ 𝒰 := by
    have h0 := harmonicOnNhd_integral_jordanHarmonicMeasure h𝒰 f.continuous.continuousOn
    intro w hw
    have hev : ψ =ᶠ[𝓝 w] fun y ↦ ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 y := by
      filter_upwards [h𝒰.isOpen.mem_nhds hw] with y hy
      exact ite_eq_left hy
    exact (harmonicAt_congr_nhds hev).mpr (h0 w hw)
  have hψ_cont : ContinuousOn ψ (closure 𝒰) :=
    continuousOn_if_mem_integral_jordanHarmonicMeasure h𝒰 f.continuous.continuousOn
  have hψ_z : ψ z = ∫ ζ, f ζ ∂jordanHarmonicMeasure 𝒰 z := ite_eq_left hz
  rw [← hψ_z]
  obtain ⟨φ, hφ⟩ := Complex.IsCaratheodoryMap.exists h𝒰 hz
  let rk : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrk_pos (k : ℕ) : 0 < rk k := by
    dsimp only [rk]
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hrk_lt (k : ℕ) : rk k < 1 := by
    dsimp only [rk]
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hrk_tend : Tendsto rk atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [rk] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  let Vk : ℕ → Set ℂ := fun k ↦ φ '' ball 0 (rk k)
  let VkE : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ Complex.complexToEuclidean2 '' Vk k
  have hVk_open (k : ℕ) : IsOpen (Vk k) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (hφ.differentiableOn.mono (ball_subset_ball (hrk_lt k).le))
      (hφ.bijOn_ball.injOn.mono (ball_subset_ball (hrk_lt k).le))
  have hVk_cl_sub (k : ℕ) : closure (Vk k) ⊆ 𝒰 := by
    have hcpt : IsCompact (φ '' closedBall 0 (rk k)) :=
      (isCompact_closedBall 0 (rk k)).image_of_continuousOn
        (hφ.continuousOn.mono (closedBall_subset_closedBall (hrk_lt k).le))
    have hsub : Vk k ⊆ φ '' closedBall 0 (rk k) := image_mono ball_subset_closedBall
    have himg_sub : φ '' closedBall 0 (rk k) ⊆ 𝒰 := by
      rw [← hφ.bijOn_ball.image_eq]
      exact image_mono (closedBall_subset_ball (hrk_lt k))
    exact (closure_minimal hsub hcpt.isClosed).trans himg_sub
  have hz_Vk (k : ℕ) : z ∈ Vk k :=
    ⟨0, mem_ball_self (hrk_pos k), hφ.apply_zero⟩
  have hVk_sub_U (k : ℕ) : Vk k ⊆ 𝒰 := subset_closure.trans (hVk_cl_sub k)
  let τk : ℕ → Ω → WithTop ℝ≥0 := fun k ↦ firstExitTime X (Vk k)
  have hτk_int (k : ℕ) : ∫ ω, ψ (X ((τk k ω).untopD 0) ω) ∂P = ψ z := by
    have hVkE_open : IsOpen (VkE k) :=
      Complex.complexToEuclidean2.toHomeomorph.isOpen_image.mpr (hVk_open k)
    have hVkE_bdd : Bornology.IsBounded (VkE k) :=
      Complex.complexToEuclidean2.lipschitzWith.isBounded_image (h𝒰.isBounded.subset (hVk_sub_U k))
    have hzE_VkE : zE ∈ VkE k := ⟨z, hz_Vk k, rfl⟩
    have hcl_eq : closure (VkE k) = Complex.complexToEuclidean2 '' closure (Vk k) :=
      (Complex.complexToEuclidean2.toHomeomorph.image_closure (Vk k)).symm
    have hharmE : HarmonicOnNhd (ψ ∘ Complex.complexToEuclidean2.symm) (closure (VkE k)) := by
      rw [hcl_eq, Complex.harmonicOnNhd_comp_complexToEuclidean2_symm_iff]
      exact hψ_harm.mono (hVk_cl_sub k)
    have hτk_eq : τk k = firstExitTime Y (VkE k) := by
      ext1 ω
      simp only [τk, firstExitTime_apply]
      congr 1
      ext t
      have heq : ∀ r : ℝ≥0, X r ω ∉ Vk k ↔ Y r ω ∉ VkE k := fun r ↦ by
        simp only [X, VkE, mem_image]
        constructor
        · intro h ⟨c, hc, hce⟩
          apply h
          have hc' : c = Complex.complexToEuclidean2.symm (Y r ω) := by
            rw [← hce, Complex.complexToEuclidean2.symm_apply_apply]
          rwa [← hc']
        · intro h hc
          exact h ⟨_, hc, Complex.complexToEuclidean2.apply_symm_apply _⟩
      simp_rw [heq]
    have hstop := hW'_ind.integral_stopped_eq_of_harmonicOnNhd_closure hVkE_open hVkE_bdd hzE_VkE
      hharmE
    rw [← hτk_eq] at hstop
    simpa [X, Y, zE] using hstop
  let φ_inv : ℂ → ℂ := Function.invFunOn φ (ball 0 1)
  have hφ_inv_cont : ContinuousOn φ_inv 𝒰 := by
    rw [← hφ.bijOn_ball.image_eq]
    exact (DifferentiableOn.invFunOn hφ.differentiableOn isOpen_ball
      hφ.bijOn_ball.injOn).continuousOn
  have hZk_mem (k : ℕ) {ω : Ω} (hfin : τ ω < ⊤) :
      X ((τk k ω).untopD 0) ω ∈ closure 𝒰 := by
    have hfin_k : τk k ω < ⊤ :=
      lt_of_le_of_lt (firstExitTime_mono (hVk_sub_U k) ω) hfin
    exact (frontier_subset_closure.trans (closure_mono (hVk_sub_U k)))
      (mem_frontier_of_firstExitTime_lt_top (hVk_open k) (hX_cont ω)
        (by rw [hX_zero ω]; exact hz_Vk k) hfin_k)
  have htend_ae : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ ψ (X ((τk k ω).untopD 0) ω)) atTop
      (𝓝 (f (Z ω))) := by
    filter_upwards [hτ_fin] with ω hfin
    have hZ_fr : Z ω ∈ frontier 𝒰 :=
      mem_frontier_of_firstExitTime_lt_top h𝒰.isOpen (hX_cont ω) (by rw [hX_zero ω]; exact hz) hfin
    have hψ_Z : ψ (Z ω) = f (Z ω) := by
      have hz_not : Z ω ∉ 𝒰 := (h𝒰.isOpen.frontier_eq ▸ hZ_fr).2
      exact ite_eq_right hz_not
    rw [← hψ_Z]
    have ht_time : Tendsto (fun k : ℕ ↦ (τk k ω).untopD 0) atTop (𝓝 ((τ ω).untopD 0)) := by
      rw [tendsto_order]
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ Eventually.of_forall fun k ↦ ?_⟩
      · have hs_lt_τ : (s : WithTop ℝ≥0) < τ ω := by
          cases hτw : τ ω with
          | top => exact WithTop.coe_lt_top s
          | coe t₀ =>
            rw [hτw, WithTop.untopD_coe] at hs
            exact WithTop.coe_lt_coe.mpr hs
        have hIcc_in : ∀ t ∈ Icc (0 : ℝ≥0) s, X t ω ∈ 𝒰 := fun t ht ↦
          mem_of_lt_firstExitTime (lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) hs_lt_τ)
        have hnorm_cont : ContinuousOn (fun t : ℝ≥0 ↦ ‖φ_inv (X t ω)‖) (Icc (0 : ℝ≥0) s) :=
          continuous_norm.continuousOn.comp
            (hφ_inv_cont.comp (hX_cont ω).continuousOn hIcc_in) (mapsTo_univ _ _)
        obtain ⟨tm, htm_mem, htm_max⟩ := isCompact_Icc.exists_isMaxOn
          ⟨(0 : ℝ≥0), left_mem_Icc.mpr bot_le⟩ hnorm_cont
        have htm_lt_one : ‖φ_inv (X tm ω)‖ < 1 :=
          mem_ball_zero_iff.mp (Function.invFunOn_mem (hφ.bijOn_ball.surjOn (hIcc_in tm htm_mem)))
        filter_upwards [(tendsto_order.mp hrk_tend).1 _ htm_lt_one] with k hk
        by_contra hle_s
        push Not at hle_s
        have hle_τk : τk k ω ≤ (s : WithTop ℝ≥0) := by
          cases hτkw : τk k ω with
          | top => exact absurd hτkw (lt_of_le_of_lt (firstExitTime_mono (hVk_sub_U k) ω) hfin).ne
          | coe tk =>
            rw [hτkw, WithTop.untopD_coe] at hle_s
            exact WithTop.coe_le_coe.mpr hle_s
        obtain ⟨u, hu_le, hu_not⟩ :=
          (firstExitTime_le_iff_of_isOpen (hVk_open k) (hX_cont ω) s).mp hle_τk
        have hu_norm : ‖φ_inv (X u ω)‖ < rk k :=
          (htm_max ⟨bot_le, hu_le⟩).trans_lt hk
        have hu_mem : X u ω ∈ Vk k := by
          refine ⟨φ_inv (X u ω), mem_ball_zero_iff.mpr hu_norm, ?_⟩
          exact Function.invFunOn_eq (hφ.bijOn_ball.surjOn (hIcc_in u ⟨bot_le, hu_le⟩))
        exact hu_not hu_mem
      · have hle : τk k ω ≤ τ ω := firstExitTime_mono (hVk_sub_U k) ω
        cases hτw : τ ω with
        | top => exact absurd hτw hfin.ne
        | coe t₀ =>
          cases hτkw : τk k ω with
          | top => rw [hτkw, hτw] at hle; exact absurd hle (WithTop.not_top_le_coe t₀)
          | coe tk =>
            rw [hτkw, hτw] at hle
            rw [hτw, WithTop.untopD_coe] at hs
            exact (WithTop.coe_le_coe.mp hle).trans_lt hs
    exact (hψ_cont (Z ω) (frontier_subset_closure hZ_fr)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hX_cont ω).continuousAt.tendsto.comp ht_time)
        (Eventually.of_forall fun k ↦ hZk_mem k hfin))
  obtain ⟨C₀, hC₀⟩ := h𝒰.isCompact_closure.exists_bound_of_continuousOn hψ_cont
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  let F_seq : ℕ → Ω → ℝ := fun k ω ↦ (closure 𝒰).indicator ψ (X ((τk k ω).untopD 0) ω)
  have hψ_ind_meas : Measurable ((closure 𝒰).indicator ψ) :=
    measurable_indicator_of_continuousOn_isClosed isClosed_closure hψ_cont
  have hF_meas (k : ℕ) : Measurable (F_seq k) := by
    have hst := hX_adp.isStoppingTime_firstExitTime hX_cont (hVk_open k)
    have hmX : Measurable (fun ω ↦ X ((τk k ω).untopD 0) ω) :=
      (measurable_stopped_untopD hX_adp hX_cont hst).mono hst.measurableSpace_le le_rfl
    exact hψ_ind_meas.comp hmX
  have hF_bound (k : ℕ) (ω : Ω) : ‖F_seq k ω‖ ≤ C := by
    by_cases h : X ((τk k ω).untopD 0) ω ∈ closure 𝒰
    · simp only [F_seq, Set.indicator_of_mem h]
      exact (hC₀ _ h).trans (le_max_left _ _)
    · simp [F_seq, Set.indicator_of_notMem h, hC_nn]
  have hF_ae_eq (k : ℕ) : F_seq k =ᵐ[P] fun ω ↦ ψ (X ((τk k ω).untopD 0) ω) := by
    filter_upwards [hτ_fin] with ω hfin
    exact Set.indicator_of_mem (hZk_mem k hfin) ψ
  have hF_tend_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F_seq k ω) atTop (𝓝 (f (Z ω))) := by
    filter_upwards [htend_ae, hτ_fin] with ω ht hfin
    exact ht.congr fun k ↦ (Set.indicator_of_mem (hZk_mem k hfin) ψ).symm
  have htend_int : Tendsto (fun k ↦ ∫ ω, F_seq k ω ∂P) atTop (𝓝 (∫ ω, f (Z ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun k ↦ (hF_meas k).aestronglyMeasurable) (integrable_const C)
      (fun k ↦ Eventually.of_forall (hF_bound k)) hF_tend_ae
  have hconst_int (k : ℕ) : ∫ ω, F_seq k ω ∂P = ψ z := by
    rw [integral_congr_ae (hF_ae_eq k)]
    exact hτk_int k
  exact tendsto_nhds_unique (htend_int.congr hconst_int) tendsto_const_nhds

/-- **Harmonic expectation formula on Jordan domains**: for `u` harmonic on `𝒰` and continuous on
`closure 𝒰`, `z ∈ 𝒰`, and `IsBrownianVector W P`, the stopped expectation of `u` at exit from `𝒰`
equals `u z`. -/
theorem IsBrownianVector.integral_stopped_eq_of_harmonicOnNhd_jordan {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianVector W P) {𝒰 : Set ℂ} (h𝒰 : TauCeti.IsJordanDomain 𝒰) {z : ℂ}
    (hz : z ∈ 𝒰) {u : ℂ → ℝ} (hu_harm : HarmonicOnNhd u 𝒰)
    (hu_cont : ContinuousOn u (closure 𝒰)) :
    ∫ ω, u (z + Complex.complexToEuclidean2.symm (planarBM W
      ((firstExitTime (fun t ω' ↦ z + Complex.complexToEuclidean2.symm (planarBM W t ω'))
        𝒰 ω).untopD 0) ω)) ∂P = u z := by
  have := hW.toIsPreBrownianVector.isProbabilityMeasure
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, _, hWW'⟩ :=
    hW.exists_clean_filtered_version
  let zE : EuclideanSpace ℝ (Fin 2) := Complex.complexToEuclidean2 z
  let X : ℝ≥0 → Ω → ℂ := fun t ω ↦
    Complex.complexToEuclidean2.symm (euclideanDisplacedProcess zE W' t ω)
  let Xorig : ℝ≥0 → Ω → ℂ := fun t ω ↦ z + Complex.complexToEuclidean2.symm (planarBM W t ω)
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦
    Complex.complexToEuclidean2.symm.continuous.comp
      (continuous_euclideanDisplacedProcess zE fun i ↦ hW'_cont i ω)
  have hX_adp : Adapted ℱ X := fun t ↦ Complex.complexToEuclidean2.symm.continuous.measurable.comp
    (adapted_euclideanDisplacedProcess zE (fun i ↦ hW'_filt.2.2.1 i) t)
  let τ : Ω → WithTop ℝ≥0 := firstExitTime X 𝒰
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont h𝒰.isOpen
  let Z : Ω → ℂ := fun ω ↦ X ((τ ω).untopD 0) ω
  have hZ_meas : Measurable Z :=
    (measurable_stopped_untopD hX_adp hX_cont hτ_st).mono hτ_st.measurableSpace_le le_rfl
  have hae_Z : (fun ω ↦ Xorig ((firstExitTime Xorig 𝒰 ω).untopD 0) ω) =ᵐ[P] Z := by
    filter_upwards [hWW'] with ω hω
    have hpath : ∀ t, Xorig t ω = X t ω := fun t ↦ by
      have hYt : euclideanDisplacedProcess zE W' t ω =
          Complex.complexToEuclidean2 z + planarBM W t ω := by
        ext i; simp [zE, euclideanDisplacedProcess_apply, planarBM_apply, hω i t]
      simp only [X, Xorig, hYt, map_add, Complex.complexToEuclidean2.symm_apply_apply]
    have htime : firstExitTime Xorig 𝒰 ω = τ ω := by
      simp only [τ, firstExitTime_apply]; simp_rw [hpath]
    simp only [Z, htime, hpath]
  have hmap_Z : P.map Z = jordanHarmonicMeasure 𝒰 z := by
    rw [← Measure.map_congr hae_Z]
    exact hW.map_stopped_firstExitTime_eq_jordanHarmonicMeasure h𝒰 hz
  have hu_ind : (frontier 𝒰).indicator u =ᵐ[P.map Z] u := by
    have hfr : ∀ᵐ w ∂(P.map Z), w ∈ frontier 𝒰 := by
      rw [hmap_Z]
      exact ae_mem_frontier_jordanHarmonicMeasure h𝒰 hz
    filter_upwards [hfr] with w hw
    exact Set.indicator_of_mem hw u
  have hu_aesm : AEStronglyMeasurable u (P.map Z) :=
    AEStronglyMeasurable.congr
      (measurable_indicator_of_continuousOn_isClosed isClosed_frontier
        (hu_cont.mono frontier_subset_closure)).aestronglyMeasurable
      hu_ind
  have hae_uZ : (fun ω ↦ u (Xorig ((firstExitTime Xorig 𝒰 ω).untopD 0) ω)) =ᵐ[P]
      fun ω ↦ u (Z ω) :=
    hae_Z.mono fun _ hω ↦ congrArg u hω
  rw [integral_congr_ae hae_uZ, ← integral_map hZ_meas.aemeasurable hu_aesm, hmap_Z]
  exact (eqOn_integral_jordanHarmonicMeasure_of_harmonicOnNhd h𝒰 hu_harm hu_cont
    (fun _ _ ↦ rfl) hz).symm

end BrownianExit

end TauCeti.Probability

namespace ProbabilityTheory

/-! ### 5. Concrete Non-Vacuity Witness on the Unit Disk -/

section NonVacuityWitness

/-- On the unit disk `ball (0 : ℂ) 1` centered at `0`, `jordanHarmonicMeasure` coincides with
`Complex.unitCircleMeasure`. -/
theorem jordanHarmonicMeasure_ball_zero_one_zero :
    jordanHarmonicMeasure (ball (0 : ℂ) 1) 0 = Complex.unitCircleMeasure := by
  rw [jordanHarmonicMeasure_eq_map_of_isCaratheodoryMap Complex.isCaratheodoryMap_id_ball_zero_one,
    Measure.map_id]

/-- Exit law of canonical planar Brownian motion from the unit disk starting at `0` equals
`Complex.unitCircleMeasure`. -/
theorem piGluedWienerProcess_stopped_ball_zero_one_eq_unitCircleMeasure :
    (piGluedWienerMeasure (Fin 2)).map (fun ω ↦ Complex.complexToEuclidean2.symm
      (planarBM (piGluedWienerProcess (Fin 2))
        ((firstExitTime (fun t ω' ↦ Complex.complexToEuclidean2.symm
          (planarBM (piGluedWienerProcess (Fin 2)) t ω')) (ball (0 : ℂ) 1) ω).untopD 0) ω)) =
      Complex.unitCircleMeasure := by
  have h := (isBrownianVector_piGluedWienerProcess (Fin 2))
    |>.map_stopped_firstExitTime_eq_jordanHarmonicMeasure
      (TauCeti.isJordanDomain_ball (0 : ℂ) one_pos) (mem_ball_self zero_lt_one)
  simpa [zero_add, jordanHarmonicMeasure_ball_zero_one_zero] using h

end NonVacuityWitness

end ProbabilityTheory

end
