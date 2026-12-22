/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Subharmonic Disc Green–Poisson $L^Q$ Estimate

Under standard Lean axioms, elementary polar-calculus proof of the uniform $L^Q$ ($Q \ge 1$)
estimate for smooth
nonpositive subharmonic functions on complex discs `ball (0 : ℂ) (2 * R)`, used as the 1D
complex-line engine for `KolodziejIntegrability`.

## Main declarations

- `TauCeti.KolodziejHarmonic.unitVec`, `TauCeti.KolodziejHarmonic.unitVec_def`,
  `TauCeti.KolodziejHarmonic.unitVec_norm`, `TauCeti.KolodziejHarmonic.unitVec_neg_mul_unitVec`,
  `TauCeti.KolodziejHarmonic.norm_smul_unitVec`, `TauCeti.KolodziejHarmonic.continuous_unitVec`,
  `TauCeti.KolodziejHarmonic.continuous_polar_prod`: unit-circle parametrization helpers.
- `TauCeti.KolodziejHarmonic.lap2D`, `TauCeti.KolodziejHarmonic.lap2D_def`:
  real Laplacian `4 Re(leviForm w z 1 1)` on `ℂ`.
- `TauCeti.KolodziejHarmonic.lintegral_ball_eq_polar`: polar Lebesgue integral on `ball (0 : ℂ) R`.
- `TauCeti.KolodziejHarmonic.disc2DConst`, `TauCeti.KolodziejHarmonic.disc2DConst_def`,
  `TauCeti.KolodziejHarmonic.disc2DConst_pos`,
    `TauCeti.KolodziejHarmonic.lintegral_neg_rpow_disc_le`:
  explicit 2D disc $L^Q$ bound.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace TauCeti.KolodziejHarmonic

/-- The unit complex number `cos θ + i sin θ`. -/
def unitVec (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def (θ : ℝ) :
    unitVec θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := rfl

/-- The unit complex vector `unitVec θ` has norm `1`. -/
@[simp] theorem unitVec_norm (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have h : Complex.polarCoord.symm (1, θ) = unitVec θ := by
    simp [Complex.polarCoord_symm_apply, unitVec]
  rw [← h, Complex.norm_polarCoord_symm, abs_one]

/-- Opposite angles multiply to `1`: `unitVec (-θ) * unitVec θ = 1`. -/
@[simp] theorem unitVec_neg_mul_unitVec (θ : ℝ) : unitVec (-θ) * unitVec θ = 1 := by
  unfold unitVec
  rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  calc ((Real.cos θ : ℂ) + -(Real.sin θ : ℂ) * Complex.I) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)
      = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, Complex.ofReal_one]

/-- For `0 ≤ r`, `‖r • unitVec θ‖ = r`. -/
theorem norm_smul_unitVec {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖r • unitVec θ‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, unitVec_norm, mul_one]

private lemma polarCoord_symm_eq_smul_unitVec (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = r • unitVec θ := by
  simp only [Complex.polarCoord_symm_apply, unitVec, Complex.real_smul]

private lemma hasDerivAt_unitVec (θ : ℝ) : HasDerivAt unitVec (Complex.I * unitVec θ) θ := by
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
    simpa [Complex.ofReal_neg] using (Real.hasDerivAt_cos θ).ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ) * Complex.I)
      ((Real.cos θ : ℂ) * Complex.I) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp.mul_const Complex.I
  have h := hcos.fun_add hsin
  have hfn : (fun t : ℝ ↦ (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) = unitVec := rfl
  rw [hfn] at h
  convert h using 1
  unfold unitVec; rw [mul_add]; ring_nf; rw [Complex.I_sq]; ring

private lemma hasDerivAt_I_mul_unitVec (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.I * unitVec t) (-unitVec θ) θ := by
  convert (hasDerivAt_unitVec θ).const_mul Complex.I using 1
  ring_nf; rw [Complex.I_sq]; ring

private lemma unitVec_neg_pi : unitVec (-Real.pi) = unitVec Real.pi := by simp [unitVec]

/-- `unitVec` is continuous. -/
theorem continuous_unitVec : Continuous unitVec := by unfold unitVec; fun_prop

/-- The polar parametrization `(r, θ) ↦ r • unitVec θ` is continuous. -/
theorem continuous_polar_prod : Continuous (fun p : ℝ × ℝ ↦ p.1 • unitVec p.2) :=
  continuous_fst.smul (continuous_unitVec.comp continuous_snd)

/-- The real Laplacian `Δw = 4 ∂²w/∂z∂z̄ = 4 Re(leviForm w z 1 1)` on `ℂ`. -/
def lap2D (w : ℂ → ℝ) (z : ℂ) : ℝ := 4 * (leviForm w z 1 1).re

/-- Definitional unfolding of `lap2D`. -/
theorem lap2D_def (w : ℂ → ℝ) (z : ℂ) : lap2D w z = 4 * (leviForm w z 1 1).re := rfl

private lemma lap2D_eq_add_rotated (w : ℂ → ℝ) (z u : ℂ) (hu : ‖u‖ = 1) :
    fderiv ℝ (fderiv ℝ w) z u u +
        fderiv ℝ (fderiv ℝ w) z (Complex.I * u) (Complex.I * u) = lap2D w z := by
  have h1 : (leviForm w z u u).re = (leviForm w z 1 1).re := by
    have hsmul : leviForm w z u u = (starRingEnd ℂ u * u) * leviForm w z 1 1 := by
      conv_lhs => rw [show u = u • (1 : ℂ) by simp]
      rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    have hnorm : starRingEnd ℂ u * u = (1 : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
    rw [hsmul, hnorm, one_mul]
  have h2 := re_leviForm_apply w z u u
  simp only [smul_eq_mul] at h2
  rw [lap2D, ← h1, h2]; ring

private lemma continuousOn_lap2D {w : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s)
    (hw : ContDiffOn ℝ 2 w s) : ContinuousOn (lap2D w) s := by
  have h2 : ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ w) z) s :=
    (hw.fderiv_of_isOpen hs (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hs le_rfl
  have hlap : lap2D w = fun z ↦
      fderiv ℝ (fderiv ℝ w) z 1 1 + fderiv ℝ (fderiv ℝ w) z Complex.I Complex.I :=
    funext fun z ↦ by simpa only [mul_one] using (lap2D_eq_add_rotated w z 1 norm_one).symm
  rw [hlap]
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private def circleMean2D (w : ℂ → ℝ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, w (r • unitVec θ)

private lemma intervalIntegral_swap_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F (x, y)) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma continuousOn_intervalIntegral_snd {a b c d : ℝ} (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, F (x, y)) (Icc a b) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have : IsFiniteMeasure (volume.restrict (Ioc c d)) := ⟨by simp [Real.volume_Ioc]⟩
  simp_rw [intervalIntegral.integral_of_le hcd]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ K)
    (fun x hx ↦ ((hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy ↦ ⟨hx, hy⟩)).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (fun x hx ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hK (x, y) ⟨hx, Ioc_subset_Icc_self hy⟩)
    (integrable_const K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact hF.comp (continuousOn_id.prodMk continuousOn_const)
    (fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hy⟩)

/-- Polar radial–Laplacian identity for `C²` functions on `ball (0 : ℂ) R₀`. -/
private lemma circleMean2D_sub_eq_integral_lap {w : ℂ → ℝ} {R₀ : ℝ}
    (hw : ContDiffOn ℝ 2 w (ball (0 : ℂ) R₀)) {ε s : ℝ} (hε : 0 < ε) (hεs : ε ≤ s)
    (hsR : s < R₀) :
    2 * Real.pi * (circleMean2D w s - circleMean2D w ε) =
      ∫ t in ε..s, t⁻¹ *
        ∫ ρ in (0 : ℝ)..t, ∫ θ in (-Real.pi)..Real.pi, ρ * lap2D w (ρ • unitVec θ) := by
  have hs0 : 0 ≤ s := hε.le.trans hεs
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hmem : ∀ ρ ∈ Icc (0 : ℝ) s, ∀ θ : ℝ, ρ • unitVec θ ∈ ball (0 : ℂ) R₀ := fun ρ hρ θ ↦ by
    rw [mem_ball_zero_iff, norm_smul_unitVec hρ.1]; exact lt_of_le_of_lt hρ.2 hsR
  have hdf_c1 : ContDiffOn ℝ 1 (fderiv ℝ w) (ball (0 : ℂ) R₀) :=
    hw.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
  have hcont_d2f : ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ w) z) (ball (0 : ℂ) R₀) :=
    hdf_c1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  let radDeriv : ℝ → ℝ → ℝ := fun ρ θ ↦ fderiv ℝ w (ρ • unitVec θ) (unitVec θ)
  let radLap : ℝ → ℝ → ℝ := fun ρ θ ↦
    radDeriv ρ θ + ρ * fderiv ℝ (fderiv ℝ w) (ρ • unitVec θ) (unitVec θ) (unitVec θ)
  have hhasDeriv_w : ∀ ρ ∈ Icc (0 : ℝ) s, ∀ θ : ℝ,
      HasDerivAt (fun r : ℝ ↦ w (r • unitVec θ)) (radDeriv ρ θ) ρ := fun ρ hρ θ ↦
    ((hw.contDiffAt (isOpen_ball.mem_nhds (hmem ρ hρ θ))).differentiableAt (by
      norm_num)).hasFDerivAt.comp_hasDerivAt ρ
      (by simpa using (hasDerivAt_id' ρ).smul_const (unitVec θ))
  have hhasDeriv_rad : ∀ ρ ∈ Icc (0 : ℝ) s, ∀ θ : ℝ,
      HasDerivAt (fun r : ℝ ↦ r * radDeriv r θ) (radLap ρ θ) ρ := by
    intro ρ hρ θ
    have hdf : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (ρ • unitVec θ)) (ρ • unitVec θ) :=
      ((hdf_c1.contDiffAt (isOpen_ball.mem_nhds (hmem ρ hρ θ))).differentiableAt
        one_ne_zero).hasFDerivAt
    have hcomp := hdf.comp_hasDerivAt ρ (by simpa using (hasDerivAt_id' ρ).smul_const (unitVec θ))
    have hrad : HasDerivAt (fun r : ℝ ↦ radDeriv r θ)
        (fderiv ℝ (fderiv ℝ w) (ρ • unitVec θ) (unitVec θ) (unitVec θ)) ρ := by
      have h := hcomp.clm_apply (hasDerivAt_const ρ (unitVec θ))
      simp only [map_zero, add_zero] at h; exact h
    convert (hasDerivAt_id' ρ).fun_mul hrad using 1
    dsimp only [radLap]; ring
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ p.1 • unitVec p.2)
      (Icc 0 s ×ˢ Icc (-Real.pi) Real.pi) (ball (0 : ℂ) R₀) := fun p hp ↦ hmem p.1 hp.1 p.2
  have hcont_radDeriv : ContinuousOn (fun p : ℝ × ℝ ↦ radDeriv p.1 p.2)
      (Icc 0 s ×ˢ Icc (-Real.pi) Real.pi) :=
    (hdf_c1.continuousOn.comp continuous_polar_prod.continuousOn hmaps).clm_apply
      (continuous_unitVec.comp continuous_snd).continuousOn
  have hcont_radLap : ContinuousOn (fun p : ℝ × ℝ ↦ radLap p.1 p.2)
      (Icc 0 s ×ˢ Icc (-Real.pi) Real.pi) :=
    hcont_radDeriv.add (continuousOn_fst.mul
      (((hcont_d2f.comp continuous_polar_prod.continuousOn hmaps).clm_apply
        (continuous_unitVec.comp continuous_snd).continuousOn).clm_apply
        (continuous_unitVec.comp continuous_snd).continuousOn))
  have hang_eq : ∀ ρ ∈ Ioc (0 : ℝ) s,
      (∫ θ in (-Real.pi)..Real.pi, radLap ρ θ) =
        ∫ θ in (-Real.pi)..Real.pi, ρ * lap2D w (ρ • unitVec θ) := by
    intro ρ hρ
    have hρIcc : ρ ∈ Icc (0 : ℝ) s := ⟨hρ.1.le, hρ.2⟩
    let angDeriv : ℝ → ℝ := fun θ ↦ ρ * fderiv ℝ w (ρ • unitVec θ) (Complex.I * unitVec θ)
    let angInt : ℝ → ℝ := fun θ ↦
      ρ ^ 2 * fderiv ℝ (fderiv ℝ w) (ρ • unitVec θ) (Complex.I * unitVec θ) (Complex.I *
        unitVec θ) -
        ρ * radDeriv ρ θ
    have hderiv_ang : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt angDeriv (angInt θ) θ := fun θ _ ↦
      by
      have hdf : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (ρ • unitVec θ)) (ρ • unitVec θ) :=
        ((hdf_c1.contDiffAt (isOpen_ball.mem_nhds (hmem ρ hρIcc θ))).differentiableAt
          one_ne_zero).hasFDerivAt
      have hA : HasDerivAt (fun t : ℝ ↦ fderiv ℝ w (ρ • unitVec t))
          (fderiv ℝ (fderiv ℝ w) (ρ • unitVec θ) (ρ • (Complex.I * unitVec θ))) θ :=
        hdf.comp_hasDerivAt θ ((hasDerivAt_unitVec θ).const_smul ρ)
      convert (hA.clm_apply (hasDerivAt_I_mul_unitVec θ)).const_mul ρ using 1
      simp only [angInt, radDeriv, map_smul, smul_apply, smul_eq_mul, map_neg]; ring
    have hcont_ang : ContinuousOn angInt (Icc (-Real.pi) Real.pi) := by
      have hcu : ContinuousOn (fun θ : ℝ ↦ ρ • unitVec θ) (Icc (-Real.pi) Real.pi) :=
        (continuous_unitVec.const_smul ρ).continuousOn
      have hcIu : ContinuousOn (fun θ : ℝ ↦ Complex.I * unitVec θ) (Icc (-Real.pi) Real.pi) :=
        (continuous_const.mul continuous_unitVec).continuousOn
      have hmapθ : MapsTo (fun θ : ℝ ↦ ρ • unitVec θ) (Icc (-Real.pi) Real.pi) (ball (0 : ℂ) R₀) :=
        fun θ _ ↦ hmem ρ hρIcc θ
      exact (continuousOn_const.mul (((hcont_d2f.comp hcu hmapθ).clm_apply hcIu).clm_apply
        hcIu)).sub
        (continuousOn_const.mul ((hdf_c1.continuousOn.comp hcu hmapθ).clm_apply
          continuous_unitVec.continuousOn))
    have hftc_ang : (∫ θ in (-Real.pi)..Real.pi, angInt θ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ang
        (hcont_ang.intervalIntegrable_of_Icc hpi)]
      dsimp only [angDeriv]; rw [unitVec_neg_pi, sub_self]
    have hint_radLap : IntervalIntegrable (fun θ ↦ ρ * radLap ρ θ) volume (-Real.pi) Real.pi :=
      (continuousOn_const.mul (hcont_radLap.comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ ↦ ⟨hρIcc, hθ⟩))).intervalIntegrable_of_Icc hpi
    refine mul_left_cancel₀ hρ.1.ne' ?_
    calc ρ * (∫ θ in (-Real.pi)..Real.pi, radLap ρ θ)
        = (∫ θ in (-Real.pi)..Real.pi, ρ * radLap ρ θ) + ∫ θ in (-Real.pi)..Real.pi, angInt θ := by
          rw [intervalIntegral.integral_const_mul, hftc_ang, add_zero]
      _ = ∫ θ in (-Real.pi)..Real.pi, (ρ * radLap ρ θ + angInt θ) :=
          (intervalIntegral.integral_add hint_radLap (hcont_ang.intervalIntegrable_of_Icc hpi)).symm
      _ = ∫ θ in (-Real.pi)..Real.pi, ρ ^ 2 * lap2D w (ρ • unitVec θ) :=
          intervalIntegral.integral_congr fun θ _ ↦ by
            have hlap := lap2D_eq_add_rotated w (ρ • unitVec θ) (unitVec θ) (unitVec_norm θ)
            simp only [radLap, angInt]; linarith [congrArg (ρ ^ 2 * ·) hlap]
      _ = ρ * ∫ θ in (-Real.pi)..Real.pi, ρ * lap2D w (ρ • unitVec θ) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hrad_int : ∀ t ∈ Icc ε s,
      (∫ θ in (-Real.pi)..Real.pi, radDeriv t θ) =
        t⁻¹ * ∫ ρ in (0 : ℝ)..t, ∫ θ in (-Real.pi)..Real.pi, ρ * lap2D w (ρ • unitVec θ) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
    have htmul : t * (∫ θ in (-Real.pi)..Real.pi, radDeriv t θ) =
        ∫ ρ in (0 : ℝ)..t, ∫ θ in (-Real.pi)..Real.pi, ρ * lap2D w (ρ • unitVec θ) := by
      calc t * (∫ θ in (-Real.pi)..Real.pi, radDeriv t θ)
          = ∫ θ in (-Real.pi)..Real.pi, t * radDeriv t θ :=
            (intervalIntegral.integral_const_mul t _).symm
        _ = ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in (0 : ℝ)..t, radLap ρ θ := by
            refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
            rw [uIcc_of_le hpi] at hθ
            have hintρ : IntervalIntegrable (fun ρ ↦ radLap ρ θ) volume 0 t :=
              (hcont_radLap.comp (continuousOn_id.prodMk continuousOn_const)
                (fun ρ (hρ : ρ ∈ Icc 0 t) ↦ ⟨⟨hρ.1, hρ.2.trans ht.2⟩,
                  hθ⟩)).intervalIntegrable_of_Icc ht0.le
            simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦
              r * radDeriv r θ)
              (fun ρ hρ ↦ hhasDeriv_rad ρ (by rw [uIcc_of_le ht0.le] at hρ; exact ⟨hρ.1,
                hρ.2.trans ht.2⟩) θ)
              hintρ).symm
        _ = ∫ ρ in (0 : ℝ)..t, ∫ θ in (-Real.pi)..Real.pi, radLap ρ θ :=
            (intervalIntegral_swap_continuousOn ht0.le hpi
              (hcont_radLap.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl))).symm
        _ = ∫ ρ in (0 : ℝ)..t, ∫ θ in (-Real.pi)..Real.pi, ρ * lap2D w (ρ • unitVec θ) := by
            rw [intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_of_le ht0.le]
            exact setIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ hang_eq ρ ⟨hρ.1, hρ.2.trans
            ht.2⟩
    rw [← htmul, inv_mul_cancel_left₀ ht0.ne']
  have hMsub : 2 * Real.pi * (circleMean2D w s - circleMean2D w ε) =
      ∫ θ in (-Real.pi)..Real.pi, (w (s • unitVec θ) - w (ε • unitVec θ)) := by
    have hws : IntervalIntegrable (fun θ ↦ w (s • unitVec θ)) volume (-Real.pi) Real.pi :=
      (hw.continuousOn.comp (continuous_unitVec.const_smul s).continuousOn
        (fun θ _ ↦ hmem s ⟨hs0, le_rfl⟩ θ)).intervalIntegrable_of_Icc hpi
    have hwε : IntervalIntegrable (fun θ ↦ w (ε • unitVec θ)) volume (-Real.pi) Real.pi :=
      (hw.continuousOn.comp (continuous_unitVec.const_smul ε).continuousOn
        (fun θ _ ↦ hmem ε ⟨hε.le, hεs⟩ θ)).intervalIntegrable_of_Icc hpi
    rw [circleMean2D, circleMean2D, ← mul_sub, mul_inv_cancel_left₀ (by positivity),
      ← intervalIntegral.integral_sub hws hwε]
  rw [hMsub]
  calc (∫ θ in (-Real.pi)..Real.pi, (w (s • unitVec θ) - w (ε • unitVec θ)))
      = ∫ θ in (-Real.pi)..Real.pi, ∫ t in ε..s, radDeriv t θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [uIcc_of_le hpi] at hθ
        have hintt : IntervalIntegrable (fun t ↦ radDeriv t θ) volume ε s :=
          (hcont_radDeriv.comp (continuousOn_id.prodMk continuousOn_const)
            (fun t (ht : t ∈ Icc ε s) ↦ ⟨⟨hε.le.trans ht.1, ht.2⟩,
              hθ⟩)).intervalIntegrable_of_Icc hεs
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hhasDeriv_w t (by rw [uIcc_of_le hεs] at ht; exact ⟨hε.le.trans ht.1,
            ht.2⟩) θ)
          hintt).symm
    _ = ∫ t in ε..s, ∫ θ in (-Real.pi)..Real.pi, radDeriv t θ :=
        (intervalIntegral_swap_continuousOn hεs hpi
          (hcont_radDeriv.mono (Set.prod_mono (Icc_subset_Icc_left hε.le) Subset.rfl))).symm
    _ = _ := intervalIntegral.integral_congr fun t ht ↦ hrad_int t (by rwa [uIcc_of_le hεs] at ht)

private lemma circleMean2D_tendsto_zero {w : ℂ → ℝ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hw : ContinuousOn w (ball (0 : ℂ) R₀)) :
    Tendsto (circleMean2D w) (𝓝[>] 0) (𝓝 (w 0)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨r₀, hr₀pos, hr₀⟩ := Metric.continuousAt_iff.mp
    (hw.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR₀))) δ hδ
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀pos hR₀)] with r hr
  have hcont_r : ContinuousOn (fun θ ↦ w (r • unitVec θ)) (Icc (-Real.pi) Real.pi) :=
    hw.comp (continuous_unitVec.const_smul r).continuousOn fun θ _ ↦ by
      rw [mem_ball_zero_iff, norm_smul_unitVec hr.1.le]
      exact lt_of_lt_of_le hr.2 (min_le_right _ _)
  have hdiff : circleMean2D w r - w 0 =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, (w (r • unitVec θ) - w 0) := by
    rw [circleMean2D, intervalIntegral.integral_sub (hcont_r.intervalIntegrable_of_Icc hpi)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_sub,
      show Real.pi - -Real.pi = 2 * Real.pi by ring, inv_mul_cancel_left₀ (by positivity)]
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith [Real.pi_pos],
    Real.pi_pos.le⟩
    (continuous_abs.comp_continuousOn (hcont_r.sub continuousOn_const))
  have hδ'lt : |w (r • unitVec θ₀) - w 0| < δ := by
    rw [← Real.dist_eq]; refine hr₀ ?_
    rw [dist_zero_right, norm_smul_unitVec hr.1.le]; exact lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun θ ↦ w (r • unitVec θ) - w 0) (C := |w (r • unitVec θ₀) - w 0|)
    fun θ hθ ↦ by rw [uIoc_of_le hpi] at hθ; exact hmax ⟨hθ.1.le, hθ.2⟩
  rw [Real.norm_eq_abs, show |Real.pi - -Real.pi| = 2 * Real.pi by
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)]] at hnorm_le
  calc (2 * Real.pi)⁻¹ * |∫ θ in (-Real.pi)..Real.pi, (w (r • unitVec θ) - w 0)|
      ≤ (2 * Real.pi)⁻¹ * (|w (r • unitVec θ₀) - w 0| * (2 * Real.pi)) := by gcongr
    _ = |w (r • unitVec θ₀) - w 0| := by field_simp
    _ < δ := hδ'lt

/-- Polar-coordinate formula for Lebesgue integration on the complex disc `ball (0 : ℂ) R`. -/
theorem lintegral_ball_eq_polar {R : ℝ} {f : ℂ → ℝ≥0∞}
    (hf : AEMeasurable (fun p : ℝ × ℝ ↦ f (p.1 • unitVec p.2))
      ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)))) :
    (∫⁻ z in ball (0 : ℂ) R, f z) =
      ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (r • unitVec θ) := by
  have h1 := Complex.lintegral_comp_polarCoord_symm ((ball (0 : ℂ) R).indicator f)
  rw [lintegral_indicator measurableSet_ball] at h1; rw [← h1]
  have hset : Complex.polarCoord.target ∩ {p : ℝ × ℝ | Complex.polarCoord.symm p ∈ ball (0 : ℂ) R} =
      Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
    ext ⟨r, θ⟩
    simp only [Complex.polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred_eq,
      mem_ball_zero_iff, Complex.norm_polarCoord_symm]
    exact ⟨fun ⟨⟨hr, hθ⟩, hlt⟩ ↦ ⟨⟨hr, by rwa [abs_of_pos hr] at hlt⟩, hθ⟩,
      fun ⟨⟨hr, hlt⟩, hθ⟩ ↦ ⟨⟨hr, hθ⟩, by rwa [abs_of_pos hr]⟩⟩
  have hind : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator f (Complex.polarCoord.symm p) =
        (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * f (p.1 • unitVec p.2)) p := fun p hp ↦ by
    by_cases hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem hmem, indicator_of_mem (by rw [← hset]; exact ⟨hp, hmem⟩),
        smul_eq_mul, polarCoord_symm_eq_smul_unitVec]
    · rw [indicator_of_notMem hmem, indicator_of_notMem (by rw [← hset]; exact fun h ↦ hmem h.2),
        smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
    lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
    polarCoord_target, inter_eq_left.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod _ ((ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable.mul hf)

private lemma lintegral_ball_translate (t : ℂ) (r : ℝ) (f : ℂ → ℝ≥0∞) :
    (∫⁻ u in ball t r, f (u - t)) = ∫⁻ v in ball (0 : ℂ) r, f v := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
    ← lintegral_add_left_eq_self (μ := volume) _ t]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : v ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem hv, indicator_of_mem (by simpa [mem_ball, dist_eq_norm] using hv),
    add_sub_cancel_left]
  · rw [indicator_of_notMem hv, indicator_of_notMem (by simpa [mem_ball, dist_eq_norm] using hv)]

private lemma lintegral_Ioo_ofReal_id {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r) = ENNReal.ofReal (R ^ 2 / 2) := by
  have hid : IntegrableOn (fun r : ℝ ↦ r) (Ioc 0 R) volume := continuous_id.integrableOn_Ioc
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hid
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ hr.1.le)),
    ← intervalIntegral.integral_of_le hR, integral_id]
  congr 1; ring

private lemma volume_complex_ball {R : ℝ} (hR : 0 ≤ R) :
    volume (ball (0 : ℂ) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have h1 : volume (ball (0 : ℂ) R) = ∫⁻ _ in ball (0 : ℂ) R, (1 : ℝ≥0∞) := by simp
  rw [h1, lintegral_ball_eq_polar aemeasurable_const]
  simp_rw [mul_one, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    show Real.pi - -Real.pi = 2 * Real.pi by ring]
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal, lintegral_Ioo_ofReal_id hR,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma ofReal_angularIntegral_eq_lintegral {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℝ}
    (hf_cont : ContinuousOn (fun θ ↦ f (r • unitVec θ)) (Icc (-Real.pi) Real.pi))
    (hf_nn : ∀ θ ∈ Icc (-Real.pi) Real.pi, 0 ≤ f (r • unitVec θ)) :
    ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, r * f (r • unitVec θ)) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * ENNReal.ofReal (f (r • unitVec θ)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    ofReal_integral_eq_lintegral_ofReal
      (((continuousOn_const.fun_mul hf_cont).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun θ hθ ↦
        mul_nonneg hr (hf_nn θ (Ioo_subset_Icc_self hθ))))]
  exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ENNReal.ofReal_mul hr

private lemma lintegral_Ioo_neg_circleMean2D {s : ℝ} {u : ℂ → ℝ}
    (hu_cont : ContinuousOn u (ball (0 : ℂ) s)) (hu_nonpos : ∀ z ∈ ball (0 : ℂ) s, u z ≤ 0) :
    (∫⁻ r in Ioo (0 : ℝ) s, ENNReal.ofReal r * ENNReal.ofReal (-circleMean2D u r)) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ z in ball (0 : ℂ) s, ENNReal.ofReal (-u z) := by
  have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (-u (p.1 • unitVec p.2)))
      ((volume.restrict (Ioo (0 : ℝ) s)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hu_cont.neg.comp
      continuous_polar_prod.continuousOn
      fun p hp ↦ by rw [mem_ball_zero_iff, norm_smul_unitVec hp.1.1.le]; exact hp.1.2)).aemeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [lintegral_ball_eq_polar hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hrc : ContinuousOn (fun θ ↦ -u (r • unitVec θ)) (Icc (-Real.pi) Real.pi) :=
    hu_cont.neg.comp (continuous_unitVec.const_smul r).continuousOn fun θ _ ↦ by
      rw [mem_ball_zero_iff, norm_smul_unitVec hr.1.le]; exact hr.2
  have hneg : r * (-circleMean2D u r) =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, r * (-u (r • unitVec θ)) := by
    rw [circleMean2D, mul_neg, mul_left_comm, ← intervalIntegral.integral_const_mul,
      ← mul_neg, ← intervalIntegral.integral_neg]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [← ENNReal.ofReal_mul hr.1.le, hneg, ENNReal.ofReal_mul (by positivity),
    ofReal_angularIntegral_eq_lintegral (f := fun z ↦ -u z) hr.1.le hrc fun θ _ ↦
      neg_nonneg.mpr (hu_nonpos _ (by
        rw [mem_ball_zero_iff, norm_smul_unitVec hr.1.le]; exact hr.2))]

private lemma ofReal_iterated_polar_eq_lintegral_ball {s : ℝ} (hs : 0 ≤ s) {f : ℂ → ℝ}
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) s)) (hf_nn : ∀ z ∈ closedBall (0 : ℂ) s,
      0 ≤ f z) :
    ENNReal.ofReal (∫ ρ in (0 : ℝ)..s, ∫ θ in (-Real.pi)..Real.pi, ρ * f (ρ • unitVec θ)) =
      ∫⁻ z in ball (0 : ℂ) s, ENNReal.ofReal (f z) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * f (p.1 • unitVec p.2))
      (Icc 0 s ×ˢ Icc (-Real.pi) Real.pi) :=
    continuousOn_fst.mul (hf_cont.comp continuous_polar_prod.continuousOn
      fun p hp ↦ by rw [mem_closedBall_zero_iff, norm_smul_unitVec hp.1.1]; exact hp.1.2)
  have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f (p.1 • unitVec p.2)))
      ((volume.restrict (Ioo (0 : ℝ) s)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hf_cont.comp
      continuous_polar_prod.continuousOn fun p hp ↦ by
        rw [mem_closedBall_zero_iff, norm_smul_unitVec hp.1.1.le]; exact hp.1.2.le)).aemeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [lintegral_ball_eq_polar hmeas, intervalIntegral.integral_of_le hs,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    ofReal_integral_eq_lintegral_ofReal
      (((continuousOn_intervalIntegral_snd hpi hF_cont).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun ρ hρ ↦
        intervalIntegral.integral_nonneg hpi fun θ _ ↦ mul_nonneg hρ.1.le (hf_nn _ (by
          rw [mem_closedBall_zero_iff, norm_smul_unitVec hρ.1.le]; exact hρ.2.le))))]
  exact setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦
    ofReal_angularIntegral_eq_lintegral hρ.1.le
      (hf_cont.comp (continuous_unitVec.const_smul ρ).continuousOn fun θ _ ↦ by
        rw [mem_closedBall_zero_iff, norm_smul_unitVec hρ.1.le]; exact hρ.2.le)
      (fun θ _ ↦ hf_nn _ (by
        rw [mem_closedBall_zero_iff, norm_smul_unitVec hρ.1.le]; exact hρ.2.le))

private lemma r_mul_log_rpow_le {S Q r : ℝ} (hS : 0 < S) (hQ : 1 ≤ Q) (hr0 : 0 < r) (hrS : r ≤ S) :
    r * (Real.log (S / r)) ^ Q ≤ S * ((Nat.ceil Q).factorial : ℝ) := by
  set u := Real.log (S / r)
  have hu0 : 0 ≤ u := Real.log_nonneg ((one_le_div hr0).mpr hrS)
  have hr_eq : r = S * Real.exp (-u) := by
    rw [Real.exp_neg, Real.exp_log (div_pos hS hr0), inv_div]; field_simp
  rw [hr_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hS.le
  set m := Nat.ceil Q
  have hm_fac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos u)]
  by_cases hu1 : u ≤ 1
  · nlinarith [Real.rpow_le_one hu0 hu1 (by linarith : 0 ≤ Q), Real.one_le_exp hu0]
  · push Not at hu1
    have hpow : u ^ Q ≤ u ^ m := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil Q)
    have hexp := Real.pow_div_factorial_le_exp u hu0 m
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))] at hexp; nlinarith

private lemma lintegral_log_rpow_ball_le {S Q : ℝ} (hS : 0 < S) (hQ : 1 ≤ Q) :
    (∫⁻ z in ball (0 : ℂ) S, ENNReal.ofReal (Real.log (S / ‖z‖)) ^ Q) ≤
      ENNReal.ofReal (2 * Real.pi * S ^ 2 * ((Nat.ceil Q).factorial : ℝ)) := by
  have hmeas : AEMeasurable (fun p : ℝ × ℝ ↦
    ENNReal.ofReal (Real.log (S / ‖p.1 • unitVec p.2‖)) ^ Q)
      ((volume.restrict (Ioo (0 : ℝ) S)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
    (((ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (measurable_const.div (continuous_norm.comp continuous_polar_prod).measurable))).pow_const
        Q).aemeasurable)
  rw [lintegral_ball_eq_polar hmeas]
  calc (∫⁻ r in Ioo (0 : ℝ) S, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * ENNReal.ofReal (Real.log (S / ‖r • unitVec θ‖)) ^ Q)
      ≤ ∫⁻ r in Ioo (0 : ℝ) S, ∫⁻ _ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (S * ((Nat.ceil Q).factorial : ℝ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦
          setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ ?_
        rw [norm_smul_unitVec hr.1.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.log_nonneg ((one_le_div hr.1).mpr hr.2.le)) (by
            linarith),
          ← ENNReal.ofReal_mul hr.1.le]
        exact ENNReal.ofReal_le_ofReal (r_mul_log_rpow_le hS hQ hr.1 hr.2.le)
    _ = ENNReal.ofReal (2 * Real.pi * S ^ 2 * ((Nat.ceil Q).factorial : ℝ)) := by
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
        rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, sub_zero,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Integration by parts on `[ε, s]` and `ε → 0⁺` give the Green–Poisson upper bound. -/
private lemma circleMean2D_sub_le_lintegral_log_lap {w : ℂ → ℝ} {R₀ s : ℝ}
    (hs : 0 < s) (hsR : s < R₀) (hw : ContDiffOn ℝ 2 w (ball (0 : ℂ) R₀))
    (hw_sub : ∀ z ∈ ball (0 : ℂ) R₀, 0 ≤ lap2D w z) :
    ENNReal.ofReal (2 * Real.pi * (circleMean2D w s - w 0)) ≤
      ∫⁻ z in ball (0 : ℂ) s, ENNReal.ofReal (Real.log (s / ‖z‖)) * ENNReal.ofReal (lap2D w z) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hlap_cont : ContinuousOn (lap2D w) (ball (0 : ℂ) R₀) := continuousOn_lap2D isOpen_ball hw
  have hsub_cb : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) R₀ := closedBall_subset_ball hsR
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ) s).exists_bound_of_continuousOn
    (hlap_cont.mono hsub_cb)
  set K := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hlap_le_K : ∀ z ∈ closedBall (0 : ℂ) s, lap2D w z ≤ K := fun z hz ↦
    (le_abs_self _).trans ((hK₀ z hz).trans (le_max_left _ _))
  set V := ∫⁻ z in ball (0 : ℂ) s, ENNReal.ofReal (Real.log (s / ‖z‖)) * ENNReal.ofReal (lap2D w z)
  have hV_lt_top : V < ⊤ := by
    have hle : V ≤ ENNReal.ofReal K *
        ∫⁻ z in ball (0 : ℂ) s, ENNReal.ofReal (Real.log (s / ‖z‖)) ^ (1 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
      rw [ENNReal.rpow_one, mul_comm]; gcongr; exact hlap_le_K z (ball_subset_closedBall hz)
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_log_rpow_ball_le hs le_rfl).trans_lt ENNReal.ofReal_lt_top))
  have hss' : s < (s + R₀) / 2 := by linarith
  have hs'R : (s + R₀) / 2 < R₀ := by linarith
  let F : ℝ → ℝ := fun ρ ↦ ∫ θ in (-Real.pi)..Real.pi, ρ * lap2D w (ρ • unitVec θ)
  let G : ℝ → ℝ := fun t ↦ ∫ ρ in (0 : ℝ)..t, F ρ
  have hF_prod : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * lap2D w (p.1 • unitVec p.2))
      (Icc 0 ((s + R₀) / 2) ×ˢ Icc (-Real.pi) Real.pi) :=
    continuousOn_fst.mul (hlap_cont.comp continuous_polar_prod.continuousOn fun p hp ↦ by
      rw [mem_ball_zero_iff, norm_smul_unitVec hp.1.1]; exact lt_of_le_of_lt hp.1.2 hs'R)
  have hF_cont' : ContinuousOn F (Icc 0 ((s + R₀) / 2)) :=
    continuousOn_intervalIntegral_snd hpi hF_prod
  have hF_cont : ContinuousOn F (Icc 0 s) := hF_cont'.mono (Icc_subset_Icc_right hss'.le)
  have hV_polar : V = ∫⁻ r in Ioo (0 : ℝ) s, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r * (ENNReal.ofReal (Real.log (s / ‖r • unitVec θ‖)) *
        ENNReal.ofReal (lap2D w (r • unitVec θ))) := by
    refine lintegral_ball_eq_polar ((ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
      (measurable_const.div (continuous_norm.comp
        continuous_polar_prod).measurable))).aemeasurable.mul ?_)
    rw [Measure.prod_restrict]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hlap_cont.comp
      continuous_polar_prod.continuousOn fun p hp ↦ by
        rw [mem_ball_zero_iff, norm_smul_unitVec hp.1.1.le]; exact hp.1.2.trans hsR)).aemeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have hbound_eps : ∀ ε ∈ Ioo (0 : ℝ) s,
      2 * Real.pi * (circleMean2D w s - circleMean2D w ε) ≤ Real.pi * K * s * ε + V.toReal := by
    intro ε hε
    rw [circleMean2D_sub_eq_integral_lap hw hε.1 hε.2.le hsR]
    have hG_cont : ContinuousOn G (Icc ε s) := by
      have hGc := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hF_cont.intervalIntegrable_of_Icc hs.le) (left_mem_uIcc (a := (0 : ℝ)) (b := s))
      rw [uIcc_of_le hs.le] at hGc; exact hGc.mono (Icc_subset_Icc_left hε.1.le)
    have hlog_cont : ContinuousOn (fun t ↦ Real.log (s / t)) (Icc ε s) :=
      (continuousOn_const.div continuousOn_id
        (fun t (ht : t ∈ Icc ε s) ↦ (lt_of_lt_of_le hε.1 ht.1).ne')).log
        (fun t (ht : t ∈ Icc ε s) ↦ (div_pos hs (lt_of_lt_of_le hε.1 ht.1)).ne')
    have hderiv_K : ∀ t ∈ uIcc ε s,
        HasDerivAt (fun r ↦ Real.log (s / r) * G r) (-(t⁻¹ * G t) + Real.log (s / t) * F t) t := by
      intro t ht; rw [uIcc_of_le hε.2.le] at ht; have ht0 : 0 < t := lt_of_lt_of_le hε.1 ht.1
      have hlog : HasDerivAt (fun r ↦ Real.log (s / r)) (-t⁻¹) t := by
        have h1 : HasDerivAt (fun r ↦ s / r) (-(s / t ^ 2)) t := by
          simpa [neg_div] using (hasDerivAt_const t s).fun_div (hasDerivAt_id t) ht0.ne'
        convert h1.log (div_pos hs ht0).ne' using 1; field_simp
      have hG_deriv : HasDerivAt G (F t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hF_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht0.le)
          ((hF_cont'.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t
            ⟨ht0, lt_of_le_of_lt ht.2 hss'⟩)
          (hF_cont'.continuousAt (Icc_mem_nhds ht0 (lt_of_le_of_lt ht.2 hss')))
      convert hlog.fun_mul hG_deriv using 1; ring
    have hint1 : IntervalIntegrable (fun t ↦ t⁻¹ * G t) volume ε s :=
      ((continuousOn_id.inv₀ (fun t (ht : t ∈ Icc ε s) ↦ (lt_of_lt_of_le hε.1 ht.1).ne')).mul
        hG_cont).intervalIntegrable_of_Icc hε.2.le
    have hint2 : IntervalIntegrable (fun t ↦ Real.log (s / t) * F t) volume ε s :=
      (hlog_cont.fun_mul (hF_cont.mono (Icc_subset_Icc_left hε.1.le))).intervalIntegrable_of_Icc
        hε.2.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_K (hint1.neg.add hint2)
    rw [div_self hs.ne', Real.log_one, zero_mul, zero_sub] at hftc
    have hsplit : (∫ y in ε..s, -(y⁻¹ * G y) + Real.log (s / y) * F y) =
        -(∫ y in ε..s, y⁻¹ * G y) + ∫ y in ε..s, Real.log (s / y) * F y := by
      have h1 : IntervalIntegrable (fun y ↦ -(y⁻¹ * G y)) volume ε s := hint1.neg
      rw [intervalIntegral.integral_add h1 hint2, intervalIntegral.integral_neg]
    have hibp : (∫ t in ε..s, t⁻¹ * G t) =
        Real.log (s / ε) * G ε + ∫ t in ε..s, Real.log (s / t) * F t := by linarith
    rw [hibp]
    have hG_le_eps : G ε ≤ Real.pi * K * ε ^ 2 := by
      calc G ε ≤ ∫ ρ in (0 : ℝ)..ε, 2 * Real.pi * K * ρ := by
            refine intervalIntegral.integral_mono_on hε.1.le
              ((hF_cont.mono (Icc_subset_Icc_right hε.2.le)).intervalIntegrable_of_Icc hε.1.le)
              ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun ρ hρ ↦ ?_
            calc F ρ ≤ ∫ _ in (-Real.pi)..Real.pi, ρ * K :=
                  intervalIntegral.integral_mono_on hpi
                    ((hF_prod.comp (continuousOn_const.prodMk continuousOn_id)
                      (fun θ hθ ↦ ⟨⟨hρ.1, hρ.2.trans (hε.2.le.trans hss'.le)⟩,
                        hθ⟩)).intervalIntegrable_of_Icc hpi)
                    intervalIntegrable_const fun θ _ ↦ mul_le_mul_of_nonneg_left
                      (hlap_le_K _ (by
                        rw [mem_closedBall_zero_iff, norm_smul_unitVec hρ.1]
                        exact hρ.2.trans hε.2.le)) hρ.1
              _ = 2 * Real.pi * K * ρ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ = Real.pi * K * ε ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hterm1 : Real.log (s / ε) * G ε ≤ Real.pi * K * s * ε := by
      have hG_nn : 0 ≤ G ε := intervalIntegral.integral_nonneg hε.1.le fun ρ hρ ↦
        intervalIntegral.integral_nonneg hpi fun θ _ ↦ mul_nonneg hρ.1 (hw_sub _ (hsub_cb (by
          rw [mem_closedBall_zero_iff, norm_smul_unitVec hρ.1]; exact hρ.2.trans hε.2.le)))
      calc Real.log (s / ε) * G ε ≤ (s / ε) * (Real.pi * K * ε ^ 2) :=
            mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (div_pos hs hε.1)])
              hG_le_eps hG_nn (div_nonneg hs.le hε.1.le)
        _ = Real.pi * K * s * ε := by field_simp
    have hterm2 : (∫ t in ε..s, Real.log (s / t) * F t) ≤ V.toReal := by
      have hof : ENNReal.ofReal (∫ t in ε..s, Real.log (s / t) * F t) ≤ V := by
        rw [intervalIntegral.integral_of_le hε.2.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          ofReal_integral_eq_lintegral_ofReal
            (((hlog_cont.fun_mul (hF_cont.mono (Icc_subset_Icc_left hε.1.le))).integrableOn_compact
              isCompact_Icc).mono_set Ioo_subset_Icc_self)
            ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦
              mul_nonneg (Real.log_nonneg ((one_le_div (hε.1.trans ht.1)).mpr ht.2.le))
                (intervalIntegral.integral_nonneg hpi fun θ _ ↦ mul_nonneg (hε.1.trans ht.1).le
                  (hw_sub _ (hsub_cb (by rw [mem_closedBall_zero_iff,
                    norm_smul_unitVec (hε.1.trans ht.1).le]; exact ht.2.le))))))]
        rw [hV_polar]
        refine (lintegral_mono_set (Ioo_subset_Ioo_left hε.1.le)).trans'
          (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
        have ht0 : 0 < t := hε.1.trans ht.1
        have hFt_eq : ENNReal.ofReal (F t) =
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal t * ENNReal.ofReal (lap2D w (t • unitVec θ)) :=
          ofReal_angularIntegral_eq_lintegral ht0.le
            (hlap_cont.comp (continuous_unitVec.const_smul t).continuousOn fun θ _ ↦ by
              rw [mem_ball_zero_iff, norm_smul_unitVec ht0.le]; exact ht.2.trans hsR)
            (fun θ _ ↦ hw_sub _ (hsub_cb (by
              rw [mem_closedBall_zero_iff, norm_smul_unitVec ht0.le]; exact ht.2.le)))
        rw [ENNReal.ofReal_mul (Real.log_nonneg ((one_le_div ht0).mpr ht.2.le)), hFt_eq,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
          rw [norm_smul_unitVec ht0.le]; ring)
      have hof' := ENNReal.toReal_mono hV_lt_top.ne hof
      rwa [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hε.2.le fun t ht ↦
        mul_nonneg (Real.log_nonneg ((one_le_div (lt_of_lt_of_le hε.1 ht.1)).mpr ht.2))
          (intervalIntegral.integral_nonneg hpi fun θ _ ↦ mul_nonneg (hε.1.le.trans ht.1)
            (hw_sub _ (hsub_cb (by rw [mem_closedBall_zero_iff,
              norm_smul_unitVec (hε.1.le.trans ht.1)]; exact ht.2)))))] at hof'
    linarith
  have htend_lhs :=
    ((circleMean2D_tendsto_zero (hs.trans hsR) hw.continuousOn).const_sub (circleMean2D w
      s)).const_mul
      (2 * Real.pi)
  have htend_rhs : Tendsto (fun ε ↦ Real.pi * K * s * ε + V.toReal) (𝓝[>] 0) (𝓝 V.toReal) := by
    have h0 : Tendsto (fun ε : ℝ ↦
      Real.pi * K * s * ε + V.toReal) (𝓝 0) (𝓝 (Real.pi * K * s * 0 + V.toReal)) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    rw [mul_zero, zero_add] at h0; exact h0.mono_left nhdsWithin_le_nhds
  rw [← ENNReal.ofReal_toReal hV_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal
    (le_of_tendsto_of_tendsto htend_lhs htend_rhs (eventually_of_mem (Ioo_mem_nhdsGT hs)
      hbound_eps))

private lemma lintegral_mul_rpow_le_of_ge_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Q : ℝ} (hQ : 1 ≤ Q) {K Δ : α → ℝ≥0∞} (hK : AEMeasurable K μ) (hΔ : AEMeasurable Δ μ) :
    (∫⁻ s, K s * Δ s ∂μ) ^ Q ≤
      (∫⁻ s, K s ^ Q * Δ s ∂μ) * (∫⁻ s, Δ s ∂μ) ^ (Q - 1) := by
  rcases hQ.eq_or_lt with rfl | hQ1
  · simp
  have hQ0 : 0 < Q := by linarith
  have hp : 0 < (1 / Q : ℝ) := by positivity
  have hq : 0 < (1 - 1 / Q : ℝ) := by rw [sub_pos, div_lt_one hQ0]; exact hQ1
  have hpq : (1 / Q : ℝ) + (1 - 1 / Q) = 1 := by ring
  have hpt : ∀ s, (K s ^ Q * Δ s) ^ (1 / Q) * (Δ s) ^ (1 - 1 / Q) = K s * Δ s := fun s ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, mul_assoc,
      ← ENNReal.rpow_add_of_nonneg (1 / Q) (1 - 1 / Q) hp.le hq.le, hpq, ENNReal.rpow_one,
      show Q * (1 / Q) = 1 by field_simp, ENNReal.rpow_one]
  have hhold := ENNReal.lintegral_mul_norm_pow_le ((hK.pow_const Q).mul hΔ) hΔ hp.le hq.le hpq
  dsimp only [Pi.mul_apply] at hhold
  rw [lintegral_congr hpt] at hhold
  calc (∫⁻ s, K s * Δ s ∂μ) ^ Q
      ≤ ((∫⁻ s, K s ^ Q * Δ s ∂μ) ^ (1 / Q) * (∫⁻ s, Δ s ∂μ) ^ (1 - 1 / Q)) ^ Q :=
        ENNReal.rpow_le_rpow hhold hQ0.le
    _ = (∫⁻ s, K s ^ Q * Δ s ∂μ) ^ ((1 / Q) * Q) * (∫⁻ s, Δ s ∂μ) ^ ((1 - 1 / Q) * Q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    _ = (∫⁻ s, K s ^ Q * Δ s ∂μ) * (∫⁻ s, Δ s ∂μ) ^ (Q - 1) := by
        rw [show (1 / Q) * Q = 1 by field_simp, ENNReal.rpow_one,
          show (1 - 1 / Q) * Q = Q - 1 by field_simp]

private lemma ennreal_add_rpow_le {x y : ℝ≥0∞} {Q : ℝ} (hQ : 0 ≤ Q) :
    (x + y) ^ Q ≤ ENNReal.ofReal (2 ^ Q) * (x ^ Q + y ^ Q) := by
  have h1 : x + y ≤ 2 * max x y := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (x + y) ^ Q ≤ (2 * max x y) ^ Q := ENNReal.rpow_le_rpow h1 hQ
    _ = (2 : ℝ≥0∞) ^ Q * (max x y) ^ Q := ENNReal.mul_rpow_of_nonneg _ _ hQ
    _ = ENNReal.ofReal (2 ^ Q) * max (x ^ Q) (y ^ Q) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hQ, ENNReal.ofReal_ofNat,
          (ENNReal.monotone_rpow_of_nonneg hQ).map_max]
    _ ≤ ENNReal.ofReal (2 ^ Q) * (x ^ Q + y ^ Q) := by gcongr; exact max_le le_self_add le_add_self

/-- Explicit positive constant for the 2D disc $L^Q$ subharmonic estimate on `ball (0 : ℂ) R`. -/
def disc2DConst (R Q : ℝ) : ℝ :=
  2 ^ Q * (Real.pi * R ^ 2 * 9 ^ Q +
    (2 * Real.pi)⁻¹ ^ Q *
      (2 * Real.pi * (3 * R) ^ 2 * ((Nat.ceil Q).factorial : ℝ)) *
      (2 * Real.pi / Real.log (7 / 6)) ^ Q)

/-- Definitional unfolding of `disc2DConst`. -/
theorem disc2DConst_def (R Q : ℝ) :
    disc2DConst R Q = 2 ^ Q * (Real.pi * R ^ 2 * 9 ^ Q +
      (2 * Real.pi)⁻¹ ^ Q *
        (2 * Real.pi * (3 * R) ^ 2 * ((Nat.ceil Q).factorial : ℝ)) *
        (2 * Real.pi / Real.log (7 / 6)) ^ Q) := rfl

/-- Positivity of `disc2DConst R Q` for `0 < R`. -/
theorem disc2DConst_pos {R Q : ℝ} (hR : 0 < R) : 0 < disc2DConst R Q := by
  unfold disc2DConst
  have hlog : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hfac : (0 : ℝ) < ((Nat.ceil Q).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  positivity

/-- Uniform $L^Q$ estimate on `ball (0 : ℂ) R` for smooth nonpositive subharmonic functions
on `ball (0 : ℂ) (2 * R)` satisfying `-a ≤ w 0` (`a ≥ 0`, `Q ≥ 1`). -/
theorem lintegral_neg_rpow_disc_le {R Q a : ℝ} (hR : 0 < R) (hQ : 1 ≤ Q) (ha : 0 ≤ a)
    {w : ℂ → ℝ} (hw : ContDiffOn ℝ 2 w (ball (0 : ℂ) (2 * R)))
    (hw_nonpos : ∀ z ∈ ball (0 : ℂ) (2 * R), w z ≤ 0)
    (hw_sub : ∀ z ∈ ball (0 : ℂ) (2 * R), 0 ≤ lap2D w z) (hw0 : -a ≤ w 0) :
    (∫⁻ t in ball (0 : ℂ) R, ENNReal.ofReal ((-w t) ^ Q)) ≤
      ENNReal.ofReal (disc2DConst R Q * a ^ Q) := by
  have hQ0 : 0 < Q := by linarith
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hlap_cont : ContinuousOn (lap2D w) (ball (0 : ℂ) (2 * R)) :=
    continuousOn_lap2D isOpen_ball hw
  have hM_nonpos : ∀ r ∈ Ioc (0 : ℝ) (7 * R / 4), circleMean2D w r ≤ 0 := fun r hr ↦ by
    unfold circleMean2D; refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hpi fun θ _ ↦ neg_nonneg.mpr (hw_nonpos _ (by
      rw [mem_ball_zero_iff, norm_smul_unitVec hr.1.le]; linarith [hr.2]))
  have hM_ge_w0 : ∀ r ∈ Ioc (0 : ℝ) (7 * R / 4), w 0 ≤ circleMean2D w r := fun r hr ↦ by
    refine le_of_tendsto (circleMean2D_tendsto_zero (by positivity) hw.continuousOn) ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with ε hε
    have hid := circleMean2D_sub_eq_integral_lap hw hε.1 hε.2.le (by linarith [hr.2])
    have hnn : 0 ≤ ∫ t in ε..r, t⁻¹ *
        ∫ ρ in (0 : ℝ)..t, ∫ θ in (-Real.pi)..Real.pi, ρ * lap2D w (ρ • unitVec θ) :=
      intervalIntegral.integral_nonneg hε.2.le fun t ht ↦
        mul_nonneg (inv_nonneg.mpr (hε.1.le.trans ht.1))
          (intervalIntegral.integral_nonneg (hε.1.le.trans ht.1) fun ρ hρ ↦
            intervalIntegral.integral_nonneg hpi fun θ _ ↦ mul_nonneg hρ.1 (hw_sub _ (by
              rw [mem_ball_zero_iff, norm_smul_unitVec hρ.1]; linarith [hρ.2, ht.2, hr.2])))
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith
  set MΔ := ∫⁻ u in ball (0 : ℂ) (3 * R / 2), ENNReal.ofReal (lap2D w u)
  have hMΔ_le : MΔ ≤ ENNReal.ofReal ((2 * Real.pi / Real.log (7 / 6)) * a) := by
    let F : ℝ → ℝ := fun ρ ↦ ∫ θ in (-Real.pi)..Real.pi, ρ * lap2D w (ρ • unitVec θ)
    let G : ℝ → ℝ := fun t ↦ ∫ ρ in (0 : ℝ)..t, F ρ
    have hF_cont : ContinuousOn F (Icc 0 (7 * R / 4)) := continuousOn_intervalIntegral_snd hpi
      (continuousOn_fst.mul (hlap_cont.comp continuous_polar_prod.continuousOn
        fun p hp ↦ by rw [mem_ball_zero_iff, norm_smul_unitVec hp.1.1]; linarith [hp.1.2]))
    have hG_cont : ContinuousOn G (Icc (3 * R / 2) (7 * R / 4)) := by
      have hGc := intervalIntegral.continuousOn_primitive_interval' (μ := (volume : Measure ℝ))
        (hF_cont.intervalIntegrable_of_Icc (by positivity))
        (left_mem_uIcc (a := (0 : ℝ)) (b := 7 * R / 4))
      rw [uIcc_of_le (by positivity)] at hGc; exact hGc.mono (Icc_subset_Icc_left (by positivity))
    have hG_mono : ∀ t ∈ Icc (3 * R / 2) (7 * R / 4), G (3 * R / 2) ≤ G t := fun t ht ↦ by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hF_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by
          positivity))
        ((hF_cont.mono (Icc_subset_Icc (by positivity) ht.2)).intervalIntegrable_of_Icc ht.1)
      have hnn : 0 ≤ ∫ ρ in (3 * R / 2)..t, F ρ :=
        intervalIntegral.integral_nonneg ht.1 fun ρ hρ ↦
          intervalIntegral.integral_nonneg hpi fun θ _ ↦ mul_nonneg (by linarith [hρ.1])
            (hw_sub _ (by
              rw [mem_ball_zero_iff, norm_smul_unitVec (by linarith [hρ.1])]
              linarith [hρ.2, ht.2]))
      dsimp only [G]; linarith
    have hid := circleMean2D_sub_eq_integral_lap hw (ε := 3 * R / 2) (s := 7 * R / 4)
      (by positivity) (by linarith) (by linarith)
    have hlog76_pos : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
    have hlog_int : (∫ t in (3 * R / 2)..(7 * R / 4), t⁻¹ * G (3 * R / 2)) =
        Real.log (7 / 6) * G (3 * R / 2) := by
      rw [intervalIntegral.integral_mul_const, integral_inv_of_pos (by positivity) (by positivity),
        show (7 * R / 4) / (3 * R / 2) = (7 / 6 : ℝ) by field_simp; norm_num]
    have hle_int : Real.log (7 / 6) * G (3 * R / 2) ≤ 2 * Real.pi * a := by
      rw [← hlog_int]
      calc (∫ t in (3 * R / 2)..(7 * R / 4), t⁻¹ * G (3 * R / 2))
          ≤ ∫ t in (3 * R / 2)..(7 * R / 4), t⁻¹ * G t :=
            intervalIntegral.integral_mono_on (by linarith)
              (((continuousOn_id.inv₀ (fun t (ht : t ∈ Icc (3 * R / 2) (7 * R / 4)) ↦
                (by linarith [ht.1] : t ≠ 0))).mul continuousOn_const).intervalIntegrable_of_Icc (by
                  linarith))
              (((continuousOn_id.inv₀ (fun t (ht : t ∈ Icc (3 * R / 2) (7 * R / 4)) ↦
                (by linarith [ht.1] : t ≠ 0))).mul hG_cont).intervalIntegrable_of_Icc (by linarith))
              fun t ht ↦
                mul_le_mul_of_nonneg_left (hG_mono t ht) (inv_nonneg.mpr (by linarith [ht.1]))
        _ = 2 * Real.pi * (circleMean2D w (7 * R / 4) - circleMean2D w (3 * R / 2)) := hid.symm
        _ ≤ 2 * Real.pi * a := mul_le_mul_of_nonneg_left
            (by linarith [hM_nonpos (7 * R / 4) ⟨by positivity, le_rfl⟩,
              hM_ge_w0 (3 * R / 2) ⟨by positivity, by linarith⟩]) (by positivity)
    dsimp only [MΔ]
    rw [← ofReal_iterated_polar_eq_lintegral_ball (s := 3 * R / 2) (by positivity)
      (hlap_cont.mono (closedBall_subset_ball (by linarith)))
      (fun z hz ↦ hw_sub z (closedBall_subset_ball (by linarith) hz))]
    exact ENNReal.ofReal_le_ofReal (by rw [div_mul_eq_mul_div, le_div_iff₀ hlog76_pos]; linarith)
  let B : ℂ → ℝ≥0∞ := fun t ↦
    ∫⁻ u in ball (0 : ℂ) (3 * R / 2),
      ENNReal.ofReal (Real.log (3 * R / ‖u - t‖)) * ENNReal.ofReal (lap2D w u)
  have hpt_bound : ∀ t ∈ ball (0 : ℂ) R,
      ENNReal.ofReal (-w t) ≤ ENNReal.ofReal (9 * a) + ENNReal.ofReal (2 * Real.pi)⁻¹ * B t := by
    intro t ht; rw [mem_ball_zero_iff] at ht
    let wt : ℂ → ℝ := fun z ↦ w (t + z)
    have hmap_t : MapsTo (fun z : ℂ ↦ t + z) (ball (0 : ℂ) R) (ball (0 : ℂ) (2 * R)) := fun z hz ↦
      by
      rw [mem_ball_zero_iff] at hz ⊢; linarith [norm_add_le t z]
    have hwt_c2 : ContDiffOn ℝ 2 wt (ball (0 : ℂ) R) :=
      hw.comp (contDiff_const.add contDiff_id).contDiffOn hmap_t
    have hlap_wt : ∀ z ∈ ball (0 : ℂ) R, lap2D wt z = lap2D w (t + z) := fun z hz ↦ by
      have hlevi := leviForm_comp_apply (f := w) (g := fun y : ℂ ↦ t + y)
        (hw.contDiffAt (isOpen_ball.mem_nhds (hmap_t hz)))
        (contDiff_const.add contDiff_id).contDiffAt (1 : ℂ) (1 : ℂ)
      rw [fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.id_apply] at hlevi
      simp only [lap2D, wt, show (fun z ↦ w (t + z)) = w ∘ fun y ↦ t + y from rfl, hlevi]
    have hpt_s : ∀ s ∈ Ioo (0 : ℝ) (R / 2),
        ENNReal.ofReal (-w t) ≤
          ENNReal.ofReal (-circleMean2D wt s) + ENNReal.ofReal (2 * Real.pi)⁻¹ * B t := by
      intro s hs
      have hgp := circleMean2D_sub_le_lintegral_log_lap hs.1 (by linarith [hs.2]) hwt_c2
        (fun z hz ↦ by rw [hlap_wt z hz]; exact hw_sub _ (hmap_t hz))
      have hle_B : (∫⁻ z in ball (0 : ℂ) s,
          ENNReal.ofReal (Real.log (s / ‖z‖)) * ENNReal.ofReal (lap2D wt z)) ≤ B t := by
        rw [← lintegral_ball_translate t s (fun z ↦
          ENNReal.ofReal (Real.log (s / ‖z‖)) * ENNReal.ofReal (lap2D wt z))]
        have hsub : ball t s ⊆ ball (0 : ℂ) (3 * R / 2) := fun u hu ↦ by
          rw [mem_ball, dist_eq_norm] at hu; rw [mem_ball_zero_iff]
          calc ‖u‖ = ‖(u - t) + t‖ := by ring_nf
            _ ≤ ‖u - t‖ + ‖t‖ := norm_add_le _ _
            _ < 3 * R / 2 := by linarith [hs.2]
        refine (lintegral_mono_set hsub).trans' (setLIntegral_mono' measurableSet_ball fun u hu ↦
          ?_)
        have hu_sub : u - t ∈ ball (0 : ℂ) s := by simpa [mem_ball, dist_eq_norm] using hu
        rw [hlap_wt (u - t) (ball_subset_ball (by linarith [hs.2]) hu_sub), add_sub_cancel]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        by_cases h0 : ‖u - t‖ = 0
        · simp [h0]
        · exact Real.log_le_log (div_pos hs.1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)))
            (div_le_div_of_nonneg_right (by linarith [hs.2]) (norm_nonneg _))
      have hdiff : ENNReal.ofReal (circleMean2D wt s - w t) ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
        B t := by
        rw [show circleMean2D wt s - w t = (2 * Real.pi)⁻¹ * (2 * Real.pi *
          (circleMean2D wt s - wt 0)) by
          simp only [wt, add_zero]; field_simp, ENNReal.ofReal_mul (by positivity)]
        gcongr; exact hgp.trans hle_B
      calc ENNReal.ofReal (-w t)
          = ENNReal.ofReal ((-circleMean2D wt s) + (circleMean2D wt s - w t)) := by congr 1; ring
        _ ≤ ENNReal.ofReal (-circleMean2D wt s) + ENNReal.ofReal (circleMean2D wt s - w t) :=
          ENNReal.ofReal_add_le
        _ ≤ _ := add_le_add_right hdiff _
    have hrad_wt : (∫⁻ s in Ioo (0 : ℝ) (R / 2),
      ENNReal.ofReal s * ENNReal.ofReal (-circleMean2D wt s)) ≤
        ENNReal.ofReal ((R / 2) ^ 2 / 2) * ENNReal.ofReal (9 * a) := by
      rw [lintegral_Ioo_neg_circleMean2D
        (hwt_c2.continuousOn.mono (ball_subset_ball (by linarith)))
        (fun z hz ↦ hw_nonpos _ (hmap_t (ball_subset_ball (by linarith) hz)))]
      have hball_le : (∫⁻ z in ball (0 : ℂ) (R / 2), ENNReal.ofReal (-wt z)) ≤
          ∫⁻ z in ball (0 : ℂ) (3 * R / 2), ENNReal.ofReal (-w z) := by
        rw [← lintegral_ball_translate t (R / 2) (fun z ↦ ENNReal.ofReal (-wt z))]
        have hsub : ball t (R / 2) ⊆ ball (0 : ℂ) (3 * R / 2) := fun u hu ↦ by
          rw [mem_ball, dist_eq_norm] at hu; rw [mem_ball_zero_iff]
          calc ‖u‖ = ‖(u - t) + t‖ := by ring_nf
            _ ≤ ‖u - t‖ + ‖t‖ := norm_add_le _ _
            _ < 3 * R / 2 := by linarith
        exact (lintegral_mono_set hsub).trans' (le_of_eq (setLIntegral_congr_fun measurableSet_ball
          fun u _ ↦ by simp [wt]))
      calc ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ z in ball (0 : ℂ) (R / 2), ENNReal.ofReal (-wt z)
          ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ z in ball (0 : ℂ) (3 * R / 2),
            ENNReal.ofReal (-w z) := by gcongr
        _ = ∫⁻ s in Ioo (0 : ℝ) (3 * R / 2),
          ENNReal.ofReal s * ENNReal.ofReal (-circleMean2D w s) :=
            (lintegral_Ioo_neg_circleMean2D (hw.continuousOn.mono (ball_subset_ball (by linarith)))
              (fun z hz ↦ hw_nonpos z (ball_subset_ball (by linarith) hz))).symm
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) (3 * R / 2), ENNReal.ofReal s * ENNReal.ofReal a :=
            setLIntegral_mono' measurableSet_Ioo fun s hs ↦ by
              gcongr; linarith [hM_ge_w0 s ⟨hs.1, by linarith [hs.2]⟩]
        _ = ENNReal.ofReal ((3 * R / 2) ^ 2 / 2) * ENNReal.ofReal a := by
            rw [lintegral_mul_const _ ENNReal.measurable_ofReal,
              lintegral_Ioo_ofReal_id (by positivity)]
        _ = ENNReal.ofReal ((R / 2) ^ 2 / 2) * ENNReal.ofReal (9 * a) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hmul_le : ENNReal.ofReal ((R / 2) ^ 2 / 2) * ENNReal.ofReal (-w t) ≤
        ENNReal.ofReal ((R / 2) ^ 2 / 2) * (ENNReal.ofReal (9 * a) + ENNReal.ofReal (2 *
          Real.pi)⁻¹ * B t) := by
      calc ENNReal.ofReal ((R / 2) ^ 2 / 2) * ENNReal.ofReal (-w t)
          = ∫⁻ s in Ioo (0 : ℝ) (R / 2), ENNReal.ofReal s * ENNReal.ofReal (-w t) := by
            rw [lintegral_mul_const _ ENNReal.measurable_ofReal,
              lintegral_Ioo_ofReal_id (by positivity)]
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) (R / 2),
              (ENNReal.ofReal s * ENNReal.ofReal (-circleMean2D wt s) +
                ENNReal.ofReal s * (ENNReal.ofReal (2 * Real.pi)⁻¹ * B t)) :=
            setLIntegral_mono' measurableSet_Ioo fun s hs ↦ by
              rw [← mul_add]; exact mul_le_mul_right (hpt_s s hs) _
        _ = (∫⁻ s in Ioo (0 : ℝ) (R / 2), ENNReal.ofReal s * ENNReal.ofReal (-circleMean2D wt s)) +
              ∫⁻ s in Ioo (0 : ℝ) (R / 2),
                ENNReal.ofReal s * (ENNReal.ofReal (2 * Real.pi)⁻¹ * B t) :=
            lintegral_add_right _ (ENNReal.measurable_ofReal.mul_const _)
        _ ≤ ENNReal.ofReal ((R / 2) ^ 2 / 2) * ENNReal.ofReal (9 * a) +
              ENNReal.ofReal ((R / 2) ^ 2 / 2) * (ENNReal.ofReal (2 * Real.pi)⁻¹ * B t) := by
            rw [lintegral_mul_const _ ENNReal.measurable_ofReal,
              lintegral_Ioo_ofReal_id (by positivity)]
            exact add_le_add_left hrad_wt _
        _ = _ := (mul_add _ _ _).symm
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top).mp hmul_le
  have hB_rpow_int : (∫⁻ t in ball (0 : ℂ) R, (B t) ^ Q) ≤
      ENNReal.ofReal (2 * Real.pi * (3 * R) ^ 2 * ((Nat.ceil Q).factorial : ℝ)) * MΔ ^ Q := by
    have hlap_meas : AEMeasurable (fun u : ℂ ↦ ENNReal.ofReal (lap2D w u))
        (volume.restrict (ball (0 : ℂ) (3 * R / 2))) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (hlap_cont.mono (ball_subset_ball (by linarith)))).aemeasurable measurableSet_ball
    have hK_meas : ∀ t : ℂ, AEMeasurable (fun u : ℂ ↦ ENNReal.ofReal (Real.log (3 * R / ‖u - t‖)))
        (volume.restrict (ball (0 : ℂ) (3 * R / 2))) := fun t ↦
      (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
        (measurable_const.div (continuous_norm.comp (continuous_id.sub
          continuous_const)).measurable))).aemeasurable
    have hjoint_meas : AEMeasurable
        (Function.uncurry fun t u : ℂ ↦
          ENNReal.ofReal (Real.log (3 * R / ‖u - t‖)) ^ Q * ENNReal.ofReal (lap2D w u))
        ((volume.restrict (ball (0 : ℂ) R)).prod (volume.restrict (ball (0 : ℂ) (3 * R / 2)))) :=
      (((ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
        (measurable_const.div (continuous_norm.comp
          (continuous_snd.sub continuous_fst)).measurable))).pow_const Q).aemeasurable).mul
        hlap_meas.comp_snd
    calc (∫⁻ t in ball (0 : ℂ) R, (B t) ^ Q)
        ≤ ∫⁻ t in ball (0 : ℂ) R,
            (∫⁻ u in ball (0 : ℂ) (3 * R / 2),
              ENNReal.ofReal (Real.log (3 * R / ‖u - t‖)) ^ Q * ENNReal.ofReal (lap2D w u)) *
              MΔ ^ (Q - 1) :=
          setLIntegral_mono' measurableSet_ball fun t _ ↦
            lintegral_mul_rpow_le_of_ge_one hQ (hK_meas t) hlap_meas
      _ = (∫⁻ t in ball (0 : ℂ) R, ∫⁻ u in ball (0 : ℂ) (3 * R / 2),
            ENNReal.ofReal (Real.log (3 * R / ‖u - t‖)) ^ Q * ENNReal.ofReal (lap2D w u)) *
            MΔ ^ (Q - 1) :=
          lintegral_mul_const'' _ (show AEMeasurable (fun t : ℂ ↦ ∫⁻ u in ball (0 : ℂ) (3 * R / 2),
            ENNReal.ofReal (Real.log (3 * R / ‖u - t‖)) ^ Q * ENNReal.ofReal (lap2D w u))
            (volume.restrict (ball (0 : ℂ) R)) from hjoint_meas.lintegral_prod_right')
      _ = (∫⁻ u in ball (0 : ℂ) (3 * R / 2), ∫⁻ t in ball (0 : ℂ) R,
            ENNReal.ofReal (Real.log (3 * R / ‖u - t‖)) ^ Q * ENNReal.ofReal (lap2D w u)) *
            MΔ ^ (Q - 1) := by rw [lintegral_lintegral_swap hjoint_meas]
      _ ≤ (∫⁻ u in ball (0 : ℂ) (3 * R / 2),
            ENNReal.ofReal (2 * Real.pi * (3 * R) ^ 2 * ((Nat.ceil Q).factorial : ℝ)) *
              ENNReal.ofReal (lap2D w u)) * MΔ ^ (Q - 1) := by
          refine mul_le_mul_left (setLIntegral_mono' measurableSet_ball fun u hu ↦ ?_) _
          have hm_u : AEMeasurable (fun t : ℂ ↦ ENNReal.ofReal (Real.log (3 * R / ‖u - t‖)) ^ Q)
              (volume.restrict (ball (0 : ℂ) R)) :=
            ((ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
              (measurable_const.div (continuous_norm.comp
                (continuous_const.sub continuous_id)).measurable))).pow_const Q).aemeasurable
          rw [lintegral_mul_const'' _ hm_u]
          gcongr
          have hsub : ball (0 : ℂ) R ⊆ ball u (3 * R) := fun t ht ↦ by
            rw [mem_ball, dist_eq_norm]; rw [mem_ball_zero_iff] at hu ht; linarith [norm_sub_le t u]
          calc (∫⁻ t in ball (0 : ℂ) R, ENNReal.ofReal (Real.log (3 * R / ‖u - t‖)) ^ Q)
              ≤ ∫⁻ t in ball u (3 * R), ENNReal.ofReal (Real.log (3 * R / ‖t - u‖)) ^ Q := by
                simp_rw [norm_sub_rev u]; exact lintegral_mono_set hsub
            _ = ∫⁻ v in ball (0 : ℂ) (3 * R), ENNReal.ofReal (Real.log (3 * R / ‖v‖)) ^ Q :=
                lintegral_ball_translate u (3 * R) (fun v ↦
                  ENNReal.ofReal (Real.log (3 * R / ‖v‖)) ^ Q)
            _ ≤ _ := lintegral_log_rpow_ball_le (by positivity) hQ
      _ = ENNReal.ofReal (2 * Real.pi * (3 * R) ^ 2 * ((Nat.ceil Q).factorial : ℝ)) * MΔ ^ Q := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
          congr 1
          change MΔ * MΔ ^ (Q - 1) = MΔ ^ Q
          conv_lhs => enter [1]; rw [← ENNReal.rpow_one MΔ]
          rw [← ENNReal.rpow_add_of_nonneg 1 (Q - 1) zero_le_one (by linarith), add_sub_cancel]
  have hstep1 : (∫⁻ t in ball (0 : ℂ) R, ENNReal.ofReal ((-w t) ^ Q)) ≤
      ENNReal.ofReal (2 ^ Q) *
        ((∫⁻ _ in ball (0 : ℂ) R, ENNReal.ofReal (9 * a) ^ Q) +
          (ENNReal.ofReal (2 * Real.pi)⁻¹ ^ Q * ∫⁻ t in ball (0 : ℂ) R, (B t) ^ Q)) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hQ0.le ENNReal.ofReal_ne_top),
      ← lintegral_add_left measurable_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun t ht ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (neg_nonneg.mpr (hw_nonpos t (ball_subset_ball (by linarith)
      ht))) hQ0.le]
    calc ENNReal.ofReal (-w t) ^ Q
        ≤ (ENNReal.ofReal (9 * a) + ENNReal.ofReal (2 * Real.pi)⁻¹ * B t) ^ Q :=
          ENNReal.rpow_le_rpow (hpt_bound t ht) hQ0.le
      _ ≤ ENNReal.ofReal (2 ^ Q) *
            (ENNReal.ofReal (9 * a) ^ Q + (ENNReal.ofReal (2 * Real.pi)⁻¹ * B t) ^ Q) :=
          ennreal_add_rpow_le hQ0.le
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0.le]
  have hlog76_pos : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hMΔ_pow : MΔ ^ Q ≤ ENNReal.ofReal ((2 * Real.pi / Real.log (7 / 6)) ^ Q * a ^ Q) := by
    calc MΔ ^ Q ≤ ENNReal.ofReal ((2 * Real.pi / Real.log (7 / 6)) * a) ^ Q :=
          ENNReal.rpow_le_rpow hMΔ_le hQ0.le
      _ = ENNReal.ofReal (((2 * Real.pi / Real.log (7 / 6)) * a) ^ Q) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hQ0.le
      _ = ENNReal.ofReal ((2 * Real.pi / Real.log (7 / 6)) ^ Q * a ^ Q) := by
          rw [Real.mul_rpow (by positivity) ha]
  calc (∫⁻ t in ball (0 : ℂ) R, ENNReal.ofReal ((-w t) ^ Q))
      ≤ ENNReal.ofReal (2 ^ Q) *
          (ENNReal.ofReal (9 * a) ^ Q * volume (ball (0 : ℂ) R) +
            ENNReal.ofReal (2 * Real.pi)⁻¹ ^ Q *
              (ENNReal.ofReal (2 * Real.pi * (3 * R) ^ 2 * ((Nat.ceil Q).factorial : ℝ)) *
                ENNReal.ofReal ((2 * Real.pi / Real.log (7 / 6)) ^ Q * a ^ Q))) := by
        refine hstep1.trans ?_
        gcongr
        · simp only [lintegral_const, Measure.restrict_apply_univ, le_rfl]
        · exact hB_rpow_int.trans (by gcongr)
    _ = ENNReal.ofReal (disc2DConst R Q * a ^ Q) := by
        unfold disc2DConst
        rw [volume_complex_ball hR.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 9 * a) hQ0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹) hQ0.le,
          Real.mul_rpow (by norm_num) ha,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring


end TauCeti.KolodziejHarmonic
