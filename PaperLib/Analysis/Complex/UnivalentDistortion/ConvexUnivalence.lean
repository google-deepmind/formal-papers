module

public import PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Study's Convexity Criterion, Harmonic Convexity, and the Riccati Criterion

This module develops three foundational results in planar convex univalent function theory:

1. **Study's convexity criterion**: if `h : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1` with
   nonvanishing derivative and `0 < (1 + z * logDeriv (deriv h) z).re` throughout
   `Metric.ball (0 : ℂ) 1`, then `h` is injective on `Metric.ball (0 : ℂ) 1` and
   `h '' Metric.ball (0 : ℂ) 1` is convex over `ℝ`.
2. **Chuaqui–Hernández convex harmonic univalence**: if `h` is a holomorphic injection on an open
   set `Ω ⊆ ℂ` with convex image `h '' Ω`, and `g` is holomorphic on `Ω` with
   `‖deriv g z‖ < ‖deriv h z‖` for all `z ∈ Ω`, then `z ↦ h z + starRingEnd ℂ (g z)` is injective
   on `Ω`.
3. **Arbeláez–Chuaqui–Hernández–Sierra Riccati convexity criterion**: defining
   `Complex.firstTwoXTanXRoot` as the unique root of `2 * x * Real.tan x = 1` in
   `[0, π / 2)` (lying in `(3 / 5, 7 / 10)`), any holomorphic map `h` on `Metric.ball (0 : ℂ) 1`
   with `deriv h z ≠ 0`, `iteratedDeriv 2 h 0 = 0`, and
   `‖TauCeti.schwarzian h z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2` throughout
   `Metric.ball (0 : ℂ) 1` is convex univalent on `Metric.ball (0 : ℂ) 1`.

## Main declarations

* `Complex.injOn_and_convex_image_of_re_one_add_mul_logDeriv_pos`: Study's convexity criterion on
  `Metric.ball (0 : ℂ) 1`.
* `Complex.injOn_add_conj_of_convex_image`: Chuaqui–Hernández univalence of `h + conj ∘ g` on an
  open set with convex `h`-image.
* `Complex.firstTwoXTanXRoot`, `Complex.firstTwoXTanXRoot_def`,
  `Complex.firstTwoXTanXRoot_mem_Ioo`, `Complex.two_mul_firstTwoXTanXRoot_mul_tan`,
  `Complex.firstTwoXTanXRoot_unique`: definition, location, equation, and uniqueness of the root
  of `2 * x * Real.tan x = 1` in `[0, π / 2)`.
* `Complex.injOn_and_convex_image_of_norm_schwarzian_le`: Arbeláez–Chuaqui–Hernández–Sierra
  Schwarzian Riccati convexity criterion on `Metric.ball (0 : ℂ) 1`.

## References

* Iason Efraimidis, Rodrigo Hernández, *Harmonic mappings, univalence criteria and a theorem of
  Lehtinen*, arXiv:2604.00269 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Interval Real Topology

namespace Complex

/-! ### Section 1: Study's convexity criterion -/

private lemma exp_mul_I_mem_sphere' (t : ℝ) :
    Complex.exp ((t : ℂ) * I) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I]

private lemma exp_add_two_pi_mul_I' (t : ℝ) :
    Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((t : ℂ) * I) := by
  rw [show (((t + 2 * Real.pi : ℝ) : ℂ) * I) = (t : ℂ) * I + 2 * Real.pi * I by
      push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma continuous_exp_mul_I : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) := by
  fun_prop

private lemma hasDerivAt_exp_mul_I (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * I)) (I * Complex.exp ((t : ℂ) * I)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
  simpa [mul_comm] using h1.cexp

private noncomputable def studyZfun (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  1 + Complex.exp ((t : ℂ) * I) * logDeriv (deriv F) (Complex.exp ((t : ℂ) * I))

private noncomputable def studyTheta (F : ℂ → ℂ) (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..θ, (studyZfun F t).re

private noncomputable def studyNormal (F : ℂ → ℂ) (θ : ℝ) : ℂ :=
  let d0 := deriv (fun t : ℝ ↦ F (Complex.exp ((t : ℂ) * I))) 0
  (-I) * (d0 / ‖d0‖) * Complex.exp ((studyTheta F θ : ℂ) * I)

private lemma study_gamma_hasDerivAt {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I)))
      (I * Complex.exp ((t : ℂ) * I) * deriv F (Complex.exp ((t : ℂ) * I))) t := by
  have hF := (hFan _ (Metric.sphere_subset_closedBall (exp_mul_I_mem_sphere' t))).differentiableAt
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
    hF.hasDerivAt.comp t (hasDerivAt_exp_mul_I t)

private lemma study_gamma_deriv_ne_zero {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) (t : ℝ) :
    deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))) t ≠ 0 := by
  rw [(study_gamma_hasDerivAt hFan t).deriv]
  exact mul_ne_zero (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _))
    (hFd _ (Metric.sphere_subset_closedBall (exp_mul_I_mem_sphere' t)))

private lemma study_deriv_gamma_hasDerivAt {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))))
      (I * deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))) t * studyZfun F t) t := by
  have hfun : deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))) =
      fun s : ℝ ↦ I * Complex.exp ((s : ℂ) * I) * deriv F (Complex.exp ((s : ℂ) * I)) :=
    funext fun s ↦ (study_gamma_hasDerivAt hFan s).deriv
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ I * Complex.exp ((s : ℂ) * I))
      (I * (I * Complex.exp ((t : ℂ) * I))) t :=
    (hasDerivAt_exp_mul_I t).const_mul I
  have hF := hFan _ (Metric.sphere_subset_closedBall (exp_mul_I_mem_sphere' t))
  have h2 : HasDerivAt (fun s : ℝ ↦ deriv F (Complex.exp ((s : ℂ) * I)))
      (deriv (deriv F) (Complex.exp ((t : ℂ) * I)) * (I * Complex.exp ((t : ℂ) * I))) t := by
    simpa [Function.comp_def] using
      hF.deriv.differentiableAt.hasDerivAt.comp t (hasDerivAt_exp_mul_I t)
  refine (h1.mul h2).congr_deriv ?_
  have hne := hFd _ (Metric.sphere_subset_closedBall (exp_mul_I_mem_sphere' t))
  dsimp [studyZfun]
  rw [logDeriv_apply]
  calc (I * (I * Complex.exp ((t : ℂ) * I)) * deriv F (Complex.exp ((t : ℂ) * I)) +
        I * Complex.exp ((t : ℂ) * I) *
          (deriv (deriv F) (Complex.exp ((t : ℂ) * I)) * (I * Complex.exp ((t : ℂ) * I))))
      = (I * I) * (Complex.exp ((t : ℂ) * I) * deriv F (Complex.exp ((t : ℂ) * I)) +
          Complex.exp ((t : ℂ) * I) * Complex.exp ((t : ℂ) * I) *
            deriv (deriv F) (Complex.exp ((t : ℂ) * I))) := by ring
    _ = -1 * (Complex.exp ((t : ℂ) * I) * deriv F (Complex.exp ((t : ℂ) * I)) +
          Complex.exp ((t : ℂ) * I) * Complex.exp ((t : ℂ) * I) *
            deriv (deriv F) (Complex.exp ((t : ℂ) * I))) := by rw [Complex.I_mul_I]
    _ = I * (I * Complex.exp ((t : ℂ) * I) * deriv F (Complex.exp ((t : ℂ) * I))) *
          (1 + Complex.exp ((t : ℂ) * I) *
            (deriv (deriv F) (Complex.exp ((t : ℂ) * I)) /
              deriv F (Complex.exp ((t : ℂ) * I)))) := by
        rw [show I * (I * Complex.exp ((t : ℂ) * I) * deriv F (Complex.exp ((t : ℂ) * I))) =
            (I * I) * (Complex.exp ((t : ℂ) * I) * deriv F (Complex.exp ((t : ℂ) * I))) by ring,
          Complex.I_mul_I]
        field_simp [hne]

private lemma studyZfun_continuous {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) :
    Continuous (studyZfun F) := by
  have hne : ∀ t : ℝ, deriv F (Complex.exp ((t : ℂ) * I)) ≠ 0 := fun t ↦
    hFd _ (Metric.sphere_subset_closedBall (exp_mul_I_mem_sphere' t))
  have hmem : ∀ t : ℝ, Complex.exp ((t : ℂ) * I) ∈ Metric.closedBall (0 : ℂ) 1 := fun t ↦
    Metric.sphere_subset_closedBall (exp_mul_I_mem_sphere' t)
  have h1 : Continuous (fun t : ℝ ↦ deriv (deriv F) (Complex.exp ((t : ℂ) * I))) :=
    hFan.deriv.deriv.continuousOn.comp_continuous continuous_exp_mul_I hmem
  have h2 : Continuous (fun t : ℝ ↦ deriv F (Complex.exp ((t : ℂ) * I))) :=
    hFan.deriv.continuousOn.comp_continuous continuous_exp_mul_I hmem
  have hld : Continuous (fun t : ℝ ↦ logDeriv (deriv F) (Complex.exp ((t : ℂ) * I))) := by
    simp_rw [logDeriv_apply]; exact h1.div h2 hne
  exact continuous_const.add (continuous_exp_mul_I.mul hld)

private lemma studyZfun_periodic (F : ℂ → ℂ) :
    Function.Periodic (studyZfun F) (2 * Real.pi) := fun t ↦ by
  dsimp [studyZfun]; rw [exp_add_two_pi_mul_I']

private lemma study_deriv_gamma_continuous {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1)) :
    Continuous (deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I)))) := by
  have hfun : deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))) =
      fun s : ℝ ↦ I * Complex.exp ((s : ℂ) * I) * deriv F (Complex.exp ((s : ℂ) * I)) :=
    funext fun s ↦ (study_gamma_hasDerivAt hFan s).deriv
  rw [hfun]
  have hmem : ∀ s : ℝ, Complex.exp ((s : ℂ) * I) ∈ Metric.closedBall (0 : ℂ) 1 := fun s ↦
    Metric.sphere_subset_closedBall (exp_mul_I_mem_sphere' s)
  exact (continuous_const.mul continuous_exp_mul_I).mul
    (hFan.deriv.continuousOn.comp_continuous continuous_exp_mul_I hmem)

private lemma study_deriv_gamma_c1 {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) :
    TauCeti.IsPiecewiseC1On
      (deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I)))) (-Real.pi) Real.pi := by
  refine TauCeti.IsPiecewiseC1On.of_contDiffOn ?_
  have hd : Differentiable ℝ (deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I)))) := fun t ↦
    (study_deriv_gamma_hasDerivAt hFan hFd t).differentiableAt
  have hdc : Continuous (deriv (deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))))) := by
    have hfun : deriv (deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I)))) =
        fun t : ℝ ↦ I * deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))) t * studyZfun F t :=
      funext fun t ↦ (study_deriv_gamma_hasDerivAt hFan hFd t).deriv
    rw [hfun]
    exact (continuous_const.mul (study_deriv_gamma_continuous hFan)).mul
      (studyZfun_continuous hFan hFd)
  exact (contDiff_one_iff_deriv.mpr ⟨hd, hdc⟩).contDiffOn

private lemma studyTheta_hasDerivAt {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) (θ : ℝ) :
    HasDerivAt (studyTheta F) (studyZfun F θ).re θ := by
  have hc : Continuous (fun t : ℝ ↦ (studyZfun F t).re) :=
    continuous_re.comp (studyZfun_continuous hFan hFd)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 θ)) hc.continuousAt

private lemma studyTheta_two_pi {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) :
    studyTheta F (2 * Real.pi) = 2 * Real.pi := by
  let γ : ℝ → ℂ := fun t ↦ F (Complex.exp ((t : ℂ) * I))
  let g : ℂ → ℂ := fun z ↦ z * deriv F z
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) :=
    analyticOnNhd_id.mul hFan.deriv
  have hg_sph : 0 ∉ g '' Metric.sphere (0 : ℂ) 1 := by
    rintro ⟨z, hz, hgz⟩
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hz; linarith
    exact mul_ne_zero hz0 (hFd z (Metric.sphere_subset_closedBall hz)) hgz
  have hwind_g : unitCircleWindingNumber g 0 = 1 := by
    have hg0 : g 0 = 0 := by simp [g]
    have hg'_0 : deriv g 0 ≠ 0 := by
      have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
      have hdg : HasDerivAt g (1 * deriv F 0 + 0 * deriv (deriv F) 0) 0 :=
        (hasDerivAt_id (0 : ℂ)).mul (hFan 0 h0).deriv.differentiableAt.hasDerivAt
      rw [hdg.deriv, one_mul, zero_mul, add_zero]; exact hFd 0 h0
    have hord1 : analyticOrderAt (fun u ↦ g u - 0) 0 = 1 := by
      have hg0_an := hg_an 0 (Metric.mem_closedBall_self zero_le_one)
      simpa [sub_zero] using hg0_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hg0 hg'_0
    have hord_nat : analyticOrderNatAt (fun u ↦ g u - 0) 0 = 1 := by
      have hne_top : analyticOrderAt (fun u ↦ g u - 0) 0 ≠ ⊤ := by rw [hord1]; simp
      have hcast := Nat.cast_analyticOrderNatAt (f := fun u ↦ g u - 0) (z₀ := 0) hne_top
      rw [hord1] at hcast
      exact_mod_cast hcast
    have huniq : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = 0 → z ∈ ({0} : Finset ℂ) := fun z hz hgz ↦ by
      have hz0 : z = 0 :=
        (mul_eq_zero.mp hgz).resolve_right (hFd z (Metric.ball_subset_closedBall hz))
      simp [hz0]
    rw [unitCircleWindingNumber_eq_sum_analyticOrderNatAt hg_an hg_sph (S := {0})
      (fun z hz ↦ by simp only [Finset.mem_singleton] at hz; rw [hz]; exact mem_ball_self one_pos)
      huniq]
    simpa [sub_zero] using congrArg (Nat.cast (R := ℂ)) hord_nat
  have hpath_eq : pathAngleVar (deriv γ) (-Real.pi) Real.pi = 2 * Real.pi := by
    have h1 : pathAngleVar (fun t : ℝ ↦ g (Complex.exp ((t : ℂ) * I)) - 0) (-Real.pi) Real.pi =
        2 * Real.pi := by
      have hdiv := re_unitCircleWindingNumber_eq_pathAngleVar_div g 0
      rw [hwind_g, Complex.one_re] at hdiv
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      linarith [div_eq_iff hpi |>.mp hdiv.symm]
    have hcurve : deriv γ = fun t : ℝ ↦ I * (g (Complex.exp ((t : ℂ) * I)) - 0) :=
      funext fun t ↦ by
        rw [(study_gamma_hasDerivAt hFan t).deriv]; dsimp [g]; rw [sub_zero, mul_assoc]
    rw [hcurve, pathAngleVar_const_mul I_ne_zero, h1]
  have hint_eq : pathAngleVar (deriv γ) (-Real.pi) Real.pi =
      ∫ t in (-Real.pi)..Real.pi, (studyZfun F t).re := by
    rw [pathAngleVar_eq_integral (study_deriv_gamma_c1 hFan hFd)
      (fun t _ ↦ study_gamma_deriv_ne_zero hFan hFd t)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hdz := (study_deriv_gamma_hasDerivAt hFan hFd t).deriv
    have hne := study_gamma_deriv_ne_zero hFan hFd t
    have hsimp : deriv (deriv γ) t / deriv γ t = I * studyZfun F t := by
      have hdz' : deriv (deriv γ) t = I * deriv γ t * studyZfun F t := hdz
      have hne' : deriv γ t ≠ 0 := hne
      rw [hdz', mul_right_comm, mul_div_cancel_right₀ _ hne']
    rw [hsimp, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  have hper : Function.Periodic (fun t : ℝ ↦ (studyZfun F t).re) (2 * Real.pi) := fun t ↦ by
    dsimp; rw [studyZfun_periodic F t]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have hint_shift : ∫ t in (-Real.pi)..Real.pi, (studyZfun F t).re =
      studyTheta F (2 * Real.pi) := by
    dsimp [studyTheta]
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    exact hshift
  linarith

private lemma studyTheta_add_two_pi {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) (θ : ℝ) :
    studyTheta F (θ + 2 * Real.pi) = studyTheta F θ + 2 * Real.pi := by
  have hc : Continuous (fun t : ℝ ↦ (studyZfun F t).re) :=
    continuous_re.comp (studyZfun_continuous hFan hFd)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 θ)
    (hc.intervalIntegrable (μ := volume) θ (θ + 2 * Real.pi))
  have hper : Function.Periodic (fun t : ℝ ↦ (studyZfun F t).re) (2 * Real.pi) := fun t ↦ by
    dsimp; rw [studyZfun_periodic F t]
  have hshift := hper.intervalIntegral_add_eq θ 0
  rw [zero_add] at hshift
  have h2pi := studyTheta_two_pi hFan hFd
  dsimp [studyTheta] at h2pi ⊢
  linarith

private lemma study_deriv_gamma_polar {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) :
    let γ : ℝ → ℂ := fun t ↦ F (Complex.exp ((t : ℂ) * I))
    let c₀ : ℂ := deriv γ 0 / ‖deriv γ 0‖
    ‖c₀‖ = 1 ∧
      ∀ θ : ℝ, deriv γ θ = (‖deriv γ θ‖ : ℂ) * (c₀ * Complex.exp ((studyTheta F θ : ℂ) * I)) := by
  intro γ c₀
  have hγ_ne := study_gamma_deriv_ne_zero hFan hFd
  have hc₀_norm : ‖c₀‖ = 1 := by
    dsimp [c₀]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr (hγ_ne 0)),
      div_self (norm_ne_zero_iff.mpr (hγ_ne 0))]
  have hcim : Continuous (fun t : ℝ ↦ (studyZfun F t).im) :=
    continuous_im.comp (studyZfun_continuous hFan hFd)
  let A : ℝ → ℝ := fun θ ↦ ∫ t in (0 : ℝ)..θ, (studyZfun F t).im
  have hA_has : ∀ θ : ℝ, HasDerivAt A (studyZfun F θ).im θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hcim.intervalIntegrable 0 θ)
      (hcim.stronglyMeasurableAtFilter volume (𝓝 θ)) hcim.continuousAt
  let E : ℝ → ℂ := fun θ ↦ Complex.exp (-(A θ : ℂ) + (studyTheta F θ : ℂ) * I)
  have hE_has : ∀ θ : ℝ,
      HasDerivAt E ((-(studyZfun F θ).im + (studyZfun F θ).re * I) * E θ) θ := fun θ ↦ by
    have hA_c : HasDerivAt (fun s : ℝ ↦ -(A s : ℂ)) (-(studyZfun F θ).im : ℂ) θ :=
      (hA_has θ).ofReal_comp.neg
    have hΘ_c : HasDerivAt (fun s : ℝ ↦ (studyTheta F s : ℂ) * I)
        ((studyZfun F θ).re * I) θ :=
      (studyTheta_hasDerivAt hFan hFd θ).ofReal_comp.mul_const I
    refine (hA_c.add hΘ_c).cexp.congr_deriv ?_
    dsimp [E]; ring
  let Q : ℝ → ℂ := fun θ ↦ deriv γ θ / E θ
  have hQ_has : ∀ θ : ℝ, HasDerivAt Q 0 θ := fun θ ↦ by
    have hEne : E θ ≠ 0 := Complex.exp_ne_zero _
    refine ((study_deriv_gamma_hasDerivAt hFan hFd θ).div (hE_has θ) hEne).congr_deriv ?_
    have hz_split : studyZfun F θ = (studyZfun F θ).re + (studyZfun F θ).im * I :=
      (Complex.re_add_im _).symm
    have hiz : I * studyZfun F θ = -((studyZfun F θ).im : ℂ) + (studyZfun F θ).re * I := by
      calc I * studyZfun F θ
          = I * ((studyZfun F θ).re + (studyZfun F θ).im * I) := by rw [← hz_split]
        _ = (studyZfun F θ).re * I + (studyZfun F θ).im * (I * I) := by ring
        _ = -((studyZfun F θ).im : ℂ) + (studyZfun F θ).re * I := by
            rw [Complex.I_mul_I]; ring
    change (I * deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))) θ * studyZfun F θ * E θ -
        deriv (fun s : ℝ ↦ F (Complex.exp ((s : ℂ) * I))) θ *
          ((-((studyZfun F θ).im : ℂ) + (studyZfun F θ).re * I) * E θ)) / E θ ^ 2 = 0
    rw [← hiz]; field_simp [hEne]; ring
  have hQ_const : ∀ θ : ℝ, Q θ = deriv γ 0 := fun θ ↦ by
    have hdiff : Differentiable ℝ Q := fun t ↦ (hQ_has t).differentiableAt
    have h0 := is_const_of_deriv_eq_zero hdiff (fun t ↦ (hQ_has t).deriv) θ 0
    have hE0 : E 0 = 1 := by simp [E, A, studyTheta]
    simpa [Q, hE0] using h0
  refine ⟨hc₀_norm, fun θ ↦ ?_⟩
  have hγ_eq : deriv γ θ = deriv γ 0 * E θ := (div_eq_iff (Complex.exp_ne_zero _)).mp (hQ_const θ)
  have hE_split : E θ = ((Real.exp (-A θ) : ℝ) : ℂ) * Complex.exp ((studyTheta F θ : ℂ) * I) := by
    dsimp [E]; rw [Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg]
  have hγ_eq' : deriv γ θ =
      ((‖deriv γ 0‖ * Real.exp (-A θ) : ℝ) : ℂ) *
        (c₀ * Complex.exp ((studyTheta F θ : ℂ) * I)) := by
    rw [hγ_eq, hE_split]; dsimp [c₀]
    have hne0 : (‖deriv γ 0‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ_ne 0))
    push_cast; field_simp [hne0]
  have hnorm : ‖deriv γ θ‖ = ‖deriv γ 0‖ * Real.exp (-A θ) := by
    rw [hγ_eq', norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (norm_pos_iff.mpr (hγ_ne 0)) (Real.exp_pos _)),
      hc₀_norm, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  calc deriv γ θ = ((‖deriv γ 0‖ * Real.exp (-A θ) : ℝ) : ℂ) *
        (c₀ * Complex.exp ((studyTheta F θ : ℂ) * I)) := hγ_eq'
    _ = (‖deriv γ θ‖ : ℂ) * (c₀ * Complex.exp ((studyTheta F θ : ℂ) * I)) := by rw [← hnorm]

private lemma study_support_halfplane_ineq {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0)
    (hFpos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < (1 + z * logDeriv (deriv F) z).re) :
    let γ : ℝ → ℂ := fun t ↦ F (Complex.exp ((t : ℂ) * I))
    ∀ θ₀ t : ℝ, t ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) →
      ((γ t - γ θ₀) * starRingEnd ℂ (studyNormal F θ₀)).re ≤ 0 := by
  intro γ θ₀ t ht
  obtain ⟨hc₀_norm, hpolar⟩ := study_deriv_gamma_polar hFan hFd
  have hΘ_has := studyTheta_hasDerivAt hFan hFd
  have hΘ_strict : StrictMono (studyTheta F) :=
    strictMono_of_hasDerivAt_pos hΘ_has fun s ↦
      hFpos _ (Metric.sphere_subset_closedBall (exp_mul_I_mem_sphere' s))
  have hΘ_per := studyTheta_add_two_pi hFan hFd
  let φ : ℝ → ℝ := fun s ↦ ((γ s - γ θ₀) * starRingEnd ℂ (studyNormal F θ₀)).re
  have hφ0 : φ θ₀ = 0 := by simp [φ]
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt φ (-‖deriv γ s‖ * Real.sin (studyTheta F s - studyTheta F θ₀)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (γ x - γ θ₀) * starRingEnd ℂ (studyNormal F θ₀))
        (deriv γ s * starRingEnd ℂ (studyNormal F θ₀)) s := by
      have hds : HasDerivAt γ (deriv γ s) s :=
        (study_gamma_hasDerivAt hFan s).congr_deriv (study_gamma_hasDerivAt hFan s).deriv.symm
      exact (hds.sub_const (γ θ₀)).mul_const _
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1).congr_deriv ?_
    have hc₀_mul : (deriv γ 0 / ‖deriv γ 0‖) * starRingEnd ℂ (deriv γ 0 / ‖deriv γ 0‖) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc₀_norm, one_pow, Complex.ofReal_one]
    have hprod : deriv γ s * starRingEnd ℂ (studyNormal F θ₀) =
        I * (‖deriv γ s‖ : ℂ) *
          Complex.exp (((studyTheta F s - studyTheta F θ₀ : ℝ) : ℂ) * I) := by
      have hpolar_s := hpolar s
      change deriv γ s = (‖deriv γ s‖ : ℂ) *
        (deriv γ 0 / ‖deriv γ 0‖ * Complex.exp ((studyTheta F s : ℂ) * I)) at hpolar_s
      nth_rw 1 [hpolar_s]; dsimp [studyNormal]
      rw [map_mul, map_mul, map_neg, Complex.conj_I, neg_neg, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ ((studyTheta F θ₀ : ℂ) * I) = -((studyTheta F θ₀ : ℂ) * I) := by
        simp [map_mul, Complex.conj_ofReal]
      rw [hconj, show ((studyTheta F s - studyTheta F θ₀ : ℝ) : ℂ) * I =
        (studyTheta F s : ℂ) * I + -((studyTheta F θ₀ : ℂ) * I) by push_cast; ring,
        Complex.exp_add]
      change ((‖deriv γ s‖ : ℂ) *
              ((deriv γ 0 / ‖deriv γ 0‖) * Complex.exp ((studyTheta F s : ℂ) * I))) *
            (I * starRingEnd ℂ (deriv γ 0 / ‖deriv γ 0‖) *
              Complex.exp (-((studyTheta F θ₀ : ℂ) * I))) = _
      calc ((‖deriv γ s‖ : ℂ) *
              ((deriv γ 0 / ‖deriv γ 0‖) * Complex.exp ((studyTheta F s : ℂ) * I))) *
            (I * starRingEnd ℂ (deriv γ 0 / ‖deriv γ 0‖) *
              Complex.exp (-((studyTheta F θ₀ : ℂ) * I)))
          = I * (‖deriv γ s‖ : ℂ) *
              ((deriv γ 0 / ‖deriv γ 0‖) * starRingEnd ℂ (deriv γ 0 / ‖deriv γ 0‖)) *
              (Complex.exp ((studyTheta F s : ℂ) * I) *
                Complex.exp (-((studyTheta F θ₀ : ℂ) * I))) := by ring
        _ = I * (‖deriv γ s‖ : ℂ) *
              (Complex.exp ((studyTheta F s : ℂ) * I) *
                Complex.exp (-((studyTheta F θ₀ : ℂ) * I))) := by rw [hc₀_mul, mul_one]
    change (deriv γ s * starRingEnd ℂ (studyNormal F θ₀)).re = _
    rw [hprod, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.add_im]
    ring
  have hφ_int : ∀ x : ℝ, IntervalIntegrable
      (fun s ↦ -‖deriv γ s‖ * Real.sin (studyTheta F s - studyTheta F θ₀)) volume θ₀ x :=
    fun x ↦ by
    have hΘ_cont : Continuous (studyTheta F) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hΘ_has s).continuousAt
    exact ((study_deriv_gamma_continuous hFan).norm.neg.mul
      (Real.continuous_sin.comp (hΘ_cont.sub continuous_const))).intervalIntegrable θ₀ x
  have hφ_ftc : ∀ x : ℝ,
      φ x = ∫ s in θ₀..x, -‖deriv γ s‖ * Real.sin (studyTheta F s - studyTheta F θ₀) := fun x ↦ by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s) (hφ_int x)
    linarith [hsub, hφ0]
  have hcontΘ : ContinuousOn (fun s ↦ studyTheta F s - studyTheta F θ₀)
      (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) :=
    ((continuous_iff_continuousAt.mpr fun s ↦ (hΘ_has s).continuousAt).sub
      continuous_const).continuousOn
  have hval0 : studyTheta F θ₀ - studyTheta F θ₀ = 0 := sub_self _
  have hval1 : studyTheta F (θ₀ + 2 * Real.pi) - studyTheta F θ₀ = 2 * Real.pi := by
    rw [hΘ_per]; ring
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Ioo (by linarith [Real.pi_pos]) hcontΘ
    (by rw [hval0, hval1]; exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
  rcases le_or_gt t c with htc | hct
  · change φ t ≤ 0
    rw [hφ_ftc t, ← neg_neg (∫ s in θ₀..t, _), ← intervalIntegral.integral_neg]
    refine neg_nonpos.mpr (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_)
    have hs1 : 0 ≤ studyTheta F s - studyTheta F θ₀ := sub_nonneg.mpr (hΘ_strict.monotone hs.1)
    have hs2 : studyTheta F s - studyTheta F θ₀ ≤ Real.pi := by
      rw [← hc_eq]; exact sub_le_sub_right (hΘ_strict.monotone (hs.2.trans htc)) _
    have hle0 : -‖deriv γ s‖ * Real.sin (studyTheta F s - studyTheta F θ₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _))
        (Real.sin_nonneg_of_nonneg_of_le_pi hs1 hs2)
    simpa using neg_nonneg.mpr hle0
  · have hφ_end : φ (θ₀ + 2 * Real.pi) = 0 := by
      have hper : γ (θ₀ + 2 * Real.pi) = γ θ₀ := by
        dsimp [γ]; rw [exp_add_two_pi_mul_I']
      simp [φ, hper]
    have hmono : MonotoneOn φ (Set.Icc c (θ₀ + 2 * Real.pi)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c (θ₀ + 2 * Real.pi))
        (continuous_iff_continuousAt.mpr fun s ↦ (hφ_deriv s).continuousAt).continuousOn
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hφ_deriv s).deriv]
      have hs1 : Real.pi ≤ studyTheta F s - studyTheta F θ₀ := by
        rw [← hc_eq]; exact sub_le_sub_right (hΘ_strict.monotone hs.1.le) _
      have hs2 : studyTheta F s - studyTheta F θ₀ ≤ 2 * Real.pi := by
        have := hΘ_strict.monotone hs.2.le; rw [hΘ_per] at this; linarith
      have hsin_nonpos : Real.sin (studyTheta F s - studyTheta F θ₀) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith : 0 ≤ 2 * Real.pi - (studyTheta F s - studyTheta F θ₀)) (by linarith)
        rw [Real.sin_two_pi_sub] at this; linarith
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (norm_nonneg _)) hsin_nonpos
    calc φ t ≤ φ (θ₀ + 2 * Real.pi) :=
        hmono ⟨hct.le, ht.2⟩ (Set.right_mem_Icc.mpr (by linarith [hc_mem.2])) ht.2
      _ = 0 := hφ_end

private lemma isPiecewiseC1On_studyNormal_conj {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) :
    TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ starRingEnd ℂ (studyNormal F t)) (-Real.pi) Real.pi := by
  have hν_c1 : TauCeti.IsPiecewiseC1On (studyNormal F) (-Real.pi) Real.pi := by
    refine TauCeti.IsPiecewiseC1On.of_contDiffOn ?_
    have hΘ_has := studyTheta_hasDerivAt hFan hFd
    have hc_re : Continuous (fun s : ℝ ↦ (studyZfun F s).re) :=
      continuous_re.comp (studyZfun_continuous hFan hFd)
    have hΘ_cont : Continuous (studyTheta F) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hΘ_has s).continuousAt
    let d0 := deriv (fun t : ℝ ↦ F (Complex.exp ((t : ℂ) * I))) 0
    have hfun_ν : studyNormal F = fun θ : ℝ ↦
        (-I) * (d0 / ‖d0‖) * Complex.exp ((studyTheta F θ : ℂ) * I) := rfl
    have hd : Differentiable ℝ (studyNormal F) := fun θ ↦ by
      have hcexp : HasDerivAt (fun s : ℝ ↦ Complex.exp ((studyTheta F s : ℂ) * I))
          ((I * Complex.exp ((studyTheta F θ : ℂ) * I)) * ((studyZfun F θ).re : ℂ)) θ := by
        have hΘ_c : HasDerivAt (fun s : ℝ ↦ (studyTheta F s : ℂ) * I)
            ((studyZfun F θ).re * I) θ :=
          (hΘ_has θ).ofReal_comp.mul_const I
        simpa [mul_comm, mul_left_comm, mul_assoc] using hΘ_c.cexp
      rw [hfun_ν]
      exact (hcexp.const_mul ((-I) * (d0 / ‖d0‖))).differentiableAt
    have hdc : Continuous (deriv (studyNormal F)) := by
      have hfun : deriv (studyNormal F) = fun θ : ℝ ↦
          ((-I) * (d0 / ‖d0‖)) *
            (I * Complex.exp ((studyTheta F θ : ℂ) * I) * ((studyZfun F θ).re : ℂ)) := by
        ext θ
        have hΘ_c : HasDerivAt (fun s : ℝ ↦ (studyTheta F s : ℂ) * I)
            ((studyZfun F θ).re * I) θ :=
          (hΘ_has θ).ofReal_comp.mul_const I
        rw [hfun_ν]
        refine (hΘ_c.cexp.const_mul ((-I) * (d0 / ‖d0‖))).deriv.trans ?_
        ring
      rw [hfun]
      exact continuous_const.mul ((continuous_const.mul (continuous_exp_mul_I.comp hΘ_cont)).mul
        (Complex.continuous_ofReal.comp hc_re))
    exact (contDiff_one_iff_deriv.mpr ⟨hd, hdc⟩).contDiffOn
  exact ((Complex.conjCLE.contDiff.of_le le_top).contDiffOn).comp_isPiecewiseC1On
    hν_c1 (fun _ _ ↦ Set.mem_univ _)

private lemma study_normal_conj_angle {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0) :
    pathAngleVar (fun t : ℝ ↦ starRingEnd ℂ (studyNormal F t)) (-Real.pi) Real.pi =
      -2 * Real.pi := by
  have hν_ne : ∀ θ : ℝ, studyNormal F θ ≠ 0 := fun θ ↦ by
    have hne0 := study_gamma_deriv_ne_zero hFan hFd 0
    dsimp [studyNormal]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (div_ne_zero hne0 (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne0))))
      (Complex.exp_ne_zero _)
  have hνc_av : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, starRingEnd ℂ (studyNormal F t) ≠ 0 :=
    fun t _ ↦ (map_ne_zero (starRingEnd ℂ)).mpr (hν_ne t)
  rw [pathAngleVar_eq_integral (isPiecewiseC1On_studyNormal_conj hFan hFd) hνc_av]
  have hderiv_νc : ∀ t : ℝ,
      deriv (fun s ↦ starRingEnd ℂ (studyNormal F s)) t / starRingEnd ℂ (studyNormal F t) =
        -((studyZfun F t).re : ℂ) * I := fun t ↦ by
    have hΘ_has := studyTheta_hasDerivAt hFan hFd t
    let d0 := deriv (fun t : ℝ ↦ F (Complex.exp ((t : ℂ) * I))) 0
    have hfun_ν : studyNormal F = fun θ : ℝ ↦
        (-I) * (d0 / ‖d0‖) * Complex.exp ((studyTheta F θ : ℂ) * I) := rfl
    have h1 : HasDerivAt (studyNormal F)
        (studyNormal F t * (((studyZfun F t).re : ℂ) * I)) t := by
      have hΘ_c : HasDerivAt (fun s : ℝ ↦ (studyTheta F s : ℂ) * I)
          ((studyZfun F t).re * I) t :=
        hΘ_has.ofReal_comp.mul_const I
      rw [hfun_ν]
      refine (hΘ_c.cexp.const_mul ((-I) * (d0 / ‖d0‖))).congr_deriv ?_
      ring
    have h2 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h1
    have h2' : deriv (fun s ↦ starRingEnd ℂ (studyNormal F s)) t =
        starRingEnd ℂ (studyNormal F t * (((studyZfun F t).re : ℂ) * I)) := h2.deriv
    rw [h2', map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hcne : starRingEnd ℂ (studyNormal F t) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (hν_ne t)
    field_simp [hcne]
  have hint_eq : ∫ t in (-Real.pi)..Real.pi,
      (deriv (fun s ↦ starRingEnd ℂ (studyNormal F s)) t / starRingEnd ℂ (studyNormal F t)).im =
      ∫ t in (-Real.pi)..Real.pi, -(studyZfun F t).re := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hderiv_νc t, Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.I_im,
      Complex.neg_im, Complex.ofReal_im, Complex.I_re, neg_zero, zero_mul, add_zero, mul_one]
  have hper : Function.Periodic (fun t : ℝ ↦ (studyZfun F t).re) (2 * Real.pi) := fun t ↦ by
    dsimp; rw [studyZfun_periodic F t]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have hint_shift :
      ∫ t in (-Real.pi)..Real.pi, (studyZfun F t).re = studyTheta F (2 * Real.pi) := by
    dsimp [studyTheta]
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    exact hshift
  rw [hint_eq, intervalIntegral.integral_neg, hint_shift, studyTheta_two_pi hFan hFd]
  ring

private lemma study_ball_analytic {F : ℂ → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1))
    (hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0)
    (hFpos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < (1 + z * logDeriv (deriv F) z).re) :
    Set.InjOn F (Metric.ball (0 : ℂ) 1) ∧ Convex ℝ (F '' Metric.ball (0 : ℂ) 1) := by
  let γ : ℝ → ℂ := fun t ↦ F (Complex.exp ((t : ℂ) * I))
  let ν : ℝ → ℂ := studyNormal F
  let K : Set ℂ := {w : ℂ | ∀ θ : ℝ, ((w - γ θ) * starRingEnd ℂ (ν θ)).re < 0}
  have hγ_c1 : TauCeti.IsPiecewiseC1On γ (-Real.pi) Real.pi :=
    isPiecewiseC1On_comp_exp_mul_I (hFan.mono Metric.sphere_subset_closedBall) (-Real.pi) Real.pi
  have hν_ne : ∀ θ : ℝ, ν θ ≠ 0 := fun θ ↦ by
    have hne0 := study_gamma_deriv_ne_zero hFan hFd 0
    dsimp [ν, studyNormal]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (div_ne_zero hne0 (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne0))))
      (Complex.exp_ne_zero _)
  have hoff_of_K : ∀ w ∈ K, w ∉ F '' Metric.sphere (0 : ℂ) 1 := by
    rintro w hw ⟨ζ, hζ, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ζ).mp hζ
    have h := hw θ
    dsimp [γ] at h
    rw [show Complex.exp ((θ : ℂ) * I) = Complex.exp (θ * I) from rfl, hθ, sub_self, zero_mul,
      Complex.zero_re] at h
    exact lt_irrefl 0 h
  have hwind_in : ∀ w ∈ K, unitCircleWindingNumber F w = 1 := fun w hw ↦ by
    have hw_off := hoff_of_K w hw
    obtain ⟨n, hn⟩ := exists_int_unitCircleWindingNumber hγ_c1 hw_off
    let η : ℝ → ℂ := fun t ↦ (γ t - w) * starRingEnd ℂ (ν t)
    have hgw : TauCeti.IsPiecewiseC1On (fun t ↦ γ t - w) (-Real.pi) Real.pi :=
      hγ_c1.sub (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_const (c := w)))
    have hνc : TauCeti.IsPiecewiseC1On (fun t ↦ starRingEnd ℂ (ν t)) (-Real.pi) Real.pi :=
      isPiecewiseC1On_studyNormal_conj hFan hFd
    have hη_c1 : TauCeti.IsPiecewiseC1On η (-Real.pi) Real.pi := by
      have hcont : ContinuousOn η (Set.uIcc (-Real.pi) Real.pi) :=
        hgw.continuousOn.mul hνc.continuousOn
      obtain ⟨p1, hp1, hc1⟩ := hgw.exists_breakpoints
      obtain ⟨p2, hp2, hc2⟩ := hνc.exists_breakpoints
      refine TauCeti.IsPiecewiseC1On.of_breakpoints hcont (p1 ∪ p2) ?_ fun c d hcd hdisj ↦ ?_
      · rw [Finset.coe_union]; exact Set.union_subset hp1 hp2
      · rw [Finset.coe_union, Set.disjoint_union_left] at hdisj
        exact (hc1 c d hcd hdisj.1).mul (hc2 c d hcd hdisj.2)
    have hη_re_pos : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, 0 < (η t).re := fun t _ ↦ by
      dsimp [η]
      have hlt := hw t
      rw [show γ t - w = -(w - γ t) by ring, neg_mul, Complex.neg_re]; linarith
    have hη_avoid : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, η t ≠ 0 := fun t ht h0 ↦ by
      have := hη_re_pos t ht; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    have hgw_av : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, γ t - w ≠ 0 := fun t ht h0 ↦
      hη_avoid t ht (by simp [η, h0])
    have hνc_av : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, starRingEnd ℂ (ν t) ≠ 0 := fun t _ ↦
      (map_ne_zero (starRingEnd ℂ)).mpr (hν_ne t)
    have hsplit : pathAngleVar η (-Real.pi) Real.pi =
        pathAngleVar (fun t ↦ γ t - w) (-Real.pi) Real.pi +
          pathAngleVar (fun t ↦ starRingEnd ℂ (ν t)) (-Real.pi) Real.pi := by
      rw [pathAngleVar_eq_integral hη_c1 hη_avoid, pathAngleVar_eq_integral hgw hgw_av,
        pathAngleVar_eq_integral hνc hνc_av]
      have hint1 := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hgw.continuousOn hgw_av
        hgw.intervalIntegrable_deriv
      have hint2 := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hνc.continuousOn hνc_av
        hνc.intervalIntegrable_deriv
      have hint1_im : IntervalIntegrable
          (fun t ↦ (deriv (fun s ↦ γ s - w) t / (γ t - w)).im) volume (-Real.pi) Real.pi := by
        have h1 : IntervalIntegrable
            (fun t ↦ deriv (fun s ↦ γ s - w) t / (γ t - w)) volume (-Real.pi) Real.pi :=
          hint1.congr fun t _ ↦ by simp [sub_zero, inv_mul_eq_div]
        exact intervalIntegrable_iff.mpr (Complex.imCLM.integrableOn_comp h1.def')
      have hint2_im : IntervalIntegrable
          (fun t ↦ (deriv (fun s ↦ starRingEnd ℂ (ν s)) t / starRingEnd ℂ (ν t)).im)
          volume (-Real.pi) Real.pi := by
        have h2 : IntervalIntegrable
            (fun t ↦ deriv (fun s ↦ starRingEnd ℂ (ν s)) t / starRingEnd ℂ (ν t))
            volume (-Real.pi) Real.pi :=
          hint2.congr fun t _ ↦ by simp [sub_zero, inv_mul_eq_div]
        exact intervalIntegrable_iff.mpr (Complex.imCLM.integrableOn_comp h2.def')
      rw [← intervalIntegral.integral_add hint1_im hint2_im]
      obtain ⟨P1, hP1, hd1⟩ := hgw.exists_countable_differentiableAt
      obtain ⟨P2, hP2, hd2⟩ := hνc.exists_countable_differentiableAt
      have hcompl : ∀ᵐ t ∂volume, t ∉ (P1 ∪ P2 ∪ {-Real.pi, Real.pi}) := by
        rw [ae_iff]; simp only [not_not]
        exact (((hP1.union hP2).union (Set.to_countable _)).measure_zero volume)
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hcompl] with t ht hmem
      have hmin : min (-Real.pi) Real.pi = -Real.pi := min_eq_left (by linarith [Real.pi_pos])
      have hmax : max (-Real.pi) Real.pi = Real.pi := max_eq_right (by linarith [Real.pi_pos])
      have hu := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hmem)
      have hioo : t ∈ Set.Ioo (min (-Real.pi) Real.pi) (max (-Real.pi) Real.pi) := by
        rw [hmin, hmax]
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_le_of_ne h1 fun h ↦ ht (Or.inr (Or.inl h.symm)),
            lt_of_le_of_ne h2 fun h ↦ ht (Or.inr (Or.inr h))⟩
        · linarith [Real.pi_pos]
      have hda := hd1 t ⟨hioo, fun h ↦ ht (Or.inl (Or.inl h))⟩
      have hdb := hd2 t ⟨hioo, fun h ↦ ht (Or.inl (Or.inr h))⟩
      have hmul : HasDerivAt (fun s ↦ (γ s - w) * starRingEnd ℂ (ν s))
          (deriv (fun s ↦ γ s - w) t * starRingEnd ℂ (ν t) +
            (γ t - w) * deriv (fun s ↦ starRingEnd ℂ (ν s)) t) t :=
        hda.hasDerivAt.mul hdb.hasDerivAt
      have ha0 := hgw_av t (Set.uIoc_subset_uIcc hmem)
      have hb0 := hνc_av t (Set.uIoc_subset_uIcc hmem)
      have hfrac : deriv η t / η t =
          deriv (fun s ↦ γ s - w) t / (γ t - w) +
            deriv (fun s ↦ starRingEnd ℂ (ν s)) t / starRingEnd ℂ (ν t) := by
        dsimp [η]; rw [hmul.deriv]; field_simp [ha0, hb0]
      change (deriv η t / η t).im =
        (deriv (fun s ↦ γ s - w) t / (γ t - w)).im +
          (deriv (fun s ↦ starRingEnd ℂ (ν s)) t / starRingEnd ℂ (ν t)).im
      rw [hfrac, Complex.add_im]
    have hη_bound : |pathAngleVar η (-Real.pi) Real.pi| < Real.pi :=
      abs_pathAngleVar_lt_pi_of_re_mul_pos hη_c1 one_ne_zero
        (fun t ht ↦ by simpa using hη_re_pos t ht)
    have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
    have hdiff_lt : |pathAngleVar (fun t ↦ γ t - w) (-Real.pi) Real.pi - 2 * Real.pi| <
        Real.pi := by
      have hsn := study_normal_conj_angle hFan hFd
      dsimp [ν] at hsplit
      rw [show pathAngleVar (fun t ↦ γ t - w) (-Real.pi) Real.pi - 2 * Real.pi =
          pathAngleVar η (-Real.pi) Real.pi by linarith]
      exact hη_bound
    have hn_re : (unitCircleWindingNumber F w).re = (n : ℝ) := by rw [hn, Complex.intCast_re]
    rw [re_unitCircleWindingNumber_eq_pathAngleVar_div] at hn_re
    have hn_sub : |(n : ℝ) - 1| < 1 / 2 := by
      rw [← hn_re, show pathAngleVar (fun t ↦ γ t - w) (-Real.pi) Real.pi / (2 * Real.pi) - 1 =
          (pathAngleVar (fun t ↦ γ t - w) (-Real.pi) Real.pi - 2 * Real.pi) / (2 * Real.pi) by
        field_simp [hpi2.ne'], abs_div, abs_of_pos hpi2, div_lt_iff₀ hpi2]
      linarith [abs_lt.mp hdiff_lt]
    have hn_eq : n = 1 := by
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hn_sub
      have h1 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
      have h2 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
      omega
    rw [hn, hn_eq, Int.cast_one]
  have hwind_out : ∀ w, w ∉ K → w ∉ F '' Metric.sphere (0 : ℂ) 1 →
      unitCircleWindingNumber F w = 0 := fun w hwK hw_off ↦ by
    obtain ⟨n, hn⟩ := exists_int_unitCircleWindingNumber hγ_c1 hw_off
    have hwK' : ∃ θ₀ : ℝ, 0 ≤ ((w - γ θ₀) * starRingEnd ℂ (ν θ₀)).re := by
      by_contra h; push Not at h; exact hwK h
    obtain ⟨θ₀, hθ₀⟩ := hwK'
    have hre_nonneg : ∀ t ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi),
        γ t - w ≠ 0 ∧ 0 ≤ ((-starRingEnd ℂ (ν θ₀)) * (γ t - w)).re := fun t ht ↦ by
      have hne : γ t - w ≠ 0 := fun h0 ↦
        hw_off ⟨Complex.exp ((t : ℂ) * I), exp_mul_I_mem_sphere' t, sub_eq_zero.mp h0⟩
      have hineq := study_support_halfplane_ineq hFan hFd hFpos θ₀ t ht
      have hre : ((-starRingEnd ℂ (ν θ₀)) * (γ t - w)).re =
          ((w - γ θ₀) * starRingEnd ℂ (ν θ₀)).re - ((γ t - γ θ₀) * starRingEnd ℂ (ν θ₀)).re := by
        have hid : (-starRingEnd ℂ (ν θ₀)) * (γ t - w) =
            (w - γ θ₀) * starRingEnd ℂ (ν θ₀) - (γ t - γ θ₀) * starRingEnd ℂ (ν θ₀) := by ring
        rw [hid, Complex.sub_re]
      exact ⟨hne, by linarith⟩
    have hγ_c1_sh : TauCeti.IsPiecewiseC1On (fun t ↦ γ t - w) θ₀ (θ₀ + 2 * Real.pi) :=
      (isPiecewiseC1On_comp_exp_mul_I (hFan.mono Metric.sphere_subset_closedBall)
        θ₀ (θ₀ + 2 * Real.pi)).sub
        (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_const (c := w)))
    have hle_pi : |pathAngleVar (fun t ↦ γ t - w) θ₀ (θ₀ + 2 * Real.pi)| ≤ Real.pi :=
      abs_pathAngleVar_le_pi_of_re_mul_nonneg hγ_c1_sh
        (neg_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr (hν_ne θ₀)))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht; exact hre_nonneg t ht)
    have hper_ig : Function.Periodic (fun t : ℝ ↦
        (deriv (fun s ↦ γ s - w) t / (γ t - w)).im) (2 * Real.pi) := fun t ↦ by
      dsimp
      have hd1 : deriv (fun s ↦ γ s - w) (t + 2 * Real.pi) = deriv γ (t + 2 * Real.pi) := by
        simp [deriv_sub_const]
      have hd2 : deriv (fun s ↦ γ s - w) t = deriv γ t := by simp [deriv_sub_const]
      have hγ_per : γ (t + 2 * Real.pi) = γ t := by dsimp [γ]; rw [exp_add_two_pi_mul_I']
      have hdγ_per : deriv γ (t + 2 * Real.pi) = deriv γ t := by
        rw [(study_gamma_hasDerivAt hFan (t + 2 * Real.pi)).deriv,
          (study_gamma_hasDerivAt hFan t).deriv, exp_add_two_pi_mul_I']
      rw [hd1, hd2, hγ_per, hdγ_per]
    have hgw1 : TauCeti.IsPiecewiseC1On (fun t ↦ γ t - w) (-Real.pi) Real.pi :=
      hγ_c1.sub (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_const (c := w)))
    have hgw_av1 : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, γ t - w ≠ 0 := fun t _ h0 ↦
      hw_off ⟨Complex.exp ((t : ℂ) * I), exp_mul_I_mem_sphere' t, sub_eq_zero.mp h0⟩
    have hgw_av2 : ∀ t ∈ Set.uIcc θ₀ (θ₀ + 2 * Real.pi), γ t - w ≠ 0 := fun t _ h0 ↦
      hw_off ⟨Complex.exp ((t : ℂ) * I), exp_mul_I_mem_sphere' t, sub_eq_zero.mp h0⟩
    have hangle_eq : pathAngleVar (fun t ↦ γ t - w) (-Real.pi) Real.pi =
        pathAngleVar (fun t ↦ γ t - w) θ₀ (θ₀ + 2 * Real.pi) := by
      rw [pathAngleVar_eq_integral hgw1 hgw_av1, pathAngleVar_eq_integral hγ_c1_sh hgw_av2]
      have hint_per := hper_ig.intervalIntegral_add_eq (-Real.pi) θ₀
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hint_per
      exact hint_per
    have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
    have hn_le : |(n : ℝ)| ≤ 1 / 2 := by
      have hre : (n : ℝ) = (unitCircleWindingNumber F w).re := by rw [hn, Complex.intCast_re]
      rw [re_unitCircleWindingNumber_eq_pathAngleVar_div, hangle_eq] at hre
      rw [hre, abs_div, abs_of_pos hpi2, div_le_iff₀ hpi2]; linarith
    have hn0 : n = 0 := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hn_le
      have h1' : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
      have h2' : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      omega
    rw [hn, hn0, Int.cast_zero]
  have hle : ∀ w ∉ F '' Metric.sphere (0 : ℂ) 1, (unitCircleWindingNumber F w).re ≤ 1 :=
    fun w hw_off ↦ by
    by_cases hwK : w ∈ K
    · rw [hwind_in w hwK, Complex.one_re]
    · rw [hwind_out w hwK hw_off, Complex.zero_re]; norm_num
  have hnc : ¬ Set.EqOn F (fun _ ↦ F 0) (Metric.ball (0 : ℂ) 1) := fun heq ↦ by
    have hder := (heq.eventuallyEq_of_mem
      (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).deriv_eq (x := 0)
    rw [deriv_const] at hder
    exact hFd 0 (Metric.mem_closedBall_self zero_le_one) hder
  have hinj : Set.InjOn F (Metric.ball (0 : ℂ) 1) :=
    injOn_ball_of_re_unitCircleWindingNumber_le_one hFan hnc hle
  have himg_eq : F '' Metric.ball (0 : ℂ) 1 = K := by
    ext w
    constructor
    · intro hw_img
      have hdisj := disjoint_image_ball_image_sphere
        (hFan.mono Metric.ball_subset_closedBall).differentiableOn hFan.continuousOn hinj
      have hw_off : w ∉ F '' Metric.sphere (0 : ℂ) 1 := Set.disjoint_left.mp hdisj hw_img
      have hne0 := (mem_image_ball_iff_unitCircleWindingNumber_ne_zero hFan hw_off).mp hw_img
      by_contra hwK
      exact hne0 (hwind_out w hwK hw_off)
    · intro hwK
      exact (mem_image_ball_iff_unitCircleWindingNumber_ne_zero hFan (hoff_of_K w hwK)).mpr
        (by rw [hwind_in w hwK]; exact one_ne_zero)
  have hK_conv : Convex ℝ K := by
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab θ
    have hx' := hx θ
    have hy' := hy θ
    have hlin : ((a • x + b • y - γ θ) * starRingEnd ℂ (ν θ)).re =
        a * ((x - γ θ) * starRingEnd ℂ (ν θ)).re +
          b * ((y - γ θ) * starRingEnd ℂ (ν θ)).re := by
      have hid : (a • x + b • y - γ θ) * starRingEnd ℂ (ν θ) =
          (a : ℂ) * ((x - γ θ) * starRingEnd ℂ (ν θ)) +
            (b : ℂ) * ((y - γ θ) * starRingEnd ℂ (ν θ)) := by
        simp only [Complex.real_smul]
        calc ((a : ℂ) * x + (b : ℂ) * y - γ θ) * starRingEnd ℂ (ν θ)
            = ((a : ℂ) * x + (b : ℂ) * y - ((a + b : ℝ) : ℂ) * γ θ) * starRingEnd ℂ (ν θ) := by
                rw [hab, Complex.ofReal_one, one_mul]
          _ = (a : ℂ) * ((x - γ θ) * starRingEnd ℂ (ν θ)) +
                (b : ℂ) * ((y - γ θ) * starRingEnd ℂ (ν θ)) := by push_cast; ring
      rw [hid, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have ha_neg := mul_neg_of_pos_of_neg ha' hx'
      have hb_nonpos := mul_nonpos_of_nonneg_of_nonpos hb hy'.le
      linarith
  exact ⟨hinj, himg_eq ▸ hK_conv⟩

/-- **Study's convexity criterion:** if `h : ℂ → ℂ` is holomorphic on `Metric.ball (0 : ℂ) 1` with
nonvanishing derivative and `0 < (1 + z * logDeriv (deriv h) z).re` for all
`z ∈ Metric.ball (0 : ℂ) 1`, then `h` is injective on `Metric.ball (0 : ℂ) 1` and
`h '' Metric.ball (0 : ℂ) 1` is convex over `ℝ`. -/
theorem injOn_and_convex_image_of_re_one_add_mul_logDeriv_pos {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z ≠ 0)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * logDeriv (deriv h) z).re) :
    Set.InjOn h (Metric.ball (0 : ℂ) 1) ∧ Convex ℝ (h '' Metric.ball (0 : ℂ) 1) := by
  have hr_props : ∀ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 →
      let F : ℂ → ℂ := fun z ↦ h ((r : ℂ) * z)
      Set.InjOn F (Metric.ball (0 : ℂ) 1) ∧ Convex ℝ (F '' Metric.ball (0 : ℂ) 1) := by
    intro r hr F
    have hopen : IsOpen ((fun z : ℂ ↦ (r : ℂ) * z) ⁻¹' Metric.ball (0 : ℂ) 1) :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have hsub : Metric.closedBall (0 : ℂ) 1 ⊆
        (fun z : ℂ ↦ (r : ℂ) * z) ⁻¹' Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [Set.mem_preimage, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      rw [mem_closedBall_zero_iff] at hz
      nlinarith [hr.1, hr.2]
    have hFan_pre : AnalyticOnNhd ℂ F
        ((fun z : ℂ ↦ (r : ℂ) * z) ⁻¹' Metric.ball (0 : ℂ) 1) := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hopen
      have hhz : DifferentiableAt ℂ h ((r : ℂ) * z) :=
        hh.differentiableAt (isOpen_ball.mem_nhds hz)
      exact (hhz.comp z (differentiableAt_id.const_mul (r : ℂ))).differentiableWithinAt
    have hFan : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1) := hFan_pre.mono hsub
    have hF_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        deriv F z = (r : ℂ) * deriv h ((r : ℂ) * z) := fun z hz ↦ by
      have hhz : DifferentiableAt ℂ h ((r : ℂ) * z) :=
        hh.differentiableAt (isOpen_ball.mem_nhds (hsub hz))
      have hd1 : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (r : ℂ)
      exact (hhz.hasDerivAt.comp z hd1).deriv.trans (mul_comm _ _)
    have hFd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv F z ≠ 0 := fun z hz ↦ by
      rw [hF_deriv z hz]
      exact mul_ne_zero (ofReal_ne_zero.mpr hr.1.ne') (hd _ (hsub hz))
    have hFpos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        0 < (1 + z * logDeriv (deriv F) z).re := fun z hz ↦ by
      have hloc : deriv F =ᶠ[𝓝 z] fun w : ℂ ↦ (r : ℂ) * deriv h ((r : ℂ) * w) := by
        filter_upwards [hopen.mem_nhds (hsub hz)] with w hw
        have hhw : DifferentiableAt ℂ h ((r : ℂ) * w) :=
          hh.differentiableAt (isOpen_ball.mem_nhds hw)
        have hd1 : HasDerivAt (fun u : ℂ ↦ (r : ℂ) * u) (r : ℂ) w := by
          simpa using (hasDerivAt_id w).const_mul (r : ℂ)
        exact (hhw.hasDerivAt.comp w hd1).deriv.trans (mul_comm _ _)
      have hld : logDeriv (deriv F) z = (r : ℂ) * logDeriv (deriv h) ((r : ℂ) * z) := by
        rw [(logDeriv_congr_nhds hloc).eq_of_nhds,
          logDeriv_const_mul z (r : ℂ) (ofReal_ne_zero.mpr hr.1.ne')]
        have hhan : AnalyticAt ℂ h ((r : ℂ) * z) := (hh.analyticOnNhd isOpen_ball) _ (hsub hz)
        have hd_comp := logDeriv_comp hhan.deriv.differentiableAt
          (differentiableAt_id.const_mul (r : ℂ))
        have hd_lin : deriv (fun w : ℂ ↦ (r : ℂ) * w) z = (r : ℂ) := by simp
        simpa [Function.comp_def, hd_lin, mul_comm] using hd_comp
      rw [hld, show 1 + z * ((r : ℂ) * logDeriv (deriv h) ((r : ℂ) * z)) =
        1 + ((r : ℂ) * z) * logDeriv (deriv h) ((r : ℂ) * z) by ring]
      exact hpos _ (hsub hz)
    exact study_ball_analytic hFan hFd hFpos
  have hr_ball : ∀ z₁ z₂ : ℂ, z₁ ∈ Metric.ball (0 : ℂ) 1 → z₂ ∈ Metric.ball (0 : ℂ) 1 →
      ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        z₁ / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧ z₂ / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    intro z₁ z₂ hz₁ hz₂
    rw [mem_ball_zero_iff] at hz₁ hz₂
    let m : ℝ := max ‖z₁‖ ‖z₂‖
    have hm1 : ‖z₁‖ ≤ m := le_max_left _ _
    have hm2 : ‖z₂‖ ≤ m := le_max_right _ _
    have hm0 : 0 ≤ m := (norm_nonneg z₁).trans hm1
    have hm_lt : m < 1 := max_lt hz₁ hz₂
    let r : ℝ := (m + 1) / 2
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hr_pos : 0 < r := hr_ioo.1
    have h1 : z₁ / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        div_lt_one hr_pos]
      dsimp [r]; linarith
    have h2 : z₂ / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        div_lt_one hr_pos]
      dsimp [r]; linarith
    exact ⟨r, hr_ioo, h1, h2⟩
  have hinj : Set.InjOn h (Metric.ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ hheq
    obtain ⟨r, hr_ioo, h1, h2⟩ := hr_ball z₁ z₂ hz₁ hz₂
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_ioo.1.ne'
    have hdiv_eq : z₁ / (r : ℂ) = z₂ / (r : ℂ) := (hr_props r hr_ioo).1 h1 h2 (by
      dsimp; rw [mul_div_cancel₀ _ hr0, mul_div_cancel₀ _ hr0, hheq])
    simpa [hr0] using congrArg (fun w ↦ (r : ℂ) * w) hdiv_eq
  have hconv : Convex ℝ (h '' Metric.ball (0 : ℂ) 1) := by
    rw [convex_iff_add_mem]
    rintro w₁ ⟨z₁, hz₁, rfl⟩ w₂ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    obtain ⟨r, hr_ioo, h1, h2⟩ := hr_ball z₁ z₂ hz₁ hz₂
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_ioo.1.ne'
    have hw1_mem : h z₁ ∈ (fun z ↦ h ((r : ℂ) * z)) '' Metric.ball (0 : ℂ) 1 :=
      ⟨z₁ / (r : ℂ), h1, by dsimp; rw [mul_div_cancel₀ _ hr0]⟩
    have hw2_mem : h z₂ ∈ (fun z ↦ h ((r : ℂ) * z)) '' Metric.ball (0 : ℂ) 1 :=
      ⟨z₂ / (r : ℂ), h2, by dsimp; rw [mul_div_cancel₀ _ hr0]⟩
    obtain ⟨u, hu, hu_eq⟩ := (hr_props r hr_ioo).2 hw1_mem hw2_mem ha hb hab
    refine ⟨(r : ℂ) * u, ?_, hu_eq⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_ioo.1]
    rw [mem_ball_zero_iff] at hu
    nlinarith [hr_ioo.1, hr_ioo.2]
  exact ⟨hinj, hconv⟩

/-! ### Section 2: Chuaqui–Hernández convex harmonic univalence -/

/-- **Chuaqui–Hernández convex harmonic univalence theorem:** for an open set `Ω ⊆ ℂ`, if
`h g : ℂ → ℂ` are holomorphic on `Ω`, `h` is injective on `Ω` with `Convex ℝ (h '' Ω)`, and
`‖deriv g z‖ < ‖deriv h z‖` for all `z ∈ Ω`, then `z ↦ h z + starRingEnd ℂ (g z)` is injective on
`Ω`. -/
theorem injOn_add_conj_of_convex_image {Ω : Set ℂ} (hΩ : IsOpen Ω) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω) (hinj : Set.InjOn h Ω)
    (hconv : Convex ℝ (h '' Ω)) (hlt : ∀ z ∈ Ω, ‖deriv g z‖ < ‖deriv h z‖) :
    Set.InjOn (fun z ↦ h z + starRingEnd ℂ (g z)) Ω := by
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne
  let w₁ : ℂ := h z₁
  let w₂ : ℂ := h z₂
  have hw₁_ne : w₁ ≠ w₂ := fun h12 ↦ hne (hinj hz₁ hz₂ h12)
  let φ : ℂ → ℂ := Function.invFunOn h Ω
  let F : ℂ → ℂ := g ∘ φ
  have himg_open : IsOpen (h '' Ω) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hΩ hh hinj
  have hφ_diff : DifferentiableOn ℂ φ (h '' Ω) := DifferentiableOn.invFunOn hh hΩ hinj
  have hF_diff : DifferentiableOn ℂ F (h '' Ω) := by
    refine hg.comp hφ_diff fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hw
    dsimp [φ]
    rwa [hinj.leftInvOn_invFunOn hz]
  have hF_deriv_lt : ∀ w ∈ h '' Ω, ‖deriv F w‖ < 1 := by
    rintro w ⟨z, hz, rfl⟩
    have hφ_has := TauCeti.hasDerivAt_invFunOn hh hΩ hinj hz
    have hgz : DifferentiableAt ℂ g z := hg.differentiableAt (hΩ.mem_nhds hz)
    have hF_has : HasDerivAt F (deriv g z * (deriv h z)⁻¹) (h z) := by
      have hφ_eq : φ (h z) = z := hinj.leftInvOn_invFunOn hz
      exact hgz.hasDerivAt.comp_of_eq (h z) hφ_has hφ_eq.symm
    rw [hF_has.deriv, norm_mul, norm_inv]
    have hdh_pos : 0 < ‖deriv h z‖ := lt_of_le_of_lt (norm_nonneg _) (hlt z hz)
    rw [← div_eq_mul_inv, div_lt_one hdh_pos]
    exact hlt z hz
  have hF'_cont : ContinuousOn (deriv F) (h '' Ω) :=
    (hF_diff.analyticOnNhd himg_open).deriv.continuousOn
  let γ : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * w₁ + (t : ℂ) * w₂
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ h '' Ω := fun t ht ↦ by
    have hseg := hconv.segment_subset (Set.mem_image_of_mem h hz₁) (Set.mem_image_of_mem h hz₂)
    refine hseg ?_
    rw [segment_eq_image]
    refine ⟨t, ht, ?_⟩
    simp only [Complex.real_smul, γ]
    push_cast; ring
  have hγ_cont : Continuous γ := by fun_prop
  have hnorm_cont : ContinuousOn (fun t : ℝ ↦ ‖deriv F (γ t)‖) (Set.Icc (0 : ℝ) 1) :=
    continuous_norm.comp_continuousOn (hF'_cont.comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ht)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ hnorm_cont
  let k : ℝ := ‖deriv F (γ t₀)‖
  have hk_lt : k < 1 := hF_deriv_lt (γ t₀) (hγ_mem t₀ ht₀_mem)
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ F (γ s)) (deriv F (γ t) * (w₂ - w₁)) (Set.Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
    have hF_at : HasDerivAt F (deriv F (γ t)) (γ t) :=
      (hF_diff.differentiableAt (himg_open.mem_nhds (hγ_mem t ht))).hasDerivAt
    have hγ_at : HasDerivAt γ (w₂ - w₁) t := by
      have hlin : γ = fun s : ℝ ↦ w₁ + (s : ℂ) * (w₂ - w₁) := by
        ext s; dsimp [γ]; ring
      rw [hlin]
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w₂ - w₁)).const_add w₁
    exact (hF_at.comp t hγ_at).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖deriv F (γ t) * (w₂ - w₁)‖ ≤ k * ‖w₂ - w₁‖ := by
    intro t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ht₀_max (Set.Ico_subset_Icc_self ht)) (norm_nonneg _)
  have hlip := norm_image_sub_le_of_norm_deriv_le_segment_01' hψ_deriv hbound
  have hγ0 : γ 0 = w₁ := by simp [γ]
  have hγ1 : γ 1 = w₂ := by simp [γ]
  have hF0 : F (γ 0) = g z₁ := by simp [hγ0, F, φ, hinj.leftInvOn_invFunOn hz₁, w₁]
  have hF1 : F (γ 1) = g z₂ := by simp [hγ1, F, φ, hinj.leftInvOn_invFunOn hz₂, w₂]
  rw [hF0, hF1] at hlip
  have hconj_eq : starRingEnd ℂ (g z₂ - g z₁) = w₁ - w₂ := by
    rw [map_sub]
    linear_combination -heq
  have hnorm_eq : ‖g z₂ - g z₁‖ = ‖w₂ - w₁‖ := by
    calc ‖g z₂ - g z₁‖ = ‖starRingEnd ℂ (g z₂ - g z₁)‖ := (Complex.norm_conj _).symm
      _ = ‖w₁ - w₂‖ := by rw [hconj_eq]
      _ = ‖w₂ - w₁‖ := norm_sub_rev w₁ w₂
  rw [hnorm_eq] at hlip
  have hw_pos : 0 < ‖w₂ - w₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁_ne.symm)
  nlinarith

/-! ### Section 3: First nonnegative root of `2 x tan x = 1` and Riccati convexity criterion -/

private lemma seven_tenths_lt_pi_div_two : (7 / 10 : ℝ) < Real.pi / 2 := by
  linarith [Real.pi_gt_three]

private lemma two_mul_tan_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ 2 * x * Real.tan x) (Set.Ico 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have htanx_nonneg : 0 ≤ Real.tan x :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx.1 hx.2.le
  have htan_lt : Real.tan x < Real.tan y :=
    Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hx.1 hy.2 hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · have hy_pos : 0 < y := hxy
    have hty_pos : 0 < Real.tan y := Real.tan_pos_of_pos_of_lt_pi_div_two hy_pos hy.2
    simp only [mul_zero, Real.tan_zero]
    positivity
  · have hty_pos : 0 < Real.tan y :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (hx_pos.trans hxy) hy.2
    nlinarith

private lemma two_mul_tan_continuousOn :
    ContinuousOn (fun x : ℝ ↦ 2 * x * Real.tan x) (Set.Ico 0 (Real.pi / 2)) := by
  refine (continuous_const.mul continuous_id).continuousOn.mul ?_
  intro x hx
  refine (Real.continuousAt_tan.mpr ?_).continuousWithinAt
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩).ne'

private lemma two_mul_three_fifths_tan_lt_one :
    2 * (3 / 5 : ℝ) * Real.tan (3 / 5 : ℝ) < 1 := by
  have hcos_pos : 0 < Real.cos (3 / 5 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hsin_lt : Real.sin (3 / 5 : ℝ) < 3 / 5 := Real.sin_lt (by norm_num)
  have hcos_gt : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 / 2 < Real.cos (3 / 5 : ℝ) :=
    Real.one_sub_sq_div_two_lt_cos (by norm_num)
  rw [Real.tan_eq_sin_div_cos, mul_div_assoc', div_lt_one hcos_pos]
  nlinarith

private lemma one_lt_two_mul_seven_tenths_tan :
    1 < 2 * (7 / 10 : ℝ) * Real.tan (7 / 10 : ℝ) := by
  have hcos_pos : 0 < Real.cos (7 / 10 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hsin_gt : (7 / 10 : ℝ) - (7 / 10 : ℝ) ^ 3 / 6 < Real.sin (7 / 10 : ℝ) :=
    Real.sin_gt_sub_cube (by norm_num)
  have hsin_half : (7 / 20 : ℝ) - (7 / 20 : ℝ) ^ 3 / 6 < Real.sin (7 / 20 : ℝ) :=
    Real.sin_gt_sub_cube (by norm_num)
  have hsin_half_pos : 0 < (7 / 20 : ℝ) - (7 / 20 : ℝ) ^ 3 / 6 := by norm_num
  have hcos_double : Real.cos (7 / 10 : ℝ) = 1 - 2 * Real.sin (7 / 20 : ℝ) ^ 2 := by
    have := Real.cos_two_mul (7 / 20 : ℝ)
    rw [show 2 * (7 / 20 : ℝ) = 7 / 10 by norm_num, Real.cos_sq'] at this
    linarith
  have hcos_ub : Real.cos (7 / 10 : ℝ) < 1 - 2 * ((7 / 20 : ℝ) - (7 / 20 : ℝ) ^ 3 / 6) ^ 2 := by
    rw [hcos_double]
    have hsq : ((7 / 20 : ℝ) - (7 / 20 : ℝ) ^ 3 / 6) ^ 2 < Real.sin (7 / 20 : ℝ) ^ 2 := by
      nlinarith
    linarith
  rw [Real.tan_eq_sin_div_cos, mul_div_assoc', one_lt_div hcos_pos]
  nlinarith

/-- The unique nonnegative root `c ∈ [0, π / 2)` of `2 * x * Real.tan x = 1`, defined as
`sInf {x : ℝ | 0 ≤ x ∧ x < Real.pi / 2 ∧ 1 ≤ 2 * x * Real.tan x}` (`c ≈ 0.653271`, lying in
`(3 / 5, 7 / 10)`). -/
noncomputable def firstTwoXTanXRoot : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ x < Real.pi / 2 ∧ 1 ≤ 2 * x * Real.tan x}

/-- Definitional formula for `Complex.firstTwoXTanXRoot`. -/
theorem firstTwoXTanXRoot_def :
    firstTwoXTanXRoot =
      sInf {x : ℝ | 0 ≤ x ∧ x < Real.pi / 2 ∧ 1 ≤ 2 * x * Real.tan x} := by rfl

private lemma exists_root_two_mul_tan :
    ∃ c ∈ Set.Ioo (3 / 5 : ℝ) (7 / 10), 2 * c * Real.tan c = 1 := by
  have hsub : Set.Icc (3 / 5 : ℝ) (7 / 10) ⊆ Set.Ico 0 (Real.pi / 2) := fun x hx ↦
    ⟨by linarith [hx.1], hx.2.trans_lt seven_tenths_lt_pi_div_two⟩
  have hcont := two_mul_tan_continuousOn.mono hsub
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Ioo (by norm_num : (3 / 5 : ℝ) ≤ 7 / 10) hcont
    ⟨two_mul_three_fifths_tan_lt_one, one_lt_two_mul_seven_tenths_tan⟩
  exact ⟨c, hc_mem, hc_eq⟩

private lemma firstTwoXTanXRoot_spec :
    firstTwoXTanXRoot ∈ Set.Ioo (3 / 5 : ℝ) (7 / 10) ∧
      2 * firstTwoXTanXRoot * Real.tan firstTwoXTanXRoot = 1 := by
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_root_two_mul_tan
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ x < Real.pi / 2 ∧ 1 ≤ 2 * x * Real.tan x}
  have hc_in_S : c ∈ S := ⟨by linarith [hc_mem.1],
    hc_mem.2.trans seven_tenths_lt_pi_div_two, hc_eq.ge⟩
  have hc_is_inf : IsGLB S c := ⟨fun x hx ↦ by
    by_contra hxc; push Not at hxc
    have hlt := two_mul_tan_strictMonoOn ⟨hx.1, hx.2.1⟩ ⟨hc_in_S.1, hc_in_S.2.1⟩ hxc
    linarith [hlt, hx.2.2, hc_eq],
    fun b hb ↦ hb hc_in_S⟩
  have h_eq : firstTwoXTanXRoot = c := by
    rw [firstTwoXTanXRoot_def]
    exact hc_is_inf.sInf_eq
  rw [h_eq]
  exact ⟨hc_mem, hc_eq⟩

/-- `Complex.firstTwoXTanXRoot` lies strictly in `(3 / 5, 7 / 10)`. -/
theorem firstTwoXTanXRoot_mem_Ioo : firstTwoXTanXRoot ∈ Set.Ioo (3 / 5 : ℝ) (7 / 10) :=
  firstTwoXTanXRoot_spec.1

/-- `Complex.firstTwoXTanXRoot` satisfies `2 * c * Real.tan c = 1`. -/
@[simp]
theorem two_mul_firstTwoXTanXRoot_mul_tan :
    2 * firstTwoXTanXRoot * Real.tan firstTwoXTanXRoot = 1 :=
  firstTwoXTanXRoot_spec.2

/-- Uniqueness of `Complex.firstTwoXTanXRoot` on `[0, π / 2)`. -/
theorem firstTwoXTanXRoot_unique {x : ℝ} (hx : x ∈ Set.Ico 0 (Real.pi / 2))
    (heq : 2 * x * Real.tan x = 1) : x = firstTwoXTanXRoot := by
  have hc_mem : firstTwoXTanXRoot ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨by linarith [firstTwoXTanXRoot_mem_Ioo.1],
      firstTwoXTanXRoot_mem_Ioo.2.trans seven_tenths_lt_pi_div_two⟩
  rcases lt_trichotomy x firstTwoXTanXRoot with hlt | rfl | hgt
  · exfalso
    have := two_mul_tan_strictMonoOn hx hc_mem hlt
    linarith [two_mul_firstTwoXTanXRoot_mul_tan]
  · rfl
  · exfalso
    have := two_mul_tan_strictMonoOn hc_mem hx hgt
    linarith [two_mul_firstTwoXTanXRoot_mul_tan]

private lemma riccati_radial_bound {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z ≠ 0)
    (hh2 : iteratedDeriv 2 h 0 = 0)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖TauCeti.schwarzian h z‖ ≤ 2 * firstTwoXTanXRoot ^ 2)
    {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖logDeriv (deriv h) ((r : ℂ) * u)‖ ≤
      2 * firstTwoXTanXRoot * Real.tan (firstTwoXTanXRoot * r) := by
  let c : ℝ := firstTwoXTanXRoot
  have hc_pos : 0 < c := by linarith [firstTwoXTanXRoot_mem_Ioo.1]
  have hc_lt : c < Real.pi / 2 := firstTwoXTanXRoot_mem_Ioo.2.trans seven_tenths_lt_pi_div_two
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) 1) := hh.analyticOnNhd isOpen_ball
  let P : ℂ → ℂ := logDeriv (deriv h)
  have hP0 : P 0 = 0 := by
    dsimp [P]
    rw [logDeriv_apply, ← iteratedDeriv_one, ← iteratedDeriv_succ', hh2, zero_div]
  let q : ℝ → ℂ := fun t ↦ P ((t : ℂ) * u)
  have hq0 : q 0 = 0 := by simp [q, hP0]
  have hq_hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt q ((TauCeti.schwarzian h ((t : ℂ) * u) + q t ^ 2 / 2) * u) t := fun t ht ↦ by
    have htu_mem : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1, hu, mul_one]
      exact ht.2.trans_lt hr1
    have hfan := hh_an _ htu_mem
    have hne := hd _ htu_mem
    have hP_has : HasDerivAt P (TauCeti.schwarzian h ((t : ℂ) * u) + q t ^ 2 / 2)
        ((t : ℂ) * u) := by
      have hPd : DifferentiableAt ℂ P ((t : ℂ) * u) :=
        hfan.deriv.deriv.differentiableAt.div hfan.deriv.differentiableAt hne
      have hS_eq := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hfan hne
      have hdP : deriv P ((t : ℂ) * u) = TauCeti.schwarzian h ((t : ℂ) * u) + q t ^ 2 / 2 := by
        dsimp [P, q] at hS_eq ⊢
        linear_combination -hS_eq
      exact hdP ▸ hPd.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
    exact hP_has.comp t hlin
  have hq_cont : ContinuousOn q (Set.Icc (0 : ℝ) r) := fun t ht ↦
    (hq_hasDeriv t ht).continuousAt.continuousWithinAt
  have hq_norm_bound : ∀ t ∈ Set.Icc (0 : ℝ) r,
      ‖(TauCeti.schwarzian h ((t : ℂ) * u) + q t ^ 2 / 2) * u‖ ≤
        2 * c ^ 2 + ‖q t‖ ^ 2 / 2 := fun t ht ↦ by
    have htu_mem : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1, hu, mul_one]
      exact ht.2.trans_lt hr1
    rw [norm_mul, hu, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    exact add_le_add (hS _ htu_mem) le_rfl
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 / (2 * Real.exp 2) →
      ‖q r‖ ≤ 2 * c * Real.tan (c * r) + ε * Real.exp (2 * r) := fun ε hε0 hε1 ↦ by
    let ψ : ℝ → ℝ := fun t ↦ 2 * c * Real.tan (c * t) + ε * Real.exp (2 * t)
    let ψ' : ℝ → ℝ := fun t ↦ 2 * c ^ 2 * (1 + Real.tan (c * t) ^ 2) + 2 * ε * Real.exp (2 * t)
    have hψ_has : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
      have hct_ioo : c * t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos, mul_nonneg hc_pos.le ht.1],
          by nlinarith [hc_pos, hc_lt, ht.2, hr1]⟩
      have hcos_ne : Real.cos (c * t) ≠ 0 := (Real.cos_pos_of_mem_Ioo hct_ioo).ne'
      have htan : HasDerivAt (fun s : ℝ ↦ Real.tan (c * s)) (1 / Real.cos (c * t) ^ 2 * c) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_tan hcos_ne).comp t ((hasDerivAt_id' t).const_mul c)
      have hexp : HasDerivAt (fun s : ℝ ↦ ε * Real.exp (2 * s)) (ε * (Real.exp (2 * t) * 2)) t :=
        (((hasDerivAt_id' t).const_mul 2).exp.const_mul ε).congr_deriv (by ring)
      refine ((htan.const_mul (2 * c)).add hexp).congr_deriv ?_
      have hsec : 1 / Real.cos (c * t) ^ 2 = 1 + Real.tan (c * t) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_ne),
          Real.cos_sq_add_sin_sq]
      rw [hsec]; dsimp [ψ']; ring
    have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) r) := fun t ht ↦
      (hψ_has t ht).continuousAt.continuousWithinAt
    have hψ'_gt : ∀ t ∈ Set.Icc (0 : ℝ) r, 2 * c ^ 2 + ψ t ^ 2 / 2 < ψ' t := fun t ht ↦ by
      have hct_lt_c : c * t < c := by nlinarith [hc_pos, ht.2, hr1]
      have htan_lt : Real.tan (c * t) < Real.tan c :=
        Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (mul_nonneg hc_pos.le ht.1) hc_lt hct_lt_c
      have ha_lt_one : 2 * c * Real.tan (c * t) < 1 := by
        have h1 : 2 * c * Real.tan c = 1 := two_mul_firstTwoXTanXRoot_mul_tan
        nlinarith [hc_pos]
      have hb_pos : 0 < ε * Real.exp (2 * t) := mul_pos hε0 (Real.exp_pos _)
      have hb_lt_half : ε * Real.exp (2 * t) < 1 / 2 := by
        have hexp_le : Real.exp (2 * t) ≤ Real.exp 2 :=
          Real.exp_le_exp.mpr (by linarith [ht.2, hr1])
        calc ε * Real.exp (2 * t) ≤ ε * Real.exp 2 := mul_le_mul_of_nonneg_left hexp_le hε0.le
          _ < (1 / (2 * Real.exp 2)) * Real.exp 2 := mul_lt_mul_of_pos_right hε1 (Real.exp_pos 2)
          _ = 1 / 2 := by field_simp [(Real.exp_pos 2).ne']
      have hdiff : (2 * c ^ 2 * (1 + Real.tan (c * t) ^ 2) + 2 * ε * Real.exp (2 * t)) -
          (2 * c ^ 2 + (2 * c * Real.tan (c * t) + ε * Real.exp (2 * t)) ^ 2 / 2) =
          ε * Real.exp (2 * t) * (2 - 2 * c * Real.tan (c * t) - ε * Real.exp (2 * t) / 2) := by
        ring
      have hfac : 0 < 2 - 2 * c * Real.tan (c * t) - ε * Real.exp (2 * t) / 2 := by linarith
      linarith [mul_pos hb_pos hfac]
    exact image_norm_le_of_norm_deriv_right_lt_deriv_boundary' hq_cont
      (fun t ht ↦ (hq_hasDeriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [hq0, ψ, hε0.le]) hψ_cont
      (fun t ht ↦ (hψ_has t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht heq ↦ by
        have h1 := hq_norm_bound t (Set.Ico_subset_Icc_self ht)
        have h2 := hψ'_gt t (Set.Ico_subset_Icc_self ht)
        rw [heq] at h1
        linarith)
      (Set.right_mem_Icc.mpr hr0)
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * c * Real.tan (c * r) + ε * Real.exp (2 * r))
      (𝓝[>] 0) (𝓝 (2 * c * Real.tan (c * r))) := by
    have hcont : Continuous (fun ε : ℝ ↦ 2 * c * Real.tan (c * r) + ε * Real.exp (2 * r)) := by
      fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (1 / (2 * Real.exp 2)) :=
    Ioo_mem_nhdsGT (div_pos one_pos (mul_pos two_pos (Real.exp_pos 2)))
  filter_upwards [hev] with ε hε
  exact hε_bound ε hε.1 hε.2

/-- **Arbeláez–Chuaqui–Hernández–Sierra Riccati convexity criterion:** if `h : ℂ → ℂ` is
holomorphic on `Metric.ball (0 : ℂ) 1` with `deriv h z ≠ 0`, `iteratedDeriv 2 h 0 = 0`, and
`‖TauCeti.schwarzian h z‖ ≤ 2 * Complex.firstTwoXTanXRoot ^ 2` for all
`z ∈ Metric.ball (0 : ℂ) 1`, then `h` is injective on `Metric.ball (0 : ℂ) 1` and
`h '' Metric.ball (0 : ℂ) 1` is convex over `ℝ`. -/
theorem injOn_and_convex_image_of_norm_schwarzian_le {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv h z ≠ 0)
    (hh2 : iteratedDeriv 2 h 0 = 0)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖TauCeti.schwarzian h z‖ ≤ 2 * firstTwoXTanXRoot ^ 2) :
    Set.InjOn h (Metric.ball (0 : ℂ) 1) ∧ Convex ℝ (h '' Metric.ball (0 : ℂ) 1) := by
  refine injOn_and_convex_image_of_re_one_add_mul_logDeriv_pos hh hd fun z hz ↦ ?_
  have hnorm_lt_one : ‖z * logDeriv (deriv h) z‖ < 1 := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · let r : ℝ := ‖z‖
      have hr0 : 0 < r := norm_pos_iff.mpr hz0
      have hr1 : r < 1 := mem_ball_zero_iff.mp hz
      let u : ℂ := z / (r : ℂ)
      have hu : ‖u‖ = 1 := by
        dsimp [u, r]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_self hr0.ne']
      have hzu : (r : ℂ) * u = z := by
        dsimp [u]; exact mul_div_cancel₀ z (ofReal_ne_zero.mpr hr0.ne')
      have hrad := riccati_radial_bound hh hd hh2 hS hu hr0.le hr1
      rw [hzu] at hrad
      have hc_pos : 0 < firstTwoXTanXRoot := by linarith [firstTwoXTanXRoot_mem_Ioo.1]
      have hc_lt : firstTwoXTanXRoot < Real.pi / 2 :=
        firstTwoXTanXRoot_mem_Ioo.2.trans seven_tenths_lt_pi_div_two
      have hcr_lt_c : firstTwoXTanXRoot * r < firstTwoXTanXRoot := by nlinarith
      have hcr_nonneg : 0 ≤ firstTwoXTanXRoot * r := mul_nonneg hc_pos.le hr0.le
      have hmono : 2 * (firstTwoXTanXRoot * r) * Real.tan (firstTwoXTanXRoot * r) <
          2 * firstTwoXTanXRoot * Real.tan firstTwoXTanXRoot :=
        two_mul_tan_strictMonoOn ⟨hcr_nonneg, hcr_lt_c.trans hc_lt⟩ ⟨hc_pos.le, hc_lt⟩ hcr_lt_c
      rw [two_mul_firstTwoXTanXRoot_mul_tan] at hmono
      calc ‖z * logDeriv (deriv h) z‖ = r * ‖logDeriv (deriv h) z‖ := by rw [norm_mul]
        _ ≤ r * (2 * firstTwoXTanXRoot * Real.tan (firstTwoXTanXRoot * r)) :=
          mul_le_mul_of_nonneg_left hrad hr0.le
        _ = 2 * (firstTwoXTanXRoot * r) * Real.tan (firstTwoXTanXRoot * r) := by ring
        _ < 1 := hmono
  have hre_ge : 1 - ‖z * logDeriv (deriv h) z‖ ≤ (1 + z * logDeriv (deriv h) z).re := by
    have h1 : (-(z * logDeriv (deriv h) z)).re ≤ ‖-(z * logDeriv (deriv h) z)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [norm_neg, Complex.neg_re] at h1
    rw [Complex.add_re, Complex.one_re]
    linarith
  linarith

end Complex
