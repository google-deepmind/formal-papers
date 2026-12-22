module

public import PaperLib.Analysis.FunctionalSpaces.PeriodicC1
public import PaperLib.Analysis.ODE.Wronskian
public import TauCeti.Analysis.ODE.Periodic

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Periodic Green's Functions for Second-Order Linear Differential Equations

This module develops the periodic nonresonance criterion, canonical periodic Green's kernel,
solution operator `ODE.periodicSol`, integral representation, kernel extrema, and positive-cone
mapping theory for second-order linear periodic equations
`u''(t) + p(t) u'(t) + l(t) u(t) = h(t)` with continuous `ω`-periodic coefficients (`0 < ω`).

## Main declarations

- `ODE.secondOrderCompanionCLM`, `ODE.continuous_secondOrderCompanionCLM`,
  `ODE.periodic_secondOrderCompanionCLM`: first-order companion operator
  `(u, v) ↦ (v, -p(t) v - l(t) u)` on `ℝ × ℝ`.
- `ODE.IsPeriodicNonresonant`, `ODE.isPeriodicNonresonant_iff_forall_eq_zero`,
  `ODE.not_isPeriodicNonresonant_zero_zero`: Floquet nonresonance (`IsUnit (1 - Ψ(ω))`) and its
  equivalence with trivial `ω`-periodic homogeneous kernel.
- `ODE.periodicGreenLower`, `ODE.periodicGreenUpper`, `ODE.periodicGreen`,
  `ODE.periodicGreenDtLower`, `ODE.periodicGreenDtUpper`, `ODE.periodicGreenDt`,
  `ODE.periodicGreenLower_diag_eq_periodicGreenUpper`,
  `ODE.periodicGreenDtLower_sub_periodicGreenDtUpper_diag`, `ODE.continuous_periodicGreen`,
  `ODE.continuousOn_periodicGreenDtLower`, `ODE.continuousOn_periodicGreenDtUpper`: canonical
  Green's kernel, diagonal continuity, unit derivative jump, and triangle continuities.
- `ODE.periodicSol`, `ODE.contDiff_periodicSol`, `ODE.iteratedDeriv_two_periodicSol`,
  `ODE.eq_periodicSol_of_periodic`, `ODE.periodicSol_apply_eq_integral`,
  `ODE.periodicSol_derivFun_eq_integral`, `ODE.periodicSol_zero`, `ODE.periodicSol_add`,
  `ODE.periodicSol_smul`, `ODE.periodicSol_sub`, `ODE.norm_periodicSol_sub_le_of_nonresonant`,
  `ODE.norm_periodicSol_sub_le`: `PeriodicC1 ω ℝ` solution operator and Fredholm/Green integral
  representation.
- `ODE.periodicGreenMin`, `ODE.periodicGreenMax`, `ODE.periodicGreenDtMax`,
  `ODE.periodicConeSigma`, `ODE.periodicConeDelta`, `ODE.IsPositivePeriodicGreen`,
  `ODE.periodicGreenMin_pos`, `ODE.one_half_le_periodicGreenDtMax`, `ODE.periodicConeSigma_pos`,
  `ODE.periodicConeSigma_lt_one`, `ODE.periodicConeDelta_pos`,
  `ODE.periodicSol_mem_posPeriodicCone`, `ODE.norm_periodicSol_le_of_nonneg`,
  `ODE.periodicSol_apply_ge_of_nonneg`: kernel extrema and positive periodic cone invariance.

## References

* Xiaoxiao Cui, Yonghui Xia, *Second-order differential equation with indefinite and repulsive
  singularities*, arXiv:2204.03908 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace ODE

/-! ### 1. Companion Linear System and Periodic Nonresonance -/

section CompanionAndNonresonance

/-- First-order companion operator `(u, v) ↦ (v, -p t * v - l t * u)` on `ℝ × ℝ` associated to
the second-order linear equation `u'' + p(t) u' + l(t) u = h(t)`. -/
def secondOrderCompanionCLM (p l : ℝ → ℝ) (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (x.2, -p t * x.2 - l t * x.1)
      map_add' := fun x y ↦ Prod.ext rfl (by dsimp; ring)
      map_smul' := fun c x ↦ Prod.ext rfl (by dsimp; ring) }

/-- Function-level defining formula for `ODE.secondOrderCompanionCLM`. -/
theorem secondOrderCompanionCLM_def (p l : ℝ → ℝ) (t : ℝ) :
    ⇑(secondOrderCompanionCLM p l t) = fun x : ℝ × ℝ ↦ (x.2, -p t * x.2 - l t * x.1) := rfl

@[simp, grind =]
theorem secondOrderCompanionCLM_apply (p l : ℝ → ℝ) (t u v : ℝ) :
    secondOrderCompanionCLM p l t (u, v) = (v, -p t * v - l t * u) := rfl

/-- The companion operator `ODE.secondOrderCompanionCLM p l` is continuous in time whenever `p`
and `l` are continuous. -/
theorem continuous_secondOrderCompanionCLM {p l : ℝ → ℝ} (hp : Continuous p) (hl : Continuous l) :
    Continuous (secondOrderCompanionCLM p l) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hpδ⟩ := Metric.continuousAt_iff.mp hp.continuousAt (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hlδ⟩ := Metric.continuousAt_iff.mp hl.continuousAt (ε / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  have hp_lt : |p t - p t₀| < ε / 3 := hpδ (ht.trans_le (min_le_left _ _))
  have hl_lt : |l t - l t₀| < ε / 3 := hlδ (ht.trans_le (min_le_right _ _))
  have hnorm : ‖secondOrderCompanionCLM p l t - secondOrderCompanionCLM p l t₀‖ ≤
      |p t - p t₀| + |l t - l t₀| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hx1 : |x.1| ≤ ‖x‖ := le_max_left _ _
    have hx2 : |x.2| ≤ ‖x‖ := le_max_right _ _
    have hsub : (secondOrderCompanionCLM p l t - secondOrderCompanionCLM p l t₀) x =
        (0, -(p t - p t₀) * x.2 - (l t - l t₀) * x.1) := by
      rw [sub_apply, secondOrderCompanionCLM_def, secondOrderCompanionCLM_def]
      exact Prod.ext (by dsimp; ring) (by dsimp; ring)
    rw [hsub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs]
    calc |-(p t - p t₀) * x.2 - (l t - l t₀) * x.1|
        ≤ |-(p t - p t₀) * x.2| + |(l t - l t₀) * x.1| := abs_sub _ _
      _ = |p t - p t₀| * |x.2| + |l t - l t₀| * |x.1| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ |p t - p t₀| * ‖x‖ + |l t - l t₀| * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hx2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _))
      _ = (|p t - p t₀| + |l t - l t₀|) * ‖x‖ := by ring
  rw [dist_eq_norm]
  linarith

/-- Periodicity of `p` and `l` transfers to `ODE.secondOrderCompanionCLM p l`. -/
theorem periodic_secondOrderCompanionCLM {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Function.Periodic p ω) (hl : Function.Periodic l ω) :
    Function.Periodic (secondOrderCompanionCLM p l) ω := fun t ↦ by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [secondOrderCompanionCLM_def, secondOrderCompanionCLM_def]
  dsimp
  rw [hp t, hl t]

/-- Periodic nonresonance of the second-order operator `u ↦ u'' + p u' + l u` at period `ω`:
the monodromy difference `1 - Ψ(ω)` is invertible in `(ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`. -/
def IsPeriodicNonresonant (ω : ℝ) (p l : ℝ → ℝ) : Prop :=
  IsUnit (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)

/-- Defining equality for `ODE.IsPeriodicNonresonant`. -/
theorem isPeriodicNonresonant_def (ω : ℝ) (p l : ℝ → ℝ) :
    IsPeriodicNonresonant ω p l =
      IsUnit (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω) := rfl

@[grind =]
theorem isPeriodicNonresonant_iff (ω : ℝ) (p l : ℝ → ℝ) :
    IsPeriodicNonresonant ω p l ↔
      IsUnit (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω) := Iff.rfl

/-- Characterization of `ODE.IsPeriodicNonresonant ω p l` by uniqueness of the trivial `ω`-periodic
`C²` solution to the homogeneous equation `u'' + p u' + l u = 0`. -/
theorem isPeriodicNonresonant_iff_forall_eq_zero {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω) :
    IsPeriodicNonresonant ω p l ↔
      ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Function.Periodic u ω →
        (∀ t : ℝ, iteratedDeriv 2 u t + p t * deriv u t + l t * u t = 0) → u = 0 := by
  set M := secondOrderCompanionCLM p l
  have hM_cont : Continuous M := continuous_secondOrderCompanionCLM hp_cont hl_cont
  have hM_per : Function.Periodic M ω := periodic_secondOrderCompanionCLM hp_per hl_per
  constructor
  · intro hres u hu_c2 hu_per hu_ode
    rw [isPeriodicNonresonant_iff] at hres
    have hres' : IsUnit ((1 : ℝ) • (1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) - TauCeti.dysonSeriesLeft M ω) := by
      simpa only [one_smul] using hres
    obtain ⟨C, _, hC⟩ := TauCeti.exists_forall_norm_le_mul_integral_norm hM_cont hω.le hres'
    let w : ℝ → ℝ × ℝ := fun t ↦ (u t, deriv u t)
    have hdu : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp hu_c2).2.2
    have hw : ∀ t : ℝ, HasDerivAt w (M t (w t) + (0 : ℝ × ℝ)) t := fun t ↦ by
      have hd1 : HasDerivAt u (deriv u t) t :=
        (hu_c2.differentiable (by decide) t).hasDerivAt
      have hd2 : HasDerivAt (deriv u) (-p t * deriv u t - l t * u t) t := by
        have hd2' := (hdu.differentiable one_ne_zero t).hasDerivAt
        have hode := hu_ode t
        rw [iteratedDeriv_succ, iteratedDeriv_one] at hode
        exact hd2'.congr_deriv (by linarith)
      simpa only [w, M, secondOrderCompanionCLM_apply, add_zero] using hd1.prodMk hd2
    have hw_per : w ω = (1 : ℝ) • w 0 := by
      rw [one_smul]
      ext
      · simpa using hu_per 0
      · simpa using hu_per.deriv 0
    have hzero_Icc : ∀ t ∈ Icc 0 ω, u t = 0 := fun t ht ↦ by
      have hle := hC (f := 0) continuous_const hw hw_per t ht
      simp only [Pi.zero_apply, norm_zero, intervalIntegral.integral_zero, mul_zero] at hle
      have hw0 : w t = 0 := norm_le_zero_iff.mp hle
      exact congrArg Prod.fst hw0
    ext t
    obtain ⟨y, hy, hyeq⟩ := hu_per.exists_mem_Ico₀ hω t
    rw [hyeq]
    exact hzero_Icc y (Ico_subset_Icc_self hy)
  · intro hall
    let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := 1 - TauCeti.dysonSeriesLeft M ω
    have hinj : Function.Injective (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hfix : TauCeti.dysonSeriesLeft M ω x = x := by
        have hx' : x - TauCeti.dysonSeriesLeft M ω x = 0 := hx
        exact (sub_eq_zero.mp hx').symm
      let w : ℝ → ℝ × ℝ := fun t ↦ TauCeti.dysonSeriesLeft M t x
      let u : ℝ → ℝ := fun t ↦ (w t).1
      let v : ℝ → ℝ := fun t ↦ (w t).2
      have hw_deriv : ∀ t : ℝ, HasDerivAt w (M t (w t)) t :=
        TauCeti.hasDerivAt_dysonSeriesLeft_apply hM_cont x
      have hw_per : Function.Periodic w ω :=
        (TauCeti.periodic_dysonSeriesLeft_apply_iff hM_cont hM_per x).mpr hfix
      have hu_deriv : ∀ t : ℝ, HasDerivAt u (v t) t := fun t ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hw_deriv t)
      have hv_deriv : ∀ t : ℝ, HasDerivAt v (-p t * v t - l t * u t) t := fun t ↦
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hw_deriv t)).congr_deriv
          (by simp [M, w, u, v, secondOrderCompanionCLM_def])
      have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦
        (hu_deriv t).continuousAt
      have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun t ↦
        (hv_deriv t).continuousAt
      have hdu : deriv u = v := funext fun t ↦ (hu_deriv t).deriv
      have hdv : deriv v = fun t ↦ -p t * v t - l t * u t := funext fun t ↦ (hv_deriv t).deriv
      have hv_c1 : ContDiff ℝ 1 v := contDiff_one_iff_deriv.mpr
        ⟨fun t ↦ (hv_deriv t).differentiableAt, by
          rw [hdv]
          exact ((hp_cont.neg.mul hv_cont).sub (hl_cont.mul hu_cont))⟩
      have hu_c2 : ContDiff ℝ 2 u := (contDiff_succ_iff_deriv (n := 1)).mpr
        ⟨fun t ↦ (hu_deriv t).differentiableAt, by simp, by rwa [hdu]⟩
      have hu_per : Function.Periodic u ω := fun t ↦ congrArg Prod.fst (hw_per t)
      have hu_ode : ∀ t : ℝ, iteratedDeriv 2 u t + p t * deriv u t + l t * u t = 0 := fun t ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hdu, (hv_deriv t).deriv]
        ring
      have hu_zero : u = 0 := hall u hu_c2 hu_per hu_ode
      have hv_zero : ∀ t : ℝ, v t = 0 := fun t ↦ by
        rw [← (hu_deriv t).deriv, hu_zero]
        simp
      have hw0 : w 0 = 0 := Prod.ext (congrFun hu_zero 0) (hv_zero 0)
      simpa only [w, TauCeti.dysonSeriesLeft_zero, one_apply_eq_self] using hw0
    have hbij : Function.Bijective (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) hbij
    let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := e.symm.toLinearMap.toContinuousLinearMap
    refine ⟨⟨T, S, ?_, ?_⟩, rfl⟩
    · refine ContinuousLinearMap.ext fun y ↦ ?_
      exact e.apply_symm_apply y
    · refine ContinuousLinearMap.ext fun y ↦ ?_
      exact e.symm_apply_apply y

/-- The zero-coefficient operator `u ↦ u''` is periodically resonant at every period `0 < ω`,
witnessed by the nonzero constant solution `const 1`. -/
theorem not_isPeriodicNonresonant_zero_zero {ω : ℝ} (hω : 0 < ω) :
    ¬ IsPeriodicNonresonant ω 0 0 := by
  intro hres
  have hall := (isPeriodicNonresonant_iff_forall_eq_zero hω continuous_const
    (fun _ ↦ rfl) continuous_const (fun _ ↦ rfl)).mp hres
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) = 0 :=
    hall (fun _ ↦ 1) contDiff_const (fun _ ↦ rfl) fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simp
      rfl
  have h0 := congrFun h1 0
  norm_num at h0

end CompanionAndNonresonance

/-! ### 2. Canonical Periodic Green's Kernel and Regularity -/

section GreenKernel

/-- Lower triangle branch (`s ≤ t`) of the canonical `ω`-periodic Green's function for
`u'' + p u' + l u = h`. -/
def periodicGreenLower (p l : ℝ → ℝ) (ω t s : ℝ) : ℝ :=
  (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
    (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, 1)))).1

/-- Defining formula for `ODE.periodicGreenLower`. -/
theorem periodicGreenLower_def (p l : ℝ → ℝ) (ω t s : ℝ) :
    periodicGreenLower p l ω t s =
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
        (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
          (TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, 1)))).1 := rfl

/-- Upper triangle branch (`t < s`) of the canonical `ω`-periodic Green's function for
`u'' + p u' + l u = h`. -/
def periodicGreenUpper (p l : ℝ → ℝ) (ω t s : ℝ) : ℝ :=
  (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
    (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) ω s (0, 1)))).1

/-- Defining formula for `ODE.periodicGreenUpper`. -/
theorem periodicGreenUpper_def (p l : ℝ → ℝ) (ω t s : ℝ) :
    periodicGreenUpper p l ω t s =
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
        (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
          (TauCeti.linearPropagator (secondOrderCompanionCLM p l) ω s (0, 1)))).1 := rfl

/-- Canonical `ω`-periodic Green's kernel `G(t, s)` for `u'' + p u' + l u = h`. -/
def periodicGreen (ω : ℝ) (p l : ℝ → ℝ) (t s : ℝ) : ℝ :=
  if s ≤ t then periodicGreenLower p l ω t s else periodicGreenUpper p l ω t s

/-- Defining formula for `ODE.periodicGreen`. -/
theorem periodicGreen_def (ω : ℝ) (p l : ℝ → ℝ) (t s : ℝ) :
    periodicGreen ω p l t s =
      if s ≤ t then periodicGreenLower p l ω t s else periodicGreenUpper p l ω t s := rfl

@[simp, grind =]
theorem periodicGreen_of_le {ω : ℝ} {p l : ℝ → ℝ} {t s : ℝ} (h : s ≤ t) :
    periodicGreen ω p l t s = periodicGreenLower p l ω t s := by
  simp [periodicGreen_def, h]

@[simp, grind =]
theorem periodicGreen_of_lt {ω : ℝ} {p l : ℝ → ℝ} {t s : ℝ} (h : t < s) :
    periodicGreen ω p l t s = periodicGreenUpper p l ω t s := by
  simp [periodicGreen_def, not_le.mpr h]

/-- Lower triangle branch (`s ≤ t`) of the time derivative `∂_t G(t, s)` of the canonical
`ω`-periodic Green's function. -/
def periodicGreenDtLower (p l : ℝ → ℝ) (ω t s : ℝ) : ℝ :=
  (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
    (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, 1)))).2

/-- Defining formula for `ODE.periodicGreenDtLower`. -/
theorem periodicGreenDtLower_def (p l : ℝ → ℝ) (ω t s : ℝ) :
    periodicGreenDtLower p l ω t s =
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
        (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
          (TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, 1)))).2 := rfl

/-- Upper triangle branch (`t < s`) of the time derivative `∂_t G(t, s)` of the canonical
`ω`-periodic Green's function. -/
def periodicGreenDtUpper (p l : ℝ → ℝ) (ω t s : ℝ) : ℝ :=
  (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
    (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) ω s (0, 1)))).2

/-- Defining formula for `ODE.periodicGreenDtUpper`. -/
theorem periodicGreenDtUpper_def (p l : ℝ → ℝ) (ω t s : ℝ) :
    periodicGreenDtUpper p l ω t s =
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
        (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
          (TauCeti.linearPropagator (secondOrderCompanionCLM p l) ω s (0, 1)))).2 := rfl

/-- Piecewise time derivative `∂_t G(t, s)` of the canonical `ω`-periodic Green's kernel. -/
def periodicGreenDt (ω : ℝ) (p l : ℝ → ℝ) (t s : ℝ) : ℝ :=
  if s ≤ t then periodicGreenDtLower p l ω t s else periodicGreenDtUpper p l ω t s

/-- Defining formula for `ODE.periodicGreenDt`. -/
theorem periodicGreenDt_def (ω : ℝ) (p l : ℝ → ℝ) (t s : ℝ) :
    periodicGreenDt ω p l t s =
      if s ≤ t then periodicGreenDtLower p l ω t s else periodicGreenDtUpper p l ω t s := rfl

@[simp, grind =]
theorem periodicGreenDt_of_le {ω : ℝ} {p l : ℝ → ℝ} {t s : ℝ} (h : s ≤ t) :
    periodicGreenDt ω p l t s = periodicGreenDtLower p l ω t s := by
  simp [periodicGreenDt_def, h]

@[simp, grind =]
theorem periodicGreenDt_of_lt {ω : ℝ} {p l : ℝ → ℝ} {t s : ℝ} (h : t < s) :
    periodicGreenDt ω p l t s = periodicGreenDtUpper p l ω t s := by
  simp [periodicGreenDt_def, not_le.mpr h]

private lemma linearPropagator_sub_periodic_eq {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) (hres : IsPeriodicNonresonant ω p l)
    (t s : ℝ) (v : ℝ × ℝ) :
    let M := secondOrderCompanionCLM p l
    let A := Ring.inverse (1 - TauCeti.dysonSeriesLeft M ω)
    let Φ := TauCeti.linearPropagator M
    Φ t 0 (A (Φ 0 s v)) - Φ t 0 (A (Φ ω s v)) = Φ t s v := by
  intro M A Φ
  have hM : Continuous M := continuous_secondOrderCompanionCLM hp hl
  rw [isPeriodicNonresonant_iff] at hres
  rcases hres with ⟨u, hu⟩
  have hA : A = ↑u⁻¹ := by
    change Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω) = ↑u⁻¹
    rw [← hu, Ring.inverse_unit]
  have hωs : Φ ω s v = TauCeti.dysonSeriesLeft M ω (Φ 0 s v) := by
    rw [← TauCeti.linearPropagator_zero_right M ω, ← mul_apply_eq_comp,
      TauCeti.linearPropagator_mul_linearPropagator hM ω 0 s]
  have hinv : A ((1 - TauCeti.dysonSeriesLeft M ω) (Φ 0 s v)) = Φ 0 s v := by
    rw [hA, ← hu, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  calc Φ t 0 (A (Φ 0 s v)) - Φ t 0 (A (Φ ω s v))
      = Φ t 0 (A (Φ 0 s v - TauCeti.dysonSeriesLeft M ω (Φ 0 s v))) := by
        rw [← map_sub, ← map_sub, hωs]
    _ = Φ t 0 (A ((1 - TauCeti.dysonSeriesLeft M ω) (Φ 0 s v))) := by
        simp only [sub_apply, one_apply_eq_self]
    _ = Φ t 0 (Φ 0 s v) := by rw [hinv]
    _ = Φ t s v := by
        rw [← mul_apply_eq_comp, TauCeti.linearPropagator_mul_linearPropagator hM t 0 s]

/-- Diagonal continuity of the Green's kernel branches:
`periodicGreenLower p l ω t t = periodicGreenUpper p l ω t t` under nonresonance. -/
theorem periodicGreenLower_diag_eq_periodicGreenUpper {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) (hres : IsPeriodicNonresonant ω p l) (t : ℝ) :
    periodicGreenLower p l ω t t = periodicGreenUpper p l ω t t := by
  have hM : Continuous (secondOrderCompanionCLM p l) := continuous_secondOrderCompanionCLM hp hl
  have hvec := congrArg Prod.fst (linearPropagator_sub_periodic_eq hp hl hres t t (0, 1))
  rw [TauCeti.linearPropagator_self hM t, one_apply_eq_self] at hvec
  exact sub_eq_zero.mp (by simpa only [periodicGreenLower_def, periodicGreenUpper_def,
    Prod.fst_sub] using hvec)

/-- Unit jump condition across the diagonal `t = s` for the time derivative of the Green's kernel:
`periodicGreenDtLower p l ω t t - periodicGreenDtUpper p l ω t t = 1`. -/
theorem periodicGreenDtLower_sub_periodicGreenDtUpper_diag {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) (hres : IsPeriodicNonresonant ω p l) (t : ℝ) :
    periodicGreenDtLower p l ω t t - periodicGreenDtUpper p l ω t t = 1 := by
  have hM : Continuous (secondOrderCompanionCLM p l) := continuous_secondOrderCompanionCLM hp hl
  have hvec := congrArg Prod.snd (linearPropagator_sub_periodic_eq hp hl hres t t (0, 1))
  rw [TauCeti.linearPropagator_self hM t, one_apply_eq_self] at hvec
  simpa only [periodicGreenDtLower_def, periodicGreenDtUpper_def, Prod.snd_sub] using hvec

private lemma continuous_linearPropagator_zero_left_clm {M : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hM : Continuous M) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (c : ℝ) :
    Continuous fun q : ℝ × ℝ ↦
      TauCeti.linearPropagator M q.1 0 (A (TauCeti.linearPropagator M c q.2 (0, 1))) := by
  have hΦ := TauCeti.continuous_linearPropagator hM
  have hleft : Continuous fun q : ℝ × ℝ ↦ TauCeti.linearPropagator M q.1 0 :=
    hΦ.comp (continuous_fst.prodMk continuous_const)
  have hright : Continuous fun q : ℝ × ℝ ↦ A (TauCeti.linearPropagator M c q.2 (0, 1)) :=
    A.continuous.comp
      ((hΦ.comp (continuous_const.prodMk continuous_snd)).clm_apply continuous_const)
  exact hleft.clm_apply hright

/-- Joint continuity of the lower Green's kernel branch on `ℝ × ℝ`. -/
theorem continuous_periodicGreenLower {p l : ℝ → ℝ} (hp : Continuous p) (hl : Continuous l)
    (ω : ℝ) : Continuous fun q : ℝ × ℝ ↦ periodicGreenLower p l ω q.1 q.2 :=
  continuous_fst.comp (continuous_linearPropagator_zero_left_clm
    (continuous_secondOrderCompanionCLM hp hl) _ 0)

/-- Joint continuity of the upper Green's kernel branch on `ℝ × ℝ`. -/
theorem continuous_periodicGreenUpper {p l : ℝ → ℝ} (hp : Continuous p) (hl : Continuous l)
    (ω : ℝ) : Continuous fun q : ℝ × ℝ ↦ periodicGreenUpper p l ω q.1 q.2 :=
  continuous_fst.comp (continuous_linearPropagator_zero_left_clm
    (continuous_secondOrderCompanionCLM hp hl) _ ω)

/-- Joint continuity of the lower `∂_t G` branch on `ℝ × ℝ`. -/
theorem continuous_periodicGreenDtLower {p l : ℝ → ℝ} (hp : Continuous p) (hl : Continuous l)
    (ω : ℝ) : Continuous fun q : ℝ × ℝ ↦ periodicGreenDtLower p l ω q.1 q.2 :=
  continuous_snd.comp (continuous_linearPropagator_zero_left_clm
    (continuous_secondOrderCompanionCLM hp hl) _ 0)

/-- Joint continuity of the upper `∂_t G` branch on `ℝ × ℝ`. -/
theorem continuous_periodicGreenDtUpper {p l : ℝ → ℝ} (hp : Continuous p) (hl : Continuous l)
    (ω : ℝ) : Continuous fun q : ℝ × ℝ ↦ periodicGreenDtUpper p l ω q.1 q.2 :=
  continuous_snd.comp (continuous_linearPropagator_zero_left_clm
    (continuous_secondOrderCompanionCLM hp hl) _ ω)

/-- Joint continuity of the canonical `ω`-periodic Green's kernel `G(t, s)` on `ℝ × ℝ` under
periodic nonresonance. -/
theorem continuous_periodicGreen {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) (hres : IsPeriodicNonresonant ω p l) :
    Continuous fun q : ℝ × ℝ ↦ periodicGreen ω p l q.1 q.2 := by
  simp_rw [periodicGreen_def]
  exact Continuous.if_le (continuous_periodicGreenLower hp hl ω)
    (continuous_periodicGreenUpper hp hl ω) continuous_snd continuous_fst
    fun q hq ↦ by rw [hq, periodicGreenLower_diag_eq_periodicGreenUpper hp hl hres q.1]

/-- Continuity of `periodicGreenDtLower` on the lower closed triangle `{q : ℝ × ℝ | q.2 ≤ q.1}`. -/
theorem continuousOn_periodicGreenDtLower {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) :
    ContinuousOn (fun q : ℝ × ℝ ↦ periodicGreenDtLower p l ω q.1 q.2)
      {q : ℝ × ℝ | q.2 ≤ q.1} :=
  (continuous_periodicGreenDtLower hp hl ω).continuousOn

/-- Continuity of `periodicGreenDtUpper` on the upper closed triangle `{q : ℝ × ℝ | q.1 ≤ q.2}`. -/
theorem continuousOn_periodicGreenDtUpper {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) :
    ContinuousOn (fun q : ℝ × ℝ ↦ periodicGreenDtUpper p l ω q.1 q.2)
      {q : ℝ × ℝ | q.1 ≤ q.2} :=
  (continuous_periodicGreenDtUpper hp hl ω).continuousOn

end GreenKernel

/-! ### 3. Periodic Solution Operator and Green Integral Representation -/

section PeriodicSolutionOperator

private lemma periodicSolVec_periodic {ω : ℝ} {p l h : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l) :
    Function.Periodic
      (fun τ : ℝ ↦
        TauCeti.linearPropagator (secondOrderCompanionCLM p l) τ 0
          (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
            (TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω
              (∫ s in (0 : ℝ)..ω,
                TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, h s)))) +
          ∫ s in (0 : ℝ)..τ,
            TauCeti.linearPropagator (secondOrderCompanionCLM p l) τ s (0, h s)) ω := by
  set M := secondOrderCompanionCLM p l
  have hM_cont : Continuous M := continuous_secondOrderCompanionCLM hp_cont hl_cont
  have hM_per : Function.Periodic M ω := periodic_secondOrderCompanionCLM hp_per hl_per
  have hw := TauCeti.hasDerivAt_linearPropagator_apply_add_integral hM_cont
    ((continuous_const (y := (0 : ℝ))).prodMk hh_cont) 0
    (Ring.inverse (1 - TauCeti.dysonSeriesLeft M ω)
      (TauCeti.dysonSeriesLeft M ω (∫ s in (0 : ℝ)..ω, TauCeti.linearPropagator M 0 s (0, h s))))
  have hiff := (TauCeti.forall_add_eq_apply_iff_apply_eq_apply (d := ω)
    (Q := (1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) hM_cont (fun t x ↦ by simp [hM_per t])
    (f := fun s ↦ (0, h s)) (fun t ↦ by simp [hh_per t]) hw).2
  have hper : ∀ t : ℝ, _ = (1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) _ := hiff ?_
  · intro t
    simpa only [one_apply_eq_self] using hper t
  · set A := Ring.inverse (1 - TauCeti.dysonSeriesLeft M ω)
    set I := ∫ s in (0 : ℝ)..ω, TauCeti.linearPropagator M 0 s (0, h s)
    set w₀ := A (TauCeti.dysonSeriesLeft M ω I)
    have hint : IntervalIntegrable (fun s ↦ TauCeti.linearPropagator M 0 s (0, h s)) volume 0 ω :=
      (((TauCeti.continuous_linearPropagator hM_cont).comp
        (continuous_const.prodMk continuous_id)).clm_apply
        ((continuous_const (y := (0 : ℝ))).prodMk hh_cont)).intervalIntegrable 0 ω
    have hω_int : (∫ s in (0 : ℝ)..ω, TauCeti.linearPropagator M ω s (0, h s)) =
        TauCeti.dysonSeriesLeft M ω I := by
      have hfun : (fun s ↦ TauCeti.linearPropagator M ω s (0, h s)) =
          fun s ↦ TauCeti.dysonSeriesLeft M ω (TauCeti.linearPropagator M 0 s (0, h s)) := by
        ext s
        · rw [← TauCeti.linearPropagator_zero_right M ω, ← mul_apply_eq_comp,
            TauCeti.linearPropagator_mul_linearPropagator hM_cont ω 0 s]
        · rw [← TauCeti.linearPropagator_zero_right M ω, ← mul_apply_eq_comp,
            TauCeti.linearPropagator_mul_linearPropagator hM_cont ω 0 s]
      rw [hfun]
      exact (TauCeti.dysonSeriesLeft M ω).intervalIntegral_comp_comm hint
    rw [isPeriodicNonresonant_iff] at hres
    rcases hres with ⟨u, hu⟩
    have hA : A = ↑u⁻¹ := by
      change Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω) = ↑u⁻¹
      rw [← hu, Ring.inverse_unit]
    have hsub : w₀ - TauCeti.dysonSeriesLeft M ω w₀ = TauCeti.dysonSeriesLeft M ω I := by
      change (1 - TauCeti.dysonSeriesLeft M ω) w₀ = TauCeti.dysonSeriesLeft M ω I
      have hu' : (↑u : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = 1 - TauCeti.dysonSeriesLeft M ω := hu
      rw [← hu', show w₀ = (↑u⁻¹ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (TauCeti.dysonSeriesLeft M ω I) from by
        rw [← hA], ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    rw [TauCeti.linearPropagator_self hM_cont 0, one_apply_eq_self,
      intervalIntegral.integral_same, add_zero, one_apply_eq_self,
      TauCeti.linearPropagator_zero_right, hω_int]
    change TauCeti.dysonSeriesLeft M ω w₀ + TauCeti.dysonSeriesLeft M ω I = w₀
    rw [← hsub]
    abel

/-- Canonical `ω`-periodic `C¹` solution operator `h ↦ u` for the forced second-order equation
`u'' + p u' + l u = h` under periodic nonresonance (`0 < ω`). Defaults to `0` outside its domain
hypotheses. -/
def periodicSol (ω : ℝ) (p l h : ℝ → ℝ) : FunctionalSpaces.PeriodicC1 ω ℝ := by
  classical
  exact if cond : 0 < ω ∧ Continuous p ∧ Function.Periodic p ω ∧
      Continuous l ∧ Function.Periodic l ω ∧
      Continuous h ∧ Function.Periodic h ω ∧ IsPeriodicNonresonant ω p l then
    let M := secondOrderCompanionCLM p l
    let A := Ring.inverse (1 - TauCeti.dysonSeriesLeft M ω)
    let w₀ := A (TauCeti.dysonSeriesLeft M ω
      (∫ s in (0 : ℝ)..ω, TauCeti.linearPropagator M 0 s (0, h s)))
    let w : ℝ → ℝ × ℝ := fun t ↦
      TauCeti.linearPropagator M t 0 w₀ +
        ∫ s in (0 : ℝ)..t, TauCeti.linearPropagator M t s (0, h s)
    FunctionalSpaces.PeriodicC1.ofPeriodicDeriv (f := fun s ↦ (w s).1) (f' := fun s ↦ (w s).2)
      (by
        refine continuous_iff_continuousAt.mpr fun t ↦ ?_
        have hw := TauCeti.hasDerivAt_linearPropagator_apply_add_integral
          (continuous_secondOrderCompanionCLM cond.2.1 cond.2.2.2.1)
          ((continuous_const (y := (0 : ℝ))).prodMk cond.2.2.2.2.2.1) 0 w₀ t
        exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hw).continuousAt)
      (by
        refine continuous_iff_continuousAt.mpr fun t ↦ ?_
        have hw := TauCeti.hasDerivAt_linearPropagator_apply_add_integral
          (continuous_secondOrderCompanionCLM cond.2.1 cond.2.2.2.1)
          ((continuous_const (y := (0 : ℝ))).prodMk cond.2.2.2.2.2.1) 0 w₀ t
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hw).continuousAt)
      (fun t ↦ by
        exact congrArg Prod.fst (periodicSolVec_periodic cond.2.1 cond.2.2.1 cond.2.2.2.1
          cond.2.2.2.2.1 cond.2.2.2.2.2.1 cond.2.2.2.2.2.2.1 cond.2.2.2.2.2.2.2 t))
      cond.1.ne'
      (fun t ↦ by
        have hw := TauCeti.hasDerivAt_linearPropagator_apply_add_integral
          (continuous_secondOrderCompanionCLM cond.2.1 cond.2.2.2.1)
          ((continuous_const (y := (0 : ℝ))).prodMk cond.2.2.2.2.2.1) 0 w₀ t
        refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hw).congr_deriv ?_
        change (secondOrderCompanionCLM p l t (w t) + (0, h t)).1 = (w t).2
        rw [Prod.fst_add, secondOrderCompanionCLM_def]
        exact add_zero _)
  else 0

private lemma periodicSol_apply_vec {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l) (t : ℝ) :
    periodicSol ω p l h t =
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
        (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
          (TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω
            (∫ s in (0 : ℝ)..ω,
              TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, h s)))) +
        ∫ s in (0 : ℝ)..t,
          TauCeti.linearPropagator (secondOrderCompanionCLM p l) t s (0, h s)).1 := by
  classical
  dsimp only [periodicSol]
  split_ifs with hcond
  · rfl
  · exact absurd ⟨hω, hp_cont, hp_per, hl_cont, hl_per, hh_cont, hh_per, hres⟩ hcond

private lemma periodicSol_derivFun_vec {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l) (t : ℝ) :
    (periodicSol ω p l h).derivFun t =
      (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
        (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
          (TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω
            (∫ s in (0 : ℝ)..ω,
              TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, h s)))) +
        ∫ s in (0 : ℝ)..t,
          TauCeti.linearPropagator (secondOrderCompanionCLM p l) t s (0, h s)).2 := by
  classical
  dsimp only [periodicSol]
  split_ifs with hcond
  · rfl
  · exact absurd ⟨hω, hp_cont, hp_per, hl_cont, hl_per, hh_cont, hh_per, hres⟩ hcond

/-- First-order derivative relation for `(ODE.periodicSol ω p l h).derivFun` at `t : ℝ`. -/
theorem periodicSol_hasDerivAt_derivFun {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l) (t : ℝ) :
    HasDerivAt (periodicSol ω p l h).derivFun
      (-p t * (periodicSol ω p l h).derivFun t - l t * (periodicSol ω p l h) t + h t) t := by
  set w₀ := Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
    (TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω
      (∫ s in (0 : ℝ)..ω,
        TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, h s)))
  set w : ℝ → ℝ × ℝ := fun s ↦
    TauCeti.linearPropagator (secondOrderCompanionCLM p l) s 0 w₀ +
      ∫ r in (0 : ℝ)..s, TauCeti.linearPropagator (secondOrderCompanionCLM p l) s r (0, h r)
  have hw := TauCeti.hasDerivAt_linearPropagator_apply_add_integral
    (continuous_secondOrderCompanionCLM hp_cont hl_cont)
    ((continuous_const (y := (0 : ℝ))).prodMk hh_cont) 0 w₀ t
  have hsnd : HasDerivAt (fun s ↦ (w s).2) (-p t * (w t).2 - l t * (w t).1 + h t) t := by
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hw).congr_deriv ?_
    change (secondOrderCompanionCLM p l t (w t) + (0, h t)).2 = -p t * (w t).2 - l t * (w t).1 + h t
    rw [Prod.snd_add, secondOrderCompanionCLM_def]
  rw [show ⇑(periodicSol ω p l h).derivFun = fun s ↦ (w s).2 from
      funext (periodicSol_derivFun_vec hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres),
    periodicSol_apply_vec hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres t]
  exact hsnd

/-- `C²` regularity of `ODE.periodicSol ω p l h` under continuous `ω`-periodic coefficients and
periodic nonresonance. -/
theorem contDiff_periodicSol {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l) :
    ContDiff ℝ 2 (periodicSol ω p l h : ℝ → ℝ) := by
  let u := periodicSol ω p l h
  have hd : ∀ t : ℝ, HasDerivAt u.derivFun (-p t * u.derivFun t - l t * u t + h t) t :=
    periodicSol_hasDerivAt_derivFun hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres
  have hdu : deriv (u : ℝ → ℝ) = u.derivFun := funext fun t ↦ u.deriv_eq t
  have hdv : deriv u.derivFun = fun t ↦ -p t * u.derivFun t - l t * u t + h t :=
    funext fun t ↦ (hd t).deriv
  have hc1 : ContDiff ℝ 1 u.derivFun := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hd t).differentiableAt, by
      rw [hdv]
      exact ((hp_cont.neg.mul u.continuous_derivFun).sub
        (hl_cont.mul u.continuous)).add hh_cont⟩
  exact (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun t ↦ (u.hasDerivAt t).differentiableAt, by simp, by rwa [hdu]⟩

/-- Second-order ODE identity satisfied pointwise by `ODE.periodicSol ω p l h`. -/
theorem iteratedDeriv_two_periodicSol {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l) (t : ℝ) :
    iteratedDeriv 2 (periodicSol ω p l h) t + p t * deriv (periodicSol ω p l h) t +
      l t * (periodicSol ω p l h) t = h t := by
  have hd := periodicSol_hasDerivAt_derivFun hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres t
  have hdu : deriv (periodicSol ω p l h : ℝ → ℝ) = (periodicSol ω p l h).derivFun :=
    funext fun s ↦ (periodicSol ω p l h).deriv_eq s
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdu, hd.deriv]
  ring

/-- Uniqueness of `ω`-periodic `C²` solutions: every `ω`-periodic `C²` solution `u` of
`u'' + p u' + l u = h` equals `ODE.periodicSol ω p l h`. -/
theorem eq_periodicSol_of_periodic {ω : ℝ} {p l h u : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l)
    (hu_c2 : ContDiff ℝ 2 u) (hu_per : Function.Periodic u ω)
    (hu_ode : ∀ t : ℝ, iteratedDeriv 2 u t + p t * deriv u t + l t * u t = h t) :
    u = periodicSol ω p l h := by
  let v := periodicSol ω p l h
  have hv_c2 := contDiff_periodicSol hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres
  have hd_c2 : ContDiff ℝ 2 (fun t ↦ u t - v t) := hu_c2.sub hv_c2
  have hd_per : Function.Periodic (fun t ↦ u t - v t) ω := hu_per.sub v.periodic
  have hdu1 : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp hu_c2).2.2
  have hdv1 : ContDiff ℝ 1 (deriv (v : ℝ → ℝ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hv_c2).2.2
  have hd_ode : ∀ t : ℝ, iteratedDeriv 2 (fun s ↦ u s - v s) t +
      p t * deriv (fun s ↦ u s - v s) t + l t * (u t - v t) = 0 := fun t ↦ by
    have h1 : deriv (fun s ↦ u s - v s) = fun s ↦ deriv u s - deriv (v : ℝ → ℝ) s :=
      funext fun s ↦ deriv_sub (hu_c2.differentiable (by decide) s)
        (hv_c2.differentiable (by decide) s)
    have h2 : deriv (deriv (fun s ↦ u s - v s)) t =
        deriv (deriv u) t - deriv (deriv (v : ℝ → ℝ)) t := by
      rw [h1]
      exact deriv_sub (hdu1.differentiable one_ne_zero t) (hdv1.differentiable one_ne_zero t)
    have h1t := congrFun h1 t
    have hv_ode := iteratedDeriv_two_periodicSol hω hp_cont hp_per hl_cont hl_per
      hh_cont hh_per hres t
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hv_ode ⊢
    have hu_t := hu_ode t
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hu_t
    rw [h2, h1t]
    linarith
  have hdiff := (isPeriodicNonresonant_iff_forall_eq_zero hω hp_cont hp_per hl_cont hl_per).mp hres
    (fun t ↦ u t - v t) hd_c2 hd_per hd_ode
  ext t
  exact sub_eq_zero.mp (congrFun hdiff t)

private lemma periodicGreenVec_intervalIntegrable {ω : ℝ} {p l h : ℝ → ℝ}
    (hp_cont : Continuous p) (hl_cont : Continuous l) (hh_cont : Continuous h)
    {t : ℝ} (ht : t ∈ Icc 0 ω) :
    IntervalIntegrable
      (fun s ↦ if s ≤ t then
        TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
          (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
            (TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, h s)))
      else
        TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
          (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
            (TauCeti.linearPropagator (secondOrderCompanionCLM p l) ω s (0, h s))))
      volume 0 ω := by
  set M := secondOrderCompanionCLM p l
  set A := Ring.inverse (1 - TauCeti.dysonSeriesLeft M ω)
  set Φ := TauCeti.linearPropagator M
  have hM := continuous_secondOrderCompanionCLM hp_cont hl_cont
  have hΦ := TauCeti.continuous_linearPropagator hM
  have hlow : Continuous fun s : ℝ ↦ Φ t 0 (A (Φ 0 s (0, h s))) :=
    continuous_const.clm_apply (A.continuous.comp
      ((hΦ.comp (continuous_const.prodMk continuous_id)).clm_apply
        ((continuous_const (y := (0 : ℝ))).prodMk hh_cont)))
  have hup : Continuous fun s : ℝ ↦ Φ t 0 (A (Φ ω s (0, h s))) :=
    continuous_const.clm_apply (A.continuous.comp
      ((hΦ.comp (continuous_const.prodMk continuous_id)).clm_apply
        ((continuous_const (y := (0 : ℝ))).prodMk hh_cont)))
  let G : ℝ → ℝ × ℝ := fun s ↦
    if s ≤ t then Φ t 0 (A (Φ 0 s (0, h s))) else Φ t 0 (A (Φ ω s (0, h s)))
  have h1 : IntervalIntegrable G volume 0 t :=
    (hlow.intervalIntegrable 0 t).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      (Filter.Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; simp [G, hs.2]))
  have h2 : IntervalIntegrable G volume t ω :=
    (hup.intervalIntegrable t ω).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      (Filter.Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.2] at hs; simp [G, not_le.mpr hs.1]))
  exact h1.trans h2

private lemma periodicSolVec_eq_integral {ω : ℝ} {p l h : ℝ → ℝ}
    (hp_cont : Continuous p) (hl_cont : Continuous l) (hh_cont : Continuous h)
    (hres : IsPeriodicNonresonant ω p l) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
        (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
          (TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω
            (∫ s in (0 : ℝ)..ω,
              TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, h s)))) +
        ∫ s in (0 : ℝ)..t,
          TauCeti.linearPropagator (secondOrderCompanionCLM p l) t s (0, h s) =
      ∫ s in (0 : ℝ)..ω,
        if s ≤ t then
          TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
            (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
              (TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s (0, h s)))
        else
          TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
            (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
              (TauCeti.linearPropagator (secondOrderCompanionCLM p l) ω s (0, h s))) := by
  set M := secondOrderCompanionCLM p l
  set A := Ring.inverse (1 - TauCeti.dysonSeriesLeft M ω)
  set Φ := TauCeti.linearPropagator M
  have hM : Continuous M := continuous_secondOrderCompanionCLM hp_cont hl_cont
  have hΦ := TauCeti.continuous_linearPropagator hM
  have hf_base : Continuous fun s : ℝ ↦ Φ 0 s (0, h s) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).clm_apply
      ((continuous_const (y := (0 : ℝ))).prodMk hh_cont)
  have hf_up : Continuous fun s : ℝ ↦ Φ t 0 (A (Φ ω s (0, h s))) :=
    continuous_const.clm_apply (A.continuous.comp
      ((hΦ.comp (continuous_const.prodMk continuous_id)).clm_apply
        ((continuous_const (y := (0 : ℝ))).prodMk hh_cont)))
  have hf_low : Continuous fun s : ℝ ↦ Φ t 0 (A (Φ 0 s (0, h s))) :=
    continuous_const.clm_apply (A.continuous.comp hf_base)
  have hf_mid : Continuous fun s : ℝ ↦ Φ t s (0, h s) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).clm_apply
      ((continuous_const (y := (0 : ℝ))).prodMk hh_cont)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (Φ t 0).comp (A.comp (TauCeti.dysonSeriesLeft M ω))
  have hL_int : Φ t 0 (A (TauCeti.dysonSeriesLeft M ω (∫ s in (0 : ℝ)..ω, Φ 0 s (0, h s)))) =
      ∫ s in (0 : ℝ)..ω, Φ t 0 (A (Φ ω s (0, h s))) := by
    have h1 : L (∫ s in (0 : ℝ)..ω, Φ 0 s (0, h s)) = ∫ s in (0 : ℝ)..ω, L (Φ 0 s (0, h s)) :=
      (L.intervalIntegral_comp_comm (hf_base.intervalIntegrable 0 ω)).symm
    refine h1.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    simp only [L, ContinuousLinearMap.comp_apply]
    congr 2
    rw [← TauCeti.linearPropagator_zero_right M ω, ← mul_apply_eq_comp,
      TauCeti.linearPropagator_mul_linearPropagator hM ω 0 s]
  have hsplit : (∫ s in (0 : ℝ)..ω, Φ t 0 (A (Φ ω s (0, h s)))) =
      (∫ s in (0 : ℝ)..t, Φ t 0 (A (Φ ω s (0, h s)))) +
        ∫ s in t..ω, Φ t 0 (A (Φ ω s (0, h s))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_up.intervalIntegrable 0 t) (hf_up.intervalIntegrable t ω)).symm
  have hcomb : (∫ s in (0 : ℝ)..t, Φ t 0 (A (Φ ω s (0, h s)))) +
      (∫ s in (0 : ℝ)..t, Φ t s (0, h s)) =
      ∫ s in (0 : ℝ)..t, Φ t 0 (A (Φ 0 s (0, h s))) := by
    rw [← intervalIntegral.integral_add
      (hf_up.intervalIntegrable 0 t) (hf_mid.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hdiff := linearPropagator_sub_periodic_eq hp_cont hl_cont hres t s (0, h s)
    calc Φ t 0 (A (Φ ω s (0, h s))) + Φ t s (0, h s)
        = Φ t 0 (A (Φ ω s (0, h s))) +
            (Φ t 0 (A (Φ 0 s (0, h s))) - Φ t 0 (A (Φ ω s (0, h s)))) := by rw [hdiff]
      _ = Φ t 0 (A (Φ 0 s (0, h s))) := by abel
  let G : ℝ → ℝ × ℝ := fun s ↦
    if s ≤ t then Φ t 0 (A (Φ 0 s (0, h s))) else Φ t 0 (A (Φ ω s (0, h s)))
  have hG_low : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) t → G s = Φ t 0 (A (Φ 0 s (0, h s))) :=
    Filter.Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      simp [G, hs.2]
  have hG_up : ∀ᵐ s ∂volume, s ∈ Ι t ω → G s = Φ t 0 (A (Φ ω s (0, h s))) :=
    Filter.Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht.2] at hs
      simp [G, not_le.mpr hs.1]
  have hG_int_low : IntervalIntegrable G volume 0 t :=
    (hf_low.intervalIntegrable 0 t).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      (hG_low.mono fun s hs hmem ↦ (hs hmem).symm))
  have hG_int_up : IntervalIntegrable G volume t ω :=
    (hf_up.intervalIntegrable t ω).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
      (hG_up.mono fun s hs hmem ↦ (hs hmem).symm))
  have hI0t : (∫ s in (0 : ℝ)..t, Φ t 0 (A (Φ 0 s (0, h s)))) = ∫ s in (0 : ℝ)..t, G s :=
    intervalIntegral.integral_congr_ae (hG_low.mono fun s hs hmem ↦ (hs hmem).symm)
  have hItω : (∫ s in t..ω, Φ t 0 (A (Φ ω s (0, h s)))) = ∫ s in t..ω, G s :=
    intervalIntegral.integral_congr_ae (hG_up.mono fun s hs hmem ↦ (hs hmem).symm)
  rw [hL_int, hsplit]
  calc ((∫ s in (0 : ℝ)..t, Φ t 0 (A (Φ ω s (0, h s)))) +
          ∫ s in t..ω, Φ t 0 (A (Φ ω s (0, h s)))) + ∫ s in (0 : ℝ)..t, Φ t s (0, h s)
      = ((∫ s in (0 : ℝ)..t, Φ t 0 (A (Φ ω s (0, h s)))) + ∫ s in (0 : ℝ)..t, Φ t s (0, h s)) +
          ∫ s in t..ω, Φ t 0 (A (Φ ω s (0, h s))) := by abel
    _ = (∫ s in (0 : ℝ)..t, G s) + ∫ s in t..ω, G s := by rw [hcomb, hI0t, hItω]
    _ = ∫ s in (0 : ℝ)..ω, G s :=
        intervalIntegral.integral_add_adjacent_intervals hG_int_low hG_int_up

/-- Green integral representation of `ODE.periodicSol ω p l h t` on `[0, ω]`. -/
theorem periodicSol_apply_eq_integral {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    periodicSol ω p l h t = ∫ s in (0 : ℝ)..ω, periodicGreen ω p l t s * h s := by
  rw [periodicSol_apply_vec hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres t,
    periodicSolVec_eq_integral hp_cont hl_cont hh_cont hres ht]
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm
    (periodicGreenVec_intervalIntegrable hp_cont hl_cont hh_cont ht)
  refine hfst.symm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
  have h0hs : ((0 : ℝ), h s) = h s • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp) (by simp)
  rw [h0hs]
  split_ifs with hst
  · change (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
      (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
        (TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s
          (h s • ((0 : ℝ), (1 : ℝ)))))).1 = _
    simp only [map_smul, Prod.smul_fst, smul_eq_mul, periodicGreen_of_le hst,
      periodicGreenLower_def]
    ring
  · change (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
      (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
        (TauCeti.linearPropagator (secondOrderCompanionCLM p l) ω s
          (h s • ((0 : ℝ), (1 : ℝ)))))).1 = _
    simp only [map_smul, Prod.smul_fst, smul_eq_mul, periodicGreen_of_lt (lt_of_not_ge hst),
      periodicGreenUpper_def]
    ring

/-- Green derivative integral representation of `(ODE.periodicSol ω p l h).derivFun t` on
`[0, ω]`. -/
theorem periodicSol_derivFun_eq_integral {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l) {t : ℝ} (ht : t ∈ Icc 0 ω) :
    (periodicSol ω p l h).derivFun t = ∫ s in (0 : ℝ)..ω, periodicGreenDt ω p l t s * h s := by
  rw [periodicSol_derivFun_vec hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres t,
    periodicSolVec_eq_integral hp_cont hl_cont hh_cont hres ht]
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm
    (periodicGreenVec_intervalIntegrable hp_cont hl_cont hh_cont ht)
  refine hsnd.symm.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
  have h0hs : ((0 : ℝ), h s) = h s • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp) (by simp)
  rw [h0hs]
  split_ifs with hst
  · change (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
      (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
        (TauCeti.linearPropagator (secondOrderCompanionCLM p l) 0 s
          (h s • ((0 : ℝ), (1 : ℝ)))))).2 = _
    simp only [map_smul, Prod.smul_snd, smul_eq_mul, periodicGreenDt_of_le hst,
      periodicGreenDtLower_def]
    ring
  · change (TauCeti.linearPropagator (secondOrderCompanionCLM p l) t 0
      (Ring.inverse (1 - TauCeti.dysonSeriesLeft (secondOrderCompanionCLM p l) ω)
        (TauCeti.linearPropagator (secondOrderCompanionCLM p l) ω s
          (h s • ((0 : ℝ), (1 : ℝ)))))).2 = _
    simp only [map_smul, Prod.smul_snd, smul_eq_mul, periodicGreenDt_of_lt (lt_of_not_ge hst),
      periodicGreenDtUpper_def]
    ring

/-- The periodic solution of the zero forcing term vanishes. -/
theorem periodicSol_zero {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hres : IsPeriodicNonresonant ω p l) :
    periodicSol ω p l 0 = 0 := by
  have h0fun : (⇑(0 : FunctionalSpaces.PeriodicC1 ω ℝ) : ℝ → ℝ) = 0 := funext fun s ↦ rfl
  have heq := eq_periodicSol_of_periodic hω hp_cont hp_per hl_cont hl_per continuous_const
    (fun _ ↦ rfl) hres (u := (0 : FunctionalSpaces.PeriodicC1 ω ℝ))
    (by rw [h0fun]; exact contDiff_const) (0 : FunctionalSpaces.PeriodicC1 ω ℝ).periodic fun t ↦ by
      rw [h0fun, iteratedDeriv_succ, iteratedDeriv_one]
      simp
      rfl
  exact FunctionalSpaces.PeriodicC1.ext fun t ↦ (congrFun heq t).symm

/-- Additivity of `ODE.periodicSol ω p l` in the forcing term. -/
theorem periodicSol_add {ω : ℝ} {p l h₁ h₂ : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh₁_cont : Continuous h₁) (hh₁_per : Function.Periodic h₁ ω)
    (hh₂_cont : Continuous h₂) (hh₂_per : Function.Periodic h₂ ω)
    (hres : IsPeriodicNonresonant ω p l) :
    periodicSol ω p l (h₁ + h₂) = periodicSol ω p l h₁ + periodicSol ω p l h₂ := by
  let u₁ := periodicSol ω p l h₁
  let u₂ := periodicSol ω p l h₂
  have hc₁ := contDiff_periodicSol hω hp_cont hp_per hl_cont hl_per hh₁_cont hh₁_per hres
  have hc₂ := contDiff_periodicSol hω hp_cont hp_per hl_cont hl_per hh₂_cont hh₂_per hres
  have hdu₁ : ContDiff ℝ 1 (deriv (u₁ : ℝ → ℝ)) := ((contDiff_succ_iff_deriv (n := 1)).mp hc₁).2.2
  have hdu₂ : ContDiff ℝ 1 (deriv (u₂ : ℝ → ℝ)) := ((contDiff_succ_iff_deriv (n := 1)).mp hc₂).2.2
  have heq := eq_periodicSol_of_periodic hω hp_cont hp_per hl_cont hl_per
    (hh₁_cont.add hh₂_cont) (hh₁_per.add hh₂_per) hres
    (u := (u₁ + u₂ : FunctionalSpaces.PeriodicC1 ω ℝ)) (hc₁.add hc₂) (u₁ + u₂).periodic fun t ↦ by
      have h1 : deriv (u₁ + u₂ : FunctionalSpaces.PeriodicC1 ω ℝ) =
          fun s ↦ deriv (u₁ : ℝ → ℝ) s + deriv (u₂ : ℝ → ℝ) s := funext fun s ↦
        deriv_add (hc₁.differentiable (by decide) s) (hc₂.differentiable (by decide) s)
      have h2 : deriv (deriv (u₁ + u₂ : FunctionalSpaces.PeriodicC1 ω ℝ)) t =
          deriv (deriv (u₁ : ℝ → ℝ)) t + deriv (deriv (u₂ : ℝ → ℝ)) t := by
        rw [h1]
        exact deriv_add (hdu₁.differentiable one_ne_zero t) (hdu₂.differentiable one_ne_zero t)
      have hode₁ := iteratedDeriv_two_periodicSol hω hp_cont hp_per hl_cont hl_per
        hh₁_cont hh₁_per hres t
      have hode₂ := iteratedDeriv_two_periodicSol hω hp_cont hp_per hl_cont hl_per
        hh₂_cont hh₂_per hres t
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hode₁ hode₂ ⊢
      rw [h2, congrFun h1 t, FunctionalSpaces.PeriodicC1.add_apply, Pi.add_apply]
      linarith
  exact FunctionalSpaces.PeriodicC1.ext fun t ↦ (congrFun heq t).symm

/-- Scalar homogeneity of `ODE.periodicSol ω p l` in the forcing term. -/
theorem periodicSol_smul {ω c : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hres : IsPeriodicNonresonant ω p l) :
    periodicSol ω p l (c • h) = c • periodicSol ω p l h := by
  let u := periodicSol ω p l h
  have hc := contDiff_periodicSol hω hp_cont hp_per hl_cont hl_per hh_cont hh_per hres
  have hdu : ContDiff ℝ 1 (deriv (u : ℝ → ℝ)) := ((contDiff_succ_iff_deriv (n := 1)).mp hc).2.2
  have hcoe : (⇑(c • u) : ℝ → ℝ) = fun s ↦ c * u s :=
    funext fun s ↦ FunctionalSpaces.PeriodicC1.smul_apply u c s
  have heq := eq_periodicSol_of_periodic hω hp_cont hp_per hl_cont hl_per
    (hh_cont.const_smul c) (fun t ↦ by simp only [Pi.smul_apply, smul_eq_mul, hh_per t]) hres
    (u := (c • u : FunctionalSpaces.PeriodicC1 ω ℝ)) (hc.const_smul c) (c • u).periodic fun t ↦ by
      have h1 : deriv (c • u : FunctionalSpaces.PeriodicC1 ω ℝ) =
          fun s ↦ c * deriv (u : ℝ → ℝ) s := funext fun s ↦ by
        rw [hcoe]
        exact deriv_const_mul c (hc.differentiable (by decide) s)
      have h2 : deriv (deriv (c • u : FunctionalSpaces.PeriodicC1 ω ℝ)) t =
          c * deriv (deriv (u : ℝ → ℝ)) t := by
        rw [h1]
        exact deriv_const_mul c (hdu.differentiable one_ne_zero t)
      have hode := iteratedDeriv_two_periodicSol hω hp_cont hp_per hl_cont hl_per
        hh_cont hh_per hres t
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hode ⊢
      rw [h2, congrFun h1 t, hcoe, Pi.smul_apply, smul_eq_mul]
      have hode' : c * (deriv (deriv (u : ℝ → ℝ)) t + p t * deriv (u : ℝ → ℝ) t + l t * u t) =
          c * h t := by
        have hode_t : deriv (deriv (u : ℝ → ℝ)) t + p t * deriv (u : ℝ → ℝ) t + l t * u t = h t :=
          hode
        rw [hode_t]
      linarith
  exact FunctionalSpaces.PeriodicC1.ext fun t ↦ (congrFun heq t).symm

/-- Subtractivity of `ODE.periodicSol ω p l` in the forcing term. -/
theorem periodicSol_sub {ω : ℝ} {p l h₁ h₂ : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh₁_cont : Continuous h₁) (hh₁_per : Function.Periodic h₁ ω)
    (hh₂_cont : Continuous h₂) (hh₂_per : Function.Periodic h₂ ω)
    (hres : IsPeriodicNonresonant ω p l) :
    periodicSol ω p l (h₁ - h₂) = periodicSol ω p l h₁ - periodicSol ω p l h₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ h₂,
    periodicSol_add hω hp_cont hp_per hl_cont hl_per hh₁_cont hh₁_per
      (hh₂_cont.const_smul (-1))
      (fun t ↦ by simp only [Pi.smul_apply, smul_eq_mul, hh₂_per t]) hres,
    periodicSol_smul hω hp_cont hp_per hl_cont hl_per hh₂_cont hh₂_per hres,
    neg_one_smul, ← sub_eq_add_neg]

end PeriodicSolutionOperator

/-! ### 4. Green's Kernel Extrema, Positivity, and Cone Mapping -/

section ExtremaAndCone

/-- Minimum value of the canonical periodic Green's kernel `periodicGreen ω p l` on
`[0, ω] × [0, ω]`. -/
def periodicGreenMin (ω : ℝ) (p l : ℝ → ℝ) : ℝ :=
  sInf ((fun q : ℝ × ℝ ↦ periodicGreen ω p l q.1 q.2) '' (Icc 0 ω ×ˢ Icc 0 ω))

/-- Defining formula for `ODE.periodicGreenMin`. -/
theorem periodicGreenMin_def (ω : ℝ) (p l : ℝ → ℝ) :
    periodicGreenMin ω p l =
      sInf ((fun q : ℝ × ℝ ↦ periodicGreen ω p l q.1 q.2) '' (Icc 0 ω ×ˢ Icc 0 ω)) := rfl

/-- Maximum value of the canonical periodic Green's kernel `periodicGreen ω p l` on
`[0, ω] × [0, ω]`. -/
def periodicGreenMax (ω : ℝ) (p l : ℝ → ℝ) : ℝ :=
  sSup ((fun q : ℝ × ℝ ↦ periodicGreen ω p l q.1 q.2) '' (Icc 0 ω ×ˢ Icc 0 ω))

/-- Defining formula for `ODE.periodicGreenMax`. -/
theorem periodicGreenMax_def (ω : ℝ) (p l : ℝ → ℝ) :
    periodicGreenMax ω p l =
      sSup ((fun q : ℝ × ℝ ↦ periodicGreen ω p l q.1 q.2) '' (Icc 0 ω ×ˢ Icc 0 ω)) := rfl

/-- Supremum of `|∂_t G(t, s)|` across the lower and upper closed triangles of `[0, ω] × [0, ω]`. -/
def periodicGreenDtMax (ω : ℝ) (p l : ℝ → ℝ) : ℝ :=
  max
    (sSup ((fun q : ℝ × ℝ ↦ |periodicGreenDtLower p l ω q.1 q.2|) ''
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ ω}))
    (sSup ((fun q : ℝ × ℝ ↦ |periodicGreenDtUpper p l ω q.1 q.2|) ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ω}))

/-- Defining formula for `ODE.periodicGreenDtMax`. -/
theorem periodicGreenDtMax_def (ω : ℝ) (p l : ℝ → ℝ) :
    periodicGreenDtMax ω p l =
      max
        (sSup ((fun q : ℝ × ℝ ↦ |periodicGreenDtLower p l ω q.1 q.2|) ''
          {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ ω}))
        (sSup ((fun q : ℝ × ℝ ↦ |periodicGreenDtUpper p l ω q.1 q.2|) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ω})) := rfl

/-- Cone Harnack constant `σ = m / (M + D)` associated to `periodicGreen ω p l`. -/
def periodicConeSigma (ω : ℝ) (p l : ℝ → ℝ) : ℝ :=
  periodicGreenMin ω p l / (periodicGreenMax ω p l + periodicGreenDtMax ω p l)

/-- Defining formula for `ODE.periodicConeSigma`. -/
theorem periodicConeSigma_def (ω : ℝ) (p l : ℝ → ℝ) :
    periodicConeSigma ω p l =
      periodicGreenMin ω p l / (periodicGreenMax ω p l + periodicGreenDtMax ω p l) := rfl

/-- Cone derivative-domination constant `δ = D / m` associated to `periodicGreen ω p l`. -/
def periodicConeDelta (ω : ℝ) (p l : ℝ → ℝ) : ℝ :=
  periodicGreenDtMax ω p l / periodicGreenMin ω p l

/-- Defining formula for `ODE.periodicConeDelta`. -/
theorem periodicConeDelta_def (ω : ℝ) (p l : ℝ → ℝ) :
    periodicConeDelta ω p l = periodicGreenDtMax ω p l / periodicGreenMin ω p l := rfl

/-- Positivity of the canonical `ω`-periodic Green's kernel on `[0, ω] × [0, ω]` together with
periodic nonresonance. -/
def IsPositivePeriodicGreen (ω : ℝ) (p l : ℝ → ℝ) : Prop :=
  IsPeriodicNonresonant ω p l ∧ ∀ t ∈ Icc 0 ω, ∀ s ∈ Icc 0 ω, 0 < periodicGreen ω p l t s

/-- Defining formula for `ODE.IsPositivePeriodicGreen`. -/
theorem isPositivePeriodicGreen_def (ω : ℝ) (p l : ℝ → ℝ) :
    IsPositivePeriodicGreen ω p l =
      (IsPeriodicNonresonant ω p l ∧
        ∀ t ∈ Icc 0 ω, ∀ s ∈ Icc 0 ω, 0 < periodicGreen ω p l t s) := rfl

@[grind =]
theorem isPositivePeriodicGreen_iff (ω : ℝ) (p l : ℝ → ℝ) :
    IsPositivePeriodicGreen ω p l ↔
      IsPeriodicNonresonant ω p l ∧
        ∀ t ∈ Icc 0 ω, ∀ s ∈ Icc 0 ω, 0 < periodicGreen ω p l t s := Iff.rfl

private lemma isCompact_periodicGreen_image {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) (hres : IsPeriodicNonresonant ω p l) :
    IsCompact ((fun q : ℝ × ℝ ↦ periodicGreen ω p l q.1 q.2) '' (Icc 0 ω ×ˢ Icc 0 ω)) :=
  (isCompact_Icc.prod isCompact_Icc).image (continuous_periodicGreen hp hl hres)

private lemma isCompact_lowerTri_dt_image {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) :
    IsCompact ((fun q : ℝ × ℝ ↦ |periodicGreenDtLower p l ω q.1 q.2|) ''
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ ω}) := by
  have hsub : {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ ω} ⊆ Icc 0 ω ×ˢ Icc 0 ω :=
    fun q hq ↦ ⟨⟨hq.1.trans hq.2.1, hq.2.2⟩, ⟨hq.1, hq.2.1.trans hq.2.2⟩⟩
  have hclosed : IsClosed {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ ω} :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  exact ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub).image
    (continuous_abs.comp (continuous_periodicGreenDtLower hp hl ω))

private lemma isCompact_upperTri_dt_image {ω : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) :
    IsCompact ((fun q : ℝ × ℝ ↦ |periodicGreenDtUpper p l ω q.1 q.2|) ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ω}) := by
  have hsub : {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ω} ⊆ Icc 0 ω ×ˢ Icc 0 ω :=
    fun q hq ↦ ⟨⟨hq.1, hq.2.1.trans hq.2.2⟩, ⟨hq.1.trans hq.2.1, hq.2.2⟩⟩
  have hclosed : IsClosed {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ ω} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  exact ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub).image
    (continuous_abs.comp (continuous_periodicGreenDtUpper hp hl ω))

/-- Lower bound `periodicGreenMin ω p l ≤ periodicGreen ω p l t s` on `[0, ω] × [0, ω]`. -/
theorem periodicGreenMin_le_periodicGreen {ω t s : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) (hres : IsPeriodicNonresonant ω p l)
    (ht : t ∈ Icc 0 ω) (hs : s ∈ Icc 0 ω) :
    periodicGreenMin ω p l ≤ periodicGreen ω p l t s :=
  csInf_le (isCompact_periodicGreen_image hp hl hres).bddBelow ⟨(t, s), ⟨ht, hs⟩, rfl⟩

/-- Upper bound `periodicGreen ω p l t s ≤ periodicGreenMax ω p l` on `[0, ω] × [0, ω]`. -/
theorem periodicGreen_le_periodicGreenMax {ω t s : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) (hres : IsPeriodicNonresonant ω p l)
    (ht : t ∈ Icc 0 ω) (hs : s ∈ Icc 0 ω) :
    periodicGreen ω p l t s ≤ periodicGreenMax ω p l :=
  le_csSup (isCompact_periodicGreen_image hp hl hres).bddAbove ⟨(t, s), ⟨ht, hs⟩, rfl⟩

/-- Kernel extremum ordering `periodicGreenMin ω p l ≤ periodicGreenMax ω p l` for `0 ≤ ω`. -/
theorem periodicGreenMin_le_periodicGreenMax {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 ≤ ω) (hp : Continuous p) (hl : Continuous l) (hres : IsPeriodicNonresonant ω p l) :
    periodicGreenMin ω p l ≤ periodicGreenMax ω p l :=
  (periodicGreenMin_le_periodicGreen hp hl hres ⟨le_rfl, hω⟩ ⟨le_rfl, hω⟩).trans
    (periodicGreen_le_periodicGreenMax hp hl hres ⟨le_rfl, hω⟩ ⟨le_rfl, hω⟩)

/-- Strict positivity of `ODE.periodicGreenMin ω p l` under `ODE.IsPositivePeriodicGreen`. -/
theorem periodicGreenMin_pos {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 ≤ ω) (hp : Continuous p) (hl : Continuous l) (hpos : IsPositivePeriodicGreen ω p l) :
    0 < periodicGreenMin ω p l := by
  have hne : ((fun q : ℝ × ℝ ↦ periodicGreen ω p l q.1 q.2) '' (Icc 0 ω ×ˢ Icc 0 ω)).Nonempty :=
    ⟨periodicGreen ω p l 0 0, (0, 0), ⟨⟨le_rfl, hω⟩, ⟨le_rfl, hω⟩⟩, rfl⟩
  obtain ⟨q, hq, hmin⟩ := (isCompact_periodicGreen_image hp hl hpos.1).sInf_mem hne
  rw [← periodicGreenMin_def] at hmin
  exact hmin ▸ hpos.2 q.1 hq.1 q.2 hq.2

/-- Upper bound `|periodicGreenDt ω p l t s| ≤ periodicGreenDtMax ω p l` on `[0, ω] × [0, ω]`. -/
theorem abs_periodicGreenDt_le {ω t s : ℝ} {p l : ℝ → ℝ}
    (hp : Continuous p) (hl : Continuous l) (ht : t ∈ Icc 0 ω) (hs : s ∈ Icc 0 ω) :
    |periodicGreenDt ω p l t s| ≤ periodicGreenDtMax ω p l := by
  rcases le_or_gt s t with hst | hts
  · rw [periodicGreenDt_of_le hst]
    exact (le_csSup (isCompact_lowerTri_dt_image hp hl).bddAbove
      ⟨(t, s), ⟨hs.1, hst, ht.2⟩, rfl⟩).trans (le_max_left _ _)
  · rw [periodicGreenDt_of_lt hts]
    exact (le_csSup (isCompact_upperTri_dt_image hp hl).bddAbove
      ⟨(t, s), ⟨ht.1, hts.le, hs.2⟩, rfl⟩).trans (le_max_right _ _)

/-- Lower bound `1 / 2 ≤ periodicGreenDtMax ω p l` forced by the unit jump of `∂_t G` at
`(0, 0)`. -/
theorem one_half_le_periodicGreenDtMax {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 ≤ ω) (hp : Continuous p) (hl : Continuous l) (hres : IsPeriodicNonresonant ω p l) :
    (1 : ℝ) / 2 ≤ periodicGreenDtMax ω p l := by
  have hlow : |periodicGreenDtLower p l ω 0 0| ≤ periodicGreenDtMax ω p l :=
    (le_csSup (isCompact_lowerTri_dt_image hp hl).bddAbove
      ⟨(0, 0), ⟨le_rfl, le_rfl, hω⟩, rfl⟩).trans (le_max_left _ _)
  have hup : |periodicGreenDtUpper p l ω 0 0| ≤ periodicGreenDtMax ω p l :=
    (le_csSup (isCompact_upperTri_dt_image hp hl).bddAbove
      ⟨(0, 0), ⟨le_rfl, le_rfl, hω⟩, rfl⟩).trans (le_max_right _ _)
  have hjump := periodicGreenDtLower_sub_periodicGreenDtUpper_diag hp hl hres 0
  have htri : (1 : ℝ) ≤ |periodicGreenDtLower p l ω 0 0| + |periodicGreenDtUpper p l ω 0 0| := by
    calc (1 : ℝ) = |periodicGreenDtLower p l ω 0 0 - periodicGreenDtUpper p l ω 0 0| := by
          rw [hjump, abs_one]
      _ ≤ |periodicGreenDtLower p l ω 0 0| + |periodicGreenDtUpper p l ω 0 0| := abs_sub _ _
  linarith

/-- Strict positivity of `ODE.periodicConeSigma ω p l`. -/
theorem periodicConeSigma_pos {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 ≤ ω) (hp : Continuous p) (hl : Continuous l) (hpos : IsPositivePeriodicGreen ω p l) :
    0 < periodicConeSigma ω p l := by
  have hm := periodicGreenMin_pos hω hp hl hpos
  have hmM := periodicGreenMin_le_periodicGreenMax hω hp hl hpos.1
  have hD := one_half_le_periodicGreenDtMax hω hp hl hpos.1
  exact div_pos hm (by linarith)

/-- Strict upper bound `ODE.periodicConeSigma ω p l < 1`. -/
theorem periodicConeSigma_lt_one {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 ≤ ω) (hp : Continuous p) (hl : Continuous l) (hpos : IsPositivePeriodicGreen ω p l) :
    periodicConeSigma ω p l < 1 := by
  have hm := periodicGreenMin_pos hω hp hl hpos
  have hmM := periodicGreenMin_le_periodicGreenMax hω hp hl hpos.1
  have hD := one_half_le_periodicGreenDtMax hω hp hl hpos.1
  rw [periodicConeSigma_def, div_lt_one (by linarith)]
  linarith

/-- Strict positivity of `ODE.periodicConeDelta ω p l`. -/
theorem periodicConeDelta_pos {ω : ℝ} {p l : ℝ → ℝ}
    (hω : 0 ≤ ω) (hp : Continuous p) (hl : Continuous l) (hpos : IsPositivePeriodicGreen ω p l) :
    0 < periodicConeDelta ω p l := by
  have hm := periodicGreenMin_pos hω hp hl hpos
  have hD := one_half_le_periodicGreenDtMax hω hp hl hpos.1
  exact div_pos (by linarith) hm

private lemma norm_derivFun_periodicSol_le_of_bound {ω M₀ : ℝ} {p l g : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hg_cont : Continuous g) (hg_per : Function.Periodic g ω)
    (hres : IsPeriodicNonresonant ω p l) (hM₀ : 0 ≤ M₀)
    (hg_bound : ∀ t : ℝ, |g t| ≤ M₀) :
    ‖(periodicSol ω p l g).derivFun‖ ≤ periodicGreenDtMax ω p l * ω * M₀ := by
  have hD_nn : 0 ≤ periodicGreenDtMax ω p l := by
    linarith [one_half_le_periodicGreenDtMax hω.le hp_cont hl_cont hres]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t ↦ ?_
  obtain ⟨y, hy, hyeq⟩ := (periodicSol ω p l g).periodic_derivFun.exists_mem_Ico₀ hω t
  have hy' : y ∈ Icc 0 ω := Ico_subset_Icc_self hy
  change |(periodicSol ω p l g).derivFun t| ≤ _
  rw [hyeq, periodicSol_derivFun_eq_integral hω hp_cont hp_per hl_cont hl_per
    hg_cont hg_per hres hy', ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ periodicGreenDtMax ω p l * M₀)
    hω.le (Filter.Eventually.of_forall fun s hs ↦ ?_) intervalIntegrable_const).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_periodicGreenDt_le hp_cont hl_cont hy' ⟨hs.1.le, hs.2⟩)
      (hg_bound s) (abs_nonneg _) hD_nn
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring

/-- Pointwise lower bound `periodicGreenMin ω p l * ∫₀^ω h ≤ periodicSol ω p l h t` for
nonnegative `ω`-periodic forcing `h` under `ODE.IsPositivePeriodicGreen`. -/
theorem periodicSol_apply_ge_of_nonneg {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hpos : IsPositivePeriodicGreen ω p l)
    (hh_nn : ∀ t ∈ Icc 0 ω, 0 ≤ h t) (t : ℝ) :
    periodicGreenMin ω p l * ∫ s in (0 : ℝ)..ω, h s ≤ periodicSol ω p l h t := by
  obtain ⟨y, hy, hyeq⟩ := (periodicSol ω p l h).periodic.exists_mem_Ico₀ hω t
  have hy' : y ∈ Icc 0 ω := Ico_subset_Icc_self hy
  rw [hyeq, periodicSol_apply_eq_integral hω hp_cont hp_per hl_cont hl_per
    hh_cont hh_per hpos.1 hy', ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hω.le
    ((continuous_const.mul hh_cont).intervalIntegrable 0 ω)
    ((((continuous_periodicGreen hp_cont hl_cont hpos.1).comp
      (continuous_const.prodMk continuous_id)).mul hh_cont).intervalIntegrable 0 ω)
    fun s hs ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (periodicGreenMin_le_periodicGreen hp_cont hl_cont hpos.1 hy' hs) (hh_nn s hs)

private lemma norm_derivFun_periodicSol_le_integral_of_nonneg {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hpos : IsPositivePeriodicGreen ω p l)
    (hh_nn : ∀ t ∈ Icc 0 ω, 0 ≤ h t) :
    ‖(periodicSol ω p l h).derivFun‖ ≤ periodicGreenDtMax ω p l * ∫ s in (0 : ℝ)..ω, h s := by
  have hD_nn : 0 ≤ periodicGreenDtMax ω p l := by
    linarith [one_half_le_periodicGreenDtMax hω.le hp_cont hl_cont hpos.1]
  have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, h s :=
    intervalIntegral.integral_nonneg hω.le fun s hs ↦ hh_nn s hs
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hD_nn hI_nn)).2 fun t ↦ ?_
  obtain ⟨y, hy, hyeq⟩ := (periodicSol ω p l h).periodic_derivFun.exists_mem_Ico₀ hω t
  have hy' : y ∈ Icc 0 ω := Ico_subset_Icc_self hy
  change |(periodicSol ω p l h).derivFun t| ≤ _
  rw [hyeq, periodicSol_derivFun_eq_integral hω hp_cont hp_per hl_cont hl_per
    hh_cont hh_per hpos.1 hy', ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun s ↦ periodicGreenDtMax ω p l * h s) hω.le
    (Filter.Eventually.of_forall fun s hs ↦ ?_)
    ((continuous_const.mul hh_cont).intervalIntegrable 0 ω)).trans_eq ?_
  · have hs' : s ∈ Icc 0 ω := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn s hs')]
    exact mul_le_mul_of_nonneg_right (abs_periodicGreenDt_le hp_cont hl_cont hy' hs')
      (hh_nn s hs')
  · exact intervalIntegral.integral_const_mul _ _

/-- `C¹` norm bound for `ODE.periodicSol ω p l h` with nonnegative forcing `h` under
`ODE.IsPositivePeriodicGreen`. -/
theorem norm_periodicSol_le_of_nonneg {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hpos : IsPositivePeriodicGreen ω p l) (hh_nn : ∀ t ∈ Icc 0 ω, 0 ≤ h t) :
    ‖periodicSol ω p l h‖ ≤
      (periodicGreenMax ω p l + periodicConeDelta ω p l * periodicGreenMin ω p l) *
        ∫ s in (0 : ℝ)..ω, h s := by
  have hm := periodicGreenMin_pos hω.le hp_cont hl_cont hpos
  have hmM := periodicGreenMin_le_periodicGreenMax hω.le hp_cont hl_cont hpos.1
  have hM_nn : 0 ≤ periodicGreenMax ω p l := hm.le.trans hmM
  have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..ω, h s :=
    intervalIntegral.integral_nonneg hω.le fun s hs ↦ hh_nn s hs
  have htoFun : ‖(periodicSol ω p l h).toFun‖ ≤
      periodicGreenMax ω p l * ∫ s in (0 : ℝ)..ω, h s := by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hM_nn hI_nn)).2 fun t ↦ ?_
    obtain ⟨y, hy, hyeq⟩ := (periodicSol ω p l h).periodic.exists_mem_Ico₀ hω t
    have hy' : y ∈ Icc 0 ω := Ico_subset_Icc_self hy
    have hge := (mul_nonneg hm.le hI_nn).trans
      (periodicSol_apply_ge_of_nonneg hω hp_cont hp_per hl_cont hl_per
        hh_cont hh_per hpos hh_nn y)
    change |(periodicSol ω p l h) t| ≤ _
    rw [hyeq, abs_of_nonneg hge, periodicSol_apply_eq_integral hω hp_cont hp_per hl_cont hl_per
      hh_cont hh_per hpos.1 hy', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hω.le
      ((((continuous_periodicGreen hp_cont hl_cont hpos.1).comp
        (continuous_const.prodMk continuous_id)).mul hh_cont).intervalIntegrable 0 ω)
      ((continuous_const.mul hh_cont).intervalIntegrable 0 ω) fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (periodicGreen_le_periodicGreenMax hp_cont hl_cont hpos.1 hy' hs) (hh_nn s hs)
  have hderiv := norm_derivFun_periodicSol_le_integral_of_nonneg hω hp_cont hp_per hl_cont hl_per
    hh_cont hh_per hpos hh_nn
  rw [FunctionalSpaces.PeriodicC1.norm_def, periodicConeDelta_def, div_mul_cancel₀ _ hm.ne']
  calc ‖(periodicSol ω p l h).toFun‖ + ‖(periodicSol ω p l h).derivFun‖
      ≤ (periodicGreenMax ω p l * ∫ s in (0 : ℝ)..ω, h s) +
          periodicGreenDtMax ω p l * ∫ s in (0 : ℝ)..ω, h s := add_le_add htoFun hderiv
    _ = (periodicGreenMax ω p l + periodicGreenDtMax ω p l) * ∫ s in (0 : ℝ)..ω, h s := by ring

/-- Positive periodic cone invariance: under `ODE.IsPositivePeriodicGreen`, `ODE.periodicSol ω p l`
maps every nonnegative continuous `ω`-periodic forcing `h` into
`FunctionalSpaces.posPeriodicCone ω (periodicConeSigma ω p l) (periodicConeDelta ω p l)`. -/
theorem periodicSol_mem_posPeriodicCone {ω : ℝ} {p l h : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh_cont : Continuous h) (hh_per : Function.Periodic h ω)
    (hpos : IsPositivePeriodicGreen ω p l) (hh_nn : ∀ t ∈ Icc 0 ω, 0 ≤ h t) :
    periodicSol ω p l h ∈
      FunctionalSpaces.posPeriodicCone ω (periodicConeSigma ω p l) (periodicConeDelta ω p l) := by
  rw [FunctionalSpaces.mem_posPeriodicCone_iff_Icc hω]
  have hm := periodicGreenMin_pos hω.le hp_cont hl_cont hpos
  have hmM := periodicGreenMin_le_periodicGreenMax hω.le hp_cont hl_cont hpos.1
  have hD := one_half_le_periodicGreenDtMax hω.le hp_cont hl_cont hpos.1
  have hden : 0 < periodicGreenMax ω p l + periodicGreenDtMax ω p l := by linarith
  have hσ_nn : 0 ≤ periodicConeSigma ω p l :=
    (periodicConeSigma_pos hω.le hp_cont hl_cont hpos).le
  have hδ_nn : 0 ≤ periodicConeDelta ω p l :=
    (periodicConeDelta_pos hω.le hp_cont hl_cont hpos).le
  have hnorm := norm_periodicSol_le_of_nonneg hω hp_cont hp_per hl_cont hl_per
    hh_cont hh_per hpos hh_nn
  rw [periodicConeDelta_def, div_mul_cancel₀ _ hm.ne'] at hnorm
  refine ⟨?_, fun t _ ↦ ?_⟩
  · obtain ⟨t₀, _, ht₀_min⟩ := (periodicSol ω p l h).exists_eq_periodicMin hω.le
    rw [← ht₀_min]
    have hge := periodicSol_apply_ge_of_nonneg hω hp_cont hp_per hl_cont hl_per
      hh_cont hh_per hpos hh_nn t₀
    calc periodicConeSigma ω p l * ‖periodicSol ω p l h‖
        ≤ periodicConeSigma ω p l *
            ((periodicGreenMax ω p l + periodicGreenDtMax ω p l) * ∫ s in (0 : ℝ)..ω, h s) :=
          mul_le_mul_of_nonneg_left hnorm hσ_nn
      _ = periodicGreenMin ω p l * ∫ s in (0 : ℝ)..ω, h s := by
          rw [periodicConeSigma_def]; field_simp [hden.ne']
      _ ≤ periodicSol ω p l h t₀ := hge
  · have hderiv := norm_derivFun_periodicSol_le_integral_of_nonneg hω hp_cont hp_per hl_cont hl_per
      hh_cont hh_per hpos hh_nn
    have hge := periodicSol_apply_ge_of_nonneg hω hp_cont hp_per hl_cont hl_per
      hh_cont hh_per hpos hh_nn t
    calc |(periodicSol ω p l h).derivFun t|
        = ‖(periodicSol ω p l h).derivFun t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(periodicSol ω p l h).derivFun‖ :=
          (periodicSol ω p l h).derivFun.norm_coe_le_norm t
      _ ≤ periodicGreenDtMax ω p l * ∫ s in (0 : ℝ)..ω, h s := hderiv
      _ = periodicConeDelta ω p l * (periodicGreenMin ω p l * ∫ s in (0 : ℝ)..ω, h s) := by
          rw [periodicConeDelta_def]; field_simp [hm.ne']
      _ ≤ periodicConeDelta ω p l * periodicSol ω p l h t :=
          mul_le_mul_of_nonneg_left hge hδ_nn

/-- General `C¹` stability bound for `ODE.periodicSol ω p l` under periodic nonresonance (without
requiring positivity of the Green's kernel). -/
theorem norm_periodicSol_sub_le_of_nonresonant {ω : ℝ} {p l h₁ h₂ : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh₁_cont : Continuous h₁) (hh₁_per : Function.Periodic h₁ ω)
    (hh₂_cont : Continuous h₂) (hh₂_per : Function.Periodic h₂ ω)
    (hres : IsPeriodicNonresonant ω p l) :
    ‖periodicSol ω p l h₁ - periodicSol ω p l h₂‖ ≤
      (max |periodicGreenMin ω p l| |periodicGreenMax ω p l| + periodicGreenDtMax ω p l) * ω *
        FunctionalSpaces.periodicFunMax ω (fun t ↦ |h₁ t - h₂ t|) := by
  let g : ℝ → ℝ := h₁ - h₂
  have hg_cont : Continuous g := hh₁_cont.sub hh₂_cont
  have hg_per : Function.Periodic g ω := hh₁_per.sub hh₂_per
  let S : ℝ := FunctionalSpaces.periodicFunMax ω (fun t ↦ |g t|)
  have hg_bound : ∀ t : ℝ, |g t| ≤ S := fun t ↦
    FunctionalSpaces.le_periodicFunMax hω hg_cont.abs
      (fun s ↦ by simp only [hg_per s]) t
  have hS_nn : 0 ≤ S := (abs_nonneg _).trans (hg_bound 0)
  let Gabs : ℝ := max |periodicGreenMin ω p l| |periodicGreenMax ω p l|
  have hGabs_nn : 0 ≤ Gabs := le_max_of_le_left (abs_nonneg _)
  have htoFun : ‖(periodicSol ω p l g).toFun‖ ≤ Gabs * ω * S := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t ↦ ?_
    obtain ⟨y, hy, hyeq⟩ := (periodicSol ω p l g).periodic.exists_mem_Ico₀ hω t
    have hy' : y ∈ Icc 0 ω := Ico_subset_Icc_self hy
    change |(periodicSol ω p l g) t| ≤ _
    rw [hyeq, periodicSol_apply_eq_integral hω hp_cont hp_per hl_cont hl_per
      hg_cont hg_per hres hy', ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ Gabs * S) hω.le
      (Filter.Eventually.of_forall fun s hs ↦ ?_) intervalIntegrable_const).trans_eq ?_
    · have hs' : s ∈ Icc 0 ω := ⟨hs.1.le, hs.2⟩
      have hmin := periodicGreenMin_le_periodicGreen hp_cont hl_cont hres hy' hs'
      have hmax := periodicGreen_le_periodicGreenMax hp_cont hl_cont hres hy' hs'
      have hG : |periodicGreen ω p l y s| ≤ Gabs := abs_le.2
        ⟨by linarith [neg_abs_le (periodicGreenMin ω p l),
            le_max_left |periodicGreenMin ω p l| |periodicGreenMax ω p l|],
          by linarith [le_abs_self (periodicGreenMax ω p l),
            le_max_right |periodicGreenMin ω p l| |periodicGreenMax ω p l|]⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hG (hg_bound s) (abs_nonneg _) hGabs_nn
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
  have hderiv := norm_derivFun_periodicSol_le_of_bound hω hp_cont hp_per hl_cont hl_per
    hg_cont hg_per hres hS_nn hg_bound
  rw [← periodicSol_sub hω hp_cont hp_per hl_cont hl_per hh₁_cont hh₁_per hh₂_cont hh₂_per hres,
    FunctionalSpaces.PeriodicC1.norm_def]
  calc ‖(periodicSol ω p l g).toFun‖ + ‖(periodicSol ω p l g).derivFun‖
      ≤ Gabs * ω * S + periodicGreenDtMax ω p l * ω * S := add_le_add htoFun hderiv
    _ = (Gabs + periodicGreenDtMax ω p l) * ω * S := by ring

/-- `C¹` stability / Lipschitz bound for `ODE.periodicSol ω p l` under
`ODE.IsPositivePeriodicGreen`. -/
theorem norm_periodicSol_sub_le {ω : ℝ} {p l h₁ h₂ : ℝ → ℝ}
    (hω : 0 < ω) (hp_cont : Continuous p) (hp_per : Function.Periodic p ω)
    (hl_cont : Continuous l) (hl_per : Function.Periodic l ω)
    (hh₁_cont : Continuous h₁) (hh₁_per : Function.Periodic h₁ ω)
    (hh₂_cont : Continuous h₂) (hh₂_per : Function.Periodic h₂ ω)
    (hpos : IsPositivePeriodicGreen ω p l) :
    ‖periodicSol ω p l h₁ - periodicSol ω p l h₂‖ ≤
      (periodicGreenMax ω p l + periodicGreenDtMax ω p l) * ω *
        FunctionalSpaces.periodicFunMax ω (fun t ↦ |h₁ t - h₂ t|) := by
  have hm := periodicGreenMin_pos hω.le hp_cont hl_cont hpos
  have hmM := periodicGreenMin_le_periodicGreenMax hω.le hp_cont hl_cont hpos.1
  have hmax : max |periodicGreenMin ω p l| |periodicGreenMax ω p l| = periodicGreenMax ω p l := by
    rw [abs_of_pos hm, abs_of_pos (hm.trans_le hmM), max_eq_right hmM]
  simpa only [hmax] using norm_periodicSol_sub_le_of_nonresonant hω hp_cont hp_per hl_cont hl_per
    hh₁_cont hh₁_per hh₂_cont hh₂_per hpos.1

end ExtremaAndCone

end ODE
