module

public import PaperLib.Dynamics.PlanarCenter.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Rotational Normal Forms: Analyticity, Circular Orbits, Period Formulas, and Witnesses

Analytic and dynamical theory of the rotational Poincaré normal form
`rotationalVectorField f (ξ, η) = (f (ξ² + η²) * η, -f (ξ² + η²) * ξ)`, its radial energy
primitive `rotationalEnergyPrimitive f z = (1 / 2) * ∫ s in 0..z, f s`, and its conserved
rotational Hamiltonian `rotationalHamiltonian f (ξ, η) = rotationalEnergyPrimitive f (ξ² + η²)`.

## Main declarations

- `Dynamics.analyticAt_rotationalVectorField`, `Dynamics.analyticAt_rotationalVectorField_zero`,
  `Dynamics.analyticOnNhd_rotationalVectorField`, `Dynamics.analyticAt_rotationalEnergyPrimitive`,
  `Dynamics.analyticOnNhd_rotationalEnergyPrimitive`, `Dynamics.analyticAt_rotationalHamiltonian`,
  `Dynamics.hasDerivAt_rotationalEnergyPrimitive_of_continuousOn`,
  `Dynamics.hasDerivAt_rotationalEnergyPrimitive_zero`,
  `Dynamics.hasFDerivAt_rotationalHamiltonian`,
  `Dynamics.hasDerivAt_rotationalHamiltonian_comp`: analyticity, FTC derivatives, and conservation.
- `Dynamics.rotationalOrbit`, `Dynamics.hasDerivAt_rotationalOrbit`,
  `Dynamics.isPlanarIntegralCurveIn_rotationalOrbit`, `Dynamics.periodic_rotationalOrbit`,
  `Dynamics.orbitMinimalPeriod_rotationalOrbit`,
  `Dynamics.isPeriodicOrbitSurrounding_rotationalOrbit`,
  `Dynamics.filledHull_range_rotationalOrbit_subset`: circular periodic orbits and minimal periods.
- `Dynamics.isNonDegeneratePlanarCenter_rotationalVectorField`,
  `Dynamics.isNonDegeneratePlanarCenter_rotationalVectorField_of_analyticOnNhd`,
  `Dynamics.isNonDegeneratePlanarCenter_rotationalVectorField_disc`,
  `Dynamics.isNonDegeneratePlanarCenter_rotationalVectorField_of_isOpen`,
  `Dynamics.exists_analyticAt_inv_rotationalEnergyPrimitive`,
  `Dynamics.centerPeriodFun_rotationalVectorField_eq_deriv_inv`,
  `Dynamics.levelSet_rotationalHamiltonian_eq_range_rotationalOrbit`,
  `Dynamics.rotationalVectorField_eventuallyEq_of_energyPeriod_eq`: non-degenerate center property,
  analytic energy-primitive inversion, energy-period identity, and iso-energy uniqueness.
- `Dynamics.isNonDegeneratePlanarCenter_rotationalVectorField_one`,
  `Dynamics.rotationalEnergyPrimitive_one_add`,
  `Dynamics.isNonDegeneratePlanarCenter_rotationalVectorField_one_add`,
  `Dynamics.planarJacobianDet_rotationalVectorField_id_zero`,
  `Dynamics.not_isNonDegeneratePlanarCenter_rotationalVectorField_id_zero`: concrete witnesses.

## References

* F. J. S. Nascimento, *Analytic conjugation between planar differential systems and potential
  systems*, arXiv:2404.02036 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Dynamics

/-! ### 1. Analyticity, Derivatives, and Hamiltonian Conservation -/

section AnalyticityAndDerivatives

private lemma analyticAt_sq_sum (q : ℝ × ℝ) :
    AnalyticAt ℝ (fun r : ℝ × ℝ ↦ r.1 ^ 2 + r.2 ^ 2) q :=
  (analyticAt_fst.pow 2).add (analyticAt_snd.pow 2)

/-- `rotationalVectorField f` is real-analytic at `q` whenever `f` is real-analytic at
`q.1 ^ 2 + q.2 ^ 2`. -/
theorem analyticAt_rotationalVectorField {f : ℝ → ℝ} {q : ℝ × ℝ}
    (hf : AnalyticAt ℝ f (q.1 ^ 2 + q.2 ^ 2)) : AnalyticAt ℝ (rotationalVectorField f) q := by
  rw [show rotationalVectorField f =
      fun r : ℝ × ℝ ↦ (f (r.1 ^ 2 + r.2 ^ 2) * r.2, -f (r.1 ^ 2 + r.2 ^ 2) * r.1) from
    funext (rotationalVectorField_apply f)]
  have hrad : AnalyticAt ℝ (fun r : ℝ × ℝ ↦ f (r.1 ^ 2 + r.2 ^ 2)) q :=
    AnalyticAt.comp (g := f) hf (analyticAt_sq_sum q)
  exact (hrad.mul analyticAt_snd).prod (hrad.neg.mul analyticAt_fst)

/-- `rotationalVectorField f` is real-analytic at `(0, 0)` whenever `f` is real-analytic at `0`. -/
theorem analyticAt_rotationalVectorField_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (rotationalVectorField f) (0, 0) :=
  analyticAt_rotationalVectorField (by simpa using hf)

/-- `rotationalVectorField f` is real-analytic on `{q | q.1 ^ 2 + q.2 ^ 2 ∈ S}` whenever `f` is
real-analytic on `S`. -/
theorem analyticOnNhd_rotationalVectorField {f : ℝ → ℝ} {S : Set ℝ} (hf : AnalyticOnNhd ℝ f S) :
    AnalyticOnNhd ℝ (rotationalVectorField f) {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ∈ S} :=
  fun q hq ↦ analyticAt_rotationalVectorField (hf (q.1 ^ 2 + q.2 ^ 2) hq)

/-- If `f` is differentiable at `0` and `f 0 ≠ 0`, `(0, 0)` is a non-degenerate singular point of
`rotationalVectorField f`. -/
theorem isNonDegenerateSingularPt_rotationalVectorField_zero {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hf0 : f 0 ≠ 0) :
    IsNonDegenerateSingularPt (rotationalVectorField f) (0, 0) :=
  ⟨by simp, by rw [planarJacobianDet_rotationalVectorField_zero hf]; exact pow_ne_zero 2 hf0⟩

/-- On an open set `U` where `f` is continuous, `rotationalEnergyPrimitive f` has derivative
`(1 / 2) * f z` at every `z` with `uIcc 0 z ⊆ U`. -/
theorem hasDerivAt_rotationalEnergyPrimitive_of_continuousOn {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) {z : ℝ} (hsub : uIcc 0 z ⊆ U) :
    HasDerivAt (rotationalEnergyPrimitive f) ((1 / 2 : ℝ) * f z) z := by
  have hz : z ∈ U := hsub right_mem_uIcc
  have hftc := intervalIntegral.integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hU z hz) ((hf z hz).continuousAt (hU.mem_nhds hz))
  simpa [show rotationalEnergyPrimitive f = fun u ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..u, f s from
    funext (rotationalEnergyPrimitive_def f)] using hftc.const_mul (1 / 2 : ℝ)

/-- If `f` is continuous on `ℝ`, `rotationalEnergyPrimitive f` has derivative `(1 / 2) * f z`. -/
theorem hasDerivAt_rotationalEnergyPrimitive_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (z : ℝ) : HasDerivAt (rotationalEnergyPrimitive f) ((1 / 2 : ℝ) * f z) z :=
  hasDerivAt_rotationalEnergyPrimitive_of_continuousOn isOpen_univ hf.continuousOn (subset_univ _)

private lemma intervalIntegral_unit_scale_eq (f : ℝ → ℝ) (z₀ z : ℝ) :
    (z - z₀) * ∫ t in (0 : ℝ)..1, f (z₀ + t * (z - z₀)) = ∫ s in z₀..z, f s := by
  have h1 : (z - z₀) * ∫ t in (0 : ℝ)..1, f (z₀ + t * (z - z₀)) =
      ∫ s in (0 : ℝ)..(z - z₀), f (z₀ + s) := by
    simpa [smul_eq_mul, zero_mul, one_mul] using
      intervalIntegral.smul_integral_comp_mul_right (fun s ↦ f (z₀ + s)) (z - z₀) (a := 0) (b := 1)
  rw [h1, intervalIntegral.integral_comp_add_left f z₀]; simp

private lemma analyticAt_unit_integral {f : ℝ → ℝ} {z₀ : ℝ} (hf : AnalyticAt ℝ f z₀) :
    AnalyticAt ℝ (fun z : ℝ ↦ ∫ t in (0 : ℝ)..1, f (z₀ + t * (z - z₀))) z₀ := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • ContinuousLinearMap.id ℝ ℝ
  have hLc : Continuous L := continuous_id.smul continuous_const
  have hL1 : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 → ‖L t‖ ≤ 1 :=
    Filter.Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le zero_le_one, mem_Ioc] at ht
      refine (L t).opNorm_le_bound zero_le_one fun v ↦ ?_
      simpa [L, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] using
        mul_le_of_le_one_left (norm_nonneg v) ht.2
  simpa [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
    hf.intervalIntegral_comp hLc.aestronglyMeasurable hL1

/-- If `f` is real-analytic at `0`, then `rotationalEnergyPrimitive f` is real-analytic at `0`. -/
theorem analyticAt_rotationalEnergyPrimitive {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (rotationalEnergyPrimitive f) 0 := by
  have hfull : AnalyticAt ℝ
      (fun z : ℝ ↦ (1 / 2 : ℝ) * (z * ∫ t in (0 : ℝ)..1, f (0 + t * (z - 0)))) 0 :=
    analyticAt_const.mul (analyticAt_id.mul (analyticAt_unit_integral hf))
  refine hfull.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  have hz0 : z * ∫ t in (0 : ℝ)..1, f (0 + t * (z - 0)) = ∫ s in (0 : ℝ)..z, f s := by
    calc z * ∫ t in (0 : ℝ)..1, f (0 + t * (z - 0))
        = (z - 0) * ∫ t in (0 : ℝ)..1, f (0 + t * (z - 0)) := by rw [sub_zero]
      _ = ∫ s in (0 : ℝ)..z, f s := intervalIntegral_unit_scale_eq f 0 z
  dsimp only; rw [hz0, rotationalEnergyPrimitive_def]

/-- If `U ⊆ ℝ` is open, convex, and contains `0`, and `f` is real-analytic on `U`, then
`rotationalEnergyPrimitive f` is real-analytic on `U`. -/
theorem analyticOnNhd_rotationalEnergyPrimitive {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hconv : Convex ℝ U) (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (rotationalEnergyPrimitive f) U := fun z₀ hz₀ ↦ by
  have hfull : AnalyticAt ℝ (fun z : ℝ ↦ (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..z₀, f s) +
      (z - z₀) * ∫ t in (0 : ℝ)..1, f (z₀ + t * (z - z₀)))) z₀ :=
    analyticAt_const.mul (analyticAt_const.add
      ((analyticAt_id.sub analyticAt_const).mul (analyticAt_unit_integral (hf z₀ hz₀))))
  refine hfull.congr ?_
  have hint0 : IntervalIntegrable f volume 0 z₀ :=
    (hf.continuousOn.mono (hconv.ordConnected.uIcc_subset h0 hz₀)).intervalIntegrable
  filter_upwards [hU.mem_nhds hz₀] with z hz
  have hintz : IntervalIntegrable f volume z₀ z :=
    (hf.continuousOn.mono (hconv.ordConnected.uIcc_subset hz₀ hz)).intervalIntegrable
  rw [intervalIntegral_unit_scale_eq f z₀ z,
    intervalIntegral.integral_add_adjacent_intervals hint0 hintz, rotationalEnergyPrimitive_def]

/-- If `f` is real-analytic at `0`, `rotationalEnergyPrimitive f` has derivative `(1 / 2) * f z` on
a neighborhood of `0`. -/
theorem eventually_hasDerivAt_rotationalEnergyPrimitive {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ z in 𝓝 0, HasDerivAt (rotationalEnergyPrimitive f) ((1 / 2 : ℝ) * f z) z := by
  obtain ⟨r, hr, hball⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz
  exact hasDerivAt_rotationalEnergyPrimitive_of_continuousOn Metric.isOpen_ball hball.continuousOn
    ((convex_ball (0 : ℝ) r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hz)

/-- If `f` is real-analytic at `0`, `rotationalEnergyPrimitive f` has derivative `(1 / 2) * f 0`
at `0`. -/
theorem hasDerivAt_rotationalEnergyPrimitive_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    HasDerivAt (rotationalEnergyPrimitive f) ((1 / 2 : ℝ) * f 0) 0 :=
  (eventually_hasDerivAt_rotationalEnergyPrimitive hf).self_of_nhds

/-- If `f` is real-analytic at `0`, `deriv (rotationalEnergyPrimitive f) 0 = (1 / 2) * f 0`. -/
theorem deriv_rotationalEnergyPrimitive_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    deriv (rotationalEnergyPrimitive f) 0 = (1 / 2 : ℝ) * f 0 :=
  (hasDerivAt_rotationalEnergyPrimitive_zero hf).deriv

/-- If `f` is real-analytic at `0` with `0 < f 0`, `0 < deriv (rotationalEnergyPrimitive f) 0`. -/
theorem deriv_rotationalEnergyPrimitive_zero_pos {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hf0 : 0 < f 0) : 0 < deriv (rotationalEnergyPrimitive f) 0 := by
  rw [deriv_rotationalEnergyPrimitive_zero hf]; positivity

/-- If `f` is real-analytic at `0`, then `rotationalHamiltonian f` is real-analytic at `(0, 0)`. -/
theorem analyticAt_rotationalHamiltonian {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (rotationalHamiltonian f) (0, 0) := by
  rw [show rotationalHamiltonian f = fun q : ℝ × ℝ ↦ rotationalEnergyPrimitive f (q.1 ^ 2 + q.2 ^ 2)
    from funext (rotationalHamiltonian_apply f)]
  exact AnalyticAt.comp_of_eq (f := fun r : ℝ × ℝ ↦ r.1 ^ 2 + r.2 ^ 2)
    (g := rotationalEnergyPrimitive f) (analyticAt_rotationalEnergyPrimitive hf)
    (analyticAt_sq_sum (0, 0)) (by simp)

/-- If `U ⊆ ℝ` is open, convex, and contains `0`, and `f` is real-analytic on `U`, then
`rotationalHamiltonian f` is real-analytic on `{q | q.1 ^ 2 + q.2 ^ 2 ∈ U}`. -/
theorem analyticOnNhd_rotationalHamiltonian {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hconv : Convex ℝ U) (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (rotationalHamiltonian f) {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ∈ U} := fun q hq ↦ by
  rw [show rotationalHamiltonian f = fun r : ℝ × ℝ ↦ rotationalEnergyPrimitive f (r.1 ^ 2 + r.2 ^ 2)
    from funext (rotationalHamiltonian_apply f)]
  exact AnalyticAt.comp (g := rotationalEnergyPrimitive f)
    (analyticOnNhd_rotationalEnergyPrimitive hU h0 hconv hf (q.1 ^ 2 + q.2 ^ 2) hq)
    (analyticAt_sq_sum q)

/-- Fréchet derivative of `rotationalHamiltonian f` when `f` is continuous on open `U` containing
`[0, q.1 ^ 2 + q.2 ^ 2]`. -/
theorem hasFDerivAt_rotationalHamiltonian {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) {q : ℝ × ℝ} (hsub : uIcc 0 (q.1 ^ 2 + q.2 ^ 2) ⊆ U) :
    HasFDerivAt (rotationalHamiltonian f) (f (q.1 ^ 2 + q.2 ^ 2) •
      (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  have hF := hasDerivAt_rotationalEnergyPrimitive_of_continuousOn hU hf hsub
  have h1 : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 ^ 2) ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    by simpa [smul_smul] using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.pow 2)
  have h2 : HasFDerivAt (fun r : ℝ × ℝ ↦ r.2 ^ 2) ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    by simpa [smul_smul] using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.pow 2)
  have hlin : ((1 / 2 : ℝ) * f (q.1 ^ 2 + q.2 ^ 2)) •
      ((2 * q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      f (q.1 ^ 2 + q.2 ^ 2) •
        (q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
  exact hlin ▸ hF.comp_hasFDerivAt q (h1.fun_add h2)

/-- Infinitesimal conservation `DH_f(q)(X_f(q)) = 0` of `rotationalHamiltonian f`. -/
theorem fderiv_rotationalHamiltonian_apply_rotationalVectorField {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) {q : ℝ × ℝ} (hsub : uIcc 0 (q.1 ^ 2 + q.2 ^ 2) ⊆ U) :
    fderiv ℝ (rotationalHamiltonian f) q (rotationalVectorField f q) = 0 := by
  rw [(hasFDerivAt_rotationalHamiltonian hU hf hsub).fderiv]
  simp [rotationalVectorField_apply, smul_eq_mul]; ring

/-- `rotationalHamiltonian f` is conserved along any integral curve of `rotationalVectorField f`
where `f` is continuous on an open neighborhood of `[0, (γ t).1 ^ 2 + (γ t).2 ^ 2]`. -/
theorem hasDerivAt_rotationalHamiltonian_comp {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hsub : uIcc 0 ((γ t).1 ^ 2 + (γ t).2 ^ 2) ⊆ U)
    (hγ : HasDerivAt γ (rotationalVectorField f (γ t)) t) :
    HasDerivAt (fun s ↦ rotationalHamiltonian f (γ s)) 0 t := by
  have hd := (hasFDerivAt_rotationalHamiltonian hU hf hsub).comp_hasDerivAt t hγ
  have hzero : (f ((γ t).1 ^ 2 + (γ t).2 ^ 2) •
      ((γ t).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (γ t).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (rotationalVectorField f (γ t)) = 0 := by
    simp [rotationalVectorField_apply, smul_eq_mul]; ring
  rwa [hzero] at hd

/-- `rotationalHamiltonian f` is conserved along any integral curve of `rotationalVectorField f`
when `f` is continuous on `ℝ`. -/
theorem hasDerivAt_rotationalHamiltonian_comp_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    {γ : ℝ → ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ (rotationalVectorField f (γ t)) t) :
    HasDerivAt (fun s ↦ rotationalHamiltonian f (γ s)) 0 t :=
  hasDerivAt_rotationalHamiltonian_comp isOpen_univ hf.continuousOn (subset_univ _) hγ

end AnalyticityAndDerivatives

/-! ### 2. Explicit Circular Periodic Orbits and Minimal Periods -/

section CircularOrbits

/-- Explicit circular trajectory of `rotationalVectorField f` starting at `q`. -/
noncomputable def rotationalOrbit (f : ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (q.1 * Real.cos (f (q.1 ^ 2 + q.2 ^ 2) * t) + q.2 * Real.sin (f (q.1 ^ 2 + q.2 ^ 2) * t),
    -q.1 * Real.sin (f (q.1 ^ 2 + q.2 ^ 2) * t) + q.2 * Real.cos (f (q.1 ^ 2 + q.2 ^ 2) * t))

theorem rotationalOrbit_def (f : ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : rotationalOrbit f q t =
    (q.1 * Real.cos (f (q.1 ^ 2 + q.2 ^ 2) * t) + q.2 * Real.sin (f (q.1 ^ 2 + q.2 ^ 2) * t),
      -q.1 * Real.sin (f (q.1 ^ 2 + q.2 ^ 2) * t) + q.2 * Real.cos (f (q.1 ^ 2 + q.2 ^ 2) * t)) :=
  rfl

@[simp, grind =] theorem rotationalOrbit_apply (f : ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) :
    rotationalOrbit f q t =
      (q.1 * Real.cos (f (q.1 ^ 2 + q.2 ^ 2) * t) + q.2 * Real.sin (f (q.1 ^ 2 + q.2 ^ 2) * t),
        -q.1 * Real.sin (f (q.1 ^ 2 + q.2 ^ 2) * t) +
          q.2 * Real.cos (f (q.1 ^ 2 + q.2 ^ 2) * t)) := rfl

/-- At time `0`, `rotationalOrbit f q` starts at `q`. -/
theorem rotationalOrbit_zero (f : ℝ → ℝ) (q : ℝ × ℝ) :
    rotationalOrbit f q 0 = q := by ext <;> simp

/-- `rotationalOrbit f q` preserves the squared Euclidean radius `q.1 ^ 2 + q.2 ^ 2`. -/
theorem rotationalOrbit_sq_norm (f : ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) :
    (rotationalOrbit f q t).1 ^ 2 + (rotationalOrbit f q t).2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  rw [rotationalOrbit_apply]
  linear_combination (q.1 ^ 2 + q.2 ^ 2) * Real.cos_sq_add_sin_sq (f (q.1 ^ 2 + q.2 ^ 2) * t)

/-- If `q.1 ^ 2 + q.2 ^ 2 ∈ S`, then `rotationalOrbit f q` stays in `{r | r.1 ^ 2 + r.2 ^ 2 ∈ S}`.
-/
theorem rotationalOrbit_mem_of_sq_mem {f : ℝ → ℝ} {S : Set ℝ} {q : ℝ × ℝ}
    (hq : q.1 ^ 2 + q.2 ^ 2 ∈ S) (t : ℝ) :
    rotationalOrbit f q t ∈ {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 ∈ S} := by
  change (rotationalOrbit f q t).1 ^ 2 + (rotationalOrbit f q t).2 ^ 2 ∈ S
  rwa [rotationalOrbit_sq_norm]

/-- Every `rotationalOrbit f q` solves `γ'(t) = rotationalVectorField f (γ t)` for all `t : ℝ`. -/
theorem hasDerivAt_rotationalOrbit (f : ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (rotationalOrbit f q) (rotationalVectorField f (rotationalOrbit f q t)) t := by
  set c : ℝ := f (q.1 ^ 2 + q.2 ^ 2)
  have hθ : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (c * s)) (-Real.sin (c * t) * c) t :=
    (Real.hasDerivAt_cos (c * t)).comp t hθ
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) (Real.cos (c * t) * c) t :=
    (Real.hasDerivAt_sin (c * t)).comp t hθ
  have hd1 : HasDerivAt (fun s : ℝ ↦ q.1 * Real.cos (c * s) + q.2 * Real.sin (c * s))
      (c * (-q.1 * Real.sin (c * t) + q.2 * Real.cos (c * t))) t :=
    ((hcos.const_mul q.1).fun_add (hsin.const_mul q.2)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ ↦ -q.1 * Real.sin (c * s) + q.2 * Real.cos (c * s))
      (-c * (q.1 * Real.cos (c * t) + q.2 * Real.sin (c * t))) t :=
    ((hsin.const_mul (-q.1)).fun_add (hcos.const_mul q.2)).congr_deriv (by ring)
  have hprod : HasDerivAt (fun s ↦
      (q.1 * Real.cos (c * s) + q.2 * Real.sin (c * s),
        -q.1 * Real.sin (c * s) + q.2 * Real.cos (c * s)))
      (c * (-q.1 * Real.sin (c * t) + q.2 * Real.cos (c * t)),
        -c * (q.1 * Real.cos (c * t) + q.2 * Real.sin (c * t))) t := hd1.prodMk hd2
  have hfn : (fun s : ℝ ↦ (q.1 * Real.cos (c * s) + q.2 * Real.sin (c * s),
      -q.1 * Real.sin (c * s) + q.2 * Real.cos (c * s))) = rotationalOrbit f q :=
    funext fun s ↦ (rotationalOrbit_apply f q s).symm
  rw [hfn] at hprod
  refine hprod.congr_deriv ?_
  rw [rotationalVectorField_apply, rotationalOrbit_sq_norm, rotationalOrbit_apply]

/-- If `rotationalOrbit f q` stays in `Ω`, then it is a global integral curve of
`rotationalVectorField f` in `Ω` starting at `q`. -/
theorem isPlanarIntegralCurveIn_rotationalOrbit {f : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hmem : ∀ t, rotationalOrbit f q t ∈ Ω) :
    IsPlanarIntegralCurveIn (rotationalVectorField f) Ω q (rotationalOrbit f q) :=
  ⟨rotationalOrbit_zero f q, hmem, hasDerivAt_rotationalOrbit f q⟩

/-- When `f (q.1 ^ 2 + q.2 ^ 2) ≠ 0`, `rotationalOrbit f q` has period
`2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2)`. -/
theorem periodic_rotationalOrbit (f : ℝ → ℝ) (q : ℝ × ℝ) (hc : f (q.1 ^ 2 + q.2 ^ 2) ≠ 0) :
    Function.Periodic (rotationalOrbit f q) (2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2)) := fun t ↦ by
  have harg : f (q.1 ^ 2 + q.2 ^ 2) * (t + 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2)) =
      f (q.1 ^ 2 + q.2 ^ 2) * t + 2 * Real.pi := by field_simp
  simp only [rotationalOrbit_apply, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma sq_sum_pos_of_ne_zero {q : ℝ × ℝ} (hq : q ≠ (0, 0)) : 0 < q.1 ^ 2 + q.2 ^ 2 := by
  by_contra hle
  have h0 : q.1 ^ 2 + q.2 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
  exact hq (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
    (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))

private lemma period_ge_two_pi_div_of_rotationalOrbit_eq {f : ℝ → ℝ} {q : ℝ × ℝ}
    (hc : 0 < f (q.1 ^ 2 + q.2 ^ 2)) (hq : q ≠ (0, 0)) {T : ℝ} (hT : 0 < T)
    (heq : rotationalOrbit f q T = q) : 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2) ≤ T := by
  set R : ℝ := q.1 ^ 2 + q.2 ^ 2
  set c : ℝ := f R
  have hRpos : 0 < R := sq_sum_pos_of_ne_zero hq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [rotationalOrbit_apply] at h1 h2
  have hcos_mul : R * Real.cos (c * T) = R := by
    calc R * Real.cos (c * T) =
        q.1 * (q.1 * Real.cos (c * T) + q.2 * Real.sin (c * T)) +
          q.2 * (-q.1 * Real.sin (c * T) + q.2 * Real.cos (c * T)) := by ring
      _ = q.1 * q.1 + q.2 * q.2 := by rw [h1, h2]
      _ = R := by ring
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (c * T)).mp
    (mul_left_cancel₀ hRpos.ne' (by simpa using hcos_mul))
  have hcT : 0 < c * T := mul_pos hc hT
  have hk_pos : (0 : ℝ) < k := by
    by_contra hle; linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) Real.two_pi_pos.le]
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast (Int.cast_pos.mp hk_pos : (1 : ℤ) ≤ k)
  have h2pi : 2 * Real.pi ≤ c * T := by
    calc 2 * Real.pi = 1 * (2 * Real.pi) := by ring
      _ ≤ (k : ℝ) * (2 * Real.pi) := by gcongr
      _ = c * T := hk
  exact (div_le_iff₀ hc).mpr (by simpa [mul_comm] using h2pi)

/-- When `c := f (q.1 ^ 2 + q.2 ^ 2) > 0` and `q ≠ (0, 0)`, the minimal positive period of
`rotationalOrbit f q` is `2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2)`. -/
theorem orbitMinimalPeriod_rotationalOrbit {f : ℝ → ℝ} {q : ℝ × ℝ}
    (hc : 0 < f (q.1 ^ 2 + q.2 ^ 2)) (hq : q ≠ (0, 0)) :
    orbitMinimalPeriod (rotationalOrbit f q) = 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2) := by
  have hT_pos : 0 < 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2) := div_pos Real.two_pi_pos hc
  have hper := periodic_rotationalOrbit f q hc.ne'
  refine le_antisymm (orbitMinimalPeriod_le_of_periodic hT_pos hper) ?_
  rw [orbitMinimalPeriod_def]
  refine le_csInf ⟨2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2), hT_pos, hper⟩ fun T ⟨hT, hperT⟩ ↦
    period_ge_two_pi_div_of_rotationalOrbit_eq hc hq hT
      (by simpa [rotationalOrbit_zero] using hperT 0)

private lemma exists_rotationalOrbit_eq_of_sq_eq {f : ℝ → ℝ} {q w : ℝ × ℝ}
    (hc : f (q.1 ^ 2 + q.2 ^ 2) ≠ 0) (hq : q ≠ (0, 0))
    (hsq : w.1 ^ 2 + w.2 ^ 2 = q.1 ^ 2 + q.2 ^ 2) : ∃ t : ℝ, rotationalOrbit f q t = w := by
  set R : ℝ := q.1 ^ 2 + q.2 ^ 2
  have hRpos : 0 < R := sq_sum_pos_of_ne_zero hq
  set a : ℝ := (q.1 * w.1 + q.2 * w.2) / R
  set b : ℝ := (q.2 * w.1 - q.1 * w.2) / R
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hnum : (q.1 * w.1 + q.2 * w.2) ^ 2 + (q.2 * w.1 - q.1 * w.2) ^ 2 = R * R := by
      calc (q.1 * w.1 + q.2 * w.2) ^ 2 + (q.2 * w.1 - q.1 * w.2) ^ 2
          = (q.1 ^ 2 + q.2 ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by ring
        _ = R * R := by rw [hsq]
    calc a ^ 2 + b ^ 2
        = ((q.1 * w.1 + q.2 * w.2) ^ 2 + (q.2 * w.1 - q.1 * w.2) ^ 2) / (R * R) := by
            dsimp [a, b]; field_simp [hRpos.ne']
      _ = 1 := by rw [hnum]; exact div_self (mul_pos hRpos hRpos).ne'
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  set θ : ℝ := if 0 ≤ b then Real.arccos a else -Real.arccos a
  have hcosθ : Real.cos θ = a := by
    by_cases hb : 0 ≤ b <;> simp [θ, hb, Real.cos_neg, Real.cos_arccos ha1 ha2]
  have hsinθ : Real.sin θ = b := by
    have hsqrt : Real.sqrt (1 - a ^ 2) = |b| := by
      rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hb : 0 ≤ b
    · simp [θ, hb, Real.sin_arccos, hsqrt, abs_of_nonneg hb]
    · simp [θ, hb, Real.sin_neg, Real.sin_arccos, hsqrt, abs_of_neg (not_le.mp hb)]
  refine ⟨θ / f (q.1 ^ 2 + q.2 ^ 2), ?_⟩
  rw [rotationalOrbit_apply, mul_div_cancel₀ θ hc, hcosθ, hsinθ]
  ext <;> dsimp [a, b]
  · calc q.1 * ((q.1 * w.1 + q.2 * w.2) / R) + q.2 * ((q.2 * w.1 - q.1 * w.2) / R)
        = (R * w.1) / R := by dsimp [R]; ring
      _ = w.1 := mul_div_cancel_left₀ w.1 hRpos.ne'
  · calc -q.1 * ((q.2 * w.1 - q.1 * w.2) / R) + q.2 * ((q.1 * w.1 + q.2 * w.2) / R)
        = (R * w.2) / R := by dsimp [R]; ring
      _ = w.2 := mul_div_cancel_left₀ w.2 hRpos.ne'

/-- When `0 < f (q.1 ^ 2 + q.2 ^ 2)` and `q ≠ (0, 0)`, `rotationalOrbit f q` is a periodic orbit
surrounding `(0, 0)`. -/
theorem isPeriodicOrbitSurrounding_rotationalOrbit {f : ℝ → ℝ} {q : ℝ × ℝ}
    (hc : 0 < f (q.1 ^ 2 + q.2 ^ 2)) (hq : q ≠ (0, 0)) :
    IsPeriodicOrbitSurrounding (0, 0) (rotationalOrbit f q) := by
  set R : ℝ := q.1 ^ 2 + q.2 ^ 2
  have hRpos : 0 < R := sq_sum_pos_of_ne_zero hq
  let S : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < R}
  have hS_open : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hS_bdd : IsBounded S := by
    refine (isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := Real.sqrt R)).subset fun w hw ↦ ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    have hw1 : |w.1| ≤ Real.sqrt R := Real.sqrt_sq_eq_abs w.1 ▸
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.2, show w.1 ^ 2 + w.2 ^ 2 < R from hw])
    have hw2 : |w.2| ≤ Real.sqrt R := Real.sqrt_sq_eq_abs w.2 ▸
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w.1, show w.1 ^ 2 + w.2 ^ 2 < R from hw])
    exact max_le (by simpa [Real.norm_eq_abs] using hw1) (by simpa [Real.norm_eq_abs] using hw2)
  have hfr_sub : frontier S ⊆ Set.range (rotationalOrbit f q) := fun w hw ↦ by
    rw [frontier, hS_open.interior_eq] at hw
    have hle : w.1 ^ 2 + w.2 ^ 2 ≤ R := closure_minimal (s := S)
      (t := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R})
      (fun z (hz : z ∈ S) ↦ show z.1 ^ 2 + z.2 ^ 2 ≤ R from hz.le)
      (isClosed_le (by fun_prop) continuous_const) hw.1
    exact exists_rotationalOrbit_eq_of_sq_eq hc.ne' hq (le_antisymm hle (not_lt.mp hw.2))
  have h0_not_range : (0, 0) ∉ Set.range (rotationalOrbit f q) := fun ⟨t, ht⟩ ↦ by
    have hsq := rotationalOrbit_sq_norm f q t
    rw [ht] at hsq; simp only [zero_pow (two_ne_zero), add_zero] at hsq; linarith
  exact ⟨⟨2 * Real.pi / f R, div_pos Real.two_pi_pos hc, periodic_rotationalOrbit f q hc.ne'⟩,
    TauCeti.subset_filledHull_of_frontier_subset hS_bdd hfr_sub (by simpa [S] using hRpos),
    h0_not_range⟩

/-- The filled hull of `rotationalOrbit f q` lies in `{w | w.1 ^ 2 + w.2 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2}`.
-/
theorem filledHull_range_rotationalOrbit_subset (f : ℝ → ℝ) (q : ℝ × ℝ) :
    TauCeti.filledHull (Set.range (rotationalOrbit f q)) ⊆
      {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2} := fun x hx ↦ by
  by_contra hnot
  have hxgt : q.1 ^ 2 + q.2 ^ 2 < x.1 ^ 2 + x.2 ^ 2 := not_le.mp hnot
  have hxne : x ≠ (0, 0) := by
    rintro rfl; simp only [zero_pow (two_ne_zero), add_zero] at hxgt
    nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  let ray : Set (ℝ × ℝ) := (fun t : ℝ ↦ t • x) '' Ici 1
  have hray_compl : ray ⊆ (Set.range (rotationalOrbit f q))ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs⟩
    have hsq := congrArg (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) hs
    simp only [rotationalOrbit_sq_norm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hsq
    have h1 : 1 ≤ t ^ 2 := by nlinarith [mem_Ici.mp ht]
    have hmul : q.1 ^ 2 + q.2 ^ 2 < t ^ 2 * (x.1 ^ 2 + x.2 ^ 2) := by
      nlinarith [sq_nonneg q.1, sq_nonneg q.2, sq_nonneg x.1, sq_nonneg x.2]
    linarith [show (t * x.1) ^ 2 + (t * x.2) ^ 2 = t ^ 2 * (x.1 ^ 2 + x.2 ^ 2) by ring]
  have hray_bdd : IsBounded ray := (TauCeti.mem_filledHull_iff.mp hx).subset
    ((isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn)
      |>.subset_connectedComponentIn ⟨1, self_mem_Ici, by simp⟩ hray_compl)
  obtain ⟨C, hC⟩ := hray_bdd.subset_closedBall (0 : ℝ × ℝ)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  set t0 : ℝ := max 1 ((|C| + 1) / ‖x‖)
  have hle : ‖t0 • x‖ ≤ C := by simpa [dist_zero_right] using hC ⟨t0, le_max_left _ _, rfl⟩
  have hge : |C| + 1 ≤ ‖t0 • x‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ((|C| + 1) / ‖x‖)))]
    calc |C| + 1 = ((|C| + 1) / ‖x‖) * ‖x‖ := (div_mul_cancel₀ _ hxpos.ne').symm
      _ ≤ t0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hxpos.le
  linarith [le_abs_self C]

end CircularOrbits

/-! ### 3. Non-Degenerate Rotational Centers, Energy Period, and Iso-Energy Uniqueness -/

section MainRotationalTheorems

private lemma centerPeriodFun_eq_orbitMinimalPeriod_of_local_contDiff {f : ℝ → ℝ}
    {Ω V : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hV_open : IsOpen V) (hV_sub : V ⊆ Ω)
    (hX : ContDiffOn ℝ 1 (rotationalVectorField f) V)
    (hmem : ∀ t, rotationalOrbit f q t ∈ V) :
    centerPeriodFun (rotationalVectorField f) Ω q = orbitMinimalPeriod (rotationalOrbit f q) := by
  have hγΩ := isPlanarIntegralCurveIn_rotationalOrbit fun t ↦ hV_sub (hmem t)
  rw [centerPeriodFun_def, orbitMinimalPeriod_def]; congr 1; ext T
  refine ⟨fun ⟨hT, δ, hδ, hper⟩ ↦ ⟨hT, ?_⟩, fun ⟨hT, hper⟩ ↦ ⟨hT, rotationalOrbit f q, hγΩ, hper⟩⟩
  have hγc := (isPlanarIntegralCurveIn_rotationalOrbit hmem).continuous
  let S : Set ℝ := {t : ℝ | δ t = rotationalOrbit f q t}
  have hS_open : IsOpen S :=
    isOpen_iff_eventually.mpr fun t₀ (ht₀ : δ t₀ = rotationalOrbit f q t₀) ↦ by
      obtain ⟨K, W, hW_nhds, hLip⟩ :=
        (hX.contDiffAt (hV_open.mem_nhds (hmem t₀))).exists_lipschitzOnWith
      have hδW := (Eventually.of_forall hδ.2.2).and
        (hδ.continuous.continuousAt.preimage_mem_nhds (ht₀ ▸ hW_nhds))
      have hγW := (Eventually.of_forall (hasDerivAt_rotationalOrbit f q)).and
        (hγc.continuousAt.preimage_mem_nhds hW_nhds)
      exact ODE_solution_unique_of_eventually (v := fun _ ↦ rotationalVectorField f)
        (s := fun _ ↦ W) (Eventually.of_forall fun _ ↦ hLip) hδW hγW ht₀
  have hSuniv : S = Set.univ := IsClopen.eq_univ ⟨isClosed_eq hδ.continuous hγc, hS_open⟩
    ⟨0, hδ.1.trans (rotationalOrbit_zero f q).symm⟩
  have huniq : δ = rotationalOrbit f q := funext fun t ↦ (hSuniv.symm ▸ mem_univ t : t ∈ S)
  rwa [← huniq]

/-- Explicit radial-domain theorem: if `U ⊆ ℝ` is open, `0 ∈ U`, `f` is real-analytic on `U`, and
`0 < f z` for all `z ∈ U`, then on `Ω := {q | q.1 ^ 2 + q.2 ^ 2 ∈ U}`, `(0, 0)` is a
non-degenerate planar center of `rotationalVectorField f`, `periodAnnulus = Ω`, and
`centerPeriodFun (rotationalVectorField f) Ω q = 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2)` for all
`q ∈ Ω \ {(0, 0)}`. -/
theorem isNonDegeneratePlanarCenter_rotationalVectorField_of_analyticOnNhd {f : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U) (hf : AnalyticOnNhd ℝ f U)
    (hfpos : ∀ z ∈ U, 0 < f z) :
    let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ∈ U}
    IsOpen Ω ∧ (0, 0) ∈ Ω ∧ AnalyticOnNhd ℝ (rotationalVectorField f) Ω ∧
      IsNonDegeneratePlanarCenter (rotationalVectorField f) Ω (0, 0) ∧
      periodAnnulus (rotationalVectorField f) Ω (0, 0) = Ω ∧
      ∀ q ∈ Ω, q ≠ (0, 0) →
        centerPeriodFun (rotationalVectorField f) Ω q = 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2) := by
  intro Ω
  have hΩ_open : IsOpen Ω := hU.preimage (by fun_prop)
  have h0_mem : (0, 0) ∈ Ω := by simpa [Ω] using h0
  have hX_an : AnalyticOnNhd ℝ (rotationalVectorField f) Ω := analyticOnNhd_rotationalVectorField hf
  have hX_c1 : ContDiffOn ℝ 1 (rotationalVectorField f) Ω :=
    fun z hz ↦ (hX_an z hz).contDiffAt.contDiffWithinAt
  have hper_all : ∀ q ∈ Ω \ {(0, 0)},
      DefinesPeriodicOrbitSurrounding (rotationalVectorField f) Ω (0, 0) q :=
    fun q ⟨hqΩ, hqne⟩ ↦ ⟨rotationalOrbit f q,
      isPlanarIntegralCurveIn_rotationalOrbit (rotationalOrbit_mem_of_sq_mem hqΩ),
      isPeriodicOrbitSurrounding_rotationalOrbit (hfpos _ hqΩ) hqne⟩
  refine ⟨hΩ_open, h0_mem, hX_an,
    ⟨⟨h0_mem, by simp, Ω, Subset.rfl, hΩ_open, h0_mem, hper_all⟩,
      isNonDegenerateSingularPt_rotationalVectorField_zero (hf 0 h0).differentiableAt
        (hfpos 0 h0).ne'⟩,
    Subset.antisymm (periodAnnulus_subset _ _ _)
      (subset_periodAnnulus_of_isOpen hΩ_open Subset.rfl hper_all), fun q hqΩ hqne ↦ ?_⟩
  rw [centerPeriodFun_eq_orbitMinimalPeriod hΩ_open hX_c1
    (isPlanarIntegralCurveIn_rotationalOrbit (rotationalOrbit_mem_of_sq_mem hqΩ)),
    orbitMinimalPeriod_rotationalOrbit (hfpos _ hqΩ) hqne]

/-- Euclidean-disc variant on `Ω := {q | q.1 ^ 2 + q.2 ^ 2 < R}`: in addition to the non-degenerate
center and minimal period formula, every orbit's filled hull remains inside `Ω`. -/
theorem isNonDegeneratePlanarCenter_rotationalVectorField_disc {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℝ f (Metric.ball 0 R))
    (hfpos : ∀ z ∈ Metric.ball 0 R, 0 < f z) :
    let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R}
    IsOpen Ω ∧ (0, 0) ∈ Ω ∧ AnalyticOnNhd ℝ (rotationalVectorField f) Ω ∧
      IsNonDegeneratePlanarCenter (rotationalVectorField f) Ω (0, 0) ∧
      (∀ q ∈ Ω, TauCeti.filledHull (Set.range (rotationalOrbit f q)) ⊆ Ω) ∧
      ∀ q ∈ Ω, q ≠ (0, 0) →
        centerPeriodFun (rotationalVectorField f) Ω q = 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2) := by
  intro Ω
  have hmain := isNonDegeneratePlanarCenter_rotationalVectorField_of_analyticOnNhd
    Metric.isOpen_ball (Metric.mem_ball_self hR) hf hfpos
  have hΩ_eq : Ω = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ∈ Metric.ball (0 : ℝ) R} := by
    ext q; simp [Ω, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ q.1 ^ 2 + q.2 ^ 2)]
  rw [← hΩ_eq] at hmain
  obtain ⟨hΩ_open, h0_mem, hX_an, hcenter, _, hper⟩ := hmain
  refine ⟨hΩ_open, h0_mem, hX_an, hcenter, fun q hq ↦ ?_, hper⟩
  exact (filledHull_range_rotationalOrbit_subset f q).trans
    fun w (hw : w.1 ^ 2 + w.2 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2) ↦
      show w.1 ^ 2 + w.2 ^ 2 < R from lt_of_le_of_lt hw hq

private lemma exists_ball_analyticOnNhd_pos {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hf0 : 0 < f 0) :
    ∃ r > 0, AnalyticOnNhd ℝ f (Metric.ball 0 r) ∧ ∀ z ∈ Metric.ball 0 r, 0 < f z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp <|
    hf.eventually_analyticAt.and (hf.continuousAt.eventually (Ioi_mem_nhds hf0))
  exact ⟨r, hr, fun z hz ↦ (hball z hz).1, fun z hz ↦ (hball z hz).2⟩

/-- If `f` is real-analytic at `0` with `0 < f 0`, then there exists an open neighborhood `Ω` of
`(0, 0)` on which `rotationalVectorField f` is real-analytic, `(0, 0)` is a non-degenerate planar
center of `rotationalVectorField f` in `Ω`, and
`centerPeriodFun (rotationalVectorField f) Ω q = 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2)` for all
`q ∈ Ω \ {(0, 0)}`. -/
theorem isNonDegeneratePlanarCenter_rotationalVectorField {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : 0 < f 0) :
    ∃ Ω : Set (ℝ × ℝ), IsOpen Ω ∧ (0, 0) ∈ Ω ∧ AnalyticOnNhd ℝ (rotationalVectorField f) Ω ∧
      IsNonDegeneratePlanarCenter (rotationalVectorField f) Ω (0, 0) ∧
      ∀ q ∈ Ω, q ≠ (0, 0) →
        centerPeriodFun (rotationalVectorField f) Ω q = 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2) := by
  obtain ⟨r, hr, hf_an, hf_pos⟩ := exists_ball_analyticOnNhd_pos hf hf0
  obtain ⟨hΩ_open, h0_mem, hX_an, hcenter, _, hper⟩ :=
    isNonDegeneratePlanarCenter_rotationalVectorField_disc hr hf_an hf_pos
  exact ⟨{q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < r}, hΩ_open, h0_mem, hX_an, hcenter, hper⟩

/-- For any open neighborhood `Ω` of `(0, 0)` and `f` real-analytic at `0` with `0 < f 0`,
`(0, 0)` is a non-degenerate planar center of `rotationalVectorField f` in `Ω`, with minimal
period `2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2)` on a punctured neighborhood of `(0, 0)`. -/
theorem isNonDegeneratePlanarCenter_rotationalVectorField_of_isOpen {f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (h0 : (0, 0) ∈ Ω)
    (hf : AnalyticAt ℝ f 0) (hf0 : 0 < f 0) :
    IsNonDegeneratePlanarCenter (rotationalVectorField f) Ω (0, 0) ∧
      ∀ᶠ q in 𝓝[≠] (0, 0),
        centerPeriodFun (rotationalVectorField f) Ω q = 2 * Real.pi / f (q.1 ^ 2 + q.2 ^ 2) := by
  obtain ⟨r₁, hr₁, hf_an, hf_pos⟩ := exists_ball_analyticOnNhd_pos hf hf0
  obtain ⟨δ, hδ, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ (0, 0) h0
  set R : ℝ := min r₁ (δ ^ 2)
  have hR : 0 < R := lt_min hr₁ (sq_pos_of_pos hδ)
  let D : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R}
  have hD_Ω : D ⊆ Ω := fun q hq ↦ hball_Ω <| by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    simp only [sub_zero, Real.norm_eq_abs]
    have hqR : q.1 ^ 2 + q.2 ^ 2 < δ ^ 2 := lt_of_lt_of_le hq (min_le_right _ _)
    have hq1 : |q.1| < δ := Real.sqrt_sq_eq_abs q.1 ▸ Real.sqrt_sq hδ.le ▸
      Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg q.2])
    have hq2 : |q.2| < δ := Real.sqrt_sq_eq_abs q.2 ▸ Real.sqrt_sq hδ.le ▸
      Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg q.1])
    exact max_lt hq1 hq2
  have hf_an_R : AnalyticOnNhd ℝ f (Metric.ball 0 R) :=
    hf_an.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hf_pos_R : ∀ z ∈ Metric.ball 0 R, 0 < f z :=
    fun z hz ↦ hf_pos z (Metric.ball_subset_ball (min_le_left _ _) hz)
  obtain ⟨hD_open, hD_0, hX_an, hD_center, _, _⟩ :=
    isNonDegeneratePlanarCenter_rotationalVectorField_disc hR hf_an_R hf_pos_R
  have hX_c1 : ContDiffOn ℝ 1 (rotationalVectorField f) D :=
    fun z hz ↦ (hX_an z hz).contDiffAt.contDiffWithinAt
  refine ⟨hD_center.mono_domain hD_Ω, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hD_open.mem_nhds hD_0] with q hqD hqne
  have hmem : ∀ t, rotationalOrbit f q t ∈ D := fun t ↦ by
    change (rotationalOrbit f q t).1 ^ 2 + (rotationalOrbit f q t).2 ^ 2 < R
    rwa [rotationalOrbit_sq_norm]
  have hq_ball : q.1 ^ 2 + q.2 ^ 2 ∈ Metric.ball (0 : ℝ) R := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ q.1 ^ 2 + q.2 ^ 2)] using hqD
  rw [centerPeriodFun_eq_orbitMinimalPeriod_of_local_contDiff hD_open hD_Ω hX_c1 hmem,
    orbitMinimalPeriod_rotationalOrbit (hf_pos_R _ hq_ball) hqne]

private lemma exists_openPartialHomeomorph_at_zero {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hg0 : g 0 = 0) (hg' : deriv g 0 ≠ 0) {s : Set ℝ} (hs : s ∈ 𝓝 0) :
    ∃ Θ : OpenPartialHomeomorph ℝ ℝ, ⇑Θ = g ∧ 0 ∈ Θ.source ∧ 0 ∈ Θ.target ∧ Θ.source ⊆ s ∧
      Θ.symm 0 = 0 ∧ AnalyticOnNhd ℝ Θ.symm Θ.target := by
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv g 0) hg')
  have hL : fderiv ℝ g 0 = (L : ℝ →L[ℝ] ℝ) := by
    rw [hg.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]; ext; simp [L, smul_eq_mul]
  obtain ⟨Θ, hΘ, h0_src, hsrc_sub, _, hΘ_symm_an⟩ := hg.exists_openPartialHomeomorph hL hs
  have h0_eq : Θ 0 = 0 := by rw [hΘ, hg0]
  have h0_tgt : (0 : ℝ) ∈ Θ.target := h0_eq ▸ Θ.map_source h0_src
  exact ⟨Θ, hΘ, h0_src, h0_tgt, hsrc_sub, by calc Θ.symm 0 = Θ.symm (Θ 0) := by rw [h0_eq]
    _ = 0 := Θ.left_inv h0_src, hΘ_symm_an⟩

private lemma eventually_left_inv_and_deriv_of_right_inv {f F_inv : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : 0 < f 0) (hFinv_an : AnalyticAt ℝ F_inv 0)
    (hFinv_0 : F_inv 0 = 0)
    (hFinv_right : ∀ᶠ E in 𝓝 0, rotationalEnergyPrimitive f (F_inv E) = E) :
    deriv F_inv 0 = 2 / f 0 ∧ (∀ᶠ z in 𝓝 0, F_inv (rotationalEnergyPrimitive f z) = z) ∧
      (∀ᶠ E in 𝓝 0, deriv F_inv E = 2 / f (F_inv E)) := by
  set F : ℝ → ℝ := rotationalEnergyPrimitive f
  have hF_deriv0' : HasDerivAt F ((1 / 2 : ℝ) * f 0) (F_inv 0) := by
    simpa [hFinv_0] using hasDerivAt_rotationalEnergyPrimitive_zero hf
  have hprod0 := (hF_deriv0'.comp 0 hFinv_an.differentiableAt.hasDerivAt).unique
    ((hasDerivAt_id' 0).congr_of_eventuallyEq hFinv_right)
  have hd0 : deriv F_inv 0 = 2 / f 0 := by field_simp [hf0.ne']; linarith
  have hd0_ne : deriv F_inv 0 ≠ 0 := by rw [hd0]; positivity
  obtain ⟨Ψ, hΨ, _, h0_tgt, _, hΨ_0, hΨ_symm_an⟩ :=
    exists_openPartialHomeomorph_at_zero hFinv_an hFinv_0 hd0_ne Filter.univ_mem
  have hleft : ∀ᶠ z in 𝓝 0, F_inv (F z) = z := by
    have h_ten : Tendsto Ψ.symm (𝓝 0) (𝓝 0) := by
      simpa [hΨ_0] using (hΨ_symm_an 0 h0_tgt).continuousAt.tendsto
    filter_upwards [Ψ.open_target.mem_nhds h0_tgt, h_ten.eventually hFinv_right] with z hz hFz
    have hFinv_symm : F_inv (Ψ.symm z) = z := by rw [← hΨ]; exact Ψ.right_inv hz
    rw [hFinv_symm] at hFz; rw [hFz, hFinv_symm]
  have hderiv : ∀ᶠ E in 𝓝 0, deriv F_inv E = 2 / f (F_inv E) := by
    have h_ten : Tendsto F_inv (𝓝 0) (𝓝 0) := by simpa [hFinv_0] using hFinv_an.continuousAt.tendsto
    have hF_ev := h_ten.eventually ((eventually_hasDerivAt_rotationalEnergyPrimitive hf).and
      (hf.continuousAt.eventually (Ioi_mem_nhds hf0)))
    obtain ⟨U, hU_mem, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp hFinv_right
    filter_upwards [hU_open.mem_nhds h0U, hF_ev, hFinv_an.eventually_analyticAt] with E hEU
      ⟨hFd, hfposE⟩ hFinvE
    have heq := (hFd.comp E hFinvE.differentiableAt.hasDerivAt).unique <|
      (hasDerivAt_id' E).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_open.mem_nhds hEU) hU_mem)
    field_simp [hfposE.ne']; linarith
  exact ⟨hd0, hleft, hderiv⟩

/-- If `f` is real-analytic at `0` with `0 < f 0`, `rotationalEnergyPrimitive f` admits a local
real-analytic inverse `F_inv` at `0` with `F_inv 0 = 0`, `deriv F_inv 0 = 2 / f 0`, left/right
inverse identities near `0`, and `deriv F_inv E = 2 / f (F_inv E)` near `0`. -/
theorem exists_analyticAt_inv_rotationalEnergyPrimitive {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : 0 < f 0) :
    ∃ F_inv : ℝ → ℝ, AnalyticAt ℝ F_inv 0 ∧ F_inv 0 = 0 ∧ deriv F_inv 0 = 2 / f 0 ∧
      (∀ᶠ z in 𝓝 0, F_inv (rotationalEnergyPrimitive f z) = z) ∧
      (∀ᶠ E in 𝓝 0, rotationalEnergyPrimitive f (F_inv E) = E) ∧
      (∀ᶠ E in 𝓝 0, deriv F_inv E = 2 / f (F_inv E)) := by
  obtain ⟨Θ, hΘ, _, h0_tgt, _, h0_inv, hΘ_symm_an⟩ :=
    exists_openPartialHomeomorph_at_zero (analyticAt_rotationalEnergyPrimitive hf)
      (rotationalEnergyPrimitive_zero f) (deriv_rotationalEnergyPrimitive_zero_pos hf hf0).ne'
      Filter.univ_mem
  have hright : ∀ᶠ E in 𝓝 0, rotationalEnergyPrimitive f (Θ.symm E) = E := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with E hE
    rw [← hΘ]; exact Θ.right_inv hE
  obtain ⟨hd0, hleft, hderiv⟩ :=
    eventually_left_inv_and_deriv_of_right_inv hf hf0 (hΘ_symm_an 0 h0_tgt) h0_inv hright
  exact ⟨Θ.symm, hΘ_symm_an 0 h0_tgt, h0_inv, hd0, hleft, hright, hderiv⟩

/-- Energy-period formula: for open `Ω` containing `(0, 0)` and local analytic inverse `F_inv` of
`rotationalEnergyPrimitive f` at `0`, on a punctured neighborhood of `(0, 0)` with
`E = rotationalHamiltonian f q`, `centerPeriodFun (rotationalVectorField f) Ω q` equals both
`Real.pi * deriv F_inv E` and `Real.pi / deriv (rotationalEnergyPrimitive f) (F_inv E)`. -/
theorem centerPeriodFun_rotationalVectorField_eq_deriv_inv {f : ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {F_inv : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hf0 : 0 < f 0) (hΩ : IsOpen Ω) (h0 : (0, 0) ∈ Ω)
    (hFinv_an : AnalyticAt ℝ F_inv 0) (hFinv_0 : F_inv 0 = 0)
    (hFinv_right : ∀ᶠ E in 𝓝 0, rotationalEnergyPrimitive f (F_inv E) = E) :
    ∀ᶠ q in 𝓝[≠] (0, 0),
      centerPeriodFun (rotationalVectorField f) Ω q =
        Real.pi * deriv F_inv (rotationalHamiltonian f q) ∧
      centerPeriodFun (rotationalVectorField f) Ω q =
        Real.pi / deriv (rotationalEnergyPrimitive f) (F_inv (rotationalHamiltonian f q)) := by
  obtain ⟨_, hleft, hderiv_inv⟩ :=
    eventually_left_inv_and_deriv_of_right_inv hf hf0 hFinv_an hFinv_0 hFinv_right
  have hper := (isNonDegeneratePlanarCenter_rotationalVectorField_of_isOpen hΩ h0 hf hf0).2
  have hsq_tend : Tendsto (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) (𝓝[≠] (0, 0)) (𝓝 0) := by
    have hrad_cont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
    simpa using (hrad_cont.continuousAt (x := (0, 0))).tendsto.mono_left nhdsWithin_le_nhds
  have hH_tend : Tendsto (rotationalHamiltonian f) (𝓝[≠] (0, 0)) (𝓝 0) := by
    simpa [rotationalHamiltonian_apply] using
      (analyticAt_rotationalHamiltonian hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq_left : ∀ᶠ q in 𝓝[≠] (0, 0),
      F_inv (rotationalHamiltonian f q) = q.1 ^ 2 + q.2 ^ 2 := by
    filter_upwards [hsq_tend.eventually hleft] with q hq
    simpa [rotationalHamiltonian_apply] using hq
  have hq_derivF := hsq_tend.eventually ((eventually_hasDerivAt_rotationalEnergyPrimitive hf).and
    (hf.continuousAt.eventually (Ioi_mem_nhds hf0)))
  filter_upwards [hper, hq_left, hH_tend.eventually hderiv_inv, hq_derivF] with q hperq hleftq
    hderivq ⟨hFd, hfposq⟩
  refine ⟨by rw [hperq, hderivq, hleftq]; field_simp [hfposq.ne'],
    by rw [hperq, hleftq, hFd.deriv]; field_simp [hfposq.ne']⟩

/-- Level sets of `rotationalHamiltonian f` inside `{q | q.1 ^ 2 + q.2 ^ 2 < R}` coincide with
the circular orbits `Set.range (rotationalOrbit f (Real.sqrt z₀, 0))`. -/
theorem levelSet_rotationalHamiltonian_eq_range_rotationalOrbit {f : ℝ → ℝ} {R z₀ : ℝ}
    (hR : 0 < R) (hf_cont : ContinuousOn f (Metric.ball 0 R))
    (hf_pos : ∀ z ∈ Metric.ball 0 R, 0 < f z) (hz₀ : z₀ ∈ Ioo 0 R) :
    {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ∧
        rotationalHamiltonian f q = rotationalEnergyPrimitive f z₀} =
      Set.range (rotationalOrbit f (Real.sqrt z₀, 0)) := by
  set F : ℝ → ℝ := rotationalEnergyPrimitive f
  have hIco_sub : Ico 0 R ⊆ Metric.ball (0 : ℝ) R := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hz.1]; exact hz.2
  have hF_deriv : ∀ z ∈ Ico 0 R, HasDerivAt F ((1 / 2 : ℝ) * f z) z := fun z hz ↦
    hasDerivAt_rotationalEnergyPrimitive_of_continuousOn Metric.isOpen_ball hf_cont
      ((convex_ball (0 : ℝ) R).ordConnected.uIcc_subset (Metric.mem_ball_self hR) (hIco_sub hz))
  have hF_mono : StrictMonoOn F (Ico 0 R) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 R)
      (fun z hz ↦ (hF_deriv z hz).continuousAt.continuousWithinAt) fun z hz ↦ by
        rw [interior_Ico] at hz
        rw [(hF_deriv z (Ioo_subset_Ico_self hz)).deriv]
        exact mul_pos (by norm_num) (hf_pos z (hIco_sub (Ioo_subset_Ico_self hz)))
  have hz₀_sq : (Real.sqrt z₀) ^ 2 + (0 : ℝ) ^ 2 = z₀ := by
    rw [Real.sq_sqrt hz₀.1.le, sq, zero_mul, add_zero]
  have hz₀_ne : ((Real.sqrt z₀, (0 : ℝ)) : ℝ × ℝ) ≠ (0, 0) := fun h ↦ by
    have h1 := congrArg Prod.fst h; simp only [Real.sqrt_eq_zero'] at h1; linarith [hz₀.1]
  have hf_z₀_pos : 0 < f ((Real.sqrt z₀) ^ 2 + (0 : ℝ) ^ 2) := by
    rw [hz₀_sq]; exact hf_pos z₀ (hIco_sub (Ioo_subset_Ico_self hz₀))
  ext q; constructor
  · rintro ⟨hqR, hHq⟩
    have hsq : q.1 ^ 2 + q.2 ^ 2 = z₀ :=
      hF_mono.injOn ⟨by positivity, hqR⟩ (Ioo_subset_Ico_self hz₀)
        (by simpa [F, rotationalHamiltonian_apply] using hHq)
    exact exists_rotationalOrbit_eq_of_sq_eq hf_z₀_pos.ne' hz₀_ne (hsq.trans hz₀_sq.symm)
  · rintro ⟨t, rfl⟩
    have hsq := (rotationalOrbit_sq_norm f (Real.sqrt z₀, 0) t).trans hz₀_sq
    exact ⟨by rw [hsq]; exact hz₀.2, by rw [rotationalHamiltonian_apply, hsq]⟩

/-- Iso-energy uniqueness: if `f` and `g` are real-analytic at `0`, `F_inv` and `G_inv` are
local analytic right-inverses of `rotationalEnergyPrimitive f` and `rotationalEnergyPrimitive g`
at `0`, and `E ↦ Real.pi * deriv F_inv E` and `E ↦ Real.pi * deriv G_inv E` agree on `𝓝[>] 0`,
then `F_inv =ᶠ[𝓝 0] G_inv`, `rotationalEnergyPrimitive f =ᶠ[𝓝 0] rotationalEnergyPrimitive g`,
`f =ᶠ[𝓝 0] g`, and `rotationalVectorField f =ᶠ[𝓝 (0, 0)] rotationalVectorField g`. -/
theorem rotationalVectorField_eventuallyEq_of_energyPeriod_eq {f g F_inv G_inv : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hFinv_an : AnalyticAt ℝ F_inv 0) (hFinv_0 : F_inv 0 = 0)
    (hFinv_right : ∀ᶠ E in 𝓝 0, rotationalEnergyPrimitive f (F_inv E) = E)
    (hGinv_an : AnalyticAt ℝ G_inv 0) (hGinv_0 : G_inv 0 = 0)
    (hGinv_right : ∀ᶠ E in 𝓝 0, rotationalEnergyPrimitive g (G_inv E) = E)
    (hT : (fun E ↦ Real.pi * deriv F_inv E) =ᶠ[𝓝[>] 0] fun E ↦ Real.pi * deriv G_inv E) :
    F_inv =ᶠ[𝓝 0] G_inv ∧
      rotationalEnergyPrimitive f =ᶠ[𝓝 0] rotationalEnergyPrimitive g ∧
      f =ᶠ[𝓝 0] g ∧
      rotationalVectorField f =ᶠ[𝓝 (0, 0)] rotationalVectorField g := by
  have hderiv_gt : deriv F_inv =ᶠ[𝓝[>] 0] deriv G_inv :=
    hT.mono fun _ hE ↦ mul_left_cancel₀ Real.pi_ne_zero hE
  have hderiv_eq : deriv F_inv =ᶠ[𝓝 0] deriv G_inv :=
    (hFinv_an.deriv.frequently_eq_iff_eventually_eq hGinv_an.deriv).mp
      (hderiv_gt.frequently.filter_mono (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))
  have hinv_eq : F_inv =ᶠ[𝓝 0] G_inv := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp <|
      hFinv_an.eventually_analyticAt.and (hGinv_an.eventually_analyticAt.and hderiv_eq)
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) <|
      Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℝ) r).isPreconnected
        (fun E hE ↦ (hball E hE).1.differentiableAt.differentiableWithinAt)
        (fun E hE ↦ (hball E hE).2.1.differentiableAt.differentiableWithinAt)
        (fun E hE ↦ (hball E hE).2.2) (Metric.mem_ball_self hr) (hFinv_0.trans hGinv_0.symm)
  have hF_eq_G : rotationalEnergyPrimitive f =ᶠ[𝓝 0] rotationalEnergyPrimitive g := by
    have hF_deriv0' : HasDerivAt (rotationalEnergyPrimitive f) ((1 / 2 : ℝ) * f 0) (F_inv 0) := by
      simpa [hFinv_0] using hasDerivAt_rotationalEnergyPrimitive_zero hf
    have hFinv_deriv0 : deriv F_inv 0 ≠ 0 := right_ne_zero_of_mul_eq_one <|
      (hF_deriv0'.comp 0 hFinv_an.differentiableAt.hasDerivAt).unique
        ((hasDerivAt_id' 0).congr_of_eventuallyEq hFinv_right)
    obtain ⟨Ψ, hΨ, _, h0_tgt, _, hΨ_0, hΨ_symm_an⟩ :=
      exists_openPartialHomeomorph_at_zero hFinv_an hFinv_0 hFinv_deriv0 Filter.univ_mem
    have h_ten : Tendsto Ψ.symm (𝓝 0) (𝓝 0) := by
      simpa [hΨ_0] using (hΨ_symm_an 0 h0_tgt).continuousAt.tendsto
    filter_upwards [Ψ.open_target.mem_nhds h0_tgt, h_ten.eventually hFinv_right,
      h_ten.eventually hGinv_right, h_ten.eventually hinv_eq] with z hz hFz hGz hFG
    have hz_eq : F_inv (Ψ.symm z) = z := by rw [← hΨ]; exact Ψ.right_inv hz
    calc rotationalEnergyPrimitive f z
        = rotationalEnergyPrimitive f (F_inv (Ψ.symm z)) := by rw [hz_eq]
      _ = rotationalEnergyPrimitive g (G_inv (Ψ.symm z)) := hFz.trans hGz.symm
      _ = rotationalEnergyPrimitive g z := by rw [← hFG, hz_eq]
  have hf_eq_g : f =ᶠ[𝓝 0] g := by
    filter_upwards [eventually_hasDerivAt_rotationalEnergyPrimitive hf,
      eventually_hasDerivAt_rotationalEnergyPrimitive hg, hF_eq_G.deriv] with z hfz hgz hder
    have hmul : (1 / 2 : ℝ) * f z = (1 / 2 : ℝ) * g z := by rw [← hfz.deriv, ← hgz.deriv, hder]
    linarith
  have hX_eq : rotationalVectorField f =ᶠ[𝓝 (0, 0)] rotationalVectorField g := by
    have hrad_cont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
    have hrad : Tendsto (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) (𝓝 (0, 0)) (𝓝 0) := by
      simpa using (hrad_cont.continuousAt (x := (0, 0))).tendsto
    filter_upwards [hrad.eventually hf_eq_g] with q hq
    simp only [rotationalVectorField_apply, hq]
  exact ⟨hinv_eq, hF_eq_G, hf_eq_g, hX_eq⟩

end MainRotationalTheorems

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

section BenchmarkWitnesses

/-- Positive witness: the harmonic oscillator `rotationalVectorField (fun _ ↦ 1)` has a global
non-degenerate center at `(0, 0)` on `Set.univ`, with `periodAnnulus = Set.univ` and constant
minimal period `2 * Real.pi` at every `q ≠ (0, 0)`. -/
theorem isNonDegeneratePlanarCenter_rotationalVectorField_one :
    IsNonDegeneratePlanarCenter (rotationalVectorField (fun _ ↦ (1 : ℝ))) Set.univ (0, 0) ∧
      periodAnnulus (rotationalVectorField (fun _ ↦ (1 : ℝ))) Set.univ (0, 0) = Set.univ ∧
      ∀ q : ℝ × ℝ, q ≠ (0, 0) →
        centerPeriodFun (rotationalVectorField (fun _ ↦ (1 : ℝ))) Set.univ q = 2 * Real.pi := by
  have hmain := isNonDegeneratePlanarCenter_rotationalVectorField_of_analyticOnNhd
    (f := fun _ : ℝ ↦ (1 : ℝ)) isOpen_univ (mem_univ 0)
    (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ zero_lt_one)
  have hΩ_univ : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ∈ (Set.univ : Set ℝ)} = Set.univ := by ext; simp
  rw [hΩ_univ] at hmain
  obtain ⟨_, _, _, hcenter, hann, hper⟩ := hmain
  exact ⟨hcenter, hann, fun q hq ↦ by simpa using hper q (mem_univ q) hq⟩

/-- Closed-form radial energy primitive `F(z) = z / 2 + z² / 4` for `f z = 1 + z`. -/
theorem rotationalEnergyPrimitive_one_add (z : ℝ) :
    rotationalEnergyPrimitive (fun s : ℝ ↦ 1 + s) z = (1 / 2 : ℝ) * z + (1 / 4 : ℝ) * z ^ 2 := by
  rw [rotationalEnergyPrimitive_def,
    intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun s : ℝ ↦ s)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul, mul_one, zero_pow (two_ne_zero)]; ring

/-- Positive witness: the anharmonic cubic rotational vector field `rotationalVectorField (1 + ·)`
has a non-degenerate center at `(0, 0)` on `Ω := {q | 0 < 1 + (q.1 ^ 2 + q.2 ^ 2)}` with
radial minimal period `2 * Real.pi / (1 + (q.1 ^ 2 + q.2 ^ 2))`, energy primitive inverse
`E ↦ Real.sqrt (1 + 4 * E) - 1` real-analytic on `Ioo (-1 / 4) (1 / 4)`, and energy-period
function `2 * Real.pi / Real.sqrt (1 + 4 * E)`. -/
theorem isNonDegeneratePlanarCenter_rotationalVectorField_one_add :
    let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < 1 + (q.1 ^ 2 + q.2 ^ 2)}
    IsNonDegeneratePlanarCenter (rotationalVectorField (fun z : ℝ ↦ 1 + z)) Ω (0, 0) ∧
      (∀ q ∈ Ω, q ≠ (0, 0) →
        centerPeriodFun (rotationalVectorField (fun z : ℝ ↦ 1 + z)) Ω q =
          2 * Real.pi / (1 + (q.1 ^ 2 + q.2 ^ 2))) ∧
      (∀ q ∈ Ω, q ≠ (0, 0) →
        centerPeriodFun (rotationalVectorField (fun z : ℝ ↦ 1 + z)) Ω q =
          2 * Real.pi / Real.sqrt (1 + 4 * rotationalHamiltonian (fun z : ℝ ↦ 1 + z) q)) ∧
      AnalyticOnNhd ℝ (fun E : ℝ ↦ Real.sqrt (1 + 4 * E) - 1) (Ioo (-1 / 4 : ℝ) (1 / 4)) ∧
      (∀ E ∈ Ioo (-1 / 4 : ℝ) (1 / 4),
        rotationalEnergyPrimitive (fun z : ℝ ↦ 1 + z) (Real.sqrt (1 + 4 * E) - 1) = E ∧
        Real.pi * deriv (fun e : ℝ ↦ Real.sqrt (1 + 4 * e) - 1) E =
          2 * Real.pi / Real.sqrt (1 + 4 * E)) := by
  intro Ω
  let U : Set ℝ := Ioi (-1 : ℝ)
  have hf_an : AnalyticOnNhd ℝ (fun z : ℝ ↦ 1 + z) U := fun _ _ ↦ analyticAt_const.add analyticAt_id
  have hf_pos : ∀ z ∈ U, (0 : ℝ) < 1 + z := fun z hz ↦ by linarith [mem_Ioi.mp hz]
  have h0U : (0 : ℝ) ∈ U := by change (-1 : ℝ) < 0; norm_num
  have hmain := isNonDegeneratePlanarCenter_rotationalVectorField_of_analyticOnNhd
    isOpen_Ioi h0U hf_an hf_pos
  have hΩ_eq : Ω = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ∈ U} := by
    ext q; change (0 < 1 + (q.1 ^ 2 + q.2 ^ 2)) ↔ (-1 < q.1 ^ 2 + q.2 ^ 2)
    constructor <;> intro h <;> linarith
  rw [← hΩ_eq] at hmain
  obtain ⟨_, _, _, hcenter, _, hper⟩ := hmain
  have hper_ham : ∀ q ∈ Ω, q ≠ (0, 0) →
      centerPeriodFun (rotationalVectorField (fun z : ℝ ↦ 1 + z)) Ω q =
        2 * Real.pi / Real.sqrt (1 + 4 * rotationalHamiltonian (fun z : ℝ ↦ 1 + z) q) := by
    intro q hq hqne
    rw [hper q hq hqne, rotationalHamiltonian_apply, rotationalEnergyPrimitive_one_add]
    have hsq_eq : 1 + 4 * ((1 / 2 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) +
        (1 / 4 : ℝ) * (q.1 ^ 2 + q.2 ^ 2) ^ 2) = (1 + (q.1 ^ 2 + q.2 ^ 2)) ^ 2 := by ring
    rw [hsq_eq, Real.sqrt_sq (by positivity)]
  have hsqrt_an : AnalyticOnNhd ℝ (fun E : ℝ ↦ Real.sqrt (1 + 4 * E) - 1)
      (Ioo (-1 / 4 : ℝ) (1 / 4)) := by
    have hpow := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).analyticOnNhd
    intro E hE
    have hmem : 4 * E ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one,
        abs_lt]; constructor <;> linarith [hE.1, hE.2]
    have hcomp : AnalyticAt ℝ (fun e : ℝ ↦ (1 + 4 * e) ^ (1 / 2 : ℝ) - 1) E :=
      ((hpow (4 * E) hmem).comp (analyticAt_const.mul analyticAt_id)).sub analyticAt_const
    refine hcomp.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hE] with e _ using Real.sqrt_eq_rpow (1 + 4 * e) ▸ rfl
  have hE_eq : ∀ E ∈ Ioo (-1 / 4 : ℝ) (1 / 4),
      rotationalEnergyPrimitive (fun z : ℝ ↦ 1 + z) (Real.sqrt (1 + 4 * E) - 1) = E ∧
      Real.pi * deriv (fun e : ℝ ↦ Real.sqrt (1 + 4 * e) - 1) E =
        2 * Real.pi / Real.sqrt (1 + 4 * E) := fun E hE ↦ by
    have hpos : 0 < 1 + 4 * E := by linarith [hE.1]
    refine ⟨?_, ?_⟩
    · rw [rotationalEnergyPrimitive_one_add]
      have hsq : (Real.sqrt (1 + 4 * E)) ^ 2 = 1 + 4 * E := Real.sq_sqrt hpos.le
      linarith [show (1 / 2 : ℝ) * (Real.sqrt (1 + 4 * E) - 1) +
          (1 / 4 : ℝ) * (Real.sqrt (1 + 4 * E) - 1) ^ 2 =
          ((Real.sqrt (1 + 4 * E)) ^ 2 - 1) / 4 by ring]
    · have hlin : HasDerivAt (fun e : ℝ ↦ 1 + 4 * e) 4 E := by
        simpa using ((hasDerivAt_id' E).const_mul 4).const_add (1 : ℝ)
      have hsqd : HasDerivAt (fun e : ℝ ↦ Real.sqrt (1 + 4 * e) - 1)
          ((1 / (2 * Real.sqrt (1 + 4 * E))) * 4) E :=
        ((Real.hasDerivAt_sqrt hpos.ne').comp E hlin).sub_const 1
      rw [hsqd.deriv]
      have hsqrt_ne : Real.sqrt (1 + 4 * E) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsqrt_ne]; ring
  exact ⟨hcenter, hper, hper_ham, hsqrt_an, hE_eq⟩

/-- Sharpness witness: `(0, 0)` is a singular point of `rotationalVectorField id`. -/
theorem isPlanarSingularPt_rotationalVectorField_id_zero :
    IsPlanarSingularPt (rotationalVectorField id) (0, 0) := by simp

/-- Sharpness witness: `rotationalVectorField id` has vanishing Jacobian determinant at `(0, 0)`. -/
theorem planarJacobianDet_rotationalVectorField_id_zero :
    planarJacobianDet (rotationalVectorField id) (0, 0) = 0 := by
  simpa using planarJacobianDet_rotationalVectorField_zero (f := id) differentiableAt_id

/-- Sharpness witness: `(0, 0)` is a degenerate singular point of `rotationalVectorField id`. -/
theorem not_isNonDegenerateSingularPt_rotationalVectorField_id_zero :
    ¬ IsNonDegenerateSingularPt (rotationalVectorField id) (0, 0) := by
  simp [planarJacobianDet_rotationalVectorField_id_zero]

/-- Sharpness witness: `rotationalVectorField id` has no non-degenerate center at `(0, 0)`. -/
theorem not_isNonDegeneratePlanarCenter_rotationalVectorField_id_zero (Ω : Set (ℝ × ℝ)) :
    ¬ IsNonDegeneratePlanarCenter (rotationalVectorField id) Ω (0, 0) :=
  fun hc ↦ not_isNonDegenerateSingularPt_rotationalVectorField_id_zero hc.2

/-- Sharpness witness: `(0, 0)` is a degenerate planar center of `rotationalVectorField id`. -/
theorem isPlanarCenter_rotationalVectorField_id_univ :
    IsPlanarCenter (rotationalVectorField id) Set.univ (0, 0) :=
  ⟨mem_univ _, isPlanarSingularPt_rotationalVectorField_id_zero, Set.univ, Subset.rfl, isOpen_univ,
    mem_univ _, fun q hq ↦ ⟨rotationalOrbit id q,
      isPlanarIntegralCurveIn_rotationalOrbit fun _ ↦ mem_univ _,
      isPeriodicOrbitSurrounding_rotationalOrbit (sq_sum_pos_of_ne_zero hq.2) hq.2⟩⟩

end BenchmarkWitnesses

end Dynamics
