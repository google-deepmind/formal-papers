module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Exterior Herglotz Transform: Definitions, Basic Properties, and Privalov Regularity

Core definitions, holomorphicity, Laurent series expansion, boundary integral, Privalov
non-tangential and Hölder estimates, continuous extension, and real-part recovery for the
exterior Herglotz transform on `(Metric.closedBall 0 1)ᶜ`.

## Main declarations

- `Complex.circleFourierCoeff`, `Complex.exteriorHerglotz`, `Complex.exteriorHerglotzBdry`,
  `Complex.exteriorHerglotzExt`, `Complex.tangentialDeriv`, `Complex.interiorHerglotz`,
  `Complex.interiorHerglotzBdry`, `Complex.interiorHerglotzExt`, `Complex.oneSidedDirichletKernel`.
- `Complex.differentiableOn_exteriorHerglotz`, `Complex.analyticOnNhd_exteriorHerglotz`,
  `Complex.exteriorHerglotz_add`, `Complex.exteriorHerglotz_smul`,
  `Complex.exteriorHerglotz_const`, `Complex.tendsto_exteriorHerglotz_cobounded`,
  `Complex.hasSum_exteriorHerglotz`, `Complex.exteriorHerglotz_laurentPoly`.
- `Complex.norm_exteriorHerglotz_sub_bdry_le`, `Complex.norm_exteriorHerglotzBdry_sub_le`,
  `Complex.norm_exteriorHerglotzBdry_le`, `Complex.continuousOn_exteriorHerglotzExt`,
  `Complex.isBounded_exteriorHerglotz_compl_closedBall`, `Complex.re_exteriorHerglotzBdry_eq`.
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Real Set Topology
open scoped Real

namespace Complex

/-! ### Core Definitions -/

section Defs

/-- The `k`-th Fourier coefficient of a function `f : ℂ → ℂ` on the unit circle,
`(2π)⁻¹ ∫_0^{2π} f(e^{iθ}) e^{-ikθ} dθ`. -/
noncomputable def circleFourierCoeff (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
      (Complex.exp (Complex.I * θ)) ^ (-k)

/-- Definitional formula for `Complex.circleFourierCoeff`. -/
theorem circleFourierCoeff_def (f : ℂ → ℂ) (k : ℤ) :
    circleFourierCoeff f k = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-k) := rfl

/-- The exterior Herglotz transform of `f : ℂ → ℂ` at `z : ℂ`,
`(2π)⁻¹ ∫_0^{2π} f(e^{iθ}) (z + e^{iθ}) / (z - e^{iθ}) dθ`. -/
noncomputable def exteriorHerglotz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
      ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ)))

/-- Definitional formula for `Complex.exteriorHerglotz`. -/
theorem exteriorHerglotz_def (f : ℂ → ℂ) (z : ℂ) :
    exteriorHerglotz f z = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
        ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) := rfl

/-- The boundary integral value of the exterior Herglotz transform at `η : ℂ`,
`f η + (2π)⁻¹ ∫_0^{2π} (f(e^{iθ}) - f η) (η + e^{iθ}) / (η - e^{iθ}) dθ`. -/
noncomputable def exteriorHerglotzBdry (f : ℂ → ℂ) (η : ℂ) : ℂ :=
  f η + (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
      ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))

/-- Definitional formula for `Complex.exteriorHerglotzBdry`. -/
theorem exteriorHerglotzBdry_def (f : ℂ → ℂ) (η : ℂ) :
    exteriorHerglotzBdry f η = f η + (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
        ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ))) := rfl

/-- The continuous extension of `Complex.exteriorHerglotz` to `(Metric.ball 0 1)ᶜ`, agreeing with
`exteriorHerglotz` on `(Metric.closedBall 0 1)ᶜ` and with `exteriorHerglotzBdry` on
`Metric.sphere 0 1`. -/
noncomputable def exteriorHerglotzExt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 1 < ‖z‖ then exteriorHerglotz f z else exteriorHerglotzBdry f z

/-- Definitional formula for `Complex.exteriorHerglotzExt`. -/
theorem exteriorHerglotzExt_def (f : ℂ → ℂ) (z : ℂ) :
    exteriorHerglotzExt f z =
      if 1 < ‖z‖ then exteriorHerglotz f z else exteriorHerglotzBdry f z := rfl

@[simp, grind =] theorem exteriorHerglotzExt_of_one_lt_norm (f : ℂ → ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    exteriorHerglotzExt f z = exteriorHerglotz f z := ite_eq_left hz

@[simp, grind =] theorem exteriorHerglotzExt_of_norm_le_one (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    exteriorHerglotzExt f z = exteriorHerglotzBdry f z := ite_eq_right (not_lt.mpr hz)

/-- The tangential (angular) derivative `D_τ g (ζ) = d/dθ|_{θ=0} g(ζ e^{iθ})`. -/
noncomputable def tangentialDeriv (g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  deriv (fun θ : ℝ ↦ g (ζ * Complex.exp (Complex.I * θ))) 0

/-- Definitional formula for `Complex.tangentialDeriv`. -/
theorem tangentialDeriv_def (g : ℂ → ℂ) (ζ : ℂ) :
    tangentialDeriv g ζ = deriv (fun θ : ℝ ↦ g (ζ * Complex.exp (Complex.I * θ))) 0 := rfl

/-- The interior Herglotz (Schwarz) transform of `f : ℂ → ℂ` at `z : ℂ`,
`(2π)⁻¹ ∫_0^{2π} f(e^{iθ}) (e^{iθ} + z) / (e^{iθ} - z) dθ`. -/
noncomputable def interiorHerglotz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
      ((Complex.exp (Complex.I * θ) + z) / (Complex.exp (Complex.I * θ) - z))

/-- Definitional formula for `Complex.interiorHerglotz`. -/
theorem interiorHerglotz_def (f : ℂ → ℂ) (z : ℂ) :
    interiorHerglotz f z = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
        ((Complex.exp (Complex.I * θ) + z) / (Complex.exp (Complex.I * θ) - z)) := rfl

/-- The boundary integral value of the interior Herglotz transform at `η : ℂ`,
`f η + (2π)⁻¹ ∫_0^{2π} (f(e^{iθ}) - f η) (e^{iθ} + η) / (e^{iθ} - η) dθ`. -/
noncomputable def interiorHerglotzBdry (f : ℂ → ℂ) (η : ℂ) : ℂ :=
  f η + (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
      ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η))

/-- Definitional formula for `Complex.interiorHerglotzBdry`. -/
theorem interiorHerglotzBdry_def (f : ℂ → ℂ) (η : ℂ) :
    interiorHerglotzBdry f η = f η + (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
        ((Complex.exp (Complex.I * θ) + η) / (Complex.exp (Complex.I * θ) - η)) := rfl

/-- The continuous extension of `Complex.interiorHerglotz` to `Metric.closedBall 0 1`, agreeing
with `interiorHerglotz` on `Metric.ball 0 1` and with `interiorHerglotzBdry` on
`Metric.sphere 0 1`. -/
noncomputable def interiorHerglotzExt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then interiorHerglotz f z else interiorHerglotzBdry f z

/-- Definitional formula for `Complex.interiorHerglotzExt`. -/
theorem interiorHerglotzExt_def (f : ℂ → ℂ) (z : ℂ) :
    interiorHerglotzExt f z =
      if ‖z‖ < 1 then interiorHerglotz f z else interiorHerglotzBdry f z := rfl

@[simp, grind =] theorem interiorHerglotzExt_of_norm_lt_one (f : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    interiorHerglotzExt f z = interiorHerglotz f z := ite_eq_left hz

@[simp, grind =] theorem interiorHerglotzExt_of_one_le_norm (f : ℂ → ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    interiorHerglotzExt f z = interiorHerglotzBdry f z := ite_eq_right (not_lt.mpr hz)

/-- The one-sided Dirichlet kernel `K_M⁻(ζ) = 1 + 2 ∑_{k=1}^M ζ^{-k}`. -/
noncomputable def oneSidedDirichletKernel (M : ℕ) (ζ : ℂ) : ℂ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 M, ζ ^ (-(k : ℤ))

/-- Definitional formula for `Complex.oneSidedDirichletKernel`. -/
theorem oneSidedDirichletKernel_def (M : ℕ) (ζ : ℂ) :
    oneSidedDirichletKernel M ζ = 1 + 2 * ∑ k ∈ Finset.Icc 1 M, ζ ^ (-(k : ℤ)) := rfl

@[simp, grind =] theorem oneSidedDirichletKernel_zero (ζ : ℂ) :
    oneSidedDirichletKernel 0 ζ = 1 := by
  simp [oneSidedDirichletKernel_def]

end Defs

/-! ### Elementary Circle-Integral Helpers and Basic Properties -/

section Basic

private lemma circleMap_zero_one_eq_exp (θ : ℝ) :
    circleMap (0 : ℂ) 1 θ = Complex.exp (Complex.I * θ) := by simp [circleMap, mul_comm]

private lemma norm_exp_I_mul (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_mul_mem_sphere (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_exp_I_mul]

private lemma exp_I_mul_ne_zero (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma exp_I_mul_sub_ne_zero {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) (θ : ℝ) :
    z - Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := fun h ↦
  hz (sub_eq_zero.mp h ▸ exp_I_mul_mem_sphere θ)

private lemma continuous_exp_I_mul : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma continuous_comp_exp_I_mul {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1)) :
    Continuous (fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ))) :=
  hf.comp_continuous continuous_exp_I_mul exp_I_mul_mem_sphere

/-- The integral `∫_0^{2π} e^{i k θ} dθ` equals `2π` for `k = 0` and `0` otherwise. -/
theorem integral_exp_I_mul_zpow (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Complex.exp (Complex.I * θ)) ^ k =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    have hfun : (fun θ : ℝ ↦ (Complex.exp (Complex.I * θ)) ^ k) =
        fun θ : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) := by
      ext θ; rw [← exp_intCast_mul]; congr 1; ring
    have hne : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ ((k : ℂ) * Complex.I)⁻¹ * Complex.exp ((k : ℂ) * Complex.I * t))
          (Complex.exp ((k : ℂ) * Complex.I * θ)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * Complex.I * (t : ℂ)) ((k : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((k : ℂ) * Complex.I)
      convert h1.cexp.const_mul ((k : ℂ) * Complex.I)⁻¹ using 1; field_simp [hne]
    have hcont : Continuous fun θ : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * θ) := by fun_prop
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hexp : Complex.exp ((k : ℂ) * Complex.I * (2 * Real.pi : ℝ)) = 1 := by
      rw [show (k : ℂ) * Complex.I * (2 * Real.pi : ℝ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp]; simp

private lemma intervalIntegrable_exp_I_mul_zpow (k : ℤ) :
    IntervalIntegrable (fun θ : ℝ ↦ (Complex.exp (Complex.I * θ)) ^ k) volume 0 (2 * Real.pi) :=
  (continuous_exp_I_mul.zpow₀ k fun θ ↦ Or.inl (exp_I_mul_ne_zero θ)).intervalIntegrable _ _

private lemma exteriorHerglotz_eq_neg_circleAverage (f : ℂ → ℂ) (z : ℂ) :
    exteriorHerglotz f z = -Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • f ζ) 0 1 := by
  rw [exteriorHerglotz_def, Real.circleAverage_def, Complex.real_smul,
    show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ by push_cast; rfl,
    ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [herglotzRieszKernel_def, circleMap_zero_one_eq_exp, sub_zero, smul_eq_mul]
  rw [← neg_mul, ← neg_div_neg_eq]; ring

/-- Representation of `interiorHerglotz` as a `Real.circleAverage` of the Herglotz–Riesz kernel. -/
theorem interiorHerglotz_eq_circleAverage (f : ℂ → ℂ) (z : ℂ) :
    interiorHerglotz f z = Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • f ζ) 0 1 := by
  rw [interiorHerglotz_def, Real.circleAverage_def, Complex.real_smul,
    show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ by push_cast; rfl]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [herglotzRieszKernel_def, circleMap_zero_one_eq_exp, sub_zero, smul_eq_mul]; ring

private lemma circleIntegrable_of_continuousOn {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1)) :
    CircleIntegrable f 0 1 := hf.circleIntegrable (by norm_num)

/-- The exterior Herglotz transform of a circle-integrable function is complex differentiable
on `(Metric.closedBall 0 1)ᶜ`. -/
theorem differentiableOn_exteriorHerglotz {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) :
    DifferentiableOn ℂ (exteriorHerglotz f) (closedBall (0 : ℂ) 1)ᶜ := by
  rw [show exteriorHerglotz f =
      fun z ↦ -Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • f ζ) 0 1 from
    funext (exteriorHerglotz_eq_neg_circleAverage f)]
  refine (differentiableOn_circleAverage_herglotzRieszKernel_smul hf).neg.mono fun z hz hzs ↦ ?_
  rw [abs_one, mem_sphere_zero_iff_norm] at hzs
  exact hz (mem_closedBall_zero_iff.mpr hzs.le)

/-- The exterior Herglotz transform of a circle-integrable function is analytic on
`(Metric.closedBall 0 1)ᶜ`. -/
theorem analyticOnNhd_exteriorHerglotz {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) :
    AnalyticOnNhd ℂ (exteriorHerglotz f) (closedBall (0 : ℂ) 1)ᶜ :=
  (differentiableOn_exteriorHerglotz hf).analyticOnNhd isClosed_closedBall.isOpen_compl

private lemma intervalIntegrable_herglotz_mul {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    IntervalIntegrable (fun θ ↦ f (Complex.exp (Complex.I * θ)) *
      ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))))
      volume 0 (2 * Real.pi) := by
  have h1 : IntervalIntegrable (fun θ ↦ -(herglotzRieszKernel 0 z (circleMap 0 1 θ) *
      f (circleMap 0 1 θ))) volume 0 (2 * Real.pi) :=
    (hf.continuousOn_smul (continuousOn_herglotzRieszKernel_sphere (by simpa using hz))).neg
  refine h1.congr fun θ _ ↦ ?_
  simp only [herglotzRieszKernel_def, circleMap_zero_one_eq_exp, sub_zero]
  rw [← neg_mul, ← neg_div_neg_eq]; ring

/-- Linearity (additivity) of the exterior Herglotz transform off the unit circle. -/
theorem exteriorHerglotz_add {f g : ℂ → ℂ} (hf : CircleIntegrable f 0 1)
    (hg : CircleIntegrable g 0 1) {z : ℂ} (hz : z ∉ sphere (0 : ℂ) 1) :
    exteriorHerglotz (fun ζ ↦ f ζ + g ζ) z = exteriorHerglotz f z + exteriorHerglotz g z := by
  simp only [exteriorHerglotz_def, add_mul]
  rw [intervalIntegral.integral_add (intervalIntegrable_herglotz_mul hf hz)
    (intervalIntegrable_herglotz_mul hg hz), mul_add]

/-- Linearity (scalar multiplication) of the exterior Herglotz transform. -/
theorem exteriorHerglotz_smul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    exteriorHerglotz (fun ζ ↦ c * f ζ) z = c * exteriorHerglotz f z := by
  simp only [exteriorHerglotz_def, mul_assoc, intervalIntegral.integral_const_mul]; ring

private lemma herglotz_kernel_hasSum {z : ℂ} (hz : 1 < ‖z‖) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℂ) else
      2 * (Complex.exp (Complex.I * θ)) ^ (k : ℤ) * z ^ (-(k : ℤ)))
      ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) := by
  set w : ℂ := Complex.exp (Complex.I * θ) / z with hw_def
  have hwnorm : ‖w‖ < 1 := by
    rw [hw_def, norm_div, norm_exp_I_mul, div_lt_one (zero_lt_one.trans hz)]; exact hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hsub : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 2 * w ^ n) (2 * (1 - w)⁻¹ - 1) := by
    refine (((hasSum_geometric_of_norm_lt_one hwnorm).mul_left 2).add
      (hasSum_ite_eq 0 (-1 : ℂ))).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp; ring
    | succ k => simp
  have hval : 2 * (1 - w)⁻¹ - 1 =
      (z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ)) := by
    have hze : z - Complex.exp (Complex.I * θ) ≠ 0 :=
      exp_I_mul_sub_ne_zero (by simp [hz.ne']) θ
    rw [hw_def]; field_simp [hz0, hze]; ring
  rw [← hval]
  refine hsub.congr_fun fun k ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, hw_def, div_pow, zpow_natCast, zpow_neg]; ring

/-- **Laurent series expansion** of the exterior Herglotz transform for a continuous function on
the unit circle: for `1 < ‖z‖`,
`exteriorHerglotz f z = c_0(f) + 2 ∑_{k=1}^∞ c_{-k}(f) z^{-k}`. -/
theorem hasSum_exteriorHerglotz {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1))
    {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun k : ℕ ↦ if k = 0 then circleFourierCoeff f 0
      else 2 * circleFourierCoeff f (-(k : ℤ)) * z ^ (-(k : ℤ))) (exteriorHerglotz f z) := by
  have hcont_f := continuous_comp_exp_I_mul hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hcont_f.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (left_mem_Icc.mpr (by positivity)))
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    if k = 0 then f (Complex.exp (Complex.I * θ))
    else 2 * f (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ (k : ℤ) *
      z ^ (-(k : ℤ))
  have hF_int : ∀ k, IntervalIntegrable (F k) volume 0 (2 * Real.pi) := fun k ↦ by
    cases k with
    | zero => exact hcont_f.intervalIntegrable _ _
    | succ m =>
      exact (((continuous_const.mul hcont_f).mul
        (continuous_exp_I_mul.zpow₀ _ fun θ ↦ Or.inl (exp_I_mul_ne_zero θ))).mul
        continuous_const).intervalIntegrable _ _
  have hF_tsum : ∀ θ : ℝ, ∑' k, F k θ = f (Complex.exp (Complex.I * θ)) *
      ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) := fun θ ↦
    (((herglotz_kernel_hasSum hz θ).mul_left _).congr_fun fun k ↦ by
      cases k with
      | zero => simp [F]
      | succ m => simp only [F, Nat.succ_ne_zero, ↓reduceIte]; ring).tsum_eq
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F k θ‖) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((summable_geometric_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hz)).mul_left (2 * M * (2 * Real.pi)))
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F k θ‖
        ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * M * ‖z‖⁻¹ ^ k) :=
          intervalIntegral.integral_mono_on (by positivity) (hF_int k).norm intervalIntegrable_const
            fun θ hθ ↦ by
              have hfθ := hM θ hθ
              cases k with
              | zero => simp only [F, ↓reduceIte, pow_zero, mul_one]; linarith
              | succ m =>
                simp only [F, Nat.succ_ne_zero, ↓reduceIte, norm_mul, Complex.norm_ofNat, zpow_neg,
                  zpow_natCast, norm_inv, norm_pow, norm_exp_I_mul, one_pow, mul_one, inv_pow]
                gcongr
      _ = 2 * M * (2 * Real.pi) * ‖z‖⁻¹ ^ k := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hint_sum : HasSum (fun k ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k, F k θ) := by
    have h1 := MeasureTheory.hasSum_integral_of_summable_integral_norm
      (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) (F := F)
      (fun k ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp (hF_int k))
      (hsum_norm.congr fun k ↦ intervalIntegral.integral_of_le (by positivity))
    simpa only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using h1
  have hscaled := hint_sum.mul_left (2 * Real.pi : ℂ)⁻¹
  simp_rw [hF_tsum] at hscaled; rw [← exteriorHerglotz_def] at hscaled
  refine hscaled.congr_fun fun k ↦ ?_
  cases k with
  | zero => simp [F, circleFourierCoeff_def]
  | succ m =>
    simp only [F, Nat.succ_ne_zero, ↓reduceIte, circleFourierCoeff_def, neg_neg]
    rw [show (fun θ : ℝ ↦ 2 * f (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ ((m + 1 : ℕ) : ℤ) * z ^ (-((m + 1 : ℕ) : ℤ))) =
        fun θ : ℝ ↦ (2 * z ^ (-((m + 1 : ℕ) : ℤ))) *
          (f (Complex.exp (Complex.I * θ)) * (Complex.exp (Complex.I * θ)) ^ ((m + 1 : ℕ) : ℤ))
      by ext θ; ring, intervalIntegral.integral_const_mul]; ring

/-- The exterior Herglotz transform of a constant function `c` equals `c` for `1 < ‖z‖`. -/
theorem exteriorHerglotz_const (c : ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    exteriorHerglotz (fun _ ↦ c) z = c := by
  have hcoeff : ∀ k : ℤ, circleFourierCoeff (fun _ ↦ c) k = if k = 0 then c else 0 := fun k ↦ by
    rw [circleFourierCoeff_def, intervalIntegral.integral_const_mul, integral_exp_I_mul_zpow]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    by_cases hk : k = 0
    · subst hk; simp only [neg_zero, ↓reduceIte]; field_simp [h2pi]
    · simp [hk, neg_ne_zero.mpr hk]
  refine (hasSum_exteriorHerglotz continuousOn_const hz).unique
    ((hasSum_ite_eq 0 c).congr_fun fun k ↦ ?_)
  cases k with
  | zero => simp [hcoeff]
  | succ m =>
    have hm : (-((m + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, hcoeff, ite_eq_right hm, mul_zero, zero_mul]

/-- The exterior Herglotz transform approaches `circleFourierCoeff f 0` at infinity
(`Bornology.cobounded ℂ`). -/
theorem tendsto_exteriorHerglotz_cobounded {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1)) :
    Tendsto (exteriorHerglotz f) (cobounded ℂ) (nhds (circleFourierCoeff f 0)) := by
  have hcont_f := continuous_comp_exp_I_mul hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hcont_f.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (left_mem_Icc.mpr (by positivity)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(closedBall (0 : ℂ) (max 2 (1 + 2 * M / ε)))ᶜ,
    isBounded_def.mp isBounded_closedBall, fun z hz ↦ ?_⟩
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  have hz1 : 1 < ‖z‖ := by linarith [le_max_left 2 (1 + 2 * M / ε)]
  have hne : ∀ θ : ℝ, z - Complex.exp (Complex.I * θ) ≠ 0 :=
    exp_I_mul_sub_ne_zero (by simp [hz1.ne'])
  have hdiff : exteriorHerglotz f z - circleFourierCoeff f 0 =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (Complex.exp (Complex.I * θ)) *
          (2 * Complex.exp (Complex.I * θ) / (z - Complex.exp (Complex.I * θ))) := by
    rw [exteriorHerglotz_def, circleFourierCoeff_def, ← mul_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_herglotz_mul (circleIntegrable_of_continuousOn hf) (by simp [hz1.ne']))
      (by simpa using hcont_f.intervalIntegrable 0 (2 * Real.pi))]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [neg_zero, zpow_zero, mul_one]; field_simp [hne θ]; ring
  rw [dist_eq_norm, hdiff, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hbd : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f (Complex.exp (Complex.I * θ)) *
      (2 * Complex.exp (Complex.I * θ) / (z - Complex.exp (Complex.I * θ)))‖ ≤
      (2 * Real.pi) * (2 * M / (‖z‖ - 1)) := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (Complex.exp (Complex.I * θ)) *
            (2 * Complex.exp (Complex.I * θ) / (z - Complex.exp (Complex.I * θ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 * M / (‖z‖ - 1)) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            ((hcont_f.mul ((continuous_const.mul continuous_exp_I_mul).div
              (continuous_const.sub continuous_exp_I_mul) hne)).norm.intervalIntegrable _ _)
            intervalIntegrable_const fun θ hθ ↦ ?_
          rw [norm_mul, norm_div, Complex.norm_mul, Complex.norm_ofNat, norm_exp_I_mul, mul_one]
          have h3 : ‖z‖ - 1 ≤ ‖z - Complex.exp (Complex.I * θ)‖ := by
            simpa [norm_exp_I_mul] using norm_sub_norm_le z (Complex.exp (Complex.I * θ))
          have h2 : 0 < ‖z‖ - 1 := by linarith
          calc ‖f (Complex.exp (Complex.I * θ))‖ * (2 / ‖z - Complex.exp (Complex.I * θ)‖)
              ≤ M * (2 / (‖z‖ - 1)) := by have := hM θ hθ; gcongr
            _ = 2 * M / (‖z‖ - 1) := by ring
      _ = (2 * Real.pi) * (2 * M / (‖z‖ - 1)) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (2 * M / (‖z‖ - 1))) := by gcongr
    _ = 2 * M / (‖z‖ - 1) := by field_simp [Real.pi_pos.ne']
    _ < ε := by
        rw [div_lt_iff₀ (by linarith)]
        have := (div_lt_iff₀ hε).mp (by linarith [le_max_right 2 (1 + 2 * M / ε)] :
          2 * M / ε < ‖z‖ - 1)
        linarith

private lemma continuousOn_laurentPoly (s : Finset ℤ) (a : ℤ → ℂ) :
    ContinuousOn (fun ζ : ℂ ↦ ∑ k ∈ s, a k * ζ ^ k) (sphere 0 1) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons b s hb ih =>
    simp_rw [Finset.sum_cons]
    exact (continuousOn_const.mul (continuousOn_id.zpow₀ b fun ζ hζ ↦ Or.inl (by
      rw [mem_sphere_zero_iff_norm] at hζ
      exact norm_pos_iff.mp (by rw [id_eq, hζ]; exact zero_lt_one)))).add ih

/-- Finite-sum integration of integer powers of `e^{iθ}` on `[0, 2π]`. -/
theorem integral_finset_sum_zpow (s : Finset ℤ) (c : ℤ → ℂ) (p : ℤ → ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (∑ k ∈ s, c k * (Complex.exp (Complex.I * θ)) ^ p k) =
      ∑ k ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), c k * (Complex.exp (Complex.I * θ)) ^ p k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    simp_rw [Finset.sum_cons]
    have hcont : ∀ t : Finset ℤ,
        Continuous (fun θ : ℝ ↦ ∑ k ∈ t, c k * (Complex.exp (Complex.I * θ)) ^ p k) := fun t ↦ by
      induction t using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons d t _ iht =>
        simp_rw [Finset.sum_cons]
        exact (continuous_const.mul
          (continuous_exp_I_mul.zpow₀ (p d) fun θ ↦ Or.inl (exp_I_mul_ne_zero θ))).add iht
    rw [intervalIntegral.integral_add ((intervalIntegrable_exp_I_mul_zpow (p b)).const_mul (c b))
      ((hcont s).intervalIntegrable _ _), ih]

/-- Action of the exterior Herglotz transform on a Laurent polynomial
`P(z) = ∑_{k=-M}^M a_k z^k`: for `1 < ‖z‖`,
`exteriorHerglotz P z = a_0 + 2 ∑_{k=1}^M a_{-k} z^{-k}`. -/
theorem exteriorHerglotz_laurentPoly (M : ℕ) (a : ℤ → ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    exteriorHerglotz (fun ζ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k) z =
      a 0 + 2 * ∑ k ∈ Finset.Icc 1 M, a (-(k : ℤ)) * z ^ (-(k : ℤ)) := by
  let P : ℂ → ℂ := fun ζ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, a k * ζ ^ k
  have hcoeff : ∀ n : ℤ, circleFourierCoeff P n =
      if n ∈ Finset.Icc (-(M : ℤ)) M then a n else 0 := fun n ↦ by
    rw [circleFourierCoeff_def]
    have hfun : (fun θ : ℝ ↦ P (Complex.exp (Complex.I * θ)) *
        (Complex.exp (Complex.I * θ)) ^ (-n)) =
        fun θ : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          a k * (Complex.exp (Complex.I * θ)) ^ (k - n) := by
      ext θ; simp only [P, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← zpow_add₀ (exp_I_mul_ne_zero θ), sub_eq_add_neg]
    rw [hfun, integral_finset_sum_zpow]
    simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_zpow]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    by_cases hn : n ∈ Finset.Icc (-(M : ℤ)) M
    · rw [ite_eq_left hn, Finset.sum_eq_single n]
      · simp only [sub_self, ↓reduceIte]; field_simp [h2pi]
      · intro k _ hkn; simp [sub_ne_zero.mpr hkn]
      · exact fun h ↦ absurd hn h
    · rw [ite_eq_right hn, Finset.sum_eq_zero]
      · simp
      · intro k hk
        have hkn : k - n ≠ 0 := sub_ne_zero.mpr fun h ↦ hn (h ▸ hk)
        simp [hkn]
  have hfin : HasSum (fun k : ℕ ↦ if k = 0 then circleFourierCoeff P 0
      else 2 * circleFourierCoeff P (-(k : ℤ)) * z ^ (-(k : ℤ)))
      (∑ k ∈ Finset.range (M + 1), if k = 0 then circleFourierCoeff P 0
        else 2 * circleFourierCoeff P (-(k : ℤ)) * z ^ (-(k : ℤ))) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    have hk0 : k ≠ 0 := by omega
    have hnot : -(k : ℤ) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc, not_and_or, not_le]; left; omega
    simp [hk0, hcoeff, hnot]
  change exteriorHerglotz P z = _
  rw [(hasSum_exteriorHerglotz (continuousOn_laurentPoly _ a) hz).unique hfin,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M)]
  simp only [↓reduceIte, hcoeff, Finset.mem_Icc, neg_nonpos, Nat.cast_nonneg, and_self]
  congr 1
  rw [show Finset.Ico 1 (M + 1) = Finset.Icc 1 M from rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_Icc] at hk
  simp only [ite_eq_right (by omega : k ≠ 0),
    ite_eq_left (⟨by omega, by omega⟩ : -(M : ℤ) ≤ -(k : ℤ) ∧ -(k : ℤ) ≤ M), mul_assoc]

end Basic

/-! ### Privalov Regularity and Continuous Extension (`κ = 0`) -/

section Privalov

/-- Chord length identity `‖e^{it} - 1‖ = 2 |sin(t / 2)|`. -/
theorem norm_exp_I_mul_sub_one (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ = 2 * |Real.sin (t / 2)| := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have h1 : (Complex.exp (Complex.I * (t : ℂ)) - 1).re = Real.cos t - 1 := by
    rw [sub_re, mul_comm, Complex.exp_ofReal_mul_I_re, one_re]
  have h2 : (Complex.exp (Complex.I * (t : ℂ)) - 1).im = Real.sin t := by
    rw [sub_im, mul_comm, Complex.exp_ofReal_mul_I_im, one_im, sub_zero]
  rw [h1, h2]
  have hhalf : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul' (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have htrig : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [mul_pow, sq_abs]; nlinarith [Real.cos_sq_add_sin_sq t]
  rw [htrig, Real.sqrt_sq (by positivity)]

/-- Jordan's lower bound `(2 / π) |t| ≤ ‖e^{it} - 1‖` for `|t| ≤ π`. -/
theorem two_div_pi_mul_abs_le_norm_exp_sub_one {t : ℝ} (ht : |t| ≤ Real.pi) :
    (2 / Real.pi) * |t| ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := by
  rw [norm_exp_I_mul_sub_one]
  have hhalf : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsin : (2 / Real.pi) * |t / 2| ≤ |Real.sin (t / 2)| := by
    rcases le_total 0 (t / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by rw [abs_of_nonneg h] at hhalf; linarith [Real.pi_pos]))]
      exact Real.mul_le_sin h (by rwa [abs_of_nonneg h] at hhalf)
    · have hn : 0 ≤ -(t / 2) := neg_nonneg.mpr h
      have hle : -(t / 2) ≤ Real.pi / 2 := by rwa [abs_of_nonpos h] at hhalf
      rw [abs_of_nonpos h, ← abs_neg, ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hn (by linarith [Real.pi_pos]))]
      exact Real.mul_le_sin hn hle
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin; linarith

/-- Shifted periodic integral identity `∫_0^{2π} g(θ) dθ = ∫_{-π}^π g(φ + t) dt`. -/
theorem integral_periodic_eq_neg_pi_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (hper : Function.Periodic g (2 * Real.pi)) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∫ t in (-Real.pi)..Real.pi, g (φ + t) := by
  have h1 := (hper.intervalIntegral_add_eq (φ - Real.pi) 0).symm
  rw [zero_add, show φ - Real.pi + 2 * Real.pi = φ + Real.pi by ring] at h1
  rw [h1]
  have hsub := intervalIntegral.integral_comp_add_left g φ (a := -Real.pi) (b := Real.pi)
  rw [show φ + -Real.pi = φ - Real.pi by ring] at hsub
  exact hsub.symm

/-- Periodicity with period `2π` of any function composed with `θ ↦ e^{iθ}`. -/
theorem periodic_exp_I_mul_comp {E : Type*} (F : ℂ → E) :
    Function.Periodic (fun θ : ℝ ↦ F (Complex.exp (Complex.I * θ))) (2 * Real.pi) := fun θ ↦ by
  dsimp only; congr 1
  rw [Complex.ofReal_add, mul_add, Complex.exp_add,
    show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma intervalIntegrable_periodic_iff_shift {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hper : Function.Periodic g (2 * Real.pi)) (φ : ℝ) :
    IntervalIntegrable g volume 0 (2 * Real.pi) ↔
      IntervalIntegrable (fun t : ℝ ↦ g (φ + t)) volume (-Real.pi) Real.pi := by
  have h1 := hper.intervalIntegrable_iff (t₁ := 0) (t₂ := φ - Real.pi)
  rw [zero_add, show φ - Real.pi + 2 * Real.pi = φ + Real.pi by ring] at h1
  have h2 := IntervalIntegrable.comp_add_left_iff (f := g) (a := φ - Real.pi) (b := φ + Real.pi)
    (c := φ)
  rw [show φ - Real.pi - φ = -Real.pi by ring, show φ + Real.pi - φ = Real.pi by ring] at h2
  exact h1.trans h2.symm

/-- Every point on the unit circle is of the form `e^{iφ}` for some `φ : ℝ`. -/
theorem exp_arg_eq_of_mem_sphere {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    ∃ φ : ℝ, Complex.exp (Complex.I * (φ : ℂ)) = η := by
  refine ⟨η.arg, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I η
  rw [mem_sphere_zero_iff_norm.mp hη, Complex.ofReal_one, one_mul, mul_comm] at h; exact h

private lemma intervalIntegrable_abs_rpow_neg_pi_pi {α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ (α - 1)) volume (-Real.pi) Real.pi := by
  have hr : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (α - 1)) volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (by linarith)).congr fun t ht ↦ by
      rw [uIoc_of_le Real.pi_pos.le] at ht; rw [abs_of_pos ht.1]
  have hl : IntervalIntegrable (fun t : ℝ ↦ |t| ^ (α - 1)) volume (-Real.pi) 0 := by
    simpa [abs_neg] using (IntervalIntegrable.iff_comp_neg (f := fun t : ℝ ↦ |t| ^ (α - 1))
      (a := -Real.pi) (b := 0)).mpr (by simpa using hr.symm)
  exact hl.trans hr

private lemma integral_rpow_abs_neg_pi_pi {α : ℝ} (hα : 0 < α) :
    ∫ t in (-Real.pi)..Real.pi, |t| ^ (α - 1) = 2 * Real.pi ^ α / α := by
  have hfull := intervalIntegrable_abs_rpow_neg_pi_pi hα
  have h0m : (0 : ℝ) ∈ uIcc (-Real.pi) Real.pi := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hr_int := hfull.mono_set (uIcc_subset_uIcc h0m right_mem_uIcc)
  have hl_int := hfull.mono_set (uIcc_subset_uIcc left_mem_uIcc h0m)
  rw [← intervalIntegral.integral_add_adjacent_intervals hl_int hr_int]
  have hr : ∫ t in (0 : ℝ)..Real.pi, |t| ^ (α - 1) = Real.pi ^ α / α := by
    have hcongr : ∫ t in (0 : ℝ)..Real.pi, |t| ^ (α - 1) =
        ∫ t in (0 : ℝ)..Real.pi, t ^ (α - 1) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le Real.pi_pos.le] at ht; rw [abs_of_nonneg ht.1]
    rw [hcongr, integral_rpow (Or.inl (by linarith))]
    simp [sub_add_cancel, Real.zero_rpow hα.ne']
  have hl : ∫ t in (-Real.pi)..(0 : ℝ), |t| ^ (α - 1) = Real.pi ^ α / α := by
    have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ |t| ^ (α - 1))
      (a := -Real.pi) (b := 0)
    simp only [abs_neg, neg_zero, neg_neg] at h; exact h.trans hr
  rw [hl, hr]; ring

private lemma exteriorHerglotz_sub_eq_diff_integral {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1))
    {z : ℂ} (hz : 1 < ‖z‖) (η : ℂ) :
    exteriorHerglotz f z = f η + (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
        ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) := by
  have hzns : z ∉ sphere (0 : ℂ) 1 := by simp [hz.ne']
  have h1 := intervalIntegrable_herglotz_mul (circleIntegrable_of_continuousOn hf) hzns
  have h2 := intervalIntegrable_herglotz_mul
    (circleIntegrable_of_continuousOn (f := fun _ ↦ f η) continuousOn_const) hzns
  have hsub : (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
      ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ)))) =
      fun θ : ℝ ↦ f (Complex.exp (Complex.I * θ)) *
        ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) -
        f η * ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) := by
    ext θ; ring
  rw [hsub, intervalIntegral.integral_sub h1 h2, mul_sub, ← exteriorHerglotz_def,
    show (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f η *
      ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) = f η from
      exteriorHerglotz_const (f η) hz]
  ring

private lemma holder_const_nonneg {f : ℂ → ℂ} {α H : ℝ}
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    0 ≤ H := by
  have h := hfH 1 (by simp) (-1) (by simp)
  have hnorm : (0 : ℝ) < ‖(1 : ℂ) - (-1)‖ ^ α := by
    rw [show (1 : ℂ) - (-1) = 2 by ring, Complex.norm_ofNat]; positivity
  nlinarith [norm_nonneg (f 1 - f (-1))]

private lemma continuousOn_of_holder_sphere {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ContinuousOn f (sphere 0 1) := by
  have hH0 := holder_const_nonneg hfH
  rw [Metric.continuousOn_iff]
  intro η hη ε hε
  refine ⟨(ε / (H + 1)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun ζ hζ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α := hfH ζ hζ η hη
    _ ≤ (H + 1) * ‖ζ - η‖ ^ α := by gcongr; linarith
    _ < (H + 1) * ((ε / (H + 1)) ^ (1 / α)) ^ α :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hdist hα) (by linarith)
    _ = ε := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
        field_simp [(by linarith : (0 : ℝ) < H + 1).ne']

private lemma bdry_integrand_pointwise_bound {f : ℂ → ℂ} {α H : ℝ} (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α)
    {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) {φ t : ℝ} (hφ : Complex.exp (Complex.I * φ) = η)
    (ht0 : t ≠ 0) (htabs : |t| ≤ Real.pi) :
    ‖(f (Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ))) - f η) *
        ((η + Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ))) /
          (η - Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ))))‖ ≤
      2 * H * (2 / Real.pi) ^ (α - 1) * |t| ^ (α - 1) := by
  have hH0 := holder_const_nonneg hfH
  set ζ : ℂ := Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ)) with hζ_def
  have hdist_eq : ‖ζ - η‖ = ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := by
    rw [hζ_def, ← hφ, Complex.ofReal_add, mul_add, Complex.exp_add, ← mul_sub_one, norm_mul,
      norm_exp_I_mul, one_mul]
  have htpos : 0 < (2 / Real.pi) * |t| := by have := abs_pos.mpr ht0; positivity
  have hdist_lo : (2 / Real.pi) * |t| ≤ ‖ζ - η‖ :=
    hdist_eq ▸ two_div_pi_mul_abs_le_norm_exp_sub_one htabs
  have hdist_pos : 0 < ‖ζ - η‖ := htpos.trans_le hdist_lo
  have hnum : ‖η + ζ‖ ≤ 2 := by
    have := norm_add_le η ζ; rw [mem_sphere_zero_iff_norm.mp hη, norm_exp_I_mul] at this; linarith
  have hf_bd := hfH ζ (exp_I_mul_mem_sphere _) η hη
  rw [norm_mul, norm_div, norm_sub_rev η ζ]
  calc ‖f ζ - f η‖ * (‖η + ζ‖ / ‖ζ - η‖)
      ≤ (H * ‖ζ - η‖ ^ α) * (2 / ‖ζ - η‖) := by gcongr
    _ = 2 * H * ‖ζ - η‖ ^ (α - 1) := by rw [Real.rpow_sub hdist_pos, Real.rpow_one]; ring
    _ ≤ 2 * H * ((2 / Real.pi) * |t|) ^ (α - 1) := by
        have := Real.rpow_le_rpow_of_nonpos htpos hdist_lo (by linarith : α - 1 ≤ 0); gcongr
    _ = 2 * H * (2 / Real.pi) ^ (α - 1) * |t| ^ (α - 1) := by
        rw [Real.mul_rpow (by positivity) (abs_nonneg t)]; ring

private lemma integrable_bdry_integrand {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α)
    {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    IntervalIntegrable (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
      ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ))))
      volume 0 (2 * Real.pi) := by
  have hfC := continuousOn_of_holder_sphere hα hfH
  obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
  let g : ℝ → ℂ := fun θ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
    ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))
  rw [intervalIntegrable_periodic_iff_shift (g := g)
    (periodic_exp_I_mul_comp fun ζ ↦ (f ζ - f η) * ((η + ζ) / (η - ζ))) φ]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ g (φ + t))
      (volume.restrict (uIoc (-Real.pi) Real.pi)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ g (φ + t)) ((Ioc (-Real.pi) Real.pi) \ {0}) := by
      intro t ht
      have ht0 : t ≠ 0 := fun h ↦ ht.2 (mem_singleton_iff.mpr h)
      have hden : η - Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ)) ≠ 0 := by
        rw [← hφ, Complex.ofReal_add, mul_add, Complex.exp_add,
          show Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * φ) *
            Complex.exp (Complex.I * t) =
            -(Complex.exp (Complex.I * φ) * (Complex.exp (Complex.I * t) - 1)) by ring]
        refine neg_ne_zero.mpr (mul_ne_zero (exp_I_mul_ne_zero φ) fun h ↦ ?_)
        have hbd := two_div_pi_mul_abs_le_norm_exp_sub_one (abs_le.mpr ⟨ht.1.1.le, ht.1.2⟩)
        rw [h, norm_zero] at hbd; have := abs_pos.mpr ht0
        linarith [show 0 < (2 / Real.pi) * |t| by positivity]
      have hc1 : ContinuousAt (fun s : ℝ ↦ f (Complex.exp (Complex.I * ((φ + s : ℝ) : ℂ)))) t :=
        ((continuous_comp_exp_I_mul hfC).comp (continuous_const.add continuous_id)).continuousAt
      have hc2 : ContinuousAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((φ + s : ℝ) : ℂ))) t :=
        (continuous_exp_I_mul.comp (continuous_const.add continuous_id)).continuousAt
      exact ((hc1.sub continuousAt_const).mul
        ((continuousAt_const.add hc2).div (continuousAt_const.sub hc2) hden)).continuousWithinAt
    have h1 := hcont.aestronglyMeasurable (μ := volume)
      (measurableSet_Ioc.diff (measurableSet_singleton 0))
    have hres : volume.restrict (uIoc (-Real.pi) Real.pi) =
        volume.restrict ((Ioc (-Real.pi) Real.pi) \ ({0} : Set ℝ)) := by
      rw [uIoc_of_le (by linarith [Real.pi_pos])]
      exact (Measure.restrict_congr_set
        (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0)))).symm
    rwa [hres]
  have hdom : IntervalIntegrable (fun t : ℝ ↦ 2 * H * (2 / Real.pi) ^ (α - 1) * |t| ^ (α - 1))
      volume (-Real.pi) Real.pi := (intervalIntegrable_abs_rpow_neg_pi_pi hα).const_mul _
  rw [intervalIntegrable_iff]
  refine (intervalIntegrable_iff.mp hdom).mono' hmeas ?_
  rw [uIoc_of_le (by linarith [Real.pi_pos]), ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0 hmem
  exact bdry_integrand_pointwise_bound hα1 hfH hη hφ ht0 (abs_le.mpr ⟨hmem.1.le, hmem.2⟩)

private lemma intervalIntegrable_split_kernel {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    IntervalIntegrable (fun t : ℝ ↦ if |t| ≤ Real.pi * δ then (2 / δ) * |t| ^ (α - 1)
      else Real.pi * |t| ^ (α - 2)) volume (-Real.pi) Real.pi := by
  let a : ℝ := min Real.pi (Real.pi * δ)
  have ha0 : 0 < a := lt_min Real.pi_pos (mul_pos Real.pi_pos hδ)
  have hapi : a ≤ Real.pi := min_le_left _ _
  let k : ℝ → ℝ := fun t ↦ if |t| ≤ Real.pi * δ then (2 / δ) * |t| ^ (α - 1)
    else Real.pi * |t| ^ (α - 2)
  have hk0a : IntervalIntegrable k volume 0 a :=
    ((intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (by linarith)).const_mul
      (2 / δ)).congr fun t ht ↦ by
      rw [uIoc_of_le ha0.le] at ht
      have hle : |t| ≤ Real.pi * δ := by rw [abs_of_pos ht.1]; exact ht.2.trans (min_le_right _ _)
      simp only [k, ite_eq_left hle, abs_of_pos ht.1]
  have hkapi : IntervalIntegrable k volume a Real.pi := by
    by_cases hlt : a = Real.pi
    · rw [hlt]
    · have ha_eq : a = Real.pi * δ :=
        (min_cases Real.pi (Real.pi * δ)).elim (fun h ↦ absurd h.1 hlt) (fun h ↦ h.1)
      have hc : ContinuousOn (fun t : ℝ ↦ Real.pi * t ^ (α - 2)) (uIcc a Real.pi) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by
          rw [uIcc_of_le hapi] at ht; linarith [ht.1]))
      refine hc.intervalIntegrable.congr fun t ht ↦ ?_
      rw [uIoc_of_le hapi] at ht
      have htgt : Real.pi * δ < |t| := by rw [abs_of_pos (ha0.trans ht.1), ← ha_eq]; exact ht.1
      simp only [k, ite_eq_right (not_le.mpr htgt), abs_of_pos (ha0.trans ht.1)]
  have hk0pi := hk0a.trans hkapi
  have hkn : IntervalIntegrable k volume (-Real.pi) 0 := by
    simpa [k, abs_neg] using (IntervalIntegrable.iff_comp_neg (f := k) (a := -Real.pi) (b := 0)).mpr
      (by simpa [k, abs_neg] using hk0pi.symm)
  exact hkn.trans hk0pi

private lemma integral_rpow_split_bound {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in (-Real.pi)..Real.pi,
      (if |t| ≤ Real.pi * δ then (2 / δ) * |t| ^ (α - 1) else Real.pi * |t| ^ (α - 2)) ≤
      (4 * Real.pi ^ α / α + 2 * Real.pi ^ α / (1 - α)) * δ ^ (α - 1) := by
  let a : ℝ := min Real.pi (Real.pi * δ)
  have ha0 : 0 < a := lt_min Real.pi_pos (mul_pos Real.pi_pos hδ)
  have hapi : a ≤ Real.pi := min_le_left _ _
  have hδa : a ≤ Real.pi * δ := min_le_right _ _
  let h : ℝ → ℝ := fun t ↦ if |t| ≤ Real.pi * δ then (2 / δ) * |t| ^ (α - 1)
    else Real.pi * |t| ^ (α - 2)
  have hfull_int := intervalIntegrable_split_kernel hα hδ
  have h0m : (0 : ℝ) ∈ uIcc (-Real.pi) Real.pi := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hint_0pi := hfull_int.mono_set (uIcc_subset_uIcc h0m right_mem_uIcc)
  have hint_neg := hfull_int.mono_set (uIcc_subset_uIcc left_mem_uIcc h0m)
  have ham : a ∈ uIcc (0 : ℝ) Real.pi := by rw [uIcc_of_le Real.pi_pos.le]; exact ⟨ha0.le, hapi⟩
  have hI0a : ∫ t in (0 : ℝ)..a, h t = (2 / δ) * (a ^ α / α) := by
    have hcongr : ∫ t in (0 : ℝ)..a, h t = ∫ t in (0 : ℝ)..a, (2 / δ) * t ^ (α - 1) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le ha0.le] at ht
        have hle : |t| ≤ Real.pi * δ := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
        simp only [h, ite_eq_left hle, abs_of_nonneg ht.1]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    simp [sub_add_cancel, Real.zero_rpow hα.ne']
  have hterm1 : (2 / δ) * (a ^ α / α) ≤ (2 * Real.pi ^ α / α) * δ ^ (α - 1) := by
    have := Real.rpow_le_rpow ha0.le hδa hα.le
    calc (2 / δ) * (a ^ α / α) ≤ (2 / δ) * ((Real.pi * δ) ^ α / α) := by gcongr
      _ = (2 * Real.pi ^ α / α) * (δ ^ α / δ) := by rw [Real.mul_rpow Real.pi_pos.le hδ.le]; ring
      _ = (2 * Real.pi ^ α / α) * δ ^ (α - 1) := by rw [Real.rpow_sub hδ, Real.rpow_one]
  have hterm2 : ∫ t in a..Real.pi, h t ≤ (Real.pi ^ α / (1 - α)) * δ ^ (α - 1) := by
    by_cases hlt : a = Real.pi
    · rw [hlt, intervalIntegral.integral_same]
      have : 0 < 1 - α := by linarith
      positivity
    · have ha_eq : a = Real.pi * δ :=
        (min_cases Real.pi (Real.pi * δ)).elim (fun h' ↦ absurd h'.1 hlt) (fun h' ↦ h'.1)
      have hcongr : ∫ t in a..Real.pi, h t = ∫ t in a..Real.pi, Real.pi * t ^ (α - 2) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with t _ ht
        rw [uIoc_of_le hapi] at ht
        have htgt : Real.pi * δ < |t| := by rw [abs_of_pos (ha0.trans ht.1), ← ha_eq]; exact ht.1
        simp only [h, ite_eq_right (not_le.mpr htgt), abs_of_pos (ha0.trans ht.1)]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith,
        fun h0 ↦ by rw [uIcc_of_le hapi] at h0; linarith [h0.1]⟩), show α - 2 + 1 = α - 1 by ring,
        show (Real.pi ^ (α - 1) - a ^ (α - 1)) / (α - 1) =
          (a ^ (α - 1) - Real.pi ^ (α - 1)) / (1 - α) by
          rw [show α - 1 = -(1 - α) by ring, div_neg, ← neg_div, neg_sub]]
      have h1a : 0 < 1 - α := by linarith
      calc Real.pi * ((a ^ (α - 1) - Real.pi ^ (α - 1)) / (1 - α))
          ≤ Real.pi * (a ^ (α - 1) / (1 - α)) := by
            have : 0 ≤ Real.pi ^ (α - 1) := by positivity
            gcongr; linarith
        _ = (Real.pi * Real.pi ^ (α - 1) / (1 - α)) * δ ^ (α - 1) := by
            rw [ha_eq, Real.mul_rpow Real.pi_pos.le hδ.le]; ring
        _ = (Real.pi ^ α / (1 - α)) * δ ^ (α - 1) := by
            rw [Real.rpow_sub Real.pi_pos, Real.rpow_one]; field_simp [Real.pi_pos.ne']
  have hfull : ∫ t in (-Real.pi)..Real.pi, h t = 2 * ∫ t in (0 : ℝ)..Real.pi, h t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_0pi]
    have hcomp := intervalIntegral.integral_comp_neg (f := h) (a := -Real.pi) (b := 0)
    simp only [show ∀ t, h (-t) = h t from fun t ↦ by simp [h, abs_neg], neg_zero, neg_neg] at hcomp
    rw [hcomp]; ring
  change ∫ t in (-Real.pi)..Real.pi, h t ≤ _
  rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals
    (hint_0pi.mono_set (uIcc_subset_uIcc left_mem_uIcc ham))
    (hint_0pi.mono_set (uIcc_subset_uIcc ham right_mem_uIcc)), hI0a]
  calc 2 * (2 / δ * (a ^ α / α) + ∫ t in a..Real.pi, h t)
      ≤ 2 * (2 * Real.pi ^ α / α * δ ^ (α - 1) + Real.pi ^ α / (1 - α) * δ ^ (α - 1)) := by
        linarith
    _ = (4 * Real.pi ^ α / α + 2 * Real.pi ^ α / (1 - α)) * δ ^ (α - 1) := by ring

/-- **Privalov non-tangential estimate** (`eq:prop herglotz nontangential`): for `α ∈ (0, 1)`,
there exists `C > 0` depending only on `α` such that for any `α`-Hölder function `f` on
`Metric.sphere 0 1`, any `η ∈ Metric.sphere 0 1`, and any `z` in the non-tangential cone
`1 < ‖z‖ ∧ ‖z - η‖ ≤ 2 * (‖z‖ - 1)`,
`‖exteriorHerglotz f z - exteriorHerglotzBdry f η‖ ≤ C * H * ‖z - η‖ ^ α`. -/
theorem norm_exteriorHerglotz_sub_bdry_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : ℂ → ℂ) (H : ℝ),
      (∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) →
      ∀ η ∈ sphere (0 : ℂ) 1, ∀ z : ℂ, 1 < ‖z‖ → ‖z - η‖ ≤ 2 * (‖z‖ - 1) →
        ‖exteriorHerglotz f z - exteriorHerglotzBdry f η‖ ≤ C * H * ‖z - η‖ ^ α := by
  let C : ℝ := (Real.pi)⁻¹ * (2 / Real.pi) ^ (α - 1) *
    (4 * Real.pi ^ α / α + 2 * Real.pi ^ α / (1 - α))
  have h1a : 0 < 1 - α := by linarith
  refine ⟨C, by positivity, fun f H hfH η hη z hz hcone ↦ ?_⟩
  have hfC := continuousOn_of_holder_sphere hα hfH
  have hH0 := holder_const_nonneg hfH
  obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
  set δ : ℝ := ‖z - η‖ with hδ_def
  have hδpos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    rw [h, mem_sphere_zero_iff_norm.mp hη] at hz; exact lt_irrefl 1 hz)
  have hzns : z ∉ sphere (0 : ℂ) 1 := by simp [hz.ne']
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ (f (Complex.exp (Complex.I * θ)) - f η) *
      ((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))))
      volume 0 (2 * Real.pi) :=
    ((intervalIntegrable_herglotz_mul (circleIntegrable_of_continuousOn hfC) hzns).sub
      (intervalIntegrable_herglotz_mul (circleIntegrable_of_continuousOn
        (f := fun _ ↦ f η) continuousOn_const) hzns)).congr fun θ _ ↦ by ring
  have h2 := integrable_bdry_integrand hα hα1 hfH hη
  have hdiff : exteriorHerglotz f z - exteriorHerglotzBdry f η =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (f (Complex.exp (Complex.I * θ)) - f η) *
          (((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) -
            ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))) := by
    rw [exteriorHerglotz_sub_eq_diff_integral hfC hz η, exteriorHerglotzBdry_def,
      add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub h1 h2]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hdiff, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  let g : ℝ → ℝ := fun θ ↦ ‖(f (Complex.exp (Complex.I * θ)) - f η) *
    (((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) -
      ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ))))‖
  have hg_per : Function.Periodic g (2 * Real.pi) :=
    periodic_exp_I_mul_comp fun ζ ↦ ‖(f ζ - f η) * ((z + ζ) / (z - ζ) - (η + ζ) / (η - ζ))‖
  have hnorm_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
        (((z + Complex.exp (Complex.I * θ)) / (z - Complex.exp (Complex.I * θ))) -
          ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ))))‖ ≤
      ∫ t in (-Real.pi)..Real.pi, g (φ + t) := by
    rw [← integral_periodic_eq_neg_pi_pi g hg_per φ]
    exact intervalIntegral.norm_integral_le_integral_norm (by positivity)
  let rhs : ℝ → ℝ := fun t ↦ 2 * H * δ * (2 / Real.pi) ^ (α - 1) *
    (if |t| ≤ Real.pi * δ then (2 / δ) * |t| ^ (α - 1) else Real.pi * |t| ^ (α - 2))
  have hint_le : ∫ t in (-Real.pi)..Real.pi, g (φ + t) ≤ ∫ t in (-Real.pi)..Real.pi, rhs t := by
    refine intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
      ((intervalIntegrable_periodic_iff_shift hg_per φ).mp
        (((h1.sub h2).congr fun θ _ ↦ by ring).norm))
      ((intervalIntegrable_split_kernel hα hδpos).const_mul _) ?_
    change ∀ᵐ t ∂volume.restrict (Icc (-Real.pi) Real.pi), g (φ + t) ≤ rhs t
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0 ht
    set ζ : ℂ := Complex.exp (Complex.I * ((φ + t : ℝ) : ℂ)) with hζ_def
    have hζs : ζ ∈ sphere (0 : ℂ) 1 := exp_I_mul_mem_sphere _
    have hdist_lo : (2 / Real.pi) * |t| ≤ ‖ζ - η‖ := by
      rw [hζ_def, ← hφ, Complex.ofReal_add, mul_add, Complex.exp_add, ← mul_sub_one, norm_mul,
        norm_exp_I_mul, one_mul]
      exact two_div_pi_mul_abs_le_norm_exp_sub_one (abs_le.mpr ⟨ht.1, ht.2⟩)
    have hpos_t : 0 < |t| := abs_pos.mpr ht0
    have hdist_pos : 0 < ‖ζ - η‖ := by linarith [show 0 < (2 / Real.pi) * |t| by positivity]
    have hne_z : z - ζ ≠ 0 := exp_I_mul_sub_ne_zero hzns _
    have hne_η : η - ζ ≠ 0 := fun h ↦ by
      rw [norm_sub_rev, h, norm_zero] at hdist_pos; exact lt_irrefl 0 hdist_pos
    have hnorm_ker : ‖(z + ζ) / (z - ζ) - (η + ζ) / (η - ζ)‖ =
        2 * δ / (‖z - ζ‖ * ‖ζ - η‖) := by
      rw [show (z + ζ) / (z - ζ) - (η + ζ) / (η - ζ) = 2 * ζ * (η - z) / ((z - ζ) * (η - ζ))
        by field_simp [hne_z, hne_η]; ring, norm_div, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, mem_sphere_zero_iff_norm.mp hζs, mul_one, norm_sub_rev η z,
        norm_sub_rev η ζ, hδ_def]
    have hstep1 : g (φ + t) ≤ 2 * H * δ * ‖ζ - η‖ ^ (α - 1) * (‖z - ζ‖)⁻¹ := by
      simp only [g, ← hζ_def, norm_mul, hnorm_ker]
      have hfbd := hfH ζ hζs η hη; have hpos_z := norm_pos_iff.mpr hne_z
      calc ‖f ζ - f η‖ * (2 * δ / (‖z - ζ‖ * ‖ζ - η‖))
          ≤ (H * ‖ζ - η‖ ^ α) * (2 * δ / (‖z - ζ‖ * ‖ζ - η‖)) := by gcongr
        _ = 2 * H * δ * (‖ζ - η‖ ^ α / ‖ζ - η‖) * (‖z - ζ‖)⁻¹ := by ring
        _ = 2 * H * δ * ‖ζ - η‖ ^ (α - 1) * (‖z - ζ‖)⁻¹ := by
            rw [Real.rpow_sub hdist_pos, Real.rpow_one]
    have hpow_le : ‖ζ - η‖ ^ (α - 1) ≤ (2 / Real.pi) ^ (α - 1) * |t| ^ (α - 1) := by
      rw [← Real.mul_rpow (by positivity) (abs_nonneg t)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hdist_lo (by linarith)
    have hinv_z : (‖z - ζ‖)⁻¹ ≤ if |t| ≤ Real.pi * δ then 2 / δ else Real.pi / |t| := by
      split_ifs with hcase
      · rw [inv_le_comm₀ (norm_pos_iff.mpr hne_z) (by positivity),
          show (2 / δ)⁻¹ = δ / 2 by field_simp [hδpos.ne']]
        have := norm_sub_norm_le z ζ; rw [mem_sphere_zero_iff_norm.mp hζs] at this; linarith
      · push Not at hcase
        have htri : ‖ζ - η‖ ≤ ‖z - ζ‖ + δ := by
          have := norm_add_le (ζ - z) (z - η)
          simpa [sub_add_sub_cancel, norm_sub_rev ζ z, hδ_def] using this
        have h1 : δ < |t| / Real.pi := by rw [lt_div_iff₀ Real.pi_pos]; linarith
        have h2 : (2 / Real.pi) * |t| = 2 * (|t| / Real.pi) := by ring
        rw [inv_le_comm₀ (norm_pos_iff.mpr hne_z) (by positivity),
          show (Real.pi / |t|)⁻¹ = |t| / Real.pi by field_simp [Real.pi_pos.ne', hpos_t.ne']]
        linarith
    calc g (φ + t) ≤ 2 * H * δ * ‖ζ - η‖ ^ (α - 1) * (‖z - ζ‖)⁻¹ := hstep1
      _ ≤ 2 * H * δ * ((2 / Real.pi) ^ (α - 1) * |t| ^ (α - 1)) *
            (if |t| ≤ Real.pi * δ then 2 / δ else Real.pi / |t|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hinv_z
            (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = rhs t := by
          simp only [rhs]; split_ifs
          · ring
          · have hpow : |t| ^ (α - 1) * |t|⁻¹ = |t| ^ (α - 2) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hpos_t]; congr 1; ring
            calc _ = 2 * H * δ * (2 / Real.pi) ^ (α - 1) * (Real.pi * (|t| ^ (α - 1) * |t|⁻¹)) := by
                  ring
              _ = _ := by rw [hpow]
  have hrhs_eval : ∫ t in (-Real.pi)..Real.pi, rhs t ≤
      2 * H * δ * (2 / Real.pi) ^ (α - 1) *
        ((4 * Real.pi ^ α / α + 2 * Real.pi ^ α / (1 - α)) * δ ^ (α - 1)) := by
    simp only [rhs, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_rpow_split_bound hα hα1 hδpos) (by positivity)
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, g (φ + t) := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, rhs t := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ * (2 * H * δ * (2 / Real.pi) ^ (α - 1) *
          ((4 * Real.pi ^ α / α + 2 * Real.pi ^ α / (1 - α)) * δ ^ (α - 1))) := by gcongr
    _ = C * H * (δ * δ ^ (α - 1)) := by simp only [C]; field_simp [Real.pi_pos.ne']
    _ = C * H * δ ^ α := by rw [Real.rpow_sub hδpos, Real.rpow_one]; field_simp [hδpos.ne']

/-- **Privalov boundary Hölder estimate** (`eq:prop herglotz holder estimate`): for `α ∈ (0, 1)`,
there exists `C > 0` depending only on `α` such that for any `α`-Hölder function `f` on
`Metric.sphere 0 1`, `exteriorHerglotzBdry f` is `α`-Hölder on `Metric.sphere 0 1` with constant
`C * H`. -/
theorem norm_exteriorHerglotzBdry_sub_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : ℂ → ℂ) (H : ℝ),
      (∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) →
      ∀ η ∈ sphere (0 : ℂ) 1, ∀ μ ∈ sphere (0 : ℂ) 1,
        ‖exteriorHerglotzBdry f η - exteriorHerglotzBdry f μ‖ ≤ C * H * ‖η - μ‖ ^ α := by
  obtain ⟨C₀, hC₀, hnt⟩ := norm_exteriorHerglotz_sub_bdry_le hα hα1
  refine ⟨3 * C₀, by positivity, fun f H hfH η hη μ hμ ↦ ?_⟩
  have hH0 := holder_const_nonneg hfH
  by_cases hEq : η = μ
  · subst hEq; simp [Real.zero_rpow hα.ne']
  set σ : ℝ := ‖η - μ‖
  have hσpos : 0 < σ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
  set z : ℂ := ((1 + σ : ℝ) : ℂ) * η with hz_def
  have hznorm : ‖z‖ = 1 + σ := by
    rw [hz_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      mem_sphere_zero_iff_norm.mp hη, mul_one]
  have hzη : ‖z - η‖ = σ := by
    rw [show z - η = (σ : ℂ) * η by rw [hz_def]; push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hσpos.le, mem_sphere_zero_iff_norm.mp hη, mul_one]
  have hzμ : ‖z - μ‖ ≤ 2 * σ := by
    have := norm_add_le (z - η) (η - μ); rw [sub_add_sub_cancel] at this; linarith
  have h1 := hnt f H hfH η hη z (by linarith) (by linarith)
  have h2 := hnt f H hfH μ hμ z (by linarith) (by linarith)
  have h2pow : (2 : ℝ) ^ α ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le
  calc ‖exteriorHerglotzBdry f η - exteriorHerglotzBdry f μ‖
      ≤ ‖exteriorHerglotz f z - exteriorHerglotzBdry f η‖ +
          ‖exteriorHerglotz f z - exteriorHerglotzBdry f μ‖ := by
        simpa [sub_add_sub_cancel, norm_sub_rev] using norm_add_le
          (exteriorHerglotzBdry f η - exteriorHerglotz f z)
          (exteriorHerglotz f z - exteriorHerglotzBdry f μ)
    _ ≤ C₀ * H * ‖z - η‖ ^ α + C₀ * H * ‖z - μ‖ ^ α := add_le_add h1 h2
    _ ≤ C₀ * H * σ ^ α + C₀ * H * (2 * σ) ^ α := by
        have := Real.rpow_le_rpow (norm_nonneg _) hzμ hα.le; rw [hzη]; gcongr
    _ ≤ C₀ * H * σ ^ α + C₀ * H * (2 * σ ^ α) := by
        rw [Real.mul_rpow (by norm_num) hσpos.le]; gcongr
    _ = 3 * C₀ * H * σ ^ α := by ring

/-- **Supremum bound on the boundary integral**: for `α ∈ (0, 1)`, there exists `C > 0` depending
only on `α` such that for any `α`-Hölder function `f` on `Metric.sphere 0 1` bounded by `M`,
`‖exteriorHerglotzBdry f η‖ ≤ M + C * H` for all `η ∈ Metric.sphere 0 1`. -/
theorem norm_exteriorHerglotzBdry_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : ℂ → ℂ) (H M : ℝ),
      (∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) →
      (∀ ζ ∈ sphere (0 : ℂ) 1, ‖f ζ‖ ≤ M) →
      ∀ η ∈ sphere (0 : ℂ) 1, ‖exteriorHerglotzBdry f η‖ ≤ M + C * H := by
  let C : ℝ := 2 * (2 / Real.pi) ^ (α - 1) * Real.pi ^ (α - 1) / α
  refine ⟨C, by positivity, fun f H M hfH hfM η hη ↦ ?_⟩
  have hH0 := holder_const_nonneg hfH
  obtain ⟨φ, hφ⟩ := exp_arg_eq_of_mem_sphere hη
  rw [exteriorHerglotzBdry_def]
  refine (norm_add_le _ _).trans (add_le_add (hfM η hη) ?_)
  rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  let g : ℝ → ℝ := fun θ ↦ ‖(f (Complex.exp (Complex.I * θ)) - f η) *
    ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))‖
  have hg_per : Function.Periodic g (2 * Real.pi) :=
    periodic_exp_I_mul_comp fun ζ ↦ ‖(f ζ - f η) * ((η + ζ) / (η - ζ))‖
  have hnorm_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
        ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))‖ ≤
      ∫ t in (-Real.pi)..Real.pi, g (φ + t) := by
    rw [← integral_periodic_eq_neg_pi_pi g hg_per φ]
    exact intervalIntegral.norm_integral_le_integral_norm (by positivity)
  have hle_int : ∫ t in (-Real.pi)..Real.pi, g (φ + t) ≤
      ∫ t in (-Real.pi)..Real.pi, 2 * H * (2 / Real.pi) ^ (α - 1) * |t| ^ (α - 1) := by
    refine intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
      ((intervalIntegrable_periodic_iff_shift hg_per φ).mp
        (integrable_bdry_integrand hα hα1 hfH hη).norm)
      ((intervalIntegrable_abs_rpow_neg_pi_pi hα).const_mul _) ?_
    change ∀ᵐ t ∂volume.restrict (Icc (-Real.pi) Real.pi), g (φ + t) ≤ _
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0 hmem
    exact bdry_integrand_pointwise_bound hα1 hfH hη hφ ht0 (abs_le.mpr ⟨hmem.1, hmem.2⟩)
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, g (φ + t) := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
          2 * H * (2 / Real.pi) ^ (α - 1) * |t| ^ (α - 1) := by gcongr
    _ = (2 * Real.pi)⁻¹ * (2 * H * (2 / Real.pi) ^ (α - 1) * (2 * Real.pi ^ α / α)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow_abs_neg_pi_pi hα]
    _ = C * H := by
        simp only [C, Real.rpow_sub Real.pi_pos, Real.rpow_one]
        field_simp [Real.pi_pos.ne', hα.ne']

/-- **Continuous extension of the exterior Herglotz transform**: for `α ∈ (0, 1)` and `α`-Hölder
`f` on `Metric.sphere 0 1`, `exteriorHerglotzExt f` is continuous on `(Metric.ball 0 1)ᶜ`. -/
theorem continuousOn_exteriorHerglotzExt {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ContinuousOn (exteriorHerglotzExt f) (ball (0 : ℂ) 1)ᶜ := by
  have hfC := continuousOn_of_holder_sphere hα hfH
  have hH0 := holder_const_nonneg hfH
  obtain ⟨C₁, hC₁, hnt⟩ := norm_exteriorHerglotz_sub_bdry_le hα hα1
  obtain ⟨C₂, hC₂, hbdry⟩ := norm_exteriorHerglotzBdry_sub_le hα hα1
  intro η hη
  rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hη
  rcases hη.lt_or_eq with hgt | heq
  · have hmem : η ∈ (closedBall (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hgt
    have hdiff := (differentiableOn_exteriorHerglotz
      (circleIntegrable_of_continuousOn hfC)).differentiableAt
      (isClosed_closedBall.isOpen_compl.mem_nhds hmem)
    refine (hdiff.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with z hz
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    exact (exteriorHerglotzExt_of_one_lt_norm f hz).symm
  · have hηs : η ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq.symm
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let K : ℝ := (C₁ + C₂) * H + 1
    have hKpos : 0 < K := by positivity
    refine ⟨(ε / K) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun z hz hdist ↦ ?_⟩
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
    rw [dist_eq_norm] at hdist ⊢
    rw [exteriorHerglotzExt_of_norm_le_one f heq.symm.le]
    have hnorm_bound : ‖exteriorHerglotzExt f z - exteriorHerglotzBdry f η‖ ≤
        (C₁ + C₂) * H * ‖z - η‖ ^ α := by
      rcases hz.lt_or_eq with hzgt | hzeq
      · rw [exteriorHerglotzExt_of_one_lt_norm f hzgt]
        set μ : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹ * z with hμ_def
        have hz0 : 0 < ‖z‖ := zero_lt_one.trans hzgt
        have hzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
        have hμs : μ ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, hμ_def, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hz0.le, inv_mul_cancel₀ hz0.ne']
        have hzμ_eq : ‖z - μ‖ = ‖z‖ - 1 := by
          rw [show z - μ = (((‖z‖ - 1 : ℝ) : ℂ) * μ) by rw [hμ_def]; push_cast; field_simp [hzC],
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            mem_sphere_zero_iff_norm.mp hμs, mul_one]
        have hzμ_le : ‖z - μ‖ ≤ ‖z - η‖ := by
          have := norm_sub_norm_le z η; rw [heq.symm] at this; linarith
        have hμη_le : ‖μ - η‖ ≤ ‖z - η‖ := by
          have hnsq : ∀ a b : ℂ, ‖a - b‖ ^ 2 =
              ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * starRingEnd ℂ b).re := fun a b ↦ by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
              Complex.normSq_eq_norm_sq]
          have hsq : ‖μ - η‖ ^ 2 ≤ ‖z - η‖ ^ 2 := by
            rw [hnsq μ η, hnsq z η, mem_sphere_zero_iff_norm.mp hμs, heq.symm,
              show (z * starRingEnd ℂ η).re = ‖z‖ * (μ * starRingEnd ℂ η).re by
                conv_lhs => rw [show z = ((‖z‖ : ℝ) : ℂ) * μ by rw [hμ_def]; field_simp [hzC]]
                rw [mul_assoc, Complex.re_ofReal_mul]]
            have hre_le : (μ * starRingEnd ℂ η).re ≤ 1 :=
              (Complex.re_le_norm _).trans (by
                rw [norm_mul, Complex.norm_conj, mem_sphere_zero_iff_norm.mp hμs, heq.symm,
                  mul_one])
            nlinarith
          nlinarith [norm_nonneg (μ - η), norm_nonneg (z - η)]
        have h1 := hnt f H hfH μ hμs z hzgt (by linarith)
        have h2 := hbdry f H hfH μ hμs η hηs
        calc ‖exteriorHerglotz f z - exteriorHerglotzBdry f η‖
            ≤ ‖exteriorHerglotz f z - exteriorHerglotzBdry f μ‖ +
                ‖exteriorHerglotzBdry f μ - exteriorHerglotzBdry f η‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le
                (exteriorHerglotz f z - exteriorHerglotzBdry f μ)
                (exteriorHerglotzBdry f μ - exteriorHerglotzBdry f η)
          _ ≤ C₁ * H * ‖z - μ‖ ^ α + C₂ * H * ‖μ - η‖ ^ α := add_le_add h1 h2
          _ ≤ C₁ * H * ‖z - η‖ ^ α + C₂ * H * ‖z - η‖ ^ α := by
              have := Real.rpow_le_rpow (norm_nonneg _) hzμ_le hα.le
              have := Real.rpow_le_rpow (norm_nonneg _) hμη_le hα.le
              gcongr
          _ = (C₁ + C₂) * H * ‖z - η‖ ^ α := by ring
      · rw [exteriorHerglotzExt_of_norm_le_one f hzeq.symm.le]
        have := hbdry f H hfH z (mem_sphere_zero_iff_norm.mpr hzeq.symm) η hηs
        have : 0 ≤ H * ‖z - η‖ ^ α := by positivity
        nlinarith
    calc ‖exteriorHerglotzExt f z - exteriorHerglotzBdry f η‖
        ≤ K * ‖z - η‖ ^ α := hnorm_bound.trans (by gcongr; linarith)
      _ < K * ((ε / K) ^ (1 / α)) ^ α :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (norm_nonneg _) hdist hα) hKpos
      _ = ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
          field_simp [hKpos.ne']

/-- Boundedness of the exterior Herglotz transform on `(Metric.closedBall 0 1)ᶜ` for `α`-Hölder
boundary data. -/
theorem isBounded_exteriorHerglotz_compl_closedBall {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α) :
    ∃ B : ℝ, ∀ z : ℂ, 1 < ‖z‖ → ‖exteriorHerglotz f z‖ ≤ B := by
  have hfC := continuousOn_of_holder_sphere hα hfH
  obtain ⟨s, hs, hbound⟩ := Filter.eventually_iff_exists_mem.mp
    (Metric.tendsto_nhds.mp (tendsto_exteriorHerglotz_cobounded hfC) 1 zero_lt_one)
  have hsc : IsBounded sᶜ := isBounded_def.mpr (by simpa using hs)
  obtain ⟨R, hR⟩ := hsc.subset_closedBall (0 : ℂ)
  let R' : ℝ := max R 2
  obtain ⟨B₁, hB₁⟩ := ((isCompact_closedBall (0 : ℂ) R').diff
    isOpen_ball).exists_bound_of_continuousOn
    ((continuousOn_exteriorHerglotzExt hα hα1 hfH).mono fun _ hz ↦ hz.2)
  refine ⟨max B₁ (‖circleFourierCoeff f 0‖ + 1), fun z hz ↦ ?_⟩
  by_cases hle : ‖z‖ ≤ R'
  · have h1 := hB₁ z ⟨mem_closedBall_zero_iff.mpr hle,
      by rw [mem_ball_zero_iff, not_lt]; exact hz.le⟩
    rw [exteriorHerglotzExt_of_one_lt_norm f hz] at h1; exact h1.trans (le_max_left _ _)
  · push Not at hle
    have hzs : z ∈ s := by
      by_contra hns; have := hR hns; rw [mem_closedBall_zero_iff] at this
      linarith [le_max_left R 2]
    have hdist := hbound z hzs; rw [dist_eq_norm] at hdist
    have htri := norm_le_norm_add_norm_sub' (exteriorHerglotz f z) (circleFourierCoeff f 0)
    exact (by linarith [norm_sub_rev (exteriorHerglotz f z) (circleFourierCoeff f 0)] :
      ‖exteriorHerglotz f z‖ ≤ ‖circleFourierCoeff f 0‖ + 1).trans (le_max_right _ _)

/-- **Real-part recovery**: if `f` is real-valued and `α`-Hölder on `Metric.sphere 0 1`, then the
real part of `exteriorHerglotzBdry f` equals the real part of `f` on `Metric.sphere 0 1`. -/
theorem re_exteriorHerglotzBdry_eq {f : ℂ → ℂ} {α H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hfH : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ η ∈ sphere (0 : ℂ) 1, ‖f ζ - f η‖ ≤ H * ‖ζ - η‖ ^ α)
    (hfR : ∀ ζ ∈ sphere (0 : ℂ) 1, (f ζ).im = 0) {η : ℂ} (hη : η ∈ sphere (0 : ℂ) 1) :
    (exteriorHerglotzBdry f η).re = (f η).re := by
  rw [exteriorHerglotzBdry_def, add_re,
    show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  have hre_comm : (∫ θ in (0 : ℝ)..(2 * Real.pi), (f (Complex.exp (Complex.I * θ)) - f η) *
      ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ((f (Complex.exp (Complex.I * θ)) - f η) *
        ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (integrable_bdry_integrand hα hα1 hfH hη)).symm
  rw [hre_comm]
  have hae : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), ((f (Complex.exp (Complex.I * θ)) - f η) *
      ((η + Complex.exp (Complex.I * θ)) / (η - Complex.exp (Complex.I * θ)))).re = 0 := by
    intro θ _
    set ζ : ℂ := Complex.exp (Complex.I * θ)
    have hζs : ζ ∈ sphere (0 : ℂ) 1 := exp_I_mul_mem_sphere θ
    have him : (f ζ - f η).im = 0 := by rw [sub_im, hfR ζ hζs, hfR η hη, sub_self]
    have hker_re : ((η + ζ) / (η - ζ)).re = 0 := by
      rw [div_re, Complex.normSq_eq_norm_sq (η - ζ), ← add_div, add_re, sub_re, add_im, sub_im,
        show (η.re + ζ.re) * (η.re - ζ.re) + (η.im + ζ.im) * (η.im - ζ.im) = ‖η‖ ^ 2 - ‖ζ‖ ^ 2 by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.normSq_apply]; ring,
        mem_sphere_zero_iff_norm.mp hη, mem_sphere_zero_iff_norm.mp hζs]
      simp
    rw [mul_re, him, hker_re, mul_zero, zero_mul, sub_self]
  rw [intervalIntegral.integral_congr hae, intervalIntegral.integral_zero, mul_zero, add_zero]

end Privalov

end Complex
