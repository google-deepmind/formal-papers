/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Ultra-Local Models, Intelligent PD Control, and Algebraic Estimators

This module develops the continuous-time foundations of SISO second-order model-free control
(MFC) on canonical `Mathlib` types:

1. **Second-order ultra-local models and intelligent proportional-derivative (iPD) control**:
   `Dynamics.IsSecondOrderUltraLocalOn`, `Dynamics.IsSecondOrderUltraLocal`, and
   `Dynamics.ipdErrorControl`, together with closed-loop error cancellation
   (`Dynamics.hasDerivAt_ipd_error_closedLoop`).
2. **Riachy's derivative-free integral reformulation**:
   `Dynamics.riachyAuxOutput` (`y_aux(t) = e(t) + K_d ∫_c^t e(σ) dσ`), showing that
   `y_aux'(t) = e'(t) + K_d e(t)` (`Dynamics.hasDerivAt_riachyAuxOutput`) and that `y_aux`
   satisfies a first-order ultra-local model with effective remainder `F(t) + K_d e'(t)`
   (`Dynamics.hasDerivAt_deriv_riachyAuxOutput`).
3. **Second-order sliding-window algebraic remainder estimator**:
   the quartic Beta-type probability kernel `Dynamics.secondOrderAlgebraicKernel`, the annihilating
   quadratic weight `Dynamics.secondOrderAlgebraicWeight`, the sliding-window estimator
   `Dynamics.secondOrderAlgebraicEst`, exact control and state cancellation via twice integration
   by parts (`Dynamics.secondOrderAlgebraicEst_eq_kernel_integral`), exact recovery of constant
   remainders (`Dynamics.secondOrderAlgebraicEst_eq_const`), and uniform approximation error bounds
   (`Dynamics.abs_secondOrderAlgebraicEst_sub_le`).
4. **Quadratic Hurwitz criterion and Lyapunov exponential stabilization**:
   exact equivalence `Dynamics.isQuadraticHurwitz_iff_pos` (`IsQuadraticHurwitz K_d K_p ↔
   0 < K_d ∧ 0 < K_p`), the strict quadratic Lyapunov energy `Dynamics.ipdLyapunovEnergy`,
   negative-definite dissipation `Dynamics.hasDerivAt_ipdLyapunovEnergy`, explicit exponential
   energy decay `Dynamics.ipdLyapunovEnergy_le_exp`, asymptotic convergence
   `Dynamics.tendsto_zero_of_secondOrder_ipd`, and concrete Hurwitz and undamped trajectories
   (`Dynamics.exists_secondOrder_ipd_witness_and_sharpness`).

## Main declarations

* `Dynamics.IsSecondOrderUltraLocalOn`, `Dynamics.isSecondOrderUltraLocalOn_def`,
  `Dynamics.isSecondOrderUltraLocalOn_iff`, `Dynamics.IsSecondOrderUltraLocal`,
  `Dynamics.isSecondOrderUltraLocal_def`, `Dynamics.isSecondOrderUltraLocal_iff`,
  `Dynamics.isSecondOrderUltraLocalOn_univ`.
* `Dynamics.ipdErrorControl`, `Dynamics.ipdErrorControl_def`, `Dynamics.ipdErrorControl_apply`,
  `Dynamics.hasDerivAt_ipd_error_closedLoop`.
* `Dynamics.riachyAuxOutput`, `Dynamics.riachyAuxOutput_def`, `Dynamics.riachyAuxOutput_apply`,
  `Dynamics.hasDerivAt_riachyAuxOutput`, `Dynamics.hasDerivAt_deriv_riachyAuxOutput`.
* `Dynamics.secondOrderAlgebraicKernel`, `Dynamics.secondOrderAlgebraicKernel_def`,
  `Dynamics.secondOrderAlgebraicKernel_apply`, `Dynamics.secondOrderAlgebraicKernel_nonneg`,
  `Dynamics.integral_secondOrderAlgebraicKernel_eq_one`.
* `Dynamics.secondOrderAlgebraicWeight`, `Dynamics.secondOrderAlgebraicWeight_def`,
  `Dynamics.secondOrderAlgebraicWeight_apply`,
  `Dynamics.integral_secondOrderAlgebraicWeight_eq_zero`,
  `Dynamics.integral_mul_secondOrderAlgebraicWeight_eq_zero`.
* `Dynamics.secondOrderAlgebraicEst`, `Dynamics.secondOrderAlgebraicEst_def`,
  `Dynamics.secondOrderAlgebraicEst_apply`, `Dynamics.secondOrderAlgebraicEst_eq_kernel_integral`,
  `Dynamics.secondOrderAlgebraicEst_eq_const`, `Dynamics.abs_secondOrderAlgebraicEst_sub_le`.
* `Dynamics.IsQuadraticHurwitz`, `Dynamics.isQuadraticHurwitz_def`,
  `Dynamics.isQuadraticHurwitz_iff`, `Dynamics.isQuadraticHurwitz_iff_pos`.
* `Dynamics.ipdLyapunovEnergy`, `Dynamics.ipdLyapunovEnergy_def`,
  `Dynamics.ipdLyapunovEnergy_apply`, `Dynamics.ipdLyapunovEnergy_nonneg`,
  `Dynamics.ipdLyapunovEnergy_le_mul`, `Dynamics.sq_le_ipdLyapunovEnergy`,
  `Dynamics.hasDerivAt_ipdLyapunovEnergy`, `Dynamics.ipdLyapunovEnergy_le_exp`,
  `Dynamics.tendsto_zero_of_secondOrder_ipd`,
  `Dynamics.exists_secondOrder_ipd_witness_and_sharpness`.

## References

* Loïck Degorre, Emmanuel Delaleau, Cédric Join, Michel Fliess, *Guidance and Control of
  Unmanned Surface Vehicles via HEOL*, arXiv:2505.00168 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Dynamics

/-! ### 1. Second-Order Ultra-Local Models and iPD Controllers -/

section SecondOrderIPD

/-- Classical **second-order ultra-local model** `y' = dy`, `dy' = F + α * u` on `s`. -/
def IsSecondOrderUltraLocalOn (F : ℝ → ℝ) (α : ℝ) (u y dy : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt y (dy t) t ∧ HasDerivAt dy (F t + α * u t) t

/-- Definitional unfolding of `Dynamics.IsSecondOrderUltraLocalOn`. -/
theorem isSecondOrderUltraLocalOn_def (F : ℝ → ℝ) (α : ℝ) (u y dy : ℝ → ℝ) (s : Set ℝ) :
    IsSecondOrderUltraLocalOn F α u y dy s =
      (∀ t ∈ s, HasDerivAt y (dy t) t ∧ HasDerivAt dy (F t + α * u t) t) := by rfl

/-- Equational characterization of `Dynamics.IsSecondOrderUltraLocalOn`. -/
theorem isSecondOrderUltraLocalOn_iff {F : ℝ → ℝ} {α : ℝ} {u y dy : ℝ → ℝ} {s : Set ℝ} :
    IsSecondOrderUltraLocalOn F α u y dy s ↔
      ∀ t ∈ s, HasDerivAt y (dy t) t ∧ HasDerivAt dy (F t + α * u t) t := by rfl

/-- Global classical **second-order ultra-local model** `y' = dy`, `dy' = F + α * u` on `ℝ`. -/
def IsSecondOrderUltraLocal (F : ℝ → ℝ) (α : ℝ) (u y dy : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt y (dy t) t ∧ HasDerivAt dy (F t + α * u t) t

/-- Definitional unfolding of `Dynamics.IsSecondOrderUltraLocal`. -/
theorem isSecondOrderUltraLocal_def (F : ℝ → ℝ) (α : ℝ) (u y dy : ℝ → ℝ) :
    IsSecondOrderUltraLocal F α u y dy =
      (∀ t : ℝ, HasDerivAt y (dy t) t ∧ HasDerivAt dy (F t + α * u t) t) := by rfl

/-- Equational characterization of `Dynamics.IsSecondOrderUltraLocal`. -/
theorem isSecondOrderUltraLocal_iff {F : ℝ → ℝ} {α : ℝ} {u y dy : ℝ → ℝ} :
    IsSecondOrderUltraLocal F α u y dy ↔
      ∀ t : ℝ, HasDerivAt y (dy t) t ∧ HasDerivAt dy (F t + α * u t) t := by rfl

/-- Global `IsSecondOrderUltraLocal` is equivalent to `IsSecondOrderUltraLocalOn ... Set.univ`. -/
theorem isSecondOrderUltraLocalOn_univ {F : ℝ → ℝ} {α : ℝ} {u y dy : ℝ → ℝ} :
    IsSecondOrderUltraLocalOn F α u y dy univ ↔ IsSecondOrderUltraLocal F α u y dy := by
  simp only [isSecondOrderUltraLocalOn_iff, isSecondOrderUltraLocal_iff, mem_univ, forall_const]

/-- **Intelligent proportional-derivative (iPD) error controller**:
`u_iPD(t) = -(K_p * e t + K_d * de t + Fhat t) / α`. -/
noncomputable def ipdErrorControl (α K_p K_d : ℝ) (Fhat e de : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(K_p * e t + K_d * de t + Fhat t) / α

/-- Definitional expression for `Dynamics.ipdErrorControl`. -/
theorem ipdErrorControl_def (α K_p K_d : ℝ) (Fhat e de : ℝ → ℝ) (t : ℝ) :
    ipdErrorControl α K_p K_d Fhat e de t =
      -(K_p * e t + K_d * de t + Fhat t) / α := by rfl

/-- Pointwise evaluation of `Dynamics.ipdErrorControl`. -/
@[simp, grind =]
lemma ipdErrorControl_apply (α K_p K_d : ℝ) (Fhat e de : ℝ → ℝ) (t : ℝ) :
    ipdErrorControl α K_p K_d Fhat e de t =
      -(K_p * e t + K_d * de t + Fhat t) / α := by rfl

/-- **Closed-loop iPD error dynamics**: when `α ≠ 0` and
`HasDerivAt de (F t + α * ipdErrorControl α K_p K_d Fhat e de t) t`, the second derivative satisfies
`HasDerivAt de (-K_d * de t - K_p * e t + (F t - Fhat t)) t`. -/
theorem hasDerivAt_ipd_error_closedLoop {F Fhat e de : ℝ → ℝ} {α K_p K_d t : ℝ} (hα : α ≠ 0)
    (hde : HasDerivAt de (F t + α * ipdErrorControl α K_p K_d Fhat e de t) t) :
    HasDerivAt de (-K_d * de t - K_p * e t + (F t - Fhat t)) t := by
  refine hde.congr_deriv ?_
  rw [ipdErrorControl_apply, mul_div_cancel₀ _ hα]
  ring

end SecondOrderIPD

/-! ### 2. Riachy's Derivative-Free Integral Reformulation -/

section RiachyReformulation

/-- **Riachy's auxiliary output signal** `y_aux(t) = e(t) + K_d * ∫ σ in c..t, e σ`, reducing a
second-order ultra-local error equation to a first-order one without differentiating `e`. -/
noncomputable def riachyAuxOutput (K_d c : ℝ) (e : ℝ → ℝ) (t : ℝ) : ℝ :=
  e t + K_d * ∫ σ in c..t, e σ

/-- Definitional expression for `Dynamics.riachyAuxOutput`. -/
theorem riachyAuxOutput_def (K_d c : ℝ) (e : ℝ → ℝ) (t : ℝ) :
    riachyAuxOutput K_d c e t = e t + K_d * ∫ σ in c..t, e σ := by rfl

/-- Pointwise evaluation of `Dynamics.riachyAuxOutput`. -/
@[simp, grind =]
lemma riachyAuxOutput_apply (K_d c : ℝ) (e : ℝ → ℝ) (t : ℝ) :
    riachyAuxOutput K_d c e t = e t + K_d * ∫ σ in c..t, e σ := by rfl

/-- **First derivative of Riachy's auxiliary output**: when `e` is continuous and
`HasDerivAt e (de t) t`, `HasDerivAt (riachyAuxOutput K_d c e) (de t + K_d * e t) t`. -/
theorem hasDerivAt_riachyAuxOutput {e : ℝ → ℝ} {K_d c t : ℝ} {de : ℝ → ℝ}
    (he_cont : Continuous e) (he_deriv : HasDerivAt e (de t) t) :
    HasDerivAt (riachyAuxOutput K_d c e) (de t + K_d * e t) t := by
  have hint : HasDerivAt (fun s : ℝ ↦ ∫ σ in c..s, e σ) (e t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (he_cont.intervalIntegrable c t)
      (he_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      he_cont.continuousAt
  have hfun : riachyAuxOutput K_d c e = fun s ↦ e s + K_d * ∫ σ in c..s, e σ :=
    funext (riachyAuxOutput_apply K_d c e)
  rw [hfun]
  exact he_deriv.add (hint.const_mul K_d)

/-- **Effective first-order ultra-local dynamics for Riachy's auxiliary derivative**: if
`∀ s, HasDerivAt e (de s) s` and `HasDerivAt de (F t + α * u t) t`, then `s ↦ de s + K_d * e s`
has derivative `(F t + K_d * de t) + α * u t` at `t`. -/
theorem hasDerivAt_deriv_riachyAuxOutput {F u e de : ℝ → ℝ} {α K_d t : ℝ}
    (he : ∀ s : ℝ, HasDerivAt e (de s) s)
    (hde : HasDerivAt de (F t + α * u t) t) :
    HasDerivAt (fun s ↦ de s + K_d * e s) ((F t + K_d * de t) + α * u t) t := by
  refine (hde.add ((he t).const_mul K_d)).congr_deriv ?_
  ring

end RiachyReformulation

/-! ### 3. Second-Order Sliding-Window Algebraic Disturbance Estimator -/

section SecondOrderEstimator

/-- Quartic Beta-type probability kernel `30 * (T - σ) ^ 2 * σ ^ 2 / T ^ 5` on `[0, T]`. -/
noncomputable def secondOrderAlgebraicKernel (T σ : ℝ) : ℝ :=
  30 * (T - σ) ^ 2 * σ ^ 2 / T ^ 5

/-- Definitional expression for `Dynamics.secondOrderAlgebraicKernel`. -/
theorem secondOrderAlgebraicKernel_def (T σ : ℝ) :
    secondOrderAlgebraicKernel T σ = 30 * (T - σ) ^ 2 * σ ^ 2 / T ^ 5 := by rfl

/-- Pointwise evaluation of `Dynamics.secondOrderAlgebraicKernel`. -/
@[simp, grind =]
lemma secondOrderAlgebraicKernel_apply (T σ : ℝ) :
    secondOrderAlgebraicKernel T σ = 30 * (T - σ) ^ 2 * σ ^ 2 / T ^ 5 := by rfl

private lemma continuous_secondOrderAlgebraicKernel (T : ℝ) :
    Continuous (secondOrderAlgebraicKernel T) := by
  have hfun : secondOrderAlgebraicKernel T = fun σ ↦ 30 * (T - σ) ^ 2 * σ ^ 2 / T ^ 5 :=
    funext (secondOrderAlgebraicKernel_apply T)
  rw [hfun]
  fun_prop

/-- Nonnegativity of `Dynamics.secondOrderAlgebraicKernel T σ` for every `0 < T` and `σ : ℝ`. -/
theorem secondOrderAlgebraicKernel_nonneg {T σ : ℝ} (hT : 0 < T) :
    0 ≤ secondOrderAlgebraicKernel T σ := by
  rw [secondOrderAlgebraicKernel_apply]
  positivity

/-- Unit mass of `Dynamics.secondOrderAlgebraicKernel T` on `[0, T]` for every `T ≠ 0`. -/
theorem integral_secondOrderAlgebraicKernel_eq_one {T : ℝ} (hT : T ≠ 0) :
    ∫ σ in (0 : ℝ)..T, secondOrderAlgebraicKernel T σ = 1 := by
  let P : ℝ → ℝ := fun σ ↦ (10 * T ^ 2 * σ ^ 3 - 15 * T * σ ^ 4 + 6 * σ ^ 5) / T ^ 5
  have hP : ∀ σ ∈ uIcc (0 : ℝ) T, HasDerivAt P (secondOrderAlgebraicKernel T σ) σ := fun σ _ ↦ by
    have hd : HasDerivAt P
        ((10 * T ^ 2 * ((3 : ℕ) * σ ^ (3 - 1)) - 15 * T * ((4 : ℕ) * σ ^ (4 - 1)) +
          6 * ((5 : ℕ) * σ ^ (5 - 1))) / T ^ 5) σ :=
      ((((hasDerivAt_pow 3 σ).const_mul (10 * T ^ 2)).sub
        ((hasDerivAt_pow 4 σ).const_mul (15 * T))).add
        ((hasDerivAt_pow 5 σ).const_mul 6)).div_const (T ^ 5)
    refine hd.congr_deriv ?_
    rw [secondOrderAlgebraicKernel_apply]
    ring
  have hint : IntervalIntegrable (secondOrderAlgebraicKernel T) volume 0 T :=
    (continuous_secondOrderAlgebraicKernel T).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint]
  dsimp only [P]
  field_simp [hT]
  ring

/-- Quadratic annihilating weight `(T - σ) ^ 2 - 4 * (T - σ) * σ + σ ^ 2` equal to
`d²/dσ² ((1 / 2) * (T - σ) ^ 2 * σ ^ 2)`. -/
def secondOrderAlgebraicWeight (T σ : ℝ) : ℝ :=
  (T - σ) ^ 2 - 4 * (T - σ) * σ + σ ^ 2

/-- Definitional expression for `Dynamics.secondOrderAlgebraicWeight`. -/
theorem secondOrderAlgebraicWeight_def (T σ : ℝ) :
    secondOrderAlgebraicWeight T σ = (T - σ) ^ 2 - 4 * (T - σ) * σ + σ ^ 2 := by rfl

/-- Pointwise evaluation of `Dynamics.secondOrderAlgebraicWeight`. -/
@[simp, grind =]
lemma secondOrderAlgebraicWeight_apply (T σ : ℝ) :
    secondOrderAlgebraicWeight T σ = (T - σ) ^ 2 - 4 * (T - σ) * σ + σ ^ 2 := by rfl

private lemma continuous_secondOrderAlgebraicWeight (T : ℝ) :
    Continuous (secondOrderAlgebraicWeight T) := by
  have hfun : secondOrderAlgebraicWeight T = fun σ ↦ (T - σ) ^ 2 - 4 * (T - σ) * σ + σ ^ 2 :=
    funext (secondOrderAlgebraicWeight_apply T)
  rw [hfun]
  fun_prop

private lemma hasDerivAt_quartic_first (T σ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (T - r) ^ 2 * r ^ 2)
      (-(T - σ) * σ ^ 2 + (T - σ) ^ 2 * σ) σ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ T - r) (-1) σ := by
    simpa using (hasDerivAt_const σ T).fun_sub (hasDerivAt_id σ)
  have h2 : HasDerivAt (fun r : ℝ ↦ (T - r) ^ 2) ((2 : ℕ) * (T - σ) ^ (2 - 1) * (-1)) σ :=
    (hasDerivAt_pow 2 (T - σ)).comp σ h1
  have h3 : HasDerivAt (fun r : ℝ ↦ r ^ 2) ((2 : ℕ) * σ ^ (2 - 1)) σ := hasDerivAt_pow 2 σ
  refine ((h2.const_mul (1 / 2 : ℝ)).fun_mul h3).congr_deriv ?_
  ring

private lemma hasDerivAt_quartic_second (T σ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ -(T - r) * r ^ 2 + (T - r) ^ 2 * r)
      (secondOrderAlgebraicWeight T σ) σ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ T - r) (-1) σ := by
    simpa using (hasDerivAt_const σ T).fun_sub (hasDerivAt_id σ)
  have h2 : HasDerivAt (fun r : ℝ ↦ (T - r) ^ 2) ((2 : ℕ) * (T - σ) ^ (2 - 1) * (-1)) σ :=
    (hasDerivAt_pow 2 (T - σ)).comp σ h1
  have h3 : HasDerivAt (fun r : ℝ ↦ r ^ 2) ((2 : ℕ) * σ ^ (2 - 1)) σ := hasDerivAt_pow 2 σ
  refine ((h1.neg.fun_mul h3).fun_add (h2.fun_mul (hasDerivAt_id σ))).congr_deriv ?_
  dsimp only [Pi.neg_apply, id_eq]
  rw [secondOrderAlgebraicWeight_apply]
  ring

/-- Zeroth moment of `Dynamics.secondOrderAlgebraicWeight T` vanishes on `[0, T]`. -/
theorem integral_secondOrderAlgebraicWeight_eq_zero (T : ℝ) :
    ∫ σ in (0 : ℝ)..T, secondOrderAlgebraicWeight T σ = 0 := by
  have hint : IntervalIntegrable (secondOrderAlgebraicWeight T) volume 0 T :=
    (continuous_secondOrderAlgebraicWeight T).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ ↦ hasDerivAt_quartic_second T σ) hint]
  ring

/-- First moment of `Dynamics.secondOrderAlgebraicWeight T` vanishes on `[0, T]`. -/
theorem integral_mul_secondOrderAlgebraicWeight_eq_zero (T : ℝ) :
    ∫ σ in (0 : ℝ)..T, σ * secondOrderAlgebraicWeight T σ = 0 := by
  let Q : ℝ → ℝ := fun r ↦
    r * (-(T - r) * r ^ 2 + (T - r) ^ 2 * r) - (1 / 2 : ℝ) * (T - r) ^ 2 * r ^ 2
  have hQ : ∀ σ ∈ uIcc (0 : ℝ) T, HasDerivAt Q (σ * secondOrderAlgebraicWeight T σ) σ :=
    fun σ _ ↦ by
      refine (((hasDerivAt_id σ).fun_mul (hasDerivAt_quartic_second T σ)).fun_sub
        (hasDerivAt_quartic_first T σ)).congr_deriv ?_
      dsimp only [id_eq]
      ring
  have hint : IntervalIntegrable (fun σ ↦ σ * secondOrderAlgebraicWeight T σ) volume 0 T :=
    (continuous_id.mul (continuous_secondOrderAlgebraicWeight T)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ hint]
  dsimp only [Q]
  ring

/-- **Second-order sliding-window algebraic remainder estimator** over `[t - T, t]`:
`(60 / T ^ 5) * ∫ σ in 0..T, (secondOrderAlgebraicWeight T σ * y (σ + t - T) -
  (α / 2) * (T - σ) ^ 2 * σ ^ 2 * u (σ + t - T))`. -/
noncomputable def secondOrderAlgebraicEst (α T : ℝ) (y u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (60 / T ^ 5) * ∫ σ in (0 : ℝ)..T,
    (secondOrderAlgebraicWeight T σ * y (σ + t - T) -
      (α / 2) * (T - σ) ^ 2 * σ ^ 2 * u (σ + t - T))

/-- Definitional expression for `Dynamics.secondOrderAlgebraicEst`. -/
theorem secondOrderAlgebraicEst_def (α T : ℝ) (y u : ℝ → ℝ) (t : ℝ) :
    secondOrderAlgebraicEst α T y u t =
      (60 / T ^ 5) * ∫ σ in (0 : ℝ)..T,
        (secondOrderAlgebraicWeight T σ * y (σ + t - T) -
          (α / 2) * (T - σ) ^ 2 * σ ^ 2 * u (σ + t - T)) := by rfl

/-- Pointwise evaluation of `Dynamics.secondOrderAlgebraicEst`. -/
@[simp, grind =]
lemma secondOrderAlgebraicEst_apply (α T : ℝ) (y u : ℝ → ℝ) (t : ℝ) :
    secondOrderAlgebraicEst α T y u t =
      (60 / T ^ 5) * ∫ σ in (0 : ℝ)..T,
        (secondOrderAlgebraicWeight T σ * y (σ + t - T) -
          (α / 2) * (T - σ) ^ 2 * σ ^ 2 * u (σ + t - T)) := by rfl

private lemma intervalIntegrable_shift_sub {g : ℝ → ℝ} {t T : ℝ}
    (hg : IntervalIntegrable g volume (t - T) t) :
    IntervalIntegrable (fun σ ↦ g (σ + t - T)) volume 0 T := by
  have h1 := hg.comp_add_right (t - T)
  have hfun : (fun σ : ℝ ↦ g (σ + (t - T))) = fun σ ↦ g (σ + t - T) := by
    ext σ; ring_nf
  rw [hfun] at h1
  simpa only [sub_self, sub_sub_cancel] using h1

/-- **Control and state cancellation via twice integration by parts**: for `0 < T`, `y` and `dy`
continuous on `[t - T, t]`, `IsSecondOrderUltraLocalOn F α u y dy (Ioo (t - T) t)`, and `F, u`
interval integrable on `[t - T, t]`,
`secondOrderAlgebraicEst α T y u t = ∫ σ in 0..T, secondOrderAlgebraicKernel T σ * F (σ + t - T)`.
-/
theorem secondOrderAlgebraicEst_eq_kernel_integral {F u y dy : ℝ → ℝ} {α T t : ℝ} (hT : 0 < T)
    (hy_cont : ContinuousOn y (Icc (t - T) t))
    (hdy_cont : ContinuousOn dy (Icc (t - T) t))
    (hy_sol : IsSecondOrderUltraLocalOn F α u y dy (Ioo (t - T) t))
    (hF_int : IntervalIntegrable F volume (t - T) t)
    (hu_int : IntervalIntegrable u volume (t - T) t) :
    secondOrderAlgebraicEst α T y u t =
      ∫ σ in (0 : ℝ)..T, secondOrderAlgebraicKernel T σ * F (σ + t - T) := by
  have hmap : MapsTo (fun σ : ℝ ↦ σ + t - T) (Icc 0 T) (Icc (t - T) t) := fun σ hσ ↦
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hy_sh_cont : ContinuousOn (fun σ ↦ y (σ + t - T)) (Icc 0 T) :=
    hy_cont.comp (by fun_prop) hmap
  have hdy_sh_cont : ContinuousOn (fun σ ↦ dy (σ + t - T)) (Icc 0 T) :=
    hdy_cont.comp (by fun_prop) hmap
  have hF_sh_int : IntervalIntegrable (fun σ ↦ F (σ + t - T)) volume 0 T :=
    intervalIntegrable_shift_sub hF_int
  have hu_sh_int : IntervalIntegrable (fun σ ↦ u (σ + t - T)) volume 0 T :=
    intervalIntegrable_shift_sub hu_int
  let φ0 : ℝ → ℝ := fun σ ↦ (1 / 2 : ℝ) * (T - σ) ^ 2 * σ ^ 2
  let φ1 : ℝ → ℝ := fun σ ↦ -(T - σ) * σ ^ 2 + (T - σ) ^ 2 * σ
  have hshift_deriv : ∀ σ : ℝ, HasDerivAt (fun r : ℝ ↦ r + t - T) 1 σ := fun σ ↦ by
    simpa using (((hasDerivAt_id σ).add_const t).sub_const T)
  have hmem_Ioo : ∀ {σ : ℝ}, σ ∈ Ioo (0 : ℝ) T → σ + t - T ∈ Ioo (t - T) t := fun hσ ↦
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hg1_deriv : ∀ σ ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun r : ℝ ↦ φ1 r * y (r + t - T))
        (secondOrderAlgebraicWeight T σ * y (σ + t - T) + φ1 σ * dy (σ + t - T)) σ :=
    fun σ hσ ↦ by
      have hy_s : HasDerivAt (fun r : ℝ ↦ y (r + t - T)) (dy (σ + t - T)) σ := by
        simpa only [Function.comp_def, mul_one] using
          (hy_sol (σ + t - T) (hmem_Ioo hσ)).1.comp σ (hshift_deriv σ)
      exact (hasDerivAt_quartic_second T σ).mul hy_s
  have hi_wy : IntervalIntegrable
      (fun σ ↦ secondOrderAlgebraicWeight T σ * y (σ + t - T)) volume 0 T :=
    ((continuous_secondOrderAlgebraicWeight T).continuousOn.mul
      hy_sh_cont).intervalIntegrable_of_Icc hT.le
  have hi_φ1dy : IntervalIntegrable (fun σ ↦ φ1 σ * dy (σ + t - T)) volume 0 T :=
    ((by fun_prop : Continuous φ1).continuousOn.mul hdy_sh_cont).intervalIntegrable_of_Icc hT.le
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    ((by fun_prop : Continuous φ1).continuousOn.mul hy_sh_cont) hg1_deriv (hi_wy.add hi_φ1dy)
  dsimp only [Pi.mul_apply] at hftc1
  have hb1 : φ1 T * y (T + t - T) - φ1 0 * y (0 + t - T) = 0 := by
    dsimp only [φ1]; ring
  rw [hb1, intervalIntegral.integral_add hi_wy hi_φ1dy] at hftc1
  have hg0_deriv : ∀ σ ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun r : ℝ ↦ φ0 r * dy (r + t - T))
        (φ1 σ * dy (σ + t - T) +
          φ0 σ * (F (σ + t - T) + α * u (σ + t - T))) σ := fun σ hσ ↦ by
    have hdy_s : HasDerivAt (fun r : ℝ ↦ dy (r + t - T))
        (F (σ + t - T) + α * u (σ + t - T)) σ := by
      simpa only [Function.comp_def, mul_one] using
        (hy_sol (σ + t - T) (hmem_Ioo hσ)).2.comp σ (hshift_deriv σ)
    exact (hasDerivAt_quartic_first T σ).mul hdy_s
  have hi_φ0F : IntervalIntegrable (fun σ ↦ φ0 σ * F (σ + t - T)) volume 0 T :=
    hF_sh_int.continuousOn_mul (by fun_prop : Continuous φ0).continuousOn
  have hi_φ0αu : IntervalIntegrable
      (fun σ ↦ (α / 2) * (T - σ) ^ 2 * σ ^ 2 * u (σ + t - T)) volume 0 T := by
    have h1 : IntervalIntegrable
        (fun σ ↦ ((α / 2) * (T - σ) ^ 2 * σ ^ 2) * u (σ + t - T)) volume 0 T :=
      hu_sh_int.continuousOn_mul (g := fun σ ↦ (α / 2) * (T - σ) ^ 2 * σ ^ 2) (by fun_prop)
    simpa only [mul_assoc] using h1
  have hi_g0' : IntervalIntegrable
      (fun σ ↦ φ1 σ * dy (σ + t - T) + φ0 σ * (F (σ + t - T) + α * u (σ + t - T))) volume 0 T := by
    have hcongr : (fun σ ↦ φ1 σ * dy (σ + t - T) + φ0 σ * (F (σ + t - T) + α * u (σ + t - T))) =
        fun σ ↦ (φ1 σ * dy (σ + t - T) + φ0 σ * F (σ + t - T)) +
          (α / 2) * (T - σ) ^ 2 * σ ^ 2 * u (σ + t - T) := funext fun σ ↦ by
      dsimp only [φ0]; ring
    rw [hcongr]
    exact (hi_φ1dy.add hi_φ0F).add hi_φ0αu
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    ((by fun_prop : Continuous φ0).continuousOn.mul hdy_sh_cont) hg0_deriv hi_g0'
  dsimp only [Pi.mul_apply] at hftc0
  have hb0 : φ0 T * dy (T + t - T) - φ0 0 * dy (0 + t - T) = 0 := by
    dsimp only [φ0]; ring
  rw [hb0] at hftc0
  have hsplit0 :
      (∫ σ in (0 : ℝ)..T, φ1 σ * dy (σ + t - T) + φ0 σ * (F (σ + t - T) + α * u (σ + t - T))) =
        (∫ σ in (0 : ℝ)..T, φ1 σ * dy (σ + t - T)) +
          (∫ σ in (0 : ℝ)..T, φ0 σ * F (σ + t - T)) +
          ∫ σ in (0 : ℝ)..T, (α / 2) * (T - σ) ^ 2 * σ ^ 2 * u (σ + t - T) := by
    have hcongr : (fun σ ↦ φ1 σ * dy (σ + t - T) + φ0 σ * (F (σ + t - T) + α * u (σ + t - T))) =
        fun σ ↦ (φ1 σ * dy (σ + t - T) + φ0 σ * F (σ + t - T)) +
          (α / 2) * (T - σ) ^ 2 * σ ^ 2 * u (σ + t - T) := funext fun σ ↦ by
      dsimp only [φ0]; ring
    rw [hcongr, intervalIntegral.integral_add (hi_φ1dy.add hi_φ0F) hi_φ0αu,
      intervalIntegral.integral_add hi_φ1dy hi_φ0F]
  rw [hsplit0] at hftc0
  have hsub_int :
      (∫ σ in (0 : ℝ)..T,
          (secondOrderAlgebraicWeight T σ * y (σ + t - T) -
            (α / 2) * (T - σ) ^ 2 * σ ^ 2 * u (σ + t - T))) =
        ∫ σ in (0 : ℝ)..T, φ0 σ * F (σ + t - T) := by
    rw [intervalIntegral.integral_sub hi_wy hi_φ0αu]
    linarith [hftc1, hftc0]
  rw [secondOrderAlgebraicEst_apply, hsub_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  rw [secondOrderAlgebraicKernel_apply]
  dsimp only [φ0]
  ring

/-- **Exact recovery of a constant remainder `Φ`**: under the regularity hypotheses of
`secondOrderAlgebraicEst_eq_kernel_integral` with `F = fun _ ↦ Φ`,
`secondOrderAlgebraicEst α T y u t = Φ`. -/
theorem secondOrderAlgebraicEst_eq_const {u y dy : ℝ → ℝ} {Φ α T t : ℝ} (hT : 0 < T)
    (hy_cont : ContinuousOn y (Icc (t - T) t))
    (hdy_cont : ContinuousOn dy (Icc (t - T) t))
    (hy_sol : IsSecondOrderUltraLocalOn (fun _ ↦ Φ) α u y dy (Ioo (t - T) t))
    (hu_int : IntervalIntegrable u volume (t - T) t) :
    secondOrderAlgebraicEst α T y u t = Φ := by
  rw [secondOrderAlgebraicEst_eq_kernel_integral hT hy_cont hdy_cont hy_sol
    intervalIntegrable_const hu_int, intervalIntegral.integral_mul_const,
    integral_secondOrderAlgebraicKernel_eq_one hT.ne', one_mul]

/-- **Uniform approximation error bound**: under the hypotheses of
`secondOrderAlgebraicEst_eq_kernel_integral`, if `|F s - Φ| ≤ M` on `[t - T, t]`, then
`|secondOrderAlgebraicEst α T y u t - Φ| ≤ M`. -/
theorem abs_secondOrderAlgebraicEst_sub_le {F u y dy : ℝ → ℝ} {Φ α T t M : ℝ} (hT : 0 < T)
    (hy_cont : ContinuousOn y (Icc (t - T) t))
    (hdy_cont : ContinuousOn dy (Icc (t - T) t))
    (hy_sol : IsSecondOrderUltraLocalOn F α u y dy (Ioo (t - T) t))
    (hF_int : IntervalIntegrable F volume (t - T) t)
    (hu_int : IntervalIntegrable u volume (t - T) t)
    (hM : ∀ s ∈ Icc (t - T) t, |F s - Φ| ≤ M) :
    |secondOrderAlgebraicEst α T y u t - Φ| ≤ M := by
  rw [secondOrderAlgebraicEst_eq_kernel_integral hT hy_cont hdy_cont hy_sol hF_int hu_int]
  have hF_sh_int : IntervalIntegrable (fun σ ↦ F (σ + t - T)) volume 0 T :=
    intervalIntegrable_shift_sub hF_int
  have hkF_int : IntervalIntegrable
      (fun σ ↦ secondOrderAlgebraicKernel T σ * F (σ + t - T)) volume 0 T :=
    hF_sh_int.continuousOn_mul (continuous_secondOrderAlgebraicKernel T).continuousOn
  have hkΦ_int : IntervalIntegrable
      (fun σ ↦ secondOrderAlgebraicKernel T σ * Φ) volume 0 T :=
    ((continuous_secondOrderAlgebraicKernel T).mul continuous_const).intervalIntegrable 0 T
  have hΦ_eq : Φ = ∫ σ in (0 : ℝ)..T, secondOrderAlgebraicKernel T σ * Φ := by
    rw [intervalIntegral.integral_mul_const, integral_secondOrderAlgebraicKernel_eq_one hT.ne',
      one_mul]
  have hdiff :
      (∫ σ in (0 : ℝ)..T, secondOrderAlgebraicKernel T σ * F (σ + t - T)) - Φ =
        ∫ σ in (0 : ℝ)..T, secondOrderAlgebraicKernel T σ * (F (σ + t - T) - Φ) := by
    conv_lhs => rhs; rw [hΦ_eq]
    rw [← intervalIntegral.integral_sub hkF_int hkΦ_int]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    ring
  have hdiff_int : IntervalIntegrable
      (fun σ ↦ secondOrderAlgebraicKernel T σ * (F (σ + t - T) - Φ)) volume 0 T := by
    rw [show (fun σ ↦ secondOrderAlgebraicKernel T σ * (F (σ + t - T) - Φ)) =
        fun σ ↦ secondOrderAlgebraicKernel T σ * F (σ + t - T) -
          secondOrderAlgebraicKernel T σ * Φ from funext fun σ ↦ by ring]
    exact hkF_int.sub hkΦ_int
  have hdom_int : IntervalIntegrable
      (fun σ ↦ secondOrderAlgebraicKernel T σ * M) volume 0 T :=
    ((continuous_secondOrderAlgebraicKernel T).mul continuous_const).intervalIntegrable 0 T
  have hmono :
      (∫ σ in (0 : ℝ)..T, |secondOrderAlgebraicKernel T σ * (F (σ + t - T) - Φ)|) ≤
        ∫ σ in (0 : ℝ)..T, secondOrderAlgebraicKernel T σ * M := by
    refine intervalIntegral.integral_mono_on hT.le hdiff_int.abs hdom_int fun σ hσ ↦ ?_
    have hk_nn := secondOrderAlgebraicKernel_nonneg (σ := σ) hT
    rw [abs_mul, abs_of_nonneg hk_nn]
    exact mul_le_mul_of_nonneg_left
      (hM (σ + t - T) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩) hk_nn
  have hdom_eval : (∫ σ in (0 : ℝ)..T, secondOrderAlgebraicKernel T σ * M) = M := by
    rw [intervalIntegral.integral_mul_const, integral_secondOrderAlgebraicKernel_eq_one hT.ne',
      one_mul]
  rw [hdiff]
  calc |∫ σ in (0 : ℝ)..T, secondOrderAlgebraicKernel T σ * (F (σ + t - T) - Φ)|
    _ ≤ ∫ σ in (0 : ℝ)..T, |secondOrderAlgebraicKernel T σ * (F (σ + t - T) - Φ)| :=
        intervalIntegral.abs_integral_le_integral_abs hT.le
    _ ≤ M := hmono.trans_eq hdom_eval

end SecondOrderEstimator

/-! ### 4. Quadratic Hurwitz Criterion and Lyapunov Exponential Stabilization -/

section HurwitzAndLyapunov

/-- A quadratic characteristic polynomial `s ^ 2 + K_d * s + K_p` is **Hurwitz** when every
complex root has strictly negative real part. -/
def IsQuadraticHurwitz (K_d K_p : ℝ) : Prop :=
  ∀ s : ℂ, s ^ 2 + (K_d : ℂ) * s + (K_p : ℂ) = 0 → s.re < 0

/-- Definitional unfolding of `Dynamics.IsQuadraticHurwitz`. -/
theorem isQuadraticHurwitz_def (K_d K_p : ℝ) :
    IsQuadraticHurwitz K_d K_p =
      (∀ s : ℂ, s ^ 2 + (K_d : ℂ) * s + (K_p : ℂ) = 0 → s.re < 0) := by rfl

/-- Equational characterization of `Dynamics.IsQuadraticHurwitz`. -/
theorem isQuadraticHurwitz_iff {K_d K_p : ℝ} :
    IsQuadraticHurwitz K_d K_p ↔
      ∀ s : ℂ, s ^ 2 + (K_d : ℂ) * s + (K_p : ℂ) = 0 → s.re < 0 := by rfl

/-- **Routh–Hurwitz criterion for quadratic polynomials**: `s ^ 2 + K_d * s + K_p` has all
roots in `{s : ℂ | s.re < 0}` if and only if `0 < K_d` and `0 < K_p`. -/
theorem isQuadraticHurwitz_iff_pos {K_d K_p : ℝ} :
    IsQuadraticHurwitz K_d K_p ↔ 0 < K_d ∧ 0 < K_p := by
  constructor
  · intro hH
    by_cases hΔ : 0 ≤ K_d ^ 2 - 4 * K_p
    · let r : ℝ := Real.sqrt (K_d ^ 2 - 4 * K_p)
      have hr_sq : r ^ 2 = K_d ^ 2 - 4 * K_p := Real.sq_sqrt hΔ
      let s1 : ℝ := (-K_d + r) / 2
      let s2 : ℝ := (-K_d - r) / 2
      have hs1_root : (s1 : ℂ) ^ 2 + (K_d : ℂ) * (s1 : ℂ) + (K_p : ℂ) = 0 := by
        have hreal : s1 ^ 2 + K_d * s1 + K_p = 0 := by
          dsimp only [s1]
          linarith [show ((-K_d + r) / 2) ^ 2 + K_d * ((-K_d + r) / 2) + K_p =
            (r ^ 2 - (K_d ^ 2 - 4 * K_p)) / 4 by ring]
        exact_mod_cast hreal
      have hs2_root : (s2 : ℂ) ^ 2 + (K_d : ℂ) * (s2 : ℂ) + (K_p : ℂ) = 0 := by
        have hreal : s2 ^ 2 + K_d * s2 + K_p = 0 := by
          dsimp only [s2]
          linarith [show ((-K_d - r) / 2) ^ 2 + K_d * ((-K_d - r) / 2) + K_p =
            (r ^ 2 - (K_d ^ 2 - 4 * K_p)) / 4 by ring]
        exact_mod_cast hreal
      have hs1_neg : s1 < 0 := by simpa using hH (s1 : ℂ) hs1_root
      have hs2_neg : s2 < 0 := by simpa using hH (s2 : ℂ) hs2_root
      have hKd : 0 < K_d := by
        have hsum : s1 + s2 = -K_d := by dsimp only [s1, s2]; ring
        linarith
      have hKp : 0 < K_p := by
        have hprod : s1 * s2 = K_p := by
          dsimp only [s1, s2]
          linarith [show ((-K_d + r) / 2) * ((-K_d - r) / 2) =
            (K_d ^ 2 - r ^ 2) / 4 by ring]
        nlinarith
      exact ⟨hKd, hKp⟩
    · push Not at hΔ
      have hΔ_pos : 0 < 4 * K_p - K_d ^ 2 := by linarith
      let ω : ℝ := Real.sqrt (4 * K_p - K_d ^ 2) / 2
      have hω_sq : ω ^ 2 = K_p - K_d ^ 2 / 4 := by
        dsimp only [ω]
        have hsq : Real.sqrt (4 * K_p - K_d ^ 2) ^ 2 = 4 * K_p - K_d ^ 2 :=
          Real.sq_sqrt hΔ_pos.le
        linarith [show (Real.sqrt (4 * K_p - K_d ^ 2) / 2) ^ 2 =
          Real.sqrt (4 * K_p - K_d ^ 2) ^ 2 / 4 by ring]
      let s : ℂ := ⟨-K_d / 2, ω⟩
      have hs_root : s ^ 2 + (K_d : ℂ) * s + (K_p : ℂ) = 0 := by
        apply Complex.ext
        · simp only [s, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re]
          linarith
        · simp only [s, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im]
          ring
      have hs_neg : -K_d / 2 < 0 := by simpa [s] using hH s hs_root
      have hKd : 0 < K_d := by linarith
      have hKp : 0 < K_p := by nlinarith [sq_nonneg K_d]
      exact ⟨hKd, hKp⟩
  · rintro ⟨hKd, hKp⟩ s hs
    have hre : s.re ^ 2 - s.im ^ 2 + K_d * s.re + K_p = 0 := by
      have h := congrArg Complex.re hs
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re] at h
      linarith
    have him : (2 * s.re + K_d) * s.im = 0 := by
      have h := congrArg Complex.im hs
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im] at h
      linarith
    rcases mul_eq_zero.mp him with h1 | h2
    · linarith
    · rw [h2] at hre
      by_contra hge
      push Not at hge
      nlinarith

/-- Strict quadratic Lyapunov energy for the second-order iPD error system:
`V(e, de) = (1 / 2) * (de + (K_d / 2) * e) ^ 2 + (1 / 2) * (K_p + K_d ^ 2 / 4) * e ^ 2`. -/
noncomputable def ipdLyapunovEnergy (K_d K_p e de : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (de + (K_d / 2) * e) ^ 2 + (1 / 2 : ℝ) * (K_p + K_d ^ 2 / 4) * e ^ 2

/-- Definitional expression for `Dynamics.ipdLyapunovEnergy`. -/
theorem ipdLyapunovEnergy_def (K_d K_p e de : ℝ) :
    ipdLyapunovEnergy K_d K_p e de =
      (1 / 2 : ℝ) * (de + (K_d / 2) * e) ^ 2 +
        (1 / 2 : ℝ) * (K_p + K_d ^ 2 / 4) * e ^ 2 := by rfl

/-- Pointwise evaluation of `Dynamics.ipdLyapunovEnergy`. -/
@[simp, grind =]
lemma ipdLyapunovEnergy_apply (K_d K_p e de : ℝ) :
    ipdLyapunovEnergy K_d K_p e de =
      (1 / 2 : ℝ) * (de + (K_d / 2) * e) ^ 2 +
        (1 / 2 : ℝ) * (K_p + K_d ^ 2 / 4) * e ^ 2 := by rfl

/-- Nonnegativity of `Dynamics.ipdLyapunovEnergy` whenever `0 ≤ K_p`. -/
theorem ipdLyapunovEnergy_nonneg {K_d K_p e de : ℝ} (hKp : 0 ≤ K_p) :
    0 ≤ ipdLyapunovEnergy K_d K_p e de := by
  rw [ipdLyapunovEnergy_apply]
  positivity

/-- Coercivity lower bounds on `e ^ 2` and `de ^ 2` in terms of `Dynamics.ipdLyapunovEnergy`. -/
theorem sq_le_ipdLyapunovEnergy {K_d K_p e de : ℝ} (hKp : 0 < K_p) :
    e ^ 2 ≤ (2 / K_p) * ipdLyapunovEnergy K_d K_p e de ∧
      de ^ 2 ≤ 4 * ipdLyapunovEnergy K_d K_p e de := by
  rw [ipdLyapunovEnergy_apply]
  refine ⟨?_, ?_⟩
  · have h1 : (1 / 2 : ℝ) * K_p * e ^ 2 ≤
        (1 / 2 : ℝ) * (de + (K_d / 2) * e) ^ 2 + (1 / 2 : ℝ) * (K_p + K_d ^ 2 / 4) * e ^ 2 := by
      nlinarith [sq_nonneg (de + (K_d / 2) * e), sq_nonneg K_d, sq_nonneg e]
    calc e ^ 2 = (2 / K_p) * ((1 / 2 : ℝ) * K_p * e ^ 2) := by field_simp [hKp.ne']
      _ ≤ (2 / K_p) * ((1 / 2 : ℝ) * (de + (K_d / 2) * e) ^ 2 +
            (1 / 2 : ℝ) * (K_p + K_d ^ 2 / 4) * e ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  · nlinarith [sq_nonneg (de + K_d * e), sq_nonneg e]

/-- Quadratic upper bound of `Dynamics.ipdLyapunovEnergy` by the dissipation form
`de ^ 2 + K_p * e ^ 2`. -/
theorem ipdLyapunovEnergy_le_mul {K_d K_p e de : ℝ} (hKp : 0 < K_p) :
    ipdLyapunovEnergy K_d K_p e de ≤
      (1 + 3 * K_d ^ 2 / (8 * K_p)) * (de ^ 2 + K_p * e ^ 2) := by
  rw [ipdLyapunovEnergy_apply]
  have hsum :
      (1 + 3 * K_d ^ 2 / (8 * K_p)) * (de ^ 2 + K_p * e ^ 2) -
        ((1 / 2 : ℝ) * (de + (K_d / 2) * e) ^ 2 + (1 / 2 : ℝ) * (K_p + K_d ^ 2 / 4) * e ^ 2) =
      (1 / 2 : ℝ) * (de - (K_d / 2) * e) ^ 2 + (1 / 2 : ℝ) * K_p * e ^ 2 +
        (3 * K_d ^ 2 / (8 * K_p)) * de ^ 2 := by
    field_simp [hKp.ne']
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (de - (K_d / 2) * e) ^ 2 + (1 / 2 : ℝ) * K_p * e ^ 2 +
      (3 * K_d ^ 2 / (8 * K_p)) * de ^ 2 := by
    positivity
  linarith

/-- **Lyapunov dissipation identity**: along `HasDerivAt e (de t) t` and
`HasDerivAt de (-K_d * de t - K_p * e t) t`, the derivative of
`ipdLyapunovEnergy K_d K_p (e s) (de s)` at `t` is `-(K_d / 2) * (de t ^ 2 + K_p * e t ^ 2)`. -/
theorem hasDerivAt_ipdLyapunovEnergy {e de : ℝ → ℝ} {K_d K_p t : ℝ}
    (he : HasDerivAt e (de t) t)
    (hde : HasDerivAt de (-K_d * de t - K_p * e t) t) :
    HasDerivAt (fun s ↦ ipdLyapunovEnergy K_d K_p (e s) (de s))
      (-(K_d / 2) * (de t ^ 2 + K_p * e t ^ 2)) t := by
  have hfun : (fun s ↦ ipdLyapunovEnergy K_d K_p (e s) (de s)) =
      fun s ↦ (1 / 2 : ℝ) * (de s + (K_d / 2) * e s) ^ 2 +
        (1 / 2 : ℝ) * (K_p + K_d ^ 2 / 4) * e s ^ 2 :=
    funext fun s ↦ ipdLyapunovEnergy_apply K_d K_p (e s) (de s)
  rw [hfun]
  have h1 : HasDerivAt (fun s ↦ (de s + (K_d / 2) * e s) ^ 2)
      ((2 : ℕ) * (de t + (K_d / 2) * e t) ^ (2 - 1) *
        ((-K_d * de t - K_p * e t) + (K_d / 2) * de t)) t :=
    (hde.fun_add (he.const_mul (K_d / 2))).pow 2
  have h2 : HasDerivAt (fun s ↦ e s ^ 2) ((2 : ℕ) * e t ^ (2 - 1) * de t) t :=
    he.pow 2
  refine ((h1.const_mul (1 / 2 : ℝ)).fun_add
    (h2.const_mul ((1 / 2 : ℝ) * (K_p + K_d ^ 2 / 4)))).congr_deriv ?_
  ring

/-- **Explicit exponential energy decay**: for `0 < K_d`, `0 < K_p`, and `t₀ ≤ t`, along any
global solution of the homogeneous iPD error ODE, `ipdLyapunovEnergy` decays at rate
`μ = 4 * K_d * K_p / (8 * K_p + 3 * K_d ^ 2) > 0`. -/
theorem ipdLyapunovEnergy_le_exp {e de : ℝ → ℝ} {K_d K_p t₀ t : ℝ}
    (hKd : 0 < K_d) (hKp : 0 < K_p)
    (he : ∀ s : ℝ, HasDerivAt e (de s) s)
    (hde : ∀ s : ℝ, HasDerivAt de (-K_d * de s - K_p * e s) s)
    (ht : t₀ ≤ t) :
    ipdLyapunovEnergy K_d K_p (e t) (de t) ≤
      ipdLyapunovEnergy K_d K_p (e t₀) (de t₀) *
        Real.exp (-(4 * K_d * K_p / (8 * K_p + 3 * K_d ^ 2)) * (t - t₀)) := by
  let μ : ℝ := 4 * K_d * K_p / (8 * K_p + 3 * K_d ^ 2)
  let V : ℝ → ℝ := fun s ↦ ipdLyapunovEnergy K_d K_p (e s) (de s)
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * V s
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ
      (Real.exp (μ * s) * (μ * V s - (K_d / 2) * (de s ^ 2 + K_p * e s ^ 2))) s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (μ * r)) (μ * Real.exp (μ * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ μ * r) μ s := by
        simpa using (hasDerivAt_id s).const_mul μ
      simpa [mul_comm] using hlin.exp
    refine (hexp.mul (hasDerivAt_ipdLyapunovEnergy (he s) (hde s))).congr_deriv ?_
    ring
  have hψ_nonpos : ∀ s : ℝ, deriv ψ s ≤ 0 := fun s ↦ by
    rw [(hψ_deriv s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hV_le := ipdLyapunovEnergy_le_mul (K_d := K_d) (e := e s) (de := de s) hKp
    have hcoeff : μ * (1 + 3 * K_d ^ 2 / (8 * K_p)) = K_d / 2 := by
      dsimp only [μ]
      field_simp [hKp.ne', (show 8 * K_p + 3 * K_d ^ 2 ≠ 0 by positivity)]
      ring
    have hμV : μ * V s ≤ (K_d / 2) * (de s ^ 2 + K_p * e s ^ 2) := by
      calc μ * V s ≤ μ * ((1 + 3 * K_d ^ 2 / (8 * K_p)) * (de s ^ 2 + K_p * e s ^ 2)) :=
            mul_le_mul_of_nonneg_left hV_le (by dsimp only [μ]; positivity)
        _ = (μ * (1 + 3 * K_d ^ 2 / (8 * K_p))) * (de s ^ 2 + K_p * e s ^ 2) := by ring
        _ = (K_d / 2) * (de s ^ 2 + K_p * e s ^ 2) := by rw [hcoeff]
    dsimp only [V]
    linarith
  have hψ_anti : AntitoneOn ψ univ :=
    antitoneOn_of_deriv_nonpos convex_univ
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ hψ_nonpos s)
  have hle : ψ t ≤ ψ t₀ := hψ_anti (mem_univ t₀) (mem_univ t) ht
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-μ * t)).le
  dsimp only [ψ] at hmul
  have hL : Real.exp (-μ * t) * (Real.exp (μ * t) * V t) = V t := by
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  have hR : Real.exp (-μ * t) * (Real.exp (μ * t₀) * V t₀) =
      V t₀ * Real.exp (-μ * (t - t₀)) := by
    rw [← mul_assoc, ← Real.exp_add, mul_comm (Real.exp _)]
    congr 2
    ring
  rw [hL, hR] at hmul
  exact hmul

/-- **Asymptotic exponential convergence of second-order iPD tracking error and its derivative**:
when `0 < K_d` and `0 < K_p`, any global solution of `e' = de`, `de' = -K_d * de - K_p * e`
satisfies `Tendsto e atTop (𝓝 0) ∧ Tendsto de atTop (𝓝 0)`. -/
theorem tendsto_zero_of_secondOrder_ipd {e de : ℝ → ℝ} {K_d K_p : ℝ}
    (hKd : 0 < K_d) (hKp : 0 < K_p)
    (he : ∀ s : ℝ, HasDerivAt e (de s) s)
    (hde : ∀ s : ℝ, HasDerivAt de (-K_d * de s - K_p * e s) s) :
    Tendsto e atTop (𝓝 0) ∧ Tendsto de atTop (𝓝 0) := by
  let μ : ℝ := 4 * K_d * K_p / (8 * K_p + 3 * K_d ^ 2)
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  let V : ℝ → ℝ := fun s ↦ ipdLyapunovEnergy K_d K_p (e s) (de s)
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ V 0 * Real.exp (-μ * (t - 0))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ ↦ μ * (t - 0)) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-0 : ℝ) tendsto_id).const_mul_atTop hμ
      have harg : Tendsto (fun t : ℝ ↦ -(μ * (t - 0))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hsub
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-μ * (t - 0))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
      simpa only [mul_zero] using hexp.const_mul (V 0)
    refine squeeze_zero' (.of_forall fun _ ↦ ipdLyapunovEnergy_nonneg hKp.le) ?_ hexp_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ipdLyapunovEnergy_le_exp hKd hKp he hde ht
  have he_sq_lim : Tendsto (fun t : ℝ ↦ e t ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun t ↦ (sq_le_ipdLyapunovEnergy (K_d := K_d) (de := de t) hKp).1) ?_
    simpa only [mul_zero] using hV_lim.const_mul (2 / K_p)
  have hde_sq_lim : Tendsto (fun t : ℝ ↦ de t ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun t ↦ (sq_le_ipdLyapunovEnergy (K_d := K_d) (e := e t) hKp).2) ?_
    simpa only [mul_zero] using hV_lim.const_mul (4 : ℝ)
  refine ⟨?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    rw [Metric.tendsto_atTop] at he_sq_lim ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := he_sq_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hlt := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs] at hlt
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
    nlinarith [abs_nonneg (e t)]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    rw [Metric.tendsto_atTop] at hde_sq_lim ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hde_sq_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hlt := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs] at hlt
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
    nlinarith [abs_nonneg (de t)]

/-- **Concrete Hurwitz and undamped second-order iPD trajectories**:
1. For `K_d = 3`, `K_p = 2` (Hurwitz), `e(t) = exp (-t)` and `de(t) = -exp (-t)` solve the
   closed-loop second-order iPD error equation and converge to `0`.
2. For `K_d = 0`, `K_p = 1` (non-Hurwitz undamped harmonic oscillator), `e(t) = cos t` and
   `de(t) = -sin t` solve the closed-loop equation without converging to `0`. -/
theorem exists_secondOrder_ipd_witness_and_sharpness :
    (∃ (e de : ℝ → ℝ) (K_d K_p : ℝ),
      K_d = 3 ∧ K_p = 2 ∧ IsQuadraticHurwitz K_d K_p ∧
      (∀ s : ℝ, HasDerivAt e (de s) s) ∧
      (∀ s : ℝ, HasDerivAt de (-K_d * de s - K_p * e s) s) ∧
      Tendsto e atTop (𝓝 0) ∧ Tendsto de atTop (𝓝 0)) ∧
    (∃ (e de : ℝ → ℝ) (K_d K_p : ℝ),
      K_d = 0 ∧ K_p = 1 ∧ ¬ IsQuadraticHurwitz K_d K_p ∧
      (∀ s : ℝ, HasDerivAt e (de s) s) ∧
      (∀ s : ℝ, HasDerivAt de (-K_d * de s - K_p * e s) s) ∧
      ¬ Tendsto e atTop (𝓝 0)) := by
  let e1 : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let de1 : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have he1 : ∀ s : ℝ, HasDerivAt e1 (de1 s) s := fun s ↦ by
    have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1) s := (hasDerivAt_id s).neg
    refine hneg.exp.congr_deriv ?_
    dsimp only [de1]
    ring
  have hde1 : ∀ s : ℝ, HasDerivAt de1 (-3 * de1 s - 2 * e1 s) s := fun s ↦ by
    refine (he1 s).neg.congr_deriv ?_
    dsimp only [e1, de1]
    ring
  have hH1 : IsQuadraticHurwitz 3 2 := isQuadraticHurwitz_iff_pos.mpr ⟨by norm_num, by norm_num⟩
  have hlim1 : Tendsto e1 atTop (𝓝 0) ∧ Tendsto de1 atTop (𝓝 0) :=
    tendsto_zero_of_secondOrder_ipd (by norm_num) (by norm_num) he1 hde1
  let e2 : ℝ → ℝ := Real.cos
  let de2 : ℝ → ℝ := fun t ↦ -Real.sin t
  have he2 : ∀ s : ℝ, HasDerivAt e2 (de2 s) s := fun s ↦ Real.hasDerivAt_cos s
  have hde2 : ∀ s : ℝ, HasDerivAt de2 (-0 * de2 s - 1 * e2 s) s := fun s ↦ by
    refine (Real.hasDerivAt_sin s).neg.congr_deriv ?_
    dsimp only [e2]
    ring
  have hH2 : ¬ IsQuadraticHurwitz 0 1 := by
    rw [isQuadraticHurwitz_iff_pos]
    norm_num
  have hnlim2 : ¬ Tendsto e2 atTop (𝓝 0) := by
    intro hlim
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨T, hT⟩ := hlim (1 / 2) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_ge (T / (2 * Real.pi))
    have ht : T ≤ (n : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hn
    have hlt := hT ((n : ℝ) * (2 * Real.pi)) ht
    have hcos : e2 ((n : ℝ) * (2 * Real.pi)) = 1 := by
      dsimp only [e2]
      exact Real.cos_nat_mul_two_pi n
    rw [Real.dist_eq, sub_zero, hcos, abs_one] at hlt
    linarith
  exact ⟨⟨e1, de1, 3, 2, rfl, rfl, hH1, he1, hde1, hlim1.1, hlim1.2⟩,
    ⟨e2, de2, 0, 1, rfl, rfl, hH2, he2, hde2, hnlim2⟩⟩

end HurwitzAndLyapunov

end Dynamics
