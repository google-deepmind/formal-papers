/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.CubicVariation
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Directional
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Uniform

/-!
# Milstein Discretizations and Moment Identities on Filtered Brownian Grids

Formalizes the elementary double Itô increment `doubleItoIncrement`, the one-step Milstein map
`milsteinStep`, and the recursive grid scheme `milsteinGrid` over filtered real pre-Brownian motion
(`TauCeti.Probability.IsFilteredPreBrownianReal`), establishing filtration adaptedness,
independence and exact Gaussian moments and orthogonality of double Itô increments, conditional
drift and exact three-part Pythagorean $L^2$ second-moment decompositions, and closed-form linear
multiplicative-noise mean and second-moment recurrences.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.doubleItoIncrement`: elementary double Itô increment
  `(1 / 2) * (dw ^ 2 - dt)`.
* `PaperLib.ProbabilityTheory.milsteinStep`: one-step Milstein discretization map.
* `PaperLib.ProbabilityTheory.milsteinGrid`: recursive Milstein grid approximation along `(τ, W)`.

## Main results

* `PaperLib.ProbabilityTheory.milsteinGrid_zero_deriv`,
  `PaperLib.ProbabilityTheory.stronglyMeasurable_milsteinGrid`: reduction to Euler–Maruyama and
  filtration adaptedness.
* `PaperLib.ProbabilityTheory.indep_doubleItoIncrement`,
  `PaperLib.ProbabilityTheory.integral_doubleItoIncrement`,
  `PaperLib.ProbabilityTheory.integral_doubleItoIncrement_mul_sub`,
  `PaperLib.ProbabilityTheory.integral_doubleItoIncrement_sq`: independence, zero mean,
  orthogonality to `W t - W s`, and exact second moment `(1 / 2) * (t - s) ^ 2`.
* `PaperLib.ProbabilityTheory.memLp_milsteinGrid_succ`,
  `PaperLib.ProbabilityTheory.condExp_milsteinGrid_sub`,
  `PaperLib.ProbabilityTheory.integral_milsteinGrid_succ_sq`: conditional drift and three-part
  Pythagorean $L^2$ second-moment decomposition.
* `PaperLib.ProbabilityTheory.memLp_milsteinGrid_linear`,
  `PaperLib.ProbabilityTheory.integral_milsteinGrid_linear_succ`,
  `PaperLib.ProbabilityTheory.integral_milsteinGrid_linear_succ_sq`,
  `PaperLib.ProbabilityTheory.integral_milsteinGrid_linear_uniform_sq`: exact linear
  multiplicative-noise mean and second-moment recurrences.

## References

* P. E. Kloeden and E. Platen, *Numerical Solution of Stochastic Differential Equations*, Springer,
  1992, doi:10.1007/978-3-662-12616-5.
* G. N. Milstein, *Numerical Integration of Stochastic Differential Equations*, Springer, 1995,
  doi:10.1007/978-94-015-8455-5.
* Y. Hu, S.-E. A. Mohammed, and F. Yan, *Discrete-time approximations of stochastic delay
  equations: The Milstein scheme*, Ann. Probab. 32 (2004), no. 1A, 265–314,
  doi:10.1214/aop/1078415836.
* P. E. Kloeden and T. Shardlow, *The Milstein scheme for stochastic delay differential equations
  without using anticipative calculus*, Stoch. Anal. Appl. 30 (2012), no. 2, 181–202,
  doi:10.1080/07362994.2012.628907.
* Dominic Phillips, Charles Matthews, Benedict Leimkuhler, *Numerical Methods with Coordinate
  Transforms for Efficient Brownian Dynamics Simulations*, arXiv:2307.02913 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Finset ProbabilityTheory TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

section Definitions
variable {Ω : Type*}

/-- Elementary double Itô increment $\frac{1}{2}((\Delta w)^2 - \Delta t)$. -/
@[expose]
def doubleItoIncrement (dt dw : ℝ) : ℝ := (1 / 2 : ℝ) * (dw ^ 2 - dt)

/-- Function-level definition of `doubleItoIncrement`. -/
theorem doubleItoIncrement_def :
    doubleItoIncrement = fun dt dw ↦ (1 / 2 : ℝ) * (dw ^ 2 - dt) := rfl

/-- Pointwise evaluation formula for `doubleItoIncrement`. -/
@[simp, grind =]
theorem doubleItoIncrement_apply (dt dw : ℝ) :
    doubleItoIncrement dt dw = (1 / 2 : ℝ) * (dw ^ 2 - dt) := rfl

/-- At $(\Delta t, \Delta w) = (0, 0)$, `doubleItoIncrement` vanishes. -/
theorem doubleItoIncrement_zero : doubleItoIncrement 0 0 = 0 := by
  simp [doubleItoIncrement_apply]

/-- One-step Milstein map adding $\sigma(x)\,\sigma'(x)\,I_2(\Delta t, \Delta w)$. -/
@[expose]
def milsteinStep (b σ σ' : ℝ → ℝ) (x dt dw : ℝ) : ℝ :=
  eulerMaruyamaStep b σ x dt dw + σ x * σ' x * doubleItoIncrement dt dw

/-- Function-level definition of `milsteinStep`. -/
theorem milsteinStep_def (b σ σ' : ℝ → ℝ) :
    milsteinStep b σ σ' =
      fun x dt dw ↦ eulerMaruyamaStep b σ x dt dw + σ x * σ' x * doubleItoIncrement dt dw := rfl

/-- Pointwise evaluation formula for `milsteinStep`. -/
@[simp, grind =]
theorem milsteinStep_apply (b σ σ' : ℝ → ℝ) (x dt dw : ℝ) :
    milsteinStep b σ σ' x dt dw =
      eulerMaruyamaStep b σ x dt dw + σ x * σ' x * doubleItoIncrement dt dw := rfl

/-- When $\sigma' \equiv 0$, `milsteinStep` coincides with `eulerMaruyamaStep`. -/
theorem milsteinStep_zero_deriv (b σ : ℝ → ℝ) (x dt dw : ℝ) :
    milsteinStep b σ 0 x dt dw = eulerMaruyamaStep b σ x dt dw := by
  simp [milsteinStep_apply]

/-- At zero volatility $\sigma \equiv 0$, `milsteinStep` reduces to $x + b(x)\,\Delta t$. -/
theorem milsteinStep_zero_volatility (b σ' : ℝ → ℝ) (x dt dw : ℝ) :
    milsteinStep b 0 σ' x dt dw = x + b x * dt := by
  simp [milsteinStep_apply]

/-- Recursive Milstein grid approximation started at $\xi$ along $(\tau, W)$. -/
@[expose]
def milsteinGrid (b σ σ' : ℝ → ℝ) (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) : ℕ → Ω → ℝ :=
  Nat.rec ξ fun n Y ω ↦
    milsteinStep b σ σ' (Y ω) ((τ (n + 1) : ℝ) - τ n) (W (τ (n + 1)) ω - W (τ n) ω)

/-- Recursive function-level definition of `milsteinGrid`. -/
theorem milsteinGrid_def (b σ σ' : ℝ → ℝ) (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) :
    milsteinGrid b σ σ' τ W ξ = Nat.rec ξ fun n Y ω ↦
      milsteinStep b σ σ' (Y ω) ((τ (n + 1) : ℝ) - τ n) (W (τ (n + 1)) ω - W (τ n) ω) := rfl

/-- Initial grid value $Y_0 = \xi$ of `milsteinGrid`. -/
@[simp, grind =]
theorem milsteinGrid_zero (b σ σ' : ℝ → ℝ) (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) :
    milsteinGrid b σ σ' τ W ξ 0 = ξ := rfl

/-- One-step recursion for `milsteinGrid` at step $n + 1$. -/
@[simp, grind =]
theorem milsteinGrid_succ (b σ σ' : ℝ → ℝ) (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    milsteinGrid b σ σ' τ W ξ (n + 1) ω =
      milsteinStep b σ σ' (milsteinGrid b σ σ' τ W ξ n ω) ((τ (n + 1) : ℝ) - τ n)
        (W (τ (n + 1)) ω - W (τ n) ω) := rfl

/-- When $\sigma' \equiv 0$, `milsteinGrid` coincides identically with `eulerMaruyamaGrid`. -/
@[simp, grind =]
theorem milsteinGrid_zero_deriv (b σ : ℝ → ℝ) (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) :
    milsteinGrid b σ 0 τ W ξ = eulerMaruyamaGrid b σ τ W ξ := by
  ext n : 1; induction n with | zero => rfl | succ k ih => ext ω; simp [congrFun ih ω]

end Definitions

section MilsteinMoments
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {b σ σ' : ℝ → ℝ} {τ : ℕ → ℝ≥0} {N n : ℕ} {ξ : Ω → ℝ}

/-- Strong $\mathcal{F}_{\tau_n}$-measurability of `milsteinGrid` for $n \le N$. -/
theorem stronglyMeasurable_milsteinGrid (hb : Measurable b) (hσ : Measurable σ)
    (hσ' : Measurable σ') (hτ : MonotoneOn τ (Set.Iic N)) (hW : Adapted ℱ W)
    (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n ≤ N) :
    StronglyMeasurable[ℱ (τ n)] (milsteinGrid b σ σ' τ W ξ n) := by
  induction n with | zero => exact hξ | succ k ih =>
    have hkN := Nat.lt_of_succ_le hn
    have hstep : τ k ≤ τ (k + 1) := hτ hkN.le hkN (Nat.le_succ k)
    have hYk := (ih hkN.le).mono (ℱ.mono hstep)
    have hσk := hσ.stronglyMeasurable.comp_measurable hYk.measurable
    have hΔW := (hW.stronglyAdapted (τ (k + 1))).sub ((hW.stronglyAdapted (τ k)).mono (ℱ.mono
      hstep))
    have hI2 : StronglyMeasurable[ℱ (τ (k + 1))] (fun ω ↦ doubleItoIncrement ((τ (k + 1) : ℝ) - τ k)
      (W (τ (k + 1)) ω - W (τ k) ω)) := by
      simp_rw [doubleItoIncrement_apply]
      exact ((hΔW.pow 2).sub stronglyMeasurable_const).const_mul _
    exact ((hYk.add ((hb.stronglyMeasurable.comp_measurable hYk.measurable).mul_const _)).add
      (hσk.mul hΔW)).add ((hσk.mul (hσ'.stronglyMeasurable.comp_measurable hYk.measurable)).mul
      hI2)

/-- Independence of the elementary double Itô increment on $[s, t]$ from $\mathcal{F}_s$
whenever $s \le t$. -/
theorem indep_doubleItoIncrement {s t : ℝ≥0} (hW : IsFilteredPreBrownianReal ℱ W P) (hst : s ≤ t) :
    Indep (.comap (fun ω ↦ doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω)) inferInstance)
      (ℱ s) P := by
  have hf : Measurable (fun x : ℝ ↦ doubleItoIncrement ((t : ℝ) - s) x) := by
    simp_rw [doubleItoIncrement_apply]; fun_prop
  refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
  change MeasurableSpace.comap ((fun x : ℝ ↦ doubleItoIncrement ((t : ℝ) - s) x) ∘ (W t - W s))
    inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hf.comap_le

/-- Zero expectation $E[I_2(t - s, W_t - W_s)] = 0$ of the elementary double Itô increment
for $s \le t$. -/
theorem integral_doubleItoIncrement {s t : ℝ≥0} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hst : s ≤ t) :
    ∫ ω, doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω) ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; simp_rw [doubleItoIncrement_apply]
  rw [integral_const_mul, integral_sub (f := fun ω ↦ (W t ω - W s ω) ^ 2)
    (g := fun _ ↦ (t : ℝ) - s) ((hW.memLp_pow_sub s t 2 (by simp)).integrable one_le_two)
    (integrable_const _), hW.integral_sq_sub_of_le hst, integral_const, probReal_univ, one_smul,
    sub_self, mul_zero]

/-- Orthogonality $E[I_2(t - s, W_t - W_s)\,(W_t - W_s)] = 0$ for arbitrary
$s, t : \mathbb{R}_{\ge 0}$. -/
theorem integral_doubleItoIncrement_mul_sub (hW : IsFilteredPreBrownianReal ℱ W P) (s t : ℝ≥0) :
    ∫ ω, doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω) * (W t ω - W s ω) ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hcube := (hW.memLp_cube_sub s t).integrable one_le_two
  have hlin : Integrable (fun ω ↦ ((t : ℝ) - s) * (W t ω - W s ω)) P :=
    ((hW.integrable_eval t).sub (hW.integrable_eval s)).const_mul _
  simp_rw [show ∀ ω, doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω) * (W t ω - W s ω) =
    (1 / 2 : ℝ) * ((W t ω - W s ω) ^ 3 - ((t : ℝ) - s) * (W t ω - W s ω)) from fun _ ↦ by
      simp [doubleItoIncrement_apply]; ring]
  rw [integral_const_mul, integral_sub hcube hlin, hW.integral_cube_sub s t,
    integral_const_mul, integral_sub (hW.integrable_eval t) (hW.integrable_eval s),
    hW.integral_eval t, hW.integral_eval s]
  ring

/-- Exact second moment $E[I_2(t - s, W_t - W_s)^2] = \frac{1}{2}\,(t - s)^2$ for $s \le t$. -/
theorem integral_doubleItoIncrement_sq {s t : ℝ≥0} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hst : s ≤ t) :
    ∫ ω, (doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω)) ^ 2 ∂P =
      (1 / 2 : ℝ) * ((t : ℝ) - s) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let dt : ℝ := (t : ℝ) - s
  have h4 : Integrable (fun ω ↦ (W t ω - W s ω) ^ 4) P := by
    simpa only [← pow_mul] using (hW.memLp_pow_sub s t 2 (by simp)).integrable_sq
  have h2 := ((hW.memLp_pow_sub s t 2 (by simp)).integrable one_le_two).const_mul (2 * dt)
  change ∫ ω, (doubleItoIncrement dt (W t ω - W s ω)) ^ 2 ∂P = (1 / 2 : ℝ) * dt ^ 2
  simp_rw [show ∀ ω, (doubleItoIncrement dt (W t ω - W s ω)) ^ 2 =
    (1 / 4 : ℝ) * (((W t ω - W s ω) ^ 4 - 2 * dt * (W t ω - W s ω) ^ 2) + dt ^ 2) from
      fun _ ↦ by simp [doubleItoIncrement_apply]; ring]
  rw [integral_const_mul, integral_add (f := fun ω ↦ (W t ω - W s ω) ^ 4 - 2 * dt *
    (W t ω - W s ω) ^ 2) (g := fun _ ↦ dt ^ 2) (h4.sub h2) (integrable_const _),
    integral_sub (f := fun ω ↦ (W t ω - W s ω) ^ 4)
      (g := fun ω ↦ 2 * dt * (W t ω - W s ω) ^ 2) h4 h2,
    hW.integral_pow_four_sub s t, integral_const_mul, hW.integral_sq_sub_of_le hst,
    integral_const, probReal_univ, one_smul]
  dsimp [dt]; ring

private lemma memLp_doubleItoIncrement_step {s t : ℝ≥0} (hW : IsFilteredPreBrownianReal ℱ W P) :
    MemLp (fun ω ↦ doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω)) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; simp_rw [doubleItoIncrement_apply]
  exact ((hW.memLp_pow_sub s t 2 (by simp)).sub (memLp_const _)).const_mul _

private lemma memLp_mul_doubleItoIncrement {s t : ℝ≥0} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hst : s ≤ t) {Z : Ω → ℝ} (hZm : StronglyMeasurable[ℱ s] Z) (hZ₂ : MemLp Z 2 P) :
    MemLp (fun ω ↦ Z ω * doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω)) 2 P := by
  have hI₂ := memLp_doubleItoIncrement_step (s := s) (t := t) hW
  have hIm : Measurable fun x : ℝ ↦ doubleItoIncrement ((t : ℝ) - s) x := by
    simp_rw [doubleItoIncrement_apply]; fun_prop
  have hind := (indepFun_past_sub hW hst hZm).comp (measurable_id.pow_const 2) (hIm.pow_const 2)
  refine (memLp_two_iff_integrable_sq (hZ₂.aestronglyMeasurable.mul hI₂.aestronglyMeasurable)).mpr
    ?_
  simpa only [Pi.mul_def, Function.comp_apply, id_eq, mul_pow, Pi.sub_apply] using
    hind.integrable_mul hZ₂.integrable_sq hI₂.integrable_sq

private lemma integral_past_mul_comp_sub {s t : ℝ≥0} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hst : s ≤ t) {Q : Ω → ℝ} (hQm : StronglyMeasurable[ℱ s] Q) {φ : ℝ → ℝ}
    (hφ : Measurable φ) :
    ∫ ω, Q ω * φ (W t ω - W s ω) ∂P = (∫ ω, Q ω ∂P) * ∫ ω, φ (W t ω - W s ω) ∂P := by
  have hΔWm := ((hW.adapted.stronglyAdapted t).mono (ℱ.le t)).measurable.sub
    ((hW.adapted.stronglyAdapted s).mono (ℱ.le s)).measurable
  simpa only [Function.comp_apply, id_eq, Pi.sub_apply] using
    ((indepFun_past_sub hW hst hQm).comp
    measurable_id hφ).integral_fun_mul_eq_mul_integral (hQm.mono (ℱ.le s)).aestronglyMeasurable
    (hφ.comp hΔWm).aestronglyMeasurable

/-- One-step $L^2(P)$ propagation for `milsteinGrid`. -/
theorem memLp_milsteinGrid_succ (hb : Measurable b) (hσ : Measurable σ) (hσ' : Measurable σ')
    (hτ : MonotoneOn τ (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n < N)
    (hY₂ : MemLp (milsteinGrid b σ σ' τ W ξ n) 2 P)
    (hb₂ : MemLp (fun ω ↦ b (milsteinGrid b σ σ' τ W ξ n ω)) 2 P)
    (hσ₂ : MemLp (fun ω ↦ σ (milsteinGrid b σ σ' τ W ξ n ω)) 2 P)
    (hσσ'₂ : MemLp (fun ω ↦
      σ (milsteinGrid b σ σ' τ W ξ n ω) * σ' (milsteinGrid b σ σ' τ W ξ n ω)) 2 P) :
    MemLp (milsteinGrid b σ σ' τ W ξ (n + 1)) 2 P := by
  have hstep : τ n ≤ τ (n + 1) := hτ hn.le hn (Nat.le_succ n)
  have hYm := stronglyMeasurable_milsteinGrid hb hσ hσ' hτ hW.adapted hξ hn.le
  have hσm := hσ.stronglyMeasurable.comp_measurable hYm.measurable
  exact ((hY₂.add (hb₂.mul_const _)).add (hW.memLp_mul_sub hstep hσm hσ₂)).add
    (memLp_mul_doubleItoIncrement hW hstep (hσm.mul (hσ'.stronglyMeasurable.comp_measurable
    hYm.measurable)) hσσ'₂)

/-- Milstein conditional drift $E[Y_{n+1} - Y_n \mid \mathcal{F}_{\tau_n}] = h_n\,b(Y_n)$ a.e. -/
theorem condExp_milsteinGrid_sub (hb : Measurable b) (hσ : Measurable σ) (hσ' : Measurable σ')
    (hτ : MonotoneOn τ (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n < N)
    (hb₂ : MemLp (fun ω ↦ b (milsteinGrid b σ σ' τ W ξ n ω)) 2 P)
    (hσ₂ : MemLp (fun ω ↦ σ (milsteinGrid b σ σ' τ W ξ n ω)) 2 P)
    (hσσ'₂ : MemLp (fun ω ↦
      σ (milsteinGrid b σ σ' τ W ξ n ω) * σ' (milsteinGrid b σ σ' τ W ξ n ω)) 2 P) :
    P[milsteinGrid b σ σ' τ W ξ (n + 1) - milsteinGrid b σ σ' τ W ξ n | ℱ (τ n)] =ᵐ[P]
      fun ω ↦ ((τ (n + 1) : ℝ) - τ n) * b (milsteinGrid b σ σ' τ W ξ n ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hstep : τ n ≤ τ (n + 1) := hτ hn.le hn (Nat.le_succ n)
  let Yn := milsteinGrid b σ σ' τ W ξ n; let dt : ℝ := (τ (n + 1) : ℝ) - τ n
  let A : Ω → ℝ := fun ω ↦ dt * b (Yn ω); let S : Ω → ℝ := fun ω ↦ σ (Yn ω)
  let V₁ : Ω → ℝ := S * (W (τ (n + 1)) - W (τ n))
  let I₂ : Ω → ℝ := fun ω ↦ doubleItoIncrement dt (W (τ (n + 1)) ω - W (τ n) ω)
  let Z : Ω → ℝ := fun ω ↦ σ (Yn ω) * σ' (Yn ω); let V₂ : Ω → ℝ := Z * I₂
  have hYm := stronglyMeasurable_milsteinGrid hb hσ hσ' hτ hW.adapted hξ hn.le
  have hAm : StronglyMeasurable[ℱ (τ n)] A := (hb.stronglyMeasurable.comp_measurable
    hYm.measurable).const_mul dt
  have hSm : StronglyMeasurable[ℱ (τ n)] S := hσ.stronglyMeasurable.comp_measurable hYm.measurable
  have hZm : StronglyMeasurable[ℱ (τ n)] Z := hSm.mul (hσ'.stronglyMeasurable.comp_measurable
    hYm.measurable)
  have hAi : Integrable A P := (hb₂.integrable one_le_two).const_mul dt
  have hV₁i : Integrable V₁ P := (hW.memLp_mul_sub hstep hSm hσ₂).integrable one_le_two
  have hV₂i : Integrable V₂ P := (memLp_mul_doubleItoIncrement hW hstep hZm hσσ'₂).integrable
    one_le_two
  have hI₂sm : StronglyMeasurable fun x : ℝ ↦ doubleItoIncrement dt x := by
    simp_rw [doubleItoIncrement_apply]; fun_prop
  change P[milsteinGrid b σ σ' τ W ξ (n + 1) - Yn | ℱ (τ n)] =ᵐ[P] A
  rw [show milsteinGrid b σ σ' τ W ξ (n + 1) - Yn = (A + V₁) + V₂ by
    ext ω; change milsteinStep b σ σ' (Yn ω) dt (W (τ (n + 1)) ω - W (τ n) ω) - Yn ω = _
    rw [milsteinStep_apply, eulerMaruyamaStep_apply]; dsimp [A, V₁, V₂, S, Z, I₂]; ring]
  filter_upwards [condExp_add (hAi.add hV₁i) hV₂i (ℱ (τ n)), condExp_add hAi hV₁i (ℱ (τ n)),
    condExp_mul_of_stronglyMeasurable_left (m := ℱ (τ n)) hSm hV₁i ((hW.integrable_eval (τ (n +
      1))).sub (hW.integrable_eval (τ n))), hW.condExp_sub hstep,
    condExp_mul_of_stronglyMeasurable_left (m := ℱ (τ n)) hZm hV₂i ((memLp_doubleItoIncrement_step
      (s := τ n) (t := τ (n + 1)) hW).integrable one_le_two),
    hW.condExp_comp_sub_eq_integral hstep hI₂sm] with ω ha₁ ha₂ hp₁ hz₁ hp₂ hz₂
  rw [ha₁, Pi.add_apply, ha₂, Pi.add_apply, condExp_of_stronglyMeasurable (ℱ.le (τ n)) hAm hAi]
  dsimp [V₁, V₂]
  rw [hp₁, hp₂, Pi.mul_apply, Pi.mul_apply, hz₁, hz₂, integral_doubleItoIncrement hW hstep,
    mul_zero, mul_zero, add_zero, add_zero]

/-- Exact three-part Pythagorean $L^2(P)$ second-moment decomposition for `milsteinGrid`. -/
theorem integral_milsteinGrid_succ_sq (hb : Measurable b) (hσ : Measurable σ)
    (hσ' : Measurable σ') (hτ : MonotoneOn τ (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n < N)
    (hY₂ : MemLp (milsteinGrid b σ σ' τ W ξ n) 2 P)
    (hb₂ : MemLp (fun ω ↦ b (milsteinGrid b σ σ' τ W ξ n ω)) 2 P)
    (hσ₂ : MemLp (fun ω ↦ σ (milsteinGrid b σ σ' τ W ξ n ω)) 2 P)
    (hσσ'₂ : MemLp (fun ω ↦
      σ (milsteinGrid b σ σ' τ W ξ n ω) * σ' (milsteinGrid b σ σ' τ W ξ n ω)) 2 P) :
    ∫ ω, (milsteinGrid b σ σ' τ W ξ (n + 1) ω) ^ 2 ∂P =
      (∫ ω, (milsteinGrid b σ σ' τ W ξ n ω +
        ((τ (n + 1) : ℝ) - τ n) * b (milsteinGrid b σ σ' τ W ξ n ω)) ^ 2 ∂P) +
      ((τ (n + 1) : ℝ) - τ n) * (∫ ω, σ (milsteinGrid b σ σ' τ W ξ n ω) ^ 2 ∂P) +
      (1 / 2 : ℝ) * ((τ (n + 1) : ℝ) - τ n) ^ 2 *
        ∫ ω, σ (milsteinGrid b σ σ' τ W ξ n ω) ^ 2 *
          σ' (milsteinGrid b σ σ' τ W ξ n ω) ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hstep : τ n ≤ τ (n + 1) := hτ hn.le hn (Nat.le_succ n)
  let Yn := milsteinGrid b σ σ' τ W ξ n; let dt : ℝ := (τ (n + 1) : ℝ) - τ n
  let U : Ω → ℝ := fun ω ↦ Yn ω + dt * b (Yn ω); let Z : Ω → ℝ := fun ω ↦ σ (Yn ω) * σ' (Yn ω)
  let ΔW : Ω → ℝ := fun ω ↦ W (τ (n + 1)) ω - W (τ n) ω
  let I₂ : Ω → ℝ := fun ω ↦ doubleItoIncrement dt (ΔW ω)
  let V : Ω → ℝ := fun ω ↦ σ (Yn ω) * ΔW ω; let M : Ω → ℝ := fun ω ↦ Z ω * I₂ ω
  have hYm := stronglyMeasurable_milsteinGrid hb hσ hσ' hτ hW.adapted hξ hn.le
  have hUm : StronglyMeasurable[ℱ (τ n)] U := hYm.add ((hb.stronglyMeasurable.comp_measurable
    hYm.measurable).const_mul dt)
  have hσm : StronglyMeasurable[ℱ (τ n)] (fun ω ↦ σ (Yn ω)) := hσ.stronglyMeasurable.comp_measurable
    hYm.measurable
  have hZm : StronglyMeasurable[ℱ (τ n)] Z := hσm.mul (hσ'.stronglyMeasurable.comp_measurable
    hYm.measurable)
  have hU₂ : MemLp U 2 P := hY₂.add (hb₂.const_mul dt)
  have hV₂ : MemLp V 2 P := hW.memLp_mul_sub hstep hσm hσ₂
  have hM₂ : MemLp M 2 P := memLp_mul_doubleItoIncrement hW hstep hZm hσσ'₂
  have hI₂m : Measurable (fun x : ℝ ↦ doubleItoIncrement dt x) := by
    simp_rw [doubleItoIncrement_apply]; fun_prop
  have hUM : ∫ ω, U ω * M ω ∂P = 0 := by
    simp_rw [show ∀ ω, U ω * M ω = (U ω * Z ω) * I₂ ω from fun _ ↦ (mul_assoc _ _ _).symm]
    rw [integral_past_mul_comp_sub (Q := fun ω ↦ U ω * Z ω) (φ := fun x ↦ doubleItoIncrement dt x)
      hW hstep (hUm.mul hZm) hI₂m, integral_doubleItoIncrement hW hstep, mul_zero]
  have hVM : ∫ ω, V ω * M ω ∂P = 0 := by
    simp_rw [show ∀ ω, V ω * M ω = (σ (Yn ω) * Z ω) * (I₂ ω * ΔW ω) from fun _ ↦ by
      dsimp [V, M]; ring]
    rw [integral_past_mul_comp_sub (Q := fun ω ↦ σ (Yn ω) * Z ω) (φ := fun x ↦ doubleItoIncrement dt
      x * x) hW hstep (hσm.mul hZm) (hI₂m.mul measurable_id),
      integral_doubleItoIncrement_mul_sub hW (τ n) (τ (n + 1)), mul_zero]
  have hUVM : ∫ ω, (U ω + V ω) * M ω ∂P = 0 := by
    simp_rw [add_mul]; rw [integral_add (f := fun ω ↦ U ω * M ω) (g := fun ω ↦ V ω * M ω)
      (hU₂.integrable_mul hM₂) (hV₂.integrable_mul hM₂), hUM, hVM, add_zero]
  have hM_sq : ∫ ω, M ω ^ 2 ∂P = (1 / 2 : ℝ) * dt ^ 2 * ∫ ω, σ (Yn ω) ^ 2 * σ' (Yn ω) ^ 2 ∂P := by
    simp_rw [show ∀ ω, M ω ^ 2 = Z ω ^ 2 * I₂ ω ^ 2 from fun _ ↦ mul_pow _ _ 2]
    rw [integral_past_mul_comp_sub (Q := fun ω ↦ Z ω ^ 2) (φ := fun x ↦ doubleItoIncrement dt x ^ 2)
      hW hstep (hZm.pow 2) (hI₂m.pow_const 2), integral_doubleItoIncrement_sq hW hstep, mul_comm]
    dsimp [dt, Z]; simp_rw [mul_pow]
  simp_rw [show ∀ ω, (milsteinGrid b σ σ' τ W ξ (n + 1) ω) ^ 2 = ((U ω + V ω) + M ω) ^ 2 from
    fun ω ↦ by
      change (milsteinStep b σ σ' (Yn ω) dt (ΔW ω)) ^ 2 = _
      rw [milsteinStep_apply, eulerMaruyamaStep_apply]; dsimp [U, V, M, Z, I₂]; ring]
  rw [integral_orthogonal_add_sq (A := fun ω ↦ U ω + V ω) (hU₂.add hV₂) hM₂ hUVM,
    integral_add_mul_sub_sq hW hstep hUm hσm hU₂ hσ₂, hM_sq]

end MilsteinMoments

section LinearMilstein
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → ℝ≥0} {N n : ℕ} {ξ : Ω → ℝ}

/-- Square-integrability $Y_n \in L^2(P)$ of `milsteinGrid` for the linear multiplicative-noise
SDE $dX_t = \alpha X_t\,dt + \beta X_t\,dW_t$ on any nondecreasing grid $\tau$. -/
theorem memLp_milsteinGrid_linear (α β : ℝ) (hτ : MonotoneOn τ (Set.Iic N))
    (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ)
    (hξ₂ : MemLp ξ 2 P) (hn : n ≤ N) :
    MemLp (milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) τ W ξ n) 2 P := by
  induction n with
  | zero => simpa only [milsteinGrid_zero] using hξ₂
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hn
    have hYk := ih hkN.le
    refine memLp_milsteinGrid_succ (by fun_prop) (by fun_prop) measurable_const hτ hW hξm hkN
      hYk (hYk.const_mul α) (hYk.const_mul β) ?_
    simpa only [show ∀ ω,
      (β * milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) τ W ξ k ω) * β =
        (β * β) * milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) τ W ξ k ω from
        fun _ ↦ by ring] using hYk.const_mul (β * β)

/-- One-step expectation recurrence $E[Y_{n+1}] = (1 + \alpha(\tau_{n+1} - \tau_n))\,E[Y_n]$
for the linear multiplicative-noise Milstein scheme. -/
theorem integral_milsteinGrid_linear_succ (α β : ℝ) (hτ : MonotoneOn τ (Set.Iic N))
    (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ)
    (hξ₂ : MemLp ξ 2 P) (hn : n < N) :
    ∫ ω, milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) τ W ξ (n + 1) ω ∂P =
      (1 + α * ((τ (n + 1) : ℝ) - τ n)) *
        ∫ ω, milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) τ W ξ n ω ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Y := milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) τ W ξ
  have hYn₂ := memLp_milsteinGrid_linear α β hτ hW hξm hξ₂ hn.le
  have hYn₁₂ := memLp_milsteinGrid_linear α β hτ hW hξm hξ₂ hn
  have hYn₁ : Integrable (Y n) P := hYn₂.integrable one_le_two
  have hYsucc₁ : Integrable (Y (n + 1)) P := hYn₁₂.integrable one_le_two
  have hσσ'₂ : MemLp (fun ω ↦ (β * Y n ω) * β) 2 P := by
    simpa only [show ∀ ω, (β * Y n ω) * β = (β * β) * Y n ω from fun _ ↦ by ring] using
      hYn₂.const_mul (β * β)
  have hce := condExp_milsteinGrid_sub (by fun_prop) (by fun_prop) measurable_const hτ hW hξm hn
    (hYn₂.const_mul α) (hYn₂.const_mul β) hσσ'₂
  have hint_ce : ∫ ω, P[Y (n + 1) - Y n | ℱ (τ n)] ω ∂P =
      ∫ ω, ((τ (n + 1) : ℝ) - τ n) * (α * Y n ω) ∂P := integral_congr_ae hce
  rw [integral_condExp (ℱ.le (τ n))] at hint_ce
  change (∫ ω, Y (n + 1) ω - Y n ω ∂P) = _ at hint_ce
  rw [integral_sub hYsucc₁ hYn₁] at hint_ce
  have hinc : ∫ ω, Y (n + 1) ω ∂P - ∫ ω, Y n ω ∂P =
      (((τ (n + 1) : ℝ) - τ n) * α) * ∫ ω, Y n ω ∂P := by
    calc
      ∫ ω, Y (n + 1) ω ∂P - ∫ ω, Y n ω ∂P =
          ∫ ω, ((τ (n + 1) : ℝ) - τ n) * (α * Y n ω) ∂P := hint_ce
      _ = ∫ ω, (((τ (n + 1) : ℝ) - τ n) * α) * Y n ω ∂P := by simp_rw [mul_assoc]
      _ = (((τ (n + 1) : ℝ) - τ n) * α) * ∫ ω, Y n ω ∂P := integral_const_mul _ _
  linarith

/-- One-step mean-square recurrence for the linear multiplicative-noise Milstein scheme:
$E[Y_{n+1}^2] = \bigl((1 + \alpha \Delta\tau_n)^2 + \beta^2 \Delta\tau_n + \frac{1}{2}\beta^4
\Delta\tau_n^2\bigr)\,E[Y_n^2]$. -/
theorem integral_milsteinGrid_linear_succ_sq (α β : ℝ) (hτ : MonotoneOn τ (Set.Iic N))
    (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ)
    (hξ₂ : MemLp ξ 2 P) (hn : n < N) :
    ∫ ω, (milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) τ W ξ (n + 1) ω) ^ 2 ∂P =
      ((1 + α * ((τ (n + 1) : ℝ) - τ n)) ^ 2 + β ^ 2 * ((τ (n + 1) : ℝ) - τ n) +
        (1 / 2 : ℝ) * β ^ 4 * ((τ (n + 1) : ℝ) - τ n) ^ 2) *
        ∫ ω, (milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) τ W ξ n ω) ^ 2 ∂P := by
  let Y := milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) τ W ξ
  have hYn₂ := memLp_milsteinGrid_linear α β hτ hW hξm hξ₂ hn.le
  have hσσ'₂ : MemLp (fun ω ↦ (β * Y n ω) * β) 2 P := by
    simpa only [show ∀ ω, (β * Y n ω) * β = (β * β) * Y n ω from fun _ ↦ by ring] using
      hYn₂.const_mul (β * β)
  rw [integral_milsteinGrid_succ_sq (by fun_prop) (by fun_prop) measurable_const hτ hW hξm hn
    hYn₂ (hYn₂.const_mul α) (hYn₂.const_mul β) hσσ'₂]
  have h1 : (fun ω ↦ (Y n ω + ((τ (n + 1) : ℝ) - τ n) * (α * Y n ω)) ^ 2) =
      fun ω ↦ (1 + α * ((τ (n + 1) : ℝ) - τ n)) ^ 2 * (Y n ω) ^ 2 := by
    ext ω; ring
  have h2 : (fun ω ↦ (β * Y n ω) ^ 2) = fun ω ↦ β ^ 2 * (Y n ω) ^ 2 := by
    ext ω; ring
  have h3 : (fun ω ↦ (β * Y n ω) ^ 2 * β ^ 2) = fun ω ↦ β ^ 4 * (Y n ω) ^ 2 := by
    ext ω; ring
  rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- Exact closed-form mean-square evolution on a uniform grid $\tau_k = k \cdot h$ for the linear
multiplicative-noise Milstein scheme:
$E[Y_n^2] = \bigl((1 + \alpha h)^2 + \beta^2 h + \frac{1}{2}\beta^4 h^2\bigr)^n\,E[\xi^2]$. -/
theorem integral_milsteinGrid_linear_uniform_sq (α β : ℝ) (h : ℝ≥0)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ 0] ξ)
    (hξ₂ : MemLp ξ 2 P) (n : ℕ) :
    ∫ ω, (milsteinGrid (fun x ↦ α * x) (fun x ↦ β * x) (fun _ ↦ β) (fun k ↦ k • h)
        W ξ n ω) ^ 2 ∂P =
      ((1 + α * (h : ℝ)) ^ 2 + β ^ 2 * (h : ℝ) + (1 / 2 : ℝ) * β ^ 4 * (h : ℝ) ^ 2) ^ n *
        ∫ ω, ξ ω ^ 2 ∂P := by
  let τ : ℕ → ℝ≥0 := fun k ↦ k • h
  have hτ : ∀ N, MonotoneOn τ (Set.Iic N) :=
    fun _ _ _ _ _ hij ↦ nsmul_le_nsmul_left (zero_le : 0 ≤ h) hij
  have hξm' : StronglyMeasurable[ℱ (τ 0)] ξ := by
    rw [show τ 0 = 0 by simp [τ]]; exact hξm
  induction n with
  | zero => simp only [milsteinGrid_zero, pow_zero, one_mul]
  | succ k ih =>
    have hstep := integral_milsteinGrid_linear_succ_sq α β (hτ (k + 1)) hW hξm' hξ₂
      (Nat.lt_succ_self k)
    have hdt : (τ (k + 1) : ℝ) - τ k = (h : ℝ) := by
      simp [τ]; ring
    rw [hdt] at hstep
    rw [hstep, ih]
    ring

example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) :
    ∫ ω, (milsteinGrid (fun x ↦ 1 * x) (fun x ↦ 1 * x) (fun _ ↦ 1) (fun k ↦ k • (1 : ℝ≥0)) W
        (fun _ ↦ 1) 1 ω) ^ 2 ∂P = 11 / 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [integral_milsteinGrid_linear_uniform_sq 1 1 1 hW stronglyMeasurable_const (memLp_const 1) 1]
  simp only [NNReal.coe_one, mul_one, one_pow, integral_const, probReal_univ, one_smul]
  norm_num

end LinearMilstein

end PaperLib.ProbabilityTheory
