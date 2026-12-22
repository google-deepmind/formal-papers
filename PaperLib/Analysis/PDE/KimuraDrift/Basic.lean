module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# One-Dimensional Kimura Diffusion: Operators, Fixation Probability, and Weak Formulations

Foundational definitions and analytic identities for the degenerate one-dimensional Wright–Fisher /
Kimura drift-diffusion equation on $[0, 1]$,
$$\partial_t f - \partial_{xx}[x(1 - x)f] + \partial_x[M(x)f] = 0,$$
with zero-flux boundary condition $\mathcal{J} = -\partial_x(x(1 - x)f) + M(x)f = 0$ at
$x \in \{0, 1\}$, together with its cumulative-distribution formulation, backward Kolmogorov /
fixation-probability ODE, measure-valued weak solution and steady-state predicates,
CDF-expectation integration by parts, and explicit boundary-Dirac and pure-drift witnesses.

## Main declarations

* `kimuraDiffCoeff`, `kimuraSelectionDrift`, `kimuraMutationDrift`: diffusion coefficient
  $a(x) = x(1 - x)$, natural selection drift $M(x) = x(1 - x)(\eta x + \beta)$, and mutation
  drift $M(x) = \gamma(1 - x) - \mu x$.
* `kimuraForwardOp`, `kimuraBackwardOp`, `kimuraFlux`, `kimuraCdfOp`: forward Fokker–Planck
  operator, backward Kolmogorov adjoint operator, zero-flux current, and cumulative-distribution
  spatial operator.
* `kimuraForwardOp_eq_deriv_kimuraFlux`, `kimuraCdfOp_integral_eq_kimuraFlux`,
  `kimuraCdfOp_integral_eq`, `intervalIntegral_kimuraForwardOp_eq_kimuraCdfOp_sub`,
  `integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp`: flux, CDF-integral, and
  formal-adjoint integration-by-parts identities on $[0, 1]$.
* `kimuraFixationDenom`, `kimuraFixationProb`, `kimuraFixationDenom_pos`,
  `kimuraFixationProb_zero`, `kimuraFixationProb_one`, `kimuraFixationProb_pureDrift`,
  `hasDerivAt_kimuraFixationProb`, `hasDerivAt_deriv_kimuraFixationProb`,
  `contDiff_kimuraFixationProb`, `strictMono_kimuraFixationProb`, `kimuraFixationProb_mem_Icc`,
  `kimuraBackwardOp_kimuraFixationProb`, `eq_kimuraFixationProb_of_ode`,
  `eq_kimuraFixationProb_of_kimuraBackwardOp`: explicit fixation probability for selection drift,
  ODE satisfaction, and uniqueness on $[0, 1]$.
* `IsKimuraWeakSolution`, `IsKimuraWeakSteadyState`, `IsKimuraWeakSteadyState.isKimuraWeakSolution`:
  measure-valued weak solution and weak steady-state predicates on $[0, 1]$ with accessors and
  stationarity bridge.
* `integral_theta_eq_one_sub_integral_deriv_mul_cdf`, `integral_eq_one_sub_integral_cdf`:
  $\theta$-moment and expectation integration-by-parts formulas in terms of the cumulative
  distribution function on $[0, 1]$.
* `isKimuraWeakSolution_boundaryDirac`, `isKimuraWeakSteadyState_pureDrift_convex`,
  `not_isKimuraWeakSteadyState_pureDrift_dirac_mid`: boundary-Dirac weak solutions with mass and
  $\theta$-moment conservation, pure-drift convex steady states, and interior-Dirac
  non-stationarity.

## References

* Chenghua Duan, Chun Liu, Xingye Yue, *The Cumulative Distribution Function Based Method for
  Random Drift Model*, arXiv:2310.17117 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### Coefficients and differential operators -/

section Operators

/-- Degenerate Wright–Fisher / Kimura diffusion coefficient $a(x) = x(1 - x)$. -/
def kimuraDiffCoeff (x : ℝ) : ℝ := x * (1 - x)

/-- Defining formula for `kimuraDiffCoeff`. -/
lemma kimuraDiffCoeff_def : kimuraDiffCoeff = fun x : ℝ ↦ x * (1 - x) := rfl

/-- Pointwise evaluation of `kimuraDiffCoeff`. -/
@[simp, grind =]
lemma kimuraDiffCoeff_apply (x : ℝ) : kimuraDiffCoeff x = x * (1 - x) := rfl

/-- Vanishing of `kimuraDiffCoeff` at $x = 0$. -/
lemma kimuraDiffCoeff_zero : kimuraDiffCoeff 0 = 0 := by simp [kimuraDiffCoeff_apply]

/-- Vanishing of `kimuraDiffCoeff` at $x = 1$. -/
lemma kimuraDiffCoeff_one : kimuraDiffCoeff 1 = 0 := by simp [kimuraDiffCoeff_apply]

/-- Nonnegativity of `kimuraDiffCoeff` on $[0, 1]$. -/
lemma kimuraDiffCoeff_nonneg {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ kimuraDiffCoeff x := by
  rw [kimuraDiffCoeff_apply]
  exact mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

/-- Strict positivity of `kimuraDiffCoeff` on $(0, 1)$. -/
lemma kimuraDiffCoeff_pos {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < kimuraDiffCoeff x := by
  rw [kimuraDiffCoeff_apply]
  exact mul_pos hx.1 (sub_pos.mpr hx.2)

/-- Smoothness of `kimuraDiffCoeff` to arbitrary order. -/
lemma contDiff_kimuraDiffCoeff {n : ℕ∞ω} : ContDiff ℝ n kimuraDiffCoeff := by
  rw [kimuraDiffCoeff_def]
  exact contDiff_id.mul (contDiff_const.sub contDiff_id)

/-- Derivative of `kimuraDiffCoeff` at any $x \in \mathbb{R}$. -/
lemma hasDerivAt_kimuraDiffCoeff (x : ℝ) : HasDerivAt kimuraDiffCoeff (1 - 2 * x) x := by
  rw [kimuraDiffCoeff_def]
  exact ((hasDerivAt_id x).fun_mul
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x))).congr_deriv (by simp; ring)

/-- `deriv` formula for `kimuraDiffCoeff`. -/
@[simp]
lemma deriv_kimuraDiffCoeff (x : ℝ) : deriv kimuraDiffCoeff x = 1 - 2 * x :=
  (hasDerivAt_kimuraDiffCoeff x).deriv

/-- Natural selection drift $M(x) = x(1 - x)(\eta x + \beta)$ with parameters $\eta, \beta$. -/
def kimuraSelectionDrift (η β x : ℝ) : ℝ := x * (1 - x) * (η * x + β)

/-- Defining formula for `kimuraSelectionDrift`. -/
lemma kimuraSelectionDrift_def (η β : ℝ) :
    kimuraSelectionDrift η β = fun x : ℝ ↦ x * (1 - x) * (η * x + β) := rfl

/-- Pointwise evaluation of `kimuraSelectionDrift`. -/
@[simp, grind =]
lemma kimuraSelectionDrift_apply (η β x : ℝ) :
    kimuraSelectionDrift η β x = x * (1 - x) * (η * x + β) := rfl

/-- Pure-drift reduction: `kimuraSelectionDrift 0 0 x = 0`. -/
lemma kimuraSelectionDrift_zero (x : ℝ) : kimuraSelectionDrift 0 0 x = 0 := by
  simp [kimuraSelectionDrift_apply]

/-- Vanishing of `kimuraSelectionDrift` at the left endpoint $x = 0$. -/
lemma kimuraSelectionDrift_zero_left (η β : ℝ) : kimuraSelectionDrift η β 0 = 0 := by
  simp [kimuraSelectionDrift_apply]

/-- Vanishing of `kimuraSelectionDrift` at the right endpoint $x = 1$. -/
lemma kimuraSelectionDrift_zero_right (η β : ℝ) : kimuraSelectionDrift η β 1 = 0 := by
  simp [kimuraSelectionDrift_apply]

/-- Factorization of `kimuraSelectionDrift` through `kimuraDiffCoeff`. -/
lemma kimuraSelectionDrift_eq_mul (η β x : ℝ) :
    kimuraSelectionDrift η β x = kimuraDiffCoeff x * (η * x + β) := rfl

/-- Smoothness of `kimuraSelectionDrift` to arbitrary order. -/
lemma contDiff_kimuraSelectionDrift (η β : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (kimuraSelectionDrift η β) := by
  rw [kimuraSelectionDrift_def]
  exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
    ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- Mutation drift $M(x) = \gamma(1 - x) - \mu x$ with mutation rates $\gamma, \mu$. -/
def kimuraMutationDrift (γ μ x : ℝ) : ℝ := γ * (1 - x) - μ * x

/-- Defining formula for `kimuraMutationDrift`. -/
lemma kimuraMutationDrift_def (γ μ : ℝ) :
    kimuraMutationDrift γ μ = fun x : ℝ ↦ γ * (1 - x) - μ * x := rfl

/-- Pointwise evaluation of `kimuraMutationDrift`. -/
@[simp, grind =]
lemma kimuraMutationDrift_apply (γ μ x : ℝ) :
    kimuraMutationDrift γ μ x = γ * (1 - x) - μ * x := rfl

/-- Vanishing of `kimuraMutationDrift` when both mutation parameters vanish. -/
lemma kimuraMutationDrift_zero_param (x : ℝ) : kimuraMutationDrift 0 0 x = 0 := by
  simp [kimuraMutationDrift_apply]

/-- Smoothness of `kimuraMutationDrift` to arbitrary order. -/
lemma contDiff_kimuraMutationDrift (γ μ : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (kimuraMutationDrift γ μ) := by
  rw [kimuraMutationDrift_def]
  exact (contDiff_const.mul (contDiff_const.sub contDiff_id)).sub (contDiff_const.mul contDiff_id)

/-- Forward spatial Fokker–Planck operator
$(\mathcal{K} f)(x) = -\partial_{xx}[a(x) f(x)] + \partial_x[M(x) f(x)]$ appearing on the
left-hand side of $\partial_t f + \mathcal{K} f = 0$. -/
def kimuraForwardOp (M f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv (fun y ↦ deriv (fun z ↦ kimuraDiffCoeff z * f z) y) x) + deriv (fun z ↦ M z * f z) x

/-- Defining formula for `kimuraForwardOp`. -/
lemma kimuraForwardOp_def (M f : ℝ → ℝ) :
    kimuraForwardOp M f = fun x ↦
      -(deriv (fun y ↦ deriv (fun z ↦ kimuraDiffCoeff z * f z) y) x) +
        deriv (fun z ↦ M z * f z) x := rfl

/-- Pointwise evaluation of `kimuraForwardOp`. -/
@[simp, grind =]
lemma kimuraForwardOp_apply (M f : ℝ → ℝ) (x : ℝ) :
    kimuraForwardOp M f x =
      -(deriv (fun y ↦ deriv (fun z ↦ kimuraDiffCoeff z * f z) y) x) +
        deriv (fun z ↦ M z * f z) x := rfl

/-- Backward Kolmogorov operator
$(\mathcal{K}^* \varphi)(x) = a(x)\,\varphi''(x) + M(x)\,\varphi'(x)$. -/
def kimuraBackwardOp (M φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  kimuraDiffCoeff x * deriv (deriv φ) x + M x * deriv φ x

/-- Defining formula for `kimuraBackwardOp`. -/
lemma kimuraBackwardOp_def (M φ : ℝ → ℝ) :
    kimuraBackwardOp M φ = fun x ↦ kimuraDiffCoeff x * deriv (deriv φ) x + M x * deriv φ x := rfl

/-- Pointwise evaluation of `kimuraBackwardOp`. -/
@[simp, grind =]
lemma kimuraBackwardOp_apply (M φ : ℝ → ℝ) (x : ℝ) :
    kimuraBackwardOp M φ x = kimuraDiffCoeff x * deriv (deriv φ) x + M x * deriv φ x := rfl

/-- Forward probability flux $\mathcal{J}(x) = -\partial_x[a(x) f(x)] + M(x) f(x)$. -/
def kimuraFlux (M f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun z ↦ kimuraDiffCoeff z * f z) x + M x * f x

/-- Defining formula for `kimuraFlux`. -/
lemma kimuraFlux_def (M f : ℝ → ℝ) :
    kimuraFlux M f = fun x ↦ -deriv (fun z ↦ kimuraDiffCoeff z * f z) x + M x * f x := rfl

/-- Pointwise evaluation of `kimuraFlux`. -/
@[simp, grind =]
lemma kimuraFlux_apply (M f : ℝ → ℝ) (x : ℝ) :
    kimuraFlux M f x = -deriv (fun z ↦ kimuraDiffCoeff z * f z) x + M x * f x := rfl

/-- Spatial operator on cumulative distribution functions:
$-\partial_x[a(x) F'(x)] + M(x) F'(x)$. -/
def kimuraCdfOp (M F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv (fun y ↦ kimuraDiffCoeff y * deriv F y) x) + M x * deriv F x

/-- Defining formula for `kimuraCdfOp`. -/
lemma kimuraCdfOp_def (M F : ℝ → ℝ) :
    kimuraCdfOp M F = fun x ↦
      -(deriv (fun y ↦ kimuraDiffCoeff y * deriv F y) x) + M x * deriv F x := rfl

/-- Pointwise evaluation of `kimuraCdfOp`. -/
@[simp, grind =]
lemma kimuraCdfOp_apply (M F : ℝ → ℝ) (x : ℝ) :
    kimuraCdfOp M F x = -(deriv (fun y ↦ kimuraDiffCoeff y * deriv F y) x) + M x * deriv F x := rfl

/-- Divergence-flux identity: where $(a f)'$ and $M f$ are differentiable,
`kimuraForwardOp M f x` equals the derivative of `kimuraFlux M f` at `x`. -/
theorem kimuraForwardOp_eq_deriv_kimuraFlux {M f : ℝ → ℝ} {x : ℝ}
    (h1 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ kimuraDiffCoeff z * f z) y) x)
    (h2 : DifferentiableAt ℝ (fun z ↦ M z * f z) x) :
    kimuraForwardOp M f x = deriv (kimuraFlux M f) x := by
  rw [kimuraFlux_def]
  have hd : HasDerivAt (fun y ↦ -deriv (fun z ↦ kimuraDiffCoeff z * f z) y + M y * f y)
      (-(deriv (fun y ↦ deriv (fun z ↦ kimuraDiffCoeff z * f z) y) x) +
        deriv (fun z ↦ M z * f z) x) x :=
    h1.hasDerivAt.neg.add h2.hasDerivAt
  rw [hd.deriv, kimuraForwardOp_apply]

/-- For a continuous density $f$ and its cumulative primitive $F(x) = \int_0^x f(s)\,ds$,
`kimuraCdfOp M F` agrees pointwise with `kimuraFlux M f`. -/
theorem kimuraCdfOp_integral_eq_kimuraFlux (M : ℝ → ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    kimuraCdfOp M (fun y ↦ ∫ s in (0 : ℝ)..y, f s) x = kimuraFlux M f x := by
  have hderiv : deriv (fun y ↦ ∫ s in (0 : ℝ)..y, f s) = f := funext fun y ↦
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 y)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).deriv
  rw [kimuraCdfOp_apply, hderiv, kimuraFlux_apply]

/-- Differentiating `kimuraCdfOp M (fun y ↦ ∫ s in 0..y, f s)` recovers `kimuraForwardOp M f`
under pointwise differentiability of $(a f)'$ and $M f$. -/
theorem kimuraCdfOp_integral_eq {M f : ℝ → ℝ} {x : ℝ} (hf : Continuous f)
    (h1 : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ kimuraDiffCoeff z * f z) y) x)
    (h2 : DifferentiableAt ℝ (fun z ↦ M z * f z) x) :
    deriv (kimuraCdfOp M (fun y ↦ ∫ s in (0 : ℝ)..y, f s)) x = kimuraForwardOp M f x := by
  have hcongr : kimuraCdfOp M (fun y ↦ ∫ s in (0 : ℝ)..y, f s) = kimuraFlux M f :=
    funext (kimuraCdfOp_integral_eq_kimuraFlux M hf)
  rw [hcongr, kimuraForwardOp_eq_deriv_kimuraFlux h1 h2]

/-- Integrated form of the CDF–forward-operator correspondence: for $M \in C^1$ and $f \in C^2$,
$\int_0^x \mathrm{kimuraForwardOp}(M, f)(s)\,ds = \mathrm{kimuraCdfOp}(M, F)(x) - \mathcal{J}(0)$
where $F(y) = \int_0^y f(s)\,ds$. -/
theorem intervalIntegral_kimuraForwardOp_eq_kimuraCdfOp_sub {M f : ℝ → ℝ}
    (hM : ContDiff ℝ 1 M) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, kimuraForwardOp M f s =
      kimuraCdfOp M (fun y ↦ ∫ s in (0 : ℝ)..y, f s) x - kimuraFlux M f 0 := by
  have haf : ContDiff ℝ 2 (fun z ↦ kimuraDiffCoeff z * f z) :=
    contDiff_kimuraDiffCoeff.mul hf
  have hdaf : ContDiff ℝ 1 (fun y ↦ deriv (fun z ↦ kimuraDiffCoeff z * f z) y) :=
    haf.deriv' (n := 1)
  have hMf : ContDiff ℝ 1 (fun z ↦ M z * f z) := hM.mul (hf.of_le one_le_two)
  have hflux_cd : ContDiff ℝ 1 (kimuraFlux M f) := by
    rw [kimuraFlux_def]
    exact hdaf.neg.add hMf
  have hderiv : ∀ y ∈ [[(0 : ℝ), x]], HasDerivAt (kimuraFlux M f) (kimuraForwardOp M f y) y :=
    fun y _ ↦ by
      rw [kimuraForwardOp_eq_deriv_kimuraFlux (hdaf.differentiable one_ne_zero y)
        (hMf.differentiable one_ne_zero y)]
      exact (hflux_cd.differentiable one_ne_zero y).hasDerivAt
  have hcont : Continuous (kimuraForwardOp M f) := by
    have heq : kimuraForwardOp M f = deriv (kimuraFlux M f) := funext fun y ↦
      kimuraForwardOp_eq_deriv_kimuraFlux (hdaf.differentiable one_ne_zero y)
        (hMf.differentiable one_ne_zero y)
    rw [heq]
    exact hflux_cd.continuous_deriv le_rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x),
    kimuraCdfOp_integral_eq_kimuraFlux M hf.continuous x]

/-- Formal adjoint integration-by-parts identity on $[0, 1]$: for $M \in C^1$ and
$f, \varphi \in C^2$ in a neighborhood of $[0, 1]$ with zero boundary flux
$\mathcal{J}(0) = \mathcal{J}(1) = 0$,
$$\int_0^1 (\mathcal{K} f)(x)\,\varphi(x)\,dx = -\int_0^1 f(x)\,(\mathcal{K}^* \varphi)(x)\,dx.$$ -/
theorem integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp {M f φ : ℝ → ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 M x)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f x)
    (hφ : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ x)
    (hf0 : kimuraFlux M f 0 = 0) (hf1 : kimuraFlux M f 1 = 0) :
    ∫ x in (0 : ℝ)..1, kimuraForwardOp M f x * φ x =
      -∫ x in (0 : ℝ)..1, f x * kimuraBackwardOp M φ x := by
  have hIcc_eq : ([[(0 : ℝ), 1]] : Set ℝ) = Icc 0 1 := uIcc_of_le zero_le_one
  have haf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (fun z ↦ kimuraDiffCoeff z * f z) x :=
    fun x hx ↦ contDiff_kimuraDiffCoeff.contDiffAt.mul (hf x hx)
  have hdaf : ∀ x ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun y ↦ deriv (fun z ↦ kimuraDiffCoeff z * f z) y) x := fun x hx ↦
    (haf x hx).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hMf : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun z ↦ M z * f z) x := fun x hx ↦
    (hM x hx).mul ((hf x hx).of_le one_le_two)
  have hflux_c1 : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (kimuraFlux M f) x := fun x hx ↦ by
    rw [kimuraFlux_def]
    exact (hdaf x hx).neg.add (hMf x hx)
  have hdφ_c1 : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (deriv φ) x := fun x hx ↦
    (hφ x hx).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hddφ_cont : ContinuousOn (fun x ↦ deriv (deriv φ) x) (Icc 0 1) := fun x hx ↦
    ((hdφ_c1 x hx).derivWithin (by simp : (0 : ℕ∞ω) + 1 ≤ 1))
      |>.continuousAt.continuousWithinAt
  have hdφ_cont : ContinuousOn (deriv φ) (Icc 0 1) := fun x hx ↦
    (hdφ_c1 x hx).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Icc 0 1) := fun x hx ↦
    (hf x hx).continuousAt.continuousWithinAt
  have hM_cont : ContinuousOn M (Icc 0 1) := fun x hx ↦
    (hM x hx).continuousAt.continuousWithinAt
  have hfwd_deriv : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivAt (kimuraFlux M f) (kimuraForwardOp M f x) x := fun x hx ↦ by
    rw [hIcc_eq] at hx
    rw [kimuraForwardOp_eq_deriv_kimuraFlux
      ((hdaf x hx).differentiableAt one_ne_zero) ((hMf x hx).differentiableAt one_ne_zero)]
    exact ((hflux_c1 x hx).differentiableAt one_ne_zero).hasDerivAt
  have hfwd_cont : ContinuousOn (kimuraForwardOp M f) (Icc 0 1) := fun x hx ↦ by
    have heq : kimuraForwardOp M f =ᶠ[𝓝 x] deriv (kimuraFlux M f) := by
      have hhd : ∀ᶠ y in 𝓝 x,
          DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ kimuraDiffCoeff w * f w) z) y :=
        (((hdaf x hx).of_le le_rfl).eventually (by simp)).mono fun y hy ↦
          hy.differentiableAt one_ne_zero
      have hhM : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ M z * f z) y :=
        (((hMf x hx).of_le le_rfl).eventually (by simp)).mono fun y hy ↦
          hy.differentiableAt one_ne_zero
      filter_upwards [hhd, hhM] with y hy1 hy2
      exact kimuraForwardOp_eq_deriv_kimuraFlux hy1 hy2
    exact (((hflux_c1 x hx).derivWithin
      (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.congr heq.symm).continuousWithinAt
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ ((hφ x (hIcc_eq ▸ hx)).differentiableAt
      (by norm_num : (2 : ℕ∞ω) ≠ 0)).hasDerivAt)
    hfwd_deriv
    (hdφ_cont.intervalIntegrable_of_Icc zero_le_one)
    (hfwd_cont.intervalIntegrable_of_Icc zero_le_one)
  have hmul_swap : ∫ x in (0 : ℝ)..1, kimuraForwardOp M f x * φ x =
      ∫ x in (0 : ℝ)..1, φ x * kimuraForwardOp M f x := by
    refine intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hmul_swap, hibp1, hf0, hf1, mul_zero, mul_zero, sub_self, zero_sub]
  have hdaf_cont : ContinuousOn (fun x ↦ deriv (fun z ↦ kimuraDiffCoeff z * f z) x) (Icc 0 1) :=
    fun x hx ↦ (hdaf x hx).continuousAt.continuousWithinAt
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ ((hdφ_c1 x (hIcc_eq ▸ hx)).differentiableAt one_ne_zero).hasDerivAt)
    (fun x hx ↦ ((haf x (hIcc_eq ▸ hx)).differentiableAt
      (by norm_num : (2 : ℕ∞ω) ≠ 0)).hasDerivAt)
    (hddφ_cont.intervalIntegrable_of_Icc zero_le_one)
    (hdaf_cont.intervalIntegrable_of_Icc zero_le_one)
  simp only [kimuraDiffCoeff_one, kimuraDiffCoeff_zero, zero_mul, mul_zero, sub_self,
    zero_sub] at hibp2
  have hsplit : ∫ x in (0 : ℝ)..1, deriv φ x * kimuraFlux M f x =
      -(∫ x in (0 : ℝ)..1, deriv φ x * deriv (fun z ↦ kimuraDiffCoeff z * f z) x) +
        ∫ x in (0 : ℝ)..1, deriv φ x * (M x * f x) := by
    have hi1 : IntervalIntegrable
        (fun x ↦ -(deriv φ x * deriv (fun z ↦ kimuraDiffCoeff z * f z) x)) volume 0 1 :=
      (hdφ_cont.mul hdaf_cont).neg.intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun x ↦ deriv φ x * (M x * f x)) volume 0 1 :=
      (hdφ_cont.mul (hM_cont.mul hf_cont)).intervalIntegrable_of_Icc zero_le_one
    calc ∫ x in (0 : ℝ)..1, deriv φ x * kimuraFlux M f x
        = ∫ x in (0 : ℝ)..1,
            (-(deriv φ x * deriv (fun z ↦ kimuraDiffCoeff z * f z) x) +
              deriv φ x * (M x * f x)) := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [kimuraFlux_apply]; ring
      _ = (∫ x in (0 : ℝ)..1, -(deriv φ x * deriv (fun z ↦ kimuraDiffCoeff z * f z) x)) +
            ∫ x in (0 : ℝ)..1, deriv φ x * (M x * f x) :=
          intervalIntegral.integral_add hi1 hi2
      _ = -(∫ x in (0 : ℝ)..1, deriv φ x * deriv (fun z ↦ kimuraDiffCoeff z * f z) x) +
            ∫ x in (0 : ℝ)..1, deriv φ x * (M x * f x) := by
          rw [intervalIntegral.integral_neg]
  have hrhs : ∫ x in (0 : ℝ)..1, f x * kimuraBackwardOp M φ x =
      (∫ x in (0 : ℝ)..1, deriv (deriv φ) x * (kimuraDiffCoeff x * f x)) +
        ∫ x in (0 : ℝ)..1, deriv φ x * (M x * f x) := by
    have hi1 : IntervalIntegrable
        (fun x ↦ deriv (deriv φ) x * (kimuraDiffCoeff x * f x)) volume 0 1 :=
      (hddφ_cont.mul ((contDiff_kimuraDiffCoeff (n := 0)).continuous.continuousOn.mul hf_cont))
        |>.intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun x ↦ deriv φ x * (M x * f x)) volume 0 1 :=
      (hdφ_cont.mul (hM_cont.mul hf_cont)).intervalIntegrable_of_Icc zero_le_one
    calc ∫ x in (0 : ℝ)..1, f x * kimuraBackwardOp M φ x
        = ∫ x in (0 : ℝ)..1,
            (deriv (deriv φ) x * (kimuraDiffCoeff x * f x) + deriv φ x * (M x * f x)) := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [kimuraBackwardOp_apply]; ring
      _ = (∫ x in (0 : ℝ)..1, deriv (deriv φ) x * (kimuraDiffCoeff x * f x)) +
            ∫ x in (0 : ℝ)..1, deriv φ x * (M x * f x) :=
          intervalIntegral.integral_add hi1 hi2
  rw [hsplit, hibp2, neg_neg, hrhs]

end Operators

/-! ### Fixation probability ODE and explicit solution -/

section FixationProbability

private def fixationIntegrand (η β s : ℝ) : ℝ := Real.exp (-(η / 2) * s ^ 2 - β * s)

private lemma contDiff_fixationIntegrand (η β : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (fixationIntegrand η β) :=
  ((contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)).exp

private lemma hasDerivAt_fixationIntegrand (η β x : ℝ) :
    HasDerivAt (fixationIntegrand η β) (-(η * x + β) * fixationIntegrand η β x) x := by
  have hexp : HasDerivAt (fun s : ℝ ↦ -(η / 2) * s ^ 2 - β * s) (-(η * x + β)) x :=
    ((((hasDerivAt_id x).fun_pow 2).const_mul (-(η / 2))).fun_sub
      ((hasDerivAt_id x).const_mul β)).congr_deriv (by simp; ring)
  exact hexp.exp.congr_deriv (by simp [fixationIntegrand, mul_comm])

/-- Normalization denominator $\int_0^1 \exp\bigl(-\frac{\eta}{2} s^2 - \beta s\bigr)\,ds$
for the fixation probability under natural selection. -/
def kimuraFixationDenom (η β : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.exp (-(η / 2) * s ^ 2 - β * s)

/-- Defining formula for `kimuraFixationDenom`. -/
lemma kimuraFixationDenom_def (η β : ℝ) :
    kimuraFixationDenom η β = ∫ s in (0 : ℝ)..1, Real.exp (-(η / 2) * s ^ 2 - β * s) := rfl

/-- Positivity of `kimuraFixationDenom`. -/
theorem kimuraFixationDenom_pos (η β : ℝ) : 0 < kimuraFixationDenom η β := by
  rw [kimuraFixationDenom_def]
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((contDiff_fixationIntegrand η β (n := 0)).continuous.intervalIntegrable 0 1)
    (fun s ↦ Real.exp_pos _) zero_lt_one

/-- Explicit fixation probability
$\theta(x) = \frac{\int_0^x \exp(-\frac{\eta}{2} s^2 - \beta s)\,ds}
{\int_0^1 \exp(-\frac{\eta}{2} s^2 - \beta s)\,ds}$
for natural selection drift $M(x) = x(1 - x)(\eta x + \beta)$. -/
def kimuraFixationProb (η β x : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..x, Real.exp (-(η / 2) * s ^ 2 - β * s)) / kimuraFixationDenom η β

/-- Defining formula for `kimuraFixationProb`. -/
lemma kimuraFixationProb_def (η β : ℝ) :
    kimuraFixationProb η β = fun x ↦
      (∫ s in (0 : ℝ)..x, Real.exp (-(η / 2) * s ^ 2 - β * s)) / kimuraFixationDenom η β := rfl

/-- Pointwise evaluation of `kimuraFixationProb`. -/
@[grind =]
lemma kimuraFixationProb_apply (η β x : ℝ) :
    kimuraFixationProb η β x =
      (∫ s in (0 : ℝ)..x, Real.exp (-(η / 2) * s ^ 2 - β * s)) / kimuraFixationDenom η β := rfl

/-- Boundary condition at $x = 0$: `kimuraFixationProb η β 0 = 0`. -/
@[simp]
lemma kimuraFixationProb_zero (η β : ℝ) : kimuraFixationProb η β 0 = 0 := by
  simp [kimuraFixationProb_apply]

/-- Boundary condition at $x = 1$: `kimuraFixationProb η β 1 = 1`. -/
@[simp]
lemma kimuraFixationProb_one (η β : ℝ) : kimuraFixationProb η β 1 = 1 := by
  rw [kimuraFixationProb_apply, ← kimuraFixationDenom_def,
    div_self (kimuraFixationDenom_pos η β).ne']

/-- Pure-drift reduction ($\eta = 0, \beta = 0$): `kimuraFixationProb 0 0 x = x`. -/
@[simp]
lemma kimuraFixationProb_pureDrift (x : ℝ) : kimuraFixationProb 0 0 x = x := by
  rw [kimuraFixationProb_apply, kimuraFixationDenom_def]
  simp

/-- Derivative of `kimuraFixationProb η β` at $x \in \mathbb{R}$. -/
theorem hasDerivAt_kimuraFixationProb (η β x : ℝ) :
    HasDerivAt (kimuraFixationProb η β)
      (Real.exp (-(η / 2) * x ^ 2 - β * x) / kimuraFixationDenom η β) x := by
  have hint := intervalIntegral.integral_hasDerivAt_right
    ((contDiff_fixationIntegrand η β (n := 0)).continuous.intervalIntegrable 0 x)
    ((contDiff_fixationIntegrand η β (n := 0)).continuous.stronglyMeasurableAtFilter _ _)
    (contDiff_fixationIntegrand η β (n := 0)).continuous.continuousAt
  simpa [kimuraFixationProb_def, fixationIntegrand] using hint.div_const (kimuraFixationDenom η β)

/-- Explicit formula for `deriv (kimuraFixationProb η β) x`. -/
lemma deriv_kimuraFixationProb (η β x : ℝ) :
    deriv (kimuraFixationProb η β) x =
      Real.exp (-(η / 2) * x ^ 2 - β * x) / kimuraFixationDenom η β :=
  (hasDerivAt_kimuraFixationProb η β x).deriv

/-- Second derivative of `kimuraFixationProb η β` at $x \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_kimuraFixationProb (η β x : ℝ) :
    HasDerivAt (deriv (kimuraFixationProb η β))
      ((-(η * x + β) * Real.exp (-(η / 2) * x ^ 2 - β * x)) / kimuraFixationDenom η β) x := by
  have hfn : deriv (kimuraFixationProb η β) =
      fun y ↦ fixationIntegrand η β y / kimuraFixationDenom η β :=
    funext (deriv_kimuraFixationProb η β)
  rw [hfn]
  exact (hasDerivAt_fixationIntegrand η β x).div_const (kimuraFixationDenom η β)

/-- Infinite smoothness of `kimuraFixationProb η β` on $\mathbb{R}$. -/
theorem contDiff_kimuraFixationProb (η β : ℝ) : ContDiff ℝ ∞ (kimuraFixationProb η β) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_kimuraFixationProb η β x).differentiableAt, ?_⟩
  have hfn : deriv (kimuraFixationProb η β) =
      fun y ↦ fixationIntegrand η β y / kimuraFixationDenom η β :=
    funext (deriv_kimuraFixationProb η β)
  rw [hfn]
  exact (contDiff_fixationIntegrand η β).div_const (kimuraFixationDenom η β)

/-- Strict monotonicity of `kimuraFixationProb η β` on $\mathbb{R}$. -/
theorem strictMono_kimuraFixationProb (η β : ℝ) : StrictMono (kimuraFixationProb η β) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [deriv_kimuraFixationProb]
  exact div_pos (Real.exp_pos _) (kimuraFixationDenom_pos η β)

/-- Range bound: for $x \in [0, 1]$, `kimuraFixationProb η β x ∈ [0, 1]`. -/
theorem kimuraFixationProb_mem_Icc (η β : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    kimuraFixationProb η β x ∈ Icc 0 1 :=
  ⟨kimuraFixationProb_zero η β ▸ (strictMono_kimuraFixationProb η β).monotone hx.1,
    kimuraFixationProb_one η β ▸ (strictMono_kimuraFixationProb η β).monotone hx.2⟩

/-- `kimuraFixationProb η β` solves the backward Kolmogorov fixation ODE
$x(1 - x)\theta'' + x(1 - x)(\eta x + \beta)\theta' = 0$ on all of $\mathbb{R}$. -/
theorem kimuraBackwardOp_kimuraFixationProb (η β x : ℝ) :
    kimuraBackwardOp (kimuraSelectionDrift η β) (kimuraFixationProb η β) x = 0 := by
  rw [kimuraBackwardOp_apply, (hasDerivAt_deriv_kimuraFixationProb η β x).deriv,
    deriv_kimuraFixationProb, kimuraSelectionDrift_eq_mul]
  ring

/-- Uniqueness for the fixation-probability boundary-value problem on $[0, 1]$: any
$\theta \in C([0, 1])$ with $\theta' \in C([0, 1])$ satisfying
$\theta'' + (\eta x + \beta)\theta' = 0$ on $(0, 1)$ and $\theta(0) = 0, \theta(1) = 1$ agrees
with `kimuraFixationProb η β` on $[0, 1]$. -/
theorem eq_kimuraFixationProb_of_ode (η β : ℝ) {θ : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ (Icc 0 1)) (hdθ_cont : ContinuousOn (deriv θ) (Icc 0 1))
    (hθ_ode : ∀ x ∈ Ioo 0 1, HasDerivAt θ (deriv θ x) x ∧
      HasDerivAt (deriv θ) (deriv (deriv θ) x) x ∧
      deriv (deriv θ) x + (η * x + β) * deriv θ x = 0)
    (hθ0 : θ 0 = 0) (hθ1 : θ 1 = 1) {x : ℝ} (hx : x ∈ Icc 0 1) :
    θ x = kimuraFixationProb η β x := by
  let E : ℝ → ℝ := fun y ↦ Real.exp ((η / 2) * y ^ 2 + β * y)
  let W : ℝ → ℝ := fun y ↦ E y * deriv θ y
  have hE_deriv : ∀ y : ℝ, HasDerivAt E ((η * y + β) * E y) y := fun y ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ (η / 2) * s ^ 2 + β * s) (η * y + β) y :=
      ((((hasDerivAt_id y).fun_pow 2).const_mul (η / 2)).fun_add
        ((hasDerivAt_id y).const_mul β)).congr_deriv (by simp; ring)
    exact h.exp.congr_deriv (by simp [E, mul_comm])
  have hE_cont : Continuous E :=
    Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
  have hW_cont : ContinuousOn W (Icc 0 1) := hE_cont.continuousOn.mul hdθ_cont
  have hW_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt W 0 y := fun y hy ↦ by
    obtain ⟨_, hd2, hode⟩ := hθ_ode y hy
    have hprod := (hE_deriv y).mul hd2
    convert hprod using 1
    linear_combination E y * hode.symm
  have hW_const : ∀ y ∈ Icc (0 : ℝ) 1, W y = W 0 := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W (fun _ ↦ 0) hy0
        (hW_cont.mono (Icc_subset_Icc_right hy.2))
        fun z hz ↦ hW_deriv z ⟨hz.1, hz.2.trans_le hy.2⟩
      have hsub : W y - W 0 = 0 := by
        rw [eq_div_iff (sub_ne_zero.mpr hy0.ne')] at hslope
        linarith
      exact sub_eq_zero.mp hsub
  have hdθ_formula : ∀ y ∈ Icc (0 : ℝ) 1,
      deriv θ y = W 0 * Real.exp (-(η / 2) * y ^ 2 - β * y) := fun y hy ↦ by
    have hWy := hW_const y hy
    dsimp only [W, E] at hWy
    have hexp_mul :
        Real.exp ((η / 2) * y ^ 2 + β * y) * Real.exp (-(η / 2) * y ^ 2 - β * y) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2
      ring
    calc deriv θ y
        = (Real.exp ((η / 2) * y ^ 2 + β * y) * deriv θ y) *
            Real.exp (-(η / 2) * y ^ 2 - β * y) := by
          rw [mul_assoc, mul_comm (deriv θ y), ← mul_assoc, hexp_mul, one_mul]
      _ = W 0 * Real.exp (-(η / 2) * y ^ 2 - β * y) := by rw [hWy]
  let H : ℝ → ℝ := fun y ↦ θ y - W 0 * ∫ s in (0 : ℝ)..y, Real.exp (-(η / 2) * s ^ 2 - β * s)
  have hG_deriv : ∀ y : ℝ, HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, fixationIntegrand η β u)
      (fixationIntegrand η β y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right
      ((contDiff_fixationIntegrand η β (n := 0)).continuous.intervalIntegrable 0 y)
      ((contDiff_fixationIntegrand η β (n := 0)).continuous.stronglyMeasurableAtFilter _ _)
      (contDiff_fixationIntegrand η β (n := 0)).continuous.continuousAt
  have hH_cont : ContinuousOn H (Icc 0 1) :=
    hθ_cont.sub (continuousOn_const.mul
      (continuous_iff_continuousAt.mpr fun y ↦ (hG_deriv y).continuousAt).continuousOn)
  have hH_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt H 0 y := fun y hy ↦ by
    obtain ⟨hd1, _, _⟩ := hθ_ode y hy
    refine (hd1.fun_sub ((hG_deriv y).const_mul (W 0))).congr_deriv ?_
    rw [hdθ_formula y (Ioo_subset_Icc_self hy), fixationIntegrand, sub_self]
  have hH_zero : ∀ y ∈ Icc (0 : ℝ) 1, H y = 0 := fun y hy ↦ by
    have hH0 : H 0 = 0 := by simp [H, hθ0]
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · exact hH0
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hy0
        (hH_cont.mono (Icc_subset_Icc_right hy.2))
        fun z hz ↦ hH_deriv z ⟨hz.1, hz.2.trans_le hy.2⟩
      have hsub : H y - H 0 = 0 := by
        rw [eq_div_iff (sub_ne_zero.mpr hy0.ne')] at hslope
        linarith
      linarith
  have hW0_eq : W 0 = (kimuraFixationDenom η β)⁻¹ := by
    have h1 := hH_zero 1 ⟨zero_le_one, le_rfl⟩
    dsimp only [H] at h1
    rw [hθ1, ← kimuraFixationDenom_def] at h1
    exact eq_inv_of_mul_eq_one_left (by linarith)
  have hHx := hH_zero x hx
  dsimp only [H] at hHx
  rw [hW0_eq] at hHx
  rw [kimuraFixationProb_apply, div_eq_inv_mul]
  linarith

/-- Uniqueness for the backward-operator boundary-value problem
`kimuraBackwardOp (kimuraSelectionDrift η β) θ x = 0` on $(0, 1)$ with $\theta(0) = 0$ and
$\theta(1) = 1$. -/
theorem eq_kimuraFixationProb_of_kimuraBackwardOp (η β : ℝ) {θ : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ (Icc 0 1)) (hdθ_cont : ContinuousOn (deriv θ) (Icc 0 1))
    (hθ_ode : ∀ x ∈ Ioo 0 1, HasDerivAt θ (deriv θ x) x ∧
      HasDerivAt (deriv θ) (deriv (deriv θ) x) x ∧
      kimuraBackwardOp (kimuraSelectionDrift η β) θ x = 0)
    (hθ0 : θ 0 = 0) (hθ1 : θ 1 = 1) {x : ℝ} (hx : x ∈ Icc 0 1) :
    θ x = kimuraFixationProb η β x := by
  refine eq_kimuraFixationProb_of_ode η β hθ_cont hdθ_cont (fun y hy ↦ ?_) hθ0 hθ1 hx
  obtain ⟨hd1, hd2, hback⟩ := hθ_ode y hy
  refine ⟨hd1, hd2, ?_⟩
  rw [kimuraBackwardOp_apply, kimuraSelectionDrift_eq_mul, mul_assoc, ← mul_add] at hback
  exact (mul_eq_zero.mp hback).resolve_left (kimuraDiffCoeff_pos hy).ne'

end FixationProbability

/-! ### Measure-valued weak solutions, steady states, CDF integration by parts, and witnesses -/

section WeakSolutions

/-- Measure-valued weak solution on $[0, \infty) \times [0, 1]$ to the Kimura forward equation
$\partial_t f - \partial_{xx}[x(1 - x)f] + \partial_x[M(x)f] = 0$ with zero-flux boundary
condition and initial measure $f_0$. -/
def IsKimuraWeakSolution (M : ℝ → ℝ) (f₀ : Measure ℝ) (f : ℝ → Measure ℝ) : Prop :=
  (IsFiniteMeasure f₀ ∧ f₀ (Icc 0 1)ᶜ = 0) ∧
  (∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (f t) ∧ f t (Icc 0 1)ᶜ = 0) ∧
  (∃ B : ℝ, ∀ᵐ t ∂(Measure.restrict volume (Ici 0)), (f t Set.univ).toReal ≤ B) ∧
  (∀ g : ℝ → ℝ, Continuous g →
    AEStronglyMeasurable (fun t ↦ ∫ x, g x ∂(f t)) (Measure.restrict volume (Ici 0))) ∧
  (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) =
      (∫ t in Ici (0 : ℝ), ∫ x, kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t)) +
        ∫ x, φ (0, x) ∂f₀)

/-- Defining formula for `IsKimuraWeakSolution`. -/
lemma isKimuraWeakSolution_def (M : ℝ → ℝ) (f₀ : Measure ℝ) (f : ℝ → Measure ℝ) :
    IsKimuraWeakSolution M f₀ f =
      ((IsFiniteMeasure f₀ ∧ f₀ (Icc 0 1)ᶜ = 0) ∧
      (∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (f t) ∧ f t (Icc 0 1)ᶜ = 0) ∧
      (∃ B : ℝ, ∀ᵐ t ∂(Measure.restrict volume (Ici 0)), (f t Set.univ).toReal ≤ B) ∧
      (∀ g : ℝ → ℝ, Continuous g →
        AEStronglyMeasurable (fun t ↦ ∫ x, g x ∂(f t)) (Measure.restrict volume (Ici 0))) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        -∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) =
          (∫ t in Ici (0 : ℝ), ∫ x, kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t)) +
            ∫ x, φ (0, x) ∂f₀)) := rfl

/-- Equivalent expanded predicate for `IsKimuraWeakSolution`. -/
@[simp, grind =]
lemma isKimuraWeakSolution_iff (M : ℝ → ℝ) (f₀ : Measure ℝ) (f : ℝ → Measure ℝ) :
    IsKimuraWeakSolution M f₀ f ↔
      (IsFiniteMeasure f₀ ∧ f₀ (Icc 0 1)ᶜ = 0) ∧
      (∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (f t) ∧ f t (Icc 0 1)ᶜ = 0) ∧
      (∃ B : ℝ, ∀ᵐ t ∂(Measure.restrict volume (Ici 0)), (f t Set.univ).toReal ≤ B) ∧
      (∀ g : ℝ → ℝ, Continuous g →
        AEStronglyMeasurable (fun t ↦ ∫ x, g x ∂(f t)) (Measure.restrict volume (Ici 0))) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        -∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) =
          (∫ t in Ici (0 : ℝ), ∫ x, kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t)) +
            ∫ x, φ (0, x) ∂f₀) := Iff.rfl

section WeakSolutionAccessors

variable {M : ℝ → ℝ} {f₀ : Measure ℝ} {f : ℝ → Measure ℝ}

/-- The initial measure of a Kimura weak solution is finite. -/
lemma IsKimuraWeakSolution.isFiniteMeasure_init (h : IsKimuraWeakSolution M f₀ f) :
    IsFiniteMeasure f₀ := h.1.1

/-- The initial measure of a Kimura weak solution is supported on $[0, 1]$. -/
lemma IsKimuraWeakSolution.init_compl_Icc (h : IsKimuraWeakSolution M f₀ f) :
    f₀ (Icc 0 1)ᶜ = 0 := h.1.2

/-- For $t \ge 0$, the measure `f t` of a Kimura weak solution is finite. -/
lemma IsKimuraWeakSolution.isFiniteMeasure_at (h : IsKimuraWeakSolution M f₀ f) {t : ℝ}
    (ht : 0 ≤ t) : IsFiniteMeasure (f t) := (h.2.1 t ht).1

/-- For $t \ge 0$, `f t` is supported on $[0, 1]$. -/
lemma IsKimuraWeakSolution.compl_Icc_at (h : IsKimuraWeakSolution M f₀ f) {t : ℝ}
    (ht : 0 ≤ t) : f t (Icc 0 1)ᶜ = 0 := (h.2.1 t ht).2

/-- Essential $L^\infty([0, \infty))$ total-mass bound for a Kimura weak solution. -/
lemma IsKimuraWeakSolution.exists_bound (h : IsKimuraWeakSolution M f₀ f) :
    ∃ B : ℝ, ∀ᵐ t ∂(Measure.restrict volume (Ici 0)), (f t Set.univ).toReal ≤ B := h.2.2.1

/-- Weak* measurability of `t ↦ ∫ x, g x ∂(f t)` on $[0, \infty)$ for continuous $g$. -/
lemma IsKimuraWeakSolution.aestronglyMeasurable_integral (h : IsKimuraWeakSolution M f₀ f)
    {g : ℝ → ℝ} (hg : Continuous g) :
    AEStronglyMeasurable (fun t ↦ ∫ x, g x ∂(f t)) (Measure.restrict volume (Ici 0)) :=
  h.2.2.2.1 g hg

/-- Weak PDE identity tested against $C_c^\infty(\mathbb{R} \times \mathbb{R})$ functions. -/
lemma IsKimuraWeakSolution.weak_eq (h : IsKimuraWeakSolution M f₀ f) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    -∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) =
      (∫ t in Ici (0 : ℝ), ∫ x, kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂(f t)) +
        ∫ x, φ (0, x) ∂f₀ :=
  h.2.2.2.2 φ hφ hφc

end WeakSolutionAccessors

/-- Probability weak steady state of the Kimura equation on $[0, 1]$: a probability measure $\mu$
supported in $[0, 1]$ satisfying $\int \mathcal{K}^* \varphi\,d\mu = 0$ for every
$\varphi \in C^2(\mathbb{R})$. -/
def IsKimuraWeakSteadyState (M : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  μ (Icc 0 1)ᶜ = 0 ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → ∫ x, kimuraBackwardOp M φ x ∂μ = 0

/-- Defining formula for `IsKimuraWeakSteadyState`. -/
lemma isKimuraWeakSteadyState_def (M : ℝ → ℝ) (μ : Measure ℝ) :
    IsKimuraWeakSteadyState M μ =
      (IsProbabilityMeasure μ ∧
      μ (Icc 0 1)ᶜ = 0 ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → ∫ x, kimuraBackwardOp M φ x ∂μ = 0) := rfl

/-- Equivalent expanded predicate for `IsKimuraWeakSteadyState`. -/
@[simp, grind =]
lemma isKimuraWeakSteadyState_iff (M : ℝ → ℝ) (μ : Measure ℝ) :
    IsKimuraWeakSteadyState M μ ↔
      IsProbabilityMeasure μ ∧
      μ (Icc 0 1)ᶜ = 0 ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → ∫ x, kimuraBackwardOp M φ x ∂μ = 0 := Iff.rfl

section WeakSteadyStateAccessors

variable {M : ℝ → ℝ} {μ : Measure ℝ}

/-- A Kimura weak steady state is a probability measure. -/
lemma IsKimuraWeakSteadyState.isProbabilityMeasure (h : IsKimuraWeakSteadyState M μ) :
    IsProbabilityMeasure μ := h.1

/-- A Kimura weak steady state is supported on $[0, 1]$. -/
lemma IsKimuraWeakSteadyState.compl_Icc (h : IsKimuraWeakSteadyState M μ) :
    μ (Icc 0 1)ᶜ = 0 := h.2.1

/-- Annihilation of `kimuraBackwardOp M φ` under a weak steady state for all $\varphi \in C^2$. -/
lemma IsKimuraWeakSteadyState.integral_kimuraBackwardOp (h : IsKimuraWeakSteadyState M μ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) : ∫ x, kimuraBackwardOp M φ x ∂μ = 0 :=
  h.2.2 φ hφ

end WeakSteadyStateAccessors

private lemma hasCompactSupport_slice_fst {φ : ℝ × ℝ → ℝ} (hφc : HasCompactSupport φ) (x : ℝ) :
    HasCompactSupport (fun s : ℝ ↦ φ (s, x)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hφc.isCompact.image continuous_fst) fun s hs ↦ ?_
  exact ⟨(s, x), subset_tsupport φ hs, rfl⟩

private lemma integral_Ici_deriv_slice_fst {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (x : ℝ) :
    ∫ t in Ici (0 : ℝ), deriv (fun s ↦ φ (s, x)) t = -φ (0, x) := by
  have hψ_c1 : ContDiff ℝ 1 (fun s : ℝ ↦ φ (s, x)) :=
    (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk contDiff_const)
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact (hasCompactSupport_slice_fst hφc x).integral_Ioi_deriv_eq hψ_c1 0

/-- Every `IsKimuraWeakSteadyState` induces a constant-in-time `IsKimuraWeakSolution`. -/
theorem IsKimuraWeakSteadyState.isKimuraWeakSolution {M : ℝ → ℝ} {μ : Measure ℝ}
    (hμ : IsKimuraWeakSteadyState M μ) : IsKimuraWeakSolution M μ (fun _ ↦ μ) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine ⟨⟨inferInstance, hμ.compl_Icc⟩, fun _ _ ↦ ⟨inferInstance, hμ.compl_Icc⟩,
    ⟨1, ae_of_all _ fun _ ↦ by simp⟩, fun _ _ ↦ aestronglyMeasurable_const,
    fun φ hφ hφc ↦ ?_⟩
  have hback : ∀ t : ℝ, ∫ x, kimuraBackwardOp M (fun y ↦ φ (t, y)) x ∂μ = 0 := fun t ↦
    hμ.integral_kimuraBackwardOp
      ((hφ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp (contDiff_const.prodMk contDiff_id))
  simp_rw [hback, integral_zero, zero_add]
  have hdt_eq : ∀ t x : ℝ, deriv (fun s ↦ φ (s, x)) t = fderiv ℝ φ (t, x) (1, 0) :=
    fun t x ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hd : DifferentiableAt ℝ φ (t, x) :=
        ((hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero) (t, x)
      exact (hd.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous).comp
      ((hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_fderiv one_ne_zero)
  have hg_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) := by
    refine HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun p hp ↦ ?_
    by_contra hnot
    have hvan : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hf0 : fderiv ℝ φ p = 0 := by
      rw [hvan.fderiv_eq]
      simp
    exact hp (by simp [hf0])
  have hint : Integrable (Function.uncurry fun t x ↦ deriv (fun s ↦ φ (s, x)) t)
      ((Measure.restrict volume (Ici (0 : ℝ))).prod μ) := by
    have hfun : (Function.uncurry fun t x ↦ deriv (fun s ↦ φ (s, x)) t) =
        fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0) :=
      funext fun ⟨t, x⟩ ↦ hdt_eq t x
    rw [hfun]
    exact hg_cont.integrable_of_hasCompactSupport hg_supp
  rw [MeasureTheory.integral_integral_swap hint]
  simp_rw [integral_Ici_deriv_slice_fst hφ hφc, integral_neg, neg_neg]

/-- $\theta$-moment integration by parts on $[0, 1]$: for any probability measure $\mu$ supported
in $[0, 1]$ and any $\theta \in C^1(\mathbb{R})$ with $\theta(1) = 1$,
$$\int \theta(x)\,d\mu(x) = 1 - \int_0^1 \theta'(x)\,F_\mu(x)\,dx,$$
where $F_\mu(x) = \mu((-\infty, x])$ is the right-continuous cumulative distribution function of
$\mu$ (no boundary condition at $0$ is needed because $F_\mu(x)$ already incorporates $\mu(\{0\})$
for all $x \in (0, 1]$). -/
theorem integral_theta_eq_one_sub_integral_deriv_mul_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc 0 1)ᶜ = 0) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (hθ1 : θ 1 = 1) :
    ∫ x, θ x ∂μ = 1 - ∫ x in (0 : ℝ)..1, deriv θ x * ProbabilityTheory.cdf μ x := by
  let ν : Measure ℝ := Measure.restrict volume (Ioc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let K : ℝ → ℝ → ℝ := fun y x ↦ if y ≤ x ∧ x ∈ Ioc (0 : ℝ) 1 then deriv θ x else 0
  have hK_meas : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ∈ Ioc (0 : ℝ) 1} :=
      (measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_Ioc.preimage measurable_snd)
    have hfun : Function.uncurry K =
        Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ∈ Ioc (0 : ℝ) 1} (fun p ↦ deriv θ p.2) := by
      ext ⟨y, x⟩
      simp [K, Set.indicator_apply]
    rw [hfun]
    exact ((hθ.continuous_deriv le_rfl).comp continuous_snd).measurable.indicator hset
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθ.continuous_deriv le_rfl).continuousOn
  have hK_int : Integrable (Function.uncurry K) (μ.prod ν) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable (max C 0) (ae_of_all _ fun ⟨y, x⟩ ↦ ?_)
    dsimp only [Function.uncurry, K]
    split_ifs with h
    · exact (hC x (Ioc_subset_Icc_self h.2)).trans (le_max_left _ _)
    · simp
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have h_ae_mem : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff, compl_def] at *; exact hμ
  have hL : ∫ y, (∫ x, K y x ∂ν) ∂μ = 1 - ∫ y, θ y ∂μ := by
    have hinner : ∀ y ∈ Icc (0 : ℝ) 1, ∫ x, K y x ∂ν = 1 - θ y := fun y hy ↦ by
      have hset_ae : Set.indicator (Ioc y 1) (deriv θ) =ᵐ[volume] K y := by
        filter_upwards [Measure.ae_ne volume y] with x hxy
        dsimp only [K]
        by_cases hx1 : x ∈ Ioc y 1
        · have hx01 : x ∈ Ioc (0 : ℝ) 1 := ⟨hy.1.trans_lt hx1.1, hx1.2⟩
          rw [Set.indicator_of_mem hx1, ite_eq_left ⟨hx1.1.le, hx01⟩]
        · have hnot : ¬ (y ≤ x ∧ x ∈ Ioc (0 : ℝ) 1) := by
            rintro ⟨hyx, _, hx1'⟩
            exact hx1 ⟨lt_of_le_of_ne hyx hxy.symm, hx1'⟩
          rw [Set.indicator_of_notMem hx1, ite_eq_right hnot]
      calc ∫ x, K y x ∂ν
          = ∫ x in Ioc (0 : ℝ) 1, K y x := rfl
        _ = ∫ x, K y x := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
            dsimp only [K]; rw [ite_eq_right fun h ↦ hx h.2]
        _ = ∫ x, Set.indicator (Ioc y 1) (deriv θ) x := integral_congr_ae hset_ae.symm
        _ = ∫ x in Ioc y 1, deriv θ x := integral_indicator measurableSet_Ioc
        _ = ∫ x in y..1, deriv θ x := (intervalIntegral.integral_of_le hy.2).symm
        _ = θ 1 - θ y := intervalIntegral.integral_deriv_eq_sub
            (fun z _ ↦ (hθ.differentiable one_ne_zero z).hasDerivAt.differentiableAt)
            ((hθ.continuous_deriv le_rfl).intervalIntegrable y 1)
        _ = 1 - θ y := by rw [hθ1]
    have hθ_int : Integrable θ μ := by
      obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ.continuous.continuousOn
      refine Integrable.of_bound hθ.continuous.aestronglyMeasurable Mθ ?_
      filter_upwards [h_ae_mem] with y hy using hMθ y hy
    calc ∫ y, (∫ x, K y x ∂ν) ∂μ
        = ∫ y, (1 - θ y) ∂μ := integral_congr_ae (h_ae_mem.mono hinner)
      _ = ∫ _ : ℝ, (1 : ℝ) ∂μ - ∫ y, θ y ∂μ :=
          integral_sub (integrable_const (1 : ℝ)) hθ_int
      _ = 1 - ∫ y, θ y ∂μ := by simp
  have hR : ∫ x, (∫ y, K y x ∂μ) ∂ν = ∫ x in (0 : ℝ)..1, deriv θ x * ProbabilityTheory.cdf μ x := by
    have hinner : ∀ x ∈ Ioc (0 : ℝ) 1,
        ∫ y, K y x ∂μ = deriv θ x * ProbabilityTheory.cdf μ x := fun x hx ↦ by
      have hK_eq : (fun y ↦ K y x) = Set.indicator (Iic x) (fun _ ↦ deriv θ x) := funext fun y ↦ by
        simp [K, hx.1, hx.2, Set.indicator_apply]
      rw [hK_eq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
        ← ProbabilityTheory.cdf_eq_real, mul_comm]
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc hinner
  linarith [hswap, hL, hR]

/-- Expectation integration by parts on $[0, 1]$: for any probability measure $\mu$ supported in
$[0, 1]$, $\int x\,d\mu(x) = 1 - \int_0^1 F_\mu(x)\,dx$. -/
theorem integral_eq_one_sub_integral_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc 0 1)ᶜ = 0) :
    ∫ x, x ∂μ = 1 - ∫ x in (0 : ℝ)..1, ProbabilityTheory.cdf μ x := by
  have hid := integral_theta_eq_one_sub_integral_deriv_mul_cdf hμ (θ := id) contDiff_id rfl
  simpa using hid

/-- Boundary-Dirac weak solution witness for the Kimura selection equation: for any
$\eta, \beta \in \mathbb{R}$ and weights $a, b \ge 0$, the stationary boundary measure
$f_0 = a\,\delta_0 + b\,\delta_1$ defines a global weak solution $f(t) \equiv f_0$ satisfying
total mass conservation and $\theta$-moment conservation (with constant $\theta$-moment equal to
$b$). -/
theorem isKimuraWeakSolution_boundaryDirac (η β a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let f₀ : Measure ℝ := ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1
    let f : ℝ → Measure ℝ := fun _ ↦ f₀
    IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f ∧
      (∀ t : ℝ, f t Set.univ = f₀ Set.univ) ∧
      (∀ t : ℝ, ∫ x, kimuraFixationProb η β x ∂(f t) =
        ∫ x, kimuraFixationProb η β x ∂f₀) ∧
      f₀ Set.univ = ENNReal.ofReal (a + b) ∧
      ∫ x, kimuraFixationProb η β x ∂f₀ = b := by
  intro f₀ f
  have hfin0 : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (0 : ℝ)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac (1 : ℝ)) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hfin : IsFiniteMeasure f₀ := by
    dsimp only [f₀]
    infer_instance
  have hsupp : f₀ (Icc 0 1)ᶜ = 0 := by
    have h0 : (0 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ := by simp
    have h1 : (1 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ := by simp
    simp [f₀, Measure.dirac_apply' _ measurableSet_Icc.compl, h0, h1]
  have hmass : f₀ Set.univ = ENNReal.ofReal (a + b) := by
    simp [f₀, ENNReal.ofReal_add ha hb]
  have hint_fn : ∀ g : ℝ → ℝ, ∫ x, g x ∂f₀ = a * g 0 + b * g 1 := fun g ↦ by
    have hi0 : Integrable g (ENNReal.ofReal a • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi1 : Integrable g (ENNReal.ofReal b • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [show f₀ = ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1 from rfl,
      integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
      smul_eq_mul, smul_eq_mul]
  have hmom : ∫ x, kimuraFixationProb η β x ∂f₀ = b := by
    rw [hint_fn, kimuraFixationProb_zero, kimuraFixationProb_one]
    ring
  have hweak : IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f := by
    refine ⟨⟨hfin, hsupp⟩, fun _ _ ↦ ⟨hfin, hsupp⟩,
      ⟨a + b, ae_of_all _ fun _ ↦ by
        simp [f, hmass, ENNReal.toReal_ofReal (add_nonneg ha hb)]⟩,
      fun g _ ↦ by dsimp only [f]; exact aestronglyMeasurable_const, fun φ hφ hφc ↦ ?_⟩
    have hback_zero : ∀ t : ℝ,
        ∫ x, kimuraBackwardOp (kimuraSelectionDrift η β) (fun y ↦ φ (t, y)) x ∂(f t) = 0 :=
      fun t ↦ by
        dsimp only [f]
        rw [hint_fn]
        simp [kimuraBackwardOp_apply]
    simp_rw [hback_zero, integral_zero, zero_add]
    have hslice_eq : ∀ t : ℝ, ∫ x, deriv (fun s ↦ φ (s, x)) t ∂(f t) =
        a * deriv (fun s ↦ φ (s, 0)) t + b * deriv (fun s ↦ φ (s, 1)) t := fun t ↦ by
      dsimp only [f]
      exact hint_fn (fun x ↦ deriv (fun s ↦ φ (s, x)) t)
    simp_rw [hslice_eq]
    have hψ_int : ∀ x : ℝ, IntegrableOn (fun t ↦ deriv (fun s ↦ φ (s, x)) t) (Ici (0 : ℝ)) :=
      fun x ↦ by
        have hψ_c1 : ContDiff ℝ 1 (fun s : ℝ ↦ φ (s, x)) :=
          (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp (contDiff_id.prodMk contDiff_const)
        exact ((hψ_c1.continuous_deriv le_rfl).integrable_of_hasCompactSupport
          (hasCompactSupport_slice_fst hφc x).deriv).integrableOn
    rw [integral_add ((hψ_int 0).const_mul a) ((hψ_int 1).const_mul b),
      integral_const_mul, integral_const_mul,
      integral_Ici_deriv_slice_fst hφ hφc 0, integral_Ici_deriv_slice_fst hφ hφc 1,
      hint_fn (fun x ↦ φ (0, x))]
    ring
  exact ⟨hweak, fun _ ↦ rfl, fun _ ↦ rfl, hmass, hmom⟩

/-- Convex combinations of boundary Dirac masses are weak steady states for pure drift ($M = 0$). -/
theorem isKimuraWeakSteadyState_pureDrift_convex {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsKimuraWeakSteadyState (fun _ ↦ 0)
      (ENNReal.ofReal c • Measure.dirac 0 + ENNReal.ofReal (1 - c) • Measure.dirac 1) := by
  let μ : Measure ℝ := ENNReal.ofReal c • Measure.dirac 0 + ENNReal.ofReal (1 - c) • Measure.dirac 1
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp [μ, ← ENNReal.ofReal_add hc.1 h1c]⟩
  have hsupp : μ (Icc 0 1)ᶜ = 0 := by
    have h0 : (0 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ := by simp
    have h1 : (1 : ℝ) ∉ (Icc (0 : ℝ) 1)ᶜ := by simp
    simp [μ, Measure.dirac_apply' _ measurableSet_Icc.compl, h0, h1]
  refine ⟨hprob, hsupp, fun φ _ ↦ ?_⟩
  have hi0 : Integrable (kimuraBackwardOp (fun _ ↦ 0) φ) (ENNReal.ofReal c • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable (kimuraBackwardOp (fun _ ↦ 0) φ)
      (ENNReal.ofReal (1 - c) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [kimuraBackwardOp_apply]

/-- Sharpness counterexample: the interior Dirac mass $\delta_{1/2}$ is NOT a pure-drift
weak steady state (tested against $\varphi(x) = x^2$). -/
theorem not_isKimuraWeakSteadyState_pureDrift_dirac_mid :
    ¬ IsKimuraWeakSteadyState (fun _ ↦ 0) (Measure.dirac (1 / 2 : ℝ)) := by
  intro h
  have hφ : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have h0 := h.integral_kimuraBackwardOp hφ
  rw [integral_dirac] at h0
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := funext fun x ↦ by
    simp
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) (1 / 2 : ℝ) = 2 := by
    rw [hd1]
    simp
  rw [kimuraBackwardOp_apply, hd2, kimuraDiffCoeff_apply] at h0
  norm_num at h0

end WeakSolutions

end TauCeti.PDE
