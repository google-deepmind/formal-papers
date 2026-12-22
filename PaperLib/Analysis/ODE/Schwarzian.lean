module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Dynamics.Interval.Schwarzian
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Schwarzian Differential Equations, Hill Oscillators, and Liouville Normal Form

This module develops the classical ordinary differential equation theory of the Schwarzian
derivative along curves $g : \mathbb{K} \to A$ valued in a nontrivially normed
$\mathbb{K}$-algebra field $A$ (simultaneously covering real curves $\mathbb{R} \to \mathbb{R}$,
complex curves $\mathbb{R} \to \mathbb{C}$, and holomorphic maps $\mathbb{C} \to \mathbb{C}$),
following Hille, *Ordinary Differential Equations in the Complex Domain*, Chapter 10:

- `ODE.curveSchwarzian`: the Schwarzian derivative
  $\{g, x\} = g'''(x)/g'(x) - \frac{3}{2}(g''(x)/g'(x))^2$ along curves $g : \mathbb{K} \to A$,
  coinciding with `Dynamics.schwarzian` when $A = \mathbb{K}$ and with `TauCeti.schwarzian` on
  $\mathbb{C} \to \mathbb{C}$, together with its pre-Schwarzian representation
  $(g''/g')' - \frac{1}{2}(g''/g')^2$.
- Möbius vanishing, post-composition Möbius invariance, cocycle chain rules, Möbius
  pre-composition covariance, and the half-angle tangent identity
  $\{\tan((w + C)/2), w\} = \frac{1}{2}$.
- Hille's Schwarz–Hill correspondence between second-order Hill equations $G'' + K G = 0$ and
  Schwarz's third-order equation $\{g, x\} = 2 K$: Wronskian constancy, quotient theorem
  $\{G_1 / G_2, x\} = 2 K(x)$, and converse reconstruction $G = (C_1 g + C_2) / s$ with $s^2 = g'$
  and constant Wronskian $-1$.
- Liouville's normal-form transformation reducing $(p f')' + q f = 0$ via $p = s^2$ to the
  variable-frequency oscillator $(f s)'' + \kappa^2 (f s) = 0$ with invariant
  $\kappa^2 = q/p - (p'/(2p))^2 - (p'/(2p))'$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `ODE.curveSchwarzian`, `ODE.curveSchwarzian_def`, `ODE.curveSchwarzian_self_eq`,
  `ODE.curveSchwarzian_complex_eq`, `ODE.curveSchwarzian_eq_preSchwarzian`
- `ODE.curveSchwarzian_moebius_curve`, `ODE.curveSchwarzian_moebius_postcomp`,
  `ODE.curveSchwarzian_comp_analytic`, `ODE.curveSchwarzian_comp_moebius_complex`,
  `ODE.schwarzian_tan_half_complex`, `ODE.schwarzian_tan_half_real`
- `ODE.hasDerivAt_wronskian_of_hill`, `ODE.curveSchwarzian_div_of_hill`,
  `ODE.hill_inv_sqrt_of_curveSchwarzian`, `ODE.hill_div_sqrt_of_curveSchwarzian`,
  `ODE.hill_linear_comb_of_curveSchwarzian`, `ODE.wronskian_hill_basis_of_curveSchwarzian`
- `ODE.liouvilleInvariant`, `ODE.liouville_normal_form_identity`

## References

* Nektarios Vlahakis, *The Schwarzian Approach in Sturm-Liouville Problems*, arXiv:2405.12549
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology Set

namespace ODE

section CurveSchwarzian

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A : Type*} [NontriviallyNormedField A] [NormedAlgebra 𝕜 A]

/-- The Schwarzian derivative $\{g, x\} = g'''(x)/g'(x) - \frac{3}{2}(g''(x)/g'(x))^2$ of a curve
$g : \mathbb{K} \to A$ valued in a nontrivially normed $\mathbb{K}$-algebra field $A$, vanishing
at critical points $g'(x) = 0$ by field division totalization. -/
def curveSchwarzian (g : 𝕜 → A) (x : 𝕜) : A :=
  iteratedDeriv 3 g x / deriv g x - (3 / 2 : A) * (iteratedDeriv 2 g x / deriv g x) ^ 2

/-- Defining formula for `ODE.curveSchwarzian`. -/
theorem curveSchwarzian_def (g : 𝕜 → A) (x : 𝕜) :
    curveSchwarzian g x =
      iteratedDeriv 3 g x / deriv g x - (3 / 2 : A) * (iteratedDeriv 2 g x / deriv g x) ^ 2 := by
  rfl

/-- Representation of `ODE.curveSchwarzian` directly in terms of nested `deriv`. -/
theorem curveSchwarzian_eq_deriv (g : 𝕜 → A) (x : 𝕜) :
    curveSchwarzian g x =
      deriv (deriv (deriv g)) x / deriv g x -
        (3 / 2 : A) * (deriv (deriv g) x / deriv g x) ^ 2 := by
  simp [curveSchwarzian_def, iteratedDeriv_succ]

/-- At a critical point $g'(x) = 0$, the totalized curve Schwarzian vanishes. -/
theorem curveSchwarzian_of_deriv_eq_zero {g : 𝕜 → A} {x : 𝕜} (h : deriv g x = 0) :
    curveSchwarzian g x = 0 := by
  simp [curveSchwarzian_def, h]

/-- The curve Schwarzian at $x$ depends only on the germ of $g$ in `𝓝 x`. -/
theorem curveSchwarzian_congr_nhds {f g : 𝕜 → A} {x : 𝕜} (h : f =ᶠ[𝓝 x] g) :
    curveSchwarzian f x = curveSchwarzian g x := by
  rw [curveSchwarzian_def, curveSchwarzian_def, h.deriv_eq, h.iteratedDeriv_eq 2,
    h.iteratedDeriv_eq 3]

/-- Over a characteristic-zero target field $A$, `ODE.curveSchwarzian` equals the common-denominator
quotient $(2 g'''(x) g'(x) - 3 g''(x)^2) / (2 g'(x)^2)$. -/
theorem curveSchwarzian_eq_common_denom [CharZero A] (g : 𝕜 → A) (x : 𝕜) :
    curveSchwarzian g x =
      (2 * iteratedDeriv 3 g x * deriv g x - 3 * iteratedDeriv 2 g x ^ 2) /
        (2 * deriv g x ^ 2) := by
  rw [curveSchwarzian_def]
  by_cases h : deriv g x = 0
  · simp [h]
  · field_simp

/-- When $A = \mathbb{K}$, `ODE.curveSchwarzian` coincides with `Dynamics.schwarzian`. -/
@[simp]
theorem curveSchwarzian_self_eq (f : 𝕜 → 𝕜) (x : 𝕜) :
    curveSchwarzian f x = Dynamics.schwarzian f x := by
  rw [curveSchwarzian_def, Dynamics.schwarzian_def]

/-- On $\mathbb{C} \to \mathbb{C}$, `ODE.curveSchwarzian` coincides with `TauCeti.schwarzian`. -/
theorem curveSchwarzian_complex_eq (f : ℂ → ℂ) (z : ℂ) :
    curveSchwarzian f z = TauCeti.schwarzian f z := by
  simp

/-- Pre-Schwarzian representation: if $g'$ and $g''$ are differentiable at $x$ and $g'(x) \ne 0$,
then $\{g, x\} = (g'' / g')'(x) - \frac{1}{2} (g''(x) / g'(x))^2$. -/
theorem curveSchwarzian_eq_preSchwarzian [CharZero A] {g : 𝕜 → A} {x : 𝕜}
    (hd1 : DifferentiableAt 𝕜 (deriv g) x) (hd2 : DifferentiableAt 𝕜 (deriv (deriv g)) x)
    (hg' : deriv g x ≠ 0) :
    curveSchwarzian g x =
      deriv (fun y ↦ deriv (deriv g) y / deriv g y) x -
        (1 / 2 : A) * (deriv (deriv g) x / deriv g x) ^ 2 := by
  have hdiv := hd2.hasDerivAt.fun_div hd1.hasDerivAt hg'
  rw [curveSchwarzian_eq_deriv, hdiv.deriv]
  field_simp
  ring

end CurveSchwarzian

section MoebiusAndCocycle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A : Type*} [NontriviallyNormedField A] [NormedAlgebra 𝕜 A]

private theorem hasDerivAt_algebraMap (x : 𝕜) :
    HasDerivAt (algebraMap 𝕜 A) 1 x := by
  have h : algebraMap 𝕜 A = fun y : 𝕜 ↦ y • (1 : A) := by
    ext y; exact Algebra.algebraMap_eq_smul_one y
  rw [h]
  simpa using (hasDerivAt_id x).smul_const (1 : A)

private theorem hasDerivAt_moebius_curve {a b c d : A} {x : 𝕜}
    (hden : c * algebraMap 𝕜 A x + d ≠ 0) :
    HasDerivAt (fun y : 𝕜 ↦ (a * algebraMap 𝕜 A y + b) / (c * algebraMap 𝕜 A y + d))
      ((a * d - b * c) / (c * algebraMap 𝕜 A x + d) ^ 2) x := by
  have hnum : HasDerivAt (fun y : 𝕜 ↦ a * algebraMap 𝕜 A y + b) a x := by
    simpa using ((hasDerivAt_algebraMap (A := A) x).const_mul a).add_const b
  have hden' : HasDerivAt (fun y : 𝕜 ↦ c * algebraMap 𝕜 A y + d) c x := by
    simpa using ((hasDerivAt_algebraMap (A := A) x).const_mul c).add_const d
  convert hnum.fun_div hden' hden using 1
  field_simp
  ring

/-- The curve Schwarzian of a rational Möbius curve $y \mapsto (a y + b)/(c y + d)$ vanishes at
every regular point $c x + d \ne 0$. -/
theorem curveSchwarzian_moebius_curve (a b c d : A) {x : 𝕜}
    (hden : c * algebraMap 𝕜 A x + d ≠ 0) :
    curveSchwarzian (fun y : 𝕜 ↦ (a * algebraMap 𝕜 A y + b) / (c * algebraMap 𝕜 A y + d)) x =
      0 := by
  set M : 𝕜 → A := fun y ↦ (a * algebraMap 𝕜 A y + b) / (c * algebraMap 𝕜 A y + d)
  have hcont : ContinuousAt (fun y : 𝕜 ↦ c * algebraMap 𝕜 A y + d) x := by
    have halg : Continuous (algebraMap 𝕜 A) := by
      have h : algebraMap 𝕜 A = fun y : 𝕜 ↦ y • (1 : A) := by
        ext y; exact Algebra.algebraMap_eq_smul_one y
      rw [h]; exact continuous_id.smul continuous_const
    exact (continuous_const.mul halg).continuousAt.add continuousAt_const
  have hopen : ∀ᶠ y in 𝓝 x, c * algebraMap 𝕜 A y + d ≠ 0 := hcont.eventually_ne hden
  have hd1_ev : deriv M =ᶠ[𝓝 x] fun y ↦ (a * d - b * c) / (c * algebraMap 𝕜 A y + d) ^ 2 :=
    hopen.mono fun y hy ↦ (hasDerivAt_moebius_curve hy).deriv
  by_cases hdet : a * d - b * c = 0
  · refine curveSchwarzian_of_deriv_eq_zero ?_
    rw [hd1_ev.eq_of_nhds, hdet, zero_div]
  · have hd2_ev : deriv (deriv M) =ᶠ[𝓝 x]
        fun y ↦ -2 * c * (a * d - b * c) / (c * algebraMap 𝕜 A y + d) ^ 3 := by
      refine hd1_ev.deriv.trans (hopen.mono fun y hy ↦ ?_)
      have hlin : HasDerivAt (fun z : 𝕜 ↦ c * algebraMap 𝕜 A z + d) c y := by
        simpa using ((hasDerivAt_algebraMap (A := A) y).const_mul c).add_const d
      have hdiv := (hasDerivAt_const y (a * d - b * c)).fun_div
        (HasDerivAt.fun_pow hlin 2) (pow_ne_zero 2 hy)
      rw [hdiv.deriv]
      push_cast
      field_simp
      ring
    have hd3 : deriv (deriv (deriv M)) x =
        6 * c ^ 2 * (a * d - b * c) / (c * algebraMap 𝕜 A x + d) ^ 4 := by
      rw [hd2_ev.deriv_eq]
      have hlin : HasDerivAt (fun z : 𝕜 ↦ c * algebraMap 𝕜 A z + d) c x := by
        simpa using ((hasDerivAt_algebraMap (A := A) x).const_mul c).add_const d
      have hdiv := (hasDerivAt_const x (-2 * c * (a * d - b * c))).fun_div
        (HasDerivAt.fun_pow hlin 3) (pow_ne_zero 3 hden)
      rw [hdiv.deriv]
      push_cast
      field_simp
      ring
    rw [curveSchwarzian_eq_deriv, hd1_ev.eq_of_nhds, hd2_ev.eq_of_nhds, hd3]
    field_simp
    ring

/-- **Möbius post-composition invariance**: for a curve $g : \mathbb{K} \to A$ with $g$ and $g'$
differentiable near $x$, $g''$ differentiable at $x$, and constants $a, b, c, d \in A$ with
$a d - b c \ne 0$ and $c g(x) + d \ne 0$, $\{ (a g + b)/(c g + d), x \} = \{g, x\}$. -/
theorem curveSchwarzian_moebius_postcomp [CharZero A] {a b c d : A} {g : 𝕜 → A} {x : 𝕜}
    (hdet : a * d - b * c ≠ 0) (hden : c * g x + d ≠ 0)
    (hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (hdg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (deriv g) y)
    (hddg : DifferentiableAt 𝕜 (deriv (deriv g)) x) :
    curveSchwarzian (fun y ↦ (a * g y + b) / (c * g y + d)) x = curveSchwarzian g x := by
  set M : 𝕜 → A := fun y ↦ (a * g y + b) / (c * g y + d)
  have hg_x : DifferentiableAt 𝕜 g x := hg_ev.self_of_nhds
  have hdg_x : DifferentiableAt 𝕜 (deriv g) x := hdg_ev.self_of_nhds
  by_cases hg' : deriv g x = 0
  · have hM' : deriv M x = 0 := by
      have hnum : HasDerivAt (fun y ↦ a * g y + b) (a * deriv g x) x :=
        (hg_x.hasDerivAt.const_mul a).add_const b
      have hden' : HasDerivAt (fun y ↦ c * g y + d) (c * deriv g x) x :=
        (hg_x.hasDerivAt.const_mul c).add_const d
      rw [(hnum.fun_div hden' hden).deriv, hg']
      simp
    rw [curveSchwarzian_of_deriv_eq_zero hM', curveSchwarzian_of_deriv_eq_zero hg']
  · have hden_ev : ∀ᶠ y in 𝓝 x, c * g y + d ≠ 0 :=
      ((hg_x.continuousAt.const_mul c).add continuousAt_const).eventually_ne hden
    have hd1_ev : deriv M =ᶠ[𝓝 x] fun y ↦ (a * d - b * c) * deriv g y / (c * g y + d) ^ 2 := by
      filter_upwards [hg_ev, hden_ev] with y hgy hdeny
      have hnum : HasDerivAt (fun z ↦ a * g z + b) (a * deriv g y) y :=
        (hgy.hasDerivAt.const_mul a).add_const b
      have hden' : HasDerivAt (fun z ↦ c * g z + d) (c * deriv g y) y :=
        (hgy.hasDerivAt.const_mul c).add_const d
      rw [(hnum.fun_div hden' hdeny).deriv]
      field_simp
      ring
    have hd2_ev : deriv (deriv M) =ᶠ[𝓝 x] fun y ↦
        (a * d - b * c) *
          (deriv (deriv g) y * (c * g y + d) - 2 * c * deriv g y ^ 2) /
          (c * g y + d) ^ 3 := by
      refine hd1_ev.deriv.trans ?_
      filter_upwards [hg_ev, hdg_ev, hden_ev] with y hgy hdgy hdeny
      have h1 : HasDerivAt (fun z ↦ (a * d - b * c) * deriv g z)
          ((a * d - b * c) * deriv (deriv g) y) y := hdgy.hasDerivAt.const_mul (a * d - b * c)
      have h2 : HasDerivAt (fun z ↦ c * g z + d) (c * deriv g y) y :=
        (hgy.hasDerivAt.const_mul c).add_const d
      rw [(h1.fun_div (HasDerivAt.fun_pow h2 2) (pow_ne_zero 2 hdeny)).deriv]
      push_cast
      field_simp
    have hM'_ne : deriv M x ≠ 0 := by
      rw [hd1_ev.eq_of_nhds]
      exact div_ne_zero (mul_ne_zero hdet hg') (pow_ne_zero 2 hden)
    have hquot_ev : (fun y ↦ deriv (deriv M) y / deriv M y) =ᶠ[𝓝 x]
        fun y ↦ deriv (deriv g) y / deriv g y - 2 * c * deriv g y / (c * g y + d) := by
      have hg'_ev : ∀ᶠ y in 𝓝 x, deriv g y ≠ 0 := hdg_x.continuousAt.eventually_ne hg'
      filter_upwards [hd1_ev, hd2_ev, hden_ev, hg'_ev] with y h1 h2 hdeny hg'y
      rw [h1, h2]
      field_simp
    have hdM1 : DifferentiableAt 𝕜 (deriv M) x := by
      have h1 : DifferentiableAt 𝕜 (fun y ↦ (a * d - b * c) * deriv g y / (c * g y + d) ^ 2) x :=
        (hdg_x.const_mul _).fun_div
          (((hg_x.const_mul c).add_const d).fun_pow 2) (pow_ne_zero 2 hden)
      exact h1.congr_of_eventuallyEq hd1_ev
    have hdM2 : DifferentiableAt 𝕜 (deriv (deriv M)) x := by
      have hnum : DifferentiableAt 𝕜
          (fun y ↦ (a * d - b * c) * (deriv (deriv g) y * (c * g y + d) - 2 * c * deriv g y ^ 2))
          x :=
        ((hddg.fun_mul ((hg_x.const_mul c).add_const d)).fun_sub
          ((hdg_x.fun_pow 2).const_mul (2 * c))).const_mul (a * d - b * c)
      have h2 : DifferentiableAt 𝕜
          (fun y ↦ (a * d - b * c) *
            (deriv (deriv g) y * (c * g y + d) - 2 * c * deriv g y ^ 2) / (c * g y + d) ^ 3) x :=
        hnum.fun_div (((hg_x.const_mul c).add_const d).fun_pow 3) (pow_ne_zero 3 hden)
      exact h2.congr_of_eventuallyEq hd2_ev
    rw [curveSchwarzian_eq_preSchwarzian hdM1 hdM2 hM'_ne,
      curveSchwarzian_eq_preSchwarzian hdg_x hddg hg', hquot_ev.deriv_eq, hquot_ev.eq_of_nhds]
    have hq1 := (hddg.fun_div hdg_x hg').hasDerivAt
    have hq2 := (hdg_x.hasDerivAt.const_mul (2 * c)).fun_div
      ((hg_x.hasDerivAt.const_mul c).add_const d) hden
    rw [(hq1.fun_sub hq2).deriv]
    field_simp
    ring

/-- **Cocycle chain rule for composing an analytic map $F : A \to A$ with a curve
$g : \mathbb{K} \to A$**: if $A$ is complete, $F : A \to A$ is analytic at $g(x)$ with
$F'(g(x)) \ne 0$, and $g, g'$ are differentiable near $x$ with $g''$ differentiable at $x$, then
$\{F \circ g, x\} = S(F)(g(x)) \cdot (g'(x))^2 + \{g, x\}$. -/
theorem curveSchwarzian_comp_analytic [CompleteSpace A] [CharZero A]
    {F : A → A} {g : 𝕜 → A} {x : 𝕜}
    (hF : AnalyticAt A F (g x)) (hF' : deriv F (g x) ≠ 0)
    (hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (hdg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (deriv g) y)
    (hddg : DifferentiableAt 𝕜 (deriv (deriv g)) x) :
    curveSchwarzian (F ∘ g) x =
      Dynamics.schwarzian F (g x) * deriv g x ^ 2 + curveSchwarzian g x := by
  have hg_x : DifferentiableAt 𝕜 g x := hg_ev.self_of_nhds
  have hdg_x : DifferentiableAt 𝕜 (deriv g) x := hdg_ev.self_of_nhds
  have hdF : AnalyticAt A (deriv F) (g x) := hF.deriv
  have hddF : AnalyticAt A (deriv (deriv F)) (g x) := hdF.deriv
  by_cases hg' : deriv g x = 0
  · have hcomp' : deriv (F ∘ g) x = 0 := by
      have hc := HasDerivAt.scomp x hF.differentiableAt.hasDerivAt hg_x.hasDerivAt
      rw [hc.deriv, hg', zero_smul]
    rw [curveSchwarzian_of_deriv_eq_zero hcomp', curveSchwarzian_of_deriv_eq_zero hg', hg']
    ring
  · have hF_ev : ∀ᶠ y in 𝓝 x, AnalyticAt A F (g y) :=
      hg_x.continuousAt.eventually hF.eventually_analyticAt
    have hdF_ev : ∀ᶠ y in 𝓝 x, AnalyticAt A (deriv F) (g y) :=
      hg_x.continuousAt.eventually hdF.eventually_analyticAt
    have hd1_ev : deriv (F ∘ g) =ᶠ[𝓝 x] fun y ↦ deriv F (g y) * deriv g y := by
      filter_upwards [hg_ev, hF_ev] with y hgy hFy
      have hc := HasDerivAt.scomp y hFy.differentiableAt.hasDerivAt hgy.hasDerivAt
      rw [hc.deriv, smul_eq_mul, mul_comm]
    have hd2_ev : deriv (deriv (F ∘ g)) =ᶠ[𝓝 x] fun y ↦
        deriv (deriv F) (g y) * deriv g y ^ 2 + deriv F (g y) * deriv (deriv g) y := by
      refine hd1_ev.deriv.trans ?_
      filter_upwards [hg_ev, hdg_ev, hdF_ev] with y hgy hdgy hdFy
      have h1 := HasDerivAt.scomp y hdFy.differentiableAt.hasDerivAt hgy.hasDerivAt
      have hprod := h1.fun_mul hdgy.hasDerivAt
      change deriv (fun z ↦ deriv F (g z) * deriv g z) y = _
      change HasDerivAt (fun z ↦ deriv F (g z) * deriv g z) _ y at hprod
      rw [hprod.deriv, smul_eq_mul, Function.comp_apply]
      ring
    have hd3 : deriv (deriv (deriv (F ∘ g))) x =
        deriv (deriv (deriv F)) (g x) * deriv g x ^ 3 +
          3 * deriv (deriv F) (g x) * deriv g x * deriv (deriv g) x +
          deriv F (g x) * deriv (deriv (deriv g)) x := by
      rw [hd2_ev.deriv_eq]
      have h1 := HasDerivAt.scomp x hddF.differentiableAt.hasDerivAt hg_x.hasDerivAt
      have h2 := HasDerivAt.fun_pow hdg_x.hasDerivAt 2
      have h3 := HasDerivAt.scomp x hdF.differentiableAt.hasDerivAt hg_x.hasDerivAt
      have h4 := hddg.hasDerivAt
      have hsum := (h1.fun_mul h2).fun_add (h3.fun_mul h4)
      change HasDerivAt
        (fun y ↦ deriv (deriv F) (g y) * deriv g y ^ 2 + deriv F (g y) * deriv (deriv g) y) _ x
        at hsum
      rw [hsum.deriv, smul_eq_mul, smul_eq_mul, Function.comp_apply, Function.comp_apply]
      push_cast
      ring
    rw [← curveSchwarzian_self_eq, curveSchwarzian_eq_deriv, curveSchwarzian_eq_deriv,
      curveSchwarzian_eq_deriv, hd1_ev.eq_of_nhds, hd2_ev.eq_of_nhds, hd3]
    field_simp
    ring

/-- **Pre-composition with a Möbius transformation**: for $g : \mathbb{C} \to \mathbb{C}$ analytic
at $\varphi(z) = (a z + b) / (c z + d)$ ($c z + d \ne 0$, $g'(\varphi(z)) \ne 0$),
$\{g \circ \varphi, z\} = \{g, \varphi(z)\} \cdot (a d - b c)^2 / (c z + d)^4$. -/
theorem curveSchwarzian_comp_moebius_complex (a b c d : ℂ) {z : ℂ} {g : ℂ → ℂ}
    (hden : c * z + d ≠ 0)
    (hg : AnalyticAt ℂ g ((a * z + b) / (c * z + d)))
    (hg' : deriv g ((a * z + b) / (c * z + d)) ≠ 0) :
    TauCeti.schwarzian (fun w ↦ g ((a * w + b) / (c * w + d))) z =
      TauCeti.schwarzian g ((a * z + b) / (c * z + d)) *
        (a * d - b * c) ^ 2 / (c * z + d) ^ 4 := by
  set φ : ℂ → ℂ := fun w ↦ (a * w + b) / (c * w + d)
  have hφ_an : AnalyticAt ℂ φ z :=
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const).fun_div
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hden
  have hφ_deriv : deriv φ z = (a * d - b * c) / (c * z + d) ^ 2 :=
    (hasDerivAt_moebius_curve (𝕜 := ℂ) (A := ℂ) hden).deriv
  have hφ_sch : TauCeti.schwarzian φ z = 0 := by
    rw [← curveSchwarzian_complex_eq]
    exact curveSchwarzian_moebius_curve (𝕜 := ℂ) (A := ℂ) a b c d hden
  have hg_φ : AnalyticAt ℂ g (φ z) := hg
  have hg'_φ : deriv g (φ z) ≠ 0 := hg'
  change TauCeti.schwarzian (g ∘ φ) z = _
  rw [TauCeti.schwarzian_comp hg_φ hφ_an hg'_φ, hφ_deriv, hφ_sch]
  simp only [φ]
  field_simp
  ring

/-- The complex half-angle tangent map $w \mapsto \tan((w + C)/2)$ has constant Schwarzian
derivative $\frac{1}{2}$ at every point where $\cos((w + C)/2) \ne 0$. -/
theorem schwarzian_tan_half_complex (C w : ℂ) (hcos : Complex.cos ((w + C) / 2) ≠ 0) :
    TauCeti.schwarzian (fun z : ℂ ↦ Complex.tan ((z + C) / 2)) w = 1 / 2 := by
  set h : ℂ → ℂ := fun z ↦ Complex.tan ((z + C) / 2)
  have hcos_ev : ∀ᶠ z in 𝓝 w, Complex.cos ((z + C) / 2) ≠ 0 := by
    have hc : ContinuousAt (fun z : ℂ ↦ Complex.cos ((z + C) / 2)) w :=
      Complex.continuous_cos.continuousAt.comp
        ((continuousAt_id.add continuousAt_const).div_const 2)
    exact hc.eventually_ne hcos
  have hd1_ev : deriv h =ᶠ[𝓝 w] fun z ↦ (2 * Complex.cos ((z + C) / 2) ^ 2)⁻¹ := by
    refine hcos_ev.mono fun z hz ↦ ?_
    have hlin : HasDerivAt (fun u : ℂ ↦ (u + C) / 2) (1 / 2) z := by
      simpa using ((hasDerivAt_id z).add_const C).div_const 2
    have htan := (Complex.hasDerivAt_tan hz).comp z hlin
    change HasDerivAt h _ z at htan
    rw [htan.deriv]
    ring
  have hd2_ev : deriv (deriv h) =ᶠ[𝓝 w]
      fun z ↦ Complex.sin ((z + C) / 2) / (2 * Complex.cos ((z + C) / 2) ^ 3) := by
    refine hd1_ev.deriv.trans (hcos_ev.mono fun z hz ↦ ?_)
    have hlin : HasDerivAt (fun u : ℂ ↦ (u + C) / 2) (1 / 2) z := by
      simpa using ((hasDerivAt_id z).add_const C).div_const 2
    have hcos_d := (Complex.hasDerivAt_cos ((z + C) / 2)).comp z hlin
    have hden_d := (HasDerivAt.fun_pow hcos_d 2).const_mul 2
    have hinv := hden_d.fun_inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz))
    change HasDerivAt (fun y ↦ (2 * Complex.cos ((y + C) / 2) ^ 2)⁻¹) _ z at hinv
    rw [hinv.deriv]
    simp only [Function.comp_apply]
    push_cast
    field_simp
  have hd3 : deriv (deriv (deriv h)) w =
      (1 + 2 * Complex.sin ((w + C) / 2) ^ 2) / (4 * Complex.cos ((w + C) / 2) ^ 4) := by
    rw [hd2_ev.deriv_eq]
    have hlin : HasDerivAt (fun u : ℂ ↦ (u + C) / 2) (1 / 2) w := by
      simpa using ((hasDerivAt_id w).add_const C).div_const 2
    have hsin_d := (Complex.hasDerivAt_sin ((w + C) / 2)).comp w hlin
    have hcos_d := (Complex.hasDerivAt_cos ((w + C) / 2)).comp w hlin
    have hden_d := (HasDerivAt.fun_pow hcos_d 3).const_mul 2
    have hdiv := hsin_d.fun_div hden_d (mul_ne_zero two_ne_zero (pow_ne_zero 3 hcos))
    change HasDerivAt (fun z ↦ Complex.sin ((z + C) / 2) / (2 * Complex.cos ((z + C) / 2) ^ 3))
      _ w at hdiv
    rw [hdiv.deriv]
    simp only [Function.comp_apply]
    have hpyth := Complex.cos_sq_add_sin_sq ((w + C) / 2)
    push_cast
    field_simp
    linear_combination 4 * hpyth
  rw [← curveSchwarzian_complex_eq, curveSchwarzian_eq_deriv, hd1_ev.eq_of_nhds,
    hd2_ev.eq_of_nhds, hd3]
  set s := Complex.sin ((w + C) / 2)
  set c := Complex.cos ((w + C) / 2)
  have hpyth : c ^ 2 + s ^ 2 = 1 := Complex.cos_sq_add_sin_sq ((w + C) / 2)
  field_simp [hcos]
  linear_combination -4 * hpyth

/-- The real half-angle tangent map $w \mapsto \tan((w + C)/2)$ has constant Schwarzian derivative
$\frac{1}{2}$ at every point where $\cos((w + C)/2) \ne 0$. -/
theorem schwarzian_tan_half_real (C w : ℝ) (hcos : Real.cos ((w + C) / 2) ≠ 0) :
    Dynamics.schwarzian (fun z : ℝ ↦ Real.tan ((z + C) / 2)) w = 1 / 2 := by
  set h : ℝ → ℝ := fun z ↦ Real.tan ((z + C) / 2)
  have hcos_ev : ∀ᶠ z in 𝓝 w, Real.cos ((z + C) / 2) ≠ 0 := by
    have hc : ContinuousAt (fun z : ℝ ↦ Real.cos ((z + C) / 2)) w :=
      Real.continuous_cos.continuousAt.comp
        ((continuousAt_id.add continuousAt_const).div_const 2)
    exact hc.eventually_ne hcos
  have hd1_ev : deriv h =ᶠ[𝓝 w] fun z ↦ (2 * Real.cos ((z + C) / 2) ^ 2)⁻¹ := by
    refine hcos_ev.mono fun z hz ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ (u + C) / 2) (1 / 2) z := by
      simpa using ((hasDerivAt_id z).add_const C).div_const 2
    have htan := (Real.hasDerivAt_tan hz).comp z hlin
    change HasDerivAt h _ z at htan
    rw [htan.deriv]
    ring
  have hd2_ev : deriv (deriv h) =ᶠ[𝓝 w]
      fun z ↦ Real.sin ((z + C) / 2) / (2 * Real.cos ((z + C) / 2) ^ 3) := by
    refine hd1_ev.deriv.trans (hcos_ev.mono fun z hz ↦ ?_)
    have hlin : HasDerivAt (fun u : ℝ ↦ (u + C) / 2) (1 / 2) z := by
      simpa using ((hasDerivAt_id z).add_const C).div_const 2
    have hcos_d := (Real.hasDerivAt_cos ((z + C) / 2)).comp z hlin
    have hden_d := (HasDerivAt.fun_pow hcos_d 2).const_mul 2
    have hinv := hden_d.fun_inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz))
    change HasDerivAt (fun y ↦ (2 * Real.cos ((y + C) / 2) ^ 2)⁻¹) _ z at hinv
    rw [hinv.deriv]
    simp only [Function.comp_apply]
    push_cast
    field_simp
  have hd3 : deriv (deriv (deriv h)) w =
      (1 + 2 * Real.sin ((w + C) / 2) ^ 2) / (4 * Real.cos ((w + C) / 2) ^ 4) := by
    rw [hd2_ev.deriv_eq]
    have hlin : HasDerivAt (fun u : ℝ ↦ (u + C) / 2) (1 / 2) w := by
      simpa using ((hasDerivAt_id w).add_const C).div_const 2
    have hsin_d := (Real.hasDerivAt_sin ((w + C) / 2)).comp w hlin
    have hcos_d := (Real.hasDerivAt_cos ((w + C) / 2)).comp w hlin
    have hden_d := (HasDerivAt.fun_pow hcos_d 3).const_mul 2
    have hdiv := hsin_d.fun_div hden_d (mul_ne_zero two_ne_zero (pow_ne_zero 3 hcos))
    change HasDerivAt (fun z ↦ Real.sin ((z + C) / 2) / (2 * Real.cos ((z + C) / 2) ^ 3))
      _ w at hdiv
    rw [hdiv.deriv]
    simp only [Function.comp_apply]
    have hpyth := Real.cos_sq_add_sin_sq ((w + C) / 2)
    push_cast
    field_simp
    linear_combination 4 * hpyth
  rw [← curveSchwarzian_self_eq, curveSchwarzian_eq_deriv, hd1_ev.eq_of_nhds,
    hd2_ev.eq_of_nhds, hd3]
  set s := Real.sin ((w + C) / 2)
  set c := Real.cos ((w + C) / 2)
  have hpyth : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq ((w + C) / 2)
  field_simp [hcos]
  linear_combination -4 * hpyth

end MoebiusAndCocycle

section HillAndLiouville

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {A : Type*} [NontriviallyNormedField A] [NormedAlgebra 𝕜 A]

/-- **Abel's Wronskian identity for Hill oscillators**: if $G_1''(x) = -K(x) G_1(x)$ and
$G_2''(x) = -K(x) G_2(x)$, then the scalar Wronskian
$W(x) = G_1(x) G_2'(x) - G_1'(x) G_2(x)$ has zero derivative at $x$. -/
theorem hasDerivAt_wronskian_of_hill {G₁ G₂ K : 𝕜 → A} {x : 𝕜}
    (hG₁ : HasDerivAt G₁ (deriv G₁ x) x) (hG₂ : HasDerivAt G₂ (deriv G₂ x) x)
    (hdG₁ : HasDerivAt (deriv G₁) (-K x * G₁ x) x)
    (hdG₂ : HasDerivAt (deriv G₂) (-K x * G₂ x) x) :
    HasDerivAt (TauCeti.scalarWronskian G₁ (deriv G₁) G₂ (deriv G₂)) 0 x := by
  have hdef : TauCeti.scalarWronskian G₁ (deriv G₁) G₂ (deriv G₂) =
      fun y ↦ G₁ y * deriv G₂ y - deriv G₁ y * G₂ y := TauCeti.scalarWronskian_def _ _ _ _
  rw [hdef]
  convert (hG₁.fun_mul hdG₂).fun_sub (hdG₁.fun_mul hG₂) using 1
  ring

/-- **Hille's Schwarzian quotient theorem**: if $G_1, G_2 : \mathbb{K} \to A$ satisfy the
second-order Hill equation $G_i'' + K G_i = 0$ on a neighborhood of $x$, with $G_2(x) \ne 0$ and
nonvanishing Wronskian $W(x) = G_1(x) G_2'(x) - G_1'(x) G_2(x) \ne 0$, then $(G_1 / G_2)'(x) \ne 0$
and $\{G_1 / G_2, x\} = 2 K(x)$. -/
theorem curveSchwarzian_div_of_hill [CharZero A] {G₁ G₂ K : 𝕜 → A} {x : 𝕜}
    (hG₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 G₁ y)
    (hG₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 G₂ y)
    (hdG₁ : ∀ᶠ y in 𝓝 x, HasDerivAt (deriv G₁) (-K y * G₁ y) y)
    (hdG₂ : ∀ᶠ y in 𝓝 x, HasDerivAt (deriv G₂) (-K y * G₂ y) y)
    (hG₂_ne : G₂ x ≠ 0)
    (hW_ne : TauCeti.scalarWronskian G₁ (deriv G₁) G₂ (deriv G₂) x ≠ 0) :
    deriv (fun y ↦ G₁ y / G₂ y) x ≠ 0 ∧
      curveSchwarzian (fun y ↦ G₁ y / G₂ y) x = 2 * K x := by
  set g : 𝕜 → A := fun y ↦ G₁ y / G₂ y
  set W : 𝕜 → A := TauCeti.scalarWronskian G₁ (deriv G₁) G₂ (deriv G₂)
  have hG₂_x : DifferentiableAt 𝕜 G₂ x := hG₂.self_of_nhds
  have hdG₂_x : HasDerivAt (deriv G₂) (-K x * G₂ x) x := hdG₂.self_of_nhds
  have hG₂_ev : ∀ᶠ y in 𝓝 x, G₂ y ≠ 0 := hG₂_x.continuousAt.eventually_ne hG₂_ne
  have hW_deriv_ev : ∀ᶠ y in 𝓝 x, HasDerivAt W 0 y := by
    filter_upwards [hG₁, hG₂, hdG₁, hdG₂] with y h1 h2 hd1 hd2
    exact hasDerivAt_wronskian_of_hill h1.hasDerivAt h2.hasDerivAt hd1 hd2
  have hg'_ev : deriv g =ᶠ[𝓝 x] fun y ↦ -W y / G₂ y ^ 2 := by
    filter_upwards [hG₁, hG₂, hG₂_ev] with y h1 h2 h2ne
    rw [(h1.hasDerivAt.fun_div h2.hasDerivAt h2ne).deriv]
    simp only [W, TauCeti.scalarWronskian_apply]
    ring
  have hg'_ne : deriv g x ≠ 0 := by
    rw [hg'_ev.eq_of_nhds]
    exact div_ne_zero (neg_ne_zero.mpr hW_ne) (pow_ne_zero 2 hG₂_ne)
  refine ⟨hg'_ne, ?_⟩
  have hdg'_ev : deriv (deriv g) =ᶠ[𝓝 x] fun y ↦ 2 * W y * deriv G₂ y / G₂ y ^ 3 := by
    refine hg'_ev.deriv.trans ?_
    filter_upwards [hG₂, hG₂_ev, hW_deriv_ev] with y h2 h2ne hWd
    have hdiv := hWd.fun_neg.fun_div (HasDerivAt.fun_pow h2.hasDerivAt 2) (pow_ne_zero 2 h2ne)
    rw [hdiv.deriv]
    push_cast
    field_simp
    ring
  have hW_ev_ne : ∀ᶠ y in 𝓝 x, W y ≠ 0 :=
    hW_deriv_ev.self_of_nhds.continuousAt.eventually_ne hW_ne
  have hquot_ev : (fun y ↦ deriv (deriv g) y / deriv g y) =ᶠ[𝓝 x]
      fun y ↦ -2 * deriv G₂ y / G₂ y := by
    filter_upwards [hg'_ev, hdg'_ev, hG₂_ev, hW_ev_ne] with y h1 h2 h2ne hWne
    rw [h1, h2]
    field_simp
  have hdg1 : DifferentiableAt 𝕜 (deriv g) x := by
    have h1 : DifferentiableAt 𝕜 (fun y ↦ -W y / G₂ y ^ 2) x :=
      hW_deriv_ev.self_of_nhds.differentiableAt.fun_neg.fun_div
        (hG₂_x.fun_pow 2) (pow_ne_zero 2 hG₂_ne)
    exact h1.congr_of_eventuallyEq hg'_ev
  have hdg2 : DifferentiableAt 𝕜 (deriv (deriv g)) x := by
    have h2 : DifferentiableAt 𝕜 (fun y ↦ 2 * W y * deriv G₂ y / G₂ y ^ 3) x :=
      ((hW_deriv_ev.self_of_nhds.differentiableAt.const_mul 2).fun_mul
        hdG₂_x.differentiableAt).fun_div (hG₂_x.fun_pow 3) (pow_ne_zero 3 hG₂_ne)
    exact h2.congr_of_eventuallyEq hdg'_ev
  rw [curveSchwarzian_eq_preSchwarzian hdg1 hdg2 hg'_ne, hquot_ev.deriv_eq, hquot_ev.eq_of_nhds]
  have hqd := (hdG₂_x.const_mul (-2)).fun_div hG₂_x.hasDerivAt hG₂_ne
  rw [hqd.deriv]
  field_simp
  ring

/-- **Hille's converse theorem (first basis solution $G_2 = s^{-1}$)**: if $\{g, x\} = 2 K(x)$ and
$s : \mathbb{K} \to A$ satisfies $s(y)^2 = g'(y)$ on a neighborhood of $x$ with $s(x) \ne 0$, $s$
differentiable near $x$, and $s'$ differentiable at $x$, then $G_2(y) = s(y)^{-1}$ satisfies
$G_2''(x) + K(x) G_2(x) = 0$. -/
theorem hill_inv_sqrt_of_curveSchwarzian [CharZero A] {g s K : 𝕜 → A} {x : 𝕜}
    (hs_sq : (fun y ↦ s y ^ 2) =ᶠ[𝓝 x] deriv g)
    (hs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s y)
    (hds : DifferentiableAt 𝕜 (deriv s) x)
    (hs_ne : s x ≠ 0)
    (hsch : curveSchwarzian g x = 2 * K x) :
    deriv (deriv (fun y ↦ (s y)⁻¹)) x + K x * (s x)⁻¹ = 0 := by
  have hs_x : DifferentiableAt 𝕜 s x := hs_ev.self_of_nhds
  have hs_ne_ev : ∀ᶠ y in 𝓝 x, s y ≠ 0 := hs_x.continuousAt.eventually_ne hs_ne
  have hd_s2 : deriv (deriv g) =ᶠ[𝓝 x] fun y ↦ 2 * s y * deriv s y := by
    refine hs_sq.symm.deriv.trans ?_
    filter_upwards [hs_ev] with y hsy
    simpa [mul_comm, mul_left_comm, mul_assoc] using (HasDerivAt.fun_pow hsy.hasDerivAt 2).deriv
  have hg'_ne : deriv g x ≠ 0 := by
    rw [← hs_sq.eq_of_nhds]
    exact pow_ne_zero 2 hs_ne
  have hdg1 : DifferentiableAt 𝕜 (deriv g) x :=
    (hs_x.fun_pow 2).congr_of_eventuallyEq hs_sq.symm
  have hdg2 : DifferentiableAt 𝕜 (deriv (deriv g)) x :=
    ((hs_x.const_mul 2).fun_mul hds).congr_of_eventuallyEq hd_s2
  have hquot_ev : (fun y ↦ deriv (deriv g) y / deriv g y) =ᶠ[𝓝 x]
      fun y ↦ 2 * deriv s y / s y := by
    filter_upwards [hs_sq, hd_s2, hs_ne_ev] with y hsq hd2 hsne
    rw [← hsq, hd2]
    field_simp
  have hsch' : deriv (fun y ↦ 2 * deriv s y / s y) x -
      (1 / 2 : A) * (2 * deriv s x / s x) ^ 2 = 2 * K x := by
    rw [← hquot_ev.deriv_eq, ← hquot_ev.eq_of_nhds,
      ← curveSchwarzian_eq_preSchwarzian hdg1 hdg2 hg'_ne]
    exact hsch
  have hqd : deriv (fun y ↦ 2 * deriv s y / s y) x =
      (2 * deriv (deriv s) x * s x - 2 * deriv s x ^ 2) / s x ^ 2 := by
    rw [((hds.hasDerivAt.const_mul 2).fun_div hs_x.hasDerivAt hs_ne).deriv]
    ring
  have hdG₂_ev : deriv (fun y ↦ (s y)⁻¹) =ᶠ[𝓝 x] fun y ↦ -deriv s y / s y ^ 2 := by
    filter_upwards [hs_ev, hs_ne_ev] with y hsy hsne
    exact (hsy.hasDerivAt.fun_inv hsne).deriv
  have hddG₂ : deriv (deriv (fun y ↦ (s y)⁻¹)) x =
      (-deriv (deriv s) x * s x + 2 * deriv s x ^ 2) / s x ^ 3 := by
    rw [hdG₂_ev.deriv_eq]
    have hd := (hds.hasDerivAt.fun_neg.fun_div
      (HasDerivAt.fun_pow hs_x.hasDerivAt 2) (pow_ne_zero 2 hs_ne)).deriv
    rw [hd]
    push_cast
    field_simp
    ring
  rw [hddG₂]
  rw [hqd] at hsch'
  field_simp at hsch' ⊢
  linear_combination -hsch'

/-- **Hille's converse theorem (second basis solution $G_1 = g / s$)**: under the same hypotheses,
$G_1(y) = g(y) / s(y)$ also satisfies $G_1''(x) + K(x) G_1(x) = 0$. -/
theorem hill_div_sqrt_of_curveSchwarzian [CharZero A] {g s K : 𝕜 → A} {x : 𝕜}
    (hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (hs_sq : (fun y ↦ s y ^ 2) =ᶠ[𝓝 x] deriv g)
    (hs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s y)
    (hds : DifferentiableAt 𝕜 (deriv s) x)
    (hs_ne : s x ≠ 0)
    (hsch : curveSchwarzian g x = 2 * K x) :
    deriv (deriv (fun y ↦ g y / s y)) x + K x * (g x / s x) = 0 := by
  have hG₂ := hill_inv_sqrt_of_curveSchwarzian hs_sq hs_ev hds hs_ne hsch
  have hs_x : DifferentiableAt 𝕜 s x := hs_ev.self_of_nhds
  have hg_x : DifferentiableAt 𝕜 g x := hg_ev.self_of_nhds
  have hs_ne_ev : ∀ᶠ y in 𝓝 x, s y ≠ 0 := hs_x.continuousAt.eventually_ne hs_ne
  have hdG₂_ev : deriv (fun y ↦ (s y)⁻¹) =ᶠ[𝓝 x] fun y ↦ -deriv s y / s y ^ 2 := by
    filter_upwards [hs_ev, hs_ne_ev] with y hsy hsne
    exact (hsy.hasDerivAt.fun_inv hsne).deriv
  have hdG₁_ev : deriv (fun y ↦ g y / s y) =ᶠ[𝓝 x]
      fun y ↦ s y + g y * deriv (fun z ↦ (s z)⁻¹) y := by
    filter_upwards [hg_ev, hs_ev, hs_ne_ev, hs_sq, hdG₂_ev] with y hgy hsy hsne hsq hd2
    rw [(hgy.hasDerivAt.fun_div hsy.hasDerivAt hsne).deriv, hd2, ← hsq]
    field_simp
    ring
  have hdG₂_diff : DifferentiableAt 𝕜 (deriv (fun y ↦ (s y)⁻¹)) x :=
    (hds.fun_neg.fun_div (hs_x.fun_pow 2) (pow_ne_zero 2 hs_ne)).congr_of_eventuallyEq hdG₂_ev
  rw [hdG₁_ev.deriv_eq]
  have hprod := hs_x.hasDerivAt.fun_add (hg_x.hasDerivAt.fun_mul hdG₂_diff.hasDerivAt)
  rw [hprod.deriv, hdG₂_ev.eq_of_nhds, ← hs_sq.eq_of_nhds]
  have hcancel : deriv s x + (s x ^ 2 * (-deriv s x / s x ^ 2) +
      g x * deriv (deriv (fun z ↦ (s z)⁻¹)) x) + K x * (g x / s x) =
      g x * (deriv (deriv (fun z ↦ (s z)⁻¹)) x + K x * (s x)⁻¹) := by
    field_simp
    ring
  rw [hcancel, hG₂, mul_zero]

/-- **General solution of Hill's equation from a Schwarzian solution**: for any constants
$C_1, C_2 \in A$, $G(y) = (C_1 g(y) + C_2) / s(y)$ satisfies $G''(x) + K(x) G(x) = 0$. -/
theorem hill_linear_comb_of_curveSchwarzian [CharZero A] (C₁ C₂ : A) {g s K : 𝕜 → A} {x : 𝕜}
    (hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y)
    (hs_sq : (fun y ↦ s y ^ 2) =ᶠ[𝓝 x] deriv g)
    (hs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s y)
    (hds : DifferentiableAt 𝕜 (deriv s) x)
    (hs_ne : s x ≠ 0)
    (hsch : curveSchwarzian g x = 2 * K x) :
    deriv (deriv (fun y ↦ (C₁ * g y + C₂) / s y)) x + K x * ((C₁ * g x + C₂) / s x) = 0 := by
  have h1 := hill_div_sqrt_of_curveSchwarzian hg_ev hs_sq hs_ev hds hs_ne hsch
  have h2 := hill_inv_sqrt_of_curveSchwarzian hs_sq hs_ev hds hs_ne hsch
  have hs_x : DifferentiableAt 𝕜 s x := hs_ev.self_of_nhds
  have hg_x : DifferentiableAt 𝕜 g x := hg_ev.self_of_nhds
  have hs_ne_ev : ∀ᶠ y in 𝓝 x, s y ≠ 0 := hs_x.continuousAt.eventually_ne hs_ne
  have hdecomp : (fun y ↦ (C₁ * g y + C₂) / s y) =
      fun y ↦ C₁ * (g y / s y) + C₂ * (s y)⁻¹ := by
    ext y; ring
  have hdG₂_ev : deriv (fun y ↦ (s y)⁻¹) =ᶠ[𝓝 x] fun y ↦ -deriv s y / s y ^ 2 := by
    filter_upwards [hs_ev, hs_ne_ev] with y hsy hsne
    exact (hsy.hasDerivAt.fun_inv hsne).deriv
  have hdG₂_diff : DifferentiableAt 𝕜 (deriv (fun y ↦ (s y)⁻¹)) x :=
    (hds.fun_neg.fun_div (hs_x.fun_pow 2) (pow_ne_zero 2 hs_ne)).congr_of_eventuallyEq hdG₂_ev
  have hdG₁_ev : deriv (fun y ↦ g y / s y) =ᶠ[𝓝 x]
      fun y ↦ s y + g y * deriv (fun z ↦ (s z)⁻¹) y := by
    filter_upwards [hg_ev, hs_ev, hs_ne_ev, hs_sq, hdG₂_ev] with y hgy hsy hsne hsq hd2
    rw [(hgy.hasDerivAt.fun_div hsy.hasDerivAt hsne).deriv, hd2, ← hsq]
    field_simp; ring
  have hdG₁_diff : DifferentiableAt 𝕜 (deriv (fun y ↦ g y / s y)) x :=
    (hs_x.fun_add (hg_x.fun_mul hdG₂_diff)).congr_of_eventuallyEq hdG₁_ev
  have hd_lin : deriv (fun y ↦ (C₁ * g y + C₂) / s y) =ᶠ[𝓝 x]
      fun y ↦ C₁ * deriv (fun z ↦ g z / s z) y + C₂ * deriv (fun z ↦ (s z)⁻¹) y := by
    rw [hdecomp]
    filter_upwards [hg_ev, hs_ev, hs_ne_ev] with y hgy hsy hsne
    have hd1 : DifferentiableAt 𝕜 (fun z ↦ g z / s z) y := hgy.fun_div hsy hsne
    have hd2 : DifferentiableAt 𝕜 (fun z ↦ (s z)⁻¹) y := hsy.fun_inv hsne
    exact ((hd1.hasDerivAt.const_mul C₁).fun_add (hd2.hasDerivAt.const_mul C₂)).deriv
  rw [hd_lin.deriv_eq,
    ((hdG₁_diff.hasDerivAt.const_mul C₁).fun_add (hdG₂_diff.hasDerivAt.const_mul C₂)).deriv]
  linear_combination C₁ * h1 + C₂ * h2

/-- The basis solutions $G_1 = g / s$ and $G_2 = s^{-1}$ constructed from $s^2 = g'$ have constant
scalar Wronskian $G_1(x) G_2'(x) - G_1'(x) G_2(x) = -1$. -/
theorem wronskian_hill_basis_of_curveSchwarzian {g s : 𝕜 → A} {x : 𝕜}
    (hg : DifferentiableAt 𝕜 g x) (hs : DifferentiableAt 𝕜 s x)
    (hsq : s x ^ 2 = deriv g x) (hs_ne : s x ≠ 0) :
    TauCeti.scalarWronskian (fun y ↦ g y / s y) (deriv (fun y ↦ g y / s y))
        (fun y ↦ (s y)⁻¹) (deriv (fun y ↦ (s y)⁻¹)) x = -1 := by
  rw [TauCeti.scalarWronskian_apply, (hg.hasDerivAt.fun_div hs.hasDerivAt hs_ne).deriv,
    (hs.hasDerivAt.fun_inv hs_ne).deriv, ← hsq]
  field_simp
  ring

/-- The Liouville normal-form invariant
$\kappa^2(x) = q(x)/p(x) - (p'(x)/(2 p(x)))^2 - (p'/(2p))'(x)$ of $(p f')' + q f = 0$. -/
def liouvilleInvariant (p q : 𝕜 → A) (x : 𝕜) : A :=
  q x / p x - (deriv p x / (2 * p x)) ^ 2 - deriv (fun y ↦ deriv p y / (2 * p y)) x

/-- Defining formula for `ODE.liouvilleInvariant`. -/
theorem liouvilleInvariant_def (p q : 𝕜 → A) :
    liouvilleInvariant p q =
      fun x ↦ q x / p x - (deriv p x / (2 * p x)) ^ 2 -
        deriv (fun y ↦ deriv p y / (2 * p y)) x := by
  rfl

/-- Pointwise evaluation of `ODE.liouvilleInvariant`. -/
@[simp]
theorem liouvilleInvariant_apply (p q : 𝕜 → A) (x : 𝕜) :
    liouvilleInvariant p q x =
      q x / p x - (deriv p x / (2 * p x)) ^ 2 - deriv (fun y ↦ deriv p y / (2 * p y)) x := by
  rfl

/-- When $p = s^2$ near $x$ with $s(x) \ne 0$, the Liouville invariant simplifies to
$\kappa^2(x) = q(x)/p(x) - s''(x)/s(x)$. -/
theorem liouvilleInvariant_eq_of_sq [CharZero A] {p q s : 𝕜 → A} {x : 𝕜}
    (hp_sq : p =ᶠ[𝓝 x] fun y ↦ s y ^ 2)
    (hs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s y)
    (hds : DifferentiableAt 𝕜 (deriv s) x)
    (hs_ne : s x ≠ 0) :
    liouvilleInvariant p q x = q x / p x - deriv (deriv s) x / s x := by
  have hs_x : DifferentiableAt 𝕜 s x := hs_ev.self_of_nhds
  have hs_ne_ev : ∀ᶠ y in 𝓝 x, s y ≠ 0 := hs_x.continuousAt.eventually_ne hs_ne
  have hdp_ev : deriv p =ᶠ[𝓝 x] fun y ↦ 2 * s y * deriv s y := by
    refine hp_sq.deriv.trans ?_
    filter_upwards [hs_ev] with y hsy
    simpa [mul_comm, mul_left_comm, mul_assoc] using (HasDerivAt.fun_pow hsy.hasDerivAt 2).deriv
  have hquot_ev : (fun y ↦ deriv p y / (2 * p y)) =ᶠ[𝓝 x] fun y ↦ deriv s y / s y := by
    filter_upwards [hp_sq, hdp_ev, hs_ne_ev] with y hsq hdp hsne
    rw [hsq, hdp]
    field_simp
  rw [liouvilleInvariant_apply, hquot_ev.deriv_eq, hquot_ev.eq_of_nhds,
    (hds.hasDerivAt.fun_div hs_x.hasDerivAt hs_ne).deriv]
  field_simp
  ring

/-- **Liouville's Sturm–Liouville normal-form identity**: if $p = s^2$ near $x$ with $s(x) \ne 0$,
then $(p f')'(x) + q(x) f(x) = s(x) \cdot ((f s)''(x) + \kappa^2(x) (f s)(x))$. -/
theorem liouville_normal_form_identity [CharZero A] {p q s f : 𝕜 → A} {x : 𝕜}
    (hp_sq : p =ᶠ[𝓝 x] fun y ↦ s y ^ 2)
    (hs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 s y)
    (hds : DifferentiableAt 𝕜 (deriv s) x)
    (hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y)
    (hdf : DifferentiableAt 𝕜 (deriv f) x)
    (hs_ne : s x ≠ 0) :
    deriv (fun y ↦ p y * deriv f y) x + q x * f x =
      s x * (deriv (deriv (fun y ↦ f y * s y)) x +
        liouvilleInvariant p q x * (f x * s x)) := by
  have hs_x : DifferentiableAt 𝕜 s x := hs_ev.self_of_nhds
  have hf_x : DifferentiableAt 𝕜 f x := hf_ev.self_of_nhds
  have hp_x : p x = s x ^ 2 := hp_sq.eq_of_nhds
  have hdu_ev : deriv (fun y ↦ f y * s y) =ᶠ[𝓝 x] fun y ↦ deriv f y * s y + f y * deriv s y := by
    filter_upwards [hf_ev, hs_ev] with y hfy hsy
    exact (hfy.hasDerivAt.fun_mul hsy.hasDerivAt).deriv
  have hddu : deriv (deriv (fun y ↦ f y * s y)) x =
      deriv (deriv f) x * s x + 2 * deriv f x * deriv s x + f x * deriv (deriv s) x := by
    rw [hdu_ev.deriv_eq,
      ((hdf.hasDerivAt.fun_mul hs_x.hasDerivAt).fun_add
        (hf_x.hasDerivAt.fun_mul hds.hasDerivAt)).deriv]
    ring
  have hpf_ev : (fun y ↦ p y * deriv f y) =ᶠ[𝓝 x] fun y ↦ s y ^ 2 * deriv f y :=
    hp_sq.mono fun y hpy ↦ by dsimp only at hpy ⊢; rw [hpy]
  have hdpf : deriv (fun y ↦ p y * deriv f y) x =
      2 * s x * deriv s x * deriv f x + s x ^ 2 * deriv (deriv f) x := by
    rw [hpf_ev.deriv_eq, ((HasDerivAt.fun_pow hs_x.hasDerivAt 2).fun_mul hdf.hasDerivAt).deriv]
    push_cast
    ring
  rw [liouvilleInvariant_eq_of_sq hp_sq hs_ev hds hs_ne, hddu, hdpf, hp_x]
  field_simp
  ring

/-- Benchmark witness on $\mathbb{R} \to \mathbb{C}$: for any nonzero $\kappa \in \mathbb{C}$
and $x \in \mathbb{R}$ with $\cos(\kappa x) \ne 0$, the complex curve
$g(x) = \tan(\kappa x) / \kappa$ satisfies $\{g, x\} = 2 \kappa^2$. -/
theorem curveSchwarzian_tan_div_complex {κ : ℂ} (hκ : κ ≠ 0) (x : ℝ)
    (hcos : Complex.cos (κ * (x : ℂ)) ≠ 0) :
    curveSchwarzian (fun t : ℝ ↦ Complex.tan (κ * (t : ℂ)) / κ) x = 2 * κ ^ 2 := by
  set G₁ : ℝ → ℂ := fun t ↦ κ⁻¹ * Complex.sin (κ * (t : ℂ))
  set G₂ : ℝ → ℂ := fun t ↦ Complex.cos (κ * (t : ℂ))
  have hlin : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ κ * (u : ℂ)) κ t := fun t ↦ by
    simpa [mul_one] using (hasDerivAt_algebraMap (𝕜 := ℝ) (A := ℂ) t).const_mul κ
  have hsin_d : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.sin (κ * (u : ℂ)))
      (κ * Complex.cos (κ * (t : ℂ))) t := fun t ↦ by
    have hs := HasDerivAt.scomp t (Complex.hasDerivAt_sin (κ * (t : ℂ))) (hlin t)
    change HasDerivAt (fun u : ℝ ↦ Complex.sin (κ * (u : ℂ))) _ t at hs
    rwa [smul_eq_mul] at hs
  have hdG₁ : ∀ t : ℝ, HasDerivAt G₁ (Complex.cos (κ * (t : ℂ))) t := fun t ↦ by
    convert (hsin_d t).const_mul κ⁻¹ using 1
    field_simp
  have hdG₂ : ∀ t : ℝ, HasDerivAt G₂ (-κ * Complex.sin (κ * (t : ℂ))) t := fun t ↦ by
    have hc := HasDerivAt.scomp t (Complex.hasDerivAt_cos (κ * (t : ℂ))) (hlin t)
    change HasDerivAt G₂ _ t at hc
    convert hc using 1
    rw [smul_eq_mul]
    ring
  have hderivG₁ : deriv G₁ = G₂ := funext fun t ↦ (hdG₁ t).deriv
  have hderivG₂ : deriv G₂ = fun t : ℝ ↦ -κ * Complex.sin (κ * (t : ℂ)) :=
    funext fun t ↦ (hdG₂ t).deriv
  have hddG₁ : ∀ t : ℝ, HasDerivAt (deriv G₁) (-(κ ^ 2) * G₁ t) t := fun t ↦ by
    rw [hderivG₁]
    convert hdG₂ t using 1
    simp [G₁]
    field_simp
  have hddG₂ : ∀ t : ℝ, HasDerivAt (deriv G₂) (-(κ ^ 2) * G₂ t) t := fun t ↦ by
    rw [hderivG₂]
    convert (hsin_d t).const_mul (-κ) using 1
    simp [G₂]
    ring
  have hW : TauCeti.scalarWronskian G₁ (deriv G₁) G₂ (deriv G₂) x ≠ 0 := by
    rw [TauCeti.scalarWronskian_apply, hderivG₁, hderivG₂]
    have hval : G₁ x * (-κ * Complex.sin (κ * (x : ℂ))) - G₂ x * G₂ x = -1 := by
      simp only [G₁, G₂]
      have hpyth := Complex.cos_sq_add_sin_sq (κ * (x : ℂ))
      have hmul : κ⁻¹ * Complex.sin (κ * (x : ℂ)) * (-κ * Complex.sin (κ * (x : ℂ))) =
          -Complex.sin (κ * (x : ℂ)) ^ 2 := by
        field_simp
      rw [hmul]
      linear_combination -hpyth
    rw [hval]
    exact neg_ne_zero.mpr one_ne_zero
  have hhill := (curveSchwarzian_div_of_hill (K := fun _ ↦ κ ^ 2)
    (Filter.Eventually.of_forall fun t ↦ (hdG₁ t).differentiableAt)
    (Filter.Eventually.of_forall fun t ↦ (hdG₂ t).differentiableAt)
    (Filter.Eventually.of_forall hddG₁)
    (Filter.Eventually.of_forall hddG₂) hcos hW).2
  have hquot : (fun t : ℝ ↦ G₁ t / G₂ t) = fun t : ℝ ↦ Complex.tan (κ * (t : ℂ)) / κ := by
    ext t
    simp only [G₁, G₂, Complex.tan_eq_sin_div_cos]
    ring
  rwa [hquot] at hhill

/-- Benchmark witness on $\mathbb{R} \to \mathbb{R}$: for $x \ne 0$, $\{\log, x\} = 1 / (2 x^2)$. -/
theorem curveSchwarzian_log_real {x : ℝ} (hx : x ≠ 0) :
    Dynamics.schwarzian Real.log x = 1 / (2 * x ^ 2) := by
  have hopen : ∀ᶠ y in 𝓝 x, y ≠ 0 := continuousAt_id.eventually_ne hx
  have hd1 : deriv Real.log = fun y ↦ y⁻¹ := Real.deriv_log'
  have hd1_x : deriv Real.log x = x⁻¹ := Real.deriv_log x
  have hd2_ev : deriv (deriv Real.log) =ᶠ[𝓝 x] fun y ↦ -1 / y ^ 2 := by
    rw [hd1]
    refine hopen.mono fun y hy ↦ ?_
    exact ((hasDerivAt_id' y).fun_inv hy).deriv
  have hd3 : deriv (deriv (deriv Real.log)) x = 2 / x ^ 3 := by
    rw [hd2_ev.deriv_eq,
      ((hasDerivAt_const x (-1 : ℝ)).fun_div
        (HasDerivAt.fun_pow (hasDerivAt_id' x) 2) (pow_ne_zero 2 hx)).deriv]
    push_cast
    field_simp
    ring
  rw [← curveSchwarzian_self_eq, curveSchwarzian_eq_deriv, hd3, hd2_ev.eq_of_nhds, hd1_x]
  field_simp
  norm_num

end HillAndLiouville

end ODE
