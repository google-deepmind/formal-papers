/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial Graph Arc Length and Closed-Form Parabolic Arc-Length Primitives

This module develops the exact graph arc length of univariate real polynomials on intervals and the
closed-form analytic antiderivative governing quadratic (parabolic) graph arc length, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Univariate polynomial graph arc length** (`NumericalAnalysis.polyArcLength`):
   $$\mathcal{L}_{[a, b]}(P) = \int_a^b \sqrt{1 + P'(x)^2}\,dx,$$
   together with the global $1$-Lipschitz bound $|\sqrt{1 + u^2} - \sqrt{1 + v^2}| \le |u - v|$,
   interval-length lower bound $b - a \le \mathcal{L}_{[a, b]}(P)$, strict positivity for $a < b$,
   invariance under vertical shifts $P + C$, negation $-P$, and horizontal translations
   $P(X + s)$, exact evaluation on affine polynomials, and $L^1$-derivative stability
   $|\mathcal{L}_{[a, b]}(P) - \mathcal{L}_{[a, b]}(Q)| \le \int_a^b |P'(x) - Q'(x)|\,dx$.
2. **Closed-form parabolic arc-length primitive** (`NumericalAnalysis.quadArcLengthPrim`):
   $$\mathcal{I}[b, c, z] = \begin{cases}
     \sqrt{1 + b^2}\, z, & c = 0, \\
     \dfrac{(b + 2 c z)\sqrt{(b + 2 c z)^2 + 1} + \mathrm{arsinh}(b + 2 c z)}{4 c}, & c \ne 0,
   \end{cases}$$
   with everywhere differentiability $\partial_z \mathcal{I}[b, c, z] = \sqrt{1 + (b + 2 c z)^2}$,
   the fundamental theorem of calculus formula for $\int_{a_1}^{a_2} \sqrt{1 + (b + 2 c x)^2}\,dx$,
   closed-form evaluation of `polyArcLength` on general quadratic polynomials
   $a_0 + b X + c X^2$, shift covariance of differences, continuous flat-curvature limit as
   $c \to 0$, and concrete unit-diagonal and parabolic arc-length witnesses.

## Main definitions

* `NumericalAnalysis.polyArcLength`: oriented graph arc length
  $\int_a^b \sqrt{1 + P'(x)^2}\,dx$ of a univariate real polynomial $P \in \mathbb{R}[X]$.
* `NumericalAnalysis.quadArcLengthPrim`: closed-form antiderivative $\mathcal{I}[b, c, z]$ of
  $z \mapsto \sqrt{1 + (b + 2 c z)^2}$ with removable flat-curvature value at $c = 0$.

## Main results

* `NumericalAnalysis.abs_sqrt_one_add_sq_sub_le`, `NumericalAnalysis.polyArcLength_nonneg`,
  `NumericalAnalysis.polyArcLength_ge_sub`, `NumericalAnalysis.polyArcLength_pos`,
  `NumericalAnalysis.polyArcLength_same`, `NumericalAnalysis.polyArcLength_symm`,
  `NumericalAnalysis.polyArcLength_add_adjacent`, `NumericalAnalysis.polyArcLength_C`,
  `NumericalAnalysis.polyArcLength_zero`, `NumericalAnalysis.polyArcLength_add_C`,
  `NumericalAnalysis.polyArcLength_neg`, `NumericalAnalysis.polyArcLength_comp_add_C`,
  `NumericalAnalysis.polyArcLength_affine`, `NumericalAnalysis.abs_polyArcLength_sub_le`:
  $1$-Lipschitz square-root bound, positivity and interval-length lower bounds,
  interval additivity, affine/translation symmetries, and $L^1$-derivative stability.
* `NumericalAnalysis.hasDerivAt_quadArcLengthPrim`,
  `NumericalAnalysis.integral_sqrt_one_add_linear_sq`,
  `NumericalAnalysis.polyArcLength_quadratic`, `NumericalAnalysis.quadArcLengthPrim_sub_shift`,
  `NumericalAnalysis.tendsto_quadArcLengthPrim_sub_zero`: everywhere derivative identity,
  closed-form quadratic polynomial arc-length evaluation, horizontal shift covariance, and
  flat-limit continuity as $c \to 0$.
* `NumericalAnalysis.polyArcLength_X_zero_one`,
  `NumericalAnalysis.polyArcLength_X_sq_zero_half`: concrete non-vacuity witnesses for
  $P(X) = X$ on $[0, 1]$ and $P(X) = X^2$ on $[0, 1 / 2]$.

## References

* Alfio Quarteroni, Riccardo Sacco, and Fausto Saleri, *Numerical Mathematics*, Springer, 2006,
  `doi:10.1007/b98885`.
* Endre Süli and David F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University
  Press, 2003, `doi:10.1017/cbo9780511801181`.
* Samala Rathan, Biswarup Biswas, *Arc length based WENO scheme for Hamilton-Jacobi Equations*,
  arXiv:1909.13263 (2019) (source licensed under CC BY 4.0).

## Tags

polynomial arc length, numerical integration, parabolic antiderivative, WENO smoothness indicator
-/

public section

open Filter MeasureTheory Set

namespace NumericalAnalysis

/-! ### 1. Graph Arc Length of a Univariate Real Polynomial -/

section PolyArcLength

/-- Exact oriented graph arc length $\int_a^b \sqrt{1 + P'(x)^2}\,dx$ of a univariate real
polynomial $P \in \mathbb{R}[X]$ over the interval from $a$ to $b$. -/
@[expose] noncomputable def polyArcLength (a b : ℝ) (P : Polynomial ℝ) : ℝ :=
  ∫ x in a..b, Real.sqrt (1 + (P.derivative.eval x) ^ 2)

/-- Definitional unfolding of `NumericalAnalysis.polyArcLength`. -/
theorem polyArcLength_def (a b : ℝ) (P : Polynomial ℝ) :
    polyArcLength a b P = ∫ x in a..b, Real.sqrt (1 + (P.derivative.eval x) ^ 2) :=
  rfl

private lemma one_le_sqrt_one_add_sq (u : ℝ) : 1 ≤ Real.sqrt (1 + u ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg u])

private lemma continuous_arcLengthIntegrand (P : Polynomial ℝ) :
    Continuous fun x ↦ Real.sqrt (1 + (P.derivative.eval x) ^ 2) := by
  fun_prop

private lemma intervalIntegrable_arcLengthIntegrand (a b : ℝ) (P : Polynomial ℝ) :
    IntervalIntegrable (fun x ↦ Real.sqrt (1 + (P.derivative.eval x) ^ 2)) volume a b :=
  (continuous_arcLengthIntegrand P).intervalIntegrable a b

/-- The arc-length density $u \mapsto \sqrt{1 + u^2}$ is globally $1$-Lipschitz on $\mathbb{R}$:
$|\sqrt{1 + u^2} - \sqrt{1 + v^2}| \le |u - v|$ for all $u, v \in \mathbb{R}$. -/
theorem abs_sqrt_one_add_sq_sub_le (u v : ℝ) :
    |Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)| ≤ |u - v| := by
  have hcs : 1 + u * v ≤ Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (u - v)]
  have hsq : (Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)) ^ 2 ≤ (u - v) ^ 2 := by
    have hu : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have hv : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  exact sq_le_sq.mp hsq

/-- For $a \le b$, the graph arc length of any real polynomial $P$ on $[a, b]$ is nonnegative. -/
theorem polyArcLength_nonneg {a b : ℝ} (hab : a ≤ b) (P : Polynomial ℝ) :
    0 ≤ polyArcLength a b P :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.sqrt_nonneg _

/-- For $a \le b$, the graph arc length of any real polynomial $P$ on $[a, b]$ is at least the
horizontal chord projection $b - a$. -/
theorem polyArcLength_ge_sub {a b : ℝ} (hab : a ≤ b) (P : Polynomial ℝ) :
    b - a ≤ polyArcLength a b P := by
  have hconst : b - a = ∫ _ in a..b, (1 : ℝ) := by simp
  rw [hconst, polyArcLength_def]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (intervalIntegrable_arcLengthIntegrand a b P) fun x _ ↦
      one_le_sqrt_one_add_sq (P.derivative.eval x)

/-- For $a < b$, the graph arc length of any real polynomial $P$ on $[a, b]$ is strictly
positive. -/
theorem polyArcLength_pos {a b : ℝ} (hab : a < b) (P : Polynomial ℝ) :
    0 < polyArcLength a b P :=
  lt_of_lt_of_le (sub_pos.mpr hab) (polyArcLength_ge_sub hab.le P)

/-- Graph arc length over a degenerate single-point interval $[a, a]$ vanishes. -/
@[simp, grind =]
theorem polyArcLength_same (a : ℝ) (P : Polynomial ℝ) :
    polyArcLength a a P = 0 := by
  simp [polyArcLength_def]

/-- Reversing interval endpoints negates `NumericalAnalysis.polyArcLength`. -/
theorem polyArcLength_symm (a b : ℝ) (P : Polynomial ℝ) :
    polyArcLength b a P = -polyArcLength a b P :=
  intervalIntegral.integral_symm a b

/-- Additivity of `NumericalAnalysis.polyArcLength` across adjacent intervals. -/
theorem polyArcLength_add_adjacent (a b c : ℝ) (P : Polynomial ℝ) :
    polyArcLength a b P + polyArcLength b c P = polyArcLength a c P :=
  intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_arcLengthIntegrand a b P)
    (intervalIntegrable_arcLengthIntegrand b c P)

/-- The graph arc length of a constant polynomial $C(c)$ over $[a, b]$ equals $b - a$. -/
@[simp, grind =]
theorem polyArcLength_C (a b c : ℝ) :
    polyArcLength a b (Polynomial.C c) = b - a := by
  simp [polyArcLength_def]

/-- The graph arc length of the zero polynomial over $[a, b]$ equals $b - a$. -/
@[simp, grind =]
theorem polyArcLength_zero (a b : ℝ) :
    polyArcLength a b 0 = b - a := by
  simpa using polyArcLength_C a b 0

/-- Vertical translation $P \mapsto P + C(c)$ preserves polynomial graph arc length. -/
@[simp, grind =]
theorem polyArcLength_add_C (a b : ℝ) (P : Polynomial ℝ) (c : ℝ) :
    polyArcLength a b (P + Polynomial.C c) = polyArcLength a b P := by
  simp [polyArcLength_def]

/-- Reflection $P \mapsto -P$ across the horizontal axis preserves polynomial graph arc length. -/
@[simp, grind =]
theorem polyArcLength_neg (a b : ℝ) (P : Polynomial ℝ) :
    polyArcLength a b (-P) = polyArcLength a b P := by
  simp [polyArcLength_def]

/-- Horizontal translation covariance: composing $P$ with $X + C(s)$ shifts the integration
interval from $[a, b]$ to $[a + s, b + s]$. -/
theorem polyArcLength_comp_add_C (a b s : ℝ) (P : Polynomial ℝ) :
    polyArcLength a b (P.comp (Polynomial.X + Polynomial.C s)) =
      polyArcLength (a + s) (b + s) P := by
  simp only [polyArcLength_def, Polynomial.derivative_comp, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact intervalIntegral.integral_comp_add_right
    (fun x ↦ Real.sqrt (1 + (P.derivative.eval x) ^ 2)) s

/-- Exact graph arc length of an affine polynomial $m X + c$ over $[a, b]$. -/
theorem polyArcLength_affine (a b m c : ℝ) :
    polyArcLength a b (Polynomial.C m * Polynomial.X + Polynomial.C c) =
      Real.sqrt (1 + m ^ 2) * (b - a) := by
  simp only [polyArcLength_def, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_C, mul_one, add_zero,
    Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- $L^1$-derivative stability of polynomial graph arc length on $[a, b]$ ($a \le b$):
$|\mathcal{L}_{[a, b]}(P) - \mathcal{L}_{[a, b]}(Q)| \le \int_a^b |P'(x) - Q'(x)|\,dx$. -/
theorem abs_polyArcLength_sub_le {a b : ℝ} (hab : a ≤ b) (P Q : Polynomial ℝ) :
    |polyArcLength a b P - polyArcLength a b Q| ≤
      ∫ x in a..b, |P.derivative.eval x - Q.derivative.eval x| := by
  rw [polyArcLength_def, polyArcLength_def,
    ← intervalIntegral.integral_sub (intervalIntegrable_arcLengthIntegrand a b P)
      (intervalIntegrable_arcLengthIntegrand a b Q)]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have hint1 : IntervalIntegrable
      (fun x ↦ |Real.sqrt (1 + (P.derivative.eval x) ^ 2) -
        Real.sqrt (1 + (Q.derivative.eval x) ^ 2)|) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hint2 : IntervalIntegrable
      (fun x ↦ |P.derivative.eval x - Q.derivative.eval x|) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  exact intervalIntegral.integral_mono_on hab hint1 hint2 fun x _ ↦
    abs_sqrt_one_add_sq_sub_le (P.derivative.eval x) (Q.derivative.eval x)

end PolyArcLength

/-! ### 2. Closed-Form Parabolic Arc-Length Primitive and Concrete Witnesses -/

section QuadArcLengthPrim

/-- Closed-form antiderivative $\mathcal{I}[b, c, z]$ of $z \mapsto \sqrt{1 + (b + 2 c z)^2}$,
with removable flat-curvature value $\sqrt{1 + b^2}\,z$ at $c = 0$ and closed formula
$((b + 2 c z)\sqrt{(b + 2 c z)^2 + 1} + \mathrm{arsinh}(b + 2 c z)) / (4 c)$ for $c \ne 0$. -/
@[expose] noncomputable def quadArcLengthPrim (b c z : ℝ) : ℝ :=
  if c = 0 then Real.sqrt (1 + b ^ 2) * z
  else ((b + 2 * c * z) * Real.sqrt ((b + 2 * c * z) ^ 2 + 1) +
    Real.arsinh (b + 2 * c * z)) / (4 * c)

/-- Definitional unfolding of `NumericalAnalysis.quadArcLengthPrim`. -/
theorem quadArcLengthPrim_def (b c z : ℝ) :
    quadArcLengthPrim b c z =
      if c = 0 then Real.sqrt (1 + b ^ 2) * z
      else ((b + 2 * c * z) * Real.sqrt ((b + 2 * c * z) ^ 2 + 1) +
        Real.arsinh (b + 2 * c * z)) / (4 * c) :=
  rfl

/-- Degenerate flat-curvature evaluation of `NumericalAnalysis.quadArcLengthPrim` at $c = 0$. -/
@[simp, grind =]
theorem quadArcLengthPrim_zero_right (b z : ℝ) :
    quadArcLengthPrim b 0 z = Real.sqrt (1 + b ^ 2) * z := by
  simp [quadArcLengthPrim_def]

/-- Evaluation of `NumericalAnalysis.quadArcLengthPrim` at $b = 0$ and $z = 0$ vanishes for every
quadratic coefficient $c \in \mathbb{R}$. -/
@[simp, grind =]
theorem quadArcLengthPrim_zero_left_zero (c : ℝ) :
    quadArcLengthPrim 0 c 0 = 0 := by
  by_cases hc : c = 0 <;> simp [quadArcLengthPrim_def, hc]

/-- Nonzero-curvature formula for `NumericalAnalysis.quadArcLengthPrim` when $c \ne 0$. -/
theorem quadArcLengthPrim_of_ne_zero {c : ℝ} (hc : c ≠ 0) (b z : ℝ) :
    quadArcLengthPrim b c z =
      ((b + 2 * c * z) * Real.sqrt ((b + 2 * c * z) ^ 2 + 1) +
        Real.arsinh (b + 2 * c * z)) / (4 * c) := by
  simp [quadArcLengthPrim_def, hc]

private lemma hasDerivAt_mul_sqrt_add_arsinh (u : ℝ) :
    HasDerivAt (fun t ↦ t * Real.sqrt (t ^ 2 + 1) + Real.arsinh t)
      (2 * Real.sqrt (1 + u ^ 2)) u := by
  have hpos : 0 < u ^ 2 + 1 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (1 : ℝ)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 1))
      (2 * u / (2 * Real.sqrt (u ^ 2 + 1))) u :=
    hsq.sqrt hpos.ne'
  have hprod : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (t ^ 2 + 1))
      (1 * Real.sqrt (u ^ 2 + 1) + u * (2 * u / (2 * Real.sqrt (u ^ 2 + 1)))) u :=
    (hasDerivAt_id u).mul hsqrt
  have hsum := hprod.add (Real.hasDerivAt_arsinh u)
  refine hsum.congr_deriv ?_
  rw [add_comm (u ^ 2) 1]
  have hspos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsne : Real.sqrt (1 + u ^ 2) ≠ 0 := hspos.ne'
  have hssq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  field_simp
  nlinarith

/-- For all $b, c, z \in \mathbb{R}$, the primitive $z \mapsto \mathcal{I}[b, c, z]$ has exact
derivative $\sqrt{1 + (b + 2 c z)^2}$ at $z$. -/
theorem hasDerivAt_quadArcLengthPrim (b c z : ℝ) :
    HasDerivAt (quadArcLengthPrim b c) (Real.sqrt (1 + (b + 2 * c * z) ^ 2)) z := by
  by_cases hc : c = 0
  · subst hc
    have hd : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + b ^ 2) * x)
        (Real.sqrt (1 + (b + 2 * 0 * z) ^ 2)) z := by
      simpa using (hasDerivAt_id z).const_mul (Real.sqrt (1 + b ^ 2))
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  · have hlin : HasDerivAt (fun x : ℝ ↦ b + 2 * c * x) (2 * c) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * c)).const_add b
    have hcomp : HasDerivAt
        (fun x : ℝ ↦ (b + 2 * c * x) * Real.sqrt ((b + 2 * c * x) ^ 2 + 1) +
          Real.arsinh (b + 2 * c * x))
        (2 * Real.sqrt (1 + (b + 2 * c * z) ^ 2) * (2 * c)) z := by
      simpa only [Function.comp_def] using
        (hasDerivAt_mul_sqrt_add_arsinh (b + 2 * c * z)).comp z hlin
    have hdiv := hcomp.div_const (4 * c)
    have hfun : quadArcLengthPrim b c =
        fun x ↦ ((b + 2 * c * x) * Real.sqrt ((b + 2 * c * x) ^ 2 + 1) +
          Real.arsinh (b + 2 * c * x)) / (4 * c) := by
      ext x
      exact quadArcLengthPrim_of_ne_zero hc b x
    rw [hfun]
    refine hdiv.congr_deriv ?_
    field_simp
    ring

/-- Closed-form evaluation of $\int_{a_1}^{a_2} \sqrt{1 + (b + 2 c x)^2}\,dx$ via
`NumericalAnalysis.quadArcLengthPrim`. -/
theorem integral_sqrt_one_add_linear_sq (a₁ a₂ b c : ℝ) :
    ∫ x in a₁..a₂, Real.sqrt (1 + (b + 2 * c * x) ^ 2) =
      quadArcLengthPrim b c a₂ - quadArcLengthPrim b c a₁ := by
  have hint : IntervalIntegrable
      (fun x ↦ Real.sqrt (1 + (b + 2 * c * x) ^ 2)) volume a₁ a₂ :=
    (by fun_prop : Continuous _).intervalIntegrable a₁ a₂
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_quadArcLengthPrim b c x) hint

/-- Closed-form graph arc length of a general quadratic polynomial
$P(X) = a_0 + b X + c X^2$ over $[x_1, x_2]$. -/
theorem polyArcLength_quadratic (x₁ x₂ a₀ b c : ℝ) :
    polyArcLength x₁ x₂
        (Polynomial.C a₀ + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2) =
      quadArcLengthPrim b c x₂ - quadArcLengthPrim b c x₁ := by
  rw [polyArcLength_def, ← integral_sqrt_one_add_linear_sq]
  congr 1 with x
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, zero_add, mul_one, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X]
  ring_nf

/-- Horizontal shift covariance of `NumericalAnalysis.quadArcLengthPrim` differences:
shifting $z \mapsto z + s$ while compensating $b \mapsto b - 2 c s$ leaves the definite increment
unchanged. -/
theorem quadArcLengthPrim_sub_shift (x₁ x₂ b c s : ℝ) :
    quadArcLengthPrim (b - 2 * c * s) c (x₂ + s) -
        quadArcLengthPrim (b - 2 * c * s) c (x₁ + s) =
      quadArcLengthPrim b c x₂ - quadArcLengthPrim b c x₁ := by
  rw [← integral_sqrt_one_add_linear_sq, ← integral_sqrt_one_add_linear_sq,
    ← intervalIntegral.integral_comp_add_right
      (fun x ↦ Real.sqrt (1 + ((b - 2 * c * s) + 2 * c * x) ^ 2)) s]
  congr 1 with x
  ring_nf

/-- Continuous flat-curvature limit: as $c \to 0$, the parabolic arc-length increment
$\mathcal{I}[b, c, x_2] - \mathcal{I}[b, c, x_1]$ converges to the affine chord length
$\sqrt{1 + b^2}\,(x_2 - x_1)$. -/
theorem tendsto_quadArcLengthPrim_sub_zero (x₁ x₂ b : ℝ) :
    Filter.Tendsto (fun c ↦ quadArcLengthPrim b c x₂ - quadArcLengthPrim b c x₁)
      (nhds 0) (nhds (Real.sqrt (1 + b ^ 2) * (x₂ - x₁))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let M : ℝ := max |x₁| |x₂|
  have hbound : ∀ c : ℝ,
      ‖(quadArcLengthPrim b c x₂ - quadArcLengthPrim b c x₁) -
          Real.sqrt (1 + b ^ 2) * (x₂ - x₁)‖ ≤
        (2 * |c| * M) * |x₂ - x₁| := by
    intro c
    have hconst : Real.sqrt (1 + b ^ 2) * (x₂ - x₁) =
        ∫ _ in x₁..x₂, Real.sqrt (1 + b ^ 2) := by
      simp [mul_comm]
    have hint : IntervalIntegrable
        (fun x ↦ Real.sqrt (1 + (b + 2 * c * x) ^ 2)) volume x₁ x₂ :=
      (by fun_prop : Continuous _).intervalIntegrable x₁ x₂
    rw [← integral_sqrt_one_add_linear_sq, hconst,
      ← intervalIntegral.integral_sub hint intervalIntegrable_const]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    have hx_mem : x ∈ uIcc x₁ x₂ := uIoc_subset_uIcc hx
    have hx_abs : |x| ≤ M := by
      rcases mem_uIcc.mp hx_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mpr ⟨by linarith [neg_abs_le x₁, le_max_left |x₁| |x₂|],
          by linarith [le_abs_self x₂, le_max_right |x₁| |x₂|]⟩
      · exact abs_le.mpr ⟨by linarith [neg_abs_le x₂, le_max_right |x₁| |x₂|],
          by linarith [le_abs_self x₁, le_max_left |x₁| |x₂|]⟩
    rw [Real.norm_eq_abs]
    calc
      |Real.sqrt (1 + (b + 2 * c * x) ^ 2) - Real.sqrt (1 + b ^ 2)|
          ≤ |(b + 2 * c * x) - b| := abs_sqrt_one_add_sq_sub_le (b + 2 * c * x) b
      _ = 2 * |c| * |x| := by
          have hsub : (b + 2 * c * x) - b = 2 * c * x := by ring
          rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * |c| * M := by gcongr
  have hlim : Filter.Tendsto (fun c : ℝ ↦ (2 * |c| * M) * |x₂ - x₁|) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun c : ℝ ↦ (2 * |c| * M) * |x₂ - x₁|) := by fun_prop
    simpa using hcont.tendsto 0
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

/-- Concrete affine witness: the graph of $P(X) = X$ over $[0, 1]$ has arc length $\sqrt{2}$. -/
theorem polyArcLength_X_zero_one :
    polyArcLength 0 1 Polynomial.X = Real.sqrt 2 := by
  have hX : (Polynomial.X : Polynomial ℝ) =
      Polynomial.C 1 * Polynomial.X + Polynomial.C 0 := by simp
  rw [hX, polyArcLength_affine]
  norm_num

/-- Concrete parabolic witness: the graph of $P(X) = X^2$ over $[0, 1 / 2]$ has exact arc length
$(\sqrt{2} + \mathrm{arsinh}(1)) / 4$. -/
theorem polyArcLength_X_sq_zero_half :
    polyArcLength 0 (1 / 2) (Polynomial.X ^ 2) =
      (Real.sqrt 2 + Real.arsinh 1) / 4 := by
  have hX2 : (Polynomial.X ^ 2 : Polynomial ℝ) =
      Polynomial.C 0 + Polynomial.C 0 * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 := by
    simp
  rw [hX2, polyArcLength_quadratic, quadArcLengthPrim_zero_left_zero, sub_zero,
    quadArcLengthPrim_of_ne_zero one_ne_zero]
  norm_num

end QuadArcLengthPrim

end NumericalAnalysis
