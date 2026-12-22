module

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic and Affine Lyapunov Weight Functions

This module develops the reusable real-analytic theory of the hyperbolic Lyapunov weight functions
$$h_+(\upsilon, \psi, x) = \sqrt{\upsilon}\,\cosh(\psi x) - \sinh(\psi x), \qquad
  h_-(\upsilon, \psi, x) = \sqrt{\upsilon}\,\cosh(\psi x) + \sinh(\psi x)$$
and the companion affine linear weight functions
$$w_+(\alpha, x) = 1 + \alpha x, \qquad w_-(\alpha, x) = 1 - \alpha x.$$
It establishes their symmetry and special values, factorization through $\cosh$ and $\tanh$,
strict positivity and strict convexity on symmetric intervals $[-L, L]$, coupled linear
differential equations, monotonicity regimes, ratio calculus and half-interval identities,
exact global suprema involving the principal Lambert $W$ constant $W_0(e^{-1}) / 2$, the
joint feasibility equivalence on $(\psi, \upsilon)$, and the analogous calculus for affine weights.

## Main declarations

* `Real.hyperbolicWeightPlus`, `Real.hyperbolicWeightMinus`, `Real.hyperbolicWeightPlus_def`,
  `Real.hyperbolicWeightMinus_def`: definitions and unfolding lemmas for $h_\pm(\upsilon, \psi, x)$.
* `Real.hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg`, `Real.hyperbolicWeightPlus_zero`,
  `Real.hyperbolicWeightMinus_zero`, `Real.hyperbolicWeightPlus_one`,
  `Real.hyperbolicWeightMinus_one`, `Real.hyperbolicWeightPlus_eq_cosh_mul`,
  `Real.hyperbolicWeightMinus_eq_cosh_mul`, `Real.hyperbolicWeightPlus_pos`,
  `Real.hyperbolicWeightMinus_pos`, `Real.hyperbolicWeightPlus_tanh_sq_self`,
  `Real.hyperbolicWeightMinus_tanh_sq_neg_self`,
  `Real.tendsto_hyperbolicWeightPlus_nhds_zero`,
  `Real.tendsto_hyperbolicWeightMinus_nhds_zero`: reflection symmetry, special values at $x = 0$
  and $\upsilon = 1$, hyperbolic factorization, positivity on $[-L, L]$, endpoint vanishing at
  $\upsilon = \tanh^2(\psi L)$, and small-exponent limits as $\psi \to 0$.
* `Real.hasDerivAt_hyperbolicWeightPlus`, `Real.hasDerivAt_hyperbolicWeightMinus`,
  `Real.deriv_hyperbolicWeightPlus`, `Real.deriv_hyperbolicWeightMinus`,
  `Real.deriv_hyperbolicWeightPlus_zero`, `Real.deriv_hyperbolicWeightMinus_zero`,
  `Real.contDiff_hyperbolicWeightPlus`, `Real.contDiff_hyperbolicWeightMinus`,
  `Real.continuous_hyperbolicWeightPlus`, `Real.continuous_hyperbolicWeightMinus`,
  `Real.iteratedDeriv_two_hyperbolicWeightPlus`, `Real.iteratedDeriv_two_hyperbolicWeightMinus`,
  `Real.strictConvexOn_hyperbolicWeightPlus`, `Real.strictConvexOn_hyperbolicWeightMinus`:
  smoothness, continuity, first and second derivatives, and strict convexity on $[-L, L]$.
* `Real.deriv_hyperbolicWeightPlus_eq_linear_comb`,
  `Real.deriv_hyperbolicWeightMinus_eq_linear_comb`,
  `Real.strictAntiOn_hyperbolicWeightPlus`, `Real.strictMonoOn_hyperbolicWeightMinus`:
  coupled linear ODE system and strict monotonicity on $[-L, L]$ for $\upsilon \le 1$.
* `Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_eq`,
  `Real.hasDerivAt_hyperbolicWeightPlus_div_hyperbolicWeightMinus`,
  `Real.deriv_hyperbolicWeightPlus_div_hyperbolicWeightMinus_neg`,
  `Real.strictAntiOn_hyperbolicWeightPlus_div_hyperbolicWeightMinus`,
  `Real.strictMonoOn_hyperbolicWeightMinus_div_hyperbolicWeightPlus`,
  `Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_Ioo`,
  `Real.hyperbolicWeightMinus_div_hyperbolicWeightPlus_Ioo`,
  `Real.hyperbolicWeightPlus_div_hyperbolicWeightMinus_half`:
  ratio calculus, monotonicity, open-interval bounds on $(0, L)$, and half-interval formula.
* `Real.sSup_div_one_add_exp_two_mul_eq`, `Real.lambertW_exp_neg_one_div_two_bounds`,
  `Real.sqrt_three_div_two_mul_tanh_one_sq_bounds`,
  `Real.half_mul_inv_tanh_sub_tanh_lt_half`, `Real.sSup_half_mul_inv_tanh_sub_tanh_eq`,
  `Real.sSup_hyperbolicWeight_ratio_eq_one`, `Real.exists_hyperbolicWeight_joint_iff`:
  global suprema, numerical enclosures of $W_0(e^{-1}) / 2$ and $\sqrt{\frac{3}{2}\tanh^2 1}$,
  and exact joint parameter feasibility.
* `Real.affineWeightPlus`, `Real.affineWeightMinus`, `Real.affineWeightPlus_def`,
  `Real.affineWeightMinus_def`, `Real.affineWeightPlus_zero`, `Real.affineWeightMinus_zero`,
  `Real.affineWeightPlus_pos`, `Real.affineWeightMinus_pos`,
  `Real.hasDerivAt_affineWeightPlus`, `Real.hasDerivAt_affineWeightMinus`,
  `Real.deriv_affineWeightPlus`, `Real.deriv_affineWeightMinus`,
  `Real.contDiff_affineWeightPlus`, `Real.contDiff_affineWeightMinus`,
  `Real.deriv_affineWeightPlus_eq_linear_comb`, `Real.deriv_affineWeightMinus_eq_linear_comb`:
  affine linear Lyapunov weights, positivity, derivatives, and coupled ODEs.

## References

* Martin Gugat, *New Lyapunov functions for systems with source terms*, arXiv:2410.00671 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Real

/-! ### Hyperbolic weight functions: definitions, basic identities, and positivity -/

/-- The forward hyperbolic Lyapunov weight function
$h_+(\upsilon, \psi, x) = \sqrt{\upsilon}\,\cosh(\psi x) - \sinh(\psi x)$. -/
def hyperbolicWeightPlus (υ ψ x : ℝ) : ℝ :=
  sqrt υ * cosh (ψ * x) - sinh (ψ * x)

/-- The backward hyperbolic Lyapunov weight function
$h_-(\upsilon, \psi, x) = \sqrt{\upsilon}\,\cosh(\psi x) + \sinh(\psi x)$. -/
def hyperbolicWeightMinus (υ ψ x : ℝ) : ℝ :=
  sqrt υ * cosh (ψ * x) + sinh (ψ * x)

/-- Definitional unfolding of `Real.hyperbolicWeightPlus`. -/
theorem hyperbolicWeightPlus_def (υ ψ x : ℝ) :
    hyperbolicWeightPlus υ ψ x = sqrt υ * cosh (ψ * x) - sinh (ψ * x) :=
  rfl

/-- Definitional unfolding of `Real.hyperbolicWeightMinus`. -/
theorem hyperbolicWeightMinus_def (υ ψ x : ℝ) :
    hyperbolicWeightMinus υ ψ x = sqrt υ * cosh (ψ * x) + sinh (ψ * x) :=
  rfl

/-- Reflection symmetry: `hyperbolicWeightMinus υ ψ x = hyperbolicWeightPlus υ ψ (-x)`. -/
@[simp low, grind =]
theorem hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg (υ ψ x : ℝ) :
    hyperbolicWeightMinus υ ψ x = hyperbolicWeightPlus υ ψ (-x) := by
  rw [hyperbolicWeightMinus_def, hyperbolicWeightPlus_def, mul_neg, cosh_neg, sinh_neg]
  ring

/-- Value of `Real.hyperbolicWeightPlus` at $x = 0$: $h_+(\upsilon, \psi, 0) = \sqrt{\upsilon}$. -/
@[simp, grind =]
theorem hyperbolicWeightPlus_zero (υ ψ : ℝ) :
    hyperbolicWeightPlus υ ψ 0 = sqrt υ := by
  simp [hyperbolicWeightPlus_def]

/-- Value of `Real.hyperbolicWeightMinus` at $x = 0$: $h_-(\upsilon, \psi, 0) = \sqrt{\upsilon}$. -/
@[simp, grind =]
theorem hyperbolicWeightMinus_zero (υ ψ : ℝ) :
    hyperbolicWeightMinus υ ψ 0 = sqrt υ := by
  rw [hyperbolicWeightMinus_def]
  simp

/-- Exponential specialization at $\upsilon = 1$: $h_+(1, \psi, x) = e^{-\psi x}$. -/
@[simp, grind =]
theorem hyperbolicWeightPlus_one (ψ x : ℝ) :
    hyperbolicWeightPlus 1 ψ x = exp (-(ψ * x)) := by
  rw [hyperbolicWeightPlus_def, sqrt_one, one_mul, cosh_sub_sinh]

/-- Exponential specialization at $\upsilon = 1$: $h_-(1, \psi, x) = e^{\psi x}$. -/
@[simp, grind =]
theorem hyperbolicWeightMinus_one (ψ x : ℝ) :
    hyperbolicWeightMinus 1 ψ x = exp (ψ * x) := by
  rw [hyperbolicWeightMinus_def, sqrt_one, one_mul, cosh_add_sinh]

/-- Hyperbolic tangent factorization of `Real.hyperbolicWeightPlus`:
$h_+(\upsilon, \psi, x) = \cosh(\psi x) (\sqrt{\upsilon} - \tanh(\psi x))$. -/
theorem hyperbolicWeightPlus_eq_cosh_mul (υ ψ x : ℝ) :
    hyperbolicWeightPlus υ ψ x = cosh (ψ * x) * (sqrt υ - tanh (ψ * x)) := by
  have hc : cosh (ψ * x) ≠ 0 := (cosh_pos (ψ * x)).ne'
  rw [hyperbolicWeightPlus_def, tanh_eq_sinh_div_cosh]
  field_simp [hc]

/-- Hyperbolic tangent factorization of `Real.hyperbolicWeightMinus`:
$h_-(\upsilon, \psi, x) = \cosh(\psi x) (\sqrt{\upsilon} + \tanh(\psi x))$. -/
theorem hyperbolicWeightMinus_eq_cosh_mul (υ ψ x : ℝ) :
    hyperbolicWeightMinus υ ψ x = cosh (ψ * x) * (sqrt υ + tanh (ψ * x)) := by
  have hc : cosh (ψ * x) ≠ 0 := (cosh_pos (ψ * x)).ne'
  rw [hyperbolicWeightMinus_def, tanh_eq_sinh_div_cosh]
  field_simp [hc]

private lemma abs_tanh_le_of_mem_Icc {ψ L x : ℝ} (hψ : 0 < ψ) (hx : x ∈ Icc (-L) L) :
    |tanh (ψ * x)| ≤ tanh (ψ * L) := by
  have h1 : -(ψ * L) ≤ ψ * x := by nlinarith [hx.1]
  have h2 : ψ * x ≤ ψ * L := by nlinarith [hx.2]
  have hle1 : -tanh (ψ * L) ≤ tanh (ψ * x) := by
    simpa [tanh_neg] using tanh_strictMono.monotone h1
  have hle2 : tanh (ψ * x) ≤ tanh (ψ * L) := tanh_strictMono.monotone h2
  exact abs_le.mpr ⟨hle1, hle2⟩

private lemma tanh_lt_sqrt_of_sq_lt {υ ψ L : ℝ} (hυ : tanh (ψ * L) ^ 2 < υ) :
    |tanh (ψ * L)| < sqrt υ := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg _) hυ

/-- Strict positivity of `Real.hyperbolicWeightPlus` on $[-L, L]$ when $L \ge 0$, $\psi > 0$,
and $\tanh^2(\psi L) < \upsilon$. -/
theorem hyperbolicWeightPlus_pos {υ ψ L x : ℝ} (hL : 0 ≤ L) (hψ : 0 < ψ)
    (hυ : tanh (ψ * L) ^ 2 < υ) (hx : x ∈ Icc (-L) L) :
    0 < hyperbolicWeightPlus υ ψ x := by
  have hsqrt : tanh (ψ * L) < sqrt υ := by
    have ht : 0 ≤ tanh (ψ * L) := tanh_nonneg_iff.mpr (mul_nonneg hψ.le hL)
    simpa [abs_of_nonneg ht] using tanh_lt_sqrt_of_sq_lt hυ
  have habs := abs_tanh_le_of_mem_Icc hψ hx
  have hsub : 0 < sqrt υ - tanh (ψ * x) := by linarith [(abs_le.mp habs).2]
  rw [hyperbolicWeightPlus_eq_cosh_mul]
  exact mul_pos (cosh_pos (ψ * x)) hsub

/-- Strict positivity of `Real.hyperbolicWeightMinus` on $[-L, L]$ when $L \ge 0$, $\psi > 0$,
and $\tanh^2(\psi L) < \upsilon$. -/
theorem hyperbolicWeightMinus_pos {υ ψ L x : ℝ} (hL : 0 ≤ L) (hψ : 0 < ψ)
    (hυ : tanh (ψ * L) ^ 2 < υ) (hx : x ∈ Icc (-L) L) :
    0 < hyperbolicWeightMinus υ ψ x := by
  have hneg : -x ∈ Icc (-L) L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg]
  exact hyperbolicWeightPlus_pos hL hψ hυ hneg

/-- Endpoint vanishing of `Real.hyperbolicWeightPlus` at the critical parameter threshold
$\upsilon = \tanh^2(\psi L)$ when $\psi \ge 0$ and $L \ge 0$:
$h_+(\tanh^2(\psi L), \psi, L) = 0$. -/
theorem hyperbolicWeightPlus_tanh_sq_self {ψ L : ℝ} (hψ : 0 ≤ ψ) (hL : 0 ≤ L) :
    hyperbolicWeightPlus (tanh (ψ * L) ^ 2) ψ L = 0 := by
  have ht : 0 ≤ tanh (ψ * L) := tanh_nonneg_iff.mpr (mul_nonneg hψ hL)
  rw [hyperbolicWeightPlus_eq_cosh_mul, sqrt_sq ht, sub_self, mul_zero]

/-- Endpoint vanishing of `Real.hyperbolicWeightMinus` at the critical parameter threshold
$\upsilon = \tanh^2(\psi L)$ when $\psi \ge 0$ and $L \ge 0$:
$h_-(\tanh^2(\psi L), \psi, -L) = 0$. -/
theorem hyperbolicWeightMinus_tanh_sq_neg_self {ψ L : ℝ} (hψ : 0 ≤ ψ) (hL : 0 ≤ L) :
    hyperbolicWeightMinus (tanh (ψ * L) ^ 2) ψ (-L) = 0 := by
  rw [hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg, neg_neg]
  exact hyperbolicWeightPlus_tanh_sq_self hψ hL

/-- Small-exponent limit of `Real.hyperbolicWeightPlus`: for all $\upsilon, x \in \mathbb{R}$,
$h_+(\upsilon, \psi, x) \to \sqrt{\upsilon}$ as $\psi \to 0$. -/
theorem tendsto_hyperbolicWeightPlus_nhds_zero (υ x : ℝ) :
    Tendsto (fun ψ ↦ hyperbolicWeightPlus υ ψ x) (𝓝 0) (𝓝 (sqrt υ)) := by
  have hcont : Continuous (fun ψ ↦ hyperbolicWeightPlus υ ψ x) := by
    simp_rw [hyperbolicWeightPlus_def]
    fun_prop
  simpa [hyperbolicWeightPlus_def] using hcont.tendsto (0 : ℝ)

/-- Small-exponent limit of `Real.hyperbolicWeightMinus`: for all $\upsilon, x \in \mathbb{R}$,
$h_-(\upsilon, \psi, x) \to \sqrt{\upsilon}$ as $\psi \to 0$. -/
theorem tendsto_hyperbolicWeightMinus_nhds_zero (υ x : ℝ) :
    Tendsto (fun ψ ↦ hyperbolicWeightMinus υ ψ x) (𝓝 0) (𝓝 (sqrt υ)) := by
  simp_rw [hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg]
  exact tendsto_hyperbolicWeightPlus_nhds_zero υ (-x)

/-! ### Smoothness, derivatives, strict convexity, coupled ODEs, and monotonicity -/

/-- Exact `HasDerivAt` formula for `Real.hyperbolicWeightPlus`. -/
theorem hasDerivAt_hyperbolicWeightPlus (υ ψ x : ℝ) :
    HasDerivAt (hyperbolicWeightPlus υ ψ) (ψ * (sqrt υ * sinh (ψ * x) - cosh (ψ * x))) x := by
  have hm : HasDerivAt (fun y ↦ ψ * y) ψ x := by
    simpa using (hasDerivAt_id x).const_mul ψ
  have hc : HasDerivAt (fun y ↦ cosh (ψ * y)) (sinh (ψ * x) * ψ) x :=
    (hasDerivAt_cosh (ψ * x)).comp x hm
  have hs : HasDerivAt (fun y ↦ sinh (ψ * y)) (cosh (ψ * x) * ψ) x :=
    (hasDerivAt_sinh (ψ * x)).comp x hm
  have hsub := (hc.const_mul (sqrt υ)).fun_sub hs
  have hfun : (fun y ↦ sqrt υ * cosh (ψ * y) - sinh (ψ * y)) = hyperbolicWeightPlus υ ψ := by
    ext y
    exact (hyperbolicWeightPlus_def υ ψ y).symm
  rw [hfun] at hsub
  convert hsub using 1
  ring

/-- Exact `HasDerivAt` formula for `Real.hyperbolicWeightMinus`. -/
theorem hasDerivAt_hyperbolicWeightMinus (υ ψ x : ℝ) :
    HasDerivAt (hyperbolicWeightMinus υ ψ) (ψ * (sqrt υ * sinh (ψ * x) + cosh (ψ * x))) x := by
  have hm : HasDerivAt (fun y ↦ ψ * y) ψ x := by
    simpa using (hasDerivAt_id x).const_mul ψ
  have hc : HasDerivAt (fun y ↦ cosh (ψ * y)) (sinh (ψ * x) * ψ) x :=
    (hasDerivAt_cosh (ψ * x)).comp x hm
  have hs : HasDerivAt (fun y ↦ sinh (ψ * y)) (cosh (ψ * x) * ψ) x :=
    (hasDerivAt_sinh (ψ * x)).comp x hm
  have hadd := (hc.const_mul (sqrt υ)).fun_add hs
  have hfun : (fun y ↦ sqrt υ * cosh (ψ * y) + sinh (ψ * y)) = hyperbolicWeightMinus υ ψ := by
    ext y
    exact (hyperbolicWeightMinus_def υ ψ y).symm
  rw [hfun] at hadd
  convert hadd using 1
  ring

/-- Derivative of `Real.hyperbolicWeightPlus`. -/
theorem deriv_hyperbolicWeightPlus (υ ψ x : ℝ) :
    deriv (hyperbolicWeightPlus υ ψ) x = ψ * (sqrt υ * sinh (ψ * x) - cosh (ψ * x)) :=
  (hasDerivAt_hyperbolicWeightPlus υ ψ x).deriv

/-- Derivative of `Real.hyperbolicWeightMinus`. -/
theorem deriv_hyperbolicWeightMinus (υ ψ x : ℝ) :
    deriv (hyperbolicWeightMinus υ ψ) x = ψ * (sqrt υ * sinh (ψ * x) + cosh (ψ * x)) :=
  (hasDerivAt_hyperbolicWeightMinus υ ψ x).deriv

/-- Origin derivative of `Real.hyperbolicWeightPlus`: $h_+'(\upsilon, \psi, 0) = -\psi$. -/
@[simp, grind =]
theorem deriv_hyperbolicWeightPlus_zero (υ ψ : ℝ) :
    deriv (hyperbolicWeightPlus υ ψ) 0 = -ψ := by
  simp [deriv_hyperbolicWeightPlus]

/-- Origin derivative of `Real.hyperbolicWeightMinus`: $h_-'(\upsilon, \psi, 0) = \psi$. -/
@[simp, grind =]
theorem deriv_hyperbolicWeightMinus_zero (υ ψ : ℝ) :
    deriv (hyperbolicWeightMinus υ ψ) 0 = ψ := by
  simp [deriv_hyperbolicWeightMinus]

/-- Smoothness (`ContDiff ℝ n`) of `Real.hyperbolicWeightPlus`. -/
@[fun_prop]
theorem contDiff_hyperbolicWeightPlus (υ ψ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (hyperbolicWeightPlus υ ψ) := by
  have hfun : hyperbolicWeightPlus υ ψ = fun x ↦ sqrt υ * cosh (ψ * x) - sinh (ψ * x) := by
    ext x
    exact hyperbolicWeightPlus_def υ ψ x
  rw [hfun]
  exact (contDiff_const.mul (contDiff_cosh.comp (contDiff_const.mul contDiff_id))).sub
    (contDiff_sinh.comp (contDiff_const.mul contDiff_id))

/-- Smoothness (`ContDiff ℝ n`) of `Real.hyperbolicWeightMinus`. -/
@[fun_prop]
theorem contDiff_hyperbolicWeightMinus (υ ψ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (hyperbolicWeightMinus υ ψ) := by
  have hfun : hyperbolicWeightMinus υ ψ = fun x ↦ sqrt υ * cosh (ψ * x) + sinh (ψ * x) := by
    ext x
    exact hyperbolicWeightMinus_def υ ψ x
  rw [hfun]
  exact (contDiff_const.mul (contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_sinh.comp (contDiff_const.mul contDiff_id))

/-- Continuity of `Real.hyperbolicWeightPlus`. -/
@[continuity, fun_prop]
theorem continuous_hyperbolicWeightPlus (υ ψ : ℝ) :
    Continuous (hyperbolicWeightPlus υ ψ) :=
  (contDiff_hyperbolicWeightPlus υ ψ (n := 0)).continuous

/-- Continuity of `Real.hyperbolicWeightMinus`. -/
@[continuity, fun_prop]
theorem continuous_hyperbolicWeightMinus (υ ψ : ℝ) :
    Continuous (hyperbolicWeightMinus υ ψ) :=
  (contDiff_hyperbolicWeightMinus υ ψ (n := 0)).continuous

/-- Second derivative of `Real.hyperbolicWeightPlus`:
$h_+''(\upsilon, \psi, x) = \psi^2 h_+(\upsilon, \psi, x)$. -/
theorem iteratedDeriv_two_hyperbolicWeightPlus (υ ψ x : ℝ) :
    iteratedDeriv 2 (hyperbolicWeightPlus υ ψ) x = ψ ^ 2 * hyperbolicWeightPlus υ ψ x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (hyperbolicWeightPlus υ ψ) =
      fun y ↦ ψ * (sqrt υ * sinh (ψ * y) - cosh (ψ * y)) := by
    ext y
    exact deriv_hyperbolicWeightPlus υ ψ y
  rw [hfun]
  have hm : HasDerivAt (fun y ↦ ψ * y) ψ x := by
    simpa using (hasDerivAt_id x).const_mul ψ
  have hs : HasDerivAt (fun y ↦ sinh (ψ * y)) (cosh (ψ * x) * ψ) x :=
    (hasDerivAt_sinh (ψ * x)).comp x hm
  have hc : HasDerivAt (fun y ↦ cosh (ψ * y)) (sinh (ψ * x) * ψ) x :=
    (hasDerivAt_cosh (ψ * x)).comp x hm
  have h2 : HasDerivAt (fun y ↦ ψ * (sqrt υ * sinh (ψ * y) - cosh (ψ * y)))
      (ψ * (sqrt υ * (cosh (ψ * x) * ψ) - sinh (ψ * x) * ψ)) x :=
    ((hs.const_mul (sqrt υ)).sub hc).const_mul ψ
  rw [h2.deriv, hyperbolicWeightPlus_def]
  ring

/-- Second derivative of `Real.hyperbolicWeightMinus`:
$h_-''(\upsilon, \psi, x) = \psi^2 h_-(\upsilon, \psi, x)$. -/
theorem iteratedDeriv_two_hyperbolicWeightMinus (υ ψ x : ℝ) :
    iteratedDeriv 2 (hyperbolicWeightMinus υ ψ) x = ψ ^ 2 * hyperbolicWeightMinus υ ψ x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (hyperbolicWeightMinus υ ψ) =
      fun y ↦ ψ * (sqrt υ * sinh (ψ * y) + cosh (ψ * y)) := by
    ext y
    exact deriv_hyperbolicWeightMinus υ ψ y
  rw [hfun]
  have hm : HasDerivAt (fun y ↦ ψ * y) ψ x := by
    simpa using (hasDerivAt_id x).const_mul ψ
  have hs : HasDerivAt (fun y ↦ sinh (ψ * y)) (cosh (ψ * x) * ψ) x :=
    (hasDerivAt_sinh (ψ * x)).comp x hm
  have hc : HasDerivAt (fun y ↦ cosh (ψ * y)) (sinh (ψ * x) * ψ) x :=
    (hasDerivAt_cosh (ψ * x)).comp x hm
  have h2 : HasDerivAt (fun y ↦ ψ * (sqrt υ * sinh (ψ * y) + cosh (ψ * y)))
      (ψ * (sqrt υ * (cosh (ψ * x) * ψ) + sinh (ψ * x) * ψ)) x :=
    ((hs.const_mul (sqrt υ)).add hc).const_mul ψ
  rw [h2.deriv, hyperbolicWeightMinus_def]
  ring

/-- Strict convexity of `Real.hyperbolicWeightPlus` on $[-L, L]$ when $L > 0$, $\psi > 0$, and
$\tanh^2(\psi L) < \upsilon$. -/
theorem strictConvexOn_hyperbolicWeightPlus {υ ψ L : ℝ} (hL : 0 < L) (hψ : 0 < ψ)
    (hυ : tanh (ψ * L) ^ 2 < υ) :
    StrictConvexOn ℝ (Icc (-L) L) (hyperbolicWeightPlus υ ψ) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Icc (-L) L)
    (contDiff_hyperbolicWeightPlus υ ψ (n := 0)).continuous.continuousOn fun x hx ↦ ?_
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_two_hyperbolicWeightPlus]
  exact mul_pos (sq_pos_of_pos hψ) (hyperbolicWeightPlus_pos hL.le hψ hυ hx)

/-- Strict convexity of `Real.hyperbolicWeightMinus` on $[-L, L]$ when $L > 0$, $\psi > 0$, and
$\tanh^2(\psi L) < \upsilon$. -/
theorem strictConvexOn_hyperbolicWeightMinus {υ ψ L : ℝ} (hL : 0 < L) (hψ : 0 < ψ)
    (hυ : tanh (ψ * L) ^ 2 < υ) :
    StrictConvexOn ℝ (Icc (-L) L) (hyperbolicWeightMinus υ ψ) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Icc (-L) L)
    (contDiff_hyperbolicWeightMinus υ ψ (n := 0)).continuous.continuousOn fun x hx ↦ ?_
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_two_hyperbolicWeightMinus]
  exact mul_pos (sq_pos_of_pos hψ) (hyperbolicWeightMinus_pos hL.le hψ hυ hx)

/-- Coupled ODE identity expressing `deriv (hyperbolicWeightPlus υ ψ) x` as a linear combination of
$h_+(\upsilon, \psi, x)$ and $h_-(\upsilon, \psi, x)$ for $\upsilon > 0$. -/
theorem deriv_hyperbolicWeightPlus_eq_linear_comb {υ : ℝ} (hυ : 0 < υ) (ψ x : ℝ) :
    deriv (hyperbolicWeightPlus υ ψ) x =
      -ψ * ((υ + 1) / (2 * sqrt υ)) * hyperbolicWeightPlus υ ψ x +
        ψ * ((υ - 1) / (2 * sqrt υ)) * hyperbolicWeightMinus υ ψ x := by
  have hs_ne : sqrt υ ≠ 0 := (sqrt_pos.mpr hυ).ne'
  have hsq : sqrt υ * sqrt υ = υ := mul_self_sqrt hυ.le
  rw [deriv_hyperbolicWeightPlus, hyperbolicWeightPlus_def, hyperbolicWeightMinus_def]
  field_simp [hs_ne]
  linear_combination 2 * ψ * sinh (ψ * x) * hsq

/-- Coupled ODE identity expressing `deriv (hyperbolicWeightMinus υ ψ) x` as a linear combination
of $h_+(\upsilon, \psi, x)$ and $h_-(\upsilon, \psi, x)$ for $\upsilon > 0$. -/
theorem deriv_hyperbolicWeightMinus_eq_linear_comb {υ : ℝ} (hυ : 0 < υ) (ψ x : ℝ) :
    deriv (hyperbolicWeightMinus υ ψ) x =
      -ψ * ((υ - 1) / (2 * sqrt υ)) * hyperbolicWeightPlus υ ψ x +
        ψ * ((υ + 1) / (2 * sqrt υ)) * hyperbolicWeightMinus υ ψ x := by
  have hs_ne : sqrt υ ≠ 0 := (sqrt_pos.mpr hυ).ne'
  have hsq : sqrt υ * sqrt υ = υ := mul_self_sqrt hυ.le
  rw [deriv_hyperbolicWeightMinus, hyperbolicWeightPlus_def, hyperbolicWeightMinus_def]
  field_simp [hs_ne]
  linear_combination 2 * ψ * sinh (ψ * x) * hsq

/-- Strict antitonicity of `Real.hyperbolicWeightPlus` on $[-L, L]$ when $L > 0$, $\psi > 0$,
$\tanh^2(\psi L) < \upsilon$, and $\upsilon \le 1$. -/
theorem strictAntiOn_hyperbolicWeightPlus {υ ψ L : ℝ} (hL : 0 < L) (hψ : 0 < ψ)
    (hυ_lo : tanh (ψ * L) ^ 2 < υ) (hυ_hi : υ ≤ 1) :
    StrictAntiOn (hyperbolicWeightPlus υ ψ) (Icc (-L) L) := by
  have hsqrt_le : sqrt υ ≤ 1 := sqrt_le_one.mpr hυ_hi
  have hsqrt_nonneg : 0 ≤ sqrt υ := sqrt_nonneg υ
  refine strictAntiOn_of_deriv_neg (convex_Icc (-L) L)
    (contDiff_hyperbolicWeightPlus υ ψ (n := 0)).continuous.continuousOn fun x hx ↦ ?_
  have hxIcc : x ∈ Icc (-L) L := interior_subset hx
  have hpos_x : 0 < hyperbolicWeightPlus υ ψ x := hyperbolicWeightPlus_pos hL.le hψ hυ_lo hxIcc
  rw [deriv_hyperbolicWeightPlus]
  have heq : ψ * (sqrt υ * sinh (ψ * x) - cosh (ψ * x)) =
      ψ * cosh (ψ * x) * (sqrt υ * tanh (ψ * x) - 1) := by
    have hc : cosh (ψ * x) ≠ 0 := (cosh_pos (ψ * x)).ne'
    rw [tanh_eq_sinh_div_cosh]
    field_simp [hc]
  rw [heq]
  have htanh_lt : tanh (ψ * x) < 1 := tanh_lt_one (ψ * x)
  have hneg_tanh : -1 < tanh (ψ * x) := neg_one_lt_tanh (ψ * x)
  have hmul_lt : sqrt υ * tanh (ψ * x) < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left htanh_lt.le hsqrt_nonneg,
      mul_le_mul_of_nonneg_left hneg_tanh.le hsqrt_nonneg, hpos_x]
  exact mul_neg_of_pos_of_neg (mul_pos hψ (cosh_pos (ψ * x))) (sub_neg.mpr hmul_lt)

/-- Strict monotonicity of `Real.hyperbolicWeightMinus` on $[-L, L]$ when $L > 0$, $\psi > 0$,
$\tanh^2(\psi L) < \upsilon$, and $\upsilon \le 1$. -/
theorem strictMonoOn_hyperbolicWeightMinus {υ ψ L : ℝ} (hL : 0 < L) (hψ : 0 < ψ)
    (hυ_lo : tanh (ψ * L) ^ 2 < υ) (hυ_hi : υ ≤ 1) :
    StrictMonoOn (hyperbolicWeightMinus υ ψ) (Icc (-L) L) := by
  intro x hx y hy hxy
  have hx' : -x ∈ Icc (-L) L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : -y ∈ Icc (-L) L := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg,
    hyperbolicWeightMinus_eq_hyperbolicWeightPlus_neg]
  exact strictAntiOn_hyperbolicWeightPlus hL hψ hυ_lo hυ_hi hy' hx' (neg_lt_neg hxy)

/-! ### Ratio calculus and half-interval identities -/

private lemma hyperbolicWeightMinus_ne_zero_iff (υ ψ x : ℝ) :
    hyperbolicWeightMinus υ ψ x ≠ 0 ↔ sqrt υ + tanh (ψ * x) ≠ 0 := by
  rw [hyperbolicWeightMinus_eq_cosh_mul]
  simp [(cosh_pos (ψ * x)).ne']

/-- Quotient identity expressing $h_+ / h_-$ directly in terms of $\sqrt{\upsilon}$ and
$\tanh(\psi x)$. -/
theorem hyperbolicWeightPlus_div_hyperbolicWeightMinus_eq_tanh (υ ψ x : ℝ) :
    hyperbolicWeightPlus υ ψ x / hyperbolicWeightMinus υ ψ x =
      (sqrt υ - tanh (ψ * x)) / (sqrt υ + tanh (ψ * x)) := by
  rw [hyperbolicWeightPlus_eq_cosh_mul, hyperbolicWeightMinus_eq_cosh_mul]
  exact mul_div_mul_left _ _ (cosh_pos (ψ * x)).ne'

/-- Quotient identity $h_+ / h_- = \frac{2\sqrt{\upsilon}}{\sqrt{\upsilon} + \tanh(\psi x)} - 1$
whenever the denominator $\sqrt{\upsilon} + \tanh(\psi x)$ is nonzero. -/
theorem hyperbolicWeightPlus_div_hyperbolicWeightMinus_eq {υ ψ x : ℝ}
    (hne : sqrt υ + tanh (ψ * x) ≠ 0) :
    hyperbolicWeightPlus υ ψ x / hyperbolicWeightMinus υ ψ x =
      2 * sqrt υ / (sqrt υ + tanh (ψ * x)) - 1 := by
  rw [hyperbolicWeightPlus_div_hyperbolicWeightMinus_eq_tanh]
  field_simp [hne]
  ring

/-- Derivative of the weight ratio $x \mapsto h_+(\upsilon, \psi, x) / h_-(\upsilon, \psi, x)$
where $h_-(\upsilon, \psi, x) \ne 0$. -/
theorem hasDerivAt_hyperbolicWeightPlus_div_hyperbolicWeightMinus {υ ψ x : ℝ}
    (hne : hyperbolicWeightMinus υ ψ x ≠ 0) :
    HasDerivAt (fun y ↦ hyperbolicWeightPlus υ ψ y / hyperbolicWeightMinus υ ψ y)
      (-2 * ψ * sqrt υ / hyperbolicWeightMinus υ ψ x ^ 2) x := by
  have hq := (hasDerivAt_hyperbolicWeightPlus υ ψ x).div
    (hasDerivAt_hyperbolicWeightMinus υ ψ x) hne
  convert hq using 1
  rw [hyperbolicWeightPlus_def, hyperbolicWeightMinus_def]
  have hpyth : cosh (ψ * x) ^ 2 - sinh (ψ * x) ^ 2 = 1 := cosh_sq_sub_sinh_sq (ψ * x)
  have hid : (ψ * (sqrt υ * sinh (ψ * x) - cosh (ψ * x))) *
      (sqrt υ * cosh (ψ * x) + sinh (ψ * x)) -
      (sqrt υ * cosh (ψ * x) - sinh (ψ * x)) *
      (ψ * (sqrt υ * sinh (ψ * x) + cosh (ψ * x))) =
      -2 * ψ * sqrt υ * (cosh (ψ * x) ^ 2 - sinh (ψ * x) ^ 2) := by
    ring
  rw [hid, hpyth, mul_one]

/-- Strict negativity of the derivative of $h_+ / h_-$ when $\upsilon > 0$, $\psi > 0$, and
$h_-(\upsilon, \psi, x) \ne 0$. -/
theorem deriv_hyperbolicWeightPlus_div_hyperbolicWeightMinus_neg {υ ψ x : ℝ}
    (hυ : 0 < υ) (hψ : 0 < ψ) (hne : hyperbolicWeightMinus υ ψ x ≠ 0) :
    deriv (fun y ↦ hyperbolicWeightPlus υ ψ y / hyperbolicWeightMinus υ ψ y) x < 0 := by
  rw [(hasDerivAt_hyperbolicWeightPlus_div_hyperbolicWeightMinus hne).deriv]
  exact div_neg_of_neg_of_pos (by nlinarith [sqrt_pos.mpr hυ]) (sq_pos_of_ne_zero hne)

/-- Strict antitonicity of $x \mapsto h_+(\upsilon, \psi, x) / h_-(\upsilon, \psi, x)$ on
$[-L, L]$ when $L > 0$, $\psi > 0$, and $\tanh^2(\psi L) < \upsilon$. -/
theorem strictAntiOn_hyperbolicWeightPlus_div_hyperbolicWeightMinus {υ ψ L : ℝ}
    (hL : 0 < L) (hψ : 0 < ψ) (hυ : tanh (ψ * L) ^ 2 < υ) :
    StrictAntiOn (fun x ↦ hyperbolicWeightPlus υ ψ x / hyperbolicWeightMinus υ ψ x)
      (Icc (-L) L) := by
  have hυ_pos : 0 < υ := lt_of_le_of_lt (sq_nonneg _) hυ
  have hcont : ContinuousOn
      (fun x ↦ hyperbolicWeightPlus υ ψ x / hyperbolicWeightMinus υ ψ x) (Icc (-L) L) := by
    intro x hx
    exact ((contDiff_hyperbolicWeightPlus υ ψ (n := 0)).continuous.continuousAt.div
      (contDiff_hyperbolicWeightMinus υ ψ (n := 0)).continuous.continuousAt
      (hyperbolicWeightMinus_pos hL.le hψ hυ hx).ne').continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc (-L) L) hcont fun x hx ↦ ?_
  have hx' : x ∈ Icc (-L) L := interior_subset hx
  exact deriv_hyperbolicWeightPlus_div_hyperbolicWeightMinus_neg hυ_pos hψ
    (hyperbolicWeightMinus_pos hL.le hψ hυ hx').ne'

/-- Strict monotonicity of $x \mapsto h_-(\upsilon, \psi, x) / h_+(\upsilon, \psi, x)$ on
$[-L, L]$ when $L > 0$, $\psi > 0$, and $\tanh^2(\psi L) < \upsilon$. -/
theorem strictMonoOn_hyperbolicWeightMinus_div_hyperbolicWeightPlus {υ ψ L : ℝ}
    (hL : 0 < L) (hψ : 0 < ψ) (hυ : tanh (ψ * L) ^ 2 < υ) :
    StrictMonoOn (fun x ↦ hyperbolicWeightMinus υ ψ x / hyperbolicWeightPlus υ ψ x)
      (Icc (-L) L) := by
  intro x hx y hy hxy
  have hx_pos : 0 < hyperbolicWeightPlus υ ψ x / hyperbolicWeightMinus υ ψ x :=
    div_pos (hyperbolicWeightPlus_pos hL.le hψ hυ hx)
      (hyperbolicWeightMinus_pos hL.le hψ hυ hx)
  have hy_pos : 0 < hyperbolicWeightPlus υ ψ y / hyperbolicWeightMinus υ ψ y :=
    div_pos (hyperbolicWeightPlus_pos hL.le hψ hυ hy)
      (hyperbolicWeightMinus_pos hL.le hψ hυ hy)
  have hanti :=
    strictAntiOn_hyperbolicWeightPlus_div_hyperbolicWeightMinus hL hψ hυ hx hy hxy
  simpa [inv_div] using inv_strictAnti₀ hy_pos hanti

/-- On the open half-interval $(0, L)$, the ratio $h_+(x) / h_-(x)$ satisfies
$0 < h_+(x) / h_-(x) < 1$ when $L > 0$, $\psi > 0$, and $\tanh^2(\psi L) < \upsilon$. -/
theorem hyperbolicWeightPlus_div_hyperbolicWeightMinus_Ioo {υ ψ L x : ℝ}
    (hL : 0 < L) (hψ : 0 < ψ) (hυ : tanh (ψ * L) ^ 2 < υ) (hx : x ∈ Ioo 0 L) :
    0 < hyperbolicWeightPlus υ ψ x / hyperbolicWeightMinus υ ψ x ∧
      hyperbolicWeightPlus υ ψ x / hyperbolicWeightMinus υ ψ x < 1 := by
  have hxIcc : x ∈ Icc (-L) L := ⟨by linarith [hx.1], hx.2.le⟩
  have h0Icc : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, hL.le⟩
  have hp : 0 < hyperbolicWeightPlus υ ψ x := hyperbolicWeightPlus_pos hL.le hψ hυ hxIcc
  have hm : 0 < hyperbolicWeightMinus υ ψ x := hyperbolicWeightMinus_pos hL.le hψ hυ hxIcc
  refine ⟨div_pos hp hm, ?_⟩
  have hanti :=
    strictAntiOn_hyperbolicWeightPlus_div_hyperbolicWeightMinus hL hψ hυ h0Icc hxIcc hx.1
  have hυ_pos : 0 < υ := lt_of_le_of_lt (sq_nonneg _) hυ
  have hs_ne : sqrt υ ≠ 0 := (sqrt_pos.mpr hυ_pos).ne'
  simpa [hyperbolicWeightPlus_zero, hyperbolicWeightMinus_zero, div_self hs_ne] using hanti

/-- On $(0, L)$, the reciprocal ratio satisfies
$h_-(x) / h_+(x) < (\sqrt{\upsilon} + \tanh(\psi L)) / (\sqrt{\upsilon} - \tanh(\psi L))$
when $L > 0$, $\psi > 0$, and $\tanh^2(\psi L) < \upsilon$. -/
theorem hyperbolicWeightMinus_div_hyperbolicWeightPlus_Ioo {υ ψ L x : ℝ}
    (hL : 0 < L) (hψ : 0 < ψ) (hυ : tanh (ψ * L) ^ 2 < υ) (hx : x ∈ Ioo 0 L) :
    hyperbolicWeightMinus υ ψ x / hyperbolicWeightPlus υ ψ x <
      (sqrt υ + tanh (ψ * L)) / (sqrt υ - tanh (ψ * L)) := by
  have hxIcc : x ∈ Icc (-L) L := ⟨by linarith [hx.1], hx.2.le⟩
  have hLIcc : L ∈ Icc (-L) L := ⟨by linarith, le_rfl⟩
  have hmono :=
    strictMonoOn_hyperbolicWeightMinus_div_hyperbolicWeightPlus hL hψ hυ hxIcc hLIcc hx.2
  dsimp only at hmono
  have hL_eq : hyperbolicWeightMinus υ ψ L / hyperbolicWeightPlus υ ψ L =
      (sqrt υ + tanh (ψ * L)) / (sqrt υ - tanh (ψ * L)) := by
    rw [hyperbolicWeightMinus_eq_cosh_mul, hyperbolicWeightPlus_eq_cosh_mul]
    exact mul_div_mul_left _ _ (cosh_pos (ψ * L)).ne'
  rwa [hL_eq] at hmono

private lemma tanh_half_eq_tanh_div_one_add_inv_cosh (θ : ℝ) :
    tanh (θ / 2) = tanh θ / (1 + 1 / cosh θ) := by
  set u : ℝ := θ / 2
  have hθ : θ = 2 * u := by dsimp [u]; ring
  have hcu : cosh u ≠ 0 := (cosh_pos u).ne'
  have hcθ : cosh θ ≠ 0 := (cosh_pos θ).ne'
  have hadd1 : cosh θ + 1 = 2 * cosh u ^ 2 := by
    rw [hθ, cosh_two_mul]
    linarith [cosh_sq_sub_sinh_sq u]
  have hsinh : sinh θ = 2 * sinh u * cosh u := by
    rw [hθ, sinh_two_mul]
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  have h1 : 1 + 1 / cosh θ = (cosh θ + 1) / cosh θ := by
    field_simp [hcθ]
  rw [h1, div_div_div_cancel_right₀ hcθ, hsinh, hadd1]
  field_simp [hcu]

/-- Half-interval ratio identity expressing $h_+(\upsilon, \psi, L/2) / h_-(\upsilon, \psi, L/2)$
in terms of $\cosh(\psi L)$ and $\tanh(\psi L)$. -/
theorem hyperbolicWeightPlus_div_hyperbolicWeightMinus_half (υ ψ L : ℝ) :
    hyperbolicWeightPlus υ ψ (L / 2) / hyperbolicWeightMinus υ ψ (L / 2) =
      (sqrt υ * (1 + 1 / cosh (ψ * L)) - tanh (ψ * L)) /
        (sqrt υ * (1 + 1 / cosh (ψ * L)) + tanh (ψ * L)) := by
  rw [hyperbolicWeightPlus_div_hyperbolicWeightMinus_eq_tanh,
    show ψ * (L / 2) = ψ * L / 2 by ring, tanh_half_eq_tanh_div_one_add_inv_cosh]
  set c : ℝ := 1 + 1 / cosh (ψ * L)
  have hc_pos : 0 < c := by
    have : 0 < 1 / cosh (ψ * L) := one_div_pos.mpr (cosh_pos (ψ * L))
    linarith
  have hnum : sqrt υ * c - tanh (ψ * L) = c * (sqrt υ - tanh (ψ * L) / c) := by
    field_simp [hc_pos.ne']
  have hden : sqrt υ * c + tanh (ψ * L) = c * (sqrt υ + tanh (ψ * L) / c) := by
    field_simp [hc_pos.ne']
  rw [hnum, hden, mul_div_mul_left _ _ hc_pos.ne']

/-! ### Global suprema and joint feasibility characterization -/

/-- Global supremum of $z / (1 + e^{2z})$ on $(0, \infty)$, attained at
$z = (1 + W_0(e^{-1})) / 2$ with value $W_0(e^{-1}) / 2$. -/
theorem sSup_div_one_add_exp_two_mul_eq :
    sSup ((fun z : ℝ ↦ z / (1 + exp (2 * z))) '' Ioi 0) = lambertW (exp (-1)) / 2 := by
  set W : ℝ := lambertW (exp (-1))
  have hW_pos : 0 < W := lambertW_pos (exp_pos (-1))
  have hW_eq : W * exp W = exp (-1) :=
    lambertW_mul_exp (by linarith [exp_pos (-1)])
  have hW_exp_add : W * exp (W + 1) = 1 := by
    calc W * exp (W + 1) = (W * exp W) * exp 1 := by rw [exp_add]; ring
      _ = exp (-1) * exp 1 := by rw [hW_eq]
      _ = 1 := by rw [← exp_add]; simp
  have hub : ∀ z : ℝ, z / (1 + exp (2 * z)) ≤ W / 2 := by
    intro z
    have htan : (2 * z - (W + 1)) + 1 ≤ exp (2 * z - (W + 1)) := add_one_le_exp _
    have hexp_eq : exp (2 * z - (W + 1)) = W * exp (2 * z) := by
      calc exp (2 * z - (W + 1))
          = (W * exp (W + 1)) * exp (2 * z - (W + 1)) := by rw [hW_exp_add, one_mul]
        _ = W * (exp (W + 1) * exp (2 * z - (W + 1))) := by ring
        _ = W * exp (2 * z) := by
          rw [← exp_add, show W + 1 + (2 * z - (W + 1)) = 2 * z by ring]
    have hlin : 2 * z ≤ W * (1 + exp (2 * z)) := by linarith
    have hden : 0 < 1 + exp (2 * z) := by positivity
    rw [div_le_iff₀ hden]
    linarith
  set z₀ : ℝ := (W + 1) / 2
  have hz₀_pos : 0 < z₀ := by positivity
  have hz₀_val : z₀ / (1 + exp (2 * z₀)) = W / 2 := by
    have h2z : 2 * z₀ = W + 1 := by dsimp [z₀]; ring
    rw [h2z]
    have hexp_W1 : exp (W + 1) = 1 / W := eq_div_of_mul_eq hW_pos.ne' (by linarith)
    rw [hexp_W1]
    have hW1 : W + 1 ≠ 0 := by linarith
    field_simp [hW_pos.ne', hW1]
    dsimp [z₀]
    ring
  have hmem : W / 2 ∈ (fun z : ℝ ↦ z / (1 + exp (2 * z))) '' Ioi 0 :=
    ⟨z₀, hz₀_pos, hz₀_val⟩
  have hbdd : BddAbove ((fun z : ℝ ↦ z / (1 + exp (2 * z))) '' Ioi 0) :=
    ⟨W / 2, fun y ⟨z, _, hz⟩ ↦ hz ▸ hub z⟩
  exact le_antisymm (csSup_le ⟨W / 2, hmem⟩ fun y ⟨z, _, hz⟩ ↦ hz ▸ hub z) (le_csSup hbdd hmem)

/-- Numerical enclosure $0.139 < W_0(e^{-1}) / 2 < 0.140$. -/
theorem lambertW_exp_neg_one_div_two_bounds :
    (0.139 : ℝ) < lambertW (exp (-1)) / 2 ∧ lambertW (exp (-1)) / 2 < 0.140 := by
  have hneg_ge : -exp (-1) ≤ exp (-1) := by linarith [exp_pos (-1)]
  have hexp_lo : (0.36787944116 : ℝ) < exp (-1) := exp_neg_one_gt_d9
  have hexp_hi : exp (-1) < (0.3678794412 : ℝ) := exp_neg_one_lt_d9
  have h278_exp : exp (0.278 : ℝ) ≤
      (∑ m ∈ Finset.range 3, (0.278 : ℝ) ^ m / m.factorial) +
        (0.278 : ℝ) ^ 3 * (3 + 1) / ((Nat.factorial 3 : ℝ) * 3) :=
    exp_bound' (x := 0.278) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  have h278_sum : (∑ m ∈ Finset.range 3, (0.278 : ℝ) ^ m / m.factorial) +
      (0.278 : ℝ) ^ 3 * (3 + 1) / ((Nat.factorial 3 : ℝ) * 3) < 1.3215 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h278_lt : (0.278 : ℝ) * exp (0.278 : ℝ) < exp (-1) := by
    have h1 : (0.278 : ℝ) * exp (0.278 : ℝ) < 0.278 * 1.3215 := by gcongr; linarith
    linarith
  have h280_exp : ∑ m ∈ Finset.range 3, (0.280 : ℝ) ^ m / m.factorial ≤ exp (0.280 : ℝ) :=
    sum_le_exp_of_nonneg (x := 0.280) (by norm_num) 3
  have h280_sum : (1.319 : ℝ) < ∑ m ∈ Finset.range 3, (0.280 : ℝ) ^ m / m.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h280_gt : exp (-1) < (0.280 : ℝ) * exp (0.280 : ℝ) := by
    have h1 : (0.280 : ℝ) * 1.319 < 0.280 * exp (0.280 : ℝ) := by gcongr; linarith
    linarith
  have hw_lo : (0.278 : ℝ) < lambertW (exp (-1)) := by
    by_contra hle
    push Not at hle
    have hmul := (lambertW_le_iff hneg_ge (by norm_num : (-1 : ℝ) ≤ 0.278)).mp hle
    linarith
  have hw_hi : lambertW (exp (-1)) < (0.280 : ℝ) := by
    by_contra hle
    push Not at hle
    have hmul := (le_lambertW_iff hneg_ge (by norm_num : (-1 : ℝ) ≤ 0.280)).mp hle
    linarith
  constructor <;> linarith

/-- Sharp 5-digit numerical enclosure $0.93275 < \sqrt{\frac{3}{2}\tanh^2 1} < 0.93276$. -/
theorem sqrt_three_div_two_mul_tanh_one_sq_bounds :
    (0.93275 : ℝ) < sqrt ((3 / 2) * tanh 1 ^ 2) ∧
      sqrt ((3 / 2) * tanh 1 ^ 2) < 0.93276 := by
  have he_pos : 0 < exp 1 := exp_pos 1
  have he2_pos : 0 < exp 1 ^ 2 + 1 := by positivity
  have htanh_eq : tanh 1 = (exp 1 ^ 2 - 1) / (exp 1 ^ 2 + 1) := by
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
    field_simp [he_pos.ne']
  have he_lo : (2.718281 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  have he_hi : exp 1 < (2.718282 : ℝ) := by linarith [exp_one_lt_d9]
  have he2_lo : (2.718281 : ℝ) ^ 2 < exp 1 ^ 2 := sq_lt_sq' (by linarith) he_lo
  have he2_hi : exp 1 ^ 2 < (2.718282 : ℝ) ^ 2 := sq_lt_sq' (by linarith) he_hi
  have ht_lo : (0.76159 : ℝ) < tanh 1 := by
    rw [htanh_eq, lt_div_iff₀ he2_pos]
    linarith
  have ht_hi : tanh 1 < (0.761595 : ℝ) := by
    rw [htanh_eq, div_lt_iff₀ he2_pos]
    linarith
  have ht2_lo : (0.76159 : ℝ) ^ 2 < tanh 1 ^ 2 := sq_lt_sq' (by linarith) ht_lo
  have ht2_hi : tanh 1 ^ 2 < (0.761595 : ℝ) ^ 2 := sq_lt_sq' (by linarith) ht_hi
  have hsq_lo : (0.93275 : ℝ) ^ 2 < (3 / 2) * tanh 1 ^ 2 := by linarith
  have hsq_hi : (3 / 2) * tanh 1 ^ 2 < (0.93276 : ℝ) ^ 2 := by linarith
  exact ⟨(lt_sqrt (by norm_num)).mpr hsq_lo, (sqrt_lt' (by norm_num)).mpr hsq_hi⟩

private lemma half_mul_inv_tanh_sub_tanh_eq_div_sinh (z : ℝ) :
    (z / 2) * (1 / tanh z - tanh z) = z / sinh (2 * z) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hsh : sinh z ≠ 0 := sinh_ne_zero.mpr hz
    have hch : cosh z ≠ 0 := (cosh_pos z).ne'
    have hpyth : cosh z ^ 2 - sinh z ^ 2 = 1 := cosh_sq_sub_sinh_sq z
    rw [tanh_eq_sinh_div_cosh, sinh_two_mul]
    field_simp [hsh, hch]
    rw [hpyth]

/-- Pointwise strict upper bound $\frac{z}{2}(\coth z - \tanh z) < \frac{1}{2}$ for $z > 0$. -/
theorem half_mul_inv_tanh_sub_tanh_lt_half {z : ℝ} (hz : 0 < z) :
    (z / 2) * (1 / tanh z - tanh z) < 1 / 2 := by
  rw [half_mul_inv_tanh_sub_tanh_eq_div_sinh]
  have h2z : 0 < 2 * z := by positivity
  have hsinh_gt : 2 * z < sinh (2 * z) := self_lt_sinh_iff.mpr h2z
  have hsinh_pos : 0 < sinh (2 * z) := h2z.trans hsinh_gt
  rw [div_lt_div_iff₀ hsinh_pos two_pos]
  linarith

private lemma tendsto_half_mul_inv_tanh_sub_tanh :
    Tendsto (fun z : ℝ ↦ (z / 2) * (1 / tanh z - tanh z)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hslope : Tendsto (fun u : ℝ ↦ sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
    have hs := (hasDerivAt_sinh 0).tendsto_slope
    have hfun : slope sinh 0 = fun t ↦ sinh t / t := by
      ext t
      simp [slope_def_field]
    rwa [hfun, cosh_zero] at hs
  have h2z : Tendsto (fun z : ℝ ↦ 2 * z) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun z : ℝ ↦ 2 * z) 0 := continuousAt_const.mul continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (mul_pos two_pos hz).ne'
  have hsinh2z : Tendsto (fun z : ℝ ↦ sinh (2 * z) / (2 * z)) (𝓝[>] 0) (𝓝 1) :=
    hslope.comp h2z
  have hinv : Tendsto (fun z : ℝ ↦ (2 * z) / sinh (2 * z)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := hsinh2z.inv₀ one_ne_zero
    simpa [inv_div] using h1
  have hhalf : Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * ((2 * z) / sinh (2 * z)))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.mul hinv
  refine hhalf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [half_mul_inv_tanh_sub_tanh_eq_div_sinh]
  ring

/-- Global supremum $\sup_{z > 0} \frac{z}{2}(\coth z - \tanh z) = \frac{1}{2}$. -/
theorem sSup_half_mul_inv_tanh_sub_tanh_eq :
    sSup ((fun z : ℝ ↦ (z / 2) * (1 / tanh z - tanh z)) '' Ioi 0) = 1 / 2 := by
  set S : Set ℝ := (fun z : ℝ ↦ (z / 2) * (1 / tanh z - tanh z)) '' Ioi 0
  have hne : S.Nonempty := ⟨(1 / 2) * (1 / tanh 1 - tanh 1), 1, zero_lt_one, rfl⟩
  have hbdd : BddAbove S :=
    ⟨1 / 2, fun y ⟨z, hz, hy⟩ ↦ hy ▸ (half_mul_inv_tanh_sub_tanh_lt_half hz).le⟩
  have hle : sSup S ≤ 1 / 2 :=
    csSup_le hne fun y ⟨z, hz, hy⟩ ↦ hy ▸ (half_mul_inv_tanh_sub_tanh_lt_half hz).le
  have hge : 1 / 2 ≤ sSup S := by
    refine le_of_tendsto tendsto_half_mul_inv_tanh_sub_tanh ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact le_csSup hbdd ⟨z, hz, rfl⟩
  exact le_antisymm hle hge

/-- Supremum of the endpoint weight ratio
$(\sqrt{\upsilon} - \tanh(\psi L)) / (\sqrt{\upsilon} + \tanh(\psi L))$ over the feasible region
$\psi > 0$, $\tanh^2(\psi L) < \upsilon < 1$ equals $1$ for any $L > 0$. -/
theorem sSup_hyperbolicWeight_ratio_eq_one {L : ℝ} (hL : 0 < L) :
    sSup ((fun p : ℝ × ℝ ↦ (sqrt p.2 - tanh (p.1 * L)) / (sqrt p.2 + tanh (p.1 * L))) ''
      { p | 0 < p.1 ∧ tanh (p.1 * L) ^ 2 < p.2 ∧ p.2 < 1 }) = 1 := by
  set D : Set (ℝ × ℝ) := { p | 0 < p.1 ∧ tanh (p.1 * L) ^ 2 < p.2 ∧ p.2 < 1 }
  set f : ℝ × ℝ → ℝ := fun p ↦ (sqrt p.2 - tanh (p.1 * L)) / (sqrt p.2 + tanh (p.1 * L))
  have ht1_sq : tanh (1 : ℝ) ^ 2 < 1 := by
    have h0 : 0 ≤ tanh 1 := tanh_nonneg_iff.mpr zero_le_one
    have h1 : tanh 1 < 1 := tanh_lt_one 1
    nlinarith
  have hp₀ : (1 / L, (tanh (1 : ℝ) ^ 2 + 1) / 2) ∈ D := by
    refine ⟨one_div_pos.mpr hL, ?_, ?_⟩
    · rw [one_div_mul_cancel hL.ne']
      linarith
    · linarith
  have hne : (f '' D).Nonempty := ⟨f _, _, hp₀, rfl⟩
  have hub : ∀ p ∈ D, f p ≤ 1 := by
    intro p hp
    have ht_pos : 0 < tanh (p.1 * L) := by
      simpa [tanh_zero] using tanh_strictMono (mul_pos hp.1 hL)
    have hsq_pos : 0 < sqrt p.2 := sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) hp.2.1)
    have hden_pos : 0 < sqrt p.2 + tanh (p.1 * L) := add_pos hsq_pos ht_pos
    dsimp [f]
    rw [div_le_one hden_pos]
    linarith
  have hbdd : BddAbove (f '' D) := ⟨1, fun y ⟨p, hp, hy⟩ ↦ hy ▸ hub p hp⟩
  have hle : sSup (f '' D) ≤ 1 := csSup_le hne fun y ⟨p, hp, hy⟩ ↦ hy ▸ hub p hp
  have hge : 1 ≤ sSup (f '' D) := by
    let g : ℝ → ℝ := fun ψ ↦ (sqrt (1 / 2) - tanh (ψ * L)) / (sqrt (1 / 2) + tanh (ψ * L))
    have hsqrt_half_pos : 0 < sqrt (1 / 2) := sqrt_pos.mpr (by norm_num)
    have hlim_tanh : Tendsto (fun ψ : ℝ ↦ tanh (ψ * L)) (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun ψ : ℝ ↦ ψ * L) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const L
      have hcomp := (continuous_tanh.continuousAt (x := 0)).tendsto.comp hmul
      rw [tanh_zero] at hcomp
      exact hcomp.mono_left nhdsWithin_le_nhds
    have hlim_g : Tendsto g (𝓝[>] 0) (𝓝 1) := by
      have hnum :
          Tendsto (fun ψ : ℝ ↦ sqrt (1 / 2) - tanh (ψ * L)) (𝓝[>] 0) (𝓝 (sqrt (1 / 2))) := by
        simpa using tendsto_const_nhds.sub hlim_tanh
      have hden :
          Tendsto (fun ψ : ℝ ↦ sqrt (1 / 2) + tanh (ψ * L)) (𝓝[>] 0) (𝓝 (sqrt (1 / 2))) := by
        simpa using tendsto_const_nhds.add hlim_tanh
      have hdiv := hnum.div hden hsqrt_half_pos.ne'
      rwa [div_self hsqrt_half_pos.ne'] at hdiv
    have hev_sq : ∀ᶠ ψ in 𝓝[>] (0 : ℝ), tanh (ψ * L) ^ 2 < 1 / 2 := by
      have hsq : Tendsto (fun ψ : ℝ ↦ tanh (ψ * L) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using hlim_tanh.pow 2
      exact hsq.eventually (Iio_mem_nhds (by norm_num))
    refine le_of_tendsto hlim_g ?_
    filter_upwards [self_mem_nhdsWithin, hev_sq] with ψ hψ hψsq
    have hmem : (ψ, (1 / 2 : ℝ)) ∈ D := ⟨hψ, hψsq, by norm_num⟩
    exact le_csSup hbdd ⟨(ψ, 1 / 2), hmem, rfl⟩
  exact le_antisymm hle hge

/-- Exact joint feasibility characterization for hyperbolic Lyapunov weights: for $L > 0$,
$M \in \mathbb{R}$, and $k \in \mathbb{R}$, there exist $\psi > 0$ and
$\upsilon \in (\tanh^2(\psi L), 1)$ satisfying both
$ML \le \frac{\psi L}{2}(\upsilon^{-1/2} - \upsilon^{1/2})$ and
$k^2 \le \frac{\sqrt{\upsilon} - \tanh(\psi L)}{\sqrt{\upsilon} + \tanh(\psi L)}$
if and only if $|k| < 1$ and $ML < \frac{1 - k^2}{2(1 + k^2)}$. -/
theorem exists_hyperbolicWeight_joint_iff {L M k : ℝ} (hL : 0 < L) :
    (∃ ψ > 0, ∃ υ ∈ Ioo (tanh (ψ * L) ^ 2) 1,
      M * L ≤ (ψ * L / 2) * (1 / sqrt υ - sqrt υ) ∧
        k ^ 2 ≤ (sqrt υ - tanh (ψ * L)) / (sqrt υ + tanh (ψ * L))) ↔
      |k| < 1 ∧ M * L < (1 - k ^ 2) / (2 * (1 + k ^ 2)) := by
  have hsq_abs_iff : ∀ x : ℝ, x ^ 2 < 1 ↔ |x| < 1 := fun x ↦ by
    rw [← sq_abs]
    constructor
    · intro h
      nlinarith [abs_nonneg x]
    · intro h
      nlinarith [abs_nonneg x]
  constructor
  · rintro ⟨ψ, hψ, υ, ⟨hυ_lo, _⟩, hM_le, hk_le⟩
    set z : ℝ := ψ * L
    set t : ℝ := tanh z
    set s : ℝ := sqrt υ
    have hz : 0 < z := mul_pos hψ hL
    have ht_pos : 0 < t := by
      simpa [t, tanh_zero] using tanh_strictMono hz
    have ht_lt_s : t < s := by
      have hlt := tanh_lt_sqrt_of_sq_lt hυ_lo
      have habs : |tanh z| = t := abs_of_pos ht_pos
      dsimp [s]
      linarith
    have hs_pos : 0 < s := ht_pos.trans ht_lt_s
    have hden_pos : 0 < s + t := add_pos hs_pos ht_pos
    have hk_lt_one : k ^ 2 < 1 := by
      have hfrac_lt : (s - t) / (s + t) < 1 := by
        rw [div_lt_one hden_pos]
        linarith
      exact lt_of_le_of_lt hk_le hfrac_lt
    have habs_k : |k| < 1 := (hsq_abs_iff k).mp hk_lt_one
    refine ⟨habs_k, ?_⟩
    have h1mk_pos : 0 < 1 - k ^ 2 := sub_pos.mpr hk_lt_one
    have h1pk_pos : 0 < 1 + k ^ 2 := by positivity
    set r : ℝ := (1 + k ^ 2) / (1 - k ^ 2)
    have hr_ge : 1 ≤ r := by
      rw [one_le_div h1mk_pos]
      linarith [sq_nonneg k]
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
    have hrt_le_s : r * t ≤ s := by
      have hk_mul : k ^ 2 * (s + t) ≤ s - t := (le_div_iff₀ hden_pos).mp hk_le
      have hmul : (1 + k ^ 2) * t ≤ s * (1 - k ^ 2) := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ h1mk_pos]
      exact hmul
    have hrt_pos : 0 < r * t := mul_pos hr_pos ht_pos
    have hinv_le : 1 / s - s ≤ 1 / (r * t) - r * t := by
      have h1 : 1 / s ≤ 1 / (r * t) := one_div_le_one_div_of_le hrt_pos hrt_le_s
      linarith
    have hr_sq_ge : 1 ≤ r ^ 2 := by nlinarith
    have hsub_le : 1 / t - r ^ 2 * t ≤ 1 / t - t := by
      have h1 : t ≤ r ^ 2 * t := by nlinarith
      linarith
    have h1_lt : (z / 2) * (1 / t - t) < 1 / 2 := half_mul_inv_tanh_sub_tanh_lt_half hz
    have hcalc : (z / 2) * (1 / (r * t) - r * t) = (1 / r) * ((z / 2) * (1 / t - r ^ 2 * t)) := by
      field_simp [hr_pos.ne', ht_pos.ne']
    have h2_le : (1 / r) * ((z / 2) * (1 / t - r ^ 2 * t)) ≤ (1 / r) * ((z / 2) * (1 / t - t)) := by
      gcongr
    have h3_lt : (1 / r) * ((z / 2) * (1 / t - t)) < (1 / r) * (1 / 2) :=
      mul_lt_mul_of_pos_left h1_lt (one_div_pos.mpr hr_pos)
    have hgoal_eq : (1 / r) * (1 / 2) = (1 - k ^ 2) / (2 * (1 + k ^ 2)) := by
      dsimp [r]
      field_simp [h1mk_pos.ne', h1pk_pos.ne']
    calc M * L ≤ (z / 2) * (1 / s - s) := hM_le
      _ ≤ (z / 2) * (1 / (r * t) - r * t) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (1 / r) * ((z / 2) * (1 / t - r ^ 2 * t)) := hcalc
      _ ≤ (1 / r) * ((z / 2) * (1 / t - t)) := h2_le
      _ < (1 / r) * (1 / 2) := h3_lt
      _ = (1 - k ^ 2) / (2 * (1 + k ^ 2)) := hgoal_eq
  · rintro ⟨habs_k, hM_lt⟩
    have hk_lt_one : k ^ 2 < 1 := (hsq_abs_iff k).mpr habs_k
    have h1mk_pos : 0 < 1 - k ^ 2 := sub_pos.mpr hk_lt_one
    have h1pk_pos : 0 < 1 + k ^ 2 := by positivity
    set r : ℝ := (1 + k ^ 2) / (1 - k ^ 2)
    have hr_ge : 1 ≤ r := by
      rw [one_le_div h1mk_pos]
      linarith [sq_nonneg k]
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
    have hr_bound_eq : (1 / r) * (1 / 2) = (1 - k ^ 2) / (2 * (1 + k ^ 2)) := by
      dsimp [r]
      field_simp [h1mk_pos.ne', h1pk_pos.ne']
    have hlim_tanh : Tendsto tanh (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto tanh (𝓝 0) (𝓝 0) := by
        simpa [tanh_zero] using (continuous_tanh.continuousAt (x := (0 : ℝ))).tendsto
      exact h.mono_left nhdsWithin_le_nhds
    let q : ℝ → ℝ := fun z ↦ (z / 2) * (1 / (r * tanh z) - r * tanh z)
    have hlim_q : Tendsto q (𝓝[>] 0) (𝓝 ((1 - k ^ 2) / (2 * (1 + k ^ 2)))) := by
      have hterm1 := tendsto_half_mul_inv_tanh_sub_tanh
      have hterm2 : Tendsto (fun z : ℝ ↦ (r ^ 2 - 1) * (z / 2) * tanh z) (𝓝[>] 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun z : ℝ ↦ (r ^ 2 - 1) * (z / 2) * tanh z) 0 := by
          fun_prop
        have h0 : (r ^ 2 - 1) * ((0 : ℝ) / 2) * tanh 0 = 0 := by simp
        simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hcomb : Tendsto
          (fun z : ℝ ↦ (1 / r) * ((z / 2) * (1 / tanh z - tanh z) -
            (r ^ 2 - 1) * (z / 2) * tanh z))
          (𝓝[>] 0) (𝓝 ((1 / r) * (1 / 2 - 0))) :=
        tendsto_const_nhds.mul (hterm1.sub hterm2)
      rw [sub_zero, hr_bound_eq] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have ht_pos : 0 < tanh z := by simpa [tanh_zero] using tanh_strictMono hz
      dsimp [q]
      field_simp [hr_pos.ne', ht_pos.ne']
      ring
    have hev_rt : ∀ᶠ z in 𝓝[>] (0 : ℝ), r * tanh z < 1 := by
      have hrt : Tendsto (fun z : ℝ ↦ r * tanh z) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hlim_tanh
      exact hrt.eventually (Iio_mem_nhds zero_lt_one)
    have hev_q : ∀ᶠ z in 𝓝[>] (0 : ℝ), M * L < q z :=
      hlim_q.eventually (Ioi_mem_nhds hM_lt)
    obtain ⟨z₀, ⟨hrt_lt, hq_gt⟩, hz₀_pos⟩ :=
      ((hev_rt.and hev_q).and self_mem_nhdsWithin).exists
    set s₀ : ℝ := r * tanh z₀
    have ht₀_pos : 0 < tanh z₀ := by simpa [tanh_zero] using tanh_strictMono hz₀_pos
    have hs₀_pos : 0 < s₀ := mul_pos hr_pos ht₀_pos
    have hcont_s : ContinuousAt (fun s : ℝ ↦ (z₀ / 2) * (1 / s - s)) s₀ := by
      have h1 : ContinuousAt (fun s : ℝ ↦ (1 : ℝ) / s - s) s₀ :=
        (continuousAt_const.div continuousAt_id hs₀_pos.ne').sub continuousAt_id
      exact continuousAt_const.mul h1
    have hev_s : ∀ᶠ s in 𝓝[>] s₀, M * L < (z₀ / 2) * (1 / s - s) :=
      (hcont_s.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hq_gt)
    have hIoo_mem : ∀ᶠ s in 𝓝[>] s₀, s ∈ Ioo s₀ 1 := Ioo_mem_nhdsGT hrt_lt
    obtain ⟨s, hs_mem, hs_gt⟩ := (hIoo_mem.and hev_s).exists
    have hs_lo : s₀ < s := hs_mem.1
    have hs_hi : s < 1 := hs_mem.2
    have hs_pos : 0 < s := hs₀_pos.trans hs_lo
    have ht_lt_s : tanh z₀ < s := by
      have h1 : tanh z₀ ≤ r * tanh z₀ := le_mul_of_one_le_left ht₀_pos.le hr_ge
      exact lt_of_le_of_lt h1 hs_lo
    refine ⟨z₀ / L, div_pos hz₀_pos hL, s ^ 2, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hL.ne']
      exact sq_lt_sq' (by linarith) ht_lt_s
    · nlinarith
    · rw [div_mul_cancel₀ _ hL.ne', sqrt_sq hs_pos.le]
      exact hs_gt.le
    · rw [div_mul_cancel₀ _ hL.ne', sqrt_sq hs_pos.le]
      have hden_pos : 0 < s + tanh z₀ := add_pos hs_pos ht₀_pos
      rw [le_div_iff₀ hden_pos]
      have hrt_le : r * tanh z₀ ≤ s := hs_lo.le
      have hmul : (1 + k ^ 2) * tanh z₀ ≤ s * (1 - k ^ 2) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1mk_pos] at hrt_le
        exact hrt_le
      linarith

/-! ### Affine linear Lyapunov weight functions -/

/-- The forward affine linear Lyapunov weight function $w_+(\alpha, x) = 1 + \alpha x$. -/
def affineWeightPlus (α x : ℝ) : ℝ :=
  1 + α * x

/-- The backward affine linear Lyapunov weight function $w_-(\alpha, x) = 1 - \alpha x$. -/
def affineWeightMinus (α x : ℝ) : ℝ :=
  1 - α * x

/-- Definitional unfolding of `Real.affineWeightPlus`. -/
theorem affineWeightPlus_def (α x : ℝ) : affineWeightPlus α x = 1 + α * x :=
  rfl

/-- Definitional unfolding of `Real.affineWeightMinus`. -/
theorem affineWeightMinus_def (α x : ℝ) : affineWeightMinus α x = 1 - α * x :=
  rfl

/-- Value of `Real.affineWeightPlus` at $x = 0$: $w_+(\alpha, 0) = 1$. -/
@[simp, grind =]
theorem affineWeightPlus_zero (α : ℝ) : affineWeightPlus α 0 = 1 := by
  simp [affineWeightPlus_def]

/-- Value of `Real.affineWeightMinus` at $x = 0$: $w_-(\alpha, 0) = 1$. -/
@[simp, grind =]
theorem affineWeightMinus_zero (α : ℝ) : affineWeightMinus α 0 = 1 := by
  simp [affineWeightMinus_def]

/-- Strict positivity of `Real.affineWeightPlus` on $[-L, L]$ when $\alpha \ge 0$ and
$\alpha L < 1$. -/
theorem affineWeightPlus_pos {α L x : ℝ} (hα : 0 ≤ α) (hL : α * L < 1) (hx : x ∈ Icc (-L) L) :
    0 < affineWeightPlus α x := by
  rw [affineWeightPlus_def]
  have h1 : -(α * L) ≤ α * x := by nlinarith [hx.1]
  linarith

/-- Strict positivity of `Real.affineWeightMinus` on $[-L, L]$ when $\alpha \ge 0$ and
$\alpha L < 1$. -/
theorem affineWeightMinus_pos {α L x : ℝ} (hα : 0 ≤ α) (hL : α * L < 1) (hx : x ∈ Icc (-L) L) :
    0 < affineWeightMinus α x := by
  rw [affineWeightMinus_def]
  have h1 : α * x ≤ α * L := by nlinarith [hx.2]
  linarith

/-- Exact `HasDerivAt` formula for `Real.affineWeightPlus`. -/
theorem hasDerivAt_affineWeightPlus (α x : ℝ) :
    HasDerivAt (affineWeightPlus α) α x := by
  have h : HasDerivAt (fun y ↦ 1 + α * y) α x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul α)
  have hfun : (fun y ↦ 1 + α * y) = affineWeightPlus α := by
    ext y
    exact (affineWeightPlus_def α y).symm
  rwa [hfun] at h

/-- Exact `HasDerivAt` formula for `Real.affineWeightMinus`. -/
theorem hasDerivAt_affineWeightMinus (α x : ℝ) :
    HasDerivAt (affineWeightMinus α) (-α) x := by
  have h : HasDerivAt (fun y ↦ 1 - α * y) (-α) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul α)
  have hfun : (fun y ↦ 1 - α * y) = affineWeightMinus α := by
    ext y
    exact (affineWeightMinus_def α y).symm
  rwa [hfun] at h

/-- Derivative of `Real.affineWeightPlus`. -/
theorem deriv_affineWeightPlus (α x : ℝ) : deriv (affineWeightPlus α) x = α :=
  (hasDerivAt_affineWeightPlus α x).deriv

/-- Derivative of `Real.affineWeightMinus`. -/
theorem deriv_affineWeightMinus (α x : ℝ) : deriv (affineWeightMinus α) x = -α :=
  (hasDerivAt_affineWeightMinus α x).deriv

/-- Smoothness (`ContDiff ℝ n`) of `Real.affineWeightPlus`. -/
@[fun_prop]
theorem contDiff_affineWeightPlus (α : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (affineWeightPlus α) := by
  have hfun : affineWeightPlus α = fun x ↦ 1 + α * x := by
    ext x
    exact affineWeightPlus_def α x
  rw [hfun]
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

/-- Smoothness (`ContDiff ℝ n`) of `Real.affineWeightMinus`. -/
@[fun_prop]
theorem contDiff_affineWeightMinus (α : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (affineWeightMinus α) := by
  have hfun : affineWeightMinus α = fun x ↦ 1 - α * x := by
    ext x
    exact affineWeightMinus_def α x
  rw [hfun]
  exact contDiff_const.sub (contDiff_const.mul contDiff_id)

/-- Coupled ODE identity for `Real.affineWeightPlus`:
$w_+'(\alpha, x) = \frac{\alpha}{2}(w_+(\alpha, x) + w_-(\alpha, x))$. -/
theorem deriv_affineWeightPlus_eq_linear_comb (α x : ℝ) :
    deriv (affineWeightPlus α) x = (α / 2) * (affineWeightPlus α x + affineWeightMinus α x) := by
  rw [deriv_affineWeightPlus, affineWeightPlus_def, affineWeightMinus_def]
  ring

/-- Coupled ODE identity for `Real.affineWeightMinus`:
$w_-'(\alpha, x) = -\frac{\alpha}{2}(w_+(\alpha, x) + w_-(\alpha, x))$. -/
theorem deriv_affineWeightMinus_eq_linear_comb (α x : ℝ) :
    deriv (affineWeightMinus α) x = -(α / 2) * (affineWeightPlus α x + affineWeightMinus α x) := by
  rw [deriv_affineWeightMinus, affineWeightPlus_def, affineWeightMinus_def]
  ring

end Real

