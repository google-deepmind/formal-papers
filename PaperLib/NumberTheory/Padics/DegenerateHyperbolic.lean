/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.StrictDeriv

/-!
# Degenerate Hyperbolic Functions on $p$-adic Fields

Defines the degenerate hyperbolic cosine $\cosh_\lambda(x : a)$, degenerate hyperbolic sine
$\sinh_\lambda(x : a)$, degenerate hyperbolic tangent $\tanh_\lambda(x : a)$, and degenerate
hyperbolic cotangent $\coth_\lambda(x : a)$ over a topological field $K$, and develops their
analytic theory over any complete ultrametric extension $K / \mathbb{Q}_p$ under standard Lean
axioms.

## Main declarations
* `Padic.degCosh`, `Padic.degSinh`, `Padic.degTanh`, `Padic.degCoth`: definitions, unfolding
  lemmas, parity, special values at $0$, and sum/difference decompositions.
* `Padic.mul_degLog_eq_degLog_one`, `Padic.degenerateExp_eq_exp_div_mul_degLog_one`: scaling
  identities connecting `Padic.degLog lam t` with `Padic.degLog 1 (lam * t)`.
* `Padic.degCosh_sq_sub_degSinh_sq`, `Padic.degCosh_ne_zero`, `Padic.degSinh_ne_zero`,
  `Padic.degCosh_two_mul`, `Padic.degSinh_two_mul`, `Padic.degCosh_add`, `Padic.degSinh_add`,
  `Padic.degCosh_eq_tsum`, `Padic.degSinh_eq_tsum`: fundamental, double-argument, addition, and
  Taylor series identities under the sharp condition `max ‖x‖ ‖lam‖ * ‖a‖ < Padic.expRadius p`.
* `Padic.contDiffOne_degCosh`, `Padic.contDiffOne_degSinh`, `Padic.padicDeriv_degCosh`,
  `Padic.padicDeriv_degSinh`, `Padic.padicDeriv_degCosh_zero`, `Padic.padicDeriv_degSinh_zero`:
  strict $C^1$ regularity and derivatives on $\mathbb{Z}_p$ under the sharp condition
  `max 1 ‖lam‖ * ‖a‖ < Padic.expRadius p` (covering both $1 \le \|\lambda\|$ and $\lambda = 0$).
* `Padic.tendsto_degCosh_zero`, `Padic.tendsto_degSinh_zero`, `Padic.tendsto_degTanh_zero`,
  `Padic.tendsto_degCoth_zero` and their punctured `𝓝[≠] 0` variants: classical limits as
  $\lambda \to 0$.
* `Padic.exists_degHyperbolic_witness_padicComplex_three`: concrete witness on $\mathbb{C}_3$.

## References

* Taekyun Kim, Dae San Kim, Hye Kyung Kim, *Some identities on degenerate hyperbolic functions
  arising from $p$-adic integrals on $\mathbb{Z}_p$*, arXiv:2303.02295 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Nat

namespace Padic

/-! ### 1. Definitions and basic algebraic properties -/

section Defs

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- The degenerate hyperbolic cosine
$\cosh_\lambda(x : a) = \frac{1}{2}\big(e_\lambda^x(a) + e_\lambda^{-x}(a)\big)$. -/
@[expose] noncomputable def degCosh (lam x a : K) : K :=
  (degenerateExp lam x a + degenerateExp lam (-x) a) / 2

/-- The degenerate hyperbolic sine
$\sinh_\lambda(x : a) = \frac{1}{2}\big(e_\lambda^x(a) - e_\lambda^{-x}(a)\big)$. -/
@[expose] noncomputable def degSinh (lam x a : K) : K :=
  (degenerateExp lam x a - degenerateExp lam (-x) a) / 2

/-- The degenerate hyperbolic tangent
$\tanh_\lambda(x : a) = \frac{\sinh_\lambda(x : a)}{\cosh_\lambda(x : a)}$. -/
@[expose] noncomputable def degTanh (lam x a : K) : K := degSinh lam x a / degCosh lam x a

/-- The degenerate hyperbolic cotangent
$\coth_\lambda(x : a) = \frac{\cosh_\lambda(x : a)}{\sinh_\lambda(x : a)}$. -/
@[expose] noncomputable def degCoth (lam x a : K) : K := degCosh lam x a / degSinh lam x a

/-- Definitional unfolding of `Padic.degCosh`. -/
theorem degCosh_def (lam x a : K) :
    degCosh lam x a = (degenerateExp lam x a + degenerateExp lam (-x) a) / 2 := rfl

/-- Definitional unfolding of `Padic.degSinh`. -/
theorem degSinh_def (lam x a : K) :
    degSinh lam x a = (degenerateExp lam x a - degenerateExp lam (-x) a) / 2 := rfl

/-- Definitional unfolding of `Padic.degTanh`. -/
theorem degTanh_def (lam x a : K) : degTanh lam x a = degSinh lam x a / degCosh lam x a := rfl

/-- Definitional unfolding of `Padic.degCoth`. -/
theorem degCoth_def (lam x a : K) : degCoth lam x a = degCosh lam x a / degSinh lam x a := rfl

@[simp, grind =] theorem degCosh_zero_arg [CharZero K] (lam a : K) :
    degCosh lam (0 : K) a = 1 := by simp [degCosh_def]

@[simp, grind =] theorem degSinh_zero_arg (lam a : K) :
    degSinh lam (0 : K) a = 0 := by simp [degSinh_def]

@[simp, grind =] theorem degTanh_zero_arg (lam a : K) :
    degTanh lam (0 : K) a = 0 := by simp [degTanh_def]

@[simp, grind =] theorem degCosh_zero_right [CharZero K] (lam x : K) :
    degCosh lam x (0 : K) = 1 := by simp [degCosh_def]

@[simp, grind =] theorem degSinh_zero_right (lam x : K) :
    degSinh lam x (0 : K) = 0 := by simp [degSinh_def]

@[simp, grind =] theorem degTanh_zero_right (lam x : K) :
    degTanh lam x (0 : K) = 0 := by simp [degTanh_def]

@[simp] theorem degCosh_neg (lam x a : K) : degCosh lam (-x) a = degCosh lam x a := by
  simp only [degCosh_def, neg_neg, add_comm]

@[simp] theorem degSinh_neg (lam x a : K) : degSinh lam (-x) a = -degSinh lam x a := by
  simp only [degSinh_def, neg_neg, ← neg_div]; congr 1; ring

@[simp] theorem degTanh_neg (lam x a : K) : degTanh lam (-x) a = -degTanh lam x a := by
  simp [degTanh_def, neg_div]

@[simp] theorem degCoth_neg (lam x a : K) : degCoth lam (-x) a = -degCoth lam x a := by
  simp [degCoth_def, div_neg]

@[simp] theorem degCosh_zero_left (x a : K) :
    degCosh (0 : K) x a = (exp (x * a) + exp (-x * a)) / 2 := by simp [degCosh_def]

@[simp] theorem degSinh_zero_left (x a : K) :
    degSinh (0 : K) x a = (exp (x * a) - exp (-x * a)) / 2 := by simp [degSinh_def]

/-- Sum decomposition $\cosh_\lambda(x : a) + \sinh_\lambda(x : a) = e_\lambda^x(a)$. -/
theorem degCosh_add_degSinh [CharZero K] (lam x a : K) :
    degCosh lam x a + degSinh lam x a = degenerateExp lam x a := by
  simp only [degCosh_def, degSinh_def]; ring

/-- Difference decomposition $\cosh_\lambda(x : a) - \sinh_\lambda(x : a) = e_\lambda^{-x}(a)$. -/
theorem degCosh_sub_degSinh [CharZero K] (lam x a : K) :
    degCosh lam x a - degSinh lam x a = degenerateExp lam (-x) a := by
  simp only [degCosh_def, degSinh_def]; ring

omit [TopologicalSpace K] in
private lemma degenerateDescFactorial_neg_arg (lam x : K) (m : ℕ) :
    degenerateDescFactorial lam (-x) m = (-1 : K) ^ m * degenerateDescFactorial (-lam) x m := by
  simpa only [neg_one_mul, neg_neg] using
    (pow_mul_degenerateDescFactorial (-1 : K) (-lam) x m).symm

/-- Reflection identity $e_\lambda^{-x}(a) = e_{-\lambda}^x(-a)$. -/
theorem degenerateExp_neg_arg_eq_neg_param (lam x a : K) :
    degenerateExp lam (-x) a = degenerateExp (-lam) x (-a) := by
  rw [degenerateExp_def, degenerateExp_def]
  exact tsum_congr fun m ↦ by rw [degenerateDescFactorial_neg_arg, neg_pow]; ring

end Defs

/-! ### 2. Scaling identities for `degLog` and norm-bound helpers -/

section Scaling

variable {p : ℕ} {K : Type*} [NormedField K]

/-- Convenience bridge: `‖x‖ ≤ ‖lam‖` and `‖lam * a‖ < expRadius p` imply the sharp bound
`max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p`. -/
theorem max_norm_mul_lt_of_norm_le {lam x a : K} (hx : ‖x‖ ≤ ‖lam‖)
    (ha : ‖lam * a‖ < expRadius p) : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p := by
  rwa [max_eq_right hx, ← norm_mul]

/-- Convenience bridge: `1 ≤ ‖lam‖` and `‖lam * a‖ < expRadius p` imply the sharp bound
`max 1 ‖lam‖ * ‖a‖ < expRadius p`. -/
theorem max_one_norm_mul_lt_of_one_le {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < expRadius p) : max 1 ‖lam‖ * ‖a‖ < expRadius p := by
  rwa [max_eq_right hlam, ← norm_mul]

/-- Scaling identity $\lambda\, L_\lambda(t) = L_1(\lambda t)$ whenever $\|\lambda t\| < 1$. -/
theorem mul_degLog_eq_degLog_one [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {lam t : K} (h : ‖lam * t‖ < 1) : lam * degLog lam t = degLog 1 (lam * t) := by
  have h1 : HasSum (fun k : ℕ ↦ (-1 : K) ^ k * (lam * t) ^ (k + 1) / ((k + 1 : ℕ) : K))
      (degLog 1 (lam * t)) :=
    hasSum_degLog (p := p) (lam := (1 : K)) (t := lam * t) (by rwa [one_mul])
  refine ((hasSum_degLog (p := p) h).mul_left lam |>.congr_fun fun k ↦ ?_).unique h1
  rw [neg_eq_neg_one_mul lam, mul_pow, mul_pow, pow_succ']
  ring

/-- Factorization $e_\lambda^x(t) = \exp\big(\frac{x}{\lambda} L_1(\lambda t)\big)$ for
$\lambda \neq 0$ under the sharp condition `max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p`. -/
theorem degenerateExp_eq_exp_div_mul_degLog_one [Fact p.Prime] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {lam x t : K} (hlam : lam ≠ 0)
    (h : max ‖x‖ ‖lam‖ * ‖t‖ < expRadius p) :
    degenerateExp lam x t = exp ((x / lam) * degLog 1 (lam * t)) := by
  have hlt : ‖lam * t‖ < 1 := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg t)).trans_lt h).trans
      expRadius_lt_one
  rw [degenerateExp_eq_exp_mul_degLog (p := p) h, ← mul_degLog_eq_degLog_one (p := p) hlt,
    ← mul_assoc, div_mul_cancel₀ _ hlam]

end Scaling

/-! ### 3. Ultrametric hyperbolic identities and Taylor series -/

section Identities

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit hp [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
private lemma max_norm_neg_mul_lt {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    max ‖-x‖ ‖lam‖ * ‖a‖ < expRadius p := by rwa [norm_neg]

omit hp [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
private lemma norm_mul_left_lt_of_max {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    ‖x * a‖ < expRadius p := by
  rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a)).trans_lt h

omit hp [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
private lemma norm_mul_right_lt_of_max {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    ‖lam * a‖ < expRadius p := by
  rw [norm_mul]; exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a)).trans_lt h

private lemma degExp_mul_neg_eq_one {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degenerateExp lam x a * degenerateExp lam (-x) a = 1 := by
  rw [degenerateExp_neg (p := p) h, mul_inv_cancel₀ (degenerateExp_ne_zero (p := p) h)]

/-- Fundamental hyperbolic identity $\cosh_\lambda^2(x : a) - \sinh_\lambda^2(x : a) = 1$. -/
theorem degCosh_sq_sub_degSinh_sq {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degCosh lam x a ^ 2 - degSinh lam x a ^ 2 = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hprod := degExp_mul_neg_eq_one (p := p) h
  simp only [degCosh_def, degSinh_def]; linear_combination hprod

/-- Nonvanishing of $\cosh_\lambda(x : a)$ for odd primes `p ≠ 2`. -/
theorem degCosh_ne_zero (hp2 : p ≠ 2) {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degCosh lam x a ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hz : ‖x * degLog lam a‖ < expRadius p := by
    rw [norm_mul, norm_degLog_eq (norm_mul_right_lt_of_max h), ← norm_mul]
    exact norm_mul_left_lt_of_max h
  rw [degCosh_def, degenerateExp_eq_exp_mul_degLog (p := p) h,
    degenerateExp_eq_exp_mul_degLog (p := p) (max_norm_neg_mul_lt h), neg_mul]
  exact div_ne_zero (exp_add_exp_neg_ne_zero hp2 hz) two_ne_zero

/-- Nonvanishing of $\sinh_\lambda(x : a)$ for `x ≠ 0` and `a ≠ 0`. -/
theorem degSinh_ne_zero {lam x a : K} (hx0 : x ≠ 0) (ha0 : a ≠ 0)
    (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) : degSinh lam x a ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hlam_a := norm_mul_right_lt_of_max h
  have hz : ‖x * degLog lam a‖ < expRadius p := by
    rw [norm_mul, norm_degLog_eq hlam_a, ← norm_mul]; exact norm_mul_left_lt_of_max h
  have hz0 : x * degLog lam a ≠ 0 := mul_ne_zero hx0 (degLog_ne_zero ha0 hlam_a)
  rw [degSinh_def, degenerateExp_eq_exp_mul_degLog (p := p) h,
    degenerateExp_eq_exp_mul_degLog (p := p) (max_norm_neg_mul_lt h), neg_mul]
  exact div_ne_zero (exp_sub_exp_neg_ne_zero hz0 hz) two_ne_zero

/-- Double-argument identity $\cosh_\lambda(2x : a) = 2\cosh_\lambda^2(x : a) - 1$. -/
theorem degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one {lam x a : K}
    (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degCosh lam (2 * x) a = 2 * degCosh lam x a ^ 2 - 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hneg := max_norm_neg_mul_lt h
  have h2x : degenerateExp lam (2 * x) a = degenerateExp lam x a ^ 2 := by
    rw [two_mul, degenerateExp_add (p := p) h h, sq]
  have hn2x : degenerateExp lam (-(2 * x)) a = degenerateExp lam (-x) a ^ 2 := by
    rw [show -(2 * x) = (-x) + (-x) by ring, degenerateExp_add (p := p) hneg hneg, sq]
  have hprod := degExp_mul_neg_eq_one (p := p) h
  rw [degCosh_def, degCosh_def, h2x, hn2x]; linear_combination -hprod

/-- Double-argument identity $\cosh_\lambda(2x : a) = 1 + 2\sinh_\lambda^2(x : a)$. -/
theorem degCosh_two_mul_eq_one_add_two_mul_degSinh_sq {lam x a : K}
    (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degCosh lam (2 * x) a = 1 + 2 * degSinh lam x a ^ 2 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  linear_combination degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one (p := p) h +
    2 * degCosh_sq_sub_degSinh_sq (p := p) h

/-- Combined double-argument formula
$\cosh_\lambda(2x : a) = 2\cosh_\lambda^2(x : a) - 1 = 1 + 2\sinh_\lambda^2(x : a)$. -/
theorem degCosh_two_mul {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degCosh lam (2 * x) a = 2 * degCosh lam x a ^ 2 - 1 ∧
      2 * degCosh lam x a ^ 2 - 1 = 1 + 2 * degSinh lam x a ^ 2 :=
  ⟨degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one h,
    (degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one h).symm.trans
      (degCosh_two_mul_eq_one_add_two_mul_degSinh_sq h)⟩

/-- Double-argument identity
$\sinh_\lambda(2x : a) = 2\sinh_\lambda(x : a)\cosh_\lambda(x : a)$. -/
theorem degSinh_two_mul {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degSinh lam (2 * x) a = 2 * degSinh lam x a * degCosh lam x a := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hneg := max_norm_neg_mul_lt h
  have h2x : degenerateExp lam (2 * x) a = degenerateExp lam x a ^ 2 := by
    rw [two_mul, degenerateExp_add (p := p) h h, sq]
  have hn2x : degenerateExp lam (-(2 * x)) a = degenerateExp lam (-x) a ^ 2 := by
    rw [show -(2 * x) = (-x) + (-x) by ring, degenerateExp_add (p := p) hneg hneg, sq]
  rw [degSinh_def, degSinh_def, degCosh_def, h2x, hn2x]; ring

/-- Addition formula
$\cosh_\lambda(x + y : a) = \cosh_\lambda(x : a)\cosh_\lambda(y : a) +
\sinh_\lambda(x : a)\sinh_\lambda(y : a)$. -/
theorem degCosh_add {lam x y a : K} (hx : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p)
    (hy : max ‖y‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degCosh lam (x + y) a =
      degCosh lam x a * degCosh lam y a + degSinh lam x a * degSinh lam y a := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have h1 := degenerateExp_add (p := p) hx hy
  have h2 : degenerateExp lam (-(x + y)) a = degenerateExp lam (-x) a * degenerateExp lam (-y) a :=
    by rw [neg_add, degenerateExp_add (p := p) (max_norm_neg_mul_lt hx) (max_norm_neg_mul_lt hy)]
  rw [degCosh_def, degCosh_def, degCosh_def, degSinh_def, degSinh_def, h1, h2]; ring

/-- Addition formula
$\sinh_\lambda(x + y : a) = \sinh_\lambda(x : a)\cosh_\lambda(y : a) +
\cosh_\lambda(x : a)\sinh_\lambda(y : a)$. -/
theorem degSinh_add {lam x y a : K} (hx : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p)
    (hy : max ‖y‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degSinh lam (x + y) a =
      degSinh lam x a * degCosh lam y a + degCosh lam x a * degSinh lam y a := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have h1 := degenerateExp_add (p := p) hx hy
  have h2 : degenerateExp lam (-(x + y)) a = degenerateExp lam (-x) a * degenerateExp lam (-y) a :=
    by rw [neg_add, degenerateExp_add (p := p) (max_norm_neg_mul_lt hx) (max_norm_neg_mul_lt hy)]
  rw [degSinh_def, degSinh_def, degCosh_def, degCosh_def, degSinh_def, h1, h2]; ring

/-- Taylor series expansion
$\cosh_\lambda(x : a) = \frac{1}{2}\sum_{m=0}^\infty \big((x)_{m, \lambda} + (-1)^m
(x)_{m, -\lambda}\big) \frac{a^m}{m!}$. -/
theorem degCosh_eq_tsum {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degCosh lam x a = ∑' m : ℕ,
      ((degenerateDescFactorial lam x m + (-1 : K) ^ m * degenerateDescFactorial (-lam) x m) / 2) *
        (a ^ m / (m.factorial : K)) := by
  have h1 := hasSum_degenerateExp (p := p) h
  have h2 := hasSum_degenerateExp (p := p) (max_norm_neg_mul_lt h)
  rw [degCosh_def, ← ((h1.add h2).div_const 2).tsum_eq]
  exact tsum_congr fun m ↦ by rw [degenerateDescFactorial_neg_arg]; ring

/-- Taylor series expansion
$\sinh_\lambda(x : a) = \frac{1}{2}\sum_{m=0}^\infty \big((x)_{m, \lambda} - (-1)^m
(x)_{m, -\lambda}\big) \frac{a^m}{m!}$. -/
theorem degSinh_eq_tsum {lam x a : K} (h : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p) :
    degSinh lam x a = ∑' m : ℕ,
      ((degenerateDescFactorial lam x m - (-1 : K) ^ m * degenerateDescFactorial (-lam) x m) / 2) *
        (a ^ m / (m.factorial : K)) := by
  have h1 := hasSum_degenerateExp (p := p) h
  have h2 := hasSum_degenerateExp (p := p) (max_norm_neg_mul_lt h)
  rw [degSinh_def, ← ((h1.sub h2).div_const 2).tsum_eq]
  exact tsum_congr fun m ↦ by rw [degenerateDescFactorial_neg_arg]; ring

/-! ### 4. Strict $C^1$ regularity and derivatives on $\mathbb{Z}_p$ -/

omit hp [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
private lemma degExp_conv_of_max_one_lt {lam a : K} (h : max 1 ‖lam‖ * ‖a‖ < expRadius p) :
    max 1 (max ‖(0 : K)‖ ‖lam‖) * ‖a‖ < expRadius p := by
  rwa [norm_zero, max_eq_right (norm_nonneg lam)]

private lemma contDiffOne_degenerateExp_and_neg {lam a : K}
    (h : max 1 ‖lam‖ * ‖a‖ < expRadius p) :
    PadicInt.ContDiffOne
        (fun x : ℤ_[p] ↦ degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) ∧
      PadicInt.ContDiffOne
        (fun x : ℤ_[p] ↦ degenerateExp lam (-(algebraMap ℚ_[p] K (x : ℚ_[p]))) a) := by
  have hc1 : PadicInt.ContDiffOne
      (fun x : ℤ_[p] ↦ degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) := by
    simpa only [zero_add] using
      contDiffOne_degenerateExp_add (p := p) (degExp_conv_of_max_one_lt h)
  refine ⟨hc1, ?_⟩
  simpa only [PadicInt.coe_neg, map_neg] using hc1.comp_neg

private lemma padicDeriv_degenerateExp_and_neg {lam a : K}
    (h : max 1 ‖lam‖ * ‖a‖ < expRadius p) (x : ℤ_[p]) :
    PadicInt.padicDeriv
        (fun y : ℤ_[p] ↦ degenerateExp lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) x =
      degLog lam a * degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a ∧
    PadicInt.padicDeriv
        (fun y : ℤ_[p] ↦ degenerateExp lam (-(algebraMap ℚ_[p] K (y : ℚ_[p]))) a) x =
      -(degLog lam a * degenerateExp lam (-(algebraMap ℚ_[p] K (x : ℚ_[p]))) a) := by
  have hconv := degExp_conv_of_max_one_lt h
  obtain ⟨hc1, _⟩ := contDiffOne_degenerateExp_and_neg (p := p) h
  have hd : ∀ z : ℤ_[p], PadicInt.padicDeriv
      (fun y : ℤ_[p] ↦ degenerateExp lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) z =
      degLog lam a * degenerateExp lam (algebraMap ℚ_[p] K (z : ℚ_[p])) a :=
    fun z ↦ by simpa only [zero_add] using padicDeriv_degenerateExp_add (p := p) hconv z
  refine ⟨hd x, ?_⟩
  simpa only [PadicInt.coe_neg, map_neg, hd (-x)] using hc1.padicDeriv_comp_neg x

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma degCosh_fun_eq (lam a : K) :
    (fun y : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) =
      (2 : ℚ_[p])⁻¹ • ((fun y : ℤ_[p] ↦
        degenerateExp lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) +
        fun y : ℤ_[p] ↦ degenerateExp lam (-(algebraMap ℚ_[p] K (y : ℚ_[p]))) a) := by
  ext y
  simp only [Pi.smul_apply, Pi.add_apply, Algebra.smul_def, map_inv₀, map_ofNat, degCosh_def,
    div_eq_inv_mul]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma degSinh_fun_eq (lam a : K) :
    (fun y : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) =
      (2 : ℚ_[p])⁻¹ • ((fun y : ℤ_[p] ↦
        degenerateExp lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) -
        fun y : ℤ_[p] ↦ degenerateExp lam (-(algebraMap ℚ_[p] K (y : ℚ_[p]))) a) := by
  ext y
  simp only [Pi.smul_apply, Pi.sub_apply, Algebra.smul_def, map_inv₀, map_ofNat, degSinh_def,
    div_eq_inv_mul]

/-- Strict $C^1$ regularity of $x \mapsto \cosh_\lambda(x : a)$ on $\mathbb{Z}_p$ under the sharp
condition `max 1 ‖lam‖ * ‖a‖ < expRadius p` (covering both `1 ≤ ‖lam‖` and `lam = 0`). -/
theorem contDiffOne_degCosh {lam a : K} (h : max 1 ‖lam‖ * ‖a‖ < expRadius p) :
    PadicInt.ContDiffOne
      (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) := by
  obtain ⟨hc1, hc2⟩ := contDiffOne_degenerateExp_and_neg (p := p) h
  rw [degCosh_fun_eq]
  exact (hc1.add hc2).smul (2 : ℚ_[p])⁻¹

/-- Strict $C^1$ regularity of $x \mapsto \sinh_\lambda(x : a)$ on $\mathbb{Z}_p$ under the sharp
condition `max 1 ‖lam‖ * ‖a‖ < expRadius p` (covering both `1 ≤ ‖lam‖` and `lam = 0`). -/
theorem contDiffOne_degSinh {lam a : K} (h : max 1 ‖lam‖ * ‖a‖ < expRadius p) :
    PadicInt.ContDiffOne
      (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) := by
  obtain ⟨hc1, hc2⟩ := contDiffOne_degenerateExp_and_neg (p := p) h
  rw [degSinh_fun_eq]
  exact (hc1.sub hc2).smul (2 : ℚ_[p])⁻¹

/-- Pointwise $p$-adic derivative of $x \mapsto \cosh_\lambda(x : a)$ on $\mathbb{Z}_p$:
$\frac{d}{dx}\cosh_\lambda(x : a) = L_\lambda(a)\,\sinh_\lambda(x : a)$. -/
theorem padicDeriv_degCosh {lam a : K} (h : max 1 ‖lam‖ * ‖a‖ < expRadius p) (x : ℤ_[p]) :
    PadicInt.padicDeriv
      (fun y : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) x =
      degLog lam a * degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨hc1, hc2⟩ := contDiffOne_degenerateExp_and_neg (p := p) h
  obtain ⟨hd1, hd2⟩ := padicDeriv_degenerateExp_and_neg (p := p) h x
  rw [degCosh_fun_eq, (((hc1.hasPadicDerivAt x).add (hc2.hasPadicDerivAt x)).const_smul
    (2 : ℚ_[p])⁻¹).padicDeriv, hd1, hd2, Algebra.smul_def, map_inv₀, map_ofNat, degSinh_def]
  ring

/-- Pointwise $p$-adic derivative of $x \mapsto \sinh_\lambda(x : a)$ on $\mathbb{Z}_p$:
$\frac{d}{dx}\sinh_\lambda(x : a) = L_\lambda(a)\,\cosh_\lambda(x : a)$. -/
theorem padicDeriv_degSinh {lam a : K} (h : max 1 ‖lam‖ * ‖a‖ < expRadius p) (x : ℤ_[p]) :
    PadicInt.padicDeriv
      (fun y : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (y : ℚ_[p])) a) x =
      degLog lam a * degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨hc1, hc2⟩ := contDiffOne_degenerateExp_and_neg (p := p) h
  obtain ⟨hd1, hd2⟩ := padicDeriv_degenerateExp_and_neg (p := p) h x
  rw [degSinh_fun_eq, (((hc1.hasPadicDerivAt x).sub (hc2.hasPadicDerivAt x)).const_smul
    (2 : ℚ_[p])⁻¹).padicDeriv, hd1, hd2, Algebra.smul_def, map_inv₀, map_ofNat, degCosh_def]
  ring

/-- Derivative at `0` of $x \mapsto \cosh_\lambda(x : a)$ vanishes. -/
theorem padicDeriv_degCosh_zero {lam a : K} (h : max 1 ‖lam‖ * ‖a‖ < expRadius p) :
    PadicInt.padicDeriv
      (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) 0 = 0 := by
  rw [padicDeriv_degCosh (p := p) h 0, PadicInt.coe_zero, map_zero, degSinh_zero_arg, mul_zero]

/-- Derivative at `0` of $x \mapsto \sinh_\lambda(x : a)$ equals $L_\lambda(a)$. -/
theorem padicDeriv_degSinh_zero {lam a : K} (h : max 1 ‖lam‖ * ‖a‖ < expRadius p) :
    PadicInt.padicDeriv
      (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) 0 = degLog lam a := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  rw [padicDeriv_degSinh (p := p) h 0, PadicInt.coe_zero, map_zero, degCosh_zero_arg, mul_one]

/-! ### 5. Classical limits as $\lambda \to 0$ -/

private lemma continuousAt_exp {z : K} (hz : ‖z‖ < expRadius p) :
    ContinuousAt exp z := by
  refine Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨min ε (expRadius p), lt_min hε expRadius_pos, fun {w} hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  have hwz : ‖w - z‖ < expRadius p := hw.trans_le (min_le_right _ _)
  have hadd : exp w = exp z * exp (w - z) := by
    simpa only [add_sub_cancel] using exp_add (p := p) hz hwz
  rw [hadd, show exp z * exp (w - z) - exp z = exp z * (exp (w - z) - 1) by ring,
    norm_mul, norm_exp_eq_one (p := p) hz, one_mul]
  exact (norm_exp_sub_one_le (p := p) hwz).trans_lt (hw.trans_le (min_le_left _ _))

include p hp in
/-- Classical limit $\lim_{\lambda \to 0} L_\lambda(a) = a$ in $K$. -/
theorem tendsto_degLog_zero (a : K) :
    Tendsto (fun lam : K ↦ degLog lam a) (𝓝 0) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlt : ‖(0 : K) * a‖ < expRadius p := by
    simpa only [zero_mul, norm_zero] using expRadius_pos (p := p)
  have hmul : Continuous (fun lam : K ↦ lam * a) :=
    (continuous_id : Continuous (fun lam : K ↦ lam)).mul continuous_const
  have hbound : ∀ᶠ lam : K in 𝓝 0, ‖degLog lam a - a‖ ≤ ‖a‖ * (‖lam * a‖ / expRadius p) := by
    filter_upwards [(hmul.norm.tendsto (0 : K)).eventually (Iio_mem_nhds hlt)] with lam hlam
    exact norm_degLog_sub_self_le (p := p) hlam
  have hlim : Tendsto (fun lam : K ↦ ‖a‖ * (‖lam * a‖ / expRadius p)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul, norm_zero, zero_div, mul_zero] using
      ((hmul.norm.tendsto (0 : K)).div_const (expRadius p)).const_mul ‖a‖
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

/-- Classical limit $\lim_{\lambda \to 0} e_\lambda^x(a) = \exp(xa)$ in $K$. -/
theorem tendsto_degenerateExp_zero {x a : K} (hxa : ‖x * a‖ < expRadius p) :
    Tendsto (fun lam : K ↦ degenerateExp lam x a) (𝓝 0) (𝓝 (exp (x * a))) := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [degenerateExp_zero_arg, zero_mul, exp_zero, tendsto_const_nhds]
  · have hev : ∀ᶠ lam : K in 𝓝 0, exp (x * degLog lam a) = degenerateExp lam x a := by
      have hlt : ‖(0 : K)‖ < ‖x‖ := by simpa only [norm_zero] using norm_pos_iff.mpr hx0
      filter_upwards [(continuous_norm.tendsto (0 : K)).eventually (Iio_mem_nhds hlt)]
        with lam hlam
      have hconv : max ‖x‖ ‖lam‖ * ‖a‖ < expRadius p := by rwa [max_eq_left hlam.le, ← norm_mul]
      exact (degenerateExp_eq_exp_mul_degLog (p := p) hconv).symm
    exact ((continuousAt_exp (p := p) hxa).tendsto.comp
      ((tendsto_degLog_zero (p := p) a).const_mul x)).congr' hev

/-- Classical limit $\lim_{\lambda \to 0} \cosh_\lambda(x : a) = \cosh(xa)$ in $K$. -/
theorem tendsto_degCosh_zero {x a : K} (hxa : ‖x * a‖ < expRadius p) :
    Tendsto (fun lam : K ↦ degCosh lam x a) (𝓝 0) (𝓝 ((exp (x * a) + exp (-x * a)) / 2)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have h1 := tendsto_degenerateExp_zero (p := p) hxa
  have h2 := tendsto_degenerateExp_zero (p := p)
    (by simpa only [neg_mul, norm_neg] using hxa : ‖-x * a‖ < expRadius p)
  simpa only [degCosh_def, Pi.div_def] using (h1.add h2).div tendsto_const_nhds two_ne_zero

/-- Classical limit $\lim_{\lambda \to 0} \sinh_\lambda(x : a) = \sinh(xa)$ in $K$. -/
theorem tendsto_degSinh_zero {x a : K} (hxa : ‖x * a‖ < expRadius p) :
    Tendsto (fun lam : K ↦ degSinh lam x a) (𝓝 0) (𝓝 ((exp (x * a) - exp (-x * a)) / 2)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have h1 := tendsto_degenerateExp_zero (p := p) hxa
  have h2 := tendsto_degenerateExp_zero (p := p)
    (by simpa only [neg_mul, norm_neg] using hxa : ‖-x * a‖ < expRadius p)
  simpa only [degSinh_def, Pi.div_def] using (h1.sub h2).div tendsto_const_nhds two_ne_zero

/-- Classical limit $\lim_{\lambda \to 0} \tanh_\lambda(x : a) = \tanh(xa)$ in $K$ for
`p ≠ 2`. -/
theorem tendsto_degTanh_zero (hp2 : p ≠ 2) {x a : K} (hxa : ‖x * a‖ < expRadius p) :
    Tendsto (fun lam : K ↦ degTanh lam x a) (𝓝 0)
      (𝓝 (((exp (x * a) - exp (-x * a)) / 2) / ((exp (x * a) + exp (-x * a)) / 2))) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hne : (exp (x * a) + exp (-x * a)) / 2 ≠ 0 := by
    rw [neg_mul]; exact div_ne_zero (exp_add_exp_neg_ne_zero (p := p) hp2 hxa) two_ne_zero
  simpa only [degTanh_def, Pi.div_def] using
    (tendsto_degSinh_zero (p := p) hxa).div (tendsto_degCosh_zero (p := p) hxa) hne

/-- Classical limit $\lim_{\lambda \to 0} \coth_\lambda(x : a) = \coth(xa)$ in $K$ for `x ≠ 0`
and `a ≠ 0`. -/
theorem tendsto_degCoth_zero {x a : K} (hx0 : x ≠ 0) (ha0 : a ≠ 0)
    (hxa : ‖x * a‖ < expRadius p) :
    Tendsto (fun lam : K ↦ degCoth lam x a) (𝓝 0)
      (𝓝 (((exp (x * a) + exp (-x * a)) / 2) / ((exp (x * a) - exp (-x * a)) / 2))) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hne : (exp (x * a) - exp (-x * a)) / 2 ≠ 0 := by
    rw [neg_mul]
    exact div_ne_zero (exp_sub_exp_neg_ne_zero (p := p) (mul_ne_zero hx0 ha0) hxa) two_ne_zero
  simpa only [degCoth_def, Pi.div_def] using
    (tendsto_degCosh_zero (p := p) hxa).div (tendsto_degSinh_zero (p := p) hxa) hne

/-- Punctured classical limit $\lim_{\lambda \to 0, \lambda \neq 0} \cosh_\lambda(x : a) =
\cosh(xa)$ in $K$. -/
theorem tendsto_degCosh_nhdsWithin_zero {x a : K} (hxa : ‖x * a‖ < expRadius p) :
    Tendsto (fun lam : K ↦ degCosh lam x a) (𝓝[≠] 0) (𝓝 ((exp (x * a) + exp (-x * a)) / 2)) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_degCosh_zero (p := p) hxa)

/-- Punctured classical limit $\lim_{\lambda \to 0, \lambda \neq 0} \sinh_\lambda(x : a) =
\sinh(xa)$ in $K$. -/
theorem tendsto_degSinh_nhdsWithin_zero {x a : K} (hxa : ‖x * a‖ < expRadius p) :
    Tendsto (fun lam : K ↦ degSinh lam x a) (𝓝[≠] 0) (𝓝 ((exp (x * a) - exp (-x * a)) / 2)) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_degSinh_zero (p := p) hxa)

/-- Punctured classical limit $\lim_{\lambda \to 0, \lambda \neq 0} \tanh_\lambda(x : a) =
\tanh(xa)$ in $K$ for `p ≠ 2`. -/
theorem tendsto_degTanh_nhdsWithin_zero (hp2 : p ≠ 2) {x a : K} (hxa : ‖x * a‖ < expRadius p) :
    Tendsto (fun lam : K ↦ degTanh lam x a) (𝓝[≠] 0)
      (𝓝 (((exp (x * a) - exp (-x * a)) / 2) / ((exp (x * a) + exp (-x * a)) / 2))) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_degTanh_zero (p := p) hp2 hxa)

/-- Punctured classical limit $\lim_{\lambda \to 0, \lambda \neq 0} \coth_\lambda(x : a) =
\coth(xa)$ in $K$ for `x ≠ 0` and `a ≠ 0`. -/
theorem tendsto_degCoth_nhdsWithin_zero {x a : K} (hx0 : x ≠ 0) (ha0 : a ≠ 0)
    (hxa : ‖x * a‖ < expRadius p) :
    Tendsto (fun lam : K ↦ degCoth lam x a) (𝓝[≠] 0)
      (𝓝 (((exp (x * a) + exp (-x * a)) / 2) / ((exp (x * a) - exp (-x * a)) / 2))) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_degCoth_zero (p := p) hx0 ha0 hxa)

end Identities

/-! ### 6. Concrete non-vacuity and sharpness witness on $\mathbb{C}_3$ -/

section Witness

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_three_padicComplex : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
  rw [show (3 : ℂ_[3]) = algebraMap ℚ_[3] ℂ_[3] (3 : ℚ_[3]) by rw [map_ofNat], norm_algebraMap']
  simpa using Padic.norm_p (p := 3)

/-- Active non-vacuity and sharpness witness on $\mathbb{C}_3$ at $a = 3$, covering both
$\lambda = 1$ (with $1 \le \|\lambda\|$) and $\lambda = 0$. -/
theorem exists_degHyperbolic_witness_padicComplex_three :
    degCosh (1 : ℂ_[3]) 1 3 ^ 2 - degSinh (1 : ℂ_[3]) 1 3 ^ 2 = 1 ∧
      degCosh (1 : ℂ_[3]) 1 3 ≠ 0 ∧ degSinh (1 : ℂ_[3]) 1 3 ≠ 0 ∧
      PadicInt.ContDiffOne
        (fun x : ℤ_[3] ↦ degCosh (1 : ℂ_[3]) (algebraMap ℚ_[3] ℂ_[3] (x : ℚ_[3])) 3) ∧
      PadicInt.ContDiffOne
        (fun x : ℤ_[3] ↦ degSinh (1 : ℂ_[3]) (algebraMap ℚ_[3] ℂ_[3] (x : ℚ_[3])) 3) ∧
      PadicInt.ContDiffOne
        (fun x : ℤ_[3] ↦ degCosh (0 : ℂ_[3]) (algebraMap ℚ_[3] ℂ_[3] (x : ℚ_[3])) 3) ∧
      PadicInt.padicDeriv
        (fun x : ℤ_[3] ↦ degSinh (0 : ℂ_[3]) (algebraMap ℚ_[3] ℂ_[3] (x : ℚ_[3])) 3) 0 = 3 := by
  have hlt : ‖(3 : ℂ_[3])‖ < expRadius 3 := by
    rw [norm_three_padicComplex]; exact inv_lt_expRadius (by decide)
  have h3ne : (3 : ℂ_[3]) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_three_padicComplex]; norm_num)
  have h1 : max ‖(1 : ℂ_[3])‖ ‖(1 : ℂ_[3])‖ * ‖(3 : ℂ_[3])‖ < expRadius 3 := by simpa using hlt
  have hm1 : max (1 : ℝ) ‖(1 : ℂ_[3])‖ * ‖(3 : ℂ_[3])‖ < expRadius 3 := by simpa using hlt
  have hm0 : max (1 : ℝ) ‖(0 : ℂ_[3])‖ * ‖(3 : ℂ_[3])‖ < expRadius 3 := by simpa using hlt
  refine ⟨degCosh_sq_sub_degSinh_sq h1, degCosh_ne_zero (p := 3) (by decide) h1,
    degSinh_ne_zero (p := 3) one_ne_zero h3ne h1, contDiffOne_degCosh hm1,
    contDiffOne_degSinh hm1, contDiffOne_degCosh hm0, ?_⟩
  rw [padicDeriv_degSinh_zero hm0, degLog_zero_left]

end Witness

end Padic
