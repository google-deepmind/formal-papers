module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The $k$-Gamma Function and Pochhammer $k$-Symbol

This module defines the Díaz–Pariguan $k$-gamma function $\Gamma_k(x)$ and the Pochhammer
$k$-symbol $(x)_{n,k}$ on `ℝ`, together with their basic functional identities and the reduction
to Euler's Gamma function and rising Pochhammer polynomials:

1. **Díaz–Pariguan $k$-gamma function** (`Real.kGamma`): for `k x : ℝ`,
   $\Gamma_k(x) = k^{x/k - 1} \Gamma(x/k)$, satisfying $\Gamma_1(x) = \Gamma(x)$, positivity
   $\Gamma_k(x) > 0$ for $k, x > 0$, and the functional equation $\Gamma_k(x + k) = x \Gamma_k(x)$
   for $k > 0$ and $x \ne 0$.
2. **Pochhammer $k$-symbol** (`Real.kPochhammer`): for `k x : ℝ` and `n : ℤ`,
   $(x)_{n,k} = \Gamma_k(x + nk) / \Gamma_k(x)$, satisfying $(x)_{0,k} = 1$, $(x)_{1,k} = x$,
   $(x)_{-1,k} = (x - k)^{-1}$ for $x > k > 0$, and the Mubeen–Rehman scaling identity
   $(\alpha)_{n,k} = k^n (\alpha/k)_n$ for $n \in \mathbb{N}$ and $\alpha, k > 0$.

## Main declarations

* `Real.kGamma`, `Real.kGamma_def`, `Real.kGamma_one`, `Real.kGamma_pos`,
  `Real.kGamma_ne_zero_of_pos`, `Real.kGamma_add_of_ne_zero`, `Real.kGamma_add`: the $k$-gamma
  function and its fundamental properties.
* `Real.kPochhammer`, `Real.kPochhammer_def`, `Real.kPochhammer_zero`, `Real.kPochhammer_one`,
  `Real.kPochhammer_neg_one`, `Real.kPochhammer_natCast_eq_pow_mul_ascPochhammer`: the Pochhammer
  $k$-symbol and its reduction to rising Pochhammer polynomials.

## References

* Aaron Hendrickson, Claude F. Leibovici, *Exact and approximate solutions to the minimum of
  $1+x+\cdots+x^{2n}$*, arXiv:2105.00135 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-- The Díaz–Pariguan $k$-gamma function $\Gamma_k(x) = k^{x/k - 1}\Gamma(x/k)$ for `k x : ℝ`.
Intended for parameters `k > 0` and arguments `x` outside `-k * ℕ`. -/
@[expose]
noncomputable def kGamma (k x : ℝ) : ℝ :=
  k ^ (x / k - 1) * Real.Gamma (x / k)

theorem kGamma_def (k x : ℝ) :
    kGamma k x = k ^ (x / k - 1) * Real.Gamma (x / k) :=
  rfl

/-- At `k = 1`, the $1$-gamma function reduces to Euler's Gamma function $\Gamma(x)$. -/
@[simp]
theorem kGamma_one (x : ℝ) : kGamma 1 x = Real.Gamma x := by
  simp [kGamma]

/-- For `k > 0` and `x > 0`, $\Gamma_k(x) > 0$. -/
theorem kGamma_pos {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : 0 < kGamma k x :=
  mul_pos (rpow_pos_of_pos hk _) (Gamma_pos_of_pos (div_pos hx hk))

/-- For `k > 0` and `x > 0`, $\Gamma_k(x) \ne 0$. -/
theorem kGamma_ne_zero_of_pos {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : kGamma k x ≠ 0 :=
  (kGamma_pos hk hx).ne'

/-- Functional recurrence $\Gamma_k(x + k) = x\,\Gamma_k(x)$ for `k > 0` and `x ≠ 0`. -/
theorem kGamma_add_of_ne_zero {k x : ℝ} (hk : 0 < k) (hx : x ≠ 0) :
    kGamma k (x + k) = x * kGamma k x := by
  have hk0 : k ≠ 0 := hk.ne'
  have hxk : x / k ≠ 0 := div_ne_zero hx hk0
  have hdiv : (x + k) / k = x / k + 1 := by
    rw [add_div, div_self hk0]
  rw [kGamma_def, kGamma_def, hdiv, Gamma_add_one hxk]
  have hpow : k ^ (x / k + 1 - 1) = k ^ (x / k - 1) * k := by
    have hexp : x / k + 1 - 1 = (x / k - 1) + 1 := by ring
    rw [hexp, rpow_add hk, rpow_one]
  rw [hpow]
  have hmul : k * (x / k) = x := mul_div_cancel₀ x hk0
  calc
    k ^ (x / k - 1) * k * (x / k * Real.Gamma (x / k))
        = (k * (x / k)) * (k ^ (x / k - 1) * Real.Gamma (x / k)) := by ring
    _ = x * (k ^ (x / k - 1) * Real.Gamma (x / k)) := by rw [hmul]

/-- Functional recurrence $\Gamma_k(x + k) = x\,\Gamma_k(x)$ for `k > 0` and `x > 0`. -/
theorem kGamma_add {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    kGamma k (x + k) = x * kGamma k x :=
  kGamma_add_of_ne_zero hk hx.ne'

/-- The Pochhammer $k$-symbol $(x)_{n,k} = \Gamma_k(x + n k) / \Gamma_k(x)$ for `k x : ℝ`
and integer index `n : ℤ`. -/
@[expose]
noncomputable def kPochhammer (k x : ℝ) (n : ℤ) : ℝ :=
  kGamma k (x + (n : ℝ) * k) / kGamma k x

theorem kPochhammer_def (k x : ℝ) (n : ℤ) :
    kPochhammer k x n = kGamma k (x + (n : ℝ) * k) / kGamma k x :=
  rfl

/-- At `n = 0`, $(x)_{0,k} = 1$ whenever $\Gamma_k(x) \ne 0$. -/
@[simp]
theorem kPochhammer_zero {k x : ℝ} (hx : kGamma k x ≠ 0) :
    kPochhammer k x 0 = 1 := by
  simp [kPochhammer, div_self hx]

/-- At `n = 1`, $(x)_{1,k} = x$ for `k > 0` and `x > 0`. -/
@[simp]
theorem kPochhammer_one {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    kPochhammer k x 1 = x := by
  rw [kPochhammer_def, Int.cast_one, one_mul, kGamma_add hk hx,
    mul_div_cancel_right₀ x (kGamma_ne_zero_of_pos hk hx)]

/-- At `n = -1`, $(x)_{-1,k} = (x - k)^{-1}$ for `k > 0` and `k < x`. -/
theorem kPochhammer_neg_one {k x : ℝ} (hk : 0 < k) (hxk : k < x) :
    kPochhammer k x (-1) = (x - k)⁻¹ := by
  have hx0 : 0 < x - k := sub_pos.mpr hxk
  have hx_eq : x = (x - k) + k := by ring
  rw [kPochhammer_def, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg]
  conv_lhs => rhs; rw [hx_eq]
  rw [kGamma_add hk hx0, div_mul_cancel_right₀ (kGamma_ne_zero_of_pos hk hx0)]

/-- Mubeen–Rehman scaling identity: for `n : ℕ`, `k > 0`, and `α > 0`,
$(\alpha)_{n,k} = k^n (\alpha / k)_n$. -/
theorem kPochhammer_natCast_eq_pow_mul_ascPochhammer {k α : ℝ} (hk : 0 < k) (hα : 0 < α)
    (n : ℕ) :
    kPochhammer k α n = k ^ n * (ascPochhammer ℝ n).eval (α / k) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, kPochhammer_zero (kGamma_ne_zero_of_pos hk hα), pow_zero,
      ascPochhammer_zero, Polynomial.eval_one, mul_one]
  | succ n ih =>
    have hαn : 0 < α + (n : ℝ) * k := by positivity
    have hstep : α + (((n + 1 : ℕ) : ℤ) : ℝ) * k = (α + (n : ℝ) * k) + k := by
      push_cast
      ring
    rw [kPochhammer_def, hstep, kGamma_add hk hαn, mul_div_assoc,
      ← Int.cast_natCast (R := ℝ) n, ← kPochhammer_def, ih,
      ascPochhammer_succ_eval, pow_succ]
    have hmul : k * (α / k + (n : ℝ)) = α + (n : ℝ) * k := by
      rw [mul_add, mul_div_cancel₀ α hk.ne', mul_comm k (n : ℝ)]
    calc
      (α + (n : ℝ) * k) * (k ^ n * (ascPochhammer ℝ n).eval (α / k))
          = k ^ n * ((α + (n : ℝ) * k) * (ascPochhammer ℝ n).eval (α / k)) := by ring
      _ = k ^ n * (k * (α / k + (n : ℝ)) * (ascPochhammer ℝ n).eval (α / k)) := by rw [hmul]
      _ = k ^ n * k * ((ascPochhammer ℝ n).eval (α / k) * (α / k + (n : ℝ))) := by ring

end Real
