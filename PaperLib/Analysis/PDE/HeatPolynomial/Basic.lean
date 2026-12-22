module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Appell–Rosenbloom–Widder Heat Polynomials and Generating Function

This module develops the one-dimensional Appell–Rosenbloom–Widder heat polynomials $v_n(x, t; a)$
(`PaperLib.PDE.heatPolynomial`), their exponential generating kernel
$g(x, t, z; a) = \exp(x z + t a^2 z^2)$ (`PaperLib.PDE.heatGenFun`), finite Trefftz-type linear
combinations (`PaperLib.PDE.heatPolyCombo`), and the backward-time identification with the
probabilists' Hermite polynomials `Polynomial.hermite`.

## Main declarations

- `PaperLib.PDE.heatGenFun`: the heat generating kernel $\exp(x z + t a^2 z^2)$, together with
  joint $C^\infty$ regularity, spatial and temporal derivatives, and the 1D heat equation
  (`deriv_time_heatGenFun_eq_sq_mul_iteratedDeriv_two_space`).
- `PaperLib.PDE.heatPolynomial`: the $n$-th Appell–Rosenbloom–Widder heat polynomial
  $v_n(x, t; a) = \sum_{m=0}^{\lfloor n/2 \rfloor} \frac{a^{2m} n!}{m!(n - 2m)!} x^{n - 2m} t^m$,
  low-degree closed forms (`heatPolynomial_zero`, `heatPolynomial_one`, `heatPolynomial_two`),
  initial and boundary evaluations (`heatPolynomial_zero_time`, `heatPolynomial_zero_space_of_odd`,
  `heatPolynomial_zero_space_even`, `deriv_space_heatPolynomial_zero_of_even`,
  `deriv_space_heatPolynomial_zero_odd`), diffusivity scaling (`heatPolynomial_rescale`), parity
  (`heatPolynomial_neg_space`), positivity and modulus domination (`heatPolynomial_nonneg`,
  `abs_heatPolynomial_le`), three-term recurrence (`heatPolynomial_succ_succ`), Appell spatial and
  iterated derivatives (`hasDerivAt_space_heatPolynomial_succ`,
  `iteratedDeriv_space_heatPolynomial_of_le`, `iteratedDeriv_space_heatPolynomial_of_lt`), time
  derivatives (`hasDerivAt_time_heatPolynomial_add_two`), and the 1D heat equation
  (`deriv_time_heatPolynomial_eq`).
- `PaperLib.PDE.heatPolyCombo`: finite heat-polynomial linear combinations
  $\sum_{n=0}^N c_n v_n(x, t; a)$, initial polynomial trace (`heatPolyCombo_zero_time`), iterated
  spatial derivatives (`iteratedDeriv_space_heatPolyCombo`), and the 1D heat equation
  (`deriv_time_heatPolyCombo_eq`).
- `PaperLib.PDE.hasSum_heatPolynomial_div_factorial`, `tsum_heatPolynomial_div_factorial`,
  `tsum_heatPolynomial_unnormalized_ne_heatGenFun`, and `heatPolynomial_eq_hermite_of_neg`: the
  exponential generating series $\sum_{n=0}^\infty \frac{v_n(x, t; a)}{n!} z^n = g(x, t, z; a)$,
  an explicit counterexample showing the necessity of the $1 / n!$ normalization, and the
  probabilists' Hermite polynomial bridge for $t < 0$ and $a \neq 0$.

## References

- P. C. Rosenbloom and D. V. Widder, *Expansions in terms of heat polynomials and associated
  functions*, Trans. Amer. Math. Soc. **92** (1959), no. 2, 220–266,
  `doi:10.1090/s0002-9947-1959-0107118-2`.
- J. R. Cannon, *The One-Dimensional Heat Equation*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9781139086967`, ISBN `9780521302432`.
- M. E. Taylor, *Partial Differential Equations I*, Applied Mathematical Sciences, Springer, 2010,
  `doi:10.1007/978-1-4419-7055-8`, ISBN `9781441970541`.
- L. C. Evans, *Partial Differential Equations*, Graduate Studies in Mathematics, American
  Mathematical Society, 2010, `doi:10.1090/gsm/019`, ISBN `9780821849743`.
* Orazbek Narbek, Samat A. Kassabek, Targyn Nauryz, *A collocation heat polynomials method for
  one-dimensional inverse Stefan problems*, arXiv:2410.19397 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.PDE

open scoped ContDiff

/-! ### 1. Exponential Heat Generating Kernel -/

/-- The one-dimensional **heat generating function** $g(x, t, z; a) = \exp(x z + t a^2 z^2)$
with diffusivity parameter $a \in \mathbb{R}$. -/
@[expose] noncomputable def heatGenFun (a x t z : ℝ) : ℝ :=
  Real.exp (x * z + t * a ^ 2 * z ^ 2)

theorem heatGenFun_def (a x t z : ℝ) :
    heatGenFun a x t z = Real.exp (x * z + t * a ^ 2 * z ^ 2) := rfl

@[simp, grind =]
theorem heatGenFun_zero_z (a x t : ℝ) : heatGenFun a x t 0 = 1 := by simp [heatGenFun]

@[simp, grind =]
theorem heatGenFun_zero_time (a x z : ℝ) : heatGenFun a x 0 z = Real.exp (x * z) := by
  simp [heatGenFun]

/-- Joint $C^\infty$ smoothness of $(x, t) \mapsto g(x, t, z; a)$ on $\mathbb{R}^2$. -/
theorem contDiff_heatGenFun (a z : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ heatGenFun a p.1 p.2 z) := by
  unfold heatGenFun; fun_prop

/-- First spatial `HasDerivAt` of `heatGenFun`:
$\partial_x g(x, t, z; a) = z \, g(x, t, z; a)$. -/
theorem hasDerivAt_space_heatGenFun (a x t z : ℝ) :
    HasDerivAt (fun y ↦ heatGenFun a y t z) (z * heatGenFun a x t z) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y * z + t * a ^ 2 * z ^ 2) (1 * z) x :=
    ((hasDerivAt_id x).mul_const z).add_const (t * a ^ 2 * z ^ 2)
  exact hlin.exp.congr_deriv (by rw [heatGenFun_def]; ring)

/-- First spatial derivative of `heatGenFun`:
$\partial_x g(x, t, z; a) = z \, g(x, t, z; a)$. -/
theorem deriv_space_heatGenFun (a x t z : ℝ) :
    deriv (fun y ↦ heatGenFun a y t z) x = z * heatGenFun a x t z :=
  (hasDerivAt_space_heatGenFun a x t z).deriv

/-- Second spatial iterated derivative of `heatGenFun`:
$\partial_{xx} g(x, t, z; a) = z^2 \, g(x, t, z; a)$. -/
theorem iteratedDeriv_two_space_heatGenFun (a x t z : ℝ) :
    iteratedDeriv 2 (fun y ↦ heatGenFun a y t z) x = z ^ 2 * heatGenFun a x t z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun y ↦ heatGenFun a y t z) = fun y ↦ z * heatGenFun a y t z :=
    funext fun y ↦ deriv_space_heatGenFun a y t z
  rw [h1, ((hasDerivAt_space_heatGenFun a x t z).const_mul z).deriv]; ring

/-- Time `HasDerivAt` of `heatGenFun`:
$\partial_t g(x, t, z; a) = a^2 z^2 \, g(x, t, z; a)$. -/
theorem hasDerivAt_time_heatGenFun (a x t z : ℝ) :
    HasDerivAt (fun τ ↦ heatGenFun a x τ z) (a ^ 2 * z ^ 2 * heatGenFun a x t z) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ x * z + τ * a ^ 2 * z ^ 2) (1 * a ^ 2 * z ^ 2) t :=
    (((hasDerivAt_id t).mul_const (a ^ 2)).mul_const (z ^ 2)).const_add (x * z)
  exact hlin.exp.congr_deriv (by rw [heatGenFun_def]; ring)

/-- Time derivative of `heatGenFun`:
$\partial_t g(x, t, z; a) = a^2 z^2 \, g(x, t, z; a)$. -/
theorem deriv_time_heatGenFun (a x t z : ℝ) :
    deriv (fun τ ↦ heatGenFun a x τ z) t = a ^ 2 * z ^ 2 * heatGenFun a x t z :=
  (hasDerivAt_time_heatGenFun a x t z).deriv

/-- The generating kernel $g(x, t, z; a)$ satisfies the 1D heat equation
$\partial_t g = a^2 \partial_{xx} g$ for all $a, x, t, z \in \mathbb{R}$. -/
theorem deriv_time_heatGenFun_eq_sq_mul_iteratedDeriv_two_space (a x t z : ℝ) :
    deriv (fun τ ↦ heatGenFun a x τ z) t =
      a ^ 2 * iteratedDeriv 2 (fun y ↦ heatGenFun a y t z) x := by
  rw [deriv_time_heatGenFun, iteratedDeriv_two_space_heatGenFun]; ring

/-! ### 2. Appell–Rosenbloom–Widder Heat Polynomials -/

/-- The $n$-th **Appell–Rosenbloom–Widder heat polynomial** with diffusivity parameter $a$:
$$v_n(x, t; a) = \sum_{m=0}^{\lfloor n/2 \rfloor}
  \frac{a^{2m} \, n!}{m! \, (n - 2m)!} \, x^{n - 2m} \, t^m.$$ -/
@[expose] noncomputable def heatPolynomial (a : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n / 2 + 1),
    a ^ (2 * m) * (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ)) *
      x ^ (n - 2 * m) * t ^ m

theorem heatPolynomial_def (a : ℝ) (n : ℕ) (x t : ℝ) :
    heatPolynomial a n x t =
      ∑ m ∈ Finset.range (n / 2 + 1),
        a ^ (2 * m) * (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ)) *
          x ^ (n - 2 * m) * t ^ m := rfl

@[simp, grind =]
theorem heatPolynomial_zero (a x t : ℝ) : heatPolynomial a 0 x t = 1 := by simp [heatPolynomial]

@[simp, grind =]
theorem heatPolynomial_one (a x t : ℝ) : heatPolynomial a 1 x t = x := by simp [heatPolynomial]

/-- Explicit closed form of the quadratic heat polynomial: $v_2(x, t; a) = x^2 + 2 a^2 t$. -/
theorem heatPolynomial_two (a x t : ℝ) :
    heatPolynomial a 2 x t = x ^ 2 + 2 * a ^ 2 * t := by
  rw [heatPolynomial_def, show (2 : ℕ) / 2 + 1 = 2 from rfl,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hf0 : (Nat.factorial 0 : ℝ) = 1 := by norm_num
  have hf1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num
  have hf2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  simp only [mul_zero, mul_one, Nat.sub_zero, Nat.sub_self, hf0, hf1, hf2, pow_zero, pow_one]
  ring

@[simp, grind =]
theorem heatPolynomial_zero_time (a : ℝ) (n : ℕ) (x : ℝ) :
    heatPolynomial a n x 0 = x ^ n := by
  rw [heatPolynomial_def, Finset.sum_eq_single 0]
  · simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0)]
  · intro m _ hm0; simp [zero_pow hm0]
  · simp

/-- Diffusivity-time scaling identity: $v_n(x, t; a) = v_n(x, a^2 t; 1)$. -/
theorem heatPolynomial_rescale (a : ℝ) (n : ℕ) (x t : ℝ) :
    heatPolynomial a n x t = heatPolynomial 1 n x (a ^ 2 * t) := by
  simp only [heatPolynomial_def, one_pow, one_mul, mul_pow, ← pow_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Spatial parity of `heatPolynomial`: $v_n(-x, t; a) = (-1)^n v_n(x, t; a)$. -/
theorem heatPolynomial_neg_space (a : ℝ) (n : ℕ) (x t : ℝ) :
    heatPolynomial a n (-x) t = (-1 : ℝ) ^ n * heatPolynomial a n x t := by
  rw [heatPolynomial_def, heatPolynomial_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : 2 * m ≤ n := by have := Finset.mem_range.mp hm; omega
  have hneg : (-x) ^ (n - 2 * m) = (-1 : ℝ) ^ n * x ^ (n - 2 * m) := by
    rw [neg_eq_neg_one_mul, mul_pow]
    congr 1
    conv_rhs => rw [← Nat.sub_add_cancel hle]
    rw [pow_add, pow_mul]; norm_num
  rw [hneg]; ring

/-- At the spatial origin $x = 0$, odd-degree heat polynomials vanish identically:
$v_n(0, t; a) = 0$ for odd $n$. -/
theorem heatPolynomial_zero_space_of_odd (a : ℝ) {n : ℕ} (hn : Odd n) (t : ℝ) :
    heatPolynomial a n 0 t = 0 := by
  rcases hn with ⟨k, rfl⟩
  rw [heatPolynomial_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hpos : 2 * k + 1 - 2 * m ≠ 0 := by have := Finset.mem_range.mp hm; omega
  simp [zero_pow hpos]

/-- At the spatial origin $x = 0$, even-degree heat polynomials reduce to a single monomial in $t$:
$v_{2m}(0, t; a) = \frac{a^{2m} (2m)!}{m!} t^m$. -/
theorem heatPolynomial_zero_space_even (a : ℝ) (m : ℕ) (t : ℝ) :
    heatPolynomial a (2 * m) 0 t =
      a ^ (2 * m) * ((2 * m).factorial : ℝ) / (m.factorial : ℝ) * t ^ m := by
  rw [heatPolynomial_def, show 2 * m / 2 = m by omega, Finset.sum_eq_single m]
  · simp
  · intro j hj _
    have hpos : 2 * m - 2 * j ≠ 0 := by have := Finset.mem_range.mp hj; omega
    simp [zero_pow hpos]
  · simp

/-- Non-negativity of `heatPolynomial` in the closed first quadrant $x \ge 0$, $t \ge 0$. -/
theorem heatPolynomial_nonneg (a : ℝ) (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ heatPolynomial a n x t := by
  rw [heatPolynomial_def]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  have ha : 0 ≤ a ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg a) m
  positivity

/-- Pointwise modulus bound: $|v_n(x, t; a)| \le v_n(|x|, |t|; a)$. -/
theorem abs_heatPolynomial_le (a : ℝ) (n : ℕ) (x t : ℝ) :
    |heatPolynomial a n x t| ≤ heatPolynomial a n |x| |t| := by
  rw [heatPolynomial_def, heatPolynomial_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hc : 0 ≤ a ^ (2 * m) * (n.factorial : ℝ) /
      ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ)) := by
    have ha : 0 ≤ a ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg a) m
    positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_pow, abs_pow]

/-- Three-term recurrence for `heatPolynomial`:
$v_{n+2}(x, t; a) = x v_{n+1}(x, t; a) + 2 (n + 1) a^2 t v_n(x, t; a)$. -/
theorem heatPolynomial_succ_succ (a : ℝ) (n : ℕ) (x t : ℝ) :
    heatPolynomial a (n + 2) x t =
      x * heatPolynomial a (n + 1) x t +
        2 * ((n + 1 : ℕ) : ℝ) * a ^ 2 * t * heatPolynomial a n x t := by
  rw [heatPolynomial_def a (n + 2), show (n + 2) / 2 = n / 2 + 1 by omega, Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, Nat.sub_zero, one_mul, mul_one]
  rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((n + 2).factorial : ℝ) ≠ 0),
    one_mul]
  have hsplit : ∀ m ∈ Finset.range (n / 2 + 1),
      a ^ (2 * (m + 1)) * ((n + 2).factorial : ℝ) /
          (((m + 1).factorial : ℝ) * ((n + 2 - 2 * (m + 1)).factorial : ℝ)) *
          x ^ (n + 2 - 2 * (m + 1)) * t ^ (m + 1) =
        a ^ (2 * (m + 1)) * ((n + 1).factorial : ℝ) * ((n - 2 * m : ℕ) : ℝ) /
            (((m + 1).factorial : ℝ) * ((n - 2 * m).factorial : ℝ)) *
            x ^ (n - 2 * m) * t ^ (m + 1) +
          2 * ((n + 1 : ℕ) : ℝ) * a ^ 2 * t *
            (a ^ (2 * m) * (n.factorial : ℝ) /
              ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ)) *
              x ^ (n - 2 * m) * t ^ m) := by
    intro m hm
    have hle : 2 * m ≤ n := by have := Finset.mem_range.mp hm; omega
    rw [show n + 2 - 2 * (m + 1) = n - 2 * m by omega]
    have hn2 : ((n + 2).factorial : ℝ) =
        (((n - 2 * m : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1)]
      conv_lhs => rw [show n + 1 + 1 = (n - 2 * m) + 2 * (m + 1) by omega]
      push_cast; ring
    have hn1 : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnf_ne : ((n - 2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have ha_pow : a ^ (2 * (m + 1)) = a ^ (2 * m) * a ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    rw [hn2, hm1, ha_pow, pow_succ t m, hn1]; field_simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← heatPolynomial_def]
  rw [show ∀ u v w : ℝ, (u + v) + w = (u + w) + v from fun u v w ↦ by ring]
  congr 1
  rw [heatPolynomial_def a (n + 1)]
  conv_rhs => rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, Nat.sub_zero, one_mul, mul_one]
  rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((n + 1).factorial : ℝ) ≠ 0),
    one_mul, mul_comm x (x ^ (n + 1)), ← pow_succ]
  congr 1
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_div, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < k := Finset.mem_range.mp hm
    have hpos : 2 * k - 2 * m = (2 * k + 1 - 2 * (m + 1)) + 1 := by omega
    have hfac : ((2 * k - 2 * m).factorial : ℝ) =
        ((2 * k - 2 * m : ℕ) : ℝ) * ((2 * k + 1 - 2 * (m + 1)).factorial : ℝ) := by
      conv_lhs => rw [hpos, Nat.factorial_succ]
      rw [← hpos]; push_cast; rfl
    have hnz : ((2 * k - 2 * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k - 2 * m ≠ 0)
    have hmf : (((m + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrf : ((2 * k + 1 - 2 * (m + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, show x ^ (2 * k - 2 * m) = x * x ^ (2 * k + 1 - 2 * (m + 1)) by rw [hpos, pow_succ']]
    field_simp
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpos : 2 * k + 1 - 2 * m = (2 * k + 1 + 1 - 2 * (m + 1)) + 1 := by omega
    have hfac : ((2 * k + 1 - 2 * m).factorial : ℝ) =
        ((2 * k + 1 - 2 * m : ℕ) : ℝ) * ((2 * k + 1 + 1 - 2 * (m + 1)).factorial : ℝ) := by
      conv_lhs => rw [hpos, Nat.factorial_succ]
      rw [← hpos]; push_cast; rfl
    have hnz : ((2 * k + 1 - 2 * m : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : 2 * k + 1 - 2 * m ≠ 0)
    have hmf : (((m + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrf : ((2 * k + 1 + 1 - 2 * (m + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac,
      show x ^ (2 * k + 1 - 2 * m) = x * x ^ (2 * k + 1 + 1 - 2 * (m + 1)) by rw [hpos, pow_succ']]
    field_simp

/-- Joint $C^\infty$ smoothness of $(x, t) \mapsto v_n(x, t; a)$ on $\mathbb{R}^2$. -/
theorem contDiff_heatPolynomial (a : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ heatPolynomial a n p.1 p.2) := by
  unfold heatPolynomial; fun_prop

/-- Spatial `HasDerivAt` of the degree-$0$ heat polynomial: $\partial_x v_0(x, t; a) = 0$. -/
theorem hasDerivAt_space_heatPolynomial_zero (a x t : ℝ) :
    HasDerivAt (fun y ↦ heatPolynomial a 0 y t) 0 x := by
  simpa [heatPolynomial_zero] using hasDerivAt_const x (1 : ℝ)

/-- Appell spatial `HasDerivAt` identity:
$\partial_x v_{n+1}(x, t; a) = (n + 1) v_n(x, t; a)$. -/
theorem hasDerivAt_space_heatPolynomial_succ (a : ℝ) (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y ↦ heatPolynomial a (n + 1) y t)
      (((n + 1 : ℕ) : ℝ) * heatPolynomial a n x t) x := by
  have hterm : ∀ m : ℕ,
      HasDerivAt
        (fun y : ℝ ↦ a ^ (2 * m) * ((n + 1).factorial : ℝ) /
          ((m.factorial : ℝ) * ((n + 1 - 2 * m).factorial : ℝ)) * y ^ (n + 1 - 2 * m) * t ^ m)
        (a ^ (2 * m) * ((n + 1).factorial : ℝ) /
          ((m.factorial : ℝ) * ((n + 1 - 2 * m).factorial : ℝ)) *
          (((n + 1 - 2 * m : ℕ) : ℝ) * x ^ (n + 1 - 2 * m - 1)) * t ^ m) x := fun m ↦ by
    simpa [mul_assoc] using
      (((hasDerivAt_pow (n + 1 - 2 * m) x).const_mul
        (a ^ (2 * m) * ((n + 1).factorial : ℝ) /
          ((m.factorial : ℝ) * ((n + 1 - 2 * m).factorial : ℝ)))).mul_const (t ^ m))
  have hsum : HasDerivAt (fun y ↦ heatPolynomial a (n + 1) y t)
      (∑ m ∈ Finset.range ((n + 1) / 2 + 1),
        a ^ (2 * m) * ((n + 1).factorial : ℝ) /
          ((m.factorial : ℝ) * ((n + 1 - 2 * m).factorial : ℝ)) *
          (((n + 1 - 2 * m : ℕ) : ℝ) * x ^ (n + 1 - 2 * m - 1)) * t ^ m) x := by
    rw [show (fun y ↦ heatPolynomial a (n + 1) y t) =
      fun y ↦ ∑ m ∈ Finset.range ((n + 1) / 2 + 1),
        a ^ (2 * m) * ((n + 1).factorial : ℝ) /
          ((m.factorial : ℝ) * ((n + 1 - 2 * m).factorial : ℝ)) * y ^ (n + 1 - 2 * m) * t ^ m
      from rfl]
    exact HasDerivAt.fun_sum fun m _ ↦ hterm m
  refine hsum.congr_deriv ?_
  have hcoeff : ∀ m ∈ Finset.range (n / 2 + 1),
      a ^ (2 * m) * ((n + 1).factorial : ℝ) /
          ((m.factorial : ℝ) * ((n + 1 - 2 * m).factorial : ℝ)) *
          (((n + 1 - 2 * m : ℕ) : ℝ) * x ^ (n + 1 - 2 * m - 1)) * t ^ m =
        ((n + 1 : ℕ) : ℝ) *
          (a ^ (2 * m) * (n.factorial : ℝ) /
            ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ)) *
            x ^ (n - 2 * m) * t ^ m) := by
    intro m hm
    have hle : 2 * m ≤ n := by have := Finset.mem_range.mp hm; omega
    have hsub1 : n + 1 - 2 * m = (n - 2 * m) + 1 := by omega
    have hfac1 : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hfac2 : ((n + 1 - 2 * m).factorial : ℝ) =
        ((n + 1 - 2 * m : ℕ) : ℝ) * ((n - 2 * m).factorial : ℝ) := by
      conv_lhs => rw [hsub1, Nat.factorial_succ]
      rw [← hsub1]; push_cast; rfl
    have hnz : ((n + 1 - 2 * m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 - 2 * m ≠ 0)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrf : ((n - 2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show n + 1 - 2 * m - 1 = n - 2 * m by omega, hfac1, hfac2]; field_simp
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = 2 * k / 2 by omega,
      Finset.sum_congr rfl hcoeff, ← Finset.mul_sum, ← heatPolynomial_def]
  · rw [show (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 by omega, Finset.sum_range_succ,
      show 2 * k + 1 + 1 - 2 * ((2 * k + 1) / 2 + 1) = 0 by omega]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum, ← heatPolynomial_def]

/-- Spatial derivative of $v_0$: $\partial_x v_0(x, t; a) = 0$. -/
theorem deriv_space_heatPolynomial_zero (a x t : ℝ) :
    deriv (fun y ↦ heatPolynomial a 0 y t) x = 0 :=
  (hasDerivAt_space_heatPolynomial_zero a x t).deriv

/-- Appell spatial derivative identity:
$\partial_x v_{n+1}(x, t; a) = (n + 1) v_n(x, t; a)$. -/
theorem deriv_space_heatPolynomial_succ (a : ℝ) (n : ℕ) (x t : ℝ) :
    deriv (fun y ↦ heatPolynomial a (n + 1) y t) x =
      ((n + 1 : ℕ) : ℝ) * heatPolynomial a n x t :=
  (hasDerivAt_space_heatPolynomial_succ a n x t).deriv

/-- Iterated spatial derivative of `heatPolynomial` for $k \le n$:
$$\partial_x^k v_n(x, t; a) = \frac{n!}{(n - k)!} v_{n - k}(x, t; a).$$ -/
theorem iteratedDeriv_space_heatPolynomial_of_le (a : ℝ) {k n : ℕ} (hkn : k ≤ n) (x t : ℝ) :
    iteratedDeriv k (fun y ↦ heatPolynomial a n y t) x =
      (n.factorial : ℝ) / ((n - k).factorial : ℝ) * heatPolynomial a (n - k) x t := by
  induction k generalizing n x with
  | zero =>
    simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0)]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [iteratedDeriv_succ',
      show deriv (fun y ↦ heatPolynomial a (m + 1) y t) =
        fun y ↦ ((m + 1 : ℕ) : ℝ) * heatPolynomial a m y t from
          funext fun y ↦ deriv_space_heatPolynomial_succ a m y t,
      iteratedDeriv_const_mul_field, ih (by omega) x,
      show m + 1 - (k + 1) = m - k by omega]
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    rw [hfac]; ring

/-- Iterated spatial derivative of `heatPolynomial` of order strictly exceeding the degree:
$\partial_x^k v_n(x, t; a) = 0$ whenever $n < k$. -/
theorem iteratedDeriv_space_heatPolynomial_of_lt (a : ℝ) {n k : ℕ} (hnk : n < k) (x t : ℝ) :
    iteratedDeriv k (fun y ↦ heatPolynomial a n y t) x = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = (d + 1) + n := ⟨k - n - 1, by omega⟩
  rw [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hn : deriv^[n] (fun y ↦ heatPolynomial a n y t) = fun _ ↦ (n.factorial : ℝ) := by
    ext y
    rw [← iteratedDeriv_eq_iterate, iteratedDeriv_space_heatPolynomial_of_le a le_rfl y t]
    simp
  rw [hn, ← iteratedDeriv_eq_iterate, iteratedDeriv_const]
  simp

/-- At the spatial origin $x = 0$, the first spatial derivative of any even-degree heat polynomial
vanishes: $\partial_x v_n(0, t; a) = 0$ for even $n$. -/
theorem deriv_space_heatPolynomial_zero_of_even (a : ℝ) {n : ℕ} (hn : Even n) (t : ℝ) :
    deriv (fun y ↦ heatPolynomial a n y t) 0 = 0 := by
  rcases hn with ⟨m, rfl⟩
  cases m with
  | zero => exact deriv_space_heatPolynomial_zero a 0 t
  | succ m =>
    rw [show m + 1 + (m + 1) = (2 * m + 1) + 1 by omega, deriv_space_heatPolynomial_succ,
      heatPolynomial_zero_space_of_odd a ⟨m, rfl⟩ t, mul_zero]

/-- At the spatial origin $x = 0$, the first spatial derivative of $v_{2m+1}$ is given by
$\partial_x v_{2m+1}(0, t; a) = \frac{a^{2m} (2m + 1)!}{m!} t^m$. -/
theorem deriv_space_heatPolynomial_zero_odd (a : ℝ) (m : ℕ) (t : ℝ) :
    deriv (fun y ↦ heatPolynomial a (2 * m + 1) y t) 0 =
      a ^ (2 * m) * ((2 * m + 1).factorial : ℝ) / (m.factorial : ℝ) * t ^ m := by
  rw [deriv_space_heatPolynomial_succ, heatPolynomial_zero_space_even]
  have hfac : ((2 * m + 1).factorial : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  rw [hfac]; ring

/-- Time `HasDerivAt` of $v_0$: $\partial_t v_0(x, t; a) = 0$. -/
theorem hasDerivAt_time_heatPolynomial_zero (a x t : ℝ) :
    HasDerivAt (fun τ ↦ heatPolynomial a 0 x τ) 0 t := by
  simpa [heatPolynomial_zero] using hasDerivAt_const t (1 : ℝ)

/-- Time `HasDerivAt` of $v_1$: $\partial_t v_1(x, t; a) = 0$. -/
theorem hasDerivAt_time_heatPolynomial_one (a x t : ℝ) :
    HasDerivAt (fun τ ↦ heatPolynomial a 1 x τ) 0 t := by
  simpa [heatPolynomial_one] using hasDerivAt_const t x

/-- Time `HasDerivAt` of $v_{n+2}$:
$\partial_t v_{n+2}(x, t; a) = a^2 (n + 2)(n + 1) v_n(x, t; a)$. -/
theorem hasDerivAt_time_heatPolynomial_add_two (a : ℝ) (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun τ ↦ heatPolynomial a (n + 2) x τ)
      (a ^ 2 * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * heatPolynomial a n x t) t := by
  have hsum : HasDerivAt (fun τ ↦ heatPolynomial a (n + 2) x τ)
      (∑ m ∈ Finset.range ((n + 2) / 2 + 1),
        a ^ (2 * m) * ((n + 2).factorial : ℝ) /
          ((m.factorial : ℝ) * ((n + 2 - 2 * m).factorial : ℝ)) * x ^ (n + 2 - 2 * m) *
          ((m : ℝ) * t ^ (m - 1))) t := by
    rw [show (fun τ ↦ heatPolynomial a (n + 2) x τ) =
      fun τ ↦ ∑ m ∈ Finset.range ((n + 2) / 2 + 1),
        a ^ (2 * m) * ((n + 2).factorial : ℝ) /
          ((m.factorial : ℝ) * ((n + 2 - 2 * m).factorial : ℝ)) * x ^ (n + 2 - 2 * m) * τ ^ m
      from rfl]
    exact HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_pow m t).const_mul _
  refine hsum.congr_deriv ?_
  rw [show (n + 2) / 2 = n / 2 + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  rw [heatPolynomial_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hn2 : ((n + 2).factorial : ℝ) =
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]; push_cast; ring
  have hm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hrf : ((n - 2 * m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha_pow : a ^ (2 * (m + 1)) = a ^ (2 * m) * a ^ 2 := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
  rw [show n + 2 - 2 * (m + 1) = n - 2 * m by omega, hn2, hm1, ha_pow]; field_simp

/-- Time derivative of $v_{n+2}$:
$\partial_t v_{n+2}(x, t; a) = a^2 (n + 2)(n + 1) v_n(x, t; a)$. -/
theorem deriv_time_heatPolynomial_add_two (a : ℝ) (n : ℕ) (x t : ℝ) :
    deriv (fun τ ↦ heatPolynomial a (n + 2) x τ) t =
      a ^ 2 * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * heatPolynomial a n x t :=
  (hasDerivAt_time_heatPolynomial_add_two a n x t).deriv

/-- Every heat polynomial $v_n(x, t; a)$ satisfies the 1D heat equation
$\partial_t v_n(x, t; a) = a^2 \partial_{xx} v_n(x, t; a)$ for all $(x, t) \in \mathbb{R}^2$. -/
theorem deriv_time_heatPolynomial_eq (a : ℝ) (n : ℕ) (x t : ℝ) :
    deriv (fun τ ↦ heatPolynomial a n x τ) t =
      a ^ 2 * iteratedDeriv 2 (fun y ↦ heatPolynomial a n y t) x := by
  match n with
  | 0 =>
    rw [(hasDerivAt_time_heatPolynomial_zero a x t).deriv,
      iteratedDeriv_space_heatPolynomial_of_lt a (by omega : 0 < 2) x t, mul_zero]
  | 1 =>
    rw [(hasDerivAt_time_heatPolynomial_one a x t).deriv,
      iteratedDeriv_space_heatPolynomial_of_lt a (by omega : 1 < 2) x t, mul_zero]
  | m + 2 =>
    rw [deriv_time_heatPolynomial_add_two,
      iteratedDeriv_space_heatPolynomial_of_le a (by omega : 2 ≤ m + 2) x t]
    simp only [Nat.add_sub_cancel]
    have hfac : ((m + 2).factorial : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hfac]; field_simp

/-! ### 3. Finite Linear Combinations of Heat Polynomials -/

/-- Finite linear combination of Appell–Rosenbloom–Widder heat polynomials of order $N$:
$$P_N(x, t; a, c) = \sum_{n=0}^N c_n \, v_n(x, t; a).$$ -/
@[expose] noncomputable def heatPolyCombo (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), c n * heatPolynomial a n x t

theorem heatPolyCombo_def (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x t : ℝ) :
    heatPolyCombo a N c x t = ∑ n ∈ Finset.range (N + 1), c n * heatPolynomial a n x t := rfl

@[simp, grind =]
theorem heatPolyCombo_zero (a : ℝ) (c : ℕ → ℝ) (x t : ℝ) :
    heatPolyCombo a 0 c x t = c 0 := by simp [heatPolyCombo]

/-- Degree-step expansion of `heatPolyCombo`:
$P_{N+1}(x, t; a, c) = P_N(x, t; a, c) + c_{N+1} v_{N+1}(x, t; a)$. -/
theorem heatPolyCombo_succ (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x t : ℝ) :
    heatPolyCombo a (N + 1) c x t =
      heatPolyCombo a N c x t + c (N + 1) * heatPolynomial a (N + 1) x t := by
  rw [heatPolyCombo_def, Finset.sum_range_succ, ← heatPolyCombo_def]

/-- At initial time $t = 0$, a finite heat-polynomial combination reduces to the ordinary algebraic
polynomial $\sum_{n=0}^N c_n x^n$. -/
theorem heatPolyCombo_zero_time (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    heatPolyCombo a N c x 0 = ∑ n ∈ Finset.range (N + 1), c n * x ^ n := by
  simp [heatPolyCombo_def]

/-- Joint $C^\infty$ smoothness of $(x, t) \mapsto P_N(x, t; a, c)$ on $\mathbb{R}^2$. -/
theorem contDiff_heatPolyCombo (a : ℝ) (N : ℕ) (c : ℕ → ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ heatPolyCombo a N c p.1 p.2) := by
  unfold heatPolyCombo
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_heatPolynomial a n)

private theorem contDiff_space_heatPolynomial (a : ℝ) (n : ℕ) (t : ℝ) (k : ℕ) :
    ContDiff ℝ k (fun y ↦ heatPolynomial a n y t) := by
  unfold heatPolynomial; fun_prop

private theorem contDiff_space_heatPolyCombo (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    ContDiff ℝ k (fun y ↦ heatPolyCombo a N c y t) := by
  unfold heatPolyCombo
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_space_heatPolynomial a n t k)

/-- Linearity of iterated spatial differentiation across `heatPolyCombo`:
$\partial_x^k P_N(x, t; a, c) = \sum_{n=0}^N c_n \partial_x^k v_n(x, t; a)$. -/
theorem iteratedDeriv_space_heatPolyCombo (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (k : ℕ) (x t : ℝ) :
    iteratedDeriv k (fun y ↦ heatPolyCombo a N c y t) x =
      ∑ n ∈ Finset.range (N + 1), c n * iteratedDeriv k (fun y ↦ heatPolynomial a n y t) x := by
  induction N with
  | zero =>
    have h0 : (fun y ↦ heatPolyCombo a 0 c y t) = fun y ↦ c 0 * heatPolynomial a 0 y t := by
      ext y; simp [heatPolyCombo_def]
    rw [h0, Finset.sum_range_one, iteratedDeriv_const_mul_field]
  | succ N ih =>
    have hsucc : (fun y ↦ heatPolyCombo a (N + 1) c y t) =
        (fun y ↦ heatPolyCombo a N c y t) +
          (fun y ↦ c (N + 1) * heatPolynomial a (N + 1) y t) :=
      funext fun y ↦ heatPolyCombo_succ a N c y t
    rw [hsucc, iteratedDeriv_add (contDiff_space_heatPolyCombo a N c t k).contDiffAt
      (contDiff_const.mul (contDiff_space_heatPolynomial a (N + 1) t k)).contDiffAt,
      ih, iteratedDeriv_const_mul_field, ← Finset.sum_range_succ]

private theorem differentiableAt_time_heatPolynomial (a : ℝ) (n : ℕ) (x t : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ heatPolynomial a n x τ) t := by
  unfold heatPolynomial; fun_prop

/-- Every finite heat-polynomial linear combination $P_N(x, t; a, c)$ satisfies the 1D heat
equation $\partial_t P_N(x, t; a, c) = a^2 \partial_{xx} P_N(x, t; a, c)$. -/
theorem deriv_time_heatPolyCombo_eq (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x t : ℝ) :
    deriv (fun τ ↦ heatPolyCombo a N c x τ) t =
      a ^ 2 * iteratedDeriv 2 (fun y ↦ heatPolyCombo a N c y t) x := by
  have hderiv : HasDerivAt (fun τ ↦ heatPolyCombo a N c x τ)
      (∑ n ∈ Finset.range (N + 1),
        c n * deriv (fun τ ↦ heatPolynomial a n x τ) t) t := by
    rw [show (fun τ ↦ heatPolyCombo a N c x τ) =
      fun τ ↦ ∑ n ∈ Finset.range (N + 1), c n * heatPolynomial a n x τ from rfl]
    exact HasDerivAt.fun_sum fun n _ ↦
      (differentiableAt_time_heatPolynomial a n x t).hasDerivAt.const_mul (c n)
  rw [hderiv.deriv, iteratedDeriv_space_heatPolyCombo, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [deriv_time_heatPolynomial_eq]; ring

/-! ### 4. Exponential Generating Series and Hermite Polynomial Identification -/

/-- **Exponential generating series for Appell–Rosenbloom–Widder heat polynomials**:
$$\sum_{n=0}^\infty \frac{v_n(x, t; a)}{n!} z^n = \exp(x z + t a^2 z^2) = g(x, t, z; a)$$
for all $a, x, t, z \in \mathbb{R}$. -/
theorem hasSum_heatPolynomial_div_factorial (a x t z : ℝ) :
    HasSum (fun n : ℕ ↦ heatPolynomial a n x t / (n.factorial : ℝ) * z ^ n)
      (heatGenFun a x t z) := by
  let f : ℕ → ℝ := fun p ↦ (x * z) ^ p / (p.factorial : ℝ)
  let g : ℕ → ℝ := fun m ↦ (t * a ^ 2 * z ^ 2) ^ m / (m.factorial : ℝ)
  have hf_sum : HasSum f (Real.exp (x * z)) := by
    simpa only [f, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (x * z)
  have hg_sum : HasSum g (Real.exp (t * a ^ 2 * z ^ 2)) := by
    simpa only [g, Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (t * a ^ 2 * z ^ 2)
  have hf_norm : Summable (fun p ↦ ‖f p‖) := by
    have h1 : HasSum (fun p : ℕ ↦ |x * z| ^ p / (p.factorial : ℝ)) (Real.exp |x * z|) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp |x * z|
    refine h1.summable.congr fun p ↦ ?_
    rw [Real.norm_eq_abs]; simp only [f, abs_div, abs_pow, Nat.abs_cast]
  have hg_norm : Summable (fun m ↦ ‖g m‖) := by
    have h2 : HasSum (fun m : ℕ ↦ |t * a ^ 2 * z ^ 2| ^ m / (m.factorial : ℝ))
        (Real.exp |t * a ^ 2 * z ^ 2|) := by
      simpa only [Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp |t * a ^ 2 * z ^ 2|
    refine h2.summable.congr fun m ↦ ?_
    rw [Real.norm_eq_abs]; simp only [g, abs_div, abs_pow, Nat.abs_cast]
  have hprod_summable : Summable (fun pm : ℕ × ℕ ↦ f pm.1 * g pm.2) :=
    summable_mul_of_summable_norm hf_norm hg_norm
  have hprod : HasSum (fun pm : ℕ × ℕ ↦ f pm.1 * g pm.2) (heatGenFun a x t z) := by
    have htsum := tsum_mul_tsum_of_summable_norm hf_norm hg_norm
    rw [hf_sum.tsum_eq, hg_sum.tsum_eq, ← Real.exp_add, ← heatGenFun_def] at htsum
    exact htsum ▸ hprod_summable.hasSum
  let e : (Σ n : ℕ, Fin (n / 2 + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.1 - 2 * s.2.val, s.2.val)
      invFun := fun pm ↦ ⟨pm.1 + 2 * pm.2, ⟨pm.2, by omega⟩⟩
      left_inv := fun ⟨n, ⟨m, hm⟩⟩ ↦ by
        have h1 : n - 2 * m + 2 * m = n := by omega
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (fun k ↦ k / 2 + 1) h1)).mpr rfl)
      right_inv := fun ⟨p, m⟩ ↦ by ext <;> dsimp; omega }
  have hsigma : HasSum (fun s : Σ n : ℕ, Fin (n / 2 + 1) ↦
      f (e s).1 * g (e s).2) (heatGenFun a x t z) :=
    e.hasSum_iff.mpr hprod
  have hfiber : ∀ n : ℕ,
      HasSum (fun m : Fin (n / 2 + 1) ↦ f (e ⟨n, m⟩).1 * g (e ⟨n, m⟩).2)
        (heatPolynomial a n x t / (n.factorial : ℝ) * z ^ n) := by
    intro n
    have hsum_eq : (∑ m : Fin (n / 2 + 1), f (e ⟨n, m⟩).1 * g (e ⟨n, m⟩).2) =
        heatPolynomial a n x t / (n.factorial : ℝ) * z ^ n := by
      change (∑ m : Fin (n / 2 + 1), f (n - 2 * m.val) * g m.val) = _
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ f (n - 2 * m) * g m) (n / 2 + 1)]
      rw [heatPolynomial_def, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : 2 * m ≤ n := by have := Finset.mem_range.mp hm; omega
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hrf : ((n - 2 * m).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp [f, g]
      have hz : z ^ (n - 2 * m) * (z ^ 2) ^ m = z ^ n := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [mul_pow x z, mul_pow (t * a ^ 2) (z ^ 2), mul_pow t (a ^ 2), ← pow_mul a 2 m]
      field_simp
      linear_combination (a ^ (2 * m) * x ^ (n - 2 * m) * t ^ m) * hz
    exact hsum_eq ▸ hasSum_fintype (fun m : Fin (n / 2 + 1) ↦ f (e ⟨n, m⟩).1 * g (e ⟨n, m⟩).2)
  exact hsigma.sigma hfiber

/-- Summability of the exponential generating series
$\sum_{n=0}^\infty \frac{v_n(x, t; a)}{n!} z^n$ for all $a, x, t, z \in \mathbb{R}$. -/
theorem summable_heatPolynomial_div_factorial (a x t z : ℝ) :
    Summable (fun n : ℕ ↦ heatPolynomial a n x t / (n.factorial : ℝ) * z ^ n) :=
  (hasSum_heatPolynomial_div_factorial a x t z).summable

/-- Evaluation of the `tsum` of the exponential generating series:
$\sum_{n=0}^\infty \frac{v_n(x, t; a)}{n!} z^n = g(x, t, z; a)$. -/
theorem tsum_heatPolynomial_div_factorial (a x t z : ℝ) :
    (∑' n : ℕ, heatPolynomial a n x t / (n.factorial : ℝ) * z ^ n) = heatGenFun a x t z :=
  (hasSum_heatPolynomial_div_factorial a x t z).tsum_eq

/-- Counterexample witness showing that the $1 / n!$ normalization in
`tsum_heatPolynomial_div_factorial` is indispensable: at $a = 1$, $x = 1$, $t = 0$, $z = 1/2$,
the unnormalized ordinary series $\sum_{n=0}^\infty v_n(1, 0; 1) (1/2)^n$ sums to $2$, whereas
$g(1, 0, 1/2; 1) = e^{1/2} \neq 2$. -/
theorem tsum_heatPolynomial_unnormalized_ne_heatGenFun :
    (∑' n : ℕ, heatPolynomial 1 n 1 0 * ((1 / 2 : ℝ) ^ n)) = 2 ∧
      heatGenFun 1 1 0 (1 / 2) ≠ 2 := by
  refine ⟨?_, ?_⟩
  · simp only [heatPolynomial_zero_time, one_pow, one_mul]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  · rw [heatGenFun_zero_time, one_mul]
    intro h
    have hsq : Real.exp 1 = 4 := by
      have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = 4 := by rw [h]; norm_num
      rw [← Real.exp_add] at h1; norm_num at h1; exact h1
    linarith [Real.exp_one_lt_three]

private theorem derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => rw [Polynomial.hermite_one, Polynomial.hermite_zero]; simp
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), map_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_natCast_mul]
    have hsub : Polynomial.X * (((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n) -
        ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.derivative (Polynomial.hermite n) =
        ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite (n + 1) := by
      rw [Polynomial.hermite_succ n]; ring
    rw [add_sub_assoc, hsub]; push_cast; ring

private theorem hermite_succ_succ (n : ℕ) :
    Polynomial.hermite (n + 2) =
      Polynomial.X * Polynomial.hermite (n + 1) -
        ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  rw [Polynomial.hermite_succ (n + 1), derivative_hermite_succ]

/-- **Backward-time Hermite polynomial bridge**: for $t < 0$ and $a \neq 0$, the heat polynomial
$v_n(x, t; a)$ is the scaled probabilists' Hermite polynomial `Polynomial.hermite n`:
$$v_n(x, t; a) = \left(\sqrt{-2 a^2 t}\right)^n
  \mathrm{He}_n\!\left(\frac{x}{\sqrt{-2 a^2 t}}\right).$$ -/
theorem heatPolynomial_eq_hermite_of_neg {a t : ℝ} (n : ℕ) (x : ℝ) (ha : a ≠ 0) (ht : t < 0) :
    heatPolynomial a n x t =
      (Real.sqrt (-2 * a ^ 2 * t)) ^ n *
        Polynomial.aeval (x / Real.sqrt (-2 * a ^ 2 * t)) (Polynomial.hermite n) := by
  set σ : ℝ := Real.sqrt (-2 * a ^ 2 * t)
  have hpos : 0 < -2 * a ^ 2 * t := by have := sq_pos_of_ne_zero ha; nlinarith
  have hσ_ne : σ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hσ_sq : σ ^ 2 = -2 * a ^ 2 * t := Real.sq_sqrt hpos.le
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [heatPolynomial_one, pow_one, Polynomial.hermite_one, Polynomial.aeval_X,
        mul_div_cancel₀ _ hσ_ne]
    | m + 2 =>
      rw [heatPolynomial_succ_succ, ih (m + 1) (by omega), ih m (by omega), hermite_succ_succ,
        map_sub, map_mul, map_mul, Polynomial.aeval_X, map_natCast]
      have ht1 : σ ^ (m + 2) * (x / σ * Polynomial.aeval (x / σ) (Polynomial.hermite (m + 1))) =
          x * (σ ^ (m + 1) * Polynomial.aeval (x / σ) (Polynomial.hermite (m + 1))) := by
        have hxσ : σ ^ (m + 2) * (x / σ) = x * σ ^ (m + 1) := by
          rw [show σ ^ (m + 2) * (x / σ) = (σ * (x / σ)) * σ ^ (m + 1) by ring,
            mul_div_cancel₀ _ hσ_ne]
        linear_combination Polynomial.aeval (x / σ) (Polynomial.hermite (m + 1)) * hxσ
      have ht2 : σ ^ (m + 2) *
          (((m + 1 : ℕ) : ℝ) * Polynomial.aeval (x / σ) (Polynomial.hermite m)) =
          -2 * ((m + 1 : ℕ) : ℝ) * a ^ 2 * t *
            (σ ^ m * Polynomial.aeval (x / σ) (Polynomial.hermite m)) := by
        rw [show σ ^ (m + 2) = σ ^ 2 * σ ^ m by ring, hσ_sq]
        ring
      rw [mul_sub, ht1, ht2]
      ring

end PaperLib.PDE
