module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Harmonic Sums and Logarithmic Ratio Bounds

This module develops telescoping logarithmic upper bounds for harmonic numbers and scaled harmonic
sums, explicit rational lower bounds for $\log 4$ and $\log 8$, fourth-root majorization of the
natural logarithm, quantitative decay estimates for $(2 + 2 \log x - 2 \log y) / y$ across the
intermediate regime $\sqrt{x} \le y$, sharp linear and cubic rational enclosures for symmetric
logarithmic ratios $\log\frac{1 + u}{1 - u}$ on $[0, 1)$, endpoint, midpoint-logarithmic, and
logarithm-free rational sandwiches for shifted harmonic intervals $\sum_{n=A}^B \frac{1}{n}$, and
exact evaluations for finite and infinite quadratic reciprocal telescoping sums
$\sum_{n=M}^\infty \frac{2}{n (n - 1)} = \frac{2}{M - 1}$, following.

## Main declarations

- `Finset.sum_Icc_sub'`: backward-difference telescoping $\sum_{n=A}^B (f(n) - f(n + 1)) =
  f(A) - f(B + 1)$ in any additive commutative group.
- `Real.one_div_add_one_lt_log_add_one_sub_log`, `Real.sum_Icc_inv_eq_harmonic`,
  `Real.sum_Icc_one_div_eq_harmonic`,
  `Real.sum_Icc_one_div_le_one_add_log`, `Real.sum_Icc_one_div_lt_one_add_log`,
  `Real.harmonic_lt_one_add_log`: logarithmic increment inequality, `@[simp]` bridge from
  $\sum_{k=1}^K \frac{1}{k}$ to `harmonic`, and non-strict ($K \ge 1$) and strict ($K \ge 2$)
  upper bounds $1 + \log K$.
- `Real.sum_Icc_two_div_mul_lt`, `Real.sum_Icc_two_div_mul_le`: logarithmic ratio bounds for
  scaled harmonic sums over $\{1, \dots, \lfloor n / m \rfloor\}$.
- `Real.thirteen_div_twelve_lt_log_four`, `Real.one_lt_one_sub_two_add_two_log_sub_div`,
  `Real.two_lt_log_eight`: explicit rational lower bounds $\frac{13}{12} < \log 4$ and
  $2 < \log 8$, together with linear-multiple excess positivity when $4 x \le y$.
- `Real.two_add_two_log_sub_div_le_two_add_log_div_sqrt`,
  `Real.two_add_two_log_sub_div_lt_two_mul_log_div_sqrt`,
  `Real.log_le_four_mul_sqrt_sqrt_sub_four`,
  `Real.two_mul_log_div_sqrt_lt_eight_div_sqrt_sqrt`,
  `Real.two_add_two_log_sub_div_lt_of_gt`: fourth-root majorization $\log x \le 4 x^{1/4} - 4$ and
  quantitative decay bounds for $(2 + 2 \log x - 2 \log y) / y$ when $\sqrt{x} \le y$.
- `Real.hasDerivAt_log_one_add_div_one_sub`, `Real.two_mul_lt_log_one_add_div_one_sub`,
  `Real.two_mul_le_log_one_add_div_one_sub`, `Real.log_one_add_div_one_sub_lt`,
  `Real.log_one_add_div_one_sub_le`: derivative and linear/cubic rational enclosures for
  $\log\frac{1 + u}{1 - u}$ on $[0, 1)$.
- `Real.log_div_lt_sum_Icc_one_div`, `Real.sum_Icc_one_div_lt_log_div`,
  `Real.sum_Icc_one_div_lt_log_two_mul_add_one_div`,
  `Real.log_two_mul_add_one_div_sub_lt_sum_Icc_one_div`,
  `Real.log_two_mul_add_one_div_sub_one_div_twelve_mul_sq_lt_sum_Icc_one_div`,
  `Real.log_two_mul_add_one_div_sub_one_div_eight_mul_sq_lt_sum_Icc_one_div`,
  `Real.sum_Icc_one_div_lt_two_mul_div_add`, `Real.two_mul_div_sub_lt_sum_Icc_one_div`,
  `Real.two_mul_div_sub_one_div_twelve_mul_sq_lt_sum_Icc_one_div`: endpoint, midpoint-logarithmic,
  and logarithm-free rational sandwiches for $\sum_{n=A}^B \frac{1}{n}$.
- `Real.sum_Icc_one_div_mul_sub_one`, `Real.sum_Icc_two_div_mul_sub_one`,
  `Real.hasSum_one_div_nat_add_mul_sub_one`, `Real.summable_one_div_nat_add_mul_sub_one`,
  `Real.tsum_one_div_nat_add_mul_sub_one`, `Real.hasSum_two_div_nat_add_mul_sub_one`,
  `Real.summable_two_div_nat_add_mul_sub_one`, `Real.tsum_two_div_nat_add_mul_sub_one`,
  `Real.hasSum_one_div_subtype_ge_mul_sub_one`, `Real.summable_one_div_subtype_ge_mul_sub_one`,
  `Real.tsum_one_div_subtype_ge_mul_sub_one`, `Real.hasSum_two_div_subtype_ge_mul_sub_one`,
  `Real.summable_two_div_subtype_ge_mul_sub_one`, `Real.tsum_two_div_subtype_ge_mul_sub_one`:
  finite and infinite quadratic reciprocal telescoping series over shifted indices and
  $\{n \in \mathbb{N} : M \le n\}$.

## References

* Raffaele Salvia, *A New Lower Bound for the Distinct Distance Constant*, arXiv:1412.7157
  (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Finset

/-! ### Backward-Difference Telescoping over Integer Intervals -/

/-- For any function $f : \mathbb{N} \to G$ into an additive commutative group and any natural
numbers $A \le B$, the backward-difference sum over $[A, B]$ telescopes to $f(A) - f(B + 1)$. -/
theorem sum_Icc_sub' {G : Type*} [AddCommGroup G] {A B : ℕ} (hAB : A ≤ B) (f : ℕ → G) :
    ∑ n ∈ Finset.Icc A B, (f n - f (n + 1)) = f A - f (B + 1) := by
  calc
    ∑ n ∈ Finset.Icc A B, (f n - f (n + 1))
      = -∑ n ∈ Finset.Icc A B, (f (n + 1) - f n) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ by abel
    _ = -(f (B + 1) - f A) := by rw [Finset.sum_Icc_sub hAB f]
    _ = f A - f (B + 1) := by abel

end Finset

namespace Real

/-! ### Logarithmic Bounds for Harmonic Numbers and Scaled Sums -/

/-- Let $x > 0$ be a real number. Then $\frac{1}{x + 1} < \log(x + 1) - \log x$. -/
theorem one_div_add_one_lt_log_add_one_sub_log {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by linarith
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hx hx1)
    ((div_lt_one hx1).mpr (lt_add_one x)).ne
  have hsub : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  rw [Real.log_div hx.ne' hx1.ne', hsub] at hlt
  linarith

/-- For every natural number $K$, the real reciprocal sum $\sum_{k=1}^K k^{-1}$ equals the coerced
$K$-th harmonic number $H_K$ (`harmonic`). -/
@[simp, grind =]
theorem sum_Icc_inv_eq_harmonic (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹) = (harmonic K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih, harmonic_succ]
    push_cast
    rfl

/-- For every natural number $K$, the real harmonic sum $\sum_{k=1}^K \frac{1}{k}$ equals the
coerced $K$-th harmonic number $H_K$ (`harmonic`). -/
@[grind =]
theorem sum_Icc_one_div_eq_harmonic (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k) = (harmonic K : ℝ) := by
  simp

/-- For every natural number $K \ge 1$, the harmonic sum satisfies
$\sum_{k=1}^K \frac{1}{k} \le 1 + \log K$. -/
theorem sum_Icc_one_div_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
  induction hK with
  | refl => simp
  | @step k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_right_of_le hk)]
    have hstep := one_div_add_one_lt_log_add_one_sub_log (Nat.cast_pos.mpr hk)
    push_cast at hstep ⊢
    linarith

/-- For every natural number $K \ge 2$, the harmonic sum satisfies the strict upper bound
$\sum_{k=1}^K \frac{1}{k} < 1 + \log K$. -/
theorem sum_Icc_one_div_lt_one_add_log {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) < 1 + Real.log (K : ℝ) := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 1 ≤ k ∧ K = k + 1 := ⟨K - 1, by omega, by omega⟩
  rw [Finset.sum_Icc_succ_top (Nat.le_add_right_of_le hk)]
  have hle := sum_Icc_one_div_le_one_add_log hk
  have hstep := one_div_add_one_lt_log_add_one_sub_log (Nat.cast_pos.mpr hk)
  push_cast at hstep ⊢
  linarith

/-- For every natural number $K \ge 2$, the $K$-th harmonic number satisfies the strict upper bound
$H_K < 1 + \log K$. -/
theorem harmonic_lt_one_add_log {K : ℕ} (hK : 2 ≤ K) :
    (harmonic K : ℝ) < 1 + Real.log (K : ℝ) := by
  rw [← sum_Icc_one_div_eq_harmonic]
  exact sum_Icc_one_div_lt_one_add_log hK

/-- Let $m, n \in \mathbb{N}$ satisfy $1 \le m$ and $m < n$. Then
$\sum_{k=1}^{\lfloor n/m \rfloor} \frac{2}{k m} < \frac{2 + 2 \log n - 2 \log m}{m}$. -/
theorem sum_Icc_two_div_mul_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∑ k ∈ Finset.Icc 1 (n / m), (2 / ((k : ℝ) * (m : ℝ))) <
      (2 + 2 * Real.log (n : ℝ) - 2 * Real.log (m : ℝ)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK : 1 ≤ n / m := Nat.div_pos hmn.le hm
  have hrewrite : ∑ k ∈ Finset.Icc 1 (n / m), (2 / ((k : ℝ) * (m : ℝ))) =
      (2 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 (n / m), (1 / (k : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrewrite]
  rcases eq_or_ne (n / m) 1 with hK1 | hKne1
  · rw [hK1, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, mul_one,
      div_lt_div_iff_of_pos_right hm_pos]
    linarith [Real.log_lt_log hm_pos (by exact_mod_cast hmn : (m : ℝ) < n)]
  · have hlog_le : Real.log ((n / m : ℕ) : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hn_pos.ne' hm_pos.ne']
      exact Real.log_le_log (by positivity) Nat.cast_div_le
    calc
      (2 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 (n / m), (1 / (k : ℝ))
        < (2 / (m : ℝ)) * (1 + Real.log ((n / m : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_left (sum_Icc_one_div_lt_one_add_log (by omega)) (by positivity)
      _ ≤ (2 / (m : ℝ)) * (1 + (Real.log (n : ℝ) - Real.log (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 + 2 * Real.log (n : ℝ) - 2 * Real.log (m : ℝ)) / (m : ℝ) := by ring

/-- Let $m, n \in \mathbb{N}$ satisfy $1 \le m$ and $m \le n$. Then
$\sum_{k=1}^{\lfloor n/m \rfloor} \frac{2}{k m} \le \frac{2 + 2 \log n - 2 \log m}{m}$. -/
theorem sum_Icc_two_div_mul_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / m), (2 / ((k : ℝ) * (m : ℝ))) ≤
      (2 + 2 * Real.log (n : ℝ) - 2 * Real.log (m : ℝ)) / (m : ℝ) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · rw [Nat.div_self hm, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul,
      add_sub_cancel_right]
  · exact (sum_Icc_two_div_mul_lt hm hlt).le

/-! ### Numerical Logarithmic Lower Bounds and Intermediate Regime Decay -/

/-- The natural logarithm of $4$ satisfies the rational lower bound $\frac{13}{12} < \log 4$. -/
theorem thirteen_div_twelve_lt_log_four : (13 : ℝ) / 12 < Real.log 4 := by
  have h1 := one_div_add_one_lt_log_add_one_sub_log (x := 1) zero_lt_one
  have h2 := one_div_add_one_lt_log_add_one_sub_log (x := 2) zero_lt_two
  have h3 := one_div_add_one_lt_log_add_one_sub_log (x := 3) (by norm_num)
  norm_num at h1 h2 h3
  linarith

/-- Let $x, y \in \mathbb{R}$ satisfy $0 < x$ and $4 x \le y$. Then
$1 < 1 - \frac{2 + 2 \log x - 2 \log y}{y} - \frac{1}{12 y}$. -/
theorem one_lt_one_sub_two_add_two_log_sub_div {x y : ℝ} (hx : 0 < x) (hy : 4 * x ≤ y) :
    1 < 1 - (2 + 2 * Real.log x - 2 * Real.log y) / y - 1 / (12 * y) := by
  have hy_pos : 0 < y := by linarith
  have hlog_y : Real.log 4 + Real.log x ≤ Real.log y := by
    rw [← Real.log_mul (by norm_num) hx.ne']
    exact Real.log_le_log (by positivity) hy
  have hlog4 := thirteen_div_twelve_lt_log_four
  suffices (2 + 2 * Real.log x - 2 * Real.log y) / y + 1 / (12 * y) < 0 by linarith
  have hcomb : (2 + 2 * Real.log x - 2 * Real.log y) / y + 1 / (12 * y) =
      (25 + 24 * Real.log x - 24 * Real.log y) / (12 * y) := by field_simp; ring
  rw [hcomb]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- The natural logarithm of $8$ satisfies the integer lower bound $2 < \log 8$. -/
theorem two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  have h16 := one_div_add_one_lt_log_add_one_sub_log (x := 15) (by norm_num)
  have hlog_pow : Real.log (((16 : ℝ) / 15) ^ 32) < Real.log 8 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hlog_pow
  norm_num at h16 hlog_pow
  linarith

/-- Let $x, y \in \mathbb{R}$ satisfy $1 \le x$ and $\sqrt{x} \le y$. Then
$\frac{2 + 2 \log x - 2 \log y}{y} \le \frac{2 + \log x}{\sqrt{x}}$. -/
theorem two_add_two_log_sub_div_le_two_add_log_div_sqrt {x y : ℝ} (hx : 1 ≤ x)
    (hy : Real.sqrt x ≤ y) :
    (2 + 2 * Real.log x - 2 * Real.log y) / y ≤ (2 + Real.log x) / Real.sqrt x := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hy_pos : 0 < y := hsqrt_pos.trans_le hy
  have hlog_y : Real.log x / 2 ≤ Real.log y := by
    rw [← Real.log_sqrt hx_pos.le]
    exact Real.log_le_log hsqrt_pos hy
  have hlog_x_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  calc
    (2 + 2 * Real.log x - 2 * Real.log y) / y
      ≤ (2 + Real.log x) / y := div_le_div_of_nonneg_right (by linarith) hy_pos.le
    _ ≤ (2 + Real.log x) / Real.sqrt x :=
        div_le_div_of_nonneg_left (by positivity) hsqrt_pos hy

/-- Let $x, y \in \mathbb{R}$ satisfy $8 \le x$ and $\sqrt{x} \le y$. Then
$\frac{2 + 2 \log x - 2 \log y}{y} < \frac{2 \log x}{\sqrt{x}}$. -/
theorem two_add_two_log_sub_div_lt_two_mul_log_div_sqrt {x y : ℝ} (hx : 8 ≤ x)
    (hy : Real.sqrt x ≤ y) :
    (2 + 2 * Real.log x - 2 * Real.log y) / y < 2 * Real.log x / Real.sqrt x := by
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have h2_lt_log : (2 : ℝ) < Real.log x :=
    two_lt_log_eight.trans_le (Real.log_le_log (by norm_num) hx)
  refine (two_add_two_log_sub_div_le_two_add_log_div_sqrt hx1 hy).trans_lt ?_
  exact div_lt_div_of_pos_right (by linarith) hsqrt_pos

/-- Let $x > 0$ be a real number. Then $\log x \le 4 x^{1/4} - 4$. -/
theorem log_le_four_mul_sqrt_sqrt_sub_four {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) - 4 := by
  have h1 : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx))
  rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx.le] at h1
  linarith

/-- Let $x > 0$ be a real number. Then $\frac{2 \log x}{\sqrt{x}} < \frac{8}{x^{1/4}}$. -/
theorem two_mul_log_div_sqrt_lt_eight_div_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    2 * Real.log x / Real.sqrt x < 8 / Real.sqrt (Real.sqrt x) := by
  let r := Real.sqrt (Real.sqrt x)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hr_sq : r * r = Real.sqrt x := Real.mul_self_sqrt (Real.sqrt_nonneg x)
  have hlog : Real.log x ≤ 4 * r - 4 := log_le_four_mul_sqrt_sqrt_sub_four hx
  calc
    2 * Real.log x / Real.sqrt x
      ≤ (8 * r - 8) / Real.sqrt x :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ < (8 * r) / Real.sqrt x :=
        div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr hx)
    _ = (8 * r) / (r * r) := by rw [hr_sq]
    _ = 8 / r := mul_div_mul_right 8 r hr_pos.ne'

/-- Let $\varepsilon > 0$ be a real number, and let $x, y \in \mathbb{R}$ satisfy $8 \le x$,
$(8 / \varepsilon)^4 < x$, and $\sqrt{x} \le y$. Then
$\frac{2 + 2 \log x - 2 \log y}{y} < \varepsilon$. -/
theorem two_add_two_log_sub_div_lt_of_gt {ε x y : ℝ} (hε : 0 < ε)
    (hx : 8 ≤ x) (hgt : (8 / ε) ^ 4 < x) (hy : Real.sqrt x ≤ y) :
    (2 + 2 * Real.log x - 2 * Real.log y) / y < ε := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.sqrt x) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hdiv : 8 / Real.sqrt (Real.sqrt x) < ε := by
    rw [div_lt_comm₀ hsqrt_pos hε, Real.lt_sqrt (by positivity), Real.lt_sqrt (by positivity)]
    linarith [show ((8 / ε) ^ 2) ^ 2 = (8 / ε) ^ 4 by ring]
  exact (two_add_two_log_sub_div_lt_two_mul_log_div_sqrt hx hy).trans
    ((two_mul_log_div_sqrt_lt_eight_div_sqrt_sqrt hx_pos).trans hdiv)

/-! ### Rational Enclosures for Symmetric Logarithmic Ratios -/

/-- For any real number $t \in (-1, 1)$, the function $x \mapsto \log\frac{1 + x}{1 - x}$ has
derivative $\frac{2}{1 - t^2}$ at $t$. -/
theorem hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht₀ : -1 < t) (ht₁ : t < 1) :
    HasDerivAt (fun x ↦ Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have h := (Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range 0 ht₀ ht₁).const_mul 2
  have hfn : (fun y ↦ 2 * (1 / 2 * Real.log ((1 + y) / (1 - y)) -
      ∑ i ∈ Finset.range 0, y ^ (2 * i + 1) / (2 * (i : ℝ) + 1))) =
      fun x ↦ Real.log ((1 + x) / (1 - x)) := by
    ext y
    simp
  rw [hfn] at h
  exact h.congr_deriv (by ring)

/-- Let $u \in \mathbb{R}$ satisfy $0 < u < 1$. Then
$2 u < \log\left(\frac{1 + u}{1 - u}\right)$. -/
theorem two_mul_lt_log_one_add_div_one_sub {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    2 * u < Real.log ((1 + u) / (1 - u)) := by
  let F : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) - 2 * t
  let F' : ℝ → ℝ := fun t ↦ 2 * t ^ 2 / (1 - t ^ 2)
  have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt F (F' t) t := fun t ht ↦ by
    have ht₀ : -1 < t := by linarith [ht.1]
    have ht₁ : t < 1 := lt_of_le_of_lt ht.2 hu₁
    have hd : HasDerivAt F (2 / (1 - t ^ 2) - 2 * 1) t :=
      (hasDerivAt_log_one_add_div_one_sub ht₀ ht₁).sub ((hasDerivAt_id t).const_mul 2)
    refine hd.congr_deriv ?_
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
    dsimp only [F']
    field_simp [hne]
    ring
  have hmono : StrictMonoOn F (Set.Icc 0 u) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 u)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := ht.1
        have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu₁]
        dsimp only [F']
        positivity
  have hlt := hmono ⟨le_rfl, hu₀.le⟩ ⟨hu₀.le, le_rfl⟩ hu₀
  dsimp only [F] at hlt
  simp only [add_zero, sub_zero, div_self one_ne_zero, Real.log_one, mul_zero] at hlt
  linarith

/-- Let $u \in \mathbb{R}$ satisfy $0 \le u < 1$. Then
$2 u \le \log\left(\frac{1 + u}{1 - u}\right)$. -/
theorem two_mul_le_log_one_add_div_one_sub {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  rcases eq_or_lt_of_le hu₀ with rfl | hpos
  · simp
  · exact (two_mul_lt_log_one_add_div_one_sub hpos hu₁).le

/-- Let $u \in \mathbb{R}$ satisfy $0 < u < 1$. Then
$\log\left(\frac{1 + u}{1 - u}\right) < 2 u + \frac{2 u^3}{3 (1 - u^2)}$. -/
theorem log_one_add_div_one_sub_lt {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  have hu_sq : 0 < 1 - u ^ 2 := by nlinarith
  let G : ℝ → ℝ := fun t ↦
    2 * t + 2 * t ^ 3 / (3 * (1 - u ^ 2)) - Real.log ((1 + t) / (1 - t))
  let G' : ℝ → ℝ := fun t ↦ 2 * t ^ 2 * (u ^ 2 - t ^ 2) / ((1 - u ^ 2) * (1 - t ^ 2))
  have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt G (G' t) t := fun t ht ↦ by
    have ht₀ : -1 < t := by linarith [ht.1]
    have ht₁ : t < 1 := lt_of_le_of_lt ht.2 hu₁
    have hd_lin : HasDerivAt (fun x ↦ 2 * x) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    have hd_cub : HasDerivAt (fun x ↦ 2 * x ^ 3 / (3 * (1 - u ^ 2)))
        (2 * (3 * t ^ (3 - 1)) / (3 * (1 - u ^ 2))) t :=
      ((hasDerivAt_pow 3 t).const_mul 2).div_const (3 * (1 - u ^ 2))
    have hd : HasDerivAt G
        (2 * 1 + 2 * (3 * t ^ (3 - 1)) / (3 * (1 - u ^ 2)) - 2 / (1 - t ^ 2)) t :=
      (hd_lin.add hd_cub).sub (hasDerivAt_log_one_add_div_one_sub ht₀ ht₁)
    refine hd.congr_deriv ?_
    have ht_sq : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hu_sq_ne : 1 - u ^ 2 ≠ 0 := hu_sq.ne'
    dsimp only [G']
    field_simp [ht_sq, hu_sq_ne]
    ring
  have hmono : StrictMonoOn G (Set.Icc 0 u) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 u)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := ht.1
        have h_diff : 0 < u ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have ht_sq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hu₁]
        dsimp only [G']
        positivity
  have hlt := hmono ⟨le_rfl, hu₀.le⟩ ⟨hu₀.le, le_rfl⟩ hu₀
  dsimp only [G] at hlt
  have hG0 : 2 * (0 : ℝ) + 2 * (0 : ℝ) ^ 3 / (3 * (1 - u ^ 2)) -
      Real.log ((1 + 0) / (1 - 0)) = 0 := by simp
  linarith

/-- Let $u \in \mathbb{R}$ satisfy $0 \le u < 1$. Then
$\log\left(\frac{1 + u}{1 - u}\right) \le 2 u + \frac{2 u^3}{3 (1 - u^2)}$. -/
theorem log_one_add_div_one_sub_le {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  rcases eq_or_lt_of_le hu₀ with rfl | hpos
  · simp
  · exact (log_one_add_div_one_sub_lt hpos hu₁).le

/-! ### Shifted Harmonic Interval Logarithmic and Rational Enclosures -/

/-- Let $A, B \in \mathbb{N}$ satisfy $1 \le A$ and $A \le B$. Then
$\log\left(\frac{B + 1}{A}\right) < \sum_{n=A}^B \frac{1}{n}$. -/
theorem log_div_lt_sum_Icc_one_div {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log (((B + 1 : ℕ) : ℝ) / (A : ℝ)) < ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) := by
  have hA_pos : (0 : ℝ) < A := by positivity
  have hB1_pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_div hB1_pos.ne' hA_pos.ne',
    ← Finset.sum_Icc_sub hAB (fun k : ℕ ↦ Real.log (k : ℝ))]
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hAB) fun n hn ↦ ?_
  have hn_ge : 1 ≤ n := hA.trans (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlt : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 := by
    refine Real.log_lt_sub_one_of_pos (div_pos hn1_pos hn_pos) ?_
    rw [ne_eq, div_eq_one_iff_eq hn_pos.ne']
    push_cast
    linarith
  rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlt
  have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
    push_cast
    field_simp [hn_pos.ne']
    ring
  linarith

/-- Let $A, B \in \mathbb{N}$ satisfy $2 \le A$ and $A \le B$. Then
$\sum_{n=A}^B \frac{1}{n} < \log\left(\frac{B}{A - 1}\right)$. -/
theorem sum_Icc_one_div_lt_log_div {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) < Real.log ((B : ℝ) / ((A - 1 : ℕ) : ℝ)) := by
  have hA1 : 1 ≤ A - 1 := by omega
  have hA1_pos : (0 : ℝ) < ((A - 1 : ℕ) : ℝ) := by exact_mod_cast hA1
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  let g : ℕ → ℝ := fun k ↦ Real.log ((k - 1 : ℕ) : ℝ)
  have htele : Real.log ((B : ℝ) / ((A - 1 : ℕ) : ℝ)) =
      ∑ n ∈ Finset.Icc A B, (g (n + 1) - g n) := by
    rw [Finset.sum_Icc_sub hAB g]
    dsimp only [g]
    rw [Nat.add_sub_cancel, Real.log_div hB_pos.ne' hA1_pos.ne']
  rw [htele]
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hAB) fun n hn ↦ ?_
  have hn2 : 2 ≤ n := hA.trans (Finset.mem_Icc.mp hn).1
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hstep := one_div_add_one_lt_log_add_one_sub_log hn1_pos
  have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  dsimp only [g]
  rw [Nat.add_sub_cancel]
  rwa [hn_eq] at hstep

/-- Let $A, B \in \mathbb{N}$ satisfy $1 \le A$ and $A \le B$. Then the shifted harmonic sum
satisfies the strict midpoint-logarithmic upper bound
$\sum_{n=A}^B \frac{1}{n} < \log\left(\frac{2 B + 1}{2 A - 1}\right)$. -/
theorem sum_Icc_one_div_lt_log_two_mul_add_one_div {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) <
      Real.log ((2 * (B : ℝ) + 1) / (2 * (A : ℝ) - 1)) := by
  have hA_real : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hB_real : (1 : ℝ) ≤ B := by exact_mod_cast (hA.trans hAB)
  have h2A_pos : 0 < 2 * (A : ℝ) - 1 := by linarith
  have h2B_pos : 0 < 2 * (B : ℝ) + 1 := by linarith
  let g : ℕ → ℝ := fun k ↦ Real.log (2 * (k : ℝ) - 1)
  have hB_eq : g (B + 1) = Real.log (2 * (B : ℝ) + 1) := by
    dsimp only [g]
    congr 1
    push_cast
    ring
  have htele : Real.log ((2 * (B : ℝ) + 1) / (2 * (A : ℝ) - 1)) =
      ∑ n ∈ Finset.Icc A B, (g (n + 1) - g n) := by
    rw [Finset.sum_Icc_sub hAB g, hB_eq, Real.log_div h2B_pos.ne' h2A_pos.ne']
  rw [htele]
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hAB) fun n hn ↦ ?_
  have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast (hA.trans (Finset.mem_Icc.mp hn).1)
  have hn_pos : (0 : ℝ) < n := by linarith
  have h2n_sub_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have h2n_add_pos : 0 < 2 * (n : ℝ) + 1 := by linarith
  have hu₀ : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hu₁ : 1 / (2 * (n : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hstep := two_mul_lt_log_one_add_div_one_sub hu₀ hu₁
  have hlhs : 2 * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  have harg : (1 + 1 / (2 * (n : ℝ))) / (1 - 1 / (2 * (n : ℝ))) =
      (2 * (n : ℝ) + 1) / (2 * (n : ℝ) - 1) := by field_simp [hn_pos.ne', h2n_sub_pos.ne']
  rw [hlhs, harg, Real.log_div h2n_add_pos.ne' h2n_sub_pos.ne'] at hstep
  have hg_succ : g (n + 1) = Real.log (2 * (n : ℝ) + 1) := by
    dsimp only [g]
    congr 1
    push_cast
    ring
  dsimp only [g] at hg_succ ⊢
  rwa [hg_succ]

/-- Let $A, B \in \mathbb{N}$ satisfy $1 \le A$ and $A \le B$. Then the shifted harmonic sum
satisfies the strict midpoint-logarithmic lower bound
$\log\left(\frac{2 B + 1}{2 A - 1}\right) - \frac{1}{6 (2 A - 1)^2} < \sum_{n=A}^B \frac{1}{n}$. -/
theorem log_two_mul_add_one_div_sub_lt_sum_Icc_one_div {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    Real.log ((2 * (B : ℝ) + 1) / (2 * (A : ℝ) - 1)) - 1 / (6 * (2 * (A : ℝ) - 1) ^ 2) <
      ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) := by
  have hA_real : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hB_real : (1 : ℝ) ≤ B := by exact_mod_cast (hA.trans hAB)
  have h2A_pos : 0 < 2 * (A : ℝ) - 1 := by linarith
  have h2B_pos : 0 < 2 * (B : ℝ) + 1 := by linarith
  let g : ℕ → ℝ := fun k ↦ Real.log (2 * (k : ℝ) - 1)
  let h : ℕ → ℝ := fun k ↦ 1 / (6 * (2 * (k : ℝ) - 1) ^ 2)
  have hsum_lt : ∑ n ∈ Finset.Icc A B, ((g (n + 1) - g n) - (h n - h (n + 1))) <
      ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hAB) fun n hn ↦ ?_
    have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast (hA.trans (Finset.mem_Icc.mp hn).1)
    have hn_pos : (0 : ℝ) < n := by linarith
    have h2n_sub_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
    have h2n_add_pos : 0 < 2 * (n : ℝ) + 1 := by linarith
    have hu₀ : 0 < 1 / (2 * (n : ℝ)) := by positivity
    have hu₁ : 1 / (2 * (n : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hstep := log_one_add_div_one_sub_lt hu₀ hu₁
    have harg : (1 + 1 / (2 * (n : ℝ))) / (1 - 1 / (2 * (n : ℝ))) =
        (2 * (n : ℝ) + 1) / (2 * (n : ℝ) - 1) := by field_simp [hn_pos.ne', h2n_sub_pos.ne']
    have hlhs : 2 * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [harg, Real.log_div h2n_add_pos.ne' h2n_sub_pos.ne', hlhs] at hstep
    have hg_succ : g (n + 1) = Real.log (2 * (n : ℝ) + 1) := by
      dsimp only [g]
      congr 1
      push_cast
      ring
    have hh_succ : h (n + 1) = 1 / (6 * (2 * (n : ℝ) + 1) ^ 2) := by
      dsimp only [h]
      have hcast : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast]
    have hrem : 2 * (1 / (2 * (n : ℝ))) ^ 3 / (3 * (1 - (1 / (2 * (n : ℝ))) ^ 2)) <
        h n - h (n + 1) := by
      rw [hh_succ]
      dsimp only [h]
      have hcube_simp : 2 * (1 / (2 * (n : ℝ))) ^ 3 / (3 * (1 - (1 / (2 * (n : ℝ))) ^ 2)) =
          1 / (3 * (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1)) := by
        have h1 : 1 - (1 / (2 * (n : ℝ))) ^ 2 =
            (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) / (4 * (n : ℝ) ^ 2) := by
          field_simp [hn_pos.ne']
          ring
        rw [h1]
        field_simp [hn_pos.ne', h2n_sub_pos.ne', h2n_add_pos.ne']
        ring
      rw [hcube_simp]
      have hdiff : (1 / (6 * (2 * (n : ℝ) - 1) ^ 2) - 1 / (6 * (2 * (n : ℝ) + 1) ^ 2)) -
          1 / (3 * (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1)) =
          1 / (3 * (n : ℝ) * (2 * (n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2) := by
        field_simp [hn_pos.ne', h2n_sub_pos.ne', h2n_add_pos.ne']
        ring
      have hpos : 0 < 1 / (3 * (n : ℝ) * (2 * (n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 1) ^ 2) := by
        positivity
      linarith
    rw [hg_succ]
    dsimp only [g]
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_Icc_sub hAB g, Finset.sum_Icc_sub' hAB h] at hsum_lt
  have hgB : g (B + 1) = Real.log (2 * (B : ℝ) + 1) := by
    dsimp only [g]
    congr 1
    push_cast
    ring
  have hhB_pos : 0 < h (B + 1) := by
    dsimp only [h]
    have h2B1 : 0 < 2 * ((B + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith
    positivity
  rw [Real.log_div h2B_pos.ne' h2A_pos.ne']
  rw [hgB] at hsum_lt
  dsimp only [g, h] at hsum_lt
  linarith

/-- Let $A, B \in \mathbb{N}$ satisfy $2 \le A$ and $A \le B$. Then
$\log\left(\frac{2 B + 1}{2 A - 1}\right) - \frac{1}{12 (A - 1)^2} < \sum_{n=A}^B \frac{1}{n}$. -/
theorem log_two_mul_add_one_div_sub_one_div_twelve_mul_sq_lt_sum_Icc_one_div {A B : ℕ}
    (hA : 2 ≤ A) (hAB : A ≤ B) :
    Real.log ((2 * (B : ℝ) + 1) / (2 * (A : ℝ) - 1)) - 1 / (12 * ((A : ℝ) - 1) ^ 2) <
      ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) := by
  have hA1 : 1 ≤ A := by omega
  have hA_real : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hsub_pos : 0 < (A : ℝ) - 1 := by linarith
  have h2A_pos : 0 < 2 * (A : ℝ) - 1 := by linarith
  have hden : 12 * ((A : ℝ) - 1) ^ 2 < 6 * (2 * (A : ℝ) - 1) ^ 2 := by nlinarith
  have hfrac : 1 / (6 * (2 * (A : ℝ) - 1) ^ 2) < 1 / (12 * ((A : ℝ) - 1) ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) hden
  have hmain := log_two_mul_add_one_div_sub_lt_sum_Icc_one_div hA1 hAB
  linarith

/-- Let $A, B \in \mathbb{N}$ satisfy $2 \le A$ and $A \le B$. Then
$\log\left(\frac{2 B + 1}{2 A - 1}\right) - \frac{1}{8 (A - 1)^2} < \sum_{n=A}^B \frac{1}{n}$. -/
theorem log_two_mul_add_one_div_sub_one_div_eight_mul_sq_lt_sum_Icc_one_div {A B : ℕ}
    (hA : 2 ≤ A) (hAB : A ≤ B) :
    Real.log ((2 * (B : ℝ) + 1) / (2 * (A : ℝ) - 1)) - 1 / (8 * ((A : ℝ) - 1) ^ 2) <
      ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) := by
  have hA_real : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hsub_pos : 0 < (A : ℝ) - 1 := by linarith
  have hden : 8 * ((A : ℝ) - 1) ^ 2 < 12 * ((A : ℝ) - 1) ^ 2 := by nlinarith
  have hfrac : 1 / (12 * ((A : ℝ) - 1) ^ 2) < 1 / (8 * ((A : ℝ) - 1) ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) hden
  have hmain := log_two_mul_add_one_div_sub_one_div_twelve_mul_sq_lt_sum_Icc_one_div hA hAB
  linarith

private lemma one_add_div_one_sub_shift_eq {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 + (b - a + 1) / (b + a)) / (1 - (b - a + 1) / (b + a)) = (2 * b + 1) / (2 * a - 1) := by
  have hba_pos : 0 < b + a := by linarith
  have h2a_pos : 0 < 2 * a - 1 := by linarith
  have hden_ne : 1 - (b - a + 1) / (b + a) ≠ 0 := by
    have hsub : 1 - (b - a + 1) / (b + a) = (2 * a - 1) / (b + a) := by
      field_simp [hba_pos.ne']
      ring
    rw [hsub]
    positivity
  field_simp [hba_pos.ne', h2a_pos.ne', hden_ne]
  ring

private lemma two_mul_shift_lt_log_two_mul_add_one_div {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    2 * ((B : ℝ) - (A : ℝ) + 1) / ((B : ℝ) + (A : ℝ)) <
      Real.log ((2 * (B : ℝ) + 1) / (2 * (A : ℝ) - 1)) := by
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hab : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hba_pos : 0 < (B : ℝ) + (A : ℝ) := by linarith
  let u : ℝ := ((B : ℝ) - (A : ℝ) + 1) / ((B : ℝ) + (A : ℝ))
  have hu₀ : 0 < u := div_pos (by linarith) hba_pos
  have hu₁ : u < 1 := by
    dsimp only [u]
    rw [div_lt_one hba_pos]
    linarith
  have hlog_gt := two_mul_lt_log_one_add_div_one_sub hu₀ hu₁
  rw [one_add_div_one_sub_shift_eq ha hab] at hlog_gt
  have h2u : 2 * u = 2 * ((B : ℝ) - (A : ℝ) + 1) / ((B : ℝ) + (A : ℝ)) := by
    dsimp only [u]
    ring
  linarith

/-- Let $A, B \in \mathbb{N}$ satisfy $1 \le A$ and $A \le B$. Then the shifted harmonic sum
satisfies the purely rational strict upper bound
$\sum_{n=A}^B \frac{1}{n} < \frac{2 (B - A + 1)}{B + A} +
\frac{2 (B - A + 1)^3}{3 (B + A)(2 A - 1)(2 B + 1)}$. -/
theorem sum_Icc_one_div_lt_two_mul_div_add {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) <
      2 * ((B : ℝ) - (A : ℝ) + 1) / ((B : ℝ) + (A : ℝ)) +
        2 * ((B : ℝ) - (A : ℝ) + 1) ^ 3 /
          (3 * ((B : ℝ) + (A : ℝ)) * (2 * (A : ℝ) - 1) * (2 * (B : ℝ) + 1)) := by
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hab : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hba_pos : 0 < (B : ℝ) + (A : ℝ) := by linarith
  have h2a_pos : 0 < 2 * (A : ℝ) - 1 := by linarith
  have h2b_pos : 0 < 2 * (B : ℝ) + 1 := by linarith
  let u : ℝ := ((B : ℝ) - (A : ℝ) + 1) / ((B : ℝ) + (A : ℝ))
  have hu₀ : 0 < u := div_pos (by linarith) hba_pos
  have hu₁ : u < 1 := by
    dsimp only [u]
    rw [div_lt_one hba_pos]
    linarith
  have hmid := sum_Icc_one_div_lt_log_two_mul_add_one_div hA hAB
  rw [← one_add_div_one_sub_shift_eq ha hab] at hmid
  have hrat := log_one_add_div_one_sub_lt hu₀ hu₁
  have hrem_eq : 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) =
      2 * ((B : ℝ) - (A : ℝ) + 1) / ((B : ℝ) + (A : ℝ)) +
        2 * ((B : ℝ) - (A : ℝ) + 1) ^ 3 /
          (3 * ((B : ℝ) + (A : ℝ)) * (2 * (A : ℝ) - 1) * (2 * (B : ℝ) + 1)) := by
    have h1 : 1 - u ^ 2 =
        (2 * (A : ℝ) - 1) * (2 * (B : ℝ) + 1) / ((B : ℝ) + (A : ℝ)) ^ 2 := by
      dsimp only [u]
      field_simp [hba_pos.ne']
      ring
    rw [h1]
    dsimp only [u]
    field_simp [hba_pos.ne', h2a_pos.ne', h2b_pos.ne']
  exact hmid.trans (hrat.trans_eq hrem_eq)

/-- Let $A, B \in \mathbb{N}$ satisfy $1 \le A$ and $A \le B$. Then the shifted harmonic sum
satisfies the purely rational strict lower bound
$\frac{2 (B - A + 1)}{B + A} - \frac{1}{6 (2 A - 1)^2} < \sum_{n=A}^B \frac{1}{n}$. -/
theorem two_mul_div_sub_lt_sum_Icc_one_div {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    2 * ((B : ℝ) - (A : ℝ) + 1) / ((B : ℝ) + (A : ℝ)) - 1 / (6 * (2 * (A : ℝ) - 1) ^ 2) <
      ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) := by
  have hlog_gt := two_mul_shift_lt_log_two_mul_add_one_div hA hAB
  have hmid := log_two_mul_add_one_div_sub_lt_sum_Icc_one_div hA hAB
  linarith

/-- Let $A, B \in \mathbb{N}$ satisfy $2 \le A$ and $A \le B$. Then the shifted harmonic sum
satisfies the purely rational strict lower bound
$\frac{2 (B - A + 1)}{B + A} - \frac{1}{12 (A - 1)^2} < \sum_{n=A}^B \frac{1}{n}$. -/
theorem two_mul_div_sub_one_div_twelve_mul_sq_lt_sum_Icc_one_div {A B : ℕ}
    (hA : 2 ≤ A) (hAB : A ≤ B) :
    2 * ((B : ℝ) - (A : ℝ) + 1) / ((B : ℝ) + (A : ℝ)) - 1 / (12 * ((A : ℝ) - 1) ^ 2) <
      ∑ n ∈ Finset.Icc A B, (1 / (n : ℝ)) := by
  have hlog_gt := two_mul_shift_lt_log_two_mul_add_one_div (by omega) hAB
  have hmid := log_two_mul_add_one_div_sub_one_div_twelve_mul_sq_lt_sum_Icc_one_div hA hAB
  linarith

/-! ### Quadratic Reciprocal Telescoping Series -/

/-- Let $A, B \in \mathbb{N}$ satisfy $2 \le A$ and $A \le B$. Then
$\sum_{n=A}^B \frac{1}{n (n - 1)} = \frac{1}{A - 1} - \frac{1}{B}$. -/
theorem sum_Icc_one_div_mul_sub_one {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Icc A B, (1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) =
      1 / ((A - 1 : ℕ) : ℝ) - 1 / (B : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((k - 1 : ℕ) : ℝ)
  have hcongr : ∑ n ∈ Finset.Icc A B, (1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) =
      ∑ n ∈ Finset.Icc A B, (f n - f (n + 1)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn2 : 2 ≤ n := hA.trans (Finset.mem_Icc.mp hn).1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
    dsimp only [f]
    rw [Nat.add_sub_cancel]
    field_simp [hn1_pos.ne', hn_pos.ne']
    linarith
  rw [hcongr, Finset.sum_Icc_sub' hAB f]
  dsimp only [f]
  rw [Nat.add_sub_cancel]

/-- Let $A, B \in \mathbb{N}$ satisfy $2 \le A$ and $A \le B$. Then
$\sum_{n=A}^B \frac{2}{n (n - 1)} = \frac{2}{A - 1} - \frac{2}{B}$. -/
theorem sum_Icc_two_div_mul_sub_one {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Icc A B, (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) =
      2 / ((A - 1 : ℕ) : ℝ) - 2 / (B : ℝ) := by
  have hmul : ∑ n ∈ Finset.Icc A B, (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) =
      2 * ∑ n ∈ Finset.Icc A B, (1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hmul, sum_Icc_one_div_mul_sub_one hA hAB]
  ring

/-- For any natural number $M \ge 2$, the shifted quadratic reciprocal series
$\sum_{k=0}^\infty \frac{1}{(k + M)(k + M - 1)}$ converges to $\frac{1}{M - 1}$. -/
theorem hasSum_one_div_nat_add_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - 1 : ℕ) : ℝ)))
      (1 / ((M - 1 : ℕ) : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by positivity]
  let g : ℕ → ℝ := fun k ↦ 1 / ((k + (M - 1) : ℕ) : ℝ)
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (1 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - 1 : ℕ) : ℝ))) =
        1 / ((M - 1 : ℕ) : ℝ) - 1 / ((N + (M - 1) : ℕ) : ℝ) := fun N ↦ by
    have hcongr : (∑ k ∈ Finset.range N,
        (1 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - 1 : ℕ) : ℝ))) =
        ∑ k ∈ Finset.range N, (g k - g (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : k + M - 1 = k + (M - 1) := Nat.add_sub_assoc (by omega : 1 ≤ M) k
      have hk2 : k + 1 + (M - 1) = k + M := by omega
      have hpos1 : (0 : ℝ) < ((k + (M - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < k + (M - 1))
      have hpos2 : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M)
      have heq : ((k + M : ℕ) : ℝ) = ((k + (M - 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : k + M = k + (M - 1) + 1)
      dsimp only [g]
      rw [hk1, hk2]
      field_simp [hpos1.ne', hpos2.ne']
      linarith
    rw [hcongr, Finset.sum_range_sub' g N]
    dsimp only [g]
    rw [Nat.zero_add]
  simp_rw [hpart]
  have htend : Filter.Tendsto (fun N : ℕ ↦ 1 / ((N + (M - 1) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat (M - 1)))
  simpa only [sub_zero] using tendsto_const_nhds.sub htend

/-- For any natural number $M \ge 2$, the series
$\sum_{k=0}^\infty \frac{1}{(k + M)(k + M - 1)}$ is summable. -/
theorem summable_one_div_nat_add_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - 1 : ℕ) : ℝ))) :=
  (hasSum_one_div_nat_add_mul_sub_one hM).summable

/-- For any natural number $M \ge 2$,
$\sum_{k=0}^\infty \frac{1}{(k + M)(k + M - 1)} = \frac{1}{M - 1}$. -/
theorem tsum_one_div_nat_add_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    (∑' k : ℕ, (1 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - 1 : ℕ) : ℝ))) =
      1 / ((M - 1 : ℕ) : ℝ) :=
  (hasSum_one_div_nat_add_mul_sub_one hM).tsum_eq

/-- For any natural number $M \ge 2$, the scaled quadratic reciprocal series
$\sum_{k=0}^\infty \frac{2}{(k + M)(k + M - 1)}$ converges to $\frac{2}{M - 1}$. -/
theorem hasSum_two_div_nat_add_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    HasSum (fun k : ℕ ↦ (2 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - 1 : ℕ) : ℝ)))
      (2 / ((M - 1 : ℕ) : ℝ)) := by
  simpa only [mul_one_div] using (hasSum_one_div_nat_add_mul_sub_one hM).mul_left 2

/-- For any natural number $M \ge 2$, the series
$\sum_{k=0}^\infty \frac{2}{(k + M)(k + M - 1)}$ is summable. -/
theorem summable_two_div_nat_add_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    Summable (fun k : ℕ ↦ (2 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - 1 : ℕ) : ℝ))) :=
  (hasSum_two_div_nat_add_mul_sub_one hM).summable

/-- For any natural number $M \ge 2$,
$\sum_{k=0}^\infty \frac{2}{(k + M)(k + M - 1)} = \frac{2}{M - 1}$. -/
theorem tsum_two_div_nat_add_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    (∑' k : ℕ, (2 : ℝ) / (((k + M : ℕ) : ℝ) * ((k + M - 1 : ℕ) : ℝ))) =
      2 / ((M - 1 : ℕ) : ℝ) :=
  (hasSum_two_div_nat_add_mul_sub_one hM).tsum_eq

private lemma hasSum_subtype_ge_iff {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (M : ℕ) (f : ℕ → α) (a : α) :
    HasSum (fun n : {n : ℕ // M ≤ n} ↦ f (n : ℕ)) a ↔ HasSum (fun k : ℕ ↦ f (k + M)) a := by
  let e : ℕ ≃ {n : ℕ // M ≤ n} :=
    { toFun := fun k ↦ ⟨k + M, Nat.le_add_left M k⟩
      invFun := fun n ↦ (n : ℕ) - M
      left_inv := fun k ↦ Nat.add_sub_cancel k M
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.property) }
  exact e.hasSum_iff.symm

/-- For any natural number $M \ge 2$, the subtype-indexed series
$\sum_{n \ge M} \frac{1}{n (n - 1)}$ converges to $\frac{1}{M - 1}$. -/
theorem hasSum_one_div_subtype_ge_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    HasSum (fun n : {n : ℕ // M ≤ n} ↦
      (1 : ℝ) / (((n : ℕ) : ℝ) * (((n : ℕ) - 1 : ℕ) : ℝ)))
      (1 / ((M - 1 : ℕ) : ℝ)) := by
  rw [hasSum_subtype_ge_iff M (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)))]
  exact hasSum_one_div_nat_add_mul_sub_one hM

/-- For any natural number $M \ge 2$, the subtype-indexed series
$\sum_{n \ge M} \frac{1}{n (n - 1)}$ is summable. -/
theorem summable_one_div_subtype_ge_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    Summable (fun n : {n : ℕ // M ≤ n} ↦
      (1 : ℝ) / (((n : ℕ) : ℝ) * (((n : ℕ) - 1 : ℕ) : ℝ))) :=
  (hasSum_one_div_subtype_ge_mul_sub_one hM).summable

/-- For any natural number $M \ge 2$,
$\sum_{n \ge M} \frac{1}{n (n - 1)} = \frac{1}{M - 1}$. -/
theorem tsum_one_div_subtype_ge_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    (∑' n : {n : ℕ // M ≤ n}, (1 : ℝ) / (((n : ℕ) : ℝ) * (((n : ℕ) - 1 : ℕ) : ℝ))) =
      1 / ((M - 1 : ℕ) : ℝ) :=
  (hasSum_one_div_subtype_ge_mul_sub_one hM).tsum_eq

/-- For any natural number $M \ge 2$, the subtype-indexed series
$\sum_{n \ge M} \frac{2}{n (n - 1)}$ converges to $\frac{2}{M - 1}$. -/
theorem hasSum_two_div_subtype_ge_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    HasSum (fun n : {n : ℕ // M ≤ n} ↦
      (2 : ℝ) / (((n : ℕ) : ℝ) * (((n : ℕ) - 1 : ℕ) : ℝ)))
      (2 / ((M - 1 : ℕ) : ℝ)) := by
  rw [hasSum_subtype_ge_iff M (fun m : ℕ ↦ (2 : ℝ) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)))]
  exact hasSum_two_div_nat_add_mul_sub_one hM

/-- For any natural number $M \ge 2$, the subtype-indexed series
$\sum_{n \ge M} \frac{2}{n (n - 1)}$ is summable. -/
theorem summable_two_div_subtype_ge_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    Summable (fun n : {n : ℕ // M ≤ n} ↦
      (2 : ℝ) / (((n : ℕ) : ℝ) * (((n : ℕ) - 1 : ℕ) : ℝ))) :=
  (hasSum_two_div_subtype_ge_mul_sub_one hM).summable

/-- For any natural number $M \ge 2$,
$\sum_{n \ge M} \frac{2}{n (n - 1)} = \frac{2}{M - 1}$. -/
theorem tsum_two_div_subtype_ge_mul_sub_one {M : ℕ} (hM : 2 ≤ M) :
    (∑' n : {n : ℕ // M ≤ n}, (2 : ℝ) / (((n : ℕ) : ℝ) * (((n : ℕ) - 1 : ℕ) : ℝ))) =
      2 / ((M - 1 : ℕ) : ℝ) :=
  (hasSum_two_div_subtype_ge_mul_sub_one hM).tsum_eq

end Real
