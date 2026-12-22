module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Binomial

/-!
# Carlitz Degenerate Exponential and Degenerate Falling Factorials

Algebraic and real-analytic theory of Carlitz's degenerate falling factorials
$(x)_{n, \lambda} = \prod_{k=0}^{n-1} (x - k\lambda)$ and the real degenerate exponential
function $e_\lambda(u) = (1 + \lambda u)^{1 / \lambda}$, formalized under standard Lean axioms:

1. **Degenerate falling factorials (`degFallingFactorial`)**: definition over arbitrary rings,
   commutative finite-product formula (`degFallingFactorial_def`), base evaluations and right/left
   successor recurrences, classical ($\lambda = 0$) and descending Pochhammer ($\lambda = 1$)
   specializations, field scaling `degFallingFactorial_eq_pow_mul_descPochhammer`, and positivity
   `degFallingFactorial_one_pos`.
2. **Real degenerate exponential (`Real.expDeg`)**: definition, origin evaluation
   `Real.expDeg_zero`, strict positivity `Real.expDeg_pos`, unit evaluation `Real.expDeg_one`,
   and convex-segment domain positivity `Real.one_add_mul_pos_of_mem_Ioi` on $(-1/\lambda, \infty)$
   for $\lambda > 0$.
3. **Smoothness and iterated derivatives**: $C^\infty$ regularity
   (`Real.contDiffOn_one_add_mul_rpow`, `Real.contDiffOn_expDeg`) and closed-form $k$-th
   derivatives (`Real.iteratedDeriv_one_add_mul_rpow`,
   `Real.iteratedDeriv_one_add_mul_div_rpow`, `Real.iteratedDeriv_expDeg`,
   `Real.iteratedDeriv_expDeg_zero`).
4. **Generalized binomial series expansion**: `HasSum` and `tsum` expansions on
   $\{|\lambda u| < 1\}$ (`Real.hasSum_degFallingFactorial_mul_pow_div_factorial`,
   `Real.tsum_degFallingFactorial_mul_pow_div_factorial`, `Real.hasSum_expDeg`,
   `Real.tsum_expDeg`).
5. **Uniform compact domination and classical limit**: explicit two-sided and power bounds on
   $[a, b] \times [0, 1]$ (`Real.exists_abs_one_add_mul_rpow_le`) and the classical limit
   $\lim_{\lambda \to 0^+} e_\lambda(u) = e^u$ (`Real.tendsto_expDeg_nhdsGT_zero`).
6. **Non-vacuity and sharpness witnesses**: `Real.expDeg_half_two`,
   `degFallingFactorial_one_three_half`, and `Real.not_summable_degFallingFactorial_boundary`.

## Main declarations

* `degFallingFactorial`, `degFallingFactorial_def`, `degFallingFactorial_zero`,
  `degFallingFactorial_one`, `degFallingFactorial_succ_right`, `degFallingFactorial_succ_left`,
  `degFallingFactorial_zero_right`, `degFallingFactorial_one_right`,
  `degFallingFactorial_eq_pow_mul_descPochhammer`, `degFallingFactorial_one_pos`.
* `Real.expDeg`, `Real.expDeg_def`, `Real.expDeg_zero`, `Real.expDeg_pos`, `Real.expDeg_one`,
  `Real.one_add_mul_pos_of_mem_Ioi`, `Real.contDiffOn_one_add_mul_rpow`, `Real.contDiffOn_expDeg`,
  `Real.iteratedDeriv_one_add_mul_rpow`, `Real.iteratedDeriv_one_add_mul_div_rpow`,
  `Real.iteratedDeriv_expDeg`, `Real.iteratedDeriv_expDeg_zero`.
* `Real.hasSum_degFallingFactorial_mul_pow_div_factorial`,
  `Real.tsum_degFallingFactorial_mul_pow_div_factorial`, `Real.hasSum_expDeg`, `Real.tsum_expDeg`.
* `Real.exists_abs_one_add_mul_rpow_le`, `Real.tendsto_expDeg_nhdsGT_zero`.
* `Real.expDeg_half_two`, `degFallingFactorial_one_three_half`,
  `Real.not_summable_degFallingFactorial_boundary`.

## References

* Artatrana Suna, Prasanta Kumar Ray, *Threshold Phenomena and Bounds in Normalized Remainders
  of Degenerate Exponential Functions*, arXiv:2607.01268 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped ContDiff Nat Topology

/-! ### Degenerate falling factorials -/

section DegFallingFactorial

/-- The Carlitz degenerate falling factorial
$(x)_{n, \lambda} = \prod_{k=0}^{n-1} (x - k\lambda)$ in a ring $R$. -/
def degFallingFactorial {R : Type*} [Ring R] (x : R) (n : ℕ) (lam : R) : R :=
  ((List.range n).map fun k : ℕ ↦ x - (k : R) * lam).prod

/-- Base value $(x)_{0, \lambda} = 1$ for every $x, \lambda \in R$. -/
@[simp, grind =]
theorem degFallingFactorial_zero {R : Type*} [Ring R] (x lam : R) :
    degFallingFactorial x 0 lam = 1 := by
  simp [degFallingFactorial]

/-- Right-hand successor recurrence $(x)_{n + 1, \lambda} = (x)_{n, \lambda} (x - n\lambda)$. -/
theorem degFallingFactorial_succ_right {R : Type*} [Ring R] (x : R) (n : ℕ) (lam : R) :
    degFallingFactorial x (n + 1) lam = degFallingFactorial x n lam * (x - (n : R) * lam) := by
  simp [degFallingFactorial, List.range_succ]

/-- Definitional finite-product formula for `degFallingFactorial` over a commutative ring. -/
theorem degFallingFactorial_def {R : Type*} [CommRing R] (x : R) (n : ℕ) (lam : R) :
    degFallingFactorial x n lam = ∏ k ∈ Finset.range n, (x - (k : R) * lam) := by
  induction n with
  | zero => simp
  | succ n ih => rw [degFallingFactorial_succ_right, ih, Finset.prod_range_succ]

/-- Degree-$1$ evaluation $(x)_{1, \lambda} = x$ for every $x, \lambda \in R$. -/
@[simp, grind =]
theorem degFallingFactorial_one {R : Type*} [Ring R] (x lam : R) :
    degFallingFactorial x 1 lam = x := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, degFallingFactorial_succ_right]
  simp

/-- Left-hand successor recurrence $(x)_{n + 1, \lambda} = x (x - \lambda)_{n, \lambda}$. -/
theorem degFallingFactorial_succ_left {R : Type*} [Ring R] (x : R) (n : ℕ) (lam : R) :
    degFallingFactorial x (n + 1) lam = x * degFallingFactorial (x - lam) n lam := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_succ_right, ih, degFallingFactorial_succ_right, mul_assoc]
    congr 2
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sub_add_eq_sub_sub_swap]

/-- Classical specialization at $\lambda = 0$: $(x)_{n, 0} = x^n$. -/
@[simp, grind =]
theorem degFallingFactorial_zero_right {R : Type*} [Ring R] (x : R) (n : ℕ) :
    degFallingFactorial x n 0 = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degFallingFactorial_succ_right, ih, mul_zero, sub_zero, pow_succ]

/-- Unit-step specialization at $\lambda = 1$: $(x)_{n, 1} = (x)_n$, matching `descPochhammer`. -/
@[simp, grind =]
theorem degFallingFactorial_one_right {R : Type*} [Ring R] (x : R) (n : ℕ) :
    degFallingFactorial x n 1 = (descPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_succ_right, ih, descPochhammer_succ_eval, mul_one]

/-- Field scaling identity $(x)_{n, \lambda} = \lambda^n (x / \lambda)_n$ for $\lambda \neq 0$
in a field $F$. -/
theorem degFallingFactorial_eq_pow_mul_descPochhammer {F : Type*} [Field F]
    (x : F) (n : ℕ) {lam : F} (hlam : lam ≠ 0) :
    degFallingFactorial x n lam = lam ^ n * (descPochhammer F n).eval (x / lam) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_succ_right, ih, descPochhammer_succ_eval, pow_succ]
    have hfac : x - (n : F) * lam = lam * (x / lam - (n : F)) := by
      field_simp [hlam]
    rw [hfac]
    ring

/-- Strict positivity $(1)_{n, \lambda} > 0$ whenever $(n - 1)\lambda < 1$ (with $0 - 1 = 0$
in $\mathbb{N}$). -/
theorem degFallingFactorial_one_pos {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {lam : R} (hn : ((n - 1 : ℕ) : R) * lam < 1) :
    0 < degFallingFactorial (1 : R) n lam := by
  induction n with
  | zero =>
    rw [degFallingFactorial_zero]
    exact zero_lt_one
  | succ n ih =>
    rw [Nat.add_sub_cancel] at hn
    rw [degFallingFactorial_succ_right]
    refine mul_pos (ih ?_) (sub_pos.mpr hn)
    rcases le_total 0 lam with hlam | hlam
    · have hle : ((n - 1 : ℕ) : R) ≤ (n : R) := Nat.cast_le.mpr (Nat.sub_le n 1)
      exact (mul_le_mul_of_nonneg_right hle hlam).trans_lt hn
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlam).trans_lt zero_lt_one

end DegFallingFactorial

/-! ### Real degenerate exponential, domain positivity, and smoothness -/

namespace Real

/-- The real Carlitz degenerate exponential function
$e_\lambda(u) = (1 + \lambda u)^{1 / \lambda}$ for $\lambda, u \in \mathbb{R}$. -/
noncomputable def expDeg (lam u : ℝ) : ℝ :=
  (1 + lam * u) ^ (1 / lam)

/-- Definitional formula for `Real.expDeg`. -/
theorem expDeg_def (lam u : ℝ) : expDeg lam u = (1 + lam * u) ^ (1 / lam) := rfl

/-- Evaluation at $u = 0$: $e_\lambda(0) = 1$ for every $\lambda \in \mathbb{R}$. -/
@[simp, grind =]
theorem expDeg_zero (lam : ℝ) : expDeg lam 0 = 1 := by
  simp [expDeg_def]

/-- Strict positivity $e_\lambda(u) > 0$ whenever $1 + \lambda u > 0$. -/
theorem expDeg_pos {lam u : ℝ} (h : 0 < 1 + lam * u) : 0 < expDeg lam u :=
  Real.rpow_pos_of_pos h (1 / lam)

/-- Evaluation at $u = 1$: $e_\lambda(1) = (1 + \lambda)^{1 / \lambda}$. -/
theorem expDeg_one (lam : ℝ) : expDeg lam 1 = (1 + lam) ^ (1 / lam) := by
  simp [expDeg_def]

/-- For $\lambda > 0$, $u \in (-1 / \lambda, \infty)$, and $v \in [0, 1]$, the convex-segment
quantity $1 + \lambda u v$ is strictly positive. -/
theorem one_add_mul_pos_of_mem_Ioi {lam : ℝ} (hlam : 0 < lam) {u : ℝ}
    (hu : u ∈ Set.Ioi (-1 / lam)) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + lam * u * v := by
  rw [Set.mem_Ioi, div_lt_iff₀ hlam, mul_comm u lam, neg_lt_iff_pos_add, add_comm] at hu
  rcases hv with ⟨hv0, hv1⟩
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · simp
  · have hconv : 1 + lam * u * v = (1 - v) + v * (1 + lam * u) := by ring
    rw [hconv]
    have h1 : 0 ≤ 1 - v := sub_nonneg.mpr hv1
    have h2 : 0 < v * (1 + lam * u) := mul_pos hv_pos hu
    linarith

private lemma one_add_mul_pos_of_mem_Ioi_self {lam : ℝ} (hlam : 0 < lam) {u : ℝ}
    (hu : u ∈ Set.Ioi (-1 / lam)) : 0 < 1 + lam * u := by
  simpa using one_add_mul_pos_of_mem_Ioi hlam hu (Set.right_mem_Icc.mpr zero_le_one)

/-- Smoothness ($C^\infty$) of $u \mapsto (1 + \lambda u)^p$ on $(-1 / \lambda, \infty)$ for
$\lambda > 0$ and $p \in \mathbb{R}$. -/
theorem contDiffOn_one_add_mul_rpow {lam : ℝ} (hlam : 0 < lam) (p : ℝ) :
    ContDiffOn ℝ ∞ (fun u ↦ (1 + lam * u) ^ p) (Set.Ioi (-1 / lam)) :=
  ContDiffOn.rpow_const_of_ne (by fun_prop) fun _ hu ↦
    (one_add_mul_pos_of_mem_Ioi_self hlam hu).ne'

/-- Smoothness ($C^\infty$) of $u \mapsto e_\lambda(u)$ on $(-1 / \lambda, \infty)$ for
$\lambda > 0$. -/
theorem contDiffOn_expDeg {lam : ℝ} (hlam : 0 < lam) :
    ContDiffOn ℝ ∞ (expDeg lam) (Set.Ioi (-1 / lam)) :=
  contDiffOn_one_add_mul_rpow hlam (1 / lam)

/-- Exact $k$-th derivative of $t \mapsto (1 + \lambda t)^p$ on $(-1 / \lambda, \infty)$ for
$\lambda > 0$:
$\frac{d^k}{du^k} (1 + \lambda u)^p = (p)_k \lambda^k (1 + \lambda u)^{p - k}$. -/
theorem iteratedDeriv_one_add_mul_rpow {lam : ℝ} (hlam : 0 < lam) {u : ℝ}
    (hu : u ∈ Set.Ioi (-1 / lam)) (k : ℕ) (p : ℝ) :
    iteratedDeriv k (fun t ↦ (1 + lam * t) ^ p) u =
      (descPochhammer ℝ k).eval p * lam ^ k * (1 + lam * u) ^ (p - k) := by
  let s : Set ℝ := Set.Ioi (-1 / lam)
  have hEq : Set.EqOn (iteratedDerivWithin k (fun t ↦ (1 + lam * t) ^ p) s)
      (fun t ↦ (descPochhammer ℝ k).eval p * lam ^ k * (1 + lam * t) ^ (p - k)) s := by
    induction k with
    | zero =>
      intro t _
      simp
    | succ k ih =>
      intro t ht
      rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy ↦ ih hy) (ih ht),
        derivWithin_of_isOpen isOpen_Ioi ht]
      have hpos : 0 < 1 + lam * t := one_add_mul_pos_of_mem_Ioi_self hlam ht
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + lam * y) lam t := by
        simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
      have hrpow := hlin.rpow_const (p := p - k) (Or.inl hpos.ne')
      have hmul := hrpow.const_mul ((descPochhammer ℝ k).eval p * lam ^ k)
      rw [hmul.deriv, descPochhammer_succ_eval, pow_succ]
      have hexp : p - ((k + 1 : ℕ) : ℝ) = p - k - 1 := by push_cast; ring
      rw [hexp]
      ring
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioi hu]
  exact hEq hu

/-- Exact $k$-th derivative of $t \mapsto (1 + \lambda t)^{x / \lambda}$ on
$(-1 / \lambda, \infty)$ for $\lambda > 0$:
$\frac{d^k}{du^k} (1 + \lambda u)^{x / \lambda} =
(x)_{k, \lambda} (1 + \lambda u)^{x / \lambda - k}$. -/
theorem iteratedDeriv_one_add_mul_div_rpow {lam : ℝ} (hlam : 0 < lam) {u : ℝ}
    (hu : u ∈ Set.Ioi (-1 / lam)) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ (1 + lam * t) ^ (x / lam)) u =
      degFallingFactorial x k lam * (1 + lam * u) ^ (x / lam - k) := by
  rw [iteratedDeriv_one_add_mul_rpow hlam hu k (x / lam),
    degFallingFactorial_eq_pow_mul_descPochhammer x k hlam.ne', mul_comm (lam ^ k)]

/-- Exact $k$-th derivative of $e_\lambda$ on $(-1 / \lambda, \infty)$ for $\lambda > 0$:
$e_\lambda^{(k)}(u) = (1)_{k, \lambda} (1 + \lambda u)^{1 / \lambda - k}$. -/
theorem iteratedDeriv_expDeg {lam : ℝ} (hlam : 0 < lam) {u : ℝ}
    (hu : u ∈ Set.Ioi (-1 / lam)) (k : ℕ) :
    iteratedDeriv k (expDeg lam) u =
      degFallingFactorial 1 k lam * (1 + lam * u) ^ (1 / lam - k) :=
  iteratedDeriv_one_add_mul_div_rpow hlam hu k 1

/-- Value of the $k$-th derivative of $e_\lambda$ at $u = 0$ for $\lambda > 0$:
$e_\lambda^{(k)}(0) = (1)_{k, \lambda}$. -/
@[simp, grind =]
theorem iteratedDeriv_expDeg_zero {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    iteratedDeriv k (expDeg lam) 0 = degFallingFactorial 1 k lam := by
  have h0 : (0 : ℝ) ∈ Set.Ioi (-1 / lam) := by
    rw [Set.mem_Ioi, neg_div, neg_lt_zero]
    exact one_div_pos.mpr hlam
  rw [iteratedDeriv_expDeg hlam h0 k, mul_zero, add_zero, Real.one_rpow, mul_one]

/-! ### Generalized binomial series expansion -/

private lemma factorial_mul_choose_eq_descPochhammer (a : ℝ) (j : ℕ) :
    (j ! : ℝ) * Ring.choose a j = (descPochhammer ℝ j).eval a := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.eval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

/-- Generalized binomial series expansion of $(1 + \lambda u)^{x / \lambda}$ for $\lambda > 0$
and $|\lambda u| < 1$:
$\sum_{j=0}^{\infty} \frac{(x)_{j, \lambda}}{j!} u^j = (1 + \lambda u)^{x / \lambda}$. -/
theorem hasSum_degFallingFactorial_mul_pow_div_factorial {lam : ℝ} (hlam : 0 < lam)
    (x : ℝ) {u : ℝ} (hu : |lam * u| < 1) :
    HasSum (fun j ↦ degFallingFactorial x j lam * u ^ j / (j ! : ℝ))
      ((1 + lam * u) ^ (x / lam)) := by
  have hmem : lam * u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact hu
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := x / lam)).hasSum_sub hmem
  refine hs.congr_fun fun j ↦ ?_
  simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have hj0 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hch := factorial_mul_choose_eq_descPochhammer (x / lam) j
  have hdeg := degFallingFactorial_eq_pow_mul_descPochhammer x j hlam.ne'
  rw [hdeg]
  symm
  calc
    Ring.choose (x / lam) j * (lam * u) ^ j
        = ((j ! : ℝ) * Ring.choose (x / lam) j) * lam ^ j * u ^ j / (j ! : ℝ) := by
          rw [mul_pow]; field_simp [hj0]
    _ = lam ^ j * (descPochhammer ℝ j).eval (x / lam) * u ^ j / (j ! : ℝ) := by
          rw [hch]; ring

/-- `tsum` form of the generalized binomial series expansion for $(1 + \lambda u)^{x / \lambda}$
when $\lambda > 0$ and $|\lambda u| < 1$. -/
theorem tsum_degFallingFactorial_mul_pow_div_factorial {lam : ℝ} (hlam : 0 < lam)
    (x : ℝ) {u : ℝ} (hu : |lam * u| < 1) :
    ∑' j, degFallingFactorial x j lam * u ^ j / (j ! : ℝ) = (1 + lam * u) ^ (x / lam) :=
  (hasSum_degFallingFactorial_mul_pow_div_factorial hlam x hu).tsum_eq

/-- Convergent Taylor expansion
$\sum_{j=0}^{\infty} \frac{(1)_{j, \lambda}}{j!} u^j = e_\lambda(u)$ for $\lambda > 0$ and
$|\lambda u| < 1$. -/
theorem hasSum_expDeg {lam : ℝ} (hlam : 0 < lam) {u : ℝ} (hu : |lam * u| < 1) :
    HasSum (fun j ↦ degFallingFactorial 1 j lam * u ^ j / (j ! : ℝ)) (expDeg lam u) := by
  simpa [expDeg_def] using hasSum_degFallingFactorial_mul_pow_div_factorial hlam 1 hu

/-- `tsum` form $\sum_{j=0}^{\infty} \frac{(1)_{j, \lambda}}{j!} u^j = e_\lambda(u)$ for
$\lambda > 0$ and $|\lambda u| < 1$. -/
theorem tsum_expDeg {lam : ℝ} (hlam : 0 < lam) {u : ℝ} (hu : |lam * u| < 1) :
    ∑' j, degFallingFactorial 1 j lam * u ^ j / (j ! : ℝ) = expDeg lam u :=
  (hasSum_expDeg hlam hu).tsum_eq

/-! ### Uniform compact domination and classical exponential limit -/

/-- Uniform two-sided and power domination for $(1 + \lambda u v)^\beta$ on $[a, b] \times [0, 1]$
with $a > -1 / \lambda$ and $\lambda > 0$. -/
theorem exists_abs_one_add_mul_rpow_le {lam : ℝ} (hlam : 0 < lam) {a b : ℝ}
    (ha : -1 / lam < a) (β : ℝ) :
    0 < min 1 (1 + lam * a) ∧
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        min 1 (1 + lam * a) ≤ 1 + lam * u * v ∧
          1 + lam * u * v ≤ max 1 (1 + lam * b) ∧
          |(1 + lam * u * v) ^ β| ≤
            if 0 ≤ β then max 1 (1 + lam * b) ^ β else min 1 (1 + lam * a) ^ β := by
  have ha_pos : 0 < 1 + lam * a := by
    rw [div_lt_iff₀ hlam, mul_comm a lam, neg_lt_iff_pos_add, add_comm] at ha
    exact ha
  have hm_pos : 0 < min 1 (1 + lam * a) := lt_min zero_lt_one ha_pos
  refine ⟨hm_pos, fun u hu v hv ↦ ?_⟩
  rcases hu with ⟨hau, hub⟩
  rcases hv with ⟨hv0, hv1⟩
  have hlow : min 1 (1 + lam * a) ≤ 1 + lam * u * v := by
    rcases le_total 0 u with hu0 | hu0
    · exact (min_le_left 1 (1 + lam * a)).trans (le_add_of_nonneg_right (by positivity))
    · have hlu : lam * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.le hu0
      have h1 : lam * u ≤ lam * u * v := by
        simpa using mul_le_mul_of_nonpos_left hv1 hlu
      have h2 : 1 + lam * a ≤ 1 + lam * u :=
        add_le_add_right (mul_le_mul_of_nonneg_left hau hlam.le) 1
      exact (min_le_right 1 (1 + lam * a)).trans (h2.trans (add_le_add_right h1 1))
  have hhigh : 1 + lam * u * v ≤ max 1 (1 + lam * b) := by
    rcases le_total 0 u with hu0 | hu0
    · have hlu : 0 ≤ lam * u := mul_nonneg hlam.le hu0
      have h1 : lam * u * v ≤ lam * u := by
        simpa using mul_le_mul_of_nonneg_left hv1 hlu
      have h2 : 1 + lam * u ≤ 1 + lam * b :=
        add_le_add_right (mul_le_mul_of_nonneg_left hub hlam.le) 1
      exact ((add_le_add_right h1 1).trans h2).trans (le_max_right 1 (1 + lam * b))
    · have hlu : lam * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.le hu0
      have h1 : lam * u * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlu hv0
      exact (add_le_add_right h1 1).trans (by simp)
  have huv_pos : 0 < 1 + lam * u * v := hm_pos.trans_le hlow
  have hrpow_pos : 0 < (1 + lam * u * v) ^ β := Real.rpow_pos_of_pos huv_pos β
  refine ⟨hlow, hhigh, ?_⟩
  rw [abs_of_pos hrpow_pos]
  split_ifs with hβ
  · exact Real.rpow_le_rpow huv_pos.le hhigh hβ
  · exact Real.rpow_le_rpow_of_nonpos hm_pos hlow (le_of_not_ge hβ)

/-- Classical exponential limit $\lim_{\lambda \to 0^+} e_\lambda(u) = e^u$ for every
$u \in \mathbb{R}$. -/
theorem tendsto_expDeg_nhdsGT_zero (u : ℝ) :
    Filter.Tendsto (fun lam ↦ expDeg lam u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp u)) := by
  have hderiv : HasDerivAt (fun lam : ℝ ↦ Real.log (1 + lam * u)) u 0 := by
    have hlin : HasDerivAt (fun lam : ℝ ↦ 1 + lam * u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add 1
    simpa using hlin.log (by norm_num : (1 : ℝ) + 0 * u ≠ 0)
  have hslope : Filter.Tendsto (fun lam : ℝ ↦ Real.log (1 + lam * u) / lam)
      (nhdsWithin 0 {0}ᶜ) (nhds u) :=
    hderiv.tendsto_slope_zero.congr fun lam ↦ by simp [inv_mul_eq_div]
  have hexp : Filter.Tendsto (fun lam : ℝ ↦ Real.exp (Real.log (1 + lam * u) / lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp u)) :=
    (Real.continuous_exp.tendsto u).comp
      (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))
  have hpos_ev : ∀ᶠ lam in nhds (0 : ℝ), 0 < 1 + lam * u := by
    have hc : Continuous (fun lam : ℝ ↦ (1 : ℝ) + lam * u) := by fun_prop
    have ht1 : Filter.Tendsto (fun lam : ℝ ↦ (1 : ℝ) + lam * u) (nhds 0) (nhds 1) := by
      simpa using hc.tendsto 0
    exact ht1.eventually (Ioi_mem_nhds zero_lt_one)
  refine hexp.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hpos_ev] with lam hpos
  rw [expDeg_def, Real.rpow_def_of_pos hpos, mul_one_div]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: $e_{1/2}(2) = (1 + \frac{1}{2} \cdot 2)^2 = 4$. -/
theorem expDeg_half_two : expDeg (1 / 2) 2 = 4 := by
  rw [expDeg_def]
  norm_num

end Real

/-- Boundary vanishing witness for `degFallingFactorial_one_pos`: at $n = 3$ and $\lambda = 1/2$,
$(3 - 1)\lambda = 1$ and $(1)_{3, 1/2} = 1 \cdot \frac{1}{2} \cdot 0 = 0$. -/
theorem degFallingFactorial_one_three_half : degFallingFactorial (1 : ℝ) 3 (1 / 2) = 0 := by
  rw [degFallingFactorial_def, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

namespace Real

private lemma degFallingFactorial_neg_self (lam : ℝ) (j : ℕ) :
    degFallingFactorial (-lam) j lam = (-1 : ℝ) ^ j * lam ^ j * (j ! : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [degFallingFactorial_succ_right, ih, Nat.factorial_succ, pow_succ (-1 : ℝ),
      pow_succ lam]
    push_cast
    ring

/-- Boundary sharpness witness for `Real.hasSum_degFallingFactorial_mul_pow_div_factorial`:
for every $\lambda > 0$, at $x = -\lambda$ and $u = 1 / \lambda$ (where $|\lambda u| = 1$),
the generalized binomial series reduces to $\sum_{j=0}^{\infty} (-1)^j$, which is not summable. -/
theorem not_summable_degFallingFactorial_boundary {lam : ℝ} (hlam : 0 < lam) :
    ¬ Summable (fun j : ℕ ↦ degFallingFactorial (-lam) j lam * (1 / lam) ^ j / (j ! : ℝ)) := by
  have hterm : (fun j : ℕ ↦ degFallingFactorial (-lam) j lam * (1 / lam) ^ j / (j ! : ℝ)) =
      fun j : ℕ ↦ (-1 : ℝ) ^ j := by
    ext j
    rw [degFallingFactorial_neg_self]
    have hj0 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hinv : lam ^ j * (1 / lam) ^ j = 1 := by
      rw [← mul_pow, mul_one_div_cancel hlam.ne', one_pow]
    calc
      (-1 : ℝ) ^ j * lam ^ j * (j ! : ℝ) * (1 / lam) ^ j / (j ! : ℝ)
          = (-1 : ℝ) ^ j * (lam ^ j * (1 / lam) ^ j) * ((j ! : ℝ) / (j ! : ℝ)) := by ring
      _ = (-1 : ℝ) ^ j := by rw [hinv, div_self hj0, mul_one, mul_one]
  rw [hterm]
  intro hsum
  have htend := hsum.tendsto_atTop_zero.norm
  simp only [norm_pow, norm_neg, norm_one, one_pow, norm_zero] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

end Real
