module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Series Representation and Convergence of the Dirichlet Eta Function

This module develops the alternating Dirichlet series representation of the Dirichlet eta function
$\eta(s) = \sum_{n=0}^\infty \frac{(-1)^n}{(n + 1)^s} \qquad (\mathrm{Re}(s) > 0)$
and its analytic and trigonometric properties on the open right half-plane, using only `Mathlib`
foundations:

1. **Terms, odd-even pairing, and critical-line decay**: definitions of the $0$-indexed alternating
   term `dirichletEtaTerm` and the odd-even paired term `dirichletEtaPairTerm`, parity evaluation
   simps, exact modulus formulas, slow decay on the critical line $\mathrm{Re}(s) = 1/2$, and
   convergence of individual terms to $0$ when $\mathrm{Re}(s) > 0$.
2. **Integral bounds and paired series convergence**: the consecutive-term integral identity
   $n^{-s} - (n + 1)^{-s} = s \int_n^{n+1} x^{-(s+1)}\,dx$, norm bounds on $[n, n + 1]$, absolute
   summability of `dirichletEtaPairTerm` for $\mathrm{Re}(s) > 0$, and convergence of the partial
   sums of `dirichletEtaTerm` to $\sum_{k=0}^\infty \mathrm{dirichletEtaPairTerm}(s, k)$.
3. **Absolute convergence, analytic continuation, and explicit zeta series**: absolute summability
   characterization $\mathrm{Re}(s) > 1$, the identity
   $\sum_{n=0}^\infty (-1)^n (n + 1)^{-s} = (1 - 2^{1 - s})\zeta(s)$ for $\mathrm{Re}(s) > 1$,
   holomorphicity and analyticity of the paired series on
   $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$, analytic continuation of the
   $(1 - 2^{1 - s})\zeta(s)$ identity to $\mathrm{Re}(s) > 0$ with $s \neq 1$, evaluation at
   $s = 1$ yielding Mercator's alternating harmonic series
   $\sum_{n=0}^\infty (-1)^n / (n + 1) = \ln 2$, and the convergent series formula for $\zeta(s)$
   whenever $\mathrm{Re}(s) > 0$ and $1 - 2^{1 - s} \neq 0$.
4. **Euler formula decomposition and trigonometric series**: Euler's formula on $\mathbb{R}$,
   exponential and trigonometric decompositions of $(n + 1)^{-(a + ib)}$ and `dirichletEtaTerm`,
   real and imaginary part formulas, vanishing of general terms of convergent partial sums in
   topological additive groups, and positivity $a > 0$ from joint convergence of the alternating
   cosine and sine Dirichlet series.

## Main declarations

- `dirichletEtaTerm`: the $0$-indexed alternating Dirichlet term $(-1)^n / (n + 1)^s$.
- `dirichletEtaPairTerm`: the $k$-th odd-even paired term $1 / (2k + 1)^s - 1 / (2k + 2)^s$.
- `one_div_natCast_cpow_sub_succ`: integral representation
  $n^{-s} - (n + 1)^{-s} = s \int_n^{n+1} x^{-(s+1)}\,dx$ for $n \ge 1$.
- `summable_dirichletEtaPairTerm`: absolute convergence of the paired series for
  $\mathrm{Re}(s) > 0$.
- `summable_dirichletEtaTerm_iff`: `Summable (dirichletEtaTerm s) ↔ 1 < s.re`.
- `differentiableOn_tsum_dirichletEtaPairTerm`, `analyticOnNhd_tsum_dirichletEtaPairTerm`:
  holomorphicity and analyticity of the paired sum on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$.
- `tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta`: for $\mathrm{Re}(s) > 0$ and
  $s \neq 1$, the paired series sums to $(1 - 2^{1 - s})\zeta(s)$.
- `tsum_dirichletEtaPairTerm_one`, `tendsto_sum_dirichletEtaTerm_one`,
  `tendsto_sum_alternating_harmonic`: evaluation at $s = 1$ and Mercator's alternating harmonic
  series limit $\ln 2$.
- `tendsto_div_one_sub_two_cpow_mul_sum_dirichletEtaTerm`: representation of $\zeta(s)$ via the
  alternating partial sums when $\mathrm{Re}(s) > 0$ and $1 - 2^{1 - s} \neq 0$.
- `exp_I_mul_ofReal`, `one_div_ofReal_cpow_ofReal_add_I_mul`, `re_dirichletEtaTerm`,
  `im_dirichletEtaTerm`, `pos_of_tendsto_sum_alternating_cos_sin`: Euler-formula and
  trigonometric decomposition of `dirichletEtaTerm` and positivity $a > 0$ from convergent
  alternating cosine and sine series.
-/

public section

namespace PaperLib.DirichletEta

section TermsAndDecay

open Complex Filter
open scoped Topology

/-- The $n$-th term ($0$-indexed) of the Dirichlet eta series, $(-1)^n / (n + 1)^s$, corresponding
to the $(n + 1)$-st term $(-1)^{m-1} / m^s$ with $m = n + 1$. -/
noncomputable def dirichletEtaTerm (s : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s

/-- Explicit unfolding formula for `dirichletEtaTerm`. -/
theorem dirichletEtaTerm_def (s : ℂ) (n : ℕ) :
    dirichletEtaTerm s n = (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s := by
  rfl

/-- The $k$-th odd-even paired term of the Dirichlet eta series,
$1 / (2k + 1)^s - 1 / (2k + 2)^s$. -/
noncomputable def dirichletEtaPairTerm (s : ℂ) (k : ℕ) : ℂ :=
  1 / (2 * k + 1 : ℂ) ^ s - 1 / (2 * k + 2 : ℂ) ^ s

/-- Explicit unfolding formula for `dirichletEtaPairTerm`. -/
theorem dirichletEtaPairTerm_def (s : ℂ) (k : ℕ) :
    dirichletEtaPairTerm s k = 1 / (2 * k + 1 : ℂ) ^ s - 1 / (2 * k + 2 : ℂ) ^ s := by
  rfl

/-- At index $0$, the initial Dirichlet eta term equals $1$. -/
@[simp, grind =]
theorem dirichletEtaTerm_zero (s : ℂ) : dirichletEtaTerm s 0 = 1 := by
  simp [dirichletEtaTerm]

/-- At an even index $2k$, the Dirichlet eta term equals $1 / (2k + 1)^s$. -/
@[simp, grind =]
theorem dirichletEtaTerm_two_mul (s : ℂ) (k : ℕ) :
    dirichletEtaTerm s (2 * k) = 1 / (2 * k + 1 : ℂ) ^ s := by
  simp [dirichletEtaTerm]

/-- At an odd index $2k + 1$, the Dirichlet eta term equals $-(1 / (2k + 2)^s)$. -/
@[simp, grind =]
theorem dirichletEtaTerm_two_mul_add_one (s : ℂ) (k : ℕ) :
    dirichletEtaTerm s (2 * k + 1) = -(1 / (2 * k + 2 : ℂ) ^ s) := by
  rw [dirichletEtaTerm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
    neg_div, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring_nf

/-- Each paired term equals the sum of the consecutive even-indexed and odd-indexed terms of the
Dirichlet eta series. -/
theorem dirichletEtaPairTerm_eq_add (s : ℂ) (k : ℕ) :
    dirichletEtaPairTerm s k =
      dirichletEtaTerm s (2 * k) + dirichletEtaTerm s (2 * k + 1) := by
  rw [dirichletEtaTerm_two_mul, dirichletEtaTerm_two_mul_add_one, dirichletEtaPairTerm,
    sub_eq_add_neg]

/-- At index $0$, the initial paired term of the Dirichlet eta series equals $1 - 1 / 2^s$. -/
theorem dirichletEtaPairTerm_zero (s : ℂ) :
    dirichletEtaPairTerm s 0 = 1 - 1 / (2 : ℂ) ^ s := by
  simp [dirichletEtaPairTerm]

/-- The norm of the $n$-th Dirichlet eta term is $1 / (n + 1)^{\mathrm{Re}(s)}$. -/
theorem norm_dirichletEtaTerm (s : ℂ) (n : ℕ) :
    ‖dirichletEtaTerm s n‖ = 1 / (n + 1 : ℝ) ^ s.re := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  rw [dirichletEtaTerm, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos hn]

/-- The norm of the $n$-th Dirichlet eta term written as $(n + 1)^{-\mathrm{Re}(s)}$. -/
theorem norm_dirichletEtaTerm_eq_rpow (s : ℂ) (n : ℕ) :
    ‖dirichletEtaTerm s n‖ = (n + 1 : ℝ) ^ (-s.re) := by
  have hn : 0 ≤ (n + 1 : ℝ) := by positivity
  rw [norm_dirichletEtaTerm, one_div, Real.rpow_neg hn]

/-- On the critical line $\mathrm{Re}(s) = 1 / 2$, the $n$-th term of the Dirichlet eta series has
modulus $(n + 1)^{-1/2}$. -/
theorem norm_dirichletEtaTerm_of_re_eq_one_half {s : ℂ} (hs : s.re = 1 / 2) (n : ℕ) :
    ‖dirichletEtaTerm s n‖ = (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [norm_dirichletEtaTerm_eq_rpow, hs]

/-- For a positive integer $n \ge 1$, the power $n^{-1/2}$ is strictly less than $1 / 10$ if and
only if $100 < n$. -/
theorem rpow_neg_one_half_lt_one_tenth_iff {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) < 1 / 10 ↔ 100 < n := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
    one_div_lt_one_div hsqrt_pos (by norm_num)]
  have h10 : (10 : ℝ) = Real.sqrt 100 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h10, Real.sqrt_lt_sqrt_iff (by norm_num)]
  norm_cast

/-- When $\mathrm{Re}(s) > 0$, the $n$-th term of the Dirichlet eta series tends to $0$ as
$n \to \infty$. -/
theorem tendsto_dirichletEtaTerm_nhds_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (dirichletEtaTerm s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_dirichletEtaTerm_eq_rpow]
  have h1 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hs).comp h1

end TermsAndDecay

section IntegralBoundAndPairConvergence

open Complex Filter intervalIntegral Set
open scoped Topology

/-- For every positive integer $n \ge 1$ and complex number $s$, the difference of consecutive
Dirichlet terms satisfies the integral identity
$\frac{1}{n^s} - \frac{1}{(n + 1)^s} = s \int_n^{n+1} \frac{dx}{x^{s+1}}.$ -/
theorem one_div_natCast_cpow_sub_succ {n : ℕ} (hn : 0 < n) (s : ℂ) :
    1 / (n : ℂ) ^ s - 1 / (n + 1 : ℂ) ^ s =
      s * ∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), (1 / (x : ℂ) ^ (s + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have h0 : (0 : ℝ) ∉ uIcc (n : ℝ) (n + 1 : ℝ) := by
      rw [uIcc_of_le (by linarith)]
      intro hmem
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      linarith [hmem.1]
    have hcongr : EqOn (fun x : ℝ ↦ 1 / (x : ℂ) ^ (s + 1))
        (fun x : ℝ ↦ (x : ℂ) ^ (-(s + 1))) (uIcc (n : ℝ) (n + 1 : ℝ)) := by
      intro x _
      change 1 / (x : ℂ) ^ (s + 1) = (x : ℂ) ^ (-(s + 1))
      rw [one_div, cpow_neg]
    rw [integral_congr hcongr]
    have hr : -(s + 1) ≠ -1 := fun h ↦ hs (by linear_combination -h)
    rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
    have hexp : -(s + 1) + 1 = -s := by ring
    rw [hexp, cpow_neg, cpow_neg, ofReal_natCast,
      show ((n + 1 : ℝ) : ℂ) = (n + 1 : ℂ) by push_cast; rfl]
    simp only [one_div]
    field_simp [hs]
    ring

/-- For $n \ge 1$ and $s \in \mathbb{C}$, the integral of $1 / \|x^{s+1}\|$ over $[n, n + 1]$ equals
the real power integral $\int_n^{n+1} x^{-(\mathrm{Re}(s)+1)}\,dx$. -/
theorem integral_one_div_norm_cpow_eq {n : ℕ} (hn : 0 < n) (s : ℂ) :
    (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), 1 / ‖(x : ℂ) ^ (s + 1)‖) =
      ∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), 1 / x ^ (s.re + 1) := by
  refine integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by linarith)] at hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr hn) hx.1
  rw [norm_cpow_eq_rpow_re_of_pos hx_pos, add_re, one_re]

/-- For $n \ge 1$ and $s \in \mathbb{C}$, the norm of the complex integral
$\int_n^{n+1} x^{-(s+1)}\,dx$ is bounded above by $\int_n^{n+1} x^{-(\mathrm{Re}(s)+1)}\,dx$. -/
theorem norm_integral_one_div_cpow_le {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), (1 / (x : ℂ) ^ (s + 1))‖ ≤
      ∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), 1 / x ^ (s.re + 1) := by
  refine (norm_integral_le_integral_norm (by linarith)).trans_eq ?_
  rw [← integral_one_div_norm_cpow_eq hn s]
  exact integral_congr fun x _ ↦ by rw [norm_div, norm_one]

/-- For $n \ge 1$ and $\sigma > 0$, the integral $\int_n^{n+1} x^{-(\sigma+1)}\,dx$ is strictly less
than $1 / n^{\sigma+1}$. -/
theorem integral_one_div_rpow_lt {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), 1 / x ^ (σ + 1)) < 1 / (n : ℝ) ^ (σ + 1) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ1 : 0 < σ + 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / x ^ (σ + 1)) (Icc (n : ℝ) (n + 1)) := by
    refine continuousOn_const.div ?_ fun x hx ↦ (Real.rpow_pos_of_pos (hn_pos.trans_le hx.1) _).ne'
    exact continuousOn_id.rpow_const fun x _ ↦ Or.inr hσ1.le
  have hlt : (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), 1 / x ^ (σ + 1)) <
      ∫ _ : ℝ in (n : ℝ)..(n + 1 : ℝ), 1 / (n : ℝ) ^ (σ + 1) := by
    refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
      hcont continuousOn_const (fun x hx ↦ ?_) ⟨n + 1, ⟨by linarith, le_rfl⟩, ?_⟩
    · exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le hx.1.le hσ1.le)
    · exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_lt_rpow hn_pos.le (by linarith) hσ1)
  simpa using hlt

/-- For $n \ge 1$ and $\sigma > 0$, the integral $\int_n^{n+1} x^{-(\sigma+1)}\,dx$ is at most
$1 / n^{\sigma+1}$. -/
theorem integral_one_div_rpow_le {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ in (n : ℝ)..(n + 1 : ℝ), 1 / x ^ (σ + 1)) ≤ 1 / (n : ℝ) ^ (σ + 1) :=
  (integral_one_div_rpow_lt hn hσ).le

/-- For $\mathrm{Re}(s) > 0$ and $k \in \mathbb{N}$, the $k$-th odd-even paired term satisfies
$\|(2k + 1)^{-s} - (2k + 2)^{-s}\| \le \|s\| / (2k + 1)^{\mathrm{Re}(s) + 1}$. -/
theorem norm_dirichletEtaPairTerm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖dirichletEtaPairTerm s k‖ ≤ ‖s‖ * (1 / (2 * k + 1 : ℝ) ^ (s.re + 1)) := by
  have hk : 0 < 2 * k + 1 := Nat.succ_pos (2 * k)
  have heq : dirichletEtaPairTerm s k =
      1 / ((2 * k + 1 : ℕ) : ℂ) ^ s - 1 / ((2 * k + 1 : ℕ) + 1 : ℂ) ^ s := by
    simp only [dirichletEtaPairTerm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring_nf
  rw [heq, one_div_natCast_cpow_sub_succ hk s, norm_mul]
  gcongr
  have hcast : ((2 * k + 1 : ℕ) : ℝ) = (2 * k + 1 : ℝ) := by push_cast; rfl
  rw [← hcast]
  exact (norm_integral_one_div_cpow_le hk s).trans (integral_one_div_rpow_le hk hs)

private lemma summable_one_div_two_mul_add_one_rpow {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ (σ + 1)) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (σ + 1)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by
    dsimp at hab
    omega
  exact (hsum.comp_injective hinj).congr fun k ↦ by simp

/-- When $\mathrm{Re}(s) > 0$, the series of odd-even paired terms
$\sum_{k=0}^\infty \bigl((2k + 1)^{-s} - (2k + 2)^{-s}\bigr)$ converges absolutely and hence is
summable. -/
theorem summable_dirichletEtaPairTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (dirichletEtaPairTerm s) :=
  Summable.of_norm_bounded
    ((summable_one_div_two_mul_add_one_rpow hs).mul_left ‖s‖)
    (norm_dirichletEtaPairTerm_le hs)

/-- The partial sum of the first $2K$ terms of the Dirichlet eta series equals the partial sum of
the first $K$ odd-even paired terms. -/
theorem sum_range_two_mul_dirichletEtaTerm (s : ℂ) (K : ℕ) :
    (∑ n ∈ Finset.range (2 * K), dirichletEtaTerm s n) =
      ∑ k ∈ Finset.range K, dirichletEtaPairTerm s k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      dirichletEtaPairTerm_eq_add, add_assoc]

/-- The partial sum of the first $2K + 1$ terms of the Dirichlet eta series equals the partial sum
of the first $K$ paired terms plus the $2K$-th term. -/
theorem sum_range_two_mul_add_one_dirichletEtaTerm (s : ℂ) (K : ℕ) :
    (∑ n ∈ Finset.range (2 * K + 1), dirichletEtaTerm s n) =
      (∑ k ∈ Finset.range K, dirichletEtaPairTerm s k) + dirichletEtaTerm s (2 * K) := by
  rw [Finset.sum_range_succ, sum_range_two_mul_dirichletEtaTerm]

/-- Every partial sum of the first $N$ terms of the Dirichlet eta series decomposes into the sum of
the first $N / 2$ paired terms plus an optional trailing term when $N$ is odd. -/
theorem sum_range_dirichletEtaTerm_eq (s : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, dirichletEtaTerm s n) =
      (∑ k ∈ Finset.range (N / 2), dirichletEtaPairTerm s k) +
        if N % 2 = 0 then 0 else dirichletEtaTerm s (2 * (N / 2)) := by
  have hN : N = 2 * (N / 2) + N % 2 := (Nat.div_add_mod N 2).symm
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · conv_lhs => rw [hN, hmod, add_zero]
    simp [hmod, sum_range_two_mul_dirichletEtaTerm]
  · conv_lhs => rw [hN, hmod]
    simp [hmod, sum_range_two_mul_add_one_dirichletEtaTerm]

/-- When $\mathrm{Re}(s) > 0$, the partial sums of `dirichletEtaTerm` converge as $N \to \infty$ to
the sum of the odd-even paired series. -/
theorem tendsto_sum_dirichletEtaTerm_tsum_pair {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, dirichletEtaTerm s n) atTop
      (𝓝 (∑' k : ℕ, dirichletEtaPairTerm s k)) := by
  simp_rw [sum_range_dirichletEtaTerm_eq s]
  rw [← add_zero (∑' k : ℕ, dirichletEtaPairTerm s k)]
  refine Tendsto.add ?_ ?_
  · exact (summable_dirichletEtaPairTerm hs).hasSum.tendsto_sum_nat.comp
      (Nat.tendsto_div_const_atTop two_ne_zero)
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrem : Tendsto (fun N : ℕ ↦ ‖dirichletEtaTerm s (2 * (N / 2))‖) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ 2 * (N / 2)) atTop atTop :=
        (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id).comp
          (Nat.tendsto_div_const_atTop two_ne_zero)
      exact (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_dirichletEtaTerm_nhds_zero hs)).comp
        hdiv
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hrem
    split_ifs <;> simp

end IntegralBoundAndPairConvergence

section AnalyticContinuationAndZetaRelation

open Complex Filter Set
open scoped Topology

/-- The Dirichlet eta series $\sum_{n=0}^\infty (-1)^n / (n + 1)^s$ is summable (converges
absolutely) if and only if $\mathrm{Re}(s) > 1$. -/
theorem summable_dirichletEtaTerm_iff {s : ℂ} :
    Summable (dirichletEtaTerm s) ↔ 1 < s.re := by
  rw [← summable_norm_iff]
  simp_rw [norm_dirichletEtaTerm, ← Nat.cast_add_one]
  rw [summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re) 1,
    Real.summable_one_div_nat_rpow]

private lemma one_div_two_mul_add_two_cpow (s : ℂ) (k : ℕ) :
    1 / (2 * k + 2 : ℂ) ^ s = (2 : ℂ) ^ (-s) * (1 / (k + 1 : ℂ) ^ s) := by
  have h1 : (2 * k + 2 : ℂ) = (2 : ℝ) * ((k + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, ofReal_mul_cpow zero_le_two, ofReal_ofNat,
    show ((k + 1 : ℝ) : ℂ) = (k + 1 : ℂ) by push_cast; rfl, cpow_neg]
  ring

/-- For every $K \in \mathbb{N}$ and $s \in \mathbb{C}$, the difference between the $2K$-term
partial sum of $\sum_{n=0}^\infty (n + 1)^{-s}$ and the alternating partial sum
$\sum_{n=0}^{2K-1} (-1)^n (n + 1)^{-s}$ equals $2^{1 - s} \sum_{k=0}^{K-1} (k + 1)^{-s}$. -/
theorem sum_range_two_mul_one_div_sub_dirichletEtaTerm (s : ℂ) (K : ℕ) :
    (∑ n ∈ Finset.range (2 * K), (1 / (n + 1 : ℂ) ^ s)) -
        (∑ n ∈ Finset.range (2 * K), dirichletEtaTerm s n) =
      (2 : ℂ) ^ (1 - s) * ∑ k ∈ Finset.range K, (1 / (k + 1 : ℂ) ^ s) := by
  have hpow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_two_mul_dirichletEtaTerm s (K + 1), Finset.sum_range_succ,
      ← sum_range_two_mul_dirichletEtaTerm s K, Nat.mul_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hterm : (1 / ((2 * K : ℕ) + 1 : ℂ) ^ s + 1 / ((2 * K + 1 : ℕ) + 1 : ℂ) ^ s) -
        dirichletEtaPairTerm s K = 2 * (1 / (2 * K + 2 : ℂ) ^ s) := by
      have hbase1 : ((2 * K : ℕ) + 1 : ℂ) = 2 * (K : ℂ) + 1 := by push_cast; ring
      have hbase2 : ((2 * K + 1 : ℕ) + 1 : ℂ) = 2 * (K : ℂ) + 2 := by push_cast; ring
      rw [hbase1, hbase2, dirichletEtaPairTerm]
      ring
    calc
      (∑ n ∈ Finset.range (2 * K), 1 / (n + 1 : ℂ) ^ s + 1 / ((2 * K : ℕ) + 1 : ℂ) ^ s +
            1 / ((2 * K + 1 : ℕ) + 1 : ℂ) ^ s) -
          (∑ n ∈ Finset.range (2 * K), dirichletEtaTerm s n + dirichletEtaPairTerm s K) =
          ((∑ n ∈ Finset.range (2 * K), 1 / (n + 1 : ℂ) ^ s) -
            (∑ n ∈ Finset.range (2 * K), dirichletEtaTerm s n)) +
          ((1 / ((2 * K : ℕ) + 1 : ℂ) ^ s + 1 / ((2 * K + 1 : ℕ) + 1 : ℂ) ^ s) -
            dirichletEtaPairTerm s K) := by ring
      _ = (2 : ℂ) ^ (1 - s) * (∑ k ∈ Finset.range K, 1 / (k + 1 : ℂ) ^ s) +
          (2 : ℂ) ^ (1 - s) * (1 / (K + 1 : ℂ) ^ s) := by
        rw [ih, hterm, one_div_two_mul_add_two_cpow, hpow]
        ring
      _ = (2 : ℂ) ^ (1 - s) * ∑ k ∈ Finset.range (K + 1), 1 / (k + 1 : ℂ) ^ s := by
        rw [Finset.sum_range_succ, mul_add]

/-- When $\mathrm{Re}(s) > 1$, the Dirichlet eta series sums to $(1 - 2^{1 - s})\zeta(s)$. -/
theorem tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, dirichletEtaTerm s n) = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have halt_sum : Summable (dirichletEtaTerm s) := summable_dirichletEtaTerm_iff.mpr hs
  have hzeta_sum : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ s) := by
    refine Summable.of_norm ?_
    have hnorm : (fun n : ℕ ↦ ‖1 / (n + 1 : ℂ) ^ s‖) = fun n : ℕ ↦ ‖dirichletEtaTerm s n‖ := by
      ext n
      rw [norm_dirichletEtaTerm, norm_div, norm_one,
        show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_eq_rpow_re_of_pos (by positivity)]
    rw [hnorm]
    exact halt_sum.norm
  have h2K : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id
  have ht1 : Tendsto (fun K ↦ ∑ n ∈ Finset.range (2 * K), (1 / (n + 1 : ℂ) ^ s)) atTop
      (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact hzeta_sum.hasSum.tendsto_sum_nat.comp h2K
  have ht2 : Tendsto (fun K ↦ ∑ n ∈ Finset.range (2 * K), dirichletEtaTerm s n) atTop
      (𝓝 (∑' n : ℕ, dirichletEtaTerm s n)) :=
    halt_sum.hasSum.tendsto_sum_nat.comp h2K
  have ht3 : Tendsto (fun K ↦ (2 : ℂ) ^ (1 - s) * ∑ k ∈ Finset.range K, (1 / (k + 1 : ℂ) ^ s))
      atTop (𝓝 ((2 : ℂ) ^ (1 - s) * riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    exact hzeta_sum.hasSum.tendsto_sum_nat.const_mul _
  have heq : riemannZeta s - ∑' n : ℕ, dirichletEtaTerm s n =
      (2 : ℂ) ^ (1 - s) * riemannZeta s := by
    refine tendsto_nhds_unique (ht1.sub ht2) ?_
    simpa only [sum_range_two_mul_one_div_sub_dirichletEtaTerm] using ht3
  linear_combination -heq

private lemma tsum_dirichletEtaPairTerm_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (∑' k : ℕ, dirichletEtaPairTerm s k) = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have halt : Summable (dirichletEtaTerm s) := summable_dirichletEtaTerm_iff.mpr hs
  rw [← tsum_dirichletEtaTerm_eq_one_sub_two_cpow_mul_riemannZeta hs]
  exact tendsto_nhds_unique (tendsto_sum_dirichletEtaTerm_tsum_pair hs0)
    halt.hasSum.tendsto_sum_nat

/-- Each odd-even paired term $s \mapsto (2k + 1)^{-s} - (2k + 2)^{-s}$ is complex differentiable on
all of $\mathbb{C}$. -/
theorem differentiable_dirichletEtaPairTerm (k : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ dirichletEtaPairTerm s k) := by
  have h1 : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
  have h2 : (2 * k + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k + 1)
  intro s
  refine DifferentiableAt.sub ?_ ?_
  · exact (differentiableAt_const 1).div (differentiableAt_id.const_cpow (.inl h1))
      (cpow_ne_zero_iff.mpr (.inl h1))
  · exact (differentiableAt_const 1).div (differentiableAt_id.const_cpow (.inl h2))
      (cpow_ne_zero_iff.mpr (.inl h2))

/-- The sum of the odd-even paired series $s \mapsto \sum_{k=0}^\infty \bigl((2k + 1)^{-s} -
(2k + 2)^{-s}\bigr)$ is complex differentiable on the open right half-plane
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$. -/
theorem differentiableOn_tsum_dirichletEtaPairTerm :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' k : ℕ, dirichletEtaPairTerm s k)
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  let σ₀ : ℝ := s₀.re / 2
  have hσ₀ : 0 < σ₀ := half_pos hs₀
  let U : Set ℂ := {w : ℂ | σ₀ < w.re ∧ ‖w‖ < ‖s₀‖ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hs₀U : s₀ ∈ U := ⟨half_lt_self hs₀, lt_add_one ‖s₀‖⟩
  have hdiffU : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, dirichletEtaPairTerm w k) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_one_div_two_mul_add_one_rpow hσ₀).mul_left (‖s₀‖ + 1))
      (fun k ↦ (differentiable_dirichletEtaPairTerm k).differentiableOn) hU_open ?_
    intro k w hw
    have hw_re : 0 < w.re := hσ₀.trans hw.1
    refine (norm_dirichletEtaPairTerm_le hw_re k).trans ?_
    gcongr
    · exact hw.2.le
    · exact (by norm_cast; linarith : (1 : ℝ) ≤ 2 * k + 1)
    · exact hw.1.le
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀U)).differentiableWithinAt

/-- The sum of the odd-even paired series is analytic on the open right half-plane
$\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$. -/
theorem analyticOnNhd_tsum_dirichletEtaPairTerm :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∑' k : ℕ, dirichletEtaPairTerm s k) {s : ℂ | 0 < s.re} :=
  differentiableOn_tsum_dirichletEtaPairTerm.analyticOnNhd
    (isOpen_lt continuous_const continuous_re)

private lemma sub_one_mul_tsum_dirichletEtaPairTerm {s : ℂ} (hs : 0 < s.re) :
    (s - 1) * (∑' k : ℕ, dirichletEtaPairTerm s k) =
      (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta₁ s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hL : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (z - 1) * ∑' k : ℕ, dirichletEtaPairTerm z k) {z : ℂ | 0 < z.re} :=
    ((differentiableOn_id.sub_const 1).mul
      differentiableOn_tsum_dirichletEtaPairTerm).analyticOnNhd hopen
  have hR : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta₁ z) {z : ℂ | 0 < z.re} :=
    (DifferentiableOn.mul (by fun_prop) differentiable_riemannZeta₁.differentiableOn).analyticOnNhd
      hopen
  have heq : (fun z : ℂ ↦ (z - 1) * ∑' k : ℕ, dirichletEtaPairTerm z k) =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta₁ z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [tsum_dirichletEtaPairTerm_eq_of_one_lt_re hz, riemannZeta_eq_inv_sub_mul hz1]
    field_simp [hsub]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hL hR
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs

/-- For every complex number $s$ with $\mathrm{Re}(s) > 0$ and $s \neq 1$, the sum of the odd-even
paired series equals $(1 - 2^{1 - s})\zeta(s)$. -/
theorem tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) :
    (∑' k : ℕ, dirichletEtaPairTerm s k) = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have h := sub_one_mul_tsum_dirichletEtaPairTerm hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1]
  apply mul_left_cancel₀ hsub
  rw [h]
  field_simp [hsub]

private lemma hasDerivAt_one_sub_two_cpow_one :
    HasDerivAt (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) (Real.log 2) 1 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) ^ (1 - z)) (-Complex.log 2) 1 := by
    simpa [sub_self] using h1.const_cpow (c := (2 : ℂ)) (.inl two_ne_zero)
  have h3 : HasDerivAt (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) (Complex.log 2) 1 := by
    simpa using h2.const_sub (1 : ℂ)
  rwa [← ofReal_ofNat, ← ofReal_log zero_le_two] at h3

/-- At $s = 1$, the sum of the odd-even paired series $\sum_{k=0}^\infty \bigl(\frac{1}{2k + 1} -
\frac{1}{2k + 2}\bigr)$ equals $\ln 2$. -/
theorem tsum_dirichletEtaPairTerm_one :
    (∑' k : ℕ, dirichletEtaPairTerm 1 k) = Real.log 2 := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have htL : Tendsto (fun z : ℂ ↦ ∑' k : ℕ, dirichletEtaPairTerm z k) (𝓝[≠] 1)
      (𝓝 (∑' k : ℕ, dirichletEtaPairTerm 1 k)) :=
    (differentiableOn_tsum_dirichletEtaPairTerm.differentiableAt
      (hopen.mem_nhds h1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun z : ℂ ↦ (1 - (2 : ℂ) ^ (1 - z)) / (z - 1)) (𝓝[≠] 1)
      (𝓝 (Real.log 2)) :=
    (hasDerivAt_iff_tendsto_slope.mp hasDerivAt_one_sub_two_cpow_one).congr fun z ↦ by
      simp [slope_def_field]
  have htR : Tendsto (fun z : ℂ ↦ (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) (𝓝[≠] 1)
      (𝓝 (Real.log 2)) := by
    have hmul := hslope.mul riemannZeta_residue_one
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hz']
  refine tendsto_nhds_unique htL (htR.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1), self_mem_nhdsWithin] with z hz0 hz1
  exact (tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta hz0 hz1).symm

/-- For every complex number $s$ with $\mathrm{Re}(s) > 0$ and $s \neq 1$, the partial sums of the
Dirichlet eta series converge to $(1 - 2^{1 - s})\zeta(s)$. -/
theorem tendsto_sum_dirichletEtaTerm_of_ne_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, dirichletEtaTerm s n) atTop
      (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
  rw [← tsum_dirichletEtaPairTerm_eq_one_sub_two_cpow_mul_riemannZeta hs hs1]
  exact tendsto_sum_dirichletEtaTerm_tsum_pair hs

/-- At $s = 1$, the partial sums of the complex Dirichlet eta series converge to $\ln 2$. -/
theorem tendsto_sum_dirichletEtaTerm_one :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, dirichletEtaTerm 1 n) atTop (𝓝 (Real.log 2)) := by
  rw [← tsum_dirichletEtaPairTerm_one]
  exact tendsto_sum_dirichletEtaTerm_tsum_pair (by simp : 0 < (1 : ℂ).re)

/-- Mercator's alternating harmonic series $\sum_{n=0}^\infty \frac{(-1)^n}{n + 1}$ converges to
$\ln 2$. -/
theorem tendsto_sum_alternating_harmonic :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (n + 1 : ℝ)) atTop
      (𝓝 (Real.log 2)) := by
  have h1 : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, dirichletEtaTerm 1 n).re) atTop
      (𝓝 ((Real.log 2 : ℂ).re)) :=
    (continuous_re.tendsto _).comp tendsto_sum_dirichletEtaTerm_one
  rw [ofReal_re] at h1
  refine h1.congr fun N ↦ ?_
  rw [re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hterm : Complex.ofReal ((-1 : ℝ) ^ n / (n + 1 : ℝ)) = dirichletEtaTerm 1 n := by
    simp [dirichletEtaTerm]
  rw [← hterm, ofReal_re]

/-- For every complex number $s$ with $\mathrm{Re}(s) > 0$ and $1 - 2^{1 - s} \neq 0$, the Riemann
zeta function is represented by the convergent alternating series limit
$\zeta(s) = \lim_{N \to \infty} \frac{1}{1 - 2^{1 - s}} \sum_{n=0}^{N-1} \frac{(-1)^n}{(n + 1)^s}.$
The hypothesis $1 - 2^{1 - s} \neq 0$ guards against division by zero at the zeros
$s = 1 + 2\pi i k / \ln 2$ of $1 - 2^{1 - s}$. -/
theorem tendsto_div_one_sub_two_cpow_mul_sum_dirichletEtaTerm {s : ℂ} (hs : 0 < s.re)
    (h2 : 1 - (2 : ℂ) ^ (1 - s) ≠ 0) :
    Tendsto (fun N ↦ (1 / (1 - (2 : ℂ) ^ (1 - s))) *
        ∑ n ∈ Finset.range N, dirichletEtaTerm s n) atTop (𝓝 (riemannZeta s)) := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact h2 (by simp)
  have h := (tendsto_sum_dirichletEtaTerm_of_ne_one hs hs1).const_mul
    (1 / (1 - (2 : ℂ) ^ (1 - s)))
  have heq : 1 / (1 - (2 : ℂ) ^ (1 - s)) * ((1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) =
      riemannZeta s := by
    field_simp [h2]
  rwa [heq] at h

end AnalyticContinuationAndZetaRelation

section TrigonometricDecomposition

open Complex Filter
open scoped Topology

/-- Euler's formula for a real argument $x$: $e^{ix} = \cos x + i \sin x$. -/
theorem exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (Complex.I * x) = Real.cos x + Complex.I * Real.sin x := by
  rw [mul_comm, exp_mul_I, ofReal_cos, ofReal_sin, mul_comm]

/-- Euler's formula with a negative imaginary exponent for a real argument $x$:
$e^{-ix} = \cos x - i \sin x$. -/
theorem exp_neg_I_mul_ofReal (x : ℝ) :
    Complex.exp (-Complex.I * x) = Real.cos x - Complex.I * Real.sin x := by
  have h : -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [h, exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg, ofReal_neg, mul_neg, sub_eq_add_neg]

/-- For every positive real number $x > 0$ and real numbers $a, b$,
$\frac{1}{x^{a + ib}} = \frac{1}{x^a} e^{-ib \ln x}.$ -/
theorem one_div_ofReal_cpow_ofReal_add_I_mul_eq_exp {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    1 / (x : ℂ) ^ ((a : ℂ) + Complex.I * b) =
      1 / ((x ^ a : ℝ) : ℂ) * Complex.exp (-Complex.I * (b * Real.log x)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [one_div, cpow_def_of_ne_zero hx0, ← Complex.exp_neg, ← ofReal_log hx.le,
    ofReal_cpow hx.le, one_div, cpow_def_of_ne_zero hx0, ← Complex.exp_neg, ← ofReal_log hx.le,
    ← Complex.exp_add]
  congr 1
  ring

/-- For every positive real number $x > 0$ and real numbers $a, b$,
$\frac{1}{x^{a + ib}} = \frac{1}{x^a} \bigl(\cos(b \ln x) - i \sin(b \ln x)\bigr).$ -/
theorem one_div_ofReal_cpow_ofReal_add_I_mul {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    1 / (x : ℂ) ^ ((a : ℂ) + Complex.I * b) =
      1 / ((x ^ a : ℝ) : ℂ) *
        (Real.cos (b * Real.log x) - Complex.I * Real.sin (b * Real.log x)) := by
  rw [one_div_ofReal_cpow_ofReal_add_I_mul_eq_exp hx, ← ofReal_mul, exp_neg_I_mul_ofReal]

/-- For every positive integer $n \ge 1$ and real numbers $a, b$,
$\frac{1}{n^{a + ib}} = \frac{1}{n^a} e^{-ib \ln n}.$ -/
theorem one_div_natCast_cpow_ofReal_add_I_mul_eq_exp {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    1 / (n : ℂ) ^ ((a : ℂ) + Complex.I * b) =
      1 / (((n : ℝ) ^ a : ℝ) : ℂ) * Complex.exp (-Complex.I * (b * Real.log n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simpa using one_div_ofReal_cpow_ofReal_add_I_mul_eq_exp hn' a b

/-- For every positive integer $n \ge 1$ and real numbers $a, b$,
$\frac{1}{n^{a + ib}} = \frac{1}{n^a} \bigl(\cos(b \ln n) - i \sin(b \ln n)\bigr).$ -/
theorem one_div_natCast_cpow_ofReal_add_I_mul {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    1 / (n : ℂ) ^ ((a : ℂ) + Complex.I * b) =
      1 / (((n : ℝ) ^ a : ℝ) : ℂ) *
        (Real.cos (b * Real.log n) - Complex.I * Real.sin (b * Real.log n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simpa using one_div_ofReal_cpow_ofReal_add_I_mul hn' a b

/-- For every natural number $n$ and real numbers $a, b$,
$\frac{1}{(n + 1)^{a + ib}} = \frac{1}{(n + 1)^a} e^{-ib \ln(n + 1)}.$ -/
theorem one_div_nat_add_one_cpow_ofReal_add_I_mul_eq_exp (a b : ℝ) (n : ℕ) :
    1 / (n + 1 : ℂ) ^ ((a : ℂ) + Complex.I * b) =
      1 / (((n + 1 : ℝ) ^ a : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (b * Real.log (n + 1))) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    one_div_natCast_cpow_ofReal_add_I_mul_eq_exp (Nat.succ_pos n) a b

/-- For every natural number $n$ and real numbers $a, b$,
$\frac{1}{(n + 1)^{a + ib}} =
  \frac{1}{(n + 1)^a} \bigl(\cos(b \ln(n + 1)) - i \sin(b \ln(n + 1))\bigr).$ -/
theorem one_div_nat_add_one_cpow_ofReal_add_I_mul (a b : ℝ) (n : ℕ) :
    1 / (n + 1 : ℂ) ^ ((a : ℂ) + Complex.I * b) =
      1 / (((n + 1 : ℝ) ^ a : ℝ) : ℂ) *
        (Real.cos (b * Real.log (n + 1)) - Complex.I * Real.sin (b * Real.log (n + 1))) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    one_div_natCast_cpow_ofReal_add_I_mul (Nat.succ_pos n) a b

/-- The real part of $1 / (n + 1)^{a + ib}$ is $(n + 1)^{-a} \cos(b \ln(n + 1))$. -/
theorem re_one_div_nat_add_one_cpow (a b : ℝ) (n : ℕ) :
    (1 / (n + 1 : ℂ) ^ ((a : ℂ) + Complex.I * b)).re =
      1 / (n + 1 : ℝ) ^ a * Real.cos (b * Real.log (n + 1)) := by
  rw [one_div_nat_add_one_cpow_ofReal_add_I_mul]
  have hcast : (1 / (((n + 1 : ℝ) ^ a : ℝ) : ℂ)) = ((1 / (n + 1 : ℝ) ^ a : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, re_ofReal_mul]
  simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero]

/-- The imaginary part of $1 / (n + 1)^{a + ib}$ is $-(n + 1)^{-a} \sin(b \ln(n + 1))$. -/
theorem im_one_div_nat_add_one_cpow (a b : ℝ) (n : ℕ) :
    (1 / (n + 1 : ℂ) ^ ((a : ℂ) + Complex.I * b)).im =
      -(1 / (n + 1 : ℝ) ^ a * Real.sin (b * Real.log (n + 1))) := by
  rw [one_div_nat_add_one_cpow_ofReal_add_I_mul]
  have hcast : (1 / (((n + 1 : ℝ) ^ a : ℝ) : ℂ)) = ((1 / (n + 1 : ℝ) ^ a : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, im_ofReal_mul]
  simp only [sub_im, ofReal_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, zero_add,
    zero_sub, mul_neg]

/-- For real numbers $a, b$ and $n \in \mathbb{N}$, the $n$-th Dirichlet eta term at $s = a + ib$
equals $\frac{(-1)^n}{(n + 1)^a} \bigl(\cos(b \ln(n + 1)) - i \sin(b \ln(n + 1))\bigr)$. -/
theorem dirichletEtaTerm_ofReal_add_I_mul_eq_mul_cos_sub_I_mul_sin (a b : ℝ) (n : ℕ) :
    dirichletEtaTerm ((a : ℂ) + Complex.I * b) n =
      (-1 : ℂ) ^ n / (((n + 1 : ℝ) ^ a : ℝ) : ℂ) *
        (Real.cos (b * Real.log (n + 1)) - Complex.I * Real.sin (b * Real.log (n + 1))) := by
  rw [dirichletEtaTerm, div_eq_mul_one_div, one_div_nat_add_one_cpow_ofReal_add_I_mul]
  ring

/-- The real part of the $n$-th Dirichlet eta term at $s = a + ib$ equals
$\frac{(-1)^n}{(n + 1)^a} \cos(b \ln(n + 1))$. -/
theorem re_dirichletEtaTerm (a b : ℝ) (n : ℕ) :
    (dirichletEtaTerm ((a : ℂ) + Complex.I * b) n).re =
      (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ a * Real.cos (b * Real.log (n + 1)) := by
  rw [dirichletEtaTerm, div_eq_mul_one_div,
    show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
    re_ofReal_mul, re_one_div_nat_add_one_cpow]
  ring

/-- The imaginary part of the $n$-th Dirichlet eta term at $s = a + ib$ equals
$-\frac{(-1)^n}{(n + 1)^a} \sin(b \ln(n + 1))$. -/
theorem im_dirichletEtaTerm (a b : ℝ) (n : ℕ) :
    (dirichletEtaTerm ((a : ℂ) + Complex.I * b) n).im =
      -((-1 : ℝ) ^ n / (n + 1 : ℝ) ^ a * Real.sin (b * Real.log (n + 1))) := by
  rw [dirichletEtaTerm, div_eq_mul_one_div,
    show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
    im_ofReal_mul, im_one_div_nat_add_one_cpow]
  ring

/-- If the partial sums $\sum_{k=0}^{N-1} f(k)$ of a sequence in a topological additive commutative
group converge to a limit $L$, then the general term $f(n)$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_zero_of_tendsto_sum_range {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f : ℕ → G} {L : G}
    (h : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  have hsub := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at hsub
  exact hsub.congr fun _ ↦ Finset.sum_range_succ_sub_sum f

/-- If both alternating trigonometric Dirichlet partial sums
$\sum_{n=0}^{N-1} \frac{(-1)^{n+1}}{(n + 1)^a} \cos(b \ln(n + 1))$ and
$\sum_{n=0}^{N-1} \frac{(-1)^{n+1}}{(n + 1)^a} \sin(b \ln(n + 1))$ converge as $N \to \infty$,
then $0 < a$. -/
theorem pos_of_tendsto_sum_alternating_cos_sin {a b L₁ L₂ : ℝ}
    (hcos : Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ a * Real.cos (b * Real.log (n + 1))) atTop (𝓝 L₁))
    (hsin : Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ a * Real.sin (b * Real.log (n + 1))) atTop (𝓝 L₂)) :
    0 < a := by
  have hcos0 := (tendsto_zero_of_tendsto_sum_range hcos).pow 2
  have hsin0 := (tendsto_zero_of_tendsto_sum_range hsin).pow 2
  have hsq_tendsto : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-2 * a)) atTop (𝓝 0) := by
    have hadd := hcos0.add hsin0
    rw [zero_pow two_ne_zero, add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    have hn : 0 ≤ (n + 1 : ℝ) := by positivity
    calc
      ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ a * Real.cos (b * Real.log (n + 1))) ^ 2 +
          ((-1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ a * Real.sin (b * Real.log (n + 1))) ^ 2 =
          ((-1 : ℝ) ^ (n + 1)) ^ 2 / ((n + 1 : ℝ) ^ a) ^ 2 *
            (Real.cos (b * Real.log (n + 1)) ^ 2 + Real.sin (b * Real.log (n + 1)) ^ 2) := by
        ring
      _ = 1 / ((n + 1 : ℝ) ^ a) ^ 2 := by
        rw [Real.cos_sq_add_sin_sq, mul_one, ← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq,
          one_pow]
      _ = (n + 1 : ℝ) ^ (-2 * a) := by
        rw [← Real.rpow_natCast ((n + 1 : ℝ) ^ a) 2, ← Real.rpow_mul hn, Nat.cast_ofNat,
          mul_comm a 2, one_div, ← Real.rpow_neg hn, neg_mul]
  by_contra! ha
  have h2a : 0 ≤ -2 * a := by linarith
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ (n + 1 : ℝ) ^ (-2 * a) := fun n ↦
    Real.one_le_rpow (by linarith) h2a
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hsq_tendsto (Eventually.of_forall hge)
  linarith

end TrigonometricDecomposition

end PaperLib.DirichletEta
