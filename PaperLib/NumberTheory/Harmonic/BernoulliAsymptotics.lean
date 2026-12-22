module

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# All-Orders Harmonic Euler–Maclaurin Bernoulli Asymptotics

Building on the periodic Bernoulli kernels and all-orders derivative-chain Euler–Maclaurin
summation formulas of `PaperLib.Analysis.Asymptotics.EulerMaclaurin`, together with
`Real.eulerMascheroniConstant` and `Real.tendsto_harmonic_sub_log` from
`Mathlib.NumberTheory.Harmonic.EulerMascheroni`, this module establishes the exact improper-integral
Euler–Maclaurin remainder identities, explicit uniform bounds, and all-orders Poincaré asymptotic
expansions for classical harmonic numbers $H_N = \sum_{k=1}^N k^{-1}$ and second-order expansions
for quadratic harmonic numbers $\sum_{k=1}^N k^{-2}$:

* `Real.harmonicBernoulliCoeff`: harmonic Bernoulli asymptotic coefficients
  $c_0 = \gamma$, $c_1 = \frac{1}{2}$, and $c_r = -\frac{B_r}{r}$ for $r \ge 2$, with exact
  small-index evaluations ($r = 0, 1, 2, 3, 4$) and parity vanishing at odd indices $r \ge 3$.
* `Real.harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_eq_integral`: exact order-$m$ ($m \ge 1$)
  improper-integral remainder representation
  $H_N - \log N - \sum_{r=0}^m c_r N^{-r} = \int_N^\infty \tilde{B}_m(x)\, x^{-(m+1)}\,\mathrm{d}x$
  for all $N \ge 1$.
* `Real.abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_le`,
  `Real.abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_even_le`, and
  `Real.abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le`: explicit uniform remainder
  bounds at arbitrary truncation order $M$ ($O(N^{-(M+1)})$), even order $2q$ ($O(N^{-(2q+2)})$),
  and $M = 1$ ($\le \frac{1}{6 N^2}$).
* `Real.isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff`,
  `Real.isLittleO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff`,
  `Real.isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_even`,
  `Real.isBigO_harmonic_sub_log_sub_eulerMascheroni_sub_half_div`, and
  `Real.isBigO_harmonic_sub_log_order_two`: all-orders Poincaré asymptotic expansions and ergonomic
  low-order specializations ($M = 1$ and $M = 2$).
* `Real.sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one`,
  `Real.sum_Icc_one_div_sq_sub_pi_sq_div_six_order_two`,
  `Real.isBigO_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv`,
  `Real.isBigO_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one`,
  `Real.isLittleO_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv`, and
  `Real.isLittleO_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one`: exact integral remainder
  identities, uniform bounds, and $O(N^{-2})$ / $O(N^{-3})$ Euler–Maclaurin expansions for
  $\sum_{k=1}^N k^{-2} - \pi^2 / 6$.

## Main declarations

- `Real.harmonicBernoulliCoeff`, `Real.harmonicBernoulliCoeff_def`,
  `Real.harmonicBernoulliCoeff_zero`, `Real.harmonicBernoulliCoeff_one`,
  `Real.harmonicBernoulliCoeff_two`, `Real.harmonicBernoulliCoeff_three`,
  `Real.harmonicBernoulliCoeff_four`, `Real.harmonicBernoulliCoeff_two_mul_of_pos`,
  `Real.harmonicBernoulliCoeff_two_mul_add_one_of_pos`
- `Real.integrableOn_periodicBernoulli_div_pow_Ioi`,
  `Real.harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_eq_integral`
- `Real.abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_le_of_one_le`,
  `Real.abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_le`,
  `Real.abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_even_le`,
  `Real.abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le`
- `Real.isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff`,
  `Real.isLittleO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff`,
  `Real.isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_even`,
  `Real.isBigO_harmonic_sub_log_sub_eulerMascheroni_sub_half_div`,
  `Real.isBigO_harmonic_sub_log_order_two`
- `Real.sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one`,
  `Real.sum_Icc_one_div_sq_sub_pi_sq_div_six_order_two`,
  `Real.abs_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv_le`,
  `Real.abs_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one_le`,
  `Real.isBigO_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv`,
  `Real.isBigO_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one`,
  `Real.isLittleO_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv`,
  `Real.isLittleO_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one`

## References

* Aristides V. Doumas, S. Spektor, *Two Multi--Draw Coupon Collector models with different
  retention rules*, arXiv:2607.01463 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Real

/-! ### 1. Harmonic Bernoulli Asymptotic Coefficients -/

/-- The $r$-th harmonic Euler–Maclaurin Bernoulli coefficient:
$\gamma$ at $r = 0$, $1 / 2$ at $r = 1$, and $-B_r / r$ for $r \ge 2$. -/
noncomputable def harmonicBernoulliCoeff (r : ℕ) : ℝ :=
  if r = 0 then eulerMascheroniConstant
  else if r = 1 then 1 / 2
  else -(_root_.bernoulli r : ℝ) / (r : ℝ)

/-- Definitional unfolding of `Real.harmonicBernoulliCoeff`. -/
lemma harmonicBernoulliCoeff_def (r : ℕ) :
    harmonicBernoulliCoeff r =
      if r = 0 then eulerMascheroniConstant
      else if r = 1 then 1 / 2
      else -(_root_.bernoulli r : ℝ) / (r : ℝ) :=
  rfl

/-- At $r = 0$, `Real.harmonicBernoulliCoeff 0` equals `Real.eulerMascheroniConstant`. -/
@[simp, grind =]
lemma harmonicBernoulliCoeff_zero : harmonicBernoulliCoeff 0 = eulerMascheroniConstant := by
  simp [harmonicBernoulliCoeff_def]

/-- At $r = 1$, `Real.harmonicBernoulliCoeff 1` equals $1 / 2$. -/
@[simp, grind =]
lemma harmonicBernoulliCoeff_one : harmonicBernoulliCoeff 1 = 1 / 2 := by
  simp [harmonicBernoulliCoeff_def]

/-- For every $r \ge 2$, `Real.harmonicBernoulliCoeff r` equals $-B_r / r$. -/
lemma harmonicBernoulliCoeff_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    harmonicBernoulliCoeff r = -(_root_.bernoulli r : ℝ) / (r : ℝ) := by
  rw [harmonicBernoulliCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- At $r = 2$, `Real.harmonicBernoulliCoeff 2` equals $-1 / 12$. -/
@[simp, grind =]
lemma harmonicBernoulliCoeff_two : harmonicBernoulliCoeff 2 = -1 / 12 := by
  rw [harmonicBernoulliCoeff_of_two_le le_rfl, _root_.bernoulli_two, Rat.cast_inv, Rat.cast_ofNat]
  norm_num

/-- At $r = 4$, `Real.harmonicBernoulliCoeff 4` equals $1 / 120$. -/
@[simp]
lemma harmonicBernoulliCoeff_four : harmonicBernoulliCoeff 4 = 1 / 120 := by
  rw [harmonicBernoulliCoeff_of_two_le (by decide), _root_.bernoulli_four]
  norm_num

/-- For every integer $q \ge 1$, `Real.harmonicBernoulliCoeff (2 * q)` equals
$-B_{2q} / (2q)$. -/
theorem harmonicBernoulliCoeff_two_mul_of_pos {q : ℕ} (hq : 1 ≤ q) :
    harmonicBernoulliCoeff (2 * q) = -(_root_.bernoulli (2 * q) : ℝ) / (2 * q : ℝ) := by
  rw [harmonicBernoulliCoeff_of_two_le (by omega)]
  push_cast
  rfl

/-- For every integer $q \ge 1$, the odd-index harmonic Bernoulli coefficient
`Real.harmonicBernoulliCoeff (2 * q + 1)` vanishes. -/
@[simp, grind =]
theorem harmonicBernoulliCoeff_two_mul_add_one_of_pos {q : ℕ} (hq : 1 ≤ q) :
    harmonicBernoulliCoeff (2 * q + 1) = 0 := by
  have hodd : _root_.bernoulli (2 * q + 1) = 0 :=
    _root_.bernoulli_eq_zero_of_odd ⟨q, by ring⟩ (by omega)
  rw [harmonicBernoulliCoeff_of_two_le (by omega), hodd]
  simp

/-- At $r = 3$, `Real.harmonicBernoulliCoeff 3` vanishes. -/
@[simp, grind =]
lemma harmonicBernoulliCoeff_three : harmonicBernoulliCoeff 3 = 0 :=
  harmonicBernoulliCoeff_two_mul_add_one_of_pos (q := 1) le_rfl

/-- For every odd integer $r \ge 3$, `Real.harmonicBernoulliCoeff r = 0`. -/
theorem harmonicBernoulliCoeff_odd_of_three_le {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r) :
    harmonicBernoulliCoeff r = 0 := by
  obtain ⟨q, rfl⟩ := hodd
  exact harmonicBernoulliCoeff_two_mul_add_one_of_pos (by omega)

/-- Since `harmonicBernoulliCoeff (2 * q + 1) = 0` for $q \ge 1$, truncating the harmonic Bernoulli
asymptotic series at $2q + 1$ equals truncating at $2q$. -/
lemma sum_range_harmonicBernoulliCoeff_two_mul_add_one {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    (∑ r ∈ Finset.range (2 * q + 2), harmonicBernoulliCoeff r * (x ^ r)⁻¹) =
      ∑ r ∈ Finset.range (2 * q + 1), harmonicBernoulliCoeff r * (x ^ r)⁻¹ := by
  rw [Finset.sum_range_succ, harmonicBernoulliCoeff_two_mul_add_one_of_pos hq, zero_mul, add_zero]

/-! ### 2. Exact Euler–Maclaurin Tail Representation for Harmonic Numbers -/

private noncomputable def invDerivChain (r : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ r * (r.factorial : ℝ) * (x ^ (r + 1))⁻¹

private lemma hasDerivAt_invDerivChain (r : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (invDerivChain r) (invDerivChain (r + 1) x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (r + 1)) (((r + 1 : ℕ) : ℝ) * x ^ r) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id x).pow (r + 1)
  have hinv : HasDerivAt (fun y : ℝ ↦ (y ^ (r + 1))⁻¹)
      (-(((r + 1 : ℕ) : ℝ) * x ^ r) / (x ^ (r + 1)) ^ 2) x :=
    hpow.inv (pow_ne_zero (r + 1) hx)
  refine (hinv.const_mul ((-1 : ℝ) ^ r * (r.factorial : ℝ))).congr_deriv ?_
  simp only [invDerivChain, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hx]

private lemma continuousOn_invDerivChain (r : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (invDerivChain r) (Icc a b) := by
  refine ContinuousOn.mul continuousOn_const ?_
  exact ((continuousOn_id.pow (r + 1)).inv₀ fun x hx ↦
    pow_ne_zero _ (lt_of_lt_of_le ha hx.1).ne')

private lemma sum_Ioc_intCast_eq_sub_Icc (f : ℕ → ℝ) {N K : ℕ} (hNK : N ≤ K) :
    ∑ n ∈ Finset.Ioc (N : ℤ) (K : ℤ), f n.toNat =
      (∑ k ∈ Finset.Icc 1 K, f k) - ∑ k ∈ Finset.Icc 1 N, f k := by
  have hmap : Finset.Ioc (N : ℤ) (K : ℤ) =
      (Finset.Ioc N K).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext z
    simp only [Finset.mem_Ioc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hzN, hzK⟩
      refine ⟨z.toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨k, ⟨hkN, hkK⟩, rfl⟩
      exact ⟨by exact_mod_cast hkN, by exact_mod_cast hkK⟩
  rw [hmap, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Int.toNat_natCast]
  have hsub : (∑ k ∈ Finset.Icc 1 K, f k) =
      (∑ k ∈ Finset.Icc 1 N, f k) + ∑ k ∈ Finset.Ioc N K, f k := by
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN0
    · have h0 : Finset.Icc 1 0 = ∅ := by simp
      have h1 : Finset.Icc 1 K = Finset.Ioc 0 K := by ext k; simp; omega
      rw [h0, Finset.sum_empty, zero_add, h1]
    · have hu : Finset.Icc 1 K = Finset.Icc 1 N ∪ Finset.Ioc N K := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
        omega
      rw [hu, Finset.sum_union]
      exact Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_Icc] at hk1
        rw [Finset.mem_Ioc] at hk2
        omega
  rw [hsub]
  ring

private lemma sum_Ioc_intCast_inv_eq_sub {N K : ℕ} (hNK : N ≤ K) :
    ∑ n ∈ Finset.Ioc (N : ℤ) (K : ℤ), ((n : ℝ) ^ (0 + 1))⁻¹ =
      (harmonic K : ℝ) - (harmonic N : ℝ) := by
  have h1 : (∑ n ∈ Finset.Ioc (N : ℤ) (K : ℤ), ((n : ℝ) ^ (0 + 1))⁻¹) =
      ∑ n ∈ Finset.Ioc (N : ℤ) (K : ℤ), ((n.toNat : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : 0 ≤ n := le_trans (Nat.cast_nonneg N) (Finset.mem_Ioc.mp hn).1.le
    rw [zero_add, pow_one, ← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  have hh (M : ℕ) : (harmonic M : ℝ) = ∑ k ∈ Finset.Icc 1 M, (k : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [h1, sum_Ioc_intCast_eq_sub_Icc (fun k : ℕ ↦ (k : ℝ)⁻¹) hNK, hh K, hh N]

private lemma em_boundary_coeff_eq {r : ℕ} (hr : 2 ≤ r) (x : ℝ) :
    ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) * invDerivChain (r - 1) x =
      harmonicBernoulliCoeff r * (x ^ r)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [harmonicBernoulliCoeff_of_two_le (by omega), show k + 2 - 1 = k + 1 by omega]
  simp only [invDerivChain, Nat.factorial_succ]
  have hsign : (-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ (k + 1) = -1 := by
    rw [← pow_add, show k + 2 + (k + 1) = 2 * (k + 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hnum :
      ((-1 : ℝ) ^ (k + 2) * (_root_.bernoulli (k + 2) : ℝ) /
          (((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)))) *
        ((-1 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) =
      -(_root_.bernoulli (k + 2) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
    push_cast
    field_simp [hkf, hk2, hk1]
    linear_combination (_root_.bernoulli (k + 2) : ℝ) * hsign
  have hrw : k + 1 + 1 = k + 2 := by omega
  rw [hrw]
  push_cast
  calc
    ((-1 : ℝ) ^ (k + 2) * (_root_.bernoulli (k + 2) : ℝ) /
        (((k : ℝ) + 2) * (((k : ℝ) + 1) * (k.factorial : ℝ)))) *
      ((-1 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (k.factorial : ℝ)) * (x ^ (k + 2))⁻¹)
      = (((-1 : ℝ) ^ (k + 2) * (_root_.bernoulli (k + 2) : ℝ) /
            (((k : ℝ) + 2) * (((k : ℝ) + 1) * (k.factorial : ℝ)))) *
          ((-1 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (k.factorial : ℝ)))) *
          (x ^ (k + 2))⁻¹ := by ring
    _ = -(_root_.bernoulli (k + 2) : ℝ) / ((k : ℝ) + 2) * (x ^ (k + 2))⁻¹ := by
          push_cast at hnum
          rw [hnum]

private lemma em_remainder_integrand_eq (m : ℕ) (x : ℝ) :
    ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        (Asymptotics.periodicBernoulli m x * invDerivChain m x) =
      -(Asymptotics.periodicBernoulli m x / x ^ (m + 1)) := by
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_add, pow_mul]
    norm_num
  calc
    ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        (Asymptotics.periodicBernoulli m x *
          ((-1 : ℝ) ^ m * (m.factorial : ℝ) * (x ^ (m + 1))⁻¹))
      = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) * ((m.factorial : ℝ) / (m.factorial : ℝ)) *
          (Asymptotics.periodicBernoulli m x * (x ^ (m + 1))⁻¹) := by ring
    _ = (-1) * 1 * (Asymptotics.periodicBernoulli m x / x ^ (m + 1)) := by
          rw [hsign, div_self hmf, div_eq_mul_inv]
    _ = -(Asymptotics.periodicBernoulli m x / x ^ (m + 1)) := by ring

/-- Exact finite-interval Euler–Maclaurin identity on $[N, K]$ ($1 \le N \le K$, $m \ge 1$) relating
the truncated harmonic asymptotic errors at $N$ and $K$ via the periodic Bernoulli remainder
integral $\int_N^K \tilde{B}_m(x) / x^{m+1}\,\mathrm{d}x$. -/
theorem harmonic_sub_log_sub_sum_eq_finite_diff_add_integral {m N K : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) (hNK : N ≤ K) :
    ((harmonic N : ℝ) - log N -
        ∑ r ∈ Finset.range (m + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹) =
      ((harmonic K : ℝ) - log K -
        ∑ r ∈ Finset.range (m + 1), harmonicBernoulliCoeff r * ((K : ℝ) ^ r)⁻¹) +
      ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli m x / x ^ (m + 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hem := Asymptotics.sum_Ioc_euler_maclaurin_derivChain (D := invDerivChain) hm
    (a := (N : ℤ)) (b := (K : ℤ)) (by exact_mod_cast hNK)
    (fun r _ x hx ↦ hasDerivAt_invDerivChain r (lt_of_lt_of_le hN_pos (by simpa using hx.1)).ne')
    (by simpa using continuousOn_invDerivChain m (b := (K : ℝ)) hN_pos)
  simp only [Int.cast_natCast] at hem
  have hinv0 (x : ℝ) : invDerivChain 0 x = x⁻¹ := by simp [invDerivChain]
  have hlhs : ∑ n ∈ Finset.Ioc (N : ℤ) (K : ℤ), invDerivChain 0 (n : ℝ) =
      (harmonic K : ℝ) - (harmonic N : ℝ) := by
    simpa only [invDerivChain, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul] using
      sum_Ioc_intCast_inv_eq_sub hNK
  have hint_log : ∫ x in (N : ℝ)..(K : ℝ), invDerivChain 0 x = log K - log N := by
    simp_rw [hinv0]
    rw [integral_inv_of_pos hN_pos hK_pos, Real.log_div hK_pos.ne' hN_pos.ne']
  have hsum_bd :
      (∑ r ∈ Finset.Icc 2 m,
        ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
          (invDerivChain (r - 1) K - invDerivChain (r - 1) N)) =
      (∑ r ∈ Finset.Icc 2 m, harmonicBernoulliCoeff r * ((K : ℝ) ^ r)⁻¹) -
        ∑ r ∈ Finset.Icc 2 m, harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [mul_sub, em_boundary_coeff_eq hr2 K, em_boundary_coeff_eq hr2 N]
  have hrem_int :
      ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli m x * invDerivChain m x =
        -∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli m x / x ^ (m + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [em_remainder_integrand_eq]
    exact intervalIntegral.integral_neg
  rw [hlhs, hint_log, hinv0 K, hinv0 N, hsum_bd, hrem_int] at hem
  have hsplit (x : ℝ) :
      (∑ r ∈ Finset.range (m + 1), harmonicBernoulliCoeff r * (x ^ r)⁻¹) =
        eulerMascheroniConstant + (1 / 2) * x⁻¹ +
          ∑ r ∈ Finset.Icc 2 m, harmonicBernoulliCoeff r * (x ^ r)⁻¹ := by
    have hsplit1 : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hsplit2 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
    simp only [pow_zero, inv_one, mul_one, harmonicBernoulliCoeff_zero, pow_one,
      harmonicBernoulliCoeff_one, add_assoc]
  rw [hsplit N, hsplit K]
  linear_combination -hem

/-- For every $m \ge 1$ and $a > 0$, the function $x \mapsto (x^{m+1})^{-1}$ is Lebesgue
integrable on $(a, \infty)$. -/
theorem integrableOn_inv_pow_Ioi {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ (x ^ (m + 1))⁻¹) (Ioi a) := by
  have hm_lt : (-(m + 1 : ℝ)) < -1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine (integrableOn_Ioi_rpow_of_lt hm_lt ha).congr_fun ?_ measurableSet_Ioi
  intro x hx
  have hx_pos : 0 < x := lt_trans ha hx
  symm
  calc
    (x ^ (m + 1))⁻¹ = (x ^ ((m + 1 : ℕ) : ℝ))⁻¹ := by rw [rpow_natCast]
    _ = x ^ (-((m + 1 : ℕ) : ℝ)) := (rpow_neg hx_pos.le ((m + 1 : ℕ) : ℝ)).symm
    _ = x ^ (-(m + 1 : ℝ)) := by push_cast; rfl

/-- Exact evaluation $\int_a^\infty (x^{m+1})^{-1}\,\mathrm{d}x = (m a^m)^{-1}$ for $m \ge 1$
and $a > 0$. -/
theorem integral_inv_pow_Ioi {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi a, (x ^ (m + 1))⁻¹ = ((m : ℝ) * a ^ m)⁻¹ := by
  have hm_lt : (-(m + 1 : ℝ)) < -1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr : ∫ x in Ioi a, (x ^ (m + 1))⁻¹ = ∫ x in Ioi a, x ^ (-(m + 1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_trans ha hx
    calc
      (x ^ (m + 1))⁻¹ = (x ^ ((m + 1 : ℕ) : ℝ))⁻¹ := by rw [rpow_natCast]
      _ = x ^ (-((m + 1 : ℕ) : ℝ)) := (rpow_neg hx_pos.le ((m + 1 : ℕ) : ℝ)).symm
      _ = x ^ (-(m + 1 : ℝ)) := by push_cast; rfl
  rw [hcongr, integral_Ioi_rpow_of_lt hm_lt ha]
  have hneg : -(m + 1 : ℝ) + 1 = -(m : ℝ) := by ring
  rw [hneg, rpow_neg ha.le, rpow_natCast]
  field_simp [hm_ne, pow_ne_zero m ha.ne']

private lemma integrableOn_periodicBernoulli_div_pow_Ioi_of_bound (k m : ℕ) (hm : 1 ≤ m)
    {a C : ℝ} (ha : 0 < a) (hC : ∀ x : ℝ, |Asymptotics.periodicBernoulli k x| ≤ C) :
    IntegrableOn (fun x : ℝ ↦ Asymptotics.periodicBernoulli k x / x ^ (m + 1)) (Ioi a) := by
  have hm_meas : Measurable (fun x : ℝ ↦ Asymptotics.periodicBernoulli k x / x ^ (m + 1)) :=
    (Asymptotics.measurable_periodicBernoulli k).div (measurable_id.pow_const (m + 1))
  refine ((integrableOn_inv_pow_Ioi hm ha).const_mul C).mono' hm_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := lt_trans ha hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx_pos (m + 1)), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hC x) (by positivity)

private lemma abs_integral_periodicBernoulli_div_pow_Ioi_le_of_bound (k m : ℕ) (hm : 1 ≤ m)
    {a C : ℝ} (ha : 0 < a) (hC : ∀ x : ℝ, |Asymptotics.periodicBernoulli k x| ≤ C) :
    |∫ x in Ioi a, Asymptotics.periodicBernoulli k x / x ^ (m + 1)| ≤ C / ((m : ℝ) * a ^ m) := by
  have hint_maj : IntegrableOn (fun x : ℝ ↦ C * (x ^ (m + 1))⁻¹) (Ioi a) :=
    (integrableOn_inv_pow_Ioi hm ha).const_mul C
  have hle : ‖∫ x in Ioi a, Asymptotics.periodicBernoulli k x / x ^ (m + 1)‖ ≤
      ∫ x in Ioi a, C * (x ^ (m + 1))⁻¹ := by
    refine norm_integral_le_of_norm_le hint_maj ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans ha hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx_pos (m + 1)), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hC x) (by positivity)
  rw [Real.norm_eq_abs, MeasureTheory.integral_const_mul, integral_inv_pow_Ioi hm ha,
    ← div_eq_mul_inv] at hle
  exact hle

/-- For every $m \ge 1$ and $a > 0$, the periodic Bernoulli kernel quotient
$x \mapsto \tilde{B}_m(x) / x^{m+1}$ is Lebesgue integrable on $(a, \infty)$. -/
theorem integrableOn_periodicBernoulli_div_pow_Ioi {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Asymptotics.periodicBernoulli m x / x ^ (m + 1)) (Ioi a) :=
  integrableOn_periodicBernoulli_div_pow_Ioi_of_bound m m hm ha
    (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound m)

/-- General improper-integral bound
$\bigl|\int_a^\infty \tilde{B}_m(x) / x^{m+1}\,\mathrm{d}x\bigr| \le B_m^* / (m a^m)$
for $m \ge 1$ and $a > 0$. -/
theorem abs_integral_periodicBernoulli_div_pow_Ioi_le {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : 0 < a) :
    |∫ x in Ioi a, Asymptotics.periodicBernoulli m x / x ^ (m + 1)| ≤
      Asymptotics.bernoulliPolyBound m / ((m : ℝ) * a ^ m) :=
  abs_integral_periodicBernoulli_div_pow_Ioi_le_of_bound m m hm ha
    (Asymptotics.abs_periodicBernoulli_le_bernoulliPolyBound m)

/-- Sharp first-order improper-integral bound
$\bigl|\int_a^\infty \tilde{B}_1(x) / x^2\,\mathrm{d}x\bigr| \le \frac{1}{2a}$ for $a > 0$. -/
theorem abs_integral_periodicBernoulli_one_div_sq_Ioi_le {a : ℝ} (ha : 0 < a) :
    |∫ x in Ioi a, Asymptotics.periodicBernoulli 1 x / x ^ 2| ≤ 1 / (2 * a) := by
  have h := abs_integral_periodicBernoulli_div_pow_Ioi_le_of_bound 1 1 le_rfl ha
    Asymptotics.abs_periodicBernoulli_one_le
  refine h.trans_eq ?_
  norm_num
  ring

/-- Sharp second-order improper-integral bound
$\bigl|\int_a^\infty \tilde{B}_2(x) / x^3\,\mathrm{d}x\bigr| \le \frac{1}{12 a^2}$
for $a > 0$. -/
theorem abs_integral_periodicBernoulli_two_div_cube_Ioi_le {a : ℝ} (ha : 0 < a) :
    |∫ x in Ioi a, Asymptotics.periodicBernoulli 2 x / x ^ 3| ≤ 1 / (12 * a ^ 2) := by
  have h := abs_integral_periodicBernoulli_div_pow_Ioi_le_of_bound 2 2 (by decide) ha
    Asymptotics.abs_periodicBernoulli_two_le
  refine h.trans_eq ?_
  norm_num
  ring

/-- **Exact all-orders Euler–Maclaurin integral remainder identity** for harmonic numbers:
for every $m \ge 1$ and $N \ge 1$,
$H_N - \log N - \sum_{r=0}^m c_r N^{-r} =
\int_N^\infty \frac{\tilde{B}_m(x)}{x^{m+1}}\,\mathrm{d}x$. -/
theorem harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_eq_integral {m N : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) :
    ((harmonic N : ℝ) - log N -
        ∑ r ∈ Finset.range (m + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹) =
      ∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli m x / x ^ (m + 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hint : IntegrableOn
      (fun x : ℝ ↦ Asymptotics.periodicBernoulli m x / x ^ (m + 1)) (Ioi (N : ℝ)) :=
    integrableOn_periodicBernoulli_div_pow_Ioi hm hN_pos
  have hint_lim : Tendsto
      (fun K : ℕ ↦ ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli m x / x ^ (m + 1))
      atTop (𝓝 (∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli m x / x ^ (m + 1))) :=
    (intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id).comp
      tendsto_natCast_atTop_atTop
  have hsum_lim : Tendsto
      (fun K : ℕ ↦ ∑ r ∈ Finset.range (m + 1), harmonicBernoulliCoeff r * ((K : ℝ) ^ r)⁻¹)
      atTop (𝓝 eulerMascheroniConstant) := by
    have hsplit : ∀ K : ℕ,
        (∑ r ∈ Finset.range (m + 1), harmonicBernoulliCoeff r * ((K : ℝ) ^ r)⁻¹) =
          eulerMascheroniConstant +
            ∑ r ∈ Finset.Icc 1 m, harmonicBernoulliCoeff r * ((K : ℝ) ^ r)⁻¹ := by
      intro K
      have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp), pow_zero, inv_one, mul_one,
        harmonicBernoulliCoeff_zero]
    simp_rw [hsplit]
    have htail : Tendsto
        (fun K : ℕ ↦ ∑ r ∈ Finset.Icc 1 m, harmonicBernoulliCoeff r * ((K : ℝ) ^ r)⁻¹)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 1 m)
        (f := fun r (K : ℕ) ↦ harmonicBernoulliCoeff r * ((K : ℝ) ^ r)⁻¹)
        (a := fun _ ↦ (0 : ℝ)) fun r hr ↦ by
          have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
          have hpow : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ r) atTop atTop :=
            (tendsto_pow_atTop hr0).comp tendsto_natCast_atTop_atTop
          simpa only [Function.comp_def, mul_zero] using
            (tendsto_inv_atTop_zero.comp hpow).const_mul (harmonicBernoulliCoeff r)
    simpa only [add_zero] using tendsto_const_nhds.add htail
  have hlim_rhs : Tendsto
      (fun K : ℕ ↦ ((harmonic K : ℝ) - log K -
        ∑ r ∈ Finset.range (m + 1), harmonicBernoulliCoeff r * ((K : ℝ) ^ r)⁻¹) +
        ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli m x / x ^ (m + 1))
      atTop (𝓝 (∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli m x / x ^ (m + 1))) := by
    have h0 : Tendsto
        (fun K : ℕ ↦ (harmonic K : ℝ) - log K -
          ∑ r ∈ Finset.range (m + 1), harmonicBernoulliCoeff r * ((K : ℝ) ^ r)⁻¹)
        atTop (𝓝 0) := by
      simpa only [sub_self] using tendsto_harmonic_sub_log.sub hsum_lim
    simpa only [zero_add] using h0.add hint_lim
  refine tendsto_nhds_unique tendsto_const_nhds (hlim_rhs.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with K hNK
  exact (harmonic_sub_log_sub_sum_eq_finite_diff_add_integral hm hN hNK).symm

/-! ### 3. Explicit Uniform Remainder Bounds and All-Orders Poincaré Expansion -/

/-- Order-$m$ ($m \ge 1$) explicit uniform remainder bound for harmonic numbers: for every
$N \ge 1$, $\bigl|H_N - \log N - \sum_{r=0}^m c_r N^{-r}\bigr| \le \frac{B_m^*}{m N^m}$. -/
theorem abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_le_of_one_le {m N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) :
    |(harmonic N : ℝ) - log N -
        ∑ r ∈ Finset.range (m + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹| ≤
      Asymptotics.bernoulliPolyBound m / ((m : ℝ) * (N : ℝ) ^ m) := by
  rw [harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_eq_integral hm hN]
  exact abs_integral_periodicBernoulli_div_pow_Ioi_le hm (Nat.cast_pos.mpr (by omega))

/-- All-orders explicit uniform remainder bound for harmonic numbers: for every $M \in \mathbb{N}$
and $N \ge 1$,
$\bigl|H_N - \log N - \sum_{r=0}^M c_r N^{-r}\bigr| \le
\bigl(|c_{M+1}| + \frac{B_{M+1}^*}{M + 1}\bigr) / N^{M+1}$. -/
theorem abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_le (M : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    |(harmonic N : ℝ) - log N -
        ∑ r ∈ Finset.range (M + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹| ≤
      (|harmonicBernoulliCoeff (M + 1)| +
        Asymptotics.bernoulliPolyBound (M + 1) / ((M : ℝ) + 1)) / (N : ℝ) ^ (M + 1) := by
  have hm : 1 ≤ M + 1 := Nat.succ_pos M
  have hbd := abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_le_of_one_le hm hN
  have hsplit :
      (harmonic N : ℝ) - log N -
          ∑ r ∈ Finset.range (M + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹ =
        ((harmonic N : ℝ) - log N -
          ∑ r ∈ Finset.range (M + 1 + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹) +
          harmonicBernoulliCoeff (M + 1) * ((N : ℝ) ^ (M + 1))⁻¹ := by
    rw [Finset.sum_range_succ _ (M + 1)]
    ring
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (M + 1) := pow_pos hN_pos (M + 1)
  have hterm : |harmonicBernoulliCoeff (M + 1) * ((N : ℝ) ^ (M + 1))⁻¹| =
      |harmonicBernoulliCoeff (M + 1)| / (N : ℝ) ^ (M + 1) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpow_pos), div_eq_mul_inv]
  have hbd' :
      |(harmonic N : ℝ) - log N -
          ∑ r ∈ Finset.range (M + 1 + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹| ≤
        (Asymptotics.bernoulliPolyBound (M + 1) / ((M : ℝ) + 1)) / (N : ℝ) ^ (M + 1) := by
    refine hbd.trans_eq ?_
    push_cast
    rw [div_div]
  rw [hsplit]
  calc
    |((harmonic N : ℝ) - log N -
        ∑ r ∈ Finset.range (M + 1 + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹) +
        harmonicBernoulliCoeff (M + 1) * ((N : ℝ) ^ (M + 1))⁻¹|
      ≤ |(harmonic N : ℝ) - log N -
            ∑ r ∈ Finset.range (M + 1 + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹| +
          |harmonicBernoulliCoeff (M + 1) * ((N : ℝ) ^ (M + 1))⁻¹| := abs_add_le _ _
    _ ≤ (Asymptotics.bernoulliPolyBound (M + 1) / ((M : ℝ) + 1)) / (N : ℝ) ^ (M + 1) +
          |harmonicBernoulliCoeff (M + 1)| / (N : ℝ) ^ (M + 1) := by linarith [hterm]
    _ = (|harmonicBernoulliCoeff (M + 1)| +
          Asymptotics.bernoulliPolyBound (M + 1) / ((M : ℝ) + 1)) /
            (N : ℝ) ^ (M + 1) := by ring

/-- Even-order sharpened uniform remainder bound: for every $q \ge 1$ and $N \ge 1$, because
$c_{2q+1} = 0$, the error of the $2q$-th partial sum is $O(N^{-(2q+2)})$ with an explicit uniform
constant. -/
theorem abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_even_le {q N : ℕ} (hq : 1 ≤ q)
    (hN : 1 ≤ N) :
    |(harmonic N : ℝ) - log N -
        ∑ r ∈ Finset.range (2 * q + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹| ≤
      (|harmonicBernoulliCoeff (2 * q + 2)| +
        Asymptotics.bernoulliPolyBound (2 * q + 2) / (2 * (q : ℝ) + 2)) /
          (N : ℝ) ^ (2 * q + 2) := by
  rw [← sum_range_harmonicBernoulliCoeff_two_mul_add_one hq (N : ℝ)]
  have h := abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_le (2 * q + 1) hN
  refine h.trans_eq ?_
  push_cast
  ring_nf

/-- Sharp explicit first-order uniform remainder bound for harmonic numbers: for every $N \ge 1$,
$\bigl|H_N - \log N - \gamma - \frac{1}{2N}\bigr| \le \frac{1}{6 N^2}$. -/
theorem abs_harmonic_sub_log_sub_eulerMascheroni_sub_half_div_le {N : ℕ} (hN : 1 ≤ N) :
    |(harmonic N : ℝ) - log N - eulerMascheroniConstant - 1 / (2 * (N : ℝ))| ≤
      1 / (6 * (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hid := harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_eq_integral (m := 2) (by decide) hN
  have hsum2 :
      (∑ r ∈ Finset.range (2 + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹) =
        eulerMascheroniConstant + 1 / (2 * (N : ℝ)) - 1 / (12 * (N : ℝ) ^ 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [pow_zero, inv_one, mul_one, harmonicBernoulliCoeff_zero, pow_one,
      harmonicBernoulliCoeff_one, harmonicBernoulliCoeff_two]
    ring
  rw [hsum2] at hid
  have hdiff :
      (harmonic N : ℝ) - log N - eulerMascheroniConstant - 1 / (2 * (N : ℝ)) =
        (∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 3) -
          1 / (12 * (N : ℝ) ^ 2) := by
    linarith
  rw [hdiff]
  have hbd := abs_integral_periodicBernoulli_two_div_cube_Ioi_le hN_pos
  have hpos : 0 ≤ 1 / (12 * (N : ℝ) ^ 2) := by positivity
  calc
    |(∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 3) - 1 / (12 * (N : ℝ) ^ 2)|
      ≤ |∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 3| +
          |1 / (12 * (N : ℝ) ^ 2)| := abs_sub _ _
    _ ≤ 1 / (12 * (N : ℝ) ^ 2) + 1 / (12 * (N : ℝ) ^ 2) := by
          rw [abs_of_nonneg hpos]; linarith
    _ = 1 / (6 * (N : ℝ) ^ 2) := by ring

/-- **All-orders Poincaré asymptotic expansion** of the harmonic numbers: for every
$M \in \mathbb{N}$, $H_N - \log N - \sum_{r=0}^M c_r N^{-r} = O(N^{-(M+1)})$ as $N \to \infty$. -/
theorem isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff (M : ℕ) :
    (fun N : ℕ ↦ (harmonic N : ℝ) - log N -
        ∑ r ∈ Finset.range (M + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹)
      =O[atTop] (fun N : ℕ ↦ ((N : ℝ) ^ (M + 1))⁻¹) := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨|harmonicBernoulliCoeff (M + 1)| +
      Asymptotics.bernoulliPolyBound (M + 1) / ((M : ℝ) + 1), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hnorm : ‖((N : ℝ) ^ (M + 1))⁻¹‖ = ((N : ℝ) ^ (M + 1))⁻¹ :=
    Real.norm_of_nonneg (by positivity)
  rw [hnorm, Real.norm_eq_abs, ← div_eq_mul_inv]
  exact abs_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_le M hN

/-- Little-$o$ form of the all-orders harmonic asymptotic expansion: for every $M \in \mathbb{N}$,
$H_N - \log N - \sum_{r=0}^M c_r N^{-r} = o(N^{-M})$ as $N \to \infty$. -/
theorem isLittleO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff (M : ℕ) :
    (fun N : ℕ ↦ (harmonic N : ℝ) - log N -
        ∑ r ∈ Finset.range (M + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹)
      =o[atTop] (fun N : ℕ ↦ ((N : ℝ) ^ M)⁻¹) := by
  have hpow : (fun N : ℕ ↦ ((N : ℝ) ^ (M + 1))⁻¹) =o[atTop]
      (fun N : ℕ ↦ ((N : ℝ) ^ M)⁻¹) := by
    rw [Asymptotics.isLittleO_iff_tendsto' ?_]
    · have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [pow_succ, mul_inv, div_eq_mul_inv, inv_inv]
      field_simp [hN0]
    · filter_upwards [eventually_ge_atTop 1] with N hN h0
      exact absurd h0 (inv_ne_zero (pow_ne_zero M (Nat.cast_ne_zero.mpr (by omega))))
  exact (isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff M).trans_isLittleO hpow

/-- Even-order sharpened Poincaré asymptotic expansion: for every $q \ge 1$,
$H_N - \log N - \sum_{r=0}^{2q} c_r N^{-r} = O(N^{-(2q+2)})$ as $N \to \infty$. -/
theorem isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_even {q : ℕ} (hq : 1 ≤ q) :
    (fun N : ℕ ↦ (harmonic N : ℝ) - log N -
        ∑ r ∈ Finset.range (2 * q + 1), harmonicBernoulliCoeff r * ((N : ℝ) ^ r)⁻¹)
      =O[atTop] (fun N : ℕ ↦ ((N : ℝ) ^ (2 * q + 2))⁻¹) := by
  refine (isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff (2 * q + 1)).congr' ?_
    EventuallyEq.rfl
  filter_upwards with N
  rw [sum_range_harmonicBernoulliCoeff_two_mul_add_one hq]

/-- First-order harmonic asymptotic expansion ($M = 1$):
$H_N - \log N - \gamma - \frac{1}{2N} = O(N^{-2})$ as $N \to \infty$. -/
theorem isBigO_harmonic_sub_log_sub_eulerMascheroni_sub_half_div :
    (fun N : ℕ ↦ (harmonic N : ℝ) - log N - eulerMascheroniConstant - 1 / (2 * (N : ℝ)))
      =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) := by
  refine (isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff 1).congr ?_ ?_
  · intro N
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [pow_zero, inv_one, mul_one, harmonicBernoulliCoeff_zero, pow_one,
      harmonicBernoulliCoeff_one]
    ring
  · intro N
    rw [one_div]

/-- Second-order harmonic asymptotic expansion ($M = 2$, exploiting $c_3 = 0$):
$H_N - \log N - \gamma - \frac{1}{2N} + \frac{1}{12 N^2} = O(N^{-4})$ as $N \to \infty$. -/
theorem isBigO_harmonic_sub_log_order_two :
    (fun N : ℕ ↦ (harmonic N : ℝ) - log N - eulerMascheroniConstant - 1 / (2 * (N : ℝ)) +
        1 / (12 * (N : ℝ) ^ 2))
      =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 4) := by
  refine (isBigO_harmonic_sub_log_sub_sum_harmonicBernoulliCoeff_even (q := 1) le_rfl).congr
    ?_ ?_
  · intro N
    rw [show 2 * 1 + 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [pow_zero, inv_one, mul_one, harmonicBernoulliCoeff_zero, pow_one,
      harmonicBernoulliCoeff_one, harmonicBernoulliCoeff_two]
    ring
  · intro N
    rw [one_div]

/-! ### 4. Second-Order Euler–Maclaurin Expansion of Quadratic Harmonic Numbers -/

private lemma hasDerivAt_inv_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (y ^ 2)⁻¹) (-2 * (x ^ 3)⁻¹) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id x).pow 2
  refine (hpow.inv (pow_ne_zero 2 hx)).congr_deriv ?_
  field_simp [hx]

private lemma hasDerivAt_neg_two_inv_cube {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ -2 * (y ^ 3)⁻¹) (6 * (x ^ 4)⁻¹) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id x).pow 3
  refine ((hpow.inv (pow_ne_zero 3 hx)).const_mul (-2 : ℝ)).congr_deriv ?_
  field_simp [hx]
  ring

private lemma integral_inv_sq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, (x ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    intro hmem
    rcases mem_uIcc.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (uIcc a b) :=
    (continuousOn_id.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (fun h ↦ h0 (h ▸ hx))
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ ↦ -y⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    refine (((hasDerivAt_id x).inv hx0).fun_neg).congr_deriv ?_
    dsimp
    field_simp [hx0]
  rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  ring

private lemma sum_Ioc_intCast_inv_sq_eq_sub {N K : ℕ} (hNK : N ≤ K) :
    ∑ n ∈ Finset.Ioc (N : ℤ) (K : ℤ), ((n : ℝ) ^ 2)⁻¹ =
      (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2 := by
  have h1 : (∑ n ∈ Finset.Ioc (N : ℤ) (K : ℤ), ((n : ℝ) ^ 2)⁻¹) =
      ∑ n ∈ Finset.Ioc (N : ℤ) (K : ℤ), (1 / (n.toNat : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : 0 ≤ n := le_trans (Nat.cast_nonneg N) (Finset.mem_Ioc.mp hn).1.le
    rw [one_div, ← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  rw [h1, sum_Ioc_intCast_eq_sub_Icc (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) hNK]

private lemma tendsto_one_div_mul_pow_nat_zero {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun K : ℕ ↦ 1 / (c * (K : ℝ) ^ k)) atTop (𝓝 0) := by
  have hk0 : k ≠ 0 := by omega
  have hpow : Tendsto (fun K : ℕ ↦ c * (K : ℝ) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop hc ((tendsto_pow_atTop hk0).comp tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hpow

/-- Convergence of the quadratic harmonic partial sums $\sum_{k=1}^K k^{-2}$ to $\pi^2 / 6$
as $K \to \infty$ (via `hasSum_zeta_two`). -/
theorem tendsto_sum_Icc_one_div_sq :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (Real.pi ^ 2 / 6)) :=
    hasSum_zeta_two.tendsto_sum_nat
  refine ((tendsto_add_atTop_iff_nat 1).mpr hsum).congr fun K ↦ ?_
  have hset : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp

/-- **First-order Euler–Maclaurin integral identity for quadratic harmonic numbers**:
for every $N \ge 1$,
$\sum_{k=1}^N k^{-2} - \frac{\pi^2}{6} + \frac{1}{N} - \frac{1}{2 N^2} =
2 \int_N^\infty \frac{\tilde{B}_1(x)}{x^3}\,\mathrm{d}x$. -/
theorem sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
        1 / (2 * (N : ℝ) ^ 2) =
      2 * ∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 1 x / x ^ 3 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hint : IntegrableOn (fun x : ℝ ↦ Asymptotics.periodicBernoulli 1 x / x ^ 3)
      (Ioi (N : ℝ)) :=
    integrableOn_periodicBernoulli_div_pow_Ioi_of_bound 1 2 (by decide) hN_pos
      Asymptotics.abs_periodicBernoulli_one_le
  have hint_lim : Tendsto
      (fun K : ℕ ↦ 2 * ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli 1 x / x ^ 3)
      atTop (𝓝 (2 * ∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 1 x / x ^ 3)) :=
    ((intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id).comp
      tendsto_natCast_atTop_atTop).const_mul 2
  have hK_tail : Tendsto
      (fun K : ℕ ↦ (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) + 1 / (K : ℝ) -
        1 / (2 * (K : ℝ) ^ 2))
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have hinv1 : Tendsto (fun K : ℕ ↦ 1 / (K : ℝ)) atTop (𝓝 0) := by
      simpa only [one_mul, pow_one] using tendsto_one_div_mul_pow_nat_zero zero_lt_one le_rfl
    have hinv2 := tendsto_one_div_mul_pow_nat_zero zero_lt_two (by decide : 1 ≤ 2)
    simpa only [add_zero, sub_zero] using (tendsto_sum_Icc_one_div_sq.add hinv1).sub hinv2
  have hrhs_lim : Tendsto
      (fun K : ℕ ↦
        ((∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) + 1 / (K : ℝ) - 1 / (2 * (K : ℝ) ^ 2) -
          Real.pi ^ 2 / 6) +
          2 * ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli 1 x / x ^ 3)
      atTop (𝓝 (2 * ∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 1 x / x ^ 3)) := by
    have hlim0 := (hK_tail.sub_const (Real.pi ^ 2 / 6)).add hint_lim
    rwa [sub_self, zero_add] at hlim0
  refine tendsto_nhds_unique tendsto_const_nhds (hrhs_lim.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with K hNK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hcont_d : ContinuousOn (fun x : ℝ ↦ -2 * (x ^ 3)⁻¹) (Icc (N : ℝ) (K : ℝ)) :=
    continuousOn_const.mul ((continuousOn_id.pow 3).inv₀ fun x hx ↦
      pow_ne_zero 3 (lt_of_lt_of_le hN_pos hx.1).ne')
  have hem := Asymptotics.trapezoidal_euler_maclaurin_first_order_derivChain
    (f := fun x : ℝ ↦ (x ^ 2)⁻¹) (f' := fun x : ℝ ↦ -2 * (x ^ 3)⁻¹)
    (a := (N : ℤ)) (b := (K : ℤ)) (by exact_mod_cast hNK)
    (fun x hx ↦ hasDerivAt_inv_sq (lt_of_lt_of_le hN_pos (by simpa using hx.1)).ne')
    (by simpa using hcont_d)
  simp only [Int.cast_natCast] at hem
  rw [sum_Ioc_intCast_inv_sq_eq_sub hNK, integral_inv_sq_of_pos hN_pos hK_pos] at hem
  have hint_rew :
      (∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli 1 x * (-2 * (x ^ 3)⁻¹)) =
        -(2 * ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli 1 x / x ^ 3) := by
    have hmul : (fun x : ℝ ↦ Asymptotics.periodicBernoulli 1 x * (-2 * (x ^ 3)⁻¹)) =
        fun x : ℝ ↦ (-2) * (Asymptotics.periodicBernoulli 1 x / x ^ 3) := by
      ext x; rw [div_eq_mul_inv]; ring
    rw [hmul, intervalIntegral.integral_const_mul]
    ring
  rw [hint_rew] at hem
  simp only [one_div] at hem ⊢
  linear_combination hem

/-- **Second-order Euler–Maclaurin integral identity for quadratic harmonic numbers**:
for every $N \ge 1$,
$\sum_{k=1}^N k^{-2} - \frac{\pi^2}{6} + \frac{1}{N} - \frac{1}{2 N^2} + \frac{1}{6 N^3} =
3 \int_N^\infty \frac{\tilde{B}_2(x)}{x^4}\,\mathrm{d}x$. -/
theorem sum_Icc_one_div_sq_sub_pi_sq_div_six_order_two {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
        1 / (2 * (N : ℝ) ^ 2) + 1 / (6 * (N : ℝ) ^ 3) =
      3 * ∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 4 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hint : IntegrableOn (fun x : ℝ ↦ Asymptotics.periodicBernoulli 2 x / x ^ 4)
      (Ioi (N : ℝ)) :=
    integrableOn_periodicBernoulli_div_pow_Ioi_of_bound 2 3 (by decide) hN_pos
      Asymptotics.abs_periodicBernoulli_two_le
  have hint_lim : Tendsto
      (fun K : ℕ ↦ 3 * ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 4)
      atTop (𝓝 (3 * ∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 4)) :=
    ((intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id).comp
      tendsto_natCast_atTop_atTop).const_mul 3
  have hK_tail : Tendsto
      (fun K : ℕ ↦ (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) + 1 / (K : ℝ) -
        1 / (2 * (K : ℝ) ^ 2) + 1 / (6 * (K : ℝ) ^ 3))
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have hinv1 : Tendsto (fun K : ℕ ↦ 1 / (K : ℝ)) atTop (𝓝 0) := by
      simpa only [one_mul, pow_one] using tendsto_one_div_mul_pow_nat_zero zero_lt_one le_rfl
    have hinv2 := tendsto_one_div_mul_pow_nat_zero zero_lt_two (by decide : 1 ≤ 2)
    have hinv3 := tendsto_one_div_mul_pow_nat_zero (by norm_num : (0 : ℝ) < 6) (by decide : 1 ≤ 3)
    simpa only [add_zero, sub_zero] using
      ((tendsto_sum_Icc_one_div_sq.add hinv1).sub hinv2).add hinv3
  have hrhs_lim : Tendsto
      (fun K : ℕ ↦
        ((∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ) ^ 2) + 1 / (K : ℝ) - 1 / (2 * (K : ℝ) ^ 2) +
          1 / (6 * (K : ℝ) ^ 3) - Real.pi ^ 2 / 6) +
          3 * ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 4)
      atTop (𝓝 (3 * ∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 4)) := by
    have hlim0 := (hK_tail.sub_const (Real.pi ^ 2 / 6)).add hint_lim
    rwa [sub_self, zero_add] at hlim0
  refine tendsto_nhds_unique tendsto_const_nhds (hrhs_lim.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with K hNK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hcont_dd : ContinuousOn (fun x : ℝ ↦ 6 * (x ^ 4)⁻¹) (Icc (N : ℝ) (K : ℝ)) :=
    continuousOn_const.mul ((continuousOn_id.pow 4).inv₀ fun x hx ↦
      pow_ne_zero 4 (lt_of_lt_of_le hN_pos hx.1).ne')
  have hem := Asymptotics.trapezoidal_euler_maclaurin_second_order_derivChain
    (f := fun x : ℝ ↦ (x ^ 2)⁻¹) (f' := fun x : ℝ ↦ -2 * (x ^ 3)⁻¹)
    (f'' := fun x : ℝ ↦ 6 * (x ^ 4)⁻¹)
    (a := (N : ℤ)) (b := (K : ℤ)) (by exact_mod_cast hNK)
    (fun x hx ↦ hasDerivAt_inv_sq (lt_of_lt_of_le hN_pos (by simpa using hx.1)).ne')
    (fun x hx ↦ hasDerivAt_neg_two_inv_cube (lt_of_lt_of_le hN_pos (by simpa using hx.1)).ne')
    (by simpa using hcont_dd)
  simp only [Int.cast_natCast] at hem
  rw [sum_Ioc_intCast_inv_sq_eq_sub hNK, integral_inv_sq_of_pos hN_pos hK_pos] at hem
  have hint_rew :
      (1 / 2 : ℝ) * ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli 2 x * (6 * (x ^ 4)⁻¹) =
        3 * ∫ x in (N : ℝ)..(K : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 4 := by
    have hmul : (fun x : ℝ ↦ Asymptotics.periodicBernoulli 2 x * (6 * (x ^ 4)⁻¹)) =
        fun x : ℝ ↦ 6 * (Asymptotics.periodicBernoulli 2 x / x ^ 4) := by
      ext x; rw [div_eq_mul_inv]; ring
    rw [hmul, intervalIntegral.integral_const_mul]
    ring
  rw [hint_rew] at hem
  simp only [one_div] at hem ⊢
  linear_combination hem

/-- Uniform $O(N^{-2})$ remainder bound for quadratic harmonic numbers: for every $N \ge 1$,
$\bigl|\sum_{k=1}^N k^{-2} - \frac{\pi^2}{6} + \frac{1}{N}\bigr| \le \frac{1}{N^2}$. -/
theorem abs_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ)| ≤
      1 / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hid := sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one hN
  have hle := abs_integral_periodicBernoulli_div_pow_Ioi_le_of_bound 1 2 (by decide) hN_pos
    Asymptotics.abs_periodicBernoulli_one_le
  have hrem_bd :
      |(∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
          1 / (2 * (N : ℝ) ^ 2)| ≤
        1 / (2 * (N : ℝ) ^ 2) := by
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 1 x / x ^ 3|
        ≤ 2 * ((1 / 2 : ℝ) / (((2 : ℕ) : ℝ) * (N : ℝ) ^ 2)) := by linarith
      _ = 1 / (2 * (N : ℝ) ^ 2) := by norm_num; ring
  have hsplit :
      (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) =
        ((∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
          1 / (2 * (N : ℝ) ^ 2)) + 1 / (2 * (N : ℝ) ^ 2) := by
    ring
  rw [hsplit]
  have hpos2 : 0 ≤ 1 / (2 * (N : ℝ) ^ 2) := by positivity
  calc
    |((∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
          1 / (2 * (N : ℝ) ^ 2)) + 1 / (2 * (N : ℝ) ^ 2)|
      ≤ |(∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
            1 / (2 * (N : ℝ) ^ 2)| + |1 / (2 * (N : ℝ) ^ 2)| := abs_add_le _ _
    _ ≤ 1 / (2 * (N : ℝ) ^ 2) + 1 / (2 * (N : ℝ) ^ 2) := by
          rw [abs_of_nonneg hpos2]; linarith
    _ = 1 / (N : ℝ) ^ 2 := by ring

/-- Uniform $O(N^{-3})$ remainder bound for second-order quadratic harmonic asymptotics: for every
$N \ge 1$,
$\bigl|\sum_{k=1}^N k^{-2} - \frac{\pi^2}{6} + \frac{1}{N} - \frac{1}{2 N^2}\bigr| \le
\frac{1}{3 N^3}$. -/
theorem abs_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
        1 / (2 * (N : ℝ) ^ 2)| ≤
      1 / (3 * (N : ℝ) ^ 3) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hid := sum_Icc_one_div_sq_sub_pi_sq_div_six_order_two hN
  have hle := abs_integral_periodicBernoulli_div_pow_Ioi_le_of_bound 2 3 (by decide) hN_pos
    Asymptotics.abs_periodicBernoulli_two_le
  have hrem_bd :
      |(∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
          1 / (2 * (N : ℝ) ^ 2) + 1 / (6 * (N : ℝ) ^ 3)| ≤
        1 / (6 * (N : ℝ) ^ 3) := by
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc
      3 * |∫ x in Ioi (N : ℝ), Asymptotics.periodicBernoulli 2 x / x ^ 4|
        ≤ 3 * ((1 / 6 : ℝ) / (((3 : ℕ) : ℝ) * (N : ℝ) ^ 3)) := by linarith
      _ = 1 / (6 * (N : ℝ) ^ 3) := by norm_num; ring
  have hsplit :
      (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
          1 / (2 * (N : ℝ) ^ 2) =
        ((∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
          1 / (2 * (N : ℝ) ^ 2) + 1 / (6 * (N : ℝ) ^ 3)) - 1 / (6 * (N : ℝ) ^ 3) := by
    ring
  rw [hsplit]
  have hpos3 : 0 ≤ 1 / (6 * (N : ℝ) ^ 3) := by positivity
  calc
    |((∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
          1 / (2 * (N : ℝ) ^ 2) + 1 / (6 * (N : ℝ) ^ 3)) - 1 / (6 * (N : ℝ) ^ 3)|
      ≤ |(∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
            1 / (2 * (N : ℝ) ^ 2) + 1 / (6 * (N : ℝ) ^ 3)| + |1 / (6 * (N : ℝ) ^ 3)| :=
          abs_sub _ _
    _ ≤ 1 / (6 * (N : ℝ) ^ 3) + 1 / (6 * (N : ℝ) ^ 3) := by
          rw [abs_of_nonneg hpos3]; linarith
    _ = 1 / (3 * (N : ℝ) ^ 3) := by ring

/-- First-order Euler–Maclaurin asymptotic expansion of quadratic harmonic numbers:
$\sum_{k=1}^N k^{-2} - \frac{\pi^2}{6} + \frac{1}{N} = O(N^{-2})$ as $N \to \infty$. -/
theorem isBigO_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv :
    (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ))
      =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hnorm : ‖1 / (N : ℝ) ^ 2‖ = 1 / (N : ℝ) ^ 2 := Real.norm_of_nonneg (by positivity)
  rw [one_mul, hnorm, Real.norm_eq_abs]
  exact abs_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv_le hN

/-- Second-order Euler–Maclaurin asymptotic expansion of quadratic harmonic numbers:
$\sum_{k=1}^N k^{-2} - \frac{\pi^2}{6} + \frac{1}{N} - \frac{1}{2 N^2} = O(N^{-3})$
as $N \to \infty$. -/
theorem isBigO_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one :
    (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
        1 / (2 * (N : ℝ) ^ 2))
      =O[atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 / 3, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hnorm : ‖1 / (N : ℝ) ^ 3‖ = 1 / (N : ℝ) ^ 3 := Real.norm_of_nonneg (by positivity)
  rw [hnorm, Real.norm_eq_abs, show (1 / 3 : ℝ) * (1 / (N : ℝ) ^ 3) = 1 / (3 * (N : ℝ) ^ 3) by ring]
  exact abs_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one_le hN

/-- Little-$o$ form of the first-order quadratic harmonic asymptotic expansion:
$\sum_{k=1}^N k^{-2} - \frac{\pi^2}{6} + \frac{1}{N} = o(N^{-1})$ as $N \to \infty$. -/
theorem isLittleO_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv :
    (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ))
      =o[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  have hpow : (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) =o[atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto' ?_]
    · have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, one_div] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]
    · filter_upwards [eventually_ge_atTop 1] with N hN h0
      exact absurd h0 (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  exact isBigO_sum_Icc_one_div_sq_sub_pi_sq_div_six_add_inv.trans_isLittleO hpow

/-- Little-$o$ form of the second-order quadratic harmonic asymptotic expansion:
$\sum_{k=1}^N k^{-2} - \frac{\pi^2}{6} + \frac{1}{N} - \frac{1}{2 N^2} = o(N^{-2})$
as $N \to \infty$. -/
theorem isLittleO_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one :
    (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 2) - Real.pi ^ 2 / 6 + 1 / (N : ℝ) -
        1 / (2 * (N : ℝ) ^ 2))
      =o[atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) := by
  have hpow : (fun N : ℕ ↦ 1 / (N : ℝ) ^ 3) =o[atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) := by
    rw [Asymptotics.isLittleO_iff_tendsto' ?_]
    · have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, one_div] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]
    · filter_upwards [eventually_ge_atTop 1] with N hN h0
      exact absurd h0 (div_ne_zero one_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))))
  exact isBigO_sum_Icc_one_div_sq_sub_pi_sq_div_six_order_one.trans_isLittleO hpow

end Real
