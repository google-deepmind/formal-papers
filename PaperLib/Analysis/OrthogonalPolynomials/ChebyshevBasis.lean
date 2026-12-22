module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Chebyshev Polynomial Bases, Power-Basis Expansions, and Multivariate Tensor-Product Bases

This module extends Mathlib's `Polynomial.Chebyshev.T`,
`Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic`, and
`TauCeti.finrank_restrictTotalDegree` with reusable Chebyshev basis infrastructure in one and
several variables:

1. Explicit closed-form power-basis factorial expansion of `T_d` for `d ≥ 1`, exponential growth
   of its leading power-basis coefficient `2 ^ (d - 1)`, and the sharpness counterexample at
   `d = 0`.
2. Natural-index product-to-sum identities over rings with invertible `2` and over `ℝ`, together
   with the inverse-cosine evaluation formula on `[-1, 1]` and its outside-interval sharpness.
3. The univariate Chebyshev basis of `Polynomial.degreeLE K d` over any field `K` with `2 ≠ 0`,
   coordinate extraction, reconstruction, and concrete low-degree witnesses.
4. Bounded-degree multi-index finsets of cardinality `(d + n).choose n` and the multivariate
   tensor-product Chebyshev basis of `MvPolynomial.restrictTotalDegree σ K d`.

## Main declarations

* Explicit power-basis expansion and conditioning: `Polynomial.Chebyshev.chebyshevPowerCoeff`,
  `Polynomial.Chebyshev.chebyshevPowerCoeff_zero_eq`,
  `Polynomial.Chebyshev.tendsto_chebyshevPowerCoeff_zero_atTop`,
  `Polynomial.Chebyshev.chebyshevPowerCoeff_48_zero`,
  `Polynomial.Chebyshev.chebyshevPowerCoeff_88_zero`,
  `Polynomial.Chebyshev.T_eq_sum_chebyshevPowerCoeff`,
  `Polynomial.Chebyshev.T_eq_mul_sum_factorial`,
  `Polynomial.Chebyshev.eval_T_eq_mul_sum_factorial`,
  `Polynomial.Chebyshev.sum_chebyshevPowerCoeff_zero_ne_T_zero`,
  `Polynomial.Chebyshev.not_forall_eval_T_eq_mul_sum_factorial`.
* Natural-index product-to-sum and trigonometric evaluation: `Polynomial.Chebyshev.T_mul_T_nat`,
  `Polynomial.Chebyshev.T_mul_T_nat_real`, `Polynomial.Chebyshev.eval_T_mul_eval_T_nat_real`,
  `Polynomial.Chebyshev.eval_T_eq_cos_arccos`,
  `Polynomial.Chebyshev.eval_T_ne_cos_arccos_outside_Icc`.
* Univariate Chebyshev basis: `Polynomial.Chebyshev.degree_T_le`,
  `Polynomial.Chebyshev.T_mem_degreeLE`, `Polynomial.Chebyshev.chebyshevBasisDegreeLE`,
  `Polynomial.Chebyshev.coe_chebyshevBasisDegreeLE_apply`,
  `Polynomial.Chebyshev.chebyshevReprCoeff`,
  `Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T`,
  `Polynomial.Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T`,
  `Polynomial.Chebyshev.chebyshevReprCoeff_T`,
  `Polynomial.Chebyshev.X_sq_eq_half_T_zero_add_half_T_two`.
* Multivariate Chebyshev basis: `Polynomial.Chebyshev.boundedDegreeFinsupp`,
  `Polynomial.Chebyshev.card_boundedDegreeFinsupp`,
  `Polynomial.Chebyshev.boundedDegreeMultiIndices`,
  `Polynomial.Chebyshev.card_boundedDegreeMultiIndices`, `Polynomial.Chebyshev.mvChebyshev`,
  `Polynomial.Chebyshev.eval_mvChebyshev`, `Polynomial.Chebyshev.totalDegree_mvChebyshev_le`,
  `Polynomial.Chebyshev.mvChebyshev_mem_restrictTotalDegree`,
  `Polynomial.Chebyshev.eval_mvChebyshev_mem_Icc`,
  `Polynomial.Chebyshev.abs_eval_mvChebyshev_le_one`,
  `Polynomial.Chebyshev.mvChebyshevBasisRestrictTotalDegree`,
  `Polynomial.Chebyshev.coe_mvChebyshevBasisRestrictTotalDegree_apply`,
  `Polynomial.Chebyshev.mvChebyshevReprCoeff`, `Polynomial.Chebyshev.mvPoly_eq_sum_mvChebyshev`,
  `Polynomial.Chebyshev.mvPoly_fin_eq_sum_mvChebyshev`.
-/

@[expose] public section

namespace Polynomial.Chebyshev

open scoped Polynomial

/-! ### Section 1: Explicit Chebyshev Power-Basis Factorial Expansion & Conditioning -/

section PowerBasisExpansion

/-- Explicit coefficient of `X ^ (d - 2 * i)` in the power-basis expansion of the `d`-th
Chebyshev polynomial of the first kind `T ℝ d` for `d ≥ 1` and `0 ≤ i ≤ d / 2`:
`(d / 2) * (-1) ^ i * ((d - i - 1)! / (i! * (d - 2 * i)!)) * 2 ^ (d - 2 * i)`. -/
noncomputable def chebyshevPowerCoeff (d i : ℕ) : ℝ :=
  (d : ℝ) / 2 * (-1 : ℝ) ^ i *
    (((d - i - 1).factorial : ℝ) / ((i.factorial : ℝ) * ((d - 2 * i).factorial : ℝ))) *
    (2 : ℝ) ^ (d - 2 * i)

theorem chebyshevPowerCoeff_def (d i : ℕ) :
    chebyshevPowerCoeff d i =
      (d : ℝ) / 2 * (-1 : ℝ) ^ i *
        (((d - i - 1).factorial : ℝ) / ((i.factorial : ℝ) * ((d - 2 * i).factorial : ℝ))) *
        (2 : ℝ) ^ (d - 2 * i) :=
  rfl

@[simp]
theorem chebyshevPowerCoeff_zero_left (i : ℕ) : chebyshevPowerCoeff 0 i = 0 := by
  simp [chebyshevPowerCoeff_def]

private lemma cast_factorial_eq_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
  have hnat : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  exact_mod_cast hnat

/-- For every `d ≥ 1`, the leading power-basis coefficient of `T ℝ d` is `2 ^ (d - 1)`. -/
@[simp]
theorem chebyshevPowerCoeff_zero_eq {d : ℕ} (hd : 1 ≤ d) :
    chebyshevPowerCoeff d 0 = (2 : ℝ) ^ (d - 1) := by
  rw [chebyshevPowerCoeff_def]
  have hd_cast : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (((d - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ k => simp [pow_succ']
  simp only [pow_zero, mul_one, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero]
  rw [cast_factorial_eq_mul_pred hd, hpow]
  field_simp [hd_cast, hfac_ne]

/-- For every `m ≥ 1`, the constant-term power-basis coefficient of `T ℝ (2 * m)` is `(-1) ^ m`. -/
theorem chebyshevPowerCoeff_two_mul_self {m : ℕ} (hm : 1 ≤ m) :
    chebyshevPowerCoeff (2 * m) m = (-1 : ℝ) ^ m := by
  rw [chebyshevPowerCoeff_def]
  have hm_cast : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show 2 * m - m - 1 = m - 1 by omega, show 2 * m - 2 * m = 0 by omega,
    Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, mul_one, cast_factorial_eq_mul_pred hm]
  push_cast
  field_simp [hm_cast, hfac_ne]

/-- The leading power-basis coefficient `chebyshevPowerCoeff d 0 = 2 ^ (d - 1)` diverges to `+∞`
as `d → ∞`, reflecting exponential ill-conditioning of the monomial-to-Chebyshev change of basis. -/
theorem tendsto_chebyshevPowerCoeff_zero_atTop :
    Filter.Tendsto (fun d ↦ chebyshevPowerCoeff d 0) Filter.atTop Filter.atTop := by
  have hpow : Filter.Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (d - 1)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (Filter.tendsto_sub_atTop_nat 1)
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  exact (chebyshevPowerCoeff_zero_eq hd).symm

/-- Concrete leading power-basis coefficient at degree `48`: `chebyshevPowerCoeff 48 0 = 2 ^ 47`. -/
theorem chebyshevPowerCoeff_48_zero : chebyshevPowerCoeff 48 0 = (2 : ℝ) ^ 47 := by
  rw [chebyshevPowerCoeff_zero_eq (by omega)]

/-- Concrete leading power-basis coefficient at degree `88`: `chebyshevPowerCoeff 88 0 = 2 ^ 87`. -/
theorem chebyshevPowerCoeff_88_zero : chebyshevPowerCoeff 88 0 = (2 : ℝ) ^ 87 := by
  rw [chebyshevPowerCoeff_zero_eq (by omega)]

private lemma two_mul_chebyshevPowerCoeff_sub {d i : ℕ} (hi : 1 ≤ i) (hid : 2 * i ≤ d - 1) :
    2 * chebyshevPowerCoeff (d - 1) i - chebyshevPowerCoeff (d - 2) (i - 1) =
      chebyshevPowerCoeff d i := by
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_i_pred_ne : (((i - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_d2i_pred_ne : (((d - 2 * i - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_d2i : ((d - 2 * i).factorial : ℝ) =
      ((d - 2 * i : ℕ) : ℝ) * ((d - 2 * i - 1).factorial : ℝ) :=
    cast_factorial_eq_mul_pred (by omega)
  have hfac_di : ((d - i - 1).factorial : ℝ) =
      ((d - i - 1 : ℕ) : ℝ) * ((d - i - 2).factorial : ℝ) := by
    simpa [Nat.sub_sub] using cast_factorial_eq_mul_pred (n := d - i - 1) (by omega)
  have hpow2 : (2 : ℝ) ^ (d - 2 * i) = 2 * (2 : ℝ) ^ (d - 2 * i - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, d - 2 * i = k + 1 := ⟨d - 2 * i - 1, by omega⟩
    rw [hk]; simp [pow_succ']
  have hpowNeg : (-1 : ℝ) ^ i = -((-1 : ℝ) ^ (i - 1)) := by
    cases i with
    | zero => omega
    | succ k => simp [pow_succ]
  have hc1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc3 : ((d - 2 * i : ℕ) : ℝ) = (d : ℝ) - 2 * (i : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hc4 : ((d - i - 1 : ℕ) : ℝ) = (d : ℝ) - (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  have hd2i_ne : (d : ℝ) - 2 * (i : ℝ) ≠ 0 := by
    rw [← hc3]; exact Nat.cast_ne_zero.mpr (by omega)
  rw [chebyshevPowerCoeff_def, chebyshevPowerCoeff_def, chebyshevPowerCoeff_def,
    show d - 1 - i - 1 = d - i - 2 by omega, show d - 1 - 2 * i = d - 2 * i - 1 by omega,
    show d - 2 - (i - 1) - 1 = d - i - 2 by omega, show d - 2 - 2 * (i - 1) = d - 2 * i by omega,
    cast_factorial_eq_mul_pred hi, hfac_d2i, hfac_di, hpow2, hpowNeg, hc1, hc2, hc3, hc4]
  field_simp [hi_ne, hfac_i_pred_ne, hfac_d2i_pred_ne, hd2i_ne]
  ring

/-- Explicit polynomial power-basis expansion of the `d`-th Chebyshev polynomial of the first kind
`T ℝ d` for every `d ≥ 1`. -/
theorem T_eq_sum_chebyshevPowerCoeff {d : ℕ} (hd : 1 ≤ d) :
    T ℝ d = ∑ i ∈ Finset.range (d / 2 + 1),
      Polynomial.C (chebyshevPowerCoeff d i) * Polynomial.X ^ (d - 2 * i) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction m using Nat.twoStepInduction with
  | zero => simp [chebyshevPowerCoeff_zero_eq]
  | one =>
    have h0 : chebyshevPowerCoeff 2 0 = 2 := by
      rw [chebyshevPowerCoeff_zero_eq (by omega)]; norm_num
    have h1 : chebyshevPowerCoeff 2 1 = -1 := by
      simpa using chebyshevPowerCoeff_two_mul_self (m := 1) (by omega)
    rw [show (1 + 1 : ℕ) / 2 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp [T_two, h0, h1, Polynomial.C_ofNat]; ring
  | more n ih1 ih2 =>
    have hstep : T ℝ (n + 1 + 2 : ℕ) = 2 * Polynomial.X * T ℝ (n + 2 : ℕ) - T ℝ (n + 1 : ℕ) := by
      have h := T_add_two ℝ (n + 1 : ℕ); norm_cast at h ⊢
    rw [hstep, ih2, ih1]
    have hlead : 2 * chebyshevPowerCoeff (n + 2) 0 = chebyshevPowerCoeff (n + 3) 0 := by
      rw [chebyshevPowerCoeff_zero_eq (by omega), chebyshevPowerCoeff_zero_eq (by omega),
        show n + 3 - 1 = (n + 2 - 1) + 1 by omega, pow_succ']
    have hmul : 2 * Polynomial.X *
        ∑ i ∈ Finset.range ((n + 2) / 2 + 1),
          Polynomial.C (chebyshevPowerCoeff (n + 2) i) * Polynomial.X ^ (n + 2 - 2 * i) =
        ∑ i ∈ Finset.range ((n + 2) / 2 + 1),
          Polynomial.C (2 * chebyshevPowerCoeff (n + 2) i) * Polynomial.X ^ (n + 3 - 2 * i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : 2 * i ≤ n + 2 := by have := Finset.mem_range.mp hi; omega
      rw [show n + 3 - 2 * i = (n + 2 - 2 * i) + 1 by omega, pow_succ, map_mul, map_ofNat]
      ring
    rw [hmul, show n + 1 + 2 = n + 3 by omega, Finset.sum_range_succ' _ ((n + 2) / 2),
      show (n + 3) / 2 + 1 = ((n + 1) / 2 + 1) + 1 by omega,
      Finset.sum_range_succ' _ ((n + 1) / 2 + 1)]
    simp only [mul_zero, Nat.sub_zero, hlead]
    rw [show ∀ (a b c : ℝ[X]), a + c - b = a - b + c from fun _ _ _ ↦ by ring]
    congr 1
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k + 2) / 2 = k + 1 by omega, show (k + k + 1) / 2 + 1 = k + 1 by omega,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < k + 1 := Finset.mem_range.mp hj
      rw [show k + k + 3 - 2 * (j + 1) = k + k + 1 - 2 * j by omega, ← sub_mul, ← map_sub]
      congr 2
      exact two_mul_chebyshevPowerCoeff_sub (d := k + k + 3) (i := j + 1) (by omega) (by omega)
    · rw [show (2 * k + 1 + 2) / 2 = k + 1 by omega,
        show (2 * k + 1 + 1) / 2 + 1 = k + 2 by omega,
        Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1),
        show ∀ (a b c : ℝ[X]), a - (b + c) = a - b + (-c) from fun _ _ _ ↦ by ring]
      congr 1
      · rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < k + 1 := Finset.mem_range.mp hj
        rw [show 2 * k + 1 + 3 - 2 * (j + 1) = 2 * k + 1 + 1 - 2 * j by omega,
          ← sub_mul, ← map_sub]
        congr 2
        exact two_mul_chebyshevPowerCoeff_sub (d := 2 * k + 4) (i := j + 1) (by omega) (by omega)
      · rw [show 2 * k + 1 + 1 - 2 * (k + 1) = 0 by omega,
          show 2 * k + 1 + 3 - 2 * (k + 1 + 1) = 0 by omega,
          pow_zero, mul_one, mul_one, ← map_neg]
        congr 1
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
          show 2 * k + 1 + 3 = 2 * (k + 2) by omega,
          chebyshevPowerCoeff_two_mul_self (by omega),
          chebyshevPowerCoeff_two_mul_self (by omega), pow_succ]
        ring

/-- Factored polynomial power-basis expansion of `T ℝ d` for `d ≥ 1`. -/
theorem T_eq_mul_sum_factorial {d : ℕ} (hd : 1 ≤ d) :
    T ℝ d = Polynomial.C ((d : ℝ) / 2) *
      ∑ i ∈ Finset.range (d / 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ i *
          (((d - i - 1).factorial : ℝ) /
            ((i.factorial : ℝ) * ((d - 2 * i).factorial : ℝ)))) *
        (2 * Polynomial.X) ^ (d - 2 * i) := by
  rw [T_eq_sum_chebyshevPowerCoeff hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chebyshevPowerCoeff_def, mul_pow, ← Polynomial.C_ofNat, ← map_pow]
  simp only [map_mul]
  ring

/-- Pointwise evaluation form of the explicit factorial expansion of `T ℝ d` for `d ≥ 1`. -/
theorem eval_T_eq_mul_sum_factorial {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    (T ℝ d).eval x = ((d : ℝ) / 2) *
      ∑ i ∈ Finset.range (d / 2 + 1),
        (-1 : ℝ) ^ i *
          (((d - i - 1).factorial : ℝ) /
            ((i.factorial : ℝ) * ((d - 2 * i).factorial : ℝ))) *
        (2 * x) ^ (d - 2 * i) := by
  have h := congr_arg (Polynomial.evalRingHom x) (T_eq_mul_sum_factorial hd)
  rw [map_mul, map_sum] at h
  simpa [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat] using h

/-- Sharpness witness at `d = 0`: the power-basis sum vanishes at `d = 0`, whereas `T ℝ 0 = 1`. -/
theorem sum_chebyshevPowerCoeff_zero_ne_T_zero :
    (∑ i ∈ Finset.range (0 / 2 + 1),
      Polynomial.C (chebyshevPowerCoeff 0 i) * Polynomial.X ^ (0 - 2 * i)) ≠ T ℝ 0 := by
  simp

/-- Sharpness counterexample: the hypothesis `1 ≤ d` in `eval_T_eq_mul_sum_factorial` cannot be
dropped, because at `d = 0` the right-hand side equals `0` while `(T ℝ 0).eval x = 1`. -/
theorem not_forall_eval_T_eq_mul_sum_factorial :
    ¬ ∀ (d : ℕ) (x : ℝ),
      (T ℝ d).eval x = ((d : ℝ) / 2) *
        ∑ i ∈ Finset.range (d / 2 + 1),
          (-1 : ℝ) ^ i *
            (((d - i - 1).factorial : ℝ) /
              ((i.factorial : ℝ) * ((d - 2 * i).factorial : ℝ))) *
          (2 * x) ^ (d - 2 * i) := by
  intro h
  have h0 := h 0 0
  simp at h0

end PowerBasisExpansion

/-! ### Section 2: Natural-Index Product-to-Sum and Trigonometric Evaluation -/

section ProductAndTrigonometric

/-- Natural-index product-to-sum identity for Chebyshev polynomials of the first kind over any
commutative ring with invertible `2`: `T_m * T_k = ⅟2 • (T_{m + k} + T_{|m - k|})`. -/
theorem T_mul_T_nat {R : Type*} [CommRing R] [Invertible (2 : R)] (m k : ℕ) :
    T R m * T R k = ⅟(2 : R) • (T R (m + k) + T R (Int.natAbs ((m : ℤ) - k))) := by
  have h := T_mul_T R (m : ℤ) (k : ℤ)
  rw [← T_natAbs R ((m : ℤ) - k)] at h
  rw [← h, mul_assoc, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_ofNat, ← map_mul,
    invOf_mul_self', map_one, one_mul]

/-- Real natural-index product-to-sum identity:
`T_m * T_k = (1 / 2) • (T_{m + k} + T_{|m - k|})`. -/
theorem T_mul_T_nat_real (m k : ℕ) :
    T ℝ m * T ℝ k = (1 / 2 : ℝ) • (T ℝ (m + k) + T ℝ (Int.natAbs ((m : ℤ) - k))) := by
  simpa [one_div, invOf_eq_inv] using T_mul_T_nat (R := ℝ) m k

/-- Pointwise real natural-index product-to-sum identity:
`T_m(x) * T_k(x) = (1 / 2) * (T_{m + k}(x) + T_{|m - k|}(x))`. -/
theorem eval_T_mul_eval_T_nat_real (m k : ℕ) (x : ℝ) :
    (T ℝ m).eval x * (T ℝ k).eval x =
      (1 / 2 : ℝ) * ((T ℝ (m + k)).eval x + (T ℝ (Int.natAbs ((m : ℤ) - k))).eval x) := by
  have h := congr_arg (Polynomial.eval x) (T_mul_T_nat_real m k)
  simpa [Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_add, smul_eq_mul,
    ← mul_add] using h

/-- Trigonometric evaluation of the `d`-th Chebyshev polynomial on `[-1, 1]`:
`(T ℝ d).eval x = cos (d * arccos x)`. -/
theorem eval_T_eq_cos_arccos (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (T ℝ d).eval x = Real.cos ((d : ℝ) * Real.arccos x) := by
  nth_rw 1 [← Real.cos_arccos hx.1 hx.2]
  rw [T_real_cos]
  simp

/-- Sharpness witness for `eval_T_eq_cos_arccos`: outside `[-1, 1]`, the identity fails because
`Real.arccos` clamps to `0` on `[1, ∞)` while `T_1(2) = 2 ≠ 1`. -/
theorem eval_T_ne_cos_arccos_outside_Icc :
    (T ℝ 1).eval 2 ≠ Real.cos ((1 : ℝ) * Real.arccos 2) := by
  rw [T_one, Polynomial.eval_X, one_mul, Real.arccos_eq_zero.mpr (by norm_num), Real.cos_zero]
  norm_num

end ProductAndTrigonometric

/-! ### Section 3: Univariate Chebyshev Basis of `Polynomial.degreeLE K d` -/

section UnivariateBasis

/-- Over any commutative ring `R`, `T R n` has degree at most `n`. -/
theorem degree_T_le {R : Type*} [CommRing R] (n : ℕ) : (T R n).degree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Polynomial.degree_X_le]
  | more k ih1 ih2 =>
    have hrec : T R (k + 2 : ℕ) = 2 * Polynomial.X * T R (k + 1 : ℕ) - T R (k : ℕ) := by
      have h := T_add_two R (k : ℕ); norm_cast at h ⊢
    rw [hrec]
    refine (Polynomial.degree_sub_le _ _).trans
      (max_le ?_ (ih1.trans (by exact_mod_cast Nat.le_add_right k 2)))
    have h2X : (2 * Polynomial.X : R[X]).degree ≤ 1 := by
      rw [← Polynomial.C_ofNat]
      refine (Polynomial.degree_mul_le _ _).trans ?_
      simpa using add_le_add (Polynomial.degree_C_le (a := (2 : R))) Polynomial.degree_X_le
    refine (Polynomial.degree_mul_le _ _).trans ((add_le_add h2X ih2).trans ?_)
    norm_cast; omega

/-- Over any commutative ring `R`, `T R n` belongs to `Polynomial.degreeLE R d` whenever `n ≤ d`. -/
theorem T_mem_degreeLE {R : Type*} [CommRing R] {n d : ℕ} (hnd : n ≤ d) :
    T R n ∈ Polynomial.degreeLE R d := by
  rw [Polynomial.mem_degreeLE]
  exact (degree_T_le n).trans (by exact_mod_cast hnd)

section FieldUnivariate

variable (K : Type*) [Field K] [NeZero (2 : K)]

/-- The first `d + 1` Chebyshev polynomials span `Polynomial.degreeLE K d` over any field `K`
with `2 ≠ 0`. -/
theorem top_le_span_chebyshev_fin (d : ℕ) :
    ⊤ ≤ Submodule.span K
      (Set.range fun i : Fin (d + 1) ↦
        (⟨T K i.val, T_mem_degreeLE (Nat.le_of_lt_succ i.isLt)⟩ : Polynomial.degreeLE K d)) := by
  have hcoeff : ∀ i ≤ d, IsUnit ((chebyshevTSequence K i).leadingCoeff) := fun i _ ↦ by
    change IsUnit (T K i).leadingCoeff
    rw [leadingCoeff_T]
    exact IsUnit.mk0 _ (pow_ne_zero _ (NeZero.ne (2 : K)))
  have hspan : Submodule.span K ((chebyshevTSequence K) '' Set.Iic d) = Polynomial.degreeLE K d :=
    (chebyshevTSequence K).span_degreeLE hcoeff
  intro x _
  have hx : (x : K[X]) ∈ Submodule.span K ((chebyshevTSequence K) '' Set.Iic d) :=
    hspan.symm ▸ x.property
  have himg : (chebyshevTSequence K) '' Set.Iic d =
      (Polynomial.degreeLE K d).subtype ''
        Set.range (fun i : Fin (d + 1) ↦
          (⟨T K i.val, T_mem_degreeLE (Nat.le_of_lt_succ i.isLt)⟩ : Polynomial.degreeLE K d)) := by
    ext p
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_range, Submodule.coe_subtype,
      exists_exists_eq_and]
    exact ⟨fun ⟨i, hi, hp⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, hp⟩,
      fun ⟨i, hp⟩ ↦ ⟨i.val, Nat.le_of_lt_succ i.isLt, hp⟩⟩
  rw [himg, ← Submodule.map_span] at hx
  rcases hx with ⟨y, hy, hyx⟩
  exact Subtype.ext hyx ▸ hy

/-- The univariate Chebyshev basis `{T_0, T_1, …, T_d}` of `Polynomial.degreeLE K d` over any field
`K` with `2 ≠ 0`. -/
noncomputable def chebyshevBasisDegreeLE (d : ℕ) :
    Module.Basis (Fin (d + 1)) K (Polynomial.degreeLE K d) :=
  Module.Basis.mk
    (v := fun i : Fin (d + 1) ↦
      (⟨T K i.val, T_mem_degreeLE (Nat.le_of_lt_succ i.isLt)⟩ : Polynomial.degreeLE K d))
    (LinearIndependent.of_comp (Polynomial.degreeLE K d).subtype
      ((chebyshevTSequence K).linearIndependent.comp (Fin.val : Fin (d + 1) → ℕ)
        Fin.val_injective))
    (top_le_span_chebyshev_fin K d)

@[simp]
theorem coe_chebyshevBasisDegreeLE_apply (d : ℕ) (i : Fin (d + 1)) :
    ((chebyshevBasisDegreeLE K d i : Polynomial.degreeLE K d) : K[X]) = T K i := by
  simp [chebyshevBasisDegreeLE]

variable {K}

/-- The `i`-th coordinate of a polynomial `p ∈ Polynomial.degreeLE K d` in the univariate
Chebyshev basis `chebyshevBasisDegreeLE K d`. -/
noncomputable def chebyshevReprCoeff (d : ℕ) (p : K[X]) (hp : p ∈ Polynomial.degreeLE K d)
    (i : Fin (d + 1)) : K :=
  (chebyshevBasisDegreeLE K d).repr ⟨p, hp⟩ i

theorem chebyshevReprCoeff_def (d : ℕ) (p : K[X]) (hp : p ∈ Polynomial.degreeLE K d)
    (i : Fin (d + 1)) :
    chebyshevReprCoeff d p hp i = (chebyshevBasisDegreeLE K d).repr ⟨p, hp⟩ i :=
  rfl

@[simp]
theorem chebyshevReprCoeff_zero (d : ℕ) (h0 : (0 : K[X]) ∈ Polynomial.degreeLE K d)
    (i : Fin (d + 1)) :
    chebyshevReprCoeff d (0 : K[X]) h0 i = 0 := by
  change (chebyshevBasisDegreeLE K d).repr 0 i = 0; simp

@[simp]
theorem chebyshevReprCoeff_add (d : ℕ) {p q : K[X]} (hp : p ∈ Polynomial.degreeLE K d)
    (hq : q ∈ Polynomial.degreeLE K d) (hpq : p + q ∈ Polynomial.degreeLE K d)
    (i : Fin (d + 1)) :
    chebyshevReprCoeff d (p + q) hpq i =
      chebyshevReprCoeff d p hp i + chebyshevReprCoeff d q hq i := by
  have h : (⟨p + q, hpq⟩ : Polynomial.degreeLE K d) = ⟨p, hp⟩ + ⟨q, hq⟩ := rfl
  rw [chebyshevReprCoeff_def, h, map_add, add_apply]; rfl

@[simp]
theorem chebyshevReprCoeff_smul (d : ℕ) (a : K) {p : K[X]} (hp : p ∈ Polynomial.degreeLE K d)
    (hap : a • p ∈ Polynomial.degreeLE K d) (i : Fin (d + 1)) :
    chebyshevReprCoeff d (a • p) hap i = a * chebyshevReprCoeff d p hp i := by
  have h : (⟨a • p, hap⟩ : Polynomial.degreeLE K d) = a • ⟨p, hp⟩ := rfl
  rw [chebyshevReprCoeff_def, h, map_smul, smul_apply, smul_eq_mul]; rfl

@[simp]
theorem chebyshevReprCoeff_T (d : ℕ) (j : Fin (d + 1)) (hj : T K j ∈ Polynomial.degreeLE K d)
    (i : Fin (d + 1)) :
    chebyshevReprCoeff d (T K j) hj i = if j = i then 1 else 0 := by
  have hsub : (⟨T K j, hj⟩ : Polynomial.degreeLE K d) = chebyshevBasisDegreeLE K d j := by
    ext; simp
  rw [chebyshevReprCoeff_def, hsub, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Uniqueness of coordinates in the univariate Chebyshev basis: if `p = ∑ i, C (c i) * T_i`, then
the Chebyshev basis coordinates of `p` equal `c`. -/
theorem chebyshevReprCoeff_eq_of_eq_sum {d : ℕ} {p : K[X]} (hp : p ∈ Polynomial.degreeLE K d)
    (c : Fin (d + 1) → K) (hsum : p = ∑ i : Fin (d + 1), Polynomial.C (c i) * T K i)
    (i : Fin (d + 1)) :
    chebyshevReprCoeff d p hp i = c i := by
  have hsub : (⟨p, hp⟩ : Polynomial.degreeLE K d) =
      ∑ j : Fin (d + 1), c j • chebyshevBasisDegreeLE K d j := by
    ext; simp [hsum, Polynomial.smul_eq_C_mul]
  rw [chebyshevReprCoeff_def, hsub, map_sum]
  simp [Finsupp.single_apply]

/-- Expansion of any polynomial `p ∈ Polynomial.degreeLE K d` in the univariate Chebyshev basis. -/
theorem eq_sum_chebyshevReprCoeff_mul_T {d : ℕ} {p : K[X]} (hp : p ∈ Polynomial.degreeLE K d) :
    p = ∑ i : Fin (d + 1), Polynomial.C (chebyshevReprCoeff d p hp i) * T K i := by
  have hval := congr_arg Subtype.val ((chebyshevBasisDegreeLE K d).sum_repr ⟨p, hp⟩)
  refine hval.symm.trans ?_
  simp only [Submodule.coe_sum, Submodule.coe_smul, coe_chebyshevBasisDegreeLE_apply,
    Polynomial.smul_eq_C_mul, chebyshevReprCoeff_def]

/-- Pointwise evaluation of a polynomial `p ∈ Polynomial.degreeLE K d` in the univariate Chebyshev
basis. -/
theorem eval_eq_sum_chebyshevReprCoeff_mul_eval_T {d : ℕ} {p : K[X]}
    (hp : p ∈ Polynomial.degreeLE K d) (x : K) :
    p.eval x = ∑ i : Fin (d + 1), chebyshevReprCoeff d p hp i * (T K i).eval x := by
  have h := congr_arg (Polynomial.evalRingHom x) (eq_sum_chebyshevReprCoeff_mul_T hp)
  rw [map_sum] at h
  simpa [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using h

end FieldUnivariate

/-- Concrete real witness: `X ^ 2 = (1 / 2) * T_0 + (1 / 2) * T_2`. -/
theorem X_sq_eq_half_T_zero_add_half_T_two :
    (Polynomial.X : ℝ[X]) ^ 2 =
      Polynomial.C (1 / 2 : ℝ) * T ℝ 0 + Polynomial.C (1 / 2 : ℝ) * T ℝ 2 := by
  rw [T_zero, T_two]
  have hhalf : Polynomial.C (1 / 2 : ℝ) * 2 = 1 := by
    rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
  linear_combination -(Polynomial.X : ℝ[X]) ^ 2 * hhalf

/-- Concrete Chebyshev-basis coordinates of `X ^ 2` in `Polynomial.degreeLE ℝ 2`:
`(1 / 2, 0, 1 / 2)`. -/
theorem chebyshevReprCoeff_X_sq (hmem : (Polynomial.X : ℝ[X]) ^ 2 ∈ Polynomial.degreeLE ℝ 2) :
    chebyshevReprCoeff 2 ((Polynomial.X : ℝ[X]) ^ 2) hmem 0 = 1 / 2 ∧
      chebyshevReprCoeff 2 ((Polynomial.X : ℝ[X]) ^ 2) hmem 1 = 0 ∧
      chebyshevReprCoeff 2 ((Polynomial.X : ℝ[X]) ^ 2) hmem 2 = 1 / 2 := by
  let c : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
  have hsum : (Polynomial.X : ℝ[X]) ^ 2 = ∑ i : Fin 3, Polynomial.C (c i) * T ℝ i := by
    rw [Fin.sum_univ_three]; simp [c, X_sq_eq_half_T_zero_add_half_T_two]
  exact ⟨by simpa [c] using chebyshevReprCoeff_eq_of_eq_sum hmem c hsum 0,
    by simpa [c] using chebyshevReprCoeff_eq_of_eq_sum hmem c hsum 1,
    by simpa [c] using chebyshevReprCoeff_eq_of_eq_sum hmem c hsum 2⟩

end UnivariateBasis

/-! ### Section 4: Bounded-Degree Multi-Indices and Multivariate Chebyshev Basis -/

section MultivariateBasis

/-- The finset of finitely supported exponent vectors `s : σ →₀ ℕ` of total degree at most `d`. -/
noncomputable def boundedDegreeFinsupp (σ : Type*) [Fintype σ] (d : ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact (Finset.range (d + 1)).biUnion fun k ↦ (Finset.univ : Finset σ).finsuppAntidiag k

@[simp]
theorem mem_boundedDegreeFinsupp_iff {σ : Type*} [Fintype σ] {d : ℕ} {s : σ →₀ ℕ} :
    s ∈ boundedDegreeFinsupp σ d ↔ (∑ i : σ, s i) ≤ d := by
  classical
  simp [boundedDegreeFinsupp, Finset.mem_finsuppAntidiag]

/-- The number of exponent vectors `s : σ →₀ ℕ` of total degree at most `d` equals
`(d + Fintype.card σ).choose (Fintype.card σ)`. -/
theorem card_boundedDegreeFinsupp (σ : Type*) [Fintype σ] (d : ℕ) :
    (boundedDegreeFinsupp σ d).card = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [boundedDegreeFinsupp, Finset.card_biUnion]
  · simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose]
  · intro k _ l _ hkl
    refine Finset.disjoint_left.2 fun s hk hl ↦ hkl ?_
    rw [Finset.mem_finsuppAntidiag] at hk hl
    exact hk.1.symm.trans hl.1

/-- The finset of multi-indices `α : Fin n → ℕ` of total degree `∑ i, α i ≤ d`. -/
def boundedDegreeMultiIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun α ↦ ∑ i, α i ≤ d

theorem boundedDegreeMultiIndices_def (n d : ℕ) :
    boundedDegreeMultiIndices n d =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun α ↦ ∑ i, α i ≤ d :=
  rfl

@[simp]
theorem mem_boundedDegreeMultiIndices_iff {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ boundedDegreeMultiIndices n d ↔ (∑ i : Fin n, α i) ≤ d := by
  simp only [boundedDegreeMultiIndices, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hsum i
  exact (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum

/-- The number of multi-indices `α : Fin n → ℕ` with `∑ i, α i ≤ d` is `(d + n).choose n`. -/
theorem card_boundedDegreeMultiIndices (n d : ℕ) :
    (boundedDegreeMultiIndices n d).card = (d + n).choose n := by
  have hbij : (boundedDegreeMultiIndices n d).card = (boundedDegreeFinsupp (Fin n) d).card := by
    refine Finset.card_bij (fun α _ ↦ Finsupp.equivFunOnFinite.symm α)
      (fun α hα ↦ mem_boundedDegreeFinsupp_iff.mpr
        (by simpa using mem_boundedDegreeMultiIndices_iff.mp hα))
      (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h)
      (fun s hs ↦ ⟨Finsupp.equivFunOnFinite s,
        mem_boundedDegreeMultiIndices_iff.mpr
          (by simpa using mem_boundedDegreeFinsupp_iff.mp hs), by simp⟩)
  rw [hbij, card_boundedDegreeFinsupp, Fintype.card_fin]

/-- Multivariate tensor-product Chebyshev polynomial of the first kind indexed by `α : σ → ℕ`:
`mvChebyshev R α = ∏ i : σ, T_{α i}(X_i)`. -/
noncomputable def mvChebyshev {σ : Type*} [Fintype σ] (R : Type*) [CommRing R] (α : σ → ℕ) :
    MvPolynomial σ R :=
  ∏ i : σ, (T R (α i)).aeval (MvPolynomial.X i)

theorem mvChebyshev_def {σ : Type*} [Fintype σ] (R : Type*) [CommRing R] (α : σ → ℕ) :
    mvChebyshev R α = ∏ i : σ, (T R (α i)).aeval (MvPolynomial.X i) :=
  rfl

@[simp]
theorem eval_mvChebyshev {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (α : σ → ℕ) (x : σ → R) :
    MvPolynomial.eval x (mvChebyshev R α) = ∏ i : σ, (T R (α i)).eval (x i) := by
  rw [mvChebyshev_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := R) x) (MvPolynomial.X i)
    (T R (α i))
  simpa [MvPolynomial.aeval_def, Polynomial.aeval_def] using h.symm

@[simp]
theorem mvChebyshev_zero {σ : Type*} [Fintype σ] (R : Type*) [CommRing R] :
    mvChebyshev R (0 : σ → ℕ) = 1 := by
  simp [mvChebyshev_def]

private lemma totalDegree_aeval_X_le {σ R : Type*} [CommRing R] (i : σ) (p : R[X]) :
    (p.aeval (MvPolynomial.X i : MvPolynomial σ R)).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
  have hk' : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow _ k).trans ?_)
  have hX : (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
    simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)
  exact (Nat.mul_le_mul_left k hX).trans (by simpa using hk')

/-- The total degree of `mvChebyshev R α` is at most `∑ i, α i`. -/
theorem totalDegree_mvChebyshev_le {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (α : σ → ℕ) : (mvChebyshev R α).totalDegree ≤ ∑ i : σ, α i := by
  rw [mvChebyshev_def]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  exact Finset.sum_le_sum fun i _ ↦
    (totalDegree_aeval_X_le i _).trans (Polynomial.natDegree_le_of_degree_le (degree_T_le (α i)))

/-- If `∑ i, α i ≤ d`, then `mvChebyshev R α` lies in `MvPolynomial.restrictTotalDegree σ R d`. -/
theorem mvChebyshev_mem_restrictTotalDegree {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    {d : ℕ} {α : σ → ℕ} (hα : ∑ i : σ, α i ≤ d) :
    mvChebyshev R α ∈ MvPolynomial.restrictTotalDegree σ R d :=
  (MvPolynomial.mem_restrictTotalDegree σ d _).mpr ((totalDegree_mvChebyshev_le α).trans hα)

/-- On the hypercube `[-1, 1] ^ σ`, `|mvChebyshev ℝ α (x)| ≤ 1`. -/
theorem abs_eval_mvChebyshev_le_one {σ : Type*} [Fintype σ] (α : σ → ℕ) {x : σ → ℝ}
    (hx : ∀ i : σ, |x i| ≤ 1) :
    |MvPolynomial.eval x (mvChebyshev ℝ α)| ≤ 1 := by
  rw [eval_mvChebyshev, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _)
    (fun i _ ↦ abs_eval_T_real_le_one (α i) (hx i))

/-- On the hypercube `[-1, 1] ^ σ`, every multivariate Chebyshev polynomial takes values in
`[-1, 1]`. -/
theorem eval_mvChebyshev_mem_Icc {σ : Type*} [Fintype σ] (α : σ → ℕ) {x : σ → ℝ}
    (hx : ∀ i : σ, x i ∈ Set.Icc (-1 : ℝ) 1) :
    MvPolynomial.eval x (mvChebyshev ℝ α) ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.mem_Icc.mpr (abs_le.mp (abs_eval_mvChebyshev_le_one α fun i ↦
    abs_le.mpr (Set.mem_Icc.mp (hx i))))

private lemma X_pow_mem_degreeLE {K : Type*} [Field K] (k : ℕ) :
    (Polynomial.X : K[X]) ^ k ∈ Polynomial.degreeLE K k :=
  Polynomial.mem_degreeLE.mpr (Polynomial.degree_X_pow_le k)

private lemma monomial_mem_restrictTotalDegree {σ : Type*} [Fintype σ] (K : Type*) [Field K]
    {d : ℕ} (s : σ →₀ ℕ) (hs : ∑ i : σ, s i ≤ d) :
    MvPolynomial.monomial s (1 : K) ∈ MvPolynomial.restrictTotalDegree σ K d :=
  (MvPolynomial.mem_restrictTotalDegree σ d _).mpr
    ((MvPolynomial.totalDegree_monomial_le s 1).trans (by simpa [Finsupp.sum_fintype] using hs))

private noncomputable def boundedDegreeFinsuppEquiv {σ : Type*} [Fintype σ] (d : ℕ) :
    {s : σ →₀ ℕ // s ∈ boundedDegreeFinsupp σ d} ≃ {α : σ → ℕ // ∑ i : σ, α i ≤ d} where
  toFun s := ⟨⇑s.val, mem_boundedDegreeFinsupp_iff.mp s.property⟩
  invFun α := ⟨Finsupp.equivFunOnFinite.symm α.val,
    mem_boundedDegreeFinsupp_iff.mpr (by simpa using α.property)⟩
  left_inv s := Subtype.ext (by ext i; simp)
  right_inv α := Subtype.ext (by funext i; simp)

section FieldMultivariate

variable {σ : Type*} [Fintype σ] (K : Type*) [Field K] [NeZero (2 : K)]

private lemma monomial_mem_span_mvChebyshev {d : ℕ} (s : σ →₀ ℕ) (hs : ∑ i : σ, s i ≤ d) :
    (⟨MvPolynomial.monomial s (1 : K), monomial_mem_restrictTotalDegree K s hs⟩ :
      MvPolynomial.restrictTotalDegree σ K d) ∈
      Submodule.span K
        (Set.range fun α : {α : σ → ℕ // ∑ i : σ, α i ≤ d} ↦
          (⟨mvChebyshev K α.val, mvChebyshev_mem_restrictTotalDegree α.property⟩ :
            MvPolynomial.restrictTotalDegree σ K d)) := by
  classical
  let c : ∀ i : σ, Fin (s i + 1) → K := fun i j ↦
    chebyshevReprCoeff (s i) ((Polynomial.X : K[X]) ^ s i) (X_pow_mem_degreeLE (s i)) j
  have hfactor : ∀ i : σ, (MvPolynomial.X i : MvPolynomial σ K) ^ s i =
      ∑ j : Fin (s i + 1), MvPolynomial.C (c i j) * (T K j).aeval (MvPolynomial.X i) := fun i ↦ by
    have haeval := congr_arg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ K))
      (eq_sum_chebyshevReprCoeff_mul_T (X_pow_mem_degreeLE (K := K) (s i)))
    simpa [c, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq] using haeval
  have hmon : (MvPolynomial.monomial s (1 : K) : MvPolynomial σ K) =
      ∑ β : ∀ i : σ, Fin (s i + 1),
        (∏ i : σ, c i (β i)) • mvChebyshev K (fun i ↦ (β i).val) := calc
    (MvPolynomial.monomial s (1 : K) : MvPolynomial σ K)
        = ∏ i : σ, (MvPolynomial.X i : MvPolynomial σ K) ^ s i := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
    _ = ∏ i : σ, ∑ j : Fin (s i + 1),
          MvPolynomial.C (c i j) * (T K j).aeval (MvPolynomial.X i) :=
          Finset.prod_congr rfl fun i _ ↦ hfactor i
    _ = ∑ β : ∀ i : σ, Fin (s i + 1),
          ∏ i : σ, (MvPolynomial.C (c i (β i)) * (T K (β i)).aeval (MvPolynomial.X i)) := by
          rw [Fintype.prod_sum]
    _ = ∑ β : ∀ i : σ, Fin (s i + 1),
          (∏ i : σ, c i (β i)) • mvChebyshev K (fun i ↦ (β i).val) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.smul_eq_C_mul, mvChebyshev_def]
  have hsub :
      (⟨MvPolynomial.monomial s (1 : K), monomial_mem_restrictTotalDegree K s hs⟩ :
        MvPolynomial.restrictTotalDegree σ K d) =
      ∑ β : ∀ i : σ, Fin (s i + 1),
        (∏ i : σ, c i (β i)) •
          (⟨mvChebyshev K (fun i ↦ (β i).val),
            mvChebyshev_mem_restrictTotalDegree
              ((Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (β i).isLt).trans hs)⟩ :
            MvPolynomial.restrictTotalDegree σ K d) :=
    Subtype.ext (by simp [hmon])
  rw [hsub]
  refine Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨⟨fun i ↦ (β i).val,
    (Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (β i).isLt).trans hs⟩, rfl⟩

/-- The tensor-product Chebyshev polynomials of total degree at most `d` span
`MvPolynomial.restrictTotalDegree σ K d` over any field `K` with `2 ≠ 0`. -/
theorem top_le_span_mvChebyshev (d : ℕ) :
    ⊤ ≤ Submodule.span K
      (Set.range fun α : {α : σ → ℕ // ∑ i : σ, α i ≤ d} ↦
        (⟨mvChebyshev K α.val, mvChebyshev_mem_restrictTotalDegree α.property⟩ :
          MvPolynomial.restrictTotalDegree σ K d)) := by
  classical
  intro p _
  have hsupp : ∀ s ∈ p.val.support, ∑ i : σ, s i ≤ d := fun s hs ↦ by
    have hdeg := (MvPolynomial.mem_restrictTotalDegree σ d p.val).mp p.property
    simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree hs).trans hdeg
  have hsum : p = ∑ s ∈ p.val.support.attach,
      p.val.coeff s.val •
        (⟨MvPolynomial.monomial s.val (1 : K),
          monomial_mem_restrictTotalDegree K s.val (hsupp s.val s.property)⟩ :
          MvPolynomial.restrictTotalDegree σ K d) := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_one]
    rw [Finset.sum_attach (f := fun s ↦ MvPolynomial.monomial s (p.val.coeff s))]
    exact MvPolynomial.as_sum p.val
  rw [hsum]
  exact Submodule.sum_mem _ fun s _ ↦
    Submodule.smul_mem _ _ (monomial_mem_span_mvChebyshev K s.val (hsupp s.val s.property))

/-- The tensor-product Chebyshev polynomials of total degree at most `d` are linearly independent in
`MvPolynomial.restrictTotalDegree σ K d` over any field `K` with `2 ≠ 0`. -/
theorem linearIndependent_mvChebyshev (d : ℕ) :
    LinearIndependent K
      (fun α : {α : σ → ℕ // ∑ i : σ, α i ≤ d} ↦
        (⟨mvChebyshev K α.val, mvChebyshev_mem_restrictTotalDegree α.property⟩ :
          MvPolynomial.restrictTotalDegree σ K d)) := by
  let _ : Fintype {α : σ → ℕ // ∑ i : σ, α i ≤ d} :=
    Fintype.ofEquiv {s : σ →₀ ℕ // s ∈ boundedDegreeFinsupp σ d} (boundedDegreeFinsuppEquiv d)
  have hcard : Fintype.card {α : σ → ℕ // ∑ i : σ, α i ≤ d} =
      Module.finrank K (MvPolynomial.restrictTotalDegree σ K d) := by
    rw [Fintype.card_congr (boundedDegreeFinsuppEquiv d).symm, Fintype.card_coe,
      card_boundedDegreeFinsupp, TauCeti.finrank_restrictTotalDegree]
  exact linearIndependent_of_top_le_span_of_card_eq_finrank
    (top_le_span_mvChebyshev K d) hcard

/-- The multivariate tensor-product Chebyshev basis of `MvPolynomial.restrictTotalDegree σ K d`
over any field `K` with `2 ≠ 0`, indexed by multi-indices `α : σ → ℕ` with `∑ i, α i ≤ d`. -/
noncomputable def mvChebyshevBasisRestrictTotalDegree (d : ℕ) :
    Module.Basis {α : σ → ℕ // ∑ i : σ, α i ≤ d} K (MvPolynomial.restrictTotalDegree σ K d) :=
  Module.Basis.mk (linearIndependent_mvChebyshev K d) (top_le_span_mvChebyshev K d)

@[simp]
theorem coe_mvChebyshevBasisRestrictTotalDegree_apply (d : ℕ)
    (α : {α : σ → ℕ // ∑ i : σ, α i ≤ d}) :
    ((mvChebyshevBasisRestrictTotalDegree K d α : MvPolynomial.restrictTotalDegree σ K d) :
      MvPolynomial σ K) = mvChebyshev K α.val := by
  simp [mvChebyshevBasisRestrictTotalDegree]

variable {K}

/-- The coordinate of a multivariate polynomial `p ∈ MvPolynomial.restrictTotalDegree σ K d` at a
multi-index `α : σ → ℕ` in the tensor-product Chebyshev basis
`mvChebyshevBasisRestrictTotalDegree K d` (extended by `0` when `∑ i, α i > d`). -/
noncomputable def mvChebyshevReprCoeff (d : ℕ) (p : MvPolynomial σ K)
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ K d) (α : σ → ℕ) : K :=
  if hα : ∑ i : σ, α i ≤ d then
    (mvChebyshevBasisRestrictTotalDegree K d).repr ⟨p, hp⟩ ⟨α, hα⟩
  else
    0

theorem mvChebyshevReprCoeff_def (d : ℕ) (p : MvPolynomial σ K)
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ K d) (α : σ → ℕ) :
    mvChebyshevReprCoeff d p hp α =
      if hα : ∑ i : σ, α i ≤ d then
        (mvChebyshevBasisRestrictTotalDegree K d).repr ⟨p, hp⟩ ⟨α, hα⟩
      else
        0 :=
  rfl

theorem mvChebyshevReprCoeff_of_sum_le {d : ℕ} {p : MvPolynomial σ K}
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ K d) {α : σ → ℕ} (hα : ∑ i : σ, α i ≤ d) :
    mvChebyshevReprCoeff d p hp α =
      (mvChebyshevBasisRestrictTotalDegree K d).repr ⟨p, hp⟩ ⟨α, hα⟩ := by
  simp [mvChebyshevReprCoeff_def, hα]

theorem mvChebyshevReprCoeff_of_lt_sum {d : ℕ} {p : MvPolynomial σ K}
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ K d) {α : σ → ℕ} (hα : d < ∑ i : σ, α i) :
    mvChebyshevReprCoeff d p hp α = 0 := by
  simp [mvChebyshevReprCoeff_def, not_le.mpr hα]

@[simp]
theorem mvChebyshevReprCoeff_zero (d : ℕ)
    (h0 : (0 : MvPolynomial σ K) ∈ MvPolynomial.restrictTotalDegree σ K d) (α : σ → ℕ) :
    mvChebyshevReprCoeff d (0 : MvPolynomial σ K) h0 α = 0 := by
  by_cases hα : ∑ i : σ, α i ≤ d
  · rw [mvChebyshevReprCoeff_of_sum_le h0 hα]
    change (mvChebyshevBasisRestrictTotalDegree K d).repr 0 ⟨α, hα⟩ = 0; simp
  · exact mvChebyshevReprCoeff_of_lt_sum h0 (lt_of_not_ge hα)

@[simp]
theorem mvChebyshevReprCoeff_add (d : ℕ) {p q : MvPolynomial σ K}
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ K d)
    (hq : q ∈ MvPolynomial.restrictTotalDegree σ K d)
    (hpq : p + q ∈ MvPolynomial.restrictTotalDegree σ K d) (α : σ → ℕ) :
    mvChebyshevReprCoeff d (p + q) hpq α =
      mvChebyshevReprCoeff d p hp α + mvChebyshevReprCoeff d q hq α := by
  by_cases hα : ∑ i : σ, α i ≤ d
  · rw [mvChebyshevReprCoeff_of_sum_le hpq hα, mvChebyshevReprCoeff_of_sum_le hp hα,
      mvChebyshevReprCoeff_of_sum_le hq hα]
    have h : (⟨p + q, hpq⟩ : MvPolynomial.restrictTotalDegree σ K d) = ⟨p, hp⟩ + ⟨q, hq⟩ := rfl
    rw [h, map_add, add_apply]
  · have hlt := lt_of_not_ge hα
    rw [mvChebyshevReprCoeff_of_lt_sum hpq hlt, mvChebyshevReprCoeff_of_lt_sum hp hlt,
      mvChebyshevReprCoeff_of_lt_sum hq hlt, add_zero]

@[simp]
theorem mvChebyshevReprCoeff_smul (d : ℕ) (a : K) {p : MvPolynomial σ K}
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ K d)
    (hap : a • p ∈ MvPolynomial.restrictTotalDegree σ K d) (α : σ → ℕ) :
    mvChebyshevReprCoeff d (a • p) hap α = a * mvChebyshevReprCoeff d p hp α := by
  by_cases hα : ∑ i : σ, α i ≤ d
  · rw [mvChebyshevReprCoeff_of_sum_le hap hα, mvChebyshevReprCoeff_of_sum_le hp hα]
    have h : (⟨a • p, hap⟩ : MvPolynomial.restrictTotalDegree σ K d) = a • ⟨p, hp⟩ := rfl
    rw [h, map_smul, smul_apply, smul_eq_mul]
  · have hlt := lt_of_not_ge hα
    rw [mvChebyshevReprCoeff_of_lt_sum hap hlt, mvChebyshevReprCoeff_of_lt_sum hp hlt, mul_zero]

@[simp]
theorem mvChebyshevReprCoeff_mvChebyshev_self {d : ℕ} {β : σ → ℕ} (hβ : ∑ i : σ, β i ≤ d)
    (hp : mvChebyshev K β ∈ MvPolynomial.restrictTotalDegree σ K d) :
    mvChebyshevReprCoeff d (mvChebyshev K β) hp β = 1 := by
  have hsub : (⟨mvChebyshev K β, hp⟩ : MvPolynomial.restrictTotalDegree σ K d) =
      mvChebyshevBasisRestrictTotalDegree K d ⟨β, hβ⟩ := Subtype.ext (by simp)
  rw [mvChebyshevReprCoeff_of_sum_le hp hβ, hsub, Module.Basis.repr_self, Finsupp.single_eq_same]

theorem mvChebyshevReprCoeff_mvChebyshev_of_ne {d : ℕ} {β : σ → ℕ} (hβ : ∑ i : σ, β i ≤ d)
    (hp : mvChebyshev K β ∈ MvPolynomial.restrictTotalDegree σ K d) {α : σ → ℕ} (hβα : β ≠ α) :
    mvChebyshevReprCoeff d (mvChebyshev K β) hp α = 0 := by
  by_cases hα : ∑ i : σ, α i ≤ d
  · have hsub : (⟨mvChebyshev K β, hp⟩ : MvPolynomial.restrictTotalDegree σ K d) =
        mvChebyshevBasisRestrictTotalDegree K d ⟨β, hβ⟩ := Subtype.ext (by simp)
    have hne : (⟨β, hβ⟩ : {γ : σ → ℕ // ∑ i : σ, γ i ≤ d}) ≠ ⟨α, hα⟩ := fun h ↦
      hβα (congr_arg Subtype.val h)
    rw [mvChebyshevReprCoeff_of_sum_le hp hα, hsub, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne.symm]
  · exact mvChebyshevReprCoeff_of_lt_sum hp (lt_of_not_ge hα)

/-- Expansion of any multivariate polynomial `p ∈ MvPolynomial.restrictTotalDegree σ K d` in the
multivariate tensor-product Chebyshev basis indexed by `boundedDegreeFinsupp σ d`. -/
theorem mvPoly_eq_sum_mvChebyshev {d : ℕ} {p : MvPolynomial σ K}
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ K d) :
    p = ∑ s ∈ boundedDegreeFinsupp σ d,
      MvPolynomial.C (mvChebyshevReprCoeff d p hp s) * mvChebyshev K s := by
  classical
  let _ : Fintype {α : σ → ℕ // ∑ i : σ, α i ≤ d} :=
    Fintype.ofEquiv {s : σ →₀ ℕ // s ∈ boundedDegreeFinsupp σ d} (boundedDegreeFinsuppEquiv d)
  have hval := congr_arg Subtype.val ((mvChebyshevBasisRestrictTotalDegree K d).sum_repr ⟨p, hp⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, coe_mvChebyshevBasisRestrictTotalDegree_apply,
    MvPolynomial.smul_eq_C_mul] at hval
  refine hval.symm.trans ?_
  symm
  refine Finset.sum_bij
    (fun s hs ↦ (⟨⇑s, mem_boundedDegreeFinsupp_iff.mp hs⟩ : {α : σ → ℕ // ∑ i : σ, α i ≤ d}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by ext i; exact congr_fun (congr_arg Subtype.val h) i)
    (fun α _ ↦ ⟨Finsupp.equivFunOnFinite.symm α.val,
      mem_boundedDegreeFinsupp_iff.mpr (by simpa using α.property),
      Subtype.ext (by funext i; simp)⟩)
    (fun s hs ↦ by rw [mvChebyshevReprCoeff_of_sum_le hp (mem_boundedDegreeFinsupp_iff.mp hs)])

/-- Pointwise evaluation of `p ∈ MvPolynomial.restrictTotalDegree σ K d` in the multivariate
tensor-product Chebyshev basis indexed by `boundedDegreeFinsupp σ d`. -/
theorem eval_mvPoly_eq_sum_mvChebyshev {d : ℕ} {p : MvPolynomial σ K}
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ K d) (x : σ → K) :
    MvPolynomial.eval x p = ∑ s ∈ boundedDegreeFinsupp σ d,
      mvChebyshevReprCoeff d p hp s * ∏ i : σ, (T K (s i)).eval (x i) := by
  have h := congr_arg (MvPolynomial.eval x) (mvPoly_eq_sum_mvChebyshev hp)
  simpa [map_sum, map_mul, MvPolynomial.eval_C, eval_mvChebyshev] using h

end FieldMultivariate

/-- Expansion of any `n`-variate polynomial `p ∈ MvPolynomial.restrictTotalDegree (Fin n) K d` in
the tensor-product Chebyshev basis indexed by `boundedDegreeMultiIndices n d`. -/
theorem mvPoly_fin_eq_sum_mvChebyshev {n d : ℕ} {K : Type*} [Field K] [NeZero (2 : K)]
    {p : MvPolynomial (Fin n) K} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin n) K d) :
    p = ∑ α ∈ boundedDegreeMultiIndices n d,
      MvPolynomial.C (mvChebyshevReprCoeff d p hp α) * mvChebyshev K α := by
  refine (mvPoly_eq_sum_mvChebyshev hp).trans ?_
  refine Finset.sum_bij (fun s _ ↦ (⇑s : Fin n → ℕ))
    (fun s hs ↦ mem_boundedDegreeMultiIndices_iff.mpr (mem_boundedDegreeFinsupp_iff.mp hs))
    (fun _ _ _ _ h ↦ by ext i; exact congr_fun h i)
    (fun α hα ↦ ⟨Finsupp.equivFunOnFinite.symm α,
      mem_boundedDegreeFinsupp_iff.mpr (by simpa using mem_boundedDegreeMultiIndices_iff.mp hα),
      by funext i; simp⟩)
    (fun _ _ ↦ rfl)

/-- Pointwise evaluation of an `n`-variate polynomial
`p ∈ MvPolynomial.restrictTotalDegree (Fin n) K d` in the tensor-product Chebyshev basis indexed by
`boundedDegreeMultiIndices n d`. -/
theorem eval_mvPoly_fin_eq_sum_mvChebyshev {n d : ℕ} {K : Type*} [Field K] [NeZero (2 : K)]
    {p : MvPolynomial (Fin n) K} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin n) K d)
    (x : Fin n → K) :
    MvPolynomial.eval x p = ∑ α ∈ boundedDegreeMultiIndices n d,
      mvChebyshevReprCoeff d p hp α * ∏ i : Fin n, (T K (α i)).eval (x i) := by
  have h := congr_arg (MvPolynomial.eval x) (mvPoly_fin_eq_sum_mvChebyshev hp)
  simpa [map_sum, map_mul, MvPolynomial.eval_C, eval_mvChebyshev] using h

/-- Concrete bivariate witness: `mvChebyshev ℝ ![1, 1] = X 0 * X 1`. -/
theorem mvChebyshev_fin_two_one_one :
    mvChebyshev ℝ (![1, 1] : Fin 2 → ℕ) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 1 := by
  rw [mvChebyshev_def, Fin.prod_univ_two]
  simp

/-- Concrete multi-index cardinality witness: there are `6` bivariate multi-indices of total degree
at most `2`. -/
theorem card_boundedDegreeMultiIndices_two_two :
    (boundedDegreeMultiIndices 2 2).card = 6 := by
  rw [card_boundedDegreeMultiIndices]
  decide

end MultivariateBasis

end Polynomial.Chebyshev
