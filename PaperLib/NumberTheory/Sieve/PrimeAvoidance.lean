module

public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder

import PaperLib.NumberTheory.Pretentious.Lipschitz
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution

/-!
# Multiplicative Prime-Factor Avoidance and Exponential-Moment Sieve Bounds

Defines the multiplicative weight `Nat.primePowWeight K u` assigning `u ^ ω_K(n)` to positive
integers `n` (where `ω_K(n) = ArithmeticFunction.cardDistinctFactorsIn K n`), develops its basic
evaluation, multiplicativity, unit-interval, and prime-avoidance indicator API, and deduces
explicit Hall--Tenenbaum--Mertens exponential-moment upper bounds on `[1, ⌊x⌋₊]`, the
Pollack--Pomerance prime-avoidance sieve bound (`u = 0`), and the exponential lower-tail bound for
`ω_K(n) < a` (`0 < u ≤ 1`), together with positive non-vacuity and negative sharpness witnesses.

## Main declarations

- `Nat.primePowWeight`, `Nat.primePowWeight_def`, `Nat.primePowWeight_zero`,
  `Nat.primePowWeight_one`, `Nat.primePowWeight_apply_of_ne_zero`, `Nat.primePowWeight_prime`,
  `Nat.primePowWeight_prime_pow`, `Nat.isMultiplicative_primePowWeight`,
  `Nat.primePowWeight_nonneg`, `Nat.primePowWeight_le_one`,
  `Nat.primePowWeight_zero_eq_ite_not_dvd`.
- `Nat.sum_Icc_pow_cardDistinctFactorsIn_le`: exponential-moment sieve bound
  `∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u ^ ArithmeticFunction.cardDistinctFactorsIn K n ≤
  (25 * Real.exp 24) * x * Real.exp (-(1 - u) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (1 / ·) p)`
  for `0 ≤ u ≤ 1` and `1 ≤ x`.
- `Nat.natCard_Icc_not_dvd_le`: `Decidable`-free Pollack--Pomerance prime-avoidance bound for
  `(Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ∀ p ∈ K, ¬ p ∣ n} : ℝ)`.
- `Nat.card_filter_Icc_not_dvd_le`, `Nat.exists_card_filter_Icc_not_dvd_proportion_le`: `Finset`
  prime-avoidance count bound and uniform proportion bound for `1 < x`.
- `Nat.card_filter_Icc_cardDistinctFactorsIn_lt_le`: exponential lower-tail bound for
  `ArithmeticFunction.cardDistinctFactorsIn K n < a` (`0 < u ≤ 1`, `1 ≤ x`).
- Positive and negative witnesses: `Nat.primePowWeight_two_half_six`,
  `Nat.primePowWeight_two_half_four`, `Nat.not_isCompletelyMultiplicative_primePowWeight_two_half`,
  `Nat.primePowWeight_four_zero_four_ne_ite`, `Nat.primePowWeight_empty_zero_zero_ne_ite`,
  `Nat.natCard_Icc_two_not_dvd_ten`, `Nat.sum_Icc_half_pow_cardDistinctFactorsIn_two_ten`,
  `Nat.card_filter_Icc_cardDistinctFactorsIn_two_three_ten`,
  `Nat.not_sum_Icc_pow_cardDistinctFactorsIn_le_neg`.

## References

* Aimin Guo, *Exceptional sets for compositions involving Euler's function,the divisor-sum
  function and Dedekind's function*, arXiv:2608.19972 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

section PrimePowWeight

/-- Multiplicative exponential weight `n ↦ u ^ ω_K(n)` on positive integers (vanishing at `0`),
where `ω_K(n) = ArithmeticFunction.cardDistinctFactorsIn K n` counts distinct prime factors of `n`
lying in `K`. -/
noncomputable def primePowWeight (K : Set ℕ) (u : ℝ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else u ^ ArithmeticFunction.cardDistinctFactorsIn K n
  map_zero' := by simp

/-- Definitional evaluation formula for `Nat.primePowWeight`. -/
theorem primePowWeight_def (K : Set ℕ) (u : ℝ) (n : ℕ) :
    primePowWeight K u n =
      if n = 0 then 0 else u ^ ArithmeticFunction.cardDistinctFactorsIn K n := rfl

/-- At `n = 0`, `Nat.primePowWeight K u` vanishes. -/
theorem primePowWeight_zero (K : Set ℕ) (u : ℝ) : primePowWeight K u 0 = 0 := by
  simp

/-- At `n = 1`, `Nat.primePowWeight K u` equals `1` (including at `u = 0`). -/
@[simp, grind =]
theorem primePowWeight_one (K : Set ℕ) (u : ℝ) : primePowWeight K u 1 = 1 := by
  simp [primePowWeight_def, ArithmeticFunction.cardDistinctFactorsIn_apply]

/-- For nonzero `n`, `Nat.primePowWeight K u n` equals `u ^ cardDistinctFactorsIn K n`. -/
theorem primePowWeight_apply_of_ne_zero (K : Set ℕ) (u : ℝ) {n : ℕ} (hn : n ≠ 0) :
    primePowWeight K u n = u ^ ArithmeticFunction.cardDistinctFactorsIn K n := by
  simp [primePowWeight_def, hn]

/-- At any prime `p`, `Nat.primePowWeight K u p` equals `u` when `p ∈ K` and `1` otherwise. -/
theorem primePowWeight_prime (K : Set ℕ) (u : ℝ) {p : ℕ} (hp : p.Prime) :
    primePowWeight K u p = K.mulIndicator (fun _ ↦ u) p := by
  rw [primePowWeight_apply_of_ne_zero K u hp.ne_zero,
    ArithmeticFunction.cardDistinctFactorsIn_apply_prime hp]
  by_cases hpK : p ∈ K <;> simp [hpK]

/-- At any prime power `p ^ k` with `k ≠ 0`, `Nat.primePowWeight K u (p ^ k)` depends only on
whether `p ∈ K`. -/
theorem primePowWeight_prime_pow (K : Set ℕ) (u : ℝ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    primePowWeight K u (p ^ k) = K.mulIndicator (fun _ ↦ u) p := by
  rw [primePowWeight_apply_of_ne_zero K u (pow_ne_zero k hp.ne_zero),
    ArithmeticFunction.cardDistinctFactorsIn_apply_prime_pow hp hk]
  by_cases hpK : p ∈ K <;> simp [hpK]

/-- For every `K : Set ℕ` and `u : ℝ`, `Nat.primePowWeight K u` is multiplicative. -/
theorem isMultiplicative_primePowWeight (K : Set ℕ) (u : ℝ) :
    (primePowWeight K u).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨primePowWeight_one K u, ?_⟩
  intro m n hm hn hmn
  rw [primePowWeight_apply_of_ne_zero K u (mul_ne_zero hm hn),
    primePowWeight_apply_of_ne_zero K u hm, primePowWeight_apply_of_ne_zero K u hn,
    ArithmeticFunction.cardDistinctFactorsIn_mul_of_coprime K hm hn hmn, pow_add]

/-- When `0 ≤ u`, `Nat.primePowWeight K u` is pointwise nonnegative. -/
theorem primePowWeight_nonneg (K : Set ℕ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ primePowWeight K u n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [primePowWeight_apply_of_ne_zero K u hn]
    exact pow_nonneg hu _

/-- When `0 ≤ u ≤ 1`, `Nat.primePowWeight K u` is pointwise bounded above by `1`. -/
theorem primePowWeight_le_one (K : Set ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    primePowWeight K u n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [primePowWeight_apply_of_ne_zero K u hn]
    exact pow_le_one₀ hu0 hu1

/-- When every element of `K` is prime and `n ≠ 0`, `Nat.primePowWeight K 0 n` is the indicator of
avoiding all divisors in `K`. -/
theorem primePowWeight_zero_eq_ite_not_dvd {K : Set ℕ} (hK : ∀ p ∈ K, p.Prime) {n : ℕ}
    (hn : n ≠ 0) [Decidable (∀ p ∈ K, ¬ p ∣ n)] :
    primePowWeight K 0 n = if ∀ p ∈ K, ¬ p ∣ n then 1 else 0 := by
  rw [primePowWeight_apply_of_ne_zero K 0 hn]
  have hzero : ArithmeticFunction.cardDistinctFactorsIn K n = 0 ↔ ∀ p ∈ K, ¬ p ∣ n := by
    rw [ArithmeticFunction.cardDistinctFactorsIn_apply, Finset.sum_eq_zero_iff]
    refine ⟨fun h p hpK hdvd ↦ ?_, fun h p hp ↦ ?_⟩
    · have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hK p hpK, hdvd, hn⟩
      simpa [hpK] using h p hp_mem
    · by_cases hpK : p ∈ K
      · exact absurd (Nat.dvd_of_mem_primeFactors hp) (h p hpK)
      · simp [hpK]
  by_cases hdiv : ∀ p ∈ K, ¬ p ∣ n
  · rw [ite_eq_left hdiv, hzero.mpr hdiv, pow_zero]
  · have hne : ArithmeticFunction.cardDistinctFactorsIn K n ≠ 0 := mt hzero.mp hdiv
    rw [ite_eq_right hdiv, zero_pow hne]

end PrimePowWeight

section ExponentialMomentSieve

private lemma primesInRange_zero_eq_primesLE {x : ℝ} (hx : 0 ≤ x) :
    Pretentious.primesInRange 0 x = Nat.primesLE ⌊x⌋₊ := by
  ext p
  rw [Pretentious.mem_primesInRange, Nat.mem_primesLE, Nat.le_floor_iff hx]
  exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨hpx, hp⟩, fun ⟨hpx, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, hpx⟩⟩

/-- Exponential-moment sieve upper bound: for any `K : Set ℕ`, `0 ≤ u ≤ 1`, and `1 ≤ x`,
`∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u ^ ArithmeticFunction.cardDistinctFactorsIn K n` is bounded by
`(25 * Real.exp 24) * x * Real.exp (-(1 - u) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (1 / ·) p)`.
-/
theorem sum_Icc_pow_cardDistinctFactorsIn_le (K : Set ℕ) {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u ^ ArithmeticFunction.cardDistinctFactorsIn K n ≤
      (25 * Real.exp 24) * x *
        Real.exp (-(1 - u) *
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u ^ ArithmeticFunction.cardDistinctFactorsIn K n =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, primePowWeight K u n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    exact (primePowWeight_apply_of_ne_zero K u hn0).symm
  rw [hlhs]
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hxfl : ⌊x⌋₊ = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hprimes : Nat.primesLE 1 = ∅ := by
      ext p
      simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false, not_and]
      intro hp1 hp_pr
      have := hp_pr.two_le
      omega
    rw [hxfl, Finset.Icc_self, Finset.sum_singleton, primePowWeight_one, hprimes, Finset.sum_empty,
      mul_zero, Real.exp_zero, mul_one]
    have hexp24 : (1 : ℝ) ≤ Real.exp 24 := Real.one_le_exp (by norm_num)
    nlinarith
  · have hht := Pretentious.sum_Icc_le_of_isMultiplicative_nonneg
      (isMultiplicative_primePowWeight K u) (primePowWeight_nonneg K hu0) zero_le_one
      (fun p k _ _ ↦ primePowWeight_le_one K hu0 hu1 (p ^ k)) hx2
    rw [primesInRange_zero_eq_primesLE (by linarith)] at hht
    have hsum_prime :
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, primePowWeight K u p / (p : ℝ) =
          (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) -
            (1 - u) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [primePowWeight_prime K u (Nat.mem_primesLE.mp hp).2]
      by_cases hpK : p ∈ K
      · simp only [hpK, Set.mulIndicator_of_mem, Set.indicator_of_mem]
        ring
      · simp only [hpK, not_false_eq_true, Set.mulIndicator_of_notMem, Set.indicator_of_notMem]
        ring
    have hmertens : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log x) + 23 := by
      have hm := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hx2)).2
      linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hexp_le :
        Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, primePowWeight K u p / (p : ℝ)) ≤
          Real.log x * Real.exp 23 *
            Real.exp (-(1 - u) *
              ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
      rw [hsum_prime, sub_eq_add_neg, neg_mul_eq_neg_mul]
      calc Real.exp ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) +
              -(1 - u) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p)
          ≤ Real.exp (Real.log (Real.log x) + 23 +
              -(1 - u) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) :=
            Real.exp_le_exp.mpr (by linarith [hmertens])
        _ = Real.exp (Real.log (Real.log x)) * Real.exp 23 *
              Real.exp (-(1 - u) *
                ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
            rw [Real.exp_add, Real.exp_add]
        _ = Real.log x * Real.exp 23 *
              Real.exp (-(1 - u) *
                ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
            rw [Real.exp_log hlogx]
    have hpref_nn : 0 ≤ (24 * (1 : ℝ) + 1) * Real.exp 1 * (x / Real.log x) := by positivity
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, primePowWeight K u n
        ≤ (24 * (1 : ℝ) + 1) * Real.exp 1 * (x / Real.log x) *
            Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, primePowWeight K u p / (p : ℝ)) := hht
      _ ≤ (24 * (1 : ℝ) + 1) * Real.exp 1 * (x / Real.log x) *
            (Real.log x * Real.exp 23 *
              Real.exp (-(1 - u) *
                ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p)) :=
          mul_le_mul_of_nonneg_left hexp_le hpref_nn
      _ = (25 * (Real.exp 1 * Real.exp 23)) * x *
            Real.exp (-(1 - u) *
              ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
          field_simp [hlogx.ne']
          ring
      _ = (25 * Real.exp 24) * x *
            Real.exp (-(1 - u) *
              ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
          rw [← Real.exp_add]
          norm_num

/-- Pollack--Pomerance prime-avoidance sieve bound without `Decidable` binders: for any set of
primes `K : Set ℕ` and any `x ≥ 1`, the number of integers `n ∈ [1, ⌊x⌋₊]` indivisible by every
`p ∈ K` is at most
`(25 * Real.exp 24) * x * Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (1 / ·) p)`. -/
theorem natCard_Icc_not_dvd_le (K : Set ℕ) (hK : ∀ p ∈ K, p.Prime) {x : ℝ} (hx : 1 ≤ x) :
    (Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ∀ p ∈ K, ¬ p ∣ n} : ℝ) ≤
      (25 * Real.exp 24) * x *
        Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ p ∈ K, ¬ p ∣ n)
  have hcard : Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ∀ p ∈ K, ¬ p ∣ n} = S.card := by
    rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [S])
  have hsum : (S.card : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (0 : ℝ) ^ ArithmeticFunction.cardDistinctFactorsIn K n := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [← primePowWeight_apply_of_ne_zero K 0 hn0, primePowWeight_zero_eq_ite_not_dvd hK hn0]
    split_ifs <;> simp
  rw [hcard, hsum]
  have hbd := sum_Icc_pow_cardDistinctFactorsIn_le K (u := 0) le_rfl zero_le_one hx
  simpa using hbd

/-- `Finset.filter` prime-avoidance sieve bound for any `DecidablePred` on `∀ p ∈ K, ¬ p ∣ n`. -/
theorem card_filter_Icc_not_dvd_le (K : Set ℕ) (hK : ∀ p ∈ K, p.Prime)
    [DecidablePred fun n : ℕ ↦ ∀ p ∈ K, ¬ p ∣ n] {x : ℝ} (hx : 1 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ p ∈ K, ¬ p ∣ n)).card : ℝ) ≤
      (25 * Real.exp 24) * x *
        Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
  have hcard : Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ∀ p ∈ K, ¬ p ∣ n} =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ p ∈ K, ¬ p ∣ n)).card := by
    rw [← Fintype.card_coe ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ p ∈ K, ¬ p ∣ n)),
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  rw [← hcard]
  exact natCard_Icc_not_dvd_le K hK hx

/-- Uniform existential proportion bound for prime avoidance across all prime sets `K` and
thresholds `1 < x`. -/
theorem exists_card_filter_Icc_not_dvd_proportion_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set ℕ), (∀ p ∈ K, p.Prime) →
      ∀ [DecidablePred fun n : ℕ ↦ ∀ p ∈ K, ¬ p ∣ n] {x : ℝ}, 1 < x →
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ p ∈ K, ¬ p ∣ n)).card : ℝ) / x ≤
          C * Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
  refine ⟨25 * Real.exp 24, by positivity, fun K hK _ x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  exact (div_le_iff₀ hx_pos).mpr <|
    (card_filter_Icc_not_dvd_le K hK hx.le).trans_eq (by ring)

/-- Exponential lower-tail sieve bound for `ArithmeticFunction.cardDistinctFactorsIn K n < a`: for
any `K : Set ℕ`, `a : ℕ`, `0 < u ≤ 1`, and `1 ≤ x`,
`((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactorsIn K n < a)).card` is
at most `(25 * Real.exp 24) * x * u⁻¹ ^ a * Real.exp (-(1 - u) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, ...)`
with weight `K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p`. -/
theorem card_filter_Icc_cardDistinctFactorsIn_lt_le (K : Set ℕ) (a : ℕ) {u x : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hx : 1 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ArithmeticFunction.cardDistinctFactorsIn K n < a)).card : ℝ) ≤
      (25 * Real.exp 24) * x * u⁻¹ ^ a *
        Real.exp (-(1 - u) *
          ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
  let F : Finset ℕ :=
    (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ArithmeticFunction.cardDistinctFactorsIn K n < a)
  have hua_pos : 0 < u ^ a := pow_pos hu0 a
  have hcard_sum : (F.card : ℝ) = ∑ _n ∈ F, (1 : ℝ) := by simp
  have hpt : (F.card : ℝ) ≤
      ∑ n ∈ F, u⁻¹ ^ a * u ^ ArithmeticFunction.cardDistinctFactorsIn K n := by
    rw [hcard_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hlt : ArithmeticFunction.cardDistinctFactorsIn K n < a := (Finset.mem_filter.mp hn).2
    have hpow : u ^ a ≤ u ^ ArithmeticFunction.cardDistinctFactorsIn K n :=
      pow_le_pow_of_le_one hu0.le hu1 hlt.le
    calc (1 : ℝ) = u⁻¹ ^ a * u ^ a := by rw [inv_pow, inv_mul_cancel₀ hua_pos.ne']
      _ ≤ u⁻¹ ^ a * u ^ ArithmeticFunction.cardDistinctFactorsIn K n :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  calc (F.card : ℝ)
      ≤ ∑ n ∈ F, u⁻¹ ^ a * u ^ ArithmeticFunction.cardDistinctFactorsIn K n := hpt
    _ = u⁻¹ ^ a * ∑ n ∈ F, u ^ ArithmeticFunction.cardDistinctFactorsIn K n :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ u⁻¹ ^ a * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, u ^ ArithmeticFunction.cardDistinctFactorsIn K n :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity)
          (by positivity)
    _ ≤ u⁻¹ ^ a * ((25 * Real.exp 24) * x *
          Real.exp (-(1 - u) *
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_pow_cardDistinctFactorsIn_le K hu0.le hu1 hx)
          (by positivity)
    _ = (25 * Real.exp 24) * x * u⁻¹ ^ a *
          Real.exp (-(1 - u) *
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by ring

end ExponentialMomentSieve

section Witnesses

private lemma cardDistinctFactorsIn_coe_finset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.cardDistinctFactorsIn (S : Set ℕ) n = (S.filter (· ∣ n)).card := by
  classical
  rw [ArithmeticFunction.cardDistinctFactorsIn_eq_card_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_coe, Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨_, hpn, _⟩, hpS⟩ ↦ ⟨hpS, hpn⟩,
    fun ⟨hpS, hpn⟩ ↦ ⟨⟨hS p hpS, hpn, hn⟩, hpS⟩⟩

private lemma cardDistinctFactorsIn_two_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.cardDistinctFactorsIn ({2} : Set ℕ) n = if 2 ∣ n then 1 else 0 := by
  have h := cardDistinctFactorsIn_coe_finset (S := ({2} : Finset ℕ))
    (fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; exact Nat.prime_two) hn
  rw [Finset.coe_singleton] at h
  rw [h]
  by_cases h2 : 2 ∣ n
  · simp [Finset.filter_singleton, h2]
  · simp [Finset.filter_singleton, h2]

private lemma cardDistinctFactorsIn_two_three_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.cardDistinctFactorsIn ({2, 3} : Set ℕ) n =
      (if 2 ∣ n then 1 else 0) + (if 3 ∣ n then 1 else 0) := by
  have h := cardDistinctFactorsIn_coe_finset (S := ({2, 3} : Finset ℕ))
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three) hn
  rw [Finset.coe_insert, Finset.coe_singleton] at h
  rw [h, Finset.card_filter, Finset.sum_pair (by decide)]

/-- Positive evaluation witness: `Nat.primePowWeight {2} (1 / 2) 6 = 1 / 2`. -/
theorem primePowWeight_two_half_six : primePowWeight ({2} : Set ℕ) (1 / 2) 6 = 1 / 2 := by
  rw [primePowWeight_apply_of_ne_zero _ _ (by decide),
    cardDistinctFactorsIn_two_of_ne_zero (by decide)]
  norm_num

/-- Prime-power evaluation witness: `Nat.primePowWeight {2} (1 / 2) 4 = 1 / 2`. -/
theorem primePowWeight_two_half_four : primePowWeight ({2} : Set ℕ) (1 / 2) 4 = 1 / 2 := by
  have h4 : primePowWeight ({2} : Set ℕ) (1 / 2) (2 ^ 2) = 1 / 2 := by
    rw [primePowWeight_prime_pow ({2} : Set ℕ) (1 / 2) Nat.prime_two (by decide)]
    simp
  simpa using h4

/-- Separation witness: `Nat.primePowWeight {2} (1 / 2)` is multiplicative
(`Nat.isMultiplicative_primePowWeight`) yet not completely multiplicative
(`w(2 * 2) = 1 / 2 ≠ 1 / 4 = w(2) * w(2)`). -/
theorem not_isCompletelyMultiplicative_primePowWeight_two_half :
    ¬ (primePowWeight ({2} : Set ℕ) (1 / 2)).IsCompletelyMultiplicative := by
  intro h
  have hmul := h.map_mul 2 2
  rw [show (2 : ℕ) * 2 = 4 by norm_num, primePowWeight_two_half_four,
    primePowWeight_prime ({2} : Set ℕ) (1 / 2) Nat.prime_two] at hmul
  norm_num at hmul

/-- Sharpness witness for `Nat.primePowWeight_zero_eq_ite_not_dvd`: removing primality of
`K` (`K = {4}`) breaks the avoidance-indicator formula at `n = 4`. -/
theorem primePowWeight_four_zero_four_ne_ite [Decidable (∀ p ∈ ({4} : Set ℕ), ¬ p ∣ 4)] :
    primePowWeight ({4} : Set ℕ) 0 4 ≠ if ∀ p ∈ ({4} : Set ℕ), ¬ p ∣ 4 then 1 else 0 := by
  have h1 : primePowWeight ({4} : Set ℕ) 0 (2 ^ 2) = 1 := by
    rw [primePowWeight_prime_pow ({4} : Set ℕ) 0 Nat.prime_two (by decide)]
    simp
  have h1' : primePowWeight ({4} : Set ℕ) 0 4 = 1 := by simpa using h1
  have h2 : ¬ ∀ p ∈ ({4} : Set ℕ), ¬ p ∣ 4 := fun h ↦ h 4 (by simp) (dvd_refl 4)
  rw [h1', ite_eq_right h2]
  norm_num

/-- Sharpness witness for `Nat.primePowWeight_zero_eq_ite_not_dvd`: `n ≠ 0` is essential since
`primePowWeight ∅ 0 0 = 0 ≠ 1`. -/
theorem primePowWeight_empty_zero_zero_ne_ite [Decidable (∀ p ∈ (∅ : Set ℕ), ¬ p ∣ 0)] :
    primePowWeight ∅ 0 0 ≠ if ∀ p ∈ (∅ : Set ℕ), ¬ p ∣ 0 then 1 else 0 := by
  simp

/-- Positive non-vacuity witness for `Nat.natCard_Icc_not_dvd_le` at `K = {2}` and `x = 10`
(`u = 0`), giving exact count `5`. -/
theorem natCard_Icc_two_not_dvd_ten :
    Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊(10 : ℝ)⌋₊ ∧ ∀ p ∈ ({2} : Set ℕ), ¬ p ∣ n} = 5 := by
  have hfl : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  rw [hfl]
  have heq : Nat.card {n : ℕ // n ∈ Finset.Icc 1 10 ∧ ∀ p ∈ ({2} : Set ℕ), ¬ p ∣ n} =
      ((Finset.Icc 1 10).filter (fun n ↦ ¬ 2 ∣ n)).card := by
    rw [← Fintype.card_coe ((Finset.Icc 1 10).filter (fun n ↦ ¬ 2 ∣ n)),
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  rw [heq]
  decide

/-- Positive evaluation witness for `Nat.sum_Icc_pow_cardDistinctFactorsIn_le` at `K = {2}`,
`x = 10`, and `u = 1 / 2`, contrasting `15 / 2` with the `u = 0` count `5`. -/
theorem sum_Icc_half_pow_cardDistinctFactorsIn_two_ten :
    ∑ n ∈ Finset.Icc 1 ⌊(10 : ℝ)⌋₊,
      (1 / 2 : ℝ) ^ ArithmeticFunction.cardDistinctFactorsIn ({2} : Set ℕ) n = 15 / 2 := by
  have hfl : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  rw [hfl]
  have heq : ∑ n ∈ Finset.Icc 1 10,
      (1 / 2 : ℝ) ^ ArithmeticFunction.cardDistinctFactorsIn ({2} : Set ℕ) n =
      ∑ n ∈ Finset.Icc 1 10, (1 / 2 : ℝ) ^ (if 2 ∣ n then 1 else 0) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [cardDistinctFactorsIn_two_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)]
  rw [heq]
  norm_num [Finset.sum_Icc_succ_top]

/-- Positive witness for `Nat.card_filter_Icc_cardDistinctFactorsIn_lt_le` at `K = {2, 3}`,
`a = 2`, and `x = 10`, where `9` integers have fewer than `2` prime factors in `{2, 3}`. -/
theorem card_filter_Icc_cardDistinctFactorsIn_two_three_ten :
    ((Finset.Icc 1 ⌊(10 : ℝ)⌋₊).filter
      (fun n ↦ ArithmeticFunction.cardDistinctFactorsIn ({2, 3} : Set ℕ) n < 2)).card = 9 := by
  have hfl : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  rw [hfl]
  have hfilt : (Finset.Icc 1 10).filter
      (fun n ↦ ArithmeticFunction.cardDistinctFactorsIn ({2, 3} : Set ℕ) n < 2) =
      (Finset.Icc 1 10).filter (fun n ↦ ¬ (2 ∣ n ∧ 3 ∣ n)) := by
    ext n
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hn, hlt⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hnot⟩ ↦ ⟨hn, ?_⟩⟩
    · rw [cardDistinctFactorsIn_two_three_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)] at hlt
      by_contra h23
      simp [h23.1, h23.2] at hlt
    · rw [cardDistinctFactorsIn_two_three_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)]
      by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;> simp [h2, h3] at hnot ⊢
  rw [hfilt]
  decide

/-- Sharpness witness for `Nat.sum_Icc_pow_cardDistinctFactorsIn_le`: omitting `0 ≤ u` fails at
`K = {2, 3}`, `x = 6`, and `u = -30` (`812 > 150 * Real.exp (24 - 155 / 6)`). -/
theorem not_sum_Icc_pow_cardDistinctFactorsIn_le_neg :
    ¬ (∑ n ∈ Finset.Icc 1 ⌊(6 : ℝ)⌋₊,
          (-30 : ℝ) ^ ArithmeticFunction.cardDistinctFactorsIn ({2, 3} : Set ℕ) n ≤
        (25 * Real.exp 24) * 6 *
          Real.exp (-(1 - (-30 : ℝ)) *
            ∑ p ∈ Nat.primesLE ⌊(6 : ℝ)⌋₊,
              ({2, 3} : Set ℕ).indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p)) := by
  have hfl : ⌊(6 : ℝ)⌋₊ = 6 := by norm_num
  have hpr : Nat.primesLE 6 = {2, 3, 5} := by decide
  rw [hfl, hpr]
  have hlhs : ∑ n ∈ Finset.Icc 1 6,
      (-30 : ℝ) ^ ArithmeticFunction.cardDistinctFactorsIn ({2, 3} : Set ℕ) n = 812 := by
    have heq : ∑ n ∈ Finset.Icc 1 6,
        (-30 : ℝ) ^ ArithmeticFunction.cardDistinctFactorsIn ({2, 3} : Set ℕ) n =
        ∑ n ∈ Finset.Icc 1 6,
          (-30 : ℝ) ^ ((if 2 ∣ n then 1 else 0) + (if 3 ∣ n then 1 else 0)) :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [cardDistinctFactorsIn_two_three_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)]
    rw [heq]
    norm_num [Finset.sum_Icc_succ_top]
  have hrhs_sum : ∑ p ∈ ({2, 3, 5} : Finset ℕ),
      ({2, 3} : Set ℕ).indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p = 5 / 6 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h2 : (2 : ℕ) ∈ ({2, 3} : Set ℕ) := by simp
    have h3 : (3 : ℕ) ∈ ({2, 3} : Set ℕ) := by simp
    have h5 : (5 : ℕ) ∉ ({2, 3} : Set ℕ) := by simp
    simp only [h2, h3, h5, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true]
    norm_num
  rw [hlhs, hrhs_sum]
  have hexp_le : Real.exp (-(1 - (-30 : ℝ)) * (5 / 6)) ≤ Real.exp (-24) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hexp_mul : Real.exp 24 * Real.exp (-24) = 1 := by
    rw [← Real.exp_add]
    simp
  have hbd : (25 * Real.exp 24) * 6 * Real.exp (-(1 - (-30 : ℝ)) * (5 / 6)) ≤
      (25 * Real.exp 24) * 6 * Real.exp (-24) :=
    mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have heq150 : (25 * Real.exp 24) * 6 * Real.exp (-24) = 150 := by
    calc (25 * Real.exp 24) * 6 * Real.exp (-24)
        = 150 * (Real.exp 24 * Real.exp (-24)) := by ring
      _ = 150 := by rw [hexp_mul, mul_one]
  linarith

end Witnesses

end Nat
