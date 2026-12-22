module

public import PaperLib.NumberTheory.ArithmeticFunction.ProgressionPrimeCount
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Halberstam's Second Moment and Reciprocal-Prime Weighted Moments of $\omega(p - 1)$

This module develops two reusable families of unconditional moment estimates for the number of
distinct prime factors $\omega(p - 1)$ (`ArithmeticFunction.cardDistinctFactors (p - 1)`) over
shifted primes, powered by the full-moduli Bombieri–Vinogradov theorem for progression prime
counts in `PaperLib.NumberTheory.ArithmeticFunction.ProgressionPrimeCount`:

1. **Halberstam's second moment for $\omega(p - 1)$**: defines the truncated prime-factor count
   `ArithmeticFunction.shiftedOmegaTrunc` and the shifted prime reciprocal sum
   `ArithmeticFunction.shiftedPrimeRecipSum`, proves the exact first and second moment identities
   in terms of `Nat.primeCountingMod`, and establishes the unconditional
   $O(T \log \log T / \log T)$ variance bound for $\omega(p - 1) - \log \log T$ over $p \le T$.
2. **Reciprocal-prime weighted first and second moments**: combines dyadic decomposition, Abel
   summation, and Bombieri–Vinogradov to prove $O(\log \log x)$ and $O((\log \log x)^2)$ bounds
   for the $1/p$-weighted first and second moments of $\omega(p - 1) - \log \log p$ over primes
   $3 \le p \le x$ under standard Lean axioms.

## Main declarations

- `ArithmeticFunction.shiftedOmegaTrunc`, `ArithmeticFunction.shiftedOmegaTrunc_def`,
  `ArithmeticFunction.shiftedOmegaTrunc_zero`, `ArithmeticFunction.shiftedOmegaTrunc_one`,
  `ArithmeticFunction.shiftedOmegaTrunc_two`, `ArithmeticFunction.shiftedOmegaTrunc_of_lt_two`,
  `ArithmeticFunction.shiftedOmegaTrunc_le_cardDistinctFactors`,
  `ArithmeticFunction.shiftedOmegaTrunc_mono`,
  `ArithmeticFunction.shiftedOmegaTrunc_three_seven`,
  `ArithmeticFunction.shiftedOmegaTrunc_two_seven`.
- `ArithmeticFunction.cardDistinctFactors_sub_shiftedOmegaTrunc_lt`,
  `ArithmeticFunction.cardDistinctFactors_sub_shiftedOmegaTrunc_le_four`,
  `ArithmeticFunction.sum_primesLE_shiftedOmegaTrunc`,
  `ArithmeticFunction.sum_primesLE_shiftedOmegaTrunc_sq`.
- `ArithmeticFunction.shiftedPrimeRecipSum`, `ArithmeticFunction.shiftedPrimeRecipSum_def`,
  `ArithmeticFunction.shiftedPrimeRecipSum_nonneg`,
  `ArithmeticFunction.shiftedPrimeRecipSum_mono`,
  `ArithmeticFunction.mertensSecondSum_le_shiftedPrimeRecipSum`,
  `ArithmeticFunction.shiftedPrimeRecipSum_sub_mertensSecondSum_le_one`,
  `ArithmeticFunction.abs_shiftedPrimeRecipSum_sub_log_log_le`,
  `ArithmeticFunction.exists_sum_primesLE_omega_sub_one_sub_log_log_sq_le`.
- `ArithmeticFunction.exists_abs_sum_primesLE_omega_sub_one_sub_log_log_div_le`,
  `ArithmeticFunction.exists_sum_primesLE_omega_sub_one_sub_log_log_sq_div_le`.

## References

* Sudhir Pujahari, Punya Plaban Satpathy, *Erdős-Kac type theorem for the number of scattering
  geodesics on modular surface*, arXiv:2506.07474 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory

namespace ArithmeticFunction

/-! ### Part 1: Halberstam's second moment for `ω(p - 1)` on `p ≤ T` -/

/-- Number of distinct prime factors $q \le z$ of $p - 1$. -/
noncomputable def shiftedOmegaTrunc (z : ℝ) (p : ℕ) : ℕ :=
  ((p - 1).primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ z)).card

/-- Definitional formula for `ArithmeticFunction.shiftedOmegaTrunc`. -/
theorem shiftedOmegaTrunc_def (z : ℝ) (p : ℕ) :
    shiftedOmegaTrunc z p = ((p - 1).primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ z)).card := by rfl

/-- At $p = 0$, `ArithmeticFunction.shiftedOmegaTrunc` vanishes. -/
@[simp, grind =]
theorem shiftedOmegaTrunc_zero (z : ℝ) : shiftedOmegaTrunc z 0 = 0 := by
  simp [shiftedOmegaTrunc_def]

/-- At $p = 1$, `ArithmeticFunction.shiftedOmegaTrunc` vanishes. -/
@[simp, grind =]
theorem shiftedOmegaTrunc_one (z : ℝ) : shiftedOmegaTrunc z 1 = 0 := by
  simp [shiftedOmegaTrunc_def]

/-- At $p = 2$, `ArithmeticFunction.shiftedOmegaTrunc` vanishes. -/
@[simp, grind =]
theorem shiftedOmegaTrunc_two (z : ℝ) : shiftedOmegaTrunc z 2 = 0 := by
  simp [shiftedOmegaTrunc_def]

/-- For cutoff $z < 2$, `ArithmeticFunction.shiftedOmegaTrunc z p` vanishes. -/
theorem shiftedOmegaTrunc_of_lt_two {z : ℝ} (hz : z < 2) (p : ℕ) : shiftedOmegaTrunc z p = 0 := by
  rw [shiftedOmegaTrunc_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq; push Not
  exact hz.trans_le (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le)

/-- `ArithmeticFunction.shiftedOmegaTrunc z p` is bounded above by $\omega(p - 1)$. -/
theorem shiftedOmegaTrunc_le_cardDistinctFactors (z : ℝ) (p : ℕ) :
    shiftedOmegaTrunc z p ≤ cardDistinctFactors (p - 1) := by
  rw [shiftedOmegaTrunc_def, cardDistinctFactors_eq_card_primeFactors]
  exact Finset.card_filter_le _ _

/-- Monotonicity of `ArithmeticFunction.shiftedOmegaTrunc` in the real cutoff $z$. -/
theorem shiftedOmegaTrunc_mono {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) (p : ℕ) :
    shiftedOmegaTrunc z₁ p ≤ shiftedOmegaTrunc z₂ p := by
  rw [shiftedOmegaTrunc_def, shiftedOmegaTrunc_def]
  exact Finset.card_le_card fun q hq ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.trans hz⟩

/-- Concrete witness: $7 - 1 = 6 = 2 \cdot 3$ has `2` distinct prime factors $\le 3$. -/
theorem shiftedOmegaTrunc_three_seven : shiftedOmegaTrunc 3 7 = 2 := by
  rw [shiftedOmegaTrunc_def]
  have hset : ((7 - 1 : ℕ).primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ 3)) = {2, 3} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hq, hq3⟩ ↦ ?_, ?_⟩
    · have h2 := (Nat.prime_of_mem_primeFactors hq).two_le
      have hle : q ≤ 3 := by exact_mod_cast hq3
      omega
    · rintro (rfl | rfl) <;> refine ⟨Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩,
        by norm_num⟩
  rw [hset]; decide

/-- Concrete witness: $7 - 1 = 6$ has `1` distinct prime factor $\le 2$. -/
theorem shiftedOmegaTrunc_two_seven : shiftedOmegaTrunc 2 7 = 1 := by
  rw [shiftedOmegaTrunc_def]
  have hset : ((7 - 1 : ℕ).primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ 2)) = {2} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hq, hq2⟩ ↦ ?_, ?_⟩
    · have h2 := (Nat.prime_of_mem_primeFactors hq).two_le
      have hq2' : q ≤ 2 := by exact_mod_cast hq2
      omega
    · rintro rfl
      exact ⟨Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩, by norm_num⟩
  rw [hset]; decide

/-- Tail bound: for prime $p \le z^k$ with $z > 1$, fewer than $k$ distinct prime factors of
$p - 1$ exceed $z$. -/
theorem cardDistinctFactors_sub_shiftedOmegaTrunc_lt {z : ℝ} {p k : ℕ} (hp : p.Prime)
    (hz : 1 < z) (hpz : (p : ℝ) ≤ z ^ k) :
    cardDistinctFactors (p - 1) - shiftedOmegaTrunc z p < k := by
  let U : Finset ℕ := (p - 1).primeFactors.filter (fun q : ℕ ↦ ¬ (q : ℝ) ≤ z)
  have hcard_eq : cardDistinctFactors (p - 1) = shiftedOmegaTrunc z p + U.card := by
    rw [cardDistinctFactors_eq_card_primeFactors, shiftedOmegaTrunc_def]
    simpa only [Finset.card_eq_sum_ones] using
      (Finset.sum_filter_add_sum_filter_not (p - 1).primeFactors (fun q : ℕ ↦ (q : ℝ) ≤ z)
        (fun _ ↦ 1)).symm
  rw [show cardDistinctFactors (p - 1) - shiftedOmegaTrunc z p = U.card by omega]
  have hprod_le : z ^ U.card ≤ ((p - 1 : ℕ) : ℝ) := calc
    z ^ U.card = ∏ _q ∈ U, z := by simp
    _ ≤ ∏ q ∈ U, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun q hq ↦
        (not_le.mp (Finset.mem_filter.mp hq).2).le
    _ = ((∏ q ∈ U, q : ℕ) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
          ((Finset.prod_dvd_prod_of_subset U (p - 1).primeFactors id
            (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd (p - 1)))
  have hp1_lt : ((p - 1 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.sub_lt hp.pos one_pos
  exact (pow_lt_pow_iff_right₀ hz).mp ((hprod_le.trans_lt hp1_lt).trans_le hpz)

/-- Specialization of `cardDistinctFactors_sub_shiftedOmegaTrunc_lt` at $k = 5$: for prime
$p \le z^5$ with $z > 1$, $\omega(p - 1) - \omega_z(p - 1) \le 4$. -/
theorem cardDistinctFactors_sub_shiftedOmegaTrunc_le_four {z : ℝ} {p : ℕ} (hp : p.Prime)
    (hz : 1 < z) (hpz : (p : ℝ) ≤ z ^ 5) :
    cardDistinctFactors (p - 1) - shiftedOmegaTrunc z p ≤ 4 :=
  Nat.lt_succ_iff.mp (cardDistinctFactors_sub_shiftedOmegaTrunc_lt hp hz hpz)

private lemma filter_primeFactors_le_eq {p : ℕ} (hp : p.Prime) (z : ℝ) :
    (p - 1).primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ z) =
      (Nat.primesLE ⌊z⌋₊).filter (fun q ↦ q ∣ p - 1) := by
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  ext q; simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, ne_eq, hp1,
    not_false_eq_true, and_true]
  refine ⟨fun ⟨⟨hq, hdvd⟩, hqz⟩ ↦
      ⟨⟨(Nat.le_floor_iff ((Nat.cast_nonneg q).trans hqz)).mpr hqz, hq⟩, hdvd⟩,
    fun ⟨⟨hqz, hq⟩, hdvd⟩ ↦ ⟨⟨hq, hdvd⟩, (Nat.le_floor_iff ?_).mp hqz⟩⟩
  by_contra hneg; rw [Nat.floor_of_nonpos (not_le.mp hneg).le] at hqz
  have := hq.two_le; omega

private lemma card_primesLE_filter_dvd_sub_one (T : ℝ) (d : ℕ) :
    ((Nat.primesLE ⌊T⌋₊).filter (fun p ↦ d ∣ p - 1)).card = Nat.primeCountingMod T d 1 := by
  rw [Nat.primeCountingMod_one_right, Nat.primesCongrOne_def]
  congr 1; ext p; simp only [Finset.mem_filter, Nat.mem_primesLE]
  exact ⟨fun ⟨⟨hpT, hp⟩, hdvd⟩ ↦ ⟨⟨hpT, hp⟩,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp, hdvd⟩).modEq⟩,
    fun ⟨⟨hpT, hp⟩, hmod⟩ ↦ ⟨⟨hpT, hp⟩,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
        (Nat.isPrimeCongrOne_iff.mpr ⟨hp, hmod⟩)).2⟩⟩

/-- Exact first-moment identity:
$\sum_{p \le T} \omega_z(p - 1) = \sum_{q \le z} \pi(T; q, 1)$. -/
theorem sum_primesLE_shiftedOmegaTrunc (T z : ℝ) :
    ∑ p ∈ Nat.primesLE ⌊T⌋₊, shiftedOmegaTrunc z p =
      ∑ q ∈ Nat.primesLE ⌊z⌋₊, Nat.primeCountingMod T q 1 := by
  calc ∑ p ∈ Nat.primesLE ⌊T⌋₊, shiftedOmegaTrunc z p
      = ∑ p ∈ Nat.primesLE ⌊T⌋₊, ∑ q ∈ Nat.primesLE ⌊z⌋₊, if q ∣ p - 1 then 1 else 0 :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [shiftedOmegaTrunc_def, filter_primeFactors_le_eq (Nat.prime_of_mem_primesLE hp),
            Finset.card_filter]
    _ = ∑ q ∈ Nat.primesLE ⌊z⌋₊, ∑ p ∈ Nat.primesLE ⌊T⌋₊, if q ∣ p - 1 then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ q ∈ Nat.primesLE ⌊z⌋₊, Nat.primeCountingMod T q 1 :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [← Finset.card_filter, card_primesLE_filter_dvd_sub_one]

/-- Exact second-moment identity:
$\sum_{p \le T} \omega_z(p - 1)^2 = \sum_{q \le z} \pi(T; q, 1) +
\sum_{q_1 \ne q_2 \le z} \pi(T; q_1 q_2, 1)$. -/
theorem sum_primesLE_shiftedOmegaTrunc_sq (T z : ℝ) :
    ∑ p ∈ Nat.primesLE ⌊T⌋₊, (shiftedOmegaTrunc z p) ^ 2 =
      (∑ q ∈ Nat.primesLE ⌊z⌋₊, Nat.primeCountingMod T q 1) +
        ∑ q₁ ∈ Nat.primesLE ⌊z⌋₊, ∑ q₂ ∈ (Nat.primesLE ⌊z⌋₊).erase q₁,
          Nat.primeCountingMod T (q₁ * q₂) 1 := by
  have hsq : ∀ p ∈ Nat.primesLE ⌊T⌋₊, (shiftedOmegaTrunc z p) ^ 2 =
      shiftedOmegaTrunc z p +
        ∑ q₁ ∈ Nat.primesLE ⌊z⌋₊, ∑ q₂ ∈ (Nat.primesLE ⌊z⌋₊).erase q₁,
          if q₁ * q₂ ∣ p - 1 then 1 else 0 := by
    intro p hp
    let S := (Nat.primesLE ⌊z⌋₊).filter (fun q ↦ q ∣ p - 1)
    have hcard : shiftedOmegaTrunc z p = S.card := by
      rw [shiftedOmegaTrunc_def, filter_primeFactors_le_eq (Nat.prime_of_mem_primesLE hp)]
    have hdiag : S.card ^ 2 = S.card + ∑ q₁ ∈ S, ∑ q₂ ∈ S.erase q₁, (1 : ℕ) := by
      rw [sq, Finset.card_eq_sum_ones, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q₁ hq₁ ↦ by
        simp only [mul_one, Finset.add_sum_erase S (fun _ ↦ (1 : ℕ)) hq₁]
    rw [hcard, hdiag]; congr 1
    change ∑ q₁ ∈ (Nat.primesLE ⌊z⌋₊).filter (fun q ↦ q ∣ p - 1),
      ∑ q₂ ∈ S.erase q₁, (1 : ℕ) = _
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
    by_cases h1 : q₁ ∣ p - 1
    · rw [ite_eq_left h1]
      have hser : S.erase q₁ =
          ((Nat.primesLE ⌊z⌋₊).erase q₁).filter (fun q₂ ↦ q₁ * q₂ ∣ p - 1) := by
        ext q₂; simp only [S, Finset.mem_erase, Finset.mem_filter]
        exact ⟨fun ⟨hne, hq₂, h2⟩ ↦ ⟨⟨hne, hq₂⟩,
            ((Nat.coprime_primes (Nat.prime_of_mem_primesLE hq₁)
              (Nat.prime_of_mem_primesLE hq₂)).mpr hne.symm).mul_dvd_of_dvd_of_dvd h1 h2⟩,
          fun ⟨⟨hne, hq₂⟩, hmul⟩ ↦ ⟨hne, hq₂, dvd_of_mul_left_dvd hmul⟩⟩
      rw [hser, Finset.sum_filter]
    · rw [ite_eq_right h1]
      exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hmul ↦
        h1 (dvd_of_mul_right_dvd hmul)).symm
  rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, sum_primesLE_shiftedOmegaTrunc]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q₂ _ ↦ by
    rw [← Finset.card_filter, card_primesLE_filter_dvd_sub_one]

/-- Shifted prime reciprocal sum $M(z) = \sum_{q \le z} \frac{1}{q - 1}$ over primes $q \le z$. -/
noncomputable def shiftedPrimeRecipSum (z : ℝ) : ℝ :=
  ∑ q ∈ Nat.primesLE ⌊z⌋₊, ((q : ℝ) - 1)⁻¹

/-- Definitional formula for `ArithmeticFunction.shiftedPrimeRecipSum`. -/
theorem shiftedPrimeRecipSum_def (z : ℝ) :
    shiftedPrimeRecipSum z = ∑ q ∈ Nat.primesLE ⌊z⌋₊, ((q : ℝ) - 1)⁻¹ := by rfl

/-- Nonnegativity of `ArithmeticFunction.shiftedPrimeRecipSum`. -/
theorem shiftedPrimeRecipSum_nonneg (z : ℝ) : 0 ≤ shiftedPrimeRecipSum z := by
  rw [shiftedPrimeRecipSum_def]
  exact Finset.sum_nonneg fun q hq ↦ inv_nonneg.mpr <| by
    have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
    linarith

/-- Monotonicity of `ArithmeticFunction.shiftedPrimeRecipSum` on `ℝ`. -/
theorem shiftedPrimeRecipSum_mono : Monotone shiftedPrimeRecipSum := fun _ _ hxy ↦ by
  rw [shiftedPrimeRecipSum_def, shiftedPrimeRecipSum_def]
  exact sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hxy)) fun q hq _ ↦
    inv_nonneg.mpr <| by
      have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
      linarith

/-- Lower comparison `EulerProduct.mertensSecondSum z ≤ shiftedPrimeRecipSum z`. -/
theorem mertensSecondSum_le_shiftedPrimeRecipSum (z : ℝ) :
    EulerProduct.mertensSecondSum z ≤ shiftedPrimeRecipSum z := by
  rw [EulerProduct.mertensSecondSum_eq, shiftedPrimeRecipSum_def]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
  rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)

/-- Telescoping upper comparison `shiftedPrimeRecipSum z - mertensSecondSum z ≤ 1`. -/
theorem shiftedPrimeRecipSum_sub_mertensSecondSum_le_one (z : ℝ) :
    shiftedPrimeRecipSum z - EulerProduct.mertensSecondSum z ≤ 1 := by
  rw [shiftedPrimeRecipSum_def, EulerProduct.mertensSecondSum_eq, ← Finset.sum_sub_distrib]
  have hsub : Nat.primesLE ⌊z⌋₊ ⊆ Finset.Icc 2 ⌊z⌋₊ := fun q hq ↦
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hq).two_le, Nat.le_of_mem_primesLE hq⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ ?_).trans ?_
  · have : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [one_div, sub_nonneg]; exact inv_anti₀ (by linarith) (by linarith)
  · rcases Nat.eq_zero_or_pos ⌊z⌋₊ with h0 | hpos
    · rw [h0]; simp
    · have htel : ∀ k : ℕ, 1 ≤ k →
          (∑ n ∈ Finset.Icc 2 k, (((n : ℝ) - 1)⁻¹ - 1 / (n : ℝ))) = 1 - 1 / (k : ℝ) :=
        Nat.le_induction (by norm_num) fun k hk ih ↦ by
          rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; rw [one_div]; ring
      rw [htel ⌊z⌋₊ hpos]; linarith [show (0 : ℝ) ≤ 1 / (⌊z⌋₊ : ℝ) by positivity]

/-- Quantitative Mertens approximation for `ArithmeticFunction.shiftedPrimeRecipSum`: for all
$z \ge 2$, $|M(z) - \log \log z| \le |B| + 31$, with $B$ the Meissel–Mertens constant. -/
theorem abs_shiftedPrimeRecipSum_sub_log_log_le {z : ℝ} (hz : 2 ≤ z) :
    |shiftedPrimeRecipSum z - Real.log (Real.log z)| ≤
      |EulerProduct.meisselMertensConstant| + 31 := by
  have hmert :=
    abs_le.mp (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hz)
  have hlogz : (1 / 2 : ℝ) ≤ Real.log z :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two hz)
  have h15 : 15 / Real.log z ≤ 30 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [abs_le]; constructor <;> linarith [mertensSecondSum_le_shiftedPrimeRecipSum z,
    shiftedPrimeRecipSum_sub_mertensSecondSum_le_one z,
    neg_abs_le EulerProduct.meisselMertensConstant,
    le_abs_self EulerProduct.meisselMertensConstant]

private lemma logIntegral_le_four_mul_div_log {x : ℝ} (hx : 4 ≤ x) :
    TauCeti.Real.logIntegral x ≤ 4 * x / Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsq2 : 2 ≤ Real.sqrt x := by
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] using Real.sqrt_le_sqrt hx
  have hsq_le : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hsplit : TauCeti.Real.logIntegral x = (∫ t in (2 : ℝ)..Real.sqrt x, (Real.log t)⁻¹) +
      ∫ t in Real.sqrt x..x, (Real.log t)⁻¹ := by
    rw [TauCeti.Real.logIntegral_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (by simpa using TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith))
      (by simpa using
        TauCeti.Real.intervalIntegrable_inv_log_pow 1 (by linarith) (by linarith))).symm
  have hlog_sq : Real.log x ≤ Real.sqrt x := by
    have h1 := Real.log_le_sub_one_of_pos (half_pos (Real.sqrt_pos.mpr hx_pos))
    rw [Real.log_div (Real.sqrt_pos.mpr hx_pos).ne' two_ne_zero, Real.log_sqrt hx_pos.le] at h1
    linarith [Real.log_two_lt_d9]
  have hsq_div : Real.sqrt x ≤ x / Real.log x := by
    rw [le_div_iff₀ hlogx]
    exact (mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg x)).trans_eq
      (Real.mul_self_sqrt hx_pos.le)
  have hb₁ : (∫ t in (2 : ℝ)..Real.sqrt x, (Real.log t)⁻¹) ≤ 2 * x / Real.log x := by
    refine (by simpa using TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two hsq2 :
      _ ≤ (Real.sqrt x - 2) / Real.log 2).trans ?_
    have h2 : (Real.sqrt x - 2) / Real.log 2 ≤ 2 * Real.sqrt x := by
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith [Real.log_two_gt_d9]
    exact h2.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsq_div zero_le_two)
  have hb₂ : (∫ t in Real.sqrt x..x, (Real.log t)⁻¹) ≤ 2 * x / Real.log x := by
    have h1 : (∫ t in Real.sqrt x..x, (Real.log t)⁻¹) ≤
        (x - Real.sqrt x) / Real.log (Real.sqrt x) := by
      simpa using TauCeti.Real.integral_inv_log_pow_le 1 (by linarith) hsq_le
    rw [Real.log_sqrt hx_pos.le, div_div_eq_mul_div] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) hlogx.le)
  rw [hsplit]; exact (add_le_add hb₁ hb₂).trans_eq (by ring)

private lemma one_lt_log_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 1 < Real.log (Real.log x) := by
  have hlog16 : Real.exp 1 < Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  simpa [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos 1) (hlog16.trans_le (Real.log_le_log (by norm_num) hx))

private lemma two_le_rpow_fifth {T : ℝ} (hT : 32 ≤ T) : 2 ≤ T ^ (1 / 5 : ℝ) := by
  have h32 : (32 : ℝ) ^ (1 / 5 : ℝ) = 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num
  rw [← h32]; exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)

private lemma rpow_fifth_pow_five {T : ℝ} (hT : 0 ≤ T) : (T ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = T := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]; norm_num

private lemma abs_shiftedPrimeRecipSum_rpow_fifth_sub_log_log_le {T : ℝ} (hT : 32 ≤ T) :
    |shiftedPrimeRecipSum (T ^ (1 / 5 : ℝ)) - Real.log (Real.log T)| ≤
      |EulerProduct.meisselMertensConstant| + 31 + Real.log 5 := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have h1 := abs_shiftedPrimeRecipSum_sub_log_log_le (two_le_rpow_fifth hT)
  have hll : Real.log (Real.log (T ^ (1 / 5 : ℝ))) = Real.log (Real.log T) - Real.log 5 := by
    rw [Real.log_rpow (by linarith), show (1 / 5 : ℝ) * Real.log T = Real.log T / 5 by ring,
      Real.log_div hlogT.ne' (by norm_num)]
  rw [hll] at h1
  have hsub : shiftedPrimeRecipSum (T ^ (1 / 5 : ℝ)) - Real.log (Real.log T) =
      (shiftedPrimeRecipSum (T ^ (1 / 5 : ℝ)) - (Real.log (Real.log T) - Real.log 5)) -
        Real.log 5 := by ring
  rw [hsub]
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))]; linarith)

private lemma card_primesLE_le_nine_div_log {T : ℝ} (hT : 2 ≤ T) :
    ((Nat.primesLE ⌊T⌋₊).card : ℝ) ≤ 9 * (T / Real.log T) := by
  have hbt :=
    Nat.primeCountingMod_le_nine_mul_div (n := 1) le_rfl 1 (z := T) (by norm_num; linarith)
  simpa [Nat.primeCountingMod_one_right, Nat.primesCongrOne_one] using hbt

private lemma sum_primesLE_logIntegral_div_totient (T z : ℝ) :
    (∑ q ∈ Nat.primesLE ⌊z⌋₊, TauCeti.Real.logIntegral T / (q.totient : ℝ)) =
      shiftedPrimeRecipSum z * TauCeti.Real.logIntegral T := by
  rw [shiftedPrimeRecipSum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq_pr := Nat.prime_of_mem_primesLE hq
  rw [Nat.totient_prime hq_pr, Nat.cast_sub hq_pr.one_le, Nat.cast_one, div_eq_inv_mul]

private lemma sum_primesLE_erase_mul_le {P : Finset ℕ} {f : ℕ → ℝ} {Q : ℝ}
    (hP : ∀ q ∈ P, q.Prime ∧ (q : ℝ) ≤ Q) (hf : ∀ d, 0 ≤ f d) (hQ : 0 ≤ Q) :
    (∑ q₁ ∈ P, ∑ q₂ ∈ P.erase q₁, f (q₁ * q₂)) ≤ 2 * ∑ d ∈ Finset.Icc 1 ⌊Q ^ 2⌋₊, f d := by
  let Slt : Finset (ℕ × ℕ) := (P ×ˢ P).filter (fun x ↦ x.1 < x.2)
  let Sgt : Finset (ℕ × ℕ) := (P ×ˢ P).filter (fun x ↦ x.2 < x.1)
  have heq : (∑ q₁ ∈ P, ∑ q₂ ∈ P.erase q₁, f (q₁ * q₂)) =
      (∑ x ∈ Slt, f (x.1 * x.2)) + ∑ x ∈ Sgt, f (x.1 * x.2) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)]
    have hset : Slt ∪ Sgt = (P ×ˢ P).filter (fun x ↦ x.1 ≠ x.2) := by
      ext x; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun h ↦ h.elim (fun ⟨hp, hlt⟩ ↦ ⟨hp, hlt.ne⟩) (fun ⟨hp, hgt⟩ ↦ ⟨hp, hgt.ne'⟩),
        fun ⟨hp, hne⟩ ↦
          (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h⟩)⟩
    rw [hset, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q₂; simp [Finset.mem_erase, Finset.mem_filter, ne_comm, and_comm]
  have hswap : (∑ x ∈ Sgt, f (x.1 * x.2)) = ∑ x ∈ Slt, f (x.1 * x.2) := by
    refine Finset.sum_nbij Prod.swap (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun x hx ↦ ⟨Prod.swap x, ?_, Prod.swap_swap x⟩) (fun x _ ↦ by simp [mul_comm])
    · rcases Finset.mem_filter.mp hx with ⟨hm, hlt⟩
      rcases Finset.mem_product.mp hm with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · rcases Finset.mem_filter.mp hx with ⟨hm, hlt⟩
      rcases Finset.mem_product.mp hm with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
  have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2) Slt := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hmul
    rcases Finset.mem_filter.mp h₁ with ⟨hm₁, hlt₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨hm₂, hlt₂⟩
    have ha₁ := (hP a₁ (Finset.mem_product.mp hm₁).1).1
    have ha₂ := (hP a₂ (Finset.mem_product.mp hm₂).1).1
    have hb₂ := (hP b₂ (Finset.mem_product.mp hm₂).2).1
    dsimp only at hmul
    rcases ha₁.dvd_mul.mp ⟨b₁, hmul.symm⟩ with h | h
    · obtain rfl := ((Nat.dvd_prime ha₂).mp h).resolve_left ha₁.ne_one
      exact Prod.ext rfl (Nat.mul_left_cancel ha₁.pos hmul)
    · obtain rfl := ((Nat.dvd_prime hb₂).mp h).resolve_left ha₁.ne_one
      have hba : b₁ = a₂ := Nat.mul_left_cancel ha₁.pos (hmul.trans (mul_comm a₂ a₁))
      omega
  have himg : Slt.image (fun x ↦ x.1 * x.2) ⊆ Finset.Icc 1 ⌊Q ^ 2⌋₊ := by
    intro d hd; rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
    have hm := (Finset.mem_filter.mp hab).1
    have ha := hP a (Finset.mem_product.mp hm).1; have hb := hP b (Finset.mem_product.mp hm).2
    refine Finset.mem_Icc.mpr
      ⟨Nat.mul_pos ha.1.pos hb.1.pos, (Nat.le_floor_iff (sq_nonneg Q)).mpr ?_⟩
    rw [Nat.cast_mul, sq]; exact mul_le_mul ha.2 hb.2 (Nat.cast_nonneg b) hQ
  rw [heq, hswap, ← two_mul, ← Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h)]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg himg fun d _ _ ↦ hf d) zero_le_two

private lemma sum_primesLE_shiftedOmegaTrunc_sub_sq_le {T z : ℝ} (hT : 2 ≤ T) (hz : 2 ≤ z) :
    (∑ p ∈ Nat.primesLE ⌊T⌋₊, ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) ^ 2) ≤
      shiftedPrimeRecipSum z * TauCeti.Real.logIntegral T +
        (shiftedPrimeRecipSum z ^ 2 + 2 * shiftedPrimeRecipSum z + 3) *
          ∑ d ∈ Finset.Icc 1 ⌊z ^ 2⌋₊, maxPiModError T d := by
  let Pz := Nat.primesLE ⌊z⌋₊
  let M := shiftedPrimeRecipSum z
  let E (d : ℕ) : ℝ :=
    (Nat.primeCountingMod T d 1 : ℝ) - TauCeti.Real.logIntegral T / (d.totient : ℝ)
  have hM_nn : 0 ≤ M := shiftedPrimeRecipSum_nonneg z
  have hsum1 : (∑ p ∈ Nat.primesLE ⌊T⌋₊, (shiftedOmegaTrunc z p : ℝ)) =
      ∑ q ∈ Pz, (Nat.primeCountingMod T q 1 : ℝ) := by
    exact_mod_cast sum_primesLE_shiftedOmegaTrunc T z
  have hsum2 : (∑ p ∈ Nat.primesLE ⌊T⌋₊, ((shiftedOmegaTrunc z p : ℝ) ^ 2)) =
      (∑ q ∈ Pz, (Nat.primeCountingMod T q 1 : ℝ)) +
        ∑ q₁ ∈ Pz, ∑ q₂ ∈ Pz.erase q₁, (Nat.primeCountingMod T (q₁ * q₂) 1 : ℝ) := by
    exact_mod_cast sum_primesLE_shiftedOmegaTrunc_sq T z
  have hexp : (∑ p ∈ Nat.primesLE ⌊T⌋₊, ((shiftedOmegaTrunc z p : ℝ) - M) ^ 2) =
      (∑ q ∈ Pz, (Nat.primeCountingMod T q 1 : ℝ)) +
      (∑ q₁ ∈ Pz, ∑ q₂ ∈ Pz.erase q₁, (Nat.primeCountingMod T (q₁ * q₂) 1 : ℝ)) -
      2 * M * (∑ q ∈ Pz, (Nat.primeCountingMod T q 1 : ℝ)) +
      M ^ 2 * (Nat.primeCountingMod T 1 1 : ℝ) := by
    have h1 : (∑ p ∈ Nat.primesLE ⌊T⌋₊, ((shiftedOmegaTrunc z p : ℝ) - M) ^ 2) =
        (∑ p ∈ Nat.primesLE ⌊T⌋₊, (shiftedOmegaTrunc z p : ℝ) ^ 2) -
        2 * M * (∑ p ∈ Nat.primesLE ⌊T⌋₊, (shiftedOmegaTrunc z p : ℝ)) +
        M ^ 2 * ((Nat.primesLE ⌊T⌋₊).card : ℝ) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      have hmid : (∑ p ∈ Nat.primesLE ⌊T⌋₊, 2 * (shiftedOmegaTrunc z p : ℝ) * M) =
          ∑ p ∈ Nat.primesLE ⌊T⌋₊, 2 * M * (shiftedOmegaTrunc z p : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmid]; ring
    rw [h1, hsum2, hsum1, Nat.primeCountingMod_one_right, Nat.primesCongrOne_one]
  have hmain2 : (∑ q₁ ∈ Pz, ∑ q₂ ∈ Pz.erase q₁,
      TauCeti.Real.logIntegral T / ((q₁ * q₂).totient : ℝ)) ≤
      M ^ 2 * TauCeti.Real.logIntegral T := by
    have hsp : (∑ q₁ ∈ Pz, ∑ q₂ ∈ Pz.erase q₁,
        TauCeti.Real.logIntegral T / ((q₁ * q₂).totient : ℝ)) =
        (∑ q₁ ∈ Pz, ∑ q₂ ∈ Pz.erase q₁, ((q₁ : ℝ) - 1)⁻¹ * ((q₂ : ℝ) - 1)⁻¹) *
          TauCeti.Real.logIntegral T := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      have hne := (Finset.mem_erase.mp hq₂).1
      have hq₁_pr := Nat.prime_of_mem_primesLE hq₁
      have hq₂_pr := Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hq₂).2
      rw [Nat.totient_mul ((Nat.coprime_primes hq₁_pr hq₂_pr).mpr hne.symm),
        Nat.totient_prime hq₁_pr, Nat.totient_prime hq₂_pr, Nat.cast_mul,
        Nat.cast_sub hq₁_pr.one_le, Nat.cast_sub hq₂_pr.one_le, Nat.cast_one, div_eq_inv_mul,
        mul_inv]
    rw [hsp]; refine mul_le_mul_of_nonneg_right ?_ (TauCeti.Real.logIntegral_nonneg hT)
    dsimp only [M, Pz]; rw [sq, shiftedPrimeRecipSum_def, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset q₁ (Nat.primesLE ⌊z⌋₊)) fun q₂ hq₂ _ ↦ ?_
    have h1 : (2 : ℝ) ≤ q₁ := by exact_mod_cast (Nat.prime_of_mem_primesLE hq₁).two_le
    have h2 : (2 : ℝ) ≤ q₂ := by exact_mod_cast (Nat.prime_of_mem_primesLE hq₂).two_le
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith))
  have hdec1 : (∑ q ∈ Pz, (Nat.primeCountingMod T q 1 : ℝ)) =
      M * TauCeti.Real.logIntegral T + ∑ q ∈ Pz, E q := by
    rw [← sum_primesLE_logIntegral_div_totient T z, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [E]; ring
  have hdec2 : (∑ q₁ ∈ Pz, ∑ q₂ ∈ Pz.erase q₁, (Nat.primeCountingMod T (q₁ * q₂) 1 : ℝ)) =
      (∑ q₁ ∈ Pz, ∑ q₂ ∈ Pz.erase q₁, TauCeti.Real.logIntegral T / ((q₁ * q₂).totient : ℝ)) +
        ∑ q₁ ∈ Pz, ∑ q₂ ∈ Pz.erase q₁, E (q₁ * q₂) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [E]; ring
  have hdec0 : (Nat.primeCountingMod T 1 1 : ℝ) = TauCeti.Real.logIntegral T + E 1 := by
    dsimp only [E]; simp
  let S_err : ℝ := ∑ d ∈ Finset.Icc 1 ⌊z ^ 2⌋₊, maxPiModError T d
  have hE_le : ∀ d : ℕ, 1 ≤ d → |E d| ≤ maxPiModError T d := fun d hd ↦
    abs_primeCountingMod_sub_logIntegral_le_maxPiModError hT le_rfl hd isCoprime_one_left
  have hS1 : |∑ q ∈ Pz, E q| ≤ S_err := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q hq ↦
      hE_le q (Nat.prime_of_mem_primesLE hq).one_le).trans
      (sum_le_sum_of_subset_of_nonneg
        (fun q hq ↦ mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hq).one_le,
          (Nat.le_floor_iff (by positivity)).mpr
            (((Nat.le_floor_iff (by linarith)).mp (Nat.le_of_mem_primesLE hq)).trans
              (by nlinarith))⟩)
        fun d _ _ ↦ maxPiModError_nonneg T d))
  have hS0 : |E 1| ≤ S_err :=
    (hE_le 1 le_rfl).trans (single_le_sum (fun d _ ↦ maxPiModError_nonneg T d)
      (mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by push_cast; nlinarith : ((1 : ℕ) : ℝ) ≤ z ^ 2)⟩))
  have hS2 : |∑ q₁ ∈ Pz, ∑ q₂ ∈ Pz.erase q₁, E (q₁ * q₂)| ≤ 2 * S_err := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q₁ hq₁ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q₂ hq₂ ↦
        hE_le (q₁ * q₂) (Nat.mul_pos (Nat.prime_of_mem_primesLE hq₁).pos
          (Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hq₂).2).pos))).trans ?_)
    exact sum_primesLE_erase_mul_le (fun q hq ↦ ⟨Nat.prime_of_mem_primesLE hq,
      (Nat.le_floor_iff (by linarith)).mp (Nat.le_of_mem_primesLE hq)⟩)
      (fun d ↦ maxPiModError_nonneg T d) (by linarith)
  rw [hexp, hdec1, hdec2, hdec0]
  nlinarith [(abs_le.mp hS1).1, (abs_le.mp hS1).2, (abs_le.mp hS2).2, (abs_le.mp hS0).2]

private lemma sum_primesLE_omega_sub_sq_le_of_le {T T₀ : ℝ} (hT : 16 ≤ T) (hTT₀ : T ≤ T₀) :
    (∑ p ∈ Nat.primesLE ⌊T⌋₊, ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log T)) ^ 2) ≤
      (T₀ * (T₀ + Real.log (Real.log T₀)) ^ 2 * Real.log T₀ / 16 + 1) *
        T * Real.log (Real.log T) / Real.log T := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogT₀ : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hll_gt1 := one_lt_log_log_of_sixteen_le hT
  have hlog_le : Real.log T ≤ Real.log T₀ := Real.log_le_log (by linarith) hTT₀
  have hll_le : Real.log (Real.log T) ≤ Real.log (Real.log T₀) := Real.log_le_log hlogT hlog_le
  have hpt : ∀ p ∈ Nat.primesLE ⌊T⌋₊,
      ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log T)) ^ 2 ≤
        (T₀ + Real.log (Real.log T₀)) ^ 2 := fun p hp ↦ by
    have hp_le : (p : ℝ) ≤ T₀ :=
      ((Nat.le_floor_iff (by linarith)).mp (Nat.le_of_mem_primesLE hp)).trans hTT₀
    have hω_le : (cardDistinctFactors (p - 1) : ℝ) ≤ T₀ := by
      have h1 : cardDistinctFactors (p - 1) ≤ p - 1 := by
        rw [cardDistinctFactors_eq_card_primeFactors]
        exact (Finset.card_le_card fun q hq ↦ Finset.mem_Icc.mpr
          ⟨(Nat.prime_of_mem_primeFactors hq).one_le,
            Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.prime_of_mem_primesLE hp).one_lt)
              (Nat.dvd_of_mem_primeFactors hq)⟩).trans (by simp)
      exact ((Nat.cast_le (α := ℝ)).mpr (h1.trans (Nat.sub_le p 1))).trans hp_le
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2 <;>
      linarith [Nat.cast_nonneg (α := ℝ) (cardDistinctFactors (p - 1))]
  have hcard : ((Nat.primesLE ⌊T⌋₊).card : ℝ) ≤ T₀ := by
    have h1 : (Nat.primesLE ⌊T⌋₊).card ≤ ⌊T⌋₊ := by
      rw [Nat.primesLE_eq_filter_Icc_one]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
    exact ((Nat.cast_le (α := ℝ)).mpr h1).trans ((Nat.floor_le (by linarith)).trans hTT₀)
  have hsum : (∑ p ∈ Nat.primesLE ⌊T⌋₊,
      ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log T)) ^ 2) ≤
      T₀ * (T₀ + Real.log (Real.log T₀)) ^ 2 :=
    ((Finset.sum_le_sum hpt).trans_eq (by simp)).trans
      (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
  have h16 : 16 / Real.log T₀ ≤ T * Real.log (Real.log T) / Real.log T :=
    div_le_div₀ (by positivity) (by nlinarith) hlogT hlog_le
  have hM : T₀ * (T₀ + Real.log (Real.log T₀)) ^ 2 =
      (T₀ * (T₀ + Real.log (Real.log T₀)) ^ 2 * Real.log T₀ / 16) * (16 / Real.log T₀) := by
    field_simp [hlogT₀.ne']
  refine hsum.trans ?_
  calc T₀ * (T₀ + Real.log (Real.log T₀)) ^ 2
      = (T₀ * (T₀ + Real.log (Real.log T₀)) ^ 2 * Real.log T₀ / 16) * (16 / Real.log T₀) := hM
    _ ≤ (T₀ * (T₀ + Real.log (Real.log T₀)) ^ 2 * Real.log T₀ / 16 + 1) *
          (T * Real.log (Real.log T) / Real.log T) :=
        mul_le_mul (by linarith) h16 (by positivity) (by positivity)
    _ = _ := by ring

/-- **Halberstam's second moment for $\omega(p - 1)$**: there exists $C > 0$ such that for all
$T \ge 16$,
$\sum_{p \le T} (\omega(p - 1) - \log \log T)^2 \le C \, \frac{T \log \log T}{\log T}$. -/
theorem exists_sum_primesLE_omega_sub_one_sub_log_log_sq_le :
    ∃ C > 0, ∀ T : ℝ, 16 ≤ T →
      ∑ p ∈ Nat.primesLE ⌊T⌋₊,
        ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log T)) ^ 2 ≤
          C * T * Real.log (Real.log T) / Real.log T := by
  obtain ⟨B, hB, C_bv, hC_bv, hBV⟩ := exists_bombieri_vinogradov_maxPiModError 3 (by norm_num)
  obtain ⟨X₀, hX₀, hlog_le⟩ := Real.exists_threshold_rpow_log_le B (1 / 10 : ℝ) (by norm_num)
  let T₀ : ℝ := max X₀ 32
  let K_M : ℝ := |EulerProduct.meisselMertensConstant| + 31 + Real.log 5
  let K₁ : ℝ := 4 + K_M
  let C_M : ℝ := 1 + K_M
  have hK_M_nn : 0 ≤ K_M := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5); positivity
  let C_big : ℝ := 8 * C_M + 2 * (C_M ^ 2 + 2 * C_M + 3) * C_bv + 18 * K₁ ^ 2
  let C_sm : ℝ := T₀ * (T₀ + Real.log (Real.log T₀)) ^ 2 * Real.log T₀ / 16 + 1
  have hT₀32 : 32 ≤ T₀ := le_max_right _ _
  have hlogT₀_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
  refine ⟨max C_big C_sm, by positivity, fun T hT ↦ ?_⟩
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hll_gt1 : 1 < Real.log (Real.log T) := one_lt_log_log_of_sixteen_le hT
  by_cases hbig : T₀ ≤ T
  · have hT32 : 32 ≤ T := hT₀32.trans hbig
    let z : ℝ := T ^ (1 / 5 : ℝ)
    have hz2 : 2 ≤ z := two_le_rpow_fifth hT32
    have hM_diff := abs_shiftedPrimeRecipSum_rpow_fifth_sub_log_log_le hT32
    have hM_le : shiftedPrimeRecipSum z ≤ C_M * Real.log (Real.log T) := by
      have := (abs_le.mp hM_diff).2; dsimp only [C_M, K_M, z]; nlinarith
    have hM_le_log : shiftedPrimeRecipSum z ≤ C_M * Real.log T :=
      hM_le.trans (mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos hlogT_pos).trans (by linarith)) (by positivity))
    have hsplit_sq : (∑ p ∈ Nat.primesLE ⌊T⌋₊,
          ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log T)) ^ 2) ≤
        2 * (∑ p ∈ Nat.primesLE ⌊T⌋₊,
          ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) ^ 2) +
        2 * K₁ ^ 2 * ((Nat.primesLE ⌊T⌋₊).card : ℝ) := by
      calc (∑ p ∈ Nat.primesLE ⌊T⌋₊,
              ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log T)) ^ 2)
          ≤ ∑ p ∈ Nat.primesLE ⌊T⌋₊,
              (2 * ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) ^ 2 + 2 * K₁ ^ 2) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpT : (p : ℝ) ≤ T :=
              (Nat.le_floor_iff (by linarith)).mp (Nat.le_of_mem_primesLE hp)
            have htail :
                |(cardDistinctFactors (p - 1) : ℝ) - (shiftedOmegaTrunc z p : ℝ)| ≤ 4 := by
              rw [← Nat.cast_sub (shiftedOmegaTrunc_le_cardDistinctFactors z p),
                abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast cardDistinctFactors_sub_shiftedOmegaTrunc_le_four
                (Nat.prime_of_mem_primesLE hp) (by linarith)
                (hpT.trans (rpow_fifth_pow_five (by linarith)).symm.le)
            have hsq_d : (((cardDistinctFactors (p - 1) : ℝ) - (shiftedOmegaTrunc z p : ℝ)) +
                (shiftedPrimeRecipSum z - Real.log (Real.log T))) ^ 2 ≤ K₁ ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                ((abs_add_le _ _).trans (by dsimp only [K₁, K_M, z]; linarith)) 2
            have halg : (cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log T) =
                ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) +
                (((cardDistinctFactors (p - 1) : ℝ) - (shiftedOmegaTrunc z p : ℝ)) +
                  (shiftedPrimeRecipSum z - Real.log (Real.log T))) := by ring
            rw [halg]
            nlinarith [sq_nonneg (((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) -
              (((cardDistinctFactors (p - 1) : ℝ) - (shiftedOmegaTrunc z p : ℝ)) +
                (shiftedPrimeRecipSum z - Real.log (Real.log T))))]
        _ = 2 * (∑ p ∈ Nat.primesLE ⌊T⌋₊,
              ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) ^ 2) +
            2 * K₁ ^ 2 * ((Nat.primesLE ⌊T⌋₊).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    have hQ_bv : z ^ 2 ≤ Real.sqrt T / (Real.log T) ^ B := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogT_pos _),
        show z ^ 2 = T ^ (2 / 5 : ℝ) by
          dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num]
      exact (mul_le_mul_of_nonneg_left (hlog_le T ((le_max_left _ _).trans hbig))
        (by positivity)).trans_eq (by
          rw [← Real.rpow_add (by linarith), show (2 / 5 : ℝ) + 1 / 10 = 1 / 2 by norm_num,
            Real.sqrt_eq_rpow])
    have hbv_bd :
        (∑ q ∈ Finset.Icc 1 ⌊z ^ 2⌋₊, maxPiModError T q) ≤ C_bv * T / (Real.log T) ^ 3 := by
      have h := hBV T (by linarith) (z ^ 2) hQ_bv
      rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    have hlogT_ge1 : 1 ≤ Real.log T := by
      have : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have herr : (shiftedPrimeRecipSum z ^ 2 + 2 * shiftedPrimeRecipSum z + 3) *
        (∑ d ∈ Finset.Icc 1 ⌊z ^ 2⌋₊, maxPiModError T d) ≤
        (C_M ^ 2 + 2 * C_M + 3) * C_bv * T * Real.log (Real.log T) / Real.log T := by
      have hcoef : shiftedPrimeRecipSum z ^ 2 + 2 * shiftedPrimeRecipSum z + 3 ≤
          (C_M ^ 2 + 2 * C_M + 3) * (Real.log T) ^ 2 := by
        have hsq : shiftedPrimeRecipSum z ^ 2 ≤ C_M ^ 2 * (Real.log T) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (shiftedPrimeRecipSum_nonneg z) hM_le_log 2
        have hlin : shiftedPrimeRecipSum z ≤ C_M * (Real.log T) ^ 2 :=
          hM_le_log.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
        nlinarith [show (1 : ℝ) ≤ (Real.log T) ^ 2 by nlinarith]
      calc _ ≤ ((C_M ^ 2 + 2 * C_M + 3) * (Real.log T) ^ 2) * (C_bv * T / (Real.log T) ^ 3) :=
              mul_le_mul hcoef hbv_bd (Finset.sum_nonneg fun _ _ ↦ maxPiModError_nonneg _ _)
                (by positivity)
        _ = (C_M ^ 2 + 2 * C_M + 3) * C_bv * T / Real.log T := by field_simp [hlogT_pos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hll_gt1.le)
              hlogT_pos.le
    have hmain : shiftedPrimeRecipSum z * TauCeti.Real.logIntegral T ≤
        4 * C_M * T * Real.log (Real.log T) / Real.log T :=
      (mul_le_mul hM_le (logIntegral_le_four_mul_div_log (by linarith))
        (TauCeti.Real.logIntegral_nonneg (by linarith)) (by positivity)).trans_eq (by ring)
    have hpi : 2 * K₁ ^ 2 * ((Nat.primesLE ⌊T⌋₊).card : ℝ) ≤
        18 * K₁ ^ 2 * T * Real.log (Real.log T) / Real.log T :=
      calc 2 * K₁ ^ 2 * ((Nat.primesLE ⌊T⌋₊).card : ℝ)
          ≤ 2 * K₁ ^ 2 * (9 * (T / Real.log T)) :=
            mul_le_mul_of_nonneg_left
              (card_primesLE_le_nine_div_log (by linarith)) (by positivity)
        _ = 18 * K₁ ^ 2 * T / Real.log T := by ring
        _ ≤ 18 * K₁ ^ 2 * T * Real.log (Real.log T) / Real.log T :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hll_gt1.le)
              hlogT_pos.le
    have hvar := sum_primesLE_shiftedOmegaTrunc_sub_sq_le (by linarith : 2 ≤ T) hz2
    have hfinal : (∑ p ∈ Nat.primesLE ⌊T⌋₊,
          ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log T)) ^ 2) ≤
        C_big * T * Real.log (Real.log T) / Real.log T := by
      have : 2 * (4 * C_M * T * Real.log (Real.log T) / Real.log T +
            (C_M ^ 2 + 2 * C_M + 3) * C_bv * T * Real.log (Real.log T) / Real.log T) +
          18 * K₁ ^ 2 * T * Real.log (Real.log T) / Real.log T =
          C_big * T * Real.log (Real.log T) / Real.log T := by dsimp only [C_big]; ring
      linarith
    exact hfinal.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
        (by linarith)) hlogT_pos.le)
  · exact (sum_primesLE_omega_sub_sq_le_of_le hT (not_le.mp hbig).le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C_big C_sm) (by linarith)) (by linarith))
        hlogT_pos.le)

/-! ### Part 2: Weighted `1/p` first and second moments of `ω(p - 1) - log log p` -/

private lemma primesLE_filter_gt_pow_eq_biUnion (x : ℝ) (J₀ : ℕ) :
    (Nat.primesLE ⌊x⌋₊).filter (2 ^ J₀ < ·) =
      (Finset.Icc J₀ (Nat.log 2 ⌊x⌋₊)).biUnion
        (fun j ↦ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1))) := by
  ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨fun ⟨hp, hpJ⟩ ↦ ?_, fun ⟨j, ⟨hj, _⟩, hp, hgt, _⟩ ↦
    ⟨hp, (Nat.pow_le_pow_right Nat.two_pos hj).trans_lt hgt⟩⟩
  have h1 : 1 ≤ 2 ^ J₀ := Nat.one_le_two_pow
  have hp_le : p ≤ ⌊x⌋₊ := Nat.le_of_mem_primesLE hp
  refine ⟨Nat.log 2 (p - 1), ⟨(Nat.log_pow one_lt_two J₀).symm.trans_le
    (Nat.log_mono_right (by omega)),
    Nat.log_mono_right ((Nat.sub_le p 1).trans hp_le)⟩, hp, ?_, ?_⟩
  · exact (Nat.pow_log_le_self 2 (by omega)).trans_lt (Nat.sub_lt (by omega) one_pos)
  · have := Nat.lt_pow_succ_log_self one_lt_two (p - 1); omega

private lemma pairwiseDisjoint_dyadic_blocks (x : ℝ) (J₀ : ℕ) :
    ((Finset.Icc J₀ (Nat.log 2 ⌊x⌋₊) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j ↦ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1))) := by
  intro j₁ _ j₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
  have hb1 := (Finset.mem_filter.mp h1).2; have hb2 := (Finset.mem_filter.mp h2).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_of_lt hlt); omega
  · have := Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_of_lt hgt); omega

private lemma abs_log_log_sub_log_log_le_one {a b p : ℝ} (ha : 16 ≤ a) (hap : a ≤ p) (hpb : p ≤ b)
    (hba : b ≤ 2 * a) :
    |Real.log (Real.log p) - Real.log (Real.log b)| ≤ 1 := by
  have hloga : Real.log 2 ≤ Real.log a := Real.log_le_log zero_lt_two (by linarith)
  have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  have hlogb_le : Real.log b ≤ 2 * Real.log p := calc
    Real.log b ≤ Real.log (2 * a) := Real.log_le_log (by linarith) hba
    _ = Real.log 2 + Real.log a := Real.log_mul two_ne_zero (by linarith)
    _ ≤ 2 * Real.log p := by linarith [Real.log_le_log (by linarith) hap]
  have hll_le : Real.log (Real.log p) ≤ Real.log (Real.log b) :=
    Real.log_le_log hlogp (Real.log_le_log (by linarith) hpb)
  have hdiff : Real.log (Real.log b) - Real.log (Real.log p) ≤ 1 := by
    rw [← Real.log_div hlogb.ne' hlogp.ne']
    exact (Real.log_le_log (div_pos hlogb hlogp)
      ((div_le_iff₀ hlogp).mpr hlogb_le)).trans (by linarith [Real.log_two_lt_d9])
  rw [abs_le]; constructor <;> linarith

private lemma abs_sum_block_shiftedOmegaTrunc_sub_div_le {a b z : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hz : 2 ≤ z) :
    |∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (⌊a⌋₊ < ·),
        ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) / (p : ℝ)| ≤
      (3 / a) * (1 + shiftedPrimeRecipSum z) * ∑ d ∈ Finset.Icc 1 ⌊z⌋₊, maxPiModError b d := by
  let M : ℝ := shiftedPrimeRecipSum z
  let c : ℕ → ℝ := fun k ↦ if k.Prime then (shiftedOmegaTrunc z k : ℝ) - M else 0
  let E : ℝ := (1 + M) * ∑ d ∈ Finset.Icc 1 ⌊z⌋₊, maxPiModError b d
  have hM_nn : 0 ≤ M := shiftedPrimeRecipSum_nonneg z
  have hE_nn : 0 ≤ E :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ maxPiModError_nonneg b _)
  have hS_bd : ∀ t ∈ Set.Icc a b, |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤ E := fun t ⟨hat, htb⟩ ↦ by
    have hsum_c : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        ∑ p ∈ Nat.primesLE ⌊t⌋₊, ((shiftedOmegaTrunc z p : ℝ) - M) := by
      rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    rw [hsum_c, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      show (∑ p ∈ Nat.primesLE ⌊t⌋₊, (shiftedOmegaTrunc z p : ℝ)) =
        ∑ q ∈ Nat.primesLE ⌊z⌋₊, (Nat.primeCountingMod t q 1 : ℝ) by
          exact_mod_cast sum_primesLE_shiftedOmegaTrunc t z,
      show ((Nat.primesLE ⌊t⌋₊).card : ℝ) = (Nat.primeCountingMod t 1 1 : ℝ) by
        rw [Nat.primeCountingMod_one_right, Nat.primesCongrOne_one]]
    have hcancel : (∑ q ∈ Nat.primesLE ⌊z⌋₊, (Nat.primeCountingMod t q 1 : ℝ)) -
        (Nat.primeCountingMod t 1 1 : ℝ) * M =
        (∑ q ∈ Nat.primesLE ⌊z⌋₊,
          ((Nat.primeCountingMod t q 1 : ℝ) - TauCeti.Real.logIntegral t / (q.totient : ℝ))) -
        M * ((Nat.primeCountingMod t 1 1 : ℝ) -
          TauCeti.Real.logIntegral t / ((1 : ℕ).totient : ℝ)) := by
      rw [Finset.sum_sub_distrib, sum_primesLE_logIntegral_div_totient, Nat.totient_one,
        Nat.cast_one, div_one]; ring
    rw [hcancel]
    have hA : |∑ q ∈ Nat.primesLE ⌊z⌋₊, ((Nat.primeCountingMod t q 1 : ℝ) -
        TauCeti.Real.logIntegral t / (q.totient : ℝ))| ≤
        ∑ d ∈ Finset.Icc 1 ⌊z⌋₊, maxPiModError b d :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q hq ↦
        abs_primeCountingMod_sub_logIntegral_le_maxPiModError (ha.trans hat) htb
          (Nat.prime_of_mem_primesLE hq).one_le isCoprime_one_left).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ Finset.mem_Icc.mpr
          ⟨(Nat.prime_of_mem_primesLE hq).one_le, Nat.le_of_mem_primesLE hq⟩)
          fun d _ _ ↦ maxPiModError_nonneg b d))
    have hB : |(Nat.primeCountingMod t 1 1 : ℝ) -
        TauCeti.Real.logIntegral t / ((1 : ℕ).totient : ℝ)| ≤
        ∑ d ∈ Finset.Icc 1 ⌊z⌋₊, maxPiModError b d :=
      (abs_primeCountingMod_sub_logIntegral_le_maxPiModError (ha.trans hat) htb le_rfl
        isCoprime_one_left).trans (Finset.single_le_sum (fun d _ ↦ maxPiModError_nonneg b d)
        (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by push_cast; linarith : ((1 : ℕ) : ℝ) ≤ z)⟩))
    have htri := abs_sub
      (∑ q ∈ Nat.primesLE ⌊z⌋₊,
        ((Nat.primeCountingMod t q 1 : ℝ) - TauCeti.Real.logIntegral t / (q.totient : ℝ)))
      (M * ((Nat.primeCountingMod t 1 1 : ℝ) -
        TauCeti.Real.logIntegral t / ((1 : ℕ).totient : ℝ)))
    rw [abs_mul, abs_of_nonneg hM_nn] at htri; dsimp only [E]; nlinarith
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) t := fun t ht ↦
    hasDerivAt_inv (by linarith [ha, ht.1])
  have hcont_d : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc a b) :=
    ((continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith [ha, ht.1])).neg
  have hf_int : IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc a b) :=
    hcont_d.integrableOn_Icc.congr_fun (fun t ht ↦ ((hderiv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (by linarith) hab
    (fun t ht ↦ (hderiv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (k : ℝ)⁻¹ * c k =
      ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (⌊a⌋₊ < ·),
        ((shiftedOmegaTrunc z p : ℝ) - M) / (p : ℝ) := by
    have hset :
        (Nat.primesLE ⌊b⌋₊).filter (⌊a⌋₊ < ·) = (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc]; tauto
    rw [hset, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]; split_ifs <;> simp [div_eq_inv_mul]
  have hint_prod : IntervalIntegrable
      (fun t ↦ deriv (fun u : ℝ ↦ u⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_mul_sum_Icc c (by linarith) hf_int)
  have hcont_inv2 : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith [ha, ht.1])
  have hint_bd : |∫ t in Set.Ioc a b,
      deriv (fun u : ℝ ↦ u⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤ a⁻¹ * E := by
    rw [← intervalIntegral.integral_of_le hab]
    calc |∫ t in a..b, deriv (fun u : ℝ ↦ u⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k|
        ≤ ∫ t in a..b, |deriv (fun u : ℝ ↦ u⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, E * (t ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on hab hint_prod.abs
            (continuousOn_const.mul hcont_inv2).intervalIntegrable fun t ht ↦ by
              rw [(hderiv t ht).deriv, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
              exact (mul_le_mul_of_nonneg_left (hS_bd t ht) (by positivity)).trans_eq
                (mul_comm _ _)
      _ = E * ∫ t in a..b, (t ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ = E * (-b⁻¹ - -a⁻¹) := by
          congr 1
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -u⁻¹)
            (fun t ht ↦ ?_) hcont_inv2.intervalIntegrable
          rw [Set.uIcc_of_le hab] at ht
          exact (hasDerivAt_inv (by linarith [ha, ht.1] : t ≠ 0)).neg.congr_deriv (neg_neg _)
      _ ≤ a⁻¹ * E := by nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ b)]
  have hb_bd : |b⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c k| ≤ a⁻¹ * E := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact mul_le_mul (inv_anti₀ (by linarith) hab) (hS_bd b ⟨hab, le_rfl⟩) (abs_nonneg _)
      (inv_nonneg.mpr (by linarith))
  have ha_bd : |a⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊a⌋₊, c k| ≤ a⁻¹ * E := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact mul_le_mul_of_nonneg_left (hS_bd a ⟨le_rfl, hab⟩) (inv_nonneg.mpr (by linarith))
  rw [← hlhs, habel]
  have h1 := abs_sub (b⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c k - a⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊a⌋₊, c k)
    (∫ t in Set.Ioc a b, deriv (fun u : ℝ ↦ u⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
  have h2 := abs_sub (b⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c k) (a⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊a⌋₊, c k)
  have h3a : a⁻¹ * E + a⁻¹ * E + a⁻¹ * E = (3 / a) * E := by ring
  dsimp only [E] at h3a; linarith

private lemma abs_sum_dyadic_block_omega_sub_div_le {B C_bv X₀ x : ℝ} {J₀ j : ℕ}
    (hC_bv : 0 < C_bv) (hJ₀ : 5 ≤ J₀) (h2J₀ : max X₀ 32 ≤ ((2 ^ J₀ : ℕ) : ℝ))
    (hlog_le : ∀ y : ℝ, X₀ ≤ y → (Real.log y) ^ B ≤ y ^ (3 / 10 : ℝ))
    (hBV : ∀ y : ℝ, 2 ≤ y → ∀ Q : ℝ, Q ≤ Real.sqrt y / (Real.log y) ^ B →
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, maxPiModError y q) ≤ C_bv * y / (Real.log y) ^ (3 : ℝ))
    (hjJ : J₀ ≤ j) (hjK : j ≤ Nat.log 2 ⌊x⌋₊) (hx : 16 ≤ x) :
    let K_M : ℝ := |EulerProduct.meisselMertensConstant| + 31 + Real.log 5
    |∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1)),
        ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) / (p : ℝ)| ≤
      24 * (2 + K_M) * C_bv / ((j : ℝ) ^ 2) +
        (5 + K_M) * ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1)),
          1 / (p : ℝ) := by
  intro K_M
  let a : ℝ := ((2 ^ j : ℕ) : ℝ)
  let b : ℝ := min ((2 ^ (j + 1) : ℕ) : ℝ) x
  have ha_ge : ((2 ^ J₀ : ℕ) : ℝ) ≤ a := by
    dsimp only [a]; exact_mod_cast Nat.pow_le_pow_right Nat.two_pos hjJ
  have ha32 : 32 ≤ a := (le_max_right X₀ 32).trans (h2J₀.trans ha_ge)
  have ha_le_x : a ≤ x := by
    have h2K : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ :=
      Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne'
    dsimp only [a]
    exact ((Nat.cast_le (α := ℝ)).mpr ((Nat.pow_le_pow_right Nat.two_pos hjK).trans h2K)).trans
      (Nat.floor_le (by linarith))
  have hab : a ≤ b :=
    le_min (by dsimp only [a]; exact_mod_cast Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ j))
      ha_le_x
  have hb_le_2a : b ≤ 2 * a := (min_le_left _ _).trans_eq (by
    dsimp only [a]; push_cast; rw [pow_succ]; ring)
  have hb32 : 32 ≤ b := ha32.trans hab
  have hbX₀ : X₀ ≤ b := ((le_max_left X₀ 32).trans (h2J₀.trans ha_ge)).trans hab
  have hlogb_pos : 0 < Real.log b := Real.log_pos (by linarith)
  let z : ℝ := b ^ (1 / 5 : ℝ)
  have hz2 : 2 ≤ z := two_le_rpow_fifth hb32
  have hM_diff := abs_shiftedPrimeRecipSum_rpow_fifth_sub_log_log_le hb32
  have hK_M_nn : 0 ≤ K_M := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5); positivity
  have hM_le_log : shiftedPrimeRecipSum z ≤ (1 + K_M) * Real.log b := by
    have hll1 := one_lt_log_log_of_sixteen_le (by linarith : 16 ≤ b)
    have hll_le : Real.log (Real.log b) ≤ Real.log b :=
      (Real.log_le_sub_one_of_pos hlogb_pos).trans (by linarith)
    have := (abs_le.mp hM_diff).2
    dsimp only [K_M, z]; nlinarith
  let Bj := (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1))
  have hB_eq : Bj = (Nat.primesLE ⌊b⌋₊).filter (⌊a⌋₊ < ·) := by
    ext p; simp only [Bj, Finset.mem_filter, Nat.mem_primesLE]
    have ha_fl : ⌊a⌋₊ = 2 ^ j := Nat.floor_natCast (2 ^ j)
    have hb_fl : p ≤ ⌊b⌋₊ ↔ p ≤ 2 ^ (j + 1) ∧ p ≤ ⌊x⌋₊ := by
      rw [Nat.le_floor_iff (by linarith), le_min_iff, Nat.le_floor_iff (by linarith)]
      exact and_congr_left fun _ ↦ by norm_cast
    rw [ha_fl, hb_fl]; tauto
  have hdiff_pt : ∀ p ∈ Bj,
      |(((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) / (p : ℝ)) -
        ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) / (p : ℝ)| ≤
        (5 + K_M) * (1 / (p : ℝ)) := fun p hp ↦ by
    have hpL := (Finset.mem_filter.mp hp).1
    have hp_pr := Nat.prime_of_mem_primesLE hpL
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    have hp_ge_a : a ≤ (p : ℝ) := by
      dsimp only [a]; exact_mod_cast (Finset.mem_filter.mp hp).2.1.le
    have hp_le_b : (p : ℝ) ≤ b := le_min (by exact_mod_cast (Finset.mem_filter.mp hp).2.2)
      ((Nat.le_floor_iff (by linarith)).mp (Nat.le_of_mem_primesLE hpL))
    have htail : |(cardDistinctFactors (p - 1) : ℝ) - (shiftedOmegaTrunc z p : ℝ)| ≤ 4 := by
      rw [← Nat.cast_sub (shiftedOmegaTrunc_le_cardDistinctFactors z p),
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast cardDistinctFactors_sub_shiftedOmegaTrunc_le_four hp_pr
        (by linarith) (hp_le_b.trans (rpow_fifth_pow_five (by linarith)).symm.le)
    have hll_p := abs_log_log_sub_log_log_le_one (by linarith : 16 ≤ a) hp_ge_a hp_le_b hb_le_2a
    have hnum : |((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) -
        ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z)| ≤ 5 + K_M := by
      have heq : ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) -
          ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) =
          ((cardDistinctFactors (p - 1) : ℝ) - (shiftedOmegaTrunc z p : ℝ)) +
          ((shiftedPrimeRecipSum z - Real.log (Real.log b)) -
            (Real.log (Real.log (p : ℝ)) - Real.log (Real.log b))) := by ring
      rw [heq]
      have h1 := abs_add_le ((cardDistinctFactors (p - 1) : ℝ) - (shiftedOmegaTrunc z p : ℝ))
        ((shiftedPrimeRecipSum z - Real.log (Real.log b)) -
          (Real.log (Real.log (p : ℝ)) - Real.log (Real.log b)))
      have h2 := abs_sub (shiftedPrimeRecipSum z - Real.log (Real.log b))
        (Real.log (Real.log (p : ℝ)) - Real.log (Real.log b))
      dsimp only [K_M, z] at hM_diff ⊢; linarith
    rw [← sub_div, abs_div, abs_of_pos hp_pos, mul_one_div]
    exact div_le_div_of_nonneg_right hnum hp_pos.le
  have hdecomp : |∑ p ∈ Bj,
        ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) / (p : ℝ)| ≤
      |∑ p ∈ Bj, ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) / (p : ℝ)| +
      (5 + K_M) * ∑ p ∈ Bj, 1 / (p : ℝ) := by
    have h1 : (∑ p ∈ Bj,
        ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) / (p : ℝ)) =
        (∑ p ∈ Bj, ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) / (p : ℝ)) +
        ∑ p ∈ Bj, (((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) / (p : ℝ) -
          ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) / (p : ℝ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]; refine (abs_add_le _ _).trans ?_; gcongr; rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hdiff_pt)
  refine hdecomp.trans ?_; gcongr; rw [hB_eq]
  have hQ_bv : z ≤ Real.sqrt b / (Real.log b) ^ B := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogb_pos _)]
    exact (mul_le_mul_of_nonneg_left (hlog_le b hbX₀) (by positivity)).trans_eq (by
      dsimp only [z]
      rw [← Real.rpow_add (by linarith), show (1 / 5 : ℝ) + 3 / 10 = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow])
  have hbv : (∑ q ∈ Finset.Icc 1 ⌊z⌋₊, maxPiModError b q) ≤ C_bv * b / (Real.log b) ^ 3 := by
    have h := hBV b (by linarith) z hQ_bv
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hj5 : (5 : ℝ) ≤ j := by exact_mod_cast hJ₀.trans hjJ
  have hlogb_ge : (j : ℝ) / 2 ≤ Real.log b := by
    have h1 : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
    have h2 : Real.log a = (j : ℝ) * Real.log 2 := by
      dsimp only [a]; push_cast; rw [Real.log_pow]
    nlinarith [Real.log_two_gt_d9]
  calc |∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (⌊a⌋₊ < ·),
          ((shiftedOmegaTrunc z p : ℝ) - shiftedPrimeRecipSum z) / (p : ℝ)|
      ≤ (3 / a) * (1 + shiftedPrimeRecipSum z) * ∑ d ∈ Finset.Icc 1 ⌊z⌋₊, maxPiModError b d :=
        abs_sum_block_shiftedOmegaTrunc_sub_div_le (by linarith : 2 ≤ a) hab hz2
    _ ≤ (6 / b) * ((2 + K_M) * Real.log b) * (C_bv * b / (Real.log b) ^ 3) := by
        have h3a : 3 / a ≤ 6 / b := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        have h1M : 1 + shiftedPrimeRecipSum z ≤ (2 + K_M) * Real.log b := by nlinarith
        exact mul_le_mul
          (mul_le_mul h3a h1M (by linarith [shiftedPrimeRecipSum_nonneg z]) (by positivity))
          hbv (Finset.sum_nonneg fun _ _ ↦ maxPiModError_nonneg _ _) (by positivity)
    _ = 6 * (2 + K_M) * C_bv / (Real.log b) ^ 2 := by
        field_simp [hlogb_pos.ne', (by linarith : b ≠ 0)]
    _ ≤ 6 * (2 + K_M) * C_bv / ((j : ℝ) / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hlogb_ge 2)
    _ = 24 * (2 + K_M) * C_bv / ((j : ℝ) ^ 2) := by ring

/-- **Reciprocal-prime weighted first moment of $\omega(p - 1) - \log \log p$**: there exists
$C > 0$ such that for all $x \ge 16$,
$\left|\sum_{3 \le p \le x} \frac{\omega(p - 1) - \log \log p}{p}\right| \le C \log \log x$. -/
theorem exists_abs_sum_primesLE_omega_sub_one_sub_log_log_div_le :
    ∃ C > 0, ∀ x : ℝ, 16 ≤ x →
      |∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (3 ≤ ·),
          ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) / (p : ℝ)| ≤
        C * Real.log (Real.log x) := by
  obtain ⟨B, _, C_bv, hC_bv, hBV⟩ := exists_bombieri_vinogradov_maxPiModError 3 (by norm_num)
  obtain ⟨X₀, _, hlog_le⟩ := Real.exists_threshold_rpow_log_le B (3 / 10 : ℝ) (by norm_num)
  let J₀ : ℕ := max 5 (Nat.log 2 ⌈max X₀ 32⌉₊ + 1)
  have hJ₀ : 5 ≤ J₀ := le_max_left _ _
  have h2J₀ : max X₀ 32 ≤ ((2 ^ J₀ : ℕ) : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((Nat.lt_pow_succ_log_self one_lt_two _).trans_le
      (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))).le)
  let K_M : ℝ := |EulerProduct.meisselMertensConstant| + 31 + Real.log 5
  have hK_M_nn : 0 ≤ K_M := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5); positivity
  let f : ℕ → ℝ := fun p ↦
    ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) / (p : ℝ)
  let C_init : ℝ := ∑ p ∈ (Nat.primesLE (2 ^ J₀)).filter (3 ≤ ·), |f p|
  have hC_init_nn : 0 ≤ C_init := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C_blk : ℝ := 24 * (2 + K_M) * C_bv
  let C_tot : ℝ :=
    C_init + 2 * C_blk + (5 + K_M) * (1 + |EulerProduct.meisselMertensConstant| + 30) + 1
  refine ⟨C_tot, by positivity, fun x hx ↦ ?_⟩
  have hll_gt1 : 1 < Real.log (Real.log x) := one_lt_log_log_of_sixteen_le hx
  have hll_nn : 0 ≤ Real.log (Real.log x) := (zero_lt_one.trans hll_gt1).le
  let S_all := (Nat.primesLE ⌊x⌋₊).filter (3 ≤ ·)
  have hsplit : ∑ p ∈ S_all, f p =
      (∑ p ∈ S_all.filter (· ≤ 2 ^ J₀), f p) + ∑ p ∈ S_all.filter (fun p ↦ ¬ p ≤ 2 ^ J₀), f p :=
    (Finset.sum_filter_add_sum_filter_not S_all (· ≤ 2 ^ J₀) f).symm
  have hinit_le : |∑ p ∈ S_all.filter (· ≤ 2 ^ J₀), f p| ≤ C_init :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpS, hpJ⟩; rcases mem_filter.mp hpS with ⟨hpL, hp3⟩
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpJ, Nat.prime_of_mem_primesLE hpL⟩, hp3⟩)
      fun _ _ _ ↦ abs_nonneg _)
  have htail_eq :
      S_all.filter (fun p ↦ ¬ p ≤ 2 ^ J₀) = (Nat.primesLE ⌊x⌋₊).filter (2 ^ J₀ < ·) := by
    ext p; simp only [S_all, Finset.mem_filter, not_le]
    have h3 : 3 ≤ 2 ^ J₀ := (by norm_num : 3 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right Nat.two_pos hJ₀)
    exact ⟨fun ⟨⟨hp, _⟩, hgt⟩ ↦ ⟨hp, hgt⟩, fun ⟨hp, hgt⟩ ↦ ⟨⟨hp, by omega⟩, hgt⟩⟩
  by_cases hxJ : x < ((2 ^ J₀ : ℕ) : ℝ)
  · have hemp : (Nat.primesLE ⌊x⌋₊).filter (2 ^ J₀ < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp; push Not
      exact (Nat.le_of_mem_primesLE hp).trans (Nat.floor_le_of_le hxJ.le)
    rw [hsplit, htail_eq, hemp, Finset.sum_empty, add_zero]
    exact hinit_le.trans ((le_mul_of_one_le_right hC_init_nn hll_gt1.le).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith [show 0 ≤ C_blk by positivity,
        show 0 ≤ (5 + K_M) * (1 + |EulerProduct.meisselMertensConstant| + 30) by positivity])
        hll_nn))
  · push Not at hxJ
    let K : ℕ := Nat.log 2 ⌊x⌋₊
    let B_blk (j : ℕ) := (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1))
    have htail_bd : |∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (2 ^ J₀ < ·), f p| ≤
        2 * C_blk + (5 + K_M) * EulerProduct.mertensSecondSum x := by
      rw [primesLE_filter_gt_pow_eq_biUnion x J₀,
        Finset.sum_biUnion (pairwiseDisjoint_dyadic_blocks x J₀)]
      calc |∑ j ∈ Finset.Icc J₀ K, ∑ p ∈ B_blk j, f p|
          ≤ ∑ j ∈ Finset.Icc J₀ K, |∑ p ∈ B_blk j, f p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Icc J₀ K,
              (C_blk / ((j : ℝ) ^ 2) + (5 + K_M) * ∑ p ∈ B_blk j, 1 / (p : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ abs_sum_dyadic_block_omega_sub_div_le hC_bv hJ₀ h2J₀
              hlog_le hBV (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hx
        _ = C_blk * (∑ j ∈ Finset.Icc J₀ K, 1 / ((j : ℝ) ^ 2)) +
            (5 + K_M) * ∑ j ∈ Finset.Icc J₀ K, ∑ p ∈ B_blk j, 1 / (p : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ C_blk * 2 + (5 + K_M) * EulerProduct.mertensSecondSum x := by
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (mul_le_mul_of_nonneg_left ?_ (by positivity))
            · exact (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_left (by omega : 1 ≤ J₀))
                fun _ _ _ ↦ by positivity).trans (Nat.sum_inv_sq_Icc_le_two K)
            · rw [← Finset.sum_biUnion (pairwiseDisjoint_dyadic_blocks x J₀),
                ← primesLE_filter_gt_pow_eq_biUnion x J₀, EulerProduct.mertensSecondSum_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by positivity
        _ = 2 * C_blk + (5 + K_M) * EulerProduct.mertensSecondSum x := by ring
    have hmert_le : EulerProduct.mertensSecondSum x ≤
        (1 + |EulerProduct.meisselMertensConstant| + 30) * Real.log (Real.log x) := by
      have hm := (abs_le.mp
        (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
          (by linarith : 2 ≤ x))).2
      have hlogx : (1 / 2 : ℝ) ≤ Real.log x :=
        (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
          (Real.log_le_log zero_lt_two (by linarith))
      have h15 : 15 / Real.log x ≤ 30 := by rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith [le_abs_self EulerProduct.meisselMertensConstant,
        abs_nonneg EulerProduct.meisselMertensConstant]
    rw [hsplit, htail_eq]
    have h1 := (abs_add_le _ _).trans (add_le_add hinit_le htail_bd)
    have h2 : C_init + (2 * C_blk + (5 + K_M) * EulerProduct.mertensSecondSum x) ≤
        (C_init + 2 * C_blk + (5 + K_M) * (1 + |EulerProduct.meisselMertensConstant| + 30)) *
          Real.log (Real.log x) := by
      have hC_blk_nn : 0 ≤ C_blk := by dsimp only [C_blk]; positivity
      nlinarith [mul_le_mul_of_nonneg_left hmert_le (by positivity : 0 ≤ 5 + K_M)]
    exact h1.trans
      (h2.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) hll_nn))

private lemma sum_dyadic_block_omega_sub_sq_div_le {C₂ x : ℝ} {j : ℕ} (hC₂ : 0 < C₂)
    (hHalb : ∀ T : ℝ, 16 ≤ T → ∑ p ∈ Nat.primesLE ⌊T⌋₊,
      ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log T)) ^ 2 ≤
        C₂ * T * Real.log (Real.log T) / Real.log T)
    (hj4 : 4 ≤ j) (hjK : j ≤ Nat.log 2 ⌊x⌋₊) (hx : 16 ≤ x) :
    (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1)),
        ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) ^ 2 / (p : ℝ)) ≤
      16 * (C₂ + 9) * Real.log (Real.log x) / (j : ℝ) := by
  let Tj : ℝ := ((2 ^ (j + 1) : ℕ) : ℝ)
  have hTj32 : 32 ≤ Tj := by
    dsimp only [Tj]
    exact_mod_cast (by norm_num : 32 ≤ 2 ^ 5).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega : 5 ≤ j + 1))
  have hTj_pos : 0 < Tj := by linarith
  have hlogTj_pos : 0 < Real.log Tj := Real.log_pos (by linarith)
  have hllTj_gt1 : 1 < Real.log (Real.log Tj) := one_lt_log_log_of_sixteen_le (by linarith)
  have hllx_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans (one_lt_log_log_of_sixteen_le hx)
  let Bj := (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 2 ^ j < p ∧ p ≤ 2 ^ (j + 1))
  have hB_sub : Bj ⊆ Nat.primesLE ⌊Tj⌋₊ := fun p hp ↦ by
    rw [show ⌊Tj⌋₊ = 2 ^ (j + 1) from Nat.floor_natCast _]
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2.2,
      Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1⟩
  have hsum_blk : (∑ p ∈ Bj,
        ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) ^ 2 / (p : ℝ)) ≤
      (4 / Tj) * (∑ p ∈ Nat.primesLE ⌊Tj⌋₊,
        ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log Tj)) ^ 2) +
      (4 / Tj) * ((Nat.primesLE ⌊Tj⌋₊).card : ℝ) := by
    calc _ ≤ ∑ p ∈ Bj, (2 / Tj) *
            (2 * ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log Tj)) ^ 2 + 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_lo : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hp).2.1.le
          have hp_hi : (p : ℝ) ≤ Tj := by
            dsimp only [Tj]; exact_mod_cast (Finset.mem_filter.mp hp).2.2
          have h2j : Tj = 2 * ((2 ^ j : ℕ) : ℝ) := by
            dsimp only [Tj]; push_cast; rw [pow_succ]; ring
          have hinv : (p : ℝ)⁻¹ ≤ 2 / Tj := by
            rw [le_div_iff₀ hTj_pos, inv_mul_le_iff₀ (by linarith : (0 : ℝ) < p)]; linarith
          have hll_p := abs_log_log_sub_log_log_le_one (a := ((2 ^ j : ℕ) : ℝ)) (b := Tj)
            (by
              exact_mod_cast
                (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right Nat.two_pos hj4))
            hp_lo hp_hi h2j.le
          have hsq : ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) ^ 2 ≤
              2 * ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log Tj)) ^ 2 + 2 := by
            have h1 : (Real.log (Real.log (p : ℝ)) - Real.log (Real.log Tj)) ^ 2 ≤ 1 := by
              rw [← sq_abs]
              exact (pow_le_pow_left₀ (abs_nonneg _) hll_p 2).trans_eq (by norm_num)
            nlinarith [sq_nonneg (((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log Tj)) +
              (Real.log (Real.log (p : ℝ)) - Real.log (Real.log Tj)))]
          rw [div_eq_inv_mul]; exact mul_le_mul hinv hsq (sq_nonneg _) (by positivity)
      _ ≤ ∑ p ∈ Nat.primesLE ⌊Tj⌋₊, (2 / Tj) *
            (2 * ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log Tj)) ^ 2 + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ ↦ by positivity
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]; ring
  have hTj_le_2x : Tj ≤ 2 * x := by
    have h2K : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ :=
      Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne'
    have h1 : 2 ^ (j + 1) ≤ 2 * ⌊x⌋₊ := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_right Nat.two_pos hjK).trans h2K)
    have h1' : Tj ≤ ((2 * ⌊x⌋₊ : ℕ) : ℝ) := by dsimp only [Tj]; exact_mod_cast h1
    exact h1'.trans (by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ x)])
  have hllTj_le : Real.log (Real.log Tj) ≤ 2 * Real.log (Real.log x) := by
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogTj_le : Real.log Tj ≤ 2 * Real.log x := calc
      Real.log Tj ≤ Real.log (2 * x) := Real.log_le_log hTj_pos hTj_le_2x
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero (by linarith)
      _ ≤ 2 * Real.log x := by linarith [Real.log_le_log zero_lt_two (by linarith : (2 : ℝ) ≤ x)]
    have hll1 := one_lt_log_log_of_sixteen_le hx
    calc Real.log (Real.log Tj)
        ≤ Real.log (2 * Real.log x) := Real.log_le_log hlogTj_pos hlogTj_le
      _ = Real.log 2 + Real.log (Real.log x) := Real.log_mul two_ne_zero hlogx.ne'
      _ ≤ 2 * Real.log (Real.log x) := by linarith [Real.log_two_lt_d9]
  have hlogTj_ge : (j : ℝ) / 2 ≤ Real.log Tj := by
    have h1 : Real.log Tj = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
      dsimp only [Tj]; push_cast; rw [Real.log_pow]; push_cast; rfl
    rw [h1]; push_cast; nlinarith [Real.log_two_gt_d9]
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  calc _ ≤ (4 / Tj) * (C₂ * Tj * Real.log (Real.log Tj) / Real.log Tj) +
            (4 / Tj) * (9 * (Tj / Real.log Tj)) :=
          hsum_blk.trans (add_le_add
            (mul_le_mul_of_nonneg_left (hHalb Tj (by linarith)) (by positivity))
            (mul_le_mul_of_nonneg_left (card_primesLE_le_nine_div_log (by linarith))
              (by positivity)))
    _ ≤ (4 / Tj) * (C₂ * Tj * Real.log (Real.log Tj) / Real.log Tj) +
          (4 / Tj) * (9 * (Tj * Real.log (Real.log Tj) / Real.log Tj)) := by
        gcongr; exact le_mul_of_one_le_right hTj_pos.le hllTj_gt1.le
    _ = 4 * (C₂ + 9) * Real.log (Real.log Tj) / Real.log Tj := by
        field_simp [hTj_pos.ne', hlogTj_pos.ne']
    _ ≤ 4 * (C₂ + 9) * (2 * Real.log (Real.log x)) / ((j : ℝ) / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hllTj_le (by positivity))
          (by positivity) hlogTj_ge
    _ = 16 * (C₂ + 9) * Real.log (Real.log x) / (j : ℝ) := by ring

/-- **Reciprocal-prime weighted second moment of $\omega(p - 1) - \log \log p$**: there exists
$C > 0$ such that for all $x \ge 16$,
$\sum_{3 \le p \le x} \frac{(\omega(p - 1) - \log \log p)^2}{p} \le C (\log \log x)^2$. -/
theorem exists_sum_primesLE_omega_sub_one_sub_log_log_sq_div_le :
    ∃ C > 0, ∀ x : ℝ, 16 ≤ x →
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (3 ≤ ·),
        ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) ^ 2 / (p : ℝ) ≤
          C * (Real.log (Real.log x)) ^ 2 := by
  obtain ⟨C₂, hC₂, hHalb⟩ := exists_sum_primesLE_omega_sub_one_sub_log_log_sq_le
  let g : ℕ → ℝ := fun p ↦
    ((cardDistinctFactors (p - 1) : ℝ) - Real.log (Real.log (p : ℝ))) ^ 2 / (p : ℝ)
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg p)
  let C_init : ℝ := ∑ p ∈ (Nat.primesLE 16).filter (3 ≤ ·), g p
  have hC_init_nn : 0 ≤ C_init := Finset.sum_nonneg fun p _ ↦ hg_nn p
  refine ⟨C_init + 48 * (C₂ + 9) + 1, by positivity, fun x hx ↦ ?_⟩
  have hll_gt1 : 1 < Real.log (Real.log x) := one_lt_log_log_of_sixteen_le hx
  let S_all := (Nat.primesLE ⌊x⌋₊).filter (3 ≤ ·)
  have hsplit : ∑ p ∈ S_all, g p =
      (∑ p ∈ S_all.filter (· ≤ 16), g p) + ∑ p ∈ S_all.filter (fun p ↦ ¬ p ≤ 16), g p :=
    (Finset.sum_filter_add_sum_filter_not S_all (· ≤ 16) g).symm
  have hinit_le : (∑ p ∈ S_all.filter (· ≤ 16), g p) ≤ C_init :=
    sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpS, hp16⟩; rcases mem_filter.mp hpS with ⟨hpL, hp3⟩
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp16, Nat.prime_of_mem_primesLE hpL⟩, hp3⟩)
      fun p _ _ ↦ hg_nn p
  have htail_eq : S_all.filter (fun p ↦ ¬ p ≤ 16) = (Nat.primesLE ⌊x⌋₊).filter (2 ^ 4 < ·) := by
    ext p
    simp only [S_all, Finset.mem_filter, not_le]
    exact ⟨fun ⟨⟨hp, _⟩, hgt⟩ ↦ ⟨hp, by omega⟩, fun ⟨hp, hgt⟩ ↦ ⟨⟨hp, by omega⟩, by omega⟩⟩
  let K : ℕ := Nat.log 2 ⌊x⌋₊
  have hharm : (∑ j ∈ Finset.Icc 4 K, (j : ℝ)⁻¹) ≤ 3 * Real.log (Real.log x) := by
    have h1 : (∑ j ∈ Finset.Icc 4 K, (j : ℝ)⁻¹) ≤ 1 + Real.log (K : ℝ) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left (b := K) (by omega : 1 ≤ 4))
        (f := fun j : ℕ ↦ (j : ℝ)⁻¹) fun _ _ _ ↦ by positivity
      have heq : (harmonic K : ℝ) = ∑ j ∈ Finset.Icc 1 K, (j : ℝ)⁻¹ := by
        simp [harmonic_eq_sum_Icc]
      linarith [harmonic_le_one_add_log K]
    have hK4 : 4 ≤ K :=
      (by decide : 4 = Nat.log 2 16).trans_le (Nat.log_mono_right (Nat.le_floor hx))
    have hK_le : (K : ℝ) ≤ 2 * Real.log x := by
      have h2K : ((2 ^ K : ℕ) : ℝ) ≤ x :=
        ((Nat.cast_le (α := ℝ)).mpr
          (Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne')).trans
          (Nat.floor_le (by linarith))
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ)) h2K
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
      nlinarith [Real.log_two_gt_d9]
    have hlogK : Real.log (K : ℝ) ≤ 1 + Real.log (Real.log x) := by
      calc Real.log (K : ℝ) ≤ Real.log (2 * Real.log x) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) hK_le
        _ = Real.log 2 + Real.log (Real.log x) :=
            Real.log_mul two_ne_zero (Real.log_pos (by linarith)).ne'
        _ ≤ 1 + Real.log (Real.log x) := by linarith [Real.log_two_lt_d9]
    linarith
  have htail_bd : (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (2 ^ 4 < ·), g p) ≤
      48 * (C₂ + 9) * (Real.log (Real.log x)) ^ 2 := by
    rw [primesLE_filter_gt_pow_eq_biUnion x 4,
      Finset.sum_biUnion (pairwiseDisjoint_dyadic_blocks x 4)]
    calc _ ≤ ∑ j ∈ Finset.Icc 4 K, 16 * (C₂ + 9) * Real.log (Real.log x) / (j : ℝ) :=
            Finset.sum_le_sum fun j hj ↦ sum_dyadic_block_omega_sub_sq_div_le hC₂ hHalb
              (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hx
      _ = (16 * (C₂ + 9) * Real.log (Real.log x)) * ∑ j ∈ Finset.Icc 4 K, (j : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]
      _ ≤ (16 * (C₂ + 9) * Real.log (Real.log x)) * (3 * Real.log (Real.log x)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 48 * (C₂ + 9) * (Real.log (Real.log x)) ^ 2 := by ring
  rw [hsplit, htail_eq]
  have h1 : C_init ≤ C_init * (Real.log (Real.log x)) ^ 2 :=
    le_mul_of_one_le_right hC_init_nn (by nlinarith)
  nlinarith [sq_nonneg (Real.log (Real.log x))]

end ArithmeticFunction
