module

public import PaperLib.NumberTheory.Sieve.CombinatorialSieve
public import PaperLib.NumberTheory.Sieve.ProgressionReciprocal

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Totient Congruence Sieving via the Fundamental Lemma

This module develops unconditional upper bounds for `# {1 ≤ n ≤ N : ¬ p ∣ n.totient}` and
`# {1 ≤ n ≤ N : ¬ primorial M ∣ n.totient}` using the combinatorial sieve Fundamental Lemma
(`Nat.siftedSeqSum_le_of_satisfiesSieveAxioms`) and the progression prime-reciprocal asymptotic
(`Nat.exists_abs_sum_inv_primesCongrOne_sub_le`):

1. **Congruence divisibility obstruction**: if a prime `q ≡ 1 [MOD p]` divides `n`, then
   `p ∣ n.totient`; consequently every positive integer `n ≤ N` with `¬ p ∣ n.totient` is free
   of prime factors in `Nat.primesCongrOne p z`.
2. **Sieve axiom `(A₂)` for `Nat.primesCongrOne p z`**: using two-parameter polynomial-log
   Siegel–Walfisz (`Chebyshev.exists_siegel_walfisz_thetaIntMod`) and Abel summation with weight
   `1 / k`, verifies `Nat.SatisfiesSieveAxiomA2` of dimension `1 / (p - 1 : ℝ)` for the excluded set
   of primes up to `z` not congruent to `1` modulo `p`.
3. **Unconditional Fundamental Lemma bounds**: obtains `Nat.exists_card_filter_not_dvd_totient_le`,
   `# {1 ≤ n ≤ N : ¬ p ∣ n.totient} ≤ C * N / (Real.log N) ^ (1 / (p - 1 : ℝ))` for every prime
   `p ≥ 3`, together with the primorial corollary
   `Nat.exists_card_filter_not_primorial_dvd_totient_le` and concrete separation witnesses.

## Main declarations

- `Nat.nonCongrOnePrimes`: primes `q ≤ ⌊z⌋₊` not congruent to `1` modulo `p`.
- `Nat.dvd_totient_of_prime_dvd_of_modEq_one`,
  `Nat.gcd_siftingPrimeProd_nonCongrOnePrimes_eq_one_of_not_dvd_totient`,
  `Nat.card_filter_not_dvd_totient_le_siftedSeqSum`: congruence obstruction and sieve
  majorization.
- `Nat.exists_satisfiesSieveAxiomA2_nonCongrOnePrimes`: Siegel–Walfisz verification of axiom
  `(A₂)` for primes congruent to `1` modulo `p`.
- `Nat.exists_card_filter_not_dvd_totient_le`, `Nat.card_filter_not_two_dvd_totient_le`,
  `Nat.exists_card_filter_not_primorial_dvd_totient_le`: unconditional power-logarithmic upper
  bounds for `p ∤ φ(n)` and `M# ∤ φ(n)`.
- `Nat.three_dvd_totient_twentyOne`, `Nat.not_three_dvd_totient_three`,
  `Nat.exists_card_filter_not_dvd_totient_pos`: concrete congruence and non-vacuity witnesses.

## References

* Pei Gao, Qiyu Yang, *An improved upper bound for the distribution of iterated Euler totient
  functions*, arXiv:2506.23882 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset

namespace Nat

section CongruenceObstruction

/-- Finite set of primes `q ≤ ⌊z⌋₊` that are not congruent to `1` modulo `p`. Used as the
excluded prime set in `Nat.siftingPrimes` so that `Nat.siftingPrimes (nonCongrOnePrimes p z) z =
Nat.primesCongrOne p z`. -/
noncomputable def nonCongrOnePrimes (p : ℕ) (z : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊z⌋₊).filter (fun q ↦ ¬ q ≡ 1 [MOD p])

/-- Definitional formula for `Nat.nonCongrOnePrimes`. -/
lemma nonCongrOnePrimes_def (p : ℕ) (z : ℝ) :
    nonCongrOnePrimes p z = (Nat.primesLE ⌊z⌋₊).filter (fun q ↦ ¬ q ≡ 1 [MOD p]) := rfl

/-- Membership characterization for `Nat.nonCongrOnePrimes`. -/
@[simp, grind =]
lemma mem_nonCongrOnePrimes_iff {p q : ℕ} {z : ℝ} :
    q ∈ nonCongrOnePrimes p z ↔ q.Prime ∧ q ≤ ⌊z⌋₊ ∧ ¬ q ≡ 1 [MOD p] := by
  rw [nonCongrOnePrimes_def, Finset.mem_filter, Nat.mem_primesLE]
  tauto

/-- Every element of `Nat.nonCongrOnePrimes p z` is prime. -/
lemma prime_of_mem_nonCongrOnePrimes {p q : ℕ} {z : ℝ} (hq : q ∈ nonCongrOnePrimes p z) :
    q.Prime := (mem_nonCongrOnePrimes_iff.mp hq).1

/-- Sifting primes outside `Nat.nonCongrOnePrimes p z` equal `Nat.primesCongrOne p z`. -/
@[simp, grind =]
theorem siftingPrimes_nonCongrOnePrimes_eq (p : ℕ) (z : ℝ) :
    siftingPrimes (nonCongrOnePrimes p z) z = primesCongrOne p z := by
  rw [siftingPrimes_eq_primesLE_sdiff, nonCongrOnePrimes_def, primesCongrOne_def]
  ext q
  simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]
  exact ⟨fun ⟨hq, hmod⟩ ↦ ⟨hq, hmod hq⟩, fun ⟨hq, hmod⟩ ↦ ⟨hq, fun _ ↦ hmod⟩⟩

/-- Sifting Euler product over `Nat.primesCongrOne p z` for reciprocal density `1 / q`. -/
theorem sieveEulerProd_nonCongrOnePrimes (p : ℕ) (z : ℝ) :
    sieveEulerProd (nonCongrOnePrimes p z) (fun d ↦ 1 / (d : ℝ)) z =
      ∏ q ∈ primesCongrOne p z, (1 - 1 / (q : ℝ)) := by
  rw [sieveEulerProd_eq_prod, siftingPrimes_nonCongrOnePrimes_eq]

/-- If a prime `q ≡ 1 [MOD p]` divides `n`, then `p ∣ n.totient`. -/
theorem dvd_totient_of_prime_dvd_of_modEq_one {p q n : ℕ} (hq : q.Prime)
    (hmod : q ≡ 1 [MOD p]) (hqn : q ∣ n) : p ∣ n.totient := by
  have hpq : p ∣ q - 1 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub hq.one_le, Nat.cast_one]
    exact (Int.modEq_comm.mp (Int.natCast_modEq_iff.mpr hmod)).dvd
  rw [← Nat.totient_prime hq] at hpq
  exact hpq.trans (Nat.totient_dvd_of_dvd hqn)

/-- If `¬ p ∣ n.totient`, then `n` is coprime to `siftingPrimeProd (nonCongrOnePrimes p z) z`. -/
theorem gcd_siftingPrimeProd_nonCongrOnePrimes_eq_one_of_not_dvd_totient {p n : ℕ} (z : ℝ)
    (hnd : ¬ p ∣ n.totient) :
    Nat.gcd n (siftingPrimeProd (nonCongrOnePrimes p z) z) = 1 := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  refine Nat.coprime_of_dvd' fun q hq hqn hqP ↦ ?_
  have hmem : q ∈ primesCongrOne p z := by
    simpa only [siftingPrimes_nonCongrOnePrimes_eq] using
      (dvd_siftingPrimeProd_iff_of_prime hq).mp hqP
  exact False.elim (hnd
    (dvd_totient_of_prime_dvd_of_modEq_one hq (mem_primesCongrOne_iff.mp hmem).2.2 hqn))

/-- Majorization of `# {1 ≤ n ≤ N : ¬ p ∣ n.totient}` by the sifted sequence sum of the constant
sequence `1` up to `N` with sifting modulus `siftingPrimeProd (nonCongrOnePrimes p z) z`. -/
theorem card_filter_not_dvd_totient_le_siftedSeqSum (p N : ℕ) (z : ℝ) :
    (((Finset.Icc 1 N).filter (fun n ↦ ¬ p ∣ n.totient)).card : ℝ) ≤
      siftedSeqSum (fun _ ↦ 1) N (siftingPrimeProd (nonCongrOnePrimes p z) z) := by
  rw [siftedSeqSum_def, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hnd⟩
    exact Finset.mem_filter.mpr
      ⟨hn_icc, gcd_siftingPrimeProd_nonCongrOnePrimes_eq_one_of_not_dvd_totient z hnd⟩

end CongruenceObstruction

section ProgressionAxiomA2

private lemma one_le_log_of_three_le_local {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x :=
  (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_d9.le.trans (by linarith))

private lemma log_sub_log_bounds_local {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b - a) / a := by
  have hb : 0 < b := ha.trans_le hab
  rw [← Real.log_div hb.ne' ha.ne']
  have h1 : 1 - a / b ≤ Real.log (b / a) := by
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hlog
    linarith [Real.log_div hb.ne' ha.ne']
  have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (_root_.div_pos hb ha)
  constructor
  · calc (b - a) / b = 1 - a / b := by field_simp [hb.ne']
      _ ≤ Real.log (b / a) := h1
  · calc Real.log (b / a) ≤ b / a - 1 := h2
      _ = (b - a) / a := by field_simp [ha.ne']

private lemma abs_sum_Ioc_inv_sub_log_le {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    |(∑ n ∈ Finset.Ioc ⌊w⌋₊ ⌊z⌋₊, 1 / (n : ℝ)) - Real.log (z / w)| ≤ 3 := by
  set M := ⌊w⌋₊
  set N := ⌊z⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor hw
  have hMN : M ≤ N := Nat.floor_mono hwz
  have hsum_bd_gen : ∀ K : ℕ, M ≤ K →
      Real.log (((K + 1 : ℕ) : ℝ)) - Real.log (((M + 1 : ℕ) : ℝ)) ≤
        (∑ n ∈ Finset.Ioc M K, 1 / (n : ℝ)) ∧
        (∑ n ∈ Finset.Ioc M K, 1 / (n : ℝ)) ≤ Real.log (K : ℝ) - Real.log (M : ℝ) := by
    intro K hMK
    induction K, hMK using Nat.le_induction with
    | base => simp
    | @succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
      have hb1 := log_sub_log_bounds_local hk_pos hkle
      rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring] at hb1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk1le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_succ (k + 1))
      have hb2 := log_sub_log_bounds_local hk1_pos hk1le
      rw [show ((k + 1 + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring] at hb2
      exact ⟨by linarith [ih.1, hb2.2], by linarith [ih.2, hb1.1]⟩
  have hsum_bd := hsum_bd_gen N hMN
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hM_le_w : (M : ℝ) ≤ w := Nat.floor_le (by linarith)
  have hw_lt_M1 : w < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one w
  have hN_le_z : (N : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hz_lt_N1 : z < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one z
  have hlw : Real.log (M : ℝ) ≤ Real.log w := Real.log_le_log hM_pos hM_le_w
  have hlw1 : Real.log w ≤ Real.log (((M + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by linarith) hw_lt_M1.le
  have hlz : Real.log (N : ℝ) ≤ Real.log z := Real.log_le_log hN_pos hN_le_z
  have hlz1 : Real.log z ≤ Real.log (((N + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by linarith) hz_lt_N1.le
  have hstepM : Real.log (((M + 1 : ℕ) : ℝ)) - Real.log (M : ℝ) ≤ 1 := by
    have hb := (log_sub_log_bounds_local hM_pos (Nat.cast_le.mpr (Nat.le_succ M))).2
    rw [show ((M + 1 : ℕ) : ℝ) - M = 1 by push_cast; ring] at hb
    exact hb.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ M)) hM_pos.le)
  have hstepN : Real.log (((N + 1 : ℕ) : ℝ)) - Real.log (N : ℝ) ≤ 1 := by
    have hb := (log_sub_log_bounds_local hN_pos (Nat.cast_le.mpr (Nat.le_succ N))).2
    rw [show ((N + 1 : ℕ) : ℝ) - N = 1 by push_cast; ring] at hb
    exact hb.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ N)) hN_pos.le)
  rw [Real.log_div (by linarith) (by linarith), abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma sum_Ioc_abel_diff_local {E w : ℕ → ℝ} {M N : ℕ} (hMN : M < N) :
    (∑ n ∈ Finset.Ioc M N, (E n - E (n - 1)) * w n) =
      E N * w N - E M * w (M + 1) + ∑ k ∈ Finset.Ico (M + 1) N, E k * (w k - w (k + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    rw [Nat.Ioc_succ_singleton, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      Nat.add_sub_cancel]
    ring
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hk, Nat.add_sub_cancel]
    ring

private lemma thetaIntMod_step_local (n p : ℕ) (hn : 1 ≤ n) :
    Chebyshev.thetaIntMod (n : ℝ) p 1 - Chebyshev.thetaIntMod ((n - 1 : ℕ) : ℝ) p 1 =
      if n.Prime ∧ n ≡ 1 [MOD p] then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def, Nat.floor_natCast, Nat.floor_natCast]
  have hsp : Finset.Ioc 0 n = Finset.Ioc 0 (n - 1) ∪ {n} := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]; omega
  rw [hsp, Finset.filter_union, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have := Finset.mem_singleton.mp (Finset.mem_filter.mp h2).1; omega)]
  simp only [Finset.filter_singleton, ← Int.natCast_modEq_iff, Nat.cast_one]
  split_ifs <;> simp

private lemma thetaIntMod_triv_error_local (k p : ℕ) (hp : 1 ≤ p) (hk : 2 ≤ k) :
    |Chebyshev.thetaIntMod (k : ℝ) p 1 - (k : ℝ) / (p.totient : ℝ)| ≤
      (k : ℝ) * Real.log (k : ℝ) + (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hθ_nn : 0 ≤ Chebyshev.thetaIntMod (k : ℝ) p 1 := by
    rw [Chebyshev.thetaIntMod_def]
    exact Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
  have hθ_le : Chebyshev.thetaIntMod (k : ℝ) p 1 ≤ (k : ℝ) * Real.log (k : ℝ) := by
    rw [Chebyshev.thetaIntMod_def, Nat.floor_natCast]
    exact (Finset.sum_le_sum (g := fun _ ↦ Real.log (k : ℝ)) fun _ hq ↦ Real.log_le_log
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ Real.log_natCast_nonneg _).trans_eq (by simp))
  have htot1 : (1 : ℝ) ≤ p.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  have hdiv_le : (k : ℝ) / (p.totient : ℝ) ≤ (k : ℝ) := _root_.div_le_self hk_pos.le htot1
  have hdiv_nn : (0 : ℝ) ≤ (k : ℝ) / (p.totient : ℝ) := by positivity
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma sum_Ico_inv_mul_log_sq_le_local {M N : ℕ} (hM : 3 ≤ M) (hMN : M ≤ N) :
    (∑ k ∈ Finset.Ico (M + 1) N, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) ≤
      1 / Real.log (M : ℝ) := by
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  have hstep : ∀ k : ℕ, 4 ≤ k → 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤
      1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ) := by
    intro k hk
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    set u := Real.log ((k - 1 : ℕ) : ℝ)
    set v := Real.log (k : ℝ)
    have hu_pos : 0 < u := Real.log_pos (by exact_mod_cast (by omega : 1 < k - 1))
    have huv : u ≤ v := Real.log_le_log hk1_pos (by exact_mod_cast (by omega : k - 1 ≤ k))
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hlog_step : 1 / (k : ℝ) ≤ v - u := by
      have h := (log_sub_log_bounds_local hk1_pos
        (by exact_mod_cast (by omega : k - 1 ≤ k) : ((k - 1 : ℕ) : ℝ) ≤ k)).1
      rwa [show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring] at h
    calc _ = (1 / (k : ℝ)) / v ^ 2 := (div_div ..).symm
      _ ≤ (v - u) / v ^ 2 := div_le_div_of_nonneg_right hlog_step (by positivity)
      _ ≤ (v - u) / (u * v) := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by positivity)
          (by rw [sq]; exact mul_le_mul_of_nonneg_right huv hv_pos.le)
      _ = 1 / u - 1 / v := by field_simp [hu_pos.ne', hv_pos.ne']
  have htel : ∀ K : ℕ, M + 1 ≤ K →
      (∑ k ∈ Finset.Ico (M + 1) K, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) ≤
        1 / Real.log (M : ℝ) - 1 / Real.log ((K - 1 : ℕ) : ℝ) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, Nat.add_sub_cancel]; linarith [hstep k (by omega)]
  have : 0 < Real.log ((N - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N - 1))
  linarith [htel N hlt, show (0 : ℝ) ≤ 1 / Real.log ((N - 1 : ℕ) : ℝ) by positivity]

/-- Logarithmic progression prime-sum asymptotic for `q ≡ 1 [MOD p]` on `[w, z]`: for every
integer `p ≥ 1`, there exists `C > 0` such that for all `2 ≤ w ≤ z`,
`|(∑ q ∈ (Nat.primesCongrOne p z).filter (fun q ↦ w ≤ q), (Real.log q) / q) -
  (Real.log (z / w)) / (p.totient : ℝ)| ≤ C`. -/
theorem exists_abs_sum_primesCongrOne_log_div_sub_le (p : ℕ) (hp : 1 ≤ p) :
    ∃ C > 0, ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      |(∑ q ∈ (primesCongrOne p z).filter (fun q : ℕ ↦ w ≤ (q : ℝ)), Real.log (q : ℝ) / q) -
          Real.log (z / w) / (p.totient : ℝ)| ≤ C := by
  obtain ⟨C₁, hC₁, hSW⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 2 zero_lt_one
  let C_e : ℝ := max C₁ (((p : ℝ) + 1) ^ 3 + ((p : ℝ) + 1) ^ 2)
  have hCe_pos : 0 < C_e := lt_max_of_lt_left hC₁
  refine ⟨4 * C_e + 12, by positivity, fun w z hw hwz ↦ ?_⟩
  set M := ⌊w⌋₊
  set N := ⌊z⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor hw
  have hMN : M ≤ N := Nat.floor_mono hwz
  let T : Finset ℕ := (Finset.Ioc M N).filter (fun q : ℕ ↦ q.Prime ∧ q ≡ 1 [MOD p])
  let S : Finset ℕ := (primesCongrOne p z).filter (fun q : ℕ ↦ w ≤ (q : ℝ))
  have hT_sub : T ⊆ S := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqp, hqm⟩
    rcases Finset.mem_Ioc.mp hqI with ⟨hqM, hqN⟩
    have hle_z : (q : ℝ) ≤ z := (Nat.cast_le.mpr hqN).trans (Nat.floor_le (by linarith))
    have hge_w : w ≤ (q : ℝ) :=
      (Nat.lt_floor_add_one w).le.trans (by exact_mod_cast (by omega : M + 1 ≤ q))
    exact Finset.mem_filter.mpr ⟨mem_primesCongrOne_iff.mpr ⟨hqp, hle_z, hqm⟩, hge_w⟩
  have hS_sdiff : S \ T ⊆ {M} := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqS, hqT⟩
    rcases Finset.mem_filter.mp hqS with ⟨hqP, hqw⟩
    rcases mem_primesCongrOne_iff_le_floor.mp hqP with ⟨hqp, hqN, hqm⟩
    have hle_M : q ≤ M := by
      by_contra! hlt
      exact hqT (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hqN⟩, hqp, hqm⟩)
    exact Finset.mem_singleton.mpr (Nat.cast_injective (R := ℝ)
      (le_antisymm (by exact_mod_cast hle_M) ((Nat.floor_le (by linarith)).trans hqw)))
  have hST_diff : |(∑ q ∈ S, Real.log (q : ℝ) / q) - (∑ q ∈ T, Real.log (q : ℝ) / q)| ≤ 1 := by
    rw [← Finset.sum_sdiff hT_sub, add_sub_cancel_right,
      abs_of_nonneg (Finset.sum_nonneg fun q _ ↦
        div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q))]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sdiff fun q _ _ ↦
      div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)).trans ?_
    rw [Finset.sum_singleton, div_le_one (by exact_mod_cast (by omega : 0 < M))]
    exact (Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < M))).trans (by linarith)
  have htp : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  let E : ℕ → ℝ := fun k ↦ Chebyshev.thetaIntMod (k : ℝ) p 1 - (k : ℝ) / (p.totient : ℝ)
  have hE_bd : ∀ k : ℕ, 3 ≤ k → |E k| ≤ C_e * (k : ℝ) / (Real.log (k : ℝ)) ^ 2 := by
    intro k hk
    have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    by_cases hp_le : (p : ℝ) ≤ (Real.log (k : ℝ)) ^ (1 : ℝ)
    · have hsw := hSW (k : ℝ) (by exact_mod_cast hk) p hp hp_le 1 isCoprime_one_left
      rw [Real.rpow_two] at hsw
      have hC_le : C₁ ≤ C_e := le_max_left _ _
      exact hsw.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg k)) (pow_nonneg hlk_pos.le 2))
    · have hp_lt : Real.log (k : ℝ) < (p : ℝ) + 1 := by
        rw [Real.rpow_one] at hp_le; linarith
      rw [le_div_iff₀ (pow_pos hlk_pos 2)]
      have htriv := thetaIntMod_triv_error_local k p hp (by omega)
      calc |E k| * (Real.log (k : ℝ)) ^ 2
          ≤ ((k : ℝ) * Real.log (k : ℝ) + (k : ℝ)) * (Real.log (k : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right htriv (by positivity)
        _ = ((Real.log (k : ℝ)) ^ 3 + (Real.log (k : ℝ)) ^ 2) * (k : ℝ) := by ring
        _ ≤ (((p : ℝ) + 1) ^ 3 + ((p : ℝ) + 1) ^ 2) * (k : ℝ) := by gcongr
        _ ≤ C_e * (k : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hT_eq : (∑ q ∈ T, Real.log (q : ℝ) / q) =
      (∑ k ∈ Finset.Ioc M N, 1 / (k : ℝ)) / (p.totient : ℝ) +
        ∑ k ∈ Finset.Ioc M N, (E k - E (k - 1)) * (1 / (k : ℝ)) := by
    rw [show T = (Finset.Ioc M N).filter (fun q : ℕ ↦ q.Prime ∧ q ≡ 1 [MOD p]) from rfl,
      Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hkp : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [show (1 / (k : ℝ)) / (p.totient : ℝ) + (E k - E (k - 1)) * (1 / (k : ℝ)) =
        (Chebyshev.thetaIntMod (k : ℝ) p 1 -
          Chebyshev.thetaIntMod ((k - 1 : ℕ) : ℝ) p 1) * (1 / (k : ℝ)) by
      dsimp only [E]; rw [Nat.cast_sub hk1, Nat.cast_one]; ring, thetaIntMod_step_local k p hk1]
    split_ifs <;> simp [div_eq_mul_inv]
  have hmain_err : |(∑ k ∈ Finset.Ioc M N, 1 / (k : ℝ)) / (p.totient : ℝ) -
      Real.log (z / w) / (p.totient : ℝ)| ≤ 3 := by
    rw [← sub_div, abs_div, abs_of_pos htp]
    exact div_le_of_le_mul₀ htp.le (by positivity)
      ((abs_sum_Ioc_inv_sub_log_le hw hwz).trans (by
        have : (1 : ℝ) ≤ p.totient := by exact_mod_cast Nat.totient_pos.mpr hp
        nlinarith))
  have habel_err : |∑ k ∈ Finset.Ioc M N, (E k - E (k - 1)) * (1 / (k : ℝ))| ≤ 4 * C_e + 6 := by
    rcases eq_or_lt_of_le hMN with heq | hlt
    · rw [heq, Finset.Ioc_self, Finset.sum_empty, abs_zero]
      positivity
    rw [sum_Ioc_abel_diff_local hlt]
    have hN3 : 3 ≤ N := by omega
    have hEN : |E N * (1 / (N : ℝ))| ≤ C_e := by
      have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hlN1 := one_le_log_of_three_le_local (by exact_mod_cast hN3 : (3 : ℝ) ≤ N)
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hNp), mul_one_div]
      calc |E N| / (N : ℝ) ≤ (C_e * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) / (N : ℝ) :=
            div_le_div_of_nonneg_right (hE_bd N hN3) hNp.le
        _ = C_e / (Real.log (N : ℝ)) ^ 2 := by field_simp [hNp.ne']
        _ ≤ C_e / 1 := div_le_div_of_nonneg_left hCe_pos.le zero_lt_one (by nlinarith)
        _ = C_e := div_one _
    have hEM : |E M * (1 / ((M + 1 : ℕ) : ℝ))| ≤ C_e + 4 := by
      have hMp1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hMp1), mul_one_div]
      by_cases hM2eq : M = 2
      · rw [hM2eq]
        have htri := thetaIntMod_triv_error_local 2 p hp le_rfl
        have hlog2 : Real.log (2 : ℝ) ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
        have : |E 2| / (3 : ℝ) ≤ (2 * Real.log 2 + 2) / 3 := by
          exact div_le_div_of_nonneg_right htri (by norm_num)
        norm_num at this ⊢
        linarith [hCe_pos]
      · have hM3 : 3 ≤ M := by omega
        have hMp : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        have hlM1 := one_le_log_of_three_le_local (by exact_mod_cast hM3 : (3 : ℝ) ≤ M)
        calc |E M| / ((M + 1 : ℕ) : ℝ)
            ≤ |E M| / (M : ℝ) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hMp (Nat.cast_le.mpr (Nat.le_succ M))
          _ ≤ (C_e * (M : ℝ) / (Real.log (M : ℝ)) ^ 2) / (M : ℝ) :=
              div_le_div_of_nonneg_right (hE_bd M hM3) hMp.le
          _ = C_e / (Real.log (M : ℝ)) ^ 2 := by field_simp [hMp.ne']
          _ ≤ C_e + 4 := by
              have : C_e / (Real.log (M : ℝ)) ^ 2 ≤ C_e :=
                _root_.div_le_self hCe_pos.le (by nlinarith)
              linarith
    have hsum_bd : |∑ k ∈ Finset.Ico (M + 1) N, E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
        2 * C_e := by
      have hk_term : ∀ k ∈ Finset.Ico (M + 1) N,
          |E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
            C_e * (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) := by
        intro k hk
        have hk3 : 3 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
        have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hdiff_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hkp (Nat.cast_le.mpr (Nat.le_succ k)))
        have hdiff_eq : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hkp.ne', hk1p.ne']; ring
        have hdiff_le : 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ 1 / (k : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hkp)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ k)) hkp.le)
        rw [abs_mul, abs_of_nonneg hdiff_nn, hdiff_eq]
        calc |E k| * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))
            ≤ (C_e * (k : ℝ) / (Real.log (k : ℝ)) ^ 2) * (1 / (k : ℝ) ^ 2) :=
              mul_le_mul (hE_bd k hk3) hdiff_le (by positivity) (by positivity)
          _ = C_e * (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) := by
              have hlk0 : Real.log (k : ℝ) ≠ 0 :=
                (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
              field_simp [hkp.ne', hlk0]
      refine ((abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hk_term)).trans ?_
      rw [← Finset.mul_sum]
      by_cases hM2eq : M = 2
      · rw [hM2eq]
        by_cases hN4 : 4 ≤ N
        · have hIco_split : Finset.Ico (2 + 1) N = insert 3 (Finset.Ico 4 N) := by
            ext k
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hIco_split, Finset.sum_insert (by simp)]
          have htail := sum_Ico_inv_mul_log_sq_le_local (M := 3) (N := N) le_rfl (by omega)
          have hlog3 : 1 ≤ Real.log (3 : ℝ) := one_le_log_of_three_le_local le_rfl
          have hterm3 : 1 / ((3 : ℝ) * (Real.log (3 : ℝ)) ^ 2) ≤ 1 / 3 := by
            refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
            nlinarith
          have htail_le : 1 / Real.log (3 : ℝ) ≤ 1 := div_le_one_of_le₀ hlog3 (by positivity)
          push_cast at htail ⊢
          have hsum_le2 : 1 / ((3 : ℝ) * (Real.log (3 : ℝ)) ^ 2) +
              ∑ k ∈ Finset.Ico 4 N, 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤ 2 := by
            linarith
          nlinarith [hCe_pos]
        · have hIco_empty : Finset.Ico (2 + 1) N = ∅ := Finset.Ico_eq_empty_of_le (by omega)
          rw [hIco_empty, Finset.sum_empty, mul_zero]
          positivity
      · have hM3 : 3 ≤ M := by omega
        have htail := sum_Ico_inv_mul_log_sq_le_local hM3 hlt.le
        have hlogM : 1 ≤ Real.log (M : ℝ) := one_le_log_of_three_le_local (by exact_mod_cast hM3)
        have htail_le : 1 / Real.log (M : ℝ) ≤ 1 := div_le_one_of_le₀ hlogM (by positivity)
        nlinarith [hCe_pos]
    have htri := abs_add_le (E N * (1 / (N : ℝ)) - E M * (1 / ((M + 1 : ℕ) : ℝ)))
      (∑ k ∈ Finset.Ico (M + 1) N, E k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)))
    have htri2 := abs_sub (E N * (1 / (N : ℝ))) (E M * (1 / ((M + 1 : ℕ) : ℝ)))
    linarith
  have hcomb : |(∑ q ∈ T, Real.log (q : ℝ) / q) - Real.log (z / w) / (p.totient : ℝ)| ≤
      4 * C_e + 9 := by
    rw [hT_eq, add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith)
  have := abs_add_le
    ((∑ q ∈ S, Real.log (q : ℝ) / q) - (∑ q ∈ T, Real.log (q : ℝ) / q))
    ((∑ q ∈ T, Real.log (q : ℝ) / q) - Real.log (z / w) / (p.totient : ℝ))
  have heq : ((∑ q ∈ S, Real.log (q : ℝ) / q) - (∑ q ∈ T, Real.log (q : ℝ) / q)) +
      ((∑ q ∈ T, Real.log (q : ℝ) / q) - Real.log (z / w) / (p.totient : ℝ)) =
      (∑ q ∈ S, Real.log (q : ℝ) / q) - Real.log (z / w) / (p.totient : ℝ) := by ring
  rw [heq] at this
  linarith

/-- Verification of combinatorial sieve axiom `(A₂)` for `Nat.nonCongrOnePrimes p z` with density
`1 / d` and dimension `1 / (p.totient : ℝ)`. -/
theorem exists_satisfiesSieveAxiomA2_nonCongrOnePrimes (p : ℕ) (hp : 1 ≤ p) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ z : ℝ,
      SatisfiesSieveAxiomA2 (nonCongrOnePrimes p z) (fun d ↦ 1 / (d : ℝ)) z
        (1 / (p.totient : ℝ)) c₂ := by
  obtain ⟨c₂, hc₂, hbound⟩ := exists_abs_sum_primesCongrOne_log_div_sub_le p hp
  refine ⟨c₂, hc₂.le, fun z ↦ ?_⟩
  have htp : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  refine ⟨one_div_pos.mpr htp, hc₂.le, fun w hw2 hwz ↦ ?_⟩
  rw [sievePrimeLogSum_eq_sum_filter, siftingPrimes_nonCongrOnePrimes_eq]
  have heq : (∑ q ∈ (primesCongrOne p z).filter (fun q : ℕ ↦ w ≤ (q : ℝ)),
        (1 / (q : ℝ)) * Real.log (q : ℝ)) - 1 / (p.totient : ℝ) * Real.log (z / w) =
      (∑ q ∈ (primesCongrOne p z).filter (fun q : ℕ ↦ w ≤ (q : ℝ)), Real.log (q : ℝ) / q) -
        Real.log (z / w) / (p.totient : ℝ) := by
    rw [one_div_mul_eq_div]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [heq]
  exact hbound w z hw2 hwz

end ProgressionAxiomA2

section NonDivisibilityBounds

/-- Exceptional bound for `p = 2`: any positive `n` with `¬ 2 ∣ n.totient` satisfies `n ≤ 2`,
so `# {1 ≤ n ≤ N : ¬ 2 ∣ n.totient} ≤ 2`. -/
theorem card_filter_not_two_dvd_totient_le (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n.totient)).card ≤ 2 := by
  refine (Finset.card_le_card (t := Finset.Icc 1 2) fun n hn ↦ ?_).trans (by decide)
  rcases Finset.mem_filter.mp hn with ⟨hnI, hnd⟩
  have hn1 := (Finset.mem_Icc.mp hnI).1
  refine Finset.mem_Icc.mpr ⟨hn1, ?_⟩
  by_contra! hn2
  have heven : Even n.totient := by
    rw [← Nat.not_odd_iff_even, Nat.odd_totient_iff]
    omega
  exact hnd (even_iff_two_dvd.mp heven)

/-- Fundamental Lemma upper bound for `# {1 ≤ n ≤ N : ¬ p ∣ n.totient}` for any prime `p ≥ 3`:
there exists `C > 0` such that for all `N ≥ 2`,
`# {1 ≤ n ≤ N : ¬ p ∣ n.totient} ≤ C * N / (Real.log N) ^ (1 / (p - 1 : ℝ))`. -/
theorem exists_card_filter_not_dvd_totient_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      (((Finset.Icc 1 N).filter (fun n ↦ ¬ p ∣ n.totient)).card : ℝ) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / ((p : ℝ) - 1)) := by
  obtain ⟨c₂, hc₂_nn, hA2⟩ := exists_satisfiesSieveAxiomA2_nonCongrOnePrimes p hp.one_le
  obtain ⟨C_pr, hC_pr, hPR⟩ := Nat.exists_abs_sum_inv_primesCongrOne_sub_le 1 zero_lt_one
  have htot_eq : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have htp : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.one_le
  have hdim_pos : 0 < 1 / (p.totient : ℝ) := one_div_pos.mpr htp
  have hdim_le : 1 / (p.totient : ℝ) ≤ 1 := by
    rw [htot_eq]
    have hp_ge : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  set t := 1 / (p.totient : ℝ)
  set s := fundamentalLemmaExponent t 2 c₂
  have hs_ge1 : 1 ≤ s := by
    rw [show s = fundamentalLemmaExponent t 2 c₂ from rfl, fundamentalLemmaExponent_apply]
    linarith [show (0 : ℝ) ≤ (brunBaseOrder t 2 c₂ : ℝ) by positivity]
  have hs_pos : 0 < s := by linarith
  let C_euler : ℝ := Real.exp ((Real.log (3 * s) + C_pr * (1 + Real.log (p : ℝ))) * t)
  have hCeuler_pos : 0 < C_euler := Real.exp_pos _
  let L₀ : ℝ := max (3 * s * Real.exp 1) (max (3 * s * (p : ℝ)) (Real.exp 1))
  let N₀ : ℕ := ⌈Real.exp L₀⌉₊ + 3
  let C_big : ℝ := max (2 * C_euler + 2) ((Real.log (N₀ : ℝ)) ^ t + 1)
  refine ⟨C_big, by positivity, fun N hN2 ↦ ?_⟩
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hrpow_pos : 0 < (Real.log (N : ℝ)) ^ t := Real.rpow_pos_of_pos hlogN_pos t
  by_cases hN_small : N < N₀
  · have htriv : (((Finset.Icc 1 N).filter (fun n ↦ ¬ p ∣ n.totient)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hlog_le : (Real.log (N : ℝ)) ^ t ≤ (Real.log (N₀ : ℝ)) ^ t :=
      Real.rpow_le_rpow hlogN_pos.le
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hN_small.le))
        hdim_pos.le
    have hC_ge : (Real.log (N : ℝ)) ^ t ≤ C_big :=
      hlog_le.trans (le_trans (by linarith) (le_max_right _ _))
    calc (((Finset.Icc 1 N).filter (fun n ↦ ¬ p ∣ n.totient)).card : ℝ)
        ≤ (N : ℝ) := htriv
      _ = (Real.log (N : ℝ)) ^ t * (N : ℝ) / (Real.log (N : ℝ)) ^ t := by
          field_simp [hrpow_pos.ne']
      _ ≤ C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ t := by gcongr
      _ = C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / ((p : ℝ) - 1)) := by
          rw [show t = 1 / ((p : ℝ) - 1) by simp only [t, htot_eq]]
  · have hN_ge : N₀ ≤ N := not_lt.mp hN_small
    have hL₀_le_logN : L₀ ≤ Real.log (N : ℝ) := by
      have hexp_le : Real.exp L₀ ≤ (N : ℝ) :=
        (Nat.le_ceil (Real.exp L₀)).trans (by exact_mod_cast (by omega : ⌈Real.exp L₀⌉₊ ≤ N))
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hexp_le
    have h3s_pos : 0 < 3 * s := by positivity
    have hlogN_ge_3s_ee : 3 * s * Real.exp 1 ≤ Real.log (N : ℝ) :=
      (le_max_left _ _).trans hL₀_le_logN
    have hlogN_ge_3sp : 3 * s * (p : ℝ) ≤ Real.log (N : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hL₀_le_logN
    have hlogN_ge_e : Real.exp 1 ≤ Real.log (N : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hL₀_le_logN
    have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hlogN_ge_e
    set z : ℝ := (N : ℝ) ^ (1 / (3 * s))
    set D : ℝ := z ^ s
    have hz_log : Real.log z = Real.log (N : ℝ) / (3 * s) := by
      rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < N)), one_div_mul_eq_div]
    have hz_ge_ee : Real.exp (Real.exp 1) ≤ z := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _),
        Real.log_exp, hz_log, le_div_iff₀ h3s_pos]
      linarith
    have hz2 : 2 ≤ z :=
      ((by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
        (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))).trans hz_ge_ee
    have hD_ge1 : 1 ≤ D := Real.one_le_rpow (by linarith) hs_pos.le
    have hD_eq : D = (N : ℝ) ^ (1 / (3 : ℝ)) := by
      dsimp [D, z]
      rw [← Real.rpow_mul (Nat.cast_nonneg N)]
      congr 1
      field_simp [hs_pos.ne']
    have hDN : D ^ 2 < (N : ℝ) := by
      rw [hD_eq, ← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
      have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
      simpa using Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num : (2 / 3 : ℝ) < 1)
    set B := nonCongrOnePrimes p z
    have hB : ∀ q ∈ B, q.Prime := fun _ hq ↦ prime_of_mem_nonCongrOnePrimes hq
    have hA0 := satisfiesSieveAxiomA0_inv_cast B
    have hA1 := satisfiesSieveAxiomA1_const_one_inv (siftingPrimeProd_pos B z).ne' hD_ge1 hDN
    have hsift := siftedSeqSum_le_of_satisfiesSieveAxioms (fun _ _ ↦ zero_le_one) hB hA0 hA1
      (hA2 z) hz2 le_rfl le_rfl
    have heuler_exp : sieveEulerProd B (fun d ↦ 1 / (d : ℝ)) z ≤
        Real.exp (- ∑ q ∈ primesCongrOne p z, (1 / (q : ℝ))) := by
      rw [sieveEulerProd_nonCongrOnePrimes, Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
      refine Finset.prod_le_prod₀ (fun q hq ↦ ?_) (fun q _ ↦ ?_)
      · have hq1 : (1 : ℝ) ≤ q := by
          exact_mod_cast (mem_primesCongrOne_iff.mp hq).1.one_le
        have : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by positivity)
        linarith
      · rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]
    have hp_le_logz : (p : ℝ) ≤ (Real.log z) ^ (1 : ℝ) := by
      rw [Real.rpow_one, hz_log, le_div_iff₀ h3s_pos]
      linarith
    have hpr := hPR p hp.one_le z hz_ge_ee hp_le_logz
    have hsum_ge : (Real.log (Real.log z) - C_pr * (1 + Real.log (p : ℝ))) * t ≤
        ∑ q ∈ primesCongrOne p z, (1 / (q : ℝ)) := by
      have h1 := (abs_le.mp hpr).1
      rw [div_eq_mul_one_div (Real.log (Real.log z)) (p.totient : ℝ),
        div_eq_mul_one_div (C_pr * (1 + Real.log (p : ℝ))) (p.totient : ℝ)] at h1
      dsimp [t]
      linarith
    have hllz : Real.log (Real.log z) = Real.log (Real.log (N : ℝ)) - Real.log (3 * s) := by
      rw [hz_log, Real.log_div hlogN_pos.ne' h3s_pos.ne']
    have heuler_le : sieveEulerProd B (fun d ↦ 1 / (d : ℝ)) z ≤
        C_euler / (Real.log (N : ℝ)) ^ t := by
      refine heuler_exp.trans ((Real.exp_le_exp.mpr (neg_le_neg hsum_ge)).trans ?_)
      rw [hllz]
      rw [show -((Real.log (Real.log (N : ℝ)) - Real.log (3 * s) -
          C_pr * (1 + Real.log (p : ℝ))) * t) =
          (-t * Real.log (Real.log (N : ℝ))) +
            (Real.log (3 * s) + C_pr * (1 + Real.log (p : ℝ))) * t by ring,
        Real.exp_add, mul_comm (Real.exp (-t * Real.log (Real.log (N : ℝ)))) _]
      have hrpow_inv : Real.exp (-t * Real.log (Real.log (N : ℝ))) =
          1 / (Real.log (N : ℝ)) ^ t := by
        rw [Real.rpow_def_of_pos hlogN_pos, one_div, ← Real.exp_neg]
        congr 1; ring
      rw [hrpow_inv, mul_one_div]
    have hrem_le : 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ (1 : ℝ)) ≤
        2 * (N : ℝ) / (Real.log (N : ℝ)) ^ t := by
      rw [mul_div_assoc']
      gcongr
    have hmain_le : 2 * (N : ℝ) * sieveEulerProd B (fun d ↦ 1 / (d : ℝ)) z ≤
        2 * C_euler * (N : ℝ) / (Real.log (N : ℝ)) ^ t := by
      have : 2 * (N : ℝ) * sieveEulerProd B (fun d ↦ 1 / (d : ℝ)) z ≤
          2 * (N : ℝ) * (C_euler / (Real.log (N : ℝ)) ^ t) :=
        mul_le_mul_of_nonneg_left heuler_le (by positivity)
      linarith [show 2 * (N : ℝ) * (C_euler / (Real.log (N : ℝ)) ^ t) =
        2 * C_euler * (N : ℝ) / (Real.log (N : ℝ)) ^ t by ring]
    have hcard_le : (((Finset.Icc 1 N).filter (fun n ↦ ¬ p ∣ n.totient)).card : ℝ) ≤
        (2 * C_euler + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ t := by
      refine (card_filter_not_dvd_totient_le_siftedSeqSum p N z).trans (hsift.trans ?_)
      linarith [show (2 * C_euler + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ t =
        2 * C_euler * (N : ℝ) / (Real.log (N : ℝ)) ^ t +
          2 * (N : ℝ) / (Real.log (N : ℝ)) ^ t by ring]
    have hC_ge : 2 * C_euler + 2 ≤ C_big := le_max_left _ _
    calc (((Finset.Icc 1 N).filter (fun n ↦ ¬ p ∣ n.totient)).card : ℝ)
        ≤ (2 * C_euler + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ t := hcard_le
      _ ≤ C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ t := by gcongr
      _ = C_big * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / ((p : ℝ) - 1)) := by
          rw [show t = 1 / ((p : ℝ) - 1) by simp only [t, htot_eq]]

/-- Unconditional primorial non-divisibility sieve bound: for every `M : ℕ`, there exists `C > 0`
such that for all `N ≥ 3`,
`# {1 ≤ n ≤ N : ¬ M# ∣ n.totient} ≤ C * N / (Real.log N) ^ (1 / max M 2)`. -/
theorem exists_card_filter_not_primorial_dvd_totient_le (M : ℕ) :
    ∃ C > 0, ∀ N : ℕ, 3 ≤ N →
      (((Finset.Icc 1 N).filter (fun n ↦ ¬ primorial M ∣ n.totient)).card : ℝ) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / max (M : ℝ) 2) := by
  let S := Nat.primesLE M
  let P_odd := S.filter (fun p ↦ 3 ≤ p)
  choose C_fn hC_pos hC_bd using fun (p : ℕ) (hp : p ∈ P_odd) ↦
    exists_card_filter_not_dvd_totient_le
      (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)
      (Finset.mem_filter.mp hp).2
  let C_tot : ℝ := 2 + ∑ p ∈ P_odd.attach, C_fn p.val p.property
  have hCtot_pos : 0 < C_tot := by
    have hsum_nn : 0 ≤ ∑ p ∈ P_odd.attach, C_fn p.val p.property :=
      Finset.sum_nonneg fun p _ ↦ (hC_pos p.val p.property).le
    linarith
  refine ⟨C_tot, hCtot_pos, fun N hN3 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) :=
    one_le_log_of_three_le_local (by exact_mod_cast hN3 : (3 : ℝ) ≤ N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hα_pos : 0 < 1 / max (M : ℝ) 2 := by positivity
  have hα_le1 : 1 / max (M : ℝ) 2 ≤ 1 :=
    div_le_one_of_le₀ (le_trans (by norm_num) (le_max_right _ _)) (by positivity)
  have hrpow_le_N : (Real.log (N : ℝ)) ^ (1 / max (M : ℝ) 2) ≤ (N : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hα_le1
    rw [Real.rpow_one] at h1
    exact h1.trans ((Real.log_le_sub_one_of_pos hN_pos).trans (by linarith))
  have hnot_prim : ∀ m : ℕ, ¬ primorial M ∣ m → ∃ p ∈ S, ¬ p ∣ m := by
    intro m hnd
    by_contra! hdvd
    apply hnd
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_primes_dvd m (fun q hq ↦ (Nat.prime_of_mem_primesLE hq).prime) hdvd
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ ¬ primorial M ∣ n.totient) ⊆
      (Finset.Icc 1 N).filter (fun n ↦ ¬ 2 ∣ n.totient) ∪
        P_odd.attach.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ ¬ p.val ∣ n.totient)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnd⟩
    rcases hnot_prim n.totient hnd with ⟨p, hpS, hpnd⟩
    have hp_prime := Nat.prime_of_mem_primesLE hpS
    have hp2 := hp_prime.two_le
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · exact Or.inl ⟨hnI, hpnd⟩
    · exact Or.inr ⟨⟨p, Finset.mem_filter.mpr ⟨hpS, hp3⟩⟩, Finset.mem_attach _ _,
        Finset.mem_filter.mpr ⟨hnI, hpnd⟩⟩
  have hcard_le : (((Finset.Icc 1 N).filter (fun n ↦ ¬ primorial M ∣ n.totient)).card : ℝ) ≤
      2 + ∑ p ∈ P_odd.attach,
        (((Finset.Icc 1 N).filter (fun n ↦ ¬ p.val ∣ n.totient)).card : ℝ) := by
    have hcard_nat : ((Finset.Icc 1 N).filter (fun n ↦ ¬ primorial M ∣ n.totient)).card ≤
        2 + ∑ p ∈ P_odd.attach,
          ((Finset.Icc 1 N).filter (fun n ↦ ¬ p.val ∣ n.totient)).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (card_filter_not_two_dvd_totient_le N) Finset.card_biUnion_le))
    exact_mod_cast hcard_nat
  have htwo_term : (2 : ℝ) ≤ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / max (M : ℝ) 2) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos _)]
    exact mul_le_mul_of_nonneg_left hrpow_le_N (by norm_num)
  have hodd_term : ∑ p ∈ P_odd.attach,
        (((Finset.Icc 1 N).filter (fun n ↦ ¬ p.val ∣ n.totient)).card : ℝ) ≤
      (∑ p ∈ P_odd.attach, C_fn p.val p.property) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ (1 / max (M : ℝ) 2) := by
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hpM : p.val ≤ M := Nat.le_of_mem_primesLE (Finset.mem_filter.mp p.property).1
    have hp3 : 3 ≤ p.val := (Finset.mem_filter.mp p.property).2
    have hp1_pos : (0 : ℝ) < (p.val : ℝ) - 1 :=
      sub_pos.mpr (by exact_mod_cast (by omega : 1 < p.val))
    have hexp_le : 1 / max (M : ℝ) 2 ≤ 1 / ((p.val : ℝ) - 1) :=
      one_div_le_one_div_of_le hp1_pos
        ((sub_le_self (p.val : ℝ) zero_le_one).trans
          ((Nat.cast_le.mpr hpM).trans (le_max_left (M : ℝ) 2)))
    have hrpow_mono : (Real.log (N : ℝ)) ^ (1 / max (M : ℝ) 2) ≤
        (Real.log (N : ℝ)) ^ (1 / ((p.val : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hexp_le
    refine (hC_bd p.val p.property N (by omega)).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (hC_pos p.val p.property).le hN_pos.le)
      (Real.rpow_pos_of_pos hlogN_pos _) hrpow_mono
  linarith [show C_tot * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / max (M : ℝ) 2) =
    2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / max (M : ℝ) 2) +
      (∑ p ∈ P_odd.attach, C_fn p.val p.property) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ (1 / max (M : ℝ) 2) by dsimp [C_tot]; ring]

end NonDivisibilityBounds

section Witnesses

/-- Concrete positive congruence witness: $7 \mid 21$ and $7 \equiv 1 \pmod 3$, hence
$3 \mid \varphi(21)$. -/
theorem three_dvd_totient_twentyOne : 3 ∣ (21 : ℕ).totient :=
  dvd_totient_of_prime_dvd_of_modEq_one (by decide : Nat.Prime 7) (by decide) (by decide)

/-- Concrete non-tautology witness: $3 \nmid \varphi(3) = 2$. -/
theorem not_three_dvd_totient_three : ¬ 3 ∣ (3 : ℕ).totient := by decide

/-- Non-vacuity witness for `¬ 3 ∣ φ(n)`: for every `N ≥ 3`, `# {1 ≤ n ≤ N : ¬ 3 ∣ φ(n)} ≥ 1`. -/
theorem exists_card_filter_not_dvd_totient_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < ((Finset.Icc 1 N).filter (fun n ↦ ¬ 3 ∣ n.totient)).card :=
  Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hN⟩, not_three_dvd_totient_three⟩⟩

end Witnesses

end Nat
