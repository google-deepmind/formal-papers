module

public import PaperLib.NumberTheory.Sieve.BrunPureSieve
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Mertens Upper Bound and Filtered Bonferroni Odd-Integer Sieving

This module establishes the two analytic-sieve building blocks used in the small-threshold
coprime matching regime:
* `Nat.sum_inv_prime_Icc_29_le`: Abel summation from Mertens' first sum giving the shifted
  prime-reciprocal bound $\sum_{29 \le p \le K} 1 / p \le \log \log K - 4 / 5$ for all $K \ge 29$;
* `Nat.siftedSeqSum_odd_eq` and `Nat.card_filter_coprime_siftingPrimeProd_ge`: exact
  identification of the sifted odd-integer count up to $2n$ and a filtered truncated-Möbius
  Bonferroni lower bound isolating the prime-set splitting
  $B_0 = \{2, 3, 5, 7, 11, 13, 17, 19, 23\}$ and $S = \{p \text{ prime} : 29 \le p \le z\}$.

## Main declarations

- `Nat.sum_inv_prime_Icc_29_le`
- `Nat.siftedSeqSum_odd_eq`
- `Nat.card_filter_coprime_siftingPrimeProd_ge`

## References

* Holly Carter, N. Bradley Fox, *Odd Prime Graph Labelings*, arXiv:2208.08488 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### 1. Shifted Mertens Prime-Reciprocal Upper Bound -/

private lemma abel_mertensFirstSum_identity (K : ℕ) (hK : 29 ≤ K) :
    ∑ k ∈ Finset.Icc 29 K,
        (ArithmeticFunction.mertensFirstSum k - ArithmeticFunction.mertensFirstSum (k - 1)) /
          Real.log (k : ℝ) =
      ArithmeticFunction.mertensFirstSum K / Real.log (K : ℝ) -
        ArithmeticFunction.mertensFirstSum 28 / Real.log 29 +
      ∑ k ∈ Finset.Ico 29 K,
        ArithmeticFunction.mertensFirstSum k *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    norm_num
    ring
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 29 ≤ k + 1), ih, Finset.sum_Ico_succ_top hk]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_prime_inv_eq_abel_mertens (K : ℕ) :
    ∑ p ∈ (Finset.Icc 29 K).filter Nat.Prime, 1 / (p : ℝ) =
      ∑ k ∈ Finset.Icc 29 K,
        (ArithmeticFunction.mertensFirstSum k - ArithmeticFunction.mertensFirstSum (k - 1)) /
          Real.log (k : ℝ) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk29 : 29 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_eq : (k - 1) + 1 = k := by omega
  have hlog_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  by_cases hp : k.Prime
  · have hstep := ArithmeticFunction.mertensFirstSum_succ_of_prime (n := k - 1)
      (by rwa [hk_eq])
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_eq
    rw [hk_eq, hcast] at hstep
    simp only [hp, ↓reduceIte, hstep]
    have hne : Real.log (k : ℝ) ≠ 0 := hlog_pos.ne'
    have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
    ring
  · have hstep := ArithmeticFunction.mertensFirstSum_succ_of_not_prime (n := k - 1)
      (by rwa [hk_eq])
    rw [hk_eq] at hstep
    simp only [hp, ↓reduceIte, hstep, sub_self, zero_div]

private lemma mertens28_lower_and_log29_bounds :
    (1 - ArithmeticFunction.mertensFirstSum 28 / Real.log 29 -
      Real.log (Real.log 29) : ℝ) ≤ -4 / 5 := by
  have hl2 : (69314 / 100000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu2 : Real.log 2 ≤ (69315 / 100000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hpow_log : ∀ {a b : ℕ} {x y : ℝ}, 0 < x → 0 < y → x ^ a ≤ y ^ b →
      (a : ℝ) * Real.log x ≤ (b : ℝ) * Real.log y := fun {a b x y} hx hy hxy ↦ by
    have hlog := Real.log_le_log (pow_pos hx a) hxy
    rwa [Real.log_pow, Real.log_pow] at hlog
  have hl3 : (19 / 12 : ℝ) * Real.log 2 ≤ Real.log 3 := by
    have h := hpow_log (a := 19) (b := 12) (x := 2) (y := 3) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at h; linarith
  have hu3 : Real.log 3 ≤ (1099 / 1000 : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 ^ 5)
      (by norm_num : (3 : ℝ) ^ 5 ≤ 2 ^ 8 * (243 / 256))
    rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 243 / 256)
    linarith
  have hl5 : 2 * Real.log 2 + (1 / 5 : ℝ) * Real.log 3 ≤ Real.log 5 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 10 * 3)
      (by norm_num : (2 : ℝ) ^ 10 * 3 ≤ 5 ^ 5)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow] at h
    norm_num at h; linarith
  have hu5 : Real.log 5 ≤ (7 / 3 : ℝ) * Real.log 2 := by
    have h := hpow_log (a := 3) (b := 7) (x := 5) (y := 2) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at h; linarith
  have hl7 : 2 * Real.log 2 + (1 / 2 : ℝ) * Real.log 3 ≤ Real.log 7 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 4 * 3)
      (by norm_num : (2 : ℝ) ^ 4 * 3 ≤ 7 ^ 2)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow] at h
    norm_num at h; linarith
  have hl11 : (3 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log 3 +
      (1 / 2 : ℝ) * Real.log 5 ≤ Real.log 11 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3 * 3 * 5)
      (by norm_num : (2 : ℝ) ^ 3 * 3 * 5 ≤ 11 ^ 2)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow] at h
    norm_num at h; linarith
  have hl13 : (1 / 2 : ℝ) * Real.log 2 + 2 * Real.log 3 ≤ Real.log 13 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 * 3 ^ 4)
      (by norm_num : (2 : ℝ) * 3 ^ 4 ≤ 13 ^ 2)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    norm_num at h; linarith
  have hl17 : (5 / 2 : ℝ) * Real.log 2 + Real.log 3 ≤ Real.log 17 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5 * 3 ^ 2)
      (by norm_num : (2 : ℝ) ^ 5 * 3 ^ 2 ≤ 17 ^ 2)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    norm_num at h; linarith
  have hl19 : (3 / 2 : ℝ) * Real.log 2 + Real.log 3 + (1 / 2 : ℝ) * Real.log 5 ≤
      Real.log 19 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3 * 3 ^ 2 * 5)
      (by norm_num : (2 : ℝ) ^ 3 * 3 ^ 2 * 5 ≤ 19 ^ 2)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at h
    norm_num at h; linarith
  have hl23 : (9 / 2 : ℝ) * Real.log 2 ≤ Real.log 23 := by
    have h := hpow_log (a := 9) (b := 2) (x := 2) (y := 23) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at h; linarith
  have hl29 : (1 / 2 : ℝ) * Real.log 2 + 2 * Real.log 3 + (1 / 2 : ℝ) * Real.log 5 ≤
      Real.log 29 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 * 3 ^ 4 * 5)
      (by norm_num : (2 : ℝ) * 3 ^ 4 * 5 ≤ 29 ^ 2)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at h
    norm_num at h; linarith
  have hu29 : Real.log 29 ≤ Real.log 2 + Real.log 3 + Real.log 5 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 29) (by norm_num : (29 : ℝ) ≤ 2 * 3 * 5)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)] at h
    exact h
  have hlog29_gt : (333 / 100 : ℝ) < Real.log 29 := by linarith
  have hlog29_lt : Real.log 29 < (342 / 100 : ℝ) := by linarith
  have hloglog29_gt : (6 / 5 : ℝ) < Real.log (Real.log 29) := by
    have he1 : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hexp6 : Real.exp 6 < (333 / 100 : ℝ) ^ 5 := by
      have h1 : (Real.exp 1) ^ 6 < (272 / 100 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_natCast_mul] at h1
      norm_num at h1
      linarith [h1, (by norm_num : (272 / 100 : ℝ) ^ 6 < (333 / 100 : ℝ) ^ 5)]
    have hexp65 : Real.exp (6 / 5) < (333 / 100 : ℝ) := by
      refine (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : 5 ≠ 0)).mp ?_
      rw [← Real.exp_natCast_mul, show ((5 : ℕ) : ℝ) * (6 / 5) = 6 by norm_num]
      exact hexp6
    rw [← Real.log_exp (6 / 5)]
    exact Real.log_lt_log (Real.exp_pos _) (hexp65.trans hlog29_gt)
  have hprimes28 : (Finset.Icc 1 28).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by
    decide
  have hM28_eq : ArithmeticFunction.mertensFirstSum 28 =
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
        Real.log 11 / 11 + Real.log 13 / 13 + Real.log 17 / 17 +
        Real.log 19 / 19 + Real.log 23 / 23 := by
    rw [ArithmeticFunction.mertensFirstSum_def, hprimes28]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    push_cast
    ring
  have hM28_gt : (217 / 100 : ℝ) < ArithmeticFunction.mertensFirstSum 28 := by
    rw [hM28_eq]
    linarith
  have hdiv_gt : (63 / 100 : ℝ) ≤ ArithmeticFunction.mertensFirstSum 28 / Real.log 29 := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Shifted Mertens Prime-Reciprocal Upper Bound**: for every integer `K ≥ 29`,
`∑ p ∈ (Finset.Icc 29 K).filter Nat.Prime, 1 / (p : ℝ) ≤ Real.log (Real.log K) - 4 / 5`. -/
theorem sum_inv_prime_Icc_29_le (K : ℕ) (hK : 29 ≤ K) :
    ∑ p ∈ (Finset.Icc 29 K).filter Nat.Prime, 1 / (p : ℝ) ≤
      Real.log (Real.log (K : ℝ)) - 4 / 5 := by
  rw [sum_prime_inv_eq_abel_mertens K, abel_mertensFirstSum_identity K hK]
  have hK2 : 2 ≤ K := by omega
  have hlogK_pos : 0 < Real.log (K : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hMK : ArithmeticFunction.mertensFirstSum K / Real.log (K : ℝ) ≤ 1 :=
    (div_le_one hlogK_pos).mpr (ArithmeticFunction.mertensFirstSum_le_log hK2)
  have hstep : ∑ k ∈ Finset.Ico 29 K,
        ArithmeticFunction.mertensFirstSum k *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Ico 29 K,
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lo : 29 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk1_pos : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1_pos
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
    have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hlogk_pos hlog_mono
    have h1 := mul_le_mul_of_nonneg_right
      (ArithmeticFunction.mertensFirstSum_le_log (by omega : 2 ≤ k)) hdiff_nn
    have heq : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
      field_simp
    have hdiv_pos : 0 < Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) :=
      _root_.div_pos hlogk_pos hlogk1_pos
    have hlog_sub := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hlogk_pos.ne' hlogk1_pos.ne'] at hlog_sub
    linarith
  have htel : ∑ k ∈ Finset.Ico 29 K,
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (K : ℝ)) - Real.log (Real.log 29) := by
    simpa [Nat.cast_ofNat] using
      Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) hK
  have hm28 := mertens28_lower_and_log29_bounds
  linarith

/-! ### 2. Filtered Bonferroni Odd-Integer Sieving -/

/-- Exact identification of the sifted sum `Nat.siftedSeqSum (fun _ ↦ 1) (2 * n) P` for
`P = Nat.siftingPrimeProd ∅ z` (`2 ≤ z`) with the count of indices `0 ≤ i < n` satisfying
`Nat.Coprime (2 * i + 1) P`. -/
theorem siftedSeqSum_odd_eq (n : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    Nat.siftedSeqSum (fun _ ↦ 1) (2 * n) (Nat.siftingPrimeProd ∅ z) =
      (((Finset.range n).filter
        (fun i ↦ Nat.Coprime (2 * i + 1) (Nat.siftingPrimeProd ∅ z))).card : ℝ) := by
  set P := Nat.siftingPrimeProd ∅ z
  have h2_mem : 2 ∈ Nat.siftingPrimes ∅ z :=
    (Nat.mem_siftingPrimes_iff_le (by linarith)).mpr ⟨Nat.prime_two, by simp, hz⟩
  have h2P : 2 ∣ P := (Nat.dvd_siftingPrimeProd_iff_of_prime Nat.prime_two).mpr h2_mem
  have hbij :
      ((Finset.range n).filter (fun i ↦ Nat.Coprime (2 * i + 1) P)).image (fun i ↦ 2 * i + 1) =
        (Finset.Icc 1 (2 * n)).filter (fun k ↦ Nat.gcd k P = 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨i, ⟨hi, hcop⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hcop.gcd_eq_one⟩
    · rintro ⟨⟨hk1, hk2⟩, hgcd⟩
      have hcop : Nat.Coprime k P := hgcd
      have hnot2 : ¬ 2 ∣ k := fun h2k ↦ by
        have hdvd : 2 ∣ Nat.gcd k P := Nat.dvd_gcd h2k h2P
        rw [hgcd] at hdvd
        omega
      have hk_odd : k % 2 = 1 := by omega
      refine ⟨(k - 1) / 2, ⟨by omega, ?_⟩, by omega⟩
      rwa [show 2 * ((k - 1) / 2) + 1 = k by omega]
  rw [Nat.siftedSeqSum_def, Finset.sum_const, nsmul_eq_mul, mul_one, ← hbij,
    Finset.card_image_of_injective _ fun a b h ↦ by omega]

private lemma prod_one_sub_B0 :
    ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 - 1 / (p : ℝ)) =
      (110592 / 676039 : ℝ) := by
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num

private lemma mem_B0_of_prime_lt_29 {p : ℕ} (hp : p.Prime) (hlt : p < 29) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
  have hdec : ∀ q ∈ Finset.range 29,
      q.Prime → q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by decide
  exact hdec p (Finset.mem_range.mpr hlt) hp

private lemma prod_one_sub_ge_exp_neg (S : Finset ℕ) {z L₀ : ℝ} (hz : 29 ≤ z)
    (hS : ∀ p ∈ S, p.Prime ∧ 29 ≤ p ∧ p ≤ ⌊z⌋₊)
    (hsum : ∑ p ∈ S, 1 / (p : ℝ) ≤ L₀) :
    Real.exp (-L₀ - 1 / 28) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  have hpos_term : ∀ p ∈ S, 0 < 1 - 1 / (p : ℝ) := fun p hp ↦ by
    have hp29 : (29 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have hp1 : 1 / (p : ℝ) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) hp29
    linarith
  have hprod_pos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ)) := Finset.prod_pos hpos_term
  have hterm_log : ∀ p ∈ S,
      -Real.log (1 - 1 / (p : ℝ)) ≤ 1 / (p : ℝ) + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    intro p hp
    have hp29 : (29 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have h1p_pos : 0 < 1 - 1 / (p : ℝ) := hpos_term p hp
    have hinv_pos : 0 < (1 - 1 / (p : ℝ))⁻¹ := inv_pos.mpr h1p_pos
    have hlog := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog
    have hid : (1 - 1 / (p : ℝ))⁻¹ - 1 = 1 / (p : ℝ) + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hlog_prod : -Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤
      (∑ p ∈ S, 1 / (p : ℝ)) + ∑ p ∈ S, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    rw [Real.log_prod fun p hp ↦ (hpos_term p hp).ne', ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm_log
  have htail_nn : ∀ k : ℕ, 29 ≤ k → 0 ≤ (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := fun k hk ↦ by
    have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hkm1 : 0 < (k : ℝ) - 1 := by linarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hkm1 (by linarith))
  have hK29 : 29 ≤ ⌊z⌋₊ + 1 := Nat.le_add_right_of_le (Nat.le_floor hz)
  have hsub_Ico : S ⊆ Finset.Ico 29 (⌊z⌋₊ + 1) := fun p hp ↦
    Finset.mem_Ico.mpr ⟨(hS p hp).2.1, Nat.lt_succ_of_le (hS p hp).2.2⟩
  have htail_le : (∑ p ∈ S, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) ≤ 1 / 28 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun k hk _ ↦
      htail_nn k (Finset.mem_Ico.mp hk).1
    have hcast_eq :
        (∑ k ∈ Finset.Ico 29 (⌊z⌋₊ + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
          -(∑ k ∈ Finset.Ico 29 (⌊z⌋₊ + 1),
            (1 / (((k + 1 : ℕ) : ℝ) - 1) - 1 / ((k : ℝ) - 1))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    have htel := Finset.sum_Ico_sub (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) - 1)) hK29
    have hpos_end : (0 : ℝ) ≤ 1 / (((⌊z⌋₊ + 1 : ℕ) : ℝ) - 1) := by
      have : (2 : ℝ) ≤ ((⌊z⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ ⌊z⌋₊ + 1)
      exact div_nonneg zero_le_one (by linarith)
    have h29 : (1 : ℝ) / ((29 : ℝ) - 1) = 1 / 28 := by norm_num
    rw [hcast_eq, htel, Nat.cast_ofNat, h29] at h1
    linarith
  have hlog_ge : -L₀ - 1 / 28 ≤ Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) := by linarith
  calc Real.exp (-L₀ - 1 / 28)
      ≤ Real.exp (Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ)))) := Real.exp_le_exp.mpr hlog_ge
    _ = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := Real.exp_log hprod_pos

private lemma sum_tail_powerset_le {S : Finset ℕ} {k : ℕ} {L₀ : ℝ}
    (hL₀_pos : 0 < L₀)
    (hsum : ∑ p ∈ S, 1 / (p : ℝ) ≤ L₀)
    (hratio : L₀ / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    ∑ A ∈ S.powerset with k < A.card, (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ)) ≤
      2 * L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hle_abs :
      ∑ A ∈ S.powerset with k < A.card, (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ)) ≤
        ∑ A ∈ S.powerset with k < A.card, ∏ p ∈ A, (1 / (p : ℝ)) := by
    refine Finset.sum_le_sum fun A _ ↦ ?_
    have hnn : 0 ≤ ∏ p ∈ A, (1 / (p : ℝ)) := Finset.prod_nonneg fun _ _ ↦ by positivity
    rcases neg_one_pow_eq_or ℝ A.card with h | h <;> rw [h] <;> linarith
  have hsplit : (S.powerset.filter (fun A ↦ k < A.card)) =
      (Finset.Ico (k + 1) (max (k + 1) (S.card + 1))).biUnion (fun j ↦ S.powersetCard j) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ico,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hAS, hAk⟩
      have hcard : A.card ≤ S.card := Finset.card_le_card hAS
      exact ⟨A.card, ⟨hAk, by omega⟩, hAS, rfl⟩
    · rintro ⟨j, ⟨hj1, _⟩, hAS, rfl⟩
      exact ⟨hAS, hj1⟩
  have hdisj :
      ∀ i ∈ Finset.Ico (k + 1) (max (k + 1) (S.card + 1)),
        ∀ j ∈ Finset.Ico (k + 1) (max (k + 1) (S.card + 1)), i ≠ j →
          Disjoint (S.powersetCard i) (S.powersetCard j) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun A h1 h2 ↦
      hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hterm : ∀ j ∈ Finset.Ico (k + 1) (max (k + 1) (S.card + 1)),
      ∑ A ∈ S.powersetCard j, ∏ p ∈ A, (1 / (p : ℝ)) ≤
        (1 / 2 : ℝ) ^ (j - (k + 1)) * (L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    intro j hj
    have hj_ge : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow_fac := Finset.sum_powersetCard_prod_le_pow_div_factorial (S := S)
      (β := fun p ↦ 1 / (p : ℝ)) (fun _ _ ↦ by positivity) j
    have hsum_pow : (∑ p ∈ S, 1 / (p : ℝ)) ^ j / (j.factorial : ℝ) ≤
        L₀ ^ j / (j.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        hsum j) (by positivity)
    have hgeom : ∀ m : ℕ, L₀ ^ (k + 1 + m) / (((k + 1 + m).factorial) : ℝ) ≤
        (1 / 2 : ℝ) ^ m * (L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          pow_succ, pow_succ]
        have hstep_ratio : L₀ / ((k + 1 + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          refine (div_le_div_of_nonneg_left hL₀_pos.le (by positivity) ?_).trans hratio
          exact_mod_cast (by omega : k + 2 ≤ k + 1 + m + 1)
        have hfac_eq : L₀ ^ (k + 1 + m) * L₀ / (((k + 1 + m + 1 : ℕ) : ℝ) *
            ((k + 1 + m).factorial : ℝ)) =
            (L₀ / ((k + 1 + m + 1 : ℕ) : ℝ)) *
              (L₀ ^ (k + 1 + m) / ((k + 1 + m).factorial : ℝ)) := by ring
        rw [hfac_eq]
        calc (L₀ / ((k + 1 + m + 1 : ℕ) : ℝ)) *
              (L₀ ^ (k + 1 + m) / ((k + 1 + m).factorial : ℝ))
            ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * (L₀ ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
              mul_le_mul hstep_ratio ihm (by positivity) (by norm_num)
          _ = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) * (L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
    have hjeq : k + 1 + (j - (k + 1)) = j := by omega
    refine (hpow_fac.trans hsum_pow).trans ?_
    simpa [hjeq] using hgeom (j - (k + 1))
  set M := max (k + 1) (S.card + 1) - (k + 1)
  have hIco_map : ∑ j ∈ Finset.Ico (k + 1) (max (k + 1) (S.card + 1)),
        (1 / 2 : ℝ) ^ (j - (k + 1)) * (L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m) * (L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij' (fun j _ ↦ j - (k + 1)) (fun m _ ↦ m + (k + 1)) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      dsimp only [M]
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Ico]
      dsimp only [M] at hm
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      omega
    · intro m _
      omega
    · intro j _
      rfl
  have hgeom_le : ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m ≤ 2 := by
    have hsum_eq := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) M
    rw [show ((1 / 2 : ℝ) ^ M - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M by ring] at hsum_eq
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    linarith
  have hfac_nn : 0 ≤ L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
  calc ∑ A ∈ S.powerset with k < A.card, (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ))
      ≤ ∑ j ∈ Finset.Ico (k + 1) (max (k + 1) (S.card + 1)),
          ∑ A ∈ S.powersetCard j, ∏ p ∈ A, (1 / (p : ℝ)) := by
        rw [← Finset.sum_biUnion hdisj, ← hsplit]
        exact hle_abs
    _ ≤ ∑ j ∈ Finset.Ico (k + 1) (max (k + 1) (S.card + 1)),
          (1 / 2 : ℝ) ^ (j - (k + 1)) * (L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m) * (L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
        hIco_map
    _ ≤ 2 * (L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hgeom_le hfac_nn
    _ = 2 * L₀ ^ (k + 1) / ((k + 1).factorial : ℝ) := by ring

private lemma progressionRemainder_unit_abs_le_one (n d : ℕ) (hd_pos : 0 < d) :
    |Nat.progressionRemainder (fun _ ↦ 1) (2 * n) (fun d ↦ 1 / (d : ℝ)) (2 * n) d| ≤ 1 := by
  have hprog : Nat.progressionSeqSum (fun _ ↦ 1) (2 * n) d = ((2 * n / d : ℕ) : ℝ) := by
    rw [Nat.progressionSeqSum_def, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbij : ((Finset.Icc 1 (2 * n)).filter (d ∣ ·)) =
        (Finset.Ico 1 (2 * n / d + 1)).image (d * ·) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, q, rfl⟩
        refine ⟨q, ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos q with rfl | hq
          · simp at hm1
          · exact hq
        · exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd_pos).mpr (by linarith))
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨q, rfl⟩⟩
        · exact Nat.succ_le_of_lt (Nat.mul_pos hd_pos hq1)
        · exact ((Nat.le_div_iff_mul_le hd_pos).mp (Nat.lt_succ_iff.mp hq2)).trans'
            (by rw [mul_comm])
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦
      mul_left_cancel₀ hd_pos.ne' hab), Nat.card_Ico, Nat.add_sub_cancel]
  rw [Nat.progressionRemainder_apply, hprog]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hle1 : ((2 * n / d : ℕ) : ℝ) ≤ 1 / (d : ℝ) * (2 * (n : ℝ)) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hdR]
    exact_mod_cast Nat.div_mul_le_self (2 * n) d
  have hle2 : 1 / (d : ℝ) * (2 * (n : ℝ)) - 1 < ((2 * n / d : ℕ) : ℝ) := by
    rw [one_div, inv_mul_eq_div, sub_lt_iff_lt_add, div_lt_iff₀ hdR]
    have hlt : 2 * n < (2 * n / d + 1) * d := by
      have := Nat.lt_div_mul_add hd_pos (a := 2 * n)
      linarith [mul_comm (2 * n / d) d]
    have hltR : (2 * (n : ℝ)) < (((2 * n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma card_sieve_support_divisors_le (B₀ S : Finset ℕ) (z : ℝ) (k : ℕ)
    (hP_pf : (Nat.siftingPrimeProd ∅ z).primeFactors ⊆ B₀ ∪ S) :
    ((Nat.siftingPrimeProd ∅ z).divisors.filter
      (fun d ↦ (d.primeFactors ∩ S).card ≤ k)).card ≤ 2 ^ B₀.card * (S.card + 1) ^ k := by
  classical
  set P := Nat.siftingPrimeProd ∅ z
  have hP_pos : 0 < P := Nat.siftingPrimeProd_pos ∅ z
  have hP_sf : Squarefree P := Nat.squarefree_siftingPrimeProd ∅ z
  have hinj_pf : Set.InjOn (fun d : ℕ ↦ (d.primeFactors ∩ B₀, d.primeFactors ∩ S))
      (P.divisors.filter (fun d ↦ (d.primeFactors ∩ S).card ≤ k)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hd₁_mem := (Finset.mem_filter.mp hd₁).1
    have hd₂_mem := (Finset.mem_filter.mp hd₂).1
    have hd₁_sf : Squarefree d₁ := hP_sf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁_mem)
    have hd₂_sf : Squarefree d₂ := hP_sf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂_mem)
    have hpf1 : d₁.primeFactors ⊆ B₀ ∪ S :=
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd₁_mem) hP_pos.ne').trans hP_pf
    have hpf2 : d₂.primeFactors ⊆ B₀ ∪ S :=
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd₂_mem) hP_pos.ne').trans hP_pf
    have hpf_eq : d₁.primeFactors = d₂.primeFactors := by
      have h1 : d₁.primeFactors = (d₁.primeFactors ∩ B₀) ∪ (d₁.primeFactors ∩ S) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hpf1]
      have h2 : d₂.primeFactors = (d₂.primeFactors ∩ B₀) ∪ (d₂.primeFactors ∩ S) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hpf2]
      rcases Prod.ext_iff.mp heq with ⟨heq1, heq2⟩
      dsimp only at heq1 heq2
      rw [h1, h2, heq1, heq2]
    have hdvd12 : d₁ ∣ d₂ := by
      rw [← Nat.factorization_le_iff_dvd hd₁_sf.ne_zero hd₂_sf.ne_zero]
      intro p
      by_cases hp1 : p ∈ d₁.primeFactors
      · have hp2 : p ∈ d₂.primeFactors := hpf_eq ▸ hp1
        have hpp2 := Nat.prime_of_mem_primeFactors hp2
        have h21 : 1 ≤ d₂.factorization p := hpp2.factorization_pos_of_dvd hd₂_sf.ne_zero
          (Nat.dvd_of_mem_primeFactors hp2)
        have h1le := hd₁_sf.natFactorization_le_one p
        omega
      · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization d₁ ▸ hp1)]
        exact Nat.zero_le _
    have hdvd21 : d₂ ∣ d₁ := by
      rw [← Nat.factorization_le_iff_dvd hd₂_sf.ne_zero hd₁_sf.ne_zero]
      intro p
      by_cases hp2 : p ∈ d₂.primeFactors
      · have hp1 : p ∈ d₁.primeFactors := hpf_eq.symm ▸ hp2
        have hpp1 := Nat.prime_of_mem_primeFactors hp1
        have h11 : 1 ≤ d₁.factorization p := hpp1.factorization_pos_of_dvd hd₁_sf.ne_zero
          (Nat.dvd_of_mem_primeFactors hp1)
        have h2le := hd₂_sf.natFactorization_le_one p
        omega
      · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization d₂ ▸ hp2)]
        exact Nat.zero_le _
    exact Nat.dvd_antisymm hdvd12 hdvd21
  have hcard_inj :
      (P.divisors.filter (fun d ↦ (d.primeFactors ∩ S).card ≤ k)).card ≤
        (B₀.powerset ×ˢ (S.powerset.filter (fun A ↦ A.card ≤ k))).card := by
    refine Finset.card_le_card_of_injOn
      (fun d ↦ (d.primeFactors ∩ B₀, d.primeFactors ∩ S)) (fun d hd ↦ ?_) hinj_pf
    have hd_card : (d.primeFactors ∩ S).card ≤ k := (Finset.mem_filter.mp hd).2
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hd_card⟩⟩
  have hS_pow_le : (S.powerset.filter (fun A ↦ A.card ≤ k)).card ≤ (S.card + 1) ^ k := by
    have hsub : S.powerset.filter (fun A ↦ A.card ≤ k) =
        (Finset.range (k + 1)).biUnion (fun j ↦ S.powersetCard j) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard, Nat.lt_succ_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨A.card, h2, h1, rfl⟩, fun ⟨j, hj, h1, h2⟩ ↦ ⟨h1, h2 ▸ hj⟩⟩
    rw [hsub, Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun A h1 h2 ↦
      hij ((Finset.mem_powersetCard.mp h1).2.symm.trans
        (Finset.mem_powersetCard.mp h2).2))]
    simp only [Finset.card_powersetCard]
    calc ∑ j ∈ Finset.range (k + 1), S.card.choose j
        ≤ ∑ j ∈ Finset.range (k + 1), k.choose j * S.card ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch := Nat.choose_le_pow S.card j
          have hpos : 1 ≤ k.choose j := Nat.choose_pos hj_le
          nlinarith
      _ = (S.card + 1) ^ k := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Nat.mul_comm]
  refine hcard_inj.trans ?_
  rw [Finset.card_product, Finset.card_powerset]
  exact Nat.mul_le_mul_left _ hS_pow_le

private lemma card_sieve_support_le (B₀ S : Finset ℕ) (z : ℝ) (k n : ℕ) (hz0 : 0 ≤ z)
    (hS : S ⊆ Finset.Icc 1 ⌊z⌋₊)
    (hP_pf : (Nat.siftingPrimeProd ∅ z).primeFactors ⊆ B₀ ∪ S) :
    (∑ d ∈ (Nat.siftingPrimeProd ∅ z).divisors,
        |Nat.filteredTruncatedMoebiusWeight S k d| *
          |Nat.progressionRemainder (fun _ ↦ 1) (2 * n) (fun d ↦ 1 / (d : ℝ)) (2 * n) d|) ≤
      (2 ^ B₀.card : ℝ) * (z + 1) ^ k := by
  classical
  set P := Nat.siftingPrimeProd ∅ z
  have hw_le : ∀ d ∈ P.divisors,
      |Nat.filteredTruncatedMoebiusWeight S k d| ≤
        if (d.primeFactors ∩ S).card ≤ k then (1 : ℝ) else 0 := by
    intro d _
    rw [Nat.filteredTruncatedMoebiusWeight_apply]
    split_ifs
    · exact Nat.abs_moebiusSieveWeight_le_one d
    · simp
  have hsum_le :
      (∑ d ∈ P.divisors,
          |Nat.filteredTruncatedMoebiusWeight S k d| *
            |Nat.progressionRemainder (fun _ ↦ 1) (2 * n) (fun d ↦ 1 / (d : ℝ)) (2 * n) d|) ≤
        (((P.divisors.filter (fun d ↦ (d.primeFactors ∩ S).card ≤ k)).card : ℕ) : ℝ) := by
    have h1 : ∀ d ∈ P.divisors,
        |Nat.filteredTruncatedMoebiusWeight S k d| *
          |Nat.progressionRemainder (fun _ ↦ 1) (2 * n) (fun d ↦ 1 / (d : ℝ)) (2 * n) d| ≤
          if (d.primeFactors ∩ S).card ≤ k then (1 : ℝ) else 0 := by
      intro d hd
      calc _ ≤ |Nat.filteredTruncatedMoebiusWeight S k d| * 1 :=
            mul_le_mul_of_nonneg_left
              (progressionRemainder_unit_abs_le_one n d (Nat.pos_of_mem_divisors hd))
              (abs_nonneg _)
        _ ≤ if (d.primeFactors ∩ S).card ≤ k then (1 : ℝ) else 0 := by
            rw [mul_one]; exact hw_le d hd
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hScard_le : (S.card : ℝ) ≤ z := by
    have h1 : S.card ≤ (Finset.Icc 1 ⌊z⌋₊).card := Finset.card_le_card hS
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hz0)
  have hnat_le := card_sieve_support_divisors_le B₀ S z k hP_pf
  refine hsum_le.trans ?_
  have hcast_le : ((P.divisors.filter (fun d ↦ (d.primeFactors ∩ S).card ≤ k)).card : ℝ) ≤
      (2 ^ B₀.card : ℝ) * ((S.card : ℝ) + 1) ^ k := by
    exact_mod_cast hnat_le
  refine hcast_le.trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity)

private lemma filtered_moebius_main_split (B₀ : Finset ℕ) (z : ℝ) (k : ℕ)
    (hB0_pr : ∀ p ∈ B₀, p.Prime)
    (hB0_le29 : ∀ p ∈ B₀, p < ⌊z⌋₊ + 1)
    (hdisj : Disjoint B₀ (Nat.siftingPrimes B₀ z)) :
    ∑ d ∈ (Nat.siftingPrimeProd ∅ z).divisors,
        Nat.filteredTruncatedMoebiusWeight (Nat.siftingPrimes B₀ z) k d * (1 / (d : ℝ)) =
      (∏ p ∈ B₀, (1 - 1 / (p : ℝ))) *
        ∑ A ∈ (Nat.siftingPrimes B₀ z).powerset with A.card ≤ k,
          (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ)) := by
  set S := Nat.siftingPrimes B₀ z
  set P := Nat.siftingPrimeProd ∅ z
  have hP_pos : 0 < P := Nat.siftingPrimeProd_pos ∅ z
  have hP_sift : P.primeFactors = Nat.siftingPrimes ∅ z := by
    ext p
    rw [Nat.mem_primeFactors]
    refine ⟨fun ⟨hp, hpdvd, _⟩ ↦ (Nat.dvd_siftingPrimeProd_iff_of_prime hp).mp hpdvd,
      fun hp ↦ ⟨Nat.prime_of_mem_siftingPrimes hp,
        (Nat.dvd_siftingPrimeProd_iff_of_prime (Nat.prime_of_mem_siftingPrimes hp)).mpr hp,
        hP_pos.ne'⟩⟩
  have hP_pf : P.primeFactors = B₀ ∪ S := by
    rw [hP_sift]
    ext p
    simp only [S, Nat.mem_siftingPrimes_iff, Finset.mem_union]
    constructor
    · rintro ⟨hlt, hpr, _⟩
      by_cases hpB : p ∈ B₀
      · exact Or.inl hpB
      · exact Or.inr ⟨hlt, hpr, hpB⟩
    · rintro (hpB | ⟨hlt, hpr, _⟩)
      · exact ⟨hB0_le29 p hpB, hB0_pr p hpB, Finset.notMem_empty p⟩
      · exact ⟨hlt, hpr, Finset.notMem_empty p⟩
  have hreidx := Nat.sum_divisors_moebiusSieveWeight_mul_primeFactors (n := P) hP_pos
    (fun A ↦ if (A ∩ S).card ≤ k then (1 : ℝ) else 0) (fun d ↦ 1 / (d : ℝ))
  have hL : ∑ d ∈ P.divisors, Nat.filteredTruncatedMoebiusWeight S k d * (1 / (d : ℝ)) =
      ∑ d ∈ P.divisors, Nat.moebiusSieveWeight d *
        (if (d.primeFactors ∩ S).card ≤ k then (1 : ℝ) else 0) * (1 / (d : ℝ)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.filteredTruncatedMoebiusWeight_apply]
    split_ifs <;> ring
  rw [hL, hreidx, hP_pf]
  have hprod_cast : ∀ A : Finset ℕ,
      (1 / (((∏ p ∈ A, p : ℕ) : ℕ) : ℝ)) = ∏ p ∈ A, (1 / (p : ℝ)) := by
    intro A
    simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
  have hbrun : (∑ A ∈ (B₀ ∪ S).powerset, (-1 : ℝ) ^ A.card *
        (if (A ∩ S).card ≤ k then (1 : ℝ) else 0) * (1 / (((∏ p ∈ A, p : ℕ) : ℕ) : ℝ))) =
      Finset.brunPowersetSum (fun p : ℕ ↦ 1 / (p : ℝ))
        (fun A ↦ if (A ∩ S).card ≤ k then (1 : ℝ) else 0) (B₀ ∪ S) := by
    rw [Finset.brunPowersetSum_def]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [hprod_cast A]
  rw [hbrun, Finset.brunPowersetSum_split hdisj (g₁ := fun _ ↦ 1)
      (g₂ := fun A ↦ if A.card ≤ k then (1 : ℝ) else 0) fun A₁ hA₁ A₂ hA₂ ↦ by
    have hinter1 : A₁ ∩ S = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (hdisj.mono hA₁ subset_rfl)
    have hinter2 : A₂ ∩ S = A₂ := Finset.inter_eq_left.mpr hA₂
    rw [Finset.union_inter_distrib_right, hinter1, hinter2, Finset.empty_union, one_mul]]
  have hB0_sum : Finset.brunPowersetSum (fun p : ℕ ↦ 1 / (p : ℝ)) (fun _ ↦ 1) B₀ =
      ∏ p ∈ B₀, (1 - 1 / (p : ℝ)) := by
    rw [Finset.brunPowersetSum_def, ← Nat.sum_powerset_neg_one_pow_mul_prod]
    exact Finset.sum_congr rfl fun A _ ↦ by ring
  have hS_sum_eq : Finset.brunPowersetSum (fun p : ℕ ↦ 1 / (p : ℝ))
        (fun A ↦ if A.card ≤ k then (1 : ℝ) else 0) S =
      ∑ A ∈ S.powerset with A.card ≤ k, (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ)) := by
    rw [Finset.brunPowersetSum_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs <;> ring
  rw [hB0_sum, hS_sum_eq]

/-- Filtered truncated-Möbius Bonferroni lower bound for odd integers `2i + 1` (`0 ≤ i < n`)
coprime to `Nat.siftingPrimeProd ∅ z`: for `z ≥ 29`, any upper bound
`L₀ ≥ Real.log (Real.log z) - 4 / 5` with `L₀ > 0`, and truncation parameter `r : ℕ` satisfying
`L₀ / ((2 * r + 3 : ℕ) : ℝ) ≤ 1 / 2`, the sifted count is at least
`2 * n * (110592 / 676039) * (exp (-L₀ - 1 / 28) - 2 * L₀ ^ (2 * r + 2) / (2 * r + 2)!) -
512 * (z + 1) ^ (2 * r + 1)`. -/
theorem card_filter_coprime_siftingPrimeProd_ge (n r : ℕ) {z L₀ : ℝ}
    (hz : 29 ≤ z) (hL₀_pos : 0 < L₀)
    (hL₀_ge : Real.log (Real.log z) - 4 / 5 ≤ L₀)
    (hratio : L₀ / ((2 * r + 3 : ℕ) : ℝ) ≤ 1 / 2) :
    2 * (n : ℝ) * (110592 / 676039 : ℝ) *
        (Real.exp (-L₀ - 1 / 28) -
          2 * L₀ ^ (2 * r + 2) / ((2 * r + 2).factorial : ℝ)) -
      512 * (z + 1) ^ (2 * r + 1) ≤
      (((Finset.range n).filter
        (fun i ↦ Nat.Coprime (2 * i + 1) (Nat.siftingPrimeProd ∅ z))).card : ℝ) := by
  set B₀ : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23}
  set S : Finset ℕ := Nat.siftingPrimes B₀ z
  set P : ℕ := Nat.siftingPrimeProd ∅ z
  set k : ℕ := 2 * r + 1
  have hz_pos : 0 < z := by linarith
  have hK29 : 29 ≤ ⌊z⌋₊ := Nat.le_floor hz
  have hP_pos : 0 < P := Nat.siftingPrimeProd_pos ∅ z
  have hB0_pr : ∀ p ∈ B₀, p.Prime := by
    intro p hp
    have hdec : ∀ q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), q.Prime := by decide
    exact hdec p hp
  have hB0_le23 : ∀ p ∈ B₀, p ≤ 23 := by
    intro p hp
    have hdec : ∀ q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), q ≤ 23 := by decide
    exact hdec p hp
  have hB0_card : B₀.card = 9 := by decide
  have hdisj : Disjoint B₀ S :=
    Finset.disjoint_left.mpr fun p hpB hpS ↦ Nat.notMem_of_mem_siftingPrimes hpS hpB
  have hS_sub_Icc : S ⊆ (Finset.Icc 29 ⌊z⌋₊).filter Nat.Prime := fun p hp ↦ by
    have hpp := Nat.prime_of_mem_siftingPrimes hp
    have hple := Nat.le_floor_of_mem_siftingPrimes hp
    have hpnot := Nat.notMem_of_mem_siftingPrimes hp
    have hp29 : 29 ≤ p := by
      by_contra hlt
      exact hpnot (mem_B0_of_prime_lt_29 hpp (by omega))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp29, hple⟩, hpp⟩
  have hS_sum : ∑ p ∈ S, 1 / (p : ℝ) ≤ L₀ := by
    have h1 : ∑ p ∈ S, 1 / (p : ℝ) ≤
        ∑ p ∈ (Finset.Icc 29 ⌊z⌋₊).filter Nat.Prime, 1 / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub_Icc fun _ _ _ ↦ by positivity
    have h2 := sum_inv_prime_Icc_29_le ⌊z⌋₊ hK29
    have hfl_le : ((⌊z⌋₊ : ℕ) : ℝ) ≤ z := Nat.floor_le hz_pos.le
    have hlogK : Real.log (Real.log ((⌊z⌋₊ : ℕ) : ℝ)) ≤ Real.log (Real.log z) := by
      have hK_gt29 : (29 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hK29
      have hlogK_pos : 0 < Real.log ((⌊z⌋₊ : ℕ) : ℝ) :=
        Real.log_pos (by linarith)
      exact Real.log_le_log hlogK_pos (Real.log_le_log (by linarith) hfl_le)
    linarith
  set w := Nat.filteredTruncatedMoebiusWeight S k
  have hsift_main := Nat.main_sub_rem_le_siftedSeqSum_of_isLowerMoebius (P := P) hP_pos.ne'
    (D := (P : ℝ)) (a := fun _ ↦ 1) (N := 2 * n) (β := fun d ↦ 1 / (d : ℝ))
    (X := 2 * (n : ℝ)) (w := w) (fun _ _ ↦ by norm_num)
    (Nat.isLowerMoebius_filteredTruncatedMoebiusWeight_odd S r)
    (fun d hd hgt ↦ False.elim (by
      have hle : (d : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hP_pos
        (Nat.dvd_of_mem_divisors hd))
      linarith))
  have hsieveDiv_eq : Nat.sieveDivisors P (P : ℝ) = P.divisors := by
    ext d
    simp only [Nat.mem_sieveDivisors_iff, and_iff_left_iff_imp]
    intro hd
    exact Nat.cast_le.mpr (Nat.le_of_dvd hP_pos (Nat.dvd_of_mem_divisors hd))
  have hmain_split := filtered_moebius_main_split B₀ z k hB0_pr
    (fun p hp ↦ by have := hB0_le23 p hp; omega) hdisj
  have hS_trunc_eq :
      (∑ A ∈ S.powerset with A.card ≤ k, (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ))) =
        (∏ p ∈ S, (1 - 1 / (p : ℝ))) -
          ∑ A ∈ S.powerset with k < A.card, (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ)) := by
    rw [← Nat.sum_powerset_neg_one_pow_mul_prod S (fun p ↦ 1 / (p : ℝ))]
    have hpart := Finset.sum_filter_add_sum_filter_not (s := S.powerset)
      (fun A ↦ A.card ≤ k) (fun A ↦ (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ)))
    simp only [not_le] at hpart
    linarith
  have hB0_val : ∏ p ∈ B₀, (1 - 1 / (p : ℝ)) = 110592 / 676039 := prod_one_sub_B0
  have hS_prod_lb : Real.exp (-L₀ - 1 / 28) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
    prod_one_sub_ge_exp_neg S hz
      (fun p hp ↦ ⟨Nat.prime_of_mem_siftingPrimes hp,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS_sub_Icc hp)).1).1,
        Nat.le_floor_of_mem_siftingPrimes hp⟩)
      hS_sum
  have hhratio : L₀ / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    simpa [k, Nat.add_assoc] using hratio
  have htail_err := sum_tail_powerset_le hL₀_pos hS_sum hhratio
  have hP_pf : P.primeFactors ⊆ B₀ ∪ S := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpP : p ∣ P := Nat.dvd_of_mem_primeFactors hp
    have hpmem : p ∈ Nat.siftingPrimes ∅ z :=
      (Nat.dvd_siftingPrimeProd_iff_of_prime hpp).mp hpP
    by_cases hpB : p ∈ B₀
    · exact Finset.mem_union_left S hpB
    · refine Finset.mem_union_right B₀ ?_
      rw [Nat.mem_siftingPrimes_iff] at hpmem ⊢
      exact ⟨hpmem.1, hpmem.2.1, hpB⟩
  have hrem_bound :
      (∑ d ∈ Nat.sieveDivisors P (P : ℝ),
        |w d| * |Nat.progressionRemainder (fun _ ↦ 1) (2 * n)
          (fun d ↦ 1 / (d : ℝ)) (2 * n) d|) ≤
        512 * (z + 1) ^ k := by
    rw [hsieveDiv_eq]
    have hS_Icc : S ⊆ Finset.Icc 1 ⌊z⌋₊ := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_siftingPrimes hp).one_le,
        Nat.le_floor_of_mem_siftingPrimes hp⟩
    have hres := card_sieve_support_le B₀ S z k n hz_pos.le hS_Icc hP_pf
    have h2B0 : (2 ^ B₀.card : ℝ) = 512 := by rw [hB0_card]; norm_num
    rwa [h2B0] at hres
  rw [← siftedSeqSum_odd_eq n (by linarith)]
  rw [hsieveDiv_eq, hmain_split, hB0_val, hS_trunc_eq] at hsift_main
  have hmain_lb :
      2 * (n : ℝ) * (110592 / 676039 : ℝ) *
          (Real.exp (-L₀ - 1 / 28) - 2 * L₀ ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤
        2 * (n : ℝ) * ((110592 / 676039 : ℝ) *
          (∏ p ∈ S, (1 - 1 / (p : ℝ)) -
            ∑ A ∈ S.powerset with k < A.card, (-1 : ℝ) ^ A.card * ∏ p ∈ A, (1 / (p : ℝ)))) := by
    have hn_nn : (0 : ℝ) ≤ 2 * (n : ℝ) * (110592 / 676039 : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub hS_prod_lb htail_err) hn_nn
    linarith [hmul]
  rw [show 2 * r + 2 = k + 1 from rfl]
  rw [hsieveDiv_eq] at hrem_bound
  linarith

end Nat
