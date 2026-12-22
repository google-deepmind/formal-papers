/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.Primorial

import Mathlib.NumberTheory.Bertrand
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Stewart's Characterization and Multiplicative Closure of Practical Numbers

Prefix prime-power products (`PaperLib.Nat.prefixPrimeProd`), Stewart's divisibility criterion
(`PaperLib.Nat.IsStewartPractical`) with computable decidability, the full-interval divisor
subset-sum extension lemma, Stewart's characterization of practical numbers in valuation, ordered
prime-factorization, and full-interval forms, and multiplicative closure, power closure,
practicality of primorials, and unbounded abundancy ratios among practical numbers.

## Main declarations

- `PaperLib.Nat.prefixPrimeProd`, `PaperLib.Nat.prefixPrimeProd_def`,
  `PaperLib.Nat.prefixPrimeProd_zero`, `PaperLib.Nat.prefixPrimeProd_one`,
  `PaperLib.Nat.prefixPrimeProd_eq_one_of_le_two`, `PaperLib.Nat.prefixPrimeProd_zero_right`,
  `PaperLib.Nat.prefixPrimeProd_one_right`, `PaperLib.Nat.prefixPrimeProd_two_right`,
  `PaperLib.Nat.factorization_prefixPrimeProd`, `PaperLib.Nat.prefixPrimeProd_pos`,
  `PaperLib.Nat.prefixPrimeProd_ne_zero`, `PaperLib.Nat.prefixPrimeProd_dvd`,
  `PaperLib.Nat.prefixPrimeProd_dvd_of_le`, `PaperLib.Nat.prefixPrimeProd_dvd_of_dvd`,
  `PaperLib.Nat.prefixPrimeProd_eq_self_of_lt`,
  `PaperLib.Nat.prefixPrimeProd_mul_pow_maxPrimeFac`: prefix prime-power product `A_p(n)` and its
  factorization and divisibility API.
- `PaperLib.Nat.IsStewartPractical`, `PaperLib.Nat.isStewartPractical_def`,
  `PaperLib.Nat.isStewartPractical_iff`, `PaperLib.Nat.instDecidablePredIsStewartPractical`,
  `PaperLib.Nat.not_isStewartPractical_zero`, `PaperLib.Nat.not_isStewartPractical_one`:
  Stewart's criterion predicate and computable decidability.
- `PaperLib.Nat.subsetSum_divisors_two_pow`, `PaperLib.Nat.subsetSum_divisors_mul_prime_pow`:
  full-interval divisor subset-sum coverage for powers of `2` and extension by a prime power.
- `PaperLib.Nat.isPractical_iff_stewart`, `PaperLib.Nat.isPractical_iff_forall_le_sigma`,
  `PaperLib.Nat.isPractical_iff_stewart_prod`: Stewart's characterization of practical numbers in
  prefix-product, full-interval, and ordered prime-factor forms.
- `PaperLib.Nat.IsPractical.mul_of_le_one_add_sigma`, `PaperLib.Nat.IsPractical.pow`,
  `PaperLib.Nat.isPractical_primorial`, `PaperLib.Nat.sigma_one_primorial`,
  `PaperLib.Nat.exists_isPractical_sigma_one_div_gt`: multiplicative extension, power closure,
  practicality of primorials, and unbounded abundancy ratios.

## References

* Elchin Hasanalizade, *Remark on a paper by Wu*, arXiv:2206.10354 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open Finset Filter
open _root_.Nat (SubsetSum subsetSum_iff subsetSum_zero subsetSum_mono subsetSum_add_of_disjoint
  exists_subset_powers_two_sum_eq prime_two mem_divisors pos_of_mem_divisors dvd_of_mem_divisors
  mem_divisors_self)
open scoped ArithmeticFunction.sigma

/-! ### Prefix Prime-Power Products and Stewart's Criterion -/

section StewartCriterion

/-- The prefix prime-power product `A_p(n)` of `n`, defined as the product of `q ^ v_q(n)`
over all prime factors `q` of `n` strictly less than `p`. -/
@[expose]
def prefixPrimeProd (n p : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors with q < p, q ^ n.factorization q

/-- Definitional equality for `PaperLib.Nat.prefixPrimeProd`. -/
theorem prefixPrimeProd_def (n p : ℕ) :
    prefixPrimeProd n p = ∏ q ∈ n.primeFactors with q < p, q ^ n.factorization q := rfl

/-- The prefix prime-power product of `0` is `1`. -/
@[simp, grind =]
theorem prefixPrimeProd_zero (p : ℕ) : prefixPrimeProd 0 p = 1 := by
  simp [prefixPrimeProd]

/-- The prefix prime-power product of `1` is `1`. -/
@[simp, grind =]
theorem prefixPrimeProd_one (p : ℕ) : prefixPrimeProd 1 p = 1 := by
  simp [prefixPrimeProd]

/-- The prefix prime-power product below `p ≤ 2` is `1`. -/
theorem prefixPrimeProd_eq_one_of_le_two {n p : ℕ} (hp : p ≤ 2) :
    prefixPrimeProd n p = 1 := by
  rw [prefixPrimeProd_def]
  refine prod_eq_one fun q hq ↦ ?_
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have hq_lt : q < p := (mem_filter.mp hq).2
  have hq_two : 2 ≤ q := hq_prime.two_le
  omega

/-- The prefix prime-power product below `0` is `1`. -/
@[simp, grind =]
theorem prefixPrimeProd_zero_right (n : ℕ) : prefixPrimeProd n 0 = 1 :=
  prefixPrimeProd_eq_one_of_le_two (by omega)

/-- The prefix prime-power product below `1` is `1`. -/
@[simp, grind =]
theorem prefixPrimeProd_one_right (n : ℕ) : prefixPrimeProd n 1 = 1 :=
  prefixPrimeProd_eq_one_of_le_two (by omega)

/-- The prefix prime-power product below `2` is `1`. -/
@[simp, grind =]
theorem prefixPrimeProd_two_right (n : ℕ) : prefixPrimeProd n 2 = 1 :=
  prefixPrimeProd_eq_one_of_le_two le_rfl

/-- Exact prime factorization of `PaperLib.Nat.prefixPrimeProd n p`. -/
theorem factorization_prefixPrimeProd (n p q : ℕ) :
    (prefixPrimeProd n p).factorization q = if q < p then n.factorization q else 0 := by
  rw [prefixPrimeProd_def]
  have hnz : ∀ r ∈ n.primeFactors.filter (· < p), r ^ n.factorization r ≠ 0 := fun r hr ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).ne_zero
  rw [Nat.factorization_prod hnz, sum_apply]
  have hterm :
      ∑ r ∈ n.primeFactors with r < p, (r ^ n.factorization r).factorization q =
        ∑ r ∈ n.primeFactors with r < p, if q = r then n.factorization r else 0 := by
    refine sum_congr rfl fun r hr ↦ ?_
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
    rw [hr_prime.factorization_pow, Finsupp.single_apply]
  rw [hterm, sum_ite_eq]
  by_cases hqp : q < p
  · simp only [hqp, ↓reduceIte, mem_filter]
    by_cases hqn : q ∈ n.primeFactors
    · simp [hqn]
    · have hzero : n.factorization q = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      simp [hqn, hzero]
  · simp [mem_filter, hqp]

/-- For nonzero `n`, `prefixPrimeProd n p` divides `n`. -/
theorem prefixPrimeProd_dvd {n p : ℕ} (hn : n ≠ 0) : prefixPrimeProd n p ∣ n := by
  have hnz : prefixPrimeProd n p ≠ 0 := by
    rw [prefixPrimeProd_def]
    exact prod_ne_zero_iff.mpr fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).ne_zero
  rw [← Nat.factorization_le_iff_dvd hnz hn]
  intro q
  rw [factorization_prefixPrimeProd]
  split_ifs <;> simp

/-- Every prefix prime-power product is positive when `n ≠ 0`. -/
theorem prefixPrimeProd_pos {n p : ℕ} (hn : n ≠ 0) : 0 < prefixPrimeProd n p :=
  Nat.pos_of_dvd_of_pos (prefixPrimeProd_dvd hn) (Nat.pos_of_ne_zero hn)

/-- Every prefix prime-power product is nonzero when `n ≠ 0`. -/
theorem prefixPrimeProd_ne_zero {n p : ℕ} (hn : n ≠ 0) : prefixPrimeProd n p ≠ 0 :=
  (prefixPrimeProd_pos hn).ne'

/-- Monotonicity of `prefixPrimeProd` with respect to divisibility as the cutoff increases. -/
theorem prefixPrimeProd_dvd_of_le {n p q : ℕ} (hpq : p ≤ q) :
    prefixPrimeProd n p ∣ prefixPrimeProd n q := by
  rw [prefixPrimeProd_def, prefixPrimeProd_def]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
  rw [mem_filter] at hr ⊢
  exact ⟨hr.1, lt_of_lt_of_le hr.2 hpq⟩

/-- Divisibility monotonicity of `prefixPrimeProd` when `m ∣ n` and `n ≠ 0`. -/
theorem prefixPrimeProd_dvd_of_dvd {m n p : ℕ} (hn : n ≠ 0) (hmn : m ∣ n) :
    prefixPrimeProd m p ∣ prefixPrimeProd n p := by
  have hm : m ≠ 0 := fun h ↦ by subst h; exact hn (zero_dvd_iff.mp hmn)
  rw [← Nat.factorization_le_iff_dvd (prefixPrimeProd_ne_zero hm) (prefixPrimeProd_ne_zero hn)]
  intro q
  rw [factorization_prefixPrimeProd, factorization_prefixPrimeProd]
  split_ifs
  · exact (Nat.factorization_le_iff_dvd hm hn).mpr hmn q
  · exact le_rfl

/-- If every prime factor of `n ≠ 0` is strictly less than `p`, then `prefixPrimeProd n p = n`. -/
theorem prefixPrimeProd_eq_self_of_lt {n p : ℕ} (hn : n ≠ 0)
    (hlt : ∀ q ∈ n.primeFactors, q < p) : prefixPrimeProd n p = n := by
  rw [prefixPrimeProd_def]
  have hfilt : n.primeFactors.filter (· < p) = n.primeFactors :=
    filter_true_of_mem hlt
  rw [hfilt, ← Nat.prod_primeFactors_pow_factorization hn]

/-- Splitting `n ≥ 2` at its greatest prime factor `n.maxPrimeFac`. -/
theorem prefixPrimeProd_mul_pow_maxPrimeFac {n : ℕ} (hn : 2 ≤ n) :
    prefixPrimeProd n n.maxPrimeFac * n.maxPrimeFac ^ n.factorization n.maxPrimeFac = n := by
  have hn1 : 1 < n := by omega
  have hnz : n ≠ 0 := by omega
  have hmp : n.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
  have hdvd : n.maxPrimeFac ∣ n := Nat.maxPrimeFac_dvd
  have hmem : n.maxPrimeFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hmp, hdvd, hnz⟩
  have hfilt : n.primeFactors.filter (· < n.maxPrimeFac) = n.primeFactors.erase n.maxPrimeFac := by
    ext q
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hq, hq_lt⟩
      exact ⟨ne_of_lt hq_lt, hq⟩
    · rintro ⟨hq_ne, hq⟩
      have hq_le : q ≤ n.maxPrimeFac :=
        Nat.le_maxPrimeFac hnz (Nat.prime_of_mem_primeFactors hq)
          (Nat.dvd_of_mem_primeFactors hq)
      exact ⟨hq, lt_of_le_of_ne hq_le hq_ne⟩
  rw [prefixPrimeProd_def, hfilt, mul_comm,
    Finset.mul_prod_erase n.primeFactors (fun q ↦ q ^ n.factorization q) hmem,
    ← Nat.prod_primeFactors_pow_factorization hnz]

/-- A natural number `n` satisfies *Stewart's criterion* if `n ≥ 2`, `2 ∣ n`, and every odd
prime factor `p` of `n` satisfies `p ≤ 1 + σ 1 (prefixPrimeProd n p)`. -/
@[expose]
def IsStewartPractical (n : ℕ) : Prop :=
  2 ≤ n ∧ 2 ∣ n ∧ ∀ p ∈ n.primeFactors, 2 < p → p ≤ 1 + σ 1 (prefixPrimeProd n p)

/-- Definitional equality for `PaperLib.Nat.IsStewartPractical`. -/
theorem isStewartPractical_def (n : ℕ) :
    IsStewartPractical n =
      (2 ≤ n ∧ 2 ∣ n ∧ ∀ p ∈ n.primeFactors, 2 < p → p ≤ 1 + σ 1 (prefixPrimeProd n p)) :=
  rfl

/-- Characterization of `PaperLib.Nat.IsStewartPractical`. -/
@[grind =]
theorem isStewartPractical_iff {n : ℕ} :
    IsStewartPractical n ↔
      2 ≤ n ∧ 2 ∣ n ∧ ∀ p ∈ n.primeFactors, 2 < p → p ≤ 1 + σ 1 (prefixPrimeProd n p) :=
  Iff.rfl

/-- Computable decidability of `PaperLib.Nat.IsStewartPractical`. -/
instance instDecidablePredIsStewartPractical : DecidablePred IsStewartPractical := fun n ↦
  decidable_of_iff
    (2 ≤ n ∧ 2 ∣ n ∧ ∀ p ∈ n.primeFactors, 2 < p → p ≤ 1 + σ 1 (prefixPrimeProd n p))
    (by simp [isStewartPractical_iff])

/-- `0` does not satisfy Stewart's criterion. -/
@[simp, grind .]
theorem not_isStewartPractical_zero : ¬ IsStewartPractical 0 := by
  simp [isStewartPractical_iff]

/-- `1` does not satisfy Stewart's criterion. -/
@[simp, grind .]
theorem not_isStewartPractical_one : ¬ IsStewartPractical 1 := by
  simp [isStewartPractical_iff]

end StewartCriterion

/-! ### Full-Interval Divisor Subset-Sum Extension -/

section FullIntervalExtension

private lemma sigma_one_two_pow_eq (a : ℕ) : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow prime_two]
  have h := geom_sum_mul_add (1 : ℕ) (a + 1)
  norm_num at h
  omega

/-- Every nonnegative integer `m ≤ σ 1 (2 ^ a)` is a subset sum of the divisors of `2 ^ a`. -/
theorem subsetSum_divisors_two_pow (a : ℕ) :
    ∀ m ≤ σ 1 (2 ^ a), SubsetSum (2 ^ a).divisors m := by
  intro m hm
  rw [sigma_one_two_pow_eq] at hm
  have hlt : m < 2 ^ (a + 1) := by
    have hpow_pos : 0 < 2 ^ (a + 1) := by positivity
    omega
  rcases exists_subset_powers_two_sum_eq hlt with ⟨T, hT, hsum⟩
  refine subsetSum_iff.mpr ⟨T, fun d hd ↦ ?_, hsum⟩
  rcases mem_image.mp (hT hd) with ⟨i, hi, rfl⟩
  have hle : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact mem_divisors.mpr ⟨Nat.pow_dvd_pow 2 hle, (by positivity : 2 ^ a ≠ 0)⟩

/-- If every `m ≤ σ 1 n` is a subset sum of `n.divisors` (with `0 < n`), and `p` is a prime not
dividing `n` with `p ≤ 1 + σ 1 n`, then every `m ≤ σ 1 (n * p ^ a)` is a subset sum of
`(n * p ^ a).divisors`. -/
theorem subsetSum_divisors_mul_prime_pow {n p a : ℕ} (hn : 0 < n)
    (hcov : ∀ m ≤ σ 1 n, SubsetSum n.divisors m) (hp : p.Prime) (hndvd : ¬ p ∣ n)
    (hle : p ≤ 1 + σ 1 n) : ∀ m ≤ σ 1 (n * p ^ a), SubsetSum (n * p ^ a).divisors m := by
  have hcop : ∀ k : ℕ, Nat.Coprime n (p ^ k) := fun k ↦
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hσ_mul : ∀ k : ℕ, σ 1 (n * p ^ k) = σ 1 n * σ 1 (p ^ k) := fun k ↦
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop k)
  induction a with
  | zero =>
    simpa using hcov
  | succ a ih =>
    intro m hm
    have hp_pos : 0 < p := hp.pos
    have hpa_pos : 0 < p ^ (a + 1) := Nat.pow_pos hp_pos
    have hσp_succ : σ 1 (p ^ (a + 1)) = σ 1 (p ^ a) + p ^ (a + 1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
        ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    have hσ_succ : σ 1 (n * p ^ (a + 1)) = σ 1 (n * p ^ a) + p ^ (a + 1) * σ 1 n := by
      rw [hσ_mul (a + 1), hσp_succ, mul_add, hσ_mul a, mul_comm (σ 1 n) (p ^ (a + 1))]
    have hgeom : (p - 1) * σ 1 (p ^ a) + 1 = p ^ (a + 1) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, mul_comm]
      have h := geom_sum_mul_add (p - 1) (a + 1)
      have hp1 : 1 ≤ p := hp_pos
      simpa [Nat.sub_add_cancel hp1] using h
    have hp_sub_le : p ^ (a + 1) - 1 ≤ σ 1 (n * p ^ a) := by
      rw [hσ_mul a]
      have h1 : p - 1 ≤ σ 1 n := by omega
      have h2 : (p - 1) * σ 1 (p ^ a) ≤ σ 1 n * σ 1 (p ^ a) := Nat.mul_le_mul_right _ h1
      omega
    let v : ℕ := min (σ 1 n) (m / p ^ (a + 1))
    let u : ℕ := m - p ^ (a + 1) * v
    have hv_le_σ : v ≤ σ 1 n := min_le_left _ _
    have hpv_le_m : p ^ (a + 1) * v ≤ m :=
      (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le m (p ^ (a + 1)))
    have hu_le : u ≤ σ 1 (n * p ^ a) := by
      by_cases hcase : σ 1 n ≤ m / p ^ (a + 1)
      · have hv_eq : v = σ 1 n := min_eq_left hcase
        dsimp only [u]
        rw [hv_eq]
        omega
      · have hv_eq : v = m / p ^ (a + 1) := min_eq_right (le_of_not_ge hcase)
        have hdiv : m = p ^ (a + 1) * (m / p ^ (a + 1)) + m % p ^ (a + 1) :=
          (Nat.div_add_mod m (p ^ (a + 1))).symm
        have hmod : m % p ^ (a + 1) ≤ p ^ (a + 1) - 1 := by
          have := Nat.mod_lt m hpa_pos
          omega
        dsimp only [u]
        rw [hv_eq]
        omega
    have hS₁ : SubsetSum (n * p ^ a).divisors u := ih u hu_le
    rcases subsetSum_iff.mp (hcov v hv_le_σ) with ⟨S₂, hS₂, hS₂_sum⟩
    let A : Finset ℕ := (n * p ^ a).divisors
    let B : Finset ℕ := n.divisors.image (p ^ (a + 1) * ·)
    have hnp_succ_ne : n * p ^ (a + 1) ≠ 0 := by positivity
    have hA_sub : A ⊆ (n * p ^ (a + 1)).divisors := fun d hd ↦ by
      rw [mem_divisors] at hd ⊢
      refine ⟨dvd_trans hd.1 ?_, hnp_succ_ne⟩
      rw [pow_succ, ← mul_assoc]
      exact dvd_mul_right _ _
    have hB_sub : B ⊆ (n * p ^ (a + 1)).divisors := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨d, hd, rfl⟩
      rw [mem_divisors] at hd ⊢
      refine ⟨?_, hnp_succ_ne⟩
      rw [mul_comm n (p ^ (a + 1))]
      exact Nat.mul_dvd_mul_left _ hd.1
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases mem_image.mp hxB with ⟨d, _, rfl⟩
      have hx_dvd : p ^ (a + 1) * d ∣ n * p ^ a := dvd_of_mem_divisors hxA
      have hpa_dvd : p ^ (a + 1) ∣ p ^ a * n := by
        rw [mul_comm n (p ^ a)] at hx_dvd
        exact dvd_trans (dvd_mul_right _ _) hx_dvd
      rw [pow_succ', mul_comm p (p ^ a), Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp_pos)] at hpa_dvd
      exact hndvd hpa_dvd
    have hinj : Set.InjOn (p ^ (a + 1) * ·) (S₂ : Set ℕ) :=
      fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_left hpa_pos heq
    have hS₂_img : SubsetSum B (p ^ (a + 1) * v) := by
      refine subsetSum_iff.mpr ⟨S₂.image (p ^ (a + 1) * ·), image_subset_image hS₂, ?_⟩
      rw [sum_image hinj, ← mul_sum, hS₂_sum]
    have hadd := subsetSum_add_of_disjoint hdisj hS₁ hS₂_img
    rw [show u + p ^ (a + 1) * v = m by omega] at hadd
    exact subsetSum_mono (union_subset hA_sub hB_sub) hadd

end FullIntervalExtension

/-! ### Stewart's Characterization -/

section StewartCharacterization

private lemma sigma_one_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    σ 1 a ≤ σ 1 b := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
  exact sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hb hab)

private lemma isStewartPractical_of_isPractical {n : ℕ} (hn : 2 ≤ n)
    (h : IsPractical n) : IsStewartPractical n := by
  rw [isStewartPractical_iff]
  refine ⟨hn, h.two_dvd_of_one_lt (by omega), fun p hp h2p ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  set m : ℕ := 1 + σ 1 (prefixPrimeProd n p)
  have hm_pos : 0 < m := by omega
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_le : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
  have hm_lt : m < n := by omega
  rcases subsetSum_iff.mp ((isPractical_iff.mp h).2 m hm_pos hm_lt) with ⟨S, hS, hSsum⟩
  have hS_sub : S ⊆ (prefixPrimeProd n p).divisors := fun d hd ↦ by
    have hd_pos : 0 < d := pos_of_mem_divisors (hS hd)
    have hd_dvd : d ∣ n := dvd_of_mem_divisors (hS hd)
    have hd_le : d ≤ m := hSsum ▸ single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hd
    have hAp_ne : prefixPrimeProd n p ≠ 0 := prefixPrimeProd_ne_zero (by omega)
    rw [mem_divisors]
    refine ⟨?_, hAp_ne⟩
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hAp_ne]
    intro q
    rw [factorization_prefixPrimeProd]
    by_cases hq_lt : q < p
    · simp only [hq_lt, ↓reduceIte]
      exact (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd_dvd q
    · have hqd : d.factorization q = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_cases hqp : q.Prime
        · right; left
          intro hq_dvd_d
          have hq_le_d : q ≤ d := Nat.le_of_dvd hd_pos hq_dvd_d
          omega
        · exact Or.inl hqp
      simp only [hq_lt, ↓reduceIte, hqd, le_rfl]
  have hsum_le : m ≤ σ 1 (prefixPrimeProd n p) := by
    rw [← hSsum, ArithmeticFunction.sigma_one_apply]
    exact sum_le_sum_of_subset hS_sub
  omega

private lemma subsetSum_divisors_of_isStewartPractical
    (n : ℕ) (hn : 2 ≤ n) (hst : IsStewartPractical n) :
    ∀ m ≤ σ 1 n, SubsetSum n.divisors m := by
  have hn1 : 1 < n := by omega
  have hnz : n ≠ 0 := by omega
  set p : ℕ := n.maxPrimeFac
  set A : ℕ := prefixPrimeProd n p
  set a : ℕ := n.factorization p
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
  have hsplit : A * p ^ a = n := prefixPrimeProd_mul_pow_maxPrimeFac hn
  by_cases hp2 : p = 2
  · have hA1 : A = 1 := by
      dsimp only [A]
      rw [hp2]
      exact prefixPrimeProd_eq_one_of_le_two le_rfl
    rw [hA1, one_mul, hp2] at hsplit
    rw [← hsplit]
    exact subsetSum_divisors_two_pow a
  · have h2p : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hA_ne : A ≠ 0 := prefixPrimeProd_ne_zero hnz
    have hA_pos : 0 < A := Nat.pos_of_ne_zero hA_ne
    have hp_ndvd_A : ¬ p ∣ A := by
      intro hdvd
      have hfac : A.factorization p = 0 := by
        simp only [A, factorization_prefixPrimeProd, lt_irrefl, ↓reduceIte]
      have hpos : 0 < A.factorization p := hp.factorization_pos_of_dvd hA_ne hdvd
      omega
    have h2_dvd_n : 2 ∣ n := (isStewartPractical_iff.mp hst).2.1
    have h2_dvd_A : 2 ∣ A := by
      rw [← Nat.factorization_le_iff_dvd (by decide : (2 : ℕ) ≠ 0) hA_ne]
      intro q
      by_cases hq2 : q = 2
      · subst hq2
        simp only [A, factorization_prefixPrimeProd, h2p, ↓reduceIte]
        exact (Nat.factorization_le_iff_dvd (by decide : (2 : ℕ) ≠ 0) hnz).mpr h2_dvd_n 2
      · simp only [prime_two.factorization, Finsupp.single_apply, hq2, ↓reduceIte]
        exact Nat.zero_le _
    have hA2 : 2 ≤ A := Nat.le_of_dvd hA_pos h2_dvd_A
    have hp_mem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.maxPrimeFac_dvd, hnz⟩
    have ha_pos : 1 ≤ a := hp.factorization_pos_of_dvd hnz Nat.maxPrimeFac_dvd
    have hpa_ge : 2 ≤ p ^ a :=
      le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hA_lt_n : A < n := by
      rw [← hsplit]
      exact lt_mul_of_one_lt_right hA_pos (by omega)
    have hA_st : IsStewartPractical A := by
      rw [isStewartPractical_iff]
      refine ⟨hA2, h2_dvd_A, fun q hq h2q ↦ ?_⟩
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_A : q ∣ A := Nat.dvd_of_mem_primeFactors hq
      have hq_fac_pos : 0 < A.factorization q := hq_prime.factorization_pos_of_dvd hA_ne hq_dvd_A
      have hq_lt_p : q < p := by
        by_contra hge
        have hzero : A.factorization q = 0 := by
          simp only [A, factorization_prefixPrimeProd, hge, ↓reduceIte]
        omega
      have hq_mem_n : q ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_A (prefixPrimeProd_dvd hnz), hnz⟩
      have hprefix_eq : prefixPrimeProd A q = prefixPrimeProd n q := by
        refine Nat.eq_of_factorization_eq (prefixPrimeProd_ne_zero hA_ne)
          (prefixPrimeProd_ne_zero hnz) fun r ↦ ?_
        simp only [factorization_prefixPrimeProd]
        split_ifs with hrq
        · simp only [A, factorization_prefixPrimeProd, lt_trans hrq hq_lt_p, ↓reduceIte]
        · rfl
      rw [hprefix_eq]
      exact (isStewartPractical_iff.mp hst).2.2 q hq_mem_n h2q
    have hcov_A : ∀ m ≤ σ 1 A, SubsetSum A.divisors m :=
      subsetSum_divisors_of_isStewartPractical A hA2 hA_st
    have hp_le_A : p ≤ 1 + σ 1 A := (isStewartPractical_iff.mp hst).2.2 p hp_mem h2p
    rw [← hsplit]
    exact subsetSum_divisors_mul_prime_pow hA_pos hcov_A hp hp_ndvd_A hp_le_A
termination_by n

private lemma isPractical_of_forall_le_sigma {n : ℕ} (hn : 0 < n)
    (hcov : ∀ m ≤ σ 1 n, SubsetSum n.divisors m) : IsPractical n := by
  refine isPractical_iff.mpr ⟨hn, fun m _ hm_lt ↦ hcov m ?_⟩
  have hn_le_σ : n ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (mem_divisors_self n hn.ne')
  omega

/-- For `n ≥ 2`, `n` is practical if and only if `n` satisfies Stewart's criterion. -/
theorem isPractical_iff_stewart {n : ℕ} (hn : 2 ≤ n) :
    IsPractical n ↔ IsStewartPractical n :=
  ⟨isStewartPractical_of_isPractical hn, fun hst ↦
    isPractical_of_forall_le_sigma (by omega)
      (subsetSum_divisors_of_isStewartPractical n hn hst)⟩

/-- A natural number `n` is practical if and only if `0 < n` and every `m ≤ σ 1 n` is a subset
sum of `n.divisors`. -/
theorem isPractical_iff_forall_le_sigma {n : ℕ} :
    IsPractical n ↔ 0 < n ∧ ∀ m ≤ σ 1 n, SubsetSum n.divisors m := by
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | hn1
  · obtain rfl : n = 0 := by omega
    simp [not_isPractical_zero]
  · refine ⟨fun _ ↦ ⟨one_pos, fun m hm ↦ ?_⟩, fun _ ↦ isPractical_one⟩
    have hm1 : m ≤ 1 := by simpa using hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · exact subsetSum_zero (1 : ℕ).divisors
    · exact subsetSum_iff.mpr ⟨{1}, subset_rfl, by simp⟩
  · refine ⟨fun h ↦ ⟨by omega, ?_⟩, fun ⟨hpos, hcov⟩ ↦ isPractical_of_forall_le_sigma hpos hcov⟩
    exact subsetSum_divisors_of_isStewartPractical n (by omega)
      ((isPractical_iff_stewart (by omega)).mp h)

/-- Ordered prime-power factorization form of Stewart's characterization: writing
`n = ∏ i : Fin k, p i ^ α i` with `0 < k`, strictly increasing primes `p`, and `1 ≤ α i`,
`n` is practical if and only if `p 0 = 2` and `p j ≤ 1 + σ 1 (∏ i < j, p i ^ α i)` for all
`0 < j`. -/
theorem isPractical_iff_stewart_prod {n k : ℕ} {p α : Fin k → ℕ}
    (hk : 0 < k) (hmono : StrictMono p) (hp : ∀ i, (p i).Prime) (hα : ∀ i, 1 ≤ α i)
    (hn : n = ∏ i : Fin k, p i ^ α i) :
    IsPractical n ↔
      p ⟨0, hk⟩ = 2 ∧
        ∀ j : Fin k, 0 < j.val → p j ≤ 1 + σ 1 (∏ i : Fin k with i < j, p i ^ α i) := by
  have hnz : n ≠ 0 := by
    rw [hn]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero
  have hp0_dvd : p ⟨0, hk⟩ ∣ n := by
    rw [hn]
    refine dvd_trans (dvd_pow_self (p ⟨0, hk⟩) (Nat.ne_of_gt (hα ⟨0, hk⟩))) ?_
    exact Finset.dvd_prod_of_mem (fun i ↦ p i ^ α i) (mem_univ (⟨0, hk⟩ : Fin k))
  have hn2 : 2 ≤ n := le_trans (hp ⟨0, hk⟩).two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hp0_dvd)
  have hprimeFactors_iff : ∀ q : ℕ, q ∈ n.primeFactors ↔ ∃ i : Fin k, p i = q := by
    intro q
    constructor
    · intro hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ ∏ i : Fin k, p i ^ α i := hn ▸ Nat.dvd_of_mem_primeFactors hq
      rcases (hq_prime.prime.dvd_finsetProd_iff (fun i ↦ p i ^ α i)).mp hq_dvd with ⟨i, _, hi⟩
      exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hq_prime (hp i)).mp
        (hq_prime.dvd_of_dvd_pow hi)).symm⟩
    · rintro ⟨i, rfl⟩
      refine Nat.mem_primeFactors.mpr ⟨hp i, ?_, hnz⟩
      rw [hn]
      refine dvd_trans (dvd_pow_self (p i) (Nat.ne_of_gt (hα i))) ?_
      exact Finset.dvd_prod_of_mem (fun m ↦ p m ^ α m) (mem_univ i)
  have hfac_eq : ∀ j : Fin k, n.factorization (p j) = α j := by
    intro j
    rw [hn, Nat.factorization_prod fun i _ ↦ pow_ne_zero _ (hp i).ne_zero, sum_apply]
    have hterm :
        ∑ i : Fin k, (p i ^ α i).factorization (p j) =
          ∑ i : Fin k, if i = j then α j else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [(hp i).factorization_pow, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hmono.injective.ne (Ne.symm hij)]
    rw [hterm, sum_ite_eq' univ j]
    simp
  have hprefix_eq : ∀ j : Fin k,
      prefixPrimeProd n (p j) = ∏ i : Fin k with i < j, p i ^ α i := by
    intro j
    rw [prefixPrimeProd_def]
    have himg : (univ.filter fun i : Fin k ↦ i < j).image p =
        n.primeFactors.filter (· < p j) := by
      ext q
      simp only [mem_image, mem_filter, mem_univ, true_and, hprimeFactors_iff]
      constructor
      · rintro ⟨i, hij, rfl⟩
        exact ⟨⟨i, rfl⟩, hmono hij⟩
      · rintro ⟨⟨i, rfl⟩, hlt⟩
        exact ⟨i, hmono.lt_iff_lt.mp hlt, rfl⟩
    rw [← himg, Finset.prod_image (fun a _ b _ hab ↦ hmono.injective hab)]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [hfac_eq i]
  rw [isPractical_iff_stewart hn2, isStewartPractical_iff]
  constructor
  · rintro ⟨_, h2_dvd, hst⟩
    have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_two, h2_dvd, hnz⟩
    rcases (hprimeFactors_iff 2).mp h2_mem with ⟨i0, hi0⟩
    have hp0_eq : p ⟨0, hk⟩ = 2 := by
      have hle : p ⟨0, hk⟩ ≤ p i0 := hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i0.val))
      have hge : 2 ≤ p ⟨0, hk⟩ := (hp ⟨0, hk⟩).two_le
      omega
    refine ⟨hp0_eq, fun j hj ↦ ?_⟩
    have h2_lt : 2 < p j := by
      rw [← hp0_eq]
      exact hmono (show (⟨0, hk⟩ : Fin k) < j from hj)
    have hpj_mem : p j ∈ n.primeFactors := (hprimeFactors_iff (p j)).mpr ⟨j, rfl⟩
    simpa only [hprefix_eq j] using hst (p j) hpj_mem h2_lt
  · rintro ⟨hp0_eq, hcond⟩
    have h2_dvd : 2 ∣ n := hp0_eq ▸ hp0_dvd
    refine ⟨hn2, h2_dvd, fun q hq h2q ↦ ?_⟩
    rcases (hprimeFactors_iff q).mp hq with ⟨j, rfl⟩
    have hj_pos : 0 < j.val := by
      have hlt : (⟨0, hk⟩ : Fin k) < j := hmono.lt_iff_lt.mp (hp0_eq ▸ h2q)
      exact hlt
    simpa only [hprefix_eq j] using hcond j hj_pos

end StewartCharacterization

/-! ### Multiplicative Closure, Primorials, and Unbounded Abundancy -/

section MultiplicativeClosure

/-- If `n` is practical and `1 ≤ m ≤ 1 + σ 1 n`, then `n * m` is practical. -/
theorem IsPractical.mul_of_le_one_add_sigma {n m : ℕ} (hn : IsPractical n)
    (hm0 : 1 ≤ m) (hm : m ≤ 1 + σ 1 n) : IsPractical (n * m) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hσ1 : σ 1 1 = 1 := ArithmeticFunction.sigma_one 1
    have hm_cases : m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl
    · simp
    · simp
  · have hn2 : 2 ≤ n := by have := hn.pos; omega
    by_cases hm1 : m = 1
    · subst hm1; simpa using hn
    · have hm2 : 2 ≤ m := by omega
      have hnm2 : 2 ≤ n * m := le_trans hn2 (Nat.le_mul_of_pos_right n (by omega))
      have hnm_ne : n * m ≠ 0 := by omega
      have hst : IsStewartPractical n := (isPractical_iff_stewart hn2).mp hn
      rw [isPractical_iff_stewart hnm2, isStewartPractical_iff]
      refine ⟨hnm2, dvd_mul_of_dvd_left (isStewartPractical_iff.mp hst).2.1 m, ?_⟩
      intro p hp h2p
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n * m := Nat.dvd_of_mem_primeFactors hp
      have hAp_dvd : prefixPrimeProd n p ∣ prefixPrimeProd (n * m) p :=
        prefixPrimeProd_dvd_of_dvd hnm_ne (dvd_mul_right n m)
      have hσ_le : σ 1 (prefixPrimeProd n p) ≤ σ 1 (prefixPrimeProd (n * m) p) :=
        sigma_one_le_of_dvd (prefixPrimeProd_ne_zero hnm_ne) hAp_dvd
      by_cases hpn : p ∈ n.primeFactors
      · exact ((isStewartPractical_iff.mp hst).2.2 p hpn h2p).trans (Nat.add_le_add_left hσ_le 1)
      · have hpm : p ∣ m := by
          rcases hp_prime.dvd_mul.mp hp_dvd with h | h
          · exact absurd (Nat.mem_primeFactors.mpr ⟨hp_prime, h, hn.ne_zero⟩) hpn
          · exact h
        have hp_le_m : p ≤ m := Nat.le_of_dvd (by omega) hpm
        by_cases hgt : ∃ q ∈ n.primeFactors, p < q
        · set S : Finset ℕ := n.primeFactors.filter (p < ·)
          have hS_ne : S.Nonempty := by
            rcases hgt with ⟨q, hqn, hpq⟩
            exact ⟨q, mem_filter.mpr ⟨hqn, hpq⟩⟩
          set q : ℕ := S.min' hS_ne
          have hq_mem_S : q ∈ S := min'_mem S hS_ne
          have hq_mem : q ∈ n.primeFactors := (mem_filter.mp hq_mem_S).1
          have hp_lt_q : p < q := (mem_filter.mp hq_mem_S).2
          have h2q : 2 < q := lt_trans h2p hp_lt_q
          have hfilt_eq :
              n.primeFactors.filter (· < q) = n.primeFactors.filter (· < p) := by
            ext r
            simp only [mem_filter]
            refine ⟨fun ⟨hr, hrq⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hrp⟩ ↦ ⟨hr, lt_trans hrp hp_lt_q⟩⟩
            by_contra hpr
            have hle : p ≤ r := le_of_not_gt hpr
            have hne : p ≠ r := fun h ↦ hpn (h ▸ hr)
            have hrS : r ∈ S := mem_filter.mpr ⟨hr, lt_of_le_of_ne hle hne⟩
            have hqr : q ≤ r := min'_le S r hrS
            omega
          have hAp_eq : prefixPrimeProd n q = prefixPrimeProd n p := by
            rw [prefixPrimeProd_def, prefixPrimeProd_def, hfilt_eq]
          have hq_bound : q ≤ 1 + σ 1 (prefixPrimeProd n q) :=
            (isStewartPractical_iff.mp hst).2.2 q hq_mem h2q
          rw [hAp_eq] at hq_bound
          omega
        · push Not at hgt
          have hlt_all : ∀ q ∈ n.primeFactors, q < p := fun q hq ↦
            lt_of_le_of_ne (hgt q hq) fun heq ↦ hpn (heq ▸ hq)
          have hAp_eq : prefixPrimeProd n p = n :=
            prefixPrimeProd_eq_self_of_lt hn.ne_zero hlt_all
          rw [← hAp_eq] at hm
          omega

/-- If `n` is practical, then `n ^ k` is practical for every `k : ℕ`. -/
theorem IsPractical.pow {n : ℕ} (hn : IsPractical n) (k : ℕ) : IsPractical (n ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simpa using hn
    · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hnk_pos : 0 < n ^ (k + 1) := Nat.pow_pos hn.pos
      have hn_le_pow : n ≤ n ^ (k + 1) := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ (k + 1) := Nat.pow_le_pow_right hn.pos hk1
      have hpow_le_σ : n ^ (k + 1) ≤ σ 1 (n ^ (k + 1)) := by
        rw [ArithmeticFunction.sigma_one_apply]
        exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
          (mem_divisors_self (n ^ (k + 1)) hnk_pos.ne')
      rw [pow_succ]
      exact ih.mul_of_le_one_add_sigma hn.pos (by omega)

private lemma sigma_one_prod_primes :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → σ 1 (∏ p ∈ s, p) = ∏ p ∈ s, (p + 1) := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes ha_prime (hs_prime p hp)).mpr (ne_of_mem_of_not_mem hp ha).symm
    have hσa : σ 1 a = a + 1 := by
      rw [ArithmeticFunction.sigma_one_apply, ha_prime.divisors, sum_pair ha_prime.ne_one.symm,
        add_comm]
    rw [prod_insert ha, prod_insert ha,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hσa, ih hs_prime]

/-- The sum of divisors of the primorial `primorial B` equals `∏ p ∈ B.primesLE, (p + 1)`. -/
theorem sigma_one_primorial (B : ℕ) :
    σ 1 (primorial B) = ∏ p ∈ B.primesLE, (p + 1) := by
  rw [primorial_eq_prod_primesLE]
  exact sigma_one_prod_primes B.primesLE fun p hp ↦ Nat.prime_of_mem_primesLE hp

/-- Every primorial `primorial B` is a practical number. -/
theorem isPractical_primorial (B : ℕ) : IsPractical (primorial B) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rcases le_or_gt B 1 with hB1 | hB2
    · obtain rfl | rfl : B = 0 ∨ B = 1 := by omega
      · simp
      · simp
    · have hprim_step : primorial (B + 1) =
          if (B + 1).Prime then primorial B * (B + 1) else primorial B := by
        rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE, Nat.primesLE_succ]
        split_ifs
        · rw [prod_insert (Nat.notMem_primesLE B), mul_comm]
        · rfl
      rw [hprim_step]
      split_ifs with hBp
      · have h2_mem : 2 ∈ B.primesLE := Nat.mem_primesLE.mpr ⟨hB2, prime_two⟩
        have hne : B.primesLE.Nonempty := ⟨2, h2_mem⟩
        set q : ℕ := B.primesLE.max' hne
        have hq_mem : q ∈ B.primesLE := max'_mem B.primesLE hne
        have hq_prime : q.Prime := Nat.prime_of_mem_primesLE hq_mem
        rcases Nat.exists_prime_lt_and_le_two_mul q hq_prime.ne_zero with
          ⟨r, hr_prime, hqr, hr2q⟩
        have hr_gt_B : B < r := by
          by_contra hle
          have hr_mem : r ∈ B.primesLE := Nat.mem_primesLE.mpr ⟨le_of_not_gt hle, hr_prime⟩
          have hr_le_q : r ≤ q := le_max' B.primesLE r hr_mem
          omega
        have hB1_le_2q : B + 1 ≤ 2 * q := by omega
        have h2q_le_σ : 2 * q ≤ 1 + σ 1 (primorial B) := by
          rw [sigma_one_primorial]
          by_cases hq2 : q = 2
          · have h3_le : 3 ≤ ∏ p ∈ B.primesLE, (p + 1) := by
              calc 3 = ∏ p ∈ ({2} : Finset ℕ), (p + 1) := by simp
                _ ≤ ∏ p ∈ B.primesLE, (p + 1) :=
                  prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr h2_mem)
                    fun p _ _ ↦ by omega
            omega
          · have hsub2q : ({2, q} : Finset ℕ) ⊆ B.primesLE := by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hprod_le :
                ∏ p ∈ ({2, q} : Finset ℕ), (p + 1) ≤ ∏ p ∈ B.primesLE, (p + 1) :=
              prod_le_prod_of_subset_of_one_le hsub2q fun p _ _ ↦ by omega
            have hpair : ∏ p ∈ ({2, q} : Finset ℕ), (p + 1) = 3 * (q + 1) := by
              rw [prod_pair (Ne.symm hq2)]
            omega
        exact ih.mul_of_le_one_add_sigma (Nat.succ_pos B) (le_trans hB1_le_2q h2q_le_σ)
      · exact ih

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hfs
    have hih := ih hfs
    nlinarith

/-- There exist practical numbers `B > 0` with arbitrarily large abundancy ratio `σ 1 B / B`. -/
theorem exists_isPractical_sigma_one_div_gt (C : ℝ) :
    ∃ B : ℕ, 0 < B ∧ IsPractical B ∧ C < (σ 1 B : ℝ) / (B : ℝ) := by
  rcases (Filter.tendsto_atTop.mp
    (Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop ∅) C).exists with ⟨N, hN⟩
  have hsum_ge : C ≤ ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ := by
    simpa using hN
  refine ⟨primorial N, primorial_pos N, isPractical_primorial N, ?_⟩
  have hratio :
      (σ 1 (primorial N) : ℝ) / (primorial N : ℝ) =
        ∏ p ∈ N.primesLE, (1 + (p : ℝ)⁻¹) := by
    rw [sigma_one_primorial, primorial_eq_prod_primesLE]
    push_cast
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero
    field_simp [hp_ne]
  have hprod_ge : 1 + ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ ≤ ∏ p ∈ N.primesLE, (1 + (p : ℝ)⁻¹) :=
    one_add_sum_le_prod_one_add N.primesLE fun _ _ ↦ by positivity
  linarith

end MultiplicativeClosure

end PaperLib.Nat
