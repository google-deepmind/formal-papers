module

public import PaperLib.NumberTheory.Sieve.ShiftedPrimeFactors

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import PaperLib.NumberTheory.ExplicitPrimeBounds.Mertens
import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
import PaperLib.NumberTheory.Sieve.MikawaEquidistribution
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Baker--Harman Shifted-Prime Large Prime Factor Theorem

This module proves `Nat.bakerHarman_hasShiftedPrimeLargeFactor` as a `@[megatheorem_corollary]` of
the canonical Baker--Harman--Mikawa averaged Brun--Titchmarsh megatheorem
`PaperLib.NumberTheory.Sieve.bakerHarman_mikawa_brunTitchmarsh_on_average`, formalizing the
Chebyshev--Hooley--Fouvry deduction of the Corollary to Theorem 1 in R. C. Baker and G. Harman,
*The Brun--Titchmarsh theorem on average*, in *Analytic Number Theory: Proceedings of a
Conference in Honor of Heini Halberstam*, Vol. 1, Progr. Math. **138**, Birkhäuser Boston, 1996,
pp. 39--103, `doi:10.1007/978-1-4612-4086-0_4`: a positive proportion of primes $p \le x$ satisfy
$P^+(p - 1) \ge p^{0.677}$.

It also derives the standard `@[megatheorem_corollary]` consequences: validity for every exponent
$\alpha \le 677 / 1000$ and the eventual filter form on `Filter.atTop`.

## Main results

- `Nat.bakerHarman_hasShiftedPrimeLargeFactor`: `@[megatheorem_corollary]` asserting
  `Nat.HasShiftedPrimeLargeFactor (677 / 1000)`, proved from
  `PaperLib.NumberTheory.Sieve.bakerHarman_mikawa_brunTitchmarsh_on_average`.
- `Nat.bakerHarman_hasShiftedPrimeLargeFactor_of_le`: `Nat.HasShiftedPrimeLargeFactor α` for all
  $\alpha \le 677 / 1000$.
- `Nat.bakerHarman_shiftedPrimeLargeFactorCount_eventually`: eventual `Filter.atTop` lower bound
  $c \, x / \log x \le \mathrm{shiftedPrimeLargeFactorCount}(x, 677 / 1000)$.

## References

- R. C. Baker and G. Harman, *The Brun--Titchmarsh theorem on average*, in *Analytic Number
  Theory: Proceedings of a Conference in Honor of Heini Halberstam*, Vol. 1, Progr. Math.
  **138**, Birkhäuser Boston, 1996, pp. 39--103, `doi:10.1007/978-1-4612-4086-0_4`
  (Theorem 1 / Corollary).
* Dragos Ghioca, Alina Ostafe, Sina Saleh, Igor E. Shparlinski, *On sparsity of representations
  of polynomials as linear combinations of exponential functions*, arXiv:2102.01949 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Nat

open scoped ArithmeticFunction.vonMangoldt Nat
open PaperLib.NumberTheory.Sieve

/-! ### 1. Mertens Two-Sided Prime Sum and Elementary Bounds -/

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {g : α → β} {f : β → ℝ} (hf : ∀ b ∈ s.image g, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem g ha)
    (fun a ↦ f (g a))]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  have hmem : a ∈ s.filter (fun x ↦ g x = g a) := Finset.mem_filter.mpr ⟨ha, rfl⟩
  calc f (g a) = ∑ x ∈ ({a} : Finset α), f (g x) := by simp
    _ ≤ ∑ x ∈ s.filter (fun x ↦ g x = g a), f (g x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hmem)
        fun x hx _ ↦ hf (g x) (Finset.mem_image_of_mem g (Finset.mem_filter.mp hx).1)

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    {s : Finset ι} {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith

private lemma sum_inv_pow_Icc_le {q : ℕ} (hq : 2 ≤ q) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (q : ℝ) ^ k) ≤ 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  by_cases hK : K < 2
  · rw [Finset.Icc_eq_empty_of_lt hK, Finset.sum_empty]
    positivity
  · push Not at hK
    have hshift : ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (q : ℝ) ^ k) =
        ((1 : ℝ) / (q : ℝ) ^ 2) * ∑ j ∈ Finset.range (K - 1), ((q : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        (fun j hj ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · rw [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hk
        have hkeq : k = 2 + (k - 2) := by omega
        conv_lhs => rw [hkeq, pow_add]
        rw [inv_pow, one_div, one_div, mul_inv]
    rw [hshift]
    have hgeom : ∑ j ∈ Finset.range (K - 1), ((q : ℝ)⁻¹) ^ j ≤ 1 / (1 - (q : ℝ)⁻¹) := by
      have hlt1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (q : ℝ))
      rw [geom_sum_eq hlt1.ne]
      have hdenom : 0 < 1 - (q : ℝ)⁻¹ := sub_pos.mpr hlt1
      rw [show (((q : ℝ)⁻¹) ^ (K - 1) - 1) / ((q : ℝ)⁻¹ - 1) =
          (1 - ((q : ℝ)⁻¹) ^ (K - 1)) / (1 - (q : ℝ)⁻¹) by
        rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right
        (by linarith [pow_nonneg (inv_nonneg.mpr hq_pos.le) (K - 1)]) hdenom.le
    calc ((1 : ℝ) / (q : ℝ) ^ 2) * ∑ j ∈ Finset.range (K - 1), ((q : ℝ)⁻¹) ^ j
        ≤ ((1 : ℝ) / (q : ℝ) ^ 2) * (1 / (1 - (q : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
          field_simp [hq_pos.ne', hq1_pos.ne']

private lemma sum_log_div_mul_sub_one_le {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 := by
  have hsub_eq : ∑ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) =
      ∑ p ∈ S.subtype Nat.Prime,
        Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) :=
    Finset.sum_bij (fun q hq ↦ (⟨q, hS q hq⟩ : Nat.Primes))
      (fun _ hq ↦ Finset.mem_subtype.mpr hq) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun p hp ↦ ⟨p.val, Finset.mem_subtype.mp hp, rfl⟩) (fun _ _ ↦ rfl)
  have hle_tsum : ∑ p ∈ S.subtype Nat.Prime,
      Real.log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) ≤
      ArithmeticFunction.primePowerLogDefect :=
    ge_of_tendsto ArithmeticFunction.hasSum_primePowerLogDefect
      (Filter.eventually_atTop.mpr ⟨S.subtype Nat.Prime, fun t ht ↦
        Finset.sum_le_sum_of_subset_of_nonneg ht fun p _ _ ↦ by
          have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.property.two_le
          exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)⟩)
  rw [hsub_eq]
  linarith [ArithmeticFunction.primePowerLogDefect_lt]

private lemma mul_log_sub_self_le_log_factorial {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n ! : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfac : Real.log ((k + 1)! : ℝ) = Real.log ((k + 1 : ℕ) : ℝ) + Real.log (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hk1_pos.ne'
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    have hratio : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (_root_.div_pos hk1_pos hk_pos)
      have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hratio
    have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      calc (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))
          ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hratio hk_pos.le
        _ = 1 := by field_simp [hk_pos.ne']
    rw [hfac]
    push_cast at hmul ⊢
    linarith

private lemma log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log (n ! : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((n !).factorization p : ℝ) * Real.log (p : ℝ) := by
  have hpf : (n !).primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero n), Finset.mem_filter,
      Finset.mem_Icc]
    exact ⟨fun ⟨hp, hdvd⟩ ↦ ⟨⟨hp.one_le, (Nat.Prime.dvd_factorial hp).mp hdvd⟩, hp⟩,
      fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle⟩⟩
  have hprod : (n ! : ℝ) =
      ∏ p ∈ (n !).primeFactors, ((p : ℝ) ^ ((n !).factorization p)) := by
    have h' : (∏ p ∈ (n !).primeFactors, p ^ ((n !).factorization p) : ℕ) = n ! := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
    conv_lhs => rw [← h']
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
  rw [hprod, Real.log_prod fun p hp ↦ pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero), hpf]
  exact Finset.sum_congr rfl fun _ _ ↦ Real.log_pow _ _

private lemma log_sub_two_le_mertensFirstSum {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 2 ≤ ArithmeticFunction.mertensFirstSum n := by
  set P := (Finset.Icc 1 n).filter Nat.Prime
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_le : ∀ p ∈ P, ((n !).factorization p : ℝ) ≤
      (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    set K := Nat.log p n
    rw [Nat.factorization_def (n !) hpr,
      @multiplicity_factorial p n (K + 1) ⟨hpr⟩ (Nat.lt_succ_self K), Nat.cast_sum]
    have hdiv_le : ∑ i ∈ Finset.Ico 1 (K + 1), ((n / p ^ i : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 (K + 1), (n : ℝ) / (p : ℝ) ^ i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpow_pos : (0 : ℝ) < (p : ℝ) ^ i := pow_pos (by linarith) i
      rw [le_div_iff₀ hpow_pos]
      exact_mod_cast Nat.div_mul_le_self n (p ^ i)
    refine hdiv_le.trans ?_
    by_cases hK : K = 0
    · simp only [hK, zero_add, Finset.Ico_self, Finset.sum_empty]
      have h1 : (0 : ℝ) ≤ (n : ℝ) / (p : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
        div_nonneg hn_pos.le (by nlinarith)
      linarith
    · have hset : Finset.Ico 1 (K + 1) = insert 1 (Finset.Icc 2 K) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
      rw [hset, Finset.sum_insert hnotmem, pow_one]
      have hrest : ∑ i ∈ Finset.Icc 2 K, (n : ℝ) / (p : ℝ) ^ i =
          (n : ℝ) * ∑ i ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrest]
      have hgeom := mul_le_mul_of_nonneg_left (sum_inv_pow_Icc_le hpr.two_le K) hn_pos.le
      rw [mul_one_div] at hgeom
      linarith
  have hlog_fac_le : Real.log (n ! : ℝ) ≤
      (n : ℝ) * ArithmeticFunction.mertensFirstSum n + (n : ℝ) := by
    rw [log_factorial_eq_sum_factorization n]
    have h1 : ∑ p ∈ P, ((n !).factorization p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ P, ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) *
          Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      exact mul_le_mul_of_nonneg_right (hfac_le p hp)
        (Real.log_nonneg (by exact_mod_cast hpr.one_le))
    have h2 : ∑ p ∈ P, ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) *
          Real.log (p : ℝ) =
        (n : ℝ) * ArithmeticFunction.mertensFirstSum n +
          (n : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [ArithmeticFunction.mertensFirstSum_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hdef := sum_log_div_mul_sub_one_le (S := P) fun p hp ↦ (Finset.mem_filter.mp hp).2
    nlinarith
  have hlo := mul_log_sub_self_le_log_factorial hn
  have hmul : (n : ℝ) * (Real.log (n : ℝ) - 2) ≤
      (n : ℝ) * ArithmeticFunction.mertensFirstSum n := by linarith
  exact le_of_mul_le_mul_left hmul hn_pos

private lemma sum_log_div_sub_one_Ioc_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∑ q ∈ (Finset.Ioc m n).filter Nat.Prime, Real.log (q : ℝ) / ((q : ℝ) - 1) ≤
      Real.log ((n : ℝ) / (m : ℝ)) + 3 := by
  set S := (Finset.Ioc m n).filter Nat.Prime
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsplit : ∑ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) - 1) =
      (∑ q ∈ S, Real.log (q : ℝ) / (q : ℝ)) +
      (∑ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hpr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
    field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]
    ring
  have hdisj : Disjoint ((Finset.Icc 1 m).filter Nat.Prime) S := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1
    omega
  have hunion : ((Finset.Icc 1 m).filter Nat.Prime) ∪ S = (Finset.Icc 1 n).filter Nat.Prime := by
    ext q
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hmn⟩, hp⟩
      · exact ⟨⟨hp.one_le, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hqm : q ≤ m
      · exact Or.inl ⟨⟨h1, hqm⟩, hp⟩
      · exact Or.inr ⟨⟨not_le.mp hqm, h2⟩, hp⟩
  have hdiff : ∑ q ∈ S, Real.log (q : ℝ) / (q : ℝ) =
      ArithmeticFunction.mertensFirstSum n - ArithmeticFunction.mertensFirstSum m := by
    have hsum := Finset.sum_union hdisj (f := fun q : ℕ ↦ Real.log (q : ℝ) / (q : ℝ))
    rw [hunion, ← ArithmeticFunction.mertensFirstSum_def,
      ← ArithmeticFunction.mertensFirstSum_def] at hsum
    linarith
  have hup := ArithmeticFunction.mertensFirstSum_le_log (by omega : 2 ≤ n)
  have hlo := log_sub_two_le_mertensFirstSum (by omega : 1 ≤ m)
  have hdef := sum_log_div_mul_sub_one_le (S := S) fun q hq ↦ (Finset.mem_filter.mp hq).2
  rw [hsplit, hdiff, Real.log_div hn_pos.ne' hm_pos.ne']
  linarith

/-! ### 2. Upper Riemann Sum Approximation for Monotone Profiles -/

private lemma exists_upper_riemann_sum_lt {f : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1) (hmono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hint : (∫ θ in a..b, f θ) < B) :
    ∃ M : ℕ, 0 < M ∧
      ∑ j ∈ Finset.range M,
          f (a + ((j + 1 : ℕ) : ℝ) * ((b - a) / (M : ℝ))) * ((b - a) / (M : ℝ)) < B := by
  have hgap : 0 < B - ∫ θ in a..b, f θ := sub_pos.mpr hint
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfab : 0 ≤ f b - f a := sub_nonneg.mpr
    (hmono (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab.le)
  set M : ℕ := Nat.floor ((f b - f a) * (b - a) / (B - ∫ θ in a..b, f θ)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_gt : (f b - f a) * (b - a) / (B - ∫ θ in a..b, f θ) < (M : ℝ) := by
    dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
  refine ⟨M, hM_pos, ?_⟩
  set Δ : ℝ := (b - a) / (M : ℝ)
  have hΔ_pos : 0 < Δ := _root_.div_pos hba hMR_pos
  set t : ℕ → ℝ := fun j ↦ a + (j : ℝ) * Δ
  have ht_mem : ∀ j ≤ M, t j ∈ Set.Icc a b := by
    intro j hj
    have hjR : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    refine ⟨by dsimp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) j], ?_⟩
    dsimp only [t, Δ]
    calc a + (j : ℝ) * ((b - a) / (M : ℝ))
        ≤ a + (M : ℝ) * ((b - a) / (M : ℝ)) := by gcongr
      _ = b := by field_simp [hMR_pos.ne']; ring
  have ht_int : ∀ j ∈ Finset.range M,
      IntervalIntegrable f MeasureTheory.volume (t j) (t (j + 1)) := by
    intro j hj
    have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
    have hle : t j ≤ t (j + 1) := by dsimp only [t]; push_cast; nlinarith
    have hsub_j : Set.uIcc (t j) (t (j + 1)) ⊆ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hle]
      intro x hx
      exact hsub ⟨(ht_mem j (by omega)).1.trans hx.1, hx.2.trans (ht_mem (j + 1) hjM).2⟩
    exact (hmono.mono hsub_j).intervalIntegrable
  have hlower : ∑ j ∈ Finset.range M, f (t j) * Δ ≤ ∫ θ in a..b, f θ := by
    have ht0 : t 0 = a := by simp [t]
    have htM : t M = b := by dsimp only [t, Δ]; field_simp [hMR_pos.ne']; ring
    rw [← ht0, ← htM, ← intervalIntegral.sum_integral_adjacent_intervals (fun j hj ↦
      ht_int j (Finset.mem_range.mpr hj))]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
    have hle : t j ≤ t (j + 1) := by dsimp only [t]; push_cast; nlinarith
    have hlen : t (j + 1) - t j = Δ := by dsimp only [t]; push_cast; ring
    have hconst : f (t j) * Δ = ∫ _ in (t j)..(t (j + 1)), f (t j) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const (ht_int j hj) ?_
    intro θ hθ
    exact hmono (hsub (ht_mem j (by omega)))
      (hsub ⟨(ht_mem j (by omega)).1.trans hθ.1, hθ.2.trans (ht_mem (j + 1) hjM).2⟩) hθ.1
  have htel : (∑ j ∈ Finset.range M, f (t (j + 1)) * Δ) -
      (∑ j ∈ Finset.range M, f (t j) * Δ) = (f b - f a) * Δ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j ↦ f (t j)) M]
    have ht0 : t 0 = a := by simp [t]
    have htM : t M = b := by dsimp only [t, Δ]; field_simp [hMR_pos.ne']; ring
    rw [ht0, htM]
  have herr : (f b - f a) * Δ < B - ∫ θ in a..b, f θ := by
    dsimp only [Δ]
    rw [mul_div_assoc', div_lt_iff₀ hMR_pos]
    have h1 := (div_lt_iff₀ hgap).mp hM_gt
    linarith
  have heq : ∑ j ∈ Finset.range M, f (a + ((j + 1 : ℕ) : ℝ) * Δ) * Δ =
      ∑ j ∈ Finset.range M, f (t (j + 1)) * Δ := rfl
  rw [heq]
  linarith

/-! ### 3. Chebyshev--Hooley Identity, PNT Lower Bound, and Prime-Power / Tail Bounds -/

private lemma sum_log_sub_one_eq_sum_vonMangoldt (x : ℝ) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, Real.log ((p - 1 : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (primeCountingMod x d 1 : ℝ) * Λ d := by
  set P := (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
  calc ∑ p ∈ P, Real.log ((p - 1 : ℕ) : ℝ)
      = ∑ p ∈ P, ∑ d ∈ (p - 1).divisors, Λ d :=
        Finset.sum_congr rfl fun _ _ ↦ ArithmeticFunction.vonMangoldt_sum.symm
    _ = ∑ p ∈ P, ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, if d ∣ p - 1 then Λ d else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpr⟩
        have hp2 := hpr.two_le
        have hpx := (Finset.mem_Icc.mp hpIcc).2
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hdvd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
            (Nat.le_of_dvd (by omega) hdvd).trans (by omega)⟩, hdvd⟩,
          fun ⟨_, hdvd⟩ ↦ ⟨hdvd, by omega⟩⟩
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ∑ p ∈ P, if d ∣ p - 1 then Λ d else 0 := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ∑ _p ∈ primesCongrOne d x, Λ d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_Icc, mem_primesCongrOne_iff_le_floor]
        constructor
        · rintro ⟨⟨⟨_, hpx⟩, hpr⟩, hdvd⟩
          exact ⟨hpr, hpx, (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hdvd⟩).modEq⟩
        · rintro ⟨hpr, hpx, hmod⟩
          exact ⟨⟨⟨hpr.two_le, hpx⟩, hpr⟩,
            (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
              (isPrimeCongrOne_iff.mpr ⟨hpr, hmod⟩)).2⟩
    _ = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (primeCountingMod x d 1 : ℝ) * Λ d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, primeCountingMod_one_right]

private lemma sum_log_primes_Icc_eq_theta (x : ℝ) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨Nat.zero_le p, h2⟩, hp⟩,
    fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩⟩

private lemma card_primes_Icc_eq_primeCounting (x : ℝ) :
    ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).card = ⌊x⌋₊.primeCounting := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le h2, hp⟩,
    fun ⟨h2, hp⟩ ↦ ⟨⟨hp.two_le, Nat.le_of_lt_succ h2⟩, hp⟩⟩

private lemma exists_sum_log_sub_one_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ ≥ (2 : ℝ), ∀ x : ℝ, X₀ ≤ x →
      (1 - δ) * x ≤ ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, Real.log ((p - 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
  set B : ℝ := max 2 ((C + 6) / δ)
  refine ⟨max 2 (Real.exp B), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hexp : Real.exp B ≤ x := (le_max_right _ _).trans hx
  have hlog_ge : B ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos B) hexp; rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log x := by linarith [le_max_left 2 ((C + 6) / δ)]
  set P := (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime
  have hpt : ∀ p ∈ P, Real.log (p : ℝ) ≤
      Real.log ((p - 1 : ℕ) : ℝ) + Real.log (3 / 2 : ℝ) +
        if p = 2 then Real.log 2 else 0 := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hlog32_nn : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
    by_cases hp2 : p = 2
    · subst hp2; simp only [↓reduceIte]; norm_num; linarith
    · simp only [hp2, ↓reduceIte, add_zero]
      have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      have hratio : (p : ℝ) ≤ (3 / 2 : ℝ) * ((p - 1 : ℕ) : ℝ) := by
        have hnat : 2 * p ≤ 3 * (p - 1) := by omega
        have hcast : (2 : ℝ) * (p : ℝ) ≤ (3 : ℝ) * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hlog := Real.log_le_log (by exact_mod_cast hpr.pos) hratio
      rw [Real.log_mul (by norm_num) hpm1_pos.ne'] at hlog
      linarith
  have hsum_le : Chebyshev.theta x ≤
      (∑ p ∈ P, Real.log ((p - 1 : ℕ) : ℝ)) +
        Real.log (3 / 2 : ℝ) * (⌊x⌋₊.primeCounting : ℝ) + Real.log 2 := by
    rw [← sum_log_primes_Icc_eq_theta x]
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_comm (P.card : ℝ), card_primes_Icc_eq_primeCounting x] at h1
    have h2 : (∑ p ∈ P, if p = 2 then Real.log 2 else 0) ≤ Real.log 2 := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact Real.log_nonneg one_le_two
    linarith
  have hpi : (⌊x⌋₊.primeCounting : ℝ) ≤ 9 * (x / Real.log x) := by
    have hcard : ⌊x⌋₊.primeCounting = primeCountingMod x 1 1 := by
      rw [← card_primes_Icc_eq_primeCounting x, primeCountingMod_one_right]
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_primesCongrOne_iff_le_floor, Nat.modEq_one,
        and_true]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨hp, h2⟩, fun ⟨hp, h2⟩ ↦ ⟨⟨hp.two_le, h2⟩, hp⟩⟩
    rw [hcard]
    simpa [Nat.totient_one] using
      primeCountingMod_le_nine_mul_div le_rfl 1 (by norm_cast; linarith : ((1 : ℕ) : ℝ) < x)
  have hlog2_le : Real.log 2 ≤ 1 := Real.log_two_le_one
  have hlog32_le : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hpi_term :
      Real.log (3 / 2 : ℝ) * (⌊x⌋₊.primeCounting : ℝ) ≤ (9 / 2 : ℝ) * (x / Real.log x) := by
    calc Real.log (3 / 2 : ℝ) * (⌊x⌋₊.primeCounting : ℝ)
        ≤ (1 / 2 : ℝ) * (9 * (x / Real.log x)) :=
          mul_le_mul hlog32_le hpi (Nat.cast_nonneg _) (by norm_num)
      _ = (9 / 2 : ℝ) * (x / Real.log x) := by ring
  have h1_le : (1 : ℝ) ≤ x / Real.log x := by
    rw [one_le_div hlog_pos]; linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hth_lo : x - C * x / Real.log x ≤ Chebyshev.theta x := by
    have h := (abs_le.mp (htheta x hx2)).1
    rw [pow_one] at h; linarith
  have herr_le : (C + 6) * (x / Real.log x) ≤ δ * x := by
    have hB : (C + 6) / δ ≤ Real.log x := (le_max_right _ _).trans hlog_ge
    rw [div_le_iff₀ hδ] at hB
    rw [mul_div_assoc', div_le_iff₀ hlog_pos]; nlinarith
  have hC_eq : C * x / Real.log x = C * (x / Real.log x) := by ring
  linarith

private lemma half_le_totient_of_isPrimePow {d : ℕ} (hd : IsPrimePow d) :
    (d : ℝ) / 2 ≤ (d.totient : ℝ) := by
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hd
  rw [Nat.totient_prime_pow hq hk]
  have hq2 := hq.two_le
  have hnat : q ^ k ≤ 2 * (q ^ (k - 1) * (q - 1)) := by
    calc q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk]
      _ ≤ q ^ (k - 1) * (2 * (q - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (q ^ (k - 1) * (q - 1)) := by ring
  have hcast : ((q ^ k : ℕ) : ℝ) ≤ ((2 * (q ^ (k - 1) * (q - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
  linarith

private lemma primeCountingMod_le_div_of_le_rpow {x d_lo γ : ℝ} {d : ℕ}
    (hx2 : 2 ≤ x) (hd1 : 1 ≤ d) (hγ : γ < 1) (hd_hi : (d : ℝ) ≤ x ^ γ)
    (hd_lo : 0 < d_lo) (htot : d_lo / 2 ≤ (d.totient : ℝ)) :
    (primeCountingMod x d 1 : ℝ) ≤ (18 / (1 - γ)) * x / (d_lo * Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have h1γ : 0 < 1 - γ := by linarith
  have hxγ_lt : x ^ γ < x := by
    calc x ^ γ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hγ
      _ = x := Real.rpow_one x
  have hbt := primeCountingMod_le_nine_mul_div hd1 1 (hd_hi.trans_lt hxγ_lt)
  have hlog_ge : (1 - γ) * Real.log x ≤ Real.log (x / (d : ℝ)) := by
    have hdiv : x ^ (1 - γ) ≤ x / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      calc x ^ (1 - γ) * (d : ℝ) ≤ x ^ (1 - γ) * x ^ γ :=
            mul_le_mul_of_nonneg_left hd_hi (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ ((1 - γ) + γ) := (Real.rpow_add hx_pos _ _).symm
        _ = x := by norm_num
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hdiv
    rwa [Real.log_rpow hx_pos] at h
  have hdenom : (d_lo / 2) * ((1 - γ) * Real.log x) ≤
      (d.totient : ℝ) * Real.log (x / (d : ℝ)) :=
    mul_le_mul htot hlog_ge (by positivity) (by exact_mod_cast (Nat.totient_pos.mpr hd1).le)
  have h1 : 9 * (x / ((d.totient : ℝ) * Real.log (x / (d : ℝ)))) ≤
      9 * (x / ((d_lo / 2) * ((1 - γ) * Real.log x))) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hx_pos.le (by positivity) hdenom) (by norm_num)
  have h2 : 9 * (x / ((d_lo / 2) * ((1 - γ) * Real.log x))) =
      (18 / (1 - γ)) * x / (d_lo * Real.log x) := by
    field_simp [hd_lo.ne', hlogx_pos.ne', h1γ.ne']; ring
  exact hbt.trans (h1.trans_eq h2)

private lemma primeCountingMod_one_le_div {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (primeCountingMod x d 1 : ℝ) ≤ x / (d : ℝ) := by
  rw [primeCountingMod_one_right]
  have hcard : (primesCongrOne d x).card ≤ ((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ m)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p - 1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · rw [Finset.mem_coe, mem_primesCongrOne_iff_le_floor] at hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hdvd : d ∣ p - 1 :=
        (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp (isPrimeCongrOne_iff.mpr ⟨hp.1, hp.2.2⟩)).2
      have hp2 := hp.1.two_le
      dsimp only
      exact ⟨⟨by omega, by omega⟩, hdvd⟩
    · rw [Finset.mem_coe, mem_primesCongrOne_iff_le_floor] at hp₁ hp₂
      have h1 := hp₁.1.two_le; have h2 := hp₂.1.two_le
      dsimp only at heq
      omega
  exact (by exact_mod_cast hcard : ((primesCongrOne d x).card : ℝ) ≤ _).trans
    (card_filter_dvd_Icc_le hd hx)

private lemma log_le_rpow_div {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    Real.log t ≤ t ^ δ / δ := by
  have h1 : Real.log (t ^ δ) ≤ t ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht δ)
  rw [Real.log_rpow ht] at h1
  rw [le_div_iff₀ hδ, mul_comm]; linarith

private lemma sq_div_two_le_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp [Finset.sum_range_succ, Nat.factorial] at h; linarith

private lemma exists_primePows_sum_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ ≥ (2 : ℝ), ∀ x : ℝ, X₀ ≤ x →
      ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ ¬ d.Prime),
          (primeCountingMod x d 1 : ℝ) * Λ d ≤ δ * x := by
  set A : ℝ := max 100 (max (144 / δ) (8192 / δ))
  refine ⟨max 2 (Real.exp A), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hexp : Real.exp A ≤ x := (le_max_right _ _).trans hx
  have hA100 : 100 ≤ A := le_max_left _ _
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : A ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos A) hexp; rwa [Real.log_exp] at h
  have hlogx_pos : 0 < Real.log x := by linarith
  set f : ℕ → ℝ := fun d ↦ (primeCountingMod x d 1 : ℝ) * Λ d
  have hsplit : ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ ¬ d.Prime), f d =
      (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
          (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ (d : ℝ) ≤ x ^ (3 / 4 : ℝ)), f d) +
      (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
          (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ x ^ (3 / 4 : ℝ) < (d : ℝ)), f d) := by
    have hpp_eq : ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ ¬ d.Prime), f d =
        ∑ d ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ ¬ d.Prime)).filter IsPrimePow, f d := by
      symm
      refine Finset.sum_filter_of_ne fun d _ hne ↦ ?_
      by_contra hnotpp
      exact hne (by simp [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp])
    rw [hpp_eq,
      ← Finset.sum_filter_add_sum_filter_not _ (fun d : ℕ ↦ (d : ℝ) ≤ x ^ (3 / 4 : ℝ))]
    congr 1
    · rw [Finset.filter_filter, Finset.filter_filter]
    · rw [Finset.filter_filter, Finset.filter_filter]
      refine Finset.sum_congr (by ext d; simp [not_le]) fun _ _ ↦ rfl
  -- Part 1: proper prime powers `d ≤ x^{3/4}` contribute `≤ (δ / 2) * x`.
  have hpart1 : ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
      (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ (d : ℝ) ≤ x ^ (3 / 4 : ℝ)), f d ≤ (δ / 2) * x := by
    set S := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ (d : ℝ) ≤ x ^ (3 / 4 : ℝ))
    have hterm : ∀ d ∈ S, f d ≤ 72 * (x / Real.log x) * (Λ d / (d : ℝ)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdIcc, _, hpp, hd34⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hbt := primeCountingMod_le_div_of_le_rpow hx2 hd1 (by norm_num : (3 / 4 : ℝ) < 1)
        hd34 hd_pos (half_le_totient_of_isPrimePow hpp)
      have hbt' : (primeCountingMod x d 1 : ℝ) ≤ 72 * (x / Real.log x) / (d : ℝ) := by
        refine hbt.trans_eq ?_; field_simp [hd_pos.ne', hlogx_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_right hbt' (@ArithmeticFunction.vonMangoldt_nonneg d)
      dsimp only [f]
      linarith [show 72 * (x / Real.log x) / (d : ℝ) * Λ d =
        72 * (x / Real.log x) * (Λ d / (d : ℝ)) by ring]
    set Q := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
    set K := Nat.log 2 ⌊x⌋₊
    have hsub : S ⊆ (Q ×ˢ Finset.Icc 2 K).image (fun p ↦ p.1 ^ p.2) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdIcc, hnotp, hpp, _⟩
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one] at hnotp; exact hnotp hq
      have hdx : q ^ k ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hdIcc).2
      have hq_le : q ≤ ⌊x⌋₊ := (le_self_pow₀ hq.one_le (by omega : k ≠ 0)).trans hdx
      have hk_le : k ≤ K :=
        Nat.le_log_of_pow_le one_lt_two ((Nat.pow_le_pow_left hq.two_le k).trans hdx)
      exact Finset.mem_image.mpr ⟨(q, k),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le, hq_le⟩, hq⟩,
          Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
    have hsum_pp : ∑ d ∈ S, (Λ d / (d : ℝ)) ≤ 1 := by
      have h1 : ∑ d ∈ S, (Λ d / (d : ℝ)) ≤
          ∑ d ∈ (Q ×ˢ Finset.Icc 2 K).image (fun p ↦ p.1 ^ p.2), (Λ d / (d : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      have h2 := sum_image_le_of_nonneg (s := Q ×ˢ Finset.Icc 2 K) (g := fun p ↦ p.1 ^ p.2)
        (f := fun d ↦ Λ d / (d : ℝ)) fun _ _ ↦
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      have h3 : ∑ p ∈ Q ×ˢ Finset.Icc 2 K, (Λ (p.1 ^ p.2) / ((p.1 ^ p.2 : ℕ) : ℝ)) ≤
          ∑ q ∈ Q, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
        rw [Finset.sum_product]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hpr : q.Prime := (Finset.mem_filter.mp hq).2
        have heq : ∑ k ∈ Finset.Icc 2 K, (Λ (q ^ k) / ((q ^ k : ℕ) : ℝ)) =
            Real.log (q : ℝ) * ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (q : ℝ) ^ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
            ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, mul_one_div]
        rw [heq]
        calc Real.log (q : ℝ) * ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (q : ℝ) ^ k)
            ≤ Real.log (q : ℝ) * (1 / ((q : ℝ) * ((q : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left (sum_inv_pow_Icc_le hpr.two_le K)
                (Real.log_nonneg (by exact_mod_cast hpr.one_le))
          _ = Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by ring
      have h4 := sum_log_div_mul_sub_one_le (S := Q) fun q hq ↦ (Finset.mem_filter.mp hq).2
      exact ((h1.trans h2).trans h3).trans h4
    have hA1 : 144 / δ ≤ Real.log x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_ge
    rw [div_le_iff₀ hδ] at hA1
    calc ∑ d ∈ S, f d
        ≤ ∑ d ∈ S, 72 * (x / Real.log x) * (Λ d / (d : ℝ)) := Finset.sum_le_sum hterm
      _ = 72 * (x / Real.log x) * ∑ d ∈ S, (Λ d / (d : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 72 * (x / Real.log x) * 1 := mul_le_mul_of_nonneg_left hsum_pp (by positivity)
      _ ≤ (δ / 2) * x := by rw [mul_one, mul_div_assoc', div_le_iff₀ hlogx_pos]; nlinarith
  -- Part 2: proper prime powers `d > x^{3/4}` (`≤ √x * 2 log x` terms, each `≤ x^{1/4} log x`).
  have hpart2 : ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
      (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ x ^ (3 / 4 : ℝ) < (d : ℝ)), f d ≤ (δ / 2) * x := by
    set S := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun d : ℕ ↦ ¬ d.Prime ∧ IsPrimePow d ∧ x ^ (3 / 4 : ℝ) < (d : ℝ))
    set K := Nat.log 2 ⌊x⌋₊
    have hsub : S ⊆ (Finset.Icc 2 ⌊Real.sqrt x⌋₊ ×ˢ Finset.Icc 2 K).image (fun p ↦ p.1 ^ p.2) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdIcc, hnotp, hpp, _⟩
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hpp
      have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one] at hnotp; exact hnotp hq
      have hdx : q ^ k ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hdIcc).2
      have hqsq : q ^ 2 ≤ ⌊x⌋₊ := (Nat.pow_le_pow_right hq.pos hk2).trans hdx
      have hq_le : q ≤ ⌊Real.sqrt x⌋₊ := by
        refine (Nat.le_floor_iff (Real.sqrt_nonneg x)).mpr ?_
        rw [Real.le_sqrt (Nat.cast_nonneg q) hx_pos.le]
        have h1 : ((q ^ 2 : ℕ) : ℝ) ≤ x :=
          (by exact_mod_cast hqsq : ((q ^ 2 : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
        rw [Nat.cast_pow] at h1; exact h1
      have hk_le : k ≤ K :=
        Nat.le_log_of_pow_le one_lt_two ((Nat.pow_le_pow_left hq.two_le k).trans hdx)
      exact Finset.mem_image.mpr ⟨(q, k),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hq_le⟩,
          Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
    have hK_le : (K : ℝ) ≤ 2 * Real.log x := by
      have hfl_ne : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ x)).ne'
      have hpow : ((2 ^ K : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast Nat.pow_log_le_self 2 hfl_ne : ((2 ^ K : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
          (Nat.floor_le hx_pos.le)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
      nlinarith [Real.half_le_log_two, Nat.cast_nonneg (α := ℝ) K]
    have hcard : (S.card : ℝ) ≤ Real.sqrt x * (2 * Real.log x) := by
      have h1 : S.card ≤ ⌊Real.sqrt x⌋₊ * K := by
        calc S.card ≤ ((Finset.Icc 2 ⌊Real.sqrt x⌋₊ ×ˢ Finset.Icc 2 K).image
              (fun p ↦ p.1 ^ p.2)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 2 ⌊Real.sqrt x⌋₊ ×ˢ Finset.Icc 2 K).card := Finset.card_image_le
          _ = (Finset.Icc 2 ⌊Real.sqrt x⌋₊).card * (Finset.Icc 2 K).card := Finset.card_product _ _
          _ ≤ ⌊Real.sqrt x⌋₊ * K := by
              rw [Nat.card_Icc, Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)
      exact (by exact_mod_cast h1 : (S.card : ℝ) ≤ (⌊Real.sqrt x⌋₊ : ℝ) * (K : ℝ)).trans
        (mul_le_mul (Nat.floor_le (Real.sqrt_nonneg x)) hK_le
          (Nat.cast_nonneg K) (Real.sqrt_nonneg x))
    have hterm : ∀ d ∈ S, f d ≤ x ^ (1 / 4 : ℝ) * Real.log x := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdIcc, _, _, hd34⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      have hdx : (d : ℝ) ≤ x :=
        (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hdIcc).2
      have hcnt : (primeCountingMod x d 1 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        refine (primeCountingMod_one_le_div hd1 hx_pos.le).trans ?_
        have h1 := div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hx_pos _) hd34.le
        have h2 : x / x ^ (3 / 4 : ℝ) = x ^ (1 / 4 : ℝ) := by
          rw [div_eq_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos]; norm_num
        linarith
      have hΛ : Λ d ≤ Real.log x :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hd1) hdx)
      dsimp only [f]
      exact mul_le_mul hcnt hΛ ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    have hlog16 : Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by
      have h := log_le_rpow_div hx_pos (by norm_num : (0 : ℝ) < 1 / 16); linarith
    have hrpow8 : A / 8 ≤ x ^ (1 / 8 : ℝ) := by
      have h1 : (A / 8) ^ 2 / 2 ≤ Real.exp (A / 8) := sq_div_two_le_exp (by linarith)
      have h2 : Real.exp (A / 8) = (Real.exp A) ^ (1 / 8 : ℝ) := by rw [← Real.exp_mul]; ring_nf
      have h3 : (Real.exp A) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (Real.exp_pos A).le hexp (by norm_num)
      nlinarith
    have hA2 : 8192 / δ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hδ] at hA2
    have hprod1 : Real.sqrt x * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    have hprod2 : x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) = x ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hprod3 : x ^ (3 / 4 : ℝ) * x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    have hlogsq : (Real.log x) ^ 2 ≤ 256 * x ^ (1 / 8 : ℝ) := by
      have h := mul_le_mul hlog16 hlog16 hlogx_pos.le (by positivity)
      nlinarith
    calc ∑ d ∈ S, f d
        ≤ ∑ _d ∈ S, (x ^ (1 / 4 : ℝ) * Real.log x) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (x ^ (1 / 4 : ℝ) * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt x * (2 * Real.log x)) * (x ^ (1 / 4 : ℝ) * Real.log x) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * x ^ (3 / 4 : ℝ) * (Real.log x) ^ 2 := by
          have : Real.sqrt x * (2 * Real.log x) * (x ^ (1 / 4 : ℝ) * Real.log x) =
              2 * (Real.sqrt x * x ^ (1 / 4 : ℝ)) * (Real.log x) ^ 2 := by ring
          rw [this, hprod1]
      _ ≤ 2 * x ^ (3 / 4 : ℝ) * (256 * x ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogsq (by positivity)
      _ = 512 * (x ^ (3 / 4 : ℝ) * x ^ (1 / 8 : ℝ)) := by ring
      _ ≤ (δ / 2) * x := by
          have hpos78 : 0 ≤ x ^ (3 / 4 : ℝ) * x ^ (1 / 8 : ℝ) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hrpow8 hpos78]
  rw [hsplit]; linarith

private lemma exists_small_primes_sum_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∃ X₀ ≥ (2 : ℝ), ∀ x : ℝ, X₀ ≤ x →
      ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ η),
          (primeCountingMod x d 1 : ℝ) * Λ d ≤ 24 * η * x := by
  refine ⟨max 2 (2 ^ (1 / η)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set y : ℝ := x ^ η
  have hy_ge2 : (2 : ℝ) ≤ y := by
    have h1 : 2 ^ (1 / η) ≤ x := (le_max_right _ _).trans hx
    calc (2 : ℝ) = (2 ^ (1 / η)) ^ η := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη0.ne', Real.rpow_one]
      _ ≤ x ^ η := Real.rpow_le_rpow (by positivity) h1 hη0.le
  have hy_pos : 0 < y := by linarith
  have hy_lt_x : y < x := by
    calc y = x ^ η := rfl
      _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = x := Real.rpow_one x
  have hset_eq : (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ y) =
      (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hpr, hqy⟩
      exact ⟨⟨h1, (Nat.le_floor_iff hy_pos.le).mpr hqy⟩, hpr⟩
    · rintro ⟨⟨h1, hqy⟩, hpr⟩
      have hqyR : (q : ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp hqy
      exact ⟨⟨h1, (Nat.le_floor_iff hx_pos.le).mpr (hqyR.trans hy_lt_x.le)⟩, hpr, hqyR⟩
  rw [hset_eq]
  have hterm : ∀ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
      (primeCountingMod x q 1 : ℝ) * Λ q ≤
        24 * (x / Real.log x) * (Real.log (q : ℝ) / (q : ℝ)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hpr⟩
    have hqyR : (q : ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp (Finset.mem_Icc.mp hqIcc).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hpr.pos
    have hq14 : (q : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      hqyR.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hη1)
    have hbt := primeCountingMod_le_div_of_le_rpow hx2 hpr.one_le (by norm_num : (1 / 4 : ℝ) < 1)
      hq14 hq_pos (half_le_totient_of_isPrimePow hpr.isPrimePow)
    have hbt' : (primeCountingMod x q 1 : ℝ) ≤ 24 * (x / Real.log x) / (q : ℝ) := by
      refine hbt.trans_eq ?_; field_simp [hq_pos.ne', hlogx_pos.ne']; ring
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    have hmul := mul_le_mul_of_nonneg_right hbt'
      (Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ (q : ℝ)))
    linarith [show 24 * (x / Real.log x) / (q : ℝ) * Real.log (q : ℝ) =
      24 * (x / Real.log x) * (Real.log (q : ℝ) / (q : ℝ)) by ring]
  calc ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (primeCountingMod x q 1 : ℝ) * Λ q
      ≤ ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
          24 * (x / Real.log x) * (Real.log (q : ℝ) / (q : ℝ)) := Finset.sum_le_sum hterm
    _ = 24 * (x / Real.log x) * ArithmeticFunction.mertensFirstSum ⌊y⌋₊ := by
        rw [← Finset.mul_sum, ArithmeticFunction.mertensFirstSum_def]
    _ ≤ 24 * (x / Real.log x) * Real.log (⌊y⌋₊ : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ArithmeticFunction.mertensFirstSum_le_log (Nat.le_floor (by norm_cast))
    _ ≤ 24 * (x / Real.log x) * Real.log y := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.log_le_log (by exact_mod_cast Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ y))
          (Nat.floor_le hy_pos.le)
    _ = 24 * η * x := by
        rw [Real.log_rpow hx_pos]; field_simp [hlogx_pos.ne']

private lemma partC_large_primes_le {x α : ℝ} (hα : 0 ≤ α) :
    ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ x ^ α < (d : ℝ)),
        (primeCountingMod x d 1 : ℝ) * Λ d ≤
      (shiftedPrimeLargeFactorCount x α : ℝ) * Real.log x := by
  set D := (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ x ^ α < (d : ℝ))
  set L := shiftedPrimeLargeFactorFinset x α
  have hmem_L : ∀ d ∈ D, ∀ p ∈ primesCongrOne d x, p ∈ L := by
    intro d hd p hp
    rcases Finset.mem_filter.mp hd with ⟨_, hd_prime, hxd⟩
    rcases mem_primesCongrOne_iff.mp hp with ⟨hp_prime, hpx, hmod⟩
    have hdvd : d ∣ p - 1 :=
      (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp (isPrimeCongrOne_iff.mpr ⟨hp_prime, hmod⟩)).2
    have hpm1_ne : p - 1 ≠ 0 := by have := hp_prime.two_le; omega
    have hmpf : d ≤ (p - 1).maxPrimeFac := Nat.le_maxPrimeFac hpm1_ne hd_prime hdvd
    rw [mem_shiftedPrimeLargeFactorFinset_iff]
    refine ⟨hp_prime, hpx, ?_⟩
    have hp_rpow : (p : ℝ) ^ α ≤ x ^ α := Real.rpow_le_rpow (Nat.cast_nonneg p) hpx hα
    exact hp_rpow.trans (hxd.le.trans (by exact_mod_cast hmpf))
  calc ∑ d ∈ D, (primeCountingMod x d 1 : ℝ) * Λ d
      = ∑ d ∈ D, ∑ _p ∈ primesCongrOne d x, Λ d := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, primeCountingMod_one_right]
    _ = ∑ d ∈ D, ∑ p ∈ L, if d ∣ p - 1 then Λ d else 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_filter]
        constructor
        · intro hp
          refine ⟨hmem_L d hd p hp, ?_⟩
          rcases mem_primesCongrOne_iff.mp hp with ⟨hp_prime, _, hmod⟩
          exact (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
            (isPrimeCongrOne_iff.mpr ⟨hp_prime, hmod⟩)).2
        · rintro ⟨hpL, hdvd⟩
          rcases mem_shiftedPrimeLargeFactorFinset_iff.mp hpL with ⟨hp_prime, hpx, _⟩
          exact mem_primesCongrOne_iff.mpr
            ⟨hp_prime, hpx, (isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp_prime, hdvd⟩).modEq⟩
    _ = ∑ p ∈ L, ∑ d ∈ D, if d ∣ p - 1 then Λ d else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ L, ∑ d ∈ (p - 1).divisors, Λ d := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_)
          (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        rcases Finset.mem_filter.mp hd with ⟨_, hdvd⟩
        have hp_prime := (mem_shiftedPrimeLargeFactorFinset_iff.mp hp).1
        have hpm1_ne : p - 1 ≠ 0 := by have := hp_prime.two_le; omega
        exact Nat.mem_divisors.mpr ⟨hdvd, hpm1_ne⟩
    _ = ∑ p ∈ L, Real.log ((p - 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ ArithmeticFunction.vonMangoldt_sum
    _ ≤ ∑ _p ∈ L, Real.log x := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rcases mem_shiftedPrimeLargeFactorFinset_iff.mp hp with ⟨hp_prime, hpx, _⟩
        have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
          have := hp_prime.two_le; exact_mod_cast (by omega : 0 < p - 1)
        have hpm1_le : ((p - 1 : ℕ) : ℝ) ≤ x :=
          (by exact_mod_cast Nat.sub_le p 1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ)).trans hpx
        exact Real.log_le_log hpm1_pos hpm1_le
    _ = (shiftedPrimeLargeFactorCount x α : ℝ) * Real.log x := by
        rw [Finset.sum_const, nsmul_eq_mul, shiftedPrimeLargeFactorCount_def]

/-! ### 4. Dyadic Averaged Brun--Titchmarsh Bound on Exponent Subintervals -/

private lemma dyadic_shell_cover {x α β : ℝ} (hx2 : 2 ≤ x)
    {q : ℕ} (hq_lo : x ^ α < (q : ℝ)) (hq_hi : (q : ℝ) ≤ x ^ β) :
    let L := ⌊Real.log (x ^ (β - α)) / Real.log 2⌋₊ + 1
    ∃ k ∈ Finset.range L, q ∈ dyadicModuli (x ^ α * (2 : ℝ) ^ k) := by
  intro L
  have hx_pos : 0 < x := by linarith
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have hratio_gt : 1 < (q : ℝ) / x ^ α := (one_lt_div hxα_pos).mpr hq_lo
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set k : ℕ := ⌊Real.log ((q : ℝ) / x ^ α) / Real.log 2⌋₊
  have hratio_le : (q : ℝ) / x ^ α ≤ x ^ (β - α) := by
    rw [div_le_iff₀ hxα_pos, ← Real.rpow_add hx_pos]; ring_nf; exact hq_hi
  have hk_lt : k < L := by
    have hlog_le : Real.log ((q : ℝ) / x ^ α) / Real.log 2 ≤
        Real.log (x ^ (β - α)) / Real.log 2 :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hratio_le) hlog2_pos.le
    have hfl := Nat.floor_mono hlog_le
    dsimp only [k, L]; omega
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) / x ^ α) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio_gt.le) hlog2_pos.le
  have hpow_le : (2 : ℝ) ^ k ≤ (q : ℝ) / x ^ α := by
    rw [← Real.log_le_log_iff (by positivity) (by linarith), Real.log_pow]
    exact (le_div_iff₀ hlog2_pos).mp (Nat.floor_le hlog_nn)
  have hpow_gt : (q : ℝ) / x ^ α < (2 : ℝ) ^ (k + 1) := by
    rw [← Real.log_lt_log_iff (by linarith) (by positivity), Real.log_pow, Nat.cast_add,
      Nat.cast_one]
    exact (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one _)
  have hQk_le : x ^ α * (2 : ℝ) ^ k ≤ (q : ℝ) := by
    have h1 := (le_div_iff₀ hxα_pos).mp hpow_le; linarith
  have hq_lt_2Qk : (q : ℝ) < 2 * (x ^ α * (2 : ℝ) ^ k) := by
    have h1 := (div_lt_iff₀ hxα_pos).mp hpow_gt
    rw [pow_succ] at h1; linarith
  rcases lt_or_eq_of_le hQk_le with hlt | heq
  · refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    rw [mem_dyadicModuli_iff (by positivity)]
    exact ⟨hlt, hq_lt_2Qk.le⟩
  · have hk_pos : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero, mul_one] at heq; linarith
    refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [mem_dyadicModuli_iff (by positivity)]
    have h2Q : 2 * (x ^ α * (2 : ℝ) ^ (k - 1)) = x ^ α * (2 : ℝ) ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, pow_succ]
      ring
    have hQk1_pos : 0 < x ^ α * (2 : ℝ) ^ (k - 1) := by positivity
    exact ⟨by linarith, by linarith⟩

private lemma shell_exceptional_sum_le {x Q α β C : ℝ} {E : Finset ℕ}
    (hx2 : 2 ≤ x) (hα : 0 < α) (hβ : β < 1) (hC : 0 < C)
    (hQ_lo : x ^ α ≤ Q) (hE_sub : E ⊆ dyadicModuli Q)
    (hE_card : (E.card : ℝ) ≤ C * Q * (Real.log Q) ^ (-3 : ℝ)) :
    ∑ q ∈ E.filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β),
        (primeCountingMod x q 1 : ℝ) * Λ q ≤
      (18 * C / ((1 - β) * α ^ 3)) * x / (Real.log x) ^ 3 := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hQ_pos : 0 < Q := (Real.rpow_pos_of_pos hx_pos α).trans_le hQ_lo
  have hlogQ_ge : α * Real.log x ≤ Real.log Q := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos α) hQ_lo
    rwa [Real.log_rpow hx_pos] at h
  have hxβ_lt : x ^ β < x := by
    calc x ^ β < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hβ
      _ = x := Real.rpow_one x
  have h1β : 0 < 1 - β := by linarith
  have hterm : ∀ q ∈ E.filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β),
      (primeCountingMod x q 1 : ℝ) * Λ q ≤ (18 / (1 - β)) * x / Q := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqE, hpr, hq_hi⟩
    have hq_gt : Q < (q : ℝ) := ((mem_dyadicModuli_iff hQ_pos.le).mp (hE_sub hqE)).1
    have htot_ge : Q / 2 ≤ (q.totient : ℝ) :=
      (by linarith : Q / 2 ≤ (q : ℝ) / 2).trans (half_le_totient_of_isPrimePow hpr.isPrimePow)
    have hbt' := primeCountingMod_le_div_of_le_rpow hx2 hpr.one_le hβ hq_hi hQ_pos htot_ge
    have hΛ_le : Λ q ≤ Real.log x := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      exact Real.log_le_log (by exact_mod_cast hpr.pos) (hq_hi.trans hxβ_lt.le)
    calc (primeCountingMod x q 1 : ℝ) * Λ q
        ≤ ((18 / (1 - β)) * x / (Q * Real.log x)) * Real.log x :=
          mul_le_mul hbt' hΛ_le ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      _ = (18 / (1 - β)) * x / Q := by field_simp [hQ_pos.ne', hlogx_pos.ne']
  have hcard_le : ((E.filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β)).card : ℝ) ≤
      C * Q * (Real.log Q) ^ (-3 : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ E))).trans hE_card
  have hrpow_le : (Real.log Q) ^ (-3 : ℝ) ≤ (α * Real.log x) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hlogQ_ge (by norm_num)
  have hrpow_eq : (α * Real.log x) ^ (-3 : ℝ) = (α ^ 3 * (Real.log x) ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, mul_pow]
  calc ∑ q ∈ E.filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β),
          (primeCountingMod x q 1 : ℝ) * Λ q
      ≤ ∑ _q ∈ E.filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β), ((18 / (1 - β)) * x / Q) :=
        Finset.sum_le_sum hterm
    _ = ((E.filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β)).card : ℝ) * ((18 / (1 - β)) * x / Q) :=
        by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * Q * (Real.log Q) ^ (-3 : ℝ)) * ((18 / (1 - β)) * x / Q) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ ≤ (C * Q * (α * Real.log x) ^ (-3 : ℝ)) * ((18 / (1 - β)) * x / Q) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = (18 * C / ((1 - β) * α ^ 3)) * x / (Real.log x) ^ 3 := by
        rw [hrpow_eq]
        field_simp [hQ_pos.ne', hlogx_pos.ne', hα.ne', h1β.ne']

private lemma exists_interval_primes_sum_le {K₁ K₂ : ℝ → ℝ}
    (hmono : MonotoneOn K₂ (Set.Ioo (0 : ℝ) 1))
    (hK₂_nn : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ K₂ θ)
    (hbd : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {a : ℤ}, a ≠ 0 →
        ∀ {θ₀ θ₁ A : ℝ}, 0 < θ₀ → θ₀ ≤ θ₁ → θ₁ < 1 → 0 < A →
          ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
            x ^ θ₀ ≤ Q → Q ≤ x ^ θ₁ →
            ((progressionBandExceptions x Q a
                (if θ₁ < 17 / 32 then (1 - ε) * K₁ (Real.log Q / Real.log x) else 0)
                ((1 + ε) * K₂ (Real.log Q / Real.log x))).card : ℝ) ≤
              C * Q * (Real.log Q) ^ (-A))
    {α β ε : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ X₀ ≥ (2 : ℝ), ∀ x : ℝ, X₀ ≤ x →
      ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter
          (fun d : ℕ ↦ d.Prime ∧ x ^ α < (d : ℝ) ∧ (d : ℝ) ≤ x ^ β),
          (primeCountingMod x q 1 : ℝ) * Λ q ≤
        ((1 + ε) ^ 2 * K₂ β * (β - α) + ε) * x := by
  obtain ⟨C, hC, X₁, hX₁, hExc⟩ :=
    hbd hε0 hε1 one_ne_zero hα hαβ.le hβ (by norm_num : (0 : ℝ) < 3)
  obtain ⟨C_pi, _, hpi_err⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  have hK₂β_nn : 0 ≤ K₂ β := hK₂_nn β ⟨by linarith, hβ⟩
  set C_good : ℝ := (1 + ε) ^ 2 * K₂ β * 4
  set C_exc : ℝ := 54 * C / ((1 - β) * α ^ 3)
  set B : ℝ := max 2 (max (C_pi / ε) (max (2 * C_good / ε) (2 * C_exc / ε)))
  set X₀ : ℝ := max X₁ (max (4 ^ (1 / α)) (Real.exp B))
  refine ⟨X₀, hX₁.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hxX₁ : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := hX₁.trans hxX₁
  have hx_pos : 0 < x := by linarith
  have hexp : Real.exp B ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hlogx_ge : B ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos B) hexp; rwa [Real.log_exp] at h
  have hlogx_ge2 : 2 ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  have hxα_ge4 : 4 ≤ x ^ α := by
    have h1 : 4 ^ (1 / α) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    calc (4 : ℝ) = (4 ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα.ne', Real.rpow_one]
      _ ≤ x ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
  have hpi_up : (⌊x⌋₊.primeCounting : ℝ) ≤ (1 + ε) * (x / Real.log x) := by
    have h1 := (abs_le.mp (hpi_err x hx2)).2
    have hCpi : C_pi / ε ≤ Real.log x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_ge
    rw [div_le_iff₀ hε0] at hCpi
    have h2 : C_pi * x / (Real.log x) ^ 2 ≤ ε * (x / Real.log x) := by
      rw [sq, mul_div_assoc', div_le_div_iff₀ (mul_pos hlogx_pos hlogx_pos) hlogx_pos]
      have hmul := mul_le_mul_of_nonneg_right hCpi (mul_pos hx_pos hlogx_pos).le
      linarith
    have h3 : x / Real.log x + ε * (x / Real.log x) = (1 + ε) * (x / Real.log x) := by ring
    linarith
  set L : ℕ := ⌊Real.log (x ^ (β - α)) / Real.log 2⌋₊ + 1
  set Q : ℕ → ℝ := fun k ↦ x ^ α * (2 : ℝ) ^ k
  have hQ_range : ∀ k ∈ Finset.range L, x ^ α ≤ Q k ∧ Q k ≤ x ^ β := by
    intro k hk
    have hk_le : k ≤ ⌊Real.log (x ^ (β - α)) / Real.log 2⌋₊ := by
      have := Finset.mem_range.mp hk; omega
    have hlo : x ^ α ≤ Q k := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      dsimp only [Q]; nlinarith [Real.rpow_pos_of_pos hx_pos α]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hkR : (k : ℝ) ≤ Real.log (x ^ (β - α)) / Real.log 2 :=
      (Nat.cast_le.mpr hk_le).trans (Nat.floor_le (div_nonneg
        (Real.log_nonneg (Real.one_le_rpow (by linarith) (by linarith))) hlog2_pos.le))
    have hpow2 : (2 : ℝ) ^ k ≤ x ^ (β - α) := by
      rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx_pos _), Real.log_pow]
      exact (le_div_iff₀ hlog2_pos).mp hkR
    have hhi : Q k ≤ x ^ β := by
      dsimp only [Q]
      calc x ^ α * (2 : ℝ) ^ k ≤ x ^ α * x ^ (β - α) :=
            mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ (α + (β - α)) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ β := by ring_nf
    exact ⟨hlo, hhi⟩
  have hL_le : (L : ℝ) ≤ 3 * Real.log x := by
    have h1 : (⌊Real.log (x ^ (β - α)) / Real.log 2⌋₊ : ℝ) ≤
        Real.log (x ^ (β - α)) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (Real.one_le_rpow (by linarith) (by linarith)))
        (Real.log_pos one_lt_two).le)
    have h2 : Real.log (x ^ (β - α)) / Real.log 2 ≤ 2 * Real.log x := by
      rw [Real.log_rpow hx_pos, div_le_iff₀ (Real.log_pos one_lt_two)]
      nlinarith [Real.half_le_log_two]
    dsimp only [L]; push_cast; linarith
  set P := (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ x ^ α < (d : ℝ) ∧ (d : ℝ) ≤ x ^ β)
  set E : ℕ → Finset ℕ := fun k ↦
    progressionBandExceptions x (Q k) 1
      (if β < 17 / 32 then (1 - ε) * K₁ (Real.log (Q k) / Real.log x) else 0)
      ((1 + ε) * K₂ (Real.log (Q k) / Real.log x))
  set E_all : Finset ℕ := (Finset.range L).biUnion E
  have hsplit_P : ∑ q ∈ P, (primeCountingMod x q 1 : ℝ) * Λ q =
      (∑ q ∈ P \ E_all, (primeCountingMod x q 1 : ℝ) * Λ q) +
      (∑ q ∈ P ∩ E_all, (primeCountingMod x q 1 : ℝ) * Λ q) := by
    have hdisj : Disjoint (P \ E_all) (P ∩ E_all) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]
  -- Part A: non-exceptional primes `q ∈ P \ E_all`.
  have hgood : ∑ q ∈ P \ E_all, (primeCountingMod x q 1 : ℝ) * Λ q ≤
      (1 + ε) ^ 2 * K₂ β * (β - α) * x + (ε / 2) * x := by
    have hterm : ∀ q ∈ P \ E_all, (primeCountingMod x q 1 : ℝ) * Λ q ≤
        (1 + ε) ^ 2 * K₂ β * (x / Real.log x) * (Real.log (q : ℝ) / ((q : ℝ) - 1)) := by
      intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqP, hqNotE⟩
      rcases Finset.mem_filter.mp hqP with ⟨_, hq_pr, hq_lo, hq_hi⟩
      obtain ⟨k, hkL, hqDk⟩ := dyadic_shell_cover hx2 hq_lo hq_hi
      have hqNotEk : q ∉ E k := fun hmem ↦ hqNotE (Finset.mem_biUnion.mpr ⟨k, hkL, hmem⟩)
      have hqCop : q ∈ coprimeDyadicModuli (Q k) 1 := by rw [coprimeDyadicModuli_one]; exact hqDk
      have hband := ((notMem_progressionBandExceptions_iff hqCop).mp hqNotEk).2
      obtain ⟨hQk_lo, hQk_hi⟩ := hQ_range k hkL
      have hQk_pos : 0 < Q k := by linarith
      have hratio_lo : α ≤ Real.log (Q k) / Real.log x := by
        rw [le_div_iff₀ hlogx_pos]
        have h1 := Real.log_le_log (by linarith) hQk_lo; rwa [Real.log_rpow hx_pos] at h1
      have hratio_hi : Real.log (Q k) / Real.log x ≤ β := by
        rw [div_le_iff₀ hlogx_pos]
        have h1 := Real.log_le_log hQk_pos hQk_hi; rwa [Real.log_rpow hx_pos] at h1
      have hK₂_le : K₂ (Real.log (Q k) / Real.log x) ≤ K₂ β :=
        hmono ⟨by linarith, by linarith⟩ ⟨by linarith, hβ⟩ hratio_hi
      have htot_eq : (q.totient : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.totient_prime hq_pr, Nat.cast_sub hq_pr.one_le, Nat.cast_one]
      have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
        linarith
      have hpi_bd : (primeCountingMod x q 1 : ℝ) ≤
          (1 + ε) ^ 2 * K₂ β * (x / Real.log x) / ((q : ℝ) - 1) := by
        rw [htot_eq] at hband
        refine hband.trans ?_
        have h1 : (1 + ε) * K₂ (Real.log (Q k) / Real.log x) * (⌊x⌋₊.primeCounting : ℝ) ≤
            (1 + ε) * K₂ β * ((1 + ε) * (x / Real.log x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK₂_le (by linarith)) hpi_up
            (Nat.cast_nonneg _) (mul_nonneg (by linarith) hK₂β_nn)
        have h2 : (1 + ε) * K₂ β * ((1 + ε) * (x / Real.log x)) =
            (1 + ε) ^ 2 * K₂ β * (x / Real.log x) := by ring
        rw [← h2]; exact div_le_div_of_nonneg_right h1 hq1_pos.le
      rw [ArithmeticFunction.vonMangoldt_apply_prime hq_pr]
      have hmul := mul_le_mul_of_nonneg_right hpi_bd
        (Real.log_nonneg (by exact_mod_cast hq_pr.one_le : (1 : ℝ) ≤ (q : ℝ)))
      linarith [show (1 + ε) ^ 2 * K₂ β * (x / Real.log x) / ((q : ℝ) - 1) * Real.log (q : ℝ) =
        (1 + ε) ^ 2 * K₂ β * (x / Real.log x) * (Real.log (q : ℝ) / ((q : ℝ) - 1)) by ring]
    have hsub_Ioc : P \ E_all ⊆ (Finset.Ioc ⌊x ^ α⌋₊ ⌊x ^ β⌋₊).filter Nat.Prime := by
      intro q hq
      rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1 with ⟨_, hpr, hq_lo, hq_hi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
      · exact (Nat.floor_lt (by linarith)).mpr hq_lo
      · exact (Nat.le_floor_iff (by positivity)).mpr hq_hi
    have hm2 : 2 ≤ ⌊x ^ α⌋₊ := Nat.le_floor (by norm_cast; linarith)
    have hmn : ⌊x ^ α⌋₊ ≤ ⌊x ^ β⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hαβ.le)
    have hsum_Ioc := sum_log_div_sub_one_Ioc_le hm2 hmn
    have hlog_ratio : Real.log ((⌊x ^ β⌋₊ : ℝ) / (⌊x ^ α⌋₊ : ℝ)) ≤ (β - α) * Real.log x + 1 := by
      have hflα_ge : x ^ α / 2 ≤ (⌊x ^ α⌋₊ : ℝ) := by
        have h := Nat.sub_one_lt_floor (x ^ α); linarith
      have hflβ_le : (⌊x ^ β⌋₊ : ℝ) ≤ x ^ β := Nat.floor_le (by positivity)
      have hflα_pos : (0 : ℝ) < (⌊x ^ α⌋₊ : ℝ) := by linarith
      have hdiv_le : (⌊x ^ β⌋₊ : ℝ) / (⌊x ^ α⌋₊ : ℝ) ≤ 2 * x ^ (β - α) := by
        have h1 : (⌊x ^ β⌋₊ : ℝ) / (⌊x ^ α⌋₊ : ℝ) ≤ x ^ β / (x ^ α / 2) :=
          div_le_div₀ (by positivity) hflβ_le (by linarith) hflα_ge
        have h2 : x ^ β / (x ^ α / 2) = 2 * x ^ (β - α) := by
          rw [div_div_eq_mul_div, Real.rpow_sub hx_pos]; ring
        linarith
      have hflβ_pos : (0 : ℝ) < (⌊x ^ β⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x ^ β⌋₊)
      have hlog1 := Real.log_le_log (_root_.div_pos hflβ_pos hflα_pos) hdiv_le
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx_pos _).ne',
        Real.log_rpow hx_pos] at hlog1
      linarith [Real.log_two_le_one]
    have hCgood : C_good * (x / Real.log x) ≤ (ε / 2) * x := by
      have h1 : 2 * C_good / ε ≤ Real.log x :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogx_ge
      rw [div_le_iff₀ hε0] at h1
      rw [mul_div_assoc', div_le_iff₀ hlogx_pos]; nlinarith
    calc ∑ q ∈ P \ E_all, (primeCountingMod x q 1 : ℝ) * Λ q
        ≤ ∑ q ∈ P \ E_all,
            (1 + ε) ^ 2 * K₂ β * (x / Real.log x) * (Real.log (q : ℝ) / ((q : ℝ) - 1)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ q ∈ (Finset.Ioc ⌊x ^ α⌋₊ ⌊x ^ β⌋₊).filter Nat.Prime,
            (1 + ε) ^ 2 * K₂ β * (x / Real.log x) * (Real.log (q : ℝ) / ((q : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun q hq _ ↦ ?_
          have hpr : q.Prime := (Finset.mem_filter.mp hq).2
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
          exact mul_nonneg (by positivity)
            (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
      _ = (1 + ε) ^ 2 * K₂ β * (x / Real.log x) *
            ∑ q ∈ (Finset.Ioc ⌊x ^ α⌋₊ ⌊x ^ β⌋₊).filter Nat.Prime,
              Real.log (q : ℝ) / ((q : ℝ) - 1) := by rw [← Finset.mul_sum]
      _ ≤ (1 + ε) ^ 2 * K₂ β * (x / Real.log x) * ((β - α) * Real.log x + 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + ε) ^ 2 * K₂ β * (β - α) * x + C_good * (x / Real.log x) := by
          dsimp only [C_good]; field_simp [hlogx_pos.ne']
      _ ≤ (1 + ε) ^ 2 * K₂ β * (β - α) * x + (ε / 2) * x := by linarith
  -- Part B: exceptional primes `q ∈ P ∩ E_all`.
  have hexc : ∑ q ∈ P ∩ E_all, (primeCountingMod x q 1 : ℝ) * Λ q ≤ (ε / 2) * x := by
    have hsub_bi : P ∩ E_all ⊆ (Finset.range L).biUnion
        (fun k ↦ (E k).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β)) := by
      intro q hq
      rcases Finset.mem_inter.mp hq with ⟨hqP, hqE⟩
      rcases Finset.mem_filter.mp hqP with ⟨_, hpr, _, hq_hi⟩
      rcases Finset.mem_biUnion.mp hqE with ⟨k, hkL, hqEk⟩
      exact Finset.mem_biUnion.mpr ⟨k, hkL, Finset.mem_filter.mpr ⟨hqEk, hpr, hq_hi⟩⟩
    have hle_bi : ∑ q ∈ P ∩ E_all, (primeCountingMod x q 1 : ℝ) * Λ q ≤
        ∑ k ∈ Finset.range L,
          ∑ q ∈ (E k).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β),
            (primeCountingMod x q 1 : ℝ) * Λ q := by
      calc ∑ q ∈ P ∩ E_all, (primeCountingMod x q 1 : ℝ) * Λ q
          ≤ ∑ q ∈ (Finset.range L).biUnion
              (fun k ↦ (E k).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β)),
              (primeCountingMod x q 1 : ℝ) * Λ q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_bi fun _ _ _ ↦
              mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ _ := sum_biUnion_le_of_nonneg fun _ ↦
              mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
    have hshell : ∀ k ∈ Finset.range L,
        ∑ q ∈ (E k).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β),
            (primeCountingMod x q 1 : ℝ) * Λ q ≤
          (18 * C / ((1 - β) * α ^ 3)) * x / (Real.log x) ^ 3 := by
      intro k hkL
      obtain ⟨hQk_lo, hQk_hi⟩ := hQ_range k hkL
      exact shell_exceptional_sum_le hx2 hα hβ hC hQk_lo
        (progressionBandExceptions_subset_dyadicModuli _ _ _ _ _) (hExc hxX₁ hQk_lo hQk_hi)
    have hCexc : C_exc * (x / (Real.log x) ^ 2) ≤ (ε / 2) * x := by
      have h1 : 2 * C_exc / ε ≤ Real.log x :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlogx_ge
      rw [div_le_iff₀ hε0] at h1
      have hsq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
      have h2 : 2 * C_exc ≤ (Real.log x) ^ 2 * ε :=
        h1.trans (mul_le_mul_of_nonneg_right hsq hε0.le)
      rw [mul_div_assoc', div_le_iff₀ (pow_pos hlogx_pos 2)]
      nlinarith only [h2, hx_pos]
    have h1β : 0 < 1 - β := by linarith
    calc ∑ q ∈ P ∩ E_all, (primeCountingMod x q 1 : ℝ) * Λ q
        ≤ ∑ k ∈ Finset.range L,
            ∑ q ∈ (E k).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ β),
              (primeCountingMod x q 1 : ℝ) * Λ q := hle_bi
      _ ≤ ∑ _k ∈ Finset.range L, ((18 * C / ((1 - β) * α ^ 3)) * x / (Real.log x) ^ 3) :=
          Finset.sum_le_sum hshell
      _ = (L : ℝ) * ((18 * C / ((1 - β) * α ^ 3)) * x / (Real.log x) ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * Real.log x) * ((18 * C / ((1 - β) * α ^ 3)) * x / (Real.log x) ^ 3) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = C_exc * (x / (Real.log x) ^ 2) := by
          dsimp only [C_exc]; field_simp [hlogx_pos.ne', hα.ne', h1β.ne']; ring
      _ ≤ (ε / 2) * x := hCexc
  rw [hsplit_P]; linarith

private lemma exists_partition_primes_sum_le {K₁ K₂ : ℝ → ℝ}
    (hmono : MonotoneOn K₂ (Set.Ioo (0 : ℝ) 1))
    (hK₂_nn : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ K₂ θ)
    (hbd : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {a : ℤ}, a ≠ 0 →
        ∀ {θ₀ θ₁ A : ℝ}, 0 < θ₀ → θ₀ ≤ θ₁ → θ₁ < 1 → 0 < A →
          ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
            x ^ θ₀ ≤ Q → Q ≤ x ^ θ₁ →
            ((progressionBandExceptions x Q a
                (if θ₁ < 17 / 32 then (1 - ε) * K₁ (Real.log Q / Real.log x) else 0)
                ((1 + ε) * K₂ (Real.log Q / Real.log x))).card : ℝ) ≤
              C * Q * (Real.log Q) ^ (-A))
    {a Δ ε : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ k : ℕ, a + (k : ℝ) * Δ < 1 →
      ∃ X₀ ≥ (2 : ℝ), ∀ x : ℝ, X₀ ≤ x →
        ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ d.Prime ∧ x ^ a < (d : ℝ) ∧ (d : ℝ) ≤ x ^ (a + (k : ℝ) * Δ)),
            (primeCountingMod x q 1 : ℝ) * Λ q ≤
          ((1 + ε) ^ 2 *
              (∑ j ∈ Finset.range k, K₂ (a + ((j + 1 : ℕ) : ℝ) * Δ) * Δ) +
            (k : ℝ) * ε) * x
  | 0, _ => by
      refine ⟨2, le_rfl, fun x _ ↦ ?_⟩
      have hemp : (Finset.Icc 1 ⌊x⌋₊).filter
          (fun d : ℕ ↦ d.Prime ∧ x ^ a < (d : ℝ) ∧
            (d : ℝ) ≤ x ^ (a + ((0 : ℕ) : ℝ) * Δ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d _; simp
      rw [hemp, Finset.sum_empty]; simp
  | k + 1, hk1 => by
      have hk : a + (k : ℝ) * Δ < 1 := by push_cast at hk1; linarith
      obtain ⟨X₁, hX₁, hprev⟩ :=
        exists_partition_primes_sum_le hmono hK₂_nn hbd ha hΔ hε0 hε1 k hk
      have hα_pos : 0 < a + (k : ℝ) * Δ := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hαβ : a + (k : ℝ) * Δ < a + ((k + 1 : ℕ) : ℝ) * Δ := by push_cast; linarith
      obtain ⟨X₂, hX₂, hstep⟩ :=
        exists_interval_primes_sum_le hmono hK₂_nn hbd hα_pos hαβ hk1 hε0 hε1
      refine ⟨max X₁ X₂, hX₁.trans (le_max_left _ _), fun x hx ↦ ?_⟩
      have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
      have hx2 : X₂ ≤ x := (le_max_right _ _).trans hx
      have hsplit : (Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ d.Prime ∧ x ^ a < (d : ℝ) ∧
              (d : ℝ) ≤ x ^ (a + ((k + 1 : ℕ) : ℝ) * Δ)) =
          ((Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ d.Prime ∧ x ^ a < (d : ℝ) ∧ (d : ℝ) ≤ x ^ (a + (k : ℝ) * Δ))) ∪
          ((Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ d.Prime ∧ x ^ (a + (k : ℝ) * Δ) < (d : ℝ) ∧
              (d : ℝ) ≤ x ^ (a + ((k + 1 : ℕ) : ℝ) * Δ))) := by
        have hx_gt1 : 1 < x := by linarith [hX₁.trans hx1]
        have hpow_le : x ^ a ≤ x ^ (a + (k : ℝ) * Δ) :=
          Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
        have hpow_le2 : x ^ (a + (k : ℝ) * Δ) ≤ x ^ (a + ((k + 1 : ℕ) : ℝ) * Δ) :=
          Real.rpow_le_rpow_of_exponent_le hx_gt1.le hαβ.le
        ext d; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hd, hpr, h1, h2⟩
          by_cases hmid : (d : ℝ) ≤ x ^ (a + (k : ℝ) * Δ)
          · exact Or.inl ⟨hd, hpr, h1, hmid⟩
          · exact Or.inr ⟨hd, hpr, not_le.mp hmid, h2⟩
        · rintro (⟨hd, hpr, h1, h2⟩ | ⟨hd, hpr, h1, h2⟩)
          · exact ⟨hd, hpr, h1, h2.trans hpow_le2⟩
          · exact ⟨hd, hpr, hpow_le.trans_lt h1, h2⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ d.Prime ∧ x ^ a < (d : ℝ) ∧ (d : ℝ) ≤ x ^ (a + (k : ℝ) * Δ)))
          ((Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ d.Prime ∧ x ^ (a + (k : ℝ) * Δ) < (d : ℝ) ∧
              (d : ℝ) ≤ x ^ (a + ((k + 1 : ℕ) : ℝ) * Δ))) := by
        rw [Finset.disjoint_left]
        intro d h1 h2
        linarith [(Finset.mem_filter.mp h1).2.2.2, (Finset.mem_filter.mp h2).2.2.1]
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hp1 := hprev x hx1
      have hp2 := hstep x hx2
      have hdiff : (a + ((k + 1 : ℕ) : ℝ) * Δ) - (a + (k : ℝ) * Δ) = Δ := by push_cast; ring
      rw [hdiff] at hp2
      have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hcast_k] at hp2 ⊢
      linarith

/-! ### 5. Baker--Harman Shifted-Prime Theorem and Standard Corollaries -/

/-- **Baker--Harman shifted-prime large prime factor theorem** (R. C. Baker and G. Harman,
*The Brun--Titchmarsh theorem on average*, in *Analytic Number Theory*, Vol. 1, Progr. Math.
**138**, Birkhäuser Boston, 1996, pp. 39--103, `doi:10.1007/978-1-4612-4086-0_4`, Theorem 1 /
Corollary), deduced from
`PaperLib.NumberTheory.Sieve.bakerHarman_mikawa_brunTitchmarsh_on_average` via the
Chebyshev--Hooley--Fouvry method: there exist $c > 0$ and $X_0 \ge 2$ such that for all
$x \ge X_0$, at least $c \, x / \log x$ primes $p \le x$ satisfy
$P^+(p - 1) \ge p^{677 / 1000}$. -/
@[megatheorem_corollary]
theorem bakerHarman_hasShiftedPrimeLargeFactor :
    HasShiftedPrimeLargeFactor (((677 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) := by
  obtain ⟨K₁, K₂, hpos, _, hmono, _, hK₂_half, hint, hbd⟩ :=
    bakerHarman_mikawa_brunTitchmarsh_on_average
  have hK₂_nn : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ K₂ θ := by
    intro θ hθ
    rcases le_or_gt θ (1 / 2) with hle | hgt
    · have h1 := (hpos θ ⟨hθ.1, by linarith⟩).1
      have h2 := (hpos θ ⟨hθ.1, by linarith⟩).2
      linarith
    · have h1 := hmono ⟨by norm_num, by norm_num⟩ hθ hgt.le
      linarith
  set g : ℝ := 1 / 2 - ∫ θ in (1 / 2 : ℝ)..(677 / 1000 : ℝ), K₂ θ
  have hg_pos : 0 < g := sub_pos.mpr hint
  have hg_le : g ≤ 1 / 2 := by
    have hnn : 0 ≤ ∫ θ in (1 / 2 : ℝ)..(677 / 1000 : ℝ), K₂ θ :=
      intervalIntegral.integral_nonneg (by norm_num) fun θ hθ ↦
        hK₂_nn θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    dsimp only [g]; linarith
  have hsub_int : Set.Icc (1 / 2 : ℝ) (677 / 1000) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_B : (∫ θ in (1 / 2 : ℝ)..(677 / 1000 : ℝ), K₂ θ) < 1 / 2 - g / 2 := by
    dsimp only [g]; linarith
  obtain ⟨M, hM_pos, hriem⟩ := exists_upper_riemann_sum_lt (f := K₂) (a := 1 / 2)
    (b := 677 / 1000) (B := 1 / 2 - g / 2) (by norm_num) hsub_int hmono hint_B
  set Δ : ℝ := ((677 / 1000 : ℝ) - 1 / 2) / (M : ℝ)
  have hΔ_pos : 0 < Δ := _root_.div_pos (by norm_num) (by exact_mod_cast hM_pos)
  set S : ℝ := ∑ j ∈ Finset.range M, K₂ (1 / 2 + ((j + 1 : ℕ) : ℝ) * Δ) * Δ
  have hS_lt : S < 1 / 2 - g / 2 := hriem
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j hj ↦ by
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    have hM_ne : (M : ℝ) ≠ 0 := (by exact_mod_cast hM_pos : (0 : ℝ) < (M : ℝ)).ne'
    have hθ_lt : 1 / 2 + ((j + 1 : ℕ) : ℝ) * Δ ≤ 677 / 1000 := by
      dsimp only [Δ]
      calc 1 / 2 + ((j + 1 : ℕ) : ℝ) * (((677 / 1000 : ℝ) - 1 / 2) / (M : ℝ))
          ≤ 1 / 2 + (M : ℝ) * (((677 / 1000 : ℝ) - 1 / 2) / (M : ℝ)) := by gcongr
        _ = 677 / 1000 := by field_simp [hM_ne]; ring
    exact mul_nonneg (hK₂_nn _ ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j + 1)], by linarith⟩)
      hΔ_pos.le
  set η₀ : ℝ := min (1 / 4) (g / 200)
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by linarith)
  have hη₀_le : η₀ ≤ 1 / 4 := min_le_left _ _
  have hη₀_g : 24 * η₀ ≤ (3 / 25 : ℝ) * g := by
    have h := min_le_right (1 / 4 : ℝ) (g / 200); linarith
  set ε : ℝ := min (1 / 2) (g / (16 * ((M : ℝ) + 4)))
  have hε0 : 0 < ε := lt_min (by norm_num) (_root_.div_pos hg_pos (by positivity))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_bound : ((M : ℝ) + 4) * ε ≤ g / 16 := by
    have h1 : ε ≤ g / (16 * ((M : ℝ) + 4)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * ((M : ℝ) + 4))).mp h1
    linarith only [h2]
  obtain ⟨X₁, hX₁, hPNT⟩ := exists_sum_log_sub_one_ge (δ := g / 16) (by linarith)
  obtain ⟨X₂, hX₂, hPP⟩ := exists_primePows_sum_le (δ := g / 16) (by linarith)
  obtain ⟨X₃, hX₃, hSmall⟩ := exists_small_primes_sum_le hη₀_pos hη₀_le
  obtain ⟨X₄, hX₄, hMed⟩ := exists_interval_primes_sum_le hmono hK₂_nn hbd
    hη₀_pos (by linarith : η₀ < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hε0 hε1
  have hM_end : (1 / 2 : ℝ) + (M : ℝ) * Δ = 677 / 1000 := by
    dsimp only [Δ]
    have hM_ne : (M : ℝ) ≠ 0 := (by exact_mod_cast hM_pos : (0 : ℝ) < (M : ℝ)).ne'
    field_simp [hM_ne]; ring
  obtain ⟨X₅, hX₅, hUpper⟩ := exists_partition_primes_sum_le hmono hK₂_nn hbd
    (a := 1 / 2) (Δ := Δ) (by norm_num) hΔ_pos hε0 hε1 M (by linarith)
  set X₀ : ℝ := max (max X₁ X₂) (max X₃ (max X₄ X₅))
  have hX₀_ge2 : 2 ≤ X₀ := hX₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine hasShiftedPrimeLargeFactor_iff.mpr ⟨g / 10, by linarith, X₀, hX₀_ge2, fun x hx ↦ ?_⟩
  have hx₁ : X₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx₂ : X₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx₃ : X₃ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx₄ : X₄ ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx₅ : X₅ ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx2 : 2 ≤ x := hX₀_ge2.trans hx
  have hx_pos : 0 < x := by linarith only [hx2]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx2])
  set f : ℕ → ℝ := fun d ↦ (primeCountingMod x d 1 : ℝ) * Λ d
  have hlo := hPNT x hx₁
  rw [sum_log_sub_one_eq_sum_vonMangoldt x] at hlo
  have hsplit1 : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, f d =
      (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f d) +
      (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ ¬ d.Prime), f d) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsplit_le : ∀ {u v : ℝ}, u ≤ v →
      ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ v), f d =
        (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ u), f d) +
        (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun d : ℕ ↦ d.Prime ∧ u < (d : ℝ) ∧ (d : ℝ) ≤ v), f d) := by
    intro u v huv
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ v))
      (fun d : ℕ ↦ (d : ℝ) ≤ u)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hd, hpr, _⟩, hle⟩ ↦ ⟨hd, hpr, hle⟩,
        fun ⟨hd, hpr, hle⟩ ↦ ⟨⟨hd, hpr, hle.trans huv⟩, hle⟩⟩
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp only [Finset.mem_filter, not_le]; tauto
  have hstep1 : ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f d =
      (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ (d : ℝ) ≤ x ^ (677 / 1000 : ℝ)),
          f d) +
      (∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ x ^ (677 / 1000 : ℝ) < (d : ℝ)),
          f d) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime)
      (fun d : ℕ ↦ (d : ℝ) ≤ x ^ (677 / 1000 : ℝ))]
    congr 1 <;> rw [Finset.filter_filter]
    refine Finset.sum_congr (by ext d; simp [not_le]) fun _ _ ↦ rfl
  have hstep2 := hsplit_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx2])
    (by norm_num : (1 / 2 : ℝ) ≤ 677 / 1000))
  have hstep3 := hsplit_le (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx2])
    (by linarith only [hη₀_le] : η₀ ≤ 1 / 2))
  have hB_pp := hPP x hx₂
  have hB_sm := hSmall x hx₃
  have hB_med := hMed x hx₄
  rw [hK₂_half, mul_one] at hB_med
  have hB_med' : ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter
      (fun d : ℕ ↦ d.Prime ∧ x ^ η₀ < (d : ℝ) ∧ (d : ℝ) ≤ x ^ (1 / 2 : ℝ)), f q ≤
      ((1 + ε) ^ 2 * (1 / 2 : ℝ) + ε) * x := by
    refine hB_med.trans ?_
    have : (1 + ε) ^ 2 * (1 / 2 - η₀) + ε ≤ (1 + ε) ^ 2 * (1 / 2) + ε := by
      nlinarith only [hη₀_pos, sq_nonneg (1 + ε)]
    exact mul_le_mul_of_nonneg_right this hx_pos.le
  have hB_up := hUpper x hx₅
  rw [hM_end] at hB_up
  have hB_lg := partC_large_primes_le (x := x) (by norm_num : (0 : ℝ) ≤ 677 / 1000)
  have hcoeff : (1 + ε) ^ 2 * (1 / 2 + S) + ((M : ℝ) + 1) * ε + 24 * η₀ + g / 16 ≤
      (1 - g / 16) - g / 10 := by
    have hsq_le : (1 + ε) ^ 2 * (1 / 2 + S) ≤ (1 / 2 + S) + 3 * ε := by
      have h1 : (1 + ε) ^ 2 = 1 + (2 * ε + ε ^ 2) := by ring
      have h2 : 2 * ε + ε ^ 2 ≤ 3 * ε := by nlinarith only [hε0, hε1]
      have h3 : 1 / 2 + S ≤ 1 := by linarith only [hS_lt, hg_pos]
      nlinarith only [h1, h2, h3, hS_nn, hε0]
    linarith only [hsq_le, hS_lt, hε_bound, hη₀_g, hg_pos]
  have hmul : (g / 10) * x ≤
      (shiftedPrimeLargeFactorCount x (677 / 1000) : ℝ) * Real.log x := by
    have hcomb : (1 - g / 16) * x ≤
        ((1 + ε) ^ 2 * (1 / 2 + S) + ((M : ℝ) + 1) * ε + 24 * η₀ + g / 16) * x +
          (shiftedPrimeLargeFactorCount x (677 / 1000) : ℝ) * Real.log x := by
      linarith only [hlo, hsplit1, hstep1, hstep2, hstep3, hB_pp, hB_sm, hB_med', hB_up, hB_lg]
    nlinarith only [hcomb, hcoeff, hx_pos]
  have hcast : (((677 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) = 677 / 1000 := by norm_num
  rw [hcast, mul_div_assoc', div_le_iff₀ hlogx_pos]
  exact hmul

/-- Corollary of the Baker--Harman theorem: `Nat.HasShiftedPrimeLargeFactor α` holds for every
exponent $\alpha \le 677 / 1000$. -/
@[megatheorem_corollary]
theorem bakerHarman_hasShiftedPrimeLargeFactor_of_le {α : ℝ} (hα : α ≤ (677 : ℝ) / 1000) :
    HasShiftedPrimeLargeFactor α :=
  bakerHarman_hasShiftedPrimeLargeFactor.anti (by simpa using hα)

/-- Eventual `Filter.atTop` form of the Baker--Harman theorem: there exists $c > 0$ such that
eventually as $x \to \infty$,
$c \, x / \log x \le \#\{p \le x : p \text{ prime},\; P^+(p - 1) \ge p^{677 / 1000}\}$. -/
@[megatheorem_corollary]
theorem bakerHarman_shiftedPrimeLargeFactorCount_eventually :
    ∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c * (x / Real.log x) ≤ (shiftedPrimeLargeFactorCount x ((677 : ℝ) / 1000) : ℝ) := by
  obtain ⟨c, hc, X₀, _, hbound⟩ :=
    hasShiftedPrimeLargeFactor_iff.mp (bakerHarman_hasShiftedPrimeLargeFactor_of_le le_rfl)
  exact ⟨c, hc, Filter.eventually_atTop.mpr ⟨X₀, hbound⟩⟩

end Nat
