module

public import PaperLib.NumberTheory.Pretentious.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Pretentious.Convergence
import PaperLib.NumberTheory.Pretentious.ZetaBound
import PaperLib.NumberTheory.Sieve.LinearFormSieve
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Hall–Tenenbaum Upper Bounds, Twisted Average Comparisons, and Multiplicative Lipschitz Estimates

Quantitative mean-value comparison theory for pretentious multiplicative functions on
`ArithmeticFunction ℝ` and `ArithmeticFunction ℂ`:

1. **Hall–Tenenbaum nonnegative multiplicative upper bound** (`[Ten, Thm. III.3.5]`):
   `Pretentious.sum_Icc_le_of_isMultiplicative_nonneg` and
   `Pretentious.exists_sum_Icc_le_of_isMultiplicative_nonneg` bound
   $\sum_{1 \le n \le x} h(n)$ by
   $C (x / \log x) \exp(\sum_{p \le x} h(p)/p)$ for nonnegative multiplicative $h$ bounded on prime
   powers.
2. **Twisted average comparison** (`[GSDecay, Lem. 7.1]`):
   `Pretentious.exists_norm_mean_sub_archTwist_mean_le` compares the mean value of a $1$-bounded
   completely multiplicative function $f$ against its Archimedean-twisted average
   $\frac{x^{it}}{1 + it} \frac{1}{x} \sum_{n \le x} f(n) n^{-it}$ uniformly for all
   $t \in \mathbb{R}$ and $x \ge 3$ via Dirichlet convolution $g = 1 * h$ and Euler–Maclaurin
   summation.

## Main declarations

* `Pretentious.distanceSq_archTwist_zero`
* `Pretentious.sum_Icc_le_of_isMultiplicative_nonneg`
* `Pretentious.exists_sum_Icc_le_of_isMultiplicative_nonneg`
* `Pretentious.exists_norm_mean_sub_archTwist_mean_le`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology ComplexConjugate

namespace Pretentious

/-- On primes, `archTwist 0` agrees with the constant function `1`, so `distanceSq` against
`archTwist 0` equals `distanceSq` against `fun _ ↦ 1`. -/
theorem distanceSq_archTwist_zero (f : ℕ → ℂ) (x : ℝ) :
    distanceSq f (archTwist 0) x = distanceSq f (fun _ ↦ 1) x := by
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hne : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
  rw [archTwist_apply_of_ne_zero 0 hne, Complex.ofReal_zero, mul_zero, Complex.cpow_zero]

/-! ### Section 1: Hall–Tenenbaum Nonnegative Multiplicative Upper Bound -/

section HallTenenbaum

private lemma primesInRange_zero_eq_primesLE {x : ℝ} (hx : 0 ≤ x) :
    primesInRange 0 x = Nat.primesLE ⌊x⌋₊ := by
  ext p; rw [mem_primesInRange, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨(Nat.le_floor_iff hx).mpr hpx, hp⟩,
    fun ⟨hpx, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hx).mp hpx⟩⟩

private lemma primesInRange_zero_eq_filter_Icc {x : ℝ} (hx : 0 ≤ x) :
    primesInRange 0 x = (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
  rw [primesInRange_zero_eq_primesLE hx, Nat.primesLE_eq_filter_Icc_one]

private lemma factorization_eq_zero_of_notMem_primeFactors {n p : ℕ} (hnp : p ∉ n.primeFactors) :
    n.factorization p = 0 :=
  Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hnp)

private lemma sum_le_sum_of_injOn {α β : Type*} {s : Finset α} {t : Finset β}
    {f : α → ℝ} {g : β → ℝ} (φ : α → β) (hmaps : ∀ a ∈ s, φ a ∈ t)
    (hinj : Set.InjOn φ s) (hgnn : ∀ b ∈ t, 0 ≤ g b) (hle : ∀ a ∈ s, f a ≤ g (φ a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (φ a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image φ, g b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, g b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun b hb _ ↦ hgnn b hb

private lemma sum_Icc_inv_mul_sub_one_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  by_cases hN : N < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
    have htele : ∀ m : ℕ,
        ∑ n ∈ Finset.Icc 2 (m + 2), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
          1 - 1 / ((m : ℝ) + 2) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ihm =>
        have hI : Finset.Icc 2 (m + 1 + 2) = insert (m + 3) (Finset.Icc 2 (m + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihm]
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
        push_cast
        have hsub : (m : ℝ) + 3 - 1 = (m : ℝ) + 2 := by ring
        have h1 : (m : ℝ) + 1 + 2 = (m : ℝ) + 3 := by ring
        rw [hsub, h1]; field_simp [hm2, hm3]; ring
    rw [htele j]
    have hpos : (0 : ℝ) ≤ 1 / ((j : ℝ) + 2) := by positivity
    linarith

private lemma sum_Icc_geom_prime_pow_le {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases hK : K < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    have hshift : ∑ k ∈ Finset.Icc 2 (m + 2), (1 : ℝ) / (p : ℝ) ^ k =
        (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; refine ⟨j + 2, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
      · intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [one_div_pow, one_div_mul_one_div, ← pow_add, show 2 + (k - 2) = k by omega]
    rw [hshift, geom_sum_eq (by rw [one_div]; exact inv_ne_one.mpr (by linarith))]
    have hnum : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (m + 1) := by positivity
    have h1 : (((1 : ℝ) / (p : ℝ)) ^ (m + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) ≤
        1 / (1 - 1 / (p : ℝ)) := by
      have hden_pos : 0 < 1 - 1 / (p : ℝ) := by
        rw [sub_pos, one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
      rw [show (((1 : ℝ) / (p : ℝ)) ^ (m + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
          (1 - ((1 : ℝ) / (p : ℝ)) ^ (m + 1)) / (1 - 1 / (p : ℝ)) by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    calc (1 / (p : ℝ) ^ 2) *
          ((((1 : ℝ) / (p : ℝ)) ^ (m + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1))
        ≤ (1 / (p : ℝ) ^ 2) * (1 / (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hp_pos.ne', hp1_pos.ne']

private lemma isMultiplicative_apply_eq_prod_primeFactors {h : ArithmeticFunction ℝ}
    (hmult : h.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    h n = ∏ p ∈ n.primeFactors, h (p ^ n.factorization p) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  exact hmult.map_prod (fun p ↦ p ^ n.factorization p) n.primeFactors fun p hp q hq hpq ↦
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

private lemma sum_Icc_div_le_exp_add_sum_primes {h : ArithmeticFunction ℝ}
    (hmult : h.IsMultiplicative) (hnn : ∀ n, 0 ≤ h n)
    {A : ℝ} (hA : 0 ≤ A) (hpow : ∀ p k, p.Prime → 1 ≤ k → h (p ^ k) ≤ A)
    {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n / (n : ℝ) ≤
      Real.exp A * Real.exp (∑ p ∈ primesInRange 0 x, h p / (p : ℝ)) := by
  set N : ℕ := ⌊x⌋₊
  set P : Finset ℕ := primesInRange 0 x
  set K : ℕ := N + 1
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hP_sub : ∀ n ∈ Finset.Icc 1 N, n.primeFactors ⊆ P := fun n hn p hp ↦ by
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le_n : p ≤ n := Nat.le_of_dvd (Finset.mem_Icc.mp hn).1
      (Nat.dvd_of_mem_primeFactors hp)
    exact mem_primesInRange.mpr ⟨hp_pr, Nat.cast_pos.mpr hp_pr.pos,
      (Nat.cast_le.mpr (hp_le_n.trans hn_le)).trans (Nat.floor_le (by linarith))⟩
  have hfac_lt : ∀ n ∈ Finset.Icc 1 N, ∀ p, n.factorization p < K := fun n hn p ↦ by
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    by_cases hp : p.Prime
    · have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
      have h2pow : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
      have hpow_le : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
        Nat.pow_le_pow_left hp.two_le _
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]; omega
  let term : ℕ → ℕ → ℝ := fun p k ↦ h (p ^ k) / (p : ℝ) ^ k
  have hterm_nn : ∀ p k, 0 ≤ term p k := fun p k ↦ div_nonneg (hnn _) (by positivity)
  have hstep1 : ∑ n ∈ Finset.Icc 1 N, h n / (n : ℝ) ≤
      ∏ p ∈ P, ∑ k ∈ Finset.range K, term p k := by
    rw [Finset.prod_sum]
    refine sum_le_sum_of_injOn (fun n p _ ↦ n.factorization p) ?_ ?_ ?_ ?_
    · intro n hn
      exact Finset.mem_pi.mpr fun p _ ↦ Finset.mem_range.mpr (hfac_lt n hn p)
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp hn₁).1; omega
      have h2 : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp hn₂).1; omega
      rw [Nat.prod_primeFactors_pow_factorization h1, Nat.prod_primeFactors_pow_factorization h2]
      have hs1 : ∏ p ∈ P, p ^ n₁.factorization p =
          ∏ p ∈ n₁.primeFactors, p ^ n₁.factorization p :=
        (Finset.prod_subset (hP_sub n₁ hn₁) fun p _ hnp ↦ by
          rw [factorization_eq_zero_of_notMem_primeFactors hnp, pow_zero]).symm
      have hs2 : ∏ p ∈ P, p ^ n₂.factorization p =
          ∏ p ∈ n₂.primeFactors, p ^ n₂.factorization p :=
        (Finset.prod_subset (hP_sub n₂ hn₂) fun p _ hnp ↦ by
          rw [factorization_eq_zero_of_notMem_primeFactors hnp, pow_zero]).symm
      rw [← hs1, ← hs2]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hfp := congrFun (congrFun heq p) hp
      dsimp only at hfp
      rw [hfp]
    · intro f _
      exact Finset.prod_nonneg fun p _ ↦ hterm_nn p.val _
    · intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hnum : h n = ∏ p ∈ P, h (p ^ n.factorization p) := by
        rw [isMultiplicative_apply_eq_prod_primeFactors hmult hn0]
        exact Finset.prod_subset (hP_sub n hn) fun p _ hnp ↦ by
          rw [factorization_eq_zero_of_notMem_primeFactors hnp, pow_zero, hmult.1]
      have hden : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
        have hnat : ∏ p ∈ P, p ^ n.factorization p = n := by
          rw [← Finset.prod_subset (hP_sub n hn) fun p _ hnp ↦ by
            rw [factorization_eq_zero_of_notMem_primeFactors hnp, pow_zero]]
          exact (Nat.prod_primeFactors_pow_factorization hn0).symm
        conv_lhs => rw [← hnat]
        push_cast; rfl
      rw [hnum, hden, ← Finset.prod_div_distrib]
      exact (Finset.prod_attach P (fun p ↦ term p (n.factorization p))).symm.le
  have hfactor : ∀ p ∈ P, ∑ k ∈ Finset.range K, term p k ≤
      Real.exp (h p / (p : ℝ) + A / ((p : ℝ) * ((p : ℝ) - 1))) := fun p hp ↦ by
    have hp_pr : p.Prime := (mem_primesInRange.mp hp).1
    have hsplit : ∑ k ∈ Finset.range K, term p k =
        1 + h p / (p : ℝ) + ∑ k ∈ Finset.Icc 2 (K - 1), term p k := by
      have hrange : Finset.range K = insert 0 (insert 1 (Finset.Icc 2 (K - 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [term, pow_zero, hmult.1, div_one, pow_one]; ring
    have htail : ∑ k ∈ Finset.Icc 2 (K - 1), term p k ≤ A / ((p : ℝ) * ((p : ℝ) - 1)) := by
      calc ∑ k ∈ Finset.Icc 2 (K - 1), term p k
          ≤ ∑ k ∈ Finset.Icc 2 (K - 1), A * (1 / (p : ℝ) ^ k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (hpow p k hp_pr hk1) (by positivity)
        _ = A * ∑ k ∈ Finset.Icc 2 (K - 1), (1 : ℝ) / (p : ℝ) ^ k := (Finset.mul_sum ..).symm
        _ ≤ A * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (sum_Icc_geom_prime_pow_le hp_pr (K - 1)) hA
        _ = A / ((p : ℝ) * ((p : ℝ) - 1)) := mul_one_div A _
    calc ∑ k ∈ Finset.range K, term p k
        ≤ 1 + (h p / (p : ℝ) + A / ((p : ℝ) * ((p : ℝ) - 1))) := by linarith
      _ ≤ Real.exp (h p / (p : ℝ) + A / ((p : ℝ) * ((p : ℝ) - 1))) := by
          linarith [Real.add_one_le_exp (h p / (p : ℝ) + A / ((p : ℝ) * ((p : ℝ) - 1)))]
  have hsum_err : ∑ p ∈ P, A / ((p : ℝ) * ((p : ℝ) - 1)) ≤ A := by
    have hP_sub_Icc : P ⊆ Finset.Icc 2 N := fun p hp ↦ by
      have hmem := mem_primesInRange.mp hp
      exact Finset.mem_Icc.mpr ⟨hmem.1.two_le, (Nat.le_floor_iff (by linarith)).mpr hmem.2.2⟩
    calc ∑ p ∈ P, A / ((p : ℝ) * ((p : ℝ) - 1))
        = A * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ (mul_one_div ..).symm
      _ ≤ A * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hP_sub_Icc ?_) hA
          intro n hn _
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          positivity
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left (sum_Icc_inv_mul_sub_one_le_one N) hA
      _ = A := mul_one A
  calc ∑ n ∈ Finset.Icc 1 N, h n / (n : ℝ)
      ≤ ∏ p ∈ P, ∑ k ∈ Finset.range K, term p k := hstep1
    _ ≤ ∏ p ∈ P, Real.exp (h p / (p : ℝ) + A / ((p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.prod_le_prod₀ (fun p _ ↦ Finset.sum_nonneg fun k _ ↦ hterm_nn p k) hfactor
    _ = Real.exp (∑ p ∈ P, (h p / (p : ℝ) + A / ((p : ℝ) * ((p : ℝ) - 1)))) :=
        (Real.exp_sum P _).symm
    _ = Real.exp (∑ p ∈ P, A / ((p : ℝ) * ((p : ℝ) - 1))) *
          Real.exp (∑ p ∈ P, h p / (p : ℝ)) := by
        rw [Finset.sum_add_distrib, add_comm, Real.exp_add]
    _ ≤ Real.exp A * Real.exp (∑ p ∈ P, h p / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_err) (Real.exp_pos _).le

private lemma sum_primes_log_le_two_mul {y : ℝ} (hy : 0 ≤ y) :
    ∑ p ∈ primesInRange 0 y, Real.log (p : ℝ) ≤ 2 * y := by
  have htheta : Chebyshev.theta y ≤ Real.log 4 * y := Chebyshev.theta_le_log4_mul_x hy
  have hEq : ∑ p ∈ primesInRange 0 y, Real.log (p : ℝ) = Chebyshev.theta y := by
    rw [Chebyshev.theta, primesInRange_zero_eq_filter_Icc hy]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.pos, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.one_le, h2⟩, hp⟩⟩
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  rw [hEq]; exact htheta.trans (mul_le_mul_of_nonneg_right hlog4 hy)

private lemma sum_prime_pow_mul_log_le {y : ℝ} (hy : 1 ≤ y) :
    ∑ p ∈ primesInRange 0 y,
      ∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k ↦ (p : ℝ) ^ k ≤ y), (k : ℝ) * Real.log (p : ℝ) ≤
      24 * y := by
  have hy0 : 0 ≤ y := by linarith
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hsplit : ∀ p ∈ primesInRange 0 y,
      ∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k ↦ (p : ℝ) ^ k ≤ y), (k : ℝ) * Real.log (p : ℝ) ≤
        Real.log (p : ℝ) +
        (if (p : ℝ) ≤ Real.sqrt y then 2 * Real.log (p : ℝ) else 0) +
        (if (p : ℝ) ≤ y ^ (1 / 3 : ℝ) then 2 * (Real.log y) ^ 2 else 0) := fun p hp ↦ by
    have hp_pr : p.Prime := (mem_primesInRange.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    set S := (Finset.Icc 1 ⌊y⌋₊).filter (fun k ↦ (p : ℝ) ^ k ≤ y)
    let S2 : Finset ℕ := if (p : ℝ) ≤ Real.sqrt y then {2} else ∅
    have hdisj12 : Disjoint ({1} : Finset ℕ) S2 := by
      dsimp only [S2]; split_ifs <;> simp
    have hdisj123 : Disjoint ({1} ∪ S2) (S.filter (fun k ↦ 3 ≤ k)) := by
      refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
      have hk3 : 3 ≤ k := (Finset.mem_filter.mp hk2).2
      rcases Finset.mem_union.mp hk1 with hk1 | hk2'
      · have := Finset.mem_singleton.mp hk1; omega
      · dsimp only [S2] at hk2'; split_ifs at hk2'
        · have := Finset.mem_singleton.mp hk2'; omega
        · exact False.elim (Finset.notMem_empty k hk2')
    have hS_sub : S ⊆ ({1} ∪ S2) ∪ S.filter (fun k ↦ 3 ≤ k) := fun k hk ↦ by
      have hk_mem := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
      rcases lt_or_ge k 3 with hk3 | hk3
      · interval_cases k
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 1))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          have hsq : (p : ℝ) ^ 2 ≤ y := hk_mem.2
          dsimp only [S2]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Real.le_sqrt_of_sq_le hsq) h]
          exact Finset.mem_singleton_self 2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hk3⟩)
    have hS2_sum : ∑ k ∈ S2, (k : ℝ) * Real.log (p : ℝ) =
        if (p : ℝ) ≤ Real.sqrt y then 2 * Real.log (p : ℝ) else 0 := by
      dsimp only [S2]; split_ifs <;> simp
    have h1 : ∑ k ∈ S, (k : ℝ) * Real.log (p : ℝ) ≤
        Real.log (p : ℝ) + (if (p : ℝ) ≤ Real.sqrt y then 2 * Real.log (p : ℝ) else 0) +
        ∑ k ∈ S.filter (fun k ↦ 3 ≤ k), (k : ℝ) * Real.log (p : ℝ) := by
      calc ∑ k ∈ S, (k : ℝ) * Real.log (p : ℝ)
          ≤ ∑ k ∈ ({1} ∪ S2) ∪ S.filter (fun k ↦ 3 ≤ k), (k : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦ by positivity
        _ = (∑ k ∈ ({1} : Finset ℕ), (k : ℝ) * Real.log (p : ℝ)) +
            (∑ k ∈ S2, (k : ℝ) * Real.log (p : ℝ)) +
            ∑ k ∈ S.filter (fun k ↦ 3 ≤ k), (k : ℝ) * Real.log (p : ℝ) := by
            rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12]
        _ = Real.log (p : ℝ) + (if (p : ℝ) ≤ Real.sqrt y then 2 * Real.log (p : ℝ) else 0) +
            ∑ k ∈ S.filter (fun k ↦ 3 ≤ k), (k : ℝ) * Real.log (p : ℝ) := by
            rw [Finset.sum_singleton, Nat.cast_one, one_mul, hS2_sum]
    refine h1.trans (add_le_add le_rfl ?_)
    by_cases h3 : (p : ℝ) ≤ y ^ (1 / 3 : ℝ)
    · simp only [h3, ↓reduceIte]
      have hterm : ∀ k ∈ S.filter (fun k ↦ 3 ≤ k), (k : ℝ) * Real.log (p : ℝ) ≤ Real.log y :=
        fun k hk ↦ by
          have hpk : (p : ℝ) ^ k ≤ y := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          have hlog_pow : Real.log ((p : ℝ) ^ k) ≤ Real.log y := Real.log_le_log (by positivity) hpk
          rwa [Real.log_pow] at hlog_pow
      have hcard : ((S.filter (fun k ↦ 3 ≤ k)).card : ℝ) ≤ 2 * Real.log y := by
        have hsub : S.filter (fun k ↦ 3 ≤ k) ⊆ Finset.Icc 1 ⌊2 * Real.log y⌋₊ := fun k hk ↦ by
          have hk_mem := Finset.mem_filter.mp (Finset.mem_filter.mp hk).1
          refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk_mem.1).1, ?_⟩
          refine (Nat.le_floor_iff (by positivity)).mpr ?_
          have h2k : (2 : ℝ) ^ k ≤ y := (pow_le_pow_left₀ zero_le_two hp2 k).trans hk_mem.2
          have hlk : (k : ℝ) * Real.log 2 ≤ Real.log y := by
            simpa [Real.log_pow] using Real.log_le_log (by positivity) h2k
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith
        have hc : (S.filter (fun k ↦ 3 ≤ k)).card ≤ ⌊2 * Real.log y⌋₊ :=
          (Finset.card_le_card hsub).trans (by simp)
        exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
      calc ∑ k ∈ S.filter (fun k ↦ 3 ≤ k), (k : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _k ∈ S.filter (fun k ↦ 3 ≤ k), Real.log y := Finset.sum_le_sum hterm
        _ = ((S.filter (fun k ↦ 3 ≤ k)).card : ℝ) * Real.log y := by simp
        _ ≤ (2 * Real.log y) * Real.log y := mul_le_mul_of_nonneg_right hcard hlog_nn
        _ = 2 * (Real.log y) ^ 2 := by ring
    · simp only [h3, ↓reduceIte]
      have hemp : S.filter (fun k ↦ 3 ≤ k) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ h3 ?_
        have hpk : (p : ℝ) ^ k ≤ y := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        have hk3 : 3 ≤ k := (Finset.mem_filter.mp hk).2
        have hp3 : (p : ℝ) ^ 3 ≤ y := (pow_le_pow_right₀ (by linarith) hk3).trans hpk
        have hr : ((p : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ y ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by simpa using hp3) (by positivity)
        rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
          Real.rpow_one] at hr
      rw [hemp, Finset.sum_empty]
  have hsum1 : ∑ p ∈ primesInRange 0 y, Real.log (p : ℝ) ≤ 2 * y := sum_primes_log_le_two_mul hy0
  have hsum2 : ∑ p ∈ primesInRange 0 y,
      (if (p : ℝ) ≤ Real.sqrt y then 2 * Real.log (p : ℝ) else 0) ≤ 4 * y := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hsub : (primesInRange 0 y).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt y) ⊆
        primesInRange 0 (Real.sqrt y) := fun p hp ↦ by
      have hm := Finset.mem_filter.mp hp
      exact mem_primesInRange.mpr ⟨(mem_primesInRange.mp hm.1).1,
        (mem_primesInRange.mp hm.1).2.1, hm.2⟩
    have hle : ∑ p ∈ (primesInRange 0 y).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt y),
        Real.log (p : ℝ) ≤ 2 * Real.sqrt y :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
        Real.log_nonneg (by exact_mod_cast (mem_primesInRange.mp hp).1.one_le)).trans
        (sum_primes_log_le_two_mul (Real.sqrt_nonneg y))
    have hsqrt_le : Real.sqrt y ≤ y := by
      have : Real.sqrt y ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq hy0] at this
    linarith
  have hsum3 : ∑ p ∈ primesInRange 0 y,
      (if (p : ℝ) ≤ y ^ (1 / 3 : ℝ) then 2 * (Real.log y) ^ 2 else 0) ≤ 18 * y := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (primesInRange 0 y).filter (fun p : ℕ ↦ (p : ℝ) ≤ y ^ (1 / 3 : ℝ)) ⊆
        Finset.Icc 1 ⌊y ^ (1 / 3 : ℝ)⌋₊ := fun p hp ↦ by
      have hm := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(mem_primesInRange.mp hm.1).1.one_le,
        (Nat.le_floor_iff (by positivity)).mpr hm.2⟩
    have hcard : (((primesInRange 0 y).filter (fun p : ℕ ↦ (p : ℝ) ≤ y ^ (1 / 3 : ℝ))).card : ℝ) ≤
        y ^ (1 / 3 : ℝ) :=
      (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans
        (Nat.floor_le (by positivity))
    have hlog_le : Real.log y ≤ 3 * y ^ (1 / 3 : ℝ) := by
      have hpos : 0 < y ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h1 : Real.log (y ^ (1 / 3 : ℝ)) ≤ y ^ (1 / 3 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      rw [Real.log_rpow (by linarith)] at h1; linarith
    have hsq : (Real.log y) ^ 2 ≤ 9 * (y ^ (1 / 3 : ℝ)) ^ 2 := by
      nlinarith [hlog_nn, Real.rpow_nonneg hy0 (1 / 3 : ℝ)]
    have hcube : y ^ (1 / 3 : ℝ) * (y ^ (1 / 3 : ℝ)) ^ 2 = y := by
      rw [sq, ← mul_assoc, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      norm_num
    calc (((primesInRange 0 y).filter (fun p : ℕ ↦ (p : ℝ) ≤ y ^ (1 / 3 : ℝ))).card : ℝ) *
          (2 * (Real.log y) ^ 2)
        ≤ y ^ (1 / 3 : ℝ) * (2 * (9 * (y ^ (1 / 3 : ℝ)) ^ 2)) :=
          mul_le_mul hcard (by linarith) (by positivity) (by positivity)
      _ = 18 * (y ^ (1 / 3 : ℝ) * (y ^ (1 / 3 : ℝ)) ^ 2) := by ring
      _ = 18 * y := by rw [hcube]
  calc ∑ p ∈ primesInRange 0 y,
        ∑ k ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun k ↦ (p : ℝ) ^ k ≤ y), (k : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ primesInRange 0 y, (Real.log (p : ℝ) +
          (if (p : ℝ) ≤ Real.sqrt y then 2 * Real.log (p : ℝ) else 0) +
          (if (p : ℝ) ≤ y ^ (1 / 3 : ℝ) then 2 * (Real.log y) ^ 2 else 0)) :=
        Finset.sum_le_sum hsplit
    _ = (∑ p ∈ primesInRange 0 y, Real.log (p : ℝ)) +
        (∑ p ∈ primesInRange 0 y, if (p : ℝ) ≤ Real.sqrt y then 2 * Real.log (p : ℝ) else 0) +
        (∑ p ∈ primesInRange 0 y,
          if (p : ℝ) ≤ y ^ (1 / 3 : ℝ) then 2 * (Real.log y) ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 2 * y + 4 * y + 18 * y := by linarith
    _ = 24 * y := by ring

private lemma sum_Icc_mul_log_le {h : ArithmeticFunction ℝ}
    (hmult : h.IsMultiplicative) (hnn : ∀ n, 0 ≤ h n)
    {A : ℝ} (hA : 0 ≤ A) (hpow : ∀ p k, p.Prime → 1 ≤ k → h (p ^ k) ≤ A)
    {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n * Real.log (n : ℝ) ≤
      24 * A * x * ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, h m / (m : ℝ) := by
  set N : ℕ := ⌊x⌋₊
  have hlog_eq : ∀ n ∈ Finset.Icc 1 N,
      Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) :=
    fun n hn ↦ by
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
      rw [Nat.cast_prod, Real.log_prod (fun p hp ↦ by
        exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
  let S_triples : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 N).biUnion fun m ↦
      (primesInRange 0 (x / (m : ℝ))).biUnion fun p ↦
        ((Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun k ↦ (p : ℝ) ^ k ≤ x / (m : ℝ))).image
          fun k ↦ (m, p, k)
  let S_pairs : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 N).biUnion fun n ↦ n.primeFactors.image fun p ↦ (n, p)
  have hLHS : ∑ n ∈ Finset.Icc 1 N, h n * Real.log (n : ℝ) =
      ∑ np ∈ S_pairs, h np.1 * ((np.1.factorization np.2 : ℝ) * Real.log (np.2 : ℝ)) := by
    calc ∑ n ∈ Finset.Icc 1 N, h n * Real.log (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.primeFactors,
            h n * ((n.factorization p : ℝ) * Real.log (p : ℝ)) :=
          Finset.sum_congr rfl fun n hn ↦ by rw [hlog_eq n hn, Finset.mul_sum]
      _ = ∑ np ∈ S_pairs, h np.1 * ((np.1.factorization np.2 : ℝ) * Real.log (np.2 : ℝ)) := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_image fun p₁ _ p₂ _ heq ↦ (Prod.mk.inj heq).2]
          · intro n₁ _ n₂ _ hne
            refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
            rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx₂ with ⟨_, _, h2⟩
            exact (Prod.mk.inj h2).1.symm
  have hRHS_eq : ∑ t ∈ S_triples, A * h t.1 * ((t.2.2 : ℝ) * Real.log (t.2.1 : ℝ)) =
      ∑ m ∈ Finset.Icc 1 N, A * h m *
        ∑ p ∈ primesInRange 0 (x / (m : ℝ)),
          ∑ k ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun k ↦ (p : ℝ) ^ k ≤ x / (m : ℝ)),
            (k : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_image fun k₁ _ k₂ _ heq ↦
          (Prod.mk.inj (Prod.mk.inj heq).2).2]
      · intro p₁ _ p₂ _ hne
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
        rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨_, _, h2⟩
        exact (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
      rcases Finset.mem_biUnion.mp ht₁ with ⟨_, _, h1⟩
      rcases Finset.mem_biUnion.mp ht₂ with ⟨_, _, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact (Prod.mk.inj h2').1.symm
  have hinj_le : ∑ np ∈ S_pairs, h np.1 * ((np.1.factorization np.2 : ℝ) * Real.log (np.2 : ℝ)) ≤
      ∑ t ∈ S_triples, A * h t.1 * ((t.2.2 : ℝ) * Real.log (t.2.1 : ℝ)) := by
    let ψ : ℕ × ℕ → ℕ × ℕ × ℕ := fun np ↦
      (np.1 / np.2 ^ np.1.factorization np.2, np.2, np.1.factorization np.2)
    refine sum_le_sum_of_injOn ψ ?_ ?_ ?_ ?_
    · intro np hnp
      rcases Finset.mem_biUnion.mp hnp with ⟨n, hn, hp_img⟩
      rcases Finset.mem_image.mp hp_img with ⟨p, hp, rfl⟩
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hk_pos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      set k := n.factorization p
      set m := n / p ^ k
      have hmul : m * p ^ k = n := Nat.div_mul_cancel (Nat.ordProj_dvd n p)
      have hm_pos : 1 ≤ m := by
        have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · rw [hm0, zero_mul] at hmul; omega
        · exact hm_pos
      have hm_le : m ≤ N := (Nat.div_le_self n _).trans hn_le
      have hmpk_le_x : (m : ℝ) * (p : ℝ) ^ k ≤ x := by
        have : ((m * p ^ k : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (hmul.le.trans hn_le)).trans (Nat.floor_le (by linarith))
        simpa [Nat.cast_mul, Nat.cast_pow] using this
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hpk_le : (p : ℝ) ^ k ≤ x / (m : ℝ) := (le_div_iff₀' hm_rpos).mpr hmpk_le_x
      have hp_le : (p : ℝ) ≤ x / (m : ℝ) := by
        have h1 : (p : ℝ) ≤ (p : ℝ) ^ k := by
          simpa using pow_le_pow_right₀ (by exact_mod_cast hp_pr.one_le : (1 : ℝ) ≤ (p : ℝ)) hk_pos
        exact h1.trans hpk_le
      have hk_le_floor : k ≤ ⌊x / (m : ℝ)⌋₊ := by
        refine (Nat.le_floor_iff (by positivity)).mpr ?_
        have h1 : (k : ℝ) ≤ (p : ℝ) ^ k := by
          have : k < 2 ^ k := Nat.lt_two_pow_self
          have h2 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k :=
            pow_le_pow_left₀ zero_le_two (by exact_mod_cast hp_pr.two_le) k
          exact ((Nat.cast_lt.mpr this).le.trans (by exact_mod_cast h2))
        exact h1.trans hpk_le
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
        Finset.mem_biUnion.mpr ⟨p, mem_primesInRange.mpr ⟨hp_pr, Nat.cast_pos.mpr hp_pr.pos, hp_le⟩,
          Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le_floor⟩, hpk_le⟩, rfl⟩⟩⟩
    · intro np₁ hnp₁ np₂ hnp₂ heq
      rcases Finset.mem_biUnion.mp hnp₁ with ⟨n₁, _, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨p₁, _, rfl⟩
      rcases Finset.mem_biUnion.mp hnp₂ with ⟨n₂, _, h2⟩
      rcases Finset.mem_image.mp h2 with ⟨p₂, _, rfl⟩
      have hm_eq : n₁ / p₁ ^ n₁.factorization p₁ = n₂ / p₂ ^ n₂.factorization p₂ :=
        (Prod.mk.inj heq).1
      have hp_eq : p₁ = p₂ := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hk_eq : n₁.factorization p₁ = n₂.factorization p₂ := (Prod.mk.inj (Prod.mk.inj heq).2).2
      have hn_eq : n₁ = n₂ := by
        calc n₁ = (n₁ / p₁ ^ n₁.factorization p₁) * p₁ ^ n₁.factorization p₁ :=
              (Nat.div_mul_cancel (Nat.ordProj_dvd n₁ p₁)).symm
          _ = (n₂ / p₂ ^ n₂.factorization p₂) * p₂ ^ n₂.factorization p₂ := by
              rw [hm_eq, ← hp_eq, hk_eq, hp_eq]
          _ = n₂ := Nat.div_mul_cancel (Nat.ordProj_dvd n₂ p₂)
      exact Prod.ext hn_eq hp_eq
    · intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨m, _, ht1⟩
      rcases Finset.mem_biUnion.mp ht1 with ⟨p, hp, ht2⟩
      rcases Finset.mem_image.mp ht2 with ⟨k, _, rfl⟩
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (mem_primesInRange.mp hp).1.one_le)
      exact mul_nonneg (mul_nonneg hA (hnn m)) (mul_nonneg (Nat.cast_nonneg k) hlog_nn)
    · intro np hnp
      rcases Finset.mem_biUnion.mp hnp with ⟨n, hn, hp_img⟩
      rcases Finset.mem_image.mp hp_img with ⟨p, hp, rfl⟩
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hk_pos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      set k := n.factorization p
      set m := n / p ^ k
      have hmul : m * p ^ k = n := Nat.div_mul_cancel (Nat.ordProj_dvd n p)
      have hcop : m.Coprime (p ^ k) := (Nat.coprime_ordCompl hp_pr hn0).symm.pow_right k
      have h_eq : h n = h m * h (p ^ k) := by rw [← hmul, hmult.map_mul_of_coprime hcop]
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
      dsimp only [ψ]
      rw [h_eq]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg k) hlog_nn)
      calc h m * h (p ^ k) ≤ h m * A := mul_le_mul_of_nonneg_left (hpow p k hp_pr hk_pos) (hnn m)
        _ = A * h m := mul_comm _ _
  calc ∑ n ∈ Finset.Icc 1 N, h n * Real.log (n : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 N, A * h m *
          ∑ p ∈ primesInRange 0 (x / (m : ℝ)),
            ∑ k ∈ (Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun k ↦ (p : ℝ) ^ k ≤ x / (m : ℝ)),
              (k : ℝ) * Real.log (p : ℝ) := by rw [hLHS, ← hRHS_eq]; exact hinj_le
    _ ≤ ∑ m ∈ Finset.Icc 1 N, A * h m * (24 * (x / (m : ℝ))) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
        have hm_le : (m : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by linarith))
        have hxm : 1 ≤ x / (m : ℝ) := (one_le_div hm_pos).mpr hm_le
        exact mul_le_mul_of_nonneg_left (sum_prime_pow_mul_log_le hxm) (mul_nonneg hA (hnn m))
    _ = 24 * A * x * ∑ m ∈ Finset.Icc 1 N, h m / (m : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Hall–Tenenbaum nonnegative multiplicative upper bound**: for any nonnegative multiplicative
arithmetic function $h : \mathbb{N} \to \mathbb{R}_{\ge 0}$ bounded by $A \ge 0$ on prime powers
$p^k$ ($k \ge 1$) and any real $x \ge 2$,
$$\sum_{1 \le n \le x} h(n) \le (24 A + 1) e^A \frac{x}{\log x}
\exp\left(\sum_{p \le x} \frac{h(p)}{p}\right).$$ -/
theorem sum_Icc_le_of_isMultiplicative_nonneg {h : ArithmeticFunction ℝ}
    (hmult : h.IsMultiplicative) (hnn : ∀ n, 0 ≤ h n)
    {A : ℝ} (hA : 0 ≤ A) (hpow : ∀ p k, p.Prime → 1 ≤ k → h (p ^ k) ≤ A)
    {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n ≤
      (24 * A + 1) * Real.exp A * (x / Real.log x) *
        Real.exp (∑ p ∈ primesInRange 0 x, h p / (p : ℝ)) := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : Real.log x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n * Real.log (n : ℝ)) +
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n * Real.log (x / (n : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    rw [Real.log_div (by linarith) hn_pos.ne']; ring
  have h2 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n * Real.log (x / (n : ℝ)) ≤
      x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n / (n : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hlog_le : Real.log (x / (n : ℝ)) ≤ x / (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < x) hn_pos)]
    calc h n * Real.log (x / (n : ℝ)) ≤ h n * (x / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (hnn n)
      _ = x * (h n / (n : ℝ)) := by ring
  have h3 := sum_Icc_mul_log_le hmult hnn hA hpow (by linarith : 1 ≤ x)
  have h4 := sum_Icc_div_le_exp_add_sum_primes hmult hnn hA hpow (by linarith : 1 ≤ x)
  have hcomb : Real.log x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n ≤
      (24 * A + 1) * x * (Real.exp A * Real.exp (∑ p ∈ primesInRange 0 x, h p / (p : ℝ))) := by
    have hmul : (24 * A + 1) * x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n / (n : ℝ) ≤
        (24 * A + 1) * x * (Real.exp A * Real.exp (∑ p ∈ primesInRange 0 x, h p / (p : ℝ))) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n
      ≤ ((24 * A + 1) * x * (Real.exp A * Real.exp (∑ p ∈ primesInRange 0 x, h p / (p : ℝ)))) /
          Real.log x := (le_div_iff₀' hlogx).mpr hcomb
    _ = (24 * A + 1) * Real.exp A * (x / Real.log x) *
          Real.exp (∑ p ∈ primesInRange 0 x, h p / (p : ℝ)) := by ring

/-- Existential Hall–Tenenbaum upper bound for nonnegative multiplicative functions with
`h (p ^ k) ≤ 2` on prime powers. -/
theorem exists_sum_Icc_le_of_isMultiplicative_nonneg :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ArithmeticFunction ℝ}, h.IsMultiplicative → (∀ n, 0 ≤ h n) →
      (∀ p k, p.Prime → 1 ≤ k → h (p ^ k) ≤ 2) → ∀ {x : ℝ}, 3 ≤ x →
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n ≤
          C * (x / Real.log x) * Real.exp (∑ p ∈ primesInRange 0 x, h p / (p : ℝ)) :=
  ⟨49 * Real.exp 2, by positivity, fun {_h} hmult hnn hpow {_x} hx ↦ by
    simpa [show (24 : ℝ) * 2 + 1 = 49 by norm_num] using
      sum_Icc_le_of_isMultiplicative_nonneg hmult hnn (by norm_num) hpow (by linarith)⟩

end HallTenenbaum

/-! ### Section 2: Twisted Average Comparison (`[GSDecay, Lem. 7.1]`) -/

section TwistedAverage

private lemma hasDerivAt_ofReal_cpow {u : ℝ} (hu : 0 < u) (s : ℂ) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
  have hre : 0 < (u : ℂ).re := by simpa using hu
  have hc : HasDerivAt (fun z : ℂ ↦ z ^ s) (s * (u : ℂ) ^ (s - 1)) (u : ℂ) := by
    simpa [mul_one] using (hasDerivAt_id (u : ℂ)).cpow_const (c := s) (Or.inl hre)
  exact hc.comp_ofReal

private lemma norm_ofReal_cpow_I_mul {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖(u : ℂ) ^ (Complex.I * t)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]; simp

private lemma norm_ofReal_cpow_sub_two {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖(u : ℂ) ^ (Complex.I * t - 2)‖ = (u ^ 2)⁻¹ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  have hre : (Complex.I * (t : ℂ) - 2).re = (-2 : ℝ) := by simp
  rw [hre, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le, Real.rpow_natCast]

private lemma norm_integral_sub_trap_cpow_le (t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ‖(∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
        ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2‖ ≤
      |t| * (1 + |t|) / (2 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcont_u : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (Complex.I * t))
      (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos (by
      rw [Set.uIcc_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)] at hu; exact hu.1)
    exact (hasDerivAt_ofReal_cpow hu_pos _).continuousAt.continuousWithinAt
  have hcont_d : ContinuousOn (fun u : ℝ ↦ (Complex.I * t) * (u : ℂ) ^ (Complex.I * t - 1))
      (Set.uIcc (m : ℝ) ((m : ℝ) + 1)) := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hm_pos (by
      rw [Set.uIcc_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)] at hu; exact hu.1)
    exact (continuousAt_const.mul (hasDerivAt_ofReal_cpow hu_pos _).continuousAt).continuousWithinAt
  have hderiv : ∀ u ∈ Set.uIcc (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt (fun r : ℝ ↦ ((r - (m : ℝ) - 1 / 2 : ℝ) : ℂ) * (r : ℂ) ^ (Complex.I * t))
        ((u : ℂ) ^ (Complex.I * t) +
          ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) * ((Complex.I * t) * (u : ℂ) ^ (Complex.I * t - 1))) u :=
    fun u hu ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le hm_pos (by
        rw [Set.uIcc_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)] at hu; exact hu.1)
      have hr : HasDerivAt (fun r : ℝ ↦ r - (m : ℝ) - 1 / 2) 1 u :=
        ((hasDerivAt_id u).sub_const _).sub_const _
      have hsmul := hr.smul (hasDerivAt_ofReal_cpow hu_pos (Complex.I * t))
      refine hsmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_) |>.congr_deriv ?_
      · simp [Complex.real_smul]
      · simp [Complex.real_smul, add_comm]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (Complex.I * t)) volume (m : ℝ)
      ((m : ℝ) + 1) := hcont_u.intervalIntegrable
  have hint2 : IntervalIntegrable (fun u : ℝ ↦
      ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) * ((Complex.I * t) * (u : ℂ) ^ (Complex.I * t - 1)))
      volume (m : ℝ) ((m : ℝ) + 1) :=
    ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).sub
      continuous_const)).continuousOn.mul hcont_d).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hbdry : (((((m : ℝ) + 1) - (m : ℝ) - 1 / 2 : ℝ) : ℂ) *
        (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) -
      ((((m : ℝ) - (m : ℝ) - 1 / 2 : ℝ) : ℂ) * (((m : ℝ) : ℂ) ^ (Complex.I * t))) =
      ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2 := by
    rw [Complex.ofReal_natCast]; push_cast; ring
  have hzero_int : ∫ u in (m : ℝ)..((m : ℝ) + 1),
      ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) * ((Complex.I * t) * (m : ℂ) ^ (Complex.I * t - 1)) = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have h0 : ∫ u in (m : ℝ)..((m : ℝ) + 1), ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) = 0 := by
      have hd : ∀ u ∈ Set.uIcc (m : ℝ) ((m : ℝ) + 1),
          HasDerivAt (fun r : ℝ ↦ (((r - (m : ℝ) - 1 / 2) ^ 2 / 2 : ℝ) : ℂ))
            ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) u := fun u _ ↦ by
        have hr : HasDerivAt (fun r : ℝ ↦ (r - (m : ℝ) - 1 / 2) ^ 2 / 2)
            (u - (m : ℝ) - 1 / 2) u := by
          have h1 := (((hasDerivAt_id u).sub_const (m : ℝ)).sub_const (1 / 2 : ℝ)).pow 2
          have h2 := h1.div_const 2
          refine h2.congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
        exact hr.ofReal_comp
      have hi : IntervalIntegrable (fun u : ℝ ↦ ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ)) volume (m : ℝ)
          ((m : ℝ) + 1) :=
        (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).sub
          continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      norm_num
    rw [h0, zero_mul]
  have heq : (∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
      ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2 =
      -∫ u in (m : ℝ)..((m : ℝ) + 1), ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) *
        ((Complex.I * t) * ((u : ℂ) ^ (Complex.I * t - 1) - (m : ℂ) ^ (Complex.I * t - 1))) := by
    have hint3 : IntervalIntegrable (fun u : ℝ ↦
        ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) * ((Complex.I * t) * (m : ℂ) ^ (Complex.I * t - 1)))
        volume (m : ℝ) ((m : ℝ) + 1) :=
      ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).sub
        continuous_const)).mul continuous_const).intervalIntegrable _ _
    have hsub := intervalIntegral.integral_sub hint2 hint3
    rw [hzero_int, sub_zero] at hsub
    have hfn : (fun u : ℝ ↦ ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) *
        ((Complex.I * t) * (u : ℂ) ^ (Complex.I * t - 1)) -
        ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) * ((Complex.I * t) * (m : ℂ) ^ (Complex.I * t - 1))) =
        fun u : ℝ ↦ ((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) *
          ((Complex.I * t) * ((u : ℂ) ^ (Complex.I * t - 1) - (m : ℂ) ^ (Complex.I * t - 1))) := by
      ext u; ring
    rw [hfn] at hsub
    rw [hbdry] at hftc
    linear_combination hftc + hsub
  rw [heq, norm_neg]
  have hbound : ∀ u ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1),
      ‖((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) *
        ((Complex.I * t) * ((u : ℂ) ^ (Complex.I * t - 1) - (m : ℂ) ^ (Complex.I * t - 1)))‖ ≤
        |t| * (1 + |t|) / (2 * (m : ℝ) ^ 2) := fun u hu ↦ by
    have hlin_bd : ‖((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmvt : ‖(u : ℂ) ^ (Complex.I * t - 1) - (m : ℂ) ^ (Complex.I * t - 1)‖ ≤
        (1 + |t|) / (m : ℝ) ^ 2 := by
      have hdiff : ∀ r ∈ Set.Icc (m : ℝ) u,
          HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (Complex.I * t - 1))
            ((Complex.I * t - 1) * (r : ℂ) ^ (Complex.I * t - 2)) r := fun r hr ↦ by
        have hr_pos : 0 < r := lt_of_lt_of_le hm_pos hr.1
        refine (hasDerivAt_ofReal_cpow hr_pos (Complex.I * t - 1)).congr_deriv ?_
        rw [show Complex.I * (t : ℂ) - 1 - 1 = Complex.I * (t : ℂ) - 2 by ring]
      have hd_bd : ∀ r ∈ Set.Icc (m : ℝ) u,
          ‖(Complex.I * t - 1) * (r : ℂ) ^ (Complex.I * t - 2)‖ ≤ (1 + |t|) / (m : ℝ) ^ 2 :=
        fun r hr ↦ by
          have hr_pos : 0 < r := lt_of_lt_of_le hm_pos hr.1
          rw [norm_mul, norm_ofReal_cpow_sub_two hr_pos t]
          have h1 : ‖Complex.I * (t : ℂ) - 1‖ ≤ 1 + |t| := by
            calc ‖Complex.I * (t : ℂ) - 1‖ ≤ ‖Complex.I * (t : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = |t| + 1 := by simp [Complex.norm_real, Real.norm_eq_abs]
              _ = 1 + |t| := add_comm _ _
          have h2 : (r ^ 2)⁻¹ ≤ ((m : ℝ) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ hm_pos.le hr.1 2)
          calc ‖Complex.I * (t : ℂ) - 1‖ * (r ^ 2)⁻¹ ≤ (1 + |t|) * ((m : ℝ) ^ 2)⁻¹ :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (1 + |t|) / (m : ℝ) ^ 2 := (div_eq_mul_inv ..).symm
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ (hdiff r hr).hasDerivWithinAt) hd_bd (convex_Icc (m : ℝ) u)
        (Set.left_mem_Icc.mpr hu.1.le) (Set.right_mem_Icc.mpr hu.1.le)
      rw [Complex.ofReal_natCast] at hmv
      have hdist : ‖u - (m : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
      calc ‖(u : ℂ) ^ (Complex.I * t - 1) - (m : ℂ) ^ (Complex.I * t - 1)‖
          ≤ (1 + |t|) / (m : ℝ) ^ 2 * ‖u - (m : ℝ)‖ := hmv
        _ ≤ (1 + |t|) / (m : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = (1 + |t|) / (m : ℝ) ^ 2 := mul_one _
    have hit : ‖Complex.I * (t : ℂ)‖ = |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
    calc ‖((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ) *
          ((Complex.I * t) * ((u : ℂ) ^ (Complex.I * t - 1) - (m : ℂ) ^ (Complex.I * t - 1)))‖
        = ‖((u - (m : ℝ) - 1 / 2 : ℝ) : ℂ)‖ *
          (‖Complex.I * (t : ℂ)‖ *
            ‖(u : ℂ) ^ (Complex.I * t - 1) - (m : ℂ) ^ (Complex.I * t - 1)‖) := by
          rw [norm_mul, norm_mul]
      _ ≤ (1 / 2) * (|t| * ((1 + |t|) / (m : ℝ) ^ 2)) := by
          rw [hit]
          exact mul_le_mul hlin_bd (mul_le_mul_of_nonneg_left hmvt (abs_nonneg t))
            (by positivity) (by positivity)
      _ = |t| * (1 + |t|) / (2 * (m : ℝ) ^ 2) := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (m : ℝ)) (b := (m : ℝ) + 1)
    (C := |t| * (1 + |t|) / (2 * (m : ℝ) ^ 2)) (fun u hu ↦ by
      rw [Set.uIoc_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)] at hu; exact hbound u hu)
  simpa [show ((m : ℝ) + 1) - (m : ℝ) = 1 by ring] using hle

private lemma norm_sum_archTwist_sub_cpow_div_le (t : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    ‖(∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (m : ℂ) ^ (Complex.I * t)) -
        (y : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t)‖ ≤ 6 * (1 + |t|) := by
  set N : ℕ := ⌊y⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have h1it_ne : (1 : ℂ) + Complex.I * t ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have h1it_ge : (1 : ℝ) ≤ ‖(1 : ℂ) + Complex.I * t‖ := by
    have hre : ((1 : ℂ) + Complex.I * t).re = 1 := by simp
    calc (1 : ℝ) = |((1 : ℂ) + Complex.I * t).re| := by rw [hre, abs_one]
      _ ≤ ‖(1 : ℂ) + Complex.I * t‖ := Complex.abs_re_le_norm _
  have hint_eq : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      ∫ u in a..b, (u : ℂ) ^ (Complex.I * t) =
        ((b : ℂ) ^ (1 + Complex.I * t) - (a : ℂ) ^ (1 + Complex.I * t)) / (1 + Complex.I * t) := by
    intro a b ha hab
    have hd : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t))
          ((u : ℂ) ^ (Complex.I * t)) u := fun u hu ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) ((Set.uIcc_of_le hab ▸ hu).1)
      have h1 := (hasDerivAt_ofReal_cpow hu_pos (1 + Complex.I * t)).div_const (1 + Complex.I * t)
      refine h1.congr_deriv ?_
      rw [mul_div_cancel_left₀ _ h1it_ne, add_sub_cancel_left]
    have hi : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (Complex.I * t)) volume a b :=
      ContinuousOn.intervalIntegrable fun u hu ↦ by
        have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) ((Set.uIcc_of_le hab ▸ hu).1)
        exact (hasDerivAt_ofReal_cpow hu_pos _).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, sub_div]
  have hN_le_y : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hfrac : ‖(y : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t) -
      (N : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t)‖ ≤ 1 := by
    rw [← sub_div, ← Complex.ofReal_natCast, ← hint_eq (N : ℝ) y hN_pos hN_le_y]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (N : ℝ)) (b := y)
      (C := 1) fun u hu ↦ by
        have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) ((Set.uIoc_of_le hN_le_y ▸ hu).1.le)
        rw [norm_ofReal_cpow_I_mul hu_pos t]
    have hyN : |y - (N : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; linarith [Nat.lt_floor_add_one y]
    simpa [one_mul] using hbd.trans (by simpa [one_mul] using hyN)
  have hsum_int_all : ∀ k : ℕ, ∫ u in (1 : ℝ)..((k + 1 : ℕ) : ℝ), (u : ℂ) ^ (Complex.I * t) =
      ∑ m ∈ Finset.Icc 1 k, ∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih]
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (Complex.I * t)) volume (1 : ℝ)
          ((k + 1 : ℕ) : ℝ) := ContinuousOn.intervalIntegrable fun u hu ↦ by
        have h1le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one ((Set.uIcc_of_le h1le ▸ hu).1)
        exact (hasDerivAt_ofReal_cpow hu_pos _).continuousAt.continuousWithinAt
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (Complex.I * t)) volume
          ((k + 1 : ℕ) : ℝ) (((k + 1 : ℕ) : ℝ) + 1) := ContinuousOn.intervalIntegrable fun u hu ↦ by
        have hu_pos : 0 < u := lt_of_lt_of_le (by positivity)
          ((Set.uIcc_of_le (by linarith : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1) ▸ hu).1)
        exact (hasDerivAt_ofReal_cpow hu_pos _).continuousAt.continuousWithinAt
      have heq_cast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [heq_cast, add_comm (∫ u in ((k + 1 : ℕ) : ℝ)..(((k + 1 : ℕ) : ℝ) + 1), _)]
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hsum_int : ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (Complex.I * t) =
      ∑ m ∈ Finset.Icc 1 (N - 1), ∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t) := by
    have hNk : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hNk]
    exact hsum_int_all (N - 1)
  have htrap_all : ∀ k : ℕ, (∑ m ∈ Finset.Icc 1 (k + 1), (m : ℂ) ^ (Complex.I * t)) -
      (∑ m ∈ Finset.Icc 1 k,
        ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2) =
      ((1 : ℂ) + ((k + 1 : ℕ) : ℂ) ^ (Complex.I * t)) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hI1 : Finset.Icc 1 (k + 1 + 1) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI1, Finset.sum_insert (by simp)]
      conv_lhs =>
        arg 2
        rw [hI2, Finset.sum_insert (by simp)]
      have hcast : (((((k + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ)) = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
      have hcast2 : ((k + 1 + 1 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, hcast2]
      linear_combination ih
  have htrap : (∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (Complex.I * t)) -
      (∑ m ∈ Finset.Icc 1 (N - 1),
        ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2) =
      ((1 : ℂ) + (N : ℂ) ^ (Complex.I * t)) / 2 := by
    have hNk : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hNk]
    conv_rhs => rw [hNk]
    exact htrap_all (N - 1)
  set M : ℕ := ⌊|t|⌋₊ + 1
  have hM_gt : |t| < (M : ℝ) := by
    have := Nat.lt_floor_add_one |t|; push_cast [M]; linarith
  have hM1 : 1 ≤ M := by omega
  have htrap_err : ‖∑ m ∈ Finset.Icc 1 (N - 1),
      ((∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
        ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2)‖ ≤
      3 * (1 + |t|) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1)) (· ≤ M)]
    have hsmall : ∑ m ∈ (Finset.Icc 1 (N - 1)).filter (· ≤ M),
        ‖(∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
          ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2‖ ≤
        2 * (M : ℝ) := by
      have hterm : ∀ m ∈ (Finset.Icc 1 (N - 1)).filter (· ≤ M),
          ‖(∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
            ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2‖ ≤ 2 :=
        fun m hm ↦ by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hi : ‖∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)‖ ≤ 1 := by
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (m : ℝ))
              (b := (m : ℝ) + 1) (C := 1) fun u hu ↦ by
                have hu_pos : 0 < u := lt_of_lt_of_le hm_pos
                  ((Set.uIoc_of_le (by linarith : (m : ℝ) ≤ (m : ℝ) + 1) ▸ hu).1.le)
                rw [norm_ofReal_cpow_I_mul hu_pos t]
            simpa [show ((m : ℝ) + 1) - (m : ℝ) = 1 by ring] using hbd
          have ht : ‖((m : ℂ) ^ (Complex.I * t) +
              (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2‖ ≤ 1 := by
            rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
            have h1 := norm_ofReal_cpow_I_mul hm_pos t
            have h2 := norm_ofReal_cpow_I_mul (by linarith : (0 : ℝ) < (m : ℝ) + 1) t
            have htr : ‖(m : ℂ) ^ (Complex.I * t) +
                (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)‖ ≤ 2 := by
              calc _ ≤ ‖(m : ℂ) ^ (Complex.I * t)‖ +
                    ‖(((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)‖ := norm_add_le _ _
                _ = 1 + 1 := by rw [Complex.ofReal_natCast] at h1; rw [h1, h2]
                _ = 2 := by norm_num
            linarith
          exact (norm_sub_le _ _).trans (by linarith)
      have hcard : (((Finset.Icc 1 (N - 1)).filter (· ≤ M)).card : ℝ) ≤ (M : ℝ) := by
        have hsub : (Finset.Icc 1 (N - 1)).filter (· ≤ M) ⊆ Finset.Icc 1 M := fun m hm ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
            (Finset.mem_filter.mp hm).2⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      calc _ ≤ ∑ _m ∈ (Finset.Icc 1 (N - 1)).filter (· ≤ M), (2 : ℝ) := Finset.sum_le_sum hterm
        _ = (((Finset.Icc 1 (N - 1)).filter (· ≤ M)).card : ℝ) * 2 := by simp
        _ ≤ (M : ℝ) * 2 := mul_le_mul_of_nonneg_right hcard (by norm_num)
        _ = 2 * (M : ℝ) := mul_comm _ _
    have hlarge : ∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m ↦ ¬ m ≤ M),
        ‖(∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
          ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2‖ ≤
        (1 + |t|) / 2 := by
      have hsub : (Finset.Icc 1 (N - 1)).filter (fun m ↦ ¬ m ≤ M) ⊆ Finset.Icc (M + 1) (N - 1) :=
        fun m hm ↦ by
          have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
          have h2 := (Finset.mem_filter.mp hm).2
          exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
      have htele : ∑ m ∈ Finset.Icc (M + 1) (N - 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
          1 / (M : ℝ) := by
        by_cases hMN : N - 1 < M + 1
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
        · obtain ⟨j, hj⟩ : ∃ j, N - 1 = M + 1 + j := ⟨N - 1 - (M + 1), by omega⟩
          rw [hj]
          have hsum_eq : ∀ r : ℕ,
              ∑ m ∈ Finset.Icc (M + 1) (M + 1 + r), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
                1 / (M : ℝ) - 1 / ((M : ℝ) + 1 + (r : ℝ)) := by
            intro r
            induction r with
            | zero =>
              simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero]
              have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
              have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
              push_cast
              have hsub1 : (M : ℝ) + 1 - 1 = (M : ℝ) := by ring
              rw [hsub1]; field_simp [hMpos.ne', hM1pos.ne']; ring
            | succ r ihr =>
              have hI : Finset.Icc (M + 1) (M + 1 + (r + 1)) =
                  insert (M + 1 + r + 1) (Finset.Icc (M + 1) (M + 1 + r)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp), ihr]
              have ha : (0 : ℝ) < (M : ℝ) + 1 + (r : ℝ) := by positivity
              have hb : (0 : ℝ) < (M : ℝ) + 1 + (r : ℝ) + 1 := by linarith
              push_cast
              have hsub1 : (M : ℝ) + 1 + (r : ℝ) + 1 - 1 = (M : ℝ) + 1 + (r : ℝ) := by ring
              have hc2 : (M : ℝ) + 1 + ((r : ℝ) + 1) = (M : ℝ) + 1 + (r : ℝ) + 1 := by ring
              rw [hsub1, hc2]; field_simp [ha.ne', hb.ne']; ring
          rw [hsum_eq j]
          have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1 + (j : ℝ)) := by positivity
          linarith
      have hterm_bd : ∀ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m ↦ ¬ m ≤ M),
          ‖(∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
            ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2‖ ≤
          (|t| * (1 + |t|) / 2) * (1 / ((m : ℝ) * ((m : ℝ) - 1))) := fun m hm ↦ by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hm2 : 2 ≤ m := by have := (Finset.mem_filter.mp hm).2; omega
        have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hsq : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2 := by nlinarith
        have h1 := norm_integral_sub_trap_cpow_le t hm1
        refine h1.trans ?_
        rw [show |t| * (1 + |t|) / (2 * (m : ℝ) ^ 2) =
            (|t| * (1 + |t|) / 2) * (1 / (m : ℝ) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by nlinarith) hsq) (by positivity)
      calc ∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m ↦ ¬ m ≤ M),
            ‖(∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
              ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2‖
          ≤ ∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m ↦ ¬ m ≤ M),
              (|t| * (1 + |t|) / 2) * (1 / ((m : ℝ) * ((m : ℝ) - 1))) :=
            Finset.sum_le_sum hterm_bd
        _ ≤ ∑ m ∈ Finset.Icc (M + 1) (N - 1),
              (|t| * (1 + |t|) / 2) * (1 / ((m : ℝ) * ((m : ℝ) - 1))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ by
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
                have h1 := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : 2 ≤ m)
              have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
              positivity
        _ = (|t| * (1 + |t|) / 2) *
            ∑ m ∈ Finset.Icc (M + 1) (N - 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
          (Finset.mul_sum ..).symm
        _ ≤ (|t| * (1 + |t|) / 2) * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
        _ = (|t| / (M : ℝ)) * ((1 + |t|) / 2) := by ring
        _ ≤ 1 * ((1 + |t|) / 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one (Nat.cast_pos.mpr hM1)).mpr hM_gt.le)
            (by positivity)
        _ = (1 + |t|) / 2 := one_mul _
    have hM_le : (M : ℝ) ≤ |t| + 1 := by
      have := Nat.floor_le (abs_nonneg t); push_cast [M]; linarith
    linarith
  have hmain_eq : (∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (Complex.I * t)) -
      (y : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t) =
      ((1 : ℂ) + (N : ℂ) ^ (Complex.I * t)) / 2 -
      (1 : ℂ) / (1 + Complex.I * t) -
      (∑ m ∈ Finset.Icc 1 (N - 1),
        ((∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
          ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2)) -
      ((y : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t) -
        (N : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t)) := by
    rw [Finset.sum_sub_distrib, ← hsum_int, hint_eq 1 (N : ℝ) le_rfl hN_pos,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.one_cpow, sub_div]
    linear_combination htrap
  have hbd1 : ‖((1 : ℂ) + (N : ℂ) ^ (Complex.I * t)) / 2‖ ≤ 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hNnorm := norm_ofReal_cpow_I_mul (by linarith : (0 : ℝ) < (N : ℝ)) t
    rw [Complex.ofReal_natCast] at hNnorm
    have := (norm_add_le (1 : ℂ) ((N : ℂ) ^ (Complex.I * t))).trans (by rw [norm_one, hNnorm])
    linarith
  have hbd2 : ‖(1 : ℂ) / (1 + Complex.I * t)‖ ≤ 1 := by
    rw [norm_div, norm_one]; exact div_le_one_of_le₀ h1it_ge (by positivity)
  rw [hmain_eq]
  have htri : ‖((1 : ℂ) + (N : ℂ) ^ (Complex.I * t)) / 2 - (1 : ℂ) / (1 + Complex.I * t) -
      (∑ m ∈ Finset.Icc 1 (N - 1),
        ((∫ u in (m : ℝ)..((m : ℝ) + 1), (u : ℂ) ^ (Complex.I * t)) -
          ((m : ℂ) ^ (Complex.I * t) + (((m : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * t)) / 2)) -
      ((y : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t) -
        (N : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t))‖ ≤
      1 + 1 + 3 * (1 + |t|) + 1 := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hfrac)
    refine (norm_sub_le _ _).trans (add_le_add ?_ htrap_err)
    exact (norm_sub_le _ _).trans (add_le_add hbd1 hbd2)
  linarith [abs_nonneg t]

private lemma moebius_conv_prime_pow {g : ArithmeticFunction ℂ}
    (hg : g.IsCompletelyMultiplicative) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (g * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) (p ^ k) =
      g p ^ (k - 1) * (g p - 1) := by
  rw [ArithmeticFunction.mul_apply]
  simp only [ArithmeticFunction.intCoe_apply]
  have hconv : ∑ x ∈ (p ^ k).divisorsAntidiagonal, g x.1 * (ArithmeticFunction.moebius x.2 : ℂ) =
      ∑ x ∈ (p ^ k).divisors, g (p ^ k / x) * (ArithmeticFunction.moebius x : ℂ) := by
    simpa [Int.cast_id] using
      Nat.sum_divisorsAntidiagonal' (f := fun a b ↦ g a * (ArithmeticFunction.moebius b : ℂ))
  rw [hconv, Nat.divisors_prime_pow hp, Finset.sum_map]
  dsimp only [Function.Embedding.coeFn_mk]
  have hsplit : Finset.range (k + 1) =
      insert 0 (insert 1 ((Finset.range (k + 1)).filter (2 ≤ ·))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hzero : ∑ j ∈ (Finset.range (k + 1)).filter (2 ≤ ·),
      g (p ^ k / p ^ j) * (ArithmeticFunction.moebius (p ^ j) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    have hnsq : ¬ Squarefree (p ^ j) := by
      intro hsq
      have h2 : p * p ∣ p ^ j := by rw [← sq]; exact pow_dvd_pow p hj2
      exact hp.not_isUnit (hsq p h2)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, mul_zero]
  rw [hzero, add_zero]
  simp only [pow_zero, Nat.div_one, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, mul_one, pow_one, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg,
    mul_neg]
  have hdiv : p ^ k / p = p ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos, Nat.add_sub_cancel]
  rw [hdiv, hg.map_pow p k, hg.map_pow p (k - 1)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; ring

private lemma sum_Icc_dirichlet_conv {h a : ArithmeticFunction ℂ} {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (h * a) n =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, h d * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, a m := by
  set N : ℕ := ⌊x⌋₊
  have hL : ∑ n ∈ Finset.Icc 1 N, (h * a) n =
      ∑ n ∈ Finset.Icc 1 N, ∑ dm ∈ n.divisorsAntidiagonal, h dm.1 * a dm.2 :=
    Finset.sum_congr rfl fun n _ ↦ ArithmeticFunction.mul_apply
  rw [hL, ← Finset.sum_biUnion (fun n₁ _ n₂ _ hne ↦ Finset.disjoint_left.mpr fun dm h1 h2 ↦
    hne ((Nat.mem_divisorsAntidiagonal.mp h1).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp h2).1))]
  have hR : ∑ d ∈ Finset.Icc 1 N, h d * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, a m =
      ∑ dm ∈ (Finset.Icc 1 N).biUnion (fun d ↦
        (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).image fun m ↦ (d, m)),
        h dm.1 * a dm.2 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_image fun m₁ _ m₂ _ heq ↦ (Prod.mk.inj heq).2]
    · intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.mpr fun dm h1 h2 ↦ hne ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact (Prod.mk.inj h2').1.symm
  rw [hR]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨d, m⟩
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal, Finset.mem_image]
  constructor
  · rintro ⟨n, ⟨hn1, hnN⟩, hdm, hn0⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ hn0 (by rw [← hdm, h0, zero_mul])
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ hn0 (by rw [← hdm, h0, mul_zero])
    have hd_le : d ≤ N := (Nat.le_mul_of_pos_right d hm_pos).trans (hdm.le.trans hnN)
    have hdm_x : (d : ℝ) * (m : ℝ) ≤ x := by
      have : ((d * m : ℕ) : ℝ) ≤ x :=
        (Nat.cast_le.mpr (hdm.le.trans hnN)).trans (Nat.floor_le hx)
      simpa [Nat.cast_mul] using this
    have hm_floor : m ≤ ⌊x / (d : ℝ)⌋₊ :=
      (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀' (Nat.cast_pos.mpr hd_pos)).mpr hdm_x)
    exact ⟨d, ⟨hd_pos, hd_le⟩, m, ⟨hm_pos, hm_floor⟩, rfl⟩
  · rintro ⟨d', ⟨hd1, _⟩, m', ⟨hm1, hm_fl⟩, hpair⟩
    have hd_eq : d' = d := (Prod.mk.inj hpair).1
    have hm_eq : m' = m := (Prod.mk.inj hpair).2
    subst hd_eq; subst hm_eq
    have hdm_x : d' * m' ≤ N := by
      refine (Nat.le_floor_iff hx).mpr ?_
      have h1 : (m' : ℝ) ≤ x / (d' : ℝ) := (Nat.le_floor_iff (by positivity)).mp hm_fl
      have h2 := (le_div_iff₀' (Nat.cast_pos.mpr hd1)).mp h1
      simpa [Nat.cast_mul] using h2
    exact ⟨d' * m', ⟨Nat.mul_pos hd1 hm1, hdm_x⟩, rfl, (Nat.mul_pos hd1 hm1).ne'⟩

/-- **Twisted average comparison**: there exists an absolute constant `C > 0` such that for every
`1`-bounded completely multiplicative `f : ArithmeticFunction ℂ`, every real `x ≥ 3`, and every
`t : ℝ`,
$$\left\|\frac{1}{x} \sum_{1 \le n \le x} f(n) - \frac{x^{it}}{1 + it} \cdot
\frac{1}{x} \sum_{1 \le n \le x} f(n) n^{-it}\right\| \le
C (1 + |t|) \frac{\exp\bigl(\mathbb{D}(f, n^{it}; x) \sqrt{2 \log\log x + 10}\bigr)}{\log x}.$$ -/
theorem exists_norm_mean_sub_archTwist_mean_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x : ℝ} (t : ℝ), 3 ≤ x →
        ‖(1 / (x : ℂ)) * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
          ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
            ((1 / (x : ℂ)) *
              (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * t))))‖ ≤
          C * (1 + |t|) *
            Real.exp (distance f (archTwist t) x * Real.sqrt (2 * Real.log (Real.log x) + 10)) /
            Real.log x := by
  refine ⟨7 * (49 * Real.exp 2) * Real.exp 36, by positivity, fun {f} hf_cm hf_bd {x} t hx ↦ ?_⟩
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hloglog_nn : 0 ≤ Real.log (Real.log x) :=
    Real.log_nonneg (by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (h1.trans hx)))
  let g : ArithmeticFunction ℂ := f.pmul (archTwist (-t))
  have hg_cm : g.IsCompletelyMultiplicative :=
    hf_cm.pmul (isCompletelyMultiplicative_archTwist (-t))
  have hg_bd : ∀ n, ‖g n‖ ≤ 1 := fun n ↦ by
    dsimp only [g, ArithmeticFunction.pmul_apply]
    exact (norm_mul _ _).le.trans ((mul_le_mul (hf_bd n) (norm_archTwist_le_one (-t) n)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  let h : ArithmeticFunction ℂ := g * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)
  have hmu_mult : (ArithmeticFunction.moebius : ArithmeticFunction ℂ).IsMultiplicative :=
    ⟨by simp, fun {m n} hcop ↦ by
      simp [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]⟩
  have hh_mult : h.IsMultiplicative := hg_cm.isMultiplicative.mul hmu_mult
  have hg_eq : g = h * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    dsimp only [h]
    rw [mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  have hf_eq : f = (h.pmul (archTwist t)) * archTwist t := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    · have hgt : g n * archTwist t n = f n := by
        dsimp only [g, ArithmeticFunction.pmul_apply]
        rw [mul_assoc, ← archTwist_add, neg_add_cancel, archTwist_apply_of_ne_zero 0 hn,
          Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one]
      rw [← hgt, hg_eq, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun dm hdm ↦ ?_
      have hdm_eq : dm.1 * dm.2 = n := (Nat.mem_divisorsAntidiagonal.mp hdm).1
      have hdm2 : dm.2 ≠ 0 := fun h0 ↦ hn (by rw [← hdm_eq, h0, mul_zero])
      rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne hdm2, Nat.cast_one, mul_one, ← hdm_eq,
        (isCompletelyMultiplicative_archTwist t).map_mul]
      ring
  have hsum_f : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, h d * (d : ℂ) ^ (Complex.I * t) *
        ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (m : ℂ) ^ (Complex.I * t) := by
    conv_lhs => rw [hf_eq]
    rw [sum_Icc_dirichlet_conv hx_pos.le]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    rw [ArithmeticFunction.pmul_apply, archTwist_apply_of_ne_zero t hd0]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    exact archTwist_apply_of_ne_zero t hm0
  have hsum_g : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * t)) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, h d * (⌊x / (d : ℝ)⌋₊ : ℂ) := by
    have hcongr : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * t)) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        dsimp only [g, ArithmeticFunction.pmul_apply]
        rw [archTwist_apply_of_ne_zero (-t) hn0, Complex.ofReal_neg, mul_neg]
    rw [hcongr, hg_eq, sum_Icc_dirichlet_conv hx_pos.le]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    have : ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (ArithmeticFunction.zeta : ArithmeticFunction ℂ) m =
        ∑ _m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (1 : ℂ) :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hm0, Nat.cast_one]
    rw [this, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hdiff_bound : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
      ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * t)))‖ ≤
      7 * (1 + |t|) * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ‖h d‖ := by
    rw [hsum_f, hsum_g, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hxd_ge1 : 1 ≤ x / (d : ℝ) :=
      (one_le_div hd_rpos).mpr
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le hx_pos.le))
    have hcpow_id : (d : ℂ) ^ (Complex.I * t) *
        (((x / (d : ℝ) : ℝ) : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t)) =
        ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) * ((x / (d : ℝ) : ℝ) : ℂ) := by
      have h1 : (((x / (d : ℝ) : ℝ) : ℂ) ^ (1 + Complex.I * t)) =
          ((x / (d : ℝ) : ℝ) : ℂ) * (((x / (d : ℝ) : ℝ) : ℂ) ^ (Complex.I * t)) := by
        rw [Complex.cpow_add _ _ (by exact_mod_cast (div_pos hx_pos hd_rpos).ne'), Complex.cpow_one]
      have h2 : (d : ℂ) ^ (Complex.I * t) * (((x / (d : ℝ) : ℝ) : ℂ) ^ (Complex.I * t)) =
          (x : ℂ) ^ (Complex.I * t) := by
        rw [← Complex.ofReal_natCast,
          ← Complex.ofReal_mul_cpow hd_rpos.le,
          ← Complex.ofReal_mul, mul_div_cancel₀ x hd_rpos.ne']
      rw [h1]
      linear_combination ((x / (d : ℝ) : ℝ) : ℂ) / (1 + Complex.I * t) * h2
    have hterm_eq : h d * (d : ℂ) ^ (Complex.I * t) *
        (∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (m : ℂ) ^ (Complex.I * t)) -
        (x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t) * (h d * (⌊x / (d : ℝ)⌋₊ : ℂ)) =
        h d * ((d : ℂ) ^ (Complex.I * t) *
          ((∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (m : ℂ) ^ (Complex.I * t)) -
            ((x / (d : ℝ) : ℝ) : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t)) +
          ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
            (((x / (d : ℝ) - (⌊x / (d : ℝ)⌋₊ : ℝ) : ℝ) : ℂ))) := by
      rw [Complex.ofReal_sub, Complex.ofReal_natCast]
      linear_combination h d * hcpow_id
    rw [hterm_eq, norm_mul]
    have h1 : ‖(d : ℂ) ^ (Complex.I * t) *
        ((∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (m : ℂ) ^ (Complex.I * t)) -
          ((x / (d : ℝ) : ℝ) : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t))‖ ≤
        6 * (1 + |t|) := by
      rw [norm_mul, ← Complex.ofReal_natCast, norm_ofReal_cpow_I_mul hd_rpos t, one_mul]
      exact norm_sum_archTwist_sub_cpow_div_le t hxd_ge1
    have h2 : ‖((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
        (((x / (d : ℝ) - (⌊x / (d : ℝ)⌋₊ : ℝ) : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, norm_div, norm_ofReal_cpow_I_mul hx_pos t, Complex.norm_real, Real.norm_eq_abs]
      have hden : (1 : ℝ) ≤ ‖(1 : ℂ) + Complex.I * t‖ := by
        have hre : ((1 : ℂ) + Complex.I * t).re = 1 := by simp
        calc (1 : ℝ) = |((1 : ℂ) + Complex.I * t).re| := by rw [hre, abs_one]
          _ ≤ ‖(1 : ℂ) + Complex.I * t‖ := Complex.abs_re_le_norm _
      have hfr : |x / (d : ℝ) - (⌊x / (d : ℝ)⌋₊ : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
        linarith [Nat.lt_floor_add_one (x / (d : ℝ))]
      exact (mul_le_mul (div_le_one_of_le₀ hden (by positivity)) hfr (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    have hsum_bd : ‖(d : ℂ) ^ (Complex.I * t) *
        ((∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (m : ℂ) ^ (Complex.I * t)) -
          ((x / (d : ℝ) : ℝ) : ℂ) ^ (1 + Complex.I * t) / (1 + Complex.I * t)) +
        ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
          (((x / (d : ℝ) - (⌊x / (d : ℝ)⌋₊ : ℝ) : ℝ) : ℂ))‖ ≤ 7 * (1 + |t|) :=
      (norm_add_le _ _).trans (by linarith [abs_nonneg t])
    calc ‖h d‖ * _ ≤ ‖h d‖ * (7 * (1 + |t|)) := mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)
      _ = 7 * (1 + |t|) * ‖h d‖ := mul_comm _ _
  let hNorm : ArithmeticFunction ℝ := ⟨fun n ↦ ‖h n‖, by simp⟩
  have hhNorm_mult : hNorm.IsMultiplicative := by
    refine ⟨by simp [hNorm, hh_mult.1], fun {m n} hcop ↦ ?_⟩
    simp [hNorm, hh_mult.map_mul_of_coprime hcop]
  have hhNorm_pow : ∀ p k, p.Prime → 1 ≤ k → hNorm (p ^ k) ≤ 2 := fun p k hp hk ↦ by
    change ‖h (p ^ k)‖ ≤ 2
    rw [moebius_conv_prime_pow hg_cm hp hk, norm_mul, norm_pow]
    have h1 : ‖g p‖ ^ (k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hg_bd p)
    have h2 : ‖g p - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hg_bd p, norm_one (α := ℂ)])
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 2)
  have hHT := sum_Icc_le_of_isMultiplicative_nonneg hhNorm_mult (fun n ↦ norm_nonneg (h n))
    (by norm_num : (0 : ℝ) ≤ 2) hhNorm_pow (by linarith : 2 ≤ x)
  have hCS : ∑ p ∈ primesInRange 0 x, hNorm p / (p : ℝ) ≤
      distance f (archTwist t) x * Real.sqrt (2 * Real.log (Real.log x) + 10) + 36 := by
    have hhp : ∀ p ∈ primesInRange 0 x,
        (hNorm p) ^ 2 ≤ 2 * (1 - (f p * starRingEnd ℂ (archTwist t p)).re) := fun p hp ↦ by
      have hp_pr : p.Prime := (mem_primesInRange.mp hp).1
      change ‖h p‖ ^ 2 ≤ _
      have h1 : h p = g p - 1 := by
        have h' : h p = (g * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) p := rfl
        rw [h']
        simpa [pow_one] using moebius_conv_prime_pow hg_cm hp_pr le_rfl
      have hgp : g p = f p * starRingEnd ℂ (archTwist t p) := by
        dsimp only [g, ArithmeticFunction.pmul_apply]; rw [star_archTwist]
      rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
        Complex.normSq_eq_norm_sq]
      simp only [map_one, mul_one]
      have hsq : ‖g p‖ ^ 2 ≤ 1 := by nlinarith [hg_bd p, norm_nonneg (g p)]
      rw [hgp] at hsq ⊢
      linarith
    have hS_bound : ∑ p ∈ primesInRange 0 x, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log x) + 23 := by
      rw [primesInRange_zero_eq_primesLE hx_pos.le]
      linarith [(abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le (by linarith : 2 ≤ x))).2]
    set S : ℝ := ∑ p ∈ primesInRange 0 x, (1 : ℝ) / (p : ℝ)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_sq : (∑ p ∈ primesInRange 0 x, hNorm p / (p : ℝ)) ^ 2 ≤
        (2 * distanceSq f (archTwist t) x) * S := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (primesInRange 0 x)
        (fun p ↦ hNorm p / Real.sqrt (p : ℝ)) (fun p ↦ 1 / Real.sqrt (p : ℝ))
      have hL : ∑ p ∈ primesInRange 0 x, (hNorm p / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) =
          ∑ p ∈ primesInRange 0 x, hNorm p / (p : ℝ) :=
        Finset.sum_congr rfl fun p _ ↦ by
          have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hp_nn]
      have hR1 : ∑ p ∈ primesInRange 0 x, (hNorm p / Real.sqrt (p : ℝ)) ^ 2 ≤
          2 * distanceSq f (archTwist t) x := by
        rw [distanceSq_def, distanceSqOn_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        rw [div_pow, Real.sq_sqrt hp_nn, mul_div_assoc']
        exact div_le_div_of_nonneg_right (hhp p hp) hp_nn
      have hR2 : ∑ p ∈ primesInRange 0 x, (1 / Real.sqrt (p : ℝ)) ^ 2 = S :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
      rw [hL, hR2] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hR1 hS_nn)
    have hD_nn : 0 ≤ distance f (archTwist t) x := Real.sqrt_nonneg _
    have hDsq_nn : 0 ≤ distanceSq f (archTwist t) x := by
      rw [distanceSq_def, distanceSqOn_def]
      refine Finset.sum_nonneg fun p _ ↦ div_nonneg ?_ (Nat.cast_nonneg p)
      have h1 : (f p * starRingEnd ℂ (archTwist t p)).re ≤ 1 := by
        calc _ ≤ ‖f p * starRingEnd ℂ (archTwist t p)‖ := Complex.re_le_norm _
          _ = ‖f p‖ * ‖starRingEnd ℂ (archTwist t p)‖ := norm_mul _ _
          _ ≤ 1 * 1 := mul_le_mul (hf_bd p) (by simpa using norm_archTwist_le_one (-t) p)
              (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith
    have hD_le_sqrt : distance f (archTwist t) x ≤ Real.sqrt (2 * Real.log (Real.log x) + 46) := by
      rw [distance_def, distanceOn_def]
      refine Real.sqrt_le_sqrt ?_
      have h1 : distanceSq f (archTwist t) x ≤ 2 * S := by
        rw [distanceSq_def, distanceSqOn_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hre : -1 ≤ (f p * starRingEnd ℂ (archTwist t p)).re := by
          have := Complex.abs_re_le_norm (f p * starRingEnd ℂ (archTwist t p))
          have hnm : ‖f p * starRingEnd ℂ (archTwist t p)‖ ≤ 1 := by
            rw [norm_mul]; exact (mul_le_mul (hf_bd p) (by simpa using norm_archTwist_le_one (-t) p)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          linarith [(abs_le.mp (this.trans hnm)).1]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p)
      exact h1.trans (by linarith)
    have hsqrt_le : ∑ p ∈ primesInRange 0 x, hNorm p / (p : ℝ) ≤
        distance f (archTwist t) x * Real.sqrt (2 * Real.log (Real.log x) + 46) := by
      have hsq : (∑ p ∈ primesInRange 0 x, hNorm p / (p : ℝ)) ^ 2 ≤
          (distance f (archTwist t) x * Real.sqrt (2 * Real.log (Real.log x) + 46)) ^ 2 := by
        rw [mul_pow, distance_def, distanceOn_def, ← distanceSq_def, Real.sq_sqrt hDsq_nn,
          Real.sq_sqrt (by linarith)]
        exact hsum_sq.trans (by
          rw [mul_assoc, mul_comm (2 : ℝ), mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) hDsq_nn)
      have hsum_nn : 0 ≤ ∑ p ∈ primesInRange 0 x, hNorm p / (p : ℝ) :=
        Finset.sum_nonneg fun p _ ↦ div_nonneg (norm_nonneg (h p)) (Nat.cast_nonneg p)
      nlinarith [sq_nonneg ((∑ p ∈ primesInRange 0 x, hNorm p / (p : ℝ)) -
        distance f (archTwist t) x * Real.sqrt (2 * Real.log (Real.log x) + 46)),
        mul_nonneg hD_nn (Real.sqrt_nonneg (2 * Real.log (Real.log x) + 46))]
    set a := Real.sqrt (2 * Real.log (Real.log x) + 46)
    set b := Real.sqrt (2 * Real.log (Real.log x) + 10)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have hab : a - b ≤ 36 / a := by
      have hdiff_sq : a ^ 2 - b ^ 2 = 36 := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
      have hprod : (a - b) * (a + b) = 36 := by linarith
      have h1 : (a - b) * a ≤ 36 := by
        have hab_nn : 0 ≤ a - b := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
        nlinarith
      exact (le_div_iff₀ ha_pos).mpr h1
    have hDab : distance f (archTwist t) x * (a - b) ≤ 36 := by
      calc distance f (archTwist t) x * (a - b)
          ≤ a * (36 / a) := mul_le_mul hD_le_sqrt hab
              (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))) ha_pos.le
        _ = 36 := mul_div_cancel₀ 36 ha_pos.ne'
    linarith
  have hnorm_div : ‖(1 / (x : ℂ)) * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
      ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
        ((1 / (x : ℂ)) * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * t))))‖ =
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
        ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * t)))‖ / x := by
    have heq : (1 / (x : ℂ)) * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
        ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
          ((1 / (x : ℂ)) * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * t)))) =
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
          ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * t)))) / (x : ℂ) := by ring
    rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
  rw [hnorm_div]
  have hexp_CS : Real.exp (∑ p ∈ primesInRange 0 x, hNorm p / (p : ℝ)) ≤
      Real.exp 36 *
        Real.exp (distance f (archTwist t) x * Real.sqrt (2 * Real.log (Real.log x) + 10)) := by
    rw [← Real.exp_add, add_comm]
    exact Real.exp_le_exp.mpr hCS
  have hHT' : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ‖h d‖ ≤
      49 * Real.exp 2 * (x / Real.log x) *
        (Real.exp 36 *
          Real.exp (distance f (archTwist t) x * Real.sqrt (2 * Real.log (Real.log x) + 10))) := by
    refine hHT.trans ?_
    rw [show (24 : ℝ) * 2 + 1 = 49 by norm_num]
    exact mul_le_mul_of_nonneg_left hexp_CS (by positivity)
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
        ((x : ℂ) ^ (Complex.I * t) / (1 + Complex.I * t)) *
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n : ℂ) ^ (-(Complex.I * t)))‖ / x
      ≤ (7 * (1 + |t|) * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ‖h d‖) / x :=
        div_le_div_of_nonneg_right hdiff_bound hx_pos.le
    _ ≤ (7 * (1 + |t|) * (49 * Real.exp 2 * (x / Real.log x) *
          (Real.exp 36 *
            Real.exp (distance f (archTwist t) x * Real.sqrt (2 * Real.log (Real.log x) + 10))))) /
          x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHT' (by positivity)) hx_pos.le
    _ = 7 * (49 * Real.exp 2) * Real.exp 36 * (1 + |t|) *
          Real.exp (distance f (archTwist t) x * Real.sqrt (2 * Real.log (Real.log x) + 10)) /
          Real.log x := by field_simp [hx_pos.ne', hlogx_pos.ne']

end TwistedAverage

end Pretentious
