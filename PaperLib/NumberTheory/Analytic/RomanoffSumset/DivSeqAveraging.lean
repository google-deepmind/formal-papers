module

public import PaperLib.NumberTheory.RomanoffSumset.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution

/-!
# Divisibility-Sequence Averaging for Romanoff-Type Sumsets

Elementary combinatorial and analytic bounds for strictly increasing positive divisibility
sequences $\{a_k\}_{k \ge 1}$ ($0 < a_k < a_{k+1}$ and $a_k \mid a_{k+1}$) with bounded
exponential growth rate $(\log a_k) / k \le C_1$ and bounded divisor-reciprocal sum
$\sum_{d \mid a_k} 1 / d \le C_2$:

1. **Diagonal quadruple count** (`card_quadruples_add_eq_le`): every sum $a_{k_1} + a_{l_1}$
   determines the unordered pair $\{k_1, l_1\}$ uniquely because $2 a_k \le a_{k+1}$, yielding
   at most $2 K^2 \le 4 K^2$ quadruples in $[1, K]^4$ with $a_{k_1} + a_{l_1} = a_{k_2} + a_{l_2}$.
2. **Off-diagonal prime-product average** (`exists_sum_quadruples_prod_one_add_div_prime_le`):
   averaging $\prod_{p \mid |a_{k_2} + a_{l_2} - a_{k_1} - a_{l_1}|} (1 + C / p)$ over all
   off-diagonal quadruples in $[1, K]^4$ yields a uniform bound $O_{C, C_1, C_2}(K^4)$. The proof
   separates primes dividing $a_K$ (controlled by $\sigma_{-1}(a_K) \le C_2$), primes exceeding $K$
   (controlled by $\log a_K \le C_1 K$), and primes $p \le K$ not dividing $a_K$, where Young's
   convolution inequality modulo squarefree divisors $d$ combines with Erdős's dyadic gap method
   and double Cauchy–Schwarz on $(1 + \log Q_k(x))^{1/4}$.

## Main results

- `PaperLib.NumberTheory.RomanoffSumset.card_quadruples_add_eq_le`: diagonal quadruple bound
  $\le 4 K^2$.
- `PaperLib.NumberTheory.RomanoffSumset.exists_sum_quadruples_prod_one_add_div_prime_le`:
  uniform $O_{C, C_1, C_2}(K^4)$ bound for the prime-product sum over off-diagonal quadruples.

## References

- P. Erdős, *On some problems of Bellman and a theorem of Romanoff*, J. Chinese Math. Soc.
  (N.S.) **1** (1951), 409–421.
- L.-X. Dai and H. Pan, *On Erdős' generalization of the Romanoff theorem*, J. Number Theory
  **291** (2027), 65–73.
-/

public section

open Finset

namespace PaperLib.NumberTheory.RomanoffSumset

/-! ### 1. Divisibility Sequence Basics and Diagonal Quadruple Count -/

private lemma two_mul_le_succ_of_divSeq {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) {k : ℕ} (hk : 1 ≤ k) :
    2 * a k ≤ a (k + 1) := by
  obtain ⟨c, hc⟩ := hdvd k hk
  have hlt : a k * 1 < a k * c := by simpa [hc] using hmono k hk
  have hc2 : 2 ≤ c := by have := (Nat.mul_lt_mul_left (hpos k hk)).mp hlt; omega
  calc 2 * a k ≤ c * a k := Nat.mul_le_mul_right (a k) hc2
    _ = a (k + 1) := by rw [mul_comm, ← hc]

private lemma lt_of_lt_of_divSeq {a : ℕ → ℕ}
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    a i < a j := by
  induction j, hij using Nat.le_induction with
  | base => exact hmono i hi
  | succ m hm ih => exact ih.trans (hmono m (by omega))

private lemma le_of_le_of_divSeq {a : ℕ → ℕ}
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1)) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    a i ≤ a j :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (lt_of_lt_of_divSeq hmono hi h).le

private lemma two_mul_le_of_lt_of_divSeq {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    2 * a i ≤ a j :=
  (two_mul_le_succ_of_divSeq hpos hmono hdvd hi).trans (le_of_le_of_divSeq hmono (by omega) hij)

private lemma dvd_of_le_of_divSeq {a : ℕ → ℕ}
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    a i ∣ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ m hm ih => exact ih.trans (hdvd m (by omega))

private lemma eq_of_eq_of_divSeq {a : ℕ → ℕ}
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1)) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (heq : a i = a j) : i = j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd heq (ne_of_lt (lt_of_lt_of_divSeq hmono hi h))
  · rfl
  · exact absurd heq (ne_of_gt (lt_of_lt_of_divSeq hmono hj h))

private lemma eq_or_swap_of_add_eq_of_divSeq {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    {k₁ l₁ k₂ l₂ : ℕ} (hk₁ : 1 ≤ k₁) (hl₁ : 1 ≤ l₁) (hk₂ : 1 ≤ k₂) (hl₂ : 1 ≤ l₂)
    (heq : a k₁ + a l₁ = a k₂ + a l₂) :
    (k₂ = k₁ ∧ l₂ = l₁) ∨ (k₂ = l₁ ∧ l₂ = k₁) := by
  set M₁ := max k₁ l₁; set m₁ := min k₁ l₁
  set M₂ := max k₂ l₂; set m₂ := min k₂ l₂
  have hm₁ : 1 ≤ m₁ := le_min hk₁ hl₁
  have hm₂ : 1 ≤ m₂ := le_min hk₂ hl₂
  have hM₁ : 1 ≤ M₁ := le_trans hm₁ min_le_max
  have hM₂ : 1 ≤ M₂ := le_trans hm₂ min_le_max
  have hsum₁ : a M₁ + a m₁ = a k₁ + a l₁ := by
    rcases le_total k₁ l₁ with h | h
    · simp only [M₁, m₁, max_eq_right h, min_eq_left h, add_comm]
    · simp only [M₁, m₁, max_eq_left h, min_eq_right h]
  have hsum₂ : a M₂ + a m₂ = a k₂ + a l₂ := by
    rcases le_total k₂ l₂ with h | h
    · simp only [M₂, m₂, max_eq_right h, min_eq_left h, add_comm]
    · simp only [M₂, m₂, max_eq_left h, min_eq_right h]
  have hM_eq : M₁ = M₂ := by
    rcases lt_trichotomy M₁ M₂ with hlt | h | hgt
    · have h1 : a m₁ ≤ a M₁ := le_of_le_of_divSeq hmono hm₁ min_le_max
      have h2 : 2 * a M₁ ≤ a M₂ := two_mul_le_of_lt_of_divSeq hpos hmono hdvd hM₁ hlt
      have h3 : 0 < a m₂ := hpos m₂ hm₂
      omega
    · exact h
    · have h1 : a m₂ ≤ a M₂ := le_of_le_of_divSeq hmono hm₂ min_le_max
      have h2 : 2 * a M₂ ≤ a M₁ := two_mul_le_of_lt_of_divSeq hpos hmono hdvd hM₂ hgt
      have h3 : 0 < a m₁ := hpos m₁ hm₁
      omega
  have hm_eq : m₁ = m₂ := eq_of_eq_of_divSeq hmono hm₁ hm₂ (by rw [hM_eq] at hsum₁; omega)
  rcases le_total k₁ l₁ with h1 | h1 <;> rcases le_total k₂ l₂ with h2 | h2
  · simp only [M₁, m₁, M₂, m₂, max_eq_right h1, min_eq_left h1,
      max_eq_right h2, min_eq_left h2] at hM_eq hm_eq
    exact Or.inl ⟨hm_eq.symm, hM_eq.symm⟩
  · simp only [M₁, m₁, M₂, m₂, max_eq_right h1, min_eq_left h1,
      max_eq_left h2, min_eq_right h2] at hM_eq hm_eq
    exact Or.inr ⟨hM_eq.symm, hm_eq.symm⟩
  · simp only [M₁, m₁, M₂, m₂, max_eq_left h1, min_eq_right h1,
      max_eq_right h2, min_eq_left h2] at hM_eq hm_eq
    exact Or.inr ⟨hm_eq.symm, hM_eq.symm⟩
  · simp only [M₁, m₁, M₂, m₂, max_eq_left h1, min_eq_right h1,
      max_eq_left h2, min_eq_right h2] at hM_eq hm_eq
    exact Or.inl ⟨hM_eq.symm, hm_eq.symm⟩

/-- Diagonal quadruple bound for a strictly increasing positive divisibility sequence:
the number of quadruples $(k_1, l_1, k_2, l_2) \in [1, K]^4$ with
$a_{k_1} + a_{l_1} = a_{k_2} + a_{l_2}$ is at most $4 K^2$ (in fact at most $2 K^2$). -/
theorem card_quadruples_add_eq_le (a : ℕ → ℕ)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) (K : ℕ) :
    ((((Finset.Icc 1 K ×ˢ Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K)).filter
      fun t ↦ a t.1.1 + a t.1.2 = a t.2.1 + a t.2.2).card : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
  let P := Finset.Icc 1 K ×ˢ Finset.Icc 1 K
  let S := (P ×ˢ P).filter fun t ↦ a t.1.1 + a t.1.2 = a t.2.1 + a t.2.2
  have hsub : S ⊆ P.image (fun p ↦ (p, p)) ∪ P.image (fun p ↦ (p, p.swap)) := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htP, heq⟩
    rcases mem_product.mp htP with ⟨h1, h2⟩
    rcases mem_product.mp h1 with ⟨hk₁, hl₁⟩
    rcases mem_product.mp h2 with ⟨hk₂, hl₂⟩
    have hc := eq_or_swap_of_add_eq_of_divSeq hpos hmono hdvd
      (mem_Icc.mp hk₁).1 (mem_Icc.mp hl₁).1 (mem_Icc.mp hk₂).1 (mem_Icc.mp hl₂).1 heq
    rw [mem_union, mem_image, mem_image]
    rcases hc with ⟨hk, hl⟩ | ⟨hk, hl⟩
    · exact Or.inl ⟨t.1, h1, by ext <;> simp [hk, hl]⟩
    · exact Or.inr ⟨t.1, h1, by ext <;> simp [hk, hl]⟩
  have hcard : S.card ≤ 2 * K ^ 2 := by
    have hP : P.card = K ^ 2 := by simp [P, Finset.card_product, Nat.card_Icc, sq]
    calc S.card
        ≤ (P.image (fun p ↦ (p, p)) ∪ P.image (fun p ↦ (p, p.swap))).card :=
            Finset.card_le_card hsub
      _ ≤ (P.image (fun p ↦ (p, p))).card + (P.image (fun p ↦ (p, p.swap))).card :=
            Finset.card_union_le _ _
      _ ≤ P.card + P.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K ^ 2 := by omega
  have hcardR : (S.card : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by exact_mod_cast hcard
  nlinarith [sq_nonneg (K : ℝ)]

/-! ### 2. Prime-Product Expansion and Elementary Prime-Factor Bounds -/

private lemma prod_dvd_of_subset_primes {S : Finset ℕ} {m : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ m) : (∏ p ∈ S, p) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes (hS p (mem_insert_self p s)).1
          (hS q (mem_insert_of_mem hq)).1).mpr (ne_of_mem_of_not_mem hq hp).symm
    exact hcop.mul_dvd_of_dvd_of_dvd (hS p (mem_insert_self p s)).2
      (ih fun q hq ↦ hS q (mem_insert_of_mem hq))

private lemma one_le_prod_one_add (s : Finset ℕ) {C : ℝ} (hC : 0 ≤ C) :
    1 ≤ ∏ p ∈ s, (1 + C / (p : ℝ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have h1 : 1 ≤ 1 + C / (p : ℝ) := by
      have hnn : 0 ≤ C / (p : ℝ) := by positivity
      linarith
    nlinarith

private lemma prod_le_prod_of_subset_one_add {s t : Finset ℕ} (h : s ⊆ t) {C : ℝ} (hC : 0 ≤ C) :
    ∏ p ∈ s, (1 + C / (p : ℝ)) ≤ ∏ p ∈ t, (1 + C / (p : ℝ)) := by
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (one_le_prod_one_add _ hC)

private lemma prod_one_add_eq_sum_powerset_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (m : ℕ) (C : ℝ) :
    ∏ p ∈ S.filter (· ∣ m), (1 + C / (p : ℝ)) =
      ∑ A ∈ S.powerset.filter (fun A ↦ (∏ p ∈ A, p) ∣ m), ∏ p ∈ A, (C / (p : ℝ)) := by
  have hfilt : S.powerset.filter (fun A ↦ (∏ p ∈ A, p) ∣ m) = (S.filter (· ∣ m)).powerset := by
    ext A
    simp only [mem_filter, mem_powerset]
    refine ⟨fun ⟨hAS, hd⟩ p hp ↦ mem_filter.mpr ⟨hAS hp, (Finset.dvd_prod_of_mem _ hp).trans hd⟩,
      fun hA ↦ ⟨fun p hp ↦ (mem_filter.mp (hA hp)).1, prod_dvd_of_subset_primes fun p hp ↦
        ⟨hS p (mem_filter.mp (hA hp)).1, (mem_filter.mp (hA hp)).2⟩⟩⟩
  rw [hfilt]
  simpa [add_comm] using
    Finset.prod_add (fun p : ℕ ↦ C / (p : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) (S.filter (· ∣ m))

private lemma prod_one_add_div_prime_dvd_le {C C₂ : ℝ} (hC : 0 ≤ C) {n m : ℕ}
    (hn : 0 < n) (hdiv : Nat.divisorRecipSum n ≤ C₂) :
    ∏ p ∈ m.primeFactors.filter (· ∣ n), (1 + C / (p : ℝ)) ≤ Real.exp (C * C₂) := by
  have hsub : m.primeFactors.filter (· ∣ n) ⊆ n.primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2, hn.ne'⟩
  have hsum_le : ∑ p ∈ m.primeFactors.filter (· ∣ n), (p : ℝ)⁻¹ ≤ C₂ := by
    have h1 := Nat.one_add_sum_inv_le_divisorRecipSum hn n.primeFactors
      fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
    have h2 : ∑ p ∈ m.primeFactors.filter (· ∣ n), (p : ℝ)⁻¹ ≤
        ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    linarith
  calc ∏ p ∈ m.primeFactors.filter (· ∣ n), (1 + C / (p : ℝ))
      ≤ Real.exp (∑ p ∈ m.primeFactors.filter (· ∣ n), C / (p : ℝ)) :=
          Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity
    _ = Real.exp (C * ∑ p ∈ m.primeFactors.filter (· ∣ n), (p : ℝ)⁻¹) := by
          congr 1; simp only [div_eq_mul_inv, ← Finset.mul_sum]
    _ ≤ Real.exp (C * C₂) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le hC)

private lemma prod_one_add_div_prime_gt_le {C C₁ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 < C₁)
    {K m : ℕ} (hK : 2 ≤ K) (hm : 1 ≤ m) (hm_le : (m : ℝ) ≤ 2 * Real.exp (C₁ * (K : ℝ))) :
    ∏ p ∈ m.primeFactors.filter (fun p ↦ K < p), (1 + C / (p : ℝ)) ≤
      Real.exp (C * (1 / 2 + C₁ / Real.log 2)) := by
  set S := m.primeFactors.filter (fun p ↦ K < p)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogK_ge : Real.log 2 ≤ Real.log (K : ℝ) := Real.log_le_log (by norm_num) hK2
  have hlogK_pos : 0 < Real.log (K : ℝ) := hlog2_pos.trans_le hlogK_ge
  have hprod_le_m : (K : ℝ) ^ S.card ≤ (m : ℝ) := by
    have h1 : K ^ S.card ≤ ∏ p ∈ S, p := by
      calc K ^ S.card = ∏ _p ∈ S, K := by simp
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp ↦ (mem_filter.mp hp).2.le
    have h2 : (∏ p ∈ S, p) ∣ m := prod_dvd_of_subset_primes fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
        Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩
    exact_mod_cast h1.trans (Nat.le_of_dvd hm h2)
  have hcard_log : (S.card : ℝ) * Real.log (K : ℝ) ≤ Real.log 2 + C₁ * (K : ℝ) := by
    have h1 := Real.log_le_log (by positivity) (hprod_le_m.trans hm_le)
    rwa [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at h1
  have hcard_div : (S.card : ℝ) / (K : ℝ) ≤ 1 / 2 + C₁ / Real.log 2 := by
    have hmul_pos : 0 < (K : ℝ) * Real.log (K : ℝ) := mul_pos hK_pos hlogK_pos
    have h1 : (S.card : ℝ) / (K : ℝ) ≤
        (Real.log 2 + C₁ * (K : ℝ)) / ((K : ℝ) * Real.log (K : ℝ)) := by
      rw [div_le_div_iff₀ hK_pos hmul_pos]; nlinarith
    have h2 : (Real.log 2 + C₁ * (K : ℝ)) / ((K : ℝ) * Real.log (K : ℝ)) =
        Real.log 2 / ((K : ℝ) * Real.log (K : ℝ)) + C₁ / Real.log (K : ℝ) := by
      field_simp [hK_pos.ne', hlogK_pos.ne']
    have h3 : Real.log 2 / ((K : ℝ) * Real.log (K : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hmul_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
    have h4 := div_le_div_of_nonneg_left hC₁.le hlog2_pos hlogK_ge
    linarith
  have hsum_le : ∑ p ∈ S, C / (p : ℝ) ≤ C * (1 / 2 + C₁ / Real.log 2) := by
    calc ∑ p ∈ S, C / (p : ℝ)
        ≤ ∑ _p ∈ S, C / (K : ℝ) := Finset.sum_le_sum fun p hp ↦
            div_le_div_of_nonneg_left hC hK_pos (by exact_mod_cast (mem_filter.mp hp).2.le)
      _ = C * ((S.card : ℝ) / (K : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ C * (1 / 2 + C₁ / Real.log 2) := mul_le_mul_of_nonneg_left hcard_div hC
  exact (Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity).trans (Real.exp_le_exp.mpr hsum_le)

private lemma rpow_log_le_mul {C α x : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hx : 1 ≤ x) :
    (Real.log x) ^ C ≤ (1 / α) ^ C * x ^ (C * α) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_le : Real.log x ≤ (1 / α) * x ^ α := by
    have h1 : Real.log (x ^ α) ≤ x ^ α :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos α)).trans (by linarith)
    rw [Real.log_rpow hx_pos] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα]; linarith
  calc (Real.log x) ^ C
      ≤ ((1 / α) * x ^ α) ^ C := Real.rpow_le_rpow (Real.log_nonneg hx) hlog_le hC
    _ = (1 / α) ^ C * (x ^ α) ^ C :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le α)
    _ = (1 / α) ^ C * x ^ (C * α) := by rw [← Real.rpow_mul hx_pos.le, mul_comm α C]

private lemma prod_one_add_div_primesLE_exp_log_le {C Q : ℝ} (hC : 0 ≤ C) (hQ : 2 ≤ Q) :
    ∏ p ∈ Nat.primesLE ⌊Q⌋₊, (1 + C / (p : ℝ)) ≤
      Real.exp (23 * C) * (Real.log Q) ^ C := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hmertens := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hQ)).2
  have hsum : ∑ p ∈ Nat.primesLE ⌊Q⌋₊, C / (p : ℝ) ≤ C * (Real.log (Real.log Q) + 23) := by
    have hrew : ∑ p ∈ Nat.primesLE ⌊Q⌋₊, C / (p : ℝ) =
        C * ∑ p ∈ Nat.primesLE ⌊Q⌋₊, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left (by linarith) hC
  calc ∏ p ∈ Nat.primesLE ⌊Q⌋₊, (1 + C / (p : ℝ))
      ≤ Real.exp (∑ p ∈ Nat.primesLE ⌊Q⌋₊, C / (p : ℝ)) :=
          Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity
    _ ≤ Real.exp (C * (Real.log (Real.log Q) + 23)) := Real.exp_le_exp.mpr hsum
    _ = Real.exp (23 * C) * (Real.log Q) ^ C := by
          rw [Real.rpow_def_of_pos hlogQ_pos, ← Real.exp_add]; congr 1; ring

private lemma prod_one_add_div_primesLE_le {C : ℝ} (hC : 0 ≤ C) {K : ℕ} (hK : 2 ≤ K) :
    ∏ p ∈ Nat.primesLE K, (1 + C / (p : ℝ)) ≤
      Real.exp (23 * C) * (C + 1) ^ C * (K : ℝ) := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by linarith
  have hm := prod_one_add_div_primesLE_exp_log_le hC hK2
  rw [Nat.floor_natCast] at hm
  have hlog_pow : (Real.log (K : ℝ)) ^ C ≤ (C + 1) ^ C * (K : ℝ) := by
    have h1 := rpow_log_le_mul hC (α := 1 / (C + 1)) (by positivity) hK1
    rw [one_div_one_div] at h1
    have hle1 : C * (1 / (C + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have hKpow : (K : ℝ) ^ (C * (1 / (C + 1))) ≤ (K : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hK1 hle1
    exact h1.trans (mul_le_mul_of_nonneg_left hKpow (by positivity))
  calc ∏ p ∈ Nat.primesLE K, (1 + C / (p : ℝ))
      ≤ Real.exp (23 * C) * (Real.log (K : ℝ)) ^ C := hm
    _ ≤ Real.exp (23 * C) * ((C + 1) ^ C * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_pow (Real.exp_pos _).le
    _ = Real.exp (23 * C) * (C + 1) ^ C * (K : ℝ) := by ring

private lemma prod_one_add_div_primeFactors_le_sqrt_sqrt {C : ℝ} (hC : 0 ≤ C) {N : ℕ}
    (hN : 1 ≤ N) :
    ∏ p ∈ N.primeFactors, (1 + C / (p : ℝ)) ≤
      (Real.exp (23 * C + C / Real.log 2) * (4 * (C + 1)) ^ C * 2) *
        Real.sqrt (Real.sqrt (1 + Real.log (N : ℝ))) := by
  set u : ℝ := 1 + Real.log (N : ℝ)
  set T : ℝ := Real.log (N : ℝ) + 2
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hu1 : 1 ≤ u := by linarith
  have hT2 : 2 ≤ T := by linarith
  rw [← Finset.prod_filter_mul_prod_filter_not N.primeFactors (· ≤ ⌊T⌋₊)]
  have hsmall : ∏ p ∈ N.primeFactors.filter (· ≤ ⌊T⌋₊), (1 + C / (p : ℝ)) ≤
      Real.exp (23 * C) * (4 * (C + 1)) ^ C * 2 * Real.sqrt (Real.sqrt u) := by
    have hsub : N.primeFactors.filter (· ≤ ⌊T⌋₊) ⊆ Nat.primesLE ⌊T⌋₊ := fun p hp ↦
      Nat.mem_primesLE.mpr
        ⟨(mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
    set α : ℝ := 1 / (4 * (C + 1))
    have hCα_le : C * α ≤ 1 / 4 := by
      dsimp [α]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hlogT_le : (Real.log T) ^ C ≤ (4 * (C + 1)) ^ C * 2 * Real.sqrt (Real.sqrt u) := by
      have h1 : (Real.log T) ^ C ≤ (Real.log (2 * u)) ^ C :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith)) hC
      have h2 := rpow_log_le_mul hC (α := α) (by positivity) (by linarith : (1 : ℝ) ≤ 2 * u)
      have hmul : (2 * u) ^ (C * α) = (2 : ℝ) ^ (C * α) * u ^ (C * α) :=
        Real.mul_rpow (by norm_num) (by linarith)
      rw [show (1 : ℝ) / α = 4 * (C + 1) from one_div_one_div _, hmul] at h2
      have h2pow : (2 : ℝ) ^ (C * α) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (hCα_le.trans (by norm_num : (1 : ℝ) / 4 ≤ 1))
      have hupow : u ^ (C * α) ≤ Real.sqrt (Real.sqrt u) := by
        have hsqrt : u ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt u) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
        exact hsqrt ▸ Real.rpow_le_rpow_of_exponent_le hu1 hCα_le
      calc (Real.log T) ^ C
          ≤ (4 * (C + 1)) ^ C * ((2 : ℝ) ^ (C * α) * u ^ (C * α)) := h1.trans h2
        _ ≤ (4 * (C + 1)) ^ C * (2 * Real.sqrt (Real.sqrt u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h2pow hupow (Real.rpow_nonneg (by linarith) _) (by norm_num))
              (by positivity)
        _ = (4 * (C + 1)) ^ C * 2 * Real.sqrt (Real.sqrt u) := by ring
    calc ∏ p ∈ N.primeFactors.filter (· ≤ ⌊T⌋₊), (1 + C / (p : ℝ))
        ≤ ∏ p ∈ Nat.primesLE ⌊T⌋₊, (1 + C / (p : ℝ)) := prod_le_prod_of_subset_one_add hsub hC
      _ ≤ Real.exp (23 * C) * (Real.log T) ^ C := prod_one_add_div_primesLE_exp_log_le hC hT2
      _ ≤ Real.exp (23 * C) * ((4 * (C + 1)) ^ C * 2 * Real.sqrt (Real.sqrt u)) :=
            mul_le_mul_of_nonneg_left hlogT_le (Real.exp_pos _).le
      _ = Real.exp (23 * C) * (4 * (C + 1)) ^ C * 2 * Real.sqrt (Real.sqrt u) := by ring
  have hlarge : ∏ p ∈ N.primeFactors.filter (fun p ↦ ¬ p ≤ ⌊T⌋₊), (1 + C / (p : ℝ)) ≤
      Real.exp (C / Real.log 2) := by
    set S := N.primeFactors.filter (fun p ↦ ¬ p ≤ ⌊T⌋₊)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2pow : (2 : ℝ) ^ S.card ≤ (N : ℝ) := by
      have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p := by
        calc 2 ^ S.card = ∏ _p ∈ S, 2 := by simp
          _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod
              fun p hp ↦ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
      have h2 : (∏ p ∈ S, p) ∣ N := prod_dvd_of_subset_primes fun p hp ↦
        ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
          Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩
      exact_mod_cast h1.trans (Nat.le_of_dvd hN h2)
    have hcard_le : (S.card : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) h2pow; rwa [Real.log_pow] at h1
    have hcard_div : (S.card : ℝ) / T ≤ 1 / Real.log 2 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < T) hlog2_pos]; linarith
    have hsum_le : ∑ p ∈ S, C / (p : ℝ) ≤ C / Real.log 2 := by
      calc ∑ p ∈ S, C / (p : ℝ)
          ≤ ∑ _p ∈ S, C / T := Finset.sum_le_sum fun p hp ↦ by
              have hTp : T ≤ (p : ℝ) :=
                (Nat.lt_floor_add_one T).le.trans (by exact_mod_cast not_le.mp (mem_filter.mp hp).2)
              exact div_le_div_of_nonneg_left hC (by linarith) hTp
        _ = C * ((S.card : ℝ) / T) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ C * (1 / Real.log 2) := mul_le_mul_of_nonneg_left hcard_div hC
        _ = C / Real.log 2 := by ring
    exact (Real.prod_one_add_le_exp_sum _ fun _ ↦ by positivity).trans (Real.exp_le_exp.mpr hsum_le)
  calc _ ≤ (Real.exp (23 * C) * (4 * (C + 1)) ^ C * 2 * Real.sqrt (Real.sqrt u)) *
            Real.exp (C / Real.log 2) :=
          mul_le_mul hsmall hlarge (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = (Real.exp (23 * C + C / Real.log 2) * (4 * (C + 1)) ^ C * 2) *
          Real.sqrt (Real.sqrt u) := by rw [Real.exp_add]; ring

/-! ### 3. Young's Convolution Inequality Modulo `d` -/

private lemma card_quadruples_dvd_le (a : ℕ → ℕ) (K d : ℕ) [NeZero d] :
    ((((Finset.Icc 1 K ×ˢ Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K)).filter
      fun t ↦ d ∣ ((a t.2.1 + a t.2.2 : ℤ) - (a t.1.1 + a t.1.2 : ℤ)).natAbs).card : ℝ) ≤
      (K : ℝ) ^ 3 + (K : ℝ) ^ 2 *
        ∑ u : ZMod d,
          (((Finset.Icc 1 K).filter (fun k ↦ (a k : ZMod d) = u)).card : ℝ) *
            ((((Finset.Icc 1 K).filter (fun k ↦ (a k : ZMod d) = u)).card : ℝ) - 1) := by
  let I := Finset.Icc 1 K
  let r : ZMod d → ℕ := fun u ↦ (I.filter (fun k ↦ (a k : ZMod d) = u)).card
  let N : ZMod d → ℕ := fun v ↦ ((I ×ˢ I).filter (fun p ↦ (a p.1 + a p.2 : ZMod d) = v)).card
  have hsum_r : ∑ u : ZMod d, r u = K := by
    have h := Finset.sum_card_fiberwise_eq_card_filter I Finset.univ (fun k ↦ (a k : ZMod d))
    simpa [r, I, Nat.card_Icc] using h
  have hrK : ∑ u : ZMod d, (r u : ℝ) = (K : ℝ) := by exact_mod_cast hsum_r
  have hLHS : (((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
      fun t ↦ d ∣ ((a t.2.1 + a t.2.2 : ℤ) - (a t.1.1 + a t.1.2 : ℤ)).natAbs).card =
      ∑ v : ZMod d, N v ^ 2 := by
    have hfilt : ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
        (fun t ↦ d ∣ ((a t.2.1 + a t.2.2 : ℤ) - (a t.1.1 + a t.1.2 : ℤ)).natAbs) =
        ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
          (fun t ↦ (a t.1.1 + a t.1.2 : ZMod d) = (a t.2.1 + a t.2.2 : ZMod d)) := by
      refine Finset.filter_congr fun t _ ↦ ?_
      rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [sub_eq_zero, eq_comm]
    rw [hfilt]
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      (((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
        fun t ↦ (a t.1.1 + a t.1.2 : ZMod d) = (a t.2.1 + a t.2.2 : ZMod d))
      Finset.univ (fun t ↦ (a t.1.1 + a t.1.2 : ZMod d))
    simp only [mem_univ, Finset.filter_true] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have heq : ((((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
          fun t ↦ (a t.1.1 + a t.1.2 : ZMod d) = (a t.2.1 + a t.2.2 : ZMod d)).filter
        fun t ↦ (a t.1.1 + a t.1.2 : ZMod d) = v) =
        ((I ×ˢ I).filter (fun p ↦ (a p.1 + a p.2 : ZMod d) = v)) ×ˢ
          ((I ×ˢ I).filter (fun p ↦ (a p.1 + a p.2 : ZMod d) = v)) := by
      ext ⟨p, q⟩; simp only [mem_filter, mem_product]
      exact ⟨fun ⟨⟨⟨hp, hq⟩, hpq⟩, hpv⟩ ↦ ⟨⟨hp, hpv⟩, ⟨hq, hpq.symm.trans hpv⟩⟩,
        fun ⟨⟨hp, hpv⟩, ⟨hq, hqv⟩⟩ ↦ ⟨⟨⟨hp, hq⟩, hpv.trans hqv.symm⟩, hpv⟩⟩
    rw [heq, Finset.card_product, sq]
  have hN_conv : ∀ v : ZMod d, N v = ∑ u : ZMod d, r u * r (v - u) := by
    intro v
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      ((I ×ˢ I).filter (fun p ↦ (a p.1 + a p.2 : ZMod d) = v))
      Finset.univ (fun p ↦ (a p.1 : ZMod d))
    simp only [mem_univ, Finset.filter_true] at hfib
    dsimp only [N]; rw [← hfib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have heq : (((I ×ˢ I).filter (fun p ↦ (a p.1 + a p.2 : ZMod d) = v)).filter
        fun p ↦ (a p.1 : ZMod d) = u) =
        (I.filter (fun k ↦ (a k : ZMod d) = u)) ×ˢ
          (I.filter (fun l ↦ (a l : ZMod d) = v - u)) := by
      ext ⟨k, l⟩; simp only [mem_filter, mem_product]
      exact ⟨fun ⟨⟨⟨hk, hl⟩, hkl⟩, hku⟩ ↦ ⟨⟨hk, hku⟩, ⟨hl, by rw [← hkl, hku]; ring⟩⟩,
        fun ⟨⟨hk, hku⟩, ⟨hl, hlv⟩⟩ ↦ ⟨⟨⟨hk, hl⟩, by rw [hku, hlv]; ring⟩, hku⟩⟩
    rw [heq, Finset.card_product]
  have hN_sq : ∀ v : ZMod d, (N v : ℝ) ^ 2 ≤
      (K : ℝ) * ∑ u : ZMod d, (r u : ℝ) * (r (v - u) : ℝ) ^ 2 := by
    intro v
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod d))
      (fun u ↦ Real.sqrt (r u : ℝ)) (fun u ↦ Real.sqrt (r u : ℝ) * (r (v - u) : ℝ))
    have hL : (∑ u : ZMod d, Real.sqrt (r u : ℝ) * (Real.sqrt (r u : ℝ) * (r (v - u) : ℝ))) =
        (N v : ℝ) := by
      rw [hN_conv v, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
    have hR1 : (∑ u : ZMod d, Real.sqrt (r u : ℝ) ^ 2) = (K : ℝ) :=
      (Finset.sum_congr rfl fun u _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)).trans hrK
    have hR2 : (∑ u : ZMod d, (Real.sqrt (r u : ℝ) * (r (v - u) : ℝ)) ^ 2) =
        ∑ u : ZMod d, (r u : ℝ) * (r (v - u) : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rwa [hL, hR1, hR2] at hcs
  have hdecomp : ∑ u : ZMod d, (r u : ℝ) ^ 2 =
      (K : ℝ) + ∑ u : ZMod d, (r u : ℝ) * ((r u : ℝ) - 1) := by
    rw [← hrK, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show ((((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun t ↦
      d ∣ ((a t.2.1 + a t.2.2 : ℤ) - (a t.1.1 + a t.1.2 : ℤ)).natAbs).card : ℝ) =
      ∑ v : ZMod d, (N v : ℝ) ^ 2 by rw [hLHS]; push_cast; rfl]
  calc ∑ v : ZMod d, (N v : ℝ) ^ 2
      ≤ ∑ v : ZMod d, (K : ℝ) * ∑ u : ZMod d, (r u : ℝ) * (r (v - u) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ hN_sq v
    _ = (K : ℝ) * ∑ u : ZMod d, (r u : ℝ) * ∑ v : ZMod d, (r (v - u) : ℝ) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
    _ = (K : ℝ) * ((∑ u : ZMod d, (r u : ℝ)) * ∑ w : ZMod d, (r w : ℝ) ^ 2) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          congr 1; exact Fintype.sum_equiv (Equiv.subRight u) _ _ fun _ ↦ rfl
    _ = (K : ℝ) ^ 3 + (K : ℝ) ^ 2 * ∑ u : ZMod d, (r u : ℝ) * ((r u : ℝ) - 1) := by
          rw [hrK, hdecomp]; ring

/-! ### 4. Erdős Dyadic Gap Method and Logarithmic Averaging -/

private def divQuotProd (a : ℕ → ℕ) (K k x : ℕ) : ℕ :=
  ∏ m ∈ (Finset.Icc 1 x).filter (fun m ↦ k + m ≤ K), (a (k + m) / a k - 1)

private lemma divQuotProd_pos {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) {K k x : ℕ} (hk : 1 ≤ k) :
    1 ≤ divQuotProd a K k x := by
  refine Finset.one_le_prod fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
  have h2 := two_mul_le_of_lt_of_divSeq hpos hmono hdvd hk (show k < k + m by omega)
  have hq : 2 ≤ a (k + m) / a k := (Nat.le_div_iff_mul_le (hpos k hk)).mpr h2
  omega

private lemma sum_mul_sub_one_le_dyadic_gaps {a : ℕ → ℕ}
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    {K d : ℕ} [NeZero d] (hK : 2 ≤ K) (hcop : d.Coprime (a K)) :
    ∑ u : ZMod d,
        (((Finset.Icc 1 K).filter (fun k ↦ (a k : ZMod d) = u)).card : ℝ) *
          ((((Finset.Icc 1 K).filter (fun k ↦ (a k : ZMod d) = u)).card : ℝ) - 1) ≤
      ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
        (8 * (K : ℝ) / (2 : ℝ) ^ s) *
          (((Finset.Icc 1 K).filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ) := by
  let I := Finset.Icc 1 K
  let C : ZMod d → Finset ℕ := fun u ↦ I.filter (fun k ↦ (a k : ZMod d) = u)
  have hclass : ∀ u : ZMod d,
      ((C u).card : ℝ) * (((C u).card : ℝ) - 1) ≤
        ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
          (8 * (K : ℝ) / (2 : ℝ) ^ s) *
            (((C u).filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ) := by
    intro u
    set r := (C u).card
    by_cases hr : r ≤ 1
    · have h0 : (r : ℝ) * ((r : ℝ) - 1) ≤ 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with h | h <;> simp [h]
      exact h0.trans (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · push Not at hr
      have hr2 : 2 ≤ r := hr
      have hrK : r ≤ K := (Finset.card_filter_le _ _).trans (by simp [I, Nat.card_Icc])
      have hrm1_pos : 0 < r - 1 := by omega
      have hrm1_Rpos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hrm1_pos
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      let e : Fin r ↪o ℕ := (C u).orderEmbOfFin rfl
      let g : Fin (r - 1) → ℕ := fun j ↦ e ⟨j.val + 1, by omega⟩ - e ⟨j.val, by omega⟩
      have hg_pos : ∀ j : Fin (r - 1), 1 ≤ g j := fun j ↦ by
        have := e.strictMono (show (⟨j.val, by omega⟩ : Fin r) < ⟨j.val + 1, by omega⟩ by
          simp [Fin.lt_def])
        dsimp [g]; omega
      have hsum_g : ∑ j : Fin (r - 1), g j ≤ K := by
        let f : ℕ → ℕ := fun j ↦ if h : j + 1 < r then e ⟨j + 1, h⟩ - e ⟨j, by omega⟩ else 0
        have htele : ∀ n : ℕ, (hn : n < r) →
            ∑ j ∈ Finset.range n, f j = e ⟨n, hn⟩ - e ⟨0, by omega⟩ := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [Finset.sum_range_succ, ih (by omega)]
            have hfm : f m = e ⟨m + 1, hm⟩ - e ⟨m, by omega⟩ := by simp [f, hm]
            have h1 : e ⟨0, by omega⟩ ≤ e ⟨m, by omega⟩ := e.monotone (by simp [Fin.le_def])
            have h2 : e ⟨m, by omega⟩ ≤ e ⟨m + 1, hm⟩ := e.monotone (by simp [Fin.le_def])
            omega
        have hsum_eq : ∑ j : Fin (r - 1), g j = e ⟨r - 1, by omega⟩ - e ⟨0, by omega⟩ := by
          calc ∑ j : Fin (r - 1), g j
              = ∑ j : Fin (r - 1), f j.val := Finset.sum_congr rfl fun j _ ↦ by
                  have hj : j.val + 1 < r := by omega
                  simp [f, g, hj]
            _ = ∑ j ∈ Finset.range (r - 1), f j := Fin.sum_univ_eq_sum_range f (r - 1)
            _ = e ⟨r - 1, by omega⟩ - e ⟨0, by omega⟩ := htele (r - 1) (by omega)
        rw [hsum_eq]
        have hleK : e ⟨r - 1, by omega⟩ ≤ K :=
          (mem_Icc.mp (mem_filter.mp ((C u).orderEmbOfFin_mem rfl ⟨r - 1, by omega⟩)).1).2
        omega
      let thresh : ℝ := 2 * (K : ℝ) / ((r - 1 : ℕ) : ℝ)
      let S_good := (Finset.univ : Finset (Fin (r - 1))).filter (fun j ↦ (g j : ℝ) ≤ thresh)
      let S_bad := (Finset.univ : Finset (Fin (r - 1))).filter (fun j ↦ ¬ (g j : ℝ) ≤ thresh)
      have hbad_le : (S_bad.card : ℝ) * thresh ≤ (K : ℝ) := by
        calc (S_bad.card : ℝ) * thresh
            = ∑ _j ∈ S_bad, thresh := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ S_bad, (g j : ℝ) :=
              Finset.sum_le_sum fun j hj ↦ (not_le.mp (mem_filter.mp hj).2).le
          _ ≤ ∑ j : Fin (r - 1), (g j : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
          _ ≤ (K : ℝ) := by exact_mod_cast hsum_g
      have hbad_card : (S_bad.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) / 2 := by
        have h1 : (S_bad.card : ℝ) * (2 * (K : ℝ)) / ((r - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
          simpa [thresh, mul_div_assoc] using hbad_le
        have h2 := (div_le_iff₀ hrm1_Rpos).mp h1
        nlinarith
      have hgood_card : ((r - 1 : ℕ) : ℝ) / 2 ≤ (S_good.card : ℝ) := by
        have htot : S_good.card + S_bad.card = r - 1 := by
          simpa [S_good, S_bad] using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (r - 1)))) (p := fun j ↦ (g j : ℝ) ≤ thresh)
        have htotR : (S_good.card : ℝ) + (S_bad.card : ℝ) = ((r - 1 : ℕ) : ℝ) := by
          exact_mod_cast htot
        linarith
      let q : ℕ := (2 * K) / (r - 1)
      have hq_pos : 0 < q := Nat.div_pos (by omega) hrm1_pos
      set s : ℕ := Nat.log 2 q
      have hs_mem : s ∈ Finset.range (Nat.log 2 (2 * K) + 1) :=
        mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self (2 * K) (r - 1))))
      have h2s_le : (2 : ℝ) ^ s * ((r - 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
        have h1 := Nat.pow_log_le_self 2 hq_pos.ne'
        exact_mod_cast (Nat.mul_le_mul_right (r - 1) h1).trans (Nat.div_mul_le_self (2 * K) (r - 1))
      have hthresh_lt : thresh < (2 ^ (s + 1) : ℕ) := by
        have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
        have h2 : 2 * K < 2 ^ (s + 1) * (r - 1) := by
          simpa [s, Nat.succ_eq_add_one] using (Nat.div_lt_iff_lt_mul hrm1_pos).mp h1
        exact (div_lt_iff₀ hrm1_Rpos).mpr (by exact_mod_cast h2)
      have hgood_le_filt : S_good.card ≤
          ((C u).filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin (r - 1) ↦ e ⟨j.val, by omega⟩) ?_ ?_
        · intro j hj
          have hgj_le : g j ≤ 2 ^ (s + 1) :=
            (Nat.cast_lt.mp ((mem_filter.mp hj).2.trans_lt hthresh_lt)).le
          have he0 := (C u).orderEmbOfFin_mem rfl ⟨j.val, by omega⟩
          have he1 := (C u).orderEmbOfFin_mem rfl ⟨j.val + 1, by omega⟩
          refine mem_filter.mpr ⟨he0, ?_⟩
          have he0_I := (mem_filter.mp he0).1; have he1_I := (mem_filter.mp he1).1
          have hlt := e.strictMono (show (⟨j.val, by omega⟩ : Fin r) < ⟨j.val + 1, by omega⟩ by
            simp [Fin.lt_def])
          have hadd : e ⟨j.val, by omega⟩ + g j = e ⟨j.val + 1, by omega⟩ := by dsimp [g]; omega
          have hg_mem : g j ∈ (Finset.Icc 1 (2 ^ (s + 1))).filter
              (fun m ↦ e ⟨j.val, by omega⟩ + m ≤ K) :=
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hg_pos j, hgj_le⟩, hadd.symm ▸ (mem_Icc.mp he1_I).2⟩
          have hd_sub : d ∣ a (e ⟨j.val + 1, by omega⟩) - a (e ⟨j.val, by omega⟩) := by
            rw [← ZMod.natCast_eq_zero_iff,
              Nat.cast_sub (le_of_le_of_divSeq hmono (mem_Icc.mp he0_I).1 hlt.le),
              (mem_filter.mp he0).2, (mem_filter.mp he1).2, sub_self]
          have hdvd_a := dvd_of_le_of_divSeq hdvd (mem_Icc.mp he0_I).1 hlt.le
          have hmul_sub : a (e ⟨j.val, by omega⟩) *
              (a (e ⟨j.val + 1, by omega⟩) / a (e ⟨j.val, by omega⟩) - 1) =
              a (e ⟨j.val + 1, by omega⟩) - a (e ⟨j.val, by omega⟩) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hdvd_a, mul_one]
          have hcop0 := hcop.coprime_dvd_right
            (dvd_of_le_of_divSeq hdvd (mem_Icc.mp he0_I).1 (mem_Icc.mp he0_I).2)
          have hd_quot : d ∣ a (e ⟨j.val, by omega⟩ + g j) / a (e ⟨j.val, by omega⟩) - 1 := by
            rw [hadd]; exact hcop0.dvd_of_dvd_mul_left (hmul_sub.symm ▸ hd_sub)
          exact hd_quot.trans (Finset.dvd_prod_of_mem _ hg_mem)
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (by simpa using congr_arg Fin.val (e.injective heq))
      have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
      have hterm_le : (r : ℝ) * ((r : ℝ) - 1) ≤
          (8 * (K : ℝ) / (2 : ℝ) ^ s) *
            (((C u).filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ) := by
        have hr_le_2 : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by
          rw [hr_cast]; linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr2]
        have hrm1_le : ((r - 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) / (2 : ℝ) ^ s :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)).mpr (by linarith)
        have hfilt_R : (S_good.card : ℝ) ≤
            (((C u).filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ) := by
          exact_mod_cast hgood_le_filt
        calc (r : ℝ) * ((r : ℝ) - 1)
            = (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by rw [hr_cast]
          _ ≤ (2 * ((r - 1 : ℕ) : ℝ)) * ((r - 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hr_le_2 hrm1_Rpos.le
          _ ≤ (2 * (2 * (K : ℝ) / (2 : ℝ) ^ s)) * (2 * (S_good.card : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrm1_le (by norm_num))
                (by linarith) hrm1_Rpos.le (by positivity)
          _ = (8 * (K : ℝ) / (2 : ℝ) ^ s) * (S_good.card : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hfilt_R (by positivity)
      exact hterm_le.trans (Finset.single_le_sum
        (f := fun s ↦ (8 * (K : ℝ) / (2 : ℝ) ^ s) *
          (((C u).filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ))
        (fun _ _ ↦ by positivity) hs_mem)
  calc ∑ u : ZMod d, ((C u).card : ℝ) * (((C u).card : ℝ) - 1)
      ≤ ∑ u : ZMod d, ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
          (8 * (K : ℝ) / (2 : ℝ) ^ s) *
            (((C u).filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ hclass u
    _ = ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
          (8 * (K : ℝ) / (2 : ℝ) ^ s) *
            ∑ u : ZMod d,
              (((C u).filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = _ := by
          refine Finset.sum_congr rfl fun s _ ↦ congr_arg _ ?_
          have hfib := Finset.sum_card_fiberwise_eq_card_filter
            (I.filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1))))
            Finset.univ (fun k ↦ (a k : ZMod d))
          simp only [mem_univ, Finset.filter_true] at hfib
          have hrew : ∑ u : ZMod d,
              ((C u).filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card =
              (I.filter (fun k ↦ d ∣ divQuotProd a K k (2 ^ (s + 1)))).card := by
            rw [← hfib]; refine Finset.sum_congr rfl fun u _ ↦ congr_arg _ ?_
            ext k; simp only [C, mem_filter]; tauto
          exact_mod_cast hrew

private lemma sum_log_divQuotProd_le {a : ℕ → ℕ}
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    {C₁ : ℝ} {K : ℕ} (hK : 1 ≤ K) (hlogK : Real.log (a K : ℝ) ≤ C₁ * (K : ℝ)) (x : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, Real.log (divQuotProd a K k x : ℝ) ≤
      C₁ * (x : ℝ) ^ 2 * (K : ℝ) := by
  have hlog_nn : ∀ j : ℕ, 1 ≤ j → 0 ≤ Real.log (a j : ℝ) := fun j hj ↦
    Real.log_nonneg (by exact_mod_cast hpos j hj)
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      Real.log (divQuotProd a K k x : ℝ) ≤
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m ↦ k + m ≤ K),
          (Real.log (a (k + m) : ℝ) - Real.log (a k : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    unfold divQuotProd
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
      have hd := dvd_of_le_of_divSeq hdvd hk1 (by omega : k ≤ k + m)
      have hq2 : 2 ≤ a (k + m) / a k :=
        (Nat.le_div_iff_mul_le (hpos k hk1)).mpr
          (two_mul_le_of_lt_of_divSeq hpos hmono hdvd hk1 (by omega))
      have hpos_sub : (0 : ℝ) < ((a (k + m) / a k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < a (k + m) / a k - 1)
      have hle_div : ((a (k + m) / a k - 1 : ℕ) : ℝ) ≤ (a (k + m) : ℝ) / (a k : ℝ) := by
        rw [← Nat.cast_div hd (by exact_mod_cast (hpos k hk1).ne')]
        exact_mod_cast Nat.sub_le _ 1
      calc Real.log ((a (k + m) / a k - 1 : ℕ) : ℝ)
          ≤ Real.log ((a (k + m) : ℝ) / (a k : ℝ)) := Real.log_le_log hpos_sub hle_div
        _ = Real.log (a (k + m) : ℝ) - Real.log (a k : ℝ) :=
            Real.log_div (by exact_mod_cast (hpos (k + m) (by omega)).ne')
              (by exact_mod_cast (hpos k hk1).ne')
    · intro m hm
      have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
      have hq2 : 2 ≤ a (k + m) / a k :=
        (Nat.le_div_iff_mul_le (hpos k hk1)).mpr
          (two_mul_le_of_lt_of_divSeq hpos hmono hdvd hk1 (by omega))
      exact_mod_cast (by omega : a (k + m) / a k - 1 ≠ 0)
  have htele_m : ∀ m ∈ Finset.Icc 1 x,
      ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ k + m ≤ K),
        (Real.log (a (k + m) : ℝ) - Real.log (a k : ℝ)) ≤
        (m : ℝ) * Real.log (a K : ℝ) := by
    intro m _
    by_cases hmK : K < m
    · have hempty : (Finset.Icc 1 K).filter (fun k ↦ k + m ≤ K) = ∅ := by
        ext k; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg m) (hlog_nn K hK)
    · push Not at hmK
      have hfilt : (Finset.Icc 1 K).filter (fun k ↦ k + m ≤ K) = Finset.Icc 1 (K - m) := by
        ext k; simp only [mem_filter, mem_Icc]; omega
      rw [hfilt, Finset.sum_sub_distrib]
      have hshift : ∑ k ∈ Finset.Icc 1 (K - m), Real.log (a (k + m) : ℝ) =
          ∑ j ∈ Finset.Icc (m + 1) K, Real.log (a j : ℝ) :=
        Finset.sum_bij (fun k _ ↦ k + m)
          (fun k hk ↦ by simp only [mem_Icc] at hk ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ by
            simp only [mem_Icc] at hj
            exact ⟨j - m, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hshift]
      set S₁ := Finset.Icc (m + 1) K
      set S₂ := Finset.Icc 1 (K - m)
      have hdiff : ∑ j ∈ S₁, Real.log (a j : ℝ) - ∑ j ∈ S₂, Real.log (a j : ℝ) ≤
          ∑ j ∈ S₁ \ S₂, Real.log (a j : ℝ) := by
        have h1 : ∑ j ∈ S₁ \ S₂, Real.log (a j : ℝ) + ∑ j ∈ S₁ ∩ S₂, Real.log (a j : ℝ) =
            ∑ j ∈ S₁, Real.log (a j : ℝ) := by
          rw [← Finset.sum_union (disjoint_sdiff_inter S₁ S₂), sdiff_union_inter]
        have h2 : ∑ j ∈ S₂ \ S₁, Real.log (a j : ℝ) + ∑ j ∈ S₂ ∩ S₁, Real.log (a j : ℝ) =
            ∑ j ∈ S₂, Real.log (a j : ℝ) := by
          rw [← Finset.sum_union (disjoint_sdiff_inter S₂ S₁), sdiff_union_inter]
        rw [Finset.inter_comm] at h2
        have hnn : 0 ≤ ∑ j ∈ S₂ \ S₁, Real.log (a j : ℝ) :=
          Finset.sum_nonneg fun j hj ↦ hlog_nn j (mem_Icc.mp (mem_sdiff.mp hj).1).1
        linarith
      have hcard_le : (S₁ \ S₂).card ≤ m := by
        have hsub : S₁ \ S₂ ⊆ Finset.Icc (K - m + 1) K := fun j hj ↦ by
          rcases mem_sdiff.mp hj with ⟨h1, h2⟩; simp only [S₁, S₂, mem_Icc] at h1 h2 ⊢; omega
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      calc ∑ j ∈ S₁, Real.log (a j : ℝ) - ∑ j ∈ S₂, Real.log (a j : ℝ)
          ≤ ∑ j ∈ S₁ \ S₂, Real.log (a j : ℝ) := hdiff
        _ ≤ ∑ _j ∈ S₁ \ S₂, Real.log (a K : ℝ) := Finset.sum_le_sum fun j hj ↦ by
            have hj1 : 1 ≤ j := by have := (mem_Icc.mp (mem_sdiff.mp hj).1).1; omega
            exact Real.log_le_log (by exact_mod_cast hpos j hj1)
              (by exact_mod_cast le_of_le_of_divSeq hmono hj1 (mem_Icc.mp (mem_sdiff.mp hj).1).2)
        _ = ((S₁ \ S₂).card : ℝ) * Real.log (a K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * Real.log (a K : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hlog_nn K hK)
  calc ∑ k ∈ Finset.Icc 1 K, Real.log (divQuotProd a K k x : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ (Finset.Icc 1 x).filter (fun m ↦ k + m ≤ K),
          (Real.log (a (k + m) : ℝ) - Real.log (a k : ℝ)) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ Finset.Icc 1 x, ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ k + m ≤ K),
          (Real.log (a (k + m) : ℝ) - Real.log (a k : ℝ)) := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    _ ≤ ∑ m ∈ Finset.Icc 1 x, (m : ℝ) * Real.log (a K : ℝ) := Finset.sum_le_sum htele_m
    _ ≤ ∑ _m ∈ Finset.Icc 1 x, (x : ℝ) * (C₁ * (K : ℝ)) := Finset.sum_le_sum fun m hm ↦
          mul_le_mul (by exact_mod_cast (mem_Icc.mp hm).2) hlogK (hlog_nn K hK) (Nat.cast_nonneg x)
    _ = C₁ * (x : ℝ) ^ 2 * (K : ℝ) := by
          simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring

private lemma sum_sqrt_sqrt_le {I : Finset ℕ} {y : ℕ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hy : ∀ k ∈ I, 0 ≤ y k)
    (hsum : ∑ k ∈ I, y k ≤ (I.card : ℝ) * A) :
    ∑ k ∈ I, Real.sqrt (Real.sqrt (y k)) ≤ (I.card : ℝ) * Real.sqrt (Real.sqrt A) := by
  have h1 : ∑ k ∈ I, Real.sqrt (y k) ≤ (I.card : ℝ) * Real.sqrt A := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := I) (f := fun k ↦ Real.sqrt (y k))
    rw [Finset.sum_congr rfl fun k hk ↦ Real.sq_sqrt (hy k hk)] at hcs
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (∑ k ∈ I, Real.sqrt (y k)) ^ 2
        ≤ (I.card : ℝ) * ∑ k ∈ I, y k := hcs
      _ ≤ (I.card : ℝ) * ((I.card : ℝ) * A) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ = ((I.card : ℝ) * Real.sqrt A) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA]; ring
  have hcs2 := sq_sum_le_card_mul_sum_sq (s := I) (f := fun k ↦ Real.sqrt (Real.sqrt (y k)))
  rw [Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Real.sqrt_nonneg _)] at hcs2
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (∑ k ∈ I, Real.sqrt (Real.sqrt (y k))) ^ 2
      ≤ (I.card : ℝ) * ∑ k ∈ I, Real.sqrt (y k) := hcs2
    _ ≤ (I.card : ℝ) * ((I.card : ℝ) * Real.sqrt A) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = ((I.card : ℝ) * Real.sqrt (Real.sqrt A)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg A)]; ring

private lemma sum_sqrt_two_pow_div_le (N : ℕ) :
    ∑ s ∈ Finset.range N, Real.sqrt ((2 ^ (s + 1) : ℕ) : ℝ) / (2 : ℝ) ^ s ≤
      4 * Real.sqrt 2 := by
  set r : ℝ := (Real.sqrt 2)⁻¹
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_nn : 0 ≤ r := by positivity
  have h43 : (4 : ℝ) / 3 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr_lt : r < 3 / 4 := by
    dsimp [r]; rw [inv_lt_comm₀ hsqrt2_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith
  have hsqrt_pow : ∀ s : ℕ, Real.sqrt ((2 : ℝ) ^ s) = Real.sqrt 2 ^ s := by
    intro s; induction s with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  have hterm : ∀ s : ℕ, Real.sqrt ((2 ^ (s + 1) : ℕ) : ℝ) / (2 : ℝ) ^ s =
      Real.sqrt 2 * r ^ s := by
    intro s
    have hpow : ((2 ^ (s + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ s := by push_cast; ring
    rw [hpow, Real.sqrt_mul (by norm_num), hsqrt_pow]
    have h2s : (2 : ℝ) ^ s = (Real.sqrt 2 ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [h2s]; dsimp [r]; rw [inv_pow]
    have hne : Real.sqrt 2 ^ s ≠ 0 := pow_ne_zero s hsqrt2_pos.ne'
    field_simp [hne]
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom : ∑ s ∈ Finset.range N, r ^ s ≤ 4 := by
    have h1 : (∑ s ∈ Finset.range N, r ^ s) * (1 - r) = 1 - r ^ N := by
      have := geom_sum_mul_neg r N; linarith
    have h2 : (∑ s ∈ Finset.range N, r ^ s) * (1 - r) ≤ 1 := by
      rw [h1]; linarith [pow_nonneg hr_nn N]
    nlinarith [Finset.sum_nonneg (s := Finset.range N) (fun s _ ↦ pow_nonneg hr_nn s)]
  nlinarith

/-! ### 5. Main Off-Diagonal Prime-Product Averaging Theorem -/

/-- Uniform $O_{C, C_1, C_2}(K^4)$ averaging bound for
$\prod_{p \mid |a_{k_2} + a_{l_2} - a_{k_1} - a_{l_1}|} (1 + C / p)$ over all off-diagonal
quadruples $(k_1, l_1, k_2, l_2) \in [1, K]^4$ along a strictly increasing positive divisibility
sequence with $(\log a_k) / k \le C_1$ and $\sum_{d \mid a_k} 1 / d \le C_2$. -/
theorem exists_sum_quadruples_prod_one_add_div_prime_le
    {C C₁ C₂ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (a : ℕ → ℕ),
        (∀ k : ℕ, 1 ≤ k → 0 < a k) →
        (∀ k : ℕ, 1 ≤ k → a k < a (k + 1)) →
        (∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1)) →
        (∀ k : ℕ, 1 ≤ k → Real.log (a k : ℝ) / (k : ℝ) ≤ C₁) →
        (∀ k : ℕ, 1 ≤ k → Nat.divisorRecipSum (a k) ≤ C₂) →
        ∀ K : ℕ, 2 ≤ K →
          ∑ t ∈ ((Finset.Icc 1 K ×ˢ Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K)).filter
              (fun t ↦ a t.1.1 + a t.1.2 ≠ a t.2.1 + a t.2.2),
            ∏ p ∈ ((a t.2.1 + a t.2.2 : ℤ) - (a t.1.1 + a t.1.2 : ℤ)).natAbs.primeFactors,
              (1 + C / (p : ℝ)) ≤ M * (K : ℝ) ^ 4 := by
  let E₁ : ℝ := Real.exp (C * C₂)
  let E₂ : ℝ := Real.exp (C * (1 / 2 + C₁ / Real.log 2))
  let E₃ : ℝ := Real.exp (23 * C) * (C + 1) ^ C
  let B : ℝ := Real.exp (23 * C + C / Real.log 2) * (4 * (C + 1)) ^ C * 2
  let M : ℝ := E₁ * E₂ * (E₃ + 32 * Real.sqrt 2 * B * Real.sqrt (Real.sqrt (1 + C₁)))
  have hB_pos : 0 < B :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) C)) (by norm_num)
  have hM_pos : 0 < M := by
    have hE₁ : 0 < E₁ := lt_of_lt_of_le zero_lt_one (Real.one_le_exp (mul_nonneg hC hC₂))
    have hE₃ : 0 < E₃ := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) C)
    have hsq : 0 < Real.sqrt (Real.sqrt (1 + C₁)) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    exact mul_pos (mul_pos hE₁ (Real.exp_pos _)) (by positivity)
  refine ⟨M, hM_pos, fun a hpos hmono hdvd hgrowth hdiv K hK ↦ ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have haK_pos : 0 < a K := hpos K hK1
  have hlog_aK : Real.log (a K : ℝ) ≤ C₁ * (K : ℝ) := (div_le_iff₀ hK_pos).mp (hgrowth K hK1)
  have haK_le_exp : (a K : ℝ) ≤ Real.exp (C₁ * (K : ℝ)) := by
    have haK_Rpos : (0 : ℝ) < (a K : ℝ) := by exact_mod_cast haK_pos
    rw [← Real.exp_log haK_Rpos]; exact Real.exp_le_exp.mpr hlog_aK
  let I := Finset.Icc 1 K
  let T := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter fun t ↦ a t.1.1 + a t.1.2 ≠ a t.2.1 + a t.2.2
  let m : (ℕ × ℕ) × (ℕ × ℕ) → ℕ :=
    fun t ↦ ((a t.2.1 + a t.2.2 : ℤ) - (a t.1.1 + a t.1.2 : ℤ)).natAbs
  let S_P : Finset ℕ := (Nat.primesLE K).filter (fun p ↦ ¬ p ∣ a K)
  have hSP_prime : ∀ p ∈ S_P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hm_pos : ∀ t ∈ T, 1 ≤ m t := fun t ht ↦ by
    have hne : m t ≠ 0 := by
      intro h0
      dsimp [m] at h0
      rw [Int.natAbs_eq_zero, sub_eq_zero] at h0
      exact (mem_filter.mp ht).2 (by exact_mod_cast h0.symm)
    omega
  -- Step 1 & 2: peel off primes dividing a K and primes > K
  have hpeel : ∀ t ∈ T,
      ∏ p ∈ (m t).primeFactors, (1 + C / (p : ℝ)) ≤
        E₁ * E₂ * ∏ p ∈ S_P.filter (· ∣ m t), (1 + C / (p : ℝ)) := by
    intro t ht
    rcases mem_product.mp (mem_filter.mp ht).1 with ⟨h1, h2⟩
    rcases mem_product.mp h1 with ⟨hk₁, hl₁⟩; rcases mem_product.mp h2 with ⟨hk₂, hl₂⟩
    have hm_le_2aK : m t ≤ 2 * a K := by
      have := le_of_le_of_divSeq hmono (mem_Icc.mp hk₁).1 (mem_Icc.mp hk₁).2
      have := le_of_le_of_divSeq hmono (mem_Icc.mp hl₁).1 (mem_Icc.mp hl₁).2
      have := le_of_le_of_divSeq hmono (mem_Icc.mp hk₂).1 (mem_Icc.mp hk₂).2
      have := le_of_le_of_divSeq hmono (mem_Icc.mp hl₂).1 (mem_Icc.mp hl₂).2
      dsimp [m]; omega
    have hm_le_exp : (m t : ℝ) ≤ 2 * Real.exp (C₁ * (K : ℝ)) :=
      (by exact_mod_cast hm_le_2aK : (m t : ℝ) ≤ 2 * (a K : ℝ)).trans (by linarith)
    rw [← Finset.prod_filter_mul_prod_filter_not (m t).primeFactors (· ∣ a K),
      ← Finset.prod_filter_mul_prod_filter_not ((m t).primeFactors.filter (fun p ↦ ¬ p ∣ a K))
        (· ≤ K)]
    have hmid_eq : ((m t).primeFactors.filter (fun p ↦ ¬ p ∣ a K)).filter (· ≤ K) =
        S_P.filter (· ∣ m t) := by
      ext p; simp only [S_P, mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
      have hne0 : m t ≠ 0 := by have := hm_pos t ht; omega
      tauto
    have hbig_sub : ((m t).primeFactors.filter (fun p ↦ ¬ p ∣ a K)).filter (fun p ↦ ¬ p ≤ K) ⊆
        (m t).primeFactors.filter (fun p ↦ K < p) := fun p hp ↦ by
      simp only [mem_filter] at hp ⊢; exact ⟨hp.1.1, not_le.mp hp.2⟩
    have hb1 := prod_one_add_div_prime_dvd_le (m := m t) hC haK_pos (hdiv K hK1)
    have hb2 : ∏ p ∈ ((m t).primeFactors.filter (fun p ↦ ¬ p ∣ a K)).filter (fun p ↦ ¬ p ≤ K),
        (1 + C / (p : ℝ)) ≤ E₂ :=
      (prod_le_prod_of_subset_one_add hbig_sub hC).trans
        (prod_one_add_div_prime_gt_le hC hC₁ hK (hm_pos t ht) hm_le_exp)
    rw [hmid_eq]
    calc _ = (∏ p ∈ (m t).primeFactors.filter (· ∣ a K), (1 + C / (p : ℝ))) *
              (∏ p ∈ ((m t).primeFactors.filter (fun p ↦ ¬ p ∣ a K)).filter (fun p ↦ ¬ p ≤ K),
                (1 + C / (p : ℝ))) *
              (∏ p ∈ S_P.filter (· ∣ m t), (1 + C / (p : ℝ))) := by ring
      _ ≤ (E₁ * E₂) * ∏ p ∈ S_P.filter (· ∣ m t), (1 + C / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hb1 hb2 (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le)
              (Finset.prod_nonneg fun _ _ ↦ by positivity)
  -- Step 3–6: expand over squarefree subsets A ⊆ S_P, apply Young's inequality and dyadic gaps
  have hmain : ∑ t ∈ T, ∏ p ∈ S_P.filter (· ∣ m t), (1 + C / (p : ℝ)) ≤
      (E₃ + 32 * Real.sqrt 2 * B * Real.sqrt (Real.sqrt (1 + C₁))) * (K : ℝ) ^ 4 := by
    let w : Finset ℕ → ℝ := fun A ↦ ∏ p ∈ A, (C / (p : ℝ))
    let dOf : Finset ℕ → ℕ := fun A ↦ ∏ p ∈ A, p
    have hw_nn : ∀ A : Finset ℕ, 0 ≤ w A := fun A ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    have hdOf_pos : ∀ A ∈ S_P.powerset, 0 < dOf A := fun A hA ↦
      Finset.prod_pos fun p hp ↦ (hSP_prime p (mem_powerset.mp hA hp)).pos
    have hdOf_cop : ∀ A ∈ S_P.powerset, (dOf A).Coprime (a K) := fun A hA ↦
      Nat.Coprime.prod_left fun p hp ↦
        (hSP_prime p (mem_powerset.mp hA hp)).coprime_iff_not_dvd.mpr
          (mem_filter.mp (mem_powerset.mp hA hp)).2
    have hswap : ∑ t ∈ T, ∏ p ∈ S_P.filter (· ∣ m t), (1 + C / (p : ℝ)) =
        ∑ A ∈ S_P.powerset, w A * ((T.filter (fun t ↦ dOf A ∣ m t)).card : ℝ) := by
      have hexp : ∀ t ∈ T, ∏ p ∈ S_P.filter (· ∣ m t), (1 + C / (p : ℝ)) =
          ∑ A ∈ S_P.powerset, if dOf A ∣ m t then w A else 0 := fun t _ ↦ by
        rw [prod_one_add_eq_sum_powerset_dvd hSP_prime (m t) C, Finset.sum_filter]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hperA : ∀ A ∈ S_P.powerset,
        ((T.filter (fun t ↦ dOf A ∣ m t)).card : ℝ) ≤
          (K : ℝ) ^ 3 + (K : ℝ) ^ 2 *
            ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
              (8 * (K : ℝ) / (2 : ℝ) ^ s) *
                ((I.filter (fun k ↦ dOf A ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ) := by
      intro A hA
      have hne0 : NeZero (dOf A) := ⟨(hdOf_pos A hA).ne'⟩
      have hcard_le : ((T.filter (fun t ↦ dOf A ∣ m t)).card : ℝ) ≤
          ((((I ×ˢ I) ×ˢ (I ×ˢ I)).filter (fun t ↦ dOf A ∣ m t)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have hyoung := card_quadruples_dvd_le a K (dOf A)
      have hgap := sum_mul_sub_one_le_dyadic_gaps hmono hdvd hK (hdOf_cop A hA)
      exact hcard_le.trans (hyoung.trans (by gcongr))
    have hstep5 : ∑ A ∈ S_P.powerset, w A * (K : ℝ) ^ 3 ≤ E₃ * (K : ℝ) ^ 4 := by
      rw [← Finset.sum_mul, show ∑ A ∈ S_P.powerset, w A = ∏ p ∈ S_P, (1 + C / (p : ℝ)) by
        simpa [w, add_comm] using
          (Finset.prod_add (fun p : ℕ ↦ C / (p : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) S_P).symm]
      have hle : ∏ p ∈ S_P, (1 + C / (p : ℝ)) ≤ E₃ * (K : ℝ) :=
        (prod_le_prod_of_subset_one_add (Finset.filter_subset _ _) hC).trans
          (prod_one_add_div_primesLE_le hC hK)
      calc (∏ p ∈ S_P, (1 + C / (p : ℝ))) * (K : ℝ) ^ 3
          ≤ (E₃ * (K : ℝ)) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = E₃ * (K : ℝ) ^ 4 := by ring
    have hstep6 : ∑ A ∈ S_P.powerset, w A * ((K : ℝ) ^ 2 *
          ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
            (8 * (K : ℝ) / (2 : ℝ) ^ s) *
              ((I.filter (fun k ↦ dOf A ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ)) ≤
        32 * Real.sqrt 2 * B * Real.sqrt (Real.sqrt (1 + C₁)) * (K : ℝ) ^ 4 := by
      have hrearr :
          ∑ A ∈ S_P.powerset, w A * ((K : ℝ) ^ 2 *
            ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
              (8 * (K : ℝ) / (2 : ℝ) ^ s) *
                ((I.filter (fun k ↦ dOf A ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ)) =
          8 * (K : ℝ) ^ 3 * ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
            (1 / (2 : ℝ) ^ s) * ∑ k ∈ I,
              ∑ A ∈ S_P.powerset.filter (fun A ↦ dOf A ∣ divQuotProd a K k (2 ^ (s + 1))),
                w A := by
        have h1 : ∀ A ∈ S_P.powerset,
            w A * ((K : ℝ) ^ 2 *
              ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
                (8 * (K : ℝ) / (2 : ℝ) ^ s) *
                  ((I.filter (fun k ↦ dOf A ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ)) =
            ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
              (8 * (K : ℝ) ^ 3 * (1 / (2 : ℝ) ^ s)) *
                ∑ k ∈ I, if dOf A ∣ divQuotProd a K k (2 ^ (s + 1)) then w A else 0 := by
          intro A _; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.mul_sum, mul_assoc]
        congr 1; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
      rw [hrearr]
      have hpers : ∀ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
          ∑ k ∈ I,
            ∑ A ∈ S_P.powerset.filter (fun A ↦ dOf A ∣ divQuotProd a K k (2 ^ (s + 1))), w A ≤
          B * (K : ℝ) * Real.sqrt (Real.sqrt (1 + C₁)) *
            Real.sqrt ((2 ^ (s + 1) : ℕ) : ℝ) := by
        intro s _
        set x : ℕ := 2 ^ (s + 1)
        have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.one_le_pow (s + 1) 2 (by norm_num)
        have hinner : ∀ k ∈ I,
            ∑ A ∈ S_P.powerset.filter (fun A ↦ dOf A ∣ divQuotProd a K k x), w A ≤
              B * Real.sqrt (Real.sqrt (1 + Real.log (divQuotProd a K k x : ℝ))) := by
          intro k hk
          have hQpos : 1 ≤ divQuotProd a K k x :=
            divQuotProd_pos hpos hmono hdvd (mem_Icc.mp hk).1
          rw [← prod_one_add_eq_sum_powerset_dvd hSP_prime (divQuotProd a K k x) C]
          have hsub : S_P.filter (· ∣ divQuotProd a K k x) ⊆ (divQuotProd a K k x).primeFactors :=
            fun p hp ↦ Nat.mem_primeFactors.mpr
              ⟨hSP_prime p (mem_filter.mp hp).1, (mem_filter.mp hp).2, by omega⟩
          exact (prod_le_prod_of_subset_one_add hsub hC).trans
            (prod_one_add_div_primeFactors_le_sqrt_sqrt hC hQpos)
        have hIcard : (I.card : ℝ) = (K : ℝ) := by simp [I, Nat.card_Icc]
        have hsum_y : ∑ k ∈ I, (1 + Real.log (divQuotProd a K k x : ℝ)) ≤
            (I.card : ℝ) * ((1 + C₁) * (x : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hIcard]
          have hlog := sum_log_divQuotProd_le hpos hmono hdvd hK1 hlog_aK x
          have : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hcs := sum_sqrt_sqrt_le (I := I)
          (y := fun k ↦ 1 + Real.log (divQuotProd a K k x : ℝ))
          (A := (1 + C₁) * (x : ℝ) ^ 2) (by positivity)
          (fun k hk ↦ by
            have hQ1 : (1 : ℝ) ≤ (divQuotProd a K k x : ℝ) := by
              exact_mod_cast divQuotProd_pos hpos hmono hdvd (mem_Icc.mp hk).1
            linarith [Real.log_nonneg hQ1]) hsum_y
        rw [hIcard, Real.sqrt_mul (by linarith), Real.sqrt_sq (Nat.cast_nonneg x),
          Real.sqrt_mul (Real.sqrt_nonneg _)] at hcs
        calc ∑ k ∈ I, ∑ A ∈ S_P.powerset.filter (fun A ↦ dOf A ∣ divQuotProd a K k x), w A
            ≤ ∑ k ∈ I, B * Real.sqrt (Real.sqrt (1 + Real.log (divQuotProd a K k x : ℝ))) :=
                Finset.sum_le_sum hinner
          _ = B * ∑ k ∈ I, Real.sqrt (Real.sqrt (1 + Real.log (divQuotProd a K k x : ℝ))) :=
                (Finset.mul_sum _ _ _).symm
          _ ≤ B * ((K : ℝ) * (Real.sqrt (Real.sqrt (1 + C₁)) * Real.sqrt (x : ℝ))) :=
                mul_le_mul_of_nonneg_left hcs hB_pos.le
          _ = B * (K : ℝ) * Real.sqrt (Real.sqrt (1 + C₁)) * Real.sqrt (x : ℝ) := by ring
      calc 8 * (K : ℝ) ^ 3 * ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
              (1 / (2 : ℝ) ^ s) * ∑ k ∈ I,
                ∑ A ∈ S_P.powerset.filter (fun A ↦ dOf A ∣ divQuotProd a K k (2 ^ (s + 1))), w A
          ≤ 8 * (K : ℝ) ^ 3 * ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
              (1 / (2 : ℝ) ^ s) *
                (B * (K : ℝ) * Real.sqrt (Real.sqrt (1 + C₁)) *
                  Real.sqrt ((2 ^ (s + 1) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun s hs ↦
                  mul_le_mul_of_nonneg_left (hpers s hs) (by positivity))
                (by positivity)
        _ = 8 * B * Real.sqrt (Real.sqrt (1 + C₁)) * (K : ℝ) ^ 4 *
              ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
                Real.sqrt ((2 ^ (s + 1) : ℕ) : ℝ) / (2 : ℝ) ^ s := by
              have hpull : ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
                  (1 / (2 : ℝ) ^ s) *
                    (B * (K : ℝ) * Real.sqrt (Real.sqrt (1 + C₁)) *
                      Real.sqrt ((2 ^ (s + 1) : ℕ) : ℝ)) =
                  (B * (K : ℝ) * Real.sqrt (Real.sqrt (1 + C₁))) *
                    ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
                      Real.sqrt ((2 ^ (s + 1) : ℕ) : ℝ) / (2 : ℝ) ^ s := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [hpull]; ring
        _ ≤ 8 * B * Real.sqrt (Real.sqrt (1 + C₁)) * (K : ℝ) ^ 4 * (4 * Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left (sum_sqrt_two_pow_div_le _) (by positivity)
        _ = 32 * Real.sqrt 2 * B * Real.sqrt (Real.sqrt (1 + C₁)) * (K : ℝ) ^ 4 := by ring
    rw [hswap]
    calc ∑ A ∈ S_P.powerset, w A * ((T.filter (fun t ↦ dOf A ∣ m t)).card : ℝ)
        ≤ ∑ A ∈ S_P.powerset, w A * ((K : ℝ) ^ 3 + (K : ℝ) ^ 2 *
            ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
              (8 * (K : ℝ) / (2 : ℝ) ^ s) *
                ((I.filter (fun k ↦ dOf A ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ)) :=
            Finset.sum_le_sum fun A hA ↦ mul_le_mul_of_nonneg_left (hperA A hA) (hw_nn A)
      _ = (∑ A ∈ S_P.powerset, w A * (K : ℝ) ^ 3) +
            ∑ A ∈ S_P.powerset, w A * ((K : ℝ) ^ 2 *
              ∑ s ∈ Finset.range (Nat.log 2 (2 * K) + 1),
                (8 * (K : ℝ) / (2 : ℝ) ^ s) *
                  ((I.filter (fun k ↦ dOf A ∣ divQuotProd a K k (2 ^ (s + 1)))).card : ℝ)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
      _ ≤ E₃ * (K : ℝ) ^ 4 +
            32 * Real.sqrt 2 * B * Real.sqrt (Real.sqrt (1 + C₁)) * (K : ℝ) ^ 4 :=
            add_le_add hstep5 hstep6
      _ = (E₃ + 32 * Real.sqrt 2 * B * Real.sqrt (Real.sqrt (1 + C₁))) * (K : ℝ) ^ 4 := by ring
  calc ∑ t ∈ T, ∏ p ∈ (m t).primeFactors, (1 + C / (p : ℝ))
      ≤ ∑ t ∈ T, E₁ * E₂ * ∏ p ∈ S_P.filter (· ∣ m t), (1 + C / (p : ℝ)) :=
          Finset.sum_le_sum hpeel
    _ = E₁ * E₂ * ∑ t ∈ T, ∏ p ∈ S_P.filter (· ∣ m t), (1 + C / (p : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ E₁ * E₂ * ((E₃ + 32 * Real.sqrt 2 * B * Real.sqrt (Real.sqrt (1 + C₁))) * (K : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hmain (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = M * (K : ℝ) ^ 4 := by dsimp [M]; ring

end PaperLib.NumberTheory.RomanoffSumset
