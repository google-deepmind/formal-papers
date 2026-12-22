module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-!
# Multinomial Lucas' Theorem and Binary Carryless Addition

This module extends `Mathlib.Data.Nat.Choose.Lucas` and `Mathlib.Data.Nat.Choose.Multinomial`
with Chao and Zhang's multinomial Lucas theorem modulo a prime `p`, the prime non-divisibility
carryless criterion, and binary carryless addition `Nat.CarrylessAddLe` with its multinomial
modulo-$2$ characterizations, radix-$2^k$ splitting, and exact counting formulas.

## Main declarations

- Fixed-sum multinomial coefficients: `Nat.multinomialOf`, `Nat.multinomialOf_def`,
  `Nat.multinomialOf_eq_multinomial`, `Nat.multinomialOf_eq_zero`, `Nat.multinomialOf_self`,
  `Nat.multinomialOf_pos_iff`, `Nat.multinomialOf_ne_zero_iff`, `Nat.multinomialOf_empty`,
  `Nat.multinomialOf_singleton`, `Nat.multinomialOf_congr`.
- Multinomial Lucas' theorem and carryless criterion: `Nat.multinomial_modEq_choose_mul`,
  `Nat.multinomial_modEq_multinomialOf_mul`,
  `Nat.multinomial_modEq_multinomialOf_mul_prod_range`,
  `Nat.multinomial_modEq_prod_range_multinomial`,
  `Nat.multinomialOf_modEq_prod_range_multinomial`,
  `Nat.multinomialOf_modEq_prod_range_multinomial_of_carryless`,
  `Nat.not_dvd_multinomialOf_iff_forall_sum_div_mod_eq`,
  `Nat.not_dvd_multinomial_iff_forall_sum_div_mod_lt`.
- Binary carryless dominance and modulo-$2$ / counting API: `Nat.CarrylessAddLe`,
  `Nat.carrylessAddLe_def`, `Nat.carrylessAddLe_iff`, `Nat.instDecidableCarrylessAddLe`,
  `Nat.carrylessAddLe_iff_testBit`, `Nat.carrylessAddLe_iff_bitwise`, `Nat.carrylessAddLe_comm`,
  `Nat.CarrylessAddLe.symm`, `Nat.carrylessAddLe_zero_left`, `Nat.carrylessAddLe_zero_right`,
  `Nat.CarrylessAddLe.testBit_eq_false_of_left`, `Nat.CarrylessAddLe.testBit_eq_true_of_left`,
  `Nat.CarrylessAddLe.testBit_eq_true_of_right`, `Nat.carrylessAddLe_le`,
  `Nat.CarrylessAddLe.add_le`, `Nat.CarrylessAddLe.left_le`, `Nat.CarrylessAddLe.right_le`,
  `Nat.CarrylessAddLe.lt_two_pow_left`, `Nat.CarrylessAddLe.lt_two_pow_right`,
  `Nat.carrylessAddLe_iff_multinomial_mod_two`, `Nat.carrylessAddLe_iff_multinomialOf_mod_two`,
  `Nat.carrylessAddLe_iff_multinomialOf_two_pow_sub_one_mod_two`,
  `Nat.carrylessAddLe_iff_multinomial_two_pow_sub_one_mod_two`,
  `Nat.carrylessAddLe_split_two_pow`, `Nat.card_carrylessAddLe_eq_three_pow`,
  `Nat.card_carrylessAddLe_sum_pow_two`.
- Non-vacuity and sharpness witnesses: `Nat.multinomialOf_lucas_witness`,
  `Nat.multinomial_carry_vanishing_witness`, `Nat.carrylessAddLe_witness`,
  `Nat.not_carrylessAddLe_carry_witness`.

## References

* Haihua Deng, Hexiang Huang, Guobiao Weng, Qing Xiang, *The BCH Family of Storage Codes on
  Triangle-Free Graphs is of Unit Rate*, arXiv:2310.04820 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Finset

namespace Nat

/-! ### Fixed-Sum Multinomial Coefficients -/

/-- The fixed-sum multinomial coefficient: `Nat.multinomial s f` if `∑ i ∈ s, f i = n`, and `0`
otherwise. -/
def multinomialOf {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℕ) : ℕ :=
  if ∑ i ∈ s, f i = n then multinomial s f else 0

/-- Definitional expansion of `Nat.multinomialOf`. -/
theorem multinomialOf_def {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℕ) :
    multinomialOf s n f = if ∑ i ∈ s, f i = n then multinomial s f else 0 := by rfl

/-- Evaluation of `Nat.multinomialOf` when the index sum equals `n`. -/
@[simp] theorem multinomialOf_eq_multinomial {ι : Type*} {s : Finset ι} {n : ℕ} {f : ι → ℕ}
    (h : ∑ i ∈ s, f i = n) : multinomialOf s n f = multinomial s f := by
  rw [multinomialOf_def, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]

/-- Vanishing of `Nat.multinomialOf` when the index sum differs from `n`. -/
@[simp] theorem multinomialOf_eq_zero {ι : Type*} {s : Finset ι} {n : ℕ} {f : ι → ℕ}
    (h : ∑ i ∈ s, f i ≠ n) : multinomialOf s n f = 0 := by
  rw [multinomialOf_def, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

/-- Evaluating `Nat.multinomialOf` at `∑ i ∈ s, f i` recovers `Nat.multinomial s f`. -/
theorem multinomialOf_self {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    multinomialOf s (∑ i ∈ s, f i) f = multinomial s f := multinomialOf_eq_multinomial rfl

/-- Positivity of `Nat.multinomialOf` holds if and only if `∑ i ∈ s, f i = n`. -/
theorem multinomialOf_pos_iff {ι : Type*} {s : Finset ι} {n : ℕ} {f : ι → ℕ} :
    0 < multinomialOf s n f ↔ ∑ i ∈ s, f i = n := by
  by_cases h : ∑ i ∈ s, f i = n <;> simp [h, multinomial_pos]

/-- Nonvanishing of `Nat.multinomialOf` holds if and only if `∑ i ∈ s, f i = n`. -/
theorem multinomialOf_ne_zero_iff {ι : Type*} {s : Finset ι} {n : ℕ} {f : ι → ℕ} :
    multinomialOf s n f ≠ 0 ↔ ∑ i ∈ s, f i = n := by
  rw [← Nat.pos_iff_ne_zero, multinomialOf_pos_iff]

/-- Evaluation of `Nat.multinomialOf` on the empty `Finset`. -/
@[simp] theorem multinomialOf_empty {ι : Type*} (n : ℕ) (f : ι → ℕ) :
    multinomialOf (∅ : Finset ι) n f = if n = 0 then 1 else 0 := by
  rw [multinomialOf_def, Finset.sum_empty, multinomial_empty]; simp only [eq_comm]

/-- Evaluation of `Nat.multinomialOf` on a singleton `Finset`. -/
@[simp] theorem multinomialOf_singleton {ι : Type*} (a : ι) (n : ℕ) (f : ι → ℕ) :
    multinomialOf {a} n f = if f a = n then 1 else 0 := by
  rw [multinomialOf_def, Finset.sum_singleton, multinomial_singleton]

/-- Congruence of `Nat.multinomialOf` under functions agreeing on `s`. -/
theorem multinomialOf_congr {ι : Type*} {s : Finset ι} {n : ℕ} {f g : ι → ℕ}
    (h : ∀ a ∈ s, f a = g a) : multinomialOf s n f = multinomialOf s n g := by
  rw [multinomialOf_def, multinomialOf_def, Finset.sum_congr rfl h, multinomial_congr h]

/-! ### Multinomial Lucas' Theorem -/

/-- One-step binomial peeling congruence modulo a prime `p` for
`Nat.multinomial (s.cons a ha) f`. -/
theorem multinomial_modEq_choose_mul {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    {a : ι} (ha : a ∉ s) (f : ι → ℕ) :
    multinomial (s.cons a ha) f ≡
      ((f a + ∑ i ∈ s, f i) % p).choose (f a % p) *
        ((f a + ∑ i ∈ s, f i) / p).choose (f a / p) * multinomial s f [MOD p] := by
  rw [multinomial_cons]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat.mul_right (multinomial s f)

private lemma sum_eq_sum_mod_add_mul_sum_div (p : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i = (∑ i ∈ s, f i % p) + p * ∑ i ∈ s, f i / p := by
  calc ∑ i ∈ s, f i = ∑ i ∈ s, (f i % p + p * (f i / p)) :=
        Finset.sum_congr rfl fun i _ ↦ (Nat.mod_add_div (f i) p).symm
    _ = (∑ i ∈ s, f i % p) + p * ∑ i ∈ s, f i / p := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

private lemma add_sum_eq_mod_add_mul_div (p : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (a : ι) : f a + ∑ i ∈ s, f i =
      (f a % p + ∑ i ∈ s, f i % p) + p * (f a / p + ∑ i ∈ s, f i / p) := by
  conv_lhs => rw [← Nat.mod_add_div (f a) p, sum_eq_sum_mod_add_mul_sum_div p s f]
  ring

private lemma multinomial_modEq_mul_of_sum_mod_lt {p : ℕ} [hp : Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hmod : ∑ i ∈ s, f i % p < p) :
    multinomial s f ≡
      multinomial s (fun i ↦ f i % p) * multinomial s (fun i ↦ f i / p) [MOD p] := by
  induction s using Finset.cons_induction with
  | empty => simp [Nat.ModEq.refl]
  | cons a s ha ih =>
    have hp0 : 0 < p := hp.out.pos
    rw [Finset.sum_cons] at hmod
    have ih' := ih (lt_of_le_of_lt (Nat.le_add_left _ _) hmod)
    have hsum_eq := add_sum_eq_mod_add_mul_div p s f a
    have htop_mod : (f a + ∑ i ∈ s, f i) % p = f a % p + ∑ i ∈ s, f i % p := by
      rw [hsum_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod]
    have htop_div : (f a + ∑ i ∈ s, f i) / p = f a / p + ∑ i ∈ s, f i / p := by
      rw [hsum_eq, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hmod, Nat.zero_add]
    have hcong := (multinomial_modEq_choose_mul s ha f).trans (Nat.ModEq.mul_left _ ih')
    rw [htop_mod, htop_div] at hcong
    rw [multinomial_cons (f := fun i ↦ f i % p) ha, multinomial_cons (f := fun i ↦ f i / p) ha]
    have hrearr :
        (f a % p + ∑ i ∈ s, f i % p).choose (f a % p) *
            (f a / p + ∑ i ∈ s, f i / p).choose (f a / p) *
            (multinomial s (fun i ↦ f i % p) * multinomial s (fun i ↦ f i / p)) =
          (f a % p + ∑ i ∈ s, f i % p).choose (f a % p) * multinomial s (fun i ↦ f i % p) *
            ((f a / p + ∑ i ∈ s, f i / p).choose (f a / p) *
              multinomial s (fun i ↦ f i / p)) := by ring
    rwa [hrearr] at hcong

private lemma dvd_multinomial_of_prime_le_sum_mod {p : ℕ} [hp : Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hle : p ≤ ∑ i ∈ s, f i % p) : p ∣ multinomial s f := by
  induction s using Finset.cons_induction with
  | empty => have hp0 : 0 < p := hp.out.pos; simp at hle; omega
  | cons a s ha ih =>
    rw [Finset.sum_cons] at hle
    by_cases hs : p ≤ ∑ i ∈ s, f i % p
    · rw [multinomial_cons]; exact dvd_mul_of_dvd_right (ih hs) _
    · have hp0 : 0 < p := hp.out.pos
      have hs_lt : ∑ i ∈ s, f i % p < p := Nat.lt_of_not_ge hs
      have hrem_lt : f a % p < p := Nat.mod_lt _ hp0
      have hsum_eq := add_sum_eq_mod_add_mul_div p s f a
      have hmod_top : (f a + ∑ i ∈ s, f i) % p = f a % p + ∑ i ∈ s, f i % p - p := by
        have hsub : f a % p + ∑ i ∈ s, f i % p = (f a % p + ∑ i ∈ s, f i % p - p) + p :=
          (Nat.sub_add_cancel hle).symm
        rw [hsum_eq, Nat.add_mul_mod_self_left]; conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hchoose0 : ((f a + ∑ i ∈ s, f i) % p).choose (f a % p) = 0 := by
        rw [hmod_top]; exact Nat.choose_eq_zero_of_lt (by omega)
      exact Nat.modEq_zero_iff_dvd.mp <|
        (multinomial_modEq_choose_mul s ha f).trans (by rw [hchoose0, Nat.zero_mul, Nat.zero_mul])

/-- Single-digit base-`p` reduction for `Nat.multinomial` modulo a prime `p`. -/
theorem multinomial_modEq_multinomialOf_mul {p : ℕ} [hp : Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) :
    multinomial s f ≡
      multinomialOf s ((∑ i ∈ s, f i) % p) (fun i ↦ f i % p) *
        multinomialOf s ((∑ i ∈ s, f i) / p) (fun i ↦ f i / p) [MOD p] := by
  have hp0 : 0 < p := hp.out.pos
  by_cases hmod : ∑ i ∈ s, f i % p < p
  · have hsplit := sum_eq_sum_mod_add_mul_sum_div p s f
    have hsum_mod : (∑ i ∈ s, f i) % p = ∑ i ∈ s, f i % p := by
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod]
    have hsum_div : (∑ i ∈ s, f i) / p = ∑ i ∈ s, f i / p := by
      rw [hsplit, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hmod, Nat.zero_add]
    rw [multinomialOf_eq_multinomial hsum_mod.symm, multinomialOf_eq_multinomial hsum_div.symm]
    exact multinomial_modEq_mul_of_sum_mod_lt s f hmod
  · have hle : p ≤ ∑ i ∈ s, f i % p := Nat.le_of_not_lt hmod
    have hne : ∑ i ∈ s, f i % p ≠ (∑ i ∈ s, f i) % p := by
      have hlt : (∑ i ∈ s, f i) % p < p := Nat.mod_lt _ hp0; omega
    rw [multinomialOf_eq_zero hne, Nat.zero_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_multinomial_of_prime_le_sum_mod s f hle)

/-- Inductive `a`-digit base-`p` reduction with remaining quotient factor for
`Nat.multinomial`. -/
theorem multinomial_modEq_multinomialOf_mul_prod_range {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (a : ℕ) :
    multinomial s f ≡
      multinomialOf s ((∑ i ∈ s, f i) / p ^ a) (fun i ↦ f i / p ^ a) *
        ∏ j ∈ Finset.range a,
          multinomialOf s ((∑ i ∈ s, f i) / p ^ j % p) (fun i ↦ f i / p ^ j % p) [MOD p] := by
  induction a with
  | zero => simp [Nat.ModEq.refl]
  | succ a ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, mul_right_comm]
    refine ih.trans (Nat.ModEq.mul_right _ ?_)
    by_cases hsum : ∑ i ∈ s, f i / p ^ a = (∑ i ∈ s, f i) / p ^ a
    · rw [multinomialOf_eq_multinomial hsum]
      have hstep := multinomial_modEq_multinomialOf_mul (p := p) s (fun i ↦ f i / p ^ a)
      rw [Nat.mul_comm] at hstep
      simpa only [hsum, Nat.pow_succ, ← Nat.div_div_eq_div_mul] using hstep
    · rw [multinomialOf_eq_zero hsum]
      have hzero :
          multinomialOf s ((∑ i ∈ s, f i) / p ^ (a + 1)) (fun i ↦ f i / p ^ (a + 1)) *
            multinomialOf s ((∑ i ∈ s, f i) / p ^ a % p) (fun i ↦ f i / p ^ a % p) = 0 := by
        by_contra hnz
        obtain ⟨h1, h2⟩ := Nat.mul_ne_zero_iff.mp hnz
        rw [multinomialOf_ne_zero_iff] at h1 h2; apply hsum
        calc ∑ i ∈ s, f i / p ^ a
              = ∑ i ∈ s, (f i / p ^ a % p + p * (f i / p ^ a / p)) :=
                Finset.sum_congr rfl fun i _ ↦ (Nat.mod_add_div (f i / p ^ a) p).symm
          _ = (∑ i ∈ s, f i / p ^ a % p) + p * ∑ i ∈ s, f i / p ^ (a + 1) := by
                simp_rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, Finset.sum_add_distrib,
                  Finset.mul_sum]
          _ = (∑ i ∈ s, f i) / p ^ a % p + p * ((∑ i ∈ s, f i) / p ^ (a + 1)) := by rw [h1, h2]
          _ = (∑ i ∈ s, f i) / p ^ a := by
                rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
      rw [hzero]

/-- **Multinomial Lucas' Theorem (Chao--Zhang)**: for any prime `p`, finite index set `s`, and
exponents `f : ι → ℕ` with `∀ i ∈ s, f i < p ^ a` and `∑ i ∈ s, f i < p ^ a`,
`Nat.multinomial s f` is congruent modulo `p` to the product over `j < a` of
`Nat.multinomialOf s ((∑ i ∈ s, f i) / p ^ j % p) (fun i ↦ f i / p ^ j % p)`. -/
theorem multinomial_modEq_prod_range_multinomial {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) {a : ℕ} (ha : ∀ i ∈ s, f i < p ^ a)
    (hsum : ∑ i ∈ s, f i < p ^ a) :
    multinomial s f ≡
      ∏ j ∈ Finset.range a,
        multinomialOf s ((∑ i ∈ s, f i) / p ^ j % p) (fun i ↦ f i / p ^ j % p) [MOD p] := by
  refine (multinomial_modEq_multinomialOf_mul_prod_range (p := p) s f a).trans ?_
  have hdiv_f : ∀ i ∈ s, f i / p ^ a = 0 := fun i hi ↦ Nat.div_eq_of_lt (ha i hi)
  have hrem : multinomialOf s ((∑ i ∈ s, f i) / p ^ a) (fun i ↦ f i / p ^ a) = 1 := by
    rw [Nat.div_eq_of_lt hsum, multinomialOf_congr hdiv_f, multinomialOf_eq_multinomial (by simp)]
    simp [multinomial]
  rw [hrem, Nat.one_mul]

private lemma eq_sum_range_div_mod {p : ℕ} (hp : 1 < p) :
    ∀ {a x : ℕ}, x < p ^ a → x = ∑ j ∈ Finset.range a, (x / p ^ j % p) * p ^ j
  | 0, x, hx => by simp only [pow_zero, Nat.lt_one_iff] at hx; simp [hx]
  | a + 1, x, hx => by
    have hp0 : 0 < p := by omega
    rw [Finset.sum_range_succ']
    have ih := eq_sum_range_div_mod hp
      (show x / p < p ^ a by rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]; exact hx)
    calc x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
      _ = x % p + p * ∑ j ∈ Finset.range a, (x / p / p ^ j % p) * p ^ j := by rw [← ih]
      _ = (∑ j ∈ Finset.range a, (x / p ^ (j + 1) % p) * p ^ (j + 1)) +
            (x / p ^ 0 % p) * p ^ 0 := by
          rw [Finset.mul_sum, add_comm]; congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Nat.div_div_eq_div_mul, ← pow_succ', pow_succ']; ring
          · simp

private lemma div_pow_mod_eq_of_eq_sum_range {p : ℕ} (hp : 1 < p) :
    ∀ {a : ℕ} (d : ℕ → ℕ), (∀ j < a, d j < p) →
      ∀ j < a, (∑ k ∈ Finset.range a, d k * p ^ k) / p ^ j % p = d j
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | a + 1, d, hd, j, hj => by
    have hp0 : 0 < p := by omega
    rw [Finset.sum_range_succ']
    have hsum_eq :
        (∑ k ∈ Finset.range a, d (k + 1) * p ^ (k + 1)) + d 0 * p ^ 0 =
          d 0 + p * ∑ k ∈ Finset.range a, d (k + 1) * p ^ k := by
      rw [Finset.mul_sum, add_comm]; congr 1
      · simp
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
    rw [hsum_eq]
    rcases j with _ | j
    · rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hd 0 (Nat.zero_lt_succ a))]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp0,
        Nat.div_eq_of_lt (hd 0 (Nat.zero_lt_succ a)), Nat.zero_add]
      exact div_pow_mod_eq_of_eq_sum_range hp (fun k ↦ d (k + 1))
        (fun k hk ↦ hd (k + 1) (Nat.succ_lt_succ hk)) j (Nat.lt_of_succ_lt_succ hj)

private lemma sum_eq_sum_digits {p a : ℕ} (hp : 1 < p) {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (ha : ∀ i ∈ s, f i < p ^ a) :
    ∑ i ∈ s, f i = ∑ j ∈ Finset.range a, (∑ i ∈ s, f i / p ^ j % p) * p ^ j := by
  calc ∑ i ∈ s, f i = ∑ i ∈ s, ∑ j ∈ Finset.range a, (f i / p ^ j % p) * p ^ j :=
        Finset.sum_congr rfl fun i hi ↦ eq_sum_range_div_mod hp (ha i hi)
    _ = ∑ j ∈ Finset.range a, (∑ i ∈ s, f i / p ^ j % p) * p ^ j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm

/-- Arbitrary-`n` version of **Multinomial Lucas' Theorem**: when `n < p ^ a` and
`∀ i ∈ s, f i < p ^ a`, `Nat.multinomialOf s n f` is congruent modulo `p` to the product over
`j < a` of `Nat.multinomialOf s (n / p ^ j % p) (fun i ↦ f i / p ^ j % p)`. -/
theorem multinomialOf_modEq_prod_range_multinomial {p : ℕ} [hp : Fact p.Prime] {ι : Type*}
    (s : Finset ι) (n : ℕ) (f : ι → ℕ) {a : ℕ} (hn : n < p ^ a)
    (ha : ∀ i ∈ s, f i < p ^ a) :
    multinomialOf s n f ≡
      ∏ j ∈ Finset.range a,
        multinomialOf s (n / p ^ j % p) (fun i ↦ f i / p ^ j % p) [MOD p] := by
  by_cases hsum : ∑ i ∈ s, f i = n
  · rw [multinomialOf_eq_multinomial hsum]; subst hsum
    exact multinomial_modEq_prod_range_multinomial s f ha hn
  · rw [multinomialOf_eq_zero hsum]
    have hex : ∃ j ∈ Finset.range a, ∑ i ∈ s, f i / p ^ j % p ≠ n / p ^ j % p := by
      by_contra hno; push Not at hno; apply hsum
      calc ∑ i ∈ s, f i = ∑ j ∈ Finset.range a, (∑ i ∈ s, f i / p ^ j % p) * p ^ j :=
            sum_eq_sum_digits hp.out.one_lt s f ha
        _ = ∑ j ∈ Finset.range a, (n / p ^ j % p) * p ^ j :=
            Finset.sum_congr rfl fun j hj ↦ by rw [hno j hj]
        _ = n := (eq_sum_range_div_mod hp.out.one_lt hn).symm
    obtain ⟨j₀, hj₀, hne⟩ := hex
    rw [Finset.prod_eq_zero hj₀ (multinomialOf_eq_zero hne)]

/-- Carryless form of **Multinomial Lucas' Theorem**: when `n < p ^ a`, `∀ i ∈ s, f i < p ^ a`,
and `∑ i ∈ s, (f i / p ^ j % p) = n / p ^ j % p` for all `j < a`, `Nat.multinomialOf s n f` is
congruent modulo `p` to `∏ j ∈ Finset.range a, Nat.multinomial s (fun i ↦ f i / p ^ j % p)`. -/
theorem multinomialOf_modEq_prod_range_multinomial_of_carryless {p : ℕ} [Fact p.Prime]
    {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℕ) {a : ℕ} (hn : n < p ^ a)
    (ha : ∀ i ∈ s, f i < p ^ a)
    (hcarry : ∀ j < a, ∑ i ∈ s, f i / p ^ j % p = n / p ^ j % p) :
    multinomialOf s n f ≡
      ∏ j ∈ Finset.range a, multinomial s (fun i ↦ f i / p ^ j % p) [MOD p] := by
  refine (multinomialOf_modEq_prod_range_multinomial (p := p) s n f hn ha).trans ?_
  rw [Finset.prod_congr rfl fun j hj ↦
    multinomialOf_eq_multinomial (hcarry j (Finset.mem_range.mp hj))]

private lemma not_dvd_multinomial_of_sum_lt_prime {p : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hsum : ∑ i ∈ s, f i < p) : ¬ p ∣ multinomial s f := by
  intro hdvd
  have hdvd_fac : p ∣ (∑ i ∈ s, f i)! := (multinomial_spec s f) ▸ dvd_mul_of_dvd_right hdvd _
  rw [Nat.Prime.dvd_factorial hp] at hdvd_fac; omega

/-- Carryless prime non-divisibility equivalence for `Nat.multinomialOf`: for `n < p ^ a` and
`∀ i ∈ s, f i < p ^ a`, `p ∤ Nat.multinomialOf s n f` if and only if for every `j < a`,
`∑ i ∈ s, (f i / p ^ j % p) = n / p ^ j % p`. -/
theorem not_dvd_multinomialOf_iff_forall_sum_div_mod_eq {p : ℕ} [hp : Fact p.Prime]
    {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℕ) {a : ℕ} (hn : n < p ^ a)
    (ha : ∀ i ∈ s, f i < p ^ a) :
    ¬ p ∣ multinomialOf s n f ↔ ∀ j < a, ∑ i ∈ s, f i / p ^ j % p = n / p ^ j % p := by
  have hdvd_iff :
      p ∣ multinomialOf s n f ↔
        p ∣ ∏ j ∈ Finset.range a, multinomialOf s (n / p ^ j % p) (fun i ↦ f i / p ^ j % p) :=
    (multinomialOf_modEq_prod_range_multinomial (p := p) s n f hn ha).dvd_iff dvd_rfl
  rw [hdvd_iff, Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp.out)]
  constructor
  · intro h j hj; by_contra hne
    exact h ⟨j, Finset.mem_range.mpr hj, (multinomialOf_eq_zero hne).symm ▸ dvd_zero p⟩
  · intro h ⟨j, hj, hdvd⟩
    have heq := h j (Finset.mem_range.mp hj)
    rw [multinomialOf_eq_multinomial heq] at hdvd
    exact not_dvd_multinomial_of_sum_lt_prime hp.out s (fun i ↦ f i / p ^ j % p)
      (heq ▸ Nat.mod_lt _ hp.out.pos) hdvd

/-- Carryless prime non-divisibility equivalence for `Nat.multinomial`: for
`∑ i ∈ s, f i < p ^ a`, `p ∤ Nat.multinomial s f` if and only if no carry occurs in base `p`
at any digit `j < a`. -/
theorem not_dvd_multinomial_iff_forall_sum_div_mod_lt {p : ℕ} [hp : Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) {a : ℕ} (hsum : ∑ i ∈ s, f i < p ^ a) :
    ¬ p ∣ multinomial s f ↔ ∀ j < a, ∑ i ∈ s, f i / p ^ j % p < p := by
  have ha : ∀ i ∈ s, f i < p ^ a := fun i hi ↦
    lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) hsum
  rw [← multinomialOf_self s f,
    not_dvd_multinomialOf_iff_forall_sum_div_mod_eq (p := p) s (∑ i ∈ s, f i) f hsum ha]
  refine ⟨fun h j hj ↦ h j hj ▸ Nat.mod_lt _ hp.out.pos, fun h j hj ↦ ?_⟩
  calc ∑ i ∈ s, f i / p ^ j % p
        = (∑ k ∈ Finset.range a, (∑ i ∈ s, f i / p ^ k % p) * p ^ k) / p ^ j % p :=
          (div_pow_mod_eq_of_eq_sum_range hp.out.one_lt
            (fun k ↦ ∑ i ∈ s, f i / p ^ k % p) h j hj).symm
    _ = (∑ i ∈ s, f i) / p ^ j % p := by rw [← sum_eq_sum_digits hp.out.one_lt s f ha]

/-! ### Binary Carryless Addition (`Nat.CarrylessAddLe`) -/

/-- Binary carryless dominance `CarrylessAddLe a b c`: at every bit index `i : ℕ`, the sum of the
`i`-th bits of `a` and `b` does not exceed the `i`-th bit of `c`. -/
def CarrylessAddLe (a b c : ℕ) : Prop :=
  ∀ i : ℕ, (a.testBit i).toNat + (b.testBit i).toNat ≤ (c.testBit i).toNat

/-- Definitional expansion of `Nat.CarrylessAddLe`. -/
theorem carrylessAddLe_def (a b c : ℕ) : CarrylessAddLe a b c =
    ∀ i : ℕ, (a.testBit i).toNat + (b.testBit i).toNat ≤ (c.testBit i).toNat := by rfl

/-- Logical equivalence characterizing `Nat.CarrylessAddLe`. -/
@[simp, grind =] theorem carrylessAddLe_iff {a b c : ℕ} : CarrylessAddLe a b c ↔
    ∀ i : ℕ, (a.testBit i).toNat + (b.testBit i).toNat ≤ (c.testBit i).toNat := by rfl

/-- Bit-implication characterization of `Nat.CarrylessAddLe`. -/
theorem carrylessAddLe_iff_testBit {a b c : ℕ} :
    CarrylessAddLe a b c ↔ ∀ i : ℕ,
      (a.testBit i = true → b.testBit i = false ∧ c.testBit i = true) ∧
        (b.testBit i = true → c.testBit i = true) := by
  rw [carrylessAddLe_iff]; refine forall_congr' fun i ↦ ?_
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide

/-- Bitwise characterization of `Nat.CarrylessAddLe`: `a &&& b = 0` and `(a ||| b) ||| c = c`. -/
theorem carrylessAddLe_iff_bitwise {a b c : ℕ} :
    CarrylessAddLe a b c ↔ a &&& b = 0 ∧ (a ||| b) ||| c = c := by
  rw [carrylessAddLe_iff]; constructor
  · intro h
    refine ⟨Nat.eq_of_testBit_eq fun i ↦ ?_, Nat.eq_of_testBit_eq fun i ↦ ?_⟩ <;>
      [have hi := h i; have hi := h i] <;> [rw [Nat.testBit_land, Nat.zero_testBit];
        rw [Nat.testBit_lor, Nat.testBit_lor]] <;>
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;> simp_all
  · rintro ⟨hand, hor⟩ i
    have hi1 : (a &&& b).testBit i = (0 : ℕ).testBit i := congrArg (·.testBit i) hand
    have hi2 : ((a ||| b) ||| c).testBit i = c.testBit i := congrArg (·.testBit i) hor
    rw [Nat.testBit_land, Nat.zero_testBit] at hi1; rw [Nat.testBit_lor, Nat.testBit_lor] at hi2
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;> simp_all

/-- Decidability of `Nat.CarrylessAddLe`. -/
instance instDecidableCarrylessAddLe (a b c : ℕ) : Decidable (CarrylessAddLe a b c) :=
  decidable_of_iff (a &&& b = 0 ∧ (a ||| b) ||| c = c) carrylessAddLe_iff_bitwise.symm

/-- Symmetry of `Nat.CarrylessAddLe` in its first two arguments. -/
theorem carrylessAddLe_comm {a b c : ℕ} : CarrylessAddLe a b c ↔ CarrylessAddLe b a c := by
  simp only [carrylessAddLe_iff, Nat.add_comm]

/-- Symmetric form of `Nat.CarrylessAddLe`. -/
theorem CarrylessAddLe.symm {a b c : ℕ} (h : CarrylessAddLe a b c) : CarrylessAddLe b a c :=
  carrylessAddLe_comm.mp h

/-- Left zero characterization of `Nat.CarrylessAddLe`. -/
theorem carrylessAddLe_zero_left {b c : ℕ} :
    CarrylessAddLe 0 b c ↔ ∀ i : ℕ, b.testBit i = true → c.testBit i = true := by
  rw [carrylessAddLe_iff_testBit]; exact forall_congr' fun i ↦ by simp

/-- Right zero characterization of `Nat.CarrylessAddLe`. -/
theorem carrylessAddLe_zero_right {a c : ℕ} :
    CarrylessAddLe a 0 c ↔ ∀ i : ℕ, a.testBit i = true → c.testBit i = true := by
  rw [carrylessAddLe_comm, carrylessAddLe_zero_left]

/-- If `CarrylessAddLe a b c` and `a.testBit i = true`, then `b.testBit i = false`. -/
theorem CarrylessAddLe.testBit_eq_false_of_left {a b c i : ℕ} (h : CarrylessAddLe a b c)
    (ha : a.testBit i = true) : b.testBit i = false :=
  ((carrylessAddLe_iff_testBit.mp h i).1 ha).1

/-- If `CarrylessAddLe a b c` and `a.testBit i = true`, then `c.testBit i = true`. -/
theorem CarrylessAddLe.testBit_eq_true_of_left {a b c i : ℕ} (h : CarrylessAddLe a b c)
    (ha : a.testBit i = true) : c.testBit i = true := ((carrylessAddLe_iff_testBit.mp h i).1 ha).2

/-- If `CarrylessAddLe a b c` and `b.testBit i = true`, then `c.testBit i = true`. -/
theorem CarrylessAddLe.testBit_eq_true_of_right {a b c i : ℕ} (h : CarrylessAddLe a b c)
    (hb : b.testBit i = true) : c.testBit i = true := (carrylessAddLe_iff_testBit.mp h i).2 hb

private lemma add_eq_lor_of_land_eq_zero : ∀ {a b : ℕ}, a &&& b = 0 → a + b = a ||| b := by
  intro a; induction a using Nat.binaryRec with
  | zero => intro b _; simp
  | bit x a' ih =>
    intro b hand
    obtain ⟨y, b', rfl⟩ : ∃ y b', b = Nat.bit y b' := ⟨b.bodd, b.div2, (Nat.bit_bodd_div2 b).symm⟩
    rw [Nat.land_bit] at hand; rw [Nat.lor_bit]
    have hx : (x && y) = false := by
      simpa [Nat.testBit_bit_zero, Nat.zero_testBit] using congrArg (·.testBit 0) hand
    have ha' : a' &&& b' = 0 := Nat.eq_of_testBit_eq fun i ↦ by
      simpa [Nat.testBit_bit_succ] using congrArg (·.testBit (i + 1)) hand
    have hadd_ih : a' + b' = a' ||| b' := ih ha'
    have hbits : (x || y).toNat = x.toNat + y.toNat := by cases x <;> cases y <;> simp_all
    rw [Nat.bit_val, Nat.bit_val, Nat.bit_val]; omega

private lemma add_ldiff_eq_of_lor_eq {x c : ℕ} (hor : x ||| c = c) : x + Nat.ldiff c x = c := by
  have hand : x &&& Nat.ldiff c x = 0 := Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.testBit_land, Nat.testBit_ldiff, Nat.zero_testBit]; cases x.testBit i <;> simp
  have hlor : x ||| Nat.ldiff c x = c := Nat.eq_of_testBit_eq fun i ↦ by
    have hc : (x ||| c).testBit i = c.testBit i := congrArg (·.testBit i) hor
    rw [Nat.testBit_lor] at hc; rw [Nat.testBit_lor, Nat.testBit_ldiff]
    cases hx : x.testBit i <;> cases hc' : c.testBit i <;> simp_all
  rw [add_eq_lor_of_land_eq_zero hand, hlor]

/-- Binary carryless dominance implies the ordinary inequality `a + b ≤ c`. -/
theorem carrylessAddLe_le {a b c : ℕ} (h : CarrylessAddLe a b c) : a + b ≤ c := by
  obtain ⟨hand, hor⟩ := carrylessAddLe_iff_bitwise.mp h
  rw [add_eq_lor_of_land_eq_zero hand]; have heq := add_ldiff_eq_of_lor_eq hor; omega

/-- Dot-notation form of `Nat.carrylessAddLe_le`: `a + b ≤ c`. -/
theorem CarrylessAddLe.add_le {a b c : ℕ} (h : CarrylessAddLe a b c) : a + b ≤ c :=
  carrylessAddLe_le h

/-- Binary carryless dominance implies `a ≤ c`. -/
theorem CarrylessAddLe.left_le {a b c : ℕ} (h : CarrylessAddLe a b c) : a ≤ c :=
  le_trans (Nat.le_add_right a b) h.add_le

/-- Binary carryless dominance implies `b ≤ c`. -/
theorem CarrylessAddLe.right_le {a b c : ℕ} (h : CarrylessAddLe a b c) : b ≤ c :=
  le_trans (Nat.le_add_left b a) h.add_le

/-- If `CarrylessAddLe a b c` and `c < 2 ^ k`, then `a < 2 ^ k`. -/
theorem CarrylessAddLe.lt_two_pow_left {a b c k : ℕ} (h : CarrylessAddLe a b c)
    (hc : c < 2 ^ k) : a < 2 ^ k := lt_of_le_of_lt h.left_le hc

/-- If `CarrylessAddLe a b c` and `c < 2 ^ k`, then `b < 2 ^ k`. -/
theorem CarrylessAddLe.lt_two_pow_right {a b c k : ℕ} (h : CarrylessAddLe a b c)
    (hc : c < 2 ^ k) : b < 2 ^ k := lt_of_le_of_lt h.right_le hc

/-! ### Multinomial Modulo-2 Characterizations -/

private lemma sum_univ_three_val (x₀ x₁ x₂ : ℕ) :
    ∑ i : Fin 3, ![x₀, x₁, x₂] i = x₀ + x₁ + x₂ := by simp [Fin.sum_univ_three]

private lemma sum_univ_four_val (x₀ x₁ x₂ x₃ : ℕ) :
    ∑ i : Fin 4, ![x₀, x₁, x₂, x₃] i = x₀ + x₁ + x₂ + x₃ := by simp [Fin.sum_univ_four]

private lemma sum_univ_three_div_mod (x₀ x₁ x₂ j : ℕ) :
    ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![x₀, x₁, x₂] i / 2 ^ j % 2 =
      (x₀.testBit j).toNat + (x₁.testBit j).toNat + (x₂.testBit j).toNat := by
  simp [Fin.sum_univ_three, Nat.toNat_testBit]

private lemma sum_univ_four_div_mod (x₀ x₁ x₂ x₃ j : ℕ) :
    ∑ i ∈ (Finset.univ : Finset (Fin 4)), ![x₀, x₁, x₂, x₃] i / 2 ^ j % 2 =
      (x₀.testBit j).toNat + (x₁.testBit j).toNat + (x₂.testBit j).toNat +
        (x₃.testBit j).toNat := by simp [Fin.sum_univ_four, Nat.toNat_testBit]

private lemma mod_two_eq_one_iff_not_two_dvd (x : ℕ) : x % 2 = 1 ↔ ¬ 2 ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero]; omega

private lemma carrylessAddLe_of_forall_lt {a b c m : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : ∀ i < m, (a.testBit i).toNat + (b.testBit i).toNat ≤ (c.testBit i).toNat) :
    CarrylessAddLe a b c := by
  rw [carrylessAddLe_iff]; intro i
  by_cases hi : i < m
  · exact h i hi
  · have hpow : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]; simp

private lemma testBit_sub_add_of_carrylessAddLe {a b c : ℕ} (hcal : CarrylessAddLe a b c)
    (j : ℕ) : (a.testBit j).toNat + (b.testBit j).toNat + ((c - (a + b)).testBit j).toNat =
      (c.testBit j).toNat := by
  obtain ⟨hand, hor⟩ := carrylessAddLe_iff_bitwise.mp hcal
  have hsub : c - (a + b) = Nat.ldiff c (a ||| b) := by
    have h1 := add_eq_lor_of_land_eq_zero hand; have h2 := add_ldiff_eq_of_lor_eq hor; omega
  rw [congrArg (·.testBit j) hsub, Nat.testBit_ldiff, Nat.testBit_lor]
  have hbit := (carrylessAddLe_iff.mp hcal) j
  cases ha_b : a.testBit j <;> cases hb_b : b.testBit j <;> cases hc_b : c.testBit j <;> simp_all

/-- Fixed-sum trinomial modulo-$2$ characterization of `Nat.CarrylessAddLe`:
`multinomialOf univ c ![a, b, d] % 2 = 1` iff `CarrylessAddLe a b c ∧ d = c - (a + b)`. -/
theorem carrylessAddLe_iff_multinomialOf_mod_two (a b c d : ℕ) :
    multinomialOf (Finset.univ : Finset (Fin 3)) c ![a, b, d] % 2 = 1 ↔
      CarrylessAddLe a b c ∧ d = c - (a + b) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set m := max (max a b) (max c d) + 1
  have hm_lt : ∀ x ≤ max (max a b) (max c d), x < 2 ^ m := fun x hx ↦
    lt_of_le_of_lt hx (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_two_pow_self).le)
  have hc : c < 2 ^ m := hm_lt c (le_trans (le_max_left _ _) (le_max_right _ _))
  have ha_lt0 : a < 2 ^ m := hm_lt a (le_trans (le_max_left _ _) (le_max_left _ _))
  have hb_lt0 : b < 2 ^ m := hm_lt b (le_trans (le_max_right _ _) (le_max_left _ _))
  have hd_lt0 : d < 2 ^ m := hm_lt d (le_trans (le_max_right _ _) (le_max_right _ _))
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ![a, b, d] i < 2 ^ m := fun i _ ↦ by
    fin_cases i <;> assumption
  rw [mod_two_eq_one_iff_not_two_dvd,
    not_dvd_multinomialOf_iff_forall_sum_div_mod_eq (p := 2) Finset.univ c ![a, b, d] hc ha]
  simp_rw [sum_univ_three_div_mod, ← Nat.toNat_testBit]; constructor
  · intro h
    have hsum : a + b + d = c := by
      have hne : multinomialOf (Finset.univ : Finset (Fin 3)) c ![a, b, d] ≠ 0 := fun h0 ↦
        ((not_dvd_multinomialOf_iff_forall_sum_div_mod_eq (p := 2)
          Finset.univ c ![a, b, d] hc ha).mpr fun j hj ↦ by
            rw [sum_univ_three_div_mod, ← Nat.toNat_testBit]; exact h j hj) (h0.symm ▸ dvd_zero 2)
      rwa [multinomialOf_ne_zero_iff, sum_univ_three_val] at hne
    exact ⟨carrylessAddLe_of_forall_lt ha_lt0 hb_lt0 fun i hi ↦ by have := h i hi; omega,
      by omega⟩
  · rintro ⟨hcal, rfl⟩ j _; exact testBit_sub_add_of_carrylessAddLe hcal j

/-- Multinomial modulo-$2$ characterization of `Nat.CarrylessAddLe`:
`CarrylessAddLe a b c` holds if and only if `a + b ≤ c` and
`Nat.multinomial Finset.univ ![a, b, c - (a + b)] % 2 = 1`. -/
theorem carrylessAddLe_iff_multinomial_mod_two (a b c : ℕ) :
    CarrylessAddLe a b c ↔
      a + b ≤ c ∧ multinomial (Finset.univ : Finset (Fin 3)) ![a, b, c - (a + b)] % 2 = 1 := by
  constructor
  · intro h; have hle := h.add_le
    have hm := (carrylessAddLe_iff_multinomialOf_mod_two a b c (c - (a + b))).mpr ⟨h, rfl⟩
    exact ⟨hle, by rwa [multinomialOf_eq_multinomial (by rw [sum_univ_three_val]; omega)] at hm⟩
  · rintro ⟨hle, hmod⟩
    have hm : multinomialOf (Finset.univ : Finset (Fin 3)) c ![a, b, c - (a + b)] % 2 = 1 := by
      rwa [multinomialOf_eq_multinomial (by rw [sum_univ_three_val]; omega)]
    exact ((carrylessAddLe_iff_multinomialOf_mod_two a b c (c - (a + b))).mp hm).1

/-- Fixed-sum `Fin 4` multinomial modulo-$2$ characterization at `2 ^ m - 1` (for `s < 2 ^ m`):
`multinomialOf univ (2 ^ m - 1) ![l₁, l₂, 2 ^ m - 1 - s, l₄] % 2 = 1` if and only if
`CarrylessAddLe l₁ l₂ s ∧ l₄ = s - (l₁ + l₂)`. -/
theorem carrylessAddLe_iff_multinomialOf_two_pow_sub_one_mod_two {m l₁ l₂ s l₄ : ℕ}
    (hs : s < 2 ^ m) :
    multinomialOf (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)
        ![l₁, l₂, 2 ^ m - 1 - s, l₄] % 2 = 1 ↔
      CarrylessAddLe l₁ l₂ s ∧ l₄ = s - (l₁ + l₂) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcm : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos
  have hcomp_lt : 2 ^ m - 1 - s < 2 ^ m := lt_of_le_of_lt (Nat.sub_le _ _) hcm
  have hcomp_bit : ∀ j < m, ((2 ^ m - 1 - s).testBit j).toNat + (s.testBit j).toNat = 1 := by
    intro j hj
    rw [show 2 ^ m - 1 - s = 2 ^ m - (s + 1) by omega, Nat.testBit_two_pow_sub_succ hs]
    simp only [hj, decide_true, Bool.true_and]; cases s.testBit j <;> decide
  have hc_bit : ∀ j < m, ((2 ^ m - 1).testBit j).toNat = 1 := fun j hj ↦ by
    rw [Nat.testBit_two_pow_sub_one]; simp [hj]
  constructor
  · intro hmod
    have hsum : l₁ + l₂ + (2 ^ m - 1 - s) + l₄ = 2 ^ m - 1 := by
      by_contra hne; rw [multinomialOf_eq_zero (by rw [sum_univ_four_val]; exact hne)] at hmod
      omega
    have hl₁ : l₁ < 2 ^ m := by omega
    have hl₂ : l₂ < 2 ^ m := by omega
    have hl₄ : l₄ < 2 ^ m := by omega
    have ha : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ![l₁, l₂, 2 ^ m - 1 - s, l₄] i < 2 ^ m :=
      fun i _ ↦ by fin_cases i <;> assumption
    rw [mod_two_eq_one_iff_not_two_dvd,
      not_dvd_multinomialOf_iff_forall_sum_div_mod_eq (p := 2) Finset.univ (2 ^ m - 1)
        ![l₁, l₂, 2 ^ m - 1 - s, l₄] hcm ha] at hmod
    simp_rw [sum_univ_four_div_mod, ← Nat.toNat_testBit] at hmod
    refine ⟨carrylessAddLe_of_forall_lt hl₁ hl₂ fun i hi ↦ ?_, by omega⟩
    have h1 := hmod i hi; have h2 := hcomp_bit i hi; have h3 := hc_bit i hi; omega
  · rintro ⟨hcal, rfl⟩
    have hl₁ : l₁ < 2 ^ m := hcal.lt_two_pow_left hs
    have hl₂ : l₂ < 2 ^ m := hcal.lt_two_pow_right hs
    have hl₄ : s - (l₁ + l₂) < 2 ^ m := lt_of_le_of_lt (Nat.sub_le _ _) hs
    have ha : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        ![l₁, l₂, 2 ^ m - 1 - s, s - (l₁ + l₂)] i < 2 ^ m := fun i _ ↦ by
      fin_cases i <;> assumption
    rw [mod_two_eq_one_iff_not_two_dvd,
      not_dvd_multinomialOf_iff_forall_sum_div_mod_eq (p := 2) Finset.univ (2 ^ m - 1)
        ![l₁, l₂, 2 ^ m - 1 - s, s - (l₁ + l₂)] hcm ha]
    simp_rw [sum_univ_four_div_mod, ← Nat.toNat_testBit]; intro j hj
    have hsj := testBit_sub_add_of_carrylessAddLe hcal j
    have h2 := hcomp_bit j hj; have h3 := hc_bit j hj; omega

/-- Unconstrained-sum `Fin 4` multinomial modulo-$2$ characterization at `2 ^ m - 1`
(for `s < 2 ^ m`). -/
theorem carrylessAddLe_iff_multinomial_two_pow_sub_one_mod_two {m l₁ l₂ s l₄ : ℕ}
    (hs : s < 2 ^ m) :
    (l₁ + l₂ + (2 ^ m - 1 - s) + l₄ = 2 ^ m - 1 ∧
        multinomial (Finset.univ : Finset (Fin 4)) ![l₁, l₂, 2 ^ m - 1 - s, l₄] % 2 = 1) ↔
      CarrylessAddLe l₁ l₂ s ∧ l₄ = s - (l₁ + l₂) := by
  rw [← carrylessAddLe_iff_multinomialOf_two_pow_sub_one_mod_two hs]; constructor
  · rintro ⟨hsum, hmod⟩
    rwa [multinomialOf_eq_multinomial (by rw [sum_univ_four_val]; exact hsum)]
  · intro hmod
    have hne : multinomialOf (Finset.univ : Finset (Fin 4)) (2 ^ m - 1)
        ![l₁, l₂, 2 ^ m - 1 - s, l₄] ≠ 0 := fun h0 ↦ by rw [h0] at hmod; omega
    rw [multinomialOf_ne_zero_iff, sum_univ_four_val] at hne
    exact ⟨hne, by
      rwa [multinomialOf_eq_multinomial (by rw [sum_univ_four_val]; exact hne)] at hmod⟩

/-! ### Radix-`2^k` Splitting and Enumerative Counting -/

/-- Radix-`2^k` splitting of `Nat.CarrylessAddLe`: when `s₂ < 2 ^ k`,
`CarrylessAddLe a b (s₁ * 2 ^ k + s₂)` splits into high-bit dominance
`CarrylessAddLe (a / 2 ^ k) (b / 2 ^ k) s₁` and low-bit dominance
`CarrylessAddLe (a % 2 ^ k) (b % 2 ^ k) s₂`. -/
theorem carrylessAddLe_split_two_pow {k s₁ s₂ a b : ℕ} (hs₂ : s₂ < 2 ^ k) :
    CarrylessAddLe a b (s₁ * 2 ^ k + s₂) ↔
      CarrylessAddLe (a / 2 ^ k) (b / 2 ^ k) s₁ ∧
        CarrylessAddLe (a % 2 ^ k) (b % 2 ^ k) s₂ := by
  have hk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv_s : (s₁ * 2 ^ k + s₂) / 2 ^ k = s₁ := by
    rw [Nat.mul_comm s₁ (2 ^ k), Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hs₂, Nat.add_zero]
  have hmod_s : (s₁ * 2 ^ k + s₂) % 2 ^ k = s₂ := by
    rw [Nat.mul_comm s₁ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hs₂]
  have hmod_tb : ∀ x i : ℕ, i < k → (x % 2 ^ k).testBit i = x.testBit i := fun x i hi ↦ by
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have hlow_lt : ∀ x : ℕ, ∀ i ≥ k, (x % 2 ^ k).testBit i = false := fun x i hi ↦
    Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (Nat.mod_lt x hk_pos) (Nat.pow_le_pow_right (by decide) hi))
  rw [carrylessAddLe_iff, carrylessAddLe_iff, carrylessAddLe_iff]; constructor
  · intro h; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hj := h (j + k)
      rwa [← hdiv_s, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    · by_cases hi : i < k
      · have hi' := h i; rwa [hmod_tb a i hi, hmod_tb b i hi, ← hmod_s, hmod_tb _ i hi]
      · rw [hlow_lt a i (Nat.le_of_not_lt hi), hlow_lt b i (Nat.le_of_not_lt hi)]; simp
  · rintro ⟨hhigh, hlow⟩ i
    by_cases hi : i < k
    · have hi' := hlow i; rwa [hmod_tb a i hi, hmod_tb b i hi, ← hmod_s, hmod_tb _ i hi] at hi'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hi)
      have hj' := hhigh j
      rwa [← hdiv_s, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
        Nat.testBit_div_two_pow] at hj'

private lemma card_carrylessAddLe_step_factor {s₁ : ℕ} (hs₁ : s₁ < 2) :
    ((Finset.range 2 ×ˢ Finset.range 2).filter fun p ↦ CarrylessAddLe p.1 p.2 s₁).card =
      if s₁ = 0 then 1 else 3 := by interval_cases s₁ <;> decide

private lemma mul_add_div_pow_two {q r k : ℕ} (hr : r < 2 ^ k) :
    (q * 2 ^ k + r) / 2 ^ k = q := by
  rw [Nat.mul_comm q _, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hr, Nat.add_zero]

private lemma mul_add_mod_pow_two {q r k : ℕ} (hr : r < 2 ^ k) :
    (q * 2 ^ k + r) % 2 ^ k = r := by
  rw [Nat.mul_comm q _, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma card_carrylessAddLe_add_mul_two_pow {k s₁ s₂ : ℕ}
    (hs₁ : s₁ < 2) (hs₂ : s₂ < 2 ^ k) :
    ((Finset.range (2 ^ (k + 1)) ×ˢ Finset.range (2 ^ (k + 1))).filter
        fun p ↦ CarrylessAddLe p.1 p.2 (s₁ * 2 ^ k + s₂)).card =
      (if s₁ = 0 then 1 else 3) *
        ((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).filter
          fun p ↦ CarrylessAddLe p.1 p.2 s₂).card := by
  have hk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [← card_carrylessAddLe_step_factor hs₁, ← Finset.card_product]
  refine Finset.card_nbij'
    (fun p ↦ ((p.1 / 2 ^ k, p.2 / 2 ^ k), (p.1 % 2 ^ k, p.2 % 2 ^ k)))
    (fun q ↦ (q.1.1 * 2 ^ k + q.2.1, q.1.2 * 2 ^ k + q.2.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨ha, hb⟩, hcal⟩
    have hsplit := (carrylessAddLe_split_two_pow hs₂).mp hcal
    exact ⟨⟨⟨by rw [Nat.div_lt_iff_lt_mul hk_pos, Nat.mul_comm, ← Nat.pow_succ]; exact ha,
        by rw [Nat.div_lt_iff_lt_mul hk_pos, Nat.mul_comm, ← Nat.pow_succ]; exact hb⟩, hsplit.1⟩,
      ⟨⟨Nat.mod_lt _ hk_pos, Nat.mod_lt _ hk_pos⟩, hsplit.2⟩⟩
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
    rcases hq with ⟨⟨⟨ha₁, hb₁⟩, h1⟩, ⟨⟨ha₂, hb₂⟩, h2⟩⟩
    refine ⟨⟨by rw [Nat.pow_succ]; nlinarith, by rw [Nat.pow_succ]; nlinarith⟩,
      (carrylessAddLe_split_two_pow hs₂).mpr ⟨?_, ?_⟩⟩ <;>
      [rwa [mul_add_div_pow_two ha₂, mul_add_div_pow_two hb₂];
        rwa [mul_add_mod_pow_two ha₂, mul_add_mod_pow_two hb₂]]
  · intro p _; ext <;> exact Nat.div_add_mod' _ _
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨_, ⟨⟨ha₂, hb₂⟩, _⟩⟩
    ext <;> dsimp only <;> [exact mul_add_div_pow_two ha₂; exact mul_add_div_pow_two hb₂;
      exact mul_add_mod_pow_two ha₂; exact mul_add_mod_pow_two hb₂]

/-- Fixed-target count of binary carryless pairs: for `s < 2 ^ k`, the number of pairs
`(a, b) ∈ range (2 ^ k) ×ˢ range (2 ^ k)` satisfying `CarrylessAddLe a b s` equals
`3 ^ (popcount s)`. -/
theorem card_carrylessAddLe_eq_three_pow {k s : ℕ} (hs : s < 2 ^ k) :
    ((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).filter
        fun p ↦ CarrylessAddLe p.1 p.2 s).card =
      3 ^ (Finset.filter (fun i ↦ s.testBit i) (Finset.range k)).card := by
  induction k generalizing s with
  | zero =>
    have hs0 : s = 0 := by simpa using hs
    subst hs0; simp [Finset.filter_singleton, carrylessAddLe_iff]
  | succ k ih =>
    have hk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hs₁ : s / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul hk_pos, Nat.mul_comm, ← Nat.pow_succ]; exact hs
    have hs₂ : s % 2 ^ k < 2 ^ k := Nat.mod_lt s hk_pos
    have hcard :
        ((Finset.range (2 ^ (k + 1)) ×ˢ Finset.range (2 ^ (k + 1))).filter
            fun p ↦ CarrylessAddLe p.1 p.2 s).card =
          (if s / 2 ^ k = 0 then 1 else 3) *
            ((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).filter
              fun p ↦ CarrylessAddLe p.1 p.2 (s % 2 ^ k)).card := by
      conv_lhs => rw [← Nat.div_add_mod' s (2 ^ k)]
      exact card_carrylessAddLe_add_mul_two_pow hs₁ hs₂
    have hbit_lt : ∀ i < k, s.testBit i = (s % 2 ^ k).testBit i := fun i hi ↦ by
      rw [Nat.testBit_mod_two_pow]; simp [hi]
    have hbit_k : s.testBit k = decide (s / 2 ^ k = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases eq_or_ne (s / 2 ^ k) 0 with h0 | hnz <;> [simp [h0];
        simp [Nat.le_antisymm (Nat.lt_succ_iff.mp hs₁) (Nat.pos_of_ne_zero hnz)]]
    have hsub : Finset.filter (fun i ↦ (s % 2 ^ k).testBit i) (Finset.range k) =
        (Finset.filter (fun i ↦ s.testBit i) (Finset.range (k + 1))).erase k := by
      ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; constructor
      · rintro ⟨hi, hti⟩; exact ⟨hi.ne, Nat.lt_succ_of_lt hi, by rwa [hbit_lt i hi]⟩
      · rintro ⟨hne, hi, hti⟩
        have hik : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hne
        exact ⟨hik, by rwa [← hbit_lt i hik]⟩
    rcases eq_or_ne (s / 2 ^ k) 0 with hz | hnz
    · have hkmem : k ∉ Finset.filter (fun i ↦ s.testBit i) (Finset.range (k + 1)) := by
        simp [hbit_k, hz]
      rw [hcard, ite_eq_left_iff.mpr fun h ↦ absurd hz h, Nat.one_mul, ih hs₂, hsub,
        Finset.erase_eq_of_notMem hkmem]
    · have hs1 : s / 2 ^ k = 1 :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp hs₁) (Nat.pos_of_ne_zero hnz)
      have hkmem : k ∈ Finset.filter (fun i ↦ s.testBit i) (Finset.range (k + 1)) := by
        simp [hbit_k, hs1]
      rw [hcard, ite_eq_right_iff.mpr fun h ↦ absurd h hnz, ih hs₂, hsub,
        ← Finset.card_erase_add_one hkmem, pow_succ', mul_comm 3 _]

/-- Total count of binary carryless triples below `2 ^ k`: the sum over `s < 2 ^ k` of
`#{(a, b) ∈ range (2 ^ k) ×ˢ range (2 ^ k) | CarrylessAddLe a b s}` equals `4 ^ k`. -/
theorem card_carrylessAddLe_sum_pow_two (k : ℕ) :
    ∑ s ∈ Finset.range (2 ^ k),
        ((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).filter
          fun p ↦ CarrylessAddLe p.1 p.2 s).card =
      4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    let F : ℕ → ℕ := fun s ↦ ((Finset.range (2 ^ (k + 1)) ×ˢ Finset.range (2 ^ (k + 1))).filter
        fun p ↦ CarrylessAddLe p.1 p.2 s).card
    have hbij : ∑ s ∈ Finset.range (2 ^ (k + 1)), F s =
          ∑ q ∈ Finset.range 2 ×ˢ Finset.range (2 ^ k), F (q.1 * 2 ^ k + q.2) := by
      refine Finset.sum_nbij' (fun s ↦ (s / 2 ^ k, s % 2 ^ k)) (fun q ↦ q.1 * 2 ^ k + q.2)
        ?_ ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_product, Finset.mem_range] at hs ⊢
        exact ⟨by rw [Nat.div_lt_iff_lt_mul hk_pos, Nat.mul_comm, ← Nat.pow_succ]; exact hs,
          Nat.mod_lt s hk_pos⟩
      · intro q hq; simp only [Finset.mem_product, Finset.mem_range] at hq ⊢
        rw [Nat.pow_succ]; nlinarith
      · intro s _; exact Nat.div_add_mod' s (2 ^ k)
      · intro q hq; simp only [Finset.mem_product, Finset.mem_range] at hq
        ext <;> dsimp only <;> [exact mul_add_div_pow_two hq.2; exact mul_add_mod_pow_two hq.2]
      · intro s _; exact congrArg F (Nat.div_add_mod' s (2 ^ k)).symm
    change ∑ s ∈ Finset.range (2 ^ (k + 1)), F s = 4 ^ (k + 1)
    rw [hbij, Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ∑ s₂ ∈ Finset.range (2 ^ k), F (0 * 2 ^ k + s₂) =
          ∑ s₂ ∈ Finset.range (2 ^ k), ((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).filter
            fun p ↦ CarrylessAddLe p.1 p.2 s₂).card := Finset.sum_congr rfl fun s₂ hs₂ ↦ by
      simpa only [F, Nat.one_mul, ite_true] using card_carrylessAddLe_add_mul_two_pow
        (k := k) (s₁ := 0) (s₂ := s₂) (by decide) (Finset.mem_range.mp hs₂)
    have h1 : ∑ s₂ ∈ Finset.range (2 ^ k), F (1 * 2 ^ k + s₂) =
          3 * ∑ s₂ ∈ Finset.range (2 ^ k), ((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).filter
            fun p ↦ CarrylessAddLe p.1 p.2 s₂).card := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s₂ hs₂ ↦ by
        simpa only [F, Nat.one_ne_zero, ite_false] using card_carrylessAddLe_add_mul_two_pow
          (k := k) (s₁ := 1) (s₂ := s₂) (by decide) (Finset.mem_range.mp hs₂)
    rw [h0, h1, ih, Nat.pow_succ']; ring

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for Multinomial Lucas' Theorem at `p = 3`:
`5! / (1! 1! 3!) = 20 ≡ 2 [MOD 3]`, matching `(2! / 1! 1! 0!) * (1! / 0! 0! 1!) = 2`. -/
theorem multinomialOf_lucas_witness :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    multinomial (Finset.univ : Finset (Fin 3)) ![1, 1, 3] ≡
      ∏ j ∈ Finset.range 2,
        multinomialOf (Finset.univ : Finset (Fin 3)) (5 / 3 ^ j % 3)
          (fun i ↦ ![1, 1, 3] i / 3 ^ j % 3) [MOD 3] ∧
      multinomial (Finset.univ : Finset (Fin 3)) ![1, 1, 3] = 20 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h1 := multinomial_modEq_prod_range_multinomial (p := 3) (s := Finset.univ)
    (f := ![1, 1, 3]) (a := 2) (by decide) (by decide)
  have hsum : ∑ i : Fin 3, ![1, 1, 3] i = 5 := by decide
  rw [hsum] at h1; exact ⟨h1, by decide⟩

/-- Sharpness witness for `Nat.multinomialOf` on the RHS of Multinomial Lucas' Theorem:
at `p = 3` and `(2, 2, 1)` summing to `5`, a base-`3` carry occurs at digit `0`, causing both
`multinomial univ ![2, 2, 1] = 30 ≡ 0 [MOD 3]` and the digit-`0` `multinomialOf` factor to
vanish. -/
theorem multinomial_carry_vanishing_witness :
    multinomial (Finset.univ : Finset (Fin 3)) ![2, 2, 1] ≡ 0 [MOD 3] ∧
      multinomialOf (Finset.univ : Finset (Fin 3)) (5 / 3 ^ 0 % 3)
        (fun i ↦ ![2, 2, 1] i / 3 ^ 0 % 3) = 0 := by decide

/-- Non-vacuity witness for `Nat.CarrylessAddLe` with strict sum inequality `1 + 4 < 7` and odd
trinomial coefficient `7! / (1! 4! 2!) = 105`. -/
theorem carrylessAddLe_witness :
    CarrylessAddLe 1 4 7 ∧
      multinomial (Finset.univ : Finset (Fin 3)) ![1, 4, 2] % 2 = 1 := by decide

/-- Sharpness witness showing `a + b ≤ c` does not imply `CarrylessAddLe a b c`: `1 + 1 ≤ 2`, yet
a binary carry occurs at bit `0`, so `¬ CarrylessAddLe 1 1 2` and `2! / (1! 1! 0!) % 2 = 0`. -/
theorem not_carrylessAddLe_carry_witness :
    1 + 1 ≤ 2 ∧ ¬ CarrylessAddLe 1 1 2 ∧
      multinomial (Finset.univ : Finset (Fin 3)) ![1, 1, 0] % 2 = 0 := by decide

end Nat
