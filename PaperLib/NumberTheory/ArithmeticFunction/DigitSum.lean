/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import PaperLib.NumberTheory.CarmichaelNumber.DigitSum

/-!
# Base-`b` Sum-of-Digits Arithmetic Function

This module packages the base-`b` sum-of-digits function `n ↦ (Nat.digits b n).sum` as an
`ArithmeticFunction ℕ` (`ArithmeticFunction.digitSum`) and establishes its elementary positional
arithmetic API under standard Lean axioms.

## Main definitions

- `ArithmeticFunction.digitSum`: the base-`b` sum-of-digits function bundled as an
  `ArithmeticFunction ℕ`.

## Main results

- `ArithmeticFunction.digitSum_def`, `ArithmeticFunction.digitSum_apply`:
  definitional and pointwise evaluations.
- `ArithmeticFunction.digitSum_le`, `ArithmeticFunction.digitSum_pos`,
  `ArithmeticFunction.digitSum_eq_zero_iff`, `ArithmeticFunction.digitSum_of_lt`:
  upper bound, positivity, vanishing characterization, and single-digit evaluation.
- `ArithmeticFunction.digitSum_add_mul`, `ArithmeticFunction.digitSum_pow_mul`,
  `ArithmeticFunction.digitSum_mul_pow`, `ArithmeticFunction.digitSum_pow`,
  `ArithmeticFunction.digitSum_eq_one_iff`, `ArithmeticFunction.modEq_digitSum`:
  radix-shift identities, base powers, characterization of unit digit sum, and congruence modulo
  `b - 1`.
- `ArithmeticFunction.digitSum_add_pow_mul_of_lt`,
  `ArithmeticFunction.digitSum_sum_range_mul_pow`, `ArithmeticFunction.digitSum_geom_sum`:
  block decomposition, finite positional polynomial evaluation, and repunit geometric sums.
- `ArithmeticFunction.digitSum_ten_123`, `ArithmeticFunction.digitSum_five_123`:
  concrete evaluations in bases `10` and `5`.

## References

- L. E. Bush, *An Asymptotic Formula for the Average Sum of the Digits of Integers*,
  Amer. Math. Monthly **47** (1940), no. 3, 154–156, DOI `10.1080/00029890.1940.11990954`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008, DOI `10.1093/oso/9780199219858.001.0001`.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics **163**, AMS, 2015, DOI `10.1090/gsm/163`.
* Phakhinkon Napp Phunphayap, Passawan Noppakaew, Prapanpong Pongsriiam, *Directed graphs of
  integers with arcs determined by an arithmetic function*, arXiv:2303.13017 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace ArithmeticFunction

/-! ### 1. Definition and Pointwise Evaluation -/

/-- The base-`b` sum-of-digits function, bundled as an `ArithmeticFunction ℕ`. -/
@[expose] def digitSum (b : ℕ) : ArithmeticFunction ℕ where
  toFun := Nat.digitSum b
  map_zero' := Nat.digitSum_zero b

/-- Definitional unfolding of `ArithmeticFunction.digitSum`. -/
theorem digitSum_def (b : ℕ) :
    digitSum b = ⟨Nat.digitSum b, Nat.digitSum_zero b⟩ :=
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.digitSum` at `n : ℕ`. -/
@[simp, grind =]
theorem digitSum_apply (b n : ℕ) : digitSum b n = (Nat.digits b n).sum :=
  rfl

private lemma digitSum_zero_base (n : ℕ) : digitSum 0 n = n := by
  rcases n with _ | n <;> simp

private lemma digitSum_one_base (n : ℕ) : digitSum 1 n = n := by
  simp

/-! ### 2. Bounds, Positivity, Vanishing, and Single-Digit Values -/

/-- The base-`b` digit sum of `n` never exceeds `n`. -/
theorem digitSum_le (b n : ℕ) : digitSum b n ≤ n :=
  Nat.digitSum_le b n

/-- For every base `b` and every positive natural number `n`, `digitSum b n` is positive. -/
theorem digitSum_pos {b n : ℕ} (hn : 0 < n) : 0 < digitSum b n := by
  rcases b with _ | _ | b
  · rw [digitSum_zero_base]; exact hn
  · rw [digitSum_one_base]; exact hn
  · exact (Nat.digitSum_pos_iff (by omega)).mpr hn

/-- The base-`b` digit sum of `n` vanishes if and only if `n = 0`. -/
theorem digitSum_eq_zero_iff {b n : ℕ} : digitSum b n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hn
    have hpos : 0 < digitSum b n := digitSum_pos (Nat.pos_of_ne_zero hn)
    omega
  · subst h
    simp

/-- If `n < b`, then the base-`b` digit sum of `n` is `n` itself. -/
theorem digitSum_of_lt {b n : ℕ} (hn : n < b) : digitSum b n = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact Nat.digitSum_of_lt (by omega) hn

/-! ### 3. Radix Shifts, Powers of the Base, and Modular Congruence -/

/-- Appending a base-`b` low digit `a < b` to `n` adds `a` to the digit sum:
`digitSum b (a + b * n) = a + digitSum b n`. -/
theorem digitSum_add_mul {b a : ℕ} (ha : a < b) (n : ℕ) :
    digitSum b (a + b * n) = a + digitSum b n := by
  rcases b with _ | _ | b
  · omega
  · obtain rfl : a = 0 := by omega
    simp
  · rcases eq_or_ne a 0 with rfl | ha0
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [digitSum_apply, zero_add]
        rw [← zero_add ((b + 1 + 1) * n),
          Nat.digits_add (b + 1 + 1) (by omega) 0 n ha (Or.inr hn0)]
        simp
    · simp [Nat.digits_add _ (by omega) a n ha (Or.inl ha0)]

/-- For `1 < b`, multiplying `n` on the left by `b ^ k` preserves its base-`b` digit sum. -/
theorem digitSum_pow_mul {b : ℕ} (hb : 1 < b) (k n : ℕ) :
    digitSum b (b ^ k * n) = digitSum b n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp [Nat.digits_base_pow_mul hb (Nat.pos_of_ne_zero hn0)]

/-- For `1 < b`, multiplying `n` on the right by `b ^ k` preserves its base-`b` digit sum. -/
theorem digitSum_mul_pow {b : ℕ} (hb : 1 < b) (n k : ℕ) :
    digitSum b (n * b ^ k) = digitSum b n := by
  rw [mul_comm, digitSum_pow_mul hb k n]

/-- For `1 < b`, every power `b ^ k` has base-`b` digit sum equal to `1`. -/
theorem digitSum_pow {b : ℕ} (hb : 1 < b) (k : ℕ) : digitSum b (b ^ k) = 1 :=
  Nat.digitSum_pow hb k

/-- For `1 < b`, `digitSum b n = 1` if and only if `n` is a power of `b`. -/
theorem digitSum_eq_one_iff {b n : ℕ} (hb : 1 < b) :
    digitSum b n = 1 ↔ ∃ k : ℕ, n = b ^ k :=
  Nat.digitSum_eq_one_iff_exists_pow hb

/-- Every natural number `n` is congruent to its base-`b` digit sum modulo `b - 1`. -/
theorem modEq_digitSum (b n : ℕ) : n ≡ digitSum b n [MOD (b - 1)] := by
  rcases b with _ | _ | b
  · rw [digitSum_zero_base]
  · rw [digitSum_one_base]
  · exact (Nat.digitSum_modEq (b + 1) n (Nat.succ_pos b)).symm

/-! ### 4. Positional Decompositions, Geometric Sums, and Concrete Evaluations -/

/-- Splitting `x + b ^ k * y` at a power `b ^ k > x` adds the base-`b` digit sums:
`digitSum b (x + b ^ k * y) = digitSum b x + digitSum b y`. -/
theorem digitSum_add_pow_mul_of_lt {b k x : ℕ} (hx : x < b ^ k) (y : ℕ) :
    digitSum b (x + b ^ k * y) = digitSum b x + digitSum b y := by
  rcases b with _ | _ | b
  · rcases k with _ | k
    · obtain rfl : x = 0 := by simpa using hx
      simp
    · simp at hx
  · obtain rfl : x = 0 := by simpa using hx
    simp
  · induction k generalizing x with
    | zero =>
      obtain rfl : x = 0 := by simpa using hx
      simp
    | succ k ih =>
      have hx_mod : x % (b + 2) < b + 2 := Nat.mod_lt x (by omega)
      have hx_div : x / (b + 2) < (b + 2) ^ k :=
        Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hx; exact hx)
      have h_eq :
          x + (b + 2) ^ (k + 1) * y =
            x % (b + 2) + (b + 2) * (x / (b + 2) + (b + 2) ^ k * y) := by
        conv_lhs => rw [← Nat.div_add_mod x (b + 2)]
        rw [pow_succ']
        ring
      rw [h_eq, digitSum_add_mul hx_mod, ih hx_div]
      conv_rhs =>
        rw [← Nat.div_add_mod x (b + 2), add_comm ((b + 2) * (x / (b + 2))) (x % (b + 2)),
          digitSum_add_mul hx_mod]
      ring

private lemma sum_range_mul_pow_lt {b k : ℕ} {d : ℕ → ℕ} (hd : ∀ i < k, d i < b) :
    ∑ i ∈ Finset.range k, d i * b ^ i < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih fun i hi ↦ hd i (Nat.lt_succ_of_lt hi)
    have hk := hd k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ, pow_succ']
    calc
      ∑ i ∈ Finset.range k, d i * b ^ i + d k * b ^ k
        < b ^ k + d k * b ^ k := Nat.add_lt_add_right ih' _
      _ = (d k + 1) * b ^ k := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_right (b ^ k) hk

/-- Base-`b` digit sum of a finite positional expansion `∑ i ∈ Finset.range k, d i * b ^ i`
with digits `d i < b` equals `∑ i ∈ Finset.range k, d i`. -/
theorem digitSum_sum_range_mul_pow {b : ℕ} (k : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i < k, d i < b) :
    digitSum b (∑ i ∈ Finset.range k, d i * b ^ i) = ∑ i ∈ Finset.range k, d i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd_k : ∀ i < k, d i < b := fun i hi ↦ hd i (Nat.lt_succ_of_lt hi)
    have hlt : ∑ i ∈ Finset.range k, d i * b ^ i < b ^ k := sum_range_mul_pow_lt hd_k
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_comm (d k) (b ^ k),
      digitSum_add_pow_mul_of_lt hlt (d k), ih hd_k,
      digitSum_of_lt (hd k (Nat.lt_succ_self k))]

/-- For `1 < b`, the base-`b` digit sum of the repunit geometric sum `∑ i ∈ Finset.range k, b ^ i`
is `k`. -/
theorem digitSum_geom_sum {b : ℕ} (hb : 1 < b) (k : ℕ) :
    digitSum b (∑ i ∈ Finset.range k, b ^ i) = k := by
  simpa using digitSum_sum_range_mul_pow k (fun _ ↦ 1) (fun _ _ ↦ hb)

private lemma digitSum_ofDigits_eq {b n : ℕ} (hb : 1 < b) (L : List ℕ)
    (hof : Nat.ofDigits b L = n) (hL : ∀ d ∈ L, d < b) :
    digitSum b n = L.sum := by
  change Nat.digitSum b n = L.sum
  rw [← hof]
  exact Nat.digitSum_ofDigits hb hL

/-- Concrete base-`10` evaluation: `digitSum 10 123 = 6`. -/
theorem digitSum_ten_123 : digitSum 10 123 = 6 := by
  rw [digitSum_ofDigits_eq (by omega) [3, 2, 1] (by norm_num [Nat.ofDigits]) (by decide)]
  norm_num

/-- Concrete base-`5` evaluation: `digitSum 5 123 = 11`. -/
theorem digitSum_five_123 : digitSum 5 123 = 11 := by
  rw [digitSum_ofDigits_eq (by omega) [3, 4, 4] (by norm_num [Nat.ofDigits]) (by decide)]
  norm_num

end ArithmeticFunction

end
