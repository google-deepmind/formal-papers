/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.NontrivialDivisor
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Negative-Binomial Dirichlet Inversion and Shifted Generating Polynomials

This module establishes the negative-binomial Dirichlet inversion pair between MacMahon's
non-trivial divisor function `ArithmeticFunction.nontrivialDivisor` ($c_L$) and Lettington–Schmidt's
associated divisor function `ArithmeticFunction.assocDivisorNeg` ($c_L^{(-L)}$), together with the
shifted polynomial generating identity over arbitrary commutative rings and concrete benchmark
evaluations under standard Lean axioms:

1. **Truncated negative-binomial ring identity and Dirichlet inversion (`ArithmeticFunction`)**:
   proves the truncated negative-binomial identity `exists_one_sub_pow_mul_sum_choose` in any
   commutative ring and combines it with `(1 - μ) * ζ = ζ - 1` and `Ω`-filtration vanishing to
   derive finite (`Finset.range (M + 1)` for `M ≥ Ω(n)`) and infinite-series (`Summable`,
   `HasSum`, `tsum`) negative-binomial inversions in both directions.
2. **Shifted polynomial generating identity**: proves that over any commutative ring `R`,
   `∑ L ∈ Icc 1 M, (x - 1) ^ (L - 1) * c_L(n) = ∑ L ∈ Icc 1 M, x ^ (L - 1) * c_L^{(-L)}(n)`
   for every `M ≥ Ω(n)` (and in particular at `M = Ω(n)`).
3. **Concrete benchmark evaluations**: evaluates `nontrivialDivisor` and `assocDivisorNeg` across
   all relevant lengths at `n = 6`, `n = 12`, and `n = 24`.

## Main results

* `ArithmeticFunction.exists_one_sub_pow_mul_sum_choose`: truncated negative-binomial identity in
  an arbitrary commutative ring.
* `ArithmeticFunction.sum_range_choose_mul_assocDivisorNeg_of_le`,
  `ArithmeticFunction.sum_range_choose_mul_assocDivisorNeg`,
  `ArithmeticFunction.summable_choose_mul_assocDivisorNeg`,
  `ArithmeticFunction.hasSum_choose_mul_assocDivisorNeg`,
  `ArithmeticFunction.tsum_choose_mul_assocDivisorNeg`: finite and infinite negative-binomial
  inversion recovering `nontrivialDivisor` from `assocDivisorNeg`.
* `ArithmeticFunction.sum_range_alternating_choose_mul_nontrivialDivisor_of_le`,
  `ArithmeticFunction.sum_range_alternating_choose_mul_nontrivialDivisor`,
  `ArithmeticFunction.summable_alternating_choose_mul_nontrivialDivisor`,
  `ArithmeticFunction.hasSum_alternating_choose_mul_nontrivialDivisor`,
  `ArithmeticFunction.tsum_alternating_choose_mul_nontrivialDivisor`: dual finite and infinite
  negative-binomial inversion recovering `assocDivisorNeg` from `nontrivialDivisor`.
* `ArithmeticFunction.sum_Icc_sub_one_pow_mul_nontrivialDivisor_of_le`,
  `ArithmeticFunction.sum_Icc_sub_one_pow_mul_nontrivialDivisor`: shifted polynomial generating
  identity over arbitrary commutative rings.
* `ArithmeticFunction.nontrivialDivisor_six`, `ArithmeticFunction.assocDivisorNeg_six`,
  `ArithmeticFunction.nontrivialDivisor_twelve`, `ArithmeticFunction.assocDivisorNeg_twelve`,
  `ArithmeticFunction.nontrivialDivisor_twenty_four`,
  `ArithmeticFunction.assocDivisorNeg_twenty_four`: benchmark evaluations at `n = 6, 12, 24`.

## References

* P. A. MacMahon, *Combinatory Analysis*, Vol. 1, Cambridge University Press (1915).
* S. Hill, M. N. Huxley, M. C. Lettington, and K. M. Schmidt, *Ramanujan J.* **51** (2020),
  611–628.
* M. C. Lettington and K. M. Schmidt, *Integers* **20** (2020), #A61.
* Harry Hylock, Matthew C. Lettington, Karl Michael Schmidt, *On c-polynomial factorisations*,
  arXiv:2609.38567 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace ArithmeticFunction

open scoped zeta Moebius Omega

/-! ### Negative-binomial Dirichlet inversion and polynomial generating identity -/

section NegativeBinomialInversionAndPolynomial

private lemma sum_apply_int {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℤ) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma intCast_mul_apply (c : ℤ) (f : ArithmeticFunction ℤ) (n : ℕ) :
    ((c : ArithmeticFunction ℤ) * f) n = c * f n := by
  rw [← zsmul_one, smul_mul_assoc, one_mul]; rfl

private lemma one_sub_mul_sum_choose_succ {A : Type*} [CommRing A] (u : A) (m M : ℕ) :
    (1 - u) * ∑ k ∈ Finset.range (M + 1), ((k + m + 1).choose k : A) * u ^ k =
      (∑ k ∈ Finset.range (M + 1), ((k + m).choose k : A) * u ^ k) -
        ((M + m + 1).choose M : A) * u ^ (M + 1) := by
  induction M with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.choose_zero_right,
      Nat.cast_one, _root_.pow_zero, _root_.pow_one, mul_one, one_mul]
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ _ (M + 1)]
    have hpas : (M + 1 + m + 1).choose (M + 1) =
        (M + m + 1).choose M + (M + 1 + m).choose (M + 1) := by
      rw [show M + 1 + m + 1 = M + m + 1 + 1 by omega, show M + 1 + m = M + m + 1 by omega,
        Nat.choose_succ_succ]
    push_cast [hpas]; ring

/-- Truncated negative-binomial identity in any commutative ring `A`: for `l ≥ 1`, `M : ℕ`, and
`u : A`, `(1 - u) ^ l * ∑ k ∈ range (M + 1), (k + l - 1).choose k * u ^ k = 1 - u ^ (M + 1) * P`
for some `P : A`. -/
theorem exists_one_sub_pow_mul_sum_choose {A : Type*} [CommRing A] {l : ℕ} (hl : 1 ≤ l)
    (M : ℕ) (u : A) :
    ∃ P : A,
      (1 - u) ^ l * ∑ k ∈ Finset.range (M + 1), ((k + l - 1).choose k : A) * u ^ k =
        1 - u ^ (M + 1) * P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  clear hl
  simp only [← add_assoc, Nat.add_sub_cancel]
  induction m with
  | zero =>
    refine ⟨1, ?_⟩
    rw [_root_.pow_one, mul_one]
    induction M with
    | zero => simp
    | succ M ihM =>
      rw [Finset.sum_range_succ, mul_add, ihM, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
      ring
  | succ m ihm =>
    obtain ⟨P, hP⟩ := ihm
    refine ⟨P + ((M + m + 1).choose M : A) * (1 - u) ^ (m + 1), ?_⟩
    calc
      (1 - u) ^ (m + 1 + 1) * ∑ k ∈ Finset.range (M + 1), ((k + m + 1).choose k : A) * u ^ k
        = (1 - u) ^ (m + 1) *
            ((1 - u) * ∑ k ∈ Finset.range (M + 1), ((k + m + 1).choose k : A) * u ^ k) := by
          rw [_root_.pow_succ, mul_assoc]
      _ = (1 - u) ^ (m + 1) *
            ((∑ k ∈ Finset.range (M + 1), ((k + m).choose k : A) * u ^ k) -
              ((M + m + 1).choose M : A) * u ^ (M + 1)) := by rw [one_sub_mul_sum_choose_succ]
      _ = 1 - u ^ (M + 1) * P -
            (1 - u) ^ (m + 1) * (((M + m + 1).choose M : A) * u ^ (M + 1)) := by rw [mul_sub, hP]
      _ = 1 - u ^ (M + 1) * (P + ((M + m + 1).choose M : A) * (1 - u) ^ (m + 1)) := by ring

private lemma sum_range_dirichlet_inv_aux (s : ℤ) (v z : ArithmeticFunction ℤ)
    (hv1 : v 1 = 0) (hz : (1 - (s : ArithmeticFunction ℤ) * v) * z = 1)
    {l : ℕ} (hl : 1 ≤ l) {n M : ℕ} (hM : cardFactors n ≤ M) :
    ∑ k ∈ Finset.range (M + 1), s ^ k * ((k + l - 1).choose k : ℤ) * (v ^ (k + l)) n =
      ((z * v) ^ l) n := by
  let u : ArithmeticFunction ℤ := (s : ArithmeticFunction ℤ) * v
  obtain ⟨P, hP⟩ := exists_one_sub_pow_mul_sum_choose hl M u
  have hconv := congrArg (fun f : ArithmeticFunction ℤ ↦ f * (z ^ l * v ^ l)) hP
  have huz : (1 - u) ^ l * z ^ l = 1 := by rw [← mul_pow, hz, one_pow]
  have hlhs :
      ((1 - u) ^ l * ∑ k ∈ Finset.range (M + 1),
          ((k + l - 1).choose k : ArithmeticFunction ℤ) * u ^ k) * (z ^ l * v ^ l) =
      ∑ k ∈ Finset.range (M + 1),
        ((s ^ k * ((k + l - 1).choose k : ℤ) : ℤ) : ArithmeticFunction ℤ) * v ^ (k + l) := by
    calc
      ((1 - u) ^ l * ∑ k ∈ Finset.range (M + 1),
            ((k + l - 1).choose k : ArithmeticFunction ℤ) * u ^ k) * (z ^ l * v ^ l)
        = ((1 - u) ^ l * z ^ l) *
            ((∑ k ∈ Finset.range (M + 1),
              ((k + l - 1).choose k : ArithmeticFunction ℤ) * u ^ k) * v ^ l) := by ring
      _ = ∑ k ∈ Finset.range (M + 1),
            ((s ^ k * ((k + l - 1).choose k : ℤ) : ℤ) : ArithmeticFunction ℤ) * v ^ (k + l) := by
          rw [huz, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [u]
          rw [mul_pow, mul_assoc, mul_assoc, ← _root_.pow_add]
          push_cast; ring
  have hrhs :
      (1 - u ^ (M + 1) * P) * (z ^ l * v ^ l) =
        (z * v) ^ l -
          ((s ^ (M + 1) : ℤ) : ArithmeticFunction ℤ) * (v ^ (l + M + 1) * (P * z ^ l)) := by
    calc
      (1 - u ^ (M + 1) * P) * (z ^ l * v ^ l)
        = (z * v) ^ l - u ^ (M + 1) * v ^ l * (P * z ^ l) := by rw [mul_pow]; ring
      _ = (z * v) ^ l -
            ((s ^ (M + 1) : ℤ) : ArithmeticFunction ℤ) * (v ^ (l + M + 1) * (P * z ^ l)) := by
          have hv : v ^ (l + M + 1) = v ^ (M + 1) * v ^ l := by
            rw [show l + M + 1 = M + 1 + l by omega, _root_.pow_add]
          dsimp [u]
          rw [mul_pow, hv]
          push_cast; ring
  rw [hlhs, hrhs] at hconv
  have heval := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) hconv
  rw [sum_apply_int, sub_apply, intCast_mul_apply,
    pow_mul_apply_eq_zero_of_cardFactors_lt hv1 _ (by omega : cardFactors n < l + M + 1),
    mul_zero, sub_zero] at heval
  rw [← heval]
  exact Finset.sum_congr rfl fun k _ ↦ (intCast_mul_apply _ _ n).symm

/-- Negative-binomial Dirichlet inversion up to any bound `M ≥ Ω(n)`: for `l ≥ 1`,
`∑ k ∈ range (M + 1), (k + l - 1).choose k * c_{k + l}^{(-(k + l))}(n) = c_l(n)`. -/
theorem sum_range_choose_mul_assocDivisorNeg_of_le {l : ℕ} (hl : 1 ≤ l) {n M : ℕ}
    (hM : cardFactors n ≤ M) :
    ∑ k ∈ Finset.range (M + 1), ((k + l - 1).choose k : ℤ) * assocDivisorNeg (k + l) n =
      nontrivialDivisor l n := by
  have h := sum_range_dirichlet_inv_aux 1 oneSubMoebius (ζ : ArithmeticFunction ℤ)
    oneSubMoebius_one (by rw [Int.cast_one, one_mul, oneSubMoebius_def, sub_sub_cancel,
      moebius_mul_coe_zeta]) hl hM
  have hzv : ((ζ : ArithmeticFunction ℤ) * oneSubMoebius) ^ l = nontrivialDivisor l := by
    rw [mul_comm, mul_pow, ← assocDivisorNeg_def, assocDivisorNeg_mul_zeta_pow]
  rw [hzv, natCoe_apply] at h
  simpa only [one_pow, one_mul, assocDivisorNeg_def] using h

/-- **Negative-binomial Dirichlet inversion** (`Finset.range` form): for `l ≥ 1` and `n : ℕ`,
`∑ k ∈ range (Ω(n) + 1), (k + l - 1).choose k * c_{k + l}^{(-(k + l))}(n) = c_l(n)`. -/
theorem sum_range_choose_mul_assocDivisorNeg {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    ∑ k ∈ Finset.range (cardFactors n + 1),
        ((k + l - 1).choose k : ℤ) * assocDivisorNeg (k + l) n =
      nontrivialDivisor l n :=
  sum_range_choose_mul_assocDivisorNeg_of_le hl le_rfl

private lemma choose_mul_assocDivisorNeg_eq_zero {l n k : ℕ} (hk : cardFactors n < k + l) :
    ((k + l - 1).choose k : ℤ) * assocDivisorNeg (k + l) n = 0 := by
  rw [assocDivisorNeg_eq_zero_of_cardFactors_lt hk, mul_zero]

/-- The sequence `k ↦ (k + l - 1).choose k * c_{k + l}^{(-(k + l))}(n)` has finite support and is
therefore summable in `ℤ`. -/
theorem summable_choose_mul_assocDivisorNeg (l n : ℕ) :
    Summable fun k : ℕ ↦ ((k + l - 1).choose k : ℤ) * assocDivisorNeg (k + l) n := by
  refine summable_of_ne_finset_zero (s := Finset.range (cardFactors n + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact choose_mul_assocDivisorNeg_eq_zero (by omega)

/-- `HasSum` form of negative-binomial Dirichlet inversion for `l ≥ 1`. -/
theorem hasSum_choose_mul_assocDivisorNeg {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + l - 1).choose k : ℤ) * assocDivisorNeg (k + l) n)
      (nontrivialDivisor l n : ℤ) := by
  rw [← sum_range_choose_mul_assocDivisorNeg hl n]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact choose_mul_assocDivisorNeg_eq_zero (by omega)

/-- Infinite-series (`tsum`) form of negative-binomial Dirichlet inversion for `l ≥ 1`:
`∑' k : ℕ, ((k + l - 1).choose k : ℤ) * assocDivisorNeg (k + l) n = nontrivialDivisor l n`. -/
theorem tsum_choose_mul_assocDivisorNeg {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    ∑' k : ℕ, ((k + l - 1).choose k : ℤ) * assocDivisorNeg (k + l) n =
      nontrivialDivisor l n :=
  (hasSum_choose_mul_assocDivisorNeg hl n).tsum_eq

/-- Dual negative-binomial Dirichlet inversion up to any bound `M ≥ Ω(n)`: for `l ≥ 1`,
`∑ k ∈ range (M + 1), (-1)^k * (k + l - 1).choose k * c_{k + l}(n) = c_l^{(-l)}(n)`. -/
theorem sum_range_alternating_choose_mul_nontrivialDivisor_of_le {l : ℕ} (hl : 1 ≤ l) {n M : ℕ}
    (hM : cardFactors n ≤ M) :
    ∑ k ∈ Finset.range (M + 1),
        (-1) ^ k * ((k + l - 1).choose k : ℤ) * (nontrivialDivisor (k + l) n : ℤ) =
      assocDivisorNeg l n := by
  have hz : (1 - (-1 : ℤ) * (zetaSubOne : ArithmeticFunction ℤ)) * μ = 1 := by
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add, coe_zetaSubOne, add_sub_cancel,
      coe_zeta_mul_moebius]
  have h := sum_range_dirichlet_inv_aux (-1) (zetaSubOne : ArithmeticFunction ℤ) μ
    (by simp) hz hl hM
  have hzv : (μ * (zetaSubOne : ArithmeticFunction ℤ)) ^ l = assocDivisorNeg l := by
    rw [mul_comm, coe_zetaSubOne, sub_mul, coe_zeta_mul_moebius, one_mul, ← oneSubMoebius_def,
      assocDivisorNeg_def]
  rw [hzv] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_zetaSubOne, ← coe_nontrivialDivisor, natCoe_apply]

/-- **Dual negative-binomial Dirichlet inversion** (`Finset.range` form): for `l ≥ 1` and `n : ℕ`,
`∑ k ∈ range (Ω(n) + 1), (-1)^k * (k + l - 1).choose k * c_{k + l}(n) = c_l^{(-l)}(n)`. -/
theorem sum_range_alternating_choose_mul_nontrivialDivisor {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    ∑ k ∈ Finset.range (cardFactors n + 1),
        (-1) ^ k * ((k + l - 1).choose k : ℤ) * (nontrivialDivisor (k + l) n : ℤ) =
      assocDivisorNeg l n :=
  sum_range_alternating_choose_mul_nontrivialDivisor_of_le hl le_rfl

private lemma alternating_choose_mul_nontrivialDivisor_eq_zero {l n k : ℕ}
    (hk : cardFactors n < k + l) :
    (-1) ^ k * ((k + l - 1).choose k : ℤ) * (nontrivialDivisor (k + l) n : ℤ) = 0 := by
  rw [nontrivialDivisor_eq_zero_of_cardFactors_lt hk, Nat.cast_zero, mul_zero]

/-- The sequence `k ↦ (-1)^k * (k + l - 1).choose k * c_{k + l}(n)` has finite support and is
therefore summable in `ℤ`. -/
theorem summable_alternating_choose_mul_nontrivialDivisor (l n : ℕ) :
    Summable fun k : ℕ ↦
      (-1) ^ k * ((k + l - 1).choose k : ℤ) * (nontrivialDivisor (k + l) n : ℤ) := by
  refine summable_of_ne_finset_zero (s := Finset.range (cardFactors n + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact alternating_choose_mul_nontrivialDivisor_eq_zero (by omega)

/-- `HasSum` form of dual negative-binomial Dirichlet inversion for `l ≥ 1`. -/
theorem hasSum_alternating_choose_mul_nontrivialDivisor {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦ (-1) ^ k * ((k + l - 1).choose k : ℤ) * (nontrivialDivisor (k + l) n : ℤ))
      (assocDivisorNeg l n) := by
  rw [← sum_range_alternating_choose_mul_nontrivialDivisor hl n]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact alternating_choose_mul_nontrivialDivisor_eq_zero (by omega)

/-- Infinite-series (`tsum`) form of dual negative-binomial Dirichlet inversion for `l ≥ 1`. -/
theorem tsum_alternating_choose_mul_nontrivialDivisor {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    ∑' k : ℕ, (-1) ^ k * ((k + l - 1).choose k : ℤ) * (nontrivialDivisor (k + l) n : ℤ) =
      assocDivisorNeg l n :=
  (hasSum_alternating_choose_mul_nontrivialDivisor hl n).tsum_eq

/-- **Shifted polynomial generating identity** up to any bound `M ≥ Ω(n)` over a commutative ring
`R`: `∑ L ∈ Icc 1 M, (x - 1) ^ (L - 1) * c_L(n) = ∑ L ∈ Icc 1 M, x ^ (L - 1) * c_L^{(-L)}(n)`. -/
theorem sum_Icc_sub_one_pow_mul_nontrivialDivisor_of_le {R : Type*} [CommRing R] {n M : ℕ}
    (hM : cardFactors n ≤ M) (x : R) :
    ∑ L ∈ Finset.Icc 1 M, (x - 1) ^ (L - 1) * (nontrivialDivisor L n : R) =
      ∑ L ∈ Finset.Icc 1 M, x ^ (L - 1) * (assocDivisorNeg L n : R) := by
  -- Step 1: reindex `L ∈ Icc 1 M` to `m ∈ range M` via `L = m + 1`.
  have hIcc : ∀ g : ℕ → R, ∑ L ∈ Finset.Icc 1 M, g L = ∑ m ∈ Finset.range M, g (m + 1) := by
    intro g
    have hmap : Finset.Icc 1 M = (Finset.range M).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext y
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun hy ↦ ⟨y - 1, by omega, by omega⟩, by rintro ⟨a, ha, rfl⟩; omega⟩
    rw [hmap, Finset.sum_map]; rfl
  rw [hIcc, hIcc]
  simp only [Nat.add_sub_cancel]
  symm
  -- Step 2: expand `x ^ j = ((x - 1) + 1) ^ j` and swap the finite sums.
  have hxpow : ∀ j ∈ Finset.range M,
      x ^ j * (assocDivisorNeg (j + 1) n : R) =
        ∑ m ∈ Finset.range M,
          (x - 1) ^ m * (((j.choose m : ℤ) * assocDivisorNeg (j + 1) n : ℤ) : R) := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hexp : x ^ j = ∑ m ∈ Finset.range M, (x - 1) ^ m * (j.choose m : R) := by
      rw [show x ^ j = ((x - 1) + 1) ^ j by ring, add_pow]
      simp only [one_pow, mul_one]
      refine Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ M)) fun m _ hmj ↦ ?_
      rw [Finset.mem_range, not_lt] at hmj
      rw [Nat.choose_eq_zero_of_lt (by omega : j < m), Nat.cast_zero, mul_zero]
    rw [hexp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast; ring
  rw [Finset.sum_congr rfl hxpow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmM : m < M := Finset.mem_range.mp hm
  rw [← Finset.mul_sum, ← Int.cast_sum]
  congr 1
  -- Step 3: evaluate the inner `j`-sum by negative-binomial Dirichlet inversion at `l = m + 1`.
  have hinner :
      ∑ j ∈ Finset.range M, (j.choose m : ℤ) * assocDivisorNeg (j + 1) n =
        nontrivialDivisor (m + 1) n := by
    rw [show M = m + (M - m) by omega, Finset.sum_range_add]
    have hlow : ∑ j ∈ Finset.range m, (j.choose m : ℤ) * assocDivisorNeg (j + 1) n = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, zero_mul]
    rw [hlow, zero_add]
    have hshift :
        ∑ k ∈ Finset.range (M - m), ((m + k).choose m : ℤ) * assocDivisorNeg (m + k + 1) n =
          ∑ k ∈ Finset.range (M - m),
            ((k + (m + 1) - 1).choose k : ℤ) * assocDivisorNeg (k + (m + 1)) n :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show k + (m + 1) - 1 = k + m by omega, add_comm m k, Nat.choose_symm_add, add_assoc]
    rw [hshift, ← sum_range_choose_mul_assocDivisorNeg_of_le (Nat.succ_le_succ (Nat.zero_le m)) hM]
    refine Finset.sum_subset (Finset.range_mono (by omega : M - m ≤ M + 1)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact choose_mul_assocDivisorNeg_eq_zero (by omega)
  rw [hinner, Int.cast_natCast]

/-- **Shifted polynomial generating identity** over any commutative ring `R`: for every `n : ℕ`
(in particular for `1 < n`, where `1 ≤ Ω(n)`) and every `x : R`,
`∑ L ∈ Icc 1 (Ω(n)), (x - 1) ^ (L - 1) * c_L(n) =
∑ L ∈ Icc 1 (Ω(n)), x ^ (L - 1) * c_L^{(-L)}(n)`. -/
theorem sum_Icc_sub_one_pow_mul_nontrivialDivisor {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ∑ L ∈ Finset.Icc 1 (cardFactors n), (x - 1) ^ (L - 1) * (nontrivialDivisor L n : R) =
      ∑ L ∈ Finset.Icc 1 (cardFactors n), x ^ (L - 1) * (assocDivisorNeg L n : R) :=
  sum_Icc_sub_one_pow_mul_nontrivialDivisor_of_le le_rfl x

end NegativeBinomialInversionAndPolynomial

/-! ### Concrete benchmark witnesses (`n = 6, 12, 24`) -/

section Benchmarks

private lemma two_pow_mul_three_factorization (e : ℕ) (he : e ≠ 0) :
    (2 ^ e * 3).primeFactors = {2, 3} ∧
      (2 ^ e * 3).factorization 2 = e ∧ (2 ^ e * 3).factorization 3 = 1 := by
  have h20 : 2 ^ e ≠ 0 := pow_ne_zero e (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.primeFactors_mul h20 (by decide), Nat.primeFactors_pow 2 he,
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  · rw [Nat.factorization_mul h20 (by decide), add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization Nat.prime_three,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]
  · rw [Nat.factorization_mul h20 (by decide), add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization Nat.prime_three,
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add]

private lemma eval_two_pow_mul_three (e : ℕ) (he : e ≠ 0) (L : ℕ) :
    nontrivialDivisor L (2 ^ e * 3) =
      (∑ k ∈ Finset.range (L + 1),
        (-1) ^ k * (L.choose k : ℤ) *
          (((e + L - k - 1).choose e : ℤ) * ((1 + L - k - 1).choose 1 : ℤ))).toNat := by
  obtain ⟨hpf, hf2, hf3⟩ := two_pow_mul_three_factorization e he
  have h := cast_nontrivialDivisor_eq_sum_choose (by positivity : 2 ^ e * 3 ≠ 0) L
  rw [hpf] at h
  have h2 : (nontrivialDivisor L (2 ^ e * 3) : ℤ) =
      ∑ k ∈ Finset.range (L + 1),
        (-1) ^ k * (L.choose k : ℤ) *
          (((e + L - k - 1).choose e : ℤ) * ((1 + L - k - 1).choose 1 : ℤ)) := by
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), hf2, hf3]
  have hto := congrArg Int.toNat h2
  rwa [Int.toNat_natCast] at hto

private lemma assoc_two_pow_mul_three (e : ℕ) (he : e ≠ 0) (L : ℕ) :
    assocDivisorNeg L (2 ^ e * 3) =
      ∑ k ∈ Finset.range (L + 1),
        (-1) ^ k * (L.choose k : ℤ) *
          (((-1) ^ e * (k.choose e : ℤ)) * (-(k.choose 1 : ℤ))) := by
  obtain ⟨hpf, hf2, hf3⟩ := two_pow_mul_three_factorization e he
  rw [assocDivisorNeg_eq_sum_choose (by positivity : 2 ^ e * 3 ≠ 0) L, hpf]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), hf2, hf3, _root_.pow_one, neg_one_mul]

/-- Benchmark values of MacMahon's `nontrivialDivisor` at `n = 6 = 2 · 3` (`Ω(6) = 2`). -/
theorem nontrivialDivisor_six :
    (nontrivialDivisor 1 6, nontrivialDivisor 2 6, nontrivialDivisor 3 6) = (1, 2, 0) := by
  have h6 : (6 : ℕ) = 2 ^ 1 * 3 := rfl
  simp only [Prod.mk.injEq, h6]
  refine ⟨?_, ?_, ?_⟩ <;> · rw [eval_two_pow_mul_three 1 (by decide)]; decide

/-- Benchmark values of Lettington–Schmidt's `assocDivisorNeg` at `n = 6 = 2 · 3`. -/
theorem assocDivisorNeg_six :
    (assocDivisorNeg 1 6, assocDivisorNeg 2 6, assocDivisorNeg 3 6) = (-1, 2, 0) := by
  have h6 : (6 : ℕ) = 2 ^ 1 * 3 := rfl
  rw [Prod.mk.injEq, Prod.mk.injEq, h6]
  refine ⟨?_, ?_, ?_⟩ <;> · rw [assoc_two_pow_mul_three 1 (by decide)]; decide

/-- Benchmark values of MacMahon's `nontrivialDivisor` at `n = 12 = 2^2 · 3` (`Ω(12) = 3`). -/
theorem nontrivialDivisor_twelve :
    (nontrivialDivisor 1 12, nontrivialDivisor 2 12, nontrivialDivisor 3 12,
      nontrivialDivisor 4 12) = (1, 4, 3, 0) := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := rfl
  simp only [Prod.mk.injEq, h12]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [eval_two_pow_mul_three 2 (by decide)]; decide

/-- Benchmark values of Lettington–Schmidt's `assocDivisorNeg` at `n = 12 = 2^2 · 3`, witnessing
`#(Nat.sqfreeOrderedFactorizations 2 12) = 2 < 4 = #(Nat.fixedLengthFactorizations 2 12)`. -/
theorem assocDivisorNeg_twelve :
    (assocDivisorNeg 1 12, assocDivisorNeg 2 12, assocDivisorNeg 3 12,
      assocDivisorNeg 4 12) = (0, -2, 3, 0) := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := rfl
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, h12]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [assoc_two_pow_mul_three 2 (by decide)]; decide

/-- Benchmark values of MacMahon's `nontrivialDivisor` at `n = 24 = 2^3 · 3` (`Ω(24) = 4`). -/
theorem nontrivialDivisor_twenty_four :
    (nontrivialDivisor 1 24, nontrivialDivisor 2 24, nontrivialDivisor 3 24,
      nontrivialDivisor 4 24, nontrivialDivisor 5 24) = (1, 6, 9, 4, 0) := by
  have h24 : (24 : ℕ) = 2 ^ 3 * 3 := rfl
  simp only [Prod.mk.injEq, h24]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · rw [eval_two_pow_mul_three 3 (by decide)]; decide

/-- Benchmark values of Lettington–Schmidt's `assocDivisorNeg` at `n = 24 = 2^3 · 3`. -/
theorem assocDivisorNeg_twenty_four :
    (assocDivisorNeg 1 24, assocDivisorNeg 2 24, assocDivisorNeg 3 24,
      assocDivisorNeg 4 24, assocDivisorNeg 5 24) = (0, 0, -3, 4, 0) := by
  have h24 : (24 : ℕ) = 2 ^ 3 * 3 := rfl
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, h24]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · rw [assoc_two_pow_mul_three 3 (by decide)]; decide

end Benchmarks

end ArithmeticFunction
