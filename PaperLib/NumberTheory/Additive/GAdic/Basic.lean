/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# $\mathcal{G}$-adic Numeration Systems

This module develops the foundational theory of $\mathcal{G}$-adic (Cantor mixed-radix) numeration
systems on `ℕ`. A $\mathcal{G}$-adic sequence `g : ℕ → ℕ` is a strictly increasing divisibility
chain starting at `g 0 = 1`, with quotient bases `quotBase g i := g (i + 1) / g i ≥ 2`, digits
`digit g n i := (n / g i) % quotBase g i`, prefix evaluations `evalPrefix g m c`, prefix intervals
`prefixFinset g m`, $\mathcal{G}$-adic blocks `block g m`, coordinate bijection `finEquiv`, exact
cylinder counts, $\mathcal{G}$-adic length `len g n`, and unique canonical representations of
positive integers. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Nat.GAdic.IsSeq`, `PaperLib.Nat.GAdic.quotBase`,
  `PaperLib.Nat.GAdic.IsBoundedQuotients`: $\mathcal{G}$-adic sequences, quotient bases, and
  uniformly bounded quotient bases.
* `PaperLib.Nat.GAdic.digit`, `PaperLib.Nat.GAdic.evalPrefix`: $\mathcal{G}$-adic digits and
  prefix evaluation.
* `PaperLib.Nat.GAdic.prefixFinset`, `PaperLib.Nat.GAdic.block`,
  `PaperLib.Nat.GAdic.finEquiv`: prefix intervals, blocks, and finite-product coordinate
  bijection.
* `PaperLib.Nat.GAdic.len`: $\mathcal{G}$-adic length.
* `PaperLib.Nat.GAdic.powSeq`, `PaperLib.Nat.GAdic.alternatingSeq`,
  `PaperLib.Nat.GAdic.factorialSeq`: canonical base-$b$, alternating $(2, 3)$-adic, and
  factorial examples.

## Main results

* `PaperLib.Nat.GAdic.IsSeq.pos`, `PaperLib.Nat.GAdic.IsSeq.one_le`,
  `PaperLib.Nat.GAdic.IsSeq.lt_succ`, `PaperLib.Nat.GAdic.IsSeq.two_pow_le`,
  `PaperLib.Nat.GAdic.IsSeq.exists_gt`, `PaperLib.Nat.GAdic.IsSeq.mul_quotBase`,
  `PaperLib.Nat.GAdic.IsSeq.two_le_quotBase`, `PaperLib.Nat.GAdic.IsSeq.quotBase_pos`,
  `PaperLib.Nat.GAdic.IsSeq.eq_prod_quotBase`, `PaperLib.Nat.GAdic.IsSeq.eq_fin_prod_quotBase`,
  `PaperLib.Nat.GAdic.IsSeq.div_eq_prod_quotBase`, `PaperLib.Nat.GAdic.IsBoundedQuotients.two_le`,
  `PaperLib.Nat.GAdic.IsBoundedQuotients.le_pow`: quotient-base factorizations and exponential
  growth bounds.
* `PaperLib.Nat.GAdic.IsSeq.digit_lt`, `PaperLib.Nat.GAdic.IsSeq.digit_eq_zero_of_lt`,
  `PaperLib.Nat.GAdic.IsSeq.digit_add_mul`, `PaperLib.Nat.GAdic.IsSeq.digit_mul_add`,
  `PaperLib.Nat.GAdic.evalPrefix_zero`, `PaperLib.Nat.GAdic.evalPrefix_succ`,
  `PaperLib.Nat.GAdic.IsSeq.evalPrefix_lt`, `PaperLib.Nat.GAdic.IsSeq.digit_evalPrefix`,
  `PaperLib.Nat.GAdic.IsSeq.evalPrefix_digit_eq_mod`,
  `PaperLib.Nat.GAdic.IsSeq.evalPrefix_digit_eq_self`,
  `PaperLib.Nat.GAdic.IsSeq.eq_of_forall_digit_eq_of_lt`,
  `PaperLib.Nat.GAdic.IsSeq.eq_of_forall_digit_eq`: digit bounds, shift invariance, modular
  recovery, and digit extensionality.
* `PaperLib.Nat.GAdic.card_prefixFinset`, `PaperLib.Nat.GAdic.IsSeq.card_prefixFinset`,
  `PaperLib.Nat.GAdic.card_block`, `PaperLib.Nat.GAdic.IsSeq.card_block`,
  `PaperLib.Nat.GAdic.block_subset_prefixFinset`,
  `PaperLib.Nat.GAdic.IsSeq.prefixFinset_eq_union_block`,
  `PaperLib.Nat.GAdic.IsSeq.mem_block_iff_digit_ne_zero`,
  `PaperLib.Nat.GAdic.IsSeq.notMem_block_iff_digit_eq_zero`,
  `PaperLib.Nat.GAdic.IsSeq.mem_block_succ_iff`, `PaperLib.Nat.GAdic.finEquiv_apply_val`,
  `PaperLib.Nat.GAdic.finEquiv_symm_apply_val`,
  `PaperLib.Nat.GAdic.IsSeq.card_filter_prefixFinset_eq`,
  `PaperLib.Nat.GAdic.IsSeq.card_filter_prefixFinset_nat_eq`: block decomposition and cylinder
  counting.
* `PaperLib.Nat.GAdic.IsSeq.len_zero`, `PaperLib.Nat.GAdic.IsSeq.len_pos_iff`,
  `PaperLib.Nat.GAdic.IsSeq.lt_len`, `PaperLib.Nat.GAdic.IsSeq.le_len`,
  `PaperLib.Nat.GAdic.IsSeq.mem_block_len`, `PaperLib.Nat.GAdic.IsSeq.len_eq_iff`,
  `PaperLib.Nat.GAdic.IsSeq.digit_len_sub_one_ne_zero`,
  `PaperLib.Nat.GAdic.IsSeq.digit_eq_zero_of_len_le`,
  `PaperLib.Nat.GAdic.IsSeq.evalPrefix_digit_len_eq_self`,
  `PaperLib.Nat.GAdic.IsSeq.existsUnique_pos_representation`: $\mathcal{G}$-adic length and
  unique positive-integer representation.
* `PaperLib.Nat.GAdic.isSeq_powSeq`, `PaperLib.Nat.GAdic.isBoundedQuotients_powSeq`,
  `PaperLib.Nat.GAdic.quotBase_powSeq`, `PaperLib.Nat.GAdic.digit_powSeq_eq_digits_getD`,
  `PaperLib.Nat.GAdic.len_powSeq_eq_length_digits`, `PaperLib.Nat.GAdic.isSeq_alternatingSeq`,
  `PaperLib.Nat.GAdic.quotBase_alternatingSeq_even`,
  `PaperLib.Nat.GAdic.quotBase_alternatingSeq_odd`,
  `PaperLib.Nat.GAdic.isBoundedQuotients_alternatingSeq`,
  `PaperLib.Nat.GAdic.isSeq_factorialSeq`, `PaperLib.Nat.GAdic.quotBase_factorialSeq`,
  `PaperLib.Nat.GAdic.not_isBoundedQuotients_factorialSeq`,
  `PaperLib.Nat.GAdic.exists_not_isSeq`: canonical examples, base-$b$ `Nat.digits` bridge, and
  axiom sharpness.

## References

* A. S. Fraenkel, *Systems of Numeration*, Amer. Math. Monthly **92** (1985), 105–114,
  `doi:10.1080/00029890.1985.11971550`.
* M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Lecture Notes in
  Mathematics **1651**, Springer, 1997, ISBN `9783540626060`, `doi:10.1007/bfb0093404`.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  ISBN `9780521812207`, `doi:10.1017/cbo9781107326019`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  ISBN `9780521823326`, `doi:10.1017/cbo9780511546563`.
* V. Berthé and M. Rigo, *Combinatorics, Automata and Number Theory*, Cambridge University Press,
  2010, ISBN `9780521515979`, `doi:10.1017/cbo9780511777653`.
* Melvyn B. Nathanson, *Convergent series of integers with missing digits*, arXiv:2010.06719
  (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat.GAdic

/-!
## $\mathcal{G}$-adic sequences, quotient bases, and bounded quotients
-/

section Sequences

/-- A sequence `g : ℕ → ℕ` is a $\mathcal{G}$-adic numeration sequence if it is strictly
increasing, satisfies `g 0 = 1`, and satisfies `g i ∣ g (i + 1)` for every `i`. -/
@[expose] def IsSeq (g : ℕ → ℕ) : Prop :=
  StrictMono g ∧ g 0 = 1 ∧ ∀ i, g i ∣ g (i + 1)

/-- Characterization of `PaperLib.Nat.GAdic.IsSeq`. -/
theorem isSeq_iff {g : ℕ → ℕ} :
    IsSeq g ↔ StrictMono g ∧ g 0 = 1 ∧ ∀ i, g i ∣ g (i + 1) :=
  Iff.rfl

/-- Every term of a $\mathcal{G}$-adic sequence is at least `1`. -/
theorem IsSeq.one_le {g : ℕ → ℕ} (hg : IsSeq g) (i : ℕ) : 1 ≤ g i := by
  have hle : g 0 ≤ g i := hg.1.monotone (Nat.zero_le i)
  have h0 : g 0 = 1 := hg.2.1
  omega

/-- Every term of a $\mathcal{G}$-adic sequence is strictly positive. -/
theorem IsSeq.pos {g : ℕ → ℕ} (hg : IsSeq g) (i : ℕ) : 0 < g i :=
  hg.one_le i

/-- Successive terms of a $\mathcal{G}$-adic sequence strictly increase. -/
theorem IsSeq.lt_succ {g : ℕ → ℕ} (hg : IsSeq g) (i : ℕ) : g i < g (i + 1) :=
  hg.1 (Nat.lt_succ_self i)

/-- Divisibility across arbitrary indices `i ≤ m` in a $\mathcal{G}$-adic sequence. -/
theorem IsSeq.dvd_of_le {g : ℕ → ℕ} (hg : IsSeq g) {i m : ℕ} (him : i ≤ m) :
    g i ∣ g m := by
  induction m, him using Nat.le_induction with
  | base => exact dvd_refl (g i)
  | succ m _ ih => exact dvd_trans ih (hg.2.2 m)

/-- The `i`-th quotient base `g (i + 1) / g i` of a sequence `g : ℕ → ℕ`. -/
@[expose] def quotBase (g : ℕ → ℕ) (i : ℕ) : ℕ :=
  g (i + 1) / g i

/-- Definitional unfolding of `PaperLib.Nat.GAdic.quotBase`. -/
theorem quotBase_def (g : ℕ → ℕ) (i : ℕ) : quotBase g i = g (i + 1) / g i :=
  rfl

/-- Exact product relation `g i * quotBase g i = g (i + 1)` for a $\mathcal{G}$-adic
sequence. -/
theorem IsSeq.mul_quotBase {g : ℕ → ℕ} (hg : IsSeq g) (i : ℕ) :
    g i * quotBase g i = g (i + 1) :=
  Nat.mul_div_cancel' (hg.2.2 i)

/-- Every quotient base of a $\mathcal{G}$-adic sequence is at least `2`. -/
theorem IsSeq.two_le_quotBase {g : ℕ → ℕ} (hg : IsSeq g) (i : ℕ) : 2 ≤ quotBase g i := by
  have hlt : g i < g i * quotBase g i := by
    rw [hg.mul_quotBase]
    exact hg.lt_succ i
  have hgt : 1 < quotBase g i := by
    by_contra hle
    have h1 : quotBase g i ≤ 1 := by omega
    have hmul : g i * quotBase g i ≤ g i * 1 := Nat.mul_le_mul_left (g i) h1
    omega
  omega

/-- Every quotient base of a $\mathcal{G}$-adic sequence is positive. -/
theorem IsSeq.quotBase_pos {g : ℕ → ℕ} (hg : IsSeq g) (i : ℕ) : 0 < quotBase g i :=
  lt_of_lt_of_le (by decide : 0 < 2) (hg.two_le_quotBase i)

/-- Product formula `g m = ∏ i ∈ Finset.range m, quotBase g i`. -/
theorem IsSeq.eq_prod_quotBase {g : ℕ → ℕ} (hg : IsSeq g) (m : ℕ) :
    g m = ∏ i ∈ Finset.range m, quotBase g i := by
  induction m with
  | zero => simp [hg.2.1]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, hg.mul_quotBase]

/-- `Fin`-indexed product formula `g m = ∏ i : Fin m, quotBase g i`. -/
theorem IsSeq.eq_fin_prod_quotBase {g : ℕ → ℕ} (hg : IsSeq g) (m : ℕ) :
    g m = ∏ i : Fin m, quotBase g i := by
  rw [Fin.prod_univ_eq_prod_range, hg.eq_prod_quotBase]

/-- Quotient factorization `g m / g i = ∏ j ∈ Finset.Ico i m, quotBase g j` for `i ≤ m`. -/
theorem IsSeq.div_eq_prod_quotBase {g : ℕ → ℕ} (hg : IsSeq g) {i m : ℕ} (him : i ≤ m) :
    g m / g i = ∏ j ∈ Finset.Ico i m, quotBase g j := by
  have hprod : g m = g i * ∏ j ∈ Finset.Ico i m, quotBase g j := by
    rw [hg.eq_prod_quotBase m, hg.eq_prod_quotBase i]
    exact (Finset.prod_range_mul_prod_Ico (quotBase g) him).symm
  rw [hprod, Nat.mul_div_cancel_left _ (hg.pos i)]

/-- Exponential lower bound `2 ^ m ≤ g m` for every $\mathcal{G}$-adic sequence. -/
theorem IsSeq.two_pow_le {g : ℕ → ℕ} (hg : IsSeq g) (m : ℕ) : 2 ^ m ≤ g m := by
  rw [hg.eq_prod_quotBase]
  calc
    2 ^ m = ∏ _i ∈ Finset.range m, 2 := by simp
    _ ≤ ∏ i ∈ Finset.range m, quotBase g i :=
      Finset.prod_le_prod fun i _ ↦ hg.two_le_quotBase i

/-- Every natural number is strictly exceeded by some term of a $\mathcal{G}$-adic sequence. -/
theorem IsSeq.exists_gt {g : ℕ → ℕ} (hg : IsSeq g) (n : ℕ) : ∃ m : ℕ, n < g m :=
  ⟨n + 1, lt_of_le_of_lt (hg.1.id_le n) (hg.lt_succ n)⟩

/-- A sequence `g : ℕ → ℕ` has `d`-bounded quotients if it is $\mathcal{G}$-adic and
`quotBase g i ≤ d` for every `i`. -/
@[expose] def IsBoundedQuotients (g : ℕ → ℕ) (d : ℕ) : Prop :=
  IsSeq g ∧ ∀ i, quotBase g i ≤ d

/-- Characterization of `PaperLib.Nat.GAdic.IsBoundedQuotients`. -/
theorem isBoundedQuotients_iff {g : ℕ → ℕ} {d : ℕ} :
    IsBoundedQuotients g d ↔ IsSeq g ∧ ∀ i, quotBase g i ≤ d :=
  Iff.rfl

/-- Any upper bound `d` on the quotient bases of a $\mathcal{G}$-adic sequence satisfies
`2 ≤ d`. -/
theorem IsBoundedQuotients.two_le {g : ℕ → ℕ} {d : ℕ} (hgd : IsBoundedQuotients g d) :
    2 ≤ d :=
  (hgd.1.two_le_quotBase 0).trans (hgd.2 0)

/-- Exponential upper bound `g m ≤ d ^ m` when `g` has `d`-bounded quotients. -/
theorem IsBoundedQuotients.le_pow {g : ℕ → ℕ} {d : ℕ} (hgd : IsBoundedQuotients g d) (m : ℕ) :
    g m ≤ d ^ m := by
  rw [hgd.1.eq_prod_quotBase]
  calc
    ∏ i ∈ Finset.range m, quotBase g i ≤ ∏ _i ∈ Finset.range m, d :=
      Finset.prod_le_prod fun i _ ↦ hgd.2 i
    _ = d ^ m := by simp

end Sequences

/-!
## $\mathcal{G}$-adic digits and prefix evaluation
-/

section DigitsAndEval

/-- The `i`-th $\mathcal{G}$-adic digit `(n / g i) % quotBase g i` of `n` with respect to `g`. -/
@[expose] def digit (g : ℕ → ℕ) (n i : ℕ) : ℕ :=
  (n / g i) % quotBase g i

/-- Definitional unfolding of `PaperLib.Nat.GAdic.digit`. -/
theorem digit_def (g : ℕ → ℕ) (n i : ℕ) :
    digit g n i = (n / g i) % quotBase g i :=
  rfl

/-- Every $\mathcal{G}$-adic digit at index `i` is strictly less than `quotBase g i`. -/
theorem IsSeq.digit_lt {g : ℕ → ℕ} (hg : IsSeq g) (n i : ℕ) :
    digit g n i < quotBase g i :=
  Nat.mod_lt _ (hg.quotBase_pos i)

/-- If `n < g i`, then the `i`-th $\mathcal{G}$-adic digit of `n` vanishes. -/
theorem IsSeq.digit_eq_zero_of_lt {g : ℕ → ℕ} (hg : IsSeq g) {n i : ℕ} (hn : n < g i) :
    digit g n i = 0 := by
  rw [digit, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt (hg.quotBase_pos i)]

/-- Adding a multiple of `g m` leaves all $\mathcal{G}$-adic digits at indices `i < m`
unchanged. -/
theorem IsSeq.digit_add_mul {g : ℕ → ℕ} (hg : IsSeq g) {i m : ℕ} (him : i < m) (a b : ℕ) :
    digit g (a + b * g m) i = digit g a i := by
  obtain ⟨q, hq⟩ := hg.dvd_of_le him
  rw [digit, digit, hq, ← hg.mul_quotBase i]
  have h1 : a + b * (g i * quotBase g i * q) = a + g i * (quotBase g i * (b * q)) := by
    rw [mul_assoc (g i), mul_left_comm b (g i), mul_left_comm b (quotBase g i)]
  rw [h1, Nat.add_mul_div_left _ _ (hg.pos i), Nat.add_mul_mod_self_left]

/-- Adding a multiple of `g m` on the left leaves all $\mathcal{G}$-adic digits at indices
`i < m` unchanged. -/
theorem IsSeq.digit_mul_add {g : ℕ → ℕ} (hg : IsSeq g) {i m : ℕ} (him : i < m) (a b : ℕ) :
    digit g (b * g m + a) i = digit g a i := by
  rw [add_comm, hg.digit_add_mul him]

/-- Evaluation of the first `m` terms of a digit sequence `c : ℕ → ℕ` against `g`. -/
@[expose] def evalPrefix (g : ℕ → ℕ) (m : ℕ) (c : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, c i * g i

/-- Definitional unfolding of `PaperLib.Nat.GAdic.evalPrefix`. -/
theorem evalPrefix_def (g : ℕ → ℕ) (m : ℕ) (c : ℕ → ℕ) :
    evalPrefix g m c = ∑ i ∈ Finset.range m, c i * g i :=
  rfl

/-- Prefix evaluation of length `0` is `0`. -/
@[simp, grind =]
theorem evalPrefix_zero (g : ℕ → ℕ) (c : ℕ → ℕ) : evalPrefix g 0 c = 0 := by
  simp [evalPrefix]

/-- Inductive step for prefix evaluation:
`evalPrefix g (m + 1) c = evalPrefix g m c + c m * g m`. -/
@[simp, grind =]
theorem evalPrefix_succ (g : ℕ → ℕ) (m : ℕ) (c : ℕ → ℕ) :
    evalPrefix g (m + 1) c = evalPrefix g m c + c m * g m := by
  simp [evalPrefix, Finset.sum_range_succ]

/-- Any prefix evaluation of bounded digits `c i < quotBase g i` (`i < m`) is strictly less
than `g m`. -/
theorem IsSeq.evalPrefix_lt {g : ℕ → ℕ} (hg : IsSeq g) (m : ℕ) {c : ℕ → ℕ}
    (hc : ∀ i < m, c i < quotBase g i) : evalPrefix g m c < g m := by
  induction m with
  | zero =>
    rw [evalPrefix_zero]
    exact hg.pos 0
  | succ m ih =>
    rw [evalPrefix_succ]
    have hm : evalPrefix g m c < g m := ih fun i hi ↦ hc i (Nat.lt_succ_of_lt hi)
    have hcm : c m + 1 ≤ quotBase g m := hc m (Nat.lt_succ_self m)
    calc
      evalPrefix g m c + c m * g m < g m + c m * g m := Nat.add_lt_add_right hm _
      _ = (c m + 1) * g m := by rw [add_mul, one_mul, add_comm]
      _ ≤ quotBase g m * g m := Nat.mul_le_mul_right (g m) hcm
      _ = g (m + 1) := by rw [mul_comm, hg.mul_quotBase]

/-- Extracting the `i`-th $\mathcal{G}$-adic digit (`i < m`) of a bounded-digit prefix
evaluation recovers `c i`. -/
theorem IsSeq.digit_evalPrefix {g : ℕ → ℕ} (hg : IsSeq g) {m : ℕ} {c : ℕ → ℕ}
    (hc : ∀ j < m, c j < quotBase g j) {i : ℕ} (hi : i < m) :
    digit g (evalPrefix g m c) i = c i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [evalPrefix_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
    · rw [hg.digit_add_mul him]
      exact ih (fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)) him
    · have hlt : evalPrefix g i c < g i :=
        hg.evalPrefix_lt i fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)
      rw [digit, Nat.add_mul_div_right _ _ (hg.pos i), Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (hc i (Nat.lt_succ_self i))

/-- Evaluating the first `m` $\mathcal{G}$-adic digits of `n` computes `n % g m`. -/
theorem IsSeq.evalPrefix_digit_eq_mod {g : ℕ → ℕ} (hg : IsSeq g) (m n : ℕ) :
    evalPrefix g m (digit g n) = n % g m := by
  induction m with
  | zero => rw [evalPrefix_zero, hg.2.1, Nat.mod_one]
  | succ m ih =>
    rw [evalPrefix_succ, ih]
    have hdecomp : n = (n % g m + digit g n m * g m) + g (m + 1) * ((n / g m) / quotBase g m) := by
      have h1 : n = g m * (n / g m) + n % g m := (Nat.div_add_mod n (g m)).symm
      have h2 : n / g m = quotBase g m * ((n / g m) / quotBase g m) + digit g n m :=
        (Nat.div_add_mod (n / g m) (quotBase g m)).symm
      rw [h2, mul_add, ← mul_assoc, hg.mul_quotBase] at h1
      conv_lhs => rw [h1, mul_comm (g m) (digit g n m)]
      omega
    have hlt : n % g m + digit g n m * g m < g (m + 1) := by
      have hrm : n % g m < g m := Nat.mod_lt n (hg.pos m)
      have hdm : digit g n m + 1 ≤ quotBase g m := hg.digit_lt n m
      calc
        n % g m + digit g n m * g m < g m + digit g n m * g m := Nat.add_lt_add_right hrm _
        _ = (digit g n m + 1) * g m := by rw [add_mul, one_mul, add_comm]
        _ ≤ quotBase g m * g m := Nat.mul_le_mul_right (g m) hdm
        _ = g (m + 1) := by rw [mul_comm, hg.mul_quotBase]
    conv_rhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Prefix recovery: if `n < g m`, then `evalPrefix g m (digit g n) = n`. -/
theorem IsSeq.evalPrefix_digit_eq_self {g : ℕ → ℕ} (hg : IsSeq g) {m n : ℕ} (hn : n < g m) :
    evalPrefix g m (digit g n) = n := by
  rw [hg.evalPrefix_digit_eq_mod m n, Nat.mod_eq_of_lt hn]

/-- Prefix extensionality: two numbers below `g m` with identical first `m` digits are equal. -/
theorem IsSeq.eq_of_forall_digit_eq_of_lt {g : ℕ → ℕ} (hg : IsSeq g) {m a b : ℕ}
    (ha : a < g m) (hb : b < g m) (h : ∀ i < m, digit g a i = digit g b i) : a = b := by
  rw [← hg.evalPrefix_digit_eq_self ha, ← hg.evalPrefix_digit_eq_self hb, evalPrefix, evalPrefix]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-- Global digit extensionality: two natural numbers with the same $\mathcal{G}$-adic digits at
every index are equal. -/
theorem IsSeq.eq_of_forall_digit_eq {g : ℕ → ℕ} (hg : IsSeq g) {a b : ℕ}
    (h : ∀ i, digit g a i = digit g b i) : a = b := by
  obtain ⟨m, hm⟩ := hg.exists_gt (max a b)
  exact hg.eq_of_forall_digit_eq_of_lt (lt_of_le_of_lt (le_max_left a b) hm)
    (lt_of_le_of_lt (le_max_right a b) hm) fun i _ ↦ h i

end DigitsAndEval

/-!
## Prefix intervals, blocks, product bijection, and cylinder counting
-/

section IntervalsAndEquiv

/-- The `m`-th prefix interval `[0, g m) ∩ ℕ = Finset.range (g m)`. -/
@[expose] def prefixFinset (g : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  Finset.range (g m)

/-- Definitional unfolding of `PaperLib.Nat.GAdic.prefixFinset`. -/
theorem prefixFinset_def (g : ℕ → ℕ) (m : ℕ) :
    prefixFinset g m = Finset.range (g m) :=
  rfl

/-- Membership characterization for `PaperLib.Nat.GAdic.prefixFinset`. -/
@[simp, grind =]
theorem mem_prefixFinset_iff {g : ℕ → ℕ} {m n : ℕ} : n ∈ prefixFinset g m ↔ n < g m :=
  Finset.mem_range

/-- The `m`-th $\mathcal{G}$-adic block `[g (m - 1), g m) ∩ ℕ`. At `m = 0`, truncated
subtraction makes `block g 0 = ∅`. -/
@[expose] def block (g : ℕ → ℕ) (m : ℕ) : Finset ℕ :=
  Finset.Ico (g (m - 1)) (g m)

/-- Definitional unfolding of `PaperLib.Nat.GAdic.block`. -/
theorem block_def (g : ℕ → ℕ) (m : ℕ) :
    block g m = Finset.Ico (g (m - 1)) (g m) :=
  rfl

/-- Membership characterization for `PaperLib.Nat.GAdic.block`. -/
@[simp, grind =]
theorem mem_block_iff {g : ℕ → ℕ} {m n : ℕ} :
    n ∈ block g m ↔ g (m - 1) ≤ n ∧ n < g m :=
  Finset.mem_Ico

/-- The zeroth $\mathcal{G}$-adic block is empty. -/
@[simp, grind =]
theorem block_zero (g : ℕ → ℕ) : block g 0 = ∅ := by
  simp [block]

/-- Cardinality of `prefixFinset g m` in terms of `g m`. -/
theorem card_prefixFinset (g : ℕ → ℕ) (m : ℕ) : (prefixFinset g m).card = g m :=
  Finset.card_range (g m)

/-- Product formula for the cardinality of `prefixFinset g m` along a $\mathcal{G}$-adic
sequence. -/
theorem IsSeq.card_prefixFinset {g : ℕ → ℕ} (hg : IsSeq g) (m : ℕ) :
    (prefixFinset g m).card = ∏ i ∈ Finset.range m, quotBase g i := by
  rw [PaperLib.Nat.GAdic.card_prefixFinset, hg.eq_prod_quotBase]

/-- Cardinality of `block g m` as the interval difference `g m - g (m - 1)`. -/
theorem card_block (g : ℕ → ℕ) (m : ℕ) : (block g m).card = g m - g (m - 1) :=
  Nat.card_Ico (g (m - 1)) (g m)

/-- Product formula for the cardinality of `block g m` when `m ≠ 0`. -/
theorem IsSeq.card_block {g : ℕ → ℕ} (hg : IsSeq g) {m : ℕ} (hm : m ≠ 0) :
    (block g m).card = (quotBase g (m - 1) - 1) * g (m - 1) := by
  rw [PaperLib.Nat.GAdic.card_block]
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
  have hmul : g (m - 1) * quotBase g (m - 1) = g m := by
    rw [hg.mul_quotBase (m - 1), hsub]
  rw [← hmul, mul_comm (g (m - 1)), Nat.sub_mul, one_mul]

/-- Every $\mathcal{G}$-adic block `block g m` is a subset of `prefixFinset g m`. -/
theorem block_subset_prefixFinset (g : ℕ → ℕ) (m : ℕ) :
    block g m ⊆ prefixFinset g m :=
  fun _ hx ↦ mem_prefixFinset_iff.mpr (mem_block_iff.mp hx).2

/-- `prefixFinset g m` decomposes as the union of `prefixFinset g (m - 1)` and `block g m`. -/
theorem IsSeq.prefixFinset_eq_union_block {g : ℕ → ℕ} (hg : IsSeq g) (m : ℕ) :
    prefixFinset g m = prefixFinset g (m - 1) ∪ block g m := by
  ext n
  have hle : g (m - 1) ≤ g m := hg.1.monotone (Nat.sub_le m 1)
  simp only [Finset.mem_union, mem_prefixFinset_iff, mem_block_iff]
  omega

/-- For `m ≠ 0` and `n ∈ prefixFinset g m`, membership in `block g m` is equivalent to
nonvanishing of the `(m - 1)`-th digit. -/
theorem IsSeq.mem_block_iff_digit_ne_zero {g : ℕ → ℕ} (hg : IsSeq g) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ∈ prefixFinset g m) :
    n ∈ block g m ↔ digit g n (m - 1) ≠ 0 := by
  rw [mem_prefixFinset_iff] at hn
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
  have hmul : g (m - 1) * quotBase g (m - 1) = g m := by
    rw [hg.mul_quotBase (m - 1), hsub]
  have hdiv_lt : n / g (m - 1) < quotBase g (m - 1) :=
    Nat.div_lt_of_lt_mul (by rwa [hmul])
  have hdigit : digit g n (m - 1) = n / g (m - 1) := by
    rw [digit, Nat.mod_eq_of_lt hdiv_lt]
  rw [mem_block_iff, hdigit]
  have hpos : 0 < g (m - 1) := hg.pos (m - 1)
  constructor
  · intro hmem
    have hdiv_pos : 0 < n / g (m - 1) := Nat.div_pos_iff.mpr ⟨hpos, hmem.1⟩
    omega
  · intro hne
    have hdiv_pos : 0 < n / g (m - 1) := Nat.pos_of_ne_zero hne
    exact ⟨(Nat.div_pos_iff.mp hdiv_pos).2, hn⟩

/-- For `m ≠ 0` and `n ∈ prefixFinset g m`, non-membership in `block g m` is equivalent to
vanishing of the `(m - 1)`-th digit. -/
theorem IsSeq.notMem_block_iff_digit_eq_zero {g : ℕ → ℕ} (hg : IsSeq g) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ∈ prefixFinset g m) :
    n ∉ block g m ↔ digit g n (m - 1) = 0 := by
  rw [hg.mem_block_iff_digit_ne_zero hm hn, not_not]

/-- Characterization of membership in `block g (m + 1)` via the `m`-th digit. -/
theorem IsSeq.mem_block_succ_iff {g : ℕ → ℕ} (hg : IsSeq g) (m n : ℕ) :
    n ∈ block g (m + 1) ↔ n < g (m + 1) ∧ digit g n m ≠ 0 := by
  constructor
  · intro hmem
    have hlt : n < g (m + 1) := (mem_block_iff.mp hmem).2
    have hne : digit g n m ≠ 0 :=
      (hg.mem_block_iff_digit_ne_zero (Nat.succ_ne_zero m)
        (mem_prefixFinset_iff.mpr hlt)).mp hmem
    exact ⟨hlt, hne⟩
  · rintro ⟨hlt, hne⟩
    exact (hg.mem_block_iff_digit_ne_zero (Nat.succ_ne_zero m)
      (mem_prefixFinset_iff.mpr hlt)).mpr hne

/-- The $\mathcal{G}$-adic coordinate bijection between `Fin (g m)` and the finite product
`∀ i : Fin m, Fin (quotBase g i)` of digit alphabets. -/
@[expose] def finEquiv (g : ℕ → ℕ) (hg : IsSeq g) (m : ℕ) :
    Fin (g m) ≃ ∀ i : Fin m, Fin (quotBase g i) where
  toFun x i := ⟨digit g x.val i.val, hg.digit_lt x.val i.val⟩
  invFun c :=
    ⟨∑ i : Fin m, (c i).val * g i.val, by
      let c' : ℕ → ℕ := fun i ↦ if hi : i < m then (c ⟨i, hi⟩).val else 0
      have hsum : ∑ i : Fin m, (c i).val * g i.val = evalPrefix g m c' := by
        rw [evalPrefix, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [c', i.isLt]
      rw [hsum]
      refine hg.evalPrefix_lt m fun i hi ↦ ?_
      simp [c', hi, (c ⟨i, hi⟩).isLt]⟩
  left_inv x := by
    apply Fin.ext
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ digit g x.val i * g i)]
    exact hg.evalPrefix_digit_eq_self x.isLt
  right_inv c := by
    ext i
    dsimp only
    let c' : ℕ → ℕ := fun j ↦ if hj : j < m then (c ⟨j, hj⟩).val else 0
    have hsum : ∑ j : Fin m, (c j).val * g j.val = evalPrefix g m c' := by
      rw [evalPrefix, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [c', j.isLt]
    rw [hsum]
    have hbd : ∀ j < m, c' j < quotBase g j := fun j hj ↦ by
      simp [c', hj, (c ⟨j, hj⟩).isLt]
    rw [hg.digit_evalPrefix hbd i.isLt]
    simp [c', i.isLt]

/-- Coordinate projection of `PaperLib.Nat.GAdic.finEquiv` gives the `i`-th $\mathcal{G}$-adic
digit. -/
@[simp, grind =]
theorem finEquiv_apply_val (g : ℕ → ℕ) (hg : IsSeq g) (m : ℕ) (x : Fin (g m)) (i : Fin m) :
    (finEquiv g hg m x i).val = digit g x.val i.val :=
  rfl

/-- Inverse of `PaperLib.Nat.GAdic.finEquiv` evaluates the weighted digit sum. -/
@[simp, grind =]
theorem finEquiv_symm_apply_val (g : ℕ → ℕ) (hg : IsSeq g) (m : ℕ)
    (c : ∀ i : Fin m, Fin (quotBase g i)) :
    ((finEquiv g hg m).symm c).val = ∑ i : Fin m, (c i).val * g i.val :=
  rfl

/-- Product cylinder counting on `prefixFinset g m` indexed by `Fin m`. -/
theorem IsSeq.card_filter_prefixFinset_eq {g : ℕ → ℕ} (hg : IsSeq g) (m : ℕ)
    (S : Fin m → Finset ℕ) :
    {n ∈ prefixFinset g m | ∀ i : Fin m, digit g n i ∈ S i}.card =
      ∏ i : Fin m, ((Finset.range (quotBase g i)) ∩ S i).card := by
  let T : ∀ i : Fin m, Finset (Fin (quotBase g i)) :=
    fun i ↦ Finset.univ.filter (fun d : Fin (quotBase g i) ↦ d.val ∈ S i)
  have hcard_box :
      {n ∈ prefixFinset g m | ∀ i : Fin m, digit g n i ∈ S i}.card =
        (Fintype.piFinset T).card := by
    refine Finset.card_bij
      (fun n hn ↦ finEquiv g hg m ⟨n, mem_prefixFinset_iff.mp (Finset.mem_filter.mp hn).1⟩)
      (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) (fun c hc ↦ ?_)
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hn).2 i⟩
    · have hinj := (finEquiv g hg m).injective heq
      exact congrArg Fin.val hinj
    · refine ⟨((finEquiv g hg m).symm c).val, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_prefixFinset_iff]
        refine ⟨((finEquiv g hg m).symm c).isLt, fun i ↦ ?_⟩
        have happly :
            finEquiv g hg m ((finEquiv g hg m).symm c) i = c i := by
          rw [(finEquiv g hg m).apply_symm_apply]
        have hval := congrArg Fin.val happly
        rw [finEquiv_apply_val] at hval
        rw [hval]
        have hmem := (Fintype.mem_piFinset.mp hc) i
        rw [Finset.mem_filter] at hmem
        exact hmem.2
      · rw [Fin.eta, (finEquiv g hg m).apply_symm_apply]
  rw [hcard_box, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  refine Finset.card_bij (fun d _ ↦ d.val) (fun d hd ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun d hd ↦ ?_)
  · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact Finset.mem_inter.mpr ⟨Finset.mem_range.mpr d.isLt, hd⟩
  · rw [Finset.mem_inter, Finset.mem_range] at hd
    exact ⟨⟨d, hd.1⟩, by simp [T, hd.2], rfl⟩

/-- Product cylinder counting on `prefixFinset g m` indexed by `ℕ`. -/
theorem IsSeq.card_filter_prefixFinset_nat_eq {g : ℕ → ℕ} (hg : IsSeq g) (m : ℕ)
    (S : ℕ → Finset ℕ) :
    {n ∈ prefixFinset g m | ∀ i < m, digit g n i ∈ S i}.card =
      ∏ i ∈ Finset.range m, ((Finset.range (quotBase g i)) ∩ S i).card := by
  have hfilt :
      {n ∈ prefixFinset g m | ∀ i < m, digit g n i ∈ S i} =
        {n ∈ prefixFinset g m | ∀ i : Fin m, digit g n i ∈ S i} := by
    ext n
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦
      ⟨fun h i ↦ h i.val i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [hfilt, hg.card_filter_prefixFinset_eq m (fun i : Fin m ↦ S i.val),
    ← Fin.prod_univ_eq_prod_range]

end IntervalsAndEquiv

/-!
## $\mathcal{G}$-adic length and unique positive-integer representation
-/

section LengthAndRepresentation

/-- The $\mathcal{G}$-adic length of `n`, defined as the least `m` with `n < g m` when such an
`m` exists, and `0` otherwise. -/
noncomputable def len (g : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical exact if h : ∃ m : ℕ, n < g m then Nat.find h else 0

/-- Definitional unfolding of `PaperLib.Nat.GAdic.len`. -/
theorem len_def (g : ℕ → ℕ) (n : ℕ) :
    len g n = by classical exact if h : ∃ m : ℕ, n < g m then Nat.find h else 0 := by
  unfold len
  rfl

private theorem IsSeq.len_eq_find {g : ℕ → ℕ} (hg : IsSeq g) (n : ℕ) :
    len g n = Nat.find (hg.exists_gt n) := by
  classical
  simp only [len_def, hg.exists_gt n, ↓reduceDIte]

/-- For every $\mathcal{G}$-adic sequence, `n < g (len g n)`. -/
theorem IsSeq.lt_len {g : ℕ → ℕ} (hg : IsSeq g) (n : ℕ) : n < g (len g n) := by
  rw [hg.len_eq_find]
  exact Nat.find_spec (hg.exists_gt n)

/-- Equivalence `len g n ≤ m ↔ n < g m` for a $\mathcal{G}$-adic sequence. -/
theorem IsSeq.len_le_iff {g : ℕ → ℕ} (hg : IsSeq g) {n m : ℕ} :
    len g n ≤ m ↔ n < g m := by
  constructor
  · intro hle
    exact lt_of_lt_of_le (hg.lt_len n) (hg.1.monotone hle)
  · intro hlt
    rw [hg.len_eq_find]
    exact Nat.find_min' (hg.exists_gt n) hlt

/-- Equivalence `m < len g n ↔ g m ≤ n` for a $\mathcal{G}$-adic sequence. -/
theorem IsSeq.lt_len_iff {g : ℕ → ℕ} (hg : IsSeq g) {n m : ℕ} :
    m < len g n ↔ g m ≤ n := by
  rw [← not_le, hg.len_le_iff, not_lt]

/-- The $\mathcal{G}$-adic length of `0` is `0`. -/
@[simp, grind =]
theorem IsSeq.len_zero {g : ℕ → ℕ} (hg : IsSeq g) : len g 0 = 0 := by
  rw [← Nat.le_zero, hg.len_le_iff]
  exact hg.pos 0

/-- Positivity of $\mathcal{G}$-adic length characterizes positive integers. -/
theorem IsSeq.len_pos_iff {g : ℕ → ℕ} (hg : IsSeq g) {n : ℕ} :
    0 < len g n ↔ 0 < n := by
  rw [hg.lt_len_iff, hg.2.1]
  omega

/-- Lower bound `g (len g n - 1) ≤ n` for positive integers `0 < n`. -/
theorem IsSeq.le_len {g : ℕ → ℕ} (hg : IsSeq g) {n : ℕ} (hn : 0 < n) :
    g (len g n - 1) ≤ n := by
  rw [← hg.lt_len_iff]
  have hpos : 0 < len g n := hg.len_pos_iff.mpr hn
  exact Nat.sub_lt hpos Nat.one_pos

/-- Every positive integer `n` belongs to the $\mathcal{G}$-adic block `block g (len g n)`. -/
theorem IsSeq.mem_block_len {g : ℕ → ℕ} (hg : IsSeq g) {n : ℕ} (hn : 0 < n) :
    n ∈ block g (len g n) :=
  mem_block_iff.mpr ⟨hg.le_len hn, hg.lt_len n⟩

/-- Characterization `len g n = m ↔ n ∈ block g m` for positive integers `0 < n`. -/
theorem IsSeq.len_eq_iff {g : ℕ → ℕ} (hg : IsSeq g) {n m : ℕ} (hn : 0 < n) :
    len g n = m ↔ n ∈ block g m := by
  constructor
  · rintro rfl
    exact hg.mem_block_len hn
  · intro hmem
    rw [mem_block_iff] at hmem
    have hle : len g n ≤ m := hg.len_le_iff.mpr hmem.2
    have hlt : m - 1 < len g n := hg.lt_len_iff.mpr hmem.1
    omega

/-- The leading $\mathcal{G}$-adic digit at index `len g n - 1` of a positive integer `n` is
nonzero. -/
theorem IsSeq.digit_len_sub_one_ne_zero {g : ℕ → ℕ} (hg : IsSeq g) {n : ℕ} (hn : 0 < n) :
    digit g n (len g n - 1) ≠ 0 := by
  have hpos : 0 < len g n := hg.len_pos_iff.mpr hn
  have hpref : n ∈ prefixFinset g (len g n) := mem_prefixFinset_iff.mpr (hg.lt_len n)
  exact (hg.mem_block_iff_digit_ne_zero hpos.ne' hpref).mp (hg.mem_block_len hn)

/-- All $\mathcal{G}$-adic digits at indices `i ≥ len g n` vanish. -/
theorem IsSeq.digit_eq_zero_of_len_le {g : ℕ → ℕ} (hg : IsSeq g) {n i : ℕ}
    (hi : len g n ≤ i) : digit g n i = 0 :=
  hg.digit_eq_zero_of_lt (lt_of_lt_of_le (hg.lt_len n) (hg.1.monotone hi))

/-- Full recovery of `n` from its first `len g n` $\mathcal{G}$-adic digits. -/
theorem IsSeq.evalPrefix_digit_len_eq_self {g : ℕ → ℕ} (hg : IsSeq g) (n : ℕ) :
    evalPrefix g (len g n) (digit g n) = n :=
  hg.evalPrefix_digit_eq_self (hg.lt_len n)

/-- **Unique $\mathcal{G}$-adic representation of positive integers**: every `n > 0` admits a
unique pair `(m, c) : ℕ × (ℕ → ℕ)` with `m > 0`, bounded digits `c i < quotBase g i` for
`i < m`, nonzero top digit `c (m - 1) ≠ 0`, vanishing tail `c i = 0` for `i ≥ m`, and
`evalPrefix g m c = n`, namely `(len g n, digit g n)`. -/
theorem IsSeq.existsUnique_pos_representation {g : ℕ → ℕ} (hg : IsSeq g) {n : ℕ} (hn : 0 < n) :
    ∃! p : ℕ × (ℕ → ℕ),
      0 < p.1 ∧
      (∀ i < p.1, p.2 i < quotBase g i) ∧
      p.2 (p.1 - 1) ≠ 0 ∧
      (∀ i, p.1 ≤ i → p.2 i = 0) ∧
      evalPrefix g p.1 p.2 = n := by
  refine ⟨(len g n, digit g n), ?_, ?_⟩
  · exact ⟨hg.len_pos_iff.mpr hn, fun i _ ↦ hg.digit_lt n i, hg.digit_len_sub_one_ne_zero hn,
      fun _ hi ↦ hg.digit_eq_zero_of_len_le hi, hg.evalPrefix_digit_len_eq_self n⟩
  · rintro ⟨m, c⟩ ⟨hm, hlt, htop, hzero, heval⟩
    dsimp only at hm hlt htop hzero heval
    have hn_lt : n < g m := by
      rw [← heval]
      exact hg.evalPrefix_lt m hlt
    have hn_ge : g (m - 1) ≤ n := by
      have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (Nat.sub_lt hm Nat.one_pos)
      have hsingle : c (m - 1) * g (m - 1) ≤ evalPrefix g m c := by
        rw [evalPrefix_def]
        exact Finset.single_le_sum (f := fun i ↦ c i * g i) (fun _ _ ↦ Nat.zero_le _) hmem
      have hpos_top : 1 ≤ c (m - 1) := Nat.pos_of_ne_zero htop
      calc
        g (m - 1) = 1 * g (m - 1) := (one_mul _).symm
        _ ≤ c (m - 1) * g (m - 1) := Nat.mul_le_mul_right _ hpos_top
        _ ≤ evalPrefix g m c := hsingle
        _ = n := heval
    have hm_eq : m = len g n := ((hg.len_eq_iff hn).mpr (mem_block_iff.mpr ⟨hn_ge, hn_lt⟩)).symm
    refine Prod.ext hm_eq (funext fun i ↦ ?_)
    dsimp only
    rcases lt_or_ge i m with him | hmi
    · rw [← heval, hg.digit_evalPrefix hlt him]
    · rw [hzero i hmi, hg.digit_eq_zero_of_len_le (hm_eq ▸ hmi)]

end LengthAndRepresentation

/-!
## Canonical examples, standard base-$b$ bridge, and axiom sharpness
-/

section Examples

/-- The base-`b` power sequence `i ↦ b ^ i`. -/
@[expose] def powSeq (b : ℕ) (i : ℕ) : ℕ :=
  b ^ i

/-- Definitional unfolding of `PaperLib.Nat.GAdic.powSeq`. -/
theorem powSeq_def (b i : ℕ) : powSeq b i = b ^ i :=
  rfl

/-- For `2 ≤ b`, `powSeq b` is a $\mathcal{G}$-adic sequence. -/
theorem isSeq_powSeq {b : ℕ} (hb : 2 ≤ b) : IsSeq (powSeq b) := by
  refine ⟨strictMono_nat_of_lt_succ fun i ↦ ?_, pow_zero b, fun i ↦ ⟨b, pow_succ b i⟩⟩
  have hpos : 0 < b ^ i := pow_pos (by omega : 0 < b) i
  rw [powSeq, powSeq, pow_succ]
  exact lt_mul_of_one_lt_right hpos (by omega : 1 < b)

/-- For `2 ≤ b`, every quotient base of `powSeq b` equals `b`. -/
theorem quotBase_powSeq {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : quotBase (powSeq b) i = b := by
  rw [quotBase, powSeq, powSeq, pow_succ]
  exact Nat.mul_div_cancel_left b (pow_pos (by omega : 0 < b) i)

/-- For `2 ≤ b`, `powSeq b` has `b`-bounded quotients. -/
theorem isBoundedQuotients_powSeq {b : ℕ} (hb : 2 ≤ b) :
    IsBoundedQuotients (powSeq b) b :=
  ⟨isSeq_powSeq hb, fun i ↦ (quotBase_powSeq hb i).le⟩

/-- Bridge to standard base-`b` digits: for `2 ≤ b`, the `i`-th $\mathcal{G}$-adic digit of `n`
for `powSeq b` equals `(Nat.digits b n).getD i 0`. -/
theorem digit_powSeq_eq_digits_getD {b : ℕ} (hb : 2 ≤ b) (n i : ℕ) :
    digit (powSeq b) n i = (Nat.digits b n).getD i 0 := by
  rw [digit, powSeq, quotBase_powSeq hb i, Nat.getD_digits n i hb]

/-- Bridge to standard base-`b` digit length: for `2 ≤ b`, `len (powSeq b) n` equals
`(Nat.digits b n).length`. -/
theorem len_powSeq_eq_length_digits {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    len (powSeq b) n = (Nat.digits b n).length := by
  have hg := isSeq_powSeq hb
  refine le_antisymm ?_ ?_
  · rw [hg.len_le_iff, powSeq, ← Nat.digits_length_le_iff (by omega : 1 < b)]
  · rw [Nat.digits_length_le_iff (by omega : 1 < b), ← powSeq, ← hg.len_le_iff]

/-- The alternating `(2, 3)`-adic sequence with `alternatingSeq 0 = 1` and multipliers
`2, 3, 2, 3, ...`. -/
@[expose] def alternatingSeq : ℕ → ℕ
  | 0 => 1
  | i + 1 => alternatingSeq i * (if i % 2 = 0 then 2 else 3)

/-- Value of `alternatingSeq` at `0`. -/
@[simp, grind =]
theorem alternatingSeq_zero : alternatingSeq 0 = 1 :=
  rfl

/-- Recurrence step for `alternatingSeq`. -/
@[simp, grind =]
theorem alternatingSeq_succ (i : ℕ) :
    alternatingSeq (i + 1) = alternatingSeq i * (if i % 2 = 0 then 2 else 3) :=
  rfl

private theorem alternatingSeq_pos (i : ℕ) : 0 < alternatingSeq i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [alternatingSeq_succ]
    split_ifs <;> omega

/-- `alternatingSeq` is a $\mathcal{G}$-adic sequence. -/
theorem isSeq_alternatingSeq : IsSeq alternatingSeq := by
  refine ⟨strictMono_nat_of_lt_succ fun i ↦ ?_, alternatingSeq_zero, fun i ↦ ?_⟩
  · have hpos := alternatingSeq_pos i
    rw [alternatingSeq_succ]
    split_ifs <;> omega
  · exact ⟨if i % 2 = 0 then 2 else 3, rfl⟩

/-- At even indices `i`, the quotient base of `alternatingSeq` is `2`. -/
theorem quotBase_alternatingSeq_even {i : ℕ} (hi : Even i) :
    quotBase alternatingSeq i = 2 := by
  rw [quotBase, alternatingSeq_succ, Nat.mul_div_cancel_left _ (alternatingSeq_pos i)]
  simp [Nat.even_iff.mp hi]

/-- At odd indices `i`, the quotient base of `alternatingSeq` is `3`. -/
theorem quotBase_alternatingSeq_odd {i : ℕ} (hi : Odd i) :
    quotBase alternatingSeq i = 3 := by
  rw [quotBase, alternatingSeq_succ, Nat.mul_div_cancel_left _ (alternatingSeq_pos i)]
  have hmod : i % 2 = 1 := Nat.odd_iff.mp hi
  simp [hmod]

/-- `alternatingSeq` has `3`-bounded quotients. -/
theorem isBoundedQuotients_alternatingSeq : IsBoundedQuotients alternatingSeq 3 := by
  refine ⟨isSeq_alternatingSeq, fun i ↦ ?_⟩
  rcases Nat.even_or_odd i with he | ho
  · rw [quotBase_alternatingSeq_even he]
    decide
  · rw [quotBase_alternatingSeq_odd ho]

/-- The shifted factorial sequence `i ↦ (i + 1)!`. -/
@[expose] def factorialSeq (i : ℕ) : ℕ :=
  Nat.factorial (i + 1)

/-- Definitional unfolding of `PaperLib.Nat.GAdic.factorialSeq`. -/
theorem factorialSeq_def (i : ℕ) : factorialSeq i = Nat.factorial (i + 1) :=
  rfl

/-- `factorialSeq` is a $\mathcal{G}$-adic sequence. -/
theorem isSeq_factorialSeq : IsSeq factorialSeq := by
  refine ⟨strictMono_nat_of_lt_succ fun i ↦ ?_, rfl, fun i ↦ ?_⟩
  · rw [factorialSeq, factorialSeq, Nat.factorial_succ (i + 1)]
    have hpos : 0 < Nat.factorial (i + 1) := Nat.factorial_pos (i + 1)
    nlinarith
  · exact ⟨i + 2, by rw [factorialSeq, factorialSeq, Nat.factorial_succ (i + 1), mul_comm]⟩

/-- The `i`-th quotient base of `factorialSeq` is `i + 2`. -/
theorem quotBase_factorialSeq (i : ℕ) : quotBase factorialSeq i = i + 2 := by
  rw [quotBase, factorialSeq, factorialSeq, Nat.factorial_succ, mul_comm]
  exact Nat.mul_div_cancel_left (i + 2) (Nat.factorial_pos (i + 1))

/-- `factorialSeq` does not have `d`-bounded quotients for any `d : ℕ`. -/
theorem not_isBoundedQuotients_factorialSeq (d : ℕ) :
    ¬ IsBoundedQuotients factorialSeq d := by
  intro hbd
  have hle := hbd.2 d
  rw [quotBase_factorialSeq] at hle
  omega

/-- Strict monotonicity and `g 0 = 1` do not imply `IsSeq g`: `i ↦ i + 1` fails
divisibility at `i = 1`. -/
theorem exists_not_isSeq : ∃ g : ℕ → ℕ, StrictMono g ∧ g 0 = 1 ∧ ¬ IsSeq g := by
  refine ⟨fun i ↦ i + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1, rfl, fun h ↦ ?_⟩
  have hdvd : (2 : ℕ) ∣ 3 := h.2.2 1
  omega

end Examples

end PaperLib.Nat.GAdic
