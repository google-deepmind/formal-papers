/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.PrimeFin

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Base-`b` Multiplicative Persistence and Sloane's Conjecture

This module develops reusable arithmetic infrastructure for the base-`b` digit product
`PaperLib.Nat.digitProduct`, multiplicative persistence `PaperLib.Nat.multPersistence`, terminal
digit `PaperLib.Nat.multTerminal`, Sloane's conjecture `PaperLib.Nat.SloanePersistenceConjecture`,
and sharpness witnesses. Every declaration in this module is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Nat.digitProduct`: base-`b` digit product with `digitProduct b 0 = 0`.
- `PaperLib.Nat.multPersistenceAux`, `PaperLib.Nat.multPersistence`: well-founded base-`b`
  multiplicative persistence (number of `digitProduct b` steps needed to fall below `b`).
- `PaperLib.Nat.multTerminal`: terminal single-digit fixed point of the `digitProduct b` orbit.
- `PaperLib.Nat.SloanePersistenceConjecture`: canonical `Prop` predicate stating that every
  positive integer has base-`10` multiplicative persistence at most `11`.

## Main results

- `PaperLib.Nat.digitProduct_def`, `PaperLib.Nat.digitProduct_zero`,
  `PaperLib.Nat.digitProduct_one`, `PaperLib.Nat.digitProduct_of_ne_zero`,
  `PaperLib.Nat.digitProduct_of_lt`, `PaperLib.Nat.digitProduct_eq_self_of_lt`,
  `PaperLib.Nat.digitProduct_base_mul`, `PaperLib.Nat.digitProduct_add`,
  `PaperLib.Nat.digitProduct_eq_zero_iff`, `PaperLib.Nat.digitProduct_pos_iff`,
  `PaperLib.Nat.digitProduct_le_self`, `PaperLib.Nat.digitProduct_lt_self`,
  `PaperLib.Nat.digitProduct_ofDigits`, `PaperLib.Nat.digitProduct_of_perm`,
  `PaperLib.Nat.digitProduct_filter_ne_one`, `PaperLib.Nat.mem_primeFactors_digitProduct_lt`,
  `PaperLib.Nat.mem_primeFactors_digitProduct_ten`:
  basic identities, strict descent on `n ≥ b`, zero-digit vanishing, unit-digit deletion,
  permutation invariance, and prime-factor smoothness bounds.
- `PaperLib.Nat.multPersistence_def`, `PaperLib.Nat.multPersistence_of_lt`,
  `PaperLib.Nat.multPersistence_of_le`, `PaperLib.Nat.multPersistence_zero`,
  `PaperLib.Nat.multPersistence_one`, `PaperLib.Nat.multPersistence_eq_zero_iff`,
  `PaperLib.Nat.multPersistence_pos_iff`,
  `PaperLib.Nat.iterate_digitProduct_multPersistence_lt`,
  `PaperLib.Nat.exists_iterate_digitProduct_lt`,
  `PaperLib.Nat.base_le_iterate_digitProduct_of_lt_multPersistence`,
  `PaperLib.Nat.lt_of_lt_multPersistence`, `PaperLib.Nat.multPersistence_le_of_iterate_lt`,
  `PaperLib.Nat.multPersistence_eq_find`, `PaperLib.Nat.strictAntiOn_iterate_digitProduct`,
  `PaperLib.Nat.multPersistence_of_perm`:
  stopping-time characterization via `Nat.find`, strict orbit descent, and permutation invariance.
- `PaperLib.Nat.multTerminal_def`, `PaperLib.Nat.multTerminal_lt`,
  `PaperLib.Nat.multTerminal_zero`, `PaperLib.Nat.multTerminal_one`,
  `PaperLib.Nat.multTerminal_of_lt`, `PaperLib.Nat.multTerminal_digitProduct`,
  `PaperLib.Nat.multTerminal_iterate_digitProduct`, `PaperLib.Nat.digitProduct_multTerminal`,
  `PaperLib.Nat.iterate_digitProduct_of_multPersistence_le`, `PaperLib.Nat.multTerminal_idem`,
  `PaperLib.Nat.multTerminal_of_perm`:
  fixed-point properties and orbit/permutation invariance of the terminal digit.
- `PaperLib.Nat.sloanePersistenceConjecture_def`,
  `PaperLib.Nat.sloanePersistenceConjecture_iff`,
  `PaperLib.Nat.sloanePersistenceConjecture_iff_forall`,
  `PaperLib.Nat.sloanePersistenceConjecture_iff_iterate_eleven`:
  equivalent reformulations of Sloane's conjecture.
- `PaperLib.Nat.multPersistence_zero_eq`, `PaperLib.Nat.digitProduct_zero_ne_filter_ne_one`,
  `PaperLib.Nat.digitProduct_ofDigits_leading_zero_ne`,
  `PaperLib.Nat.not_digitProduct_lt_self_nine`, `PaperLib.Nat.not_digitProduct_lt_self_base_one`:
  boundary and hypothesis-sharpness witnesses.

## References

- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, New York, 2004,
  DOI `10.1007/978-0-387-26677-0`, ISBN `9781441919281`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed. (revised by
  D. R. Heath-Brown and J. H. Silverman), Oxford University Press, 2008,
  DOI `10.1093/oso/9780199219858.001.0001`, ISBN `978-0-19-921986-5`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer-Verlag, New York, 1990,
  DOI `10.1007/978-1-4757-2103-4`, ISBN `0-387-97329-X`.
- T. M. Apostol, *Introduction to Analytic Number Theory*, Undergraduate Texts in Mathematics,
  Springer-Verlag, 1976, DOI `10.1007/978-1-4757-5579-4`.
* Patrick Nyadjo Fonga, *The Multiplicative Persistence Conjecture: Resolving the \(2\)-Adic
  Obstruction for Nonzero Even Targets*, arXiv:2608.27802 (2026) (source licensed under CC0
  1.0).
-/

public section

namespace PaperLib.Nat

/-! ### 1. Base-b Digit Product and Strict Descent -/

/-- Base-`b` digit product of `n`, returning `0` at `n = 0` (overriding the empty list product
`(Nat.digits b 0).prod = 1`) and `(Nat.digits b n).prod` for `n ≠ 0`. -/
@[expose]
def digitProduct (b n : ℕ) : ℕ :=
  if n = 0 then 0 else (Nat.digits b n).prod

/-- Definitional equality for `PaperLib.Nat.digitProduct`. -/
lemma digitProduct_def (b n : ℕ) :
    digitProduct b n = if n = 0 then 0 else (Nat.digits b n).prod :=
  rfl

@[simp, grind =]
theorem digitProduct_zero (b : ℕ) : digitProduct b 0 = 0 := by
  simp [digitProduct_def]

@[simp, grind =]
theorem digitProduct_one (b : ℕ) : digitProduct b 1 = 1 := by
  rcases b with (_ | _ | b)
  · simp [digitProduct_def]
  · simp [digitProduct_def]
  · rw [digitProduct_def, ite_eq_right (fun h ↦ absurd h one_ne_zero),
      Nat.digits_of_lt (b + 2) 1 one_ne_zero (by omega), List.prod_singleton]

/-- Evaluation of `PaperLib.Nat.digitProduct` on a nonzero natural number as a list product of
base-`b` digits. -/
theorem digitProduct_of_ne_zero {b n : ℕ} (hn : n ≠ 0) :
    digitProduct b n = (Nat.digits b n).prod := by
  simp [digitProduct_def, hn]

/-- For `2 ≤ b` and `0 < n < b`, `n` has a single base-`b` digit, so `digitProduct b n = n`. -/
theorem digitProduct_of_lt {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hnb : n < b) :
    digitProduct b n = n := by
  rw [digitProduct_of_ne_zero hn.ne', Nat.digits_def' (by omega : 1 < b) hn,
    Nat.mod_eq_of_lt hnb, Nat.div_eq_of_lt hnb, Nat.digits_zero]
  simp

/-- For every `n < b`, `digitProduct b n = n` (including `n = 0`). -/
theorem digitProduct_eq_self_of_lt {b n : ℕ} (hnb : n < b) : digitProduct b n = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact digitProduct_of_lt (by omega) hn hnb

/-- Multiplying by a base `2 ≤ b` appends a `0` least-significant digit, so `digitProduct b (b * n)`
vanishes. -/
theorem digitProduct_base_mul {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : digitProduct b (b * n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [digitProduct_of_ne_zero (Nat.mul_pos (by omega) hn).ne',
      Nat.digits_base_mul (by omega) hn]
    simp

/-- Base-`b` Horner step for `PaperLib.Nat.digitProduct`: for `2 ≤ b`, `d < b`, and `0 < n`,
`digitProduct b (d + b * n) = d * digitProduct b n`. -/
theorem digitProduct_add {b d n : ℕ} (hb : 2 ≤ b) (hd : d < b) (hn : 0 < n) :
    digitProduct b (d + b * n) = d * digitProduct b n := by
  have hpos : 0 < d + b * n := by nlinarith
  rw [digitProduct_of_ne_zero hpos.ne', digitProduct_of_ne_zero hn.ne',
    Nat.digits_add b (by omega) d n hd (Or.inr hn.ne'), List.prod_cons]

/-- Zero-digit vanishing: for `2 ≤ b`, `digitProduct b n = 0` if and only if `n = 0` or `0`
occurs in `Nat.digits b n`. -/
theorem digitProduct_eq_zero_iff {b n : ℕ} (hb : 2 ≤ b) :
    digitProduct b n = 0 ↔ n = 0 ∨ 0 ∈ Nat.digits b n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [digitProduct_of_ne_zero hn, Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero hn),
      List.prod_cons, mul_eq_zero, List.prod_eq_zero_iff, List.mem_cons]
    simp [hn, eq_comm]

/-- Positivity characterization: for `2 ≤ b`, `0 < digitProduct b n` if and only if `0 < n` and `0`
does not occur in `Nat.digits b n`. -/
theorem digitProduct_pos_iff {b n : ℕ} (hb : 2 ≤ b) :
    0 < digitProduct b n ↔ 0 < n ∧ 0 ∉ Nat.digits b n := by
  rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, ne_eq, digitProduct_eq_zero_iff hb, not_or]

private theorem digitProduct_le_and_lt {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    digitProduct b n ≤ n ∧ (b ≤ n → digitProduct b n < n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnb : n < b
    · exact ⟨by rw [digitProduct_eq_self_of_lt hnb], fun h ↦ absurd h (not_le_of_gt hnb)⟩
    · have hbn : b ≤ n := Nat.le_of_not_lt hnb
      have hq_pos : 0 < n / b := Nat.div_pos hbn (by omega)
      have hq_lt : n / b < n := Nat.div_lt_self (by omega) (by omega)
      have hih : digitProduct b (n / b) ≤ n / b := (ih (n / b) hq_lt).1
      have hdiv_eq : n = n % b + b * (n / b) := by
        rw [Nat.add_comm, Nat.div_add_mod]
      have hprod_eq : digitProduct b n = (n % b) * digitProduct b (n / b) := by
        conv_lhs => rw [hdiv_eq]
        exact digitProduct_add hb (Nat.mod_lt n (by omega)) hq_pos
      have hlt : digitProduct b n < n := by
        calc
          digitProduct b n = (n % b) * digitProduct b (n / b) := hprod_eq
          _ ≤ (n % b) * (n / b) := Nat.mul_le_mul_left _ hih
          _ < b * (n / b) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt n (by omega)) hq_pos
          _ ≤ n % b + b * (n / b) := Nat.le_add_left _ _
          _ = n := hdiv_eq.symm
      exact ⟨hlt.le, fun _ ↦ hlt⟩

/-- Weak descent: `digitProduct b n ≤ n` for all `b, n : ℕ`. -/
theorem digitProduct_le_self (b n : ℕ) : digitProduct b n ≤ n := by
  rcases lt_or_ge b 2 with hb | hb
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hb_cases : b = 0 ∨ b = 1 := by omega
      rcases hb_cases with rfl | rfl
      · simp [digitProduct_of_ne_zero hn, Nat.digits_zero_succ' hn]
      · rw [digitProduct_of_ne_zero hn, Nat.digits_one, List.prod_replicate, one_pow]
        exact Nat.pos_of_ne_zero hn
  · exact (digitProduct_le_and_lt hb n).1

/-- Strict descent: for `2 ≤ b` and `b ≤ n`, `digitProduct b n < n`. -/
theorem digitProduct_lt_self {b n : ℕ} (hb : 2 ≤ b) (hn : b ≤ n) :
    digitProduct b n < n :=
  (digitProduct_le_and_lt hb n).2 hn

/-- Digit product of a canonical base-`b` digit list reconstructed via `Nat.ofDigits`. -/
theorem digitProduct_ofDigits {b : ℕ} (hb : 2 ≤ b) {L : List ℕ} (hL : L ≠ [])
    (hdig : ∀ d ∈ L, d < b) (hlast : L.getLast hL ≠ 0) :
    digitProduct b (Nat.ofDigits b L) = L.prod := by
  have hdigits : Nat.digits b (Nat.ofDigits b L) = L :=
    Nat.digits_ofDigits b (by omega) L hdig (fun _ ↦ hlast)
  have hne : Nat.ofDigits b L ≠ 0 := by
    rw [← Nat.digits_ne_nil_iff_ne_zero (b := b), hdigits]
    exact hL
  rw [digitProduct_of_ne_zero hne, hdigits]

/-! ### 2. Digit-Product Invariances and Prime-Factor Bounds -/

/-- Permutation invariance: if `Nat.digits b m` and `Nat.digits b n` are permutations of one
another, then `digitProduct b m = digitProduct b n`. -/
theorem digitProduct_of_perm {b m n : ℕ} (h : (Nat.digits b m).Perm (Nat.digits b n)) :
    digitProduct b m = digitProduct b n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Nat.digits_zero] at h
    have hn : n = 0 := Nat.digits_eq_nil_iff_eq_zero.mp (List.perm_nil.mp h.symm)
    simp [hn]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.digits_zero] at h
      exact absurd (Nat.digits_eq_nil_iff_eq_zero.mp (List.perm_nil.mp h)) hm
    · rw [digitProduct_of_ne_zero hm, digitProduct_of_ne_zero hn]
      exact h.prod_eq

private theorem list_prod_filter_ne_one : ∀ L : List ℕ, (L.filter (· ≠ 1)).prod = L.prod
  | [] => rfl
  | d :: L => by
    rw [List.filter_cons]
    split_ifs with h
    · rw [List.prod_cons, list_prod_filter_ne_one L, List.prod_cons]
    · have hd : d = 1 := by simpa using h
      rw [list_prod_filter_ne_one L, List.prod_cons, hd, one_mul]

/-- Unit-digit removal: for `2 ≤ b` and `0 < n`, `digitProduct b n` equals the product of the
base-`b` digits of `n` different from `1`. -/
theorem digitProduct_filter_ne_one {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    digitProduct b n = ((Nat.digits b n).filter (· ≠ 1)).prod := by
  rw [digitProduct_of_ne_zero hn.ne', Nat.digits_of_two_le_of_pos hb hn, List.prod_cons,
    ← list_prod_filter_ne_one (Nat.digits b (n / b)), List.filter_cons]
  split_ifs with h
  · rw [List.prod_cons]
  · have hm : n % b = 1 := by simpa using h
    rw [hm, one_mul]

private theorem exists_mem_dvd_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {L : List ℕ}, q ∣ L.prod → ∃ d ∈ L, q ∣ d
  | [], h => absurd h (Nat.Prime.not_dvd_one hq)
  | d :: L, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hd | hL
    · exact ⟨d, List.mem_cons_self, hd⟩
    · obtain ⟨e, he, hqe⟩ := exists_mem_dvd_of_prime_dvd_prod hq hL
      exact ⟨e, List.mem_cons_of_mem d he, hqe⟩

/-- Prime-factor bound: for `2 ≤ b`, every prime factor of `digitProduct b n` is strictly less
than `b`. -/
theorem mem_primeFactors_digitProduct_lt {b n q : ℕ} (hb : 2 ≤ b)
    (hq : q ∈ (digitProduct b n).primeFactors) : q < b := by
  rw [Nat.mem_primeFactors] at hq
  rcases hq with ⟨hq_prime, hq_dvd, hprod_ne⟩
  have hn_ne : n ≠ 0 := by
    rintro rfl
    simp at hprod_ne
  rw [digitProduct_of_ne_zero hn_ne] at hq_dvd hprod_ne
  obtain ⟨d, hd_mem, hqd⟩ := exists_mem_dvd_of_prime_dvd_prod hq_prime hq_dvd
  have hd_ne : d ≠ 0 := by
    rintro rfl
    exact hprod_ne (List.prod_eq_zero_iff.mpr hd_mem)
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) hqd)
    (Nat.digits_lt_base (by omega) hd_mem)

/-- In base `10`, every prime factor of `digitProduct 10 n` belongs to `{2, 3, 5, 7}` (so every
positive decimal digit product is `7`-smooth). -/
theorem mem_primeFactors_digitProduct_ten {n q : ℕ}
    (hq : q ∈ (digitProduct 10 n).primeFactors) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  have hq_lt : q < 10 := mem_primeFactors_digitProduct_lt (by omega) hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  interval_cases q <;> first
    | exact absurd hq_prime (by decide)
    | simp

/-! ### 3. Multiplicative Persistence -/

/-- Auxiliary well-founded recursion for `PaperLib.Nat.multPersistence` on bases `2 ≤ b`. -/
@[expose, semireducible]
def multPersistenceAux (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : ℕ :=
  if h : n < b then 0 else multPersistenceAux b hb (digitProduct b n) + 1
termination_by n
decreasing_by exact digitProduct_lt_self hb (not_lt.mp h)

/-- Base-`b` multiplicative persistence of `n`, returning the number of `digitProduct b` steps
needed to reach an integer `< b` (defaulting to `0` when `b < 2`). -/
@[expose]
def multPersistence (b n : ℕ) : ℕ :=
  if hb : 2 ≤ b then multPersistenceAux b hb n else 0

/-- Definitional equality for `PaperLib.Nat.multPersistence`. -/
lemma multPersistence_def (b n : ℕ) :
    multPersistence b n = if hb : 2 ≤ b then multPersistenceAux b hb n else 0 :=
  rfl

/-- Any integer `n < b` has multiplicative persistence `0`. -/
theorem multPersistence_of_lt {b n : ℕ} (h : n < b) : multPersistence b n = 0 := by
  by_cases hb : 2 ≤ b
  · simp [multPersistence_def, hb, multPersistenceAux, h]
  · simp [multPersistence_def, hb]

/-- Recurrence step for `PaperLib.Nat.multPersistence` when `2 ≤ b` and `b ≤ n`:
`multPersistence b n = multPersistence b (digitProduct b n) + 1`. -/
theorem multPersistence_of_le {b n : ℕ} (hb : 2 ≤ b) (hn : b ≤ n) :
    multPersistence b n = multPersistence b (digitProduct b n) + 1 := by
  simp only [multPersistence_def, hb, ↓reduceDIte]
  rw [multPersistenceAux]
  simp [not_lt_of_ge hn]

private lemma multPersistence_eq_zero_of_lt_two {b : ℕ} (hb : b < 2) (n : ℕ) :
    multPersistence b n = 0 := by
  rw [multPersistence_def, dite_eq_right (fun h ↦ absurd h (not_le_of_gt hb))]

@[simp, grind =]
theorem multPersistence_zero (b : ℕ) : multPersistence b 0 = 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact multPersistence_eq_zero_of_lt_two (by omega) 0
  · exact multPersistence_of_lt hb

@[simp, grind =]
theorem multPersistence_one (b : ℕ) : multPersistence b 1 = 0 := by
  rcases lt_or_ge b 2 with hb | hb
  · exact multPersistence_eq_zero_of_lt_two hb 1
  · exact multPersistence_of_lt (by omega)

/-- For `2 ≤ b`, `multPersistence b n = 0` if and only if `n < b`. -/
theorem multPersistence_eq_zero_iff {b n : ℕ} (hb : 2 ≤ b) :
    multPersistence b n = 0 ↔ n < b := by
  constructor
  · intro h
    by_contra hn
    rw [multPersistence_of_le hb (Nat.le_of_not_lt hn)] at h
    omega
  · exact multPersistence_of_lt

/-- For `2 ≤ b`, `0 < multPersistence b n` if and only if `b ≤ n`. -/
theorem multPersistence_pos_iff {b n : ℕ} (hb : 2 ≤ b) :
    0 < multPersistence b n ↔ b ≤ n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, multPersistence_eq_zero_iff hb, not_lt]

/-- After `multPersistence b n` applications of `digitProduct b`, the value drops strictly below
`b` whenever `2 ≤ b`. -/
theorem iterate_digitProduct_multPersistence_lt {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (digitProduct b)^[multPersistence b n] n < b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnb : n < b
    · rw [multPersistence_of_lt hnb]
      simpa using hnb
    · have hbn : b ≤ n := Nat.le_of_not_lt hnb
      rw [multPersistence_of_le hb hbn, Function.iterate_succ_apply]
      exact ih (digitProduct b n) (digitProduct_lt_self hb hbn)

/-- Existence of a stopping time `r` with `(digitProduct b)^[r] n < b` for `2 ≤ b`. -/
theorem exists_iterate_digitProduct_lt {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∃ r : ℕ, (digitProduct b)^[r] n < b :=
  ⟨multPersistence b n, iterate_digitProduct_multPersistence_lt hb n⟩

/-- Before reaching `multPersistence b n`, every iterate `(digitProduct b)^[i] n` satisfies
`b ≤ (digitProduct b)^[i] n`. -/
theorem base_le_iterate_digitProduct_of_lt_multPersistence {b n i : ℕ}
    (hi : i < multPersistence b n) :
    b ≤ (digitProduct b)^[i] n := by
  have hb : 2 ≤ b := by
    by_contra hb2
    rw [multPersistence_eq_zero_of_lt_two (Nat.lt_of_not_le hb2) n] at hi
    exact Nat.not_lt_zero i hi
  induction i generalizing n with
  | zero =>
    simpa using (multPersistence_pos_iff hb).mp (Nat.zero_lt_of_lt hi)
  | succ i ih =>
    have hpos : 0 < multPersistence b n := Nat.lt_trans (Nat.zero_lt_succ i) hi
    have hbn : b ≤ n := (multPersistence_pos_iff hb).mp hpos
    rw [multPersistence_of_le hb hbn] at hi
    rw [Function.iterate_succ_apply]
    exact ih (Nat.lt_of_succ_lt_succ hi)

/-- One-step strict descent along the active prefix `i < multPersistence b n`. -/
theorem lt_of_lt_multPersistence {b n i : ℕ} (hi : i < multPersistence b n) :
    (digitProduct b)^[i + 1] n < (digitProduct b)^[i] n := by
  have hb : 2 ≤ b := by
    by_contra hb2
    rw [multPersistence_eq_zero_of_lt_two (Nat.lt_of_not_le hb2) n] at hi
    exact Nat.not_lt_zero i hi
  have hge : b ≤ (digitProduct b)^[i] n :=
    base_le_iterate_digitProduct_of_lt_multPersistence hi
  rw [Function.iterate_succ_apply']
  exact digitProduct_lt_self hb hge

/-- Minimality: if `(digitProduct b)^[r] n < b`, then `multPersistence b n ≤ r`. -/
theorem multPersistence_le_of_iterate_lt {b n r : ℕ} (hr : (digitProduct b)^[r] n < b) :
    multPersistence b n ≤ r := by
  by_cases hb : 2 ≤ b
  · induction r generalizing n with
    | zero =>
      simp only [Function.iterate_zero_apply] at hr
      rw [multPersistence_of_lt hr]
    | succ r ih =>
      by_cases hnb : n < b
      · rw [multPersistence_of_lt hnb]
        exact Nat.zero_le _
      · rw [multPersistence_of_le hb (Nat.le_of_not_lt hnb)]
        rw [Function.iterate_succ_apply] at hr
        exact Nat.succ_le_succ (ih hr)
  · rw [multPersistence_eq_zero_of_lt_two (Nat.lt_of_not_le hb) n]
    exact Nat.zero_le _

/-- Characterization of `PaperLib.Nat.multPersistence` as the least iterate reaching `< b`. -/
theorem multPersistence_eq_find {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    multPersistence b n = Nat.find (exists_iterate_digitProduct_lt hb n) := by
  refine ((Nat.find_eq_iff (exists_iterate_digitProduct_lt hb n)).mpr ?_).symm
  refine ⟨iterate_digitProduct_multPersistence_lt hb n, fun m hm ↦ ?_⟩
  exact not_lt_of_ge (base_le_iterate_digitProduct_of_lt_multPersistence hm)

/-- Strict monotonicity (antitone) of the `digitProduct b` orbit on `{0, ..., multPersistence b n}`:
if `i < j ≤ multPersistence b n`, then `(digitProduct b)^[j] n < (digitProduct b)^[i] n`. -/
theorem strictAntiOn_iterate_digitProduct (b n : ℕ) :
    ∀ i j, i < j → j ≤ multPersistence b n →
      (digitProduct b)^[j] n < (digitProduct b)^[i] n := by
  intro i j hij hj
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
    have hstep : (digitProduct b)^[j + 1] n < (digitProduct b)^[j] n :=
      lt_of_lt_multPersistence (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans hstep (ih hlt (by omega))
    · exact hstep

private lemma digits_length_le_one_iff {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (Nat.digits b n).length ≤ 1 ↔ n < b := by
  simpa [pow_one] using Nat.digits_length_le_iff (k := 1) (by omega : 1 < b) n

/-- Permutation invariance of multiplicative persistence for `2 ≤ b`. -/
theorem multPersistence_of_perm {b m n : ℕ} (hb : 2 ≤ b)
    (h : (Nat.digits b m).Perm (Nat.digits b n)) :
    multPersistence b m = multPersistence b n := by
  have hlen : (Nat.digits b m).length = (Nat.digits b n).length := h.length_eq
  by_cases hmb : m < b
  · have hlen_m : (Nat.digits b m).length ≤ 1 := (digits_length_le_one_iff hb m).mpr hmb
    have hnb : n < b := (digits_length_le_one_iff hb n).mp (hlen ▸ hlen_m)
    rw [multPersistence_of_lt hmb, multPersistence_of_lt hnb]
  · have hnb : b ≤ n := by
      by_contra hlt
      have hlen_n : (Nat.digits b n).length ≤ 1 :=
        (digits_length_le_one_iff hb n).mpr (Nat.lt_of_not_le hlt)
      exact hmb ((digits_length_le_one_iff hb m).mp (hlen ▸ hlen_n))
    rw [multPersistence_of_le hb (Nat.le_of_not_lt hmb), multPersistence_of_le hb hnb,
      digitProduct_of_perm h]

/-! ### 4. Terminal Digit -/

/-- Terminal digit (multiplicative digital root) of `n` in base `b`, obtained by iterating
`digitProduct b` `multPersistence b n` times. -/
@[expose]
def multTerminal (b n : ℕ) : ℕ :=
  (digitProduct b)^[multPersistence b n] n

/-- Definitional equality for `PaperLib.Nat.multTerminal`. -/
lemma multTerminal_def (b n : ℕ) :
    multTerminal b n = (digitProduct b)^[multPersistence b n] n :=
  rfl

/-- For `2 ≤ b`, the terminal digit `multTerminal b n` is strictly less than `b`. -/
theorem multTerminal_lt {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : multTerminal b n < b :=
  iterate_digitProduct_multPersistence_lt hb n

@[simp, grind =]
theorem multTerminal_zero (b : ℕ) : multTerminal b 0 = 0 := by
  simp [multTerminal_def]

@[simp, grind =]
theorem multTerminal_one (b : ℕ) : multTerminal b 1 = 1 := by
  simp [multTerminal_def]

/-- Any `n < b` is already its own terminal digit. -/
theorem multTerminal_of_lt {b n : ℕ} (h : n < b) : multTerminal b n = n := by
  simp [multTerminal_def, multPersistence_of_lt h]

/-- One step of `digitProduct b` preserves the terminal digit when `2 ≤ b`. -/
theorem multTerminal_digitProduct {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    multTerminal b (digitProduct b n) = multTerminal b n := by
  by_cases hnb : n < b
  · rw [digitProduct_eq_self_of_lt hnb]
  · rw [multTerminal_def, multTerminal_def, multPersistence_of_le hb (Nat.le_of_not_lt hnb),
      Function.iterate_succ_apply]

/-- Iterating `digitProduct b` any number of times preserves the terminal digit when `2 ≤ b`. -/
theorem multTerminal_iterate_digitProduct {b : ℕ} (hb : 2 ≤ b) (k n : ℕ) :
    multTerminal b ((digitProduct b)^[k] n) = multTerminal b n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', multTerminal_digitProduct hb, ih]

/-- For `2 ≤ b`, `multTerminal b n` is a fixed point of `digitProduct b`. -/
theorem digitProduct_multTerminal {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    digitProduct b (multTerminal b n) = multTerminal b n :=
  digitProduct_eq_self_of_lt (multTerminal_lt hb n)

/-- Once `k ≥ multPersistence b n`, every iterate `(digitProduct b)^[k] n` equals
`multTerminal b n` when `2 ≤ b`. -/
theorem iterate_digitProduct_of_multPersistence_le {b n k : ℕ} (hb : 2 ≤ b)
    (hk : multPersistence b n ≤ k) :
    (digitProduct b)^[k] n = multTerminal b n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_add_apply, ← multTerminal_def]
  exact Function.iterate_fixed (digitProduct_multTerminal hb n) m

/-- Idempotence of `PaperLib.Nat.multTerminal` for `2 ≤ b`. -/
theorem multTerminal_idem {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    multTerminal b (multTerminal b n) = multTerminal b n :=
  multTerminal_of_lt (multTerminal_lt hb n)

/-- Permutation invariance of the terminal digit for `2 ≤ b`. -/
theorem multTerminal_of_perm {b m n : ℕ} (hb : 2 ≤ b)
    (h : (Nat.digits b m).Perm (Nat.digits b n)) :
    multTerminal b m = multTerminal b n := by
  by_cases hmb : m < b
  · have hlen_m : (Nat.digits b m).length ≤ 1 := (digits_length_le_one_iff hb m).mpr hmb
    have hnb : n < b := (digits_length_le_one_iff hb n).mp (h.length_eq ▸ hlen_m)
    rw [multTerminal_of_lt hmb, multTerminal_of_lt hnb]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.digits_zero] at h
      exact (Nat.digits_eq_nil_iff_eq_zero.mp (List.perm_nil.mp h.symm)).symm
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [Nat.digits_zero] at h
        exact absurd (Nat.digits_eq_nil_iff_eq_zero.mp (List.perm_nil.mp h)) hm_pos.ne'
      · rw [Nat.digits_of_lt b m hm_pos.ne' hmb, Nat.digits_of_lt b n hn_pos.ne' hnb] at h
        simpa using h.subset List.mem_cons_self
  · rw [← multTerminal_digitProduct hb m, ← multTerminal_digitProduct hb n,
      digitProduct_of_perm h]

/-! ### 5. Sloane's Conjecture and Witnesses -/

/-- **Sloane's Multiplicative Persistence Conjecture** (N. J. A. Sloane, 1973): every positive
integer has base-`10` multiplicative persistence at most `11`.

Stated as a canonical `Prop` predicate following Mathlib's `RiemannHypothesis` pattern. -/
@[expose]
def SloanePersistenceConjecture : Prop :=
  ∀ n : ℕ, 0 < n → multPersistence 10 n ≤ 11

/-- Definitional equality for `PaperLib.Nat.SloanePersistenceConjecture`. -/
lemma sloanePersistenceConjecture_def :
    SloanePersistenceConjecture = (∀ n : ℕ, 0 < n → multPersistence 10 n ≤ 11) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.SloanePersistenceConjecture`. -/
@[grind =]
theorem sloanePersistenceConjecture_iff :
    SloanePersistenceConjecture ↔ ∀ n : ℕ, 0 < n → multPersistence 10 n ≤ 11 :=
  Iff.rfl

/-- Unconditional formulation of `PaperLib.Nat.SloanePersistenceConjecture` over all `n : ℕ`
(since `multPersistence 10 0 = 0 ≤ 11`). -/
theorem sloanePersistenceConjecture_iff_forall :
    SloanePersistenceConjecture ↔ ∀ n : ℕ, multPersistence 10 n ≤ 11 := by
  rw [sloanePersistenceConjecture_iff]
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact h n hn
  · intro h n _
    exact h n

/-- Reformulation of `PaperLib.Nat.SloanePersistenceConjecture` in terms of the `11`-th base-`10`
digit product iterate falling strictly below `10`. -/
theorem sloanePersistenceConjecture_iff_iterate_eleven :
    SloanePersistenceConjecture ↔ ∀ n : ℕ, (digitProduct 10)^[11] n < 10 := by
  rw [sloanePersistenceConjecture_iff_forall]
  constructor
  · intro h n
    rw [iterate_digitProduct_of_multPersistence_le (by omega) (h n)]
    exact multTerminal_lt (by omega) n
  · intro h n
    exact multPersistence_le_of_iterate_lt (h n)

private lemma multPersistence_ten_step {n m : ℕ} (hn : 10 ≤ n) (hd : digitProduct 10 n = m) :
    multPersistence 10 n = multPersistence 10 m + 1 := by
  rw [multPersistence_of_le (by omega) hn, hd]

private lemma multTerminal_ten_step {n m : ℕ} (hd : digitProduct 10 n = m) :
    multTerminal 10 n = multTerminal 10 m := by
  rw [← multTerminal_digitProduct (by omega) n, hd]

private theorem multPersistence_record_witness :
    multPersistence 10 277777788888899 = 11 := by
  have h0 : digitProduct 10 277777788888899 = 4996238671872 := by decide
  rw [multPersistence_ten_step (by omega) h0]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 4996238671872 = 438939648)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 438939648 = 4478976)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 4478976 = 338688)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 338688 = 27648)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 27648 = 2688)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 2688 = 768)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 768 = 336)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 336 = 54)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 54 = 20)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 20 = 0)]
  simp

private theorem multTerminal_record_witness : multTerminal 10 277777788888899 = 0 := by
  rw [multTerminal_ten_step (by decide : digitProduct 10 277777788888899 = 4996238671872)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 4996238671872 = 438939648)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 438939648 = 4478976)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 4478976 = 338688)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 338688 = 27648)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 27648 = 2688)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 2688 = 768)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 768 = 336)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 336 = 54)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 54 = 20)]
  rw [multTerminal_ten_step (by decide : digitProduct 10 20 = 0)]
  simp

/-- Boundary / sharpness witness at `n = 0`: `multPersistence 10 0 = 0`. -/
theorem multPersistence_zero_eq : multPersistence 10 0 = 0 :=
  multPersistence_zero 10

private theorem multPersistence_ten_witness : multPersistence 10 10 = 1 := by
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 10 = 0)]
  simp

private theorem multPersistence_25_witness : multPersistence 10 25 = 2 := by
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 25 = 10)]
  rw [multPersistence_ten_witness]

private theorem multPersistence_39_witness : multPersistence 10 39 = 3 := by
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 39 = 27)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 27 = 14)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 14 = 4)]
  rw [multPersistence_of_lt (by omega)]

private theorem multPersistence_77_witness : multPersistence 10 77 = 4 := by
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 77 = 49)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 49 = 36)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 36 = 18)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 18 = 8)]
  rw [multPersistence_of_lt (by omega)]

private theorem multPersistence_679_witness : multPersistence 10 679 = 5 := by
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 679 = 378)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 378 = 168)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 168 = 48)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 48 = 32)]
  rw [multPersistence_ten_step (by omega) (by decide : digitProduct 10 32 = 6)]
  rw [multPersistence_of_lt (by omega)]

/-- Sharpness witness for `0 < n` in `PaperLib.Nat.digitProduct_filter_ne_one`: at `n = 0`,
`digitProduct 10 0 = 0 ≠ 1 = ((Nat.digits 10 0).filter (· ≠ 1)).prod`. -/
theorem digitProduct_zero_ne_filter_ne_one :
    digitProduct 10 0 ≠ ((Nat.digits 10 0).filter (· ≠ 1)).prod := by
  decide

/-- Sharpness witness for the nonzero-top-digit assumption in `PaperLib.Nat.digitProduct_ofDigits`:
`[2, 0]` evaluates to `2` in base `10`, with `digitProduct 10 2 = 2 ≠ 0 = [2, 0].prod`. -/
theorem digitProduct_ofDigits_leading_zero_ne :
    digitProduct 10 (Nat.ofDigits 10 [2, 0]) ≠ ([2, 0] : List ℕ).prod := by
  decide

/-- Sharpness witness for `b ≤ n` in `PaperLib.Nat.digitProduct_lt_self`: at `n = 9 < 10`,
`digitProduct 10 9 = 9` is not strictly less than `9`. -/
theorem not_digitProduct_lt_self_nine : ¬ digitProduct 10 9 < 9 := by
  decide

/-- Sharpness witness for `2 ≤ b` in `PaperLib.Nat.digitProduct_lt_self`: in base `b = 1`,
`digitProduct 1 1 = 1` is not strictly less than `1`. -/
theorem not_digitProduct_lt_self_base_one : ¬ digitProduct 1 1 < 1 := by
  decide

end PaperLib.Nat
