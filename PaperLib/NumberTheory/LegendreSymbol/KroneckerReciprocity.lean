module

public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import TauCeti.NumberTheory.LegendreSymbol.ZModChar

/-!
# Signed Odd Parts, Uniqueness, and General Quadratic Reciprocity for the Kronecker Symbol

This module introduces the signed odd part `Int.oddPart` of an integer, establishes complete left
multiplicativity of `TauCeti.kroneckerSym` away from the denominator `-1` and the axiomatic
uniqueness characterization of the Kronecker symbol on nonzero denominators, and proves the general
quadratic reciprocity law for `TauCeti.kroneckerSym` on arbitrary nonzero integers together with
its positive-argument specialization, negative-pair sharpness witness, denominator periodicity
modulo `4 * a` on odd integers, and supplementary evaluation at `-2`.

## Main declarations

* `Int.oddPart`: the signed odd part `a / 2 ^ (a.natAbs.factorization 2)` of an integer `a : ℤ`.
* `Int.two_pow_mul_oddPart`, `Int.odd_oddPart`, `Int.oddPart_of_odd`, `Int.oddPart_mul`,
  `Int.oddPart_two_pow_mul_of_odd`: structural and multiplicative properties of `Int.oddPart`.
* `TauCeti.kroneckerSym_mul_left_of_ne_neg_one`: complete multiplicativity of
  `kroneckerSym` in the numerator for any denominator `b ≠ -1`.
* `TauCeti.eq_kroneckerSym_of_mul_right`: uniqueness of `kroneckerSym` among right-multiplicative
  functions matching its values at `-1`, `2`, and odd primes.
* `TauCeti.kroneckerSym_reciprocity`: general quadratic reciprocity for `kroneckerSym a b` on
  arbitrary nonzero integers `a, b : ℤ`, including the archimedean sign when `a < 0 ∧ b < 0`.
* `TauCeti.kroneckerSym_reciprocity_of_pos`,
  `TauCeti.exists_kroneckerSym_ne_unsigned_reciprocity`: unsigned reciprocity when `0 < a ∨ 0 < b`
  and sharpness at `a = -1, b = -1`.
* `TauCeti.kroneckerSym_reciprocity_odd_nat`, `TauCeti.kroneckerSym_congr_right_of_odd`,
  `TauCeti.kroneckerSym_neg_two_left`, `TauCeti.kroneckerSym_neg_two_of_odd`: odd-natural
  reciprocity, denominator periodicity modulo `4 * a`, and the supplementary law at `-2`.
-/

public section

namespace Int

/-- The signed odd part of an integer `a : ℤ`, obtained by dividing `a` by the highest power
`2 ^ (a.natAbs.factorization 2)` of `2` dividing `|a|` (with `(0 : ℤ).oddPart = 0`). -/
def oddPart (a : ℤ) : ℤ :=
  a / (2 : ℤ) ^ (a.natAbs.factorization 2)

/-- Defining quotient formula for `Int.oddPart`. -/
theorem oddPart_def (a : ℤ) : a.oddPart = a / (2 : ℤ) ^ (a.natAbs.factorization 2) := by
  rfl

/-- The signed odd part of `0` is `0`. -/
@[simp, grind =]
theorem oddPart_zero : (0 : ℤ).oddPart = 0 := by
  simp [oddPart_def]

/-- The signed odd part of `1` is `1`. -/
@[simp, grind =]
theorem oddPart_one : (1 : ℤ).oddPart = 1 := by
  simp [oddPart_def]

/-- The signed odd part of `-1` is `-1`. -/
@[simp, grind =]
theorem oddPart_neg_one : (-1 : ℤ).oddPart = -1 := by
  simp [oddPart_def]

private theorem two_pow_factorization_dvd (a : ℤ) :
    (2 : ℤ) ^ (a.natAbs.factorization 2) ∣ a := by
  have hdvd : (2 ^ (a.natAbs.factorization 2) : ℕ) ∣ a.natAbs := Nat.ordProj_dvd a.natAbs 2
  exact (Int.natCast_dvd_natCast.mpr hdvd).trans Int.natAbs_dvd_self

/-- Every integer `a` factors as `2 ^ (a.natAbs.factorization 2) * a.oddPart`. -/
theorem two_pow_mul_oddPart (a : ℤ) :
    (2 : ℤ) ^ (a.natAbs.factorization 2) * a.oddPart = a :=
  Int.mul_ediv_cancel' (two_pow_factorization_dvd a)

/-- The signed odd part of `a` vanishes if and only if `a = 0`. -/
@[simp, grind =]
theorem oddPart_eq_zero {a : ℤ} : a.oddPart = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← two_pow_mul_oddPart a, h, mul_zero]

/-- For a natural number `n`, `(n : ℤ).oddPart` equals the `2`-odd part `ordCompl[2] n`. -/
@[simp, grind =]
theorem oddPart_natCast (n : ℕ) : (n : ℤ).oddPart = (ordCompl[2] n : ℤ) := by
  simp [oddPart_def]

/-- Negation commutes with `Int.oddPart`. -/
@[grind =]
theorem oddPart_neg (a : ℤ) : (-a).oddPart = -a.oddPart := by
  rw [oddPart_def, oddPart_def, Int.natAbs_neg, Int.neg_ediv_of_dvd (two_pow_factorization_dvd a)]

/-- Expresses `a.oddPart` in terms of the sign of `a` and `ordCompl[2] a.natAbs`. -/
theorem oddPart_eq_ite_neg (a : ℤ) :
    a.oddPart =
      if a < 0 then -((ordCompl[2] a.natAbs : ℕ) : ℤ) else ((ordCompl[2] a.natAbs : ℕ) : ℤ) := by
  split_ifs with hneg
  · have ha : a = -(a.natAbs : ℤ) := by
      have := Int.ofNat_natAbs_of_nonpos hneg.le
      omega
    conv_lhs => rw [ha, oddPart_neg, oddPart_natCast]
    rfl
  · have ha : a = (a.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonneg (not_lt.mp hneg)).symm
    conv_lhs => rw [ha, oddPart_natCast]
    rfl

/-- The absolute value of `a.oddPart` equals `ordCompl[2] a.natAbs`. -/
@[simp, grind =]
theorem natAbs_oddPart (a : ℤ) : a.oddPart.natAbs = ordCompl[2] a.natAbs := by
  rw [oddPart_eq_ite_neg]
  split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

/-- The signed odd part `a.oddPart` is negative if and only if `a < 0`. -/
@[simp, grind =]
theorem oddPart_lt_zero_iff {a : ℤ} : a.oddPart < 0 ↔ a < 0 := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (a.natAbs.factorization 2) := by positivity
  conv_rhs => rw [← two_pow_mul_oddPart a]
  rw [mul_neg_iff]
  omega

/-- The signed odd part `a.oddPart` is positive if and only if `0 < a`. -/
@[simp, grind =]
theorem oddPart_pos_iff {a : ℤ} : 0 < a.oddPart ↔ 0 < a := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (a.natAbs.factorization 2) := by positivity
  conv_rhs => rw [← two_pow_mul_oddPart a]
  exact (mul_pos_iff_of_pos_left hpos).symm

/-- The signed odd part of any nonzero integer is odd. -/
theorem odd_oddPart {a : ℤ} (ha : a ≠ 0) : Odd a.oddPart := by
  rw [← Int.natAbs_odd, natAbs_oddPart, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two (Int.natAbs_ne_zero.mpr ha)

/-- An odd integer equals its own signed odd part. -/
theorem oddPart_of_odd {a : ℤ} (ha : Odd a) : a.oddPart = a := by
  have h2 : ¬ 2 ∣ a.natAbs := Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (Int.natAbs_odd.mpr ha))
  rw [oddPart_def, Nat.factorization_eq_zero_of_not_dvd h2, pow_zero, Int.ediv_one]

/-- The signed odd part is completely multiplicative on `ℤ`. -/
theorem oddPart_mul (a b : ℤ) : (a * b).oddPart = a.oddPart * b.oddPart := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have ha_abs : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hb_abs : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hfac : (a * b).natAbs.factorization 2 =
      a.natAbs.factorization 2 + b.natAbs.factorization 2 := by
    rw [Int.natAbs_mul, Nat.factorization_mul ha_abs hb_abs, Finsupp.add_apply]
  have hpow_ne : (2 : ℤ) ^ ((a * b).natAbs.factorization 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpow_ne
  rw [two_pow_mul_oddPart (a * b), hfac, pow_add]
  calc
    a * b = ((2 : ℤ) ^ (a.natAbs.factorization 2) * a.oddPart) *
        ((2 : ℤ) ^ (b.natAbs.factorization 2) * b.oddPart) := by
      rw [two_pow_mul_oddPart a, two_pow_mul_oddPart b]
    _ = (2 : ℤ) ^ (a.natAbs.factorization 2) * (2 : ℤ) ^ (b.natAbs.factorization 2) *
        (a.oddPart * b.oddPart) := by ring

/-- Taking the signed odd part commutes with natural powers. -/
theorem oddPart_pow (a : ℤ) (k : ℕ) : (a ^ k).oddPart = a.oddPart ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, oddPart_mul, ih, pow_succ]

/-- The signed odd part of `2` is `1`. -/
@[simp, grind =]
theorem oddPart_two : (2 : ℤ).oddPart = 1 := by
  have h : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
  rw [h, oddPart_natCast]
  simp [Nat.Prime.factorization_self Nat.prime_two]

/-- Multiplying an integer by `2 ^ k` leaves its signed odd part unchanged. -/
theorem oddPart_two_pow_mul (k : ℕ) (a : ℤ) : ((2 : ℤ) ^ k * a).oddPart = a.oddPart := by
  rw [oddPart_mul, oddPart_pow, oddPart_two, one_pow, one_mul]

/-- The signed odd part of `2 ^ k * m` for an odd integer `m` is `m`. -/
theorem oddPart_two_pow_mul_of_odd (k : ℕ) {m : ℤ} (hm : Odd m) :
    ((2 : ℤ) ^ k * m).oddPart = m := by
  rw [oddPart_two_pow_mul, oddPart_of_odd hm]

end Int

namespace TauCeti

/-! ### Complete left multiplicativity and uniqueness characterization -/

/-- For any positive denominator `b > 0`, the Kronecker symbol is completely multiplicative in the
numerator. -/
theorem kroneckerSym_mul_left_of_pos {b : ℤ} (hb : 0 < b) (a₁ a₂ : ℤ) :
    kroneckerSym (a₁ * a₂) b = kroneckerSym a₁ b * kroneckerSym a₂ b :=
  TauCeti.kroneckerSym_mul_left_of_ne_neg_one (by omega) a₁ a₂

/-- **Uniqueness characterization of the Kronecker symbol.** Any function `f : ℤ → ℤ → ℤ` that is
multiplicative in nonzero denominators and matches the Kronecker symbol at `-1`, `2`, and odd
natural primes agrees with `kroneckerSym a b` for all `a : ℤ` and `b ≠ 0`. -/
theorem eq_kroneckerSym_of_mul_right {f : ℤ → ℤ → ℤ}
    (hmul : ∀ (a : ℤ) {b₁ b₂ : ℤ}, b₁ ≠ 0 → b₂ ≠ 0 → f a (b₁ * b₂) = f a b₁ * f a b₂)
    (hneg_one : ∀ a : ℤ, f a (-1) = if a < 0 then -1 else 1)
    (htwo : ∀ a : ℤ, f a 2 = ZMod.χ₈ a)
    (hprime : ∀ (a : ℤ) (p : ℕ), p.Prime → p ≠ 2 → f a p = jacobiSym a p)
    (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    f a b = kroneckerSym a b := by
  have hone : f a 1 = 1 := by
    have h := hmul a (by norm_num : (-1 : ℤ) ≠ 0) (by norm_num : (-1 : ℤ) ≠ 0)
    rw [show (-1 : ℤ) * -1 = 1 by norm_num, hneg_one a] at h
    split_ifs at h <;> simpa using h
  have hnat : ∀ {n : ℕ}, n ≠ 0 → f a n = kroneckerSym a n := by
    intro n hn
    induction n using Nat.recOnMul with
    | zero => exact absurd rfl hn
    | one => simp [hone]
    | prime p hp =>
      rcases eq_or_ne p 2 with rfl | hp2
      · simpa using htwo a
      · rw [hprime a p hp hp2, kroneckerSym_eq_jacobiSym a (hp.odd_of_ne_two hp2)]
    | mul m n ih_m ih_n =>
      have hm0 : m ≠ 0 := left_ne_zero_of_mul hn
      have hn0 : n ≠ 0 := right_ne_zero_of_mul hn
      rw [Nat.cast_mul, hmul a (Nat.cast_ne_zero.mpr hm0) (Nat.cast_ne_zero.mpr hn0),
        ih_m hm0, ih_n hn0,
        kroneckerSym_mul_right a (Nat.cast_ne_zero.mpr hm0) (Nat.cast_ne_zero.mpr hn0)]
  have hb_abs : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  rcases Int.natAbs_eq b with h | h
  · rw [h, hnat hb_abs]
  · rw [h, neg_eq_neg_one_mul,
      hmul a (by norm_num) (Nat.cast_ne_zero.mpr hb_abs),
      kroneckerSym_mul_right a (by norm_num) (Nat.cast_ne_zero.mpr hb_abs),
      hneg_one a, kroneckerSym_neg_one_right, hnat hb_abs]

/-! ### General quadratic reciprocity -/

/-- At an odd integer denominator `b`, the first supplementary law reads `(-1 / b) = χ₄ b`. -/
theorem kroneckerSym_neg_one_left_of_odd {b : ℤ} (hb : Odd b) :
    kroneckerSym (-1) b = ZMod.χ₄ b := by
  have hb_odd : Odd b.natAbs := Int.natAbs_odd.mpr hb
  rw [kroneckerSym_of_odd (-1) hb, jacobiSym.at_neg_one hb_odd]
  rcases Int.natAbs_eq b with h | h
  · have hb_nn : ¬ (-1 < 0 ∧ b < 0) := by
      have := hb_odd.pos
      omega
    rw [ite_eq_right hb_nn, one_mul]
    conv_rhs => rw [h, Int.cast_natCast]
  · have hb_neg : (-1 : ℤ) < 0 ∧ b < 0 := by
      have := hb_odd.pos
      omega
    rw [ite_eq_left hb_neg, neg_one_mul]
    conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, ZMod.χ₄_neg]

/-- At an odd integer denominator `b`, the second supplementary law reads `(2 / b) = χ₈ b`. -/
theorem kroneckerSym_two_left_of_odd {b : ℤ} (hb : Odd b) :
    kroneckerSym 2 b = ZMod.χ₈ b := by
  have hb_odd : Odd b.natAbs := Int.natAbs_odd.mpr hb
  rw [kroneckerSym_of_odd 2 hb, ite_eq_right (by omega), one_mul, jacobiSym.at_two hb_odd]
  rcases Int.natAbs_eq b with h | h <;> conv_rhs => rw [h]
  · rw [Int.cast_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, ZMod.χ₈_neg]

private theorem neg_one_pow_sub_one_div_two_natAbs {x : ℤ} (hx : Odd x) :
    (-1 : ℤ) ^ (((x - 1) / 2).natAbs) = ZMod.χ₄ x := by
  have hx2 : x % 2 ≠ 0 := by
    obtain ⟨k, rfl⟩ := hx
    omega
  rw [ZMod.χ₄_int_eq_if_mod_four, ite_eq_right hx2]
  split_ifs with hx4
  · exact Even.neg_one_pow (Int.natAbs_even.mpr ⟨(x - 1) / 4, by omega⟩)
  · exact Odd.neg_one_pow (Int.natAbs_odd.mpr ⟨(x - 3) / 4, by omega⟩)

private theorem kroneckerSym_reciprocity_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    kroneckerSym a b =
      (if a < 0 ∧ b < 0 then -1 else 1) *
        (-1 : ℤ) ^ ((((a - 1) / 2) * ((b - 1) / 2)).natAbs) *
        kroneckerSym b a := by
  have ha0 : a ≠ 0 := by rintro rfl; exact Int.not_odd_zero ha
  have hχ_sq : (ZMod.χ₄ a : ℤ) * ZMod.χ₄ a = 1 := by
    rw [← neg_one_pow_sub_one_div_two_natAbs ha, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow]
  have hχ_ne : (ZMod.χ₄ a : ℤ) ≠ 0 := fun h ↦ by simp [h] at hχ_sq
  set D : ℤ := a * ZMod.χ₄ a
  have hD4 : D ≡ 1 [ZMOD 4] := ZMod.int_mul_χ₄_modEq_one ha
  have ha_eq : a = (ZMod.χ₄ a : ℤ) * D := by linear_combination -a * hχ_sq
  have hD_abs : D.natAbs = a.natAbs := by
    have h1 : (ZMod.χ₄ a : ℤ).natAbs = 1 := by
      have : (ZMod.χ₄ a : ℤ).natAbs * (ZMod.χ₄ a : ℤ).natAbs = 1 := by
        rw [← Int.natAbs_mul, hχ_sq]; rfl
      exact Nat.eq_one_of_mul_eq_one_right this
    rw [Int.natAbs_mul, h1, mul_one]
  have hD_ne : D ≠ 0 := mul_ne_zero ha0 hχ_ne
  calc
    kroneckerSym a b
      = kroneckerSym ((ZMod.χ₄ a : ℤ) * D) b := by rw [← ha_eq]
    _ = kroneckerSym (ZMod.χ₄ a) b * kroneckerSym D b := kroneckerSym_mul_left hχ_ne hD_ne b
    _ = kroneckerSym ((-1 : ℤ) ^ (((a - 1) / 2).natAbs)) b * jacobiSym b a.natAbs := by
      rw [← neg_one_pow_sub_one_div_two_natAbs ha, kroneckerSym_eq_jacobiSym_natAbs hD4 b, hD_abs]
    _ = (-1 : ℤ) ^ ((((a - 1) / 2) * ((b - 1) / 2)).natAbs) * jacobiSym b a.natAbs := by
      rw [kroneckerSym_pow_left, kroneckerSym_neg_one_left_of_odd hb,
        ← neg_one_pow_sub_one_div_two_natAbs hb, ← pow_mul, mul_comm (((b - 1) / 2).natAbs),
        ← Int.natAbs_mul]
    _ = (if a < 0 ∧ b < 0 then -1 else 1) *
          (-1 : ℤ) ^ ((((a - 1) / 2) * ((b - 1) / 2)).natAbs) *
          kroneckerSym b a := by
      have hba := kroneckerSym_of_odd b ha
      have hsign_sq : (if b < 0 ∧ a < 0 then (-1 : ℤ) else 1) *
          (if a < 0 ∧ b < 0 then (-1 : ℤ) else 1) = 1 := by
        by_cases ha_lt : a < 0 <;> by_cases hb_lt : b < 0 <;> simp [ha_lt, hb_lt]
      rw [hba]
      linear_combination
        -((-1 : ℤ) ^ ((((a - 1) / 2) * ((b - 1) / 2)).natAbs)) * jacobiSym b a.natAbs * hsign_sq

/-- **General quadratic reciprocity for the Kronecker symbol.** For any nonzero integers `a` and
`b` with signed odd parts `a.oddPart` and `b.oddPart`,
`(a / b) = (if a < 0 ∧ b < 0 then -1 else 1) * (-1) ^ |((a.oddPart - 1)/2) * ((b.oddPart - 1)/2)| *
(b / a)`. -/
theorem kroneckerSym_reciprocity {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    kroneckerSym a b =
      (if a < 0 ∧ b < 0 then -1 else 1) *
        (-1 : ℤ) ^ (((a.oddPart - 1) / 2 * ((b.oddPart - 1) / 2)).natAbs) *
        kroneckerSym b a := by
  set e := a.natAbs.factorization 2
  set f := b.natAbs.factorization 2
  set a' := a.oddPart
  set b' := b.oddPart
  have ha' : Odd a' := Int.odd_oddPart ha
  have hb' : Odd b' := Int.odd_oddPart hb
  have ha'0 : a' ≠ 0 := Int.oddPart_eq_zero.not.mpr ha
  have hb'0 : b' ≠ 0 := Int.oddPart_eq_zero.not.mpr hb
  have h2e : (2 : ℤ) ^ e ≠ 0 := by positivity
  have h2f : (2 : ℤ) ^ f ≠ 0 := by positivity
  have hexpand (x y : ℤ) (m n : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (h2m : (2 : ℤ) ^ m ≠ 0)
      (h2n : (2 : ℤ) ^ n ≠ 0) :
      kroneckerSym ((2 : ℤ) ^ m * x) ((2 : ℤ) ^ n * y) =
        kroneckerSym 2 2 ^ (m * n) * kroneckerSym 2 y ^ m *
          kroneckerSym x 2 ^ n * kroneckerSym x y := by
    rw [kroneckerSym_mul_left h2m hx, kroneckerSym_mul_right _ h2n hy,
      kroneckerSym_mul_right _ h2n hy, kroneckerSym_pow_left, kroneckerSym_pow_right, pow_mul,
      kroneckerSym_pow_left, kroneckerSym_pow_right]
    ring
  have hab : kroneckerSym a b = kroneckerSym ((2 : ℤ) ^ e * a') ((2 : ℤ) ^ f * b') := by
    conv_lhs => rw [← Int.two_pow_mul_oddPart a, ← Int.two_pow_mul_oddPart b]
  have hba : kroneckerSym b a = kroneckerSym ((2 : ℤ) ^ f * b') ((2 : ℤ) ^ e * a') := by
    conv_lhs => rw [← Int.two_pow_mul_oddPart b, ← Int.two_pow_mul_oddPart a]
  have hsign : (if a < 0 ∧ b < 0 then (-1 : ℤ) else 1) =
      (if a' < 0 ∧ b' < 0 then -1 else 1) := by
    simp only [a', b', Int.oddPart_lt_zero_iff]
  rw [hab, hba, hexpand a' b' e f ha'0 hb'0 h2e h2f, hexpand b' a' f e hb'0 ha'0 h2f h2e,
    kroneckerSym_two_left_of_odd hb', kroneckerSym_two_left_of_odd ha',
    kroneckerSym_two_right b', kroneckerSym_two_right a', hsign,
    kroneckerSym_reciprocity_of_odd ha' hb', mul_comm f e]
  ring

/-- When at least one of the nonzero integers `a, b` is positive, the archimedean sign factor in
quadratic reciprocity for the Kronecker symbol is `+1`. -/
theorem kroneckerSym_reciprocity_of_pos {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hpos : 0 < a ∨ 0 < b) :
    kroneckerSym a b =
      (-1 : ℤ) ^ (((a.oddPart - 1) / 2 * ((b.oddPart - 1) / 2)).natAbs) *
        kroneckerSym b a := by
  rw [kroneckerSym_reciprocity ha hb]
  have hn : ¬ (a < 0 ∧ b < 0) := by rcases hpos with h | h <;> omega
  rw [ite_eq_right hn, one_mul]

/-- Sharpness witness (`a = -1`, `b = -1`) showing that the archimedean sign factor
`if a < 0 ∧ b < 0 then -1 else 1` cannot be omitted from `kroneckerSym_reciprocity`. -/
theorem exists_kroneckerSym_ne_unsigned_reciprocity :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧
      kroneckerSym a b ≠
        (-1 : ℤ) ^ (((a.oddPart - 1) / 2 * ((b.oddPart - 1) / 2)).natAbs) *
          kroneckerSym b a := by
  refine ⟨-1, -1, by norm_num, by norm_num, ?_⟩
  simp

/-- Quadratic reciprocity for the Kronecker symbol at two odd natural numbers `a` and `b`. -/
theorem kroneckerSym_reciprocity_odd_nat {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    kroneckerSym a b = (-1 : ℤ) ^ (a / 2 * (b / 2)) * kroneckerSym b a := by
  rw [kroneckerSym_eq_jacobiSym a hb, kroneckerSym_eq_jacobiSym b ha,
    jacobiSym.quadratic_reciprocity ha hb]

/-- Residue-class form of quadratic reciprocity for the Kronecker symbol at odd natural numbers. -/
theorem kroneckerSym_reciprocity_if {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    kroneckerSym a b =
      if a % 4 = 3 ∧ b % 4 = 3 then -kroneckerSym b a else kroneckerSym b a := by
  rw [kroneckerSym_eq_jacobiSym a hb, kroneckerSym_eq_jacobiSym b ha,
    ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ha) (Nat.odd_iff.mp hb)]

/-- For odd natural numbers `a, b` with `a ≡ 1 (mod 4)`, `(a / b) = (b / a)`. -/
theorem kroneckerSym_reciprocity_one_mod_four_left {a b : ℕ} (ha : a % 4 = 1) (hb : Odd b) :
    kroneckerSym a b = kroneckerSym b a := by
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  rw [kroneckerSym_eq_jacobiSym a hb, kroneckerSym_eq_jacobiSym b ha_odd,
    jacobiSym.quadratic_reciprocity_one_mod_four ha hb]

/-- For natural numbers `a ≡ 3 (mod 4)` and `b ≡ 3 (mod 4)`, `(a / b) = -(b / a)`. -/
theorem kroneckerSym_reciprocity_three_mod_four {a b : ℕ} (ha : a % 4 = 3) (hb : b % 4 = 3) :
    kroneckerSym a b = -kroneckerSym b a := by
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
  rw [kroneckerSym_eq_jacobiSym a hb_odd, kroneckerSym_eq_jacobiSym b ha_odd,
    jacobiSym.quadratic_reciprocity_three_mod_four ha hb]

/-! ### Denominator periodicity modulo `4 * a` and supplementary law at `-2` -/

/-- **Denominator periodicity modulo `4 * a` on odd integers.** For any integer `a` and any odd
integer `b₁`, if `b₁ ≡ b₂ (mod 4 * a)` then `(a / b₁) = (a / b₂)`. -/
theorem kroneckerSym_congr_right_of_odd (a : ℤ) {b₁ b₂ : ℤ} (hb₁ : Odd b₁)
    (h : b₁ ≡ b₂ [ZMOD 4 * a]) :
    kroneckerSym a b₁ = kroneckerSym a b₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [mul_zero, Int.modEq_zero_iff] at h
    rw [h]
  have hb₂ : Odd b₂ := by
    have h2 : b₁ ≡ b₂ [ZMOD 2] := h.of_dvd ⟨2 * a, by ring⟩
    rw [Int.odd_iff, ← h2.eq, ← Int.odd_iff]
    exact hb₁
  have hsq (b : ℤ) (hb : Odd b) : kroneckerSym (4 * a) b = kroneckerSym a b := by
    have hcop : (2 : ℤ).gcd b = 1 := by
      rw [Int.gcd_eq_natAbs_gcd_natAbs, show (2 : ℤ).natAbs = 2 from rfl,
        ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_two_left]
      exact Int.natAbs_odd.mpr hb
    rw [show (4 : ℤ) * a = a * 2 ^ 2 by ring, kroneckerSym_mul_sq two_ne_zero hcop]
  have h4a : 4 * a ≡ 0 [ZMOD 4] := Int.modEq_zero_iff_dvd.mpr ⟨a, rfl⟩
  rw [← hsq b₁ hb₁, ← hsq b₂ hb₂]
  exact kroneckerSym_mod_right' (.inl h4a) h

/-- Natural-number denominator periodicity of `kroneckerSym` modulo `4 * a` on odd denominators. -/
theorem kroneckerSym_congr_right_of_odd_nat (a : ℕ) {b₁ b₂ : ℕ} (hb₁ : Odd b₁)
    (h : b₁ ≡ b₂ [MOD 4 * a]) :
    kroneckerSym a b₁ = kroneckerSym a b₂ := by
  have hz : (b₁ : ℤ) ≡ (b₂ : ℤ) [ZMOD 4 * (a : ℤ)] := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr h
  exact kroneckerSym_congr_right_of_odd (a : ℤ) ((Int.odd_natCast b₁).mpr hb₁) hz

/-- For every integer `b`, the Kronecker symbol `(-2 / b)` equals `ZMod.χ₈' b`. -/
@[simp]
theorem kroneckerSym_neg_two_left (b : ℤ) : kroneckerSym (-2) b = ZMod.χ₈' b := by
  by_cases hb : Odd b
  · rw [show (-2 : ℤ) = -1 * 2 by ring, kroneckerSym_mul_left (by norm_num) two_ne_zero,
      kroneckerSym_neg_one_left_of_odd hb, kroneckerSym_two_left_of_odd hb,
      ← ZMod.χ₈'_int_eq_χ₄_mul_χ₈]
  · have h2 : (2 : ℤ) ∣ b := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hb)
    have hgcd : (-2 : ℤ).gcd b ≠ 1 := by
      intro h1
      have hdvd := Int.dvd_gcd (show (2 : ℤ) ∣ -2 from ⟨-1, by ring⟩) h2
      rw [h1] at hdvd
      norm_num at hdvd
    rw [kroneckerSym_eq_zero_iff.mpr hgcd, ZMod.χ₈'_int_eq_if_mod_eight,
      ite_eq_left (Int.emod_eq_zero_of_dvd h2)]

/-- Supplementary law for `(-2 / b)` at any odd integer `b`: it is `1` when `b ≡ 1, 3 (mod 8)` and
`-1` when `b ≡ 5, 7 (mod 8)`. -/
theorem kroneckerSym_neg_two_of_odd {b : ℤ} (hb : Odd b) :
    kroneckerSym (-2) b = if b % 8 = 1 ∨ b % 8 = 3 then 1 else -1 := by
  have hb2 : b % 2 ≠ 0 := by
    obtain ⟨k, rfl⟩ := hb
    omega
  rw [kroneckerSym_neg_two_left, ZMod.χ₈'_int_eq_if_mod_eight, ite_eq_right hb2]

end TauCeti
