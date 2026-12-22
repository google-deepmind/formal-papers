module

public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Data.Nat.Cast.Defs

import Mathlib.Tactic.Ring

/-!
# Constructive Rational Fractions for Bishop Real Analysis

This module defines constructive rational fractions `BishopReal.BishopRat` as integer-natural
pairs `(num, denPred)` representing `num / (denPred + 1)`, avoiding division by zero and
non-constructive choice principles. It develops decidable equivalence (`≈ᵣ`), decidable weak and
strict orders (`≤`, `<`), constructive ring operations (`+`, `-`, `*`), absolute value (`abs`),
dyadic units (`halfPow`, `twoMulHalfPow`), positive and totalized reciprocals (`invOfPos`, `inv`),
natural powers (`pow`), constructive Archimedean bounds (`natCeilAbs`, `exists_halfPow_lt`),
and full equivalence congruence and ordered-ring laws modulo `≈ᵣ`, under standard Lean axioms
(without `Classical.choice`).

## Main declarations

- `BishopReal.BishopRat`, `BishopReal.BishopRat.den`, `BishopReal.BishopRat.Equiv`,
  `BishopReal.BishopRat.instSetoidBishopRat`, `BishopReal.BishopRat.decidableEquiv`:
  fraction representation, positive integer denominator, cross-multiplication equivalence `≈ᵣ`,
  and decidability.
- `BishopReal.BishopRat.ofInt`, `BishopReal.BishopRat.ofNat`, `BishopReal.BishopRat.neg`,
  `BishopReal.BishopRat.add`, `BishopReal.BishopRat.sub`, `BishopReal.BishopRat.mul`,
  `BishopReal.BishopRat.abs`, `BishopReal.BishopRat.pow`, `BishopReal.BishopRat.invOfPos`,
  `BishopReal.BishopRat.inv`: embeddings, total constructive arithmetic, powers, and reciprocals.
- `BishopReal.BishopRat.le`, `BishopReal.BishopRat.lt`, `BishopReal.BishopRat.decidableLE`,
  `BishopReal.BishopRat.decidableLT`, `BishopReal.BishopRat.le_refl`,
  `BishopReal.BishopRat.le_trans`, `BishopReal.BishopRat.le_total`,
  `BishopReal.BishopRat.lt_iff_le_not_le`: decidable order relations and total preorder laws.
- `BishopReal.BishopRat.halfPow`, `BishopReal.BishopRat.twoMulHalfPow`,
  `BishopReal.BishopRat.natCeilAbs`, `BishopReal.BishopRat.exists_halfPow_lt`,
  `BishopReal.BishopRat.exists_twoMulHalfPow_lt`, `BishopReal.BishopRat.exists_nat_mul_halfPow_lt`,
  `BishopReal.BishopRat.midpoint`: dyadic units, Archimedean bounds, and rational midpoints.
- Congruence and algebraic laws modulo `≈ᵣ`: `BishopReal.BishopRat.add_comm_equiv`,
  `BishopReal.BishopRat.add_assoc_equiv`, `BishopReal.BishopRat.add_neg_cancel_equiv`,
  `BishopReal.BishopRat.mul_comm_equiv`, `BishopReal.BishopRat.mul_assoc_equiv`,
  `BishopReal.BishopRat.mul_add_equiv`, `BishopReal.BishopRat.abs_add_le`,
  `BishopReal.BishopRat.invOfPos_mul_equiv`, `BishopReal.BishopRat.add_equiv_congr`,
  `BishopReal.BishopRat.mul_equiv_congr`, `BishopReal.BishopRat.le_equiv_congr`,
  `BishopReal.BishopRat.lt_equiv_congr`.

## References

* Douglas S. Bridges, *Monotone convergence theorems equivalent to Markov's principle*,
  arXiv:2606.08863 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.BishopReal

/-- A constructive rational fraction `num / (denPred + 1)` represented as an integer numerator
`num` and a shifted natural denominator `denPred`, guaranteeing a positive denominator. -/
@[ext]
structure BishopRat where
  /-- The integer numerator of the fraction. -/
  num : Int
  /-- One less than the positive denominator (`den = denPred + 1`). -/
  denPred : Nat
  deriving DecidableEq, Repr

namespace BishopRat

/-! ### Denominator, equivalence, and decidability -/

/-- The positive integer denominator `(denPred : Int) + 1` of a constructive rational fraction. -/
@[expose] def den (q : BishopRat) : Int := (q.denPred : Int) + 1

/-- Definitional expansion of `BishopRat.den`. -/
theorem den_def (q : BishopRat) : q.den = (q.denPred : Int) + 1 := rfl

/-- Denominator of an explicit fraction `⟨n, d⟩`. -/
@[simp] theorem den_mk (n : Int) (d : Nat) : den ⟨n, d⟩ = (d : Int) + 1 := rfl

/-- Every constructive rational fraction has denominator at least `1`. -/
theorem one_le_den (q : BishopRat) : (1 : Int) ≤ q.den := by
  have h : (0 : Int) ≤ (q.denPred : Int) := Int.natCast_nonneg q.denPred
  change (1 : Int) ≤ (q.denPred : Int) + 1
  omega

/-- Every constructive rational fraction has strictly positive denominator. -/
theorem den_pos (q : BishopRat) : (0 : Int) < q.den := by
  have h := one_le_den q; omega

/-- Every constructive rational fraction has nonnegative denominator. -/
theorem den_nonneg (q : BishopRat) : (0 : Int) ≤ q.den := by
  have h := one_le_den q; omega

/-- Every constructive rational fraction has nonzero denominator. -/
theorem den_ne_zero (q : BishopRat) : q.den ≠ 0 := Int.ne_of_gt (den_pos q)

/-- Product of two fraction denominators is strictly positive. -/
theorem mul_den_pos (a b : BishopRat) : (0 : Int) < a.den * b.den :=
  Int.mul_pos (den_pos a) (den_pos b)

/-- Equivalence of constructive fractions: `Equiv a b` holds iff `a.num * b.den = b.num * a.den`. -/
@[expose] def Equiv (a b : BishopRat) : Prop := a.num * b.den = b.num * a.den

/-- Scoped notation `a ≈ᵣ b` for cross-multiplication equivalence on `BishopRat`. -/
scoped[PaperLib.BishopReal] infix:50 " ≈ᵣ " => BishopRat.Equiv

/-- Definitional equality characterizing `BishopRat.Equiv`. -/
theorem equiv_def (a b : BishopRat) : (a ≈ᵣ b) = (a.num * b.den = b.num * a.den) := rfl

/-- Logical characterization of `BishopRat.Equiv` via cross-multiplication. -/
theorem equiv_iff (a b : BishopRat) : a ≈ᵣ b ↔ a.num * b.den = b.num * a.den := Iff.rfl

/-- Reflexivity of `BishopRat.Equiv`. -/
@[refl] theorem equiv_refl (a : BishopRat) : a ≈ᵣ a := rfl

/-- Symmetry of `BishopRat.Equiv`. -/
@[symm] theorem equiv_symm {a b : BishopRat} (h : a ≈ᵣ b) : b ≈ᵣ a := h.symm

/-- Transitivity of `BishopRat.Equiv`. -/
theorem equiv_trans {a b c : BishopRat} (hab : a ≈ᵣ b) (hbc : b ≈ᵣ c) : a ≈ᵣ c := by
  have hab' : a.num * b.den = b.num * a.den := hab
  have hbc' : b.num * c.den = c.num * b.den := hbc
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ring
      _ = (b.num * a.den) * c.den := by rw [hab']
      _ = (b.num * c.den) * a.den := by ring
      _ = (c.num * b.den) * a.den := by rw [hbc']
      _ = (c.num * a.den) * b.den := by ring
  exact Int.eq_of_mul_eq_mul_right (den_ne_zero b) hmul

/-- Alias for reflexivity of `BishopRat.Equiv`. -/
theorem refl (a : BishopRat) : a ≈ᵣ a := equiv_refl a

/-- Alias for symmetry of `BishopRat.Equiv`. -/
theorem symm {a b : BishopRat} (h : a ≈ᵣ b) : b ≈ᵣ a := equiv_symm h

/-- Alias for transitivity of `BishopRat.Equiv`. -/
theorem trans {a b c : BishopRat} (hab : a ≈ᵣ b) (hbc : b ≈ᵣ c) : a ≈ᵣ c :=
  equiv_trans hab hbc

/-- `Setoid` instance on `BishopRat` induced by cross-multiplication equivalence. -/
instance instSetoidBishopRat : Setoid BishopRat where
  r := Equiv
  iseqv := ⟨equiv_refl, @equiv_symm, @equiv_trans⟩

/-- `Trans` instance enabling `calc` chains with `≈ᵣ`. -/
instance : Trans Equiv Equiv Equiv := ⟨@equiv_trans⟩

/-- Structural equality implies cross-multiplication equivalence. -/
theorem equiv_of_eq {a b : BishopRat} (h : a = b) : a ≈ᵣ b := h ▸ equiv_refl a

/-- Decidability of `BishopRat.Equiv`. -/
instance decidableEquiv (a b : BishopRat) : Decidable (a ≈ᵣ b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

/-! ### Embeddings, constants, and casts -/

/-- Canonical embedding of an integer `z : Int` as `z / 1`. -/
@[expose] def ofInt (z : Int) : BishopRat := ⟨z, 0⟩

/-- Canonical embedding of a natural number `n : Nat` as `n / 1`. -/
@[expose] def ofNat (n : Nat) : BishopRat := ⟨(n : Int), 0⟩

/-- Default `BishopRat` element `0`. -/
instance : Inhabited BishopRat := ⟨⟨0, 0⟩⟩

/-- Additive zero `0` in `BishopRat`. -/
instance : Zero BishopRat := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity `1` in `BishopRat`. -/
instance : One BishopRat := ⟨⟨1, 0⟩⟩

/-- Canonical coercion `Nat → BishopRat`. -/
instance : NatCast BishopRat := ⟨ofNat⟩

/-- Canonical coercion `Int → BishopRat`. -/
instance : IntCast BishopRat := ⟨ofInt⟩

/-- Numerator of `0 : BishopRat`. -/
@[simp] theorem num_zero : (0 : BishopRat).num = 0 := rfl
/-- Denominator of `0 : BishopRat`. -/
@[simp] theorem den_zero : (0 : BishopRat).den = 1 := rfl
/-- Numerator of `1 : BishopRat`. -/
@[simp] theorem num_one : (1 : BishopRat).num = 1 := rfl
/-- Denominator of `1 : BishopRat`. -/
@[simp] theorem den_one : (1 : BishopRat).den = 1 := rfl
/-- Numerator of `2 : BishopRat`. -/
@[simp] theorem num_two : (2 : BishopRat).num = 2 := rfl
/-- Denominator of `2 : BishopRat`. -/
@[simp] theorem den_two : (2 : BishopRat).den = 1 := rfl
/-- Numerator of `ofInt z`. -/
@[simp] theorem num_ofInt (z : Int) : (ofInt z).num = z := rfl
/-- Denominator of `ofInt z`. -/
@[simp] theorem den_ofInt (z : Int) : (ofInt z).den = 1 := rfl
/-- Numerator of `ofNat n`. -/
@[simp] theorem num_ofNat (n : Nat) : (ofNat n).num = (n : Int) := rfl
/-- Denominator of `ofNat n`. -/
@[simp] theorem den_ofNat (n : Nat) : (ofNat n).den = 1 := rfl
/-- Numerator of `(n : BishopRat)`. -/
@[simp] theorem num_natCast (n : Nat) : ((n : BishopRat)).num = (n : Int) := rfl
/-- Denominator of `(n : BishopRat)`. -/
@[simp] theorem den_natCast (n : Nat) : ((n : BishopRat)).den = 1 := rfl
/-- Numerator of `(z : BishopRat)`. -/
@[simp] theorem num_intCast (z : Int) : ((z : BishopRat)).num = z := rfl
/-- Denominator of `(z : BishopRat)`. -/
@[simp] theorem den_intCast (z : Int) : ((z : BishopRat)).den = 1 := rfl
/-- `ofNat 0` equals `0`. -/
@[simp] theorem ofNat_zero : ofNat 0 = 0 := rfl
/-- `ofNat 1` equals `1`. -/
@[simp] theorem ofNat_one : ofNat 1 = 1 := rfl
/-- `ofInt 0` equals `0`. -/
@[simp] theorem ofInt_zero : ofInt 0 = 0 := rfl
/-- `ofInt 1` equals `1`. -/
@[simp] theorem ofInt_one : ofInt 1 = 1 := rfl

/-- Coercion from `Nat` agrees definitionally with `ofNat`. -/
theorem natCast_eq_ofNat (n : Nat) : (n : BishopRat) = ofNat n := rfl
/-- Coercion from `Int` agrees definitionally with `ofInt`. -/
theorem intCast_eq_ofInt (z : Int) : (z : BishopRat) = ofInt z := rfl
/-- Natural cast agrees with integer cast. -/
theorem natCast_eq_intCast (n : Nat) : (n : BishopRat) = ((n : Int) : BishopRat) := rfl

/-! ### Arithmetic operations and order definitions -/

/-- Additive negation `-(p / d) = (-p) / d` on `BishopRat`. -/
@[expose] def neg (q : BishopRat) : BishopRat := ⟨-q.num, q.denPred⟩
/-- `Neg` instance on `BishopRat`. -/
instance : Neg BishopRat := ⟨neg⟩

/-- Addition of constructive rational fractions:
`(a.num * b.den + b.num * a.den) / (a.den * b.den)`. -/
@[expose] def add (a b : BishopRat) : BishopRat :=
  ⟨a.num * b.den + b.num * a.den, a.denPred * b.denPred + a.denPred + b.denPred⟩
/-- `Add` instance on `BishopRat`. -/
instance : Add BishopRat := ⟨add⟩

/-- Subtraction `a - b := a + (-b)` on `BishopRat`. -/
@[expose] def sub (a b : BishopRat) : BishopRat := add a (neg b)
/-- `Sub` instance on `BishopRat`. -/
instance : Sub BishopRat := ⟨sub⟩

/-- Multiplication of constructive rational fractions: `(a.num * b.num) / (a.den * b.den)`. -/
@[expose] def mul (a b : BishopRat) : BishopRat :=
  ⟨a.num * b.num, a.denPred * b.denPred + a.denPred + b.denPred⟩
/-- `Mul` instance on `BishopRat`. -/
instance : Mul BishopRat := ⟨mul⟩

/-- Absolute value `|p / d| = |p| / d` on `BishopRat`. -/
@[expose] def abs (q : BishopRat) : BishopRat := ⟨(Int.natAbs q.num : Int), q.denPred⟩

/-- Weak order `a ≤ b` on `BishopRat` defined by `a.num * b.den ≤ b.num * a.den`. -/
@[expose] def le (a b : BishopRat) : Prop := a.num * b.den ≤ b.num * a.den
/-- `LE` instance on `BishopRat`. -/
instance : LE BishopRat := ⟨le⟩

/-- Strict order `a < b` on `BishopRat` defined by `a.num * b.den < b.num * a.den`. -/
@[expose] def lt (a b : BishopRat) : Prop := a.num * b.den < b.num * a.den
/-- `LT` instance on `BishopRat`. -/
instance : LT BishopRat := ⟨lt⟩

/-- Decidability of `≤` on `BishopRat`. -/
instance decidableLE (a b : BishopRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

/-- Decidability of `<` on `BishopRat`. -/
instance decidableLT (a b : BishopRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

/-- Minimum of two constructive rational fractions using decidable `≤`. -/
instance : Min BishopRat := ⟨fun a b => if a ≤ b then a else b⟩

/-- Maximum of two constructive rational fractions using decidable `≤`. -/
instance : Max BishopRat := ⟨fun a b => if a ≤ b then b else a⟩

/-- Numerator of `-q`. -/
@[simp] theorem num_neg (q : BishopRat) : (-q).num = -q.num := rfl
/-- Shifted denominator of `-q`. -/
@[simp] theorem denPred_neg (q : BishopRat) : (-q).denPred = q.denPred := rfl
/-- Denominator of `-q`. -/
@[simp] theorem den_neg (q : BishopRat) : (-q).den = q.den := rfl
/-- Numerator of `a + b`. -/
@[simp] theorem num_add (a b : BishopRat) : (a + b).num = a.num * b.den + b.num * a.den := rfl
/-- Denominator of `a + b`. -/
@[simp] theorem den_add (a b : BishopRat) : (a + b).den = a.den * b.den := by
  change ((a.denPred * b.denPred + a.denPred + b.denPred : Nat) : Int) + 1 =
    ((a.denPred : Int) + 1) * ((b.denPred : Int) + 1)
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul]; ring
/-- `a - b` equals `a + (-b)` definitionally. -/
theorem sub_eq_add_neg (a b : BishopRat) : a - b = a + (-b) := rfl
/-- Numerator of `a - b`. -/
@[simp] theorem num_sub (a b : BishopRat) : (a - b).num = a.num * b.den - b.num * a.den := by
  change a.num * b.den + (-b.num) * a.den = a.num * b.den - b.num * a.den; ring
/-- Denominator of `a - b`. -/
@[simp] theorem den_sub (a b : BishopRat) : (a - b).den = a.den * b.den := den_add a (-b)
/-- Numerator of `a * b`. -/
@[simp] theorem num_mul (a b : BishopRat) : (a * b).num = a.num * b.num := rfl
/-- Denominator of `a * b`. -/
@[simp] theorem den_mul (a b : BishopRat) : (a * b).den = a.den * b.den := den_add a b
/-- Numerator of `q.abs`. -/
@[simp] theorem num_abs (q : BishopRat) : q.abs.num = (Int.natAbs q.num : Int) := rfl
/-- Shifted denominator of `q.abs`. -/
@[simp] theorem denPred_abs (q : BishopRat) : q.abs.denPred = q.denPred := rfl
/-- Denominator of `q.abs`. -/
@[simp] theorem den_abs (q : BishopRat) : q.abs.den = q.den := rfl
/-- Equivalence characterization `a ≈ᵣ 0 ↔ a.num = 0`. -/
theorem equiv_zero_iff (a : BishopRat) : a ≈ᵣ 0 ↔ a.num = 0 := by simp [equiv_iff]
/-- Equivalence characterization `0 ≈ᵣ a ↔ a.num = 0`. -/
theorem zero_equiv_iff (a : BishopRat) : 0 ≈ᵣ a ↔ a.num = 0 := by simp [equiv_iff, eq_comm]

/-! ### Order characterization, preorder, and strict/weak order laws -/

/-- Definitional equality for `≤` on `BishopRat`. -/
theorem le_def (a b : BishopRat) : (a ≤ b) = (a.num * b.den ≤ b.num * a.den) := rfl
/-- Characterization of `a ≤ b` via cross-multiplication. -/
theorem le_iff (a b : BishopRat) : a ≤ b ↔ a.num * b.den ≤ b.num * a.den := Iff.rfl
/-- Definitional equality for `<` on `BishopRat`. -/
theorem lt_def (a b : BishopRat) : (a < b) = (a.num * b.den < b.num * a.den) := rfl
/-- Characterization of `a < b` via cross-multiplication. -/
theorem lt_iff (a b : BishopRat) : a < b ↔ a.num * b.den < b.num * a.den := Iff.rfl
/-- Sign characterization `0 ≤ q ↔ 0 ≤ q.num`. -/
theorem zero_le_iff (q : BishopRat) : (0 : BishopRat) ≤ q ↔ 0 ≤ q.num := by simp [le_iff]
/-- Sign characterization `0 < q ↔ 0 < q.num`. -/
theorem zero_lt_iff (q : BishopRat) : (0 : BishopRat) < q ↔ 0 < q.num := by simp [lt_iff]
/-- Sign characterization `q ≤ 0 ↔ q.num ≤ 0`. -/
theorem le_zero_iff (q : BishopRat) : q ≤ (0 : BishopRat) ↔ q.num ≤ 0 := by simp [le_iff]
/-- Sign characterization `q < 0 ↔ q.num < 0`. -/
theorem lt_zero_iff (q : BishopRat) : q < (0 : BishopRat) ↔ q.num < 0 := by simp [lt_iff]
/-- Reflexivity of `≤` on `BishopRat`. -/
theorem le_refl (a : BishopRat) : a ≤ a := Int.le_refl (a.num * a.den)

/-- Transitivity of `≤` on `BishopRat`. -/
theorem le_trans {a b c : BishopRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have h1 := Int.mul_le_mul_of_nonneg_right hab (den_nonneg c)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (den_nonneg a)
  exact Int.le_of_mul_le_mul_right (by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ring
      _ ≤ (b.num * a.den) * c.den := h1
      _ = (b.num * c.den) * a.den := by ring
      _ ≤ (c.num * b.den) * a.den := h2
      _ = (c.num * a.den) * b.den := by ring) (den_pos b)

/-- Antisymmetry of `≤` modulo `≈ᵣ`. -/
theorem le_antisymm {a b : BishopRat} (hab : a ≤ b) (hba : b ≤ a) : a ≈ᵣ b :=
  Int.le_antisymm hab hba
/-- Decidable totality of `≤` on `BishopRat`. -/
theorem le_total (a b : BishopRat) : a ≤ b ∨ b ≤ a :=
  Int.le_total (a.num * b.den) (b.num * a.den)
/-- `Trans` instance for `≤` on `BishopRat`. -/
instance : Trans (· ≤ · : BishopRat → BishopRat → Prop)
    (· ≤ · : BishopRat → BishopRat → Prop) (· ≤ · : BishopRat → BishopRat → Prop) :=
  ⟨@le_trans⟩
/-- Equivalence implies weak inequality. -/
theorem le_of_equiv {a b : BishopRat} (h : a ≈ᵣ b) : a ≤ b := Int.le_of_eq h
/-- `a ≈ᵣ b` iff both `a ≤ b` and `b ≤ a`. -/
theorem equiv_iff_le_and_le (a b : BishopRat) : a ≈ᵣ b ↔ a ≤ b ∧ b ≤ a :=
  ⟨fun h => ⟨le_of_equiv h, le_of_equiv (equiv_symm h)⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
/-- Irreflexivity of `<` on `BishopRat`. -/
theorem lt_irrefl (a : BishopRat) : ¬ a < a := Int.lt_irrefl (a.num * a.den)
/-- Asymmetry of `<` on `BishopRat`. -/
theorem lt_asymm {a b : BishopRat} (h : a < b) : ¬ b < a := Int.lt_asymm h
/-- Weak inequality from strict inequality. -/
theorem le_of_lt {a b : BishopRat} (h : a < b) : a ≤ b := Int.le_of_lt h
/-- Negation of `a ≤ b` is equivalent to `b < a`. -/
theorem not_le {a b : BishopRat} : ¬ a ≤ b ↔ b < a := Int.not_le
/-- Negation of `a < b` is equivalent to `b ≤ a`. -/
theorem not_lt {a b : BishopRat} : ¬ a < b ↔ b ≤ a := Int.not_lt
/-- Characterization of `<` in terms of `≤`. -/
theorem lt_iff_le_not_le (a b : BishopRat) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := Int.lt_iff_le_and_not_ge
/-- Characterization of `≤` as negated strict inequality. -/
theorem le_iff_not_lt (a b : BishopRat) : a ≤ b ↔ ¬ b < a := not_lt.symm

/-- Transitivity of `<` on `BishopRat`. -/
theorem lt_trans {a b c : BishopRat} (hab : a < b) (hbc : b < c) : a < c := by
  have h1 := Int.mul_lt_mul_of_pos_right hab (den_pos c)
  have h2 := Int.mul_lt_mul_of_pos_right hbc (den_pos a)
  exact Int.lt_of_mul_lt_mul_right (by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ring
      _ < (b.num * a.den) * c.den := h1
      _ = (b.num * c.den) * a.den := by ring
      _ < (c.num * b.den) * a.den := h2
      _ = (c.num * a.den) * b.den := by ring) (den_nonneg b)

/-- Mixed transitivity `a < b → b ≤ c → a < c`. -/
theorem lt_of_lt_of_le {a b c : BishopRat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have h1 := Int.mul_lt_mul_of_pos_right hab (den_pos c)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (den_nonneg a)
  exact Int.lt_of_mul_lt_mul_right (by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ring
      _ < (b.num * a.den) * c.den := h1
      _ = (b.num * c.den) * a.den := by ring
      _ ≤ (c.num * b.den) * a.den := h2
      _ = (c.num * a.den) * b.den := by ring) (den_nonneg b)

/-- Mixed transitivity `a ≤ b → b < c → a < c`. -/
theorem lt_of_le_of_lt {a b c : BishopRat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h1 := Int.mul_le_mul_of_nonneg_right hab (den_nonneg c)
  have h2 := Int.mul_lt_mul_of_pos_right hbc (den_pos a)
  exact Int.lt_of_mul_lt_mul_right (by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ring
      _ ≤ (b.num * a.den) * c.den := h1
      _ = (b.num * c.den) * a.den := by ring
      _ < (c.num * b.den) * a.den := h2
      _ = (c.num * a.den) * b.den := by ring) (den_nonneg b)

/-- `Trans` instance for `<` on `BishopRat`. -/
instance : Trans (· < · : BishopRat → BishopRat → Prop)
    (· < · : BishopRat → BishopRat → Prop) (· < · : BishopRat → BishopRat → Prop) :=
  ⟨@lt_trans⟩
/-- `Trans` instance for `<` followed by `≤`. -/
instance : Trans (· < · : BishopRat → BishopRat → Prop)
    (· ≤ · : BishopRat → BishopRat → Prop) (· < · : BishopRat → BishopRat → Prop) :=
  ⟨@lt_of_lt_of_le⟩
/-- `Trans` instance for `≤` followed by `<`. -/
instance : Trans (· ≤ · : BishopRat → BishopRat → Prop)
    (· < · : BishopRat → BishopRat → Prop) (· < · : BishopRat → BishopRat → Prop) :=
  ⟨@lt_of_le_of_lt⟩

/-- Characterization of `<` as `≤` together with non-equivalence. -/
theorem lt_iff_le_and_not_equiv (a b : BishopRat) : a < b ↔ a ≤ b ∧ ¬ a ≈ᵣ b :=
  ⟨fun h => ⟨le_of_lt h, fun he => lt_irrefl a (lt_of_lt_of_le h (le_of_equiv (equiv_symm he)))⟩,
   fun ⟨hle, hne⟩ => Int.lt_iff_le_and_not_ge.mpr ⟨hle, fun hge => hne (Int.le_antisymm hle hge)⟩⟩

/-- Constructive trichotomy on `BishopRat`: `a < b ∨ a ≈ᵣ b ∨ b < a`. -/
theorem lt_trichotomy (a b : BishopRat) : a < b ∨ a ≈ᵣ b ∨ b < a := by
  rcases Int.lt_trichotomy (a.num * b.den) (b.num * a.den) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### Equivalence congruence for order and operations -/

/-- Left equivalence congruence for `≤`. -/
theorem le_equiv_congr_left {a a' b : BishopRat} (haa' : a ≈ᵣ a') (h : a ≤ b) : a' ≤ b :=
  le_trans (le_of_equiv (equiv_symm haa')) h
/-- Right equivalence congruence for `≤`. -/
theorem le_equiv_congr_right {a b b' : BishopRat} (hbb' : b ≈ᵣ b') (h : a ≤ b) : a ≤ b' :=
  le_trans h (le_of_equiv hbb')
/-- Bilateral equivalence congruence for `≤`. -/
theorem le_equiv_congr {a a' b b' : BishopRat} (ha : a ≈ᵣ a') (hb : b ≈ᵣ b') :
    a ≤ b ↔ a' ≤ b' :=
  ⟨fun h => le_equiv_congr_right hb (le_equiv_congr_left ha h),
   fun h => le_equiv_congr_right (equiv_symm hb) (le_equiv_congr_left (equiv_symm ha) h)⟩
/-- Left equivalence congruence for `<`. -/
theorem lt_equiv_congr_left {a a' b : BishopRat} (haa' : a ≈ᵣ a') (h : a < b) : a' < b :=
  lt_of_le_of_lt (le_of_equiv (equiv_symm haa')) h
/-- Right equivalence congruence for `<`. -/
theorem lt_equiv_congr_right {a b b' : BishopRat} (hbb' : b ≈ᵣ b') (h : a < b) : a < b' :=
  lt_of_lt_of_le h (le_of_equiv hbb')
/-- Bilateral equivalence congruence for `<`. -/
theorem lt_equiv_congr {a a' b b' : BishopRat} (ha : a ≈ᵣ a') (hb : b ≈ᵣ b') :
    a < b ↔ a' < b' :=
  ⟨fun h => lt_equiv_congr_right hb (lt_equiv_congr_left ha h),
   fun h => lt_equiv_congr_right (equiv_symm hb) (lt_equiv_congr_left (equiv_symm ha) h)⟩

/-- `Trans` instance for `≈ᵣ` followed by `≤`. -/
instance : Trans Equiv (· ≤ · : BishopRat → BishopRat → Prop)
    (· ≤ · : BishopRat → BishopRat → Prop) :=
  ⟨fun hab hbc => le_equiv_congr_left (equiv_symm hab) hbc⟩
/-- `Trans` instance for `≤` followed by `≈ᵣ`. -/
instance : Trans (· ≤ · : BishopRat → BishopRat → Prop) Equiv
    (· ≤ · : BishopRat → BishopRat → Prop) :=
  ⟨fun hab hbc => le_equiv_congr_right hbc hab⟩
/-- `Trans` instance for `≈ᵣ` followed by `<`. -/
instance : Trans Equiv (· < · : BishopRat → BishopRat → Prop)
    (· < · : BishopRat → BishopRat → Prop) :=
  ⟨fun hab hbc => lt_equiv_congr_left (equiv_symm hab) hbc⟩
/-- `Trans` instance for `<` followed by `≈ᵣ`. -/
instance : Trans (· < · : BishopRat → BishopRat → Prop) Equiv
    (· < · : BishopRat → BishopRat → Prop) :=
  ⟨fun hab hbc => lt_equiv_congr_right hbc hab⟩

/-- Equivalence congruence for negation. -/
theorem neg_equiv_congr {a b : BishopRat} (h : a ≈ᵣ b) : -a ≈ᵣ -b := by
  rw [equiv_iff, num_neg, den_neg, num_neg, den_neg]
  have h' : a.num * b.den = b.num * a.den := h
  calc (-a.num) * b.den = -(a.num * b.den) := by ring
    _ = -(b.num * a.den) := by rw [h']
    _ = (-b.num) * a.den := by ring

/-- Bilateral equivalence congruence for addition. -/
theorem add_equiv_congr {a a' b b' : BishopRat} (ha : a ≈ᵣ a') (hb : b ≈ᵣ b') :
    a + b ≈ᵣ a' + b' := by
  rw [equiv_iff, num_add, den_add, num_add, den_add]
  have ha' : a.num * a'.den = a'.num * a.den := ha
  have hb' : b.num * b'.den = b'.num * b.den := hb
  calc (a.num * b.den + b.num * a.den) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.den * b'.den) + (b.num * b'.den) * (a.den * a'.den) := by ring
    _ = (a'.num * a.den) * (b.den * b'.den) + (b'.num * b.den) * (a.den * a'.den) := by
          rw [ha', hb']
    _ = (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den) := by ring

/-- Left equivalence congruence for addition. -/
theorem add_equiv_congr_left {a a' b : BishopRat} (ha : a ≈ᵣ a') : a + b ≈ᵣ a' + b :=
  add_equiv_congr ha (equiv_refl b)
/-- Right equivalence congruence for addition. -/
theorem add_equiv_congr_right {a b b' : BishopRat} (hb : b ≈ᵣ b') : a + b ≈ᵣ a + b' :=
  add_equiv_congr (equiv_refl a) hb
/-- Bilateral equivalence congruence for subtraction. -/
theorem sub_equiv_congr {a a' b b' : BishopRat} (ha : a ≈ᵣ a') (hb : b ≈ᵣ b') :
    a - b ≈ᵣ a' - b' := add_equiv_congr ha (neg_equiv_congr hb)
/-- Left equivalence congruence for subtraction. -/
theorem sub_equiv_congr_left {a a' b : BishopRat} (ha : a ≈ᵣ a') : a - b ≈ᵣ a' - b :=
  sub_equiv_congr ha (equiv_refl b)
/-- Right equivalence congruence for subtraction. -/
theorem sub_equiv_congr_right {a b b' : BishopRat} (hb : b ≈ᵣ b') : a - b ≈ᵣ a - b' :=
  sub_equiv_congr (equiv_refl a) hb

/-- Bilateral equivalence congruence for multiplication. -/
theorem mul_equiv_congr {a a' b b' : BishopRat} (ha : a ≈ᵣ a') (hb : b ≈ᵣ b') :
    a * b ≈ᵣ a' * b' := by
  rw [equiv_iff, num_mul, den_mul, num_mul, den_mul]
  have ha' : a.num * a'.den = a'.num * a.den := ha
  have hb' : b.num * b'.den = b'.num * b.den := hb
  calc (a.num * b.num) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.num * b'.den) := by ring
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha', hb']
    _ = (a'.num * b'.num) * (a.den * b.den) := by ring

/-- Left equivalence congruence for multiplication. -/
theorem mul_equiv_congr_left {a a' b : BishopRat} (ha : a ≈ᵣ a') : a * b ≈ᵣ a' * b :=
  mul_equiv_congr ha (equiv_refl b)
/-- Right equivalence congruence for multiplication. -/
theorem mul_equiv_congr_right {a b b' : BishopRat} (hb : b ≈ᵣ b') : a * b ≈ᵣ a * b' :=
  mul_equiv_congr (equiv_refl a) hb

/-- Equivalence congruence for absolute value. -/
theorem abs_equiv_congr {a b : BishopRat} (h : a ≈ᵣ b) : a.abs ≈ᵣ b.abs := by
  rw [equiv_iff, num_abs, den_abs, num_abs, den_abs]
  have h' : a.num * b.den = b.num * a.den := h
  have h1 : (Int.natAbs a.num : Int) * b.den = (Int.natAbs (a.num * b.den) : Int) := by
    rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_of_nonneg (den_nonneg b)]
  have h2 : (Int.natAbs b.num : Int) * a.den = (Int.natAbs (b.num * a.den) : Int) := by
    rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_of_nonneg (den_nonneg a)]
  rw [h1, h2, h']

/-! ### Ring and ordered-ring algebra modulo `≈ᵣ` -/

/-- Structural commutativity of addition on `BishopRat`. -/
theorem add_comm (a b : BishopRat) : a + b = b + a := by
  ext
  · simp [Int.add_comm]
  · change a.denPred * b.denPred + a.denPred + b.denPred =
      b.denPred * a.denPred + b.denPred + a.denPred; ring

/-- Commutativity of addition modulo `≈ᵣ`. -/
theorem add_comm_equiv (a b : BishopRat) : a + b ≈ᵣ b + a := equiv_of_eq (add_comm a b)

/-- Structural associativity of addition on `BishopRat`. -/
theorem add_assoc (a b c : BishopRat) : (a + b) + c = a + (b + c) := by
  ext
  · simp [num_add, den_add]; ring
  · change (a.denPred * b.denPred + a.denPred + b.denPred) * c.denPred +
        (a.denPred * b.denPred + a.denPred + b.denPred) + c.denPred =
      a.denPred * (b.denPred * c.denPred + b.denPred + c.denPred) +
        a.denPred + (b.denPred * c.denPred + b.denPred + c.denPred); ring

/-- Associativity of addition modulo `≈ᵣ`. -/
theorem add_assoc_equiv (a b c : BishopRat) : (a + b) + c ≈ᵣ a + (b + c) :=
  equiv_of_eq (add_assoc a b c)

/-- Structural left additive identity `0 + a = a`. -/
theorem zero_add (a : BishopRat) : 0 + a = a := by
  ext <;> [simp; (change 0 * a.denPred + 0 + a.denPred = a.denPred; ring)]
/-- Left additive identity `0 + a ≈ᵣ a`. -/
theorem zero_add_equiv (a : BishopRat) : 0 + a ≈ᵣ a := equiv_of_eq (zero_add a)
/-- Structural right additive identity `a + 0 = a`. -/
theorem add_zero (a : BishopRat) : a + 0 = a := by rw [add_comm, zero_add]
/-- Right additive identity `a + 0 ≈ᵣ a`. -/
theorem add_zero_equiv (a : BishopRat) : a + 0 ≈ᵣ a := equiv_of_eq (add_zero a)

/-- Right additive inverse `a + (-a) ≈ᵣ 0`. -/
theorem add_neg_cancel_equiv (a : BishopRat) : a + (-a) ≈ᵣ 0 := by
  rw [equiv_iff, num_add, den_add, num_neg, den_neg, num_zero, den_zero]; ring
/-- Left additive inverse `-a + a ≈ᵣ 0`. -/
theorem neg_add_cancel_equiv (a : BishopRat) : -a + a ≈ᵣ 0 :=
  equiv_trans (add_comm_equiv (-a) a) (add_neg_cancel_equiv a)
/-- Self-subtraction `a - a ≈ᵣ 0`. -/
theorem sub_self_equiv (a : BishopRat) : a - a ≈ᵣ 0 := add_neg_cancel_equiv a
/-- Double negation `-(-a) = a`. -/
@[simp] theorem neg_neg (a : BishopRat) : -(-a) = a := by ext <;> simp
/-- Negation of `0` is `0`. -/
@[simp] theorem neg_zero : -(0 : BishopRat) = 0 := by ext <;> simp
/-- Negation distributes over addition. -/
theorem neg_add (a b : BishopRat) : -(a + b) = -a + -b := by
  ext <;> [ (simp [num_add, den_neg]; ring); rfl ]
/-- Negation swaps subtraction arguments: `-(a - b) = b - a`. -/
theorem neg_sub (a b : BishopRat) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]
/-- `a - 0 = a`. -/
theorem sub_zero (a : BishopRat) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
/-- `0 - a = -a`. -/
theorem zero_sub (a : BishopRat) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]

/-- Structural commutativity of multiplication on `BishopRat`. -/
theorem mul_comm (a b : BishopRat) : a * b = b * a := by
  ext
  · simp [Int.mul_comm]
  · change a.denPred * b.denPred + a.denPred + b.denPred =
      b.denPred * a.denPred + b.denPred + a.denPred; ring

/-- Commutativity of multiplication modulo `≈ᵣ`. -/
theorem mul_comm_equiv (a b : BishopRat) : a * b ≈ᵣ b * a := equiv_of_eq (mul_comm a b)

/-- Structural associativity of multiplication on `BishopRat`. -/
theorem mul_assoc (a b c : BishopRat) : (a * b) * c = a * (b * c) := by
  ext
  · simp [Int.mul_assoc]
  · change (a.denPred * b.denPred + a.denPred + b.denPred) * c.denPred +
        (a.denPred * b.denPred + a.denPred + b.denPred) + c.denPred =
      a.denPred * (b.denPred * c.denPred + b.denPred + c.denPred) +
        a.denPred + (b.denPred * c.denPred + b.denPred + c.denPred); ring

/-- Associativity of multiplication modulo `≈ᵣ`. -/
theorem mul_assoc_equiv (a b c : BishopRat) : (a * b) * c ≈ᵣ a * (b * c) :=
  equiv_of_eq (mul_assoc a b c)

/-- Structural left multiplicative identity `1 * a = a`. -/
theorem one_mul (a : BishopRat) : 1 * a = a := by
  ext <;> [simp; (change 0 * a.denPred + 0 + a.denPred = a.denPred; ring)]
/-- Left multiplicative identity `1 * a ≈ᵣ a`. -/
theorem one_mul_equiv (a : BishopRat) : 1 * a ≈ᵣ a := equiv_of_eq (one_mul a)
/-- Structural right multiplicative identity `a * 1 = a`. -/
theorem mul_one (a : BishopRat) : a * 1 = a := by rw [mul_comm, one_mul]
/-- Right multiplicative identity `a * 1 ≈ᵣ a`. -/
theorem mul_one_equiv (a : BishopRat) : a * 1 ≈ᵣ a := equiv_of_eq (mul_one a)
/-- Left multiplication by zero `0 * a ≈ᵣ 0`. -/
theorem zero_mul_equiv (a : BishopRat) : 0 * a ≈ᵣ 0 := by rw [equiv_iff]; simp
/-- Right multiplication by zero `a * 0 ≈ᵣ 0`. -/
theorem mul_zero_equiv (a : BishopRat) : a * 0 ≈ᵣ 0 := by rw [equiv_iff]; simp

/-- Left distributivity of multiplication over addition modulo `≈ᵣ`. -/
theorem mul_add_equiv (a b c : BishopRat) : a * (b + c) ≈ᵣ a * b + a * c := by
  rw [equiv_iff, num_mul, den_mul, num_add, den_add, num_add, den_add, num_mul, den_mul,
    num_mul, den_mul]; ring
/-- Right distributivity of multiplication over addition modulo `≈ᵣ`. -/
theorem add_mul_equiv (a b c : BishopRat) : (a + b) * c ≈ᵣ a * c + b * c :=
  equiv_trans (mul_comm_equiv (a + b) c) (equiv_trans (mul_add_equiv c a b)
    (add_equiv_congr (mul_comm_equiv c a) (mul_comm_equiv c b)))
/-- Negation pulls out of the left factor: `(-a) * b = -(a * b)`. -/
theorem neg_mul (a b : BishopRat) : (-a) * b = -(a * b) := by ext <;> [simp; rfl]
/-- Negation pulls out of the right factor: `a * (-b) = -(a * b)`. -/
theorem mul_neg (a b : BishopRat) : a * (-b) = -(a * b) := by ext <;> [simp; rfl]
/-- Product of two negations: `(-a) * (-b) = a * b`. -/
theorem neg_mul_neg (a b : BishopRat) : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
/-- Left distributivity of multiplication over subtraction modulo `≈ᵣ`. -/
theorem mul_sub_equiv (a b c : BishopRat) : a * (b - c) ≈ᵣ a * b - a * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact equiv_trans (mul_add_equiv a b (-c)) (add_equiv_congr_right (equiv_of_eq (mul_neg a c)))
/-- Right distributivity of multiplication over subtraction modulo `≈ᵣ`. -/
theorem sub_mul_equiv (a b c : BishopRat) : (a - b) * c ≈ᵣ a * c - b * c :=
  equiv_trans (mul_comm_equiv (a - b) c) (equiv_trans (mul_sub_equiv c a b)
    (sub_equiv_congr (mul_comm_equiv c a) (mul_comm_equiv c b)))

/-! ### Order compatibility with arithmetic and absolute value -/

/-- Addition preserves `≤` on both sides. -/
theorem add_le_add {a b c d : BishopRat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  rw [le_iff, num_add, den_add, num_add, den_add]
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg (den_nonneg c) (den_nonneg d))
  have h2 := Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg (den_nonneg a) (den_nonneg b))
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by ring
    _ ≤ (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) :=
          Int.add_le_add h1 h2
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) := by ring

/-- Addition preserves `≤` on the left. -/
theorem add_le_add_left {b c : BishopRat} (h : b ≤ c) (a : BishopRat) : a + b ≤ a + c :=
  add_le_add (le_refl a) h
/-- Addition preserves `≤` on the right. -/
theorem add_le_add_right {a b : BishopRat} (h : a ≤ b) (c : BishopRat) : a + c ≤ b + c :=
  add_le_add h (le_refl c)

/-- Addition preserves `<` on both sides. -/
theorem add_lt_add {a b c d : BishopRat} (hab : a < b) (hcd : c < d) : a + c < b + d := by
  rw [lt_iff, num_add, den_add, num_add, den_add]
  have h1 := Int.mul_lt_mul_of_pos_right hab (mul_den_pos c d)
  have h2 := Int.mul_lt_mul_of_pos_right hcd (mul_den_pos a b)
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by ring
    _ < (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) :=
          Int.add_lt_add h1 h2
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) := by ring

/-- Addition preserves `<` on the left. -/
theorem add_lt_add_left {b c : BishopRat} (h : b < c) (a : BishopRat) : a + b < a + c := by
  rw [lt_iff, num_add, den_add, num_add, den_add]
  have h1 := Int.mul_lt_mul_of_pos_right h (mul_den_pos a a)
  calc (a.num * b.den + b.num * a.den) * (a.den * c.den)
      = a.num * a.den * (b.den * c.den) + (b.num * c.den) * (a.den * a.den) := by ring
    _ < a.num * a.den * (b.den * c.den) + (c.num * b.den) * (a.den * a.den) :=
          Int.add_lt_add_left h1 _
    _ = (a.num * c.den + c.num * a.den) * (a.den * b.den) := by ring

/-- Addition preserves `<` on the right. -/
theorem add_lt_add_right {a b : BishopRat} (h : a < b) (c : BishopRat) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c
/-- Mixed strict-weak addition monotonicity `a < b → c ≤ d → a + c < b + d`. -/
theorem add_lt_add_of_lt_of_le {a b c d : BishopRat} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d := lt_of_lt_of_le (add_lt_add_right hab c) (add_le_add_left hcd b)
/-- Mixed weak-strict addition monotonicity `a ≤ b → c < d → a + c < b + d`. -/
theorem add_lt_add_of_le_of_lt {a b c d : BishopRat} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d := lt_of_le_of_lt (add_le_add_right hab c) (add_lt_add_left hcd b)

/-- Negation reverses weak inequality: `a ≤ b → -b ≤ -a`. -/
theorem neg_le_neg {a b : BishopRat} (h : a ≤ b) : -b ≤ -a := by
  rw [le_iff, num_neg, den_neg, num_neg, den_neg, Int.neg_mul, Int.neg_mul, Int.neg_le_neg_iff]
  exact h
/-- Negation reverses weak inequality iff: `-b ≤ -a ↔ a ≤ b`. -/
theorem neg_le_neg_iff (a b : BishopRat) : -b ≤ -a ↔ a ≤ b :=
  ⟨fun h => by simpa only [neg_neg] using neg_le_neg h, neg_le_neg⟩
/-- Negation reverses strict inequality: `a < b → -b < -a`. -/
theorem neg_lt_neg {a b : BishopRat} (h : a < b) : -b < -a := by
  rw [lt_iff, num_neg, den_neg, num_neg, den_neg, Int.neg_mul, Int.neg_mul, Int.neg_lt_neg_iff]
  exact h
/-- Negation reverses strict inequality iff: `-b < -a ↔ a < b`. -/
theorem neg_lt_neg_iff (a b : BishopRat) : -b < -a ↔ a < b :=
  ⟨fun h => by simpa only [neg_neg] using neg_lt_neg h, neg_lt_neg⟩
/-- Negation of nonpositive is nonnegative. -/
theorem neg_nonneg {a : BishopRat} : 0 ≤ -a ↔ a ≤ 0 := by
  simpa only [neg_zero] using neg_le_neg_iff a 0
/-- Negation of negative is positive. -/
theorem neg_pos {a : BishopRat} : 0 < -a ↔ a < 0 := by
  simpa only [neg_zero] using neg_lt_neg_iff a 0

/-- Subtraction monotonicity `a ≤ b → d ≤ c → a - c ≤ b - d`. -/
theorem sub_le_sub {a b c d : BishopRat} (hab : a ≤ b) (hcd : d ≤ c) : a - c ≤ b - d :=
  add_le_add hab (neg_le_neg hcd)
/-- Subtraction strict monotonicity `a < b → d < c → a - c < b - d`. -/
theorem sub_lt_sub {a b c d : BishopRat} (hab : a < b) (hcd : d < c) : a - c < b - d :=
  add_lt_add hab (neg_lt_neg hcd)
/-- `0 ≤ b - a` iff `a ≤ b`. -/
theorem sub_nonneg {a b : BishopRat} : 0 ≤ b - a ↔ a ≤ b := by
  rw [zero_le_iff, num_sub, le_iff]; exact Int.sub_nonneg
/-- `0 < b - a` iff `a < b`. -/
theorem sub_pos {a b : BishopRat} : 0 < b - a ↔ a < b := by
  rw [zero_lt_iff, num_sub, lt_iff]; exact Int.sub_pos

/-- Cancellation of addition in `≤`: `a + c ≤ b + c ↔ a ≤ b`. -/
theorem add_le_add_iff_right (a b c : BishopRat) : a + c ≤ b + c ↔ a ≤ b := by
  constructor
  · intro h
    have hsub : (a + c) - c ≤ (b + c) - c := sub_le_sub h (le_refl c)
    have ha : a ≈ᵣ (a + c) - c :=
      equiv_trans (equiv_symm (add_zero_equiv a))
        (equiv_trans (add_equiv_congr_right (equiv_symm (add_neg_cancel_equiv c)))
          (equiv_symm (add_assoc_equiv a c (-c))))
    have hb : (b + c) - c ≈ᵣ b :=
      equiv_trans (add_assoc_equiv b c (-c))
        (equiv_trans (add_equiv_congr_right (add_neg_cancel_equiv c)) (add_zero_equiv b))
    exact le_equiv_congr_right hb (le_equiv_congr_left (equiv_symm ha) hsub)
  · exact fun h => add_le_add_right h c

/-- Cancellation of addition in `<`: `a + c < b + c ↔ a < b`. -/
theorem add_lt_add_iff_right (a b c : BishopRat) : a + c < b + c ↔ a < b :=
  ⟨fun h => not_le.mp fun hba => not_lt.mpr (add_le_add_right hba c) h,
   fun h => add_lt_add_right h c⟩

/-- `a - b ≤ c ↔ a ≤ c + b`. -/
theorem sub_le_iff_le_add (a b c : BishopRat) : a - b ≤ c ↔ a ≤ c + b := by
  rw [le_iff, num_sub, den_sub, le_iff, num_add, den_add, ← Int.sub_nonneg]
  rw [show c.num * (a.den * b.den) - (a.num * b.den - b.num * a.den) * c.den =
      (c.num * b.den + b.num * c.den) * a.den - a.num * (c.den * b.den) by ring]
  exact Int.sub_nonneg

/-- `a ≤ b - c ↔ a + c ≤ b`. -/
theorem le_sub_iff_add_le (a b c : BishopRat) : a ≤ b - c ↔ a + c ≤ b := by
  rw [le_iff, num_sub, den_sub, le_iff, num_add, den_add, ← Int.sub_nonneg]
  rw [show (b.num * c.den - c.num * b.den) * a.den - a.num * (b.den * c.den) =
      b.num * (a.den * c.den) - (a.num * c.den + c.num * a.den) * b.den by ring]
  exact Int.sub_nonneg

/-- `a - b < c ↔ a < c + b`. -/
theorem sub_lt_iff_lt_add (a b c : BishopRat) : a - b < c ↔ a < c + b := by
  rw [← not_le, ← not_le]; exact not_congr (le_sub_iff_add_le c a b)
/-- `a < b - c ↔ a + c < b`. -/
theorem lt_sub_iff_add_lt (a b c : BishopRat) : a < b - c ↔ a + c < b := by
  rw [← not_le, ← not_le]; exact not_congr (sub_le_iff_le_add b c a)

/-- Nonnegativity of product of two nonnegative fractions. -/
theorem mul_nonneg {a b : BishopRat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rw [zero_le_iff] at ha hb ⊢; exact Int.mul_nonneg ha hb
/-- Positivity of product of two positive fractions. -/
theorem mul_pos {a b : BishopRat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [zero_lt_iff] at ha hb ⊢; exact Int.mul_pos ha hb

/-- Left multiplication by a nonnegative fraction preserves `≤`. -/
theorem mul_le_mul_of_nonneg_left {a b c : BishopRat} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have hc' : 0 ≤ c.num := (zero_le_iff c).mp hc
  rw [le_iff, num_mul, den_mul, num_mul, den_mul]
  have h1 := Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc' (den_nonneg c))
  calc (c.num * a.num) * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by ring
    _ ≤ (c.num * c.den) * (b.num * a.den) := h1
    _ = (c.num * b.num) * (c.den * a.den) := by ring

/-- Right multiplication by a nonnegative fraction preserves `≤`. -/
theorem mul_le_mul_of_nonneg_right {a b c : BishopRat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc
/-- Bilateral multiplication monotonicity for nonnegative fractions. -/
theorem mul_le_mul {a b c d : BishopRat} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

/-- Left multiplication by a positive fraction preserves `<`. -/
theorem mul_lt_mul_of_pos_left {a b c : BishopRat} (hab : a < b) (hc : 0 < c) :
    c * a < c * b := by
  have hc' : 0 < c.num := (zero_lt_iff c).mp hc
  rw [lt_iff, num_mul, den_mul, num_mul, den_mul]
  have h1 := Int.mul_lt_mul_of_pos_left hab (Int.mul_pos hc' (den_pos c))
  calc (c.num * a.num) * (c.den * b.den) = (c.num * c.den) * (a.num * b.den) := by ring
    _ < (c.num * c.den) * (b.num * a.den) := h1
    _ = (c.num * b.num) * (c.den * a.den) := by ring

/-- Right multiplication by a positive fraction preserves `<`. -/
theorem mul_lt_mul_of_pos_right {a b c : BishopRat} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left hab hc

/-! ### Absolute value laws -/

/-- Absolute value is always nonnegative. -/
theorem abs_nonneg (q : BishopRat) : 0 ≤ q.abs := by
  rw [zero_le_iff, num_abs]; exact Int.natCast_nonneg _
/-- Absolute value of a nonnegative fraction equals itself. -/
theorem abs_of_nonneg {q : BishopRat} (hq : 0 ≤ q) : q.abs = q := by
  ext <;> [exact Int.natAbs_of_nonneg ((zero_le_iff q).mp hq); rfl]
/-- Absolute value of a nonpositive fraction equals its negation. -/
theorem abs_of_nonpos {q : BishopRat} (hq : q ≤ 0) : q.abs = -q := by
  ext <;> [exact Int.ofNat_natAbs_of_nonpos ((le_zero_iff q).mp hq); rfl]
/-- Absolute value is invariant under negation. -/
@[simp] theorem abs_neg (q : BishopRat) : (-q).abs = q.abs := by
  ext <;> [simp [Int.natAbs_neg]; rfl]
/-- Absolute value of `0` is `0`. -/
@[simp] theorem abs_zero : (0 : BishopRat).abs = 0 := rfl
/-- Absolute value of `1` is `1`. -/
@[simp] theorem abs_one : (1 : BishopRat).abs = 1 := rfl
/-- Every fraction is at most its absolute value. -/
theorem le_abs_self (q : BishopRat) : q ≤ q.abs := by
  rw [le_iff, num_abs, den_abs]; exact Int.mul_le_mul_of_nonneg_right Int.le_natAbs (den_nonneg q)
/-- Every negated fraction is at most its absolute value. -/
theorem neg_le_abs_self (q : BishopRat) : -q ≤ q.abs := by
  simpa only [abs_neg] using le_abs_self (-q)

/-- Characterization of `a.abs ≤ b` as `-b ≤ a ∧ a ≤ b`. -/
theorem abs_le_iff (a b : BishopRat) : a.abs ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    have hna : -a.abs ≤ a := by simpa only [neg_neg] using neg_le_neg (neg_le_abs_self a)
    exact ⟨le_trans (neg_le_neg h) hna, le_trans (le_abs_self a) h⟩
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact h2
    · rw [abs_of_nonpos ha]; simpa only [neg_neg] using neg_le_neg h1

/-- Characterization of `a.abs < b` as `-b < a ∧ a < b`. -/
theorem abs_lt_iff (a b : BishopRat) : a.abs < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    have hna : -a.abs ≤ a := by simpa only [neg_neg] using neg_le_neg (neg_le_abs_self a)
    exact ⟨lt_of_lt_of_le (neg_lt_neg h) hna, lt_of_le_of_lt (le_abs_self a) h⟩
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact h2
    · rw [abs_of_nonpos ha]; simpa only [neg_neg] using neg_lt_neg h1

/-- Triangle inequality for absolute value: `(a + b).abs ≤ a.abs + b.abs`. -/
theorem abs_add_le (a b : BishopRat) : (a + b).abs ≤ a.abs + b.abs := by
  rw [abs_le_iff]
  refine ⟨?_, add_le_add (le_abs_self a) (le_abs_self b)⟩
  have h1 : -a.abs ≤ a := by simpa only [neg_neg] using neg_le_neg (neg_le_abs_self a)
  have h2 : -b.abs ≤ b := by simpa only [neg_neg] using neg_le_neg (neg_le_abs_self b)
  rw [neg_add]; exact add_le_add h1 h2

/-- Structural multiplicativity of absolute value: `(a * b).abs = a.abs * b.abs`. -/
theorem abs_mul (a b : BishopRat) : (a * b).abs = a.abs * b.abs := by
  ext <;> [simp [Int.natAbs_mul]; rfl]
/-- Multiplicativity of absolute value modulo `≈ᵣ`. -/
theorem abs_mul_equiv (a b : BishopRat) : (a * b).abs ≈ᵣ a.abs * b.abs :=
  equiv_of_eq (abs_mul a b)
/-- Symmetry of distance `(a - b).abs = (b - a).abs`. -/
theorem abs_sub_comm (a b : BishopRat) : (a - b).abs = (b - a).abs := by
  rw [← neg_sub a b, abs_neg]

/-- Triangle inequality for differences: `(a - c).abs ≤ (a - b).abs + (b - c).abs`. -/
theorem abs_sub_le (a b c : BishopRat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have heq : a - c ≈ᵣ (a - b) + (b - c) := by
    rw [equiv_iff, num_sub, den_sub, num_add, den_add, num_sub, den_sub, num_sub, den_sub]; ring
  exact le_equiv_congr_left (abs_equiv_congr (equiv_symm heq)) (abs_add_le (a - b) (b - c))

/-- Reverse triangle inequality: `(a.abs - b.abs).abs ≤ (a - b).abs`. -/
theorem abs_sub_abs_le_abs_sub (a b : BishopRat) : (a.abs - b.abs).abs ≤ (a - b).abs := by
  rw [abs_le_iff]
  have h1 : a.abs ≤ (a - b).abs + b.abs := by
    have ha : a ≈ᵣ (a - b) + b := by
      rw [equiv_iff, num_add, den_add, num_sub, den_sub]; ring
    exact le_trans (le_of_equiv (abs_equiv_congr ha)) (abs_add_le (a - b) b)
  have h2 : b.abs ≤ (a - b).abs + a.abs := by
    have hb : b ≈ᵣ (b - a) + a := by
      rw [equiv_iff, num_add, den_add, num_sub, den_sub]; ring
    have hle := le_trans (le_of_equiv (abs_equiv_congr hb)) (abs_add_le (b - a) a)
    rwa [abs_sub_comm b a] at hle
  refine ⟨?_, (sub_le_iff_le_add a.abs b.abs (a - b).abs).mpr h1⟩
  rw [← neg_sub b.abs a.abs]
  exact neg_le_neg ((sub_le_iff_le_add b.abs a.abs (a - b).abs).mpr h2)

/-- `q.abs ≈ᵣ 0` iff `q ≈ᵣ 0`. -/
theorem abs_eq_zero_iff (q : BishopRat) : q.abs ≈ᵣ 0 ↔ q ≈ᵣ 0 := by
  rw [equiv_zero_iff, equiv_zero_iff, num_abs]
  exact ⟨fun h => Int.natAbs_eq_zero.mp (Int.ofNat.inj h), fun h => by simp [h]⟩

/-- `0 < q.abs` iff `¬ q ≈ᵣ 0`. -/
theorem abs_pos_iff (q : BishopRat) : 0 < q.abs ↔ ¬ q ≈ᵣ 0 := by
  rw [zero_lt_iff, num_abs, equiv_zero_iff]
  exact ⟨fun h hz => by rw [hz] at h; exact absurd h (by decide),
    fun hnz => Int.natCast_pos.mpr (Int.natAbs_pos.mpr hnz)⟩

/-! ### `min` and `max` laws -/

/-- `min a b ≤ a`. -/
theorem min_le_left (a b : BishopRat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  split_ifs with h <;> [exact le_refl a; exact le_of_lt (not_le.mp h)]
/-- `min a b ≤ b`. -/
theorem min_le_right (a b : BishopRat) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  split_ifs with h <;> [exact h; exact le_refl b]
/-- `c ≤ min a b` iff `c ≤ a ∧ c ≤ b`. -/
theorem le_min_iff (a b c : BishopRat) : c ≤ min a b ↔ c ≤ a ∧ c ≤ b := by
  change c ≤ (if a ≤ b then a else b) ↔ c ≤ a ∧ c ≤ b
  split_ifs with h
  · exact ⟨fun hca => ⟨hca, le_trans hca h⟩, fun ⟨hca, _⟩ => hca⟩
  · exact ⟨fun hcb => ⟨le_trans hcb (le_of_lt (not_le.mp h)), hcb⟩, fun ⟨_, hcb⟩ => hcb⟩
/-- `a ≤ max a b`. -/
theorem le_max_left (a b : BishopRat) : a ≤ max a b := by
  change a ≤ (if a ≤ b then b else a)
  split_ifs with h <;> [exact h; exact le_refl a]
/-- `b ≤ max a b`. -/
theorem le_max_right (a b : BishopRat) : b ≤ max a b := by
  change b ≤ (if a ≤ b then b else a)
  split_ifs with h <;> [exact le_refl b; exact le_of_lt (not_le.mp h)]
/-- `max a b ≤ c` iff `a ≤ c ∧ b ≤ c`. -/
theorem max_le_iff (a b c : BishopRat) : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  change (if a ≤ b then b else a) ≤ c ↔ a ≤ c ∧ b ≤ c
  split_ifs with h
  · exact ⟨fun hbc => ⟨le_trans h hbc, hbc⟩, fun ⟨_, hbc⟩ => hbc⟩
  · exact ⟨fun hac => ⟨hac, le_trans (le_of_lt (not_le.mp h)) hac⟩, fun ⟨hac, _⟩ => hac⟩

/-! ### Dyadic units `halfPow` and `twoMulHalfPow` -/

/-- The `n`-th dyadic unit fraction `1 / 2^n`, represented as `⟨1, 2 ^ n - 1⟩`. -/
@[expose] def halfPow (n : Nat) : BishopRat := ⟨1, 2 ^ n - 1⟩
/-- Twice the `n`-th dyadic unit fraction `2 / 2^n`, represented as `⟨2, 2 ^ n - 1⟩`. -/
@[expose] def twoMulHalfPow (n : Nat) : BishopRat := ⟨2, 2 ^ n - 1⟩
/-- Numerator of `halfPow n`. -/
@[simp] theorem num_halfPow (n : Nat) : (halfPow n).num = 1 := rfl
/-- Denominator of `halfPow n` is `(2 ^ n : Int)`. -/
@[simp] theorem den_halfPow (n : Nat) : (halfPow n).den = ((2 ^ n : Nat) : Int) := by
  change ((2 ^ n - 1 : Nat) : Int) + 1 = ((2 ^ n : Nat) : Int)
  rw [Int.ofNat_sub Nat.one_le_two_pow]; ring
/-- Alias `halfPow_den` for `(halfPow n).den = (2 ^ n : Int)`. -/
theorem halfPow_den (n : Nat) : (halfPow n).den = ((2 ^ n : Nat) : Int) := den_halfPow n
/-- `halfPow 0` equals `1`. -/
@[simp] theorem halfPow_zero : halfPow 0 = 1 := rfl
/-- `halfPow n` is strictly positive for all `n`. -/
theorem halfPow_pos (n : Nat) : 0 < halfPow n := by rw [zero_lt_iff, num_halfPow]; omega
/-- `halfPow n` is nonnegative for all `n`. -/
theorem halfPow_nonneg (n : Nat) : 0 ≤ halfPow n := le_of_lt (halfPow_pos n)
/-- `halfPow n ≤ 1` for all `n`. -/
theorem halfPow_le_one (n : Nat) : halfPow n ≤ 1 := by
  rw [le_iff, num_halfPow, den_one, num_one, den_halfPow]
  have h : (1 : Int) ≤ ((2 ^ n : Nat) : Int) := Int.ofNat_le.mpr Nat.one_le_two_pow
  omega
/-- `halfPow` is antitone in the exponent: `m ≤ n → halfPow n ≤ halfPow m`. -/
theorem halfPow_mono {m n : Nat} (h : m ≤ n) : halfPow n ≤ halfPow m := by
  rw [le_iff, num_halfPow, num_halfPow, den_halfPow, den_halfPow, Int.one_mul, Int.one_mul]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) h)
/-- `halfPow` is strictly antitone in the exponent: `m < n → halfPow n < halfPow m`. -/
theorem halfPow_strictMono {m n : Nat} (h : m < n) : halfPow n < halfPow m := by
  rw [lt_iff, num_halfPow, num_halfPow, den_halfPow, den_halfPow, Int.one_mul, Int.one_mul]
  have h1 : 2 ^ m < 2 ^ (m + 1) := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega
  have h2 : 2 ^ (m + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le h1 h2)
/-- `halfPow (n + 1) < halfPow n`. -/
theorem halfPow_succ_lt (n : Nat) : halfPow (n + 1) < halfPow n :=
  halfPow_strictMono (Nat.lt_succ_self n)

/-- Doubling `halfPow (n + 1)` recovers `halfPow n` modulo `≈ᵣ`. -/
theorem halfPow_succ_mul_two (n : Nat) : halfPow (n + 1) * 2 ≈ᵣ halfPow n := by
  simp only [equiv_iff, num_mul, den_mul, num_halfPow, den_halfPow,
    num_two, den_two, Nat.pow_succ, Int.natCast_mul]
  ring
/-- `2 * halfPow (n + 1) ≈ᵣ halfPow n`. -/
theorem two_mul_halfPow_succ (n : Nat) : 2 * halfPow (n + 1) ≈ᵣ halfPow n :=
  equiv_trans (mul_comm_equiv 2 (halfPow (n + 1))) (halfPow_succ_mul_two n)
/-- Halving sum identity: `halfPow (n + 1) + halfPow (n + 1) ≈ᵣ halfPow n`. -/
theorem halfPow_succ_add_halfPow_succ (n : Nat) :
    halfPow (n + 1) + halfPow (n + 1) ≈ᵣ halfPow n := by
  simp only [equiv_iff, num_add, den_add, num_halfPow, den_halfPow,
    Nat.pow_succ, Int.natCast_mul]
  ring
/-- Product law for dyadic units: `halfPow (m + n) ≈ᵣ halfPow m * halfPow n`. -/
theorem halfPow_add (m n : Nat) : halfPow (m + n) ≈ᵣ halfPow m * halfPow n := by
  simp only [equiv_iff, num_mul, den_mul, num_halfPow, den_halfPow,
    Nat.pow_add, Int.natCast_mul]
  ring

/-- Numerator of `twoMulHalfPow n`. -/
@[simp] theorem num_twoMulHalfPow (n : Nat) : (twoMulHalfPow n).num = 2 := rfl
/-- Denominator of `twoMulHalfPow n` is `(2 ^ n : Int)`. -/
@[simp] theorem den_twoMulHalfPow (n : Nat) :
    (twoMulHalfPow n).den = ((2 ^ n : Nat) : Int) := by
  change ((2 ^ n - 1 : Nat) : Int) + 1 = ((2 ^ n : Nat) : Int)
  rw [Int.ofNat_sub Nat.one_le_two_pow]; ring
/-- `twoMulHalfPow n ≈ᵣ 2 * halfPow n`. -/
theorem twoMulHalfPow_eq (n : Nat) : twoMulHalfPow n ≈ᵣ 2 * halfPow n := by
  rw [equiv_iff, num_twoMulHalfPow, den_twoMulHalfPow, num_mul, den_mul,
    num_two, den_two, num_halfPow, den_halfPow]; ring
/-- `twoMulHalfPow n ≈ᵣ halfPow n + halfPow n`. -/
theorem twoMulHalfPow_eq_halfPow_add (n : Nat) :
    twoMulHalfPow n ≈ᵣ halfPow n + halfPow n := by
  rw [equiv_iff, num_twoMulHalfPow, den_twoMulHalfPow, num_add, den_add,
    num_halfPow, den_halfPow]; ring
/-- `twoMulHalfPow (n + 1) ≈ᵣ halfPow n`. -/
theorem twoMulHalfPow_succ (n : Nat) : twoMulHalfPow (n + 1) ≈ᵣ halfPow n :=
  equiv_trans (twoMulHalfPow_eq (n + 1)) (two_mul_halfPow_succ n)
/-- `twoMulHalfPow 0 ≈ᵣ 2`. -/
theorem twoMulHalfPow_zero : twoMulHalfPow 0 ≈ᵣ 2 := by rw [equiv_iff]; simp
/-- `twoMulHalfPow n` is strictly positive for all `n`. -/
theorem twoMulHalfPow_pos (n : Nat) : 0 < twoMulHalfPow n := by
  rw [zero_lt_iff, num_twoMulHalfPow]; omega
/-- `twoMulHalfPow` is antitone in the exponent: `m ≤ n → twoMulHalfPow n ≤ twoMulHalfPow m`. -/
theorem twoMulHalfPow_mono {m n : Nat} (h : m ≤ n) :
    twoMulHalfPow n ≤ twoMulHalfPow m := by
  rw [le_iff, num_twoMulHalfPow, num_twoMulHalfPow, den_twoMulHalfPow, den_twoMulHalfPow]
  have hpi := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  omega

/-! ### Positive and totalized reciprocals -/

/-- Constructive reciprocal of a strictly positive rational fraction:
for `0 < q`, `(q.num / q.den)⁻¹` is `q.den / q.num`. -/
@[expose] def invOfPos (q : BishopRat) (_hq : 0 < q) : BishopRat := ⟨q.den, Int.natAbs q.num - 1⟩
/-- Numerator of `invOfPos q hq`. -/
@[simp] theorem num_invOfPos (q : BishopRat) (hq : 0 < q) : (invOfPos q hq).num = q.den := rfl
/-- Denominator of `invOfPos q hq` equals `q.num`. -/
@[simp] theorem den_invOfPos (q : BishopRat) (hq : 0 < q) : (invOfPos q hq).den = q.num := by
  have hpos : 0 < q.num := (zero_lt_iff q).mp hq
  have hnat : 1 ≤ Int.natAbs q.num := Int.natAbs_pos.mpr (Int.ne_of_gt hpos)
  change ((Int.natAbs q.num - 1 : Nat) : Int) + 1 = q.num
  rw [Int.ofNat_sub hnat, Int.natAbs_of_nonneg (Int.le_of_lt hpos)]; ring
/-- `invOfPos q hq` is strictly positive. -/
theorem invOfPos_pos (q : BishopRat) (hq : 0 < q) : 0 < invOfPos q hq := by
  rw [zero_lt_iff, num_invOfPos]; exact den_pos q
/-- Left reciprocal identity `invOfPos q hq * q ≈ᵣ 1`. -/
theorem invOfPos_mul_equiv (q : BishopRat) (hq : 0 < q) : invOfPos q hq * q ≈ᵣ 1 := by
  rw [equiv_iff, num_mul, den_mul, num_invOfPos, den_invOfPos, num_one, den_one]; ring
/-- Right reciprocal identity `q * invOfPos q hq ≈ᵣ 1`. -/
theorem mul_invOfPos_equiv (q : BishopRat) (hq : 0 < q) : q * invOfPos q hq ≈ᵣ 1 :=
  equiv_trans (mul_comm_equiv q (invOfPos q hq)) (invOfPos_mul_equiv q hq)
/-- Equivalence congruence for `invOfPos`. -/
theorem invOfPos_equiv_congr {a b : BishopRat} (ha : 0 < a) (hb : 0 < b) (hab : a ≈ᵣ b) :
    invOfPos a ha ≈ᵣ invOfPos b hb := by
  rw [equiv_iff, num_invOfPos, den_invOfPos, num_invOfPos, den_invOfPos,
    Int.mul_comm a.den b.num, Int.mul_comm b.den a.num]
  exact ((equiv_iff a b).mp hab).symm
/-- Order reversal for `invOfPos` under `≤`: `a ≤ b → invOfPos b hb ≤ invOfPos a ha`. -/
theorem invOfPos_le_invOfPos {a b : BishopRat} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    invOfPos b hb ≤ invOfPos a ha := by
  rw [le_iff, num_invOfPos, den_invOfPos, num_invOfPos, den_invOfPos,
    Int.mul_comm b.den a.num, Int.mul_comm a.den b.num]
  exact hab
/-- Order reversal for `invOfPos` under `<`: `a < b → invOfPos b hb < invOfPos a ha`. -/
theorem invOfPos_lt_invOfPos {a b : BishopRat} (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    invOfPos b hb < invOfPos a ha := by
  rw [lt_iff, num_invOfPos, den_invOfPos, num_invOfPos, den_invOfPos,
    Int.mul_comm b.den a.num, Int.mul_comm a.den b.num]
  exact hab

/-- Totalized reciprocal on `BishopRat`, mapping `0` to `0`. -/
@[expose] def inv (q : BishopRat) : BishopRat :=
  if 0 < q.num then ⟨q.den, Int.natAbs q.num - 1⟩
  else if q.num < 0 then ⟨-q.den, Int.natAbs q.num - 1⟩
  else 0
/-- `Inv` instance on `BishopRat`. -/
instance : Inv BishopRat := ⟨inv⟩

/-- For positive `q`, `q⁻¹` agrees with `invOfPos q hq`. -/
theorem inv_of_pos {q : BishopRat} (hq : 0 < q) : q⁻¹ = invOfPos q hq := by
  have hpos : 0 < q.num := (zero_lt_iff q).mp hq
  dsimp only [Inv.inv, inv]
  split_ifs
  rfl

/-- Negation commutes with totalized reciprocal: `(-q)⁻¹ = -(q⁻¹)`. -/
theorem inv_neg (q : BishopRat) : (-q)⁻¹ = -(q⁻¹) := by
  dsimp only [Inv.inv, inv]
  simp only [num_neg, den_neg, Int.natAbs_neg]
  split_ifs <;> try omega
  all_goals ext <;> simp

/-- Reciprocal of zero is zero. -/
@[simp] theorem inv_zero : (0 : BishopRat)⁻¹ = 0 := by
  dsimp only [Inv.inv, inv]; simp

/-- Left reciprocal identity for any fraction not equivalent to `0`. -/
theorem inv_mul_equiv {q : BishopRat} (hq : ¬ q ≈ᵣ 0) : q⁻¹ * q ≈ᵣ 1 := by
  have hnz : q.num ≠ 0 := fun h => hq ((equiv_zero_iff q).mpr h)
  rcases Int.lt_trichotomy q.num 0 with hneg | hzero | hpos
  · have hposn : 0 < -q := neg_pos.mpr ((lt_zero_iff q).mpr hneg)
    rw [show q⁻¹ * q = (-q)⁻¹ * (-q) by rw [inv_neg, neg_mul_neg], inv_of_pos hposn]
    exact invOfPos_mul_equiv (-q) hposn
  · exact absurd hzero hnz
  · have hposq : 0 < q := (zero_lt_iff q).mpr hpos
    rw [inv_of_pos hposq]; exact invOfPos_mul_equiv q hposq

/-- Right reciprocal identity for any fraction not equivalent to `0`. -/
theorem mul_inv_equiv {q : BishopRat} (hq : ¬ q ≈ᵣ 0) : q * q⁻¹ ≈ᵣ 1 :=
  equiv_trans (mul_comm_equiv q q⁻¹) (inv_mul_equiv hq)

/-- Equivalence congruence for totalized reciprocal. -/
theorem inv_equiv_congr {a b : BishopRat} (hab : a ≈ᵣ b) : a⁻¹ ≈ᵣ b⁻¹ := by
  if ha : a ≈ᵣ 0 then
    have hb : b ≈ᵣ 0 := equiv_trans (equiv_symm hab) ha
    have ha0 : a.num = 0 := (equiv_zero_iff a).mp ha
    have hb0 : b.num = 0 := (equiv_zero_iff b).mp hb
    have hia : a⁻¹ = 0 := by dsimp only [Inv.inv, inv]; simp [ha0]
    have hib : b⁻¹ = 0 := by dsimp only [Inv.inv, inv]; simp [hb0]
    rw [hia, hib]
  else
    have hb : ¬ b ≈ᵣ 0 := fun hb0 => ha (equiv_trans hab hb0)
    calc a⁻¹ ≈ᵣ a⁻¹ * 1 := equiv_symm (mul_one_equiv a⁻¹)
      _ ≈ᵣ a⁻¹ * (b * b⁻¹) := mul_equiv_congr_right (equiv_symm (mul_inv_equiv hb))
      _ ≈ᵣ (a⁻¹ * b) * b⁻¹ := equiv_symm (mul_assoc_equiv a⁻¹ b b⁻¹)
      _ ≈ᵣ (a⁻¹ * a) * b⁻¹ := mul_equiv_congr_left (mul_equiv_congr_right (equiv_symm hab))
      _ ≈ᵣ 1 * b⁻¹ := mul_equiv_congr_left (inv_mul_equiv ha)
      _ ≈ᵣ b⁻¹ := one_mul_equiv b⁻¹

/-! ### Natural powers -/

/-- Natural-number power `q ^ n` on `BishopRat` defined recursively by `q ^ 0 = 1` and
`q ^ (n + 1) = q ^ n * q`. -/
@[expose] def pow (q : BishopRat) : Nat → BishopRat
  | 0 => 1
  | n + 1 => pow q n * q
/-- `HPow BishopRat Nat BishopRat` instance. -/
instance : HPow BishopRat Nat BishopRat := ⟨pow⟩
/-- Zero exponent `q ^ 0 = 1`. -/
@[simp] theorem pow_zero (q : BishopRat) : q ^ 0 = 1 := rfl
/-- Successor exponent `q ^ (n + 1) = q ^ n * q`. -/
theorem pow_succ (q : BishopRat) (n : Nat) : q ^ (n + 1) = q ^ n * q := rfl
/-- Exponent one `q ^ 1 = q`. -/
@[simp] theorem pow_one (q : BishopRat) : q ^ 1 = q := by rw [pow_succ, pow_zero, one_mul]
/-- Alternative successor form `q ^ (n + 1) = q * q ^ n`. -/
theorem pow_succ' (q : BishopRat) (n : Nat) : q ^ (n + 1) = q * q ^ n := by
  rw [pow_succ, mul_comm]

/-- Exponent addition `q ^ (m + n) = q ^ m * q ^ n`. -/
theorem pow_add (q : BishopRat) (m n : Nat) : q ^ (m + n) = q ^ m * q ^ n := by
  induction n with
  | zero => simp [mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]
/-- Exponent multiplication `q ^ (m * n) = (q ^ m) ^ n`. -/
theorem pow_mul (q : BishopRat) (m n : Nat) : q ^ (m * n) = (q ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]
/-- Power of a product `(a * b) ^ n = a ^ n * b ^ n`. -/
theorem mul_pow (a b : BishopRat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    calc (a ^ k * b ^ k) * (a * b) = ((a ^ k * b ^ k) * a) * b := by rw [← mul_assoc]
      _ = (a ^ k * (b ^ k * a)) * b := by rw [mul_assoc (a ^ k)]
      _ = (a ^ k * (a * b ^ k)) * b := by rw [mul_comm (b ^ k) a]
      _ = ((a ^ k * a) * b ^ k) * b := by rw [← mul_assoc (a ^ k)]
      _ = (a ^ k * a) * (b ^ k * b) := by rw [mul_assoc]
/-- Equivalence congruence for natural powers. -/
theorem pow_equiv_congr {a b : BishopRat} (hab : a ≈ᵣ b) (n : Nat) : a ^ n ≈ᵣ b ^ n := by
  induction n with
  | zero => exact equiv_refl 1
  | succ k ih => exact mul_equiv_congr ih hab
/-- Nonnegativity of powers of a nonnegative fraction. -/
theorem pow_nonneg {q : BishopRat} (hq : 0 ≤ q) (n : Nat) : 0 ≤ q ^ n := by
  induction n with
  | zero => exact (zero_le_iff 1).mpr (by decide)
  | succ k ih => exact mul_nonneg ih hq
/-- Positivity of powers of a positive fraction. -/
theorem pow_pos {q : BishopRat} (hq : 0 < q) (n : Nat) : 0 < q ^ n := by
  induction n with
  | zero => exact (zero_lt_iff 1).mpr (by decide)
  | succ k ih => exact mul_pos ih hq
/-- Powers of a fraction in `[0, 1]` stay at most `1`. -/
theorem pow_le_one {q : BishopRat} (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : Nat) : q ^ n ≤ 1 := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    rw [pow_succ]
    have hmul := mul_le_mul ih h1 h0 ((zero_le_iff 1).mpr (by decide))
    rwa [one_mul] at hmul
/-- Monotonicity of powers in the base for `0 ≤ a ≤ b`. -/
theorem pow_le_pow_left {a b : BishopRat} (h0 : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  have hb : 0 ≤ b := le_trans h0 hab
  induction n with
  | zero => exact le_refl 1
  | succ k ih => exact mul_le_mul ih hab h0 (pow_nonneg hb k)
/-- Strict monotonicity of positive-exponent powers in the base for `0 ≤ a < b`. -/
theorem pow_lt_pow_left {a b : BishopRat} (h0 : 0 ≤ a) (hab : a < b) {n : Nat}
    (hn : n ≠ 0) : a ^ n < b ^ n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    have hb : 0 < b := lt_of_le_of_lt h0 hab
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (pow_le_pow_left h0 (le_of_lt hab) k) h0)
      (mul_lt_mul_of_pos_left hab (pow_pos hb k))
/-- Antitonicity of powers in the exponent for `0 ≤ q ≤ 1`. -/
theorem pow_anti_right {q : BishopRat} (h0 : 0 ≤ q) (h1 : q ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    q ^ n ≤ q ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  have hle := mul_le_mul_of_nonneg_left (pow_le_one h0 h1 k) (pow_nonneg h0 m)
  rwa [mul_one] at hle
/-- Absolute value commutes with natural powers: `(q ^ n).abs = q.abs ^ n`. -/
theorem abs_pow (q : BishopRat) (n : Nat) : (q ^ n).abs = q.abs ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, abs_mul, ih, pow_succ]
/-- `(halfPow 1) ^ n ≈ᵣ halfPow n`. -/
theorem halfPow_one_pow (n : Nat) : (halfPow 1) ^ n ≈ᵣ halfPow n := by
  induction n with
  | zero => exact equiv_refl 1
  | succ k ih => exact equiv_trans (mul_equiv_congr_left ih) (equiv_symm (halfPow_add k 1))

/-! ### Archimedean bounds, dyadic density, and midpoints -/

/-- Explicit natural upper bound `Int.natAbs q.num + 1` strictly exceeding `q.abs`. -/
@[expose] def natCeilAbs (q : BishopRat) : Nat := Int.natAbs q.num + 1
/-- Definitional expansion of `BishopRat.natCeilAbs`. -/
theorem natCeilAbs_def (q : BishopRat) : q.natCeilAbs = Int.natAbs q.num + 1 := rfl
/-- `natCeilAbs` is invariant under negation. -/
@[simp] theorem natCeilAbs_neg (q : BishopRat) : (-q).natCeilAbs = q.natCeilAbs := by
  simp [natCeilAbs]
/-- `natCeilAbs q` is strictly positive. -/
theorem natCeilAbs_pos (q : BishopRat) : 0 < q.natCeilAbs := Nat.succ_pos _

/-- Strict upper bound `q.abs < (q.natCeilAbs : BishopRat)`. -/
theorem abs_lt_natCeilAbs (q : BishopRat) : q.abs < (q.natCeilAbs : BishopRat) := by
  rw [lt_iff, num_abs, den_abs, num_natCast, den_natCast]
  have hmul : (Int.natAbs q.num : Int) ≤ (Int.natAbs q.num : Int) * q.den := by
    simpa only [Int.mul_one] using
      Int.mul_le_mul_of_nonneg_left (one_le_den q) (Int.natCast_nonneg _)
  have hadd : (Int.natAbs q.num : Int) * 1 < ((Int.natAbs q.num : Int) + 1) * q.den := by
    calc (Int.natAbs q.num : Int) * 1 = (Int.natAbs q.num : Int) := Int.mul_one _
      _ ≤ (Int.natAbs q.num : Int) * q.den := hmul
      _ < (Int.natAbs q.num : Int) * q.den + q.den := Int.lt_add_of_pos_right _ (den_pos q)
      _ = ((Int.natAbs q.num : Int) + 1) * q.den := by ring
  simpa [natCeilAbs, Int.natCast_add] using hadd

/-- Weak upper bound `q.abs ≤ (q.natCeilAbs : BishopRat)`. -/
theorem abs_le_natCeilAbs (q : BishopRat) : q.abs ≤ (q.natCeilAbs : BishopRat) :=
  le_of_lt (abs_lt_natCeilAbs q)
/-- Strict Archimedean bound `q < (q.natCeilAbs : BishopRat)`. -/
theorem lt_natCeilAbs (q : BishopRat) : q < (q.natCeilAbs : BishopRat) :=
  lt_of_le_of_lt (le_abs_self q) (abs_lt_natCeilAbs q)
/-- Strict lower Archimedean bound `-(q.natCeilAbs : BishopRat) < q`. -/
theorem neg_natCeilAbs_lt (q : BishopRat) : -(q.natCeilAbs : BishopRat) < q :=
  (abs_lt_iff q (q.natCeilAbs : BishopRat)).mp (abs_lt_natCeilAbs q) |>.1

/-- Elementary inequality `n < 2 ^ n` for all natural numbers `n`. -/
private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega

/-- Constructive Archimedean power-of-two upper bound `q ≤ ((2 ^ K : Nat) : BishopRat)`. -/
theorem exists_two_pow_ge (q : BishopRat) :
    ∃ K : Nat, q ≤ ((2 ^ K : Nat) : BishopRat) := by
  refine ⟨q.natCeilAbs, le_of_lt (lt_of_lt_of_le (lt_natCeilAbs q) ?_)⟩
  rw [le_iff, num_natCast, den_natCast, num_natCast, den_natCast]
  have hle := Int.ofNat_le.mpr (Nat.le_of_lt (nat_lt_two_pow q.natCeilAbs))
  omega

/-- Constructive Archimedean dyadic bound: for every positive `q : BishopRat`, there exists
`n : Nat` with `halfPow n < q` (explicitly `n = q.denPred + 1`). -/
theorem exists_halfPow_lt (q : BishopRat) (hq : 0 < q) : ∃ n : Nat, halfPow n < q := by
  refine ⟨q.denPred + 1, ?_⟩
  rw [lt_iff, num_halfPow, den_halfPow]
  have hqnum : (1 : Int) ≤ q.num := (zero_lt_iff q).mp hq
  have hden_lt : q.den < ((2 ^ (q.denPred + 1) : Nat) : Int) := by
    rw [den_def, ← Int.natCast_succ]; exact Int.ofNat_lt.mpr (nat_lt_two_pow (q.denPred + 1))
  calc 1 * q.den = q.den := Int.one_mul q.den
    _ < ((2 ^ (q.denPred + 1) : Nat) : Int) := hden_lt
    _ = 1 * ((2 ^ (q.denPred + 1) : Nat) : Int) := (Int.one_mul _).symm
    _ ≤ q.num * ((2 ^ (q.denPred + 1) : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_right hqnum (Int.natCast_nonneg _)

/-- Constructive bound `∃ n, twoMulHalfPow n < q` for any positive `q : BishopRat`. -/
theorem exists_twoMulHalfPow_lt (q : BishopRat) (hq : 0 < q) :
    ∃ n : Nat, twoMulHalfPow n < q := by
  obtain ⟨n, hn⟩ := exists_halfPow_lt q hq
  exact ⟨n + 1, lt_of_le_of_lt (le_of_equiv (twoMulHalfPow_succ n)) hn⟩

/-- Constructive bound `∃ n, (k : BishopRat) * halfPow n < q` for any `k : Nat` and `0 < q`. -/
theorem exists_nat_mul_halfPow_lt (k : Nat) (q : BishopRat) (hq : 0 < q) :
    ∃ n : Nat, (k : BishopRat) * halfPow n < q := by
  refine ⟨k + q.denPred + 1, ?_⟩
  rw [lt_iff, num_mul, den_mul, num_natCast, den_natCast, num_halfPow, den_halfPow]
  have hmul_nat : k * (q.denPred + 1) < 2 ^ (k + q.denPred + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hk : k ≤ 2 ^ k := Nat.le_of_lt (nat_lt_two_pow k)
      have hd : q.denPred + 1 < 2 ^ (q.denPred + 1) := nat_lt_two_pow (q.denPred + 1)
      have hp1 := Nat.mul_lt_mul_of_le_of_lt' hk hd hkpos
      simpa [Nat.pow_add, Nat.add_assoc] using hp1
  have hmul_int : (k : Int) * q.den < ((2 ^ (k + q.denPred + 1) : Nat) : Int) := by
    rw [den_def, ← Int.natCast_succ, ← Int.natCast_mul]
    exact Int.ofNat_lt.mpr hmul_nat
  have hqnum : (1 : Int) ≤ q.num := (zero_lt_iff q).mp hq
  calc (k : Int) * 1 * q.den = (k : Int) * q.den := by ring
    _ < ((2 ^ (k + q.denPred + 1) : Nat) : Int) := hmul_int
    _ = 1 * (1 * ((2 ^ (k + q.denPred + 1) : Nat) : Int)) := by ring
    _ ≤ q.num * (1 * ((2 ^ (k + q.denPred + 1) : Nat) : Int)) :=
          Int.mul_le_mul_of_nonneg_right hqnum (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))

/-- Constructive rational midpoint `(a + b) * halfPow 1` of two fractions. -/
@[expose] def midpoint (a b : BishopRat) : BishopRat := (a + b) * halfPow 1

/-- Left strict interpolation `a < b → a < midpoint a b`. -/
theorem lt_midpoint_of_lt {a b : BishopRat} (hab : a < b) : a < midpoint a b := by
  have h2a : a * 2 ≈ᵣ a + a := by
    rw [equiv_iff, num_mul, den_mul, num_add, den_add, num_two, den_two]; ring
  have hsum : a * 2 < a + b := lt_of_le_of_lt (le_of_equiv h2a) (add_lt_add_left hab a)
  have hleft : a ≈ᵣ (a * 2) * halfPow 1 :=
    equiv_trans (equiv_symm (mul_one_equiv a))
      (equiv_trans (mul_equiv_congr_right (equiv_symm (two_mul_halfPow_succ 0)))
        (equiv_symm (mul_assoc_equiv a 2 (halfPow 1))))
  exact lt_equiv_congr_left (equiv_symm hleft) (mul_lt_mul_of_pos_right hsum (halfPow_pos 1))

/-- Right strict interpolation `a < b → midpoint a b < b`. -/
theorem midpoint_lt_of_lt {a b : BishopRat} (hab : a < b) : midpoint a b < b := by
  have h2b : b * 2 ≈ᵣ b + b := by
    rw [equiv_iff, num_mul, den_mul, num_add, den_add, num_two, den_two]; ring
  have hsum : a + b < b * 2 :=
    lt_of_lt_of_le (add_lt_add_right hab b) (le_of_equiv (equiv_symm h2b))
  have hright : (b * 2) * halfPow 1 ≈ᵣ b :=
    equiv_trans (mul_assoc_equiv b 2 (halfPow 1))
      (equiv_trans (mul_equiv_congr_right (two_mul_halfPow_succ 0)) (mul_one_equiv b))
  exact lt_equiv_congr_right hright (mul_lt_mul_of_pos_right hsum (halfPow_pos 1))

/-! ### Homomorphism properties of integer and natural embeddings -/

/-- `ofInt` preserves addition. -/
theorem ofInt_add (x y : Int) : ofInt (x + y) = ofInt x + ofInt y := by
  ext <;> [simp; rfl]
/-- `ofInt` preserves negation. -/
theorem ofInt_neg (x : Int) : ofInt (-x) = -ofInt x := by ext <;> rfl
/-- `ofInt` preserves subtraction. -/
theorem ofInt_sub (x y : Int) : ofInt (x - y) = ofInt x - ofInt y := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, sub_eq_add_neg]
/-- `ofInt` preserves multiplication. -/
theorem ofInt_mul (x y : Int) : ofInt (x * y) = ofInt x * ofInt y := by ext <;> rfl
/-- `ofInt` preserves absolute value. -/
theorem ofInt_abs (x : Int) : (ofInt x).abs = ofInt (Int.natAbs x : Int) := rfl
/-- `ofInt` reflects and preserves equivalence. -/
theorem ofInt_equiv_iff (x y : Int) : ofInt x ≈ᵣ ofInt y ↔ x = y := by simp [equiv_iff]
/-- `ofInt` reflects and preserves `≤`. -/
theorem ofInt_le_iff (x y : Int) : ofInt x ≤ ofInt y ↔ x ≤ y := by simp [le_iff]
/-- `ofInt` reflects and preserves `<`. -/
theorem ofInt_lt_iff (x y : Int) : ofInt x < ofInt y ↔ x < y := by simp [lt_iff]
/-- `(x : BishopRat) ≈ᵣ (y : BishopRat)` iff `x = y`. -/
theorem intCast_equiv_iff (x y : Int) : (x : BishopRat) ≈ᵣ (y : BishopRat) ↔ x = y :=
  ofInt_equiv_iff x y
/-- `(x : BishopRat) ≤ (y : BishopRat)` iff `x ≤ y`. -/
theorem intCast_le_iff (x y : Int) : (x : BishopRat) ≤ (y : BishopRat) ↔ x ≤ y :=
  ofInt_le_iff x y
/-- `(x : BishopRat) < (y : BishopRat)` iff `x < y`. -/
theorem intCast_lt_iff (x y : Int) : (x : BishopRat) < (y : BishopRat) ↔ x < y :=
  ofInt_lt_iff x y
/-- `(m : BishopRat) ≈ᵣ (n : BishopRat)` iff `m = n`. -/
theorem natCast_equiv_iff (m n : Nat) : (m : BishopRat) ≈ᵣ (n : BishopRat) ↔ m = n := by
  simp [equiv_iff]
/-- `(m : BishopRat) ≤ (n : BishopRat)` iff `m ≤ n`. -/
theorem natCast_le_iff (m n : Nat) : (m : BishopRat) ≤ (n : BishopRat) ↔ m ≤ n := by
  simp only [le_iff, num_natCast, den_natCast, Int.mul_one]
  exact Int.ofNat_le
/-- `(m : BishopRat) < (n : BishopRat)` iff `m < n`. -/
theorem natCast_lt_iff (m n : Nat) : (m : BishopRat) < (n : BishopRat) ↔ m < n := by
  simp only [lt_iff, num_natCast, den_natCast, Int.mul_one]
  exact Int.ofNat_lt
/-- `((m + n : Nat) : BishopRat) = (m : BishopRat) + (n : BishopRat)`. -/
theorem natCast_add (m n : Nat) :
    ((m + n : Nat) : BishopRat) = (m : BishopRat) + (n : BishopRat) := by
  ext <;> [simp; rfl]
/-- `((m * n : Nat) : BishopRat) = (m : BishopRat) * (n : BishopRat)`. -/
theorem natCast_mul (m n : Nat) :
    ((m * n : Nat) : BishopRat) = (m : BishopRat) * (n : BishopRat) := by
  ext <;> [simp; rfl]

end BishopRat

end PaperLib.BishopReal
