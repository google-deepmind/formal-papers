module

public import PaperLib.SetTheory.Game.Surreal
public import Mathlib.Data.Dyadic.Basic

import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Dyadic Rationals as Short Numeric Pre-Games and Surreal Numbers

This module develops Conway's canonical binary-tree representation of integers (`ℤ`) and dyadic
rationals (`Dyadic`) as short numeric pre-games (`SetTheory.PGame.{u}`) and surreal numbers
(`SetTheory.Surreal.{u}`), proves exact birthday and additive/order-embedding theorems, enumerates
the `2 ^ b` canonical dyadic forms of surreal birthday `b`, and establishes the Short Surreal
Representation Theorem identifying short numeric pre-games up to Conway equivalence with `Dyadic`.

## Main declarations

- `SetTheory.Surreal.instAddCommGroupWithOne`, `SetTheory.Surreal.instZeroLEOneClass`,
  `SetTheory.Surreal.instCharZero`: canonical `ℤ`-cast and characteristic-zero instances on
  `SetTheory.Surreal.{u}` under standard Lean axioms.
- `Int.toPGame`, `Int.toPGame_def`, `Int.instIsShortToPGame`, `Int.instIsNumericToPGame`,
  `Int.birthday_toPGame`, `Int.surrealMk_toPGame`: canonical integer pre-games, shortness,
  numericity, exact `natAbs` birthday, and surreal evaluation.
- `Dyadic.denExp`, `Dyadic.surrealBirthday`, `Dyadic.toPGame`, `Dyadic.instIsShortToPGame`,
  `Dyadic.instIsNumericToPGame`, `Dyadic.birthday_toPGame`: binary denominator exponent, closed-form
  surreal birthday, recursive binary-cut pre-game `d.toPGame`, and exact birthday identity.
- `Dyadic.toSurreal`, `Dyadic.toSurrealOrderEmbedding`, `Dyadic.toSurreal_le_iff`,
  `Dyadic.toSurreal_lt_iff`, `Dyadic.toSurreal_injective`: additive and order-embedding homomorphism
  from `Dyadic` into `SetTheory.Surreal.{u}` proved via Conway's Simplicity Theorem.
- `Dyadic.finsetOfSurrealBirthday`, `Dyadic.card_finsetOfSurrealBirthday`,
  `Dyadic.finsetOfSurrealBirthdayLE`, `Dyadic.card_finsetOfSurrealBirthdayLE`: exact finite level
  sets of canonical dyadic forms of birthday `b` (`2 ^ b`) and `≤ b` (`2 ^ (b + 1) - 1`).
- `SetTheory.PGame.IsShort.existsUnique_dyadic_equiv`, `SetTheory.PGame.IsShort.toDyadic`,
  `SetTheory.PGame.toPGame_toDyadic_equiv`, `SetTheory.PGame.toSurreal_toDyadic`,
  `SetTheory.PGame.IsShort.toDyadic_eq_iff`: Short Surreal Representation Theorem.

## References

* Matthew Roughan, *Evolutionary Generation of Random Surreal Numbers for Benchmarking*,
  arXiv:2504.07152 (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

universe u

namespace SetTheory.Surreal

/-- `SetTheory.Surreal.{u}` carries a canonical `AddCommGroupWithOne` structure extending its
additive commutative group structure and unit `1`. -/
instance instAddCommGroupWithOne : AddCommGroupWithOne Surreal.{u} where

/-- `0 ≤ 1` in `SetTheory.Surreal.{u}`. -/
instance instZeroLEOneClass : ZeroLEOneClass Surreal.{u} where
  zero_le_one := zero_lt_one.le

private theorem natCast_strictMono : StrictMono (Nat.cast : ℕ → Surreal.{u}) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [Nat.cast_succ]; exact lt_add_of_pos_right (n : Surreal.{u}) zero_lt_one

/-- `SetTheory.Surreal.{u}` has characteristic zero under standard Lean axioms. -/
instance instCharZero : CharZero Surreal.{u} where
  cast_injective := natCast_strictMono.injective

private theorem intCast_strictMono : StrictMono (Int.cast : ℤ → Surreal.{u}) :=
  strictMono_int_of_lt_succ fun z ↦ by
    rw [Int.cast_add, Int.cast_one]; exact lt_add_of_pos_right (z : Surreal.{u}) zero_lt_one

private theorem eq_of_add_self_eq {a b : Surreal.{u}} (h : a + a = b + b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (add_lt_add hab hab).ne
  · exact hab
  · exact absurd h (add_lt_add hab hab).ne'

end SetTheory.Surreal

/-! ### 1. Canonical integer pre-games -/

namespace Int

private def natToPGame : ℕ → SetTheory.PGame.{u}
  | 0 => 0
  | n + 1 => SetTheory.PGame.mk PUnit PEmpty (fun _ ↦ natToPGame n) PEmpty.elim

/-- Conway's canonical pre-game representation of an integer `z : ℤ`: `0 ↦ {|}`,
`(n + 1 : ℕ) ↦ {n | }`, and `-(n + 1 : ℕ) ↦ { | -n}`. -/
def toPGame : ℤ → SetTheory.PGame.{u}
  | Int.ofNat n => natToPGame n
  | Int.negSucc n => -natToPGame (n + 1)

@[simp, grind =]
theorem toPGame_zero : ((0 : ℤ).toPGame : SetTheory.PGame.{u}) = 0 := by rfl

@[simp, grind =]
theorem toPGame_one : ((1 : ℤ).toPGame : SetTheory.PGame.{u}) = 1 := by rfl

/-- Successor recursion for nonnegative canonical integer pre-games. -/
theorem toPGame_natCast_succ (n : ℕ) :
    (((n + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}) =
      SetTheory.PGame.mk PUnit PEmpty (fun _ ↦ (n : ℤ).toPGame) PEmpty.elim := by rfl

/-- Exact tree-level negation equivariance of `Int.toPGame`: `(-z).toPGame = -z.toPGame`. -/
@[simp, grind =]
theorem toPGame_neg (z : ℤ) : ((-z).toPGame : SetTheory.PGame.{u}) = -z.toPGame := by
  cases z with
  | ofNat n => cases n with | zero => exact SetTheory.PGame.neg_zero.symm | succ _ => rfl
  | negSucc n => exact (neg_neg (natToPGame (n + 1))).symm

/-- Constructor equation for negative canonical integer pre-games. -/
theorem toPGame_negSucc (n : ℕ) :
    ((Int.negSucc n).toPGame : SetTheory.PGame.{u}) =
      SetTheory.PGame.mk PEmpty PUnit PEmpty.elim (fun _ ↦ (-(n : ℤ)).toPGame) := by
  rw [toPGame_neg (n : ℤ)]
  change -(SetTheory.PGame.mk PUnit PEmpty (fun _ ↦ natToPGame n) PEmpty.elim) = _
  rw [SetTheory.PGame.neg_mk]; congr 1; funext i; exact i.elim

/-- Definitional case split for `Int.toPGame` into `0`, positive integers, and negative
integers. -/
theorem toPGame_def (z : ℤ) :
    (z.toPGame : SetTheory.PGame.{u}) =
      match z with
      | 0 => 0
      | Int.ofNat (n + 1) => SetTheory.PGame.mk PUnit PEmpty (fun _ ↦ (n : ℤ).toPGame) PEmpty.elim
      | Int.negSucc n =>
        SetTheory.PGame.mk PEmpty PUnit PEmpty.elim (fun _ ↦ (-(n : ℤ)).toPGame) := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => exact toPGame_negSucc n

/-- Every immediate option of `z.toPGame` is `z'.toPGame` for some integer `z' : ℤ`. -/
theorem exists_toPGame_eq_of_isOption {z : ℤ} {w : SetTheory.PGame.{u}}
    (h : SetTheory.PGame.IsOption w z.toPGame) : ∃ z' : ℤ, z'.toPGame = w := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      rw [show Int.ofNat 0 = (0 : ℤ) from rfl, toPGame_zero] at h
      rcases SetTheory.PGame.isOption_iff.mp h with ⟨i, _⟩ | ⟨j, _⟩
      · exact isEmptyElim i
      · exact isEmptyElim j
    | succ m =>
      rw [show Int.ofNat (m + 1) = ((m + 1 : ℕ) : ℤ) from rfl, toPGame_natCast_succ,
        SetTheory.PGame.isOption_mk_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨j, _⟩
      · exact ⟨m, rfl⟩
      · exact j.elim
  | negSucc n =>
    rw [toPGame_negSucc, SetTheory.PGame.isOption_mk_iff] at h
    rcases h with ⟨i, _⟩ | ⟨_, rfl⟩
    · exact i.elim
    · exact ⟨-(n : ℤ), rfl⟩

private theorem isShort_natToPGame : ∀ n : ℕ,
    SetTheory.PGame.IsShort (natToPGame n : SetTheory.PGame.{u})
  | 0 => by rw [natToPGame]; infer_instance
  | n + 1 => by
    rw [natToPGame, SetTheory.PGame.isShort_mk_iff]
    exact ⟨inferInstance, inferInstance, fun _ ↦ isShort_natToPGame n, fun j ↦ j.elim⟩

/-- Every canonical integer pre-game `z.toPGame` is short. -/
instance instIsShortToPGame (z : ℤ) :
    SetTheory.PGame.IsShort (z.toPGame : SetTheory.PGame.{u}) := by
  cases z with
  | ofNat n => exact isShort_natToPGame n
  | negSucc n =>
    have _ := isShort_natToPGame (n + 1)
    exact SetTheory.PGame.instIsShortNeg (natToPGame (n + 1))

private theorem isNumeric_natToPGame : ∀ n : ℕ,
    SetTheory.PGame.IsNumeric (natToPGame n : SetTheory.PGame.{u})
  | 0 => by rw [natToPGame]; infer_instance
  | n + 1 => by
    rw [natToPGame, SetTheory.PGame.isNumeric_mk_iff]
    exact ⟨fun _ j ↦ j.elim, fun _ ↦ isNumeric_natToPGame n, fun j ↦ j.elim⟩

/-- Every canonical integer pre-game `z.toPGame` is numeric. -/
instance instIsNumericToPGame (z : ℤ) :
    SetTheory.PGame.IsNumeric (z.toPGame : SetTheory.PGame.{u}) := by
  cases z with
  | ofNat n => exact isNumeric_natToPGame n
  | negSucc n =>
    have _ := isNumeric_natToPGame (n + 1)
    exact SetTheory.PGame.instIsNumericNeg (natToPGame (n + 1))

private theorem birthday_natToPGame : ∀ n : ℕ,
    (natToPGame n : SetTheory.PGame.{u}).birthday = n
  | 0 => SetTheory.PGame.birthday_zero
  | n + 1 => by
    rw [natToPGame, SetTheory.PGame.birthday_mk, birthday_natToPGame n, ciSup_unique, Nat.cast_succ]
    simp

/-- The ordinal birthday of `z.toPGame` equals `z.natAbs`. -/
@[simp, grind =]
theorem birthday_toPGame (z : ℤ) :
    (z.toPGame : SetTheory.PGame.{u}).birthday = z.natAbs := by
  cases z with
  | ofNat n => exact birthday_natToPGame n
  | negSucc n =>
    change (-natToPGame (n + 1) : SetTheory.PGame.{u}).birthday = ((n + 1 : ℕ) : Ordinal.{u})
    rw [SetTheory.PGame.birthday_neg, birthday_natToPGame]

private theorem moveLeft_natCast_succ (n : ℕ)
    (i : (((n + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}).LeftMoves) :
    (((n + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}).moveLeft i = ((n : ℕ) : ℤ).toPGame := by
  rw [SetTheory.PGame.moveLeft_of_eq_mk (toPGame_natCast_succ n)
    ((congrArg SetTheory.PGame.LeftMoves (toPGame_natCast_succ n)).trans
      (SetTheory.PGame.leftMoves_mk _ _ _ _))]

private theorem elim_rightMoves_natCast_succ {P : Prop} (n : ℕ)
    (j : (((n + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}).RightMoves) : P :=
  PEmpty.elim (Equiv.cast ((congrArg SetTheory.PGame.RightMoves (toPGame_natCast_succ n)).trans
    (SetTheory.PGame.rightMoves_mk _ _ _ _)) j)

private theorem natCast_toPGame_succ_equiv : ∀ n : ℕ,
    (((n + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}).Equiv (((n : ℕ) : ℤ).toPGame + 1)
  | 0 => by
    rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl, show ((0 : ℕ) : ℤ) = 0 from rfl,
      toPGame_one, toPGame_zero]
    exact (SetTheory.PGame.zero_add_equiv 1).symm
  | n + 1 => by
    have i₀ : (((n + 2 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}).LeftMoves :=
      Equiv.cast ((congrArg SetTheory.PGame.LeftMoves (toPGame_natCast_succ (n + 1))).trans
        (SetTheory.PGame.leftMoves_mk _ _ _ _)).symm PUnit.unit
    have hlt : (((n + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}) < ((n + 2 : ℕ) : ℤ).toPGame := by
      have h := SetTheory.PGame.IsNumeric.moveLeft_lt
        (((n + 2 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}) i₀
      rwa [moveLeft_natCast_succ (n + 1) i₀] at h
    refine SetTheory.PGame.IsNumeric.equiv_of_fits_of_not_fits
      (x := (((n + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}) + 1)
      (z := (((n + 2 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}))
      (SetTheory.PGame.fits_iff.mpr
        ⟨SetTheory.PGame.forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun _ ↦ ?_⟩,
          SetTheory.PGame.forall_rightMoves_add.mpr
            ⟨fun j ↦ elim_rightMoves_natCast_succ n j, isEmptyElim⟩⟩)
      (fun i hfit ↦ ?_) (fun j _ ↦ elim_rightMoves_natCast_succ (n + 1) j)
    · rw [SetTheory.PGame.add_moveLeft_inl, moveLeft_natCast_succ n i]
      exact ((natCast_toPGame_succ_equiv n).symm.lt_congr (SetTheory.PGame.Equiv.refl _)).mpr hlt
    · rw [SetTheory.PGame.add_moveLeft_inr, SetTheory.PGame.one_moveLeft]
      exact ((SetTheory.PGame.add_zero_equiv _).lt_congr (SetTheory.PGame.Equiv.refl _)).mpr hlt
    · rw [moveLeft_natCast_succ (n + 1) i] at hfit
      have hlt' := (SetTheory.PGame.fits_iff.mp hfit).1
        (SetTheory.PGame.toLeftMovesAdd.symm (Sum.inr default))
      rw [SetTheory.PGame.add_moveLeft_inr, SetTheory.PGame.one_moveLeft] at hlt'
      exact lt_irrefl (((n + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u})
        (((SetTheory.PGame.add_zero_equiv _).lt_congr (SetTheory.PGame.Equiv.refl _)).mp hlt')

private theorem surrealMk_natCast_toPGame : ∀ n : ℕ,
    SetTheory.Surreal.mk (((n : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}) = (n : SetTheory.Surreal.{u})
  | 0 => by
    rw [SetTheory.Surreal.mk_eq_mk.mpr (by rw [Nat.cast_zero, toPGame_zero]),
      SetTheory.Surreal.mk_zero, Nat.cast_zero]
  | n + 1 => by
    rw [SetTheory.Surreal.mk_eq_mk.mpr (natCast_toPGame_succ_equiv n), SetTheory.Surreal.mk_add,
      surrealMk_natCast_toPGame n, SetTheory.Surreal.mk_one, Nat.cast_succ]

/-- Projecting `z.toPGame` to `SetTheory.Surreal.{u}` recovers the integer cast `(z : Surreal)`. -/
@[simp, grind =]
theorem surrealMk_toPGame (z : ℤ) :
    SetTheory.Surreal.mk (z.toPGame : SetTheory.PGame.{u}) = (z : SetTheory.Surreal.{u}) := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, surrealMk_natCast_toPGame n, Int.cast_natCast]
  | negSucc n =>
    rw [SetTheory.Surreal.mk_eq_mk.mpr
        (by rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, toPGame_neg]),
      SetTheory.Surreal.mk_neg, surrealMk_natCast_toPGame (n + 1)]
    rfl

end Int

/-! ### 2. Dyadic denominator exponent, surreal birthday, and canonical pre-game -/

namespace Dyadic

private theorem intCast_natCast_eq (n : ℕ) : ((n : ℤ) : Dyadic) = (n : Dyadic) := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast, Dyadic.toRat_natCast, Int.cast_natCast]

private theorem intCast_one_eq : ((1 : ℤ) : Dyadic) = (1 : Dyadic) := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast]; rfl

private theorem ofIntWithPrec_of_odd {n : ℤ} (k : ℤ) (hn : n % 2 = 1) :
    Dyadic.ofIntWithPrec n k = Dyadic.ofOdd n k hn := by
  have h0 : n ≠ 0 := by omega
  simp [Dyadic.ofIntWithPrec, h0, Int.trailingZeros_eq_zero_of_mod_eq hn, Int.shiftRight_zero]

private theorem toRat_ofOdd (n k : ℤ) (hn : n % 2 = 1) :
    (Dyadic.ofOdd n k hn).toRat = (n : ℚ) * (2 : ℚ) ^ (-k) := by
  rw [← ofIntWithPrec_of_odd k hn, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]

/-- The binary denominator exponent of a dyadic rational `d`, satisfying
`d.toRat.den = 2 ^ d.denExp`. -/
def denExp : Dyadic → ℕ
  | .zero => 0
  | .ofOdd _ k _ => k.toNat

theorem denExp_def (d : Dyadic) :
    d.denExp = match d with | .zero => 0 | .ofOdd _ k _ => k.toNat := by rfl

@[simp, grind =]
theorem denExp_zero : (0 : Dyadic).denExp = 0 := by rfl

@[simp, grind =]
theorem denExp_ofOdd (n k : ℤ) (hn : n % 2 = 1) :
    (Dyadic.ofOdd n k hn).denExp = k.toNat := by rfl

@[simp, grind =]
theorem denExp_neg (d : Dyadic) : (-d).denExp = d.denExp := by
  cases d with
  | zero => rfl
  | ofOdd n k hn => rw [Dyadic.neg_ofOdd]; rfl

private theorem eq_ofOdd_of_denExp_eq_succ {d : Dyadic} {m : ℕ} (h : d.denExp = m + 1) :
    ∃ (n : ℤ) (hn : n % 2 = 1), d = Dyadic.ofOdd n ((m : ℕ) + 1) hn := by
  cases d with
  | zero => simp at h
  | ofOdd n r hn =>
    cases r with
    | negSucc _ => simp [denExp] at h
    | ofNat r => change r = m + 1 at h; subst h; exact ⟨n, hn, rfl⟩

/-- The reduced rational denominator of `d.toRat` is `2 ^ d.denExp`. -/
theorem toRat_den_eq_two_pow_denExp (d : Dyadic) : d.toRat.den = 2 ^ d.denExp := by
  cases d with
  | zero => rfl
  | ofOdd n k hn =>
    cases k with
    | ofNat _ => rfl
    | negSucc m =>
      change ((n * (2 ^ (m + 1) : ℕ) : ℤ) : ℚ).den = 2 ^ (Int.negSucc m).toNat
      rw [Rat.den_intCast]; rfl

@[simp, grind =]
theorem denExp_intCast (z : ℤ) : (z : Dyadic).denExp = 0 := by
  have h := toRat_den_eq_two_pow_denExp (z : Dyadic)
  rw [Dyadic.toRat_intCast, Rat.den_intCast] at h
  exact Nat.pow_right_injective (by decide : 1 < 2) (by simpa using h.symm)

@[simp, grind =]
theorem denExp_natCast (n : ℕ) : (n : Dyadic).denExp = 0 := by
  rw [← intCast_natCast_eq, denExp_intCast]

@[simp, grind =]
theorem denExp_one : (1 : Dyadic).denExp = 0 := by rw [← intCast_one_eq, denExp_intCast]

/-- If `d.denExp = 0`, then `d` equals the integer cast of its rational numerator `d.toRat.num`. -/
theorem intCast_toRat_num_of_denExp_eq_zero {d : Dyadic} (h : d.denExp = 0) :
    ((d.toRat.num : ℤ) : Dyadic) = d := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast]
  exact Rat.intCast_num_of_den_eq_one (by rw [toRat_den_eq_two_pow_denExp, h, pow_zero])

/-- A dyadic rational `d` has denominator exponent `0` if and only if it is an integer. -/
@[grind =]
theorem denExp_eq_zero_iff {d : Dyadic} : d.denExp = 0 ↔ ∃ z : ℤ, (z : Dyadic) = d :=
  ⟨fun h ↦ ⟨d.toRat.num, intCast_toRat_num_of_denExp_eq_zero h⟩,
    fun ⟨z, hz⟩ ↦ hz ▸ denExp_intCast z⟩

/-- Upper bound `(Dyadic.ofIntWithPrec n m).denExp ≤ m` for nonnegative precision `m : ℕ`. -/
theorem denExp_ofIntWithPrec_le (n : ℤ) (m : ℕ) :
    (Dyadic.ofIntWithPrec n m).denExp ≤ m := by
  by_cases hn : n = 0
  · simp [Dyadic.ofIntWithPrec, hn]
  · simp only [Dyadic.ofIntWithPrec, hn, ↓reduceDIte, denExp_ofOdd]; omega

private theorem exists_eq_ofIntWithPrec_of_denExp_le {d : Dyadic} {k : ℕ} (h : d.denExp ≤ k) :
    ∃ z : ℤ, Dyadic.ofIntWithPrec z k = d := by
  cases d with
  | zero => exact ⟨0, by simp [Dyadic.ofIntWithPrec]⟩
  | ofOdd n r hn =>
    rw [denExp_ofOdd] at h
    let e : ℕ := ((k : ℤ) - r).toNat
    have he : (e : ℤ) = (k : ℤ) - r := Int.toNat_of_nonneg (by omega)
    refine ⟨n * (2 ^ e : ℕ), ?_⟩
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, toRat_ofOdd]
    calc ((n * (2 ^ e : ℕ) : ℤ) : ℚ) * (2 : ℚ) ^ (-(k : ℤ))
      _ = (n : ℚ) * ((2 : ℚ) ^ (e : ℤ) * (2 : ℚ) ^ (-(k : ℤ))) := by
        push_cast; rw [← zpow_natCast (2 : ℚ) e]; ring
      _ = (n : ℚ) * (2 : ℚ) ^ (-r) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), he]; congr 2; omega

private theorem denExp_add_le (a b : Dyadic) : (a + b).denExp ≤ max a.denExp b.denExp := by
  suffices ∀ k : ℕ, a.denExp ≤ k → b.denExp ≤ k → (a + b).denExp ≤ k from
    this (max a.denExp b.denExp) (le_max_left _ _) (le_max_right _ _)
  intro k ha hb
  obtain ⟨za, rfl⟩ := exists_eq_ofIntWithPrec_of_denExp_le ha
  obtain ⟨zb, rfl⟩ := exists_eq_ofIntWithPrec_of_denExp_le hb
  have hab : Dyadic.ofIntWithPrec za k + Dyadic.ofIntWithPrec zb k =
      Dyadic.ofIntWithPrec (za + zb) k := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
    push_cast; ring
  exact hab ▸ denExp_ofIntWithPrec_le (za + zb) k

private theorem denExp_add_self_le {d : Dyadic} {m : ℕ} (h : d.denExp ≤ m + 1) :
    (d + d).denExp ≤ m := by
  cases d with
  | zero => simp
  | ofOdd n k hn =>
    have hdd : Dyadic.ofOdd n k hn + Dyadic.ofOdd n k hn = Dyadic.ofOdd n (k - 1) hn := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_add, toRat_ofOdd, toRat_ofOdd,
        show -(k - 1) = -k + 1 by omega, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
      ring
    rw [hdd, denExp_ofOdd]; rw [denExp_ofOdd] at h; omega

/-- The canonical surreal birthday of a dyadic rational `d` in Conway's binary tree:
`0 ↦ 0`, integers `z ↦ |z|`, and reduced odd fractions `n / 2 ^ k` (`k ≥ 1`) map to
`⌊|n| / 2 ^ k⌋ + k + 1`. -/
def surrealBirthday : Dyadic → ℕ
  | .zero => 0
  | .ofOdd n (Int.ofNat k) _ => if k = 0 then n.natAbs else n.natAbs / 2 ^ k + k + 1
  | .ofOdd n (Int.negSucc m) _ => n.natAbs * 2 ^ (m + 1)

theorem surrealBirthday_def (d : Dyadic) :
    d.surrealBirthday =
      match d with
      | .zero => 0
      | .ofOdd n (Int.ofNat k) _ => if k = 0 then n.natAbs else n.natAbs / 2 ^ k + k + 1
      | .ofOdd n (Int.negSucc m) _ => n.natAbs * 2 ^ (m + 1) := by rfl

@[simp, grind =]
theorem surrealBirthday_zero : (0 : Dyadic).surrealBirthday = 0 := by rfl

@[simp, grind =]
theorem surrealBirthday_neg (d : Dyadic) : (-d).surrealBirthday = d.surrealBirthday := by
  cases d with
  | zero => rfl
  | ofOdd n k hn => rw [Dyadic.neg_ofOdd]; cases k <;> simp [surrealBirthday]

private theorem surrealBirthday_of_denExp_eq_zero {d : Dyadic} (h : d.denExp = 0) :
    d.surrealBirthday = d.toRat.num.natAbs := by
  cases d with
  | zero => rfl
  | ofOdd n k hn =>
    cases k with
    | ofNat k => change k = 0 at h; subst h; rfl
    | negSucc m =>
      change n.natAbs * 2 ^ (m + 1) = ((n * (2 ^ (m + 1) : ℕ) : ℤ) : ℚ).num.natAbs
      rw [Rat.num_intCast, Int.natAbs_mul]; simp

@[simp, grind =]
theorem surrealBirthday_intCast (z : ℤ) : (z : Dyadic).surrealBirthday = z.natAbs := by
  rw [surrealBirthday_of_denExp_eq_zero (denExp_intCast z), Dyadic.toRat_intCast, Rat.num_intCast]

@[simp, grind =]
theorem surrealBirthday_natCast (n : ℕ) : (n : Dyadic).surrealBirthday = n := by
  rw [← intCast_natCast_eq, surrealBirthday_intCast, Int.natAbs_natCast]

@[simp, grind =]
theorem surrealBirthday_eq_zero_iff {d : Dyadic} : d.surrealBirthday = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ surrealBirthday_zero⟩
  cases d with
  | zero => rfl
  | ofOdd n k hn =>
    have hn0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    cases k with
    | ofNat k => by_cases hk : k = 0 <;> simp [surrealBirthday, hk, hn0] at h
    | negSucc m => simp [surrealBirthday, hn0] at h

/-- Conway's canonical pre-game representation `d.toPGame` of a dyadic rational `d`, defined by
well-founded recursion on `d.denExp`. -/
def toPGame (d : Dyadic) : SetTheory.PGame.{u} :=
  match d with
  | .zero => 0
  | .ofOdd n (Int.ofNat 0) _ => n.toPGame
  | .ofOdd n (Int.negSucc m) _ => (n * 2 ^ (m + 1)).toPGame
  | .ofOdd n (Int.ofNat (m + 1)) _ =>
    SetTheory.PGame.mk PUnit PUnit
      (fun _ ↦ (Dyadic.ofIntWithPrec (n / 2) m).toPGame)
      (fun _ ↦ (Dyadic.ofIntWithPrec (n / 2 + 1) m).toPGame)
termination_by d.denExp
decreasing_by
  · exact Nat.lt_succ_of_le (denExp_ofIntWithPrec_le (n / 2) m)
  · exact Nat.lt_succ_of_le (denExp_ofIntWithPrec_le (n / 2 + 1) m)

theorem toPGame_def (d : Dyadic) :
    (d.toPGame : SetTheory.PGame.{u}) =
      match d with
      | .zero => 0
      | .ofOdd n (Int.ofNat 0) _ => n.toPGame
      | .ofOdd n (Int.negSucc m) _ => (n * 2 ^ (m + 1)).toPGame
      | .ofOdd n (Int.ofNat (m + 1)) _ =>
        SetTheory.PGame.mk PUnit PUnit
          (fun _ ↦ (Dyadic.ofIntWithPrec (n / 2) m).toPGame)
          (fun _ ↦ (Dyadic.ofIntWithPrec (n / 2 + 1) m).toPGame) :=
  toPGame.eq_def d

/-- Recursive binary-cut unfolding of `Dyadic.toPGame` at positive denominator exponent `m + 1`. -/
theorem toPGame_ofOdd_succ (n : ℤ) (m : ℕ) (hn : n % 2 = 1) :
    ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}) =
      SetTheory.PGame.mk PUnit PUnit
        (fun _ ↦ (Dyadic.ofIntWithPrec (n / 2) m).toPGame)
        (fun _ ↦ (Dyadic.ofIntWithPrec (n / 2 + 1) m).toPGame) := by
  change (Dyadic.ofOdd n (Int.ofNat (m + 1)) hn).toPGame = _; rw [toPGame_def]

private def leftMoveOfOddSucc (n : ℤ) (m : ℕ) (hn : n % 2 = 1) :
    ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}).LeftMoves :=
  Equiv.cast ((congrArg SetTheory.PGame.LeftMoves (toPGame_ofOdd_succ n m hn)).trans
    (SetTheory.PGame.leftMoves_mk _ _ _ _)).symm PUnit.unit

private def rightMoveOfOddSucc (n : ℤ) (m : ℕ) (hn : n % 2 = 1) :
    ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}).RightMoves :=
  Equiv.cast ((congrArg SetTheory.PGame.RightMoves (toPGame_ofOdd_succ n m hn)).trans
    (SetTheory.PGame.rightMoves_mk _ _ _ _)).symm PUnit.unit

private theorem moveLeft_ofOdd_succ (n : ℤ) (m : ℕ) (hn : n % 2 = 1)
    (i : ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}).LeftMoves) :
    ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}).moveLeft i =
      (Dyadic.ofIntWithPrec (n / 2) m).toPGame := by
  rw [SetTheory.PGame.moveLeft_of_eq_mk (toPGame_ofOdd_succ n m hn)
    ((congrArg SetTheory.PGame.LeftMoves (toPGame_ofOdd_succ n m hn)).trans
      (SetTheory.PGame.leftMoves_mk _ _ _ _))]

private theorem moveRight_ofOdd_succ (n : ℤ) (m : ℕ) (hn : n % 2 = 1)
    (j : ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}).RightMoves) :
    ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}).moveRight j =
      (Dyadic.ofIntWithPrec (n / 2 + 1) m).toPGame := by
  rw [SetTheory.PGame.moveRight_of_eq_mk (toPGame_ofOdd_succ n m hn)
    ((congrArg SetTheory.PGame.RightMoves (toPGame_ofOdd_succ n m hn)).trans
      (SetTheory.PGame.rightMoves_mk _ _ _ _))]

private theorem toPGame_of_denExp_eq_zero {d : Dyadic} (h : d.denExp = 0) :
    (d.toPGame : SetTheory.PGame.{u}) = d.toRat.num.toPGame := by
  cases d with
  | zero => rw [toPGame_def]; rfl
  | ofOdd n k hn =>
    cases k with
    | ofNat k => change k = 0 at h; subst h; rw [toPGame_def]; rfl
    | negSucc m =>
      rw [toPGame_def]
      change (n * 2 ^ (m + 1)).toPGame = ((n * (2 ^ (m + 1) : ℕ) : ℤ) : ℚ).num.toPGame
      rw [Rat.num_intCast]; rfl

@[simp, grind =]
theorem toPGame_zero : ((0 : Dyadic).toPGame : SetTheory.PGame.{u}) = 0 := by
  rw [toPGame_of_denExp_eq_zero denExp_zero, Dyadic.toRat_zero, Rat.num_zero, Int.toPGame_zero]

@[simp, grind =]
theorem toPGame_intCast (z : ℤ) :
    ((z : Dyadic).toPGame : SetTheory.PGame.{u}) = z.toPGame := by
  rw [toPGame_of_denExp_eq_zero (denExp_intCast z), Dyadic.toRat_intCast, Rat.num_intCast]

@[simp, grind =]
theorem toPGame_natCast (n : ℕ) :
    ((n : Dyadic).toPGame : SetTheory.PGame.{u}) = (n : ℤ).toPGame := by
  rw [← intCast_natCast_eq, toPGame_intCast]

@[simp, grind =]
theorem toPGame_one : ((1 : Dyadic).toPGame : SetTheory.PGame.{u}) = 1 := by
  rw [← intCast_one_eq, toPGame_intCast, Int.toPGame_one]

/-- The dyadic rational `1 / 2` (`Dyadic.ofOdd 1 1 rfl`) maps to `SetTheory.PGame.half`. -/
theorem toPGame_half :
    ((Dyadic.ofOdd 1 1 rfl).toPGame : SetTheory.PGame.{u}) = SetTheory.PGame.half := by
  change ((Dyadic.ofOdd 1 (((0 : ℕ) : ℤ) + 1) rfl).toPGame : SetTheory.PGame.{u}) = _
  rw [toPGame_ofOdd_succ, SetTheory.PGame.half_def]
  have hL : Dyadic.ofIntWithPrec ((1 : ℤ) / 2) (0 : ℕ) = 0 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_zero]; norm_num
  have hR : Dyadic.ofIntWithPrec ((1 : ℤ) / 2 + 1) (0 : ℕ) = 1 := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, ← intCast_one_eq,
      Dyadic.toRat_intCast]; norm_num
  rw [hL, hR, toPGame_zero, toPGame_one]

private theorem ofIntWithPrec_neg (a k : ℤ) :
    Dyadic.ofIntWithPrec (-a) k = -Dyadic.ofIntWithPrec a k := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; push_cast; ring

/-- Exact tree-level negation equivariance of `Dyadic.toPGame`: `(-d).toPGame = -d.toPGame`. -/
@[simp, grind =]
theorem toPGame_neg (d : Dyadic) : ((-d).toPGame : SetTheory.PGame.{u}) = -d.toPGame := by
  suffices ∀ k : ℕ, ∀ d : Dyadic, d.denExp ≤ k →
      ((-d).toPGame : SetTheory.PGame.{u}) = -d.toPGame from this d.denExp d le_rfl
  intro k; induction k with
  | zero =>
    intro d hd; have hd0 := Nat.eq_zero_of_le_zero hd
    rw [toPGame_of_denExp_eq_zero hd0, toPGame_of_denExp_eq_zero (by rw [denExp_neg, hd0]),
      Dyadic.toRat_neg, Rat.neg_num, Int.toPGame_neg]
  | succ m ih =>
    intro d hd
    by_cases hle : d.denExp ≤ m
    · exact ih d hle
    · obtain ⟨n, hn, rfl⟩ := eq_ofOdd_of_denExp_eq_succ (d := d) (m := m) (by omega)
      have hn' : (-n) % 2 = 1 := by omega
      have hneg : -Dyadic.ofOdd n ((m : ℕ) + 1) hn = Dyadic.ofOdd (-n) ((m : ℕ) + 1) hn' := by
        rw [Dyadic.neg_ofOdd]
      rw [hneg, toPGame_ofOdd_succ, toPGame_ofOdd_succ, SetTheory.PGame.neg_mk,
        show (-n) / 2 = -(n / 2 + 1) by omega, show -(n / 2 + 1) + 1 = -(n / 2) by omega,
        ofIntWithPrec_neg, ofIntWithPrec_neg,
        ih _ (denExp_ofIntWithPrec_le (n / 2 + 1) m), ih _ (denExp_ofIntWithPrec_le (n / 2) m)]

/-- Every immediate option of `d.toPGame` is `d'.toPGame` for some dyadic rational `d'`. -/
theorem exists_toPGame_eq_of_isOption {d : Dyadic} {w : SetTheory.PGame.{u}}
    (h : SetTheory.PGame.IsOption w d.toPGame) : ∃ d' : Dyadic, d'.toPGame = w := by
  by_cases hd0 : d.denExp = 0
  · rw [toPGame_of_denExp_eq_zero hd0] at h
    obtain ⟨z', rfl⟩ := Int.exists_toPGame_eq_of_isOption h
    exact ⟨z', toPGame_intCast z'⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    obtain ⟨n, hn, rfl⟩ := eq_ofOdd_of_denExp_eq_succ hm
    rw [toPGame_ofOdd_succ, SetTheory.PGame.isOption_mk_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨Dyadic.ofIntWithPrec (n / 2) m, rfl⟩
    · exact ⟨Dyadic.ofIntWithPrec (n / 2 + 1) m, rfl⟩

/-- Every canonical dyadic pre-game `d.toPGame` is short. -/
instance instIsShortToPGame (d : Dyadic) :
    SetTheory.PGame.IsShort (d.toPGame : SetTheory.PGame.{u}) := by
  suffices ∀ k : ℕ, ∀ d : Dyadic, d.denExp ≤ k →
      SetTheory.PGame.IsShort (d.toPGame : SetTheory.PGame.{u}) from this d.denExp d le_rfl
  intro k; induction k with
  | zero =>
    intro d hd; rw [toPGame_of_denExp_eq_zero (Nat.eq_zero_of_le_zero hd)]; infer_instance
  | succ m ih =>
    intro d hd
    by_cases hle : d.denExp ≤ m
    · exact ih d hle
    · obtain ⟨n, hn, rfl⟩ := eq_ofOdd_of_denExp_eq_succ (d := d) (m := m) (by omega)
      rw [toPGame_ofOdd_succ, SetTheory.PGame.isShort_mk_iff]
      exact ⟨inferInstance, inferInstance,
        fun _ ↦ ih _ (denExp_ofIntWithPrec_le (n / 2) m),
        fun _ ↦ ih _ (denExp_ofIntWithPrec_le (n / 2 + 1) m)⟩

private theorem ofIntWithPrec_two_mul_succ (a : ℤ) (m : ℕ) :
    Dyadic.ofIntWithPrec (2 * a) ((m : ℕ) + 1) = Dyadic.ofIntWithPrec a m := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    show -(((m : ℕ) : ℤ) + 1) = -(m : ℤ) + (-1 : ℤ) by omega,
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  push_cast; norm_num; ring

private theorem odd_pred_div_two_pow_succ (t r : ℕ) (ht : t % 2 = 1) :
    (t - 1) / 2 ^ (r + 1) = t / 2 ^ (r + 1) := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega

private theorem surrealBirthday_ofIntWithPrec_even_le :
    ∀ m b : ℕ, b % 2 = 0 → 1 ≤ m →
      (Dyadic.ofIntWithPrec (b : ℤ) m).surrealBirthday ≤ (b - 1) / 2 ^ m + m
  | 0, _, _, hm => absurd hm (Nat.not_succ_le_zero 0)
  | 1, b, hb, _ => by
    let b' := b / 2
    have hprec : Dyadic.ofIntWithPrec (b : ℤ) (1 : ℕ) = (b' : Dyadic) := by
      rw [show (b : ℤ) = 2 * (b' : ℤ) by omega,
        show ((1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + 1 from rfl, ofIntWithPrec_two_mul_succ,
        ← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, ← intCast_natCast_eq,
        Dyadic.toRat_intCast]; simp
    rw [hprec, surrealBirthday_natCast]; omega
  | m' + 2, b, hb, _ => by
    by_cases hb0 : b = 0
    · subst hb0
      rw [show Dyadic.ofIntWithPrec ((0 : ℕ) : ℤ) (m' + 2 : ℕ) = 0 by simp [Dyadic.ofIntWithPrec],
        surrealBirthday_zero]; exact Nat.zero_le _
    · let b' := b / 2
      have hprec : Dyadic.ofIntWithPrec (b : ℤ) (m' + 2 : ℕ) =
          Dyadic.ofIntWithPrec (b' : ℤ) (m' + 1 : ℕ) := by
        rw [show (b : ℤ) = 2 * (b' : ℤ) by omega,
          show ((m' + 2 : ℕ) : ℤ) = ((m' + 1 : ℕ) : ℤ) + 1 by omega, ofIntWithPrec_two_mul_succ]
      have hdiv : (b - 1) / 2 ^ (m' + 2) = (b' - 1) / 2 ^ (m' + 1) := by
        rw [pow_succ' 2 (m' + 1), ← Nat.div_div_eq_div_mul]; congr 1; omega
      rw [hprec, hdiv]
      by_cases hb'_odd : b' % 2 = 1
      · have hb'_int_odd : (b' : ℤ) % 2 = 1 := by omega
        rw [ofIntWithPrec_of_odd _ hb'_int_odd]
        change (Dyadic.ofOdd (b' : ℤ) (Int.ofNat (m' + 1)) hb'_int_odd).surrealBirthday ≤ _
        simp only [surrealBirthday, Nat.succ_ne_zero, ↓reduceIte, Int.natAbs_natCast]
        rw [odd_pred_div_two_pow_succ b' m' hb'_odd]; omega
      · have ih := surrealBirthday_ofIntWithPrec_even_le (m' + 1) b' (by omega) (Nat.succ_pos m')
        omega

/-- The ordinal birthday of `d.toPGame` equals `(d.surrealBirthday : Ordinal)`. -/
@[simp, grind =]
theorem birthday_toPGame (d : Dyadic) :
    (d.toPGame : SetTheory.PGame.{u}).birthday = d.surrealBirthday := by
  suffices ∀ k : ℕ, ∀ d : Dyadic, d.denExp ≤ k →
      (d.toPGame : SetTheory.PGame.{u}).birthday = d.surrealBirthday from this d.denExp d le_rfl
  intro k; induction k with
  | zero =>
    intro d hd; have hd0 := Nat.eq_zero_of_le_zero hd
    rw [toPGame_of_denExp_eq_zero hd0, surrealBirthday_of_denExp_eq_zero hd0, Int.birthday_toPGame]
  | succ m ih =>
    intro d hd
    by_cases hle : d.denExp ≤ m
    · exact ih d hle
    · suffices ∀ n : ℤ, ∀ hn : n % 2 = 1, 0 < n →
          ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}).birthday =
            (Dyadic.ofOdd n ((m : ℕ) + 1) hn).surrealBirthday by
        obtain ⟨n, hn, rfl⟩ := eq_ofOdd_of_denExp_eq_succ (d := d) (m := m) (by omega)
        by_cases hn_pos : 0 < n
        · exact this n hn hn_pos
        · have hn' : (-n) % 2 = 1 := by omega
          have hneg_eq : -Dyadic.ofOdd n ((m : ℕ) + 1) hn =
              Dyadic.ofOdd (-n) ((m : ℕ) + 1) hn' := by rw [Dyadic.neg_ofOdd]
          have h1 := this (-n) hn' (by omega)
          rwa [← hneg_eq, toPGame_neg, SetTheory.PGame.birthday_neg, surrealBirthday_neg] at h1
      intro n hn hn_pos
      let a : ℕ := (n / 2).toNat
      have ha_int : (n / 2 : ℤ) = a := (Int.toNat_of_nonneg (by omega)).symm
      have hn_eq : n.natAbs = 2 * a + 1 := by omega
      have hdiv2 : (2 * a + 1) / 2 ^ (m + 1) = a / 2 ^ m := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * a + 1) / 2 = a by omega]
      rw [toPGame_ofOdd_succ, SetTheory.PGame.birthday_mk,
        ih _ (denExp_ofIntWithPrec_le (n / 2) m), ih _ (denExp_ofIntWithPrec_le (n / 2 + 1) m),
        ciSup_unique, ciSup_unique]
      change max (((Dyadic.ofIntWithPrec (n / 2) m).surrealBirthday : Ordinal.{u}) + 1)
          (((Dyadic.ofIntWithPrec (n / 2 + 1) m).surrealBirthday : Ordinal.{u}) + 1) =
        ((Dyadic.ofOdd n (Int.ofNat (m + 1)) hn).surrealBirthday : Ordinal.{u})
      rw [surrealBirthday_def (Dyadic.ofOdd n (Int.ofNat (m + 1)) hn)]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, hn_eq, hdiv2]
      have hmax (x y : ℕ) :
          max (x : Ordinal.{u}) (y : Ordinal.{u}) = ((max x y : ℕ) : Ordinal.{u}) := by
        rcases le_total x y with h | h
        · rw [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
        · rw [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, hmax, Nat.cast_inj, ha_int,
        show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; rfl]
      cases m with
      | zero =>
        have h0 (c : ℕ) : Dyadic.ofIntWithPrec (c : ℤ) (0 : ℕ) = (c : Dyadic) := by
          rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, ← intCast_natCast_eq,
            Dyadic.toRat_intCast]; norm_num
        rw [h0 a, h0 (a + 1), surrealBirthday_natCast, surrealBirthday_natCast]; omega
      | succ m' =>
        have hm1 := Nat.succ_pos m'
        by_cases ha_odd : a % 2 = 1
        · have ha_int_odd : (a : ℤ) % 2 = 1 := by omega
          have hL : (Dyadic.ofIntWithPrec (a : ℤ) (m' + 1 : ℕ)).surrealBirthday =
              a / 2 ^ (m' + 1) + (m' + 1) + 1 := by
            rw [ofIntWithPrec_of_odd _ ha_int_odd]
            change (Dyadic.ofOdd (a : ℤ) (Int.ofNat (m' + 1)) ha_int_odd).surrealBirthday = _
            simp [surrealBirthday]
          have hR := surrealBirthday_ofIntWithPrec_even_le (m' + 1) (a + 1) (by omega) hm1
          rw [Nat.add_sub_cancel, hL] at *; omega
        · have ha1_odd : ((a + 1 : ℕ) : ℤ) % 2 = 1 := by omega
          have hR : (Dyadic.ofIntWithPrec ((a + 1 : ℕ) : ℤ) (m' + 1 : ℕ)).surrealBirthday =
              (a + 1) / 2 ^ (m' + 1) + (m' + 1) + 1 := by
            rw [ofIntWithPrec_of_odd _ ha1_odd]
            change (Dyadic.ofOdd ((a + 1 : ℕ) : ℤ) (Int.ofNat (m' + 1)) ha1_odd).surrealBirthday = _
            rw [surrealBirthday_def]
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Int.natAbs_natCast]
          have ha1_div : (a + 1) / 2 ^ (m' + 1) = a / 2 ^ (m' + 1) :=
            (odd_pred_div_two_pow_succ (a + 1) m' (by omega)).symm
          have hL := surrealBirthday_ofIntWithPrec_even_le (m' + 1) a (by omega) hm1
          have hdiv_le := Nat.div_le_div_right (c := 2 ^ (m' + 1)) (Nat.sub_le a 1)
          rw [hR, ha1_div]; omega

private theorem isNumeric_and_lt_succ : ∀ m : ℕ,
    (∀ d : Dyadic, d.denExp ≤ m → SetTheory.PGame.IsNumeric (d.toPGame : SetTheory.PGame.{u})) ∧
    (∀ a : ℤ, ((Dyadic.ofIntWithPrec a m).toPGame : SetTheory.PGame.{u}) <
      (Dyadic.ofIntWithPrec (a + 1) m).toPGame)
  | 0 => by
    have h0 (c : ℤ) : Dyadic.ofIntWithPrec c (0 : ℕ) = (c : Dyadic) := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_intCast]
      simp
    refine ⟨fun d hd ↦ ?_, fun a ↦ ?_⟩
    · rw [toPGame_of_denExp_eq_zero (Nat.eq_zero_of_le_zero hd)]; infer_instance
    · rw [h0 a, h0 (a + 1), toPGame_intCast, toPGame_intCast, ← SetTheory.Surreal.mk_lt_mk,
        Int.surrealMk_toPGame, Int.surrealMk_toPGame]
      exact SetTheory.Surreal.intCast_strictMono (lt_add_one a)
  | m + 1 => by
    obtain ⟨hNum_m, hLt_m⟩ := isNumeric_and_lt_succ m
    have hNum : ∀ d : Dyadic, d.denExp ≤ m + 1 →
        SetTheory.PGame.IsNumeric (d.toPGame : SetTheory.PGame.{u}) := fun d hd ↦ by
      by_cases hle : d.denExp ≤ m
      · exact hNum_m d hle
      · obtain ⟨n, hn, rfl⟩ := eq_ofOdd_of_denExp_eq_succ (d := d) (m := m) (by omega)
        rw [toPGame_ofOdd_succ, SetTheory.PGame.isNumeric_mk_iff]
        exact ⟨fun _ _ ↦ hLt_m (n / 2),
          fun _ ↦ hNum_m _ (denExp_ofIntWithPrec_le (n / 2) m),
          fun _ ↦ hNum_m _ (denExp_ofIntWithPrec_le (n / 2 + 1) m)⟩
    refine ⟨hNum, fun a ↦ ?_⟩
    by_cases ha : a % 2 = 0
    · have ha1 : (a + 1) % 2 = 1 := by omega
      have hL : Dyadic.ofIntWithPrec a ((m : ℕ) + 1) = Dyadic.ofIntWithPrec ((a + 1) / 2) m := by
        nth_rw 1 [show a = 2 * ((a + 1) / 2) by omega]
        exact ofIntWithPrec_two_mul_succ _ m
      have hR : Dyadic.ofIntWithPrec (a + 1) ((m : ℕ) + 1) =
          Dyadic.ofOdd (a + 1) ((m : ℕ) + 1) ha1 := ofIntWithPrec_of_odd _ ha1
      have _ := hNum (Dyadic.ofOdd (a + 1) ((m : ℕ) + 1) ha1) (by rw [denExp_ofOdd]; omega)
      have hmv := SetTheory.PGame.IsNumeric.moveLeft_lt
        ((Dyadic.ofOdd (a + 1) ((m : ℕ) + 1) ha1).toPGame : SetTheory.PGame.{u})
        (leftMoveOfOddSucc (a + 1) m ha1)
      rwa [moveLeft_ofOdd_succ, ← hL, ← hR] at hmv
    · have ha_odd : a % 2 = 1 := by omega
      have hL : Dyadic.ofIntWithPrec a ((m : ℕ) + 1) = Dyadic.ofOdd a ((m : ℕ) + 1) ha_odd :=
        ofIntWithPrec_of_odd _ ha_odd
      have hR : Dyadic.ofIntWithPrec (a + 1) ((m : ℕ) + 1) =
          Dyadic.ofIntWithPrec (a / 2 + 1) m := by
        nth_rw 1 [show a + 1 = 2 * (a / 2 + 1) by omega]
        exact ofIntWithPrec_two_mul_succ _ m
      have _ := hNum (Dyadic.ofOdd a ((m : ℕ) + 1) ha_odd) (by rw [denExp_ofOdd]; omega)
      have hmv := SetTheory.PGame.IsNumeric.lt_moveRight
        ((Dyadic.ofOdd a ((m : ℕ) + 1) ha_odd).toPGame : SetTheory.PGame.{u})
        (rightMoveOfOddSucc a m ha_odd)
      rwa [moveRight_ofOdd_succ, ← hR, ← hL] at hmv

/-- Every canonical dyadic pre-game `d.toPGame` is numeric. -/
instance instIsNumericToPGame (d : Dyadic) :
    SetTheory.PGame.IsNumeric (d.toPGame : SetTheory.PGame.{u}) :=
  (isNumeric_and_lt_succ d.denExp).1 d le_rfl

private def sEval (d : Dyadic) : SetTheory.Surreal.{u} :=
  SetTheory.Surreal.mk (d.toPGame : SetTheory.PGame.{u})

private theorem sEval_neg (d : Dyadic) : (sEval (-d) : SetTheory.Surreal.{u}) = -sEval d := by
  simp only [sEval, toPGame_neg, SetTheory.Surreal.mk_neg]

private theorem sEval_strictMono : StrictMono (sEval : Dyadic → SetTheory.Surreal.{u}) := by
  suffices ∀ (k : ℕ) (a b : Dyadic), a.denExp ≤ k → b.denExp ≤ k → a < b → sEval a < sEval b from
    fun a b hab ↦ this (max a.denExp b.denExp) a b (le_max_left _ _) (le_max_right _ _) hab
  intro k a b ha hb hab
  obtain ⟨za, rfl⟩ := exists_eq_ofIntWithPrec_of_denExp_le ha
  obtain ⟨zb, rfl⟩ := exists_eq_ofIntWithPrec_of_denExp_le hb
  have hlt_z : za < zb := by
    have hq := Dyadic.toRat_lt_toRat_iff.mpr hab
    rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow] at hq
    exact Int.cast_lt.mp (lt_of_mul_lt_mul_right hq (zpow_pos (by norm_num : (0 : ℚ) < 2) _).le)
  exact strictMono_int_of_lt_succ
    (fun z ↦ SetTheory.Surreal.mk_lt_mk.mpr ((isNumeric_and_lt_succ k).2 z)) hlt_z

private theorem sEval_ofOdd_succ_double {m : ℕ}
    (ih : ∀ a b : Dyadic, a.denExp ≤ m → b.denExp ≤ m →
      (sEval (a + b) : SetTheory.Surreal.{u}) = sEval a + sEval b)
    (n : ℤ) (hn : n % 2 = 1) (hn_pos : 0 < n) :
    (sEval (Dyadic.ofOdd n ((m : ℕ) + 1) hn) : SetTheory.Surreal.{u}) +
      sEval (Dyadic.ofOdd n ((m : ℕ) + 1) hn) = sEval (Dyadic.ofOdd n m hn) := by
  let qL := Dyadic.ofIntWithPrec (n / 2) m
  let qR := Dyadic.ofIntWithPrec (n / 2 + 1) m
  let z := Dyadic.ofOdd n m hn
  have hLm := denExp_ofIntWithPrec_le (n / 2) m
  have hRm := denExp_ofIntWithPrec_le (n / 2 + 1) m
  have hLR_sum : qL + qR = z := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
      Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, toRat_ofOdd]
    calc ((n / 2 : ℤ) : ℚ) * (2 : ℚ) ^ (-(m : ℤ)) + ((n / 2 + 1 : ℤ) : ℚ) * (2 : ℚ) ^ (-(m : ℤ))
      _ = (((n / 2 : ℤ) + (n / 2 + 1) : ℤ) : ℚ) * (2 : ℚ) ^ (-(m : ℤ)) := by push_cast; ring
      _ = (n : ℚ) * (2 : ℚ) ^ (-(m : ℤ)) := by rw [show n / 2 + (n / 2 + 1) = n by omega]
  have hsz : (sEval qL : SetTheory.Surreal.{u}) + sEval qR = sEval z :=
    (ih qL qR hLm hRm).symm.trans (congrArg sEval hLR_sum)
  have hqL_lt : (sEval qL : SetTheory.Surreal.{u}) < sEval (Dyadic.ofOdd n ((m : ℕ) + 1) hn) := by
    rw [sEval, sEval, SetTheory.Surreal.mk_lt_mk]
    have h := SetTheory.PGame.IsNumeric.moveLeft_lt
      ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}) (leftMoveOfOddSucc n m hn)
    rwa [moveLeft_ofOdd_succ] at h
  have hd_lt : (sEval (Dyadic.ofOdd n ((m : ℕ) + 1) hn) : SetTheory.Surreal.{u}) < sEval qR := by
    rw [sEval, sEval, SetTheory.Surreal.mk_lt_mk]
    have h := SetTheory.PGame.IsNumeric.lt_moveRight
      ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame : SetTheory.PGame.{u}) (rightMoveOfOddSucc n m hn)
    rwa [moveRight_ofOdd_succ] at h
  have hequiv : (z.toPGame : SetTheory.PGame.{u}).Equiv
      ((Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame + (Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame) := by
    refine SetTheory.PGame.IsNumeric.equiv_of_fits_of_not_fits
      (x := (Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame + (Dyadic.ofOdd n ((m : ℕ) + 1) hn).toPGame)
      (z := z.toPGame)
      (SetTheory.PGame.fits_iff.mpr
        ⟨SetTheory.PGame.forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩,
          SetTheory.PGame.forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩)
      (fun i hfit ↦ ?_) (fun j hfit ↦ ?_)
    · rw [SetTheory.PGame.add_moveLeft_inl, moveLeft_ofOdd_succ n m hn i,
        ← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_add]
      exact (add_lt_add_right hd_lt _).trans_eq hsz
    · rw [SetTheory.PGame.add_moveLeft_inr, moveLeft_ofOdd_succ n m hn i,
        ← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_add]
      exact ((add_lt_add_left hd_lt _).trans_eq (AddCommMagma.add_comm _ _)).trans_eq hsz
    · rw [SetTheory.PGame.add_moveRight_inl, moveRight_ofOdd_succ n m hn j,
        ← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_add]
      exact hsz.symm.trans_lt ((AddCommMagma.add_comm _ _).trans_lt (add_lt_add_right hqL_lt _))
    · rw [SetTheory.PGame.add_moveRight_inr, moveRight_ofOdd_succ n m hn j,
        ← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_add]
      exact hsz.symm.trans_lt (add_lt_add_left hqL_lt _)
    · have hmv : z.toPGame.moveLeft i = (qL + qL).toPGame := by
        cases m with
        | zero =>
          let a : ℕ := (n - 1).toNat
          have hn_a : n = ((a + 1 : ℕ) : ℤ) := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ n - 1); push_cast; omega
          have hn_succ : z.toPGame = (((a + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}) := by
            change (Dyadic.ofOdd n (Int.ofNat 0) hn).toPGame = _
            rw [toPGame_of_denExp_eq_zero (by rfl)]
            change (n : ℚ).num.toPGame = _; rw [Rat.num_intCast, hn_a]
          have hqLL : qL + qL = ((a : ℕ) : Dyadic) := by
            rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
              ← intCast_natCast_eq, Dyadic.toRat_intCast]
            have ha_eq : (a : ℤ) = 2 * (n / 2) := by omega
            push_cast [ha_eq]; norm_num; ring
          rw [SetTheory.PGame.moveLeft_of_eq_mk (hn_succ.trans (Int.toPGame_natCast_succ a))
            ((congrArg SetTheory.PGame.LeftMoves (hn_succ.trans (Int.toPGame_natCast_succ a))).trans
              (SetTheory.PGame.leftMoves_mk _ _ _ _)), hqLL, toPGame_natCast]
        | succ m' =>
          have hqLL : qL + qL = Dyadic.ofIntWithPrec (n / 2) m' := by
            rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
              Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
              show -(m' : ℤ) = -(((m' + 1 : ℕ) : ℤ)) + 1 by omega,
              zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]; ring
          have hzm' : z = Dyadic.ofOdd n ((m' : ℕ) + 1) hn := rfl
          rw [SetTheory.PGame.moveLeft_of_eq_mk
            ((congrArg toPGame hzm').trans (toPGame_ofOdd_succ n m' hn))
            ((congrArg SetTheory.PGame.LeftMoves
              ((congrArg toPGame hzm').trans (toPGame_ofOdd_succ n m' hn))).trans
              (SetTheory.PGame.leftMoves_mk _ _ _ _)), hqLL]
      have hlt := (SetTheory.PGame.fits_iff.mp hfit).1
        (SetTheory.PGame.toLeftMovesAdd.symm (Sum.inl (leftMoveOfOddSucc n m hn)))
      rw [hmv, SetTheory.PGame.add_moveLeft_inl, moveLeft_ofOdd_succ,
        ← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_add] at hlt
      exact (add_lt_add_right hqL_lt _).not_gt (hlt.trans_eq (ih qL qL hLm hLm))
    · cases m with
      | zero =>
        let a : ℕ := (n - 1).toNat
        have hn_a : n = ((a + 1 : ℕ) : ℤ) := by
          have := Int.toNat_of_nonneg (by omega : 0 ≤ n - 1); push_cast; omega
        have hn_succ : z.toPGame = (((a + 1 : ℕ) : ℤ).toPGame : SetTheory.PGame.{u}) := by
          change (Dyadic.ofOdd n (Int.ofNat 0) hn).toPGame = _
          rw [toPGame_of_denExp_eq_zero (by rfl)]
          change (n : ℚ).num.toPGame = _; rw [Rat.num_intCast, hn_a]
        exact PEmpty.elim (Equiv.cast ((congrArg SetTheory.PGame.RightMoves
          (hn_succ.trans (Int.toPGame_natCast_succ a))).trans
          (SetTheory.PGame.rightMoves_mk _ _ _ _)) j)
      | succ m' =>
        have hqRR : qR + qR = Dyadic.ofIntWithPrec (n / 2 + 1) m' := by
          rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
            Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
            show -(m' : ℤ) = -(((m' + 1 : ℕ) : ℤ)) + 1 by omega,
            zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]; ring
        have hzm' : z = Dyadic.ofOdd n ((m' : ℕ) + 1) hn := rfl
        have hmv : z.toPGame.moveRight j = (qR + qR).toPGame := by
          rw [SetTheory.PGame.moveRight_of_eq_mk
            ((congrArg toPGame hzm').trans (toPGame_ofOdd_succ n m' hn))
            ((congrArg SetTheory.PGame.RightMoves
              ((congrArg toPGame hzm').trans (toPGame_ofOdd_succ n m' hn))).trans
              (SetTheory.PGame.rightMoves_mk _ _ _ _)), hqRR]
        have hlt := (SetTheory.PGame.fits_iff.mp hfit).2
          (SetTheory.PGame.toRightMovesAdd.symm (Sum.inl (rightMoveOfOddSucc n (m' + 1) hn)))
        rw [hmv, SetTheory.PGame.add_moveRight_inl, moveRight_ofOdd_succ,
          ← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_add] at hlt
        exact (add_lt_add_right hd_lt _).not_gt ((ih qR qR hRm hRm).symm.trans_lt hlt)
  have hmk := (SetTheory.Surreal.mk_eq_mk.mpr hequiv).symm
  rwa [SetTheory.Surreal.mk_add] at hmk

private theorem sEval_add : ∀ k : ℕ, ∀ a b : Dyadic, a.denExp ≤ k → b.denExp ≤ k →
    (sEval (a + b) : SetTheory.Surreal.{u}) = sEval a + sEval b
  | 0, a, b, ha, hb => by
    have hEval (d : Dyadic) (hd : d.denExp ≤ 0) :
        (sEval d : SetTheory.Surreal.{u}) = (d.toRat.num : SetTheory.Surreal.{u}) :=
      (SetTheory.Surreal.mk_eq_mk.mpr
        (by rw [toPGame_of_denExp_eq_zero (Nat.eq_zero_of_le_zero hd)])).trans
        (Int.surrealMk_toPGame _)
    have hab0 := Nat.eq_zero_of_le_zero ((denExp_add_le a b).trans (max_le ha hb))
    rw [hEval a ha, hEval b hb, hEval (a + b) (Nat.le_zero.mpr hab0)]
    have hrat (d : Dyadic) (hd : d.denExp = 0) : d.toRat = (d.toRat.num : ℚ) := by
      have h := congrArg Dyadic.toRat (intCast_toRat_num_of_denExp_eq_zero hd)
      rwa [Dyadic.toRat_intCast, eq_comm] at h
    have hq : ((a + b).toRat.num : ℚ) = ((a.toRat.num + b.toRat.num : ℤ) : ℚ) :=
      calc ((a + b).toRat.num : ℚ)
        _ = (a + b).toRat := (hrat (a + b) hab0).symm
        _ = a.toRat + b.toRat := Dyadic.toRat_add a b
        _ = (a.toRat.num : ℚ) + (b.toRat.num : ℚ) :=
          congrArg₂ (· + ·) (hrat a (Nat.eq_zero_of_le_zero ha))
            (hrat b (Nat.eq_zero_of_le_zero hb))
        _ = ((a.toRat.num + b.toRat.num : ℤ) : ℚ) := (Int.cast_add _ _).symm
    rw [show (a + b).toRat.num = a.toRat.num + b.toRat.num from mod_cast hq, Int.cast_add]
  | m + 1, a, b, ha, hb => by
    have ih := sEval_add m
    have hDouble (d : Dyadic) (hd : d.denExp ≤ m + 1) :
        (sEval d : SetTheory.Surreal.{u}) + sEval d = sEval (d + d) := by
      by_cases hle : d.denExp ≤ m
      · exact (ih d d hle hle).symm
      · obtain ⟨n, hn, rfl⟩ := eq_ofOdd_of_denExp_eq_succ (d := d) (m := m) (by omega)
        have hdd (r : ℤ) (hr : r % 2 = 1) :
            Dyadic.ofOdd r ((m : ℕ) + 1) hr + Dyadic.ofOdd r ((m : ℕ) + 1) hr =
              Dyadic.ofOdd r m hr := by
          rw [← Dyadic.toRat_inj, Dyadic.toRat_add, toRat_ofOdd, toRat_ofOdd,
            show -(m : ℤ) = -(((m : ℕ) : ℤ) + 1) + 1 by omega,
            zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]; ring
        by_cases hn_pos : 0 < n
        · rw [hdd n hn]; exact sEval_ofOdd_succ_double ih n hn hn_pos
        · have hn' : (-n) % 2 = 1 := by omega
          have hp := sEval_ofOdd_succ_double ih (-n) hn' (by omega)
          have hneg1 : Dyadic.ofOdd (-n) ((m : ℕ) + 1) hn' = -Dyadic.ofOdd n ((m : ℕ) + 1) hn := by
            rw [Dyadic.neg_ofOdd]
          have hneg2 : Dyadic.ofOdd (-n) m hn' = -Dyadic.ofOdd n m hn := by rw [Dyadic.neg_ofOdd]
          rw [hneg1, hneg2, sEval_neg, sEval_neg, ← hdd n hn] at hp
          exact neg_inj.mp (by rw [neg_add, hp])
    symm; apply SetTheory.Surreal.eq_of_add_self_eq
    calc ((sEval a : SetTheory.Surreal.{u}) + sEval b) + (sEval a + sEval b)
      _ = (sEval a + sEval a) + (sEval b + sEval b) := by abel
      _ = sEval (a + a) + sEval (b + b) := by rw [hDouble a ha, hDouble b hb]
      _ = sEval ((a + a) + (b + b)) :=
        (ih (a + a) (b + b) (denExp_add_self_le ha) (denExp_add_self_le hb)).symm
      _ = sEval ((a + b) + (a + b)) := congrArg sEval (by abel)
      _ = sEval (a + b) + sEval (a + b) :=
        (hDouble (a + b) ((denExp_add_le a b).trans (max_le ha hb))).symm

/-- Canonical additive homomorphism embedding `Dyadic` into `SetTheory.Surreal.{u}` via
`d ↦ SetTheory.Surreal.mk d.toPGame`. -/
def toSurreal : Dyadic →+ SetTheory.Surreal.{u} where
  toFun d := SetTheory.Surreal.mk (d.toPGame : SetTheory.PGame.{u})
  map_zero' := (SetTheory.Surreal.mk_eq_mk.mpr (by rw [toPGame_zero])).trans
    SetTheory.Surreal.mk_zero
  map_add' a b := sEval_add (max a.denExp b.denExp) a b (le_max_left _ _) (le_max_right _ _)

theorem toSurreal_def (d : Dyadic) :
    (Dyadic.toSurreal d : SetTheory.Surreal.{u}) = SetTheory.Surreal.mk d.toPGame := by rfl

@[simp, grind =]
theorem surrealMk_toPGame (d : Dyadic) :
    SetTheory.Surreal.mk (d.toPGame : SetTheory.PGame.{u}) = Dyadic.toSurreal d := by rfl

@[simp, grind =]
theorem toSurreal_intCast (z : ℤ) :
    (Dyadic.toSurreal (z : Dyadic) : SetTheory.Surreal.{u}) = (z : SetTheory.Surreal.{u}) :=
  (SetTheory.Surreal.mk_eq_mk.mpr (by rw [toPGame_intCast])).trans (Int.surrealMk_toPGame z)

@[simp, grind =]
theorem toSurreal_natCast (n : ℕ) :
    (Dyadic.toSurreal (n : Dyadic) : SetTheory.Surreal.{u}) = (n : SetTheory.Surreal.{u}) := by
  rw [← intCast_natCast_eq, toSurreal_intCast, Int.cast_natCast]

@[simp, grind =]
theorem toSurreal_one : (Dyadic.toSurreal 1 : SetTheory.Surreal.{u}) = 1 := by
  rw [← intCast_one_eq, toSurreal_intCast, Int.cast_one]

/-- `Dyadic.toSurreal` sends `1 / 2` (`Dyadic.ofOdd 1 1 rfl`) to `SetTheory.Surreal.half`. -/
theorem toSurreal_half :
    (Dyadic.toSurreal (Dyadic.ofOdd 1 1 rfl) : SetTheory.Surreal.{u}) = SetTheory.Surreal.half :=
  SetTheory.Surreal.mk_eq_mk.mpr (by rw [toPGame_half])

/-- Canonical order embedding `Dyadic ↪o SetTheory.Surreal.{u}` induced by `Dyadic.toSurreal`. -/
def toSurrealOrderEmbedding : Dyadic ↪o SetTheory.Surreal.{u} :=
  OrderEmbedding.ofStrictMono Dyadic.toSurreal sEval_strictMono

theorem coe_toSurrealOrderEmbedding :
    (Dyadic.toSurrealOrderEmbedding : Dyadic → SetTheory.Surreal.{u}) = Dyadic.toSurreal := by rfl

@[simp, grind =]
theorem toSurrealOrderEmbedding_apply (d : Dyadic) :
    (Dyadic.toSurrealOrderEmbedding d : SetTheory.Surreal.{u}) = Dyadic.toSurreal d := by rfl

@[simp, grind =]
theorem toSurreal_le_iff {a b : Dyadic} :
    (Dyadic.toSurreal a : SetTheory.Surreal.{u}) ≤ Dyadic.toSurreal b ↔ a ≤ b :=
  toSurrealOrderEmbedding.le_iff_le

@[simp, grind =]
theorem toSurreal_lt_iff {a b : Dyadic} :
    (Dyadic.toSurreal a : SetTheory.Surreal.{u}) < Dyadic.toSurreal b ↔ a < b :=
  toSurrealOrderEmbedding.lt_iff_lt

/-- `Dyadic.toSurreal` is injective. -/
theorem toSurreal_injective :
    Function.Injective (Dyadic.toSurreal : Dyadic → SetTheory.Surreal.{u}) :=
  toSurrealOrderEmbedding.injective

@[simp, grind =]
theorem toSurreal_inj {a b : Dyadic} :
    (Dyadic.toSurreal a : SetTheory.Surreal.{u}) = Dyadic.toSurreal b ↔ a = b :=
  toSurreal_injective.eq_iff

@[simp, grind =]
theorem toPGame_le_iff {a b : Dyadic} :
    (a.toPGame : SetTheory.PGame.{u}) ≤ b.toPGame ↔ a ≤ b := by
  rw [← SetTheory.Surreal.mk_le_mk, surrealMk_toPGame, surrealMk_toPGame, toSurreal_le_iff]

@[simp, grind =]
theorem toPGame_lt_iff {a b : Dyadic} :
    (a.toPGame : SetTheory.PGame.{u}) < b.toPGame ↔ a < b := by
  rw [← SetTheory.Surreal.mk_lt_mk, surrealMk_toPGame, surrealMk_toPGame, toSurreal_lt_iff]

@[simp, grind =]
theorem toPGame_equiv_iff {a b : Dyadic} :
    (a.toPGame : SetTheory.PGame.{u}).Equiv b.toPGame ↔ a = b := by
  rw [← SetTheory.Surreal.mk_eq_mk, surrealMk_toPGame, surrealMk_toPGame, toSurreal_inj]

/-- Disjunctive sum `a.toPGame + b.toPGame` is Conway-equivalent to `(a + b).toPGame`. -/
theorem toPGame_add_equiv (a b : Dyadic) :
    (a.toPGame + b.toPGame : SetTheory.PGame.{u}).Equiv (a + b).toPGame := by
  rw [← SetTheory.Surreal.mk_eq_mk, SetTheory.Surreal.mk_add, surrealMk_toPGame,
    surrealMk_toPGame, surrealMk_toPGame, map_add]

/-! ### 3. Exact `2 ^ b` finite level sets of canonical dyadic forms -/

private def posSliceElem (q j r : ℕ) : Dyadic :=
  Dyadic.ofOdd ((2 * (q * 2 ^ j + r) + 1 : ℕ) : ℤ) (Int.ofNat (j + 1)) (by omega)

private def posSlice (m j : ℕ) : Finset Dyadic :=
  (Finset.range (2 ^ j)).image (posSliceElem (m - (j + 1)) j)

private def birthdaySlice (m j : ℕ) : Finset Dyadic :=
  posSlice m j ∪ (posSlice m j).image Neg.neg

/-- The finite set of all dyadic rationals `d : Dyadic` of surreal birthday `b`. -/
def finsetOfSurrealBirthday : ℕ → Finset Dyadic
  | 0 => {0}
  | m + 1 =>
    {((m + 1 : ℕ) : Dyadic), -((m + 1 : ℕ) : Dyadic)} ∪ (Finset.range m).biUnion (birthdaySlice m)

@[simp, grind =]
theorem finsetOfSurrealBirthday_zero : finsetOfSurrealBirthday 0 = ({0} : Finset Dyadic) := by rfl

private theorem posSliceElem_inj (q j : ℕ) : Function.Injective (posSliceElem q j) := by
  intro r₁ r₂ h
  have hq := congrArg Dyadic.toRat h
  simp only [posSliceElem, toRat_ofOdd] at hq
  have hz : ((2 * (q * 2 ^ j + r₁) + 1 : ℕ) : ℤ) = ((2 * (q * 2 ^ j + r₂) + 1 : ℕ) : ℤ) := by
    exact_mod_cast mul_right_cancel₀
      (zpow_ne_zero (-(Int.ofNat (j + 1))) (by norm_num : (2 : ℚ) ≠ 0)) hq
  omega

private theorem posSliceElem_pos (q j r : ℕ) : 0 < (posSliceElem q j r).toRat := by
  rw [posSliceElem, toRat_ofOdd]
  exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (zpow_pos (by norm_num : (0 : ℚ) < 2) _)

private theorem denExp_mem_birthdaySlice {m j : ℕ} {d : Dyadic} (hd : d ∈ birthdaySlice m j) :
    d.denExp = j + 1 := by
  rcases Finset.mem_union.mp hd with h | h
  · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; rfl
  · rcases Finset.mem_image.mp h with ⟨_, hx, rfl⟩
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; rw [denExp_neg]; rfl

/-- Membership in `Dyadic.finsetOfSurrealBirthday b` holds if and only if
`d.surrealBirthday = b`. -/
@[simp, grind =]
theorem mem_finsetOfSurrealBirthday {d : Dyadic} {b : ℕ} :
    d ∈ finsetOfSurrealBirthday b ↔ d.surrealBirthday = b := by
  cases b with
  | zero => simp [finsetOfSurrealBirthday]
  | succ m =>
    change d ∈ ({((m + 1 : ℕ) : Dyadic), -((m + 1 : ℕ) : Dyadic)} ∪
      (Finset.range m).biUnion (birthdaySlice m)) ↔ d.surrealBirthday = m + 1
    refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
    · rcases Finset.mem_union.mp hd with hint | hfrac
      · rcases Finset.mem_insert.mp hint with rfl | hneg
        · exact surrealBirthday_natCast (m + 1)
        · rw [Finset.mem_singleton.mp hneg, surrealBirthday_neg, surrealBirthday_natCast]
      · obtain ⟨j, hj_mem, hdj⟩ := Finset.mem_biUnion.mp hfrac
        have hj : j < m := Finset.mem_range.mp hj_mem
        have hpos_bday (r : ℕ) (hr : r < 2 ^ j) :
            (posSliceElem (m - (j + 1)) j r).surrealBirthday = m + 1 := by
          rw [posSliceElem, surrealBirthday_def]
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Int.natAbs_natCast]
          have hdiv : (2 * ((m - (j + 1)) * 2 ^ j + r) + 1) / 2 ^ (j + 1) = m - (j + 1) := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul,
              show (2 * ((m - (j + 1)) * 2 ^ j + r) + 1) / 2 = (m - (j + 1)) * 2 ^ j + r by omega,
              Nat.mul_comm _ (2 ^ j), Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hr,
              add_zero]
          rw [hdiv]; omega
        rcases Finset.mem_union.mp hdj with hp | hn
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
          exact hpos_bday r (Finset.mem_range.mp hr)
        · obtain ⟨_, hx, rfl⟩ := Finset.mem_image.mp hn
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          rw [surrealBirthday_neg]; exact hpos_bday r (Finset.mem_range.mp hr)
    · by_cases hd0 : d.denExp = 0
      · refine Finset.mem_union_left _ ?_
        have hnum := (surrealBirthday_of_denExp_eq_zero hd0).symm.trans hd
        have hcast := intCast_toRat_num_of_denExp_eq_zero hd0
        rcases Int.natAbs_eq d.toRat.num with hz | hz
        · rw [hnum] at hz; rw [← hcast, hz, intCast_natCast_eq]; exact Finset.mem_insert_self _ _
        · rw [hnum] at hz
          have hneg_cast : ((d.toRat.num : ℤ) : Dyadic) = -((m + 1 : ℕ) : Dyadic) := by
            rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast, Dyadic.toRat_neg, Dyadic.toRat_natCast,
              hz, Int.cast_neg, Int.cast_natCast]
          rw [← hcast, hneg_cast]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hd0
        obtain ⟨n, hn, rfl⟩ := eq_ofOdd_of_denExp_eq_succ hj_eq
        change (Dyadic.ofOdd n (Int.ofNat (j + 1)) hn).surrealBirthday = m + 1 at hd
        rw [surrealBirthday_def] at hd
        simp only [Nat.add_one_ne_zero, ↓reduceIte] at hd
        generalize hq0 : n.natAbs / 2 ^ (j + 1) = q0 at hd
        have hj_lt : j < m := by omega
        let q := m - (j + 1)
        have hq : n.natAbs / 2 ^ (j + 1) = q := by rw [hq0]; omega
        let t := n.natAbs / 2
        have hna : n.natAbs = 2 * t + 1 := by omega
        have ht_div : t / 2 ^ j = q := by
          rw [← hq, hna, pow_succ', ← Nat.div_div_eq_div_mul, show (2 * t + 1) / 2 = t by omega]
        let r := t % 2 ^ j
        have hr_lt : r < 2 ^ j := Nat.mod_lt t (Nat.two_pow_pos j)
        have ht_eq : t = q * 2 ^ j + r := by
          have hdm := (Nat.div_add_mod t (2 ^ j)).symm
          rwa [ht_div, Nat.mul_comm] at hdm
        refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
        by_cases hn_nn : 0 ≤ n
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩)
          have hn_val : ((2 * (q * 2 ^ j + r) + 1 : ℕ) : ℤ) = n := by omega
          rw [← Dyadic.toRat_inj, posSliceElem, toRat_ofOdd, toRat_ofOdd, hn_val]; rfl
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨posSliceElem q j r, Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr_lt, rfl⟩, ?_⟩)
          have hn_val : -((2 * (q * 2 ^ j + r) + 1 : ℕ) : ℤ) = n := by omega
          rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, posSliceElem, toRat_ofOdd, toRat_ofOdd,
            ← hn_val, Int.cast_neg]
          change -(_ * (2 : ℚ) ^ (-(((j : ℕ) + 1 : ℤ)))) = _; ring

/-- There are exactly `2 ^ b` canonical dyadic rationals of surreal birthday `b`. -/
@[simp, grind =]
theorem card_finsetOfSurrealBirthday (b : ℕ) : (finsetOfSurrealBirthday b).card = 2 ^ b := by
  cases b with
  | zero => rfl
  | succ m =>
    change ({((m + 1 : ℕ) : Dyadic), -((m + 1 : ℕ) : Dyadic)} ∪
      (Finset.range m).biUnion (birthdaySlice m)).card = 2 ^ (m + 1)
    have hdisj_top : Disjoint ({((m + 1 : ℕ) : Dyadic), -((m + 1 : ℕ) : Dyadic)} : Finset Dyadic)
        ((Finset.range m).biUnion (birthdaySlice m)) := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hx0 : x.denExp = 0 := by
        rcases Finset.mem_insert.mp hx₁ with rfl | hx_neg
        · exact denExp_natCast (m + 1)
        · rw [Finset.mem_singleton.mp hx_neg, denExp_neg, denExp_natCast]
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx₂
      have := denExp_mem_birthdaySlice hxj; omega
    have hcard_pair :
        ({((m + 1 : ℕ) : Dyadic), -((m + 1 : ℕ) : Dyadic)} : Finset Dyadic).card = 2 := by
      refine Finset.card_pair fun h ↦ ?_
      have hq := congrArg Dyadic.toRat h
      rw [Dyadic.toRat_natCast, Dyadic.toRat_neg, Dyadic.toRat_natCast] at hq
      have : (m + 1 : ℤ) = -(m + 1 : ℤ) := by exact_mod_cast hq
      omega
    have hcard_slice (j : ℕ) : (birthdaySlice m j).card = 2 ^ (j + 1) := by
      have hdisj_pm : Disjoint (posSlice m j) ((posSlice m j).image Neg.neg) := by
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨_, hy, hxy⟩ := Finset.mem_image.mp hx₂
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hy
        have hp1 := posSliceElem_pos (m - (j + 1)) j r₁
        have hp2 := posSliceElem_pos (m - (j + 1)) j r₂
        have hq := congrArg Dyadic.toRat hxy
        rw [Dyadic.toRat_neg] at hq
        exact (neg_neg_of_pos hp2).not_gt (hq ▸ hp1)
      have hc_pos : (posSlice m j).card = 2 ^ j := by
        rw [posSlice, Finset.card_image_of_injective _ (posSliceElem_inj _ j), Finset.card_range]
      rw [birthdaySlice, Finset.card_union_of_disjoint hdisj_pm,
        Finset.card_image_of_injective _ neg_injective, hc_pos, pow_succ]; omega
    have hpw : (Finset.range m : Set ℕ).PairwiseDisjoint (birthdaySlice m) :=
      fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne (Nat.succ.inj ((denExp_mem_birthdaySlice hx₁).symm.trans
          (denExp_mem_birthdaySlice hx₂)))
    rw [Finset.card_union_of_disjoint hdisj_top, hcard_pair, Finset.card_biUnion hpw]
    simp only [hcard_slice]
    have hsum : ∀ k : ℕ, 2 + ∑ j ∈ Finset.range k, 2 ^ (j + 1) = 2 ^ (k + 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← Nat.add_assoc, ih, pow_succ' 2 (k + 1)]; omega
    exact hsum m

/-- The finite set of all dyadic rationals `d : Dyadic` of surreal birthday at most `b`. -/
def finsetOfSurrealBirthdayLE (b : ℕ) : Finset Dyadic :=
  (Finset.range (b + 1)).biUnion finsetOfSurrealBirthday

theorem finsetOfSurrealBirthdayLE_def (b : ℕ) :
    finsetOfSurrealBirthdayLE b = (Finset.range (b + 1)).biUnion finsetOfSurrealBirthday := by rfl

@[simp, grind =]
theorem mem_finsetOfSurrealBirthdayLE {d : Dyadic} {b : ℕ} :
    d ∈ finsetOfSurrealBirthdayLE b ↔ d.surrealBirthday ≤ b := by
  rw [finsetOfSurrealBirthdayLE_def, Finset.mem_biUnion]
  simp only [Finset.mem_range, Nat.lt_succ_iff, mem_finsetOfSurrealBirthday]
  exact ⟨fun ⟨k, hk, hdk⟩ ↦ hdk ▸ hk, fun h ↦ ⟨d.surrealBirthday, h, rfl⟩⟩

/-- There are `2 ^ (b + 1) - 1` canonical dyadic rationals of surreal birthday at most `b`. -/
@[simp, grind =]
theorem card_finsetOfSurrealBirthdayLE (b : ℕ) :
    (finsetOfSurrealBirthdayLE b).card = 2 ^ (b + 1) - 1 := by
  have hpw : (Finset.range (b + 1) : Set ℕ).PairwiseDisjoint finsetOfSurrealBirthday :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun d hdi hdj ↦
      hij ((mem_finsetOfSurrealBirthday.mp hdi).symm.trans (mem_finsetOfSurrealBirthday.mp hdj))
  rw [finsetOfSurrealBirthdayLE_def, Finset.card_biUnion hpw]
  clear hpw
  simp only [card_finsetOfSurrealBirthday]
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    rw [pow_succ' 2 (k + 1)]; omega

private theorem toRat_shiftRight_one (x : Dyadic) : (x.shiftRight 1).toRat = x.toRat / 2 := by
  cases x with
  | zero => simp [Dyadic.shiftRight]
  | ofOdd n k hn =>
    change (Dyadic.ofOdd n (k + 1) hn).toRat = _
    rw [toRat_ofOdd, toRat_ofOdd, show -(k + 1) = -k + (-1 : ℤ) by omega,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num; ring

end Dyadic

/-! ### 4. Short Surreal Representation Theorem -/

namespace SetTheory.PGame

private theorem exists_dyadic_strict_between {ιL ιR : Type u} [Finite ιL] [Finite ιR]
    (l : ιL → Dyadic) (r : ιR → Dyadic) (hlr : ∀ i j, l i < r j) :
    ∃ d : Dyadic, (∀ i, l i < d) ∧ (∀ j, d < r j) := by
  classical
  let _ : Fintype ιL := Fintype.ofFinite ιL
  let _ : Fintype ιR := Fintype.ofFinite ιR
  by_cases hL : Nonempty ιL
  · have hLs : (Finset.univ.image l).Nonempty := by simp [Finset.univ_nonempty_iff.mpr hL]
    by_cases hR : Nonempty ιR
    · have hRs : (Finset.univ.image r).Nonempty := by simp [Finset.univ_nonempty_iff.mpr hR]
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.max'_mem _ hLs)
      obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hRs)
      have hLR : (l i₀).toRat < (r j₀).toRat := Dyadic.toRat_lt_toRat_iff.mpr (hlr i₀ j₀)
      let m := (l i₀ + r j₀).shiftRight 1
      have hm_rat : m.toRat = ((l i₀).toRat + (r j₀).toRat) / 2 := by
        rw [Dyadic.toRat_shiftRight_one, Dyadic.toRat_add]
      have hLm : l i₀ < m := Dyadic.toRat_lt_toRat_iff.mp (by
        rw [hm_rat, lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
        exact (mul_two _).trans_lt (add_lt_add_right hLR _))
      have hmR : m < r j₀ := Dyadic.toRat_lt_toRat_iff.mp (by
        rw [hm_rat, div_lt_iff₀ (by norm_num : (0 : ℚ) < 2)]
        exact (add_lt_add_left hLR _).trans_eq (mul_two _).symm)
      exact ⟨m, fun i ↦
          (Finset.le_max' _ _ (Finset.mem_image_of_mem l (Finset.mem_univ i))).trans_lt
            (hi₀ ▸ hLm),
        fun j ↦ (hj₀ ▸ hmR).trans_le
          (Finset.min'_le _ _ (Finset.mem_image_of_mem r (Finset.mem_univ j)))⟩
    · let L := (Finset.univ.image l).max' hLs
      have hL1 : L < L + 1 := Dyadic.toRat_lt_toRat_iff.mp (by
        rw [Dyadic.toRat_add, show (1 : Dyadic).toRat = 1 from rfl]; exact lt_add_one _)
      exact ⟨L + 1, fun i ↦
        (Finset.le_max' _ _ (Finset.mem_image_of_mem l (Finset.mem_univ i))).trans_lt hL1,
        fun j ↦ (hR ⟨j⟩).elim⟩
  · by_cases hR : Nonempty ιR
    · have hRs : (Finset.univ.image r).Nonempty := by simp [Finset.univ_nonempty_iff.mpr hR]
      let R := (Finset.univ.image r).min' hRs
      have hR1 : R + (-1) < R := Dyadic.toRat_lt_toRat_iff.mp (by
        rw [Dyadic.toRat_add, Dyadic.toRat_neg, show (1 : Dyadic).toRat = 1 from rfl]
        exact add_neg_lt_iff_lt_add.mpr (lt_add_one _))
      exact ⟨R + (-1), fun i ↦ (hL ⟨i⟩).elim,
        fun j ↦ hR1.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem r (Finset.mem_univ j)))⟩
    · exact ⟨0, fun i ↦ (hL ⟨i⟩).elim, fun j ↦ (hR ⟨j⟩).elim⟩

/-- **Short Surreal Representation Theorem.** Every short numeric pre-game `x` is Conway-equivalent
to `d.toPGame` for a unique dyadic rational `d : Dyadic`. -/
theorem IsShort.existsUnique_dyadic_equiv (x : PGame.{u}) [IsShort x] [IsNumeric x] :
    ∃! d : Dyadic, (d.toPGame : PGame.{u}).Equiv x := by
  suffices ∀ y : PGame.{u}, IsShort y → IsNumeric y →
      ∃ d : Dyadic, (d.toPGame : PGame.{u}).Equiv y by
    obtain ⟨d, hd⟩ := this x inferInstance inferInstance
    exact ⟨d, hd, fun d' hd' ↦ Dyadic.toPGame_equiv_iff.mp (hd'.trans hd.symm)⟩
  intro y₀
  refine Subsequent.induction y₀ fun y ih hy_short hy_num ↦ ?_
  classical
  let l : y.LeftMoves → Dyadic := fun i ↦
    (ih (y.moveLeft i) (Subsequent.moveLeft y i)
      (@IsShort.moveLeft y hy_short i) (@IsNumeric.moveLeft y hy_num i)).choose
  have hl (i : y.LeftMoves) : ((l i).toPGame : PGame.{u}).Equiv (y.moveLeft i) :=
    (ih (y.moveLeft i) (Subsequent.moveLeft y i)
      (@IsShort.moveLeft y hy_short i) (@IsNumeric.moveLeft y hy_num i)).choose_spec
  let r : y.RightMoves → Dyadic := fun j ↦
    (ih (y.moveRight j) (Subsequent.moveRight y j)
      (@IsShort.moveRight y hy_short j) (@IsNumeric.moveRight y hy_num j)).choose
  have hr (j : y.RightMoves) : ((r j).toPGame : PGame.{u}).Equiv (y.moveRight j) :=
    (ih (y.moveRight j) (Subsequent.moveRight y j)
      (@IsShort.moveRight y hy_short j) (@IsNumeric.moveRight y hy_num j)).choose_spec
  have hlr (i : y.LeftMoves) (j : y.RightMoves) : l i < r j :=
    Dyadic.toPGame_lt_iff.mp (((hl i).lt_congr (hr j)).mpr
      (@IsNumeric.moveLeft_lt_moveRight y hy_num i j))
  have hfit_iff (d : Dyadic) : (d.toPGame : PGame.{u}).Fits y ↔
      (∀ i, l i < d) ∧ (∀ j, d < r j) := by
    rw [fits_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦
        ⟨fun i ↦ Dyadic.toPGame_lt_iff.mp (((hl i).symm.lt_congr (Equiv.refl _)).mp (h1 i)),
          fun j ↦ Dyadic.toPGame_lt_iff.mp (((Equiv.refl _).lt_congr (hr j).symm).mp (h2 j))⟩,
      fun ⟨h1, h2⟩ ↦
        ⟨fun i ↦ ((hl i).lt_congr (Equiv.refl _)).mp (Dyadic.toPGame_lt_iff.mpr (h1 i)),
          fun j ↦ ((Equiv.refl _).lt_congr (hr j)).mp (Dyadic.toPGame_lt_iff.mpr (h2 j))⟩⟩
  have _ : Finite y.LeftMoves := @IsShort.finite_leftMoves y hy_short
  have _ : Finite y.RightMoves := @IsShort.finite_rightMoves y hy_short
  obtain ⟨d₀, hd₀⟩ := exists_dyadic_strict_between l r hlr
  have hex : ∃ b : ℕ, ∃ d : Dyadic, d.surrealBirthday = b ∧ (d.toPGame : PGame.{u}).Fits y :=
    ⟨d₀.surrealBirthday, d₀, rfl, (hfit_iff d₀).mpr hd₀⟩
  obtain ⟨d, hd_bday, hd_fits⟩ := Nat.find_spec hex
  have hnot_opt (w : PGame.{u}) (hw : IsOption w d.toPGame) : ¬ w.Fits y := by
    intro hwf
    obtain ⟨d', hd'⟩ := Dyadic.exists_toPGame_eq_of_isOption hw
    have hb_lt : (d'.surrealBirthday : Ordinal.{u}) < (d.surrealBirthday : Ordinal.{u}) := by
      rw [← Dyadic.birthday_toPGame, ← Dyadic.birthday_toPGame, hd']
      exact hw.birthday_lt
    exact Nat.find_min hex (hd_bday ▸ Nat.cast_lt.mp hb_lt) ⟨d', rfl, hd'.symm ▸ hwf⟩
  exact ⟨d, @IsNumeric.equiv_of_fits_of_not_fits y d.toPGame hy_num inferInstance hd_fits
    (fun i ↦ hnot_opt _ (isOption_moveLeft _ i)) (fun j ↦ hnot_opt _ (isOption_moveRight _ j))⟩

/-- The unique canonical dyadic rational `d : Dyadic` whose pre-game `d.toPGame` is
Conway-equivalent to a short numeric pre-game `x`. -/
def IsShort.toDyadic (x : PGame.{u}) [IsShort x] [IsNumeric x] : Dyadic :=
  (IsShort.existsUnique_dyadic_equiv x).choose

theorem IsShort.toDyadic_def (x : PGame.{u}) [IsShort x] [IsNumeric x] :
    IsShort.toDyadic x = (IsShort.existsUnique_dyadic_equiv x).choose := by rfl

/-- `(IsShort.toDyadic x).toPGame` is Conway-equivalent to `x`. -/
@[simp]
theorem toPGame_toDyadic_equiv (x : PGame.{u}) [IsShort x] [IsNumeric x] :
    ((IsShort.toDyadic x).toPGame : PGame.{u}).Equiv x :=
  (IsShort.existsUnique_dyadic_equiv x).choose_spec.1

@[simp, grind =]
theorem toSurreal_toDyadic (x : PGame.{u}) [IsShort x] [IsNumeric x] :
    (Dyadic.toSurreal (IsShort.toDyadic x) : Surreal.{u}) = Surreal.mk x := by
  rw [← Dyadic.surrealMk_toPGame, Surreal.mk_eq_mk]; exact toPGame_toDyadic_equiv x

/-- `IsShort.toDyadic x = d` holds if and only if `(d.toPGame).Equiv x`. -/
theorem IsShort.toDyadic_eq_iff {x : PGame.{u}} [IsShort x] [IsNumeric x] {d : Dyadic} :
    IsShort.toDyadic x = d ↔ (d.toPGame : PGame.{u}).Equiv x :=
  ⟨fun h ↦ h ▸ toPGame_toDyadic_equiv x,
    fun h ↦ ((IsShort.existsUnique_dyadic_equiv x).choose_spec.2 d h).symm⟩

@[simp, grind =]
theorem IsShort.toDyadic_toPGame (d : Dyadic) :
    IsShort.toDyadic (d.toPGame : PGame.{u}) = d :=
  IsShort.toDyadic_eq_iff.mpr (Equiv.refl _)

end SetTheory.PGame

end
