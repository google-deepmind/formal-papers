module

public import PaperLib.SetTheory.Game.Surreal

import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Canonical Integer Pre-Games

This module constructs canonical combinatorial pre-game representatives `SetTheory.PGame.natToPGame`
and `SetTheory.PGame.intToPGame` for natural numbers and integers, establishes their move APIs,
shortness, numericity, exact ordinal birthdays, comparison with `Ordinal.toPGame`, order
characterizations, and additive equivalence.

## Main declarations

- `SetTheory.PGame.natToPGame`, `SetTheory.PGame.natToPGame_zero`,
  `SetTheory.PGame.natToPGame_one`, `SetTheory.PGame.natToPGame_succ`,
  `SetTheory.PGame.instIsShortNatToPGame`, `SetTheory.PGame.instIsNumericNatToPGame`,
  `SetTheory.PGame.birthday_natToPGame`, `SetTheory.PGame.natToPGame_equiv_toPGame`,
  `SetTheory.PGame.natToPGame_le_iff`, `SetTheory.PGame.natToPGame_lt_iff`,
  `SetTheory.PGame.natToPGame_add_equiv`: canonical natural-number pre-games.
- `SetTheory.PGame.intToPGame`, `SetTheory.PGame.intToPGame_ofNat`,
  `SetTheory.PGame.intToPGame_zero`, `SetTheory.PGame.intToPGame_one`,
  `SetTheory.PGame.intToPGame_neg`, `SetTheory.PGame.instIsShortIntToPGame`,
  `SetTheory.PGame.instIsNumericIntToPGame`, `SetTheory.PGame.birthday_intToPGame`,
  `SetTheory.PGame.intToPGame_le_iff`, `SetTheory.PGame.intToPGame_lt_iff`,
  `SetTheory.PGame.intToPGame_equiv_iff`, `SetTheory.PGame.intToPGame_add_equiv`: canonical
  integer pre-games and their ordered additive group equivalence.

## References

* Alexander Clow, Neil McKay, *Ordinal Sums of Numbers*, arXiv:2305.16516 (2023) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

universe u

namespace SetTheory.PGame

/-- The canonical pre-game representative of a natural number `n`, defined recursively by
`0 ↦ 0` and `n + 1 ↦ {natToPGame n | }`. -/
@[expose] def natToPGame : ℕ → PGame.{u}
  | 0 => 0
  | n + 1 => mk PUnit PEmpty (fun _ ↦ natToPGame n) PEmpty.elim

/-- `natToPGame 0` is the zero pre-game `0`. -/
@[simp, grind =]
theorem natToPGame_zero : (natToPGame 0 : PGame.{u}) = 0 := rfl

/-- `natToPGame 1` is the unit pre-game `1`. -/
@[simp, grind =]
theorem natToPGame_one : (natToPGame 1 : PGame.{u}) = 1 := rfl

/-- Successor unfolding equation for `natToPGame`. -/
theorem natToPGame_succ (n : ℕ) :
    (natToPGame (n + 1) : PGame.{u}) = mk PUnit PEmpty (fun _ ↦ natToPGame n) PEmpty.elim := rfl

/-- Left has a unique move from `natToPGame (n + 1)`. -/
@[simp, grind =]
theorem leftMoves_natToPGame_succ (n : ℕ) :
    (natToPGame (n + 1) : PGame.{u}).LeftMoves = PUnit := rfl

/-- Right has no moves from `natToPGame n`. -/
@[simp, grind =]
theorem rightMoves_natToPGame (n : ℕ) :
    (natToPGame n : PGame.{u}).RightMoves = PEmpty := by
  cases n <;> rfl

/-- Right has no legal moves from `natToPGame n`. -/
instance instIsEmptyRightMovesNatToPGame (n : ℕ) :
    IsEmpty (natToPGame n : PGame.{u}).RightMoves := by
  rw [rightMoves_natToPGame]
  infer_instance

/-- Left has a unique move from `natToPGame (n + 1)`. -/
instance instUniqueLeftMovesNatToPGameSucc (n : ℕ) :
    Unique (natToPGame (n + 1) : PGame.{u}).LeftMoves :=
  inferInstanceAs (Unique PUnit)

/-- Every Left move from `natToPGame (n + 1)` leads to `natToPGame n`. -/
@[simp, grind =]
theorem natToPGame_succ_moveLeft (n : ℕ) (i : (natToPGame (n + 1) : PGame.{u}).LeftMoves) :
    (natToPGame (n + 1) : PGame.{u}).moveLeft i = natToPGame n := rfl

/-- Every canonical natural-number pre-game `natToPGame n` is short. -/
instance instIsShortNatToPGame (n : ℕ) : IsShort (natToPGame n : PGame.{u}) := by
  induction n with
  | zero => exact instIsShortZero
  | succ n ih =>
    exact IsShort.mk (fun i ↦ by rw [natToPGame_succ_moveLeft]; exact ih) isEmptyElim

/-- Every canonical natural-number pre-game `natToPGame n` is numeric. -/
instance instIsNumericNatToPGame (n : ℕ) : IsNumeric (natToPGame n : PGame.{u}) := by
  induction n with
  | zero => exact instIsNumericZero
  | succ n ih =>
    exact IsNumeric.mk (fun _ j ↦ j.elim)
      (fun i ↦ by rw [natToPGame_succ_moveLeft]; exact ih) isEmptyElim

/-- The ordinal birthday of `natToPGame n` equals `n`. -/
@[simp, grind =]
theorem birthday_natToPGame (n : ℕ) : (natToPGame n : PGame.{u}).birthday = n := by
  induction n with
  | zero => simp [natToPGame_zero]
  | succ n ih =>
    refine le_antisymm (birthday_le_iff.mpr ⟨fun i ↦ ?_, isEmptyElim⟩) ?_
    · rw [natToPGame_succ_moveLeft, ih]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self n)
    · have hlt : (n : Ordinal.{u}) < (natToPGame (n + 1) : PGame.{u}).birthday :=
        lt_birthday_iff.mpr (Or.inl ⟨default, by rw [natToPGame_succ_moveLeft, ih]⟩)
      simpa only [Nat.cast_add, Nat.cast_one] using Order.add_one_le_iff.mpr hlt

/-- The canonical natural pre-game `natToPGame n` is Conway-equivalent to `(n : Ordinal).toPGame`.
-/
theorem natToPGame_equiv_toPGame (n : ℕ) :
    (natToPGame n : PGame.{u}).Equiv (n : Ordinal.{u}).toPGame := by
  induction n with
  | zero =>
    rw [natToPGame_zero, Nat.cast_zero]
    exact Ordinal.toPGameZeroRelabelling.symm.equiv
  | succ n ih =>
    refine equiv_iff_le_and_ge.mpr ⟨IsNumeric.le_iff_forall_lt.mpr ⟨fun i ↦ ?_, isEmptyElim⟩,
      IsNumeric.le_iff_forall_lt.mpr ⟨fun i ↦ ?_, isEmptyElim⟩⟩
    · rw [natToPGame_succ_moveLeft]
      exact (ih.lt_congr (Equiv.refl _)).mpr
        (Ordinal.toPGame_lt_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
    · rw [Ordinal.toPGame_moveLeft']
      have hi : (Ordinal.toLeftMovesToPGame ((n + 1 : ℕ) : Ordinal.{u}) i).val <
          (n : Ordinal.{u}) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          Set.mem_Iio.mp (Ordinal.toLeftMovesToPGame ((n + 1 : ℕ) : Ordinal.{u}) i).property
      have hle : (Ordinal.toLeftMovesToPGame ((n + 1 : ℕ) : Ordinal.{u}) i).val ≤
          (n : Ordinal.{u}) :=
        Order.lt_add_one_iff.mp hi
      have hle_pg : (Ordinal.toLeftMovesToPGame ((n + 1 : ℕ) : Ordinal.{u}) i).val.toPGame ≤
          natToPGame n :=
        (Ordinal.toPGame_le_iff.mpr hle).trans ih.ge
      have hlt_pg : (natToPGame n : PGame.{u}) < natToPGame (n + 1) := by
        simpa only [natToPGame_succ_moveLeft] using IsNumeric.moveLeft_lt (natToPGame (n + 1))
          (default : (natToPGame (n + 1) : PGame.{u}).LeftMoves)
      exact hle_pg.trans_lt hlt_pg

/-- `natToPGame` preserves and reflects `≤`. -/
@[simp, grind =]
theorem natToPGame_le_iff {m n : ℕ} :
    (natToPGame m : PGame.{u}) ≤ natToPGame n ↔ m ≤ n := by
  have heq := (natToPGame_equiv_toPGame m).le_congr (natToPGame_equiv_toPGame n)
  exact heq.trans (Ordinal.toPGame_le_iff.trans Nat.cast_le)

/-- `natToPGame` preserves and reflects `<`. -/
@[simp, grind =]
theorem natToPGame_lt_iff {m n : ℕ} :
    (natToPGame m : PGame.{u}) < natToPGame n ↔ m < n := by
  rw [lt_iff_le_not_ge, natToPGame_le_iff, natToPGame_le_iff, Nat.lt_iff_le_and_not_ge]

/-- Addition of natural numbers matches disjunctive sum of canonical natural pre-games up to
Conway equivalence. -/
theorem natToPGame_add_equiv (m n : ℕ) :
    (natToPGame (m + n) : PGame.{u}).Equiv (natToPGame m + natToPGame n) := by
  suffices ∀ k m n : ℕ, m + n = k →
      (natToPGame (m + n) : PGame.{u}).Equiv (natToPGame m + natToPGame n) from
    this (m + n) m n rfl
  intro k
  induction k with
  | zero =>
    intro m n h
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    rw [Nat.add_zero, natToPGame_zero]
    exact (add_zero_equiv (0 : PGame.{u})).symm
  | succ k ih =>
    intro m n h
    have hmR : IsEmpty (natToPGame m : PGame.{u}).RightMoves := instIsEmptyRightMovesNatToPGame m
    have hnR : IsEmpty (natToPGame n : PGame.{u}).RightMoves := instIsEmptyRightMovesNatToPGame n
    refine equiv_iff_le_and_ge.mpr ⟨IsNumeric.le_iff_forall_lt.mpr ⟨fun i ↦ ?_, ?_⟩,
      IsNumeric.le_iff_forall_lt.mpr ⟨forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩,
        isEmptyElim⟩⟩
    · have hi : (natToPGame (m + n) : PGame.{u}).moveLeft i = natToPGame k := by
        have h' : natToPGame (m + n) = natToPGame (k + 1) := congrArg natToPGame h
        exact moveLeft_of_eq_mk (congrArg natToPGame h) (congrArg LeftMoves h') i
      rw [hi]
      rcases m with _ | m
      · rcases n with _ | n
        · simp at h
        · have hn : 0 + n = k := by omega
          have heq := ih 0 n hn
          rw [Nat.zero_add] at heq
          have hlt : (natToPGame n : PGame.{u}) < natToPGame (n + 1) :=
            natToPGame_lt_iff.mpr (Nat.lt_succ_self n)
          have h0' : (natToPGame 0 + natToPGame (n + 1) : PGame.{u}).Equiv
              (natToPGame (n + 1)) := by
            rw [natToPGame_zero]
            exact zero_add_equiv (natToPGame (n + 1))
          have hlt' : (natToPGame n : PGame.{u}) < natToPGame 0 + natToPGame (n + 1) :=
            hlt.trans_le (h0'.symm.le)
          have hkn : (natToPGame k : PGame.{u}) = natToPGame n := by rw [← hn, Nat.zero_add]
          rw [hkn]
          exact hlt'
      · have hm : m + n = k := by omega
        have heq := ih m n hm
        have hlt : (natToPGame m + natToPGame n : PGame.{u}) <
            natToPGame (m + 1) + natToPGame n :=
          (add_lt_add_iff_right _).mpr (natToPGame_lt_iff.mpr (Nat.lt_succ_self m))
        rw [← hm]
        exact (heq.lt_congr (Equiv.refl _)).mpr hlt
    · exact forall_rightMoves_add.mpr ⟨isEmptyElim, isEmptyElim⟩
    · rcases m with _ | m
      · exact i.elim
      · rw [add_moveLeft_inl, natToPGame_succ_moveLeft]
        have heq := ih m n (by omega)
        exact (heq.symm.lt_congr (Equiv.refl _)).mpr (natToPGame_lt_iff.mpr (by omega))
    · rcases n with _ | n
      · exact i'.elim
      · rw [add_moveLeft_inr, natToPGame_succ_moveLeft]
        have heq := ih m n (by omega)
        exact (heq.symm.lt_congr (Equiv.refl _)).mpr (natToPGame_lt_iff.mpr (by omega))

/-- The canonical pre-game representative of an integer `a : ℤ`, mapping `Int.ofNat n` to
`natToPGame n` and `Int.negSucc n` to `-(natToPGame (n + 1))`. -/
@[expose] def intToPGame : ℤ → PGame.{u}
  | Int.ofNat n => natToPGame n
  | Int.negSucc n => -(natToPGame (n + 1))

/-- On natural numbers cast to `ℤ`, `intToPGame` agrees definitionally with `natToPGame`. -/
@[simp, grind =]
theorem intToPGame_ofNat (n : ℕ) : (intToPGame (n : ℤ) : PGame.{u}) = natToPGame n := rfl

/-- `intToPGame 0` is the zero pre-game `0`. -/
@[simp, grind =]
theorem intToPGame_zero : (intToPGame 0 : PGame.{u}) = 0 := rfl

/-- `intToPGame 1` is the unit pre-game `1`. -/
@[simp, grind =]
theorem intToPGame_one : (intToPGame 1 : PGame.{u}) = 1 := rfl

/-- `intToPGame` commutes strictly with negation: `intToPGame (-a) = -(intToPGame a)`. -/
@[simp, grind =]
theorem intToPGame_neg (a : ℤ) : (intToPGame (-a) : PGame.{u}) = -(intToPGame a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    simp only [Int.neg_negSucc, intToPGame, neg_neg]

/-- For `n : ℕ`, `intToPGame (n + 1 : ℤ)` equals `natToPGame (n + 1)`. -/
theorem intToPGame_natCast_succ (n : ℕ) :
    (intToPGame (n + 1 : ℤ) : PGame.{u}) = natToPGame (n + 1) := by
  rw [← Int.natCast_succ, intToPGame_ofNat]

/-- For `n : ℕ`, `LeftMoves` of `intToPGame (n + 1 : ℤ)` is `PUnit`. -/
@[simp, grind =]
theorem leftMoves_intToPGame_natCast_succ (n : ℕ) :
    (intToPGame (n + 1 : ℤ) : PGame.{u}).LeftMoves = PUnit := by
  rw [intToPGame_natCast_succ, leftMoves_natToPGame_succ]

/-- For `n : ℕ`, `RightMoves` of `intToPGame (n + 1 : ℤ)` is `PEmpty`. -/
@[simp, grind =]
theorem rightMoves_intToPGame_natCast_succ (n : ℕ) :
    (intToPGame (n + 1 : ℤ) : PGame.{u}).RightMoves = PEmpty := by
  rw [intToPGame_natCast_succ, rightMoves_natToPGame]

/-- For `n : ℕ`, every Left move from `intToPGame (n + 1 : ℤ)` leads to `intToPGame n`. -/
@[simp, grind =]
theorem intToPGame_natCast_succ_moveLeft (n : ℕ)
    (i : (intToPGame (n + 1 : ℤ) : PGame.{u}).LeftMoves) :
    (intToPGame (n + 1 : ℤ) : PGame.{u}).moveLeft i = intToPGame n := by
  have hi : (intToPGame (n + 1 : ℤ) : PGame.{u}).moveLeft i =
      (natToPGame (n + 1) : PGame.{u}).moveLeft
        (cast (congrArg LeftMoves (intToPGame_natCast_succ n)) i) := by
    cases intToPGame_natCast_succ n; rfl
  rw [hi, natToPGame_succ_moveLeft, intToPGame_ofNat]

/-- For `n : ℕ`, `intToPGame (-(n + 1 : ℤ))` equals `-(natToPGame (n + 1))`. -/
theorem intToPGame_neg_natCast_succ (n : ℕ) :
    (intToPGame (-(n + 1 : ℤ)) : PGame.{u}) = -(natToPGame (n + 1)) := by
  rw [intToPGame_neg, intToPGame_natCast_succ]

/-- For `n : ℕ`, `LeftMoves` of `intToPGame (-(n + 1 : ℤ))` is `PEmpty`. -/
@[grind =]
theorem leftMoves_intToPGame_neg_natCast_succ (n : ℕ) :
    (intToPGame (-(n + 1 : ℤ)) : PGame.{u}).LeftMoves = PEmpty := by
  rw [intToPGame_neg_natCast_succ]
  rfl

/-- For `n : ℕ`, `RightMoves` of `intToPGame (-(n + 1 : ℤ))` is `PUnit`. -/
@[grind =]
theorem rightMoves_intToPGame_neg_natCast_succ (n : ℕ) :
    (intToPGame (-(n + 1 : ℤ)) : PGame.{u}).RightMoves = PUnit := by
  rw [intToPGame_neg_natCast_succ]
  rfl

/-- For `n : ℕ`, every Right move from `intToPGame (-(n + 1 : ℤ))` leads to `intToPGame (-n)`. -/
@[simp, grind =]
theorem intToPGame_neg_natCast_succ_moveRight (n : ℕ)
    (j : (intToPGame (-(n + 1 : ℤ)) : PGame.{u}).RightMoves) :
    (intToPGame (-(n + 1 : ℤ)) : PGame.{u}).moveRight j = intToPGame (-n) := by
  have hj : (intToPGame (-(n + 1 : ℤ)) : PGame.{u}).moveRight j =
      (-(natToPGame (n + 1) : PGame.{u})).moveRight
        (cast (congrArg RightMoves (intToPGame_neg_natCast_succ n)) j) := by
    cases intToPGame_neg_natCast_succ n; rfl
  rw [hj, moveRight_neg', natToPGame_succ_moveLeft, intToPGame_neg, intToPGame_ofNat]

/-- Every canonical integer pre-game `intToPGame a` is short. -/
instance instIsShortIntToPGame (a : ℤ) : IsShort (intToPGame a : PGame.{u}) := by
  cases a with
  | ofNat n => exact instIsShortNatToPGame n
  | negSucc n => exact @instIsShortNeg (natToPGame (n + 1)) (instIsShortNatToPGame (n + 1))

/-- Every canonical integer pre-game `intToPGame a` is numeric. -/
instance instIsNumericIntToPGame (a : ℤ) : IsNumeric (intToPGame a : PGame.{u}) := by
  cases a with
  | ofNat n => exact instIsNumericNatToPGame n
  | negSucc n => exact @instIsNumericNeg (natToPGame (n + 1)) (instIsNumericNatToPGame (n + 1))

/-- The ordinal birthday of `intToPGame a` equals `a.natAbs`. -/
@[simp, grind =]
theorem birthday_intToPGame (a : ℤ) : (intToPGame a : PGame.{u}).birthday = a.natAbs := by
  cases a with
  | ofNat n => simp [intToPGame_ofNat]
  | negSucc n => simp [intToPGame, Int.natAbs_negSucc]

/-- `intToPGame` preserves and reflects `≤`. -/
@[simp, grind =]
theorem intToPGame_le_iff {a b : ℤ} :
    (intToPGame a : PGame.{u}) ≤ intToPGame b ↔ a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      simp only [intToPGame, natToPGame_le_iff, Int.ofNat_eq_natCast, Nat.cast_le]
    | negSucc n =>
      have hlt : (intToPGame (Int.negSucc n) : PGame.{u}) < intToPGame (Int.ofNat m) := by
        have h1 : (-(natToPGame (n + 1) : PGame.{u})) < 0 := by
          rw [← neg_zero, neg_lt_neg_iff, ← natToPGame_zero]
          exact natToPGame_lt_iff.mpr (Nat.succ_pos n)
        have h2 : (0 : PGame.{u}) ≤ natToPGame m := by
          rw [← natToPGame_zero]
          exact natToPGame_le_iff.mpr (Nat.zero_le m)
        exact h1.trans_le h2
      have hnot : ¬ (intToPGame (Int.ofNat m) : PGame.{u}) ≤ intToPGame (Int.negSucc n) :=
        fun hle ↦ hlt.not_ge hle
      have hnot_int : ¬ Int.ofNat m ≤ Int.negSucc n := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]
        omega
      simp only [hnot, hnot_int]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : (-(natToPGame (m + 1) : PGame.{u})) ≤ 0 := by
        rw [← neg_zero, neg_le_neg_iff, ← natToPGame_zero]
        exact natToPGame_le_iff.mpr (Nat.zero_le (m + 1))
      have h2 : (0 : PGame.{u}) ≤ natToPGame n := by
        rw [← natToPGame_zero]
        exact natToPGame_le_iff.mpr (Nat.zero_le n)
      have hle : (intToPGame (Int.negSucc m) : PGame.{u}) ≤ intToPGame (Int.ofNat n) :=
        h1.trans h2
      have hle_int : Int.negSucc m ≤ Int.ofNat n := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]
        omega
      simp only [hle, hle_int]
    | negSucc n =>
      simp only [intToPGame, neg_le_neg_iff, natToPGame_le_iff, Int.negSucc_eq]
      omega

/-- `intToPGame` preserves and reflects `<`. -/
@[simp, grind =]
theorem intToPGame_lt_iff {a b : ℤ} :
    (intToPGame a : PGame.{u}) < intToPGame b ↔ a < b := by
  rw [lt_iff_le_not_ge, intToPGame_le_iff, intToPGame_le_iff, Int.lt_iff_le_and_not_ge]

/-- Two canonical integer pre-games are Conway-equivalent if and only if the integers are equal. -/
@[simp, grind =]
theorem intToPGame_equiv_iff {a b : ℤ} :
    (intToPGame a : PGame.{u}).Equiv (intToPGame b) ↔ a = b := by
  rw [equiv_iff_le_and_ge, intToPGame_le_iff, intToPGame_le_iff, ← le_antisymm_iff]

/-- Addition of integers matches disjunctive sum of canonical integer pre-games up to Conway
equivalence. -/
theorem intToPGame_add_equiv (a b : ℤ) :
    (intToPGame (a + b) : PGame.{u}).Equiv (intToPGame a + intToPGame b) := by
  suffices ∀ (m n : ℕ),
      (intToPGame ((m : ℤ) + -(n : ℤ)) : PGame.{u}).Equiv (natToPGame m + -(natToPGame n)) by
    rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩ <;>
      rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
    · simpa only [← Int.natCast_add, intToPGame_ofNat] using natToPGame_add_equiv m n
    · simpa only [intToPGame_neg, intToPGame_ofNat] using this m n
    · have hc := (this n m).trans (add_comm_equiv (natToPGame n) (-(natToPGame m)))
      simpa only [Int.add_comm, intToPGame_neg, intToPGame_ofNat] using hc
    · have hmn := natToPGame_add_equiv m n
      rw [← neg_equiv_neg_iff, neg_add, ← intToPGame_ofNat, ← intToPGame_neg,
        ← intToPGame_ofNat, ← intToPGame_neg, ← intToPGame_ofNat, ← intToPGame_neg] at hmn
      simpa only [Int.natCast_add, Int.neg_add] using hmn
  intro m n
  rcases le_total n m with hnm | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hnm
    have hk : ((k + n : ℕ) : ℤ) + -(n : ℤ) = (k : ℤ) := by omega
    rw [hk, intToPGame_ofNat]
    have h1 := (natToPGame_add_equiv k n).add_congr (Equiv.refl (-(natToPGame n)))
    have h2 : (natToPGame k + natToPGame n + -(natToPGame n) : PGame.{u}).Equiv (natToPGame k) :=
      (add_assoc_equiv _ _ _).trans
        (((Equiv.refl _).add_congr (add_neg_cancel_equiv _)).trans (add_zero_equiv _))
    exact (h1.trans h2).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
    have hk : (m : ℤ) + -((k + m : ℕ) : ℤ) = -(k : ℤ) := by omega
    rw [hk, intToPGame_neg, intToPGame_ofNat]
    have h1 := (natToPGame_add_equiv k m).neg
    rw [neg_add] at h1
    have h2 : (natToPGame m + (-(natToPGame k) + -(natToPGame m)) : PGame.{u}).Equiv
        (-(natToPGame k)) := by
      have ha : (natToPGame m + (-(natToPGame k) + -(natToPGame m)) : PGame.{u}).Equiv
          (-(natToPGame k) + (natToPGame m + -(natToPGame m))) :=
        (add_assoc_equiv _ _ _).symm.trans
          (((add_comm_equiv _ _).add_congr (Equiv.refl _)).trans (add_assoc_equiv _ _ _))
      exact ha.trans (((Equiv.refl _).add_congr (add_neg_cancel_equiv _)).trans (add_zero_equiv _))
    exact (((Equiv.refl (natToPGame m)).add_congr h1).trans h2).symm

end SetTheory.PGame
