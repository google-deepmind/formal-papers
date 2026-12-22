module

public import PaperLib.SetTheory.Game.PGame
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.SetTheory.Ordinal.Family

/-!
# Ordinal Birthdays and Conway's Canonical Ordinal Embedding on Pre-Games

This module develops the transfinite rank hierarchy of combinatorial pre-games via recursive
ordinal birthdays and Conway's canonical embedding of ordinals into pre-games:

1. **Recursive ordinal birthday**: structural recursion `SetTheory.PGame.birthday` assigning to
   each pre-game `x = {xᴸ | xᴿ}` the ordinal
   `max (⨆ i, (xᴸ i).birthday + 1) (⨆ j, (xᴿ j).birthday + 1)`, together with the upper-bound and
   strict lower-bound characterizations `birthday_le_iff` and `lt_birthday_iff`.
2. **Option decrease, zero-birthday characterization, and structural invariance**: strict decrease
   of `birthday` along Left moves, Right moves, `IsOption`, and `Subsequent`; characterization of
   birthday `0` by empty move types; exact values on `0`, `1`, `-1`, and `star`; and invariance
   under negation and `Relabelling`.
3. **Canonical Conway ordinal embedding into `PGame`**: well-founded transfinite recursion
   `Ordinal.toPGame` sending each ordinal `o` to `{b.toPGame | }_{b < o}`, move-index equivalence
   `Ordinal.toLeftMovesToPGame`, emptiness of Right moves, and structural relabellings identifying
   `(0 : Ordinal).toPGame` with `0` and `(1 : Ordinal).toPGame` with `1`.
4. **Birthday identity, strict order-embedding, and Conway's Ordinal Bounding Theorem**: exact rank
   identity `o.toPGame.birthday = o`, strict order-embedding characterizations for `≤`, `LF`, `<`,
   and `Equiv`, and Conway's sharp two-sided bounds `-x.birthday.toPGame ≤ x ≤ x.birthday.toPGame`
   and `-o.toPGame < x < o.toPGame` whenever `x.birthday < o`.

## Main declarations

- `SetTheory.PGame.birthday`, `SetTheory.PGame.birthday_le_iff`,
  `SetTheory.PGame.lt_birthday_iff`: recursive ordinal birthday and order characterizations.
- `SetTheory.PGame.birthday_moveLeft_lt`, `SetTheory.PGame.birthday_moveRight_lt`,
  `SetTheory.PGame.IsOption.birthday_lt`, `SetTheory.PGame.Subsequent.birthday_lt`,
  `SetTheory.PGame.birthday_eq_zero_iff`, `SetTheory.PGame.birthday_neg`,
  `SetTheory.PGame.Relabelling.birthday_eq`: strict option decrease, zero characterization, and
  invariance under negation and relabelling.
- `Ordinal.toPGame`, `Ordinal.toLeftMovesToPGame`, `Ordinal.instIsEmptyRightMovesToPGame`,
  `Ordinal.toPGameZeroRelabelling`, `Ordinal.toPGameOneRelabelling`: canonical Conway ordinal
  pre-games, move projections, and relabellings at `0` and `1`.
- `Ordinal.birthday_toPGame`, `Ordinal.toPGame_le_iff`, `Ordinal.toPGame_lf_iff`,
  `Ordinal.toPGame_lt_iff`, `Ordinal.toPGame_equiv_iff`: exact birthday identity and strict
  order-embedding equivalences.
- `SetTheory.PGame.le_toPGame_of_birthday_le`, `SetTheory.PGame.neg_toPGame_le_of_birthday_le`,
  `SetTheory.PGame.le_birthday_toPGame`, `SetTheory.PGame.neg_birthday_toPGame_le`,
  `SetTheory.PGame.lt_toPGame_of_birthday_lt`, `SetTheory.PGame.neg_toPGame_lt_of_birthday_lt`:
  Conway's Ordinal Bounding Theorem.

## References

* Alexander Clow, Neil McKay, *Ordinal Sums of Numbers*, arXiv:2305.16516 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe u

/-! ### 1. Recursive ordinal birthday of a pre-game -/

namespace SetTheory.PGame

/-- The ordinal birthday of a pre-game `x = {xᴸ | xᴿ}`, recursively defined as the maximum of the
suprema of `(xᴸ i).birthday + 1` over Left moves `i` and `(xᴿ j).birthday + 1` over Right moves
`j`. -/
noncomputable def birthday : PGame.{u} → Ordinal.{u}
  | mk xl xr xL xR => max (⨆ i : xl, (xL i).birthday + 1) (⨆ j : xr, (xR j).birthday + 1)

/-- Unfolding equation of `SetTheory.PGame.birthday` on an explicit `PGame.mk` constructor. -/
@[simp, grind =]
theorem birthday_mk (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u}) :
    (mk xl xr xL xR).birthday =
      max (⨆ i : xl, (xL i).birthday + 1) (⨆ j : xr, (xR j).birthday + 1) := rfl

/-- Recursive formula for `PGame.birthday` in terms of `LeftMoves`, `RightMoves`, `moveLeft`, and
`moveRight`. -/
theorem birthday_def (x : PGame.{u}) :
    x.birthday =
      max (⨆ i : x.LeftMoves, (x.moveLeft i).birthday + 1)
        (⨆ j : x.RightMoves, (x.moveRight j).birthday + 1) := by
  cases x; rfl

/-- A pre-game `x` has birthday at most `o` if and only if every Left option and every Right option
of `x` has birthday strictly less than `o`. -/
@[simp, grind =]
theorem birthday_le_iff {x : PGame.{u}} {o : Ordinal.{u}} :
    x.birthday ≤ o ↔
      (∀ i, (x.moveLeft i).birthday < o) ∧ (∀ j, (x.moveRight j).birthday < o) := by
  rw [birthday_def, max_le_iff, Ordinal.iSup_add_one_le_iff, Ordinal.iSup_add_one_le_iff]

/-- An ordinal `o` is strictly less than `x.birthday` if and only if `o` is at most the birthday of
some Left option or some Right option of `x`. -/
theorem lt_birthday_iff {x : PGame.{u}} {o : Ordinal.{u}} :
    o < x.birthday ↔
      (∃ i, o ≤ (x.moveLeft i).birthday) ∨ (∃ j, o ≤ (x.moveRight j).birthday) := by
  rw [birthday_def, lt_max_iff, Ordinal.lt_iSup_add_one_iff, Ordinal.lt_iSup_add_one_iff]

/-! ### 2. Option decrease, zero-birthday characterization, and invariance -/

/-- Every Left option of `x` has birthday strictly smaller than `x.birthday`. -/
theorem birthday_moveLeft_lt (x : PGame.{u}) (i : x.LeftMoves) :
    (x.moveLeft i).birthday < x.birthday :=
  lt_birthday_iff.mpr (Or.inl ⟨i, le_rfl⟩)

/-- Every Right option of `x` has birthday strictly smaller than `x.birthday`. -/
theorem birthday_moveRight_lt (x : PGame.{u}) (j : x.RightMoves) :
    (x.moveRight j).birthday < x.birthday :=
  lt_birthday_iff.mpr (Or.inr ⟨j, le_rfl⟩)

/-- Every immediate option of `y` has birthday strictly smaller than `y.birthday`. -/
theorem IsOption.birthday_lt {x y : PGame.{u}} (h : IsOption x y) :
    x.birthday < y.birthday := by
  rcases isOption_iff.mp h with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact birthday_moveLeft_lt y i
  · exact birthday_moveRight_lt y j

/-- Every subsequent position of `y` has birthday strictly smaller than `y.birthday`. -/
theorem Subsequent.birthday_lt {x y : PGame.{u}} (h : Subsequent x y) :
    x.birthday < y.birthday := by
  rw [subsequent_def] at h
  induction h with
  | single hxy => exact hxy.birthday_lt
  | tail _ hyz ih => exact ih.trans hyz.birthday_lt

/-- A pre-game `x` has birthday `0` if and only if both its Left and Right move index types are
empty. -/
theorem birthday_eq_zero_iff {x : PGame.{u}} :
    x.birthday = 0 ↔ IsEmpty x.LeftMoves ∧ IsEmpty x.RightMoves := by
  rw [← nonpos_iff_eq_zero, birthday_le_iff]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨⟨fun i ↦ (hL i).not_ge zero_le⟩,
      ⟨fun j ↦ (hR j).not_ge zero_le⟩⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun i ↦ (hL.false i).elim, fun j ↦ (hR.false j).elim⟩⟩

/-- The zero pre-game `0 = {|}` has birthday `0`. -/
@[simp, grind =]
theorem birthday_zero : (0 : PGame.{u}).birthday = 0 :=
  birthday_eq_zero_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The unit pre-game `1 = {0 | }` has birthday `1`. -/
@[simp, grind =]
theorem birthday_one : (1 : PGame.{u}).birthday = 1 := by
  refine le_antisymm ?_ ?_
  · refine birthday_le_iff.mpr ⟨fun i ↦ ?_, isEmptyElim⟩
    rw [one_moveLeft, birthday_zero]
    exact zero_lt_one' Ordinal.{u}
  · simpa only [zero_add] using
      Order.add_one_le_iff.mpr (lt_birthday_iff.mpr (Or.inl ⟨default, zero_le⟩))

/-- Conway's pre-game `star = {0 | 0}` has birthday `1`. -/
@[simp, grind =]
theorem birthday_star : (star : PGame.{u}).birthday = 1 := by
  refine le_antisymm ?_ ?_
  · refine birthday_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [star_moveLeft, birthday_zero]
      exact zero_lt_one' Ordinal.{u}
    · rw [star_moveRight, birthday_zero]
      exact zero_lt_one' Ordinal.{u}
  · simpa only [zero_add] using
      Order.add_one_le_iff.mpr (lt_birthday_iff.mpr (Or.inl ⟨default, zero_le⟩))

/-- Negating a pre-game preserves its ordinal birthday. -/
@[simp, grind =]
theorem birthday_neg (x : PGame.{u}) : (-x).birthday = x.birthday := by
  induction x with
  | mk xl xr xL xR ihL ihR =>
    rw [neg_mk, birthday_mk, birthday_mk, max_comm]
    simp only [ihL, ihR]

/-- The pre-game `-1 = { | 0}` has birthday `1`. -/
@[grind =]
theorem birthday_neg_one : (-1 : PGame.{u}).birthday = 1 := by
  rw [birthday_neg, birthday_one]

/-- Structurally relabelled pre-games have equal ordinal birthdays. -/
theorem Relabelling.birthday_eq {x y : PGame.{u}} (r : Relabelling x y) :
    x.birthday = y.birthday := by
  induction r with
  | @mk x y L R _ _ ihL ihR =>
    refine le_antisymm (birthday_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩)
      (birthday_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩)
    · rw [ihL i]
      exact birthday_moveLeft_lt y (L i)
    · have h := ihR (R j)
      rw [Equiv.symm_apply_apply] at h
      rw [h]
      exact birthday_moveRight_lt y (R j)
    · have h := ihL (L.symm i)
      rw [Equiv.apply_symm_apply] at h
      rw [← h]
      exact birthday_moveLeft_lt x (L.symm i)
    · rw [← ihR j]
      exact birthday_moveRight_lt x (R.symm j)

end SetTheory.PGame

/-! ### 3. Canonical Conway ordinal embedding into `PGame` -/

namespace Ordinal

/-- The canonical Conway pre-game `o.toPGame` associated to an ordinal `o`, in which Left may move
to `b.toPGame` for any ordinal `b < o` and Right has no legal moves. -/
noncomputable def toPGame (o : Ordinal.{u}) : SetTheory.PGame.{u} :=
  WellFoundedLT.fix (fun o ih ↦
    SetTheory.PGame.mk (Shrink.{u} (Set.Iio o)) PEmpty
      (fun i ↦
        ih ((equivShrink (Set.Iio o)).symm i).val ((equivShrink (Set.Iio o)).symm i).property)
      PEmpty.elim) o

/-- Recursive unfolding equation for `Ordinal.toPGame`. -/
theorem toPGame_def (o : Ordinal.{u}) :
    o.toPGame = SetTheory.PGame.mk (Shrink.{u} (Set.Iio o)) PEmpty
      (fun i ↦ (((equivShrink (Set.Iio o)).symm i).val).toPGame) PEmpty.elim :=
  WellFoundedLT.fix_eq _ o

@[simp, grind =]
theorem leftMoves_toPGame (o : Ordinal.{u}) :
    o.toPGame.LeftMoves = Shrink.{u} (Set.Iio o) := by
  rw [toPGame_def, SetTheory.PGame.leftMoves_mk]

@[simp, grind =]
theorem rightMoves_toPGame (o : Ordinal.{u}) :
    o.toPGame.RightMoves = PEmpty := by
  rw [toPGame_def, SetTheory.PGame.rightMoves_mk]

/-- Right has no legal moves from `o.toPGame`. -/
instance instIsEmptyRightMovesToPGame (o : Ordinal.{u}) : IsEmpty o.toPGame.RightMoves := by
  rw [rightMoves_toPGame]
  infer_instance

/-- Canonical equivalence between the Left moves of `o.toPGame` and ordinals strictly below `o`. -/
noncomputable def toLeftMovesToPGame (o : Ordinal.{u}) : o.toPGame.LeftMoves ≃ Set.Iio o :=
  (Equiv.cast (leftMoves_toPGame o)).trans (equivShrink (Set.Iio o)).symm

/-- Left option projection for `o.toPGame` indexed directly by `o.toPGame.LeftMoves`. -/
@[grind =]
theorem toPGame_moveLeft' {o : Ordinal.{u}} (i : o.toPGame.LeftMoves) :
    o.toPGame.moveLeft i = (toLeftMovesToPGame o i).val.toPGame :=
  SetTheory.PGame.moveLeft_of_eq_mk (toPGame_def o) (leftMoves_toPGame o) i

/-- Left option projection of `o.toPGame` along `(toLeftMovesToPGame o).symm b` recovers
`b.1.toPGame`. -/
@[simp, grind =]
theorem toPGame_moveLeft {o : Ordinal.{u}} (b : Set.Iio o) :
    o.toPGame.moveLeft ((toLeftMovesToPGame o).symm b) = b.val.toPGame := by
  rw [toPGame_moveLeft', Equiv.apply_symm_apply]

/-- Universal quantification over Left moves of `o.toPGame` reduces to ordinals below `o`. -/
theorem forall_leftMoves_toPGame {o : Ordinal.{u}} {P : o.toPGame.LeftMoves → Prop} :
    (∀ i : o.toPGame.LeftMoves, P i) ↔
      ∀ b : Set.Iio o, P ((toLeftMovesToPGame o).symm b) :=
  (toLeftMovesToPGame o).symm.forall_congr_right.symm

/-- Existential quantification over Left moves of `o.toPGame` reduces to ordinals below `o`. -/
theorem exists_leftMoves_toPGame {o : Ordinal.{u}} {P : o.toPGame.LeftMoves → Prop} :
    (∃ i : o.toPGame.LeftMoves, P i) ↔
      ∃ b : Set.Iio o, P ((toLeftMovesToPGame o).symm b) :=
  (toLeftMovesToPGame o).symm.exists_congr_right.symm

/-- Left has no legal moves from `(0 : Ordinal).toPGame`. -/
instance instIsEmptyLeftMovesToPGameZero : IsEmpty (0 : Ordinal.{u}).toPGame.LeftMoves :=
  ⟨fun i ↦ ((Set.mem_Iio.mp (toLeftMovesToPGame 0 i).property).not_ge zero_le).elim⟩

/-- Structural relabelling identifying `(0 : Ordinal).toPGame` with `(0 : PGame)`. -/
noncomputable def toPGameZeroRelabelling :
    SetTheory.PGame.Relabelling (0 : Ordinal.{u}).toPGame 0 :=
  SetTheory.PGame.Relabelling.mk (Equiv.equivOfIsEmpty _ _) (Equiv.equivOfIsEmpty _ _)
    isEmptyElim isEmptyElim

/-- `(0 : Ordinal).toPGame` is Conway-equivalent to `(0 : PGame)`. -/
theorem toPGame_zero_equiv : (0 : Ordinal.{u}).toPGame.Equiv 0 :=
  toPGameZeroRelabelling.equiv

/-- Left has a unique legal move from `(1 : Ordinal).toPGame`. -/
noncomputable instance instUniqueLeftMovesToPGameOne :
    Unique (1 : Ordinal.{u}).toPGame.LeftMoves :=
  (toLeftMovesToPGame 1).unique

/-- Structural relabelling identifying `(1 : Ordinal).toPGame` with `(1 : PGame)`. -/
noncomputable def toPGameOneRelabelling :
    SetTheory.PGame.Relabelling (1 : Ordinal.{u}).toPGame 1 :=
  SetTheory.PGame.Relabelling.mk (Equiv.ofUnique _ _) (Equiv.equivOfIsEmpty _ _)
    (fun i ↦ by
      rw [toPGame_moveLeft', Order.lt_one_iff.mp (Set.mem_Iio.mp (toLeftMovesToPGame 1 i).property),
        SetTheory.PGame.one_moveLeft]
      exact toPGameZeroRelabelling)
    isEmptyElim

/-- `(1 : Ordinal).toPGame` is Conway-equivalent to `(1 : PGame)`. -/
theorem toPGame_one_equiv : (1 : Ordinal.{u}).toPGame.Equiv 1 :=
  toPGameOneRelabelling.equiv

/-! ### 4. Birthday identity and strict order-embedding of ordinals into `PGame` -/

/-- The ordinal birthday of `o.toPGame` is `o` itself. -/
@[simp, grind =]
theorem birthday_toPGame (o : Ordinal.{u}) : o.toPGame.birthday = o := by
  refine WellFoundedLT.induction (motive := fun x : Ordinal.{u} ↦ x.toPGame.birthday = x) o
    fun a ih ↦ le_antisymm ?_ ?_
  · refine SetTheory.PGame.birthday_le_iff.mpr ⟨fun i ↦ ?_, isEmptyElim⟩
    rw [toPGame_moveLeft', ih (toLeftMovesToPGame a i).val (toLeftMovesToPGame a i).property]
    exact (toLeftMovesToPGame a i).property
  · refine le_of_forall_lt fun b hb ↦ ?_
    have hlt : (a.toPGame.moveLeft ((toLeftMovesToPGame a).symm ⟨b, hb⟩)).birthday <
        a.toPGame.birthday :=
      SetTheory.PGame.birthday_moveLeft_lt a.toPGame ((toLeftMovesToPGame a).symm ⟨b, hb⟩)
    rwa [toPGame_moveLeft, ih b hb] at hlt

private theorem toPGame_le_of_le {a b : Ordinal.{u}} (h : a ≤ b) : a.toPGame ≤ b.toPGame := by
  refine SetTheory.PGame.le_of_forall_lf (fun i ↦ ?_) isEmptyElim
  have hc : (toLeftMovesToPGame a i).val < b := (toLeftMovesToPGame a i).property.trans_le h
  refine SetTheory.PGame.lf_of_le_moveLeft
    (i := (toLeftMovesToPGame b).symm ⟨(toLeftMovesToPGame a i).val, hc⟩) ?_
  rw [toPGame_moveLeft', toPGame_moveLeft]

private theorem toPGame_lf_of_lt {a b : Ordinal.{u}} (h : a < b) :
    SetTheory.PGame.LF a.toPGame b.toPGame := by
  refine SetTheory.PGame.lf_of_le_moveLeft (i := (toLeftMovesToPGame b).symm ⟨a, h⟩) ?_
  rw [toPGame_moveLeft]

/-- For ordinals `a` and `b`, `a.toPGame` is less-or-fuzzy than `b.toPGame` if and only if
`a < b`. -/
@[simp high, grind =]
theorem toPGame_lf_iff {a b : Ordinal.{u}} :
    SetTheory.PGame.LF a.toPGame b.toPGame ↔ a < b :=
  ⟨fun h ↦ not_le.mp fun hba ↦ SetTheory.PGame.lf_iff_not_ge.mp h (toPGame_le_of_le hba),
    toPGame_lf_of_lt⟩

/-- Conway's ordinal embedding reflects and preserves `≤`: `a.toPGame ≤ b.toPGame ↔ a ≤ b`. -/
@[simp, grind =]
theorem toPGame_le_iff {a b : Ordinal.{u}} :
    a.toPGame ≤ b.toPGame ↔ a ≤ b :=
  ⟨fun h ↦ not_lt.mp fun hba ↦ SetTheory.PGame.lf_iff_not_ge.mp (toPGame_lf_of_lt hba) h,
    toPGame_le_of_le⟩

/-- Conway's ordinal embedding reflects and preserves `<`: `a.toPGame < b.toPGame ↔ a < b`. -/
@[simp, grind =]
theorem toPGame_lt_iff {a b : Ordinal.{u}} :
    a.toPGame < b.toPGame ↔ a < b := by
  rw [SetTheory.PGame.lt_iff_le_and_lf, toPGame_le_iff, toPGame_lf_iff]
  exact ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩

/-- Two canonical ordinal pre-games are Conway-equivalent if and only if the ordinals are equal. -/
@[simp, grind =]
theorem toPGame_equiv_iff {a b : Ordinal.{u}} :
    a.toPGame.Equiv b.toPGame ↔ a = b := by
  rw [SetTheory.PGame.equiv_iff_le_and_ge, toPGame_le_iff, toPGame_le_iff, ← le_antisymm_iff]

end Ordinal

/-! ### 5. Conway's Ordinal Bounding Theorem -/

namespace SetTheory.PGame

/-- **Conway's Ordinal Bounding Theorem (upper `≤` bound).** Every pre-game `x` with
`x.birthday ≤ o` satisfies `x ≤ o.toPGame`. -/
theorem le_toPGame_of_birthday_le {x : PGame.{u}} {o : Ordinal.{u}} (h : x.birthday ≤ o) :
    x ≤ o.toPGame := by
  induction x generalizing o with
  | mk xl xr xL xR ihL _ =>
    refine le_of_forall_lf (fun i ↦ ?_) isEmptyElim
    have hi : (xL i).birthday < o :=
      (birthday_moveLeft_lt (mk xl xr xL xR) i).trans_le h
    refine lf_of_le_moveLeft
      (i := (Ordinal.toLeftMovesToPGame o).symm ⟨(xL i).birthday, hi⟩) ?_
    rw [Ordinal.toPGame_moveLeft]
    exact ihL i le_rfl

/-- **Conway's Ordinal Bounding Theorem (lower `≤` bound).** Every pre-game `x` with
`x.birthday ≤ o` satisfies `-o.toPGame ≤ x`. -/
theorem neg_toPGame_le_of_birthday_le {x : PGame.{u}} {o : Ordinal.{u}} (h : x.birthday ≤ o) :
    -o.toPGame ≤ x := by
  rw [neg_le_iff]
  exact le_toPGame_of_birthday_le ((birthday_neg x).trans_le h)

/-- Every pre-game `x` is bounded above by the canonical pre-game of its own birthday. -/
theorem le_birthday_toPGame (x : PGame.{u}) : x ≤ x.birthday.toPGame :=
  le_toPGame_of_birthday_le le_rfl

/-- Every pre-game `x` is bounded below by the negated canonical pre-game of its own birthday. -/
theorem neg_birthday_toPGame_le (x : PGame.{u}) : -x.birthday.toPGame ≤ x :=
  neg_toPGame_le_of_birthday_le le_rfl

/-- Every pre-game `x` with `x.birthday < o` is less-or-fuzzy than `o.toPGame`. -/
theorem lf_toPGame_of_birthday_lt {x : PGame.{u}} {o : Ordinal.{u}} (h : x.birthday < o) :
    LF x o.toPGame := by
  refine lf_of_le_moveLeft
    (i := (Ordinal.toLeftMovesToPGame o).symm ⟨x.birthday, h⟩) ?_
  rw [Ordinal.toPGame_moveLeft]
  exact le_birthday_toPGame x

/-- For every pre-game `x` with `x.birthday < o`, `-o.toPGame` is less-or-fuzzy than `x`. -/
theorem neg_toPGame_lf_of_birthday_lt {x : PGame.{u}} {o : Ordinal.{u}} (h : x.birthday < o) :
    LF (-o.toPGame) x := by
  rw [← lf_neg_iff, neg_neg]
  exact lf_toPGame_of_birthday_lt ((birthday_neg x).trans_lt h)

/-- **Conway's Ordinal Bounding Theorem (strict upper bound).** Every pre-game `x` with
`x.birthday < o` satisfies `x < o.toPGame`. -/
theorem lt_toPGame_of_birthday_lt {x : PGame.{u}} {o : Ordinal.{u}} (h : x.birthday < o) :
    x < o.toPGame :=
  lt_iff_le_and_lf.mpr ⟨le_toPGame_of_birthday_le h.le, lf_toPGame_of_birthday_lt h⟩

/-- **Conway's Ordinal Bounding Theorem (strict lower bound).** Every pre-game `x` with
`x.birthday < o` satisfies `-o.toPGame < x`. -/
theorem neg_toPGame_lt_of_birthday_lt {x : PGame.{u}} {o : Ordinal.{u}} (h : x.birthday < o) :
    -o.toPGame < x :=
  lt_iff_le_and_lf.mpr
    ⟨neg_toPGame_le_of_birthday_le h.le, neg_toPGame_lf_of_birthday_lt h⟩

end SetTheory.PGame
