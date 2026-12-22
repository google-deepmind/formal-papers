module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Order.WellFounded

/-!
# Combinatorial Pre-Games and Conway's Recursive Order

This module develops the foundational type of combinatorial two-player pre-games (`SetTheory.PGame`)
and Conway's recursive comparison theory without quotienting by game equivalence:

1. **Pre-game tree, move projections, options, and well-foundedness**: inductive tree carrier
   `PGame.{u} : Type (u + 1)`, move projections `LeftMoves`, `RightMoves`, `moveLeft`, `moveRight`,
   immediate options `IsOption`, and transitive subpositions `Subsequent` (`WellFoundedRelation`),
   together with irreflexivity and acyclicity.
2. **Constants, involutive negation, and structural relabellings**: canonical pre-games `0`, `1`,
   and `star` (`* = {0 | 0}`), `Nontrivial PGame.{u}`, recursive role-swapping negation
   `InvolutiveNeg PGame.{u}`, move-index equivalences `toLeftMovesNeg` and `toRightMovesNeg`, and
   structural move-bijection equivalences `Relabelling`.
3. **Conway's recursive preorder, less-or-fuzzy relation, equivalence, and fuzziness**: kernel
   structural recursion defining `x ≤ y` and `LF x y` (`¬ y ≤ x`), option characterizations
   `le_iff_forall_lf` and `lf_iff_exists_le`, `Preorder PGame`, order-reversing negation, game
   equivalence `Equiv` (`PGame.setoid`), confused incomparability `Fuzzy`, and `Relabelling.equiv`.
4. **Conway's four outcome classes and concrete witnesses**: zero-comparison criteria, the four-way
   comparison partition `lt_or_equiv_or_gt_or_fuzzy`, the four-outcome partition around `0`
   (`zero_lt_or_lt_zero_or_equiv_zero_or_fuzzy_zero`) with pairwise mutual exclusion, and concrete
   order and fuzziness witnesses on `0`, `1`, `-1`, and `star`.
5. **Conway's gift-horse theorem and dominated-option elimination**: option insertion operations
   `insertLeft` and `insertRight`, full bidirectional `iff` characterizations
   `insertLeft_le_iff`, `insertLeft_equiv_iff`, `le_insertRight_iff`, and `insertRight_equiv_iff`,
   and Conway equivalence under adjoining `LF`-bounded or dominated options.

## Main declarations

- `SetTheory.PGame`, `SetTheory.PGame.LeftMoves`, `SetTheory.PGame.RightMoves`,
  `SetTheory.PGame.moveLeft`, `SetTheory.PGame.moveRight`: pre-game carrier and move projections.
- `SetTheory.PGame.IsOption`, `SetTheory.PGame.Subsequent`, `SetTheory.PGame.isOption_wf`,
  `SetTheory.PGame.subsequent_wf`: immediate and transitive options and well-foundedness.
- `SetTheory.PGame.star`, `SetTheory.PGame.neg`, `SetTheory.PGame.toLeftMovesNeg`,
  `SetTheory.PGame.toRightMovesNeg`, `SetTheory.PGame.Relabelling`: constants, negation, and
  structural relabellings.
- `SetTheory.PGame.LF`, `SetTheory.PGame.le_iff_forall_lf`, `SetTheory.PGame.lf_iff_exists_le`,
  `SetTheory.PGame.Equiv`, `SetTheory.PGame.setoid`, `SetTheory.PGame.Fuzzy`,
  `SetTheory.PGame.Relabelling.equiv`: Conway's recursive preorder, equivalence, and fuzziness.
- `SetTheory.PGame.lt_or_equiv_or_gt_or_fuzzy`,
  `SetTheory.PGame.zero_lt_or_lt_zero_or_equiv_zero_or_fuzzy_zero`,
  `SetTheory.PGame.fuzzy_star_zero`, `SetTheory.PGame.exists_fuzzy_zero`,
  `SetTheory.PGame.exists_not_fuzzy_zero`: four-outcome partition and non-vacuity witnesses.
- `SetTheory.PGame.insertLeft`, `SetTheory.PGame.insertRight`,
  `SetTheory.PGame.insertLeft_equiv_iff`, `SetTheory.PGame.insertLeft_equiv_of_lf`,
  `SetTheory.PGame.insertLeft_equiv_of_le_moveLeft`, `SetTheory.PGame.insertRight_equiv_iff`,
  `SetTheory.PGame.insertRight_equiv_of_lf`, `SetTheory.PGame.insertRight_equiv_of_moveRight_le`:
  Conway's gift-horse theorem and dominated-option elimination.

## References

* Alexander Clow, Neil McKay, *Ordinal Sums of Numbers*, arXiv:2305.16516 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SetTheory

universe u

/-! ### 1. Pre-game tree, move projections, options, and well-foundedness -/

/-- A combinatorial pre-game `x = {xᴸ | xᴿ}` in universe `u`, inductively specified by Left and
Right move index types in `Type u` together with option maps into `PGame.{u}`. -/
inductive PGame : Type (u + 1)
  | mk (LeftMoves RightMoves : Type u)
      (moveLeft : LeftMoves → PGame) (moveRight : RightMoves → PGame) : PGame

namespace PGame

/-- The index type of Left's available moves from a pre-game `g`. -/
def LeftMoves : PGame.{u} → Type u | mk xl _ _ _ => xl

/-- The index type of Right's available moves from a pre-game `g`. -/
def RightMoves : PGame.{u} → Type u | mk _ xr _ _ => xr

/-- The pre-game reached when Left plays move `i : g.LeftMoves`. -/
def moveLeft : ∀ g : PGame.{u}, g.LeftMoves → PGame.{u} | mk _ _ xL _ => xL

/-- The pre-game reached when Right plays move `j : g.RightMoves`. -/
def moveRight : ∀ g : PGame.{u}, g.RightMoves → PGame.{u} | mk _ _ _ xR => xR

@[simp, grind =] theorem leftMoves_mk (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u}) :
    (mk xl xr xL xR).LeftMoves = xl := rfl

@[simp, grind =]
theorem rightMoves_mk (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u}) :
    (mk xl xr xL xR).RightMoves = xr := rfl

@[simp, grind =]
theorem moveLeft_mk (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u}) (i : xl) :
    (mk xl xr xL xR).moveLeft i = xL i := rfl

@[simp, grind =]
theorem moveRight_mk (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u}) (j : xr) :
    (mk xl xr xL xR).moveRight j = xR j := rfl

/-- Eta-reconstruction of a pre-game from its Left and Right move projections. -/
@[simp, grind =]
theorem mk_move (x : PGame.{u}) : mk x.LeftMoves x.RightMoves x.moveLeft x.moveRight = x := by
  cases x; rfl

/-- Left option projection of a pre-game `g` equal to `PGame.mk xl xr xL xR` along the cast
equivalence `g.LeftMoves = xl`. -/
theorem moveLeft_of_eq_mk {g : PGame.{u}} {xl xr : Type u}
    {xL : xl → PGame.{u}} {xR : xr → PGame.{u}}
    (h : g = mk xl xr xL xR) (hL : g.LeftMoves = xl) (i : g.LeftMoves) :
    g.moveLeft i = xL (Equiv.cast hL i) := by
  cases h
  cases Subsingleton.elim hL rfl
  rfl

/-- Right option projection of a pre-game `g` equal to `PGame.mk xl xr xL xR` along the cast
equivalence `g.RightMoves = xr`. -/
theorem moveRight_of_eq_mk {g : PGame.{u}} {xl xr : Type u}
    {xL : xl → PGame.{u}} {xR : xr → PGame.{u}}
    (h : g = mk xl xr xL xR) (hR : g.RightMoves = xr) (j : g.RightMoves) :
    g.moveRight j = xR (Equiv.cast hR j) := by
  cases h
  cases Subsingleton.elim hR rfl
  rfl

/-- `IsOption x y` holds when `x` is either a Left option or a Right option of `y`. -/
def IsOption (x y : PGame.{u}) : Prop := (∃ i, y.moveLeft i = x) ∨ (∃ j, y.moveRight j = x)

theorem isOption_def {x y : PGame.{u}} :
    IsOption x y = ((∃ i, y.moveLeft i = x) ∨ (∃ j, y.moveRight j = x)) := rfl

theorem isOption_iff {x y : PGame.{u}} :
    IsOption x y ↔ (∃ i, y.moveLeft i = x) ∨ (∃ j, y.moveRight j = x) := Iff.rfl

@[simp, grind =] theorem isOption_mk_iff {x : PGame.{u}} {xl xr : Type u} {xL : xl → PGame.{u}}
    {xR : xr → PGame.{u}} :
    IsOption x (mk xl xr xL xR) ↔ (∃ i, xL i = x) ∨ (∃ j, xR j = x) := Iff.rfl

/-- Every Left option `x.moveLeft i` is an immediate option of `x`. -/
theorem isOption_moveLeft (x : PGame.{u}) (i : x.LeftMoves) : IsOption (x.moveLeft i) x :=
  Or.inl ⟨i, rfl⟩

/-- Every Right option `x.moveRight j` is an immediate option of `x`. -/
theorem isOption_moveRight (x : PGame.{u}) (j : x.RightMoves) : IsOption (x.moveRight j) x :=
  Or.inr ⟨j, rfl⟩

/-- The immediate-option relation `IsOption` on `PGame.{u}` is well-founded. -/
theorem isOption_wf : WellFounded (IsOption : PGame.{u} → PGame.{u} → Prop) :=
  ⟨fun x ↦ by
    induction x with
    | mk _ _ _ _ ihL ihR =>
      exact Acc.intro _ fun _ hy ↦ hy.elim (fun ⟨i, h⟩ ↦ h ▸ ihL i) (fun ⟨j, h⟩ ↦ h ▸ ihR j)⟩

/-- No pre-game is an immediate option of itself. -/
@[simp] theorem isOption_irrefl (x : PGame.{u}) : ¬ IsOption x x := isOption_wf.irrefl.irrefl x

/-- `Subsequent x y` is the transitive closure of `IsOption`, meaning `x` is reachable from `y`
by a nonempty finite sequence of Left or Right moves. -/
def Subsequent (x y : PGame.{u}) : Prop := Relation.TransGen IsOption x y

theorem subsequent_def {x y : PGame.{u}} : Subsequent x y = Relation.TransGen IsOption x y := rfl

/-- Every immediate option of `y` is a subsequent position of `y`. -/
theorem Subsequent.of_isOption {x y : PGame.{u}} (h : IsOption x y) : Subsequent x y :=
  Relation.TransGen.single h

/-- Every Left option `x.moveLeft i` is a subsequent position of `x`. -/
theorem Subsequent.moveLeft (x : PGame.{u}) (i : x.LeftMoves) : Subsequent (x.moveLeft i) x :=
  Relation.TransGen.single (isOption_moveLeft x i)

/-- Every Right option `x.moveRight j` is a subsequent position of `x`. -/
theorem Subsequent.moveRight (x : PGame.{u}) (j : x.RightMoves) : Subsequent (x.moveRight j) x :=
  Relation.TransGen.single (isOption_moveRight x j)

/-- Transitivity of the subsequent-position relation on pre-games. -/
theorem Subsequent.trans {x y z : PGame.{u}} (h₁ : Subsequent x y) (h₂ : Subsequent y z) :
    Subsequent x z :=
  Relation.TransGen.trans h₁ h₂

/-- The transitive subposition relation `Subsequent` on `PGame.{u}` is well-founded. -/
theorem subsequent_wf : WellFounded (Subsequent : PGame.{u} → PGame.{u} → Prop) :=
  isOption_wf.transGen

/-- No pre-game is a subsequent position of itself. -/
@[simp] theorem subsequent_irrefl (x : PGame.{u}) : ¬ Subsequent x x :=
  subsequent_wf.irrefl.irrefl x

/-- Principle of transfinite game induction along `Subsequent`. -/
@[elab_as_elim]
theorem Subsequent.induction {C : PGame.{u} → Prop} (x : PGame.{u})
    (h : ∀ y, (∀ z, Subsequent z y → C z) → C y) : C x :=
  subsequent_wf.induction x h

/-- There is no infinite descending chain of subsequent pre-game positions. -/
theorem not_forall_subsequent_succ (f : ℕ → PGame.{u}) :
    ¬ ∀ n, Subsequent (f (n + 1)) (f n) := by
  intro hf
  have hne : ∀ z n, z ≠ f n := fun z ↦
    Subsequent.induction z fun y ih n hy ↦ ih (f (n + 1)) (hy ▸ hf n) (n + 1) rfl
  exact hne (f 0) 0 rfl

/-- Default well-founded relation on `PGame.{u}` via `Subsequent`, enabling `termination_by`
recursion over pre-game trees. -/
instance instWellFoundedRelation : WellFoundedRelation PGame.{u} := ⟨Subsequent, subsequent_wf⟩

/-! ### 2. Constants, involutive negation, and structural relabellings -/

/-- The zero pre-game `0 = {|}`, in which neither player has a legal move. -/
instance instZero : Zero PGame.{u} := ⟨mk PEmpty PEmpty PEmpty.elim PEmpty.elim⟩

theorem zero_def : (0 : PGame.{u}) = mk PEmpty PEmpty PEmpty.elim PEmpty.elim := rfl

/-- Default inhabitant `0` of `PGame.{u}`. -/
instance instInhabited : Inhabited PGame.{u} := ⟨0⟩

/-- Left has no moves from `0`. -/
instance instIsEmptyLeftMovesZero : IsEmpty (0 : PGame.{u}).LeftMoves :=
  inferInstanceAs (IsEmpty PEmpty)

/-- Right has no moves from `0`. -/
instance instIsEmptyRightMovesZero : IsEmpty (0 : PGame.{u}).RightMoves :=
  inferInstanceAs (IsEmpty PEmpty)

@[simp, grind =] theorem leftMoves_zero : (0 : PGame.{u}).LeftMoves = PEmpty := rfl

@[simp, grind =] theorem rightMoves_zero : (0 : PGame.{u}).RightMoves = PEmpty := rfl

/-- The unit pre-game `1 = {0 | }`, in which Left has a unique move to `0` and Right has none. -/
instance instOne : One PGame.{u} := ⟨mk PUnit PEmpty (fun _ ↦ 0) PEmpty.elim⟩

theorem one_def : (1 : PGame.{u}) = mk PUnit PEmpty (fun _ ↦ 0) PEmpty.elim := rfl

/-- Left has a unique move from `1`. -/
instance instUniqueLeftMovesOne : Unique (1 : PGame.{u}).LeftMoves :=
  inferInstanceAs (Unique PUnit)

/-- Right has no moves from `1`. -/
instance instIsEmptyRightMovesOne : IsEmpty (1 : PGame.{u}).RightMoves :=
  inferInstanceAs (IsEmpty PEmpty)

@[simp, grind =]
theorem one_moveLeft (i : (1 : PGame.{u}).LeftMoves) : (1 : PGame.{u}).moveLeft i = 0 := rfl

/-- Conway's first-player-win impartial pre-game `star = {0 | 0}` (`*`). -/
def star : PGame.{u} := mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ 0)

theorem star_def : (star : PGame.{u}) = mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ 0) := rfl

/-- Left has a unique move from `star`. -/
instance instUniqueLeftMovesStar : Unique (star : PGame.{u}).LeftMoves :=
  inferInstanceAs (Unique PUnit)

/-- Right has a unique move from `star`. -/
instance instUniqueRightMovesStar : Unique (star : PGame.{u}).RightMoves :=
  inferInstanceAs (Unique PUnit)

@[simp, grind =]
theorem star_moveLeft (i : (star : PGame.{u}).LeftMoves) : (star : PGame.{u}).moveLeft i = 0 := rfl

@[simp, grind =] theorem star_moveRight (j : (star : PGame.{u}).RightMoves) :
    (star : PGame.{u}).moveRight j = 0 := rfl

/-- `PGame.{u}` is nontrivial: `0 ≠ 1` because `(0 : PGame).LeftMoves` is empty while
`(1 : PGame).LeftMoves` is inhabited. -/
instance instNontrivial : Nontrivial PGame.{u} := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  exact IsEmpty.false (cast (congrArg LeftMoves h).symm default)

/-- Recursive negation of a pre-game, swapping the roles of Left and Right at every node. -/
def neg : PGame.{u} → PGame.{u}
  | mk xl xr xL xR => mk xr xl (fun j ↦ neg (xR j)) (fun i ↦ neg (xL i))

/-- Negation operation `-x` on `PGame.{u}` given by `PGame.neg`. -/
instance instNeg : Neg PGame.{u} := ⟨neg⟩

theorem neg_def (x : PGame.{u}) : -x = neg x := rfl

@[simp, grind =] theorem neg_mk (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u}) :
    -(mk xl xr xL xR) = mk xr xl (fun j ↦ -(xR j)) (fun i ↦ -(xL i)) := rfl

/-- Pre-game negation is strictly involutive (`-(-x) = x` as pre-game trees). -/
instance instInvolutiveNeg : InvolutiveNeg PGame.{u} where
  neg_neg x := by
    induction x with
    | mk xl xr xL xR ihL ihR =>
      simp only [neg_mk]
      congr <;> funext k
      · exact ihL k
      · exact ihR k

/-- The zero pre-game is self-negating: `-0 = 0`. -/
@[simp, grind =] theorem neg_zero : (-0 : PGame.{u}) = 0 := by
  change mk PEmpty PEmpty _ _ = mk PEmpty PEmpty _ _
  congr <;> funext i <;> exact i.elim

/-- Conway's pre-game `star = {0 | 0}` is self-negating: `-star = star`. -/
@[simp, grind =]
theorem neg_star : (-star : PGame.{u}) = star := by simp only [star_def, neg_mk, neg_zero]

/-- Canonical equivalence identifying Left moves of `-x` with Right moves of `x`. -/
def toLeftMovesNeg {x : PGame.{u}} : (-x).LeftMoves ≃ x.RightMoves := by
  cases x; exact Equiv.refl _

/-- Canonical equivalence identifying Right moves of `-x` with Left moves of `x`. -/
def toRightMovesNeg {x : PGame.{u}} : (-x).RightMoves ≃ x.LeftMoves := by
  cases x; exact Equiv.refl _

@[simp, grind =]
theorem toLeftMovesNeg_mk {xl xr : Type u} {xL : xl → PGame.{u}} {xR : xr → PGame.{u}} :
    @toLeftMovesNeg (mk xl xr xL xR) = Equiv.refl xr := rfl

@[simp, grind =]
theorem toRightMovesNeg_mk {xl xr : Type u} {xL : xl → PGame.{u}} {xR : xr → PGame.{u}} :
    @toRightMovesNeg (mk xl xr xL xR) = Equiv.refl xl := rfl

@[simp, grind =] theorem moveLeft_neg (x : PGame.{u}) (j : x.RightMoves) :
    (-x).moveLeft (toLeftMovesNeg.symm j) = -(x.moveRight j) := by cases x; rfl

@[simp, grind =] theorem moveRight_neg (x : PGame.{u}) (i : x.LeftMoves) :
    (-x).moveRight (toRightMovesNeg.symm i) = -(x.moveLeft i) := by cases x; rfl

/-- Option projection for `-x` indexed directly by `(-x).LeftMoves`. -/
@[grind =] theorem moveLeft_neg' (x : PGame.{u}) (j : (-x).LeftMoves) :
    (-x).moveLeft j = -(x.moveRight (toLeftMovesNeg j)) := by cases x; rfl

/-- Option projection for `-x` indexed directly by `(-x).RightMoves`. -/
@[grind =] theorem moveRight_neg' (x : PGame.{u}) (i : (-x).RightMoves) :
    (-x).moveRight i = -(x.moveLeft (toRightMovesNeg i)) := by cases x; rfl

/-- Universal quantification over Left moves of `-x` reduces to Right moves of `x`. -/
theorem forall_leftMoves_neg {x : PGame.{u}} {P : (-x).LeftMoves → Prop} :
    (∀ j : (-x).LeftMoves, P j) ↔ ∀ j : x.RightMoves, P (toLeftMovesNeg.symm j) :=
  toLeftMovesNeg.symm.forall_congr_right.symm

/-- Universal quantification over Right moves of `-x` reduces to Left moves of `x`. -/
theorem forall_rightMoves_neg {x : PGame.{u}} {P : (-x).RightMoves → Prop} :
    (∀ i : (-x).RightMoves, P i) ↔ ∀ i : x.LeftMoves, P (toRightMovesNeg.symm i) :=
  toRightMovesNeg.symm.forall_congr_right.symm

/-- Existential quantification over Left moves of `-x` reduces to Right moves of `x`. -/
theorem exists_leftMoves_neg {x : PGame.{u}} {P : (-x).LeftMoves → Prop} :
    (∃ j : (-x).LeftMoves, P j) ↔ ∃ j : x.RightMoves, P (toLeftMovesNeg.symm j) :=
  toLeftMovesNeg.symm.exists_congr_right.symm

/-- Existential quantification over Right moves of `-x` reduces to Left moves of `x`. -/
theorem exists_rightMoves_neg {x : PGame.{u}} {P : (-x).RightMoves → Prop} :
    (∃ i : (-x).RightMoves, P i) ↔ ∃ i : x.LeftMoves, P (toRightMovesNeg.symm i) :=
  toRightMovesNeg.symm.exists_congr_right.symm

/-- A structural relabelling between pre-games `x` and `y` consists of equivalences between their
Left and Right move index types together with recursive relabellings on all corresponding options.
-/
inductive Relabelling : PGame.{u} → PGame.{u} → Type (u + 1)
  | mk {x y : PGame.{u}} (L : x.LeftMoves ≃ y.LeftMoves) (R : x.RightMoves ≃ y.RightMoves)
      (hL : ∀ i, Relabelling (x.moveLeft i) (y.moveLeft (L i)))
      (hR : ∀ j, Relabelling (x.moveRight (R.symm j)) (y.moveRight j)) : Relabelling x y

namespace Relabelling

/-- The Left move equivalence underlying a pre-game relabelling. -/
def equivLeft {x y : PGame.{u}} : Relabelling x y → (x.LeftMoves ≃ y.LeftMoves) | mk L _ _ _ => L

/-- The Right move equivalence underlying a pre-game relabelling. -/
def equivRight {x y : PGame.{u}} : Relabelling x y → (x.RightMoves ≃ y.RightMoves)
  | mk _ R _ _ => R

/-- The recursive relabelling on Left options indexed from the source pre-game `x`. -/
def moveLeft {x y : PGame.{u}} :
    ∀ (r : Relabelling x y) (i : x.LeftMoves),
      Relabelling (x.moveLeft i) (y.moveLeft (r.equivLeft i))
  | mk _ _ hL _ => hL

/-- The recursive relabelling on Right options indexed from the target pre-game `y`. -/
def moveRight {x y : PGame.{u}} :
    ∀ (r : Relabelling x y) (j : y.RightMoves),
      Relabelling (x.moveRight (r.equivRight.symm j)) (y.moveRight j)
  | mk _ _ _ hR => hR

@[simp, grind =] theorem equivLeft_mk {x y : PGame.{u}} (L : x.LeftMoves ≃ y.LeftMoves)
    (R : x.RightMoves ≃ y.RightMoves)
    (hL : ∀ i, Relabelling (x.moveLeft i) (y.moveLeft (L i)))
    (hR : ∀ j, Relabelling (x.moveRight (R.symm j)) (y.moveRight j)) :
    (mk L R hL hR).equivLeft = L := rfl

@[simp, grind =] theorem equivRight_mk {x y : PGame.{u}} (L : x.LeftMoves ≃ y.LeftMoves)
    (R : x.RightMoves ≃ y.RightMoves)
    (hL : ∀ i, Relabelling (x.moveLeft i) (y.moveLeft (L i)))
    (hR : ∀ j, Relabelling (x.moveRight (R.symm j)) (y.moveRight j)) :
    (mk L R hL hR).equivRight = R := rfl

/-- The recursive relabelling on Left options indexed from the target pre-game `y`. -/
def moveLeftSymm {x y : PGame.{u}} (r : Relabelling x y) (i : y.LeftMoves) :
    Relabelling (x.moveLeft (r.equivLeft.symm i)) (y.moveLeft i) :=
  by simpa using r.moveLeft (r.equivLeft.symm i)

/-- The recursive relabelling on Right options indexed from the source pre-game `x`. -/
def moveRightSymm {x y : PGame.{u}} (r : Relabelling x y) (j : x.RightMoves) :
    Relabelling (x.moveRight j) (y.moveRight (r.equivRight j)) :=
  by simpa using r.moveRight (r.equivRight j)

/-- Identity relabelling of a pre-game with itself. -/
def refl : ∀ x : PGame.{u}, Relabelling x x
  | PGame.mk xl xr xL xR =>
    mk (Equiv.refl xl) (Equiv.refl xr) (fun i ↦ refl (xL i)) (fun j ↦ refl (xR j))

/-- Inverse of a pre-game relabelling. -/
def symm {x y : PGame.{u}} : Relabelling x y → Relabelling y x
  | mk L R hL hR =>
    mk L.symm R.symm (fun i ↦ by simpa using (hL (L.symm i)).symm)
      (fun j ↦ by simpa using (hR (R j)).symm)

/-- Composition of pre-game relabellings. -/
def trans {x y z : PGame.{u}} : Relabelling x y → Relabelling y z → Relabelling x z
  | mk L₁ R₁ hL₁ hR₁, mk L₂ R₂ hL₂ hR₂ =>
    mk (L₁.trans L₂) (R₁.trans R₂) (fun i ↦ (hL₁ i).trans (hL₂ (L₁ i)))
      (fun j ↦ (hR₁ (R₂.symm j)).trans (hR₂ j))

/-- Functoriality of pre-game relabelling under negation. -/
def negCongr : ∀ {x y : PGame.{u}}, Relabelling x y → Relabelling (-x) (-y)
  | _, _, mk L R hL hR =>
    mk (toLeftMovesNeg.trans (R.trans toLeftMovesNeg.symm))
      (toRightMovesNeg.trans (L.trans toRightMovesNeg.symm))
      (fun j ↦ by simpa [moveLeft_neg'] using negCongr (hR (R (toLeftMovesNeg j))))
      (fun i ↦ by simpa [moveRight_neg'] using negCongr (hL (L.symm (toRightMovesNeg i))))

/-- Existence of a structural relabelling between `-x` and `-y` is equivalent to one between `x`
and `y`. -/
theorem nonempty_neg_iff {x y : PGame.{u}} :
    Nonempty (Relabelling (-x) (-y)) ↔ Nonempty (Relabelling x y) :=
  ⟨fun ⟨r⟩ ↦ ⟨by simpa only [neg_neg] using r.negCongr⟩, fun ⟨r⟩ ↦ ⟨r.negCongr⟩⟩

end Relabelling

end PGame

end SetTheory

end

/-! ### 3. Conway's recursive preorder, `LF`, `Equiv`, and `Fuzzy` -/

namespace SetTheory.PGame

universe u

private noncomputable def cmp (x y : PGame.{u}) : Prop × Prop :=
  PGame.rec (motive := fun _ ↦ PGame.{u} → Prop × Prop)
    (fun xl xr _ _ ihL ihR y ↦ PGame.rec (motive := fun _ ↦ Prop × Prop)
      (fun yl yr yL yR jhL jhR ↦
        let yy := mk yl yr yL yR
        ((∀ i : xl, ¬ (ihL i yy).2) ∧ (∀ j : yr, ¬ (jhR j).2),
         (∀ i : yl, ¬ (jhL i).1) ∧ (∀ j : xr, ¬ (ihR j yy).1))) y) x y

private theorem cmp_mk (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u})
    (yl yr : Type u) (yL : yl → PGame.{u}) (yR : yr → PGame.{u}) :
    cmp (mk xl xr xL xR) (mk yl yr yL yR) =
      ((∀ i : xl, ¬ (cmp (xL i) (mk yl yr yL yR)).2) ∧
        (∀ j : yr, ¬ (cmp (mk xl xr xL xR) (yR j)).2),
       (∀ i : yl, ¬ (cmp (mk xl xr xL xR) (yL i)).1) ∧
        (∀ j : xr, ¬ (cmp (xR j) (mk yl yr yL yR)).1)) := rfl

private theorem cmp_symm (x y : PGame.{u}) :
    ((cmp x y).2 ↔ (cmp y x).1) ∧ ((cmp x y).1 ↔ (cmp y x).2) := by
  induction x generalizing y with
  | mk xl xr xL xR ihL ihR =>
    induction y with
    | mk yl yr yL yR jhL jhR =>
      rw [cmp_mk, cmp_mk]; dsimp only
      exact ⟨and_congr (forall_congr' fun i ↦ not_congr (jhL i).2)
        (forall_congr' fun j ↦ not_congr (ihR j (mk yl yr yL yR)).2),
        and_congr (forall_congr' fun i ↦ not_congr (ihL i (mk yl yr yL yR)).1)
        (forall_congr' fun j ↦ not_congr (jhR j).1)⟩

/-- Conway's recursive comparison predicate `x ≤ y` on pre-games, defined by primitive structural
recursion on both arguments so that `x ≤ y` holds iff no Left option of `x` is `≥ y` and `x` is not
`≥` any Right option of `y`. -/
public protected noncomputable def le (x y : PGame.{u}) : Prop := (cmp x y).1

private theorem le_mk_iff (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u})
    (yl yr : Type u) (yL : yl → PGame.{u}) (yR : yr → PGame.{u}) :
    PGame.le (mk xl xr xL xR) (mk yl yr yL yR) ↔
      (∀ i : xl, ¬ PGame.le (mk yl yr yL yR) (xL i)) ∧
      (∀ j : yr, ¬ PGame.le (yR j) (mk xl xr xL xR)) := by
  change (cmp (mk xl xr xL xR) (mk yl yr yL yR)).1 ↔ _
  rw [cmp_mk]; dsimp only
  exact and_congr (forall_congr' fun i ↦ not_congr (cmp_symm (xL i) (mk yl yr yL yR)).1)
    (forall_congr' fun j ↦ not_congr (cmp_symm (mk xl xr xL xR) (yR j)).1)

end SetTheory.PGame

@[expose] public section

namespace SetTheory.PGame

universe u

/-- Conway's recursive inequality `x ≤ y` on pre-games (Right wins playing second in `y - x`). -/
noncomputable instance instLE : LE PGame.{u} := ⟨PGame.le⟩

/-- Conway's less-or-fuzzy relation `LF x y` (`x ⧏ y`), defined as `¬ y ≤ x` (Left wins playing
first in `y - x`). -/
def LF (x y : PGame.{u}) : Prop := ¬ y ≤ x

theorem lf_def {x y : PGame.{u}} : LF x y = ¬ y ≤ x := rfl

/-- `LF x y` holds if and only if `¬ y ≤ x`. -/
theorem lf_iff_not_ge {x y : PGame.{u}} : LF x y ↔ ¬ y ≤ x := Iff.rfl

@[simp, grind =] theorem not_le {x y : PGame.{u}} : ¬ x ≤ y ↔ LF y x := Iff.rfl

@[simp, grind =] theorem not_lf {x y : PGame.{u}} : ¬ LF x y ↔ y ≤ x := not_not

/-- **Conway's recursive characterization of `≤`.** A pre-game `x` satisfies `x ≤ y` if and only if
every Left option of `x` is less-or-fuzzy than `y` and `x` is less-or-fuzzy than every Right option
of `y`. -/
theorem le_iff_forall_lf {x y : PGame.{u}} :
    x ≤ y ↔ (∀ i, LF (x.moveLeft i) y) ∧ (∀ j, LF x (y.moveRight j)) := by
  cases x with | mk xl xr xL xR => cases y with | mk yl yr yL yR => exact le_mk_iff _ _ _ _ _ _ _ _

/-- **Conway's recursive characterization of `LF`.** A pre-game `x` is less-or-fuzzy than `y` if
and only if either `x ≤ y.moveLeft i` for some Left option of `y`, or `x.moveRight j ≤ y` for some
Right option of `x`. -/
theorem lf_iff_exists_le {x y : PGame.{u}} :
    LF x y ↔ (∃ i, x ≤ y.moveLeft i) ∨ (∃ j, x.moveRight j ≤ y) := by
  classical
  rw [lf_iff_not_ge, le_iff_forall_lf, not_and_or, not_forall, not_forall]
  exact or_congr (exists_congr fun _ ↦ not_lf) (exists_congr fun _ ↦ not_lf)

/-- Introduction rule for `x ≤ y` from `LF` bounds on all Left options of `x` and Right options of
`y`. -/
theorem le_of_forall_lf {x y : PGame.{u}} (hL : ∀ i, LF (x.moveLeft i) y)
    (hR : ∀ j, LF x (y.moveRight j)) : x ≤ y :=
  le_iff_forall_lf.mpr ⟨hL, hR⟩

/-- If `x ≤ y`, then every Left option of `x` is less-or-fuzzy than `y`. -/
theorem moveLeft_lf_of_le {x y : PGame.{u}} (h : x ≤ y) (i : x.LeftMoves) : LF (x.moveLeft i) y :=
  (le_iff_forall_lf.mp h).1 i

/-- If `x ≤ y`, then `x` is less-or-fuzzy than every Right option of `y`. -/
theorem lf_moveRight_of_le {x y : PGame.{u}} (h : x ≤ y) (j : y.RightMoves) :
    LF x (y.moveRight j) := (le_iff_forall_lf.mp h).2 j

/-- If `x ≤ y.moveLeft i` for some Left move `i` of `y`, then `LF x y`. -/
theorem lf_of_le_moveLeft {x y : PGame.{u}} {i : y.LeftMoves} (h : x ≤ y.moveLeft i) : LF x y :=
  lf_iff_exists_le.mpr (Or.inl ⟨i, h⟩)

/-- If `x.moveRight j ≤ y` for some Right move `j` of `x`, then `LF x y`. -/
theorem lf_of_moveRight_le {x y : PGame.{u}} {j : x.RightMoves} (h : x.moveRight j ≤ y) : LF x y :=
  lf_iff_exists_le.mpr (Or.inr ⟨j, h⟩)

/-- Conway's inequality `≤` on pre-games is reflexive. -/
protected theorem le_refl (x : PGame.{u}) : x ≤ x := by
  induction x with
  | mk xl xr xL xR ihL ihR =>
    exact le_of_forall_lf
      (fun i ↦ lf_of_le_moveLeft (y := mk xl xr xL xR) (i := i) (ihL i))
      (fun j ↦ lf_of_moveRight_le (x := mk xl xr xL xR) (j := j) (ihR j))

/-- The less-or-fuzzy relation `LF` is irreflexive. -/
@[simp] theorem lf_irrefl (x : PGame.{u}) : ¬ LF x x := not_lf.mpr (PGame.le_refl x)

private theorem le_trans_aux {x y z : PGame.{u}} :
    (x ≤ y → y ≤ z → x ≤ z) ∧ (y ≤ z → z ≤ x → y ≤ x) ∧ (z ≤ x → x ≤ y → z ≤ y) := by
  induction x generalizing y z with
  | mk xl xr xL xR ihxL ihxR =>
    induction y generalizing z with
    | mk yl yr yL yR ihyL ihyR =>
      induction z with
      | mk zl zr zL zR ihzL ihzR =>
        refine ⟨fun hxy hyz ↦ le_of_forall_lf
            (fun i ↦ fun hzxL ↦ moveLeft_lf_of_le hxy i ((ihxL i).2.1 hyz hzxL))
            (fun k ↦ fun hzRx ↦ lf_moveRight_of_le hyz k ((ihzR k).2.2 hzRx hxy)),
          fun hyz hzx ↦ le_of_forall_lf
            (fun i ↦ fun hxyL ↦ moveLeft_lf_of_le hyz i ((ihyL i).2.2 hzx hxyL))
            (fun k ↦ fun hxRy ↦ lf_moveRight_of_le hzx k ((ihxR k).1 hxRy hyz)),
          fun hzx hxy ↦ le_of_forall_lf
            (fun i ↦ fun hyzL ↦ moveLeft_lf_of_le hzx i ((ihzL i).1 hxy hyzL))
            (fun k ↦ fun hyRz ↦ lf_moveRight_of_le hxy k ((ihyR k).2.1 hyRz hzx))⟩

/-- **Transitivity of Conway's inequality.** For all pre-games `x, y, z`, `x ≤ y` and `y ≤ z`
imply `x ≤ z`. -/
protected theorem le_trans {x y z : PGame.{u}} : x ≤ y → y ≤ z → x ≤ z := le_trans_aux.1

/-- Conway's recursive comparison endows `PGame.{u}` with a `Preorder`. -/
noncomputable instance instPreorder : Preorder PGame.{u} where
  le_refl := PGame.le_refl
  le_trans _ _ _ := PGame.le_trans

/-- Strict inequality `x < y` is equivalent to `x ≤ y ∧ LF x y`. -/
theorem lt_iff_le_and_lf {x y : PGame.{u}} : x < y ↔ x ≤ y ∧ LF x y := lt_iff_le_not_ge

/-- Mixed transitivity: `x ≤ y` and `LF y z` imply `LF x z`. -/
theorem lf_of_le_of_lf {x y z : PGame.{u}} (h₁ : x ≤ y) (h₂ : LF y z) : LF x z :=
  fun hzx ↦ h₂ (hzx.trans h₁)

/-- Mixed transitivity: `LF x y` and `y ≤ z` imply `LF x z`. -/
theorem lf_of_lf_of_le {x y z : PGame.{u}} (h₁ : LF x y) (h₂ : y ≤ z) : LF x z :=
  fun hzx ↦ h₁ (h₂.trans hzx)

/-- Mixed transitivity with `<`: `x < y` and `LF y z` imply `LF x z`. -/
theorem lf_of_lt_of_lf {x y z : PGame.{u}} (h₁ : x < y) (h₂ : LF y z) : LF x z :=
  lf_of_le_of_lf h₁.le h₂

/-- Mixed transitivity with `<`: `LF x y` and `y < z` imply `LF x z`. -/
theorem lf_of_lf_of_lt {x y z : PGame.{u}} (h₁ : LF x y) (h₂ : y < z) : LF x z :=
  lf_of_lf_of_le h₁ h₂.le

/-- Every Left option of `x` is less-or-fuzzy than `x`. -/
theorem moveLeft_lf (x : PGame.{u}) (i : x.LeftMoves) : LF (x.moveLeft i) x :=
  moveLeft_lf_of_le le_rfl i

/-- Every pre-game `x` is less-or-fuzzy than each of its Right options. -/
theorem lf_moveRight (x : PGame.{u}) (j : x.RightMoves) : LF x (x.moveRight j) :=
  lf_moveRight_of_le le_rfl j

private theorem neg_le_neg_aux (x y : PGame.{u}) : (-y ≤ -x ↔ x ≤ y) ∧ (-x ≤ -y ↔ y ≤ x) := by
  induction x generalizing y with
  | mk xl xr xL xR ihL ihR =>
    induction y with
    | mk yl yr yL yR jhL jhR =>
      refine ⟨?_, ?_⟩ <;>
        rw [le_iff_forall_lf, le_iff_forall_lf, forall_leftMoves_neg, forall_rightMoves_neg] <;>
        simp only [moveLeft_neg, moveRight_neg, lf_iff_not_ge]
      · exact ⟨fun ⟨h1, h2⟩ ↦
            ⟨fun i h ↦ h2 i ((ihL i _).2.mpr h), fun j h ↦ h1 j ((jhR j).2.mpr h)⟩,
          fun ⟨h1, h2⟩ ↦
            ⟨fun j h ↦ h2 j ((jhR j).2.mp h), fun i h ↦ h1 i ((ihL i _).2.mp h)⟩⟩
      · exact ⟨fun ⟨h1, h2⟩ ↦
            ⟨fun i h ↦ h2 i ((jhL i).1.mpr h), fun j h ↦ h1 j ((ihR j _).1.mpr h)⟩,
          fun ⟨h1, h2⟩ ↦
            ⟨fun j h ↦ h2 j ((ihR j _).1.mp h), fun i h ↦ h1 i ((jhL i).1.mp h)⟩⟩

/-- Negation reverses Conway's inequality: `-y ≤ -x ↔ x ≤ y`. -/
@[simp, grind =]
theorem neg_le_neg_iff {x y : PGame.{u}} : -y ≤ -x ↔ x ≤ y := (neg_le_neg_aux x y).1

/-- Negation reverses the less-or-fuzzy relation: `LF (-y) (-x) ↔ LF x y`. -/
@[simp, grind =] theorem lf_neg_iff {x y : PGame.{u}} : LF (-y) (-x) ↔ LF x y := by
  rw [lf_iff_not_ge, lf_iff_not_ge, neg_le_neg_iff]

/-- Moving negation across `≤`: `-x ≤ y ↔ -y ≤ x`. -/
theorem neg_le_iff {x y : PGame.{u}} : -x ≤ y ↔ -y ≤ x := by rw [← neg_le_neg_iff, neg_neg]

/-- Moving negation across `≤`: `x ≤ -y ↔ y ≤ -x`. -/
theorem le_neg_iff {x y : PGame.{u}} : x ≤ -y ↔ y ≤ -x := by rw [← neg_le_neg_iff, neg_neg]

/-- Negation reverses strict inequality: `-y < -x ↔ x < y`. -/
@[simp, grind =] theorem neg_lt_neg_iff {x y : PGame.{u}} : -y < -x ↔ x < y := by
  simp only [lt_iff_le_not_ge, neg_le_neg_iff]

/-- Conway equivalence (`x ≈ y`) of pre-games: `x ≤ y ∧ y ≤ x` (second player wins `x - y`). -/
def Equiv (x y : PGame.{u}) : Prop := x ≤ y ∧ y ≤ x

theorem equiv_def {x y : PGame.{u}} : Equiv x y = (x ≤ y ∧ y ≤ x) := rfl

/-- Conway equivalence `Equiv x y` holds if and only if `x ≤ y ∧ y ≤ x`. -/
theorem equiv_iff_le_and_ge {x y : PGame.{u}} : Equiv x y ↔ x ≤ y ∧ y ≤ x := Iff.rfl

/-- Reflexivity of Conway pre-game equivalence. -/
@[refl] theorem Equiv.refl (x : PGame.{u}) : Equiv x x := ⟨le_rfl, le_rfl⟩

/-- Symmetry of Conway pre-game equivalence. -/
@[symm] theorem Equiv.symm {x y : PGame.{u}} (h : Equiv x y) : Equiv y x := ⟨h.2, h.1⟩

/-- Transitivity of Conway pre-game equivalence. -/
@[trans] theorem Equiv.trans {x y z : PGame.{u}} (h₁ : Equiv x y) (h₂ : Equiv y z) : Equiv x z :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- First inequality projection `x ≤ y` from `Equiv x y`. -/
theorem Equiv.le {x y : PGame.{u}} (h : Equiv x y) : x ≤ y := h.1

/-- Second inequality projection `y ≤ x` from `Equiv x y`. -/
theorem Equiv.ge {x y : PGame.{u}} (h : Equiv x y) : y ≤ x := h.2

/-- The canonical setoid on `PGame.{u}` with equivalence relation `PGame.Equiv`. -/
def setoid : Setoid PGame.{u} := ⟨Equiv, ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩⟩

@[simp, grind =] theorem setoid_r {x y : PGame.{u}} : setoid x y ↔ x.Equiv y := Iff.rfl

/-- Fuzzy (confused) incomparability `Fuzzy x y` (`x ‖ y`): `LF x y ∧ LF y x`. -/
def Fuzzy (x y : PGame.{u}) : Prop := LF x y ∧ LF y x

theorem fuzzy_def {x y : PGame.{u}} : Fuzzy x y = (LF x y ∧ LF y x) := rfl

/-- Fuzziness `Fuzzy x y` holds if and only if `LF x y ∧ LF y x`. -/
theorem fuzzy_iff_lf_and_lf {x y : PGame.{u}} : Fuzzy x y ↔ LF x y ∧ LF y x := Iff.rfl

/-- Fuzziness is equivalent to mutual incomparability `¬ x ≤ y ∧ ¬ y ≤ x`. -/
theorem fuzzy_iff_not_le_and_not_ge {x y : PGame.{u}} : Fuzzy x y ↔ ¬ x ≤ y ∧ ¬ y ≤ x := and_comm

/-- Symmetry of the fuzzy relation on pre-games. -/
@[symm] theorem Fuzzy.symm {x y : PGame.{u}} (h : Fuzzy x y) : Fuzzy y x := ⟨h.2, h.1⟩

/-- No pre-game is fuzzy with itself. -/
@[simp] theorem fuzzy_irrefl (x : PGame.{u}) : ¬ Fuzzy x x := fun h ↦ lf_irrefl x h.1

/-- Conway equivalence respects `≤` in both arguments. -/
theorem Equiv.le_congr {x₁ x₂ y₁ y₂ : PGame.{u}} (hx : x₁.Equiv x₂) (hy : y₁.Equiv y₂) :
    x₁ ≤ y₁ ↔ x₂ ≤ y₂ :=
  ⟨fun h ↦ hx.2.trans (h.trans hy.1), fun h ↦ hx.1.trans (h.trans hy.2)⟩

/-- Conway equivalence respects `LF` in both arguments. -/
theorem Equiv.lf_congr {x₁ x₂ y₁ y₂ : PGame.{u}} (hx : x₁.Equiv x₂) (hy : y₁.Equiv y₂) :
    LF x₁ y₁ ↔ LF x₂ y₂ := not_congr (hy.le_congr hx)

/-- Conway equivalence respects `<` in both arguments. -/
theorem Equiv.lt_congr {x₁ x₂ y₁ y₂ : PGame.{u}} (hx : x₁.Equiv x₂) (hy : y₁.Equiv y₂) :
    x₁ < y₁ ↔ x₂ < y₂ := by
  simpa only [lt_iff_le_not_ge] using and_congr (hx.le_congr hy) (not_congr (hy.le_congr hx))

/-- Conway equivalence respects `Fuzzy` in both arguments. -/
theorem Equiv.fuzzy_congr {x₁ x₂ y₁ y₂ : PGame.{u}} (hx : x₁.Equiv x₂) (hy : y₁.Equiv y₂) :
    x₁.Fuzzy y₁ ↔ x₂.Fuzzy y₂ := and_congr (hx.lf_congr hy) (hy.lf_congr hx)

/-- Negation preserves Conway equivalence: `(-x).Equiv (-y) ↔ x.Equiv y`. -/
@[simp, grind =] theorem neg_equiv_neg_iff {x y : PGame.{u}} : (-x).Equiv (-y) ↔ x.Equiv y := by
  rw [equiv_iff_le_and_ge, equiv_iff_le_and_ge, neg_le_neg_iff, neg_le_neg_iff, and_comm]

/-- Negation preserves fuzziness: `(-x).Fuzzy (-y) ↔ x.Fuzzy y`. -/
@[simp, grind =] theorem neg_fuzzy_neg_iff {x y : PGame.{u}} : (-x).Fuzzy (-y) ↔ x.Fuzzy y := by
  rw [fuzzy_iff_lf_and_lf, fuzzy_iff_lf_and_lf, lf_neg_iff, lf_neg_iff, and_comm]

/-- Negation congruence for Conway equivalence. -/
theorem Equiv.neg {x y : PGame.{u}} (h : x.Equiv y) : (-x).Equiv (-y) := neg_equiv_neg_iff.mpr h

/-- Negation congruence for fuzziness. -/
theorem Fuzzy.neg {x y : PGame.{u}} (h : x.Fuzzy y) : (-x).Fuzzy (-y) := neg_fuzzy_neg_iff.mpr h

/-- Every structural relabelling `Relabelling x y` implies `x ≤ y`. -/
theorem Relabelling.le {x y : PGame.{u}} (r : Relabelling x y) : x ≤ y := by
  induction r with
  | @mk x y L R _ _ ihL ihR =>
    exact le_of_forall_lf (fun i ↦ lf_of_le_of_lf (ihL i) (moveLeft_lf y (L i)))
      (fun j ↦ lf_of_lf_of_le (lf_moveRight x (R.symm j)) (ihR j))

/-- Structurally relabelled pre-games are Conway-equivalent. -/
theorem Relabelling.equiv {x y : PGame.{u}} (r : Relabelling x y) : x.Equiv y := ⟨r.le, r.symm.le⟩

/-! ### 4. Conway's four outcome classes and concrete witnesses -/

/-- `x ≤ 0` holds if and only if every Left option of `x` is less-or-fuzzy than `0`. -/
theorem le_zero_iff {x : PGame.{u}} : x ≤ 0 ↔ ∀ i, LF (x.moveLeft i) 0 := by
  rw [le_iff_forall_lf]; exact and_iff_left (fun j ↦ j.elim)

/-- `0 ≤ x` holds if and only if `0` is less-or-fuzzy than every Right option of `x`. -/
theorem zero_le_iff {x : PGame.{u}} : 0 ≤ x ↔ ∀ j, LF 0 (x.moveRight j) := by
  rw [le_iff_forall_lf]; exact and_iff_right (fun i ↦ i.elim)

/-- `LF x 0` holds if and only if `x.moveRight j ≤ 0` for some Right move `j` of `x`. -/
theorem lf_zero_iff {x : PGame.{u}} : LF x 0 ↔ ∃ j, x.moveRight j ≤ 0 := by
  rw [lf_iff_exists_le]; exact or_iff_right (fun ⟨i, _⟩ ↦ i.elim)

/-- `LF 0 x` holds if and only if `0 ≤ x.moveLeft i` for some Left move `i` of `x`. -/
theorem zero_lf_iff {x : PGame.{u}} : LF 0 x ↔ ∃ i, 0 ≤ x.moveLeft i := by
  rw [lf_iff_exists_le]; exact or_iff_left (fun ⟨j, _⟩ ↦ j.elim)

/-- `x < 0` holds iff every Left option is `⧏ 0` and some Right option is `≤ 0`. -/
theorem lt_zero_iff {x : PGame.{u}} :
    x < 0 ↔ (∀ i, LF (x.moveLeft i) 0) ∧ (∃ j, x.moveRight j ≤ 0) := by
  rw [lt_iff_le_not_ge, le_zero_iff, not_le, lf_zero_iff]

/-- `0 < x` holds iff `0` is `⧏` every Right option and some Left option is `≥ 0`. -/
theorem zero_lt_iff {x : PGame.{u}} :
    0 < x ↔ (∀ j, LF 0 (x.moveRight j)) ∧ (∃ i, 0 ≤ x.moveLeft i) := by
  rw [lt_iff_le_not_ge, zero_le_iff, not_le, zero_lf_iff]

/-- `x.Equiv 0` holds iff every Left option is `⧏ 0` and `0` is `⧏` every Right option. -/
theorem equiv_zero_iff {x : PGame.{u}} :
    x.Equiv 0 ↔ (∀ i, LF (x.moveLeft i) 0) ∧ (∀ j, LF 0 (x.moveRight j)) := by
  rw [equiv_iff_le_and_ge, le_zero_iff, zero_le_iff]

/-- `x.Fuzzy 0` holds iff some Left option of `x` is `≥ 0` and some Right option is `≤ 0`. -/
theorem fuzzy_zero_iff {x : PGame.{u}} :
    x.Fuzzy 0 ↔ (∃ i, 0 ≤ x.moveLeft i) ∧ (∃ j, x.moveRight j ≤ 0) := by
  rw [fuzzy_iff_lf_and_lf, lf_zero_iff, zero_lf_iff, and_comm]

/-- **Conway's general four-way comparison partition.** For any pre-games `x` and `y`, at least one
of `x < y`, `x.Equiv y`, `y < x`, or `x.Fuzzy y` holds. -/
theorem lt_or_equiv_or_gt_or_fuzzy (x y : PGame.{u}) :
    x < y ∨ x.Equiv y ∨ y < x ∨ x.Fuzzy y := by
  by_cases hxy : x ≤ y <;> by_cases hyx : y ≤ x
  · exact Or.inr (Or.inl ⟨hxy, hyx⟩)
  · exact Or.inl (lt_of_le_not_ge hxy hyx)
  · exact Or.inr (Or.inr (Or.inl (lt_of_le_not_ge hyx hxy)))
  · exact Or.inr (Or.inr (Or.inr ⟨hyx, hxy⟩))

/-- **Conway's four outcome classes.** Every pre-game `x` is positive (`0 < x`, Left wins),
negative (`x < 0`, Right wins), zero-equivalent (`x.Equiv 0`, second player wins), or fuzzy with
zero (`x.Fuzzy 0`, first player wins). -/
theorem zero_lt_or_lt_zero_or_equiv_zero_or_fuzzy_zero (x : PGame.{u}) :
    0 < x ∨ x < 0 ∨ x.Equiv 0 ∨ x.Fuzzy 0 := by
  rcases lt_or_equiv_or_gt_or_fuzzy 0 x with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- Mutual exclusion between `x < y` and `x.Equiv y`. -/
theorem not_equiv_of_lt {x y : PGame.{u}} (h : x < y) : ¬ x.Equiv y := fun he ↦ h.not_ge he.2

/-- Mutual exclusion between `x < y` and `y < x`. -/
theorem not_gt_of_lt {x y : PGame.{u}} (h : x < y) : ¬ y < x := lt_asymm h

/-- Mutual exclusion between `x < y` and `x.Fuzzy y`. -/
theorem not_fuzzy_of_lt {x y : PGame.{u}} (h : x < y) : ¬ x.Fuzzy y := fun hf ↦ hf.2 h.le

/-- Mutual exclusion between `x.Equiv y` and `y < x`. -/
theorem not_gt_of_equiv {x y : PGame.{u}} (h : x.Equiv y) : ¬ y < x := fun hlt ↦ hlt.not_ge h.1

/-- Mutual exclusion between `x.Equiv y` and `x.Fuzzy y`. -/
theorem not_fuzzy_of_equiv {x y : PGame.{u}} (h : x.Equiv y) : ¬ x.Fuzzy y := fun hf ↦ hf.1 h.2

/-- Mutual exclusion between `y < x` and `x.Fuzzy y`. -/
theorem not_fuzzy_of_gt {x y : PGame.{u}} (h : y < x) : ¬ x.Fuzzy y := fun hf ↦ hf.1 h.le

/-- Pairwise mutual exclusion of Conway's four outcome classes when `0 < x`. -/
theorem outcome_disjoint_of_zero_lt {x : PGame.{u}} (h : 0 < x) :
    ¬ x < 0 ∧ ¬ x.Equiv 0 ∧ ¬ x.Fuzzy 0 :=
  ⟨lt_asymm h, fun he ↦ h.not_ge he.1, fun hf ↦ hf.1 h.le⟩

/-- Pairwise mutual exclusion of Conway's four outcome classes when `x < 0`. -/
theorem outcome_disjoint_of_lt_zero {x : PGame.{u}} (h : x < 0) :
    ¬ 0 < x ∧ ¬ x.Equiv 0 ∧ ¬ x.Fuzzy 0 :=
  ⟨lt_asymm h, not_equiv_of_lt h, not_fuzzy_of_lt h⟩

/-- Pairwise mutual exclusion of Conway's four outcome classes when `x.Equiv 0`. -/
theorem outcome_disjoint_of_equiv_zero {x : PGame.{u}} (h : x.Equiv 0) :
    ¬ 0 < x ∧ ¬ x < 0 ∧ ¬ x.Fuzzy 0 :=
  ⟨not_gt_of_equiv h, fun hlt ↦ hlt.not_ge h.2, not_fuzzy_of_equiv h⟩

/-- Pairwise mutual exclusion of Conway's four outcome classes when `x.Fuzzy 0`. -/
theorem outcome_disjoint_of_fuzzy_zero {x : PGame.{u}} (h : x.Fuzzy 0) :
    ¬ 0 < x ∧ ¬ x < 0 ∧ ¬ x.Equiv 0 :=
  ⟨fun hlt ↦ h.1 hlt.le, fun hlt ↦ h.2 hlt.le, fun he ↦ h.1 he.2⟩

/-- The unit pre-game `1 = {0 | }` is strictly positive: `0 < 1`. -/
theorem zero_lt_one : (0 : PGame.{u}) < 1 := zero_lt_iff.mpr ⟨fun j ↦ j.elim, ⟨default, le_rfl⟩⟩

/-- The pre-game `-1 = { | 0}` is strictly negative: `-1 < 0`. -/
theorem neg_one_lt_zero : (-1 : PGame.{u}) < 0 := by
  rw [← neg_zero, neg_lt_neg_iff]; exact zero_lt_one

/-- Conway's pre-game `star = {0 | 0}` is fuzzy (confused) with `0`. -/
theorem fuzzy_star_zero : (star : PGame.{u}).Fuzzy 0 :=
  fuzzy_zero_iff.mpr ⟨⟨default, le_rfl⟩, ⟨default, le_rfl⟩⟩

/-- `star` is strictly bounded above by `1`: `star < 1`. -/
theorem star_lt_one : (star : PGame.{u}) < 1 := by
  rw [lt_iff_le_not_ge, not_le]
  exact ⟨le_of_forall_lf (fun i ↦ by rw [star_moveLeft]; exact zero_lt_one.not_ge) (fun j ↦ j.elim),
    lf_of_moveRight_le (x := star) (y := 1) (j := default) zero_lt_one.le⟩

/-- `star` is strictly bounded below by `-1`: `-1 < star`. -/
theorem neg_one_lt_star : (-1 : PGame.{u}) < star := by
  rw [← neg_star, neg_lt_neg_iff]; exact star_lt_one

/-- Non-vacuity witness on nontrivial `PGame.{u}`: there exists a pre-game fuzzy with `0`. -/
theorem exists_fuzzy_zero : ∃ x : PGame.{u}, x.Fuzzy 0 := ⟨star, fuzzy_star_zero⟩

/-- Non-tautology witness on nontrivial `PGame.{u}`: there exists a pre-game not fuzzy with `0`. -/
theorem exists_not_fuzzy_zero : ∃ x : PGame.{u}, ¬ x.Fuzzy 0 :=
  ⟨1, (outcome_disjoint_of_zero_lt zero_lt_one).2.2⟩

/-! ### 5. Conway's gift-horse theorem and dominated-option elimination -/

/-- Adjoin a new Left option `x'` (indexed by `none : Option x.LeftMoves`) to a pre-game `x`. -/
def insertLeft (x x' : PGame.{u}) : PGame.{u} :=
  mk (Option x.LeftMoves) x.RightMoves (fun o ↦ o.elim x' x.moveLeft) x.moveRight

/-- Adjoin a new Right option `x''` (indexed by `none : Option x.RightMoves`) to a pre-game `x`. -/
def insertRight (x x'' : PGame.{u}) : PGame.{u} :=
  mk x.LeftMoves (Option x.RightMoves) x.moveLeft (fun o ↦ o.elim x'' x.moveRight)

theorem insertLeft_def (x x' : PGame.{u}) :
    x.insertLeft x' =
      mk (Option x.LeftMoves) x.RightMoves (fun o ↦ o.elim x' x.moveLeft) x.moveRight := rfl

theorem insertRight_def (x x'' : PGame.{u}) :
    x.insertRight x'' =
      mk x.LeftMoves (Option x.RightMoves) x.moveLeft (fun o ↦ o.elim x'' x.moveRight) := rfl

@[simp, grind =] theorem leftMoves_insertLeft (x x' : PGame.{u}) :
    (x.insertLeft x').LeftMoves = Option x.LeftMoves := rfl

@[simp, grind =] theorem rightMoves_insertLeft (x x' : PGame.{u}) :
    (x.insertLeft x').RightMoves = x.RightMoves := rfl

@[simp, grind =] theorem moveLeft_insertLeft_none (x x' : PGame.{u}) :
    (x.insertLeft x').moveLeft none = x' := rfl

@[simp, grind =] theorem moveLeft_insertLeft_some (x x' : PGame.{u}) (i : x.LeftMoves) :
    (x.insertLeft x').moveLeft (some i) = x.moveLeft i := rfl

@[simp, grind =] theorem moveRight_insertLeft (x x' : PGame.{u}) (j : x.RightMoves) :
    (x.insertLeft x').moveRight j = x.moveRight j := rfl

@[simp, grind =] theorem leftMoves_insertRight (x x'' : PGame.{u}) :
    (x.insertRight x'').LeftMoves = x.LeftMoves := rfl

@[simp, grind =] theorem rightMoves_insertRight (x x'' : PGame.{u}) :
    (x.insertRight x'').RightMoves = Option x.RightMoves := rfl

@[simp, grind =] theorem moveLeft_insertRight (x x'' : PGame.{u}) (i : x.LeftMoves) :
    (x.insertRight x'').moveLeft i = x.moveLeft i := rfl

@[simp, grind =] theorem moveRight_insertRight_none (x x'' : PGame.{u}) :
    (x.insertRight x'').moveRight none = x'' := rfl

@[simp, grind =] theorem moveRight_insertRight_some (x x'' : PGame.{u}) (j : x.RightMoves) :
    (x.insertRight x'').moveRight (some j) = x.moveRight j := rfl

/-- Adding any Left option `x'` can only help Left: `x ≤ x.insertLeft x'`. -/
theorem le_insertLeft (x x' : PGame.{u}) : x ≤ x.insertLeft x' :=
  le_of_forall_lf (fun i ↦ lf_of_le_moveLeft (y := x.insertLeft x') (i := some i) le_rfl)
    (lf_moveRight x)

/-- Adding any Right option `x''` can only help Right: `x.insertRight x'' ≤ x`. -/
theorem insertRight_le (x x'' : PGame.{u}) : x.insertRight x'' ≤ x :=
  le_of_forall_lf (moveLeft_lf x)
    (fun j ↦ lf_of_moveRight_le (x := x.insertRight x'') (j := some j) le_rfl)

/-- **Conway's Left Gift-Horse Criterion (`≤`).** `x.insertLeft x' ≤ x` holds iff `LF x' x`. -/
@[simp, grind =] theorem insertLeft_le_iff {x x' : PGame.{u}} : x.insertLeft x' ≤ x ↔ LF x' x := by
  refine ⟨fun h ↦ by simpa only [moveLeft_insertLeft_none] using moveLeft_lf_of_le h none,
    fun h ↦ le_of_forall_lf (fun o ↦ ?_) (fun j ↦ lf_of_moveRight_le (x := x.insertLeft x')
      (j := j) le_rfl)⟩
  cases o with
  | none => simpa only [moveLeft_insertLeft_none] using h
  | some i => simpa only [moveLeft_insertLeft_some] using moveLeft_lf x i

/-- **Conway's Left Gift-Horse Theorem (`Equiv`).** `(x.insertLeft x').Equiv x` iff `LF x' x`. -/
@[simp, grind =]
theorem insertLeft_equiv_iff {x x' : PGame.{u}} : (x.insertLeft x').Equiv x ↔ LF x' x := by
  rw [equiv_iff_le_and_ge, and_iff_left (le_insertLeft x x'), insertLeft_le_iff]

/-- **Conway's Left Gift-Horse Lemma.** If `LF x' x`, adjoining `x'` as a Left option yields a
pre-game Conway-equivalent to `x`. -/
theorem insertLeft_equiv_of_lf {x x' : PGame.{u}} (h : LF x' x) : (x.insertLeft x').Equiv x :=
  insertLeft_equiv_iff.mpr h

/-- **Left Dominated-Option Elimination.** If `x' ≤ x.moveLeft i` for some existing Left move `i`
of `x`, adjoining `x'` as a Left option yields a pre-game Conway-equivalent to `x`. -/
theorem insertLeft_equiv_of_le_moveLeft {x x' : PGame.{u}} (i : x.LeftMoves)
    (h : x' ≤ x.moveLeft i) : (x.insertLeft x').Equiv x :=
  insertLeft_equiv_of_lf (lf_of_le_of_lf h (moveLeft_lf x i))

/-- **Conway's Right Gift-Horse Criterion (`≤`).** `x ≤ x.insertRight x''` holds iff `LF x x''`. -/
@[simp, grind =]
theorem le_insertRight_iff {x x'' : PGame.{u}} : x ≤ x.insertRight x'' ↔ LF x x'' := by
  refine ⟨fun h ↦ by simpa only [moveRight_insertRight_none] using lf_moveRight_of_le h none,
    fun h ↦ le_of_forall_lf (fun i ↦ lf_of_le_moveLeft (y := x.insertRight x'') (i := i) le_rfl)
      (fun o ↦ ?_)⟩
  cases o with
  | none => simpa only [moveRight_insertRight_none] using h
  | some j => simpa only [moveRight_insertRight_some] using lf_moveRight x j

/-- **Conway's Right Gift-Horse Theorem (`Equiv`).** `(x.insertRight x'').Equiv x` iff `LF x x''`.
-/
@[simp, grind =]
theorem insertRight_equiv_iff {x x'' : PGame.{u}} : (x.insertRight x'').Equiv x ↔ LF x x'' := by
  rw [equiv_iff_le_and_ge, and_iff_right (insertRight_le x x''), le_insertRight_iff]

/-- **Conway's Right Gift-Horse Lemma.** If `LF x x''`, adjoining `x''` as a Right option yields a
pre-game Conway-equivalent to `x`. -/
theorem insertRight_equiv_of_lf {x x'' : PGame.{u}} (h : LF x x'') : (x.insertRight x'').Equiv x :=
  insertRight_equiv_iff.mpr h

/-- **Right Dominated-Option Elimination.** If `x.moveRight j ≤ x''` for some existing Right move
`j` of `x`, adjoining `x''` as a Right option yields a pre-game Conway-equivalent to `x`. -/
theorem insertRight_equiv_of_moveRight_le {x x'' : PGame.{u}} (j : x.RightMoves)
    (h : x.moveRight j ≤ x'') : (x.insertRight x'').Equiv x :=
  insertRight_equiv_of_lf (lf_of_lf_of_le (lf_moveRight x j) h)

end SetTheory.PGame
