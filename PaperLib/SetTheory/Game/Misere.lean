module

public import PaperLib.SetTheory.Game.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.BoundedOrder.Basic

import Mathlib.Data.Set.Insert
import Mathlib.Logic.Equiv.Basic

/-!
# Misère Outcome Classes, Recursive Win Predicates, and Universe Congruence on Pre-Games

This module develops combinatorial game theory under *misère play* (where a player with no legal
move on their turn wins) on `SetTheory.PGame.{u}`:

1. **Misère outcome classes (`SetTheory.PGame.MisereOutcome`)**: four-element outcome poset
   `L, R, N, P` with role-swapping involution `swap`, Left-win predicates `leftWinsL` and
   `leftWinsR`, `PartialOrder` and `BoundedOrder` (`R < N < L`, `R < P < L`, `N ‖ P`), and
   order-reversing `swap_le_swap_iff`.
2. **Recursive misère win predicates and outcome classification**: `MisereWinsLeftFirst`,
   `MisereWinsRightFirst`, `misereOutcome`, negation duality, `Relabelling` invariance,
   `misereOutcome_le_iff`, and evaluations on `0`, `1`, `-1`, and `star`.
3. **Misère universes and congruence**: `IsMisereUniverse`, `MisereLEOn`, `MisereEquivOn`,
   negation and addition congruence, zero-relabelling witnesses in nonempty universes,
   option-replacement congruence `MisereEquivOn.mk_congr`, and separation witnesses.

## Main declarations

- `SetTheory.PGame.MisereOutcome`, `SetTheory.PGame.MisereOutcome.swap`,
  `SetTheory.PGame.MisereOutcome.leftWinsL`, `SetTheory.PGame.MisereOutcome.leftWinsR`,
  `SetTheory.PGame.MisereOutcome.instPartialOrder`,
  `SetTheory.PGame.MisereOutcome.instBoundedOrder`,
  `SetTheory.PGame.MisereOutcome.swap_le_swap_iff`.
- `SetTheory.PGame.MisereWinsLeftFirst`, `SetTheory.PGame.MisereWinsRightFirst`,
  `SetTheory.PGame.misereWinsLeftFirst_iff`, `SetTheory.PGame.misereWinsRightFirst_iff`,
  `SetTheory.PGame.misereWinsLeftFirst_neg_iff`, `SetTheory.PGame.misereWinsRightFirst_neg_iff`,
  `SetTheory.PGame.Relabelling.misereWinsLeftFirst_iff`,
  `SetTheory.PGame.Relabelling.misereWinsRightFirst_iff`, `SetTheory.PGame.misereOutcome`,
  `SetTheory.PGame.misereOutcome_le_iff`, `SetTheory.PGame.misereOutcome_neg`,
  `SetTheory.PGame.Relabelling.misereOutcome_eq`.
- `SetTheory.PGame.IsMisereUniverse`, `SetTheory.PGame.isMisereUniverse_univ`,
  `SetTheory.PGame.exists_relabelling_zero_of_option_closed`,
  `SetTheory.PGame.IsMisereUniverse.exists_relabelling_zero`, `SetTheory.PGame.MisereLEOn`,
  `SetTheory.PGame.MisereEquivOn`,
  `SetTheory.PGame.MisereLEOn.misereOutcome_le_of_option_closed`,
  `SetTheory.PGame.MisereEquivOn.misereOutcome_eq_of_option_closed`,
  `SetTheory.PGame.MisereEquivOn.neg`, `SetTheory.PGame.MisereEquivOn.add_left`,
  `SetTheory.PGame.MisereEquivOn.add_right`, `SetTheory.PGame.MisereEquivOn.add`,
  `SetTheory.PGame.MisereLEOn.mk_congr`, `SetTheory.PGame.MisereEquivOn.mk_congr`.

## References

* Richard J. Nowakowski, Ethan J. Saunders, *Mis\`ere Cricket Pitch*, arXiv:2411.17518 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace SetTheory.PGame

universe u

/-! ### 1. Misère outcome classes and partial order -/

/-- The four combinatorial game outcome classes: Left wins unconditionally (`L`), Right wins
unconditionally (`R`), the first player to move wins (`N`), or the second player wins (`P`). -/
inductive MisereOutcome : Type
  | L | R | N | P
  deriving DecidableEq, Repr, Inhabited

namespace MisereOutcome

/-- Role-swapping involution on outcome classes corresponding to negating a game. -/
def swap : MisereOutcome → MisereOutcome
  | .L => .R
  | .R => .L
  | .N => .N
  | .P => .P

/-- Definitional unfolding of `MisereOutcome.swap`. -/
theorem swap_def (o : MisereOutcome) :
    o.swap = match o with | .L => .R | .R => .L | .N => .N | .P => .P := by
  cases o <;> rfl

@[simp] theorem swap_L : MisereOutcome.L.swap = .R := by rfl

@[simp] theorem swap_R : MisereOutcome.R.swap = .L := by rfl

@[simp] theorem swap_N : MisereOutcome.N.swap = .N := by rfl

@[simp] theorem swap_P : MisereOutcome.P.swap = .P := by rfl

/-- `MisereOutcome.swap` is an involution. -/
@[simp] theorem swap_swap (o : MisereOutcome) : o.swap.swap = o := by cases o <;> rfl

/-- `MisereOutcome.swap` is involutive as a function. -/
theorem swap_involutive : Function.Involutive swap := swap_swap

/-- `MisereOutcome.swap` is injective. -/
theorem swap_injective : Function.Injective swap := swap_involutive.injective

@[simp] theorem swap_inj {o₁ o₂ : MisereOutcome} : o₁.swap = o₂.swap ↔ o₁ = o₂ :=
  swap_injective.eq_iff

/-- Predicate holding when Left wins when moving first (`L` or `N`). -/
def leftWinsL : MisereOutcome → Prop
  | .L | .N => True
  | .R | .P => False

/-- Predicate holding when Left wins when Right moves first (`L` or `P`). -/
def leftWinsR : MisereOutcome → Prop
  | .L | .P => True
  | .R | .N => False

/-- Definitional unfolding of `MisereOutcome.leftWinsL`. -/
theorem leftWinsL_def (o : MisereOutcome) :
    o.leftWinsL = match o with | .L | .N => True | .R | .P => False := by
  cases o <;> rfl

/-- Definitional unfolding of `MisereOutcome.leftWinsR`. -/
theorem leftWinsR_def (o : MisereOutcome) :
    o.leftWinsR = match o with | .L | .P => True | .R | .N => False := by
  cases o <;> rfl

@[simp] theorem leftWinsL_L : MisereOutcome.L.leftWinsL := by unfold leftWinsL; trivial

@[simp] theorem not_leftWinsL_R : ¬ MisereOutcome.R.leftWinsL := by unfold leftWinsL; exact id

@[simp] theorem leftWinsL_N : MisereOutcome.N.leftWinsL := by unfold leftWinsL; trivial

@[simp] theorem not_leftWinsL_P : ¬ MisereOutcome.P.leftWinsL := by unfold leftWinsL; exact id

@[simp] theorem leftWinsR_L : MisereOutcome.L.leftWinsR := by unfold leftWinsR; trivial

@[simp] theorem not_leftWinsR_R : ¬ MisereOutcome.R.leftWinsR := by unfold leftWinsR; exact id

@[simp] theorem not_leftWinsR_N : ¬ MisereOutcome.N.leftWinsR := by unfold leftWinsR; exact id

@[simp] theorem leftWinsR_P : MisereOutcome.P.leftWinsR := by unfold leftWinsR; trivial

/-- Decidability of `MisereOutcome.leftWinsL`. -/
instance instDecidablePredLeftWinsL : DecidablePred leftWinsL
  | .L => isTrue leftWinsL_L
  | .N => isTrue leftWinsL_N
  | .R => isFalse not_leftWinsL_R
  | .P => isFalse not_leftWinsL_P

/-- Decidability of `MisereOutcome.leftWinsR`. -/
instance instDecidablePredLeftWinsR : DecidablePred leftWinsR
  | .L => isTrue leftWinsR_L
  | .P => isTrue leftWinsR_P
  | .R => isFalse not_leftWinsR_R
  | .N => isFalse not_leftWinsR_N

/-- `o.leftWinsL` holds if and only if `o` is `.L` or `.N`. -/
theorem leftWinsL_iff {o : MisereOutcome} : o.leftWinsL ↔ o = .L ∨ o = .N := by
  cases o <;> simp

/-- `o.leftWinsR` holds if and only if `o` is `.L` or `.P`. -/
theorem leftWinsR_iff {o : MisereOutcome} : o.leftWinsR ↔ o = .L ∨ o = .P := by
  cases o <;> simp

@[simp] theorem leftWinsL_swap {o : MisereOutcome} : o.swap.leftWinsL ↔ ¬ o.leftWinsR := by
  cases o <;> simp

@[simp] theorem leftWinsR_swap {o : MisereOutcome} : o.swap.leftWinsR ↔ ¬ o.leftWinsL := by
  cases o <;> simp

/-- Extensionality characterization of `MisereOutcome` via `(leftWinsL, leftWinsR)`. -/
theorem ext_iff {o₁ o₂ : MisereOutcome} :
    o₁ = o₂ ↔ (o₁.leftWinsL ↔ o₂.leftWinsL) ∧ (o₁.leftWinsR ↔ o₂.leftWinsR) := by
  cases o₁ <;> cases o₂ <;> simp

/-- Standard CGT outcome partial order on `MisereOutcome`, favoring Left over Right. -/
instance instLE : LE MisereOutcome where
  le o₁ o₂ := (o₁.leftWinsL → o₂.leftWinsL) ∧ (o₁.leftWinsR → o₂.leftWinsR)

/-- Characterization of the CGT outcome order via Left-win implications. -/
theorem le_iff {o₁ o₂ : MisereOutcome} :
    o₁ ≤ o₂ ↔ (o₁.leftWinsL → o₂.leftWinsL) ∧ (o₁.leftWinsR → o₂.leftWinsR) := by rfl

/-- Decidability of `≤` on `MisereOutcome`. -/
instance instDecidableLE : DecidableRel (· ≤ · : MisereOutcome → MisereOutcome → Prop) :=
  fun _ _ ↦ decidable_of_iff _ le_iff.symm

/-- `PartialOrder` instance on `MisereOutcome` with `R < N < L`, `R < P < L`, and `N ‖ P`. -/
instance instPartialOrder : PartialOrder MisereOutcome where
  le_refl _ := le_iff.mpr ⟨id, id⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    le_iff.mpr ⟨fun h ↦ (le_iff.mp h₂₃).1 ((le_iff.mp h₁₂).1 h),
      fun h ↦ (le_iff.mp h₂₃).2 ((le_iff.mp h₁₂).2 h)⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    ext_iff.mpr ⟨⟨(le_iff.mp h₁₂).1, (le_iff.mp h₂₁).1⟩, ⟨(le_iff.mp h₁₂).2, (le_iff.mp h₂₁).2⟩⟩

/-- `BoundedOrder` instance on `MisereOutcome` with `⊤ = L` and `⊥ = R`. -/
instance instBoundedOrder : BoundedOrder MisereOutcome where
  top := .L
  le_top o := by cases o <;> simp [le_iff]
  bot := .R
  bot_le o := by cases o <;> simp [le_iff]

@[simp] theorem top_eq : (⊤ : MisereOutcome) = .L := by rfl

@[simp] theorem bot_eq : (⊥ : MisereOutcome) = .R := by rfl

@[simp] theorem le_L (o : MisereOutcome) : o ≤ .L := by cases o <;> simp [le_iff]

@[simp] theorem R_le (o : MisereOutcome) : .R ≤ o := by cases o <;> simp [le_iff]

@[simp] theorem L_le_iff {o : MisereOutcome} : .L ≤ o ↔ o = .L := by cases o <;> simp [le_iff]

@[simp] theorem le_R_iff {o : MisereOutcome} : o ≤ .R ↔ o = .R := by cases o <;> simp [le_iff]

@[simp] theorem not_N_le_P : ¬ (MisereOutcome.N ≤ .P) := by simp [le_iff]

@[simp] theorem not_P_le_N : ¬ (MisereOutcome.P ≤ .N) := by simp [le_iff]

@[simp] theorem R_lt_N : MisereOutcome.R < .N := by simp [lt_iff_le_not_ge]

@[simp] theorem R_lt_P : MisereOutcome.R < .P := by simp [lt_iff_le_not_ge]

@[simp] theorem R_lt_L : MisereOutcome.R < .L := by simp [lt_iff_le_not_ge]

@[simp] theorem N_lt_L : MisereOutcome.N < .L := by simp [lt_iff_le_not_ge]

@[simp] theorem P_lt_L : MisereOutcome.P < .L := by simp [lt_iff_le_not_ge]

@[simp] theorem not_N_lt_P : ¬ (MisereOutcome.N < .P) := fun h ↦ not_N_le_P h.le

@[simp] theorem not_P_lt_N : ¬ (MisereOutcome.P < .N) := fun h ↦ not_P_le_N h.le

@[simp] theorem swap_le_swap_iff {o₁ o₂ : MisereOutcome} : o₁.swap ≤ o₂.swap ↔ o₂ ≤ o₁ := by
  cases o₁ <;> cases o₂ <;> simp [le_iff]

@[simp] theorem swap_lt_swap_iff {o₁ o₂ : MisereOutcome} : o₁.swap < o₂.swap ↔ o₂ < o₁ := by
  simp only [lt_iff_le_not_ge, swap_le_swap_iff]

end MisereOutcome

/-! ### 2. Recursive misère win predicates and outcome on `PGame.{u}` -/

private noncomputable def misereWinPair (x : PGame.{u}) : Prop × Prop :=
  PGame.rec (motive := fun _ ↦ Prop × Prop)
    (fun xl xr _ _ ihL ihR ↦
      (IsEmpty xl ∨ ∃ i : xl, ¬ (ihL i).2,
       IsEmpty xr ∨ ∃ j : xr, ¬ (ihR j).1)) x

/-- Left has a winning strategy in misère play when moving first from `x`. -/
def MisereWinsLeftFirst (x : PGame.{u}) : Prop := (misereWinPair x).1

/-- Right has a winning strategy in misère play when moving first from `x`. -/
def MisereWinsRightFirst (x : PGame.{u}) : Prop := (misereWinPair x).2

/-- Recursive unfolding equality for `MisereWinsLeftFirst`. -/
theorem misereWinsLeftFirst_def (x : PGame.{u}) :
    x.MisereWinsLeftFirst =
      (IsEmpty x.LeftMoves ∨ ∃ i, ¬ (x.moveLeft i).MisereWinsRightFirst) := by
  cases x; rfl

/-- Recursive unfolding equality for `MisereWinsRightFirst`. -/
theorem misereWinsRightFirst_def (x : PGame.{u}) :
    x.MisereWinsRightFirst =
      (IsEmpty x.RightMoves ∨ ∃ j, ¬ (x.moveRight j).MisereWinsLeftFirst) := by
  cases x; rfl

/-- Left wins moving first under misère play iff Left has no moves or has a move to a position
where Right loses moving first. -/
theorem misereWinsLeftFirst_iff {x : PGame.{u}} :
    x.MisereWinsLeftFirst ↔ IsEmpty x.LeftMoves ∨ ∃ i, ¬ (x.moveLeft i).MisereWinsRightFirst := by
  rw [misereWinsLeftFirst_def]

/-- Right wins moving first under misère play iff Right has no moves or has a move to a position
where Left loses moving first. -/
theorem misereWinsRightFirst_iff {x : PGame.{u}} :
    x.MisereWinsRightFirst ↔
      IsEmpty x.RightMoves ∨ ∃ j, ¬ (x.moveRight j).MisereWinsLeftFirst := by
  rw [misereWinsRightFirst_def]

/-- If Left has no moves from `x`, Left wins moving first in misère play. -/
theorem misereWinsLeftFirst_of_isEmpty (x : PGame.{u}) [h : IsEmpty x.LeftMoves] :
    x.MisereWinsLeftFirst :=
  misereWinsLeftFirst_iff.mpr (Or.inl h)

/-- If Right has no moves from `x`, Right wins moving first in misère play. -/
theorem misereWinsRightFirst_of_isEmpty (x : PGame.{u}) [h : IsEmpty x.RightMoves] :
    x.MisereWinsRightFirst :=
  misereWinsRightFirst_iff.mpr (Or.inl h)

@[simp] theorem misereWinsLeftFirst_mk_iff {xl xr : Type u} {xL : xl → PGame.{u}}
    {xR : xr → PGame.{u}} :
    (mk xl xr xL xR).MisereWinsLeftFirst ↔ IsEmpty xl ∨ ∃ i, ¬ (xL i).MisereWinsRightFirst :=
  misereWinsLeftFirst_iff

@[simp] theorem misereWinsRightFirst_mk_iff {xl xr : Type u} {xL : xl → PGame.{u}}
    {xR : xr → PGame.{u}} :
    (mk xl xr xL xR).MisereWinsRightFirst ↔ IsEmpty xr ∨ ∃ j, ¬ (xR j).MisereWinsLeftFirst :=
  misereWinsRightFirst_iff

private theorem misereWins_neg_aux (x : PGame.{u}) :
    ((-x).MisereWinsLeftFirst ↔ x.MisereWinsRightFirst) ∧
    ((-x).MisereWinsRightFirst ↔ x.MisereWinsLeftFirst) := by
  induction x with
  | mk xl xr xL xR ihL ihR =>
    simp only [neg_mk, misereWinsLeftFirst_mk_iff, misereWinsRightFirst_mk_iff]
    exact ⟨or_congr Iff.rfl (exists_congr fun j ↦ not_congr (ihR j).2),
      or_congr Iff.rfl (exists_congr fun i ↦ not_congr (ihL i).1)⟩

@[simp] theorem misereWinsLeftFirst_neg_iff (x : PGame.{u}) :
    (-x).MisereWinsLeftFirst ↔ x.MisereWinsRightFirst :=
  (misereWins_neg_aux x).1

@[simp] theorem misereWinsRightFirst_neg_iff (x : PGame.{u}) :
    (-x).MisereWinsRightFirst ↔ x.MisereWinsLeftFirst :=
  (misereWins_neg_aux x).2

private theorem Relabelling.misereWins_iff {x y : PGame.{u}} (r : Relabelling x y) :
    (x.MisereWinsLeftFirst ↔ y.MisereWinsLeftFirst) ∧
    (x.MisereWinsRightFirst ↔ y.MisereWinsRightFirst) := by
  induction r with
  | mk L R _ _ ihL ihR =>
    rw [misereWinsLeftFirst_iff, misereWinsLeftFirst_iff,
      misereWinsRightFirst_iff, misereWinsRightFirst_iff]
    exact ⟨or_congr L.isEmpty_congr (L.exists_congr fun i ↦ not_congr (ihL i).2),
      or_congr R.isEmpty_congr (R.symm.exists_congr fun j ↦ (not_congr (ihR j).1).symm).symm⟩

/-- Structural relabellings preserve `MisereWinsLeftFirst`. -/
theorem Relabelling.misereWinsLeftFirst_iff {x y : PGame.{u}} (r : Relabelling x y) :
    x.MisereWinsLeftFirst ↔ y.MisereWinsLeftFirst := r.misereWins_iff.1

/-- Structural relabellings preserve `MisereWinsRightFirst`. -/
theorem Relabelling.misereWinsRightFirst_iff {x y : PGame.{u}} (r : Relabelling x y) :
    x.MisereWinsRightFirst ↔ y.MisereWinsRightFirst := r.misereWins_iff.2

@[simp] theorem misereWinsLeftFirst_zero : (0 : PGame.{u}).MisereWinsLeftFirst :=
  misereWinsLeftFirst_of_isEmpty 0

@[simp] theorem misereWinsRightFirst_zero : (0 : PGame.{u}).MisereWinsRightFirst :=
  misereWinsRightFirst_of_isEmpty 0

@[simp] theorem misereWinsLeftFirst_one : ¬ (1 : PGame.{u}).MisereWinsLeftFirst := by
  rw [misereWinsLeftFirst_iff]
  rintro (h | ⟨i, hi⟩)
  · exact IsEmpty.false (default : (1 : PGame.{u}).LeftMoves)
  · rw [one_moveLeft] at hi; exact hi misereWinsRightFirst_zero

@[simp] theorem misereWinsRightFirst_one : (1 : PGame.{u}).MisereWinsRightFirst :=
  misereWinsRightFirst_of_isEmpty 1

/-- Left wins moving first in `-1` under misère play. -/
theorem misereWinsLeftFirst_neg_one : (-1 : PGame.{u}).MisereWinsLeftFirst := by simp

/-- Right does not win moving first in `-1` under misère play. -/
theorem misereWinsRightFirst_neg_one : ¬ (-1 : PGame.{u}).MisereWinsRightFirst := by simp

@[simp] theorem misereWinsLeftFirst_star : ¬ (star : PGame.{u}).MisereWinsLeftFirst := by
  rw [misereWinsLeftFirst_iff]
  rintro (h | ⟨i, hi⟩)
  · exact IsEmpty.false (default : (star : PGame.{u}).LeftMoves)
  · rw [star_moveLeft] at hi; exact hi misereWinsRightFirst_zero

@[simp] theorem misereWinsRightFirst_star : ¬ (star : PGame.{u}).MisereWinsRightFirst := by
  rw [misereWinsRightFirst_iff]
  rintro (h | ⟨j, hj⟩)
  · exact IsEmpty.false (default : (star : PGame.{u}).RightMoves)
  · rw [star_moveRight] at hj; exact hj misereWinsLeftFirst_zero

/-- The misère outcome class (`L`, `R`, `N`, or `P`) of a pre-game `x : PGame.{u}`. -/
noncomputable def misereOutcome (x : PGame.{u}) : MisereOutcome := by
  classical
  exact if x.MisereWinsLeftFirst then
    if x.MisereWinsRightFirst then .N else .L
  else
    if x.MisereWinsRightFirst then .R else .P

/-- Definitional characterization of `misereOutcome` in terms of first-player win predicates. -/
theorem misereOutcome_def (x : PGame.{u})
    [Decidable x.MisereWinsLeftFirst] [Decidable x.MisereWinsRightFirst] :
    x.misereOutcome =
      if x.MisereWinsLeftFirst then
        if x.MisereWinsRightFirst then .N else .L
      else
        if x.MisereWinsRightFirst then .R else .P := by
  classical
  unfold misereOutcome
  split_ifs <;> simp_all

@[simp] theorem misereOutcome_eq_L_iff {x : PGame.{u}} :
    x.misereOutcome = .L ↔ x.MisereWinsLeftFirst ∧ ¬ x.MisereWinsRightFirst := by
  classical
  rw [misereOutcome_def]
  split_ifs <;> simp_all

@[simp] theorem misereOutcome_eq_R_iff {x : PGame.{u}} :
    x.misereOutcome = .R ↔ ¬ x.MisereWinsLeftFirst ∧ x.MisereWinsRightFirst := by
  classical
  rw [misereOutcome_def]
  split_ifs <;> simp_all

@[simp] theorem misereOutcome_eq_N_iff {x : PGame.{u}} :
    x.misereOutcome = .N ↔ x.MisereWinsLeftFirst ∧ x.MisereWinsRightFirst := by
  classical
  rw [misereOutcome_def]
  split_ifs <;> simp_all

@[simp] theorem misereOutcome_eq_P_iff {x : PGame.{u}} :
    x.misereOutcome = .P ↔ ¬ x.MisereWinsLeftFirst ∧ ¬ x.MisereWinsRightFirst := by
  classical
  rw [misereOutcome_def]
  split_ifs <;> simp_all

@[simp] theorem leftWinsL_misereOutcome (x : PGame.{u}) :
    x.misereOutcome.leftWinsL ↔ x.MisereWinsLeftFirst := by
  classical
  rw [misereOutcome_def]
  split_ifs <;> simp_all

@[simp] theorem leftWinsR_misereOutcome (x : PGame.{u}) :
    x.misereOutcome.leftWinsR ↔ ¬ x.MisereWinsRightFirst := by
  classical
  rw [misereOutcome_def]
  split_ifs <;> simp_all

/-- Equality of misère outcomes in terms of `MisereWinsLeftFirst` and `MisereWinsRightFirst`. -/
theorem misereOutcome_eq_iff {x y : PGame.{u}} :
    x.misereOutcome = y.misereOutcome ↔
      (x.MisereWinsLeftFirst ↔ y.MisereWinsLeftFirst) ∧
      (x.MisereWinsRightFirst ↔ y.MisereWinsRightFirst) := by
  rw [MisereOutcome.ext_iff, leftWinsL_misereOutcome, leftWinsL_misereOutcome,
    leftWinsR_misereOutcome, leftWinsR_misereOutcome, not_iff_not]

/-- Order characterization of misère outcomes via first-player winning conditions. -/
theorem misereOutcome_le_iff {x y : PGame.{u}} :
    x.misereOutcome ≤ y.misereOutcome ↔
      (x.MisereWinsLeftFirst → y.MisereWinsLeftFirst) ∧
      (y.MisereWinsRightFirst → x.MisereWinsRightFirst) := by
  rw [MisereOutcome.le_iff, leftWinsL_misereOutcome, leftWinsL_misereOutcome,
    leftWinsR_misereOutcome, leftWinsR_misereOutcome, not_imp_not]

@[simp] theorem misereOutcome_neg (x : PGame.{u}) :
    (-x).misereOutcome = x.misereOutcome.swap := by
  rw [MisereOutcome.ext_iff]; simp

/-- Structural relabellings preserve `misereOutcome`. -/
theorem Relabelling.misereOutcome_eq {x y : PGame.{u}} (r : Relabelling x y) :
    x.misereOutcome = y.misereOutcome :=
  misereOutcome_eq_iff.mpr ⟨r.misereWinsLeftFirst_iff, r.misereWinsRightFirst_iff⟩

@[simp] theorem misereOutcome_zero : (0 : PGame.{u}).misereOutcome = .N := by simp

@[simp] theorem misereOutcome_one : (1 : PGame.{u}).misereOutcome = .R := by simp

/-- The unit negative pre-game `-1` has misère outcome `L`. -/
theorem misereOutcome_neg_one : (-1 : PGame.{u}).misereOutcome = .L := by simp

@[simp] theorem misereOutcome_star : (star : PGame.{u}).misereOutcome = .P := by simp

/-! ### 3. Misère universes and universe congruence -/

/-- A *misère universe* `U : Set PGame.{u}` is a set of pre-games closed under Left and Right
options, negation, disjunctive sum, and forming pre-games with nonempty option sets in `U`
(for arbitrary nonempty index types `xl xr : Type u`, without a finiteness restriction). -/
structure IsMisereUniverse (U : Set PGame.{u}) : Prop where
  /-- Closure under taking Left options. -/
  mem_moveLeft : ∀ ⦃x : PGame.{u}⦄, x ∈ U → ∀ i : x.LeftMoves, x.moveLeft i ∈ U
  /-- Closure under taking Right options. -/
  mem_moveRight : ∀ ⦃x : PGame.{u}⦄, x ∈ U → ∀ j : x.RightMoves, x.moveRight j ∈ U
  /-- Closure under role-swapping negation. -/
  neg_mem : ∀ ⦃x : PGame.{u}⦄, x ∈ U → -x ∈ U
  /-- Closure under disjunctive sum. -/
  add_mem : ∀ ⦃x y : PGame.{u}⦄, x ∈ U → y ∈ U → x + y ∈ U
  /-- Closure under constructing pre-games from arbitrary nonempty families of options in `U`. -/
  mk_mem : ∀ {xl xr : Type u} [Nonempty xl] [Nonempty xr]
    {xL : xl → PGame.{u}} {xR : xr → PGame.{u}},
    (∀ i, xL i ∈ U) → (∀ j, xR j ∈ U) → mk xl xr xL xR ∈ U

/-- The full universe `Set.univ` of pre-games is a misère universe. -/
theorem isMisereUniverse_univ : IsMisereUniverse (Set.univ : Set PGame.{u}) where
  mem_moveLeft _ _ _ := Set.mem_univ _
  mem_moveRight _ _ _ := Set.mem_univ _
  neg_mem _ _ := Set.mem_univ _
  add_mem _ _ _ _ := Set.mem_univ _
  mk_mem _ _ := Set.mem_univ _

/-- Every nonempty set of pre-games closed under Left and Right options contains a pre-game
structurally relabelled to `0`. -/
theorem exists_relabelling_zero_of_option_closed {U : Set PGame.{u}}
    (hL_mem : ∀ ⦃x : PGame.{u}⦄, x ∈ U → ∀ i : x.LeftMoves, x.moveLeft i ∈ U)
    (hR_mem : ∀ ⦃x : PGame.{u}⦄, x ∈ U → ∀ j : x.RightMoves, x.moveRight j ∈ U)
    (hne : U.Nonempty) : ∃ z ∈ U, Nonempty (Relabelling z 0) := by
  obtain ⟨x, hx⟩ := hne
  refine Subsequent.induction x (fun y ih hy ↦ ?_) hx
  by_cases hL : Nonempty y.LeftMoves
  · obtain ⟨i⟩ := hL
    exact ih (y.moveLeft i) (Subsequent.moveLeft y i) (hL_mem hy i)
  · by_cases hR : Nonempty y.RightMoves
    · obtain ⟨j⟩ := hR
      exact ih (y.moveRight j) (Subsequent.moveRight y j) (hR_mem hy j)
    · have : IsEmpty y.LeftMoves := not_nonempty_iff.mp hL
      have : IsEmpty y.RightMoves := not_nonempty_iff.mp hR
      exact ⟨y, hy, ⟨Relabelling.mk (Equiv.equivOfIsEmpty _ _) (Equiv.equivOfIsEmpty _ _)
        isEmptyElim isEmptyElim⟩⟩

namespace IsMisereUniverse

/-- A misère universe is closed under immediate options `IsOption`. -/
theorem mem_of_isOption {U : Set PGame.{u}} (hU : IsMisereUniverse U)
    {x y : PGame.{u}} (hxy : IsOption x y) (hy : y ∈ U) : x ∈ U := by
  rcases isOption_iff.mp hxy with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact hU.mem_moveLeft hy i
  · exact hU.mem_moveRight hy j

/-- A misère universe is closed under subsequent positions `Subsequent`. -/
theorem mem_of_subsequent {U : Set PGame.{u}} (hU : IsMisereUniverse U)
    {x y : PGame.{u}} (hxy : Subsequent x y) (hy : y ∈ U) : x ∈ U := by
  rw [subsequent_def] at hxy
  induction hxy with
  | single h => exact hU.mem_of_isOption h hy
  | tail _ h ih => exact ih (hU.mem_of_isOption h hy)

/-- Every nonempty misère universe contains a pre-game structurally relabelled to `0`. -/
theorem exists_relabelling_zero {U : Set PGame.{u}} (hU : IsMisereUniverse U)
    (hne : U.Nonempty) : ∃ z ∈ U, Nonempty (Relabelling z 0) :=
  exists_relabelling_zero_of_option_closed hU.mem_moveLeft hU.mem_moveRight hne

end IsMisereUniverse

/-- Misère preorder relative to a testing set `U : Set PGame.{u}`: `x ≤_U y` holds when adding
any `z ∈ U` yields `(x + z).misereOutcome ≤ (y + z).misereOutcome`. -/
def MisereLEOn (U : Set PGame.{u}) (x y : PGame.{u}) : Prop :=
  ∀ z ∈ U, (x + z).misereOutcome ≤ (y + z).misereOutcome

/-- Definitional unfolding of `MisereLEOn`. -/
theorem misereLEOn_def (U : Set PGame.{u}) (x y : PGame.{u}) :
    MisereLEOn U x y = ∀ z ∈ U, (x + z).misereOutcome ≤ (y + z).misereOutcome := by rfl

/-- Characterization of `MisereLEOn U x y`. -/
theorem misereLEOn_iff {U : Set PGame.{u}} {x y : PGame.{u}} :
    MisereLEOn U x y ↔ ∀ z ∈ U, (x + z).misereOutcome ≤ (y + z).misereOutcome := by rfl

/-- Misère equivalence relative to a testing set `U : Set PGame.{u}`: `x ≡_U y` holds when
adding any `z ∈ U` yields identical misère outcomes. -/
def MisereEquivOn (U : Set PGame.{u}) (x y : PGame.{u}) : Prop :=
  ∀ z ∈ U, (x + z).misereOutcome = (y + z).misereOutcome

/-- Definitional unfolding of `MisereEquivOn`. -/
theorem misereEquivOn_def (U : Set PGame.{u}) (x y : PGame.{u}) :
    MisereEquivOn U x y = ∀ z ∈ U, (x + z).misereOutcome = (y + z).misereOutcome := by rfl

/-- Characterization of `MisereEquivOn U x y`. -/
theorem misereEquivOn_iff {U : Set PGame.{u}} {x y : PGame.{u}} :
    MisereEquivOn U x y ↔ ∀ z ∈ U, (x + z).misereOutcome = (y + z).misereOutcome := by rfl

/-- `MisereLEOn U` is reflexive. -/
@[refl] theorem MisereLEOn.refl (U : Set PGame.{u}) (x : PGame.{u}) : MisereLEOn U x x :=
  fun _ _ ↦ le_rfl

/-- `MisereLEOn U` is transitive. -/
@[trans] theorem MisereLEOn.trans {U : Set PGame.{u}} {x y z : PGame.{u}}
    (hxy : MisereLEOn U x y) (hyz : MisereLEOn U y z) : MisereLEOn U x z :=
  fun w hw ↦ (hxy w hw).trans (hyz w hw)

/-- Restricting a `MisereLEOn` inequality along a subset `U ⊆ V`. -/
theorem MisereLEOn.mono {U V : Set PGame.{u}} (hUV : U ⊆ V) {x y : PGame.{u}}
    (h : MisereLEOn V x y) : MisereLEOn U x y := fun z hz ↦ h z (hUV hz)

/-- Antisymmetry of `MisereLEOn U` yields `MisereEquivOn U`. -/
theorem MisereLEOn.antisymm_iff {U : Set PGame.{u}} {x y : PGame.{u}} :
    MisereLEOn U x y ∧ MisereLEOn U y x ↔ MisereEquivOn U x y :=
  ⟨fun ⟨hxy, hyx⟩ z hz ↦ le_antisymm (hxy z hz) (hyx z hz),
    fun h ↦ ⟨fun z hz ↦ (h z hz).le, fun z hz ↦ (h z hz).ge⟩⟩

/-- `MisereEquivOn U x y` holds iff both `MisereLEOn U x y` and `MisereLEOn U y x` hold. -/
theorem misereEquivOn_iff_le_and_ge {U : Set PGame.{u}} {x y : PGame.{u}} :
    MisereEquivOn U x y ↔ MisereLEOn U x y ∧ MisereLEOn U y x :=
  MisereLEOn.antisymm_iff.symm

/-- First `MisereLEOn` projection of `MisereEquivOn`. -/
theorem MisereEquivOn.le {U : Set PGame.{u}} {x y : PGame.{u}} (h : MisereEquivOn U x y) :
    MisereLEOn U x y := (misereEquivOn_iff_le_and_ge.mp h).1

/-- Second `MisereLEOn` projection of `MisereEquivOn`. -/
theorem MisereEquivOn.ge {U : Set PGame.{u}} {x y : PGame.{u}} (h : MisereEquivOn U x y) :
    MisereLEOn U y x := (misereEquivOn_iff_le_and_ge.mp h).2

/-- `MisereEquivOn U` is reflexive. -/
@[refl] theorem MisereEquivOn.refl (U : Set PGame.{u}) (x : PGame.{u}) : MisereEquivOn U x x :=
  fun _ _ ↦ rfl

/-- `MisereEquivOn U` is symmetric. -/
@[symm] theorem MisereEquivOn.symm {U : Set PGame.{u}} {x y : PGame.{u}}
    (h : MisereEquivOn U x y) : MisereEquivOn U y x := fun z hz ↦ (h z hz).symm

/-- `MisereEquivOn U` is transitive. -/
@[trans] theorem MisereEquivOn.trans {U : Set PGame.{u}} {x y z : PGame.{u}}
    (hxy : MisereEquivOn U x y) (hyz : MisereEquivOn U y z) : MisereEquivOn U x z :=
  fun w hw ↦ (hxy w hw).trans (hyz w hw)

/-- Restricting `MisereEquivOn` along a subset `U ⊆ V`. -/
theorem MisereEquivOn.mono {U V : Set PGame.{u}} (hUV : U ⊆ V) {x y : PGame.{u}}
    (h : MisereEquivOn V x y) : MisereEquivOn U x y := fun z hz ↦ h z (hUV hz)

/-- If `0 ∈ U`, `MisereLEOn U x y` implies `x.misereOutcome ≤ y.misereOutcome`. -/
theorem MisereLEOn.misereOutcome_le {U : Set PGame.{u}} {x y : PGame.{u}}
    (h : MisereLEOn U x y) (h0 : 0 ∈ U) : x.misereOutcome ≤ y.misereOutcome := by
  have hle := h 0 h0
  rwa [(Relabelling.addZero x).misereOutcome_eq, (Relabelling.addZero y).misereOutcome_eq] at hle

/-- In any nonempty option-closed set `U`, `MisereLEOn U x y` implies
`x.misereOutcome ≤ y.misereOutcome`. -/
theorem MisereLEOn.misereOutcome_le_of_option_closed {U : Set PGame.{u}}
    (hL_mem : ∀ ⦃w : PGame.{u}⦄, w ∈ U → ∀ i : w.LeftMoves, w.moveLeft i ∈ U)
    (hR_mem : ∀ ⦃w : PGame.{u}⦄, w ∈ U → ∀ j : w.RightMoves, w.moveRight j ∈ U)
    (hne : U.Nonempty) {x y : PGame.{u}} (h : MisereLEOn U x y) :
    x.misereOutcome ≤ y.misereOutcome := by
  obtain ⟨z, hz, ⟨rz⟩⟩ := exists_relabelling_zero_of_option_closed hL_mem hR_mem hne
  have hle := h z hz
  have rx : Relabelling (x + z) x :=
    ((Relabelling.refl x).addCongr rz).trans (Relabelling.addZero x)
  have ry : Relabelling (y + z) y :=
    ((Relabelling.refl y).addCongr rz).trans (Relabelling.addZero y)
  rwa [rx.misereOutcome_eq, ry.misereOutcome_eq] at hle

/-- In any nonempty misère universe `U`, `MisereLEOn U x y` implies
`x.misereOutcome ≤ y.misereOutcome`. -/
theorem MisereLEOn.misereOutcome_le_of_isMisereUniverse {U : Set PGame.{u}}
    (hU : IsMisereUniverse U) (hne : U.Nonempty) {x y : PGame.{u}} (h : MisereLEOn U x y) :
    x.misereOutcome ≤ y.misereOutcome :=
  h.misereOutcome_le_of_option_closed hU.mem_moveLeft hU.mem_moveRight hne

/-- If `0 ∈ U`, `MisereEquivOn U x y` implies `x.misereOutcome = y.misereOutcome`. -/
theorem MisereEquivOn.misereOutcome_eq {U : Set PGame.{u}} {x y : PGame.{u}}
    (h : MisereEquivOn U x y) (h0 : 0 ∈ U) : x.misereOutcome = y.misereOutcome :=
  le_antisymm (h.le.misereOutcome_le h0) (h.ge.misereOutcome_le h0)

/-- In any nonempty option-closed set `U`, `MisereEquivOn U x y` implies
`x.misereOutcome = y.misereOutcome`. -/
theorem MisereEquivOn.misereOutcome_eq_of_option_closed {U : Set PGame.{u}}
    (hL_mem : ∀ ⦃w : PGame.{u}⦄, w ∈ U → ∀ i : w.LeftMoves, w.moveLeft i ∈ U)
    (hR_mem : ∀ ⦃w : PGame.{u}⦄, w ∈ U → ∀ j : w.RightMoves, w.moveRight j ∈ U)
    (hne : U.Nonempty) {x y : PGame.{u}} (h : MisereEquivOn U x y) :
    x.misereOutcome = y.misereOutcome :=
  le_antisymm (h.le.misereOutcome_le_of_option_closed hL_mem hR_mem hne)
    (h.ge.misereOutcome_le_of_option_closed hL_mem hR_mem hne)

/-- In any nonempty misère universe `U`, `MisereEquivOn U x y` implies
`x.misereOutcome = y.misereOutcome`. -/
theorem MisereEquivOn.misereOutcome_eq_of_isMisereUniverse {U : Set PGame.{u}}
    (hU : IsMisereUniverse U) (hne : U.Nonempty) {x y : PGame.{u}} (h : MisereEquivOn U x y) :
    x.misereOutcome = y.misereOutcome :=
  h.misereOutcome_eq_of_option_closed hU.mem_moveLeft hU.mem_moveRight hne

/-- Structural relabelling implies `MisereLEOn` on every testing set `U`. -/
theorem Relabelling.misereLEOn {U : Set PGame.{u}} {x y : PGame.{u}} (r : Relabelling x y) :
    MisereLEOn U x y := fun z _ ↦ ((r.addCongr (Relabelling.refl z)).misereOutcome_eq).le

/-- Structural relabelling implies `MisereEquivOn` on every testing set `U`. -/
theorem Relabelling.misereEquivOn {U : Set PGame.{u}} {x y : PGame.{u}} (r : Relabelling x y) :
    MisereEquivOn U x y := fun z _ ↦ (r.addCongr (Relabelling.refl z)).misereOutcome_eq

/-- Negation reverses `MisereLEOn` when `U` is closed under negation. -/
theorem MisereLEOn.neg_le_neg_iff {U : Set PGame.{u}}
    (hneg : ∀ ⦃z : PGame.{u}⦄, z ∈ U → -z ∈ U) {x y : PGame.{u}} :
    MisereLEOn U (-y) (-x) ↔ MisereLEOn U x y := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hle := h (-z) (hneg hz)
    have hx : -(-x + -z) = x + z := by rw [neg_add, neg_neg, neg_neg]
    have hy : -(-y + -z) = y + z := by rw [neg_add, neg_neg, neg_neg]
    rw [← hx, ← hy, misereOutcome_neg, misereOutcome_neg, MisereOutcome.swap_le_swap_iff]
    exact hle
  · have hle := h (-z) (hneg hz)
    have hx : -(x + -z) = -x + z := by rw [neg_add, neg_neg]
    have hy : -(y + -z) = -y + z := by rw [neg_add, neg_neg]
    rw [← hx, ← hy, misereOutcome_neg, misereOutcome_neg, MisereOutcome.swap_le_swap_iff]
    exact hle

/-- Negation reversal for `MisereLEOn`. -/
theorem MisereLEOn.neg {U : Set PGame.{u}} (hneg : ∀ ⦃z : PGame.{u}⦄, z ∈ U → -z ∈ U)
    {x y : PGame.{u}} (h : MisereLEOn U x y) : MisereLEOn U (-y) (-x) :=
  (MisereLEOn.neg_le_neg_iff hneg).mpr h

/-- Negation preserves `MisereEquivOn` when `U` is closed under negation. -/
theorem MisereEquivOn.neg {U : Set PGame.{u}} (hneg : ∀ ⦃z : PGame.{u}⦄, z ∈ U → -z ∈ U)
    {x y : PGame.{u}} (h : MisereEquivOn U x y) : MisereEquivOn U (-x) (-y) :=
  misereEquivOn_iff_le_and_ge.mpr ⟨h.ge.neg hneg, h.le.neg hneg⟩

/-- Negation characterization for `MisereEquivOn` when `U` is closed under negation. -/
theorem MisereEquivOn.neg_iff {U : Set PGame.{u}} (hneg : ∀ ⦃z : PGame.{u}⦄, z ∈ U → -z ∈ U)
    {x y : PGame.{u}} : MisereEquivOn U (-x) (-y) ↔ MisereEquivOn U x y := by
  rw [misereEquivOn_iff_le_and_ge, misereEquivOn_iff_le_and_ge,
    MisereLEOn.neg_le_neg_iff hneg, MisereLEOn.neg_le_neg_iff hneg, and_comm]

/-- Right addition congruence for `MisereLEOn` when `U` is closed under addition. -/
theorem MisereLEOn.add_le_add_right {U : Set PGame.{u}}
    (hadd : ∀ ⦃a b : PGame.{u}⦄, a ∈ U → b ∈ U → a + b ∈ U)
    {x y w : PGame.{u}} (hxy : MisereLEOn U x y) (hw : w ∈ U) :
    MisereLEOn U (x + w) (y + w) := fun z hz ↦ by
  rw [(Relabelling.addAssoc x w z).misereOutcome_eq,
    (Relabelling.addAssoc y w z).misereOutcome_eq]
  exact hxy (w + z) (hadd hw hz)

/-- Left addition congruence for `MisereLEOn` when `U` is closed under addition. -/
theorem MisereLEOn.add_le_add_left {U : Set PGame.{u}}
    (hadd : ∀ ⦃a b : PGame.{u}⦄, a ∈ U → b ∈ U → a + b ∈ U)
    {x y w : PGame.{u}} (hxy : MisereLEOn U x y) (hw : w ∈ U) :
    MisereLEOn U (w + x) (w + y) :=
  (Relabelling.addComm w x).misereLEOn.trans
    ((hxy.add_le_add_right hadd hw).trans (Relabelling.addComm y w).misereLEOn)

/-- Combined addition monotonicity for `MisereLEOn`. -/
theorem MisereLEOn.add_le_add {U : Set PGame.{u}}
    (hadd : ∀ ⦃a b : PGame.{u}⦄, a ∈ U → b ∈ U → a + b ∈ U)
    {x₁ x₂ y₁ y₂ : PGame.{u}} (hx : MisereLEOn U x₁ x₂) (hy : MisereLEOn U y₁ y₂)
    (hy₁ : y₁ ∈ U) (hx₂ : x₂ ∈ U) : MisereLEOn U (x₁ + y₁) (x₂ + y₂) :=
  (hx.add_le_add_right hadd hy₁).trans (hy.add_le_add_left hadd hx₂)

/-- Right addition congruence for `MisereEquivOn` when `U` is closed under addition. -/
theorem MisereEquivOn.add_right {U : Set PGame.{u}}
    (hadd : ∀ ⦃a b : PGame.{u}⦄, a ∈ U → b ∈ U → a + b ∈ U)
    {x₁ x₂ w : PGame.{u}} (hx : MisereEquivOn U x₁ x₂) (hw : w ∈ U) :
    MisereEquivOn U (x₁ + w) (x₂ + w) :=
  misereEquivOn_iff_le_and_ge.mpr
    ⟨hx.le.add_le_add_right hadd hw, hx.ge.add_le_add_right hadd hw⟩

/-- Left addition congruence for `MisereEquivOn` when `U` is closed under addition. -/
theorem MisereEquivOn.add_left {U : Set PGame.{u}}
    (hadd : ∀ ⦃a b : PGame.{u}⦄, a ∈ U → b ∈ U → a + b ∈ U)
    {y₁ y₂ w : PGame.{u}} (hy : MisereEquivOn U y₁ y₂) (hw : w ∈ U) :
    MisereEquivOn U (w + y₁) (w + y₂) :=
  misereEquivOn_iff_le_and_ge.mpr
    ⟨hy.le.add_le_add_left hadd hw, hy.ge.add_le_add_left hadd hw⟩

/-- Combined addition congruence for `MisereEquivOn`. -/
theorem MisereEquivOn.add {U : Set PGame.{u}}
    (hadd : ∀ ⦃a b : PGame.{u}⦄, a ∈ U → b ∈ U → a + b ∈ U)
    {x₁ x₂ y₁ y₂ : PGame.{u}} (hx : MisereEquivOn U x₁ x₂) (hy : MisereEquivOn U y₁ y₂)
    (hy₁ : y₁ ∈ U) (hx₂ : x₂ ∈ U) : MisereEquivOn U (x₁ + y₁) (x₂ + y₂) :=
  (hx.add_right hadd hy₁).trans (hy.add_left hadd hx₂)

/-- **Option-replacement monotonicity (`MisereLEOn.mk_congr`)**: if `U` is closed under Left and
Right options and corresponding Left and Right options are ordered under `MisereLEOn U`, then the
constructed pre-games satisfy `MisereLEOn U`. -/
theorem MisereLEOn.mk_congr {U : Set PGame.{u}}
    (hL_mem : ∀ ⦃w : PGame.{u}⦄, w ∈ U → ∀ i : w.LeftMoves, w.moveLeft i ∈ U)
    (hR_mem : ∀ ⦃w : PGame.{u}⦄, w ∈ U → ∀ j : w.RightMoves, w.moveRight j ∈ U)
    {xl xr yl yr : Type u} (eL : xl ≃ yl) (eR : xr ≃ yr)
    {xL : xl → PGame.{u}} {xR : xr → PGame.{u}}
    {yL : yl → PGame.{u}} {yR : yr → PGame.{u}}
    (hxL : ∀ i, MisereLEOn U (xL i) (yL (eL i)))
    (hxR : ∀ j, MisereLEOn U (xR j) (yR (eR j))) :
    MisereLEOn U (mk xl xr xL xR) (mk yl yr yL yR) := by
  intro z hz
  induction z with
  | mk zl zr zL zR ihL ihR =>
    rw [misereOutcome_le_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [add_mk, misereWinsLeftFirst_mk_iff] at h ⊢
      rcases h with hem | ⟨i | k, hk⟩
      · exact Or.inl (eL.sumCongr (_root_.Equiv.refl zl)).symm.isEmpty
      · refine Or.inr ⟨Sum.inl (eL i), ?_⟩
        have hle := misereOutcome_le_iff.mp (hxL i (mk zl zr zL zR) hz)
        exact fun h' ↦ hk (hle.2 h')
      · refine Or.inr ⟨Sum.inr k, ?_⟩
        have hle := misereOutcome_le_iff.mp (ihL k (hL_mem hz k))
        exact fun h' ↦ hk (hle.2 h')
    · rw [add_mk, misereWinsRightFirst_mk_iff] at h ⊢
      rcases h with hem | ⟨j' | k, hk⟩
      · exact Or.inl (eR.symm.sumCongr (_root_.Equiv.refl zr)).symm.isEmpty
      · refine Or.inr ⟨Sum.inl (eR.symm j'), ?_⟩
        have hle := misereOutcome_le_iff.mp (hxR (eR.symm j') (mk zl zr zL zR) hz)
        rw [eR.apply_symm_apply] at hle
        exact fun h' ↦ hk (hle.1 h')
      · refine Or.inr ⟨Sum.inr k, ?_⟩
        have hle := misereOutcome_le_iff.mp (ihR k (hR_mem hz k))
        exact fun h' ↦ hk (hle.1 h')

/-- **Option-replacement congruence (`MisereEquivOn.mk_congr`)**: if `U` is closed under Left
and Right options and corresponding Left and Right options are equivalent under `MisereEquivOn U`,
then the constructed pre-games are equivalent under `MisereEquivOn U`. -/
theorem MisereEquivOn.mk_congr {U : Set PGame.{u}}
    (hL_mem : ∀ ⦃w : PGame.{u}⦄, w ∈ U → ∀ i : w.LeftMoves, w.moveLeft i ∈ U)
    (hR_mem : ∀ ⦃w : PGame.{u}⦄, w ∈ U → ∀ j : w.RightMoves, w.moveRight j ∈ U)
    {xl xr yl yr : Type u} (eL : xl ≃ yl) (eR : xr ≃ yr)
    {xL : xl → PGame.{u}} {xR : xr → PGame.{u}}
    {yL : yl → PGame.{u}} {yR : yr → PGame.{u}}
    (hxL : ∀ i, MisereEquivOn U (xL i) (yL (eL i)))
    (hxR : ∀ j, MisereEquivOn U (xR j) (yR (eR j))) :
    MisereEquivOn U (mk xl xr xL xR) (mk yl yr yL yR) := by
  rw [misereEquivOn_iff_le_and_ge]
  refine ⟨MisereLEOn.mk_congr hL_mem hR_mem eL eR (fun i ↦ (hxL i).le) (fun j ↦ (hxR j).le),
    MisereLEOn.mk_congr hL_mem hR_mem eL.symm eR.symm (fun i' ↦ ?_) (fun j' ↦ ?_)⟩
  · simpa using (hxL (eL.symm i')).ge
  · simpa using (hxR (eR.symm j')).ge

/-! ### 4. Concrete non-vacuity and separation witnesses -/

/-- All four misère outcome classes are inhabited by `0`, `1`, `-1`, and `star`. -/
theorem exists_misereOutcome_eq (o : MisereOutcome) : ∃ x : PGame.{u}, x.misereOutcome = o := by
  cases o with
  | L => exact ⟨-1, misereOutcome_neg_one⟩
  | R => exact ⟨1, misereOutcome_one⟩
  | N => exact ⟨0, misereOutcome_zero⟩
  | P => exact ⟨star, misereOutcome_star⟩

/-- Concrete witness that `{star}` is not a misère universe (failing option closure). -/
theorem not_isMisereUniverse_singleton_star :
    ¬ IsMisereUniverse ({(star : PGame.{u})} : Set PGame.{u}) := by
  intro hU
  have hmem : (0 : PGame.{u}) ∈ ({(star : PGame.{u})} : Set PGame.{u}) := by
    simpa using hU.mem_moveLeft (Set.mem_singleton (star : PGame.{u})) default
  rw [Set.mem_singleton_iff] at hmem
  exact IsEmpty.false
    (cast (congrArg LeftMoves hmem).symm (default : (star : PGame.{u}).LeftMoves))

/-- In misère play, `star + star` has outcome `N` (same as `0`). -/
theorem misereOutcome_star_add_star : (star + star : PGame.{u}).misereOutcome = .N := by
  have hL : (star + star : PGame.{u}).MisereWinsLeftFirst := by
    rw [misereWinsLeftFirst_iff]; right; rw [exists_leftMoves_add]
    refine Or.inl ⟨default, ?_⟩
    rw [add_moveLeft_inl, star_moveLeft, (Relabelling.zeroAdd star).misereWinsRightFirst_iff]
    exact misereWinsRightFirst_star
  have hR : (star + star : PGame.{u}).MisereWinsRightFirst := by
    have hneg : -(star + star : PGame.{u}) = star + star := by rw [neg_add, neg_star]
    rw [← misereWinsLeftFirst_neg_iff, hneg]; exact hL
  exact misereOutcome_eq_N_iff.mpr ⟨hL, hR⟩

/-- In misère play, `star + 1` has outcome `N`. -/
theorem misereOutcome_star_add_one : (star + 1 : PGame.{u}).misereOutcome = .N := by
  have hL : (star + 1 : PGame.{u}).MisereWinsLeftFirst := by
    rw [misereWinsLeftFirst_iff]; right; rw [exists_leftMoves_add]
    refine Or.inr ⟨default, ?_⟩
    rw [add_moveLeft_inr, one_moveLeft, (Relabelling.addZero star).misereWinsRightFirst_iff]
    exact misereWinsRightFirst_star
  have hR : (star + 1 : PGame.{u}).MisereWinsRightFirst := by
    rw [misereWinsRightFirst_iff]; right; rw [exists_rightMoves_add]
    refine Or.inl ⟨default, ?_⟩
    rw [add_moveRight_inl, star_moveRight,
      (Relabelling.zeroAdd (1 : PGame.{u})).misereWinsLeftFirst_iff]
    exact misereWinsLeftFirst_one
  exact misereOutcome_eq_N_iff.mpr ⟨hL, hR⟩

/-- In misère play, `(star + star) + 1` has outcome `P`, whereas `0 + 1` has outcome `R`. -/
theorem misereOutcome_star_add_star_add_one :
    (star + star + 1 : PGame.{u}).misereOutcome = .P := by
  have hssR := (misereOutcome_eq_N_iff.mp misereOutcome_star_add_star.{u}).2
  have hs1L := (misereOutcome_eq_N_iff.mp misereOutcome_star_add_one.{u}).1
  have hs1R := (misereOutcome_eq_N_iff.mp misereOutcome_star_add_one.{u}).2
  have hL : ¬ (star + star + 1 : PGame.{u}).MisereWinsLeftFirst := by
    rw [misereWinsLeftFirst_iff]
    rintro (hem | hex)
    · exact IsEmpty.false (toLeftMovesAdd.symm (Sum.inr (default : (1 : PGame.{u}).LeftMoves)) :
        (star + star + 1 : PGame.{u}).LeftMoves)
    · rw [exists_leftMoves_add] at hex
      rcases hex with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [add_moveLeft_inl] at hi
        have hex' : ∃ k, ¬ ((star + star : PGame.{u}).moveLeft k + 1).MisereWinsRightFirst :=
          ⟨i, hi⟩
        rw [exists_leftMoves_add] at hex'
        rcases hex' with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [add_moveLeft_inl, star_moveLeft,
            ((Relabelling.zeroAdd star).addCongr (Relabelling.refl 1)).misereWinsRightFirst_iff]
            at hk
          exact hk hs1R
        · rw [add_moveLeft_inr, star_moveLeft,
            ((Relabelling.addZero star).addCongr (Relabelling.refl 1)).misereWinsRightFirst_iff]
            at hk
          exact hk hs1R
      · rw [add_moveLeft_inr, one_moveLeft,
          (Relabelling.addZero (star + star)).misereWinsRightFirst_iff] at hi
        exact hi hssR
  have hR : ¬ (star + star + 1 : PGame.{u}).MisereWinsRightFirst := by
    rw [misereWinsRightFirst_iff]
    rintro (hem | hex)
    · exact IsEmpty.false (toRightMovesAdd.symm (Sum.inl (toRightMovesAdd.symm
        (Sum.inl (default : (star : PGame.{u}).RightMoves)))) :
          (star + star + 1 : PGame.{u}).RightMoves)
    · rw [exists_rightMoves_add] at hex
      rcases hex with ⟨j, hj⟩ | ⟨j, _⟩
      · rw [add_moveRight_inl] at hj
        have hex' : ∃ k, ¬ ((star + star : PGame.{u}).moveRight k + 1).MisereWinsLeftFirst :=
          ⟨j, hj⟩
        rw [exists_rightMoves_add] at hex'
        rcases hex' with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [add_moveRight_inl, star_moveRight,
            ((Relabelling.zeroAdd star).addCongr (Relabelling.refl 1)).misereWinsLeftFirst_iff]
            at hk
          exact hk hs1L
        · rw [add_moveRight_inr, star_moveRight,
            ((Relabelling.addZero star).addCongr (Relabelling.refl 1)).misereWinsLeftFirst_iff]
            at hk
          exact hk hs1L
      · exact IsEmpty.false j
  exact misereOutcome_eq_P_iff.mpr ⟨hL, hR⟩

/-- Separation witness: `star + star` is Conway-equivalent to `0` and has outcome `N`, yet fails
`MisereLEOn Set.univ (star + star) 0` (tested at `z = 1`). -/
theorem not_misereLEOn_univ_star_add_star_zero :
    ¬ MisereLEOn (Set.univ : Set PGame.{u}) (star + star) 0 := by
  intro h
  have hle := h 1 (Set.mem_univ 1)
  rw [misereOutcome_star_add_star_add_one, (Relabelling.zeroAdd (1 : PGame.{u})).misereOutcome_eq,
    misereOutcome_one] at hle
  simp at hle

/-- Separation witness: `star + star` is not misère-equivalent to `0` over `Set.univ`. -/
theorem not_misereEquivOn_univ_star_add_star_zero :
    ¬ MisereEquivOn (Set.univ : Set PGame.{u}) (star + star) 0 :=
  fun h ↦ not_misereLEOn_univ_star_add_star_zero h.le

end SetTheory.PGame
