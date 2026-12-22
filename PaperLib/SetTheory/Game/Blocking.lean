/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Game.Misere
public import PaperLib.SetTheory.Game.Short

/-!
# Hereditarily Blocking Pre-Games and the Blocking Misère Universe

This module develops *hereditarily blocking* combinatorial pre-games on `SetTheory.PGame.{u}`
and shows that they form a canonical misère universe strictly contained in the full pre-game
universe:

1. **Hereditarily blocking pre-games (`SetTheory.PGame.IsBlocking`)**: inductive predicate
   requiring that whenever Left (resp. Right) has no legal moves in `x`, in every Right
   (resp. Left) option, Left (resp. Right) either has no legal moves (`IsEmpty`) or admits a move
   to a position with no legal moves for that player, and all Left and Right options are
   hereditarily blocking. Includes recursive characterization `isBlocking_iff`, constructor
   characterization `isBlocking_mk_iff`, subposition inheritance (`IsBlocking.moveLeft`,
   `IsBlocking.moveRight`, `IsBlocking.of_isOption`, `IsBlocking.of_subsequent`), sufficient
   criteria (`of_nonempty`, `of_isEmpty_both`), evaluations on `0`, `1`, `-1`, `star`, and
   canonical ordinal pre-games `Ordinal.toPGame`, closure under negation, disjunctive sum,
   subtraction, and `Relabelling`.
2. **The blocking universe (`SetTheory.PGame.blockingUniverse`)**: carrier set
   `{x : PGame.{u} | IsBlocking x}`, membership API, proof of
   `IsMisereUniverse (blockingUniverse.{u})`, specialized congruence laws for `MisereLEOn` and
   `MisereEquivOn`, and non-vacuity and separation witnesses showing that `IsBlocking` and
   `IsShort` are independent and that `star + star` remains separated from `0` inside
   `blockingUniverse`.

## Main definitions

- `SetTheory.PGame.IsBlocking`: inductive hereditary blocking predicate on `PGame.{u}`.
- `SetTheory.PGame.blockingUniverse`: set `{x : PGame.{u} | IsBlocking x}` of hereditarily
  blocking pre-games.

## Main results

- `SetTheory.PGame.isBlocking_iff`, `SetTheory.PGame.isBlocking_mk_iff`,
  `SetTheory.PGame.IsBlocking.leftCondition`, `SetTheory.PGame.IsBlocking.rightCondition`,
  `SetTheory.PGame.IsBlocking.moveLeft`, `SetTheory.PGame.IsBlocking.moveRight`,
  `SetTheory.PGame.IsBlocking.of_isOption`, `SetTheory.PGame.IsBlocking.of_subsequent`,
  `SetTheory.PGame.IsBlocking.of_nonempty`, `SetTheory.PGame.IsBlocking.of_isEmpty_both`,
  `SetTheory.PGame.isBlocking_of_isEmpty_left`, `SetTheory.PGame.isBlocking_of_isEmpty_right`:
  structural characterizations, subposition descent, and sufficient conditions.
- `SetTheory.PGame.isBlocking_zero`, `SetTheory.PGame.isBlocking_one`,
  `SetTheory.PGame.isBlocking_neg_one`, `SetTheory.PGame.isBlocking_star`,
  `SetTheory.PGame.IsBlocking.neg`, `SetTheory.PGame.isBlocking_neg_iff`,
  `SetTheory.PGame.IsBlocking.add`, `SetTheory.PGame.IsBlocking.sub`,
  `SetTheory.PGame.Relabelling.isBlocking`, `SetTheory.PGame.Relabelling.isBlocking_iff`,
  `SetTheory.PGame.isBlocking_toPGame`, `SetTheory.PGame.isBlocking_neg_toPGame`: canonical
  evaluations, algebraic closure, relabelling invariance, and ordinal pre-games.
- `SetTheory.PGame.isMisereUniverse_blockingUniverse`,
  `SetTheory.PGame.MisereLEOn.blockingUniverse_misereOutcome_le`,
  `SetTheory.PGame.MisereEquivOn.blockingUniverse_misereOutcome_eq`,
  `SetTheory.PGame.MisereEquivOn.blockingUniverse_neg_iff`,
  `SetTheory.PGame.MisereEquivOn.blockingUniverse_add`,
  `SetTheory.PGame.MisereEquivOn.blockingUniverse_mk_congr`: misère universe structure and
  specialized congruence laws.
- `SetTheory.PGame.exists_short_isBlocking`, `SetTheory.PGame.exists_short_not_isBlocking`,
  `SetTheory.PGame.exists_isBlocking_not_isShort`,
  `SetTheory.PGame.blockingUniverse_ssubset_univ`,
  `SetTheory.PGame.not_misereLEOn_blockingUniverse_star_add_star_zero`,
  `SetTheory.PGame.not_misereEquivOn_blockingUniverse_star_add_star_zero`: independence from
  `IsShort`, proper containment in `Set.univ`, and separation of `star + star` from `0`.

## References

- A. Davies and R. Milley, *Order and inverses in the monoid of misère blocking games*,
  Combinatorial Theory (2026), DOI: `10.5070/c66165692`.
- U. Larsson, R. J. Nowakowski, and C. P. Santos, *Absolute combinatorial game theory*, in
  *Games of No Chance 6*, Cambridge University Press (2025), DOI: `10.1017/9781009565486.006`.
* Richard J. Nowakowski, Ethan J. Saunders, *Mis\`ere Cricket Pitch*, arXiv:2411.17518 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace SetTheory.PGame

universe u

/-! ### 1. Hereditarily blocking pre-games -/

/-- A pre-game `x` is *hereditarily blocking* if:
1. whenever Left has no legal moves in `x`, in every Right option `x.moveRight j`, Left either
   has no moves or has a Left move to a position where Left has no moves;
2. symmetrically, whenever Right has no legal moves in `x`, in every Left option `x.moveLeft i`,
   Right either has no moves or has a Right move to a position where Right has no moves;
3. every Left and Right option of `x` is hereditarily blocking. -/
inductive IsBlocking : PGame.{u} → Prop
  | mk {x : PGame.{u}}
      (hL : IsEmpty x.LeftMoves → ∀ j : x.RightMoves,
        IsEmpty (x.moveRight j).LeftMoves ∨
          ∃ i : (x.moveRight j).LeftMoves, IsEmpty ((x.moveRight j).moveLeft i).LeftMoves)
      (hR : IsEmpty x.RightMoves → ∀ i : x.LeftMoves,
        IsEmpty (x.moveLeft i).RightMoves ∨
          ∃ j : (x.moveLeft i).RightMoves, IsEmpty ((x.moveLeft i).moveRight j).RightMoves)
      (hoptL : ∀ i : x.LeftMoves, IsBlocking (x.moveLeft i))
      (hoptR : ∀ j : x.RightMoves, IsBlocking (x.moveRight j)) :
      IsBlocking x

/-- Recursive characterization of `IsBlocking x` in terms of the empty-move blocking clauses and
hereditary blocking of all Left and Right options. -/
theorem isBlocking_iff {x : PGame.{u}} :
    IsBlocking x ↔
      (IsEmpty x.LeftMoves → ∀ j : x.RightMoves,
        IsEmpty (x.moveRight j).LeftMoves ∨
          ∃ i : (x.moveRight j).LeftMoves, IsEmpty ((x.moveRight j).moveLeft i).LeftMoves) ∧
      (IsEmpty x.RightMoves → ∀ i : x.LeftMoves,
        IsEmpty (x.moveLeft i).RightMoves ∨
          ∃ j : (x.moveLeft i).RightMoves, IsEmpty ((x.moveLeft i).moveRight j).RightMoves) ∧
      (∀ i : x.LeftMoves, IsBlocking (x.moveLeft i)) ∧
      (∀ j : x.RightMoves, IsBlocking (x.moveRight j)) :=
  ⟨fun h ↦ by cases h with | mk hL hR hoptL hoptR => exact ⟨hL, hR, hoptL, hoptR⟩,
    fun ⟨hL, hR, hoptL, hoptR⟩ ↦ IsBlocking.mk hL hR hoptL hoptR⟩

/-- Constructor-level characterization of `IsBlocking` on `PGame.mk xl xr xL xR`. -/
theorem isBlocking_mk_iff {xl xr : Type u} {xL : xl → PGame.{u}} {xR : xr → PGame.{u}} :
    IsBlocking (mk xl xr xL xR) ↔
      (IsEmpty xl → ∀ j : xr,
        IsEmpty (xR j).LeftMoves ∨
          ∃ i : (xR j).LeftMoves, IsEmpty ((xR j).moveLeft i).LeftMoves) ∧
      (IsEmpty xr → ∀ i : xl,
        IsEmpty (xL i).RightMoves ∨
          ∃ j : (xL i).RightMoves, IsEmpty ((xL i).moveRight j).RightMoves) ∧
      (∀ i : xl, IsBlocking (xL i)) ∧
      (∀ j : xr, IsBlocking (xR j)) := by
  simpa only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk] using
    isBlocking_iff (x := mk xl xr xL xR)

namespace IsBlocking

/-- Left empty-move blocking condition extracted from `IsBlocking x`. -/
theorem leftCondition {x : PGame.{u}} (hx : IsBlocking x)
    (hem : IsEmpty x.LeftMoves) (j : x.RightMoves) :
    IsEmpty (x.moveRight j).LeftMoves ∨
      ∃ i : (x.moveRight j).LeftMoves, IsEmpty ((x.moveRight j).moveLeft i).LeftMoves :=
  (isBlocking_iff.mp hx).1 hem j

/-- Right empty-move blocking condition extracted from `IsBlocking x`. -/
theorem rightCondition {x : PGame.{u}} (hx : IsBlocking x)
    (hem : IsEmpty x.RightMoves) (i : x.LeftMoves) :
    IsEmpty (x.moveLeft i).RightMoves ∨
      ∃ j : (x.moveLeft i).RightMoves, IsEmpty ((x.moveLeft i).moveRight j).RightMoves :=
  (isBlocking_iff.mp hx).2.1 hem i

/-- Every Left option of a blocking pre-game is blocking. -/
theorem moveLeft {x : PGame.{u}} (hx : IsBlocking x) (i : x.LeftMoves) :
    IsBlocking (x.moveLeft i) :=
  (isBlocking_iff.mp hx).2.2.1 i

/-- Every Right option of a blocking pre-game is blocking. -/
theorem moveRight {x : PGame.{u}} (hx : IsBlocking x) (j : x.RightMoves) :
    IsBlocking (x.moveRight j) :=
  (isBlocking_iff.mp hx).2.2.2 j

/-- Every immediate option of a blocking pre-game is blocking. -/
theorem of_isOption {x y : PGame.{u}} (h : IsOption x y) (hy : IsBlocking y) :
    IsBlocking x := by
  rcases isOption_iff.mp h with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact hy.moveLeft i
  · exact hy.moveRight j

/-- Every subsequent subposition of a blocking pre-game is blocking. -/
theorem of_subsequent {x y : PGame.{u}} (h : Subsequent x y) (hy : IsBlocking y) :
    IsBlocking x := by
  revert hy
  rw [subsequent_def] at h
  induction h with
  | single hxy =>
    intro hy
    exact hy.of_isOption hxy
  | @tail z w _ hzw ih =>
    intro hw
    exact ih (hw.of_isOption hzw)

/-- A pre-game in which both players have at least one legal move and all options are blocking
is automatically blocking, because both empty-move conditions hold vacuously. -/
theorem of_nonempty {x : PGame.{u}}
    (hLne : Nonempty x.LeftMoves) (hRne : Nonempty x.RightMoves)
    (hoptL : ∀ i : x.LeftMoves, IsBlocking (x.moveLeft i))
    (hoptR : ∀ j : x.RightMoves, IsBlocking (x.moveRight j)) : IsBlocking x :=
  IsBlocking.mk
    (fun hem _ ↦ absurd hLne (not_nonempty_iff.mpr hem))
    (fun hem _ ↦ absurd hRne (not_nonempty_iff.mpr hem))
    hoptL hoptR

/-- A pre-game with no Left moves and no Right moves is blocking. -/
theorem of_isEmpty_both {x : PGame.{u}}
    (hL : IsEmpty x.LeftMoves) (hR : IsEmpty x.RightMoves) : IsBlocking x :=
  IsBlocking.mk
    (fun _ j ↦ (hR.false j).elim)
    (fun _ i ↦ (hL.false i).elim)
    (fun i ↦ (hL.false i).elim)
    (fun j ↦ (hR.false j).elim)

end IsBlocking

/-- Sufficient criterion for `IsBlocking x` when Left has no legal moves in `x`. -/
theorem isBlocking_of_isEmpty_left {x : PGame.{u}} (hL : IsEmpty x.LeftMoves)
    (hoptR : ∀ j : x.RightMoves, IsBlocking (x.moveRight j))
    (hcond : ∀ j : x.RightMoves, IsEmpty (x.moveRight j).LeftMoves ∨
      ∃ i : (x.moveRight j).LeftMoves, IsEmpty ((x.moveRight j).moveLeft i).LeftMoves) :
    IsBlocking x :=
  IsBlocking.mk (fun _ ↦ hcond) (fun _ i ↦ (hL.false i).elim)
    (fun i ↦ (hL.false i).elim) hoptR

/-- Sufficient criterion for `IsBlocking x` when Right has no legal moves in `x`. -/
theorem isBlocking_of_isEmpty_right {x : PGame.{u}} (hR : IsEmpty x.RightMoves)
    (hoptL : ∀ i : x.LeftMoves, IsBlocking (x.moveLeft i))
    (hcond : ∀ i : x.LeftMoves, IsEmpty (x.moveLeft i).RightMoves ∨
      ∃ j : (x.moveLeft i).RightMoves, IsEmpty ((x.moveLeft i).moveRight j).RightMoves) :
    IsBlocking x :=
  IsBlocking.mk (fun _ j ↦ (hR.false j).elim) (fun _ ↦ hcond)
    hoptL (fun j ↦ (hR.false j).elim)

/-! ### 2. Canonical evaluations, algebraic closure, and relabelling invariance -/

/-- The zero pre-game `0` is blocking. -/
@[simp] theorem isBlocking_zero : IsBlocking (0 : PGame.{u}) :=
  IsBlocking.of_isEmpty_both inferInstance inferInstance

/-- The unit pre-game `1 = {0 | }` is blocking. -/
@[simp] theorem isBlocking_one : IsBlocking (1 : PGame.{u}) :=
  isBlocking_of_isEmpty_right inferInstance
    (fun i ↦ by rw [one_moveLeft]; exact isBlocking_zero)
    (fun i ↦ Or.inl (by rw [one_moveLeft]; infer_instance))

/-- Conway's impartial pre-game `star = {0 | 0}` is blocking. -/
@[simp] theorem isBlocking_star : IsBlocking (star : PGame.{u}) :=
  IsBlocking.of_nonempty ⟨default⟩ ⟨default⟩
    (fun i ↦ by rw [star_moveLeft]; exact isBlocking_zero)
    (fun j ↦ by rw [star_moveRight]; exact isBlocking_zero)

/-- Negation preserves the hereditary blocking property. -/
theorem IsBlocking.neg {x : PGame.{u}} (hx : IsBlocking x) : IsBlocking (-x) := by
  induction hx with
  | @mk x hL hR _ _ ihL ihR =>
    refine IsBlocking.mk (fun hem j ↦ ?_) (fun hem i ↦ ?_)
      (fun j ↦ by rw [moveLeft_neg']; exact ihR (toLeftMovesNeg j))
      (fun i ↦ by rw [moveRight_neg']; exact ihL (toRightMovesNeg i))
    · have hemR : IsEmpty x.RightMoves := toLeftMovesNeg.symm.isEmpty
      rw [moveRight_neg']
      rcases hR hemR (toRightMovesNeg j) with hzero | ⟨j', hj'⟩
      · exact Or.inl toLeftMovesNeg.isEmpty
      · refine Or.inr ⟨toLeftMovesNeg.symm j', ?_⟩
        rw [moveLeft_neg]
        exact toLeftMovesNeg.isEmpty
    · have hemL : IsEmpty x.LeftMoves := toRightMovesNeg.symm.isEmpty
      rw [moveLeft_neg']
      rcases hL hemL (toLeftMovesNeg i) with hzero | ⟨i', hi'⟩
      · exact Or.inl toRightMovesNeg.isEmpty
      · refine Or.inr ⟨toRightMovesNeg.symm i', ?_⟩
        rw [moveRight_neg]
        exact toRightMovesNeg.isEmpty

/-- A negated pre-game `-x` is blocking if and only if `x` is blocking. -/
@[simp] theorem isBlocking_neg_iff {x : PGame.{u}} : IsBlocking (-x) ↔ IsBlocking x :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsBlocking.neg⟩

/-- The unit negative pre-game `-1 = { | 0}` is blocking. -/
theorem isBlocking_neg_one : IsBlocking (-1 : PGame.{u}) :=
  isBlocking_neg_iff.mpr isBlocking_one

private theorem isEmpty_leftMoves_add_of {x y : PGame.{u}}
    (hx : IsEmpty x.LeftMoves) (hy : IsEmpty y.LeftMoves) :
    IsEmpty (x + y).LeftMoves :=
  @toLeftMovesAdd.isEmpty _ _ (@instIsEmptySum _ _ hx hy)

private theorem isEmpty_rightMoves_add_of {x y : PGame.{u}}
    (hx : IsEmpty x.RightMoves) (hy : IsEmpty y.RightMoves) :
    IsEmpty (x + y).RightMoves :=
  @toRightMovesAdd.isEmpty _ _ (@instIsEmptySum _ _ hx hy)

private theorem leftCondition_add {x y : PGame.{u}}
    (hLx : IsEmpty x.LeftMoves → ∀ j : x.RightMoves,
      IsEmpty (x.moveRight j).LeftMoves ∨
        ∃ i : (x.moveRight j).LeftMoves, IsEmpty ((x.moveRight j).moveLeft i).LeftMoves)
    (hLy : IsEmpty y.LeftMoves → ∀ j : y.RightMoves,
      IsEmpty (y.moveRight j).LeftMoves ∨
        ∃ i : (y.moveRight j).LeftMoves, IsEmpty ((y.moveRight j).moveLeft i).LeftMoves)
    (hem : IsEmpty (x + y).LeftMoves) (k : (x + y).RightMoves) :
    IsEmpty ((x + y).moveRight k).LeftMoves ∨
      ∃ i : ((x + y).moveRight k).LeftMoves,
        IsEmpty (((x + y).moveRight k).moveLeft i).LeftMoves := by
  have hem_sum : IsEmpty (x.LeftMoves ⊕ y.LeftMoves) := toLeftMovesAdd.symm.isEmpty
  have hemx : IsEmpty x.LeftMoves := ⟨fun i ↦ hem_sum.false (Sum.inl i)⟩
  have hemy : IsEmpty y.LeftMoves := ⟨fun i' ↦ hem_sum.false (Sum.inr i')⟩
  obtain ⟨s, rfl⟩ := toRightMovesAdd.symm.surjective k
  cases s with
  | inl j =>
    rw [add_moveRight_inl]
    rcases hLx hemx j with hemxj | ⟨i, hi⟩
    · exact Or.inl (isEmpty_leftMoves_add_of hemxj hemy)
    · refine Or.inr ⟨toLeftMovesAdd.symm (Sum.inl i), ?_⟩
      rw [add_moveLeft_inl]
      exact isEmpty_leftMoves_add_of hi hemy
  | inr j' =>
    rw [add_moveRight_inr]
    rcases hLy hemy j' with hemyj | ⟨i', hi'⟩
    · exact Or.inl (isEmpty_leftMoves_add_of hemx hemyj)
    · refine Or.inr ⟨toLeftMovesAdd.symm (Sum.inr i'), ?_⟩
      rw [add_moveLeft_inr]
      exact isEmpty_leftMoves_add_of hemx hi'

private theorem rightCondition_add {x y : PGame.{u}}
    (hRx : IsEmpty x.RightMoves → ∀ i : x.LeftMoves,
      IsEmpty (x.moveLeft i).RightMoves ∨
        ∃ j : (x.moveLeft i).RightMoves, IsEmpty ((x.moveLeft i).moveRight j).RightMoves)
    (hRy : IsEmpty y.RightMoves → ∀ i : y.LeftMoves,
      IsEmpty (y.moveLeft i).RightMoves ∨
        ∃ j : (y.moveLeft i).RightMoves, IsEmpty ((y.moveLeft i).moveRight j).RightMoves)
    (hem : IsEmpty (x + y).RightMoves) (k : (x + y).LeftMoves) :
    IsEmpty ((x + y).moveLeft k).RightMoves ∨
      ∃ j : ((x + y).moveLeft k).RightMoves,
        IsEmpty (((x + y).moveLeft k).moveRight j).RightMoves := by
  have hem_sum : IsEmpty (x.RightMoves ⊕ y.RightMoves) := toRightMovesAdd.symm.isEmpty
  have hemx : IsEmpty x.RightMoves := ⟨fun j ↦ hem_sum.false (Sum.inl j)⟩
  have hemy : IsEmpty y.RightMoves := ⟨fun j' ↦ hem_sum.false (Sum.inr j')⟩
  obtain ⟨s, rfl⟩ := toLeftMovesAdd.symm.surjective k
  cases s with
  | inl i =>
    rw [add_moveLeft_inl]
    rcases hRx hemx i with hemxi | ⟨j, hj⟩
    · exact Or.inl (isEmpty_rightMoves_add_of hemxi hemy)
    · refine Or.inr ⟨toRightMovesAdd.symm (Sum.inl j), ?_⟩
      rw [add_moveRight_inl]
      exact isEmpty_rightMoves_add_of hj hemy
  | inr i' =>
    rw [add_moveLeft_inr]
    rcases hRy hemy i' with hemyi | ⟨j', hj'⟩
    · exact Or.inl (isEmpty_rightMoves_add_of hemx hemyi)
    · refine Or.inr ⟨toRightMovesAdd.symm (Sum.inr j'), ?_⟩
      rw [add_moveRight_inr]
      exact isEmpty_rightMoves_add_of hemx hj'

/-- Disjunctive sum preserves the hereditary blocking property. -/
theorem IsBlocking.add {x y : PGame.{u}} (hx : IsBlocking x) (hy : IsBlocking y) :
    IsBlocking (x + y) := by
  induction hx generalizing y with
  | @mk x hLx hRx _ _ ihxL ihxR =>
    induction hy with
    | @mk y hLy hRy hyL hyR ihyL ihyR =>
      have hy_blk : IsBlocking y := IsBlocking.mk hLy hRy hyL hyR
      exact IsBlocking.mk (leftCondition_add hLx hLy) (rightCondition_add hRx hRy)
        (forall_leftMoves_add.mpr
          ⟨fun i ↦ by rw [add_moveLeft_inl]; exact ihxL i hy_blk,
           fun i' ↦ by rw [add_moveLeft_inr]; exact ihyL i'⟩)
        (forall_rightMoves_add.mpr
          ⟨fun j ↦ by rw [add_moveRight_inl]; exact ihxR j hy_blk,
           fun j' ↦ by rw [add_moveRight_inr]; exact ihyR j'⟩)

/-- Pre-game subtraction preserves the hereditary blocking property. -/
theorem IsBlocking.sub {x y : PGame.{u}} (hx : IsBlocking x) (hy : IsBlocking y) :
    IsBlocking (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Structural relabelling transports `IsBlocking` forward. -/
theorem Relabelling.isBlocking {x y : PGame.{u}} (r : Relabelling x y) (hx : IsBlocking x) :
    IsBlocking y := by
  induction hx generalizing y with
  | @mk x hLx hRx _ _ ihL ihR =>
    refine IsBlocking.mk (fun hem j ↦ ?_) (fun hem i ↦ ?_)
      (fun i ↦ ihL (r.equivLeft.symm i) (r.moveLeftSymm i))
      (fun j ↦ ihR (r.equivRight.symm j) (r.moveRight j))
    · have hemx : IsEmpty x.LeftMoves := r.equivLeft.isEmpty
      let rj := r.moveRight j
      rcases hLx hemx (r.equivRight.symm j) with hzero | ⟨i₀, hi₀⟩
      · exact Or.inl rj.equivLeft.symm.isEmpty
      · refine Or.inr ⟨rj.equivLeft i₀, ?_⟩
        exact (rj.moveLeft i₀).equivLeft.symm.isEmpty
    · have hemx : IsEmpty x.RightMoves := r.equivRight.isEmpty
      let ri := r.moveLeftSymm i
      rcases hRx hemx (r.equivLeft.symm i) with hzero | ⟨j₀, hj₀⟩
      · exact Or.inl ri.equivRight.symm.isEmpty
      · refine Or.inr ⟨ri.equivRight j₀, ?_⟩
        exact (ri.moveRightSymm j₀).equivRight.symm.isEmpty

/-- Structurally relabelled pre-games are simultaneously blocking or non-blocking. -/
theorem Relabelling.isBlocking_iff {x y : PGame.{u}} (r : Relabelling x y) :
    IsBlocking x ↔ IsBlocking y :=
  ⟨r.isBlocking, r.symm.isBlocking⟩

/-- Every canonical ordinal pre-game `o.toPGame` is hereditarily blocking. -/
theorem isBlocking_toPGame (o : Ordinal.{u}) : IsBlocking o.toPGame := by
  refine WellFoundedLT.induction (motive := fun a : Ordinal.{u} ↦ IsBlocking a.toPGame) o
    fun a ih ↦ isBlocking_of_isEmpty_right (Ordinal.instIsEmptyRightMovesToPGame a)
      (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [Ordinal.toPGame_moveLeft']
    exact ih _ (Ordinal.toLeftMovesToPGame a i).property
  · rw [Ordinal.toPGame_moveLeft']
    exact Or.inl (Ordinal.instIsEmptyRightMovesToPGame _)

/-- Every negated canonical ordinal pre-game `-o.toPGame` is hereditarily blocking. -/
theorem isBlocking_neg_toPGame (o : Ordinal.{u}) : IsBlocking (-o.toPGame) :=
  (isBlocking_toPGame o).neg

/-! ### 3. The blocking universe and separation witnesses -/

/-- The set of all hereditarily blocking pre-games in `PGame.{u}`. -/
@[expose] def blockingUniverse : Set PGame.{u} := {x : PGame.{u} | IsBlocking x}

/-- Definitional unfolding of `blockingUniverse` as `{x : PGame.{u} | IsBlocking x}`. -/
theorem blockingUniverse_def :
    blockingUniverse.{u} = {x : PGame.{u} | IsBlocking x} := rfl

/-- Membership characterization for `blockingUniverse`. -/
@[simp] theorem mem_blockingUniverse_iff {x : PGame.{u}} :
    x ∈ blockingUniverse ↔ IsBlocking x := Iff.rfl

/-- The zero pre-game belongs to `blockingUniverse`. -/
theorem zero_mem_blockingUniverse : (0 : PGame.{u}) ∈ blockingUniverse :=
  isBlocking_zero

/-- The unit pre-game `1` belongs to `blockingUniverse`. -/
theorem one_mem_blockingUniverse : (1 : PGame.{u}) ∈ blockingUniverse :=
  isBlocking_one

/-- The unit negative pre-game `-1` belongs to `blockingUniverse`. -/
theorem neg_one_mem_blockingUniverse : (-1 : PGame.{u}) ∈ blockingUniverse :=
  isBlocking_neg_one

/-- Conway's pre-game `star` belongs to `blockingUniverse`. -/
theorem star_mem_blockingUniverse : (star : PGame.{u}) ∈ blockingUniverse :=
  isBlocking_star

/-- `blockingUniverse` is nonempty, containing `0`. -/
theorem nonempty_blockingUniverse : (blockingUniverse.{u} : Set PGame.{u}).Nonempty :=
  ⟨0, zero_mem_blockingUniverse⟩

/-- The set of hereditarily blocking pre-games forms a misère universe. -/
theorem isMisereUniverse_blockingUniverse : IsMisereUniverse (blockingUniverse.{u}) where
  mem_moveLeft _ hx i := (mem_blockingUniverse_iff.mp hx).moveLeft i
  mem_moveRight _ hx j := (mem_blockingUniverse_iff.mp hx).moveRight j
  neg_mem _ hx := (mem_blockingUniverse_iff.mp hx).neg
  add_mem _ _ hx hy := (mem_blockingUniverse_iff.mp hx).add (mem_blockingUniverse_iff.mp hy)
  mk_mem {_ _} [Nonempty _] [Nonempty _] {_ _} hL hR :=
    IsBlocking.of_nonempty ‹_› ‹_› hL hR

/-- `MisereLEOn blockingUniverse x y` implies `x.misereOutcome ≤ y.misereOutcome`. -/
theorem MisereLEOn.blockingUniverse_misereOutcome_le {x y : PGame.{u}}
    (h : MisereLEOn (blockingUniverse.{u}) x y) :
    x.misereOutcome ≤ y.misereOutcome :=
  h.misereOutcome_le zero_mem_blockingUniverse

/-- `MisereEquivOn blockingUniverse x y` implies `x.misereOutcome = y.misereOutcome`. -/
theorem MisereEquivOn.blockingUniverse_misereOutcome_eq {x y : PGame.{u}}
    (h : MisereEquivOn (blockingUniverse.{u}) x y) :
    x.misereOutcome = y.misereOutcome :=
  h.misereOutcome_eq zero_mem_blockingUniverse

/-- Negation equivalence under `MisereEquivOn blockingUniverse`. -/
theorem MisereEquivOn.blockingUniverse_neg_iff {x y : PGame.{u}} :
    MisereEquivOn (blockingUniverse.{u}) (-x) (-y) ↔
      MisereEquivOn (blockingUniverse.{u}) x y :=
  MisereEquivOn.neg_iff isMisereUniverse_blockingUniverse.neg_mem

/-- Disjunctive sum congruence for `MisereEquivOn blockingUniverse`. -/
theorem MisereEquivOn.blockingUniverse_add {x₁ x₂ y₁ y₂ : PGame.{u}}
    (hx : MisereEquivOn (blockingUniverse.{u}) x₁ x₂)
    (hy : MisereEquivOn (blockingUniverse.{u}) y₁ y₂)
    (hy₁ : IsBlocking y₁) (hx₂ : IsBlocking x₂) :
    MisereEquivOn (blockingUniverse.{u}) (x₁ + y₁) (x₂ + y₂) :=
  hx.add isMisereUniverse_blockingUniverse.add_mem hy hy₁ hx₂

/-- Option-replacement congruence for `MisereEquivOn blockingUniverse`. -/
theorem MisereEquivOn.blockingUniverse_mk_congr {xl xr yl yr : Type u}
    (eL : xl ≃ yl) (eR : xr ≃ yr)
    {xL : xl → PGame.{u}} {xR : xr → PGame.{u}}
    {yL : yl → PGame.{u}} {yR : yr → PGame.{u}}
    (hxL : ∀ i, MisereEquivOn (blockingUniverse.{u}) (xL i) (yL (eL i)))
    (hxR : ∀ j, MisereEquivOn (blockingUniverse.{u}) (xR j) (yR (eR j))) :
    MisereEquivOn (blockingUniverse.{u}) (mk xl xr xL xR) (mk yl yr yL yR) :=
  MisereEquivOn.mk_congr isMisereUniverse_blockingUniverse.mem_moveLeft
    isMisereUniverse_blockingUniverse.mem_moveRight eL eR hxL hxR

/-- Non-vacuity witness: there exists a short pre-game that is hereditarily blocking. -/
theorem exists_short_isBlocking : ∃ x : PGame.{u}, IsShort x ∧ IsBlocking x :=
  ⟨1, inferInstance, isBlocking_one⟩

/-- Separation witness: `{ | {1 | }}` is short yet fails to be blocking, since Left has no
moves in `{ | {1 | }}`, Right moves to `{1 | }`, and Left's unique move `1` still admits a
Left move to `0`. -/
theorem exists_short_not_isBlocking : ∃ x : PGame.{u}, IsShort x ∧ ¬ IsBlocking x := by
  let y : PGame.{u} := mk PUnit PEmpty (fun _ ↦ (1 : PGame.{u})) PEmpty.elim
  let x : PGame.{u} := mk PEmpty PUnit PEmpty.elim (fun _ ↦ y)
  have hy_short : IsShort y :=
    isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦ inferInstance, isEmptyElim⟩
  have hx_short : IsShort x :=
    isShort_mk_iff.mpr ⟨inferInstance, inferInstance, isEmptyElim, fun _ ↦ hy_short⟩
  refine ⟨x, hx_short, fun hx ↦ ?_⟩
  rcases hx.leftCondition (inferInstanceAs (IsEmpty PEmpty)) PUnit.unit with hem | ⟨i, hi⟩
  · exact hem.false PUnit.unit
  · exact hi.false (default : (1 : PGame.{u}).LeftMoves)

/-- Independence witness: `Ordinal.omega0.toPGame` is hereditarily blocking yet not short. -/
theorem exists_isBlocking_not_isShort : ∃ x : PGame.{u}, IsBlocking x ∧ ¬ IsShort x :=
  ⟨Ordinal.omega0.{u}.toPGame, isBlocking_toPGame Ordinal.omega0.{u},
    Ordinal.not_isShort_omega0_toPGame⟩

/-- `blockingUniverse` is strictly smaller than the full pre-game universe `Set.univ`. -/
theorem blockingUniverse_ssubset_univ : (blockingUniverse.{u} : Set PGame.{u}) ⊂ Set.univ := by
  refine Set.ssubset_univ_iff.mpr ?_
  intro huniv
  obtain ⟨x, _, hnx⟩ := exists_short_not_isBlocking.{u}
  have hx : x ∈ (blockingUniverse.{u} : Set PGame.{u}) := huniv ▸ Set.mem_univ x
  exact hnx hx

/-- Separation witness inside `blockingUniverse`: `star + star` fails
`MisereLEOn blockingUniverse (star + star) 0`, tested at `1 ∈ blockingUniverse`. -/
theorem not_misereLEOn_blockingUniverse_star_add_star_zero :
    ¬ MisereLEOn (blockingUniverse.{u}) (star + star) 0 := by
  intro h
  have hle := misereLEOn_iff.mp h 1 one_mem_blockingUniverse
  rw [misereOutcome_star_add_star_add_one,
    (Relabelling.zeroAdd (1 : PGame.{u})).misereOutcome_eq, misereOutcome_one] at hle
  simp only [MisereOutcome.le_R_iff, reduceCtorEq] at hle

/-- Separation witness inside `blockingUniverse`: `star + star` is not misère-equivalent to
`0` over `blockingUniverse`. -/
theorem not_misereEquivOn_blockingUniverse_star_add_star_zero :
    ¬ MisereEquivOn (blockingUniverse.{u}) (star + star) 0 :=
  fun h ↦ not_misereLEOn_blockingUniverse_star_add_star_zero h.le

end SetTheory.PGame
