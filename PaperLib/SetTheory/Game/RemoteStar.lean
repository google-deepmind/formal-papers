module

public import PaperLib.SetTheory.Game.Infinitesimal
public import Mathlib.Order.Filter.AtTopBot.Defs

import Batteries.Data.Nat.Bitwise
import PaperLib.Data.Nat.Popcount
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Abel

/-!
# All-Small Games, Remote-Star Comparison, and Far-Star Equivalence

All-small games (`SetTheory.PGame.IsAllSmall`, `SetTheory.Game.IsAllSmall`), short quotient
games (`SetTheory.Game.IsShort`), `SameOutcome`, remote-star (`★ = Game.nim m` for
`∀ᶠ m in Filter.atTop`) stabilization (`FarStarGT`, `FarStarLT`, `FarStarFuzzy`), additivity and
minimality of `Game.up`, and Conway's Fundamental Theorem of Far-Star Equivalence (`FarStarEquiv`,
`farStarEquiv_iff_down_lt_sub_lt_up`).

## References

* Nathan Shank, Devon Vukovich, *Partisan Combinatorial Game of Edge and Vertex Removal on
  Graphs*, arXiv:2101.01630 (2021) (source licensed under CC BY 4.0).
-/

public section
universe u

/-! ### 1. All-small pre-games `SetTheory.PGame.IsAllSmall` -/

namespace SetTheory.PGame

/-- A pre-game `x` is *all-small* if at `x` and every subposition, Left has a move iff Right has
a move. -/
@[class] inductive IsAllSmall : PGame.{u} → Prop
  | mk {x : PGame.{u}} (hLR : Nonempty x.LeftMoves ↔ Nonempty x.RightMoves)
      (hL : ∀ i, IsAllSmall (x.moveLeft i)) (hR : ∀ j, IsAllSmall (x.moveRight j)) : IsAllSmall x

theorem isAllSmall_iff {x : PGame.{u}} : IsAllSmall x ↔
    (Nonempty x.LeftMoves ↔ Nonempty x.RightMoves) ∧
      (∀ i, IsAllSmall (x.moveLeft i)) ∧ (∀ j, IsAllSmall (x.moveRight j)) :=
  ⟨fun h ↦ by cases h with | @mk _ hLR hL hR => exact ⟨hLR, hL, hR⟩,
    fun ⟨hLR, hL, hR⟩ ↦ @IsAllSmall.mk x hLR hL hR⟩

theorem isAllSmall_mk_iff {xl xr : Type u} {xL : xl → PGame.{u}} {xR : xr → PGame.{u}} :
    IsAllSmall (mk xl xr xL xR) ↔
      (Nonempty xl ↔ Nonempty xr) ∧ (∀ i, IsAllSmall (xL i)) ∧ (∀ j, IsAllSmall (xR j)) := by
  simpa only [leftMoves_mk, rightMoves_mk, moveLeft_mk, moveRight_mk] using
    isAllSmall_iff (x := mk xl xr xL xR)

theorem IsAllSmall.nonempty_leftMoves_iff (x : PGame.{u}) [h : IsAllSmall x] :
    Nonempty x.LeftMoves ↔ Nonempty x.RightMoves := (isAllSmall_iff.mp h).1

theorem IsAllSmall.moveLeft (x : PGame.{u}) [h : IsAllSmall x] (i : x.LeftMoves) :
    IsAllSmall (x.moveLeft i) := (isAllSmall_iff.mp h).2.1 i

instance instIsAllSmallMoveLeft (x : PGame.{u}) [IsAllSmall x] (i : x.LeftMoves) :
    IsAllSmall (x.moveLeft i) := IsAllSmall.moveLeft x i

theorem IsAllSmall.moveRight (x : PGame.{u}) [h : IsAllSmall x] (j : x.RightMoves) :
    IsAllSmall (x.moveRight j) := (isAllSmall_iff.mp h).2.2 j

instance instIsAllSmallMoveRight (x : PGame.{u}) [IsAllSmall x] (j : x.RightMoves) :
    IsAllSmall (x.moveRight j) := IsAllSmall.moveRight x j

theorem IsAllSmall.of_subsequent {x y : PGame.{u}} (h : Subsequent x y) [hy : IsAllSmall y] :
    IsAllSmall x := by
  have step : ∀ {a b : PGame.{u}}, IsOption a b → IsAllSmall b → IsAllSmall a := fun hab hb ↦
    (isOption_iff.mp hab).elim (fun ⟨i, e⟩ ↦ e ▸ @moveLeft _ hb i)
      (fun ⟨j, e⟩ ↦ e ▸ @moveRight _ hb j)
  revert hy; rw [subsequent_def] at h
  induction h with
  | single hxy => intro hy; exact step hxy hy
  | @tail _ _ _ hzw ih => intro hw; exact @ih (step hzw hw)

private theorem isAllSmall_punit {x y : PGame.{u}} (hx : IsAllSmall x) (hy : IsAllSmall y) :
    IsAllSmall (mk PUnit PUnit (fun _ ↦ x) (fun _ ↦ y)) :=
  isAllSmall_mk_iff.mpr ⟨⟨fun _ ↦ ⟨PUnit.unit⟩, fun _ ↦ ⟨PUnit.unit⟩⟩, fun _ ↦ hx, fun _ ↦ hy⟩

instance instIsAllSmallZero : IsAllSmall (0 : PGame.{u}) :=
  IsAllSmall.mk ⟨fun ⟨i⟩ ↦ i.elim, fun ⟨j⟩ ↦ j.elim⟩ isEmptyElim isEmptyElim

instance instIsAllSmallStar : IsAllSmall (star : PGame.{u}) := IsAllSmall.mk
  ⟨fun _ ↦ ⟨default⟩, fun _ ↦ ⟨default⟩⟩ (fun _ ↦ star_moveLeft _ ▸ instIsAllSmallZero)
  (fun _ ↦ star_moveRight _ ▸ instIsAllSmallZero)

instance instIsAllSmallUp : IsAllSmall (up : PGame.{u}) :=
  up_def ▸ isAllSmall_punit instIsAllSmallZero instIsAllSmallStar

instance instIsAllSmallDown : IsAllSmall (down : PGame.{u}) :=
  down_def ▸ isAllSmall_punit instIsAllSmallStar instIsAllSmallZero

instance instIsAllSmallUpSum (n : ℕ) : IsAllSmall (upSum n : PGame.{u}) :=
  Nat.rec (upSum_zero ▸ instIsAllSmallZero)
    (fun _ ih ↦ upSum_succ _ ▸ isAllSmall_punit ih instIsAllSmallStar) n

instance instIsAllSmallDownSum (n : ℕ) : IsAllSmall (downSum n : PGame.{u}) :=
  Nat.rec (downSum_zero ▸ instIsAllSmallZero)
    (fun _ ih ↦ downSum_succ _ ▸ isAllSmall_punit instIsAllSmallStar ih) n

instance instIsAllSmallNeg (x : PGame.{u}) [hx : IsAllSmall x] : IsAllSmall (-x) := by
  induction hx with | @mk x hLR _ _ ihL ihR =>
  exact IsAllSmall.mk ⟨fun ⟨j⟩ ↦ ⟨toRightMovesNeg.symm (hLR.mpr ⟨toLeftMovesNeg j⟩).some⟩,
      fun ⟨i⟩ ↦ ⟨toLeftMovesNeg.symm (hLR.mp ⟨toRightMovesNeg i⟩).some⟩⟩
    (fun j ↦ moveLeft_neg' x j ▸ ihR (toLeftMovesNeg j))
    (fun i ↦ moveRight_neg' x i ▸ ihL (toRightMovesNeg i))

@[simp, grind =] theorem isAllSmall_neg_iff {x : PGame.{u}} : IsAllSmall (-x) ↔ IsAllSmall x :=
  ⟨fun h ↦ by simpa only [neg_neg] using @instIsAllSmallNeg (-x) h, fun h ↦ @instIsAllSmallNeg x h⟩

instance instIsAllSmallAdd (x y : PGame.{u}) [hx : IsAllSmall x] [hy : IsAllSmall y] :
    IsAllSmall (x + y) := by
  induction hx generalizing y with | @mk x hxLR _ _ ihxL ihxR => induction hy with
    | @mk y hyLR hyL hyR ihyL ihyR =>
      have hy' : IsAllSmall y := IsAllSmall.mk hyLR hyL hyR
      exact IsAllSmall.mk ⟨fun ⟨k⟩ ↦ (toLeftMovesAdd k).elim
          (fun i ↦ ⟨toRightMovesAdd.symm (Sum.inl (hxLR.mp ⟨i⟩).some)⟩)
          (fun i' ↦ ⟨toRightMovesAdd.symm (Sum.inr (hyLR.mp ⟨i'⟩).some)⟩),
        fun ⟨k⟩ ↦ (toRightMovesAdd k).elim
          (fun j ↦ ⟨toLeftMovesAdd.symm (Sum.inl (hxLR.mpr ⟨j⟩).some)⟩)
          (fun j' ↦ ⟨toLeftMovesAdd.symm (Sum.inr (hyLR.mpr ⟨j'⟩).some)⟩)⟩
        (forall_leftMoves_add.mpr ⟨fun i ↦ by rw [add_moveLeft_inl]; exact @ihxL i y hy',
          fun i' ↦ by rw [add_moveLeft_inr]; exact ihyL i'⟩)
        (forall_rightMoves_add.mpr ⟨fun j ↦ by rw [add_moveRight_inl]; exact @ihxR j y hy',
          fun j' ↦ by rw [add_moveRight_inr]; exact ihyR j'⟩)

instance instIsAllSmallSub (x y : PGame.{u}) [IsAllSmall x] [IsAllSmall y] :
    IsAllSmall (x - y) := by rw [sub_eq_add_neg]; infer_instance

instance instIsAllSmallNim (o : Ordinal.{u}) : IsAllSmall (nim o) :=
  WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦ IsAllSmall (nim α)) o fun a ih ↦
    IsAllSmall.mk ⟨fun ⟨i⟩ ↦ ⟨(toRightMovesNim a).symm (toLeftMovesNim a i)⟩,
        fun ⟨j⟩ ↦ ⟨(toLeftMovesNim a).symm (toRightMovesNim a j)⟩⟩
      (fun i ↦ by rw [nim_moveLeft']; exact ih _ (toLeftMovesNim a i).property)
      (fun j ↦ by rw [nim_moveRight']; exact ih _ (toRightMovesNim a j).property)

theorem Relabelling.isAllSmall {x y : PGame.{u}} (r : Relabelling x y) [hx : IsAllSmall x] :
    IsAllSmall y := by
  induction hx generalizing y with | @mk x hLR _ _ ihL ihR =>
  exact IsAllSmall.mk ⟨fun ⟨i⟩ ↦ ⟨r.equivRight (hLR.mp ⟨r.equivLeft.symm i⟩).some⟩,
      fun ⟨j⟩ ↦ ⟨r.equivLeft (hLR.mpr ⟨r.equivRight.symm j⟩).some⟩⟩
    (fun i ↦ ihL _ (r.moveLeftSymm i)) (fun j ↦ ihR _ (r.moveRight j))

theorem Relabelling.isAllSmall_iff {x y : PGame.{u}} (r : Relabelling x y) :
    IsAllSmall x ↔ IsAllSmall y := ⟨fun h ↦ @r.isAllSmall x y h, fun h ↦ @r.symm.isAllSmall y x h⟩

/-- No all-small pre-game satisfies `1 ≤ x`. -/
theorem IsAllSmall.not_one_le (x : PGame.{u}) [hx : IsAllSmall x] : ¬ (1 : PGame.{u}) ≤ x := by
  induction x using Subsequent.induction generalizing hx with | h y ih =>
  intro h1y
  rcases lf_iff_exists_le.mp (moveLeft_lf_of_le h1y default) with ⟨i, _⟩ | ⟨j, _⟩
  · obtain ⟨j⟩ := hx.nonempty_leftMoves_iff.mp ⟨i⟩
    rcases lf_iff_exists_le.mp (lf_moveRight_of_le h1y j) with ⟨i', hi'⟩ | ⟨j', _⟩
    · have hsub := (Subsequent.moveLeft _ i').trans (Subsequent.moveRight y j)
      exact @ih _ hsub (@IsAllSmall.of_subsequent _ y hsub hx) hi'
    · exact j'.elim
  · rw [one_moveLeft] at j; exact j.elim

theorem not_isAllSmall_one : ¬ IsAllSmall (1 : PGame.{u}) :=
  fun h ↦ (@IsAllSmall.not_one_le 1 h) le_rfl

theorem not_isAllSmall_powHalf (n : ℕ) : ¬ IsAllSmall (powHalf n : PGame.{u}) :=
  Nat.rec (powHalf_zero ▸ not_isAllSmall_one)
    (fun _ ih h ↦ ih (by rw [powHalf_succ] at h; exact @IsAllSmall.moveRight _ h PUnit.unit)) n

end SetTheory.PGame

/-! ### 2. Short and all-small quotient games -/

namespace SetTheory.Game

/-- A quotient game `g : Game.{u}` is *short* if it is represented by some short pre-game. -/
class IsShort (g : Game.{u}) : Prop where
  /-- Existence of a short pre-game representative. -/
  out : ∃ x : PGame.{u}, PGame.IsShort x ∧ Game.mk x = g

theorem isShort_iff {g : Game.{u}} :
    IsShort g ↔ ∃ x : PGame.{u}, PGame.IsShort x ∧ Game.mk x = g := ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

theorem isShort_mk {x : PGame.{u}} (hx : PGame.IsShort x) : IsShort (Game.mk x) := ⟨⟨x, hx, rfl⟩⟩

instance instIsShortMk (x : PGame.{u}) [hx : PGame.IsShort x] : IsShort (Game.mk x) :=
  isShort_mk hx

instance instIsShortZero : IsShort (0 : Game.{u}) := isShort_mk PGame.instIsShortZero

instance instIsShortOne : IsShort (1 : Game.{u}) := isShort_mk PGame.instIsShortOne

instance instIsShortStar : IsShort (star : Game.{u}) := isShort_mk PGame.instIsShortStar

instance instIsShortUp : IsShort (up : Game.{u}) := isShort_mk PGame.instIsShortUp

instance instIsShortDown : IsShort (down : Game.{u}) := isShort_mk PGame.instIsShortDown

instance instIsShortNim (n : ℕ) : IsShort (nim (n : Ordinal.{u})) :=
  isShort_mk (PGame.instIsShortNimNatCast n)

instance instIsShortNeg (g : Game.{u}) [hg : IsShort g] : IsShort (-g) :=
  let ⟨x, hx, hx'⟩ := hg.out; hx' ▸ mk_neg x ▸ isShort_mk (@PGame.instIsShortNeg x hx)

@[simp, grind =] theorem isShort_neg_iff {g : Game.{u}} : IsShort (-g) ↔ IsShort g :=
  ⟨fun h ↦ by simpa only [neg_neg] using @instIsShortNeg (-g) h, fun h ↦ @instIsShortNeg g h⟩

instance instIsShortAdd (g h : Game.{u}) [hg : IsShort g] [hh : IsShort h] : IsShort (g + h) :=
  let ⟨x, hx, hx'⟩ := hg.out; let ⟨y, hy, hy'⟩ := hh.out
  hx' ▸ hy' ▸ mk_add x y ▸ isShort_mk (@PGame.instIsShortAdd x y hx hy)

instance instIsShortSub (g h : Game.{u}) [IsShort g] [IsShort h] : IsShort (g - h) := by
  rw [sub_eq_add_neg]; infer_instance

instance instIsShortNsmul (n : ℕ) (g : Game.{u}) [IsShort g] : IsShort (n • g) :=
  Nat.rec (by rw [zero_nsmul]; infer_instance) (fun _ _ ↦ by rw [succ_nsmul]; infer_instance) n

instance instIsShortZsmul (z : ℤ) (g : Game.{u}) [IsShort g] : IsShort (z • g) :=
  Int.rec (fun n ↦ by simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using instIsShortNsmul n g)
    (fun n ↦ by simpa only [negSucc_zsmul] using instIsShortNeg ((n + 1) • g)) z

instance instIsShortNatCast (n : ℕ) : IsShort (n : Game.{u}) := nsmul_one n ▸ instIsShortNsmul n 1

instance instIsShortIntCast (z : ℤ) : IsShort (z : Game.{u}) := zsmul_one z ▸ instIsShortZsmul z 1

private theorem ofLists_lift_pgame {P : PGame.{u} → Prop} {L R : List Game.{u}}
    (hL : ∀ g ∈ L, ∃ x : PGame.{u}, P x ∧ Game.mk x = g)
    (hR : ∀ g ∈ R, ∃ y : PGame.{u}, P y ∧ Game.mk y = g) :
    ∃ (xL : ULift.{u} (Fin L.length) → PGame.{u}) (xR : ULift.{u} (Fin R.length) → PGame.{u}),
      (∀ i, P (xL i)) ∧ (∀ j, P (xR j)) ∧ Game.mk (PGame.mk _ _ xL xR) = Game.ofLists L R := by
  choose fL hfLP hfLm using fun i : Fin L.length ↦ hL L[i] (List.getElem_mem i.isLt)
  choose fR hfRP hfRm using fun j : Fin R.length ↦ hR R[j] (List.getElem_mem j.isLt)
  have mem_map {A : List Game.{u}} (f : Fin A.length → PGame.{u})
      (hf : ∀ i, Game.mk (f i) = A[i]) :
      ∀ g ∈ A, ∃ i : ULift.{u} (Fin A.length), Game.mk (f i.down) = g := fun _ hg ↦
    let ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hg; ⟨ULift.up ⟨k, hk⟩, he ▸ hf ⟨k, hk⟩⟩
  exact ⟨fun i ↦ fL i.down, fun j ↦ fR j.down, fun i ↦ hfLP _, fun j ↦ hfRP _, mk_eq_ofLists
    (fun i ↦ hfLm i.down ▸ List.getElem_mem _) (mem_map fL hfLm)
    (fun j ↦ hfRm j.down ▸ List.getElem_mem _) (mem_map fR hfRm)⟩

theorem IsShort.ofLists {L R : List Game.{u}} (hL : ∀ g ∈ L, IsShort g)
    (hR : ∀ g ∈ R, IsShort g) : IsShort (Game.ofLists L R) := by
  obtain ⟨xL, xR, hxL, hxR, hmk⟩ := ofLists_lift_pgame
    (fun g hg ↦ (hL g hg).out) (fun g hg ↦ (hR g hg).out)
  exact hmk ▸ isShort_mk (PGame.isShort_mk_iff.mpr ⟨inferInstance, inferInstance, hxL, hxR⟩)

theorem IsShort.exists_natCast_bounds (g : Game.{u}) [hg : IsShort g] :
    ∃ N : ℕ, -((N : Game.{u})) ≤ g ∧ g ≤ (N : Game.{u}) := by
  obtain ⟨x, hx, rfl⟩ := hg.out
  obtain ⟨N, hlo, hhi⟩ := @PGame.IsShort.exists_nat_toPGame_bounds x hx
  simp only [← Ordinal.toGame_natCast, Ordinal.toGame_def]
  exact ⟨N, by simpa only [← mk_neg, mk_le_mk] using hlo, mk_le_mk.mpr hhi⟩

theorem exists_not_isShort : ∃ g : Game.{u}, ¬ IsShort g := ⟨Ordinal.omega0.{u}.toGame, fun h ↦ by
  obtain ⟨N, _, hhi⟩ := @IsShort.exists_natCast_bounds Ordinal.omega0.{u}.toGame h
  rw [← Ordinal.toGame_natCast, Ordinal.toGame_le_iff] at hhi
  exact (Ordinal.natCast_lt_omega0 N).not_ge hhi⟩

/-- A quotient game `g : Game.{u}` is *all-small* if it admits an all-small pre-game
representative. -/
class IsAllSmall (g : Game.{u}) : Prop where
  /-- Existence of an all-small pre-game representative. -/
  out : ∃ x : PGame.{u}, PGame.IsAllSmall x ∧ Game.mk x = g

theorem isAllSmall_iff {g : Game.{u}} :
    IsAllSmall g ↔ ∃ x : PGame.{u}, PGame.IsAllSmall x ∧ Game.mk x = g :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

theorem isAllSmall_mk {x : PGame.{u}} (hx : PGame.IsAllSmall x) : IsAllSmall (Game.mk x) :=
  ⟨⟨x, hx, rfl⟩⟩

instance instIsAllSmallMk (x : PGame.{u}) [hx : PGame.IsAllSmall x] : IsAllSmall (Game.mk x) :=
  isAllSmall_mk hx

instance instIsAllSmallZero : IsAllSmall (0 : Game.{u}) := isAllSmall_mk PGame.instIsAllSmallZero

instance instIsAllSmallStar : IsAllSmall (star : Game.{u}) := isAllSmall_mk PGame.instIsAllSmallStar

instance instIsAllSmallUp : IsAllSmall (up : Game.{u}) := isAllSmall_mk PGame.instIsAllSmallUp

instance instIsAllSmallDown : IsAllSmall (down : Game.{u}) := isAllSmall_mk PGame.instIsAllSmallDown

instance instIsAllSmallUpSum (n : ℕ) : IsAllSmall (upSum n : Game.{u}) :=
  isAllSmall_mk (PGame.instIsAllSmallUpSum n)

instance instIsAllSmallDownSum (n : ℕ) : IsAllSmall (downSum n : Game.{u}) :=
  isAllSmall_mk (PGame.instIsAllSmallDownSum n)

instance instIsAllSmallNim (o : Ordinal.{u}) : IsAllSmall (nim o) :=
  isAllSmall_mk (PGame.instIsAllSmallNim o)

instance instIsAllSmallNeg (g : Game.{u}) [hg : IsAllSmall g] : IsAllSmall (-g) :=
  let ⟨x, hx, hx'⟩ := hg.out; hx' ▸ mk_neg x ▸ isAllSmall_mk (@PGame.instIsAllSmallNeg x hx)

@[simp, grind =] theorem isAllSmall_neg_iff {g : Game.{u}} : IsAllSmall (-g) ↔ IsAllSmall g :=
  ⟨fun h ↦ by simpa only [neg_neg] using @instIsAllSmallNeg (-g) h, fun h ↦ @instIsAllSmallNeg g h⟩

instance instIsAllSmallAdd (g h : Game.{u}) [hg : IsAllSmall g] [hh : IsAllSmall h] :
    IsAllSmall (g + h) :=
  let ⟨x, hx, hx'⟩ := hg.out; let ⟨y, hy, hy'⟩ := hh.out
  hx' ▸ hy' ▸ mk_add x y ▸ isAllSmall_mk (@PGame.instIsAllSmallAdd x y hx hy)

instance instIsAllSmallSub (g h : Game.{u}) [IsAllSmall g] [IsAllSmall h] : IsAllSmall (g - h) := by
  rw [sub_eq_add_neg]; infer_instance

instance instIsAllSmallNsmul (n : ℕ) (g : Game.{u}) [IsAllSmall g] : IsAllSmall (n • g) :=
  Nat.rec (by rw [zero_nsmul]; infer_instance) (fun _ _ ↦ by rw [succ_nsmul]; infer_instance) n

instance instIsAllSmallZsmul (z : ℤ) (g : Game.{u}) [IsAllSmall g] : IsAllSmall (z • g) :=
  Int.rec
    (fun n ↦ by simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using instIsAllSmallNsmul n g)
    (fun n ↦ by simpa only [negSucc_zsmul] using instIsAllSmallNeg ((n + 1) • g)) z

theorem IsAllSmall.ofLists {L R : List Game.{u}} (hLR : L = [] ↔ R = [])
    (hL : ∀ g ∈ L, IsAllSmall g) (hR : ∀ g ∈ R, IsAllSmall g) :
    IsAllSmall (Game.ofLists L R) := by
  obtain ⟨xL, xR, hxL, hxR, hmk⟩ := ofLists_lift_pgame
    (fun g hg ↦ (hL g hg).out) (fun g hg ↦ (hR g hg).out)
  have nz {A B : List Game.{u}} (h : A = [] ↔ B = []) (i : ULift.{u} (Fin A.length)) :
      Nonempty (ULift.{u} (Fin B.length)) := ⟨ULift.up ⟨0, List.length_pos_of_ne_nil fun h0 ↦
    (by rintro rfl; exact i.down.elim0 : A ≠ []) (h.mpr h0)⟩⟩
  exact hmk ▸ isAllSmall_mk (PGame.isAllSmall_mk_iff.mpr
    ⟨⟨fun ⟨i⟩ ↦ nz hLR i, fun ⟨j⟩ ↦ nz hLR.symm j⟩, hxL, hxR⟩)

theorem not_isAllSmall_one : ¬ IsAllSmall (1 : Game.{u}) := by
  rintro ⟨⟨x, hx, hmk⟩⟩; exact (@PGame.IsAllSmall.not_one_le x hx) (mk_le_mk.mp hmk.symm.le)

private theorem two_pow_nsmul_powHalf (n : ℕ) : (2 ^ n) • (powHalf n : Game.{u}) = 1 :=
  Nat.rec (by simp) (fun _ ih ↦ by
    rw [pow_succ', mul_nsmul, two_nsmul, powHalf_succ_add_powHalf_succ, ih]) n

theorem not_isAllSmall_powHalf (n : ℕ) : ¬ IsAllSmall (powHalf n : Game.{u}) := fun h ↦
  not_isAllSmall_one (two_pow_nsmul_powHalf.{u} n ▸ @instIsAllSmallNsmul (2 ^ n) _ h)

/-! ### 3. Same-outcome relation `SetTheory.Game.SameOutcome` -/

/-- Two games `g` and `h` have the same Conway outcome class around `0` if `0 ≤ g ↔ 0 ≤ h` and
`g ≤ 0 ↔ h ≤ 0`. -/
def SameOutcome (g h : Game.{u}) : Prop := (0 ≤ g ↔ 0 ≤ h) ∧ (g ≤ 0 ↔ h ≤ 0)

@[grind =] theorem sameOutcome_iff {g h : Game.{u}} :
    SameOutcome g h ↔ (0 ≤ g ↔ 0 ≤ h) ∧ (g ≤ 0 ↔ h ≤ 0) := Iff.rfl

theorem sameOutcome_def (g h : Game.{u}) :
    SameOutcome g h = ((0 ≤ g ↔ 0 ≤ h) ∧ (g ≤ 0 ↔ h ≤ 0)) := propext sameOutcome_iff

@[refl] theorem SameOutcome.refl (g : Game.{u}) : SameOutcome g g := ⟨Iff.rfl, Iff.rfl⟩

@[symm] theorem SameOutcome.symm {g h : Game.{u}} (hgh : SameOutcome g h) : SameOutcome h g :=
  ⟨hgh.1.symm, hgh.2.symm⟩

@[trans] theorem SameOutcome.trans {g h k : Game.{u}} (h₁ : SameOutcome g h)
    (h₂ : SameOutcome h k) : SameOutcome g k := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

@[simp, grind =] theorem sameOutcome_self (g : Game.{u}) : SameOutcome g g ↔ True :=
  iff_true_intro (SameOutcome.refl g)

theorem SameOutcome.zero_lt_iff {g h : Game.{u}} (hgh : SameOutcome g h) : 0 < g ↔ 0 < h := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hgh.1, hgh.2]

@[simp, grind =] theorem sameOutcome_zero_iff {g : Game.{u}} : SameOutcome g 0 ↔ g = 0 := by
  simp [sameOutcome_iff, le_antisymm_iff, and_comm]

@[simp, grind =] theorem sameOutcome_neg_iff {g h : Game.{u}} :
    SameOutcome (-g) (-h) ↔ SameOutcome g h := by
  simp only [sameOutcome_iff, neg_nonneg, neg_nonpos, and_comm]

theorem SameOutcome.neg {g h : Game.{u}} (hgh : SameOutcome g h) : SameOutcome (-g) (-h) :=
  sameOutcome_neg_iff.mpr hgh

theorem SameOutcome.of_pos {g h : Game.{u}} (hg : 0 < g) (hh : 0 < h) : SameOutcome g h :=
  ⟨iff_of_true hg.le hh.le, iff_of_false hg.not_ge hh.not_ge⟩

theorem SameOutcome.of_neg {g h : Game.{u}} (hg : g < 0) (hh : h < 0) : SameOutcome g h :=
  ⟨iff_of_false hg.not_ge hh.not_ge, iff_of_true hg.le hh.le⟩

theorem SameOutcome.of_fuzzy {g h : Game.{u}} (hg : ¬ 0 ≤ g ∧ ¬ g ≤ 0)
    (hh : ¬ 0 ≤ h ∧ ¬ h ≤ 0) : SameOutcome g h := ⟨iff_of_false hg.1 hh.1, iff_of_false hg.2 hh.2⟩

theorem SameOutcome.add_of_pos {a g h : Game.{u}} (ha : 0 < a) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    SameOutcome (a + g) (a + h) := .of_pos (lt_of_lt_of_le ha (le_add_of_nonneg_right hg))
  (lt_of_lt_of_le ha (le_add_of_nonneg_right hh))

theorem SameOutcome.add_of_neg {a g h : Game.{u}} (ha : a < 0) (hg : g ≤ 0) (hh : h ≤ 0) :
    SameOutcome (a + g) (a + h) := .of_neg (lt_of_le_of_lt (add_le_of_nonpos_right hg) ha)
  (lt_of_le_of_lt (add_le_of_nonpos_right hh) ha)

/-! ### 4. Remote-star predicates, stabilization, additivity, and minimality of `up` -/

/-- `FarStarGT g` holds when `0 < g + Game.nim m` for all sufficiently large `m : ℕ`. -/
def FarStarGT (g : Game.{u}) : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, 0 < g + Game.nim (m : Ordinal.{u})

/-- `FarStarLT g` holds when `g + Game.nim m < 0` for all sufficiently large `m : ℕ`. -/
def FarStarLT (g : Game.{u}) : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, g + Game.nim (m : Ordinal.{u}) < 0

/-- `FarStarFuzzy g` holds when `g + Game.nim m` is incomparable with `0` for all sufficiently
large `m : ℕ`. -/
def FarStarFuzzy (g : Game.{u}) : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop,
    ¬ 0 ≤ g + Game.nim (m : Ordinal.{u}) ∧ ¬ g + Game.nim (m : Ordinal.{u}) ≤ 0

theorem farStarGT_iff {g : Game.{u}} :
    FarStarGT g ↔ ∀ᶠ m : ℕ in Filter.atTop, 0 < g + Game.nim (m : Ordinal.{u}) := Iff.rfl

theorem farStarLT_iff {g : Game.{u}} :
    FarStarLT g ↔ ∀ᶠ m : ℕ in Filter.atTop, g + Game.nim (m : Ordinal.{u}) < 0 := Iff.rfl

theorem farStarFuzzy_iff {g : Game.{u}} : FarStarFuzzy g ↔ ∀ᶠ m : ℕ in Filter.atTop,
    ¬ 0 ≤ g + Game.nim (m : Ordinal.{u}) ∧ ¬ g + Game.nim (m : Ordinal.{u}) ≤ 0 := Iff.rfl

theorem farStarGT_def (g : Game.{u}) : FarStarGT g =
    ∀ᶠ m : ℕ in Filter.atTop, 0 < g + Game.nim (m : Ordinal.{u}) := propext farStarGT_iff

theorem farStarLT_def (g : Game.{u}) : FarStarLT g =
    ∀ᶠ m : ℕ in Filter.atTop, g + Game.nim (m : Ordinal.{u}) < 0 := propext farStarLT_iff

theorem farStarFuzzy_def (g : Game.{u}) : FarStarFuzzy g = ∀ᶠ m : ℕ in Filter.atTop,
    ¬ 0 ≤ g + Game.nim (m : Ordinal.{u}) ∧ ¬ g + Game.nim (m : Ordinal.{u}) ≤ 0 :=
  propext farStarFuzzy_iff

private theorem nim_le_iff_zero_le_add_nim (o : Ordinal.{u}) (g : Game.{u}) :
    nim o ≤ g ↔ 0 ≤ g + nim o := by rw [← sub_nonneg, sub_eq_add_neg, neg_nim]

private theorem le_nim_iff_add_nim_le_zero (g : Game.{u}) (o : Ordinal.{u}) :
    g ≤ nim o ↔ g + nim o ≤ 0 := by rw [← sub_nonpos, sub_eq_add_neg, neg_nim]

private theorem nim_lt_iff_zero_lt_add_nim (o : Ordinal.{u}) (g : Game.{u}) :
    nim o < g ↔ 0 < g + nim o := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, nim_le_iff_zero_le_add_nim, le_nim_iff_add_nim_le_zero]

private theorem lt_nim_iff_add_nim_lt_zero (g : Game.{u}) (o : Ordinal.{u}) :
    g < nim o ↔ g + nim o < 0 := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, le_nim_iff_add_nim_le_zero, nim_le_iff_zero_le_add_nim]

theorem FarStarGT.not_farStarLT {g : Game.{u}} (h : FarStarGT g) : ¬ FarStarLT g := fun hlt ↦
  let ⟨_, h1, h2⟩ := (h.and hlt).exists; lt_asymm h1 h2

theorem FarStarGT.not_farStarFuzzy {g : Game.{u}} (h : FarStarGT g) : ¬ FarStarFuzzy g :=
  fun hf ↦ let ⟨_, h1, h2⟩ := (h.and hf).exists; h2.1 h1.le

theorem FarStarLT.not_farStarFuzzy {g : Game.{u}} (h : FarStarLT g) : ¬ FarStarFuzzy g :=
  fun hf ↦ let ⟨_, h1, h2⟩ := (h.and hf).exists; h2.2 h1.le

theorem FarStarFuzzy.not_farStarGT {g : Game.{u}} (h : FarStarFuzzy g) : ¬ FarStarGT g :=
  fun hgt ↦ hgt.not_farStarFuzzy h

theorem FarStarFuzzy.not_farStarLT {g : Game.{u}} (h : FarStarFuzzy g) : ¬ FarStarLT g :=
  fun hlt ↦ hlt.not_farStarFuzzy h

@[simp, grind =] theorem farStarGT_neg_iff {g : Game.{u}} : FarStarGT (-g) ↔ FarStarLT g :=
  Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ by
    rw [← neg_lt_zero, neg_add_rev, neg_neg, neg_nim, add_comm])

@[simp, grind =] theorem farStarLT_neg_iff {g : Game.{u}} : FarStarLT (-g) ↔ FarStarGT g := by
  simpa only [neg_neg] using (farStarGT_neg_iff (g := -g)).symm

@[simp, grind =] theorem farStarFuzzy_neg_iff {g : Game.{u}} :
    FarStarFuzzy (-g) ↔ FarStarFuzzy g :=
  Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ by
    simp only [show ∀ a b : Game.{u}, 0 ≤ -a + b ↔ a + -b ≤ 0 from fun _ _ ↦ by
        rw [← neg_nonpos, neg_add_rev, neg_neg, add_comm],
      show ∀ a b : Game.{u}, -a + b ≤ 0 ↔ 0 ≤ a + -b from fun _ _ ↦ by
        rw [← neg_nonneg, neg_add_rev, neg_neg, add_comm], neg_nim, and_comm])

theorem farStarGT_up : FarStarGT (up : Game.{u}) := by
  refine Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
  rw [← nim_lt_iff_zero_lt_add_nim, ← mk_nim, ← mk_up, mk_lt_mk, PGame.lt_iff_le_and_lf]
  have h0up : PGame.nim (0 : Ordinal.{u}) ≤ PGame.up :=
    PGame.nim_zero_equiv.le.trans (mk_lt_mk.mp zero_lt_up).le
  let mkR {c : ℕ} (k : ℕ) (hk : k < c) := (PGame.toRightMovesNim (c : Ordinal.{u})).symm
    ⟨k, Set.mem_Iio.mpr (Nat.cast_lt.mpr hk)⟩
  have hmr {c k : ℕ} (hk : k < c) : (PGame.nim (c : Ordinal.{u})).moveRight (mkR k hk) =
      PGame.nim (k : Ordinal.{u}) := PGame.nim_moveRight _
  refine ⟨PGame.le_of_forall_lf (fun i ↦ ?_) (fun _ ↦ ?_), fun hup ↦ ?_⟩
  · rw [PGame.nim_moveLeft']
    obtain ⟨b, hbm⟩ := Ordinal.eq_natCast_of_le_natCast (PGame.toLeftMovesNim _ i).property.le
    rcases Nat.eq_zero_or_pos b with rfl | hb <;> rw [hbm]
    · exact PGame.lf_of_le_moveLeft (i := PUnit.unit) PGame.nim_zero_equiv.le
    · exact PGame.lf_of_moveRight_le (j := mkR 0 hb) (by rw [hmr hb, Nat.cast_zero]; exact h0up)
  · exact PGame.lf_of_moveRight_le (j := mkR 1 (by omega))
      (by rw [hmr (by omega), Nat.cast_one]; exact PGame.nim_one_equiv.le)
  · have hlf := PGame.lf_moveRight_of_le hup (mkR 0 (by omega))
    rw [hmr (by omega), Nat.cast_zero] at hlf; exact hlf h0up

theorem farStarLT_down : FarStarLT (down : Game.{u}) := by
  rw [← neg_up, farStarLT_neg_iff]; exact farStarGT_up

theorem farStarFuzzy_zero : FarStarFuzzy (0 : Game.{u}) :=
  Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ by
    have hne : (m : Ordinal.{u}) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    rw [zero_add, ← nim_zero]; exact ⟨not_nim_le_nim_of_ne hne.symm, not_nim_le_nim_of_ne hne⟩⟩

theorem farStarFuzzy_nim (o : Ordinal.{u}) : FarStarFuzzy (nim o) := by
  rw [farStarFuzzy_iff, Filter.eventually_atTop]
  by_cases ho : o < Ordinal.omega0
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho; refine ⟨n + 1, fun m hm ↦ ?_⟩
    have hne : ((n ^^^ m : ℕ) : Ordinal.{u}) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ by
      have h' := congrArg (n ^^^ ·) h; rw [Nat.xor_xor_cancel_left, Nat.xor_zero] at h'; omega
    rw [nim_add_nim_natCast, ← nim_zero]
    exact ⟨not_nim_le_nim_of_ne hne.symm, not_nim_le_nim_of_ne hne⟩
  · refine ⟨0, fun m _ ↦ ?_⟩
    have hne : o ≠ (m : Ordinal.{u}) := fun h ↦ ho (h ▸ Ordinal.natCast_lt_omega0 m)
    rw [← nim_le_iff_zero_le_add_nim, ← le_nim_iff_add_nim_le_zero]
    exact ⟨not_nim_le_nim_of_ne hne.symm, not_nim_le_nim_of_ne hne⟩

theorem farStarFuzzy_star : FarStarFuzzy (star : Game.{u}) := nim_one ▸ farStarFuzzy_nim 1

private theorem nat_birthday_lt {z w : PGame.{u}} [PGame.IsShort z] [PGame.IsShort w] {n : ℕ}
    (hwn : w.birthday ≤ (n : Ordinal.{u})) (hzw : z.birthday < w.birthday) :
    ∃ nz : ℕ, z.birthday ≤ (nz : Ordinal.{u}) ∧ nz < n :=
  let ⟨_, hnw⟩ := PGame.IsShort.exists_nat_birthday w
  let ⟨nz, hnz⟩ := PGame.IsShort.exists_nat_birthday z
  ⟨nz, hnz.le, lt_of_lt_of_le (Nat.cast_lt.mp (hnz ▸ hnw ▸ hzw)) (Nat.cast_le.mp (hnw ▸ hwn))⟩

private theorem farStarGT_mk_of_not_le {x : PGame.{u}} [PGame.IsShort x]
    (hnotle : ∀ k : ℕ, ¬ Game.mk x ≤ nim (k : Ordinal.{u}))
    (hmR : ∀ j : x.RightMoves,
      ∀ᶠ m : ℕ in Filter.atTop, ¬ Game.mk (x.moveRight j) ≤ nim (m : Ordinal.{u})) :
    FarStarGT (Game.mk x) := (Filter.eventually_all.mpr hmR).mono fun m hm ↦ by
  rw [← nim_lt_iff_zero_lt_add_nim, lt_iff_le_not_ge]; refine ⟨?_, hnotle m⟩
  rw [← mk_nim, mk_le_mk, PGame.le_iff_forall_lf]
  refine ⟨fun i ↦ ?_, fun j ↦ by rw [PGame.lf_iff_not_ge, ← mk_le_mk, mk_nim]; exact hm j⟩
  rw [PGame.nim_moveLeft']
  obtain ⟨b, hbm⟩ := Ordinal.eq_natCast_of_le_natCast (PGame.toLeftMovesNim _ i).property.le
  rw [hbm, PGame.lf_iff_not_ge, ← mk_le_mk, mk_nim]; exact hnotle b

private theorem stabilizes_aux : ∀ n : ℕ, ∀ x : PGame.{u}, [PGame.IsShort x] →
    x.birthday ≤ (n : Ordinal.{u}) →
    (∃ᶠ m : ℕ in Filter.atTop, 0 ≤ Game.mk x + nim (m : Ordinal.{u})) →
    FarStarGT (Game.mk x) := fun n ↦ Nat.strongRecOn n fun N ih x hx hbd hfreq ↦
  farStarGT_mk_of_not_le (fun k hxk ↦ by
    obtain ⟨m, _, hmle⟩ := Filter.frequently_atTop.mp hfreq (k + 1)
    exact not_nim_le_nim_of_ne (Nat.cast_inj.not.mpr (by omega))
      (((nim_le_iff_zero_le_add_nim _ _).mpr hmle).trans hxk)) fun j ↦ by
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨ny, hny, hlt⟩ := nat_birthday_lt hbd (PGame.birthday_moveRight_lt x j)
    have hjgt : FarStarLT (Game.mk (x.moveRight j)) := by
      rw [← farStarGT_neg_iff, ← mk_neg]
      exact @ih ny hlt (-(x.moveRight j)) inferInstance (by rw [PGame.birthday_neg]; exact hny)
        (hnot.mono fun _ hm ↦ by
          have hle := (le_nim_iff_add_nim_le_zero _ _).mp (not_not.mp hm)
          rw [← neg_nonneg, neg_add_rev, neg_nim, add_comm] at hle; simpa only [mk_neg] using hle)
    obtain ⟨m, hm1, hm2⟩ := (hfreq.and_eventually hjgt).exists
    rw [← nim_le_iff_zero_le_add_nim, ← mk_nim, mk_le_mk] at hm1
    have hlf := PGame.lf_moveRight_of_le hm1 j; rw [PGame.lf_iff_not_ge, ← mk_le_mk, mk_nim] at hlf
    exact hlf ((lt_nim_iff_add_nim_lt_zero _ _).mpr hm2).le

/-- **Remote-Star Stabilization (`GT`).** If `0 ≤ g + nim m` for infinitely many `m`, and `g` is
short, then `FarStarGT g`. -/
theorem exists_le_nim_stabilizes {g : Game.{u}} [hg : IsShort g]
    (h : ∃ᶠ m : ℕ in Filter.atTop, 0 ≤ g + nim (m : Ordinal.{u})) : FarStarGT g :=
  let ⟨x, _, hx⟩ := hg.out; let ⟨n, hn⟩ := PGame.IsShort.exists_nat_birthday x
  hx ▸ stabilizes_aux n x hn.le (hx ▸ h)

/-- **Remote-Star Stabilization (`LT`).** If `g + nim m ≤ 0` for infinitely many `m`, and `g` is
short, then `FarStarLT g`. -/
theorem exists_nim_le_stabilizes {g : Game.{u}} [hg : IsShort g]
    (h : ∃ᶠ m : ℕ in Filter.atTop, g + nim (m : Ordinal.{u}) ≤ 0) : FarStarLT g :=
  farStarGT_neg_iff.mp (@exists_le_nim_stabilizes (-g) (@instIsShortNeg g hg) (h.mono fun _ hm ↦ by
    rw [← neg_nonneg, neg_add_rev, neg_nim, add_comm] at hm; exact hm))

theorem farStarGT_iff_cofinite_nonneg {g : Game.{u}} [IsShort g] :
    FarStarGT g ↔ ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ g + nim (m : Ordinal.{u}) :=
  ⟨fun h ↦ h.mono fun _ hm ↦ hm.le, fun h ↦ exists_le_nim_stabilizes h.frequently⟩

theorem farStarLT_iff_cofinite_nonpos {g : Game.{u}} [IsShort g] :
    FarStarLT g ↔ ∀ᶠ m : ℕ in Filter.atTop, g + nim (m : Ordinal.{u}) ≤ 0 :=
  ⟨fun h ↦ h.mono fun _ hm ↦ hm.le, fun h ↦ exists_nim_le_stabilizes h.frequently⟩

/-- **Remote-Star Trichotomy.** Every short game satisfies `FarStarGT g`, `FarStarLT g`, or
`FarStarFuzzy g`. -/
theorem farStar_trichotomy (g : Game.{u}) [IsShort g] :
    FarStarGT g ∨ FarStarLT g ∨ FarStarFuzzy g := by
  by_cases h1 : ∃ᶠ m : ℕ in Filter.atTop, 0 ≤ g + nim (m : Ordinal.{u})
  · exact Or.inl (exists_le_nim_stabilizes h1)
  · by_cases h2 : ∃ᶠ m : ℕ in Filter.atTop, g + nim (m : Ordinal.{u}) ≤ 0
    · exact Or.inr (Or.inl (exists_nim_le_stabilizes h2))
    · rw [Filter.not_frequently] at h1 h2; exact Or.inr (Or.inr (h1.and h2))

/-- **Option Characterization of `FarStarGT`.** A short pre-game `x` satisfies `FarStarGT (mk x)`
iff `mk x` is never `≤ nim k` and no Right option of `x` satisfies `FarStarLT`. -/
theorem farStarGT_mk_iff {x : PGame.{u}} [hx : PGame.IsShort x] :
    FarStarGT (Game.mk x) ↔ (∀ k : ℕ, ¬ Game.mk x ≤ nim (k : Ordinal.{u})) ∧
      (∀ j : x.RightMoves, ¬ FarStarLT (Game.mk (x.moveRight j))) := by
  refine ⟨fun h ↦ ⟨fun k hxk ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hnotle, hR⟩ ↦ ?_⟩
  · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h
    have hmgt := (nim_lt_iff_zero_lt_add_nim _ _).mpr (hM (max M (k + 1)) (le_max_left _ _))
    exact not_nim_le_nim_of_ne (Nat.cast_inj.not.mpr (by omega)) (hmgt.le.trans hxk)
  · obtain ⟨m, h1, h2⟩ := (h.and hj).exists
    rw [← nim_lt_iff_zero_lt_add_nim, ← mk_nim, mk_lt_mk] at h1
    rw [← lt_nim_iff_add_nim_lt_zero, ← mk_nim, mk_lt_mk] at h2
    exact (PGame.lf_moveRight_of_le h1.le j) h2.le
  · refine farStarGT_mk_of_not_le hnotle fun j ↦ ?_
    by_contra hnot; rw [Filter.not_eventually] at hnot
    exact hR j (@exists_nim_le_stabilizes _ (isShort_mk (@PGame.IsShort.moveRight x hx j))
      (hnot.mono fun _ hm ↦ (le_nim_iff_add_nim_le_zero _ _).mp (not_not.mp hm)))

private theorem two_pow_xor_of_lt {N k : ℕ} (hk : k < 2 ^ N) : 2 ^ N ^^^ k = 2 ^ N + k :=
  (Nat.add_eq_xor_iff.mpr (by rw [Nat.two_pow_and, Nat.testBit_eq_false_of_lt hk]; rfl)).symm

private theorem xor_le_add_nat (a b : ℕ) : a ^^^ b ≤ a + b :=
  (Nat.xor_add_two_mul_land a b) ▸ Nat.le_add_right _ _

private theorem eventually_xor_of_eventually {P : ℕ → Prop} (n : ℕ)
    (h : ∀ᶠ m : ℕ in Filter.atTop, P m) : ∀ᶠ m : ℕ in Filter.atTop, P (n ^^^ m) :=
  let ⟨M, hM⟩ := Filter.eventually_atTop.mp h
  Filter.eventually_atTop.mpr ⟨M + n, fun m hm ↦ hM (n ^^^ m) (by
    have hle := xor_le_add_nat (m ^^^ n) n
    rw [Nat.xor_xor_cancel_right, Nat.xor_comm m n] at hle; omega)⟩

/-- **Global Additivity of `FarStarGT`.** If `FarStarGT g` and `FarStarGT h`, then
`0 < g + h + nim k` for every `k : ℕ`. -/
theorem FarStarGT.add_nim_pos {g h : Game.{u}} (hg : FarStarGT g) (hh : FarStarGT h) (k : ℕ) :
    0 < g + h + nim (k : Ordinal.{u}) := by
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hg
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hh
  let N := max (max M₁ M₂) (k + 1); have hpow : N < 2 ^ N := Nat.lt_two_pow_self
  have hsum : 0 < (g + nim ((2 ^ N : ℕ) : Ordinal.{u})) +
      (h + nim (((2 ^ N + k : ℕ) : Ordinal.{u}))) := by
    simpa only [zero_add] using add_lt_add
      (hM₁ (2 ^ N) ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hpow.le))
      (hM₂ (2 ^ N + k) ((le_trans (le_max_right _ _) (le_max_left _ _)).trans
        (hpow.le.trans (Nat.le_add_right _ _))))
  have hx : nim ((2 ^ N : ℕ) : Ordinal.{u}) + nim (((2 ^ N + k : ℕ) : Ordinal.{u})) = nim k := by
    rw [nim_add_nim_natCast, ← two_pow_xor_of_lt
      ((lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)).trans hpow),
      Nat.xor_xor_cancel_left]
  rwa [add_add_add_comm, hx] at hsum

theorem FarStarGT.add {g h : Game.{u}} (hg : FarStarGT g) (hh : FarStarGT h) : FarStarGT (g + h) :=
  Filter.Eventually.of_forall (hg.add_nim_pos hh)

/-- **Minimality of `Game.up`.** If `FarStarGT g`, then `Game.up - g` cannot satisfy `FarStarGT`. -/
theorem FarStarGT.not_farStarGT_up_sub {g : Game.{u}} (hg : FarStarGT g) :
    ¬ FarStarGT (up - g) := fun hsub ↦ by
  have h0 := hg.add_nim_pos hsub 1
  rw [Nat.cast_one, show g + (up - g) + nim (1 : Ordinal.{u}) = up + nim 1 by abel] at h0
  exact not_star_le_upSum_of_pos.{u} (n := 1) le_rfl
    (by simpa only [nim_one, upSum_one] using (nim_le_iff_zero_le_add_nim 1 up).mpr h0.le)

private theorem add_sub_up_aux : ∀ n : ℕ, ∀ x y : PGame.{u}, [PGame.IsShort x] → [PGame.IsShort y] →
    ∀ nx ny : ℕ, x.birthday ≤ (nx : Ordinal.{u}) → y.birthday ≤ (ny : Ordinal.{u}) →
    nx + ny ≤ n → (FarStarGT (Game.mk x) → FarStarGT (Game.mk y) →
      FarStarGT (Game.mk x + Game.mk y - up)) ∧ (¬ FarStarLT (Game.mk x) → FarStarGT (Game.mk y) →
      ¬ FarStarLT (Game.mk x + Game.mk y - up)) := fun n ↦
  Nat.strongRecOn n fun N ih x y hx hy nx ny hxbd hybd hsum ↦ ⟨fun hgx hgy ↦ by
    have hgt_sub (k : ℕ) (hle : Game.mk (x + y - PGame.up) ≤ nim (k : Ordinal.{u})) : False := by
      rw [mk_sub, mk_add, mk_up] at hle
      have h0 := add_le_add hle (le_rfl : up + nim 1 + nim (k : Ordinal.{u}) ≤ _)
      rw [show Game.mk x + Game.mk y - up + (up + nim 1 + nim (k : Ordinal.{u})) =
          Game.mk x + Game.mk y + nim ((k ^^^ 1 : ℕ) : Ordinal.{u}) by
        rw [Nat.xor_comm k 1, ← nim_add_nim_natCast, Nat.cast_one]; abel] at h0
      have h1 := (hgx.add_nim_pos hgy (k ^^^ 1)).le.trans h0
      rw [add_left_comm (nim (k : Ordinal.{u})), nim_add_self, add_zero] at h1
      exact not_star_le_upSum_of_pos.{u} (n := 1) le_rfl
        (by simpa only [nim_one, upSum_one] using (nim_le_iff_zero_le_add_nim 1 up).mpr h1)
    have hR : ∀ j : (x + y - PGame.up).RightMoves,
        ¬ FarStarLT (Game.mk ((x + y - PGame.up).moveRight j)) := by
      rw [PGame.sub_eq_add_neg, PGame.forall_rightMoves_add, PGame.forall_rightMoves_add,
        PGame.forall_rightMoves_neg]
      refine ⟨⟨fun j ↦ ?_, fun j' ↦ ?_⟩, fun _ ↦ ?_⟩
      · rw [PGame.add_moveRight_inl, PGame.add_moveRight_inl, ← PGame.sub_eq_add_neg, mk_sub,
          mk_add, mk_up]
        let ⟨nx', hnx', _⟩ := nat_birthday_lt hxbd (PGame.birthday_moveRight_lt x j)
        exact (ih _ (by omega) _ y nx' ny hnx' hybd le_rfl).2 ((farStarGT_mk_iff.mp hgx).2 j) hgy
      · rw [PGame.add_moveRight_inl, PGame.add_moveRight_inr, ← PGame.sub_eq_add_neg, mk_sub,
          mk_add, mk_up, add_comm (Game.mk x)]
        let ⟨ny', hny', _⟩ := nat_birthday_lt hybd (PGame.birthday_moveRight_lt y j')
        exact (ih _ (by omega) _ x ny' nx hny' hxbd le_rfl).2 ((farStarGT_mk_iff.mp hgy).2 j') hgx
      · rw [PGame.add_moveRight_inr, PGame.moveRight_neg, show PGame.up.moveLeft _ = 0 from rfl,
          PGame.neg_zero, mk_add, mk_add, mk_zero, add_zero]; exact (hgx.add hgy).not_farStarLT
    rw [← mk_up, ← mk_add, ← mk_sub]
    exact (@farStarGT_mk_iff (x + y - PGame.up) inferInstance).mpr ⟨hgt_sub, hR⟩,
    fun hnotLT hgy hLT ↦ by
    by_cases hex : ∃ b : ℕ, 0 ≤ Game.mk x + nim (b : Ordinal.{u})
    · obtain ⟨b, hb⟩ := hex
      have hnegx : -Game.mk x ≤ nim (b : Ordinal.{u}) := by
        simpa only [neg_nim] using neg_le_neg_iff.mpr ((nim_le_iff_zero_le_add_nim _ _).mpr hb)
      have hgt : FarStarGT (up - Game.mk x - Game.mk y) := farStarLT_neg_iff.mp (by
        rwa [show -(up - Game.mk x - Game.mk y) = Game.mk x + Game.mk y - up by abel])
      refine hgy.not_farStarGT_up_sub ((eventually_xor_of_eventually b hgt).mono fun k hk ↦ ?_)
      have hle := add_le_add hnegx (le_rfl : up - Game.mk y + nim ((b ^^^ k : ℕ) : Ordinal.{u}) ≤ _)
      rw [show -Game.mk x + (up - Game.mk y + nim ((b ^^^ k : ℕ) : Ordinal.{u})) =
          up - Game.mk x - Game.mk y + nim ((b ^^^ k : ℕ) : Ordinal.{u}) by abel,
        add_left_comm (nim (b : Ordinal.{u})), nim_add_nim_natCast, Nat.xor_xor_cancel_left] at hle
      exact hk.trans_le hle
    · push Not at hex; rw [farStarLT_iff, Filter.not_eventually] at hnotLT
      obtain ⟨i₀, hi₀⟩ := Filter.frequently_exists.mp (hnotLT.mono fun m hm ↦ by
        have hnotle : ¬ Game.mk x + nim (m : Ordinal.{u}) ≤ 0 := fun h ↦
          hm (lt_of_le_not_ge h (hex m))
        rw [← mk_nim, ← mk_add, ← mk_zero, mk_le_mk, PGame.not_le, PGame.zero_lf_iff,
          PGame.exists_leftMoves_add] at hnotle
        rcases hnotle with ⟨i, hi⟩ | ⟨i', hi'⟩
        · exact ⟨i, by rwa [PGame.add_moveLeft_inl, ← mk_le_mk, mk_zero, mk_add, mk_nim] at hi⟩
        · obtain ⟨b, hbm⟩ :=
            Ordinal.eq_natCast_of_le_natCast (PGame.toLeftMovesNim _ i').property.le
          rw [PGame.add_moveLeft_inr, PGame.nim_moveLeft', hbm, ← mk_le_mk, mk_zero, mk_add,
            mk_nim] at hi'; exact (hex b hi').elim)
      have hi₀_gt : FarStarGT (Game.mk (x.moveLeft i₀)) := @exists_le_nim_stabilizes _
        (isShort_mk (@PGame.IsShort.moveLeft x hx i₀)) hi₀
      let ⟨nx', hnx', _⟩ := nat_birthday_lt hxbd (PGame.birthday_moveLeft_lt x i₀)
      obtain ⟨m, hmL, hm_lt⟩ := ((ih _ (by omega)
        (x.moveLeft i₀) y nx' ny hnx' hybd le_rfl).1 hi₀_gt hgy |>.and hLT).exists
      have hle : Game.mk ((x + y + -PGame.up) + PGame.nim m) ≤ Game.mk 0 := by
        simpa only [mk_add, mk_neg, mk_up, mk_nim, ← sub_eq_add_neg, mk_zero] using hm_lt.le
      have hlf := PGame.moveLeft_lf_of_le (mk_le_mk.mp hle) (PGame.toLeftMovesAdd.symm
        (.inl (PGame.toLeftMovesAdd.symm (.inl (PGame.toLeftMovesAdd.symm (.inl i₀))))))
      simp only [PGame.lf_iff_not_ge, PGame.add_moveLeft_inl, ← mk_le_mk, mk_zero, mk_add, mk_neg,
        mk_up, mk_nim, ← sub_eq_add_neg] at hlf; exact hlf hmL.le⟩

/-- **Additivity with `up`-Cost for Short Games.** If `g` and `h` are short with `FarStarGT g` and
`FarStarGT h`, then `FarStarGT (g + h - Game.up)`. -/
theorem FarStarGT.add_sub_up {g h : Game.{u}} [hgS : IsShort g] [hhS : IsShort h]
    (hg : FarStarGT g) (hh : FarStarGT h) : FarStarGT (g + h - up) :=
  let ⟨x, _, hx⟩ := hgS.out; let ⟨y, _, hy⟩ := hhS.out
  let ⟨nx, hnx⟩ := PGame.IsShort.exists_nat_birthday x
  let ⟨ny, hny⟩ := PGame.IsShort.exists_nat_birthday y
  hx ▸ hy ▸ (add_sub_up_aux (nx + ny) x y nx ny hnx.le hny.le le_rfl).1
    (hx.symm ▸ hg) (hy.symm ▸ hh)

/-! ### 5. Far-star equivalence and the Fundamental Theorem of Far-Star Equivalence -/

/-- Two games `g` and `h` are *far-star equivalent* (`g ≡_★ h`) if for every short game `x`,
`g + x + nim m` and `h + x + nim m` have the same outcome for all sufficiently large `m : ℕ`. -/
def FarStarEquiv (g h : Game.{u}) : Prop :=
  ∀ x : Game.{u}, IsShort x → ∀ᶠ m : ℕ in Filter.atTop,
    SameOutcome (g + x + nim (m : Ordinal.{u})) (h + x + nim (m : Ordinal.{u}))

theorem farStarEquiv_iff {g h : Game.{u}} : FarStarEquiv g h ↔ ∀ x : Game.{u}, IsShort x →
    ∀ᶠ m : ℕ in Filter.atTop,
      SameOutcome (g + x + nim (m : Ordinal.{u})) (h + x + nim (m : Ordinal.{u})) := Iff.rfl

theorem farStarEquiv_def (g h : Game.{u}) : FarStarEquiv g h = ∀ x : Game.{u}, IsShort x →
    ∀ᶠ m : ℕ in Filter.atTop, SameOutcome (g + x + nim (m : Ordinal.{u}))
      (h + x + nim (m : Ordinal.{u})) := propext farStarEquiv_iff

@[refl] theorem FarStarEquiv.refl (g : Game.{u}) : FarStarEquiv g g :=
  fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ SameOutcome.refl _

@[symm] theorem FarStarEquiv.symm {g h : Game.{u}} (hgh : FarStarEquiv g h) :
    FarStarEquiv h g := fun x hx ↦ (hgh x hx).mono fun _ hm ↦ hm.symm

@[trans] theorem FarStarEquiv.trans {g h k : Game.{u}} (h₁ : FarStarEquiv g h)
    (h₂ : FarStarEquiv h k) :
    FarStarEquiv g k := fun x hx ↦ ((h₁ x hx).and (h₂ x hx)).mono fun _ ⟨a, b⟩ ↦ a.trans b

theorem FarStarEquiv.neg_congr {g h : Game.{u}} (hgh : FarStarEquiv g h) :
    FarStarEquiv (-g) (-h) := fun x hx ↦ (hgh (-x) (@instIsShortNeg x hx)).mono fun m hm ↦ by
  simpa only [show ∀ a b : Game.{u}, -(a + -x + b) = -a + x + -b from fun _ _ ↦ by
    rw [neg_add_rev, neg_add_rev, neg_neg]; abel, neg_nim] using hm.neg

@[simp, grind =] theorem farStarEquiv_neg_iff {g h : Game.{u}} :
    FarStarEquiv (-g) (-h) ↔ FarStarEquiv g h :=
  ⟨fun h0 ↦ by simpa only [neg_neg] using h0.neg_congr, FarStarEquiv.neg_congr⟩

theorem FarStarEquiv.add_right {g h : Game.{u}} (a : Game.{u}) [IsShort a]
    (hgh : FarStarEquiv g h) : FarStarEquiv (g + a) (h + a) := fun x _ ↦ by
  simpa only [add_assoc] using hgh (a + x) (instIsShortAdd a x)

theorem FarStarEquiv.add_left (a : Game.{u}) [IsShort a] {g h : Game.{u}}
    (hgh : FarStarEquiv g h) : FarStarEquiv (a + g) (a + h) := by
  simpa only [add_comm] using hgh.add_right a

theorem FarStarEquiv.add_congr {g₁ h₁ g₂ h₂ : Game.{u}} [IsShort h₁] [IsShort g₂]
    (h₁e : FarStarEquiv g₁ h₁) (h₂e : FarStarEquiv g₂ h₂) : FarStarEquiv (g₁ + g₂) (h₁ + h₂) :=
  (h₁e.add_right g₂).trans (h₂e.add_left h₁)

theorem FarStarEquiv.sub_congr {g₁ h₁ g₂ h₂ : Game.{u}} [IsShort h₁] [IsShort g₂]
    (h₁e : FarStarEquiv g₁ h₁) (h₂e : FarStarEquiv g₂ h₂) : FarStarEquiv (g₁ - g₂) (h₁ - h₂) :=
  h₁e.add_congr h₂e.neg_congr

/-- Every finite Nim heap is far-star equivalent to `0`. -/
theorem farStarEquiv_nim_zero (n : ℕ) : FarStarEquiv (nim (n : Ordinal.{u})) 0 := fun x _ ↦ by
  have hsame (P : Game.{u} → Prop) (hP : ∀ᶠ m : ℕ in Filter.atTop, P (x + nim (m : Ordinal.{u}))) :
      ∀ᶠ m : ℕ in Filter.atTop, P (nim (n : Ordinal.{u}) + x + nim (m : Ordinal.{u})) :=
    (eventually_xor_of_eventually n hP).mono fun m hm ↦ by
      rwa [show x + nim ((n ^^^ m : ℕ) : Ordinal.{u}) =
        nim (n : Ordinal.{u}) + x + nim (m : Ordinal.{u}) by rw [← nim_add_nim_natCast]; abel] at hm
  rcases farStar_trichotomy x with h | h | h
  · exact (h.and (hsame (0 < ·) (farStarGT_iff.mp h))).mono fun _ ⟨a, b⟩ ↦ by
      rw [zero_add]; exact .of_pos b a
  · exact (h.and (hsame (· < 0) (farStarLT_iff.mp h))).mono fun _ ⟨a, b⟩ ↦ by
      rw [zero_add]; exact .of_neg b a
  · exact (h.and (hsame (fun y ↦ ¬ 0 ≤ y ∧ ¬ y ≤ 0) (farStarFuzzy_iff.mp h))).mono
      fun _ ⟨a, b⟩ ↦ by rw [zero_add]; exact .of_fuzzy b a

theorem farStarEquiv_star_zero : FarStarEquiv (star : Game.{u}) 0 := by
  simpa only [Nat.cast_one, nim_one] using farStarEquiv_nim_zero.{u} 1

theorem not_farStarEquiv_up_zero : ¬ FarStarEquiv (up : Game.{u}) 0 := fun h ↦ by
  obtain ⟨m, hm1, hm2, hm3⟩ := ((h 0 inferInstance).and (farStarGT_up.and farStarFuzzy_zero)).exists
  simp only [add_zero, zero_add] at hm1 hm3; exact hm3.1 (hm1.zero_lt_iff.mp hm2).le

/-- **Fundamental Theorem of Far-Star Equivalence (Remote-Star Form).** Two short games `g` and
`h` are far-star equivalent iff both `up + (g - h)` and `up - (g - h)` are `FarStarGT`. -/
theorem farStarEquiv_iff_farStarGT {g h : Game.{u}} [IsShort g] [IsShort h] :
    FarStarEquiv g h ↔ FarStarGT (up + (g - h)) ∧ FarStarGT (up - (g - h)) := by
  refine ⟨fun heq ↦ ⟨((heq (up - h) (instIsShortSub up h)).and farStarGT_up).mono fun _ ⟨h1, h2⟩ ↦
      by rw [show g + (up - h) + nim _ = up + (g - h) + nim _ by abel,
        show h + (up - h) + nim _ = up + nim _ by abel] at h1; exact h1.zero_lt_iff.mpr h2,
      ((heq (up - g) (instIsShortSub up g)).and farStarGT_up).mono fun _ ⟨h1, h2⟩ ↦ by
        rw [show g + (up - g) + nim _ = up + nim _ by abel,
          show h + (up - g) + nim _ = up - (g - h) + nim _ by abel] at h1
        exact h1.zero_lt_iff.mp h2⟩,
    fun ⟨_, _⟩ x _ ↦ ?_⟩
  set a := h + x; set b := g + x
  have step {u v : Game.{u}} [IsShort u] [IsShort v] (hu : FarStarGT u)
      (huv : FarStarGT (up + (v - u))) : FarStarGT v :=
    (show u + (up + (v - u)) - up = v by abel) ▸ hu.add_sub_up huv
  have stepLT {u v : Game.{u}} [IsShort u] [IsShort v] (hu : FarStarLT u)
      (huv : FarStarGT (up + (u - v))) : FarStarLT v :=
    farStarGT_neg_iff.mp
      (step (farStarGT_neg_iff.mpr hu) (by rwa [show -v - -u = u - v by abel]))
  have hba : FarStarGT (up + (b - a)) := by rwa [show b - a = g - h by dsimp [a, b]; abel]
  have hab : FarStarGT (up + (a - b)) := by rwa [show a - b = -(g - h) by dsimp [a, b]; abel]
  rcases farStar_trichotomy a with ha | ha | ha
  · exact ((step ha hba).and ha).mono fun _ ⟨m1, m2⟩ ↦ .of_pos m1 m2
  · exact ((stepLT ha hab).and ha).mono fun _ ⟨m1, m2⟩ ↦ .of_neg m1 m2
  · rcases farStar_trichotomy b with hb | hb | hb
    · exact (ha.not_farStarGT (step hb hab)).elim
    · exact (ha.not_farStarLT (stepLT hb hba)).elim
    · exact (hb.and ha).mono fun _ ⟨m1, m2⟩ ↦ .of_fuzzy m1 m2

/-- **Fundamental Theorem of Far-Star Equivalence (Interval Form).** Two short games `g` and `h`
are far-star equivalent iff `down + nim m < g - h < up + nim m` holds for all sufficiently large
`m : ℕ`. -/
theorem farStarEquiv_iff_down_lt_sub_lt_up {g h : Game.{u}} [IsShort g] [IsShort h] :
    FarStarEquiv g h ↔ ∀ᶠ m : ℕ in Filter.atTop,
      down + nim (m : Ordinal.{u}) < g - h ∧ g - h < up + nim (m : Ordinal.{u}) := by
  rw [farStarEquiv_iff_farStarGT, farStarGT_iff, farStarGT_iff, ← Filter.eventually_and]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [show (0 < up + (g - h) + nim (m : Ordinal.{u})) =
        (0 < (g - h) - (down + nim (m : Ordinal.{u}))) from congrArg (0 < ·) (by
      rw [sub_eq_add_neg (g - h), neg_add_rev, neg_down, neg_nim]; abel), sub_pos,
    show (0 < up - (g - h) + nim (m : Ordinal.{u})) =
        (0 < (up + nim (m : Ordinal.{u})) - (g - h)) from congrArg (0 < ·) (by abel), sub_pos]

end SetTheory.Game
