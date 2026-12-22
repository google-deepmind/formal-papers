module

public import PaperLib.SetTheory.Game.PGame
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Logic.Equiv.Sum

/-!
# Disjunctive Sum and the Partially Ordered Abelian Group of Conway Games

This module constructs the disjunctive sum and difference operations on combinatorial pre-games
(`SetTheory.PGame`) and passes to the Conway-equivalence quotient `SetTheory.Game`, establishing its
nontrivial partially ordered commutative group structure:

1. **Disjunctive sum and difference on `SetTheory.PGame`**: nested structural recursion defining
   `x + y` and `x - y = x + -y`, move-index equivalences `toLeftMovesAdd` and `toRightMovesAdd`,
   and quantifier decomposition lemmas over Left and Right moves of `x + y`.
2. **Structural relabellings of addition and exact distributive negation**: canonical `Relabelling`s
   for `x + 0`, `0 + x`, `x + y` vs `y + x`, `(x + y) + z` vs `x + (y + z)`, congruence under
   `Relabelling`, and the exact pre-game tree identity `-(x + y) = -x + -y`.
3. **Monotonicity, Tweedledum–Tweedledee inverse law, and cancellation**: translation monotonicity
   of `≤`, Conway's copycat strategy proving `(-x + x).Equiv 0` and `(x - x).Equiv 0`, bidirectional
   order/equivalence/fuzziness cancellation laws, and difference-against-zero characterizations.
4. **Quotient carrier `SetTheory.Game` and partially ordered abelian group**: quotient carrier
   `Game = Quotient PGame.setoid`, canonical projection `Game.mk`, `AddCommGroup Game`,
   `PartialOrder Game`, `IsOrderedAddMonoid Game`, `Nontrivial Game` (`0 < 1`), and `Game.star` as a
   nonzero element of order `2` incomparable with `0`.

## Main declarations

- `SetTheory.PGame.add`, `SetTheory.PGame.toLeftMovesAdd`, `SetTheory.PGame.toRightMovesAdd`:
  disjunctive sum of pre-games and disjoint-union move equivalences.
- `SetTheory.PGame.Relabelling.addZero`, `SetTheory.PGame.Relabelling.zeroAdd`,
  `SetTheory.PGame.Relabelling.addComm`, `SetTheory.PGame.Relabelling.addAssoc`,
  `SetTheory.PGame.Relabelling.addCongr`, `SetTheory.PGame.neg_add`: structural relabellings of `+`
  and exact distributive negation.
- `SetTheory.PGame.add_le_add_right`, `SetTheory.PGame.neg_add_cancel_equiv`,
  `SetTheory.PGame.add_le_add_iff_right`, `SetTheory.PGame.sub_le_zero_iff`,
  `SetTheory.PGame.equiv_iff_sub_equiv_zero`: monotonicity, Tweedledum–Tweedledee inverse law, and
  order cancellation on pre-games.
- `SetTheory.Game`, `SetTheory.Game.mk`, `SetTheory.Game.star`,
  `SetTheory.Game.instAddCommGroup`, `SetTheory.Game.instPartialOrder`,
  `SetTheory.Game.instIsOrderedAddMonoid`, `SetTheory.Game.star_add_star`,
  `SetTheory.Game.exists_incomparable`: quotient of Conway games and its partially ordered abelian
  group structure.

## References

* Alexander Clow, Neil McKay, *Ordinal Sums of Numbers*, arXiv:2305.16516 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

namespace SetTheory

universe u

namespace PGame

/-! ### 1. Disjunctive sum and difference on `SetTheory.PGame` -/

/-- Disjunctive sum of two pre-games `x` and `y`, defined by nested structural recursion so that on
each turn the active player moves in either `x` or `y` while leaving the other summand unchanged. -/
def add (x y : PGame.{u}) : PGame.{u} :=
  PGame.rec (motive := fun _ ↦ PGame.{u} → PGame.{u})
    (fun xl xr _ _ ihL ihR y ↦ PGame.rec (motive := fun _ ↦ PGame.{u})
      (fun yl yr yL yR jhL jhR ↦
        let yy := mk yl yr yL yR
        mk (xl ⊕ yl) (xr ⊕ yr)
          (Sum.elim (fun i ↦ ihL i yy) (fun i' ↦ jhL i'))
          (Sum.elim (fun j ↦ ihR j yy) (fun j' ↦ jhR j'))) y) x y

/-- Disjunctive sum `+` on `PGame.{u}` given by `PGame.add`. -/
instance instAdd : Add PGame.{u} := ⟨add⟩

/-- Definitional unfolding of `+` on `PGame.{u}` as `PGame.add`. -/
theorem add_def (x y : PGame.{u}) : x + y = add x y := rfl

@[simp, grind =] theorem add_mk (xl xr : Type u) (xL : xl → PGame.{u}) (xR : xr → PGame.{u})
    (yl yr : Type u) (yL : yl → PGame.{u}) (yR : yr → PGame.{u}) :
    mk xl xr xL xR + mk yl yr yL yR =
      mk (xl ⊕ yl) (xr ⊕ yr)
        (Sum.elim (fun i ↦ xL i + mk yl yr yL yR) (fun i' ↦ mk xl xr xL xR + yL i'))
        (Sum.elim (fun j ↦ xR j + mk yl yr yL yR) (fun j' ↦ mk xl xr xL xR + yR j')) := rfl

/-- Canonical equivalence identifying Left moves of `x + y` with `x.LeftMoves ⊕ y.LeftMoves`. -/
def toLeftMovesAdd {x y : PGame.{u}} : (x + y).LeftMoves ≃ x.LeftMoves ⊕ y.LeftMoves := by
  cases x; cases y; exact _root_.Equiv.refl _

/-- Canonical equivalence identifying Right moves of `x + y` with `x.RightMoves ⊕ y.RightMoves`. -/
def toRightMovesAdd {x y : PGame.{u}} : (x + y).RightMoves ≃ x.RightMoves ⊕ y.RightMoves := by
  cases x; cases y; exact _root_.Equiv.refl _

/-- On explicit pre-game constructors, `toLeftMovesAdd` is the identity equivalence on `xl ⊕ yl`.
-/
theorem toLeftMovesAdd_mk {xl xr : Type u} {xL : xl → PGame.{u}}
    {xR : xr → PGame.{u}} {yl yr : Type u} {yL : yl → PGame.{u}} {yR : yr → PGame.{u}} :
    @toLeftMovesAdd (mk xl xr xL xR) (mk yl yr yL yR) = _root_.Equiv.refl (xl ⊕ yl) := rfl

/-- On explicit pre-game constructors, `toRightMovesAdd` is the identity equivalence on
`xr ⊕ yr`. -/
theorem toRightMovesAdd_mk {xl xr : Type u} {xL : xl → PGame.{u}}
    {xR : xr → PGame.{u}} {yl yr : Type u} {yL : yl → PGame.{u}} {yR : yr → PGame.{u}} :
    @toRightMovesAdd (mk xl xr xL xR) (mk yl yr yL yR) = _root_.Equiv.refl (xr ⊕ yr) := rfl

@[simp, grind =] theorem add_moveLeft_inl {x : PGame.{u}} (y : PGame.{u}) (i : x.LeftMoves) :
    (x + y).moveLeft (toLeftMovesAdd.symm (Sum.inl i)) = x.moveLeft i + y := by
  cases x; cases y; rfl

@[simp, grind =] theorem add_moveLeft_inr (x : PGame.{u}) {y : PGame.{u}} (i : y.LeftMoves) :
    (x + y).moveLeft (toLeftMovesAdd.symm (Sum.inr i)) = x + y.moveLeft i := by
  cases x; cases y; rfl

@[simp, grind =] theorem add_moveRight_inl {x : PGame.{u}} (y : PGame.{u}) (j : x.RightMoves) :
    (x + y).moveRight (toRightMovesAdd.symm (Sum.inl j)) = x.moveRight j + y := by
  cases x; cases y; rfl

@[simp, grind =] theorem add_moveRight_inr (x : PGame.{u}) {y : PGame.{u}} (j : y.RightMoves) :
    (x + y).moveRight (toRightMovesAdd.symm (Sum.inr j)) = x + y.moveRight j := by
  cases x; cases y; rfl

@[simp] theorem forall_leftMoves_add {x y : PGame.{u}} {P : (x + y).LeftMoves → Prop} :
    (∀ k : (x + y).LeftMoves, P k) ↔
      (∀ i : x.LeftMoves, P (toLeftMovesAdd.symm (Sum.inl i))) ∧
      (∀ i' : y.LeftMoves, P (toLeftMovesAdd.symm (Sum.inr i'))) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h _, fun i' ↦ h _⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  obtain ⟨s, rfl⟩ := toLeftMovesAdd.symm.surjective k
  cases s with
  | inl i => exact h₁ i
  | inr i' => exact h₂ i'

@[simp] theorem forall_rightMoves_add {x y : PGame.{u}} {P : (x + y).RightMoves → Prop} :
    (∀ k : (x + y).RightMoves, P k) ↔
      (∀ j : x.RightMoves, P (toRightMovesAdd.symm (Sum.inl j))) ∧
      (∀ j' : y.RightMoves, P (toRightMovesAdd.symm (Sum.inr j'))) := by
  refine ⟨fun h ↦ ⟨fun j ↦ h _, fun j' ↦ h _⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  obtain ⟨s, rfl⟩ := toRightMovesAdd.symm.surjective k
  cases s with
  | inl j => exact h₁ j
  | inr j' => exact h₂ j'

@[simp] theorem exists_leftMoves_add {x y : PGame.{u}} {P : (x + y).LeftMoves → Prop} :
    (∃ k : (x + y).LeftMoves, P k) ↔
      (∃ i : x.LeftMoves, P (toLeftMovesAdd.symm (Sum.inl i))) ∨
      (∃ i' : y.LeftMoves, P (toLeftMovesAdd.symm (Sum.inr i'))) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := toLeftMovesAdd.symm.surjective k
    cases s with
    | inl i => exact Or.inl ⟨i, hk⟩
    | inr i' => exact Or.inr ⟨i', hk⟩
  · rintro (⟨i, hi⟩ | ⟨i', hi'⟩)
    · exact ⟨_, hi⟩
    · exact ⟨_, hi'⟩

@[simp] theorem exists_rightMoves_add {x y : PGame.{u}} {P : (x + y).RightMoves → Prop} :
    (∃ k : (x + y).RightMoves, P k) ↔
      (∃ j : x.RightMoves, P (toRightMovesAdd.symm (Sum.inl j))) ∨
      (∃ j' : y.RightMoves, P (toRightMovesAdd.symm (Sum.inr j'))) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := toRightMovesAdd.symm.surjective k
    cases s with
    | inl j => exact Or.inl ⟨j, hk⟩
    | inr j' => exact Or.inr ⟨j', hk⟩
  · rintro (⟨j, hj⟩ | ⟨j', hj'⟩)
    · exact ⟨_, hj⟩
    · exact ⟨_, hj'⟩

/-- Difference operation `x - y := x + -y` on pre-games. -/
instance instSub : Sub PGame.{u} := ⟨fun x y ↦ x + -y⟩

/-- Subtraction on pre-games equals addition of the negated right operand. -/
@[grind =] theorem sub_eq_add_neg (x y : PGame.{u}) : x - y = x + -y := rfl

/-! ### 2. Structural relabellings of `+` and exact distributive negation -/

namespace Relabelling

/-- Canonical structural relabelling identifying `x + 0` with `x`. -/
def addZero : ∀ x : PGame.{u}, Relabelling (x + 0) x
  | PGame.mk xl xr xL xR =>
    mk (Equiv.sumEmpty xl PEmpty) (Equiv.sumEmpty xr PEmpty)
      (fun | Sum.inl i => addZero (xL i) | Sum.inr e => e.elim)
      (fun j ↦ addZero (xR j))

/-- Canonical structural relabelling identifying `0 + x` with `x`. -/
def zeroAdd : ∀ x : PGame.{u}, Relabelling (0 + x) x
  | PGame.mk xl xr xL xR =>
    mk (Equiv.emptySum PEmpty xl) (Equiv.emptySum PEmpty xr)
      (fun | Sum.inl e => e.elim | Sum.inr i => zeroAdd (xL i))
      (fun j ↦ zeroAdd (xR j))

/-- Canonical structural relabelling witnessing commutativity `x + y` vs `y + x`. -/
def addComm (x y : PGame.{u}) : Relabelling (x + y) (y + x) :=
  PGame.rec (motive := fun x ↦ ∀ y : PGame.{u}, Relabelling (x + y) (y + x))
    (fun xl xr xL xR ihL ihR y ↦
      PGame.rec
        (motive := fun y ↦ Relabelling (PGame.mk xl xr xL xR + y) (y + PGame.mk xl xr xL xR))
        (fun yl yr yL yR jhL jhR ↦
          mk (Equiv.sumComm xl yl) (Equiv.sumComm xr yr)
            (fun | Sum.inl i => ihL i (PGame.mk yl yr yL yR) | Sum.inr i' => jhL i')
            (fun | Sum.inl j' => jhR j' | Sum.inr j => ihR j (PGame.mk yl yr yL yR))) y) x y

/-- Canonical structural relabelling witnessing associativity `(x + y) + z` vs `x + (y + z)`. -/
def addAssoc (x y z : PGame.{u}) : Relabelling (x + y + z) (x + (y + z)) :=
  PGame.rec (motive := fun x ↦ ∀ y z : PGame.{u}, Relabelling (x + y + z) (x + (y + z)))
    (fun xl xr xL xR ihL ihR y ↦
      PGame.rec
        (motive := fun y ↦ ∀ z : PGame.{u},
          Relabelling (PGame.mk xl xr xL xR + y + z) (PGame.mk xl xr xL xR + (y + z)))
        (fun yl yr yL yR jhL jhR z ↦
          let xx := PGame.mk xl xr xL xR
          let yy := PGame.mk yl yr yL yR
          PGame.rec (motive := fun z ↦ Relabelling (xx + yy + z) (xx + (yy + z)))
            (fun zl zr zL zR khL khR ↦
              let zz := PGame.mk zl zr zL zR
              mk (Equiv.sumAssoc xl yl zl) (Equiv.sumAssoc xr yr zr)
                (fun
                  | Sum.inl (Sum.inl i) => ihL i yy zz
                  | Sum.inl (Sum.inr i') => jhL i' zz
                  | Sum.inr i'' => khL i'')
                (fun
                  | Sum.inl j => ihR j yy zz
                  | Sum.inr (Sum.inl j') => jhR j' zz
                  | Sum.inr (Sum.inr j'') => khR j'')) z) y) x y z

/-- Congruence of structural relabelling under disjunctive sum. -/
def addCongr {x₁ x₂ y₁ y₂ : PGame.{u}} (rx : Relabelling x₁ x₂) (ry : Relabelling y₁ y₂) :
    Relabelling (x₁ + y₁) (x₂ + y₂) :=
  Relabelling.rec
    (motive := fun {x₁ x₂} _ ↦ ∀ {y₁ y₂ : PGame.{u}}, Relabelling y₁ y₂ →
      Relabelling (x₁ + y₁) (x₂ + y₂))
    (fun {x₁ x₂} Lx Rx _ _ ihLx ihRx {y₁ y₂} ry ↦
      Relabelling.rec
        (motive := fun {y₁ y₂} _ ↦ Relabelling (x₁ + y₁) (x₂ + y₂))
        (fun {y₁ y₂} Ly Ry hLy hRy jhLy jhRy ↦
          let ry₀ : Relabelling y₁ y₂ := mk Ly Ry hLy hRy
          let L := toLeftMovesAdd.trans ((Equiv.sumCongr Lx Ly).trans toLeftMovesAdd.symm)
          let R := toRightMovesAdd.trans ((Equiv.sumCongr Rx Ry).trans toRightMovesAdd.symm)
          have hL_aux : ∀ s : x₁.LeftMoves ⊕ y₁.LeftMoves,
              Relabelling ((x₁ + y₁).moveLeft (toLeftMovesAdd.symm s))
                ((x₂ + y₂).moveLeft (L (toLeftMovesAdd.symm s))) := fun s ↦ by
            cases s with
            | inl i => simpa [L] using ihLx i ry₀
            | inr i' => simpa [L] using jhLy i'
          have hR_aux : ∀ s : x₂.RightMoves ⊕ y₂.RightMoves,
              Relabelling ((x₁ + y₁).moveRight (R.symm (toRightMovesAdd.symm s)))
                ((x₂ + y₂).moveRight (toRightMovesAdd.symm s)) := fun s ↦ by
            cases s with
            | inl j => simpa [R] using ihRx j ry₀
            | inr j' => simpa [R] using jhRy j'
          mk L R
            (fun k ↦ by simpa using hL_aux (toLeftMovesAdd k))
            (fun k ↦ by simpa using hR_aux (toRightMovesAdd k))) ry) rx ry

/-- Congruence of structural relabelling under pre-game subtraction. -/
def subCongr {x₁ x₂ y₁ y₂ : PGame.{u}} (rx : Relabelling x₁ x₂) (ry : Relabelling y₁ y₂) :
    Relabelling (x₁ - y₁) (x₂ - y₂) :=
  rx.addCongr ry.negCongr

end Relabelling

/-- Right zero identity for disjunctive sum up to Conway equivalence. -/
theorem add_zero_equiv (x : PGame.{u}) : (x + 0).Equiv x := (Relabelling.addZero x).equiv

/-- Left zero identity for disjunctive sum up to Conway equivalence. -/
theorem zero_add_equiv (x : PGame.{u}) : (0 + x).Equiv x := (Relabelling.zeroAdd x).equiv

/-- Commutativity of disjunctive sum up to Conway equivalence. -/
theorem add_comm_equiv (x y : PGame.{u}) : (x + y).Equiv (y + x) :=
  (Relabelling.addComm x y).equiv

/-- Associativity of disjunctive sum up to Conway equivalence. -/
theorem add_assoc_equiv (x y z : PGame.{u}) : (x + y + z).Equiv (x + (y + z)) :=
  (Relabelling.addAssoc x y z).equiv

/-- Exact tree distributivity of negation over disjunctive sum: `-(x + y) = -x + -y`. -/
@[simp, grind =] theorem neg_add (x y : PGame.{u}) : -(x + y) = -x + -y := by
  induction x generalizing y with
  | mk xl xr xL xR ihL ihR =>
    induction y with
    | mk yl yr yL yR jhL jhR =>
      simp only [add_mk, neg_mk]
      congr <;> funext k <;> cases k
      · exact ihR _ _
      · exact jhR _
      · exact ihL _ _
      · exact jhL _

/-- Exact tree identity for negated pre-game difference: `-(x - y) = -x + y`. -/
theorem neg_sub' (x y : PGame.{u}) : -(x - y) = -x + y := by
  rw [sub_eq_add_neg, neg_add, neg_neg]

/-- Canonical structural relabelling between `-(x - y)` and `y - x`. -/
def Relabelling.negSub (x y : PGame.{u}) : Relabelling (-(x - y)) (y - x) :=
  neg_sub' x y ▸ Relabelling.addComm (-x) y

/-- Negating a pre-game difference swaps operands up to Conway equivalence. -/
theorem neg_sub_equiv (x y : PGame.{u}) : (-(x - y)).Equiv (y - x) :=
  (Relabelling.negSub x y).equiv

/-! ### 3. Monotonicity, Tweedledum–Tweedledee inverse law, and cancellation -/

/-- Right translation monotonicity of disjunctive sum with respect to Conway's inequality. -/
theorem add_le_add_right {x y : PGame.{u}} (h : x ≤ y) (z : PGame.{u}) : x + z ≤ y + z := by
  suffices ∀ a b c : PGame.{u}, a ≤ b → a + c ≤ b + c from this x y z h
  intro x
  refine Subsequent.induction x fun x ihx y ↦ ?_
  refine Subsequent.induction y fun y ihy z ↦ ?_
  refine Subsequent.induction z fun z ihz hxy ↦ ?_
  rw [le_iff_forall_lf, forall_leftMoves_add, forall_rightMoves_add]
  refine ⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, ⟨fun j ↦ ?_, fun l ↦ ?_⟩⟩
  · rw [add_moveLeft_inl]
    rcases lf_iff_exists_le.mp (moveLeft_lf_of_le hxy i) with ⟨i', hi'⟩ | ⟨j, hj⟩
    · have hle := ihx _ (Subsequent.moveLeft x i) (y.moveLeft i') z hi'
      rw [← add_moveLeft_inl z i'] at hle
      exact lf_of_le_moveLeft hle
    · have hsub := (Subsequent.moveRight _ j).trans (Subsequent.moveLeft x i)
      have hle := ihx _ hsub y z hj
      rw [← add_moveRight_inl z j] at hle
      exact lf_of_moveRight_le hle
  · rw [add_moveLeft_inr]
    have hle := ihz _ (Subsequent.moveLeft z k) hxy
    rw [← add_moveLeft_inr y k] at hle
    exact lf_of_le_moveLeft hle
  · rw [add_moveRight_inl]
    rcases lf_iff_exists_le.mp (lf_moveRight_of_le hxy j) with ⟨i', hi'⟩ | ⟨j₀, hj₀⟩
    · have hsub := (Subsequent.moveLeft _ i').trans (Subsequent.moveRight y j)
      have hle := ihy _ hsub z hi'
      rw [← add_moveLeft_inl z i'] at hle
      exact lf_of_le_moveLeft hle
    · have hle := ihx _ (Subsequent.moveRight x j₀) (y.moveRight j) z hj₀
      rw [← add_moveRight_inl z j₀] at hle
      exact lf_of_moveRight_le hle
  · rw [add_moveRight_inr]
    have hle := ihz _ (Subsequent.moveRight z l) hxy
    rw [← add_moveRight_inr x l] at hle
    exact lf_of_moveRight_le hle

/-- Left translation monotonicity of disjunctive sum with respect to Conway's inequality. -/
theorem add_le_add_left {x y : PGame.{u}} (h : x ≤ y) (z : PGame.{u}) : z + x ≤ z + y :=
  ((add_comm_equiv z x).le_congr (add_comm_equiv z y)).mpr (add_le_add_right h z)

/-- Combined monotonicity of disjunctive sum in both arguments. -/
theorem add_le_add {x₁ x₂ y₁ y₂ : PGame.{u}} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    x₁ + y₁ ≤ x₂ + y₂ :=
  (add_le_add_right hx y₁).trans (add_le_add_left hy x₂)

/-- Disjunctive sum respects Conway equivalence in both arguments. -/
theorem Equiv.add_congr {x₁ x₂ y₁ y₂ : PGame.{u}} (hx : x₁.Equiv x₂) (hy : y₁.Equiv y₂) :
    (x₁ + y₁).Equiv (x₂ + y₂) :=
  equiv_iff_le_and_ge.mpr ⟨add_le_add hx.le hy.le, add_le_add hx.ge hy.ge⟩

/-- Pre-game subtraction respects Conway equivalence in both arguments. -/
theorem Equiv.sub_congr {x₁ x₂ y₁ y₂ : PGame.{u}} (hx : x₁.Equiv x₂) (hy : y₁.Equiv y₂) :
    (x₁ - y₁).Equiv (x₂ - y₂) :=
  hx.add_congr hy.neg

/-- **Tweedledum–Tweedledee Inverse Law.** For every pre-game `x`, `-x + x` is Conway-equivalent
to `0` via the mirror-move copycat strategy. -/
theorem neg_add_cancel_equiv (x : PGame.{u}) : (-x + x).Equiv 0 := by
  refine Subsequent.induction x fun x ih ↦ ?_
  rw [equiv_zero_iff, forall_leftMoves_add, forall_rightMoves_add]
  refine ⟨⟨forall_leftMoves_neg.mpr fun j ↦ ?_, fun i ↦ ?_⟩,
    ⟨forall_rightMoves_neg.mpr fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [add_moveLeft_inl, moveLeft_neg]
    have hle := (ih _ (Subsequent.moveRight x j)).le
    rw [← add_moveRight_inr (-(x.moveRight j)) j] at hle
    exact lf_of_moveRight_le hle
  · rw [add_moveLeft_inr]
    have hle := (ih _ (Subsequent.moveLeft x i)).le
    rw [← moveRight_neg x i, ← add_moveRight_inl (x.moveLeft i) (toRightMovesNeg.symm i)] at hle
    exact lf_of_moveRight_le hle
  · rw [add_moveRight_inl, moveRight_neg]
    have hge := (ih _ (Subsequent.moveLeft x i)).ge
    rw [← add_moveLeft_inr (-(x.moveLeft i)) i] at hge
    exact lf_of_le_moveLeft hge
  · rw [add_moveRight_inr]
    have hge := (ih _ (Subsequent.moveRight x j)).ge
    rw [← moveLeft_neg x j, ← add_moveLeft_inl (x.moveRight j) (toLeftMovesNeg.symm j)] at hge
    exact lf_of_le_moveLeft hge

/-- Right additive inverse law up to Conway equivalence: `(x + -x).Equiv 0`. -/
theorem add_neg_cancel_equiv (x : PGame.{u}) : (x + -x).Equiv 0 :=
  (add_comm_equiv x (-x)).trans (neg_add_cancel_equiv x)

/-- Self-subtraction is Conway-equivalent to `0`. -/
theorem sub_self_equiv (x : PGame.{u}) : (x - x).Equiv 0 := add_neg_cancel_equiv x

private theorem le_of_add_le_add_right {x y z : PGame.{u}} (h : x + z ≤ y + z) : x ≤ y := by
  have hx : x.Equiv (x + z + -z) :=
    (add_zero_equiv x).symm.trans
      ((Equiv.add_congr (Equiv.refl x) (add_neg_cancel_equiv z).symm).trans
        (add_assoc_equiv x z (-z)).symm)
  have hy : (y + z + -z).Equiv y :=
    (add_assoc_equiv y z (-z)).trans
      ((Equiv.add_congr (Equiv.refl y) (add_neg_cancel_equiv z)).trans (add_zero_equiv y))
  exact hx.le.trans ((add_le_add_right h (-z)).trans hy.le)

/-- Right order-cancellation for disjunctive sum: `x + z ≤ y + z ↔ x ≤ y`. -/
@[simp, grind =] theorem add_le_add_iff_right {x y : PGame.{u}} (z : PGame.{u}) :
    x + z ≤ y + z ↔ x ≤ y :=
  ⟨le_of_add_le_add_right, fun h ↦ add_le_add_right h z⟩

/-- Left order-cancellation for disjunctive sum: `z + x ≤ z + y ↔ x ≤ y`. -/
@[simp, grind =] theorem add_le_add_iff_left {x y : PGame.{u}} (z : PGame.{u}) :
    z + x ≤ z + y ↔ x ≤ y :=
  ((add_comm_equiv z x).le_congr (add_comm_equiv z y)).trans (add_le_add_iff_right z)

@[simp, grind =] theorem add_lf_add_iff_right {x y : PGame.{u}} (z : PGame.{u}) :
    LF (x + z) (y + z) ↔ LF x y := by
  rw [lf_iff_not_ge, lf_iff_not_ge, add_le_add_iff_right]

@[simp, grind =] theorem add_lf_add_iff_left {x y : PGame.{u}} (z : PGame.{u}) :
    LF (z + x) (z + y) ↔ LF x y := by
  rw [lf_iff_not_ge, lf_iff_not_ge, add_le_add_iff_left]

@[simp, grind =] theorem add_lt_add_iff_right {x y : PGame.{u}} (z : PGame.{u}) :
    x + z < y + z ↔ x < y := by
  rw [lt_iff_le_and_lf, lt_iff_le_and_lf, add_le_add_iff_right, add_lf_add_iff_right]

@[simp, grind =] theorem add_lt_add_iff_left {x y : PGame.{u}} (z : PGame.{u}) :
    z + x < z + y ↔ x < y := by
  rw [lt_iff_le_and_lf, lt_iff_le_and_lf, add_le_add_iff_left, add_lf_add_iff_left]

/-- Right cancellation of disjunctive sum for Conway equivalence. -/
theorem add_equiv_add_iff_right {x y : PGame.{u}} (z : PGame.{u}) :
    (x + z).Equiv (y + z) ↔ x.Equiv y := by
  rw [equiv_iff_le_and_ge, equiv_iff_le_and_ge, add_le_add_iff_right, add_le_add_iff_right]

/-- Left cancellation of disjunctive sum for Conway equivalence. -/
theorem add_equiv_add_iff_left {x y : PGame.{u}} (z : PGame.{u}) :
    (z + x).Equiv (z + y) ↔ x.Equiv y := by
  rw [equiv_iff_le_and_ge, equiv_iff_le_and_ge, add_le_add_iff_left, add_le_add_iff_left]

/-- Right invariance of fuzziness under disjunctive sum. -/
theorem add_fuzzy_add_iff_right {x y : PGame.{u}} (z : PGame.{u}) :
    (x + z).Fuzzy (y + z) ↔ x.Fuzzy y := by
  rw [fuzzy_iff_lf_and_lf, fuzzy_iff_lf_and_lf, add_lf_add_iff_right, add_lf_add_iff_right]

/-- Left invariance of fuzziness under disjunctive sum. -/
theorem add_fuzzy_add_iff_left {x y : PGame.{u}} (z : PGame.{u}) :
    (z + x).Fuzzy (z + y) ↔ x.Fuzzy y := by
  rw [fuzzy_iff_lf_and_lf, fuzzy_iff_lf_and_lf, add_lf_add_iff_left, add_lf_add_iff_left]

/-- Difference characterization of Conway's inequality: `x - y ≤ 0 ↔ x ≤ y`. -/
theorem sub_le_zero_iff {x y : PGame.{u}} : x - y ≤ 0 ↔ x ≤ y :=
  ((Equiv.refl (x - y)).le_congr (sub_self_equiv y).symm).trans (add_le_add_iff_right (-y))

/-- Nonnegativity of `x - y` is equivalent to `y ≤ x`. -/
theorem zero_le_sub_iff {x y : PGame.{u}} : 0 ≤ x - y ↔ y ≤ x :=
  ((sub_self_equiv y).symm.le_congr (Equiv.refl (x - y))).trans (add_le_add_iff_right (-y))

/-- Two pre-games are Conway-equivalent if and only if their difference is equivalent to `0`. -/
theorem equiv_iff_sub_equiv_zero {x y : PGame.{u}} : x.Equiv y ↔ (x - y).Equiv 0 := by
  rw [equiv_iff_le_and_ge, equiv_iff_le_and_ge, sub_le_zero_iff, zero_le_sub_iff]

/-- Strict negativity of `x - y` is equivalent to `x < y`. -/
theorem sub_lt_zero_iff {x y : PGame.{u}} : x - y < 0 ↔ x < y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, sub_le_zero_iff, zero_le_sub_iff]

/-- Strict positivity of `x - y` is equivalent to `y < x`. -/
theorem zero_lt_sub_iff {x y : PGame.{u}} : 0 < x - y ↔ y < x := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, zero_le_sub_iff, sub_le_zero_iff]

/-- `x - y` is fuzzy with `0` if and only if `x` is fuzzy with `y`. -/
theorem sub_fuzzy_zero_iff {x y : PGame.{u}} : (x - y).Fuzzy 0 ↔ x.Fuzzy y := by
  rw [fuzzy_iff_not_le_and_not_ge, fuzzy_iff_not_le_and_not_ge, sub_le_zero_iff, zero_le_sub_iff]

end PGame

/-! ### 4. Quotient carrier `SetTheory.Game` and partially ordered abelian group -/

/-- The quotient type of Conway games modulo Conway equivalence `PGame.setoid`. -/
def Game : Type (u + 1) := Quotient PGame.setoid.{u}

namespace Game

/-- Canonical quotient projection from a pre-game `x : PGame.{u}` to its Conway game `[x]`. -/
def mk (x : PGame.{u}) : Game.{u} := Quotient.mk PGame.setoid x

/-- Definitional unfolding of `Game.mk` as `Quotient.mk PGame.setoid`. -/
theorem mk_def (x : PGame.{u}) : mk x = Quotient.mk PGame.setoid x := rfl

/-- Quotient induction principle for `Game.{u}`. -/
@[elab_as_elim]
theorem ind {C : Game.{u} → Prop} (h : ∀ x : PGame.{u}, C (mk x)) (g : Game.{u}) : C g :=
  Quotient.ind h g

@[simp, grind =] theorem mk_eq_mk {x y : PGame.{u}} : mk x = mk y ↔ x.Equiv y :=
  Quotient.eq.trans PGame.setoid_r

/-- The zero Conway game `[0]`. -/
instance instZero : Zero Game.{u} := ⟨mk 0⟩

/-- The unit Conway game `[1]`. -/
instance instOne : One Game.{u} := ⟨mk 1⟩

/-- Default inhabitant `0` of `Game.{u}`. -/
instance instInhabited : Inhabited Game.{u} := ⟨0⟩

/-- Conway's first-player-win impartial game `* = [{0 | 0}]` in the quotient `Game.{u}`. -/
def star : Game.{u} := mk PGame.star

/-- Definitional unfolding of `Game.star` as `Game.mk PGame.star`. -/
theorem star_def : (star : Game.{u}) = mk PGame.star := rfl

/-- Disjunctive sum on `Game.{u}` descended from `PGame.add`. -/
instance instAdd : Add Game.{u} :=
  ⟨Quotient.lift₂ (fun x y ↦ mk (x + y)) fun _ _ _ _ hx hy ↦
    Quotient.sound (PGame.setoid_r.mpr (hx.add_congr hy))⟩

/-- Negation on `Game.{u}` descended from `PGame.neg`. -/
instance instNeg : Neg Game.{u} :=
  ⟨Quotient.lift (fun x ↦ mk (-x)) fun _ _ hx ↦ Quotient.sound (PGame.setoid_r.mpr hx.neg)⟩

/-- Subtraction `g - h := g + -h` on `Game.{u}`. -/
instance instSub : Sub Game.{u} := ⟨fun g h ↦ g + -h⟩

/-- Partial order relation `≤` on `Game.{u}` descended from `PGame`'s recursive inequality. -/
noncomputable instance instLE : LE Game.{u} :=
  ⟨Quotient.lift₂ (· ≤ ·) fun _ _ _ _ hx hy ↦ propext (hx.le_congr hy)⟩

@[simp, grind =] theorem mk_zero : mk (0 : PGame.{u}) = (0 : Game.{u}) := rfl

@[simp, grind =] theorem mk_one : mk (1 : PGame.{u}) = (1 : Game.{u}) := rfl

@[simp, grind =] theorem mk_star : mk (PGame.star : PGame.{u}) = star := rfl

@[simp, grind =] theorem mk_add (x y : PGame.{u}) : mk (x + y) = mk x + mk y := rfl

@[simp, grind =] theorem mk_neg (x : PGame.{u}) : mk (-x) = -mk x := rfl

@[simp, grind =] theorem mk_sub (x y : PGame.{u}) : mk (x - y) = mk x - mk y := rfl

@[simp, grind =] theorem mk_le_mk {x y : PGame.{u}} : mk x ≤ mk y ↔ x ≤ y := Iff.rfl

/-- `Game.{u}` forms an additive commutative group under disjunctive sum. -/
instance instAddCommGroup : AddCommGroup Game.{u} where
  add_assoc a b c := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    induction c using ind with | h z =>
    exact mk_eq_mk.mpr (PGame.add_assoc_equiv x y z)
  zero_add a := by
    induction a using ind with | h x =>
    exact mk_eq_mk.mpr (PGame.zero_add_equiv x)
  add_zero a := by
    induction a using ind with | h x =>
    exact mk_eq_mk.mpr (PGame.add_zero_equiv x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using ind with | h x =>
    exact mk_eq_mk.mpr (PGame.neg_add_cancel_equiv x)
  add_comm a b := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    exact mk_eq_mk.mpr (PGame.add_comm_equiv x y)

/-- Conway's recursive comparison descends to a `PartialOrder` on `Game.{u}`. -/
noncomputable instance instPartialOrder : PartialOrder Game.{u} where
  le_refl a := by
    induction a using ind with | h x =>
    exact PGame.le_refl x
  le_trans a b c := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    induction c using ind with | h z =>
    exact PGame.le_trans
  le_antisymm a b := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    intro hxy hyx
    exact mk_eq_mk.mpr (PGame.equiv_iff_le_and_ge.mpr ⟨hxy, hyx⟩)

@[simp, grind =] theorem mk_lt_mk {x y : PGame.{u}} : mk x < mk y ↔ x < y := Iff.rfl

/-- Addition on `Game.{u}` is translation-monotone with respect to `≤`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid Game.{u} where
  add_le_add_left a b hab c := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    induction c using ind with | h z =>
    exact PGame.add_le_add_right hab z

/-- The unit game `1` is strictly positive in `Game.{u}`: `0 < 1`. -/
theorem zero_lt_one : (0 : Game.{u}) < 1 := by
  rw [← mk_zero, ← mk_one, mk_lt_mk]
  exact PGame.zero_lt_one

/-- `0` and `1` are distinct elements of `Game.{u}`. -/
theorem zero_ne_one : (0 : Game.{u}) ≠ 1 := zero_lt_one.ne

/-- `Game.{u}` is nontrivial, witnessed by `0 ≠ 1`. -/
instance instNontrivial : Nontrivial Game.{u} := ⟨⟨0, 1, zero_ne_one⟩⟩

/-- `Game.star` is not `≤ 0` in `Game.{u}`. -/
theorem not_star_le_zero : ¬ (star : Game.{u}) ≤ 0 := by
  rw [← mk_star, ← mk_zero, mk_le_mk]
  exact (PGame.fuzzy_iff_not_le_and_not_ge.mp PGame.fuzzy_star_zero).1

/-- `0` is not `≤ Game.star` in `Game.{u}`. -/
theorem not_zero_le_star : ¬ (0 : Game.{u}) ≤ star := by
  rw [← mk_zero, ← mk_star, mk_le_mk]
  exact (PGame.fuzzy_iff_not_le_and_not_ge.mp PGame.fuzzy_star_zero).2

/-- `Game.star` is nonzero in `Game.{u}`. -/
theorem star_ne_zero : (star : Game.{u}) ≠ 0 := fun h ↦ not_star_le_zero h.le

/-- `Game.star` is its own additive inverse in `Game.{u}`. -/
@[simp, grind =] theorem neg_star : -(star : Game.{u}) = star := by
  rw [← mk_star, ← mk_neg, PGame.neg_star]

/-- `Game.star` has additive order `2` in `Game.{u}`: `star + star = 0`. -/
@[simp, grind =] theorem star_add_star : (star : Game.{u}) + star = 0 := by
  calc
    (star : Game.{u}) + star = -star + star := by rw [neg_star]
    _ = 0 := neg_add_cancel star

/-- Scalar multiplication witness that `Game.star` is `2`-torsion: `2 • star = 0`. -/
theorem two_nsmul_star : 2 • (star : Game.{u}) = 0 := by
  rw [succ_nsmul, one_nsmul, star_add_star]

/-- Witness that the partial order on `Game.{u}` is not linear: `star` and `0` are incomparable. -/
theorem exists_incomparable : ∃ g h : Game.{u}, ¬ g ≤ h ∧ ¬ h ≤ g :=
  ⟨star, 0, not_star_le_zero, not_zero_le_star⟩

end Game

end SetTheory
