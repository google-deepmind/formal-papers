module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.CategoryTheory.Bicategory.Monad.Basic
public import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Strict Monoidal Categories and the Walking Monad and Comonad

This module defines strict monoidal categories (`CategoryTheory.MonoidalCategory.Strict`),
establishes closure under categorical and monoidal opposites and delooping to strict
bicategories (`MonoidalSingleObj.instStrict`), proves strictness of Mathlib's augmented simplex
category (`AugmentedSimplexCategory.instMonoidalStrict`), and builds the reusable API for the
walking monad `CategoryTheory.Bicategory.WalkingMonad` and Schanuel–Street's walking comonad
`CategoryTheory.Bicategory.WalkingComonad`.

## Main declarations

* `CategoryTheory.MonoidalCategory.Strict`, `CategoryTheory.MonoidalCategory.Strict.op`,
  `CategoryTheory.MonoidalCategory.Strict.mop`,
  `CategoryTheory.MonoidalSingleObj.instStrict`: strict monoidal categories, opposite closure,
  and strict one-object bicategories.
* `AugmentedSimplexCategory.instMonoidalStrict`: strict monoidal structure on the augmented
  simplex category.
* `CategoryTheory.Bicategory.WalkingMonad`, `CategoryTheory.Bicategory.WalkingMonad.star`,
  `CategoryTheory.Bicategory.WalkingMonad.diamond`,
  `CategoryTheory.Bicategory.WalkingMonad.diamondPow`,
  `CategoryTheory.Bicategory.WalkingMonad.unit`, `CategoryTheory.Bicategory.WalkingMonad.mul`:
  walking monad bicategory, generating endomorphism, powers, unit, multiplication, and laws.
* `CategoryTheory.Bicategory.WalkingComonad`, `CategoryTheory.Bicategory.WalkingComonad.star`,
  `CategoryTheory.Bicategory.WalkingComonad.box`,
  `CategoryTheory.Bicategory.WalkingComonad.boxPow`,
  `CategoryTheory.Bicategory.WalkingComonad.counit`,
  `CategoryTheory.Bicategory.WalkingComonad.comul`:
  walking comonad bicategory, generating endomorphism, powers, counit, comultiplication,
  coherence laws, and separation witnesses.

## References

* G. A. Kavvos, Daniel Gratzer, *Under Lock and Key: A Proof System for a Multimodal Logic*,
  arXiv:2211.06217 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

universe v u

/-! ### 1. Strict Monoidal Categories -/

section StrictMonoidal

open MonoidalCategory Opposite

/-- A monoidal category is strict if its left unitors, right unitors, and associators are
equality-transport isomorphisms. -/
class MonoidalCategory.Strict (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop where
  /-- Tensoring on the left with the monoidal unit is the identity on objects. -/
  tensorUnit_tensorObj : ∀ X : C, 𝟙_ C ⊗ X = X := by cat_disch
  /-- Tensoring on the right with the monoidal unit is the identity on objects. -/
  tensorObj_tensorUnit : ∀ X : C, X ⊗ 𝟙_ C = X := by cat_disch
  /-- Tensor product of objects is strictly associative. -/
  tensorObj_assoc : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) := by cat_disch
  /-- Left unitors are given by `eqToIso`. -/
  leftUnitor_eqToIso : ∀ X : C, λ_ X = eqToIso (tensorUnit_tensorObj X) := by cat_disch
  /-- Right unitors are given by `eqToIso`. -/
  rightUnitor_eqToIso : ∀ X : C, ρ_ X = eqToIso (tensorObj_tensorUnit X) := by cat_disch
  /-- Associators are given by `eqToIso`. -/
  associator_eqToIso : ∀ X Y Z : C, α_ X Y Z = eqToIso (tensorObj_assoc X Y Z) := by cat_disch

private lemma eqToHom_unmop {C : Type u} [Category.{v} C] {X Y : MonoidalOpposite C}
    (h : X = Y) :
    (eqToHom h).unmop = eqToHom (congrArg MonoidalOpposite.unmop h) := by
  subst h
  rfl

namespace MonoidalCategory.Strict

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalCategory.Strict C]

/-- The opposite category `Cᵒᵖ` of a strict monoidal category is strict monoidal. -/
instance op : MonoidalCategory.Strict Cᵒᵖ where
  tensorUnit_tensorObj X := congrArg Opposite.op (tensorUnit_tensorObj (unop X))
  tensorObj_tensorUnit X := congrArg Opposite.op (tensorObj_tensorUnit (unop X))
  tensorObj_assoc X Y Z :=
    congrArg Opposite.op (tensorObj_assoc (unop X) (unop Y) (unop Z))
  leftUnitor_eqToIso X := by
    apply Iso.ext
    apply Quiver.Hom.unop_inj
    rw [unop_hom_leftUnitor, leftUnitor_eqToIso, eqToIso.inv, eqToIso.hom, eqToHom_unop]
  rightUnitor_eqToIso X := by
    apply Iso.ext
    apply Quiver.Hom.unop_inj
    rw [unop_hom_rightUnitor, rightUnitor_eqToIso, eqToIso.inv, eqToIso.hom, eqToHom_unop]
  associator_eqToIso X Y Z := by
    apply Iso.ext
    apply Quiver.Hom.unop_inj
    rw [unop_hom_associator, associator_eqToIso, eqToIso.inv, eqToIso.hom, eqToHom_unop]

/-- The monoidal opposite category `Cᴹᵒᵖ` of a strict monoidal category is strict monoidal. -/
instance mop : MonoidalCategory.Strict Cᴹᵒᵖ where
  tensorUnit_tensorObj X :=
    congrArg MonoidalOpposite.mop (tensorObj_tensorUnit (MonoidalOpposite.unmop X))
  tensorObj_tensorUnit X :=
    congrArg MonoidalOpposite.mop (tensorUnit_tensorObj (MonoidalOpposite.unmop X))
  tensorObj_assoc X Y Z :=
    congrArg MonoidalOpposite.mop
      (tensorObj_assoc (MonoidalOpposite.unmop Z) (MonoidalOpposite.unmop Y)
        (MonoidalOpposite.unmop X)).symm
  leftUnitor_eqToIso X := by
    apply Iso.ext
    apply MonoidalOpposite.hom_ext
    rw [unmop_hom_leftUnitor, rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom, eqToHom_unmop]
  rightUnitor_eqToIso X := by
    apply Iso.ext
    apply MonoidalOpposite.hom_ext
    rw [unmop_hom_rightUnitor, leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom, eqToHom_unmop]
  associator_eqToIso X Y Z := by
    apply Iso.ext
    apply MonoidalOpposite.hom_ext
    rw [unmop_hom_associator, associator_eqToIso, eqToIso.inv, eqToIso.hom, eqToHom_unmop]

end MonoidalCategory.Strict

/-- Promoting a strict monoidal category to a single-object bicategory yields a strict
bicategory. -/
theorem MonoidalSingleObj.instStrict {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [MonoidalCategory.Strict C] : Bicategory.Strict (MonoidalSingleObj C) where
  id_comp f := MonoidalCategory.Strict.tensorUnit_tensorObj f
  comp_id f := MonoidalCategory.Strict.tensorObj_tensorUnit f
  assoc f g h := MonoidalCategory.Strict.tensorObj_assoc f g h
  leftUnitor_eqToIso f := MonoidalCategory.Strict.leftUnitor_eqToIso f
  rightUnitor_eqToIso f := MonoidalCategory.Strict.rightUnitor_eqToIso f
  associator_eqToIso f g h := MonoidalCategory.Strict.associator_eqToIso f g h

attribute [scoped instance] MonoidalSingleObj.instStrict

end StrictMonoidal

end CategoryTheory

/-! ### 2. Strictness of the Augmented Simplex Category -/

namespace AugmentedSimplexCategory

open CategoryTheory MonoidalCategory

/-- `AugmentedSimplexCategory` is a strict monoidal category under ordinal sum. -/
instance instMonoidalStrict : MonoidalCategory.Strict AugmentedSimplexCategory where
  tensorUnit_tensorObj X := by cases X <;> rfl
  tensorObj_tensorUnit X := by cases X <;> rfl
  tensorObj_assoc X Y Z := by
    cases X <;> cases Y <;> cases Z <;> try rfl
    change WithInitial.of (SimplexCategory.mk _) = WithInitial.of (SimplexCategory.mk _)
    congr 2
    dsimp [tensorObjOf]
    omega
  leftUnitor_eqToIso X := by
    cases X <;> apply Iso.ext <;> rfl
  rightUnitor_eqToIso X := by
    cases X <;> apply Iso.ext <;> rfl
  associator_eqToIso X Y Z := by
    cases X <;> cases Y <;> cases Z <;> apply Iso.ext <;> rfl

end AugmentedSimplexCategory

/-! ### 3. Walking Monad and Walking Comonad -/

namespace CategoryTheory.Bicategory

open Opposite
open scoped CategoryTheory

/-- The walking monad bicategory $\mathbf{Mnd}$, given by promoting `AugmentedSimplexCategory`
to a strict single-object bicategory. -/
abbrev WalkingMonad := MonoidalSingleObj AugmentedSimplexCategory

/-- Schanuel–Street's walking comonad bicategory $\mathbf{Comnd}$, given by promoting
`AugmentedSimplexCategoryᵒᵖ` to a strict single-object bicategory. -/
abbrev WalkingComonad := MonoidalSingleObj AugmentedSimplexCategoryᵒᵖ

namespace WalkingMonad

/-- The unique object of `WalkingMonad`. -/
abbrev star : WalkingMonad := MonoidalSingleObj.star _

/-- The generating `1`-endomorphism `⦋0⦌` of `WalkingMonad`. -/
def diamond : star ⟶ star := WithInitial.of (SimplexCategory.mk 0)

/-- Definitional unfolding of `WalkingMonad.diamond`. -/
lemma diamond_def : diamond = WithInitial.of (SimplexCategory.mk 0) := rfl

/-- The `n`-fold horizontal power of `diamond` in `WalkingMonad`. -/
def diamondPow : ℕ → (star ⟶ star)
  | 0 => 𝟙 star
  | n + 1 => WithInitial.of (SimplexCategory.mk n)

/-- Zero power of `diamond` is the identity `1`-morphism `𝟙 star`. -/
@[simp] theorem diamondPow_zero : diamondPow 0 = 𝟙 star := rfl

/-- First power of `diamond` is `diamond`. -/
@[simp] theorem diamondPow_one : diamondPow 1 = diamond := rfl

/-- Powers of `diamond` turn addition into horizontal composition. -/
theorem diamondPow_add (a b : ℕ) : diamondPow (a + b) = diamondPow a ≫ diamondPow b := by
  cases a with
  | zero =>
    rw [Nat.zero_add, diamondPow_zero]
    cases b <;> rfl
  | succ a =>
    cases b with
    | zero => rfl
    | succ b =>
      change WithInitial.of (SimplexCategory.mk (a + 1 + b)) =
        WithInitial.of (SimplexCategory.mk (a + b + 1))
      simp only [Nat.add_right_comm]

/-- Successor power `diamondPow (n + 1)` splits on the right as `diamondPow n ≫ diamond`. -/
theorem diamondPow_succ (n : ℕ) : diamondPow (n + 1) = diamondPow n ≫ diamond :=
  diamondPow_add n 1

/-- Successor power `diamondPow (n + 1)` splits on the left as `diamond ≫ diamondPow n`. -/
theorem diamondPow_succ' (n : ℕ) : diamondPow (n + 1) = diamond ≫ diamondPow n := by
  rw [Nat.add_comm n 1, diamondPow_add 1 n, diamondPow_one]

/-- Distinct natural numbers give distinct `1`-morphisms `diamondPow n`. -/
theorem diamondPow_injective : Function.Injective diamondPow := by
  intro m n h
  cases m with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => cases h
  | succ k =>
    cases n with
    | zero => cases h
    | succ l =>
      have hk : k = l := by
        injection h with h₁
        injection h₁
      exact congrArg Nat.succ hk

/-- Equality of powers of `diamond` reduces to equality of exponents. -/
@[simp] theorem diamondPow_inj {m n : ℕ} : diamondPow m = diamondPow n ↔ m = n :=
  diamondPow_injective.eq_iff

/-- Every `1`-morphism in `WalkingMonad` is a power `diamondPow n`. -/
theorem eq_diamondPow (f : star ⟶ star) : ∃ n, f = diamondPow n := by
  cases f with
  | star => exact ⟨0, rfl⟩
  | of s => exact ⟨s.len + 1, rfl⟩

/-- Every `2`-morphism into `diamond` is unique. -/
instance instSubsingletonHomDiamond (f : star ⟶ star) : Subsingleton (f ⟶ diamond) := by
  cases f with
  | star =>
    exact inferInstanceAs
      (Subsingleton (WithInitial.star ⟶ WithInitial.of (SimplexCategory.mk 0)))
  | of x =>
    exact inferInstanceAs (Subsingleton (x ⟶ SimplexCategory.mk 0))

/-- The universal unit `2`-morphism `𝟙 star ⟶ diamond` of `WalkingMonad`. -/
def unit : 𝟙 star ⟶ diamond := WithInitial.starInitial.to (WithInitial.of (SimplexCategory.mk 0))

/-- Definitional unfolding of `WalkingMonad.unit`. -/
lemma unit_def : unit = WithInitial.starInitial.to (WithInitial.of (SimplexCategory.mk 0)) := rfl

/-- The universal multiplication `2`-morphism `diamond ≫ diamond ⟶ diamond` of `WalkingMonad`. -/
def mul : diamond ≫ diamond ⟶ diamond :=
  (SimplexCategory.mkHom (OrderHom.const _ (0 : Fin 1)) :
    SimplexCategory.mk 1 ⟶ SimplexCategory.mk 0)

/-- Definitional unfolding of `WalkingMonad.mul`. -/
lemma mul_def :
    mul = (SimplexCategory.mkHom (OrderHom.const _ (0 : Fin 1)) :
      SimplexCategory.mk 1 ⟶ SimplexCategory.mk 0) := rfl

/-- Left unit law `(unit ▷ diamond) ≫ mul = 𝟙 diamond` in `WalkingMonad`. -/
theorem unit_whiskerRight_comp_mul : (unit ▷ diamond) ≫ mul = 𝟙 diamond :=
  Subsingleton.elim _ _

/-- Right unit law `(diamond ◁ unit) ≫ mul = 𝟙 diamond` in `WalkingMonad`. -/
theorem whiskerLeft_unit_comp_mul : (diamond ◁ unit) ≫ mul = 𝟙 diamond :=
  Subsingleton.elim _ _

/-- Associativity law for `WalkingMonad.mul`. -/
theorem mul_whiskerRight_comp_mul :
    (mul ▷ diamond) ≫ mul =
      eqToHom (Bicategory.Strict.assoc diamond diamond diamond) ≫ (diamond ◁ mul) ≫ mul :=
  Subsingleton.elim _ _

/-- `WalkingMonad.diamond` is an internal monoid object (`Bicategory.Monad`) in `WalkingMonad`. -/
instance instMonObjDiamond : MonObj diamond where
  one := unit
  mul := mul
  one_mul := Subsingleton.elim _ _
  mul_one := Subsingleton.elim _ _
  mul_assoc := Subsingleton.elim _ _

/-- There are no `2`-morphisms `diamond ⟶ 𝟙 star` in `WalkingMonad`. -/
instance isEmpty_diamond_hom_id : IsEmpty (diamond ⟶ 𝟙 star) :=
  ⟨fun f ↦ WithInitial.false_of_to_star f⟩

/-- The two inclusions `unit ▷ diamond` and `diamond ◁ unit` from `diamond` into
`diamond ≫ diamond` are distinct. -/
theorem unit_whiskerRight_ne_whiskerLeft_unit :
    (unit ▷ diamond : diamond ⟶ diamond ≫ diamond) ≠
      (diamond ◁ unit : diamond ⟶ diamond ≫ diamond) := by
  intro h
  have h' : (unit ▷ diamond : WithInitial.of (SimplexCategory.mk 0) ⟶
      WithInitial.of (SimplexCategory.mk 1)) =
      (diamond ◁ unit : WithInitial.of (SimplexCategory.mk 0) ⟶
      WithInitial.of (SimplexCategory.mk 1)) := h
  have h₀ : (WithInitial.down (unit ▷ diamond : WithInitial.of (SimplexCategory.mk 0) ⟶
      WithInitial.of (SimplexCategory.mk 1))).toOrderHom 0 =
      (WithInitial.down (diamond ◁ unit : WithInitial.of (SimplexCategory.mk 0) ⟶
      WithInitial.of (SimplexCategory.mk 1))).toOrderHom 0 :=
    congrArg
      (fun f : WithInitial.of (SimplexCategory.mk 0) ⟶ WithInitial.of (SimplexCategory.mk 1) ↦
        (WithInitial.down f).toOrderHom 0) h'
  have h₁ : (WithInitial.down (unit ▷ diamond : WithInitial.of (SimplexCategory.mk 0) ⟶
      WithInitial.of (SimplexCategory.mk 1))).toOrderHom 0 = (1 : Fin 2) := rfl
  have h₂ : (WithInitial.down (diamond ◁ unit : WithInitial.of (SimplexCategory.mk 0) ⟶
      WithInitial.of (SimplexCategory.mk 1))).toOrderHom 0 = (0 : Fin 2) := rfl
  rw [h₁, h₂] at h₀
  exact Fin.zero_ne_one h₀.symm

end WalkingMonad

namespace WalkingComonad

/-- The unique object of `WalkingComonad`. -/
abbrev star : WalkingComonad := MonoidalSingleObj.star _

/-- The generating `1`-endomorphism `op ⦋0⦌` of `WalkingComonad`. -/
def box : star ⟶ star := op (WithInitial.of (SimplexCategory.mk 0))

/-- Definitional unfolding of `WalkingComonad.box`. -/
lemma box_def : box = op (WithInitial.of (SimplexCategory.mk 0)) := rfl

/-- The `n`-fold horizontal power of `box` in `WalkingComonad`. -/
def boxPow : ℕ → (star ⟶ star)
  | 0 => 𝟙 star
  | n + 1 => op (WithInitial.of (SimplexCategory.mk n))

private lemma boxPow_eq_op (n : ℕ) : boxPow n = op (WalkingMonad.diamondPow n) := by
  cases n <;> rfl

/-- Zero power of `box` is the identity `1`-morphism `𝟙 star`. -/
@[simp] theorem boxPow_zero : boxPow 0 = 𝟙 star := rfl

/-- First power of `box` is `box`. -/
@[simp] theorem boxPow_one : boxPow 1 = box := rfl

/-- Powers of `box` turn addition into horizontal composition. -/
theorem boxPow_add (a b : ℕ) : boxPow (a + b) = boxPow a ≫ boxPow b := by
  rw [boxPow_eq_op, boxPow_eq_op, boxPow_eq_op, WalkingMonad.diamondPow_add]
  rfl

/-- Successor power `boxPow (n + 1)` splits on the right as `boxPow n ≫ box`. -/
theorem boxPow_succ (n : ℕ) : boxPow (n + 1) = boxPow n ≫ box :=
  boxPow_add n 1

/-- Successor power `boxPow (n + 1)` splits on the left as `box ≫ boxPow n`. -/
theorem boxPow_succ' (n : ℕ) : boxPow (n + 1) = box ≫ boxPow n := by
  rw [Nat.add_comm n 1, boxPow_add 1 n, boxPow_one]

/-- Distinct natural numbers give distinct `1`-morphisms `boxPow n`. -/
theorem boxPow_injective : Function.Injective boxPow := by
  intro m n h
  rw [boxPow_eq_op, boxPow_eq_op] at h
  exact WalkingMonad.diamondPow_injective (congrArg unop h)

/-- Equality of powers of `box` reduces to equality of exponents. -/
@[simp] theorem boxPow_inj {m n : ℕ} : boxPow m = boxPow n ↔ m = n :=
  boxPow_injective.eq_iff

/-- Every `1`-morphism in `WalkingComonad` is a power `boxPow n`. -/
theorem eq_boxPow (f : star ⟶ star) : ∃ n, f = boxPow n := by
  rcases WalkingMonad.eq_diamondPow (Opposite.unop f) with ⟨n, hn⟩
  exact ⟨n, by rw [boxPow_eq_op, ← hn]; rfl⟩

/-- Every `2`-morphism out of `box` is unique. -/
instance instSubsingletonBoxHom (g : star ⟶ star) : Subsingleton (box ⟶ g) :=
  ⟨fun p q ↦ Quiver.Hom.unop_inj
    (@Subsingleton.elim _ (WalkingMonad.instSubsingletonHomDiamond (Opposite.unop g))
      p.unop q.unop)⟩

/-- The universal counit `2`-morphism `box ⟶ 𝟙 star`
(axiom $\mathsf{T} : \Box \Longrightarrow 1$). -/
def counit : box ⟶ 𝟙 star :=
  Quiver.Hom.op (WithInitial.starInitial.to (WithInitial.of (SimplexCategory.mk 0)))

/-- Definitional unfolding of `WalkingComonad.counit`. -/
lemma counit_def :
    counit =
      Quiver.Hom.op (WithInitial.starInitial.to (WithInitial.of (SimplexCategory.mk 0))) :=
  rfl

/-- The universal comultiplication `2`-morphism `box ⟶ box ≫ box`
(axiom $\mathsf{4} : \Box \Longrightarrow \Box^2$). -/
def comul : box ⟶ box ≫ box :=
  Quiver.Hom.op WalkingMonad.mul

/-- Definitional unfolding of `WalkingComonad.comul`. -/
lemma comul_def : comul = Quiver.Hom.op WalkingMonad.mul := rfl

/-- Left counit law `comul ≫ (counit ▷ box) = 𝟙 box` in `WalkingComonad`. -/
theorem comul_comp_counit_whiskerRight : comul ≫ (counit ▷ box) = 𝟙 box :=
  Subsingleton.elim _ _

/-- Right counit law `comul ≫ (box ◁ counit) = 𝟙 box` in `WalkingComonad`. -/
theorem comul_comp_whiskerLeft_counit : comul ≫ (box ◁ counit) = 𝟙 box :=
  Subsingleton.elim _ _

/-- Coassociativity law for `WalkingComonad.comul`. -/
theorem comul_comp_comul_whiskerRight :
    comul ≫ (comul ▷ box) =
      comul ≫ (box ◁ comul) ≫ eqToHom (Bicategory.Strict.assoc box box box).symm :=
  Subsingleton.elim _ _

/-- `WalkingComonad.box` is an internal comonoid object (`Bicategory.Comonad`) in
`WalkingComonad`. -/
instance instComonObjBox : ComonObj box where
  counit := counit
  comul := comul
  counit_comul := Subsingleton.elim _ _
  comul_counit := Subsingleton.elim _ _
  comul_assoc := Subsingleton.elim _ _

/-- There are no `2`-morphisms `𝟙 star ⟶ box` in `WalkingComonad`. -/
instance isEmpty_id_hom_box : IsEmpty (𝟙 star ⟶ box) :=
  ⟨fun f ↦ WithInitial.false_of_to_star f.unop⟩

/-- The two projections `counit ▷ box` and `box ◁ counit` from `box ≫ box` to `box` are
distinct, witnessing non-degeneracy of the walking comonad. -/
theorem counit_whiskerRight_ne_whiskerLeft_counit :
    (counit ▷ box : box ≫ box ⟶ box) ≠ (box ◁ counit : box ≫ box ⟶ box) := by
  intro h
  exact WalkingMonad.unit_whiskerRight_ne_whiskerLeft_unit (congrArg Quiver.Hom.unop h)

end WalkingComonad

end CategoryTheory.Bicategory
