/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric Monoidal Preorders from Ordered Commutative Monoids

This module equips every preordered additive commutative monoid `(M, +, 0, ≤)` satisfying
`IsOrderedAddMonoid M` with a canonical symmetric monoidal category structure on its underlying
preorder category `Preorder.smallCategory M`, characterizes lax, oplax, and strong monoidal
structures on monotone maps `OrderHom M N`, installs braided strong monoidal functor structures
on ordered additive monoid homomorphisms `f : M →+o N`, and provides concrete positive and
negative separation witnesses. All definitions and theorems are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `IsOrderedAddMonoid.Monoidal.monoidalCategoryStruct`,
  `IsOrderedAddMonoid.Monoidal.monoidalCategory`,
  `IsOrderedAddMonoid.Monoidal.braidedCategory`,
  `IsOrderedAddMonoid.Monoidal.symmetricCategory`: canonical scoped symmetric monoidal category
  structure on any ordered commutative monoid `(M, +, 0, ≤)`.
- `IsOrderedAddMonoid.Monoidal.laxMonoidalOf`,
  `IsOrderedAddMonoid.Monoidal.laxBraidedOf`,
  `IsOrderedAddMonoid.Monoidal.oplaxMonoidalOf`,
  `IsOrderedAddMonoid.Monoidal.monoidalOf`,
  `IsOrderedAddMonoid.Monoidal.braidedOf`: explicit lax, lax braided, oplax, strong, and braided
  monoidal functor constructors for monotone maps `M →o N`.
- `IsOrderedAddMonoid.Monoidal.idFunctorIso`,
  `IsOrderedAddMonoid.Monoidal.compFunctorIso`,
  `IsOrderedAddMonoid.Monoidal.natTransOfLE`: canonical identity/composition natural
  isomorphisms and pointwise-inequality natural transformations.
- `IsOrderedAddMonoid.Monoidal.functorMonoidal`,
  `IsOrderedAddMonoid.Monoidal.functorBraided`,
  `IsOrderedAddMonoid.Monoidal.instIsMonoidalIdFunctorIso`,
  `IsOrderedAddMonoid.Monoidal.instIsMonoidalCompFunctorIso`,
  `IsOrderedAddMonoid.Monoidal.instIsMonoidalNatTransOfLE`,
  `IsOrderedAddMonoid.Monoidal.orderAddMonoidIsoFunctorMonoidal`,
  `IsOrderedAddMonoid.Monoidal.orderAddMonoidIsoInverseMonoidal`: scoped braided strong monoidal
  functor instances for `f : M →+o N`, monoidal naturality instances, and functorial monoidal
  structures on ordered additive monoid equivalences `e : M ≃+o N`.
- `IsOrderedAddMonoid.Monoidal.prodNatSumHom`,
  `IsOrderedAddMonoid.Monoidal.invFstProdNatSampleHom`,
  `IsOrderedAddMonoid.Monoidal.invFstProdNatSndHom`,
  `IsOrderedAddMonoid.Monoidal.lexProdNatFstHom`,
  `IsOrderedAddMonoid.Monoidal.natShiftOrderHom`,
  `IsOrderedAddMonoid.Monoidal.natSquareOrderHom`,
  `IsOrderedAddMonoid.Monoidal.natMinOneOrderHom`: explicit monotone maps and homomorphisms used
  in positive and separating examples.

## Main results

- `IsOrderedAddMonoid.Monoidal.tensorObj_eq_add`,
  `IsOrderedAddMonoid.Monoidal.tensorUnit_eq_zero`,
  `IsOrderedAddMonoid.Monoidal.tensorHom_eq_homOfLE`,
  `IsOrderedAddMonoid.Monoidal.associator_def`,
  `IsOrderedAddMonoid.Monoidal.leftUnitor_def`,
  `IsOrderedAddMonoid.Monoidal.rightUnitor_def`,
  `IsOrderedAddMonoid.Monoidal.braiding_def`,
  `IsOrderedAddMonoid.Monoidal.whiskerLeft_le`,
  `IsOrderedAddMonoid.Monoidal.whiskerRight_le`,
  `IsOrderedAddMonoid.Monoidal.tensorHom_le`,
  `IsOrderedAddMonoid.Monoidal.associator_hom_le`,
  `IsOrderedAddMonoid.Monoidal.braiding_hom_le`,
  `IsOrderedAddMonoid.Monoidal.hom_nonempty_iff_le`,
  `IsOrderedAddMonoid.Monoidal.iso_nonempty_iff_antisymmRel`,
  `IsOrderedAddMonoid.Monoidal.iso_nonempty_iff_eq`: definitional, simplification, and
  inequality API for symmetric monoidal preorders.
- `IsOrderedAddMonoid.Monoidal.nonempty_laxMonoidal_iff`,
  `IsOrderedAddMonoid.Monoidal.nonempty_laxBraided_iff`,
  `IsOrderedAddMonoid.Monoidal.nonempty_oplaxMonoidal_iff`,
  `IsOrderedAddMonoid.Monoidal.nonempty_monoidal_iff`,
  `IsOrderedAddMonoid.Monoidal.nonempty_monoidal_iff_add`: characterization of lax, oplax, and
  strong monoidal structures on monotone maps `M →o N`.
- `OrderAddMonoidHom.toOrderHom_toFunctor_id`,
  `OrderAddMonoidHom.toOrderHom_toFunctor_comp`,
  `IsOrderedAddMonoid.Monoidal.comp_ε_eq`,
  `IsOrderedAddMonoid.Monoidal.comp_μ_eq`,
  `IsOrderedAddMonoid.Monoidal.orderAddMonoidIso_isMonoidal`: strict identity/composition
  laws and monoidal equivalence for `e : M ≃+o N`.
- `IsOrderedAddMonoid.Monoidal.nonempty_symmetricCategory_prodNat`,
  `IsOrderedAddMonoid.Monoidal.nonempty_symmetricCategory_invFstProdNat`,
  `IsOrderedAddMonoid.Monoidal.nonempty_symmetricCategory_lexProdNat`,
  `IsOrderedAddMonoid.Monoidal.isEmpty_laxMonoidal_natShiftOrderHom`,
  `IsOrderedAddMonoid.Monoidal.nonempty_laxBraided_natSquareOrderHom`,
  `IsOrderedAddMonoid.Monoidal.isEmpty_oplaxMonoidal_natSquareOrderHom`,
  `IsOrderedAddMonoid.Monoidal.nonempty_oplaxMonoidal_natMinOneOrderHom`,
  `IsOrderedAddMonoid.Monoidal.isEmpty_laxMonoidal_natMinOneOrderHom`: concrete positive and
  negative separation results.

## References

- B. Fong and D. I. Spivak, *An Invitation to Applied Category Theory: Seven Sketches in
  Compositionality*, Cambridge University Press, 2019.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`.
- S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer, 1971, `doi:10.1007/978-1-4612-9839-7`.
* David C. Norris, *Dose-Escalation Trial Protocols that Extend Naturally to Admit Titration*,
  arXiv:2507.01370 (2025) (source licensed under CC BY 4.0).

## Tags

monoidal preorder, ordered commutative monoid, symmetric monoidal category, lax monoidal functor,
oplax monoidal functor
-/

public section

universe u v w

namespace OrderAddMonoidHom

open CategoryTheory

section FunctorAPI

variable {M : Type u} [AddZeroClass M] [Preorder M]
  {N : Type v} [AddZeroClass N] [Preorder N]
  {P : Type w} [AddZeroClass P] [Preorder P]

/-- The functor `(OrderAddMonoidHom.id M).toOrderHom.toFunctor` equals the identity functor
`𝟭 M`. -/
theorem toOrderHom_toFunctor_id :
    (OrderAddMonoidHom.id M).toOrderHom.toFunctor = 𝟭 M :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Functoriality of `toOrderHom.toFunctor` on composable ordered additive monoid
homomorphisms. -/
theorem toOrderHom_toFunctor_comp (f : M →+o N) (g : N →+o P) :
    (g.comp f).toOrderHom.toFunctor =
      f.toOrderHom.toFunctor ⋙ g.toOrderHom.toFunctor :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

end FunctorAPI

end OrderAddMonoidHom

namespace IsOrderedAddMonoid.Monoidal

open CategoryTheory MonoidalCategory BraidedCategory

section CategoryStructure

variable {M : Type u} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]

/-- Monoidal category data on an ordered commutative monoid `(M, +, 0, ≤)` viewed as a preorder
category: tensor product is `+`, tensor unit is `0`, whiskering and tensoring of morphisms encode
additivity of `≤`, and the structural isomorphisms are induced by `add_assoc`, `zero_add`, and
`add_zero`. -/
scoped instance monoidalCategoryStruct : MonoidalCategoryStruct M where
  tensorObj X Y := X + Y
  whiskerLeft X _ _ f := homOfLE (add_le_add_right f.le X)
  whiskerRight f Y := homOfLE (add_le_add_left f.le Y)
  tensorHom f g := homOfLE (add_le_add f.le g.le)
  tensorUnit := 0
  associator X Y Z := eqToIso (add_assoc X Y Z)
  leftUnitor X := eqToIso (zero_add X)
  rightUnitor X := eqToIso (add_zero X)

/-- Definitional formula for `tensorObj` in `IsOrderedAddMonoid.Monoidal`. -/
theorem tensorObj_def (X Y : M) : tensorObj X Y = X + Y := rfl

/-- Tensor product of objects in an ordered commutative monoid is addition. -/
@[scoped simp]
theorem tensorObj_eq_add (X Y : M) : X ⊗ Y = X + Y := rfl

/-- Definitional formula for `tensorUnit` in `IsOrderedAddMonoid.Monoidal`. -/
theorem tensorUnit_def : tensorUnit (C := M) = (0 : M) := rfl

/-- The tensor unit in an ordered commutative monoid is `0`. -/
@[scoped simp]
theorem tensorUnit_eq_zero : (𝟙_ M : M) = 0 := rfl

/-- Definitional formula for `whiskerLeft` in `IsOrderedAddMonoid.Monoidal`. -/
theorem whiskerLeft_def (X : M) {Y₁ Y₂ : M} (f : Y₁ ⟶ Y₂) :
    X ◁ f = homOfLE (add_le_add_right f.le X) := rfl

/-- Definitional formula for `whiskerRight` in `IsOrderedAddMonoid.Monoidal`. -/
theorem whiskerRight_def {X₁ X₂ : M} (f : X₁ ⟶ X₂) (Y : M) :
    f ▷ Y = homOfLE (add_le_add_left f.le Y) := rfl

/-- Explicit `homOfLE` formula for `tensorHom` in `IsOrderedAddMonoid.Monoidal`. -/
theorem tensorHom_eq_homOfLE {X₁ Y₁ X₂ Y₂ : M} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = homOfLE (add_le_add f.le g.le) := rfl

/-- Definitional formula for the associator in `IsOrderedAddMonoid.Monoidal`. -/
theorem associator_def (X Y Z : M) : α_ X Y Z = eqToIso (add_assoc X Y Z) := rfl

/-- Definitional formula for the forward associator morphism. -/
theorem associator_hom_def (X Y Z : M) : (α_ X Y Z).hom = eqToHom (add_assoc X Y Z) := rfl

/-- Definitional formula for the inverse associator morphism. -/
theorem associator_inv_def (X Y Z : M) : (α_ X Y Z).inv = eqToHom (add_assoc X Y Z).symm := rfl

/-- Definitional formula for the left unitor in `IsOrderedAddMonoid.Monoidal`. -/
theorem leftUnitor_def (X : M) : λ_ X = eqToIso (zero_add X) := rfl

/-- Definitional formula for the forward left unitor morphism. -/
theorem leftUnitor_hom_def (X : M) : (λ_ X).hom = eqToHom (zero_add X) := rfl

/-- Definitional formula for the inverse left unitor morphism. -/
theorem leftUnitor_inv_def (X : M) : (λ_ X).inv = eqToHom (zero_add X).symm := rfl

/-- Definitional formula for the right unitor in `IsOrderedAddMonoid.Monoidal`. -/
theorem rightUnitor_def (X : M) : ρ_ X = eqToIso (add_zero X) := rfl

/-- Definitional formula for the forward right unitor morphism. -/
theorem rightUnitor_hom_def (X : M) : (ρ_ X).hom = eqToHom (add_zero X) := rfl

/-- Definitional formula for the inverse right unitor morphism. -/
theorem rightUnitor_inv_def (X : M) : (ρ_ X).inv = eqToHom (add_zero X).symm := rfl

/-- Monoidal category instance on an ordered commutative monoid `(M, +, 0, ≤)` viewed as a
preorder category. All coherence laws hold automatically by thinness of the preorder category. -/
scoped instance monoidalCategory : MonoidalCategory M where
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Braided monoidal category instance on an ordered commutative monoid `(M, +, 0, ≤)`, with
braiding induced by `add_comm`. -/
scoped instance braidedCategory : BraidedCategory M where
  braiding X Y := eqToIso (add_comm X Y)
  braiding_naturality_right _ _ _ _ := Subsingleton.elim _ _
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _

/-- Definitional formula for the braiding in `IsOrderedAddMonoid.Monoidal`. -/
theorem braiding_def (X Y : M) : β_ X Y = eqToIso (add_comm X Y) := rfl

/-- Definitional formula for the forward braiding morphism. -/
theorem braiding_hom_def (X Y : M) : (β_ X Y).hom = eqToHom (add_comm X Y) := rfl

/-- Definitional formula for the inverse braiding morphism. -/
theorem braiding_inv_def (X Y : M) : (β_ X Y).inv = eqToHom (add_comm X Y).symm := rfl

/-- Symmetric monoidal category instance on an ordered commutative monoid `(M, +, 0, ≤)`. -/
scoped instance symmetricCategory : SymmetricCategory M where
  symmetry _ _ := Subsingleton.elim _ _

/-- Left whiskering inequality `(X ⊗ Y₁) ≤ (X ⊗ Y₂)` witnessed by `X ◁ f`. -/
theorem whiskerLeft_le (X : M) {Y₁ Y₂ : M} (f : Y₁ ⟶ Y₂) : X ⊗ Y₁ ≤ X ⊗ Y₂ :=
  (X ◁ f).le

/-- Right whiskering inequality `(X₁ ⊗ Y) ≤ (X₂ ⊗ Y)` witnessed by `f ▷ Y`. -/
theorem whiskerRight_le {X₁ X₂ : M} (f : X₁ ⟶ X₂) (Y : M) : X₁ ⊗ Y ≤ X₂ ⊗ Y :=
  (f ▷ Y).le

/-- Tensor product inequality `(X₁ ⊗ X₂) ≤ (Y₁ ⊗ Y₂)` witnessed by `f ⊗ₘ g`. -/
theorem tensorHom_le {X₁ Y₁ X₂ Y₂ : M} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : X₁ ⊗ X₂ ≤ Y₁ ⊗ Y₂ :=
  (f ⊗ₘ g).le

/-- Associator forward inequality `(X ⊗ Y) ⊗ Z ≤ X ⊗ (Y ⊗ Z)`. -/
theorem associator_hom_le (X Y Z : M) : (X ⊗ Y) ⊗ Z ≤ X ⊗ (Y ⊗ Z) :=
  (α_ X Y Z).hom.le

/-- Associator inverse inequality `X ⊗ (Y ⊗ Z) ≤ (X ⊗ Y) ⊗ Z`. -/
theorem associator_inv_le (X Y Z : M) : X ⊗ (Y ⊗ Z) ≤ (X ⊗ Y) ⊗ Z :=
  (α_ X Y Z).inv.le

/-- Left unitor forward inequality `𝟙_ M ⊗ X ≤ X`. -/
theorem leftUnitor_hom_le (X : M) : 𝟙_ M ⊗ X ≤ X :=
  (λ_ X).hom.le

/-- Left unitor inverse inequality `X ≤ 𝟙_ M ⊗ X`. -/
theorem leftUnitor_inv_le (X : M) : X ≤ 𝟙_ M ⊗ X :=
  (λ_ X).inv.le

/-- Right unitor forward inequality `X ⊗ 𝟙_ M ≤ X`. -/
theorem rightUnitor_hom_le (X : M) : X ⊗ 𝟙_ M ≤ X :=
  (ρ_ X).hom.le

/-- Right unitor inverse inequality `X ≤ X ⊗ 𝟙_ M`. -/
theorem rightUnitor_inv_le (X : M) : X ≤ X ⊗ 𝟙_ M :=
  (ρ_ X).inv.le

/-- Braiding forward inequality `X ⊗ Y ≤ Y ⊗ X`. -/
theorem braiding_hom_le (X Y : M) : X ⊗ Y ≤ Y ⊗ X :=
  (β_ X Y).hom.le

/-- Braiding inverse inequality `Y ⊗ X ≤ X ⊗ Y`. -/
theorem braiding_inv_le (X Y : M) : Y ⊗ X ≤ X ⊗ Y :=
  (β_ X Y).inv.le

end CategoryStructure

section PreorderHomIso

/-- A hom-set `X ⟶ Y` in a preorder `M` is nonempty if and only if `X ≤ Y`. -/
@[scoped simp]
theorem hom_nonempty_iff_le {M : Type u} [Preorder M] (X Y : M) : Nonempty (X ⟶ Y) ↔ X ≤ Y :=
  ⟨fun ⟨f⟩ ↦ f.le, fun h ↦ ⟨homOfLE h⟩⟩

/-- Two objects `X, Y : M` are isomorphic in the preorder category `M` if and only if `X ≤ Y` and
`Y ≤ X`. -/
theorem iso_nonempty_iff_antisymmRel {M : Type u} [Preorder M] (X Y : M) :
    Nonempty (X ≅ Y) ↔ AntisymmRel (· ≤ ·) X Y :=
  ⟨fun ⟨e⟩ ↦ ⟨e.hom.le, e.inv.le⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨{ hom := homOfLE h₁, inv := homOfLE h₂ }⟩⟩

/-- In a partially ordered set, two objects `X, Y` are isomorphic if and only if they are equal. -/
theorem iso_nonempty_iff_eq {N : Type u} [PartialOrder N] (X Y : N) :
    Nonempty (X ≅ Y) ↔ X = Y := by
  rw [iso_nonempty_iff_antisymmRel]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

end PreorderHomIso

section MonotoneFunctorCharacterization

variable {M : Type u} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
  {N : Type v} [AddCommMonoid N] [Preorder N] [IsOrderedAddMonoid N]

/-- Construct a `Functor.LaxMonoidal` structure on `g.toFunctor` for a monotone map `g : M →o N`
satisfying `0 ≤ g 0` and `∀ x y, g x + g y ≤ g (x + y)`. -/
@[expose, implicit_reducible]
def laxMonoidalOf (g : M →o N) (h0 : 0 ≤ g 0) (hadd : ∀ x y, g x + g y ≤ g (x + y)) :
    g.toFunctor.LaxMonoidal where
  ε := homOfLE h0
  μ x y := homOfLE (hadd x y)
  μ_natural_left _ _ := Subsingleton.elim _ _
  μ_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _

/-- Construct a `Functor.LaxBraided` structure on `g.toFunctor` for a monotone map `g : M →o N`
satisfying `0 ≤ g 0` and `∀ x y, g x + g y ≤ g (x + y)`. -/
@[expose, implicit_reducible]
def laxBraidedOf (g : M →o N) (h0 : 0 ≤ g 0) (hadd : ∀ x y, g x + g y ≤ g (x + y)) :
    g.toFunctor.LaxBraided where
  toLaxMonoidal := laxMonoidalOf g h0 hadd
  braided _ _ := Subsingleton.elim _ _

/-- Construct a `Functor.OplaxMonoidal` structure on `g.toFunctor` for a monotone map `g : M →o N`
satisfying `g 0 ≤ 0` and `∀ x y, g (x + y) ≤ g x + g y`. -/
@[expose, implicit_reducible]
def oplaxMonoidalOf (g : M →o N) (h0 : g 0 ≤ 0) (hadd : ∀ x y, g (x + y) ≤ g x + g y) :
    g.toFunctor.OplaxMonoidal where
  η := homOfLE h0
  δ x y := homOfLE (hadd x y)
  δ_natural_left _ _ := Subsingleton.elim _ _
  δ_natural_right _ _ := Subsingleton.elim _ _
  oplax_associativity _ _ _ := Subsingleton.elim _ _
  oplax_left_unitality _ := Subsingleton.elim _ _
  oplax_right_unitality _ := Subsingleton.elim _ _

/-- Construct a `Functor.Monoidal` structure on `g.toFunctor` for a monotone map `g : M →o N`
preserving `0` and `+` up to mutual inequalities. -/
@[expose, implicit_reducible]
def monoidalOf (g : M →o N) (h0₁ : 0 ≤ g 0) (h0₂ : g 0 ≤ 0)
    (hadd₁ : ∀ x y, g x + g y ≤ g (x + y)) (hadd₂ : ∀ x y, g (x + y) ≤ g x + g y) :
    g.toFunctor.Monoidal where
  toLaxMonoidal := laxMonoidalOf g h0₁ hadd₁
  toOplaxMonoidal := oplaxMonoidalOf g h0₂ hadd₂
  ε_η := Subsingleton.elim _ _
  η_ε := Subsingleton.elim _ _
  μ_δ _ _ := Subsingleton.elim _ _
  δ_μ _ _ := Subsingleton.elim _ _

/-- Construct a `Functor.Braided` structure on `g.toFunctor` for a monotone map `g : M →o N`
preserving `0` and `+` up to mutual inequalities. -/
@[expose, implicit_reducible]
def braidedOf (g : M →o N) (h0₁ : 0 ≤ g 0) (h0₂ : g 0 ≤ 0)
    (hadd₁ : ∀ x y, g x + g y ≤ g (x + y)) (hadd₂ : ∀ x y, g (x + y) ≤ g x + g y) :
    g.toFunctor.Braided where
  toMonoidal := monoidalOf g h0₁ h0₂ hadd₁ hadd₂
  braided _ _ := Subsingleton.elim _ _

/-- For a monotone map `g : M →o N`, the induced functor `g.toFunctor : M ⥤ N` admits a lax
monoidal structure if and only if `0 ≤ g 0` and `∀ x y, g x + g y ≤ g (x + y)`. -/
theorem nonempty_laxMonoidal_iff (g : M →o N) :
    Nonempty g.toFunctor.LaxMonoidal ↔ 0 ≤ g 0 ∧ ∀ x y, g x + g y ≤ g (x + y) := by
  constructor
  · rintro ⟨hF⟩
    exact ⟨hF.ε.le, fun x y ↦ (hF.μ x y).le⟩
  · rintro ⟨h0, hadd⟩
    exact ⟨laxMonoidalOf g h0 hadd⟩

/-- For a monotone map `g : M →o N`, the induced functor `g.toFunctor : M ⥤ N` admits a lax
braided structure if and only if `0 ≤ g 0` and `∀ x y, g x + g y ≤ g (x + y)`. -/
theorem nonempty_laxBraided_iff (g : M →o N) :
    Nonempty g.toFunctor.LaxBraided ↔ 0 ≤ g 0 ∧ ∀ x y, g x + g y ≤ g (x + y) := by
  constructor
  · rintro ⟨hF⟩
    exact ⟨hF.toLaxMonoidal.ε.le, fun x y ↦ (hF.toLaxMonoidal.μ x y).le⟩
  · rintro ⟨h0, hadd⟩
    exact ⟨laxBraidedOf g h0 hadd⟩

/-- For a monotone map `g : M →o N`, the induced functor `g.toFunctor : M ⥤ N` admits an oplax
monoidal structure if and only if `g 0 ≤ 0` and `∀ x y, g (x + y) ≤ g x + g y`. -/
theorem nonempty_oplaxMonoidal_iff (g : M →o N) :
    Nonempty g.toFunctor.OplaxMonoidal ↔ g 0 ≤ 0 ∧ ∀ x y, g (x + y) ≤ g x + g y := by
  constructor
  · rintro ⟨hF⟩
    exact ⟨hF.η.le, fun x y ↦ (hF.δ x y).le⟩
  · rintro ⟨h0, hadd⟩
    exact ⟨oplaxMonoidalOf g h0 hadd⟩

/-- For a monotone map `g : M →o N`, the induced functor `g.toFunctor : M ⥤ N` admits a strong
monoidal structure if and only if `0` and `+` are preserved up to mutual inequalities. -/
theorem nonempty_monoidal_iff (g : M →o N) :
    Nonempty g.toFunctor.Monoidal ↔
      (0 ≤ g 0 ∧ g 0 ≤ 0) ∧ ∀ x y, g x + g y ≤ g (x + y) ∧ g (x + y) ≤ g x + g y := by
  constructor
  · rintro ⟨hF⟩
    exact ⟨⟨hF.ε.le, hF.η.le⟩, fun x y ↦ ⟨(hF.μ x y).le, (hF.δ x y).le⟩⟩
  · rintro ⟨⟨h0₁, h0₂⟩, hadd⟩
    exact ⟨monoidalOf g h0₁ h0₂ (fun x y ↦ (hadd x y).1) (fun x y ↦ (hadd x y).2)⟩

/-- When the codomain `P` is a partially ordered commutative monoid, a monotone map `g : M →o P`
induces a strong monoidal functor if and only if `g 0 = 0` and `∀ x y, g (x + y) = g x + g y`. -/
theorem nonempty_monoidal_iff_add {P : Type v} [AddCommMonoid P] [PartialOrder P]
    [IsOrderedAddMonoid P] (g : M →o P) :
    Nonempty g.toFunctor.Monoidal ↔ g 0 = 0 ∧ ∀ x y, g (x + y) = g x + g y := by
  rw [nonempty_monoidal_iff]
  constructor
  · rintro ⟨⟨h0₁, h0₂⟩, hadd⟩
    exact ⟨le_antisymm h0₂ h0₁, fun x y ↦ le_antisymm (hadd x y).2 (hadd x y).1⟩
  · rintro ⟨h0, hadd⟩
    exact ⟨⟨h0.symm.le, h0.le⟩, fun x y ↦ ⟨(hadd x y).symm.le, (hadd x y).le⟩⟩

end MonotoneFunctorCharacterization

section NaturalIsoDefinitions

variable (M : Type u) [AddZeroClass M] [Preorder M]

/-- Canonical natural isomorphism `(OrderAddMonoidHom.id M).toOrderHom.toFunctor ≅ 𝟭 M`. -/
@[expose]
def idFunctorIso : (OrderAddMonoidHom.id M).toOrderHom.toFunctor ≅ 𝟭 M :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)

/-- Definitional formula for the components of `idFunctorIso M`. -/
@[simp]
theorem idFunctorIso_hom_app (X : M) : (idFunctorIso M).hom.app X = 𝟙 X := rfl

/-- Definitional formula for the inverse components of `idFunctorIso M`. -/
@[simp]
theorem idFunctorIso_inv_app (X : M) : (idFunctorIso M).inv.app X = 𝟙 X := rfl

variable {M} {N : Type v} [AddZeroClass N] [Preorder N]
  {P : Type w} [AddZeroClass P] [Preorder P]

/-- Canonical natural isomorphism
`f.toOrderHom.toFunctor ⋙ g.toOrderHom.toFunctor ≅ (g.comp f).toOrderHom.toFunctor`. -/
@[expose]
def compFunctorIso (f : M →+o N) (g : N →+o P) :
    f.toOrderHom.toFunctor ⋙ g.toOrderHom.toFunctor ≅ (g.comp f).toOrderHom.toFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)

/-- Definitional formula for the components of `compFunctorIso f g`. -/
@[simp]
theorem compFunctorIso_hom_app (f : M →+o N) (g : N →+o P) (X : M) :
    (compFunctorIso f g).hom.app X = 𝟙 (g (f X)) := rfl

/-- Definitional formula for the inverse components of `compFunctorIso f g`. -/
@[simp]
theorem compFunctorIso_inv_app (f : M →+o N) (g : N →+o P) (X : M) :
    (compFunctorIso f g).inv.app X = 𝟙 (g (f X)) := rfl

/-- Any pointwise inequality `∀ x, f₁ x ≤ f₂ x` between ordered additive monoid homomorphisms
induces a natural transformation `f₁.toOrderHom.toFunctor ⟶ f₂.toOrderHom.toFunctor`. -/
@[expose]
def natTransOfLE {f₁ f₂ : M →+o N} (h : ∀ x, f₁ x ≤ f₂ x) :
    f₁.toOrderHom.toFunctor ⟶ f₂.toOrderHom.toFunctor where
  app X := homOfLE (h X)
  naturality _ _ _ := Subsingleton.elim _ _

/-- Definitional formula for components of `natTransOfLE`. -/
theorem natTransOfLE_app {f₁ f₂ : M →+o N} (h : ∀ x, f₁ x ≤ f₂ x) (X : M) :
    (natTransOfLE h).app X = homOfLE (h X) := rfl

/-- Object action of `f.toOrderHom.toFunctor` for `f : M →+o N`. -/
theorem functor_obj_eq (f : M →+o N) (X : M) : f.toOrderHom.toFunctor.obj X = f X := rfl

end NaturalIsoDefinitions

section MonoidalFunctors

open scoped IsOrderedAddMonoid.Monoidal

variable {M : Type u} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
  {N : Type v} [AddCommMonoid N] [Preorder N] [IsOrderedAddMonoid N]
  {P : Type w} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]

/-- An ordered additive monoid homomorphism `f : M →+o N` induces a strong monoidal functor
`f.toOrderHom.toFunctor : M ⥤ N`. -/
scoped instance functorMonoidal (f : M →+o N) : f.toOrderHom.toFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (map_zero f).symm
      μIso := fun X Y ↦ eqToIso (map_add f X Y).symm
      μIso_hom_natural_left := fun _ _ ↦ Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ ↦ Subsingleton.elim _ _
      associativity := fun _ _ _ ↦ Subsingleton.elim _ _
      left_unitality := fun _ ↦ Subsingleton.elim _ _
      right_unitality := fun _ ↦ Subsingleton.elim _ _ }

/-- An ordered additive monoid homomorphism `f : M →+o N` induces a braided (and hence lax
braided) functor `f.toOrderHom.toFunctor : M ⥤ N`. -/
scoped instance functorBraided (f : M →+o N) : f.toOrderHom.toFunctor.Braided where
  braided _ _ := Subsingleton.elim _ _

/-- Definitional formula for the unit morphism `ε` of `f.toOrderHom.toFunctor`. -/
theorem functor_ε_def (f : M →+o N) :
    Functor.LaxMonoidal.ε f.toOrderHom.toFunctor = eqToHom (map_zero f).symm := rfl

/-- Definitional formula for the counit morphism `η` of `f.toOrderHom.toFunctor`. -/
theorem functor_η_def (f : M →+o N) :
    Functor.OplaxMonoidal.η f.toOrderHom.toFunctor = eqToHom (map_zero f) := rfl

/-- Definitional formula for the tensorator `μ` of `f.toOrderHom.toFunctor`. -/
theorem functor_μ_def (f : M →+o N) (X Y : M) :
    Functor.LaxMonoidal.μ f.toOrderHom.toFunctor X Y = eqToHom (map_add f X Y).symm := rfl

/-- Definitional formula for the cotensorator `δ` of `f.toOrderHom.toFunctor`. -/
theorem functor_δ_def (f : M →+o N) (X Y : M) :
    Functor.OplaxMonoidal.δ f.toOrderHom.toFunctor X Y = eqToHom (map_add f X Y) := rfl

/-- `idFunctorIso M` is a monoidal natural isomorphism. -/
scoped instance instIsMonoidalIdFunctorIso : NatTrans.IsMonoidal (idFunctorIso M).hom where
  unit := Subsingleton.elim _ _
  tensor _ _ := Subsingleton.elim _ _

/-- `compFunctorIso f g` is a monoidal natural isomorphism. -/
scoped instance instIsMonoidalCompFunctorIso (f : M →+o N) (g : N →+o P) :
    NatTrans.IsMonoidal (compFunctorIso f g).hom where
  unit := Subsingleton.elim _ _
  tensor _ _ := Subsingleton.elim _ _

/-- The composite tensor unit morphism of `f.toOrderHom.toFunctor ⋙ g.toOrderHom.toFunctor`
coincides with that of `(g.comp f).toOrderHom.toFunctor`. -/
theorem comp_ε_eq (f : M →+o N) (g : N →+o P) :
    Functor.LaxMonoidal.ε (f.toOrderHom.toFunctor ⋙ g.toOrderHom.toFunctor) =
      Functor.LaxMonoidal.ε (g.comp f).toOrderHom.toFunctor :=
  Subsingleton.elim _ _

/-- The composite tensorator of `f.toOrderHom.toFunctor ⋙ g.toOrderHom.toFunctor` coincides with
that of `(g.comp f).toOrderHom.toFunctor`. -/
theorem comp_μ_eq (f : M →+o N) (g : N →+o P) (X Y : M) :
    Functor.LaxMonoidal.μ (f.toOrderHom.toFunctor ⋙ g.toOrderHom.toFunctor) X Y =
      Functor.LaxMonoidal.μ (g.comp f).toOrderHom.toFunctor X Y :=
  Subsingleton.elim _ _

/-- The natural transformation `natTransOfLE h` induced by a pointwise inequality between ordered
additive monoid homomorphisms is monoidal. -/
scoped instance instIsMonoidalNatTransOfLE {f₁ f₂ : M →+o N} (h : ∀ x, f₁ x ≤ f₂ x) :
    NatTrans.IsMonoidal (natTransOfLE h) where
  unit := Subsingleton.elim _ _
  tensor _ _ := Subsingleton.elim _ _

/-- Strong monoidal functor structure on the forward functor `e.toOrderIso.equivalence.functor`
of an ordered additive monoid isomorphism `e : M ≃+o N`. -/
@[expose, instance_reducible]
def orderAddMonoidIsoFunctorMonoidal (e : M ≃+o N) :
    e.toOrderIso.equivalence.functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (map_zero e).symm
      μIso := fun X Y ↦ eqToIso (map_add e X Y).symm
      μIso_hom_natural_left := fun _ _ ↦ Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ ↦ Subsingleton.elim _ _
      associativity := fun _ _ _ ↦ Subsingleton.elim _ _
      left_unitality := fun _ ↦ Subsingleton.elim _ _
      right_unitality := fun _ ↦ Subsingleton.elim _ _ }

/-- Strong monoidal functor structure on the inverse functor `e.toOrderIso.equivalence.inverse`
of an ordered additive monoid isomorphism `e : M ≃+o N`. -/
@[expose, instance_reducible]
def orderAddMonoidIsoInverseMonoidal (e : M ≃+o N) :
    e.toOrderIso.equivalence.inverse.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (map_zero e.symm).symm
      μIso := fun X Y ↦ eqToIso (map_add e.symm X Y).symm
      μIso_hom_natural_left := fun _ _ ↦ Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ ↦ Subsingleton.elim _ _
      associativity := fun _ _ _ ↦ Subsingleton.elim _ _
      left_unitality := fun _ ↦ Subsingleton.elim _ _
      right_unitality := fun _ ↦ Subsingleton.elim _ _ }

/-- An ordered additive monoid isomorphism `e : M ≃+o N` makes `e.toOrderIso.equivalence` a
monoidal equivalence of categories. -/
theorem orderAddMonoidIso_isMonoidal (e : M ≃+o N) :
    @Equivalence.IsMonoidal M _ _ N _ _ e.toOrderIso.equivalence
      (orderAddMonoidIsoFunctorMonoidal e) (orderAddMonoidIsoInverseMonoidal e) :=
  @Adjunction.IsMonoidal.mk M _ _ N _ _ _ _ e.toOrderIso.equivalence.toAdjunction
    (orderAddMonoidIsoFunctorMonoidal e).toOplaxMonoidal
    (orderAddMonoidIsoInverseMonoidal e).toLaxMonoidal
    (Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)

end MonoidalFunctors

section Witnesses

open scoped IsOrderedAddMonoid.Monoidal

/-- `ℕ` with addition and its usual order admits a `SymmetricCategory` structure. -/
theorem nonempty_symmetricCategory_nat : Nonempty (SymmetricCategory ℕ) :=
  ⟨inferInstance⟩

/-- `ℤ` with addition and its usual order admits a `SymmetricCategory` structure. -/
theorem nonempty_symmetricCategory_int : Nonempty (SymmetricCategory ℤ) :=
  ⟨inferInstance⟩

/-- `ℕᵒᵈ` (order-dual natural numbers) admits a `SymmetricCategory` structure. -/
theorem nonempty_symmetricCategory_orderDualNat : Nonempty (SymmetricCategory ℕᵒᵈ) :=
  ⟨inferInstance⟩

/-- `ℕ × ℕ` with `Prod.instIsOrderedAddMonoid` and `Preorder.smallCategory (ℕ × ℕ)` admits a
`SymmetricCategory` structure. -/
theorem nonempty_symmetricCategory_prodNat :
    Nonempty (@SymmetricCategory (ℕ × ℕ) (Preorder.smallCategory (ℕ × ℕ)) _) :=
  ⟨symmetricCategory (M := ℕ × ℕ)⟩

/-- Coordinate sum `(a, b) ↦ a + b` as an ordered additive monoid homomorphism `ℕ × ℕ →+o ℕ`. -/
@[expose]
def prodNatSumHom : ℕ × ℕ →+o ℕ where
  toFun p := p.1 + p.2
  map_zero' := rfl
  map_add' _ _ := Nat.add_add_add_comm _ _ _ _
  monotone' _ _ h := Nat.add_le_add h.1 h.2

/-- The coordinate-sum functor `prodNatSumHom.toOrderHom.toFunctor` is a braided (strong)
monoidal functor `(ℕ × ℕ) ⥤ ℕ`. -/
theorem nonempty_braided_prodNatSumHom :
    Nonempty (@Functor.Braided (ℕ × ℕ) (Preorder.smallCategory (ℕ × ℕ)) _ _ ℕ _ _ _
      prodNatSumHom.toOrderHom.toFunctor) :=
  ⟨functorBraided prodNatSumHom⟩

/-- Inverted-first-coordinate product `ℕᵒᵈ × ℕ` with `Preorder.smallCategory (ℕᵒᵈ × ℕ)` admits a
`SymmetricCategory` structure. -/
theorem nonempty_symmetricCategory_invFstProdNat :
    Nonempty (@SymmetricCategory (ℕᵒᵈ × ℕ) (Preorder.smallCategory (ℕᵒᵈ × ℕ)) _) :=
  ⟨symmetricCategory (M := ℕᵒᵈ × ℕ)⟩

/-- Sample feasibility morphism `(toDual 2, 1) ⟶ (toDual 1, 3)` in `ℕᵒᵈ × ℕ`. -/
@[expose]
def invFstProdNatSampleHom :
    @Quiver.Hom (ℕᵒᵈ × ℕ) (Preorder.smallCategory (ℕᵒᵈ × ℕ)).toQuiver
      (OrderDual.toDual 2, 1) (OrderDual.toDual 1, 3) :=
  @homOfLE (ℕᵒᵈ × ℕ) _ (OrderDual.toDual 2, 1) (OrderDual.toDual 1, 3)
    ⟨by decide, by decide⟩

/-- Second projection `(c, v) ↦ v` as an ordered additive monoid homomorphism `ℕᵒᵈ × ℕ →+o ℕ`. -/
@[expose]
def invFstProdNatSndHom : ℕᵒᵈ × ℕ →+o ℕ where
  toFun p := p.2
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' _ _ h := h.2

/-- The second-projection functor `invFstProdNatSndHom.toOrderHom.toFunctor` is braided strong
monoidal. -/
theorem nonempty_braided_invFstProdNatSndHom :
    Nonempty (@Functor.Braided (ℕᵒᵈ × ℕ) (Preorder.smallCategory (ℕᵒᵈ × ℕ)) _ _ ℕ _ _ _
      invFstProdNatSndHom.toOrderHom.toFunctor) :=
  ⟨functorBraided invFstProdNatSndHom⟩

/-- Lexicographic product `ℕ ×ₗ ℕ` admits a `SymmetricCategory` structure. -/
theorem nonempty_symmetricCategory_lexProdNat : Nonempty (SymmetricCategory (ℕ ×ₗ ℕ)) :=
  ⟨inferInstance⟩

/-- First projection `(a, b) ↦ a` as an ordered additive monoid homomorphism `ℕ ×ₗ ℕ →+o ℕ`. -/
@[expose]
def lexProdNatFstHom : ℕ ×ₗ ℕ →+o ℕ where
  toFun p := (ofLex p).1
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' a b h := by
    rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact le_of_eq heq

/-- The first-projection functor `lexProdNatFstHom.toOrderHom.toFunctor` is braided strong
monoidal. -/
theorem nonempty_braided_lexProdNatFstHom :
    Nonempty lexProdNatFstHom.toOrderHom.toFunctor.Braided :=
  ⟨inferInstance⟩

/-- The monotone shift map `n ↦ n + 1` on `ℕ`. -/
@[expose]
def natShiftOrderHom : ℕ →o ℕ where
  toFun n := n + 1
  monotone' _ _ h := Nat.add_le_add_right h 1

/-- The shift `n ↦ n + 1` on `ℕ` does not preserve the tensor unit `0` up to isomorphism. -/
theorem not_nonempty_iso_natShiftOrderHom_zero :
    ¬ Nonempty (natShiftOrderHom.toFunctor.obj (𝟙_ ℕ) ≅ 𝟙_ ℕ) := by
  rintro ⟨e⟩
  have hle : (1 : ℕ) ≤ 0 := e.hom.le
  omega

/-- The shift `n ↦ n + 1` on `ℕ` admits no lax monoidal functor structure (since `1 + 1 ≰ 1`). -/
theorem isEmpty_laxMonoidal_natShiftOrderHom :
    IsEmpty natShiftOrderHom.toFunctor.LaxMonoidal := by
  refine ⟨fun h ↦ ?_⟩
  have hle : (1 : ℕ) + 1 ≤ 1 := (h.μ 0 0).le
  omega

/-- The shift `n ↦ n + 1` on `ℕ` admits no oplax monoidal functor structure (since `1 ≰ 0`). -/
theorem isEmpty_oplaxMonoidal_natShiftOrderHom :
    IsEmpty natShiftOrderHom.toFunctor.OplaxMonoidal := by
  refine ⟨fun h ↦ ?_⟩
  have hle : (1 : ℕ) ≤ 0 := h.η.le
  omega

/-- The shift `n ↦ n + 1` on `ℕ` admits no strong monoidal functor structure. -/
theorem isEmpty_monoidal_natShiftOrderHom :
    IsEmpty natShiftOrderHom.toFunctor.Monoidal :=
  ⟨fun h ↦ isEmpty_oplaxMonoidal_natShiftOrderHom.false h.toOplaxMonoidal⟩

/-- The monotone squaring map `n ↦ n * n` on `ℕ`. -/
@[expose]
def natSquareOrderHom : ℕ →o ℕ where
  toFun n := n * n
  monotone' _ _ h := Nat.mul_le_mul h h

/-- The squaring functor `natSquareOrderHom.toFunctor` admits a lax braided (hence lax monoidal)
structure. -/
theorem nonempty_laxBraided_natSquareOrderHom :
    Nonempty natSquareOrderHom.toFunctor.LaxBraided := by
  rw [nonempty_laxBraided_iff]
  refine ⟨le_rfl, fun x y ↦ ?_⟩
  change x * x + y * y ≤ (x + y) * (x + y)
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- The squaring functor `natSquareOrderHom.toFunctor` admits no oplax monoidal structure (since
`4 ≰ 1 + 1`). -/
theorem isEmpty_oplaxMonoidal_natSquareOrderHom :
    IsEmpty natSquareOrderHom.toFunctor.OplaxMonoidal := by
  refine ⟨fun h ↦ ?_⟩
  have hle : (2 : ℕ) * 2 ≤ 1 * 1 + 1 * 1 := (h.δ 1 1).le
  omega

/-- The squaring functor `natSquareOrderHom.toFunctor` admits no strong monoidal structure. -/
theorem isEmpty_monoidal_natSquareOrderHom :
    IsEmpty natSquareOrderHom.toFunctor.Monoidal :=
  ⟨fun h ↦ isEmpty_oplaxMonoidal_natSquareOrderHom.false h.toOplaxMonoidal⟩

/-- The monotone truncation map `n ↦ min n 1` on `ℕ`. -/
@[expose]
def natMinOneOrderHom : ℕ →o ℕ where
  toFun n := min n 1
  monotone' _ _ h := min_le_min_right 1 h

/-- The truncation functor `natMinOneOrderHom.toFunctor` admits an oplax monoidal structure. -/
theorem nonempty_oplaxMonoidal_natMinOneOrderHom :
    Nonempty natMinOneOrderHom.toFunctor.OplaxMonoidal := by
  rw [nonempty_oplaxMonoidal_iff]
  refine ⟨?_, fun x y ↦ ?_⟩
  · change min (0 : ℕ) 1 ≤ 0
    simp only [Nat.zero_min, le_refl]
  · change min (x + y) 1 ≤ min x 1 + min y 1
    omega

/-- The truncation functor `natMinOneOrderHom.toFunctor` admits no lax monoidal structure (since
`1 + 1 ≰ 1`). -/
theorem isEmpty_laxMonoidal_natMinOneOrderHom :
    IsEmpty natMinOneOrderHom.toFunctor.LaxMonoidal := by
  refine ⟨fun h ↦ ?_⟩
  have hle : min (1 : ℕ) 1 + min (1 : ℕ) 1 ≤ min (1 + 1 : ℕ) 1 := (h.μ 1 1).le
  omega

/-- The truncation functor `natMinOneOrderHom.toFunctor` admits no strong monoidal structure. -/
theorem isEmpty_monoidal_natMinOneOrderHom :
    IsEmpty natMinOneOrderHom.toFunctor.Monoidal :=
  ⟨fun h ↦ isEmpty_laxMonoidal_natMinOneOrderHom.false h.toLaxMonoidal⟩

end Witnesses

end IsOrderedAddMonoid.Monoidal
