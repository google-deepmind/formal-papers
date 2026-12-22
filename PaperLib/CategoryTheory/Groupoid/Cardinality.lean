module

public import PaperLib.CategoryTheory.Groupoid.Basic
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Rational Cardinality of Groupoids and Action Groupoids

This module develops the Baez–Dolan / Blandín–Díaz rational cardinality theory for groupoids and
action groupoids over `ℚ`:

1. **Isomorphism classes, connected components, and representative-free vertex weights**
   (
 ): we introduce `CategoryTheory.IsomorphismClasses C`
   for `_root_.Quotient (isIsomorphicSetoid C)`, construct the choice-free bijection
   `Groupoid.connectedComponentsEquivIsomorphismClasses: ConnectedComponents C ≃
   IsomorphismClasses C`, lift `fun a: C ↦ ((Nat.card (a ⟶ a): ℚ))⁻¹` via `Quotient.lift` without
   `Classical.choice` to `Groupoid.isoClassWeight`, define `Groupoid.ratCard C` via `finsum` (`∑ᶠ`)
   with no finiteness binders on its signature, and establish finite-sum rewritings, unconditional
   nonnegativity, vanishing criteria, and strict positivity.
2. **Categorical equivalence invariance and structural operations**
: we prove unconditional invariance
   `Groupoid.ratCard_congr` under `C ≌ D` (and `Grpd` isomorphisms), evaluate `Groupoid.ratCard` on
   `Discrete X` and `SingleObj G`, and prove additivity over `Σ i, C i` and `C ⊕ D` as well as
   multiplicativity on `C × D`.
3. **Burnside / orbit–stabilizer action groupoid cardinality and sharpness witnesses**
: we
   identify vertex weights in `ActionCategory G X` with `((Nat.card (MulAction.stabilizer G x):
   ℚ))⁻¹`, prove `ActionCategory.ratCard_eq` and `ActionCategory.ratCard_eq_fintypeCard_div`,
   establish the coarse orbit bound and freeness rigidity, and verify three witnesses in Lean with
   standard axioms: `Multiplicative (ZMod 2)` on `Fin 3` via `Equiv.swap 0 1` (`2` classes of
   weights `1` and `1 / 2` summing to `3 / 2`), `SingleObj (Equiv.Perm (Fin 3))` (`1 / 6`), and
   `Multiplicative ℤ` on `ℤ` (`ratCard = 1 ≠ 0 = 0 / 0`), proving sharpness of `[Finite G]`.

## Main declarations

* `CategoryTheory.IsomorphismClasses`, `CategoryTheory.IsomorphismClasses.mk`,
  `CategoryTheory.Groupoid.connectedComponentsEquivIsomorphismClasses`,
  `CategoryTheory.Groupoid.isoClassWeight`, `CategoryTheory.Groupoid.isoClassWeight_mk`.
* `CategoryTheory.Groupoid.ratCard`, `CategoryTheory.Groupoid.ratCard_eq_sum_fintype`,
  `CategoryTheory.Groupoid.ratCard_eq_sum_connectedComponents`,
  `CategoryTheory.Groupoid.ratCard_nonneg`, `CategoryTheory.Groupoid.ratCard_isEmpty`,
  `CategoryTheory.Groupoid.ratCard_eq_zero_iff`, `CategoryTheory.Groupoid.ratCard_pos`.
* `CategoryTheory.IsomorphismClasses.congr`, `CategoryTheory.Groupoid.ratCard_congr`,
  `CategoryTheory.Groupoid.ratCard_discrete`, `CategoryTheory.Groupoid.ratCard_singleObj`,
  `CategoryTheory.Groupoid.ratCard_sigma`, `CategoryTheory.Groupoid.ratCard_sigma_fintype`,
  `CategoryTheory.Groupoid.ratCard_sum`, `CategoryTheory.Groupoid.ratCard_prod`.
* `CategoryTheory.ActionCategory.isoClassWeight_mk`, `CategoryTheory.ActionCategory.ratCard_eq`,
  `CategoryTheory.ActionCategory.ratCard_eq_fintypeCard_div`,
  `CategoryTheory.ActionCategory.ratCard_le_natCard_orbitQuotient`,
  `CategoryTheory.ActionCategory.ratCard_eq_natCard_orbitQuotient_iff`.
* `CategoryTheory.ActionCategory.natCard_isomorphismClasses_zmodTwo_finThree`,
  `CategoryTheory.ActionCategory.isoClassWeight_zmodTwo_finThree_zero`,
  `CategoryTheory.ActionCategory.isoClassWeight_zmodTwo_finThree_two`,
  `CategoryTheory.ActionCategory.ratCard_zmodTwo_finThree`,
  `CategoryTheory.Groupoid.ratCard_singleObj_perm_fin_three`,
  `CategoryTheory.ActionCategory.ratCard_multiplicative_int`,
  `CategoryTheory.ActionCategory.ratCard_multiplicative_int_ne_natCard_div`.

## References

* Rafael Díaz, *Continuous Analogues for the Pochhammer Symbol*, arXiv:2401.10004 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

universe w v v₁ v₂ u u₁ u₂

/-! ### 1. Isomorphism Classes, Connected Components, and Representative-Free Vertex Weights -/

/-- The quotient type of isomorphism classes of objects of a category `C`, defined as
`_root_.Quotient (isIsomorphicSetoid C)`. -/
abbrev IsomorphismClasses (C : Type u) [Category.{v} C] : Type u :=
  _root_.Quotient (isIsomorphicSetoid C)

namespace IsomorphismClasses

/-- The isomorphism class of an object `a : C` in `IsomorphismClasses C`. -/
abbrev mk {C : Type u} [Category.{v} C] (a : C) : IsomorphismClasses C :=
  _root_.Quotient.mk (isIsomorphicSetoid C) a

/-- Two objects of `C` represent the same element of `IsomorphismClasses C` iff `IsIsomorphic a b`.
-/
theorem mk_eq_mk_iff {C : Type u} [Category.{v} C] {a b : C} :
    IsomorphismClasses.mk a = IsomorphismClasses.mk b ↔ IsIsomorphic a b := _root_.Quotient.eq

/-- If the object type `C` is finite, then `IsomorphismClasses C` is finite. -/
instance instFinite {C : Type u} [Category.{v} C] [Finite C] : Finite (IsomorphismClasses C) :=
  _root_.Quotient.finite (isIsomorphicSetoid C)

/-- If `C` is empty, then `IsomorphismClasses C` is empty. -/
instance instIsEmpty {C : Type u} [Category.{v} C] [IsEmpty C] : IsEmpty (IsomorphismClasses C) :=
  ⟨fun q ↦ _root_.Quotient.inductionOn q isEmptyElim⟩

/-- If `C` is nonempty, then `IsomorphismClasses C` is nonempty. -/
instance instNonempty {C : Type u} [Category.{v} C] [Nonempty C] :
    Nonempty (IsomorphismClasses C) := Nonempty.map IsomorphismClasses.mk inferInstance

/-- An equivalence of categories `e : C ≌ D` induces a canonical bijection
`IsomorphismClasses C ≃ IsomorphismClasses D` sending `mk a` to `mk (e.functor.obj a)`. -/
def congr {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) :
    IsomorphismClasses C ≃ IsomorphismClasses D where
  toFun := _root_.Quotient.lift (fun a ↦ IsomorphismClasses.mk (e.functor.obj a))
    fun _ _ ⟨i⟩ ↦ _root_.Quotient.sound ⟨e.functor.mapIso i⟩
  invFun := _root_.Quotient.lift (fun b ↦ IsomorphismClasses.mk (e.inverse.obj b))
    fun _ _ ⟨i⟩ ↦ _root_.Quotient.sound ⟨e.inverse.mapIso i⟩
  left_inv q := _root_.Quotient.inductionOn q fun a ↦
    _root_.Quotient.sound ⟨(e.unitIso.app a).symm⟩
  right_inv q := _root_.Quotient.inductionOn q fun b ↦
    _root_.Quotient.sound ⟨e.counitIso.app b⟩

/-- Explicit unfolding of `IsomorphismClasses.congr`. -/
theorem congr_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) :
    congr e =
      { toFun := _root_.Quotient.lift (fun a ↦ IsomorphismClasses.mk (e.functor.obj a))
          fun _ _ ⟨i⟩ ↦ _root_.Quotient.sound ⟨e.functor.mapIso i⟩
        invFun := _root_.Quotient.lift (fun b ↦ IsomorphismClasses.mk (e.inverse.obj b))
          fun _ _ ⟨i⟩ ↦ _root_.Quotient.sound ⟨e.inverse.mapIso i⟩
        left_inv := fun q ↦ _root_.Quotient.inductionOn q fun a ↦
          _root_.Quotient.sound ⟨(e.unitIso.app a).symm⟩
        right_inv := fun q ↦ _root_.Quotient.inductionOn q fun b ↦
          _root_.Quotient.sound ⟨e.counitIso.app b⟩ } := rfl

@[simp, grind =] theorem congr_mk {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (a : C) :
    congr e (IsomorphismClasses.mk a) = IsomorphismClasses.mk (e.functor.obj a) := rfl

@[simp, grind =] theorem congr_symm_mk {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (e : C ≌ D) (b : D) :
    (congr e).symm (IsomorphismClasses.mk b) = IsomorphismClasses.mk (e.inverse.obj b) := rfl

/-- Canonical bijection between `IsomorphismClasses (Discrete X)` and `X`. -/
def discreteEquiv (X : Type u) : IsomorphismClasses (Discrete X) ≃ X where
  toFun := _root_.Quotient.lift Discrete.as fun _ _ ⟨i⟩ ↦ Discrete.eq_of_hom i.hom
  invFun x := IsomorphismClasses.mk ⟨x⟩
  left_inv q := _root_.Quotient.inductionOn q fun a ↦ by cases a; rfl
  right_inv _ := rfl

@[simp, grind =] theorem discreteEquiv_mk (X : Type u) (x : Discrete X) :
    discreteEquiv X (IsomorphismClasses.mk x) = x.as := rfl

@[simp, grind =] theorem discreteEquiv_symm_apply (X : Type u) (x : X) :
    (discreteEquiv X).symm x = IsomorphismClasses.mk ⟨x⟩ := rfl

/-- The one-object category `SingleObj M` of any monoid `M` has a unique isomorphism class. -/
instance instUniqueSingleObj (M : Type u) [Monoid M] :
    Unique (IsomorphismClasses (SingleObj M)) where
  default := IsomorphismClasses.mk (SingleObj.star M)
  uniq q := _root_.Quotient.inductionOn q fun x ↦ by cases x; rfl

/-- Canonical bijection decomposing `IsomorphismClasses (Σ i, C i)` as the dependent disjoint union
`Σ i, IsomorphismClasses (C i)`. -/
def sigmaEquiv {ι : Type w} (C : ι → Type u) [∀ i, Category.{v} (C i)] :
    IsomorphismClasses (Σ i, C i) ≃ Σ i, IsomorphismClasses (C i) where
  toFun := _root_.Quotient.lift (fun x : Σ i, C i ↦ ⟨x.1, IsomorphismClasses.mk x.2⟩)
    fun x y ⟨e⟩ ↦ by
      have hf : x ⟶ y := e.hom
      rcases hf with @⟨i, a, b, _⟩
      exact congrArg (Sigma.mk i) (_root_.Quotient.sound (Nonempty.intro
        ((Functor.FullyFaithful.ofFullyFaithful (Sigma.incl i)).preimageIso e)))
  invFun p := _root_.Quotient.lift (s := isIsomorphicSetoid (C p.1))
    (fun a : C p.1 ↦ IsomorphismClasses.mk (⟨p.1, a⟩ : Σ i, C i))
    (fun _ _ ⟨e⟩ ↦ _root_.Quotient.sound (Nonempty.intro ((Sigma.incl p.1).mapIso e))) p.2
  left_inv q := _root_.Quotient.inductionOn q fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, q⟩ ↦ _root_.Quotient.inductionOn q fun _ ↦ rfl

@[simp, grind =] theorem sigmaEquiv_mk {ι : Type w} (C : ι → Type u) [∀ i, Category.{v} (C i)]
    (i : ι) (a : C i) :
    sigmaEquiv C (IsomorphismClasses.mk (⟨i, a⟩ : Σ j, C j)) = ⟨i, IsomorphismClasses.mk a⟩ := rfl

@[simp, grind =] theorem sigmaEquiv_symm_mk {ι : Type w} (C : ι → Type u) [∀ i, Category.{v} (C i)]
    (i : ι) (a : C i) :
    (sigmaEquiv C).symm ⟨i, IsomorphismClasses.mk a⟩ =
      IsomorphismClasses.mk (⟨i, a⟩ : Σ j, C j) := rfl

/-- Canonical bijection decomposing `IsomorphismClasses (C ⊕ D)` as
`IsomorphismClasses C ⊕ IsomorphismClasses D`. -/
def sumEquiv (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    IsomorphismClasses (C ⊕ D) ≃ IsomorphismClasses C ⊕ IsomorphismClasses D where
  toFun := _root_.Quotient.lift
    (fun x : C ⊕ D ↦ match x with
      | .inl a => .inl (IsomorphismClasses.mk a)
      | .inr b => .inr (IsomorphismClasses.mk b))
    fun x y ⟨i⟩ ↦ match x, y, i with
      | .inl _, .inl _, i => congrArg Sum.inl (_root_.Quotient.sound
          ⟨⟨i.hom.down, i.inv.down, congrArg ULift.down i.hom_inv_id,
            congrArg ULift.down i.inv_hom_id⟩⟩)
      | .inl _, .inr _, i => PEmpty.elim i.hom
      | .inr _, .inl _, i => PEmpty.elim i.hom
      | .inr _, .inr _, i => congrArg Sum.inr (_root_.Quotient.sound
          ⟨⟨i.hom.down, i.inv.down, congrArg ULift.down i.hom_inv_id,
            congrArg ULift.down i.inv_hom_id⟩⟩)
  invFun := Sum.elim
    (_root_.Quotient.lift (fun a : C ↦ IsomorphismClasses.mk (Sum.inl a : C ⊕ D))
      fun _ _ ⟨i⟩ ↦ _root_.Quotient.sound ⟨(Sum.inl_ C D).mapIso i⟩)
    (_root_.Quotient.lift (fun b : D ↦ IsomorphismClasses.mk (Sum.inr b : C ⊕ D))
      fun _ _ ⟨i⟩ ↦ _root_.Quotient.sound ⟨(Sum.inr_ C D).mapIso i⟩)
  left_inv q := _root_.Quotient.inductionOn q fun x ↦ by cases x <;> rfl
  right_inv s := by rcases s with q | q <;> exact _root_.Quotient.inductionOn q fun _ ↦ rfl

@[simp, grind =] theorem sumEquiv_symm_inl_mk (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] (a : C) :
    (sumEquiv C D).symm (.inl (IsomorphismClasses.mk a)) = IsomorphismClasses.mk (.inl a) := rfl

@[simp, grind =] theorem sumEquiv_symm_inr_mk (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] (b : D) :
    (sumEquiv C D).symm (.inr (IsomorphismClasses.mk b)) = IsomorphismClasses.mk (.inr b) := rfl

/-- Canonical bijection factoring `IsomorphismClasses (C × D)` as
`IsomorphismClasses C × IsomorphismClasses D`. -/
def prodEquiv (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    IsomorphismClasses (C × D) ≃ IsomorphismClasses C × IsomorphismClasses D where
  toFun := _root_.Quotient.lift
    (fun p : C × D ↦ (IsomorphismClasses.mk p.1, IsomorphismClasses.mk p.2))
    fun _ _ ⟨e⟩ ↦ Prod.ext
      (_root_.Quotient.sound ⟨(Prod.fst C D).mapIso e⟩)
      (_root_.Quotient.sound ⟨(Prod.snd C D).mapIso e⟩)
  invFun qp := _root_.Quotient.liftOn₂ qp.1 qp.2
    (fun a b ↦ IsomorphismClasses.mk ((a, b) : C × D))
    fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ _root_.Quotient.sound ⟨Iso.prod e₁ e₂⟩
  left_inv q := _root_.Quotient.inductionOn q fun _ ↦ rfl
  right_inv := fun ⟨q₁, q₂⟩ ↦ _root_.Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ rfl

@[simp, grind =] theorem prodEquiv_mk (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] (a : C) (b : D) :
    prodEquiv C D (IsomorphismClasses.mk ((a, b) : C × D)) =
      (IsomorphismClasses.mk a, IsomorphismClasses.mk b) := rfl

@[simp, grind =] theorem prodEquiv_symm_mk (C : Type u₁) [Category.{v₁} C] (D : Type u₂)
    [Category.{v₂} D] (a : C) (b : D) :
    (prodEquiv C D).symm (IsomorphismClasses.mk a, IsomorphismClasses.mk b) =
      IsomorphismClasses.mk ((a, b) : C × D) := rfl

end IsomorphismClasses

namespace Groupoid

section Weights

/-- Two objects of a groupoid `C` define the same class in `IsomorphismClasses C` iff
`Nonempty (a ⟶ b)`. -/
theorem isomorphismClasses_mk_eq_mk_iff {C : Type u} [Groupoid.{v} C] {a b : C} :
    IsomorphismClasses.mk a = IsomorphismClasses.mk b ↔ Nonempty (a ⟶ b) :=
  IsomorphismClasses.mk_eq_mk_iff.trans isIsomorphic_iff_nonempty_hom

/-- Canonical choice-free bijection between `ConnectedComponents C` and `IsomorphismClasses C` for
any groupoid `C`, sending `ConnectedComponents.mk a` to `IsomorphismClasses.mk a`. -/
def connectedComponentsEquivIsomorphismClasses (C : Type u) [Groupoid.{v} C] :
    ConnectedComponents C ≃ IsomorphismClasses C where
  toFun := _root_.Quotient.lift IsomorphismClasses.mk fun _ _ h ↦
    _root_.Quotient.sound
      (isIsomorphic_iff_nonempty_hom.mpr
        (PaperLib.CategoryTheory.Groupoid.zigzag_iff_nonempty_hom.mp h))
  invFun := _root_.Quotient.lift ConnectedComponents.mk fun _ _ h ↦
    _root_.Quotient.sound
      (PaperLib.CategoryTheory.Groupoid.zigzag_iff_nonempty_hom.mpr
        (isIsomorphic_iff_nonempty_hom.mp h))
  left_inv q := _root_.Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := _root_.Quotient.inductionOn q fun _ ↦ rfl

/-- Explicit unfolding of `Groupoid.connectedComponentsEquivIsomorphismClasses`. -/
theorem connectedComponentsEquivIsomorphismClasses_def (C : Type u) [Groupoid.{v} C] :
    connectedComponentsEquivIsomorphismClasses C =
      { toFun := _root_.Quotient.lift IsomorphismClasses.mk fun _ _ h ↦
          _root_.Quotient.sound
            (isIsomorphic_iff_nonempty_hom.mpr
              (PaperLib.CategoryTheory.Groupoid.zigzag_iff_nonempty_hom.mp h))
        invFun := _root_.Quotient.lift ConnectedComponents.mk fun _ _ h ↦
          _root_.Quotient.sound
            (PaperLib.CategoryTheory.Groupoid.zigzag_iff_nonempty_hom.mpr
              (isIsomorphic_iff_nonempty_hom.mp h))
        left_inv := fun q ↦ _root_.Quotient.inductionOn q fun _ ↦ rfl
        right_inv := fun q ↦ _root_.Quotient.inductionOn q fun _ ↦ rfl } := rfl

@[simp, grind =] theorem connectedComponentsEquivIsomorphismClasses_mk (C : Type u)
    [Groupoid.{v} C] (a : C) :
    connectedComponentsEquivIsomorphismClasses C (ConnectedComponents.mk a) =
      IsomorphismClasses.mk a := rfl

@[simp, grind =] theorem connectedComponentsEquivIsomorphismClasses_symm_mk (C : Type u)
    [Groupoid.{v} C] (a : C) :
    (connectedComponentsEquivIsomorphismClasses C).symm (IsomorphismClasses.mk a) =
      ConnectedComponents.mk a := rfl

/-- Isomorphic objects in a groupoid have vertex loop spaces of equal `Nat.card`. -/
theorem natCard_hom_self_eq_of_isIsomorphic {C : Type u} [Groupoid.{v} C] {a b : C}
    (h : IsIsomorphic a b) : Nat.card (a ⟶ a) = Nat.card (b ⟶ b) := by
  obtain ⟨e⟩ := h; have hcard := natCard_hom_eq_of_nonempty ⟨e.hom⟩
  exact hcard.1.symm.trans hcard.2.2.2.1

/-- In any groupoid `C`, the rational reciprocal vertex cardinality `((Nat.card (a ⟶ a) : ℚ))⁻¹`
is invariant under `IsIsomorphic`. -/
theorem inv_natCard_hom_self_eq_of_isIsomorphic {C : Type u} [Groupoid.{v} C] {a b : C}
    (h : IsIsomorphic a b) : ((Nat.card (a ⟶ a) : ℚ))⁻¹ = ((Nat.card (b ⟶ b) : ℚ))⁻¹ := by
  rw [natCard_hom_self_eq_of_isIsomorphic h]

/-- Representative-free rational vertex weight on `IsomorphismClasses C` sending the isomorphism
class of `a : C` to `((Nat.card (a ⟶ a) : ℚ))⁻¹` via `Quotient.lift` without choosing class
representatives. -/
noncomputable def isoClassWeight (C : Type u) [Groupoid.{v} C] : IsomorphismClasses C → ℚ :=
  _root_.Quotient.lift (fun a : C ↦ ((Nat.card (a ⟶ a) : ℚ))⁻¹)
    fun _ _ h ↦ inv_natCard_hom_self_eq_of_isIsomorphic h

/-- Explicit unfolding of `Groupoid.isoClassWeight`. -/
theorem isoClassWeight_def (C : Type u) [Groupoid.{v} C] :
    isoClassWeight C =
      _root_.Quotient.lift (fun a : C ↦ ((Nat.card (a ⟶ a) : ℚ))⁻¹)
        fun _ _ h ↦ inv_natCard_hom_self_eq_of_isIsomorphic h := rfl

@[simp, grind =] theorem isoClassWeight_mk (C : Type u) [Groupoid.{v} C] (a : C) :
    isoClassWeight C (IsomorphismClasses.mk a) = ((Nat.card (a ⟶ a) : ℚ))⁻¹ := rfl

/-- Expressing `isoClassWeight C (IsomorphismClasses.mk a)` via `Aut a`. -/
theorem isoClassWeight_mk_eq_inv_natCard_aut (C : Type u) [Groupoid.{v} C] (a : C) :
    isoClassWeight C (IsomorphismClasses.mk a) = ((Nat.card (Aut a) : ℚ))⁻¹ := by
  rw [isoClassWeight_mk, natCard_aut_eq]

/-- Expressing `isoClassWeight C (IsomorphismClasses.mk a)` via `End a`. -/
theorem isoClassWeight_mk_eq_inv_natCard_end (C : Type u) [Groupoid.{v} C] (a : C) :
    isoClassWeight C (IsomorphismClasses.mk a) = ((Nat.card (End a) : ℚ))⁻¹ := by
  rw [isoClassWeight_mk, natCard_end_eq]

/-- Every isomorphism class of any groupoid has nonnegative rational weight. -/
theorem isoClassWeight_nonneg (C : Type u) [Groupoid.{v} C] (c : IsomorphismClasses C) :
    0 ≤ isoClassWeight C c :=
  _root_.Quotient.inductionOn c fun a ↦ by rw [isoClassWeight_mk]; positivity

/-- Every isomorphism class of any groupoid has rational weight at most `1`. -/
theorem isoClassWeight_le_one (C : Type u) [Groupoid.{v} C] (c : IsomorphismClasses C) :
    isoClassWeight C c ≤ 1 :=
  _root_.Quotient.inductionOn c fun a ↦ by
    rw [isoClassWeight_mk]
    rcases Nat.eq_zero_or_pos (Nat.card (a ⟶ a)) with h0 | hpos
    · rw [h0, Nat.cast_zero, inv_zero]; exact zero_le_one
    · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hpos)

/-- When every vertex loop space `a ⟶ a` of `C` is finite, every isomorphism class of `C` has
strictly positive rational weight. -/
theorem isoClassWeight_pos (C : Type u) [Groupoid.{v} C] [∀ a : C, Finite (a ⟶ a)]
    (c : IsomorphismClasses C) : 0 < isoClassWeight C c :=
  _root_.Quotient.inductionOn c fun a ↦ by
    have _ : Nonempty (a ⟶ a) := ⟨𝟙 a⟩
    rw [isoClassWeight_mk, inv_pos, Nat.cast_pos]; exact Nat.card_pos

end Weights

/-! ### 2. Rational Groupoid Cardinality `Groupoid.ratCard` -/

section RatCard

/-- Baez–Dolan / Blandín–Díaz *rational groupoid cardinality* of a groupoid `C`, defined as the
finitely supported sum `∑ᶠ c : IsomorphismClasses C, isoClassWeight C c` in `ℚ` so that no
finiteness typeclass binders are required in its signature. -/
noncomputable def ratCard (C : Type u) [Groupoid.{v} C] : ℚ :=
  ∑ᶠ c : IsomorphismClasses C, isoClassWeight C c

/-- Explicit unfolding of `Groupoid.ratCard`. -/
theorem ratCard_def (C : Type u) [Groupoid.{v} C] :
    ratCard C = ∑ᶠ c : IsomorphismClasses C, isoClassWeight C c := rfl

/-- When `IsomorphismClasses C` carries a `Fintype` instance, `ratCard C` equals the ordinary
finite sum of `isoClassWeight C` over `IsomorphismClasses C`. -/
theorem ratCard_eq_sum_fintype (C : Type u) [Groupoid.{v} C] [Fintype (IsomorphismClasses C)] :
    ratCard C = ∑ c : IsomorphismClasses C, isoClassWeight C c := finsum_eq_sum_of_fintype _

/-- Reindexing `ratCard C` over `ConnectedComponents C` via
`connectedComponentsEquivIsomorphismClasses C`. -/
theorem ratCard_eq_finsum_connectedComponents (C : Type u) [Groupoid.{v} C] :
    ratCard C = ∑ᶠ c : ConnectedComponents C,
      isoClassWeight C (connectedComponentsEquivIsomorphismClasses C c) :=
  (finsum_comp_equiv (connectedComponentsEquivIsomorphismClasses C)).symm

/-- When `ConnectedComponents C` carries a `Fintype` instance, `ratCard C` equals the ordinary
finite sum over `ConnectedComponents C` via `connectedComponentsEquivIsomorphismClasses C`. -/
theorem ratCard_eq_sum_connectedComponents (C : Type u) [Groupoid.{v} C]
    [Fintype (ConnectedComponents C)] :
    ratCard C = ∑ c : ConnectedComponents C,
      isoClassWeight C (connectedComponentsEquivIsomorphismClasses C c) := by
  rw [ratCard_eq_finsum_connectedComponents, finsum_eq_sum_of_fintype]

/-- Unconditional nonnegativity of rational groupoid cardinality: `0 ≤ ratCard C` for every
groupoid `C`. -/
theorem ratCard_nonneg (C : Type u) [Groupoid.{v} C] : 0 ≤ ratCard C :=
  finsum_nonneg (isoClassWeight_nonneg C)

/-- The rational groupoid cardinality of an empty groupoid is `0`. -/
@[simp, grind =] theorem ratCard_isEmpty (C : Type u) [Groupoid.{v} C] [IsEmpty C] :
    ratCard C = 0 := finsum_of_isEmpty _

/-- For an essentially finite groupoid with finite vertex loop spaces, `ratCard C = 0` holds if and
only if `C` has no objects. -/
theorem ratCard_eq_zero_iff (C : Type u) [Groupoid.{v} C] [Finite (IsomorphismClasses C)]
    [∀ a : C, Finite (a ⟶ a)] : ratCard C = 0 ↔ IsEmpty C := by
  classical
  let _ := Fintype.ofFinite (IsomorphismClasses C)
  rw [ratCard_eq_sum_fintype,
    Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ isoClassWeight_nonneg C c]
  exact ⟨fun h ↦ ⟨fun a ↦ (isoClassWeight_pos C (IsomorphismClasses.mk a)).ne'
      (h _ (Finset.mem_univ _))⟩,
    fun h c _ ↦ (@IsomorphismClasses.instIsEmpty C _ h).elim c⟩

/-- For an essentially finite groupoid with finite vertex loop spaces, `0 < ratCard C` holds if and
only if `C` is nonempty. -/
theorem ratCard_pos_iff (C : Type u) [Groupoid.{v} C] [Finite (IsomorphismClasses C)]
    [∀ a : C, Finite (a ⟶ a)] : 0 < ratCard C ↔ Nonempty C := by
  rw [lt_iff_le_and_ne, and_iff_right (ratCard_nonneg C), ne_comm, ne_eq, ratCard_eq_zero_iff,
    not_isEmpty_iff]

/-- Any nonempty finite groupoid whose vertex loop spaces are finite has strictly positive rational
cardinality. -/
theorem ratCard_pos (C : Type u) [Groupoid.{v} C] [Finite C] [Nonempty C]
    [∀ a : C, Finite (a ⟶ a)] : 0 < ratCard C := (ratCard_pos_iff C).mpr inferInstance

end RatCard

/-! ### 3. Categorical Invariance and Structural Operations -/

section StructuralOperations

/-- Any equivalence of groupoids `e : C ≌ D` preserves `isoClassWeight` along
`IsomorphismClasses.congr e`. -/
@[simp, grind =] theorem isoClassWeight_congr {C : Type u₁} [Groupoid.{v₁} C] {D : Type u₂}
    [Groupoid.{v₂} D] (e : C ≌ D) (c : IsomorphismClasses C) :
    isoClassWeight D (IsomorphismClasses.congr e c) = isoClassWeight C c :=
  _root_.Quotient.inductionOn c fun a ↦ by
    rw [IsomorphismClasses.congr_mk, isoClassWeight_mk, isoClassWeight_mk,
      Nat.card_congr e.fullyFaithfulFunctor.homEquiv]

/-- **Equivalence invariance of rational groupoid cardinality**: any equivalence `e : C ≌ D`
between groupoids induces `ratCard C = ratCard D` with no finiteness assumptions. -/
theorem ratCard_congr {C : Type u₁} [Groupoid.{v₁} C] {D : Type u₂} [Groupoid.{v₂} D]
    (e : C ≌ D) : ratCard C = ratCard D := by
  rw [ratCard_def, ratCard_def, ← finsum_comp_equiv (IsomorphismClasses.congr e)]
  exact finsum_congr fun c ↦ (isoClassWeight_congr e c).symm

/-- Isomorphic groupoids in `Grpd` have equal rational groupoid cardinality. -/
theorem ratCard_congr_grpdIso {C D : Grpd.{v, u}} (e : C ≅ D) : ratCard C = ratCard D :=
  ratCard_congr (CategoryTheory.Equivalence.mk e.hom e.inv
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id))

/-- Every isomorphism class of a discrete groupoid `Discrete X` has rational weight `1`. -/
@[simp, grind =] theorem isoClassWeight_discrete (X : Type u)
    (c : IsomorphismClasses (Discrete X)) : isoClassWeight (Discrete X) c = 1 :=
  _root_.Quotient.inductionOn c fun x ↦ by
    have _ : Unique (x ⟶ x) := ⟨⟨𝟙 x⟩, fun _ ↦ Subsingleton.elim _ _⟩
    rw [isoClassWeight_mk, Nat.card_unique, Nat.cast_one, inv_one]

/-- The rational groupoid cardinality of `Discrete X` for a finite type `X` equals
`(Nat.card X : ℚ)`. -/
@[simp, grind =] theorem ratCard_discrete (X : Type u) [Finite X] :
    ratCard (Discrete X) = (Nat.card X : ℚ) := by
  classical
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite (IsomorphismClasses (Discrete X))
  rw [ratCard_eq_sum_fintype,
    Fintype.sum_equiv (IsomorphismClasses.discreteEquiv X) _ (fun _ : X ↦ (1 : ℚ))
      fun c ↦ isoClassWeight_discrete X c]
  simp [Nat.card_eq_fintype_card]

/-- For any finite group `G`, the rational groupoid cardinality of `SingleObj G` equals
`((Nat.card G : ℚ))⁻¹`. -/
@[simp] theorem ratCard_singleObj (G : Type u) [Group G] [Finite G] :
    ratCard (SingleObj G) = ((Nat.card G : ℚ))⁻¹ := by
  let _ := Fintype.ofFinite G; rw [ratCard_def, finsum_unique]; rfl

/-- Nonabelian single-object witness: the classifying groupoid `SingleObj (Equiv.Perm (Fin 3))` of
the symmetric group `S_3` has rational groupoid cardinality `1 / 6`. -/
theorem ratCard_singleObj_perm_fin_three :
    ratCard (SingleObj (Equiv.Perm (Fin 3))) = 1 / 6 := by
  have hfact : Nat.factorial 3 = 6 := rfl
  rw [ratCard_singleObj, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, hfact]
  norm_num

open scoped PaperLib.CategoryTheory.Sigma PaperLib.CategoryTheory.Sum

/-- In an indexed disjoint union `Σ i, C i` of groupoids, the vertex weight of `⟨i, a⟩` agrees with
the vertex weight of `a` in `C i`. -/
theorem isoClassWeight_sigma_mk {ι : Type w} (C : ι → Type u)
    [∀ i, Groupoid.{v} (C i)] (i : ι) (a : C i) :
    isoClassWeight (Σ j, C j) (IsomorphismClasses.mk (⟨i, a⟩ : Σ j, C j)) =
      isoClassWeight (C i) (IsomorphismClasses.mk a) := by
  have heq : ((⟨i, a⟩ : Σ j, C j) ⟶ ⟨i, a⟩) ≃ (a ⟶ a) :=
    ⟨fun | ⟨f⟩ => f, Sigma.SigmaHom.mk, fun | ⟨_⟩ => rfl, fun _ ↦ rfl⟩
  rw [isoClassWeight_mk, isoClassWeight_mk, Nat.card_congr heq]

/-- **Indexed coproduct additivity** (`finsum` form): over a finite index type `ι`, the rational
cardinality of `Σ i, C i` for essentially finite groupoids `C i` equals `∑ᶠ i, ratCard (C i)`. -/
theorem ratCard_sigma {ι : Type w} [Finite ι] (C : ι → Type u) [∀ i, Groupoid.{v} (C i)]
    [∀ i, Finite (IsomorphismClasses (C i))] : ratCard (Σ i, C i) = ∑ᶠ i, ratCard (C i) := by
  classical
  let _ := Fintype.ofFinite ι; let _ := fun i ↦ Fintype.ofFinite (IsomorphismClasses (C i))
  rw [ratCard_def, ← finsum_comp_equiv (IsomorphismClasses.sigmaEquiv C).symm,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ratCard_eq_sum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ _root_.Quotient.inductionOn c fun a ↦ ?_
  rw [IsomorphismClasses.sigmaEquiv_symm_mk, isoClassWeight_sigma_mk]

/-- **Indexed coproduct additivity** (`Finset.sum` form): when `ι` carries a `Fintype` instance and
each `IsomorphismClasses (C i)` is finite, `ratCard (Σ i, C i) = ∑ i, ratCard (C i)`. -/
theorem ratCard_sigma_fintype {ι : Type w} [Fintype ι] (C : ι → Type u) [∀ i, Groupoid.{v} (C i)]
    [∀ i, Finite (IsomorphismClasses (C i))] : ratCard (Σ i, C i) = ∑ i, ratCard (C i) := by
  rw [ratCard_sigma, finsum_eq_sum_of_fintype]

/-- **Binary coproduct additivity**: for essentially finite groupoids `C` and `D`,
`ratCard (C ⊕ D) = ratCard C + ratCard D`. -/
@[simp, grind =] theorem ratCard_sum (C : Type u₁) [Groupoid.{v₁} C] (D : Type u₂)
    [Groupoid.{v₂} D] [Finite (IsomorphismClasses C)] [Finite (IsomorphismClasses D)] :
    ratCard (C ⊕ D) = ratCard C + ratCard D := by
  classical
  let _ := Fintype.ofFinite (IsomorphismClasses C); let _ := Fintype.ofFinite (IsomorphismClasses D)
  rw [ratCard_def, ← finsum_comp_equiv (IsomorphismClasses.sumEquiv C D).symm,
    finsum_eq_sum_of_fintype, Fintype.sum_sum_type, ratCard_eq_sum_fintype, ratCard_eq_sum_fintype]
  congr 1
  · refine Finset.sum_congr rfl fun c _ ↦ _root_.Quotient.inductionOn c fun a ↦ ?_
    have heq : ((Sum.inl a : C ⊕ D) ⟶ Sum.inl a) ≃ (a ⟶ a) := Equiv.ulift
    rw [IsomorphismClasses.sumEquiv_symm_inl_mk, isoClassWeight_mk, isoClassWeight_mk,
      Nat.card_congr heq]
  · refine Finset.sum_congr rfl fun d _ ↦ _root_.Quotient.inductionOn d fun b ↦ ?_
    have heq : ((Sum.inr b : C ⊕ D) ⟶ Sum.inr b) ≃ (b ⟶ b) := Equiv.ulift
    rw [IsomorphismClasses.sumEquiv_symm_inr_mk, isoClassWeight_mk, isoClassWeight_mk,
      Nat.card_congr heq]

/-- In a product groupoid `C × D`, the vertex weight of `(a, b)` factors as the product of the
vertex weights of `a` and `b`. -/
theorem isoClassWeight_prod_mk (C : Type u₁) [Groupoid.{v₁} C] (D : Type u₂)
    [Groupoid.{v₂} D] (a : C) (b : D) :
    isoClassWeight (C × D) (IsomorphismClasses.mk ((a, b) : C × D)) =
      isoClassWeight C (IsomorphismClasses.mk a) * isoClassWeight D (IsomorphismClasses.mk b) := by
  rw [isoClassWeight_mk, isoClassWeight_mk, isoClassWeight_mk]
  change ((Nat.card ((a ⟶ a) × (b ⟶ b)) : ℚ))⁻¹ = _
  rw [Nat.card_prod, Nat.cast_mul, mul_inv]

/-- **Binary product multiplicativity**: for essentially finite groupoids `C` and `D` (in
particular whenever `[Finite C]` and `[Finite D]`), `ratCard (C × D) = ratCard C * ratCard D`. -/
@[simp, grind =] theorem ratCard_prod (C : Type u₁) [Groupoid.{v₁} C] (D : Type u₂)
    [Groupoid.{v₂} D] [Finite (IsomorphismClasses C)] [Finite (IsomorphismClasses D)] :
    ratCard (C × D) = ratCard C * ratCard D := by
  classical
  let _ := Fintype.ofFinite (IsomorphismClasses C); let _ := Fintype.ofFinite (IsomorphismClasses D)
  rw [ratCard_def, ← finsum_comp_equiv (IsomorphismClasses.prodEquiv C D).symm,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type, ratCard_eq_sum_fintype,
    ratCard_eq_sum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ _root_.Quotient.inductionOn₂ c d fun a b ↦ by
    rw [IsomorphismClasses.prodEquiv_symm_mk, isoClassWeight_prod_mk]

end StructuralOperations

end Groupoid

/-! ### 4. Burnside / Orbit–Stabilizer Action Groupoid Cardinality Theorem -/

namespace ActionCategory

section OrbitStabilizer

/-- In the action groupoid `ActionCategory G X`, the isomorphism-class weight of `objEquiv G X x`
equals `((Nat.card (MulAction.stabilizer G x) : ℚ))⁻¹`. -/
theorem isoClassWeight_mk (G : Type u) [Group G] (X : Type v) [MulAction G X]
    (x : X) :
    Groupoid.isoClassWeight (ActionCategory G X) (IsomorphismClasses.mk (objEquiv G X x)) =
      ((Nat.card (MulAction.stabilizer G x) : ℚ))⁻¹ := by
  rw [Groupoid.isoClassWeight_mk,
    Nat.card_congr ((stabilizerMulEquivVertexGroupMulOpposite G x).toEquiv.trans
      MulOpposite.opEquiv.symm).symm]

/-- Reindexing `Groupoid.isoClassWeight` along `orbitQuotientEquivIsomorphismClasses G X` sends the
orbit of `x` to `((Nat.card (MulAction.stabilizer G x) : ℚ))⁻¹`. -/
theorem isoClassWeight_orbitQuotientEquivIsomorphismClasses_mk
    (G : Type u) [Group G] (X : Type v) [MulAction G X] (x : X) :
    Groupoid.isoClassWeight (ActionCategory G X)
        (orbitQuotientEquivIsomorphismClasses G X
          (_root_.Quotient.mk (MulAction.orbitRel G X) x)) =
      ((Nat.card (MulAction.stabilizer G x) : ℚ))⁻¹ := by
  rw [orbitQuotientEquivIsomorphismClasses_mk, isoClassWeight_mk]

/-- Reindexing `Groupoid.ratCard (ActionCategory G X)` over `MulAction.orbitRel.Quotient G X`. -/
theorem ratCard_eq_finsum_orbitQuotient (G : Type u) [Group G] (X : Type v) [MulAction G X] :
    Groupoid.ratCard (ActionCategory G X) =
      ∑ᶠ ω : MulAction.orbitRel.Quotient G X,
        Groupoid.isoClassWeight (ActionCategory G X)
          (orbitQuotientEquivIsomorphismClasses G X ω) :=
  (finsum_comp_equiv (orbitQuotientEquivIsomorphismClasses G X)).symm

/-- **Burnside / Orbit–Stabilizer Action Groupoid Cardinality Theorem**: for a finite group `G`
acting on a finite type `X`, the rational groupoid cardinality of `ActionCategory G X` equals
`(Nat.card X : ℚ) / (Nat.card G : ℚ)`. -/
@[simp] theorem ratCard_eq (G : Type u) [Group G] [Finite G] (X : Type v) [MulAction G X]
    [Finite X] : Groupoid.ratCard (ActionCategory G X) = (Nat.card X : ℚ) / (Nat.card G : ℚ) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  have hGne : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [ratCard_eq_finsum_orbitQuotient, finsum_eq_sum_of_fintype]
  have hterm : ∀ ω : MulAction.orbitRel.Quotient G X,
      Groupoid.isoClassWeight (ActionCategory G X)
        (orbitQuotientEquivIsomorphismClasses G X ω) =
        (Nat.card (MulAction.orbit G ω.out) : ℚ) / (Nat.card G : ℚ) := fun ω ↦ by
    have hω : Groupoid.isoClassWeight (ActionCategory G X)
        (orbitQuotientEquivIsomorphismClasses G X ω) =
        ((Nat.card (MulAction.stabilizer G ω.out) : ℚ))⁻¹ := by
      conv_lhs => rw [← _root_.Quotient.out_eq' ω]
      exact isoClassWeight_orbitQuotientEquivIsomorphismClasses_mk G X ω.out
    have hos : Nat.card (MulAction.stabilizer G ω.out) * Nat.card (MulAction.orbit G ω.out) =
        Nat.card G := by
      rw [mul_comm, ← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G ω.out)
    have hstab_ne : (Nat.card (MulAction.stabilizer G ω.out) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [hω, eq_div_iff hGne, inv_mul_eq_iff_eq_mul₀ hstab_ne]
    exact_mod_cast hos.symm
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  have hpart : ∑ ω : MulAction.orbitRel.Quotient G X, Nat.card (MulAction.orbit G ω.out) =
      Nat.card X := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_eq_fintype_card
  exact_mod_cast hpart

/-- `Fintype.card` form of the action groupoid rational cardinality theorem: for `Fintype` carriers
`G` and `X`, `Groupoid.ratCard (ActionCategory G X) = (Fintype.card X : ℚ) / (Fintype.card G : ℚ)`.
-/
theorem ratCard_eq_fintypeCard_div (G : Type u) [Group G] [Fintype G] (X : Type v)
    [MulAction G X] [Fintype X] :
    Groupoid.ratCard (ActionCategory G X) = (Fintype.card X : ℚ) / (Fintype.card G : ℚ) := by
  rw [ratCard_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- **Coarse orbit upper bound**: when the orbit space `MulAction.orbitRel.Quotient G X` is finite,
the rational cardinality of `ActionCategory G X` is at most the coarse orbit count. -/
theorem ratCard_le_natCard_orbitQuotient (G : Type u) [Group G] (X : Type v) [MulAction G X]
    [Finite (MulAction.orbitRel.Quotient G X)] :
    Groupoid.ratCard (ActionCategory G X) ≤ Nat.card (MulAction.orbitRel.Quotient G X) := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  rw [ratCard_eq_finsum_orbitQuotient, finsum_eq_sum_of_fintype]
  refine (Finset.sum_le_sum fun ω _ ↦
    Groupoid.isoClassWeight_le_one (ActionCategory G X) _).trans_eq ?_
  simp [Nat.card_eq_fintype_card]

/-- **Freeness rigidity**: when the orbit space is finite, the rational cardinality of
`ActionCategory G X` equals the coarse orbit count if and only if `G` acts freely on `X`. -/
theorem ratCard_eq_natCard_orbitQuotient_iff (G : Type u) [Group G] (X : Type v) [MulAction G X]
    [Finite (MulAction.orbitRel.Quotient G X)] :
    Groupoid.ratCard (ActionCategory G X) = Nat.card (MulAction.orbitRel.Quotient G X) ↔
      ∀ x : X, MulAction.stabilizer G x = ⊥ := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  rw [ratCard_eq_finsum_orbitQuotient, finsum_eq_sum_of_fintype]
  have hcard : (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ) =
      ∑ _ω : MulAction.orbitRel.Quotient G X, (1 : ℚ) := by simp [Nat.card_eq_fintype_card]
  rw [hcard]
  constructor
  · intro heq x
    have hterm := (Finset.sum_eq_sum_iff_of_le fun ω _ ↦
      Groupoid.isoClassWeight_le_one (ActionCategory G X) _).mp heq
        (_root_.Quotient.mk (MulAction.orbitRel G X) x) (Finset.mem_univ _)
    rw [isoClassWeight_orbitQuotientEquivIsomorphismClasses_mk, inv_eq_one,
      Nat.cast_eq_one] at hterm
    exact Subgroup.card_eq_one.mp hterm
  · intro hfree
    refine Finset.sum_congr rfl fun ω _ ↦ _root_.Quotient.inductionOn ω fun x ↦ ?_
    rw [isoClassWeight_orbitQuotientEquivIsomorphismClasses_mk, hfree x, Subgroup.card_bot,
      Nat.cast_one, inv_one]

end OrbitStabilizer

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section MultiOrbitWitness

/-- Group homomorphism `Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3)` sending the nontrivial
element to `Equiv.swap 0 1` (fixing `2`). -/
def zmodTwoSwapFinThreeHom : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3) where
  toFun g := if g.toAdd = 0 then 1 else Equiv.swap 0 1
  map_one' := rfl
  map_mul' g h := by revert g h; decide

/-- Explicit unfolding of `ActionCategory.zmodTwoSwapFinThreeHom`. -/
theorem zmodTwoSwapFinThreeHom_def :
    zmodTwoSwapFinThreeHom =
      { toFun := fun g ↦ if g.toAdd = 0 then 1 else Equiv.swap 0 1
        map_one' := rfl, map_mul' := zmodTwoSwapFinThreeHom.map_mul' } := rfl

@[simp, grind =] theorem zmodTwoSwapFinThreeHom_apply (g : Multiplicative (ZMod 2)) :
    zmodTwoSwapFinThreeHom g = if g.toAdd = 0 then 1 else Equiv.swap 0 1 := rfl

/-- Action of `Multiplicative (ZMod 2)` on `Fin 3` via `Equiv.swap 0 1`, declared as an
`@[instance_reducible] def` to avoid polluting global `MulAction` search outside this section. -/
@[instance_reducible]
def zmodTwoSwapFinThreeMulAction : MulAction (Multiplicative (ZMod 2)) (Fin 3) :=
  MulAction.compHom (Fin 3) zmodTwoSwapFinThreeHom

attribute [local instance] zmodTwoSwapFinThreeMulAction

/-- Under `zmodTwoSwapFinThreeMulAction`, `0` and `1` define the same isomorphism class in
`ActionCategory (Multiplicative (ZMod 2)) (Fin 3)`. -/
theorem isomorphismClasses_zmodTwo_finThree_zero_eq_one :
    IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 0) =
      IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 1) := by
  rw [Groupoid.isomorphismClasses_mk_eq_mk_iff, nonempty_hom_iff]
  exact ⟨Multiplicative.ofAdd 1, by decide⟩

/-- Under `zmodTwoSwapFinThreeMulAction`, `0` and `2` define distinct isomorphism classes in
`ActionCategory (Multiplicative (ZMod 2)) (Fin 3)`. -/
theorem isomorphismClasses_zmodTwo_finThree_zero_ne_two :
    IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 0) ≠
      IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 2) := by
  rw [ne_eq, Groupoid.isomorphismClasses_mk_eq_mk_iff, nonempty_hom_iff]
  rintro ⟨g, hg⟩; revert g hg; decide

/-- Non-degenerate multi-orbit witness: `IsomorphismClasses` of
`ActionCategory (Multiplicative (ZMod 2)) (Fin 3)` has cardinality `2`. -/
theorem natCard_isomorphismClasses_zmodTwo_finThree :
    Nat.card (IsomorphismClasses (ActionCategory (Multiplicative (ZMod 2)) (Fin 3))) = 2 := by
  let c0 := IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 0)
  let c2 := IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 2)
  have hall : ∀ c : IsomorphismClasses (ActionCategory (Multiplicative (ZMod 2)) (Fin 3)),
      c = c0 ∨ c = c2 := fun c ↦ by
    obtain ⟨x, rfl⟩ := (orbitQuotientEquivIsomorphismClasses
      (Multiplicative (ZMod 2)) (Fin 3)).surjective c
    induction x using _root_.Quotient.inductionOn with
    | h i =>
      rw [orbitQuotientEquivIsomorphismClasses_mk]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inl isomorphismClasses_zmodTwo_finThree_zero_eq_one.symm
      · exact Or.inr rfl
  classical
  let e : Bool ≃ IsomorphismClasses (ActionCategory (Multiplicative (ZMod 2)) (Fin 3)) :=
    { toFun := fun b ↦ if b then c0 else c2
      invFun := fun c ↦ decide (c = c0)
      left_inv := fun b ↦ by
        cases b <;> simp [c0, c2, isomorphismClasses_zmodTwo_finThree_zero_ne_two.symm]
      right_inv := fun c ↦ by
        rcases hall c with rfl | rfl <;>
          simp [c0, c2, isomorphismClasses_zmodTwo_finThree_zero_ne_two.symm] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]; rfl

/-- The free two-point orbit class `[0]` in `ActionCategory (Multiplicative (ZMod 2)) (Fin 3)` has
rational weight `1`. -/
theorem isoClassWeight_zmodTwo_finThree_zero :
    Groupoid.isoClassWeight (ActionCategory (Multiplicative (ZMod 2)) (Fin 3))
      (IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 0)) = 1 := by
  have hbot : MulAction.stabilizer (Multiplicative (ZMod 2)) (0 : Fin 3) = ⊥ := by
    ext g; rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]; revert g; decide
  rw [isoClassWeight_mk, hbot, Subgroup.card_bot, Nat.cast_one, inv_one]

/-- The fixed-point orbit class `[2]` in `ActionCategory (Multiplicative (ZMod 2)) (Fin 3)` has
rational weight `1 / 2`. -/
theorem isoClassWeight_zmodTwo_finThree_two :
    Groupoid.isoClassWeight (ActionCategory (Multiplicative (ZMod 2)) (Fin 3))
      (IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 2)) = 1 / 2 := by
  have htop : MulAction.stabilizer (Multiplicative (ZMod 2)) (2 : Fin 3) = ⊤ := by
    ext g; rw [MulAction.mem_stabilizer_iff]; simp only [Subgroup.mem_top, iff_true]
    revert g; decide
  have hcard : Nat.card (MulAction.stabilizer (Multiplicative (ZMod 2)) (2 : Fin 3)) = 2 := by
    rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [isoClassWeight_mk, hcard]; norm_num

/-- Non-degenerate multi-orbit witness evaluation: the weights `1` and `1 / 2` of the two
isomorphism classes of `ActionCategory (Multiplicative (ZMod 2)) (Fin 3)` sum to `3 / 2`. -/
theorem ratCard_zmodTwo_finThree :
    Groupoid.ratCard (ActionCategory (Multiplicative (ZMod 2)) (Fin 3)) =
      Groupoid.isoClassWeight (ActionCategory (Multiplicative (ZMod 2)) (Fin 3))
        (IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 0)) +
      Groupoid.isoClassWeight (ActionCategory (Multiplicative (ZMod 2)) (Fin 3))
        (IsomorphismClasses.mk (objEquiv (Multiplicative (ZMod 2)) (Fin 3) 2)) ∧
    Groupoid.ratCard (ActionCategory (Multiplicative (ZMod 2)) (Fin 3)) = 3 / 2 := by
  have hval : Groupoid.ratCard (ActionCategory (Multiplicative (ZMod 2)) (Fin 3)) = 3 / 2 := by
    rw [ratCard_eq, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num
  refine ⟨?_, hval⟩
  rw [hval, isoClassWeight_zmodTwo_finThree_zero, isoClassWeight_zmodTwo_finThree_two]; norm_num

end MultiOrbitWitness

section InfiniteGroupSharpnessWitness

/-- `Multiplicative ℤ` acts freely by addition on `ℤ`: every point stabilizer is trivial. -/
theorem stabilizer_multiplicative_int_eq_bot (n : ℤ) :
    MulAction.stabilizer (Multiplicative ℤ) n = ⊥ := by
  ext g; rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  change g.toAdd + n = n ↔ g = 1
  rw [add_eq_right]
  exact ⟨fun h ↦ Multiplicative.toAdd.injective h, fun h ↦ congrArg Multiplicative.toAdd h⟩

/-- Every point stabilizer of `Multiplicative ℤ` acting on `ℤ` has `Nat.card` equal to `1`. -/
theorem natCard_stabilizer_multiplicative_int (n : ℤ) :
    Nat.card (MulAction.stabilizer (Multiplicative ℤ) n) = 1 := by
  rw [stabilizer_multiplicative_int_eq_bot, Subgroup.card_bot]

/-- Transitivity of addition on `ℤ` gives `ActionCategory (Multiplicative ℤ) ℤ` a unique
isomorphism class. -/
instance instUniqueIsomorphismClassesMultiplicativeInt :
    Unique (IsomorphismClasses (ActionCategory (Multiplicative ℤ) ℤ)) where
  default := IsomorphismClasses.mk (objEquiv (Multiplicative ℤ) ℤ 0)
  uniq c := _root_.Quotient.inductionOn c fun a ↦ by
    obtain ⟨n, rfl⟩ := (objEquiv (Multiplicative ℤ) ℤ).surjective a
    rw [Groupoid.isomorphismClasses_mk_eq_mk_iff, nonempty_hom_iff]
    exact ⟨Multiplicative.ofAdd (-n), neg_add_cancel n⟩

/-- `IsomorphismClasses (ActionCategory (Multiplicative ℤ) ℤ)` has `Nat.card` equal to `1`. -/
theorem natCard_isomorphismClasses_multiplicative_int :
    Nat.card (IsomorphismClasses (ActionCategory (Multiplicative ℤ) ℤ)) = 1 := Nat.card_unique

/-- For the free transitive action of `Multiplicative ℤ` on `ℤ`,
`Groupoid.ratCard (ActionCategory (Multiplicative ℤ) ℤ) = 1`. -/
@[simp] theorem ratCard_multiplicative_int :
    Groupoid.ratCard (ActionCategory (Multiplicative ℤ) ℤ) = 1 := by
  rw [Groupoid.ratCard_def, finsum_unique]
  change Groupoid.isoClassWeight (ActionCategory (Multiplicative ℤ) ℤ)
      (IsomorphismClasses.mk (objEquiv (Multiplicative ℤ) ℤ 0)) = 1
  rw [isoClassWeight_mk, natCard_stabilizer_multiplicative_int, Nat.cast_one, inv_one]

/-- Sharpness witness for `[Finite G]` in `ActionCategory.ratCard_eq`: `Multiplicative ℤ` acting
freely and transitively on `ℤ` satisfies
`Groupoid.ratCard (ActionCategory (Multiplicative ℤ) ℤ) = 1`, whereas the formal cardinal ratio
`(Nat.card ℤ : ℚ) / (Nat.card (Multiplicative ℤ) : ℚ)` evaluates to `0 / 0 = 0 ≠ 1`. -/
theorem ratCard_multiplicative_int_ne_natCard_div :
    Groupoid.ratCard (ActionCategory (Multiplicative ℤ) ℤ) ≠
      (Nat.card ℤ : ℚ) / (Nat.card (Multiplicative ℤ) : ℚ) := by
  rw [ratCard_multiplicative_int, Nat.card_eq_zero_of_infinite, Nat.cast_zero, zero_div]
  exact one_ne_zero

end InfiniteGroupSharpnessWitness

end ActionCategory

end CategoryTheory
