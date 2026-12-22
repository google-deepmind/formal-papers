module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Semisimple.Multiplicity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import TauCeti.Algebra.Category.FGModuleCat.Pivotal
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
import TauCeti.CategoryTheory.Semisimple.Equivalence

/-!
# Categorical Hopf Links, Braiding Reversal, and Modular Fusion Rings

Develops categorical Hopf links, categorical $S$-matrices, modularity (`IsModularCategory`),
and braiding reversal (`BraidedRev`) directly on `TauCeti`'s canonical `SphericalCategory`,
`RibbonCategory`, `SimpleClasses`, and `endAlgEquivOfSimple` infrastructure, together with
modular Verlinde fusion rings (`ModularFusionRing`), categorical modular realizations, and
concrete low-rank and cyclic quantum-double witnesses.

## Main declarations

- `hopfLink`, `categoricalSMatrix`, `IsModularCategory`, `BraidedRev`: categorical Hopf link,
  symmetric $S$-matrix, nondegeneracy modularity predicate, and braiding-reversed ribbon category.
- `ModularFusionRing`, `ModularFusionRing.globalDim`, `ModularFusionRing.verlinde_character_law`,
  `ModularFusionRing.qdim_mul`, `ModularFusionRing.fusion_assoc`, `ModularFusionRing.Equiv`,
  `ModularFusionRing.equivOfSMatrixAndTwist`: Verlinde fusion rings, associativity, and uniqueness.
- `ModularFusionRing.rev`, `ModularFusionRing.deligneProd`, `ModularFusionRing.restrict`:
  conjugation reversal, Deligne product, and $S$-orthogonal fusion-subcategory restriction.
- `IsModularRealization`, `HasModularRealization`, `ExistsModularRealization`,
  `existsModularRealization_trivial`: categorical modular realizations, modularity deduction,
  equivalence/reversal transport, and the canonical realization on `FGModuleCat ℂ`.
- `ModularFusionRing.trivial`, `ModularFusionRing.semion`, `ModularFusionRing.chiralZ3`
  (`chiralZ3_not_equiv_rev`), `ModularFusionRing.fibonacci`, `ModularFusionRing.spin8Level1`,
  `ModularFusionRing.kitaevQuantumDouble` (`kitaevQuantumDouble_globalDim`): concrete witnesses.
-/

@[expose] public section
namespace CategoryTheory
open Category Limits MonoidalCategory BraidedCategory ExactPairing
open scoped ZeroObject Matrix
universe v u w

/-! ### Categorical Hopf Links, $S$-Matrices, and Modularity -/
section HopfLink
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]

/-- The categorical Hopf link `s_{X, Y} = tr(β_{X, Y} ≫ β_{Y, X}) : 𝟙_ C ⟶ 𝟙_ C` in a braided
spherical category. -/
noncomputable def hopfLink (X Y : C) : 𝟙_ C ⟶ 𝟙_ C := TauCeti.trace ((β_ X Y).hom ≫ (β_ Y X).hom)
/-- Definitional unfolding of `hopfLink`. -/
lemma hopfLink_def (X Y : C) : hopfLink X Y = TauCeti.trace ((β_ X Y).hom ≫ (β_ Y X).hom) := rfl
/-- The categorical Hopf link is symmetric in its two arguments. -/
theorem hopfLink_symm (X Y : C) : hopfLink X Y = hopfLink Y X :=
  TauCeti.trace_comm (β_ X Y).hom (β_ Y X).hom
/-- The Hopf link of the tensor unit with an object equals its quantum dimension. -/
@[simp] theorem hopfLink_unit_left (X : C) : hopfLink (𝟙_ C) X = TauCeti.quantumDim X := by
  have h : (β_ (𝟙_ C) X).hom ≫ (β_ X (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ X) := by
    simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
  rw [hopfLink_def, h, TauCeti.trace_id]; exact TauCeti.quantumDim_congr (λ_ X)
/-- The Hopf link of an object with the tensor unit equals its quantum dimension. -/
@[simp] theorem hopfLink_unit_right (X : C) : hopfLink X (𝟙_ C) = TauCeti.quantumDim X := by
  rw [hopfLink_symm, hopfLink_unit_left]
/-- The categorical Hopf link is invariant under isomorphisms in both arguments. -/
theorem hopfLink_eq_of_iso {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') :
    hopfLink X Y = hopfLink X' Y' := by
  have hconj : (tensorIso eX eY).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (tensorIso eX eY).hom =
      (β_ X' Y').hom ≫ (β_ Y' X').hom := by
    simp only [tensorIso_inv, tensorIso_hom, Category.assoc]
    rw [braiding_naturality_assoc, braiding_naturality_assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.comp_id]
  rw [hopfLink_def, hopfLink_def, ← hconj, TauCeti.trace_conj]
end HopfLink

section CategoricalSMatrix
variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)]

/-- The categorical $S$-matrix of a $k$-linear braided spherical category with simple unit over an
algebraically closed field `k`, indexed by `TauCeti.SimpleClasses C`. -/
noncomputable def categoricalSMatrix :
    Matrix (TauCeti.SimpleClasses C) (TauCeti.SimpleClasses C) k :=
  Matrix.of fun S T ↦ TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (hopfLink S.repr T.repr))
/-- Definitional unfolding of `categoricalSMatrix`. -/
lemma categoricalSMatrix_def : categoricalSMatrix k C = Matrix.of fun S T ↦
    TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (hopfLink S.repr T.repr)) := rfl
/-- Entry `(S, T)` of `categoricalSMatrix k C` as the scalar Hopf link of `S.repr` and
`T.repr`. -/
@[simp, grind =] lemma categoricalSMatrix_apply (S T : TauCeti.SimpleClasses C) :
    categoricalSMatrix k C S T =
      TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (hopfLink S.repr T.repr)) := rfl
/-- The categorical $S$-matrix is symmetric. -/
@[simp] theorem categoricalSMatrix_transpose :
    (categoricalSMatrix k C)ᵀ = categoricalSMatrix k C := by ext S T; simp [hopfLink_symm]

/-- A $k$-linear braided spherical category with simple unit and finitely many simple isomorphism
classes is *modular* when its categorical $S$-matrix has nonzero determinant. -/
class IsModularCategory [Fintype (TauCeti.SimpleClasses C)] : Prop where
  /-- The categorical $S$-matrix has nonzero determinant. -/
  det_sMatrix_ne_zero :
    let _ := Classical.decEq (TauCeti.SimpleClasses C)
    (categoricalSMatrix k C).det ≠ 0

/-- Characterization of `IsModularCategory k C` as nonvanishing of `(categoricalSMatrix k C).det`
with respect to any `DecidableEq` instance. -/
theorem isModularCategory_iff [Fintype (TauCeti.SimpleClasses C)]
    [DecidableEq (TauCeti.SimpleClasses C)] :
    IsModularCategory k C ↔ (categoricalSMatrix k C).det ≠ 0 :=
  ⟨fun h ↦ by convert h.det_sMatrix_ne_zero, fun h ↦ ⟨by convert h⟩⟩
end CategoricalSMatrix

/-! ### Braiding Reversal -/

/-- Type synonym equipping a braided monoidal category `C` with the reversed braiding
`β^rev_{X, Y} = β_{Y, X}⁻¹` and inverted balancing twist `θ^rev_X = θ_X⁻¹`. -/
@[ext] structure BraidedRev (C : Type u) where
  /-- The underlying object of `C`. -/
  unrev : C

namespace BraidedRev
/-- Wrap an object of `C` as an object of `BraidedRev C`. -/
def of {C : Type u} (X : C) : BraidedRev C := ⟨X⟩
/-- Unwrapping `BraidedRev.of X` recovers `X`. -/
@[simp, grind =] lemma unrev_of {C : Type u} (X : C) : (of X).unrev = X := rfl
/-- Wrapping `X.unrev` recovers `X`. -/
@[simp, grind =] lemma of_unrev {C : Type u} (X : BraidedRev C) : of X.unrev = X := rfl

section CategoryInstances
variable {C : Type u} [Category.{v} C]

/-- Category structure on `BraidedRev C`, identical to `C`. -/
instance instCategory : Category.{v} (BraidedRev C) where
  Hom X Y := X.unrev ⟶ Y.unrev
  id X := 𝟙 X.unrev
  comp f g := CategoryStruct.comp (obj := C) f g

/-- Forgetful functor from `BraidedRev C` to `C`. -/
def unrevFunctor (C : Type u) [Category.{v} C] : BraidedRev C ⥤ C where
  obj X := X.unrev; map f := f
/-- Embedding functor from `C` to `BraidedRev C`. -/
def ofFunctor (C : Type u) [Category.{v} C] : C ⥤ BraidedRev C where obj X := of X; map f := f
/-- Canonical equivalence (isomorphism) of categories `BraidedRev C ≌ C`. -/
def equiv (C : Type u) [Category.{v} C] : BraidedRev C ≌ C :=
  ⟨unrevFunctor C, ofFunctor C, Iso.refl _, Iso.refl _, fun X ↦ Category.comp_id (𝟙 X.unrev)⟩

/-- Preadditive structure on `BraidedRev C` inherited from `C`. -/
instance instPreadditive [Preadditive C] : Preadditive (BraidedRev C) :=
  ⟨fun X Y ↦ inferInstanceAs (AddCommGroup (X.unrev ⟶ Y.unrev)),
    fun _ _ _ f f' g ↦ @Preadditive.add_comp C _ _ _ _ _ f f' g,
    fun _ _ _ f g g' ↦ @Preadditive.comp_add C _ _ _ _ _ f g g'⟩
/-- `R`-linear structure on `BraidedRev C` inherited from `C`. -/
instance instLinear (R : Type*) [Semiring R] [Preadditive C] [Linear R C] :
    Linear R (BraidedRev C) :=
  ⟨fun X Y ↦ inferInstanceAs (Module R (X.unrev ⟶ Y.unrev)),
    fun _ _ _ r f g ↦ @Linear.smul_comp R _ C _ _ _ _ _ _ r f g,
    fun _ _ _ f r g ↦ @Linear.comp_smul R _ C _ _ _ _ _ _ f r g⟩
/-- `BraidedRev.unrevFunctor C` is additive. -/
instance instAdditiveUnrevFunctor [Preadditive C] : (unrevFunctor C).Additive where
/-- `BraidedRev.ofFunctor C` is additive. -/
instance instAdditiveOfFunctor [Preadditive C] : (ofFunctor C).Additive where
/-- Zero object in `BraidedRev C` inherited from `C`. -/
instance instHasZeroObject [HasZeroObject C] : HasZeroObject (BraidedRev C) where
  zero := ⟨of (0 : C),
    fun Y ↦ ⟨⟨⟨(isZero_zero C).to_ Y.unrev⟩, fun f ↦ (isZero_zero C).eq_of_src f _⟩⟩,
    fun X ↦ ⟨⟨⟨(isZero_zero C).from_ X.unrev⟩, fun f ↦ (isZero_zero C).eq_of_tgt f _⟩⟩⟩
/-- `BraidedRev C` has limits of shape `J` whenever `C` does. -/
instance instHasLimitsOfShape {J : Type*} [Category* J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (BraidedRev C) :=
  Adjunction.hasLimitsOfShape_of_equivalence (equiv C).functor
/-- `BraidedRev C` has finite products whenever `C` does. -/
instance instHasFiniteProducts [HasFiniteProducts C] : HasFiniteProducts (BraidedRev C) :=
  ⟨fun _ ↦ inferInstance⟩
/-- `BraidedRev C` has finite biproducts whenever `C` is preadditive with finite biproducts. -/
instance instHasFiniteBiproducts [Preadditive C] [HasFiniteBiproducts C] :
    HasFiniteBiproducts (BraidedRev C) := HasFiniteBiproducts.of_hasFiniteProducts
/-- Abelian structure on `BraidedRev C` transferred along `BraidedRev.equiv C`. -/
noncomputable instance instAbelian [Abelian C] : Abelian (BraidedRev C) :=
  abelianOfEquivalence (equiv C).functor
/-- Finite semisimplicity of `BraidedRev C` transferred from `C`. -/
noncomputable instance instIsFiniteSemisimpleCategory [Abelian C]
    [TauCeti.IsFiniteSemisimpleCategory C] : TauCeti.IsFiniteSemisimpleCategory (BraidedRev C) :=
  TauCeti.IsFiniteSemisimpleCategory.of_equivalence (equiv C).symm
/-- Wrapping a simple object of `C` yields a simple object of `BraidedRev C`. -/
instance instSimpleOf [Preadditive C] (X : C) [Simple X] : Simple (of X) :=
  CategoryTheory.simple_obj (equiv C).symm.functor X

end CategoryInstances

section MonoidalInstances
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Monoidal category structure on `BraidedRev C`, identical to `C`. -/
instance instMonoidalCategory : MonoidalCategory (BraidedRev C) :=
  { tensorObj := fun X Y ↦ of (X.unrev ⊗ Y.unrev)
    whiskerLeft := fun X _ _ f ↦ MonoidalCategory.whiskerLeft (C := C) X.unrev f
    whiskerRight := fun f Y ↦ MonoidalCategory.whiskerRight (C := C) f Y.unrev
    tensorUnit := of (𝟙_ C)
    associator := fun X Y Z ↦ ⟨(α_ X.unrev Y.unrev Z.unrev).hom, (α_ X.unrev Y.unrev Z.unrev).inv,
      (α_ X.unrev Y.unrev Z.unrev).hom_inv_id, (α_ X.unrev Y.unrev Z.unrev).inv_hom_id⟩
    leftUnitor := fun X ↦ ⟨(λ_ X.unrev).hom, (λ_ X.unrev).inv, (λ_ X.unrev).hom_inv_id,
      (λ_ X.unrev).inv_hom_id⟩
    rightUnitor := fun X ↦ ⟨(ρ_ X.unrev).hom, (ρ_ X.unrev).inv, (ρ_ X.unrev).hom_inv_id,
      (ρ_ X.unrev).inv_hom_id⟩
    tensorHom_def := fun f g ↦ @tensorHom_def C _ _ _ _ _ _ f g
    id_tensorHom_id := fun X Y ↦ @id_tensorHom_id C _ _ X.unrev Y.unrev
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      @tensorHom_comp_tensorHom C _ _ _ _ _ _ _ _ f₁ f₂ g₁ g₂
    whiskerLeft_id := fun X Y ↦ @whiskerLeft_id C _ _ X.unrev Y.unrev
    id_whiskerRight := fun X Y ↦ @id_whiskerRight C _ _ X.unrev Y.unrev
    associator_naturality := fun f₁ f₂ f₃ ↦ @associator_naturality C _ _ _ _ _ _ _ _ f₁ f₂ f₃
    leftUnitor_naturality := fun f ↦ @leftUnitor_naturality C _ _ _ _ f
    rightUnitor_naturality := fun f ↦ @rightUnitor_naturality C _ _ _ _ f
    pentagon := fun W X Y Z ↦ @pentagon C _ _ W.unrev X.unrev Y.unrev Z.unrev
    triangle := fun X Y ↦ @triangle C _ _ X.unrev Y.unrev }
/-- The tensor unit of `BraidedRev C` is simple whenever `𝟙_ C` is simple. -/
instance instSimpleTensorUnit [Preadditive C] [Simple (𝟙_ C)] : Simple (𝟙_ (BraidedRev C)) :=
  instSimpleOf (𝟙_ C)
/-- Finite-dimensionality of `End (𝟙_ (BraidedRev C))` inherited from `C`. -/
instance instFiniteDimensionalEndUnit (R : Type*) [Field R] [Preadditive C] [Linear R C]
    [FiniteDimensional R (𝟙_ C ⟶ 𝟙_ C)] :
    FiniteDimensional R (𝟙_ (BraidedRev C) ⟶ 𝟙_ (BraidedRev C)) :=
  inferInstanceAs (FiniteDimensional R (𝟙_ C ⟶ 𝟙_ C))
/-- Preadditive monoidal structure on `BraidedRev C` inherited from `C`. -/
instance instMonoidalPreadditive [Preadditive C] [MonoidalPreadditive C] :
    MonoidalPreadditive (BraidedRev C) where
  whiskerLeft_zero := fun {_ _ _} ↦ MonoidalPreadditive.whiskerLeft_zero (C := C)
  zero_whiskerRight := fun {_ _ _} ↦ MonoidalPreadditive.zero_whiskerRight (C := C)
  whiskerLeft_add := fun {_ _ _} f g ↦ MonoidalPreadditive.whiskerLeft_add (C := C) f g
  add_whiskerRight := fun {_ _ _} f g ↦ MonoidalPreadditive.add_whiskerRight (C := C) f g
/-- `R`-linear monoidal structure on `BraidedRev C` inherited from `C`. -/
instance instMonoidalLinear (R : Type*) [Semiring R] [Preadditive C] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C] : MonoidalLinear R (BraidedRev C) where
  whiskerLeft_smul := by intros; exact MonoidalLinear.whiskerLeft_smul (R := R) (C := C) _ _ _
  smul_whiskerRight := by intros; exact MonoidalLinear.smul_whiskerRight (R := R) (C := C) _ _ _
/-- Reversed braiding `β^rev_{X, Y} = β_{Y, X}⁻¹` on `BraidedRev C`. -/
instance instBraidedCategory [BraidedCategory C] : BraidedCategory (BraidedRev C) where
  braiding X Y := ⟨(β_ Y.unrev X.unrev).inv, (β_ Y.unrev X.unrev).hom,
    (β_ Y.unrev X.unrev).inv_hom_id, (β_ Y.unrev X.unrev).hom_inv_id⟩
  braiding_naturality_right X {_ _} f := braiding_inv_naturality_right (C := C) X.unrev f
  braiding_naturality_left {_ _} f Z := braiding_inv_naturality_left (C := C) f Z.unrev
  hexagon_forward X Y Z := (reverseBraiding C).hexagon_forward X.unrev Y.unrev Z.unrev
  hexagon_reverse X Y Z := (reverseBraiding C).hexagon_reverse X.unrev Y.unrev Z.unrev

/-- Right dual of an object in `BraidedRev C` inherited from `C`. -/
instance instHasRightDual (X : BraidedRev C) [HasRightDual X.unrev] : HasRightDual X where
  rightDual := of (X.unrevᘁ)
  exact := ⟨η_ X.unrev (X.unrevᘁ), ε_ X.unrev (X.unrevᘁ),
    ExactPairing.coevaluation_evaluation X.unrev (X.unrevᘁ),
    ExactPairing.evaluation_coevaluation X.unrev (X.unrevᘁ)⟩
/-- Left dual of an object in `BraidedRev C` inherited from `C`. -/
instance instHasLeftDual (X : BraidedRev C) [HasLeftDual X.unrev] : HasLeftDual X where
  leftDual := of (ᘁX.unrev)
  exact := ⟨η_ (ᘁX.unrev) X.unrev, ε_ (ᘁX.unrev) X.unrev,
    ExactPairing.coevaluation_evaluation (ᘁX.unrev) X.unrev,
    ExactPairing.evaluation_coevaluation (ᘁX.unrev) X.unrev⟩
/-- Rigid category structure on `BraidedRev C` inherited from `C`. -/
instance instRigidCategory [RigidCategory C] : RigidCategory (BraidedRev C) where
  rightDual X := instHasRightDual X
  leftDual X := instHasLeftDual X

private lemma rightMate_braidedRev {X X' Y Y' : C}
    (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (qX : ExactPairing (of X) (of X')) (qY : ExactPairing (of Y) (of Y'))
    (heX : @ExactPairing.evaluation (BraidedRev C) _ _ (of X) (of X') qX =
      @ExactPairing.evaluation C _ _ X X' pX)
    (heY : @ExactPairing.evaluation (BraidedRev C) _ _ (of Y) (of Y') qY =
      @ExactPairing.evaluation C _ _ Y Y' pY)
    (f : X ⟶ Y) : ExactPairing.rightMate qX qY f = ExactPairing.rightMate pX pY f := by
  refine @ExactPairing.rightHom_ext C _ _ X X' Y' pX _ _ ?_
  have h1 := @ExactPairing.rightMate_comp_evaluation (BraidedRev C) _ _ (of X) (of X')
    (of Y) (of Y') qX qY f
  have h2 := @ExactPairing.rightMate_comp_evaluation C _ _ X X' Y Y' pX pY f
  rw [heX, heY] at h1; exact h1.trans h2.symm

private lemma rightAdjointMate_braidedRev [RigidCategory C] {X Y : C} (f : X ⟶ Y) :
    let f' : of X ⟶ of Y := f; f'ᘁ = (fᘁ : Yᘁ ⟶ Xᘁ) := by
  intro f'
  rw [TauCeti.rightAdjointMate_eq_rightMate (C := BraidedRev C) f',
    TauCeti.rightAdjointMate_eq_rightMate (C := C) f]
  exact rightMate_braidedRev _ _ _ _ rfl rfl f

/-- Pivotal category structure on `BraidedRev C` inherited from `C`. -/
noncomputable instance instPivotalCategory [RigidCategory C] [TauCeti.PivotalCategory C] :
    TauCeti.PivotalCategory (BraidedRev C) where
  pivotalIso := NatIso.ofComponents
    (fun X ↦ ⟨(TauCeti.pivotalIsoApp X.unrev).hom, (TauCeti.pivotalIsoApp X.unrev).inv,
      (TauCeti.pivotalIsoApp X.unrev).hom_inv_id, (TauCeti.pivotalIsoApp X.unrev).inv_hom_id⟩)
    (fun {X Y} f ↦ by
      cases X with | mk X => cases Y with | mk Y =>
      let f0 : X ⟶ Y := f; let f' : of X ⟶ of Y := f0
      have h1 : f'ᘁ = (f0ᘁ : (Yᘁ : C) ⟶ (Xᘁ : C)) := rightAdjointMate_braidedRev f0
      have h2 : (f'ᘁ)ᘁ = (((f0ᘁ : (Yᘁ : C) ⟶ (Xᘁ : C))ᘁ) :
          ((Xᘁ : C)ᘁ : C) ⟶ ((Yᘁ : C)ᘁ : C)) := by
        rw [h1]; exact rightAdjointMate_braidedRev (f0ᘁ)
      exact (TauCeti.pivotalIsoApp_hom_naturality (C := C) f0).trans
        (congrArg ((TauCeti.pivotalIsoApp X).hom ≫ ·) h2.symm))
  pivotalIso_isMonoidal :=
    { unit := by
        rw [Functor.LaxMonoidal.id_ε, Category.id_comp, TauCeti.doubleRightDualFunctor_ε]
        have h := TauCeti.pivotalIsoApp_unit_hom (C := C)
        rw [TauCeti.doubleRightDualFunctor_ε] at h
        let eR := (RightRigidCategory.rightDual (𝟙_ (BraidedRev C))).exact
        let eC := (RightRigidCategory.rightDual (𝟙_ C)).exact
        have hi : (rightDualIso eR exactPairingUnit).inv =
            (rightDualIso eC exactPairingUnit).inv := by
          rw [ExactPairing.rightDualIso_inv, ExactPairing.rightDualIso_inv]
          exact rightMate_braidedRev _ _ _ _ rfl rfl (𝟙 (𝟙_ C))
        have hh : (rightDualIso eR exactPairingUnit).hom =
            (rightDualIso eC exactPairingUnit).hom := by
          rw [ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_hom]
          exact rightMate_braidedRev _ _ _ _ rfl rfl (𝟙 (𝟙_ C))
        have hrm :
            ExactPairing.rightMate
              (@HasRightDual.exact (BraidedRev C) _ _ _ (RightRigidCategory.rightDual _)) eR
              (rightDualIso eR exactPairingUnit).hom =
            ExactPairing.rightMate
              (@HasRightDual.exact C _ _ _ (RightRigidCategory.rightDual _)) eC
              (rightDualIso eC exactPairingUnit).hom :=
          (rightMate_braidedRev _ _ _ _ rfl rfl _).trans (congrArg (ExactPairing.rightMate _ _) hh)
        exact h.trans (congrArg₂ (· ≫ ·) hi.symm hrm.symm)
      tensor X Y := by
        cases X with | mk X => cases Y with | mk Y =>
        rw [Functor.LaxMonoidal.id_μ, Category.id_comp, TauCeti.doubleRightDualFunctor_μ]
        have h := TauCeti.pivotalIsoApp_tensor_hom (C := C) X Y
        rw [TauCeti.doubleRightDualFunctor_μ] at h
        have hti : (rightDualTensorIso (of (Yᘁ : C)) (of (Xᘁ : C))).inv =
            (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).inv :=
          @ExactPairing.rightHom_ext C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C))
            (((Yᘁ : C) ⊗ (Xᘁ : C))ᘁ : C) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) HasRightDual.exact
            _ _ ((TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation (C := BraidedRev C)
              (of (Yᘁ : C)) (of (Xᘁ : C))).trans
              (TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation
                (C := C) (Yᘁ : C) (Xᘁ : C)).symm)
        have hth : (rightDualTensorIso (of X) (of Y)).hom = (rightDualTensorIso X Y).hom :=
          @ExactPairing.rightHom_ext C _ _ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ((X ⊗ Y)ᘁ : C)
            inferInstance _ _ ((TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation
              (C := BraidedRev C) (of X) (of Y)).trans
              (TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation (C := C) X Y).symm)
        have hmate : ((rightDualTensorIso (of X) (of Y)).hom :
              of ((X ⊗ Y)ᘁ : C) ⟶ of ((Yᘁ : C) ⊗ (Xᘁ : C)))ᘁ =
            ((rightDualTensorIso X Y).hom)ᘁ := by
          rw [hth]; exact rightAdjointMate_braidedRev (rightDualTensorIso X Y).hom
        exact h.trans (congrArg
          (((TauCeti.pivotalIsoApp X).hom ⊗ₘ (TauCeti.pivotalIsoApp Y).hom) ≫ ·)
          (congrArg₂ (· ≫ ·) hti.symm hmate.symm)) }
private lemma pivotalIsoApp_hom_braidedRev [RigidCategory C] [TauCeti.PivotalCategory C] (X : C) :
    (TauCeti.pivotalIsoApp (of X)).hom = (TauCeti.pivotalIsoApp X).hom := by
  rw [← TauCeti.pivotalIso_hom_app (C := BraidedRev C)]; rfl
private lemma pivotalIsoApp_inv_braidedRev [RigidCategory C] [TauCeti.PivotalCategory C] (X : C) :
    (TauCeti.pivotalIsoApp (of X)).inv = (TauCeti.pivotalIsoApp X).inv := by
  rw [← TauCeti.pivotalIso_inv_app (C := BraidedRev C)]; rfl
private lemma leftTrace_braidedRev [RigidCategory C] [TauCeti.PivotalCategory C] {X : C}
    (f : X ⟶ X) : let f' : of X ⟶ of X := f; TauCeti.leftTrace f' = TauCeti.leftTrace f := by
  intro f'; rw [TauCeti.leftTrace_eq_pivotalIsoApp f', TauCeti.leftTrace_eq_pivotalIsoApp f,
    pivotalIsoApp_inv_braidedRev]; rfl
private lemma rightTrace_braidedRev [RigidCategory C] [TauCeti.PivotalCategory C] {X : C}
    (f : X ⟶ X) : let f' : of X ⟶ of X := f; TauCeti.rightTrace f' = TauCeti.rightTrace f := by
  intro f'; rw [TauCeti.rightTrace_eq_pivotalIsoApp f', TauCeti.rightTrace_eq_pivotalIsoApp f,
    pivotalIsoApp_hom_braidedRev]; rfl
/-- Spherical category structure on `BraidedRev C` inherited from `C`. -/
instance instSphericalCategory [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] : TauCeti.SphericalCategory (BraidedRev C) where
  leftTrace_eq_rightTrace {X} f := by
    cases X with | mk X =>
    let f0 : X ⟶ X := f
    exact (leftTrace_braidedRev f0).trans
      ((TauCeti.SphericalCategory.leftTrace_eq_rightTrace (C := C) f0).trans
        (rightTrace_braidedRev f0).symm)
/-- Traces in `BraidedRev C` agree with traces in `C`. -/
@[simp] theorem trace_braidedRev [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] {X : C} (f : X ⟶ X) :
    TauCeti.trace (C := BraidedRev C) (X := of X) f = TauCeti.trace (C := C) f := by
  let f' : of X ⟶ of X := f; change TauCeti.trace f' = TauCeti.trace f
  rw [TauCeti.trace_eq_leftTrace f', TauCeti.trace_eq_leftTrace f]; exact leftTrace_braidedRev f
/-- Quantum dimensions in `BraidedRev C` agree with quantum dimensions in `C`. -/
@[simp] theorem quantumDim_braidedRev [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] (X : C) :
    TauCeti.quantumDim (C := BraidedRev C) (of X) = TauCeti.quantumDim (C := C) X := by
  rw [← TauCeti.trace_id, ← TauCeti.trace_id]; exact trace_braidedRev (𝟙 X)
/-- Inverted balancing twist `θ^rev_X = θ_X⁻¹` on `BraidedRev C`. -/
instance instBalancedCategory [BraidedCategory C] [TauCeti.BalancedCategory C] :
    TauCeti.BalancedCategory (BraidedRev C) :=
  let θ := TauCeti.BalancedCategory.twist (C := C)
  { twist := NatIso.ofComponents
      (fun X ↦ ⟨θ.inv.app X.unrev, θ.hom.app X.unrev, θ.inv_hom_id_app X.unrev,
        θ.hom_inv_id_app X.unrev⟩)
      (fun f ↦ θ.inv.naturality f)
    twist_tensor X Y := by
      change θ.inv.app (X.unrev ⊗ Y.unrev) = (θ.inv.app X.unrev ⊗ₘ θ.inv.app Y.unrev) ≫
        (β_ Y.unrev X.unrev).inv ≫ (β_ X.unrev Y.unrev).inv
      rw [TauCeti.BalancedCategory.twist_inv_tensor, ← braiding_inv_naturality,
        ← braiding_inv_naturality_assoc]; dsimp only [Functor.id_obj] }
/-- Ribbon category structure on `BraidedRev C` inherited from `C`. -/
instance instRibbonCategory [BraidedCategory C] [RigidCategory C] [TauCeti.BalancedCategory C]
    [TauCeti.RibbonCategory C] : TauCeti.RibbonCategory (BraidedRev C) where
  twist_rightDual X := by
    cases X with | mk X =>
    let t : X ⟶ X := (TauCeti.BalancedCategory.twist (C := C)).inv.app X
    let t' : of X ⟶ of X := t
    change (TauCeti.BalancedCategory.twist (C := C)).inv.app (Xᘁ) = t'ᘁ
    rw [rightAdjointMate_braidedRev t]; exact TauCeti.RibbonCategory.twist_inv_rightDual (C := C) X
end MonoidalInstances
end BraidedRev

/-- The categorical Hopf link in `BraidedRev C` is the trace of the inverse double braiding in
`C`. -/
theorem hopfLink_braidedRev {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] (X Y : C) :
    hopfLink (BraidedRev.of X) (BraidedRev.of Y) =
      TauCeti.trace ((β_ Y X).inv ≫ (β_ X Y).inv) := by
  rw [hopfLink_def]; exact BraidedRev.trace_braidedRev ((β_ Y X).inv ≫ (β_ X Y).inv)

/-! ### Modular Verlinde Fusion Rings -/

/-- A modular Verlinde fusion ring over `ℂ` on a finite index set `I`, carrying fusion
multiplicities, positive real quantum dimensions, unit-norm ribbon twists, and a symmetric
Hermitian-orthogonal $S$-matrix satisfying ribbon balancing and the Verlinde formula. -/
structure ModularFusionRing (I : Type*) [Fintype I] [DecidableEq I] where
  /-- The tensor unit index. -/
  unit : I
  /-- The duality involution `i ↦ i*`. -/
  dual : I → I
  /-- The fusion multiplicities `N_{i, j}^k`. -/
  fusion : I → I → I → ℕ
  /-- The positive real quantum dimensions `d_i`. -/
  qdim : I → ℝ
  /-- The ribbon twists `θ_i`. -/
  twist : I → ℂ
  /-- The unnormalized modular $S$-matrix `S_{i, j}`. -/
  sMatrix : Matrix I I ℂ
  /-- The unit is self-dual. -/
  dual_unit : dual unit = unit
  /-- Duality is an involution. -/
  dual_dual (i : I) : dual (dual i) = i
  /-- Fusion multiplicities are symmetric in the two inputs. -/
  fusion_comm (i j k : I) : fusion i j k = fusion j i k
  /-- Left multiplication by the unit is the Kronecker delta. -/
  fusion_unit_left (i j : I) : fusion unit i j = if i = j then 1 else 0
  /-- The multiplicity of the unit in `i ⊗ j` detects duality `j = i*`. -/
  fusion_dual (i j : I) : fusion i j unit = if j = dual i then 1 else 0
  /-- Every simple object has strictly positive quantum dimension. -/
  qdim_pos (i : I) : 0 < qdim i
  /-- The unit has quantum dimension `1`. -/
  qdim_unit : qdim unit = 1
  /-- Dual objects have equal quantum dimension. -/
  qdim_dual (i : I) : qdim (dual i) = qdim i
  /-- The unit has trivial ribbon twist `1`. -/
  twist_unit : twist unit = 1
  /-- Dual objects have equal ribbon twist. -/
  twist_dual (i : I) : twist (dual i) = twist i
  /-- Every ribbon twist lies on the unit circle. -/
  norm_twist (i : I) : ‖twist i‖ = 1
  /-- The $S$-matrix is symmetric. -/
  sMatrix_symm (i j : I) : sMatrix i j = sMatrix j i
  /-- Row `unit` of the $S$-matrix records the quantum dimensions. -/
  sMatrix_unit_left (i : I) : sMatrix unit i = (qdim i : ℂ)
  /-- Row Hermitian orthogonality of the $S$-matrix. -/
  sMatrix_orthog (i j : I) :
    ∑ k : I, sMatrix i k * star (sMatrix j k) =
      if i = j then ((∑ m : I, qdim m ^ 2 : ℝ) : ℂ) else 0
  /-- The ribbon balancing relation expressing `S` via twists and fusion coefficients. -/
  balancing (i j : I) :
    sMatrix i j =
      (twist i)⁻¹ * (twist j)⁻¹ * ∑ k : I, (fusion i j k : ℂ) * twist k * (qdim k : ℂ)
  /-- The Verlinde formula expressing fusion coefficients from `S` and `qdim`. -/
  verlinde (a b c : I) :
    (fusion a b c : ℂ) =
      ((∑ m : I, qdim m ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ x : I, sMatrix a x * sMatrix b x * star (sMatrix c x) / (qdim x : ℂ)

namespace ModularFusionRing

section Basic
variable {I : Type*} [Fintype I] [DecidableEq I] (M : ModularFusionRing I)

/-- The global dimension `dim(M) = ∑ i, d_i²` of a modular fusion ring. -/
def globalDim : ℝ := ∑ i : I, M.qdim i ^ 2
/-- Definitional unfolding of `ModularFusionRing.globalDim`. -/
lemma globalDim_def : M.globalDim = ∑ i : I, M.qdim i ^ 2 := rfl
/-- The global dimension of a modular fusion ring is strictly positive. -/
theorem globalDim_pos : 0 < M.globalDim :=
  Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (M.qdim_pos i)) ⟨M.unit, Finset.mem_univ _⟩
/-- The global dimension of a modular fusion ring is nonzero. -/
theorem globalDim_ne_zero : M.globalDim ≠ 0 := M.globalDim_pos.ne'
/-- Every quantum dimension of a modular fusion ring is nonzero. -/
theorem qdim_ne_zero (i : I) : M.qdim i ≠ 0 := (M.qdim_pos i).ne'
/-- Every ribbon twist of a modular fusion ring is nonzero. -/
theorem twist_ne_zero (i : I) : M.twist i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [M.norm_twist]; norm_num)
/-- Since `‖θ_i‖ = 1`, complex conjugation of a ribbon twist equals its inverse. -/
theorem star_twist (i : I) : star (M.twist i) = (M.twist i)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [Complex.star_def, Complex.mul_conj', M.norm_twist]; norm_num)
/-- Column `unit` of the $S$-matrix records the quantum dimensions. -/
@[simp] theorem sMatrix_unit_right (i : I) : M.sMatrix i M.unit = (M.qdim i : ℂ) := by
  rw [M.sMatrix_symm, M.sMatrix_unit_left]

/-- Column Hermitian orthogonality of the $S$-matrix. -/
theorem sMatrix_col_orthog (i j : I) :
    ∑ k : I, star (M.sMatrix k i) * M.sMatrix k j = if i = j then (M.globalDim : ℂ) else 0 := by
  have h := M.sMatrix_orthog j i; simp only [M.sMatrix_symm, globalDim_def] at h ⊢
  calc ∑ k : I, star (M.sMatrix i k) * M.sMatrix j k
      = ∑ k : I, M.sMatrix j k * star (M.sMatrix i k) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = if i = j then ((∑ m : I, M.qdim m ^ 2 : ℝ) : ℂ) else 0 := by rw [h]; simp [eq_comm]
/-- Matrix form of $S$-matrix orthogonality: `S * Sᴴ = dim(M) • 1`. -/
theorem sMatrix_mul_conjTranspose :
    M.sMatrix * M.sMatrixᴴ = (M.globalDim : ℂ) • (1 : Matrix I I ℂ) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; exact M.sMatrix_orthog i j
/-- Every modular Verlinde fusion ring has an invertible $S$-matrix (`det S ≠ 0`). -/
theorem sMatrix_det_ne_zero : M.sMatrix.det ≠ 0 := by
  have h := congrArg Matrix.det M.sMatrix_mul_conjTranspose
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
  intro h0; rw [h0, zero_mul] at h
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero) h.symm
/-- **Verlinde character law**: `S_{a, x} S_{b, x} = d_x ∑_m N_{a, b}^m S_{m, x}`. -/
theorem verlinde_character_law (a b x : I) :
    M.sMatrix a x * M.sMatrix b x =
      (M.qdim x : ℂ) * ∑ m : I, (M.fusion a b m : ℂ) * M.sMatrix m x := by
  have hD : (M.globalDim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.globalDim_ne_zero
  have hq : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
  have hsum : ∑ m : I, (M.fusion a b m : ℂ) * M.sMatrix m x =
      M.sMatrix a x * M.sMatrix b x / (M.qdim x : ℂ) := by
    calc ∑ m : I, (M.fusion a b m : ℂ) * M.sMatrix m x
        = (M.globalDim : ℂ)⁻¹ * ∑ m : I, ∑ y : I,
            (M.sMatrix a y * M.sMatrix b y / (M.qdim y : ℂ)) *
              (star (M.sMatrix m y) * M.sMatrix m x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [M.verlinde a b m, ← globalDim_def, mul_assoc, Finset.sum_mul, Finset.mul_sum,
            Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (M.globalDim : ℂ)⁻¹ * ∑ y : I, (M.sMatrix a y * M.sMatrix b y / (M.qdim y : ℂ)) *
            ∑ m : I, star (M.sMatrix m y) * M.sMatrix m x := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = (M.globalDim : ℂ)⁻¹ *
            ((M.sMatrix a x * M.sMatrix b x / (M.qdim x : ℂ)) * (M.globalDim : ℂ)) := by
          congr 1; rw [Finset.sum_eq_single x]
          · rw [M.sMatrix_col_orthog x x]; simp
          · intro y _ hyx; rw [M.sMatrix_col_orthog y x]; simp [hyx]
          · intro hx; exact (hx (Finset.mem_univ x)).elim
      _ = M.sMatrix a x * M.sMatrix b x / (M.qdim x : ℂ) := by field_simp [hD]
  rw [hsum, mul_div_cancel₀ _ hq]
/-- Quantum dimensions form a character of the fusion ring: `d_a d_b = ∑_m N_{a, b}^m d_m`. -/
theorem qdim_mul (a b : I) :
    M.qdim a * M.qdim b = ∑ m : I, (M.fusion a b m : ℝ) * M.qdim m := by
  apply Complex.ofReal_injective; have h := M.verlinde_character_law a b M.unit
  simp only [M.sMatrix_unit_right, M.qdim_unit, Complex.ofReal_one, one_mul] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast] using h
/-- **Verlinde associativity**: the fusion coefficients of a modular fusion ring are
associative. -/
theorem fusion_assoc (a b c l : I) :
    ∑ m : I, M.fusion a b m * M.fusion m c l = ∑ m : I, M.fusion a m l * M.fusion b c m := by
  have htriple (u v w : I) :
      (∑ m : I, (M.fusion u v m : ℂ) * (M.fusion m w l : ℂ)) =
        (M.globalDim : ℂ)⁻¹ * ∑ x : I, M.sMatrix u x * M.sMatrix v x * M.sMatrix w x *
          star (M.sMatrix l x) / (M.qdim x : ℂ) ^ 2 := by
    calc ∑ m : I, (M.fusion u v m : ℂ) * (M.fusion m w l : ℂ)
        = (M.globalDim : ℂ)⁻¹ * ∑ x : I, (∑ m : I, (M.fusion u v m : ℂ) * M.sMatrix m x) *
            (M.sMatrix w x * star (M.sMatrix l x) / (M.qdim x : ℂ)) := by
          rw [Finset.mul_sum]
          trans ∑ m : I, ∑ x : I, (M.globalDim : ℂ)⁻¹ * ((M.fusion u v m : ℂ) * M.sMatrix m x *
            (M.sMatrix w x * star (M.sMatrix l x) / (M.qdim x : ℂ)))
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [M.verlinde m w l, ← globalDim_def, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (M.globalDim : ℂ)⁻¹ * ∑ x : I, M.sMatrix u x * M.sMatrix v x * M.sMatrix w x *
            star (M.sMatrix l x) / (M.qdim x : ℂ) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hq : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
          have hchar : ∑ m : I, (M.fusion u v m : ℂ) * M.sMatrix m x =
              M.sMatrix u x * M.sMatrix v x / (M.qdim x : ℂ) := by
            rw [eq_div_iff hq, mul_comm, ← M.verlinde_character_law u v x]
          rw [hchar]; field_simp [hq]
  apply Nat.cast_injective (R := ℂ); push_cast; rw [htriple a b c]
  have hrhs : ∑ m : I, (M.fusion a m l : ℂ) * (M.fusion b c m : ℂ) =
      ∑ m : I, (M.fusion b c m : ℂ) * (M.fusion m a l : ℂ) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm, M.fusion_comm m a l]
  rw [hrhs, htriple b c a]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
end Basic

/-! ### Equivalences and Verlinde Uniqueness -/

/-- An equivalence of modular Verlinde fusion rings is a bijection of simple labels preserving the
unit, fusion multiplicities, quantum dimensions, ribbon twists, and $S$-matrix. -/
structure Equiv {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M₁ : ModularFusionRing I) (M₂ : ModularFusionRing J) where
  /-- The underlying bijection on label sets. -/
  toEquiv : I ≃ J
  /-- The bijection preserves the tensor unit. -/
  map_unit : toEquiv M₁.unit = M₂.unit
  /-- The bijection preserves fusion multiplicities. -/
  map_fusion (a b c : I) : M₂.fusion (toEquiv a) (toEquiv b) (toEquiv c) = M₁.fusion a b c
  /-- The bijection preserves quantum dimensions. -/
  map_qdim (i : I) : M₂.qdim (toEquiv i) = M₁.qdim i
  /-- The bijection preserves ribbon twists. -/
  map_twist (i : I) : M₂.twist (toEquiv i) = M₁.twist i
  /-- The bijection preserves the $S$-matrix. -/
  map_sMatrix (i j : I) : M₂.sMatrix (toEquiv i) (toEquiv j) = M₁.sMatrix i j

namespace Equiv
variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {M₁ : ModularFusionRing I} {M₂ : ModularFusionRing J} {M₃ : ModularFusionRing K}
/-- Identity equivalence of a modular fusion ring. -/
def refl (M : ModularFusionRing I) : Equiv M M :=
  ⟨_root_.Equiv.refl I, rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Inverse of an equivalence of modular fusion rings. -/
def symm (e : Equiv M₁ M₂) : Equiv M₂ M₁ :=
  ⟨e.toEquiv.symm, by rw [← e.map_unit, _root_.Equiv.symm_apply_apply],
    fun a b c ↦ by
      simpa only [_root_.Equiv.apply_symm_apply] using
        (e.map_fusion (e.toEquiv.symm a) (e.toEquiv.symm b) (e.toEquiv.symm c)).symm,
    fun i ↦ by
      simpa only [_root_.Equiv.apply_symm_apply] using (e.map_qdim (e.toEquiv.symm i)).symm,
    fun i ↦ by
      simpa only [_root_.Equiv.apply_symm_apply] using (e.map_twist (e.toEquiv.symm i)).symm,
    fun i j ↦ by
      simpa only [_root_.Equiv.apply_symm_apply] using
        (e.map_sMatrix (e.toEquiv.symm i) (e.toEquiv.symm j)).symm⟩
/-- Composition of equivalences of modular fusion rings. -/
def trans (e₁ : Equiv M₁ M₂) (e₂ : Equiv M₂ M₃) : Equiv M₁ M₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, by simp [e₁.map_unit, e₂.map_unit],
    fun _ _ _ ↦ by simp [e₂.map_fusion, e₁.map_fusion], fun _ ↦ by simp [e₂.map_qdim, e₁.map_qdim],
    fun _ ↦ by simp [e₂.map_twist, e₁.map_twist],
    fun _ _ ↦ by simp [e₂.map_sMatrix, e₁.map_sMatrix]⟩
/-- The underlying bijection of `Equiv.refl M` is `_root_.Equiv.refl I`. -/
@[simp] lemma refl_toEquiv (M : ModularFusionRing I) : (refl M).toEquiv = _root_.Equiv.refl I := rfl
/-- The underlying bijection of `e.symm` is `e.toEquiv.symm`. -/
@[simp] lemma symm_toEquiv (e : Equiv M₁ M₂) : e.symm.toEquiv = e.toEquiv.symm := rfl
/-- The underlying bijection of `e₁.trans e₂` is `e₁.toEquiv.trans e₂.toEquiv`. -/
@[simp] lemma trans_toEquiv (e₁ : Equiv M₁ M₂) (e₂ : Equiv M₂ M₃) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := rfl
/-- Equivalent modular fusion rings have the same global dimension. -/
theorem map_globalDim (e : Equiv M₁ M₂) : M₂.globalDim = M₁.globalDim :=
  (Fintype.sum_equiv e.toEquiv _ _ fun i ↦ by rw [e.map_qdim]).symm
/-- Every equivalence of modular fusion rings automatically preserves duality. -/
theorem map_dual (e : Equiv M₁ M₂) (i : I) : e.toEquiv (M₁.dual i) = M₂.dual (e.toEquiv i) := by
  have h := e.map_fusion i (M₁.dual i) M₁.unit
  rw [e.map_unit, M₁.fusion_dual, M₂.fusion_dual] at h; by_contra hne; simp [hne] at h
end Equiv

/-- **Verlinde uniqueness**: any unit-preserving bijection between modular fusion rings matching
their $S$-matrices and ribbon twists automatically matches quantum dimensions and fusion rules,
giving an equivalence. -/
def equivOfSMatrixAndTwist {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M₁ : ModularFusionRing I} {M₂ : ModularFusionRing J} (e : I ≃ J)
    (hunit : e M₁.unit = M₂.unit)
    (hS : ∀ i j : I, M₂.sMatrix (e i) (e j) = M₁.sMatrix i j)
    (hθ : ∀ i : I, M₂.twist (e i) = M₁.twist i) : Equiv M₁ M₂ := by
  have hqdim : ∀ i : I, M₂.qdim (e i) = M₁.qdim i := fun i ↦ by
    apply Complex.ofReal_injective; rw [← M₂.sMatrix_unit_left, ← hunit, hS, M₁.sMatrix_unit_left]
  have hdim : (∑ m : J, M₂.qdim m ^ 2 : ℝ) = ∑ m : I, M₁.qdim m ^ 2 :=
    (Fintype.sum_equiv e _ _ fun m ↦ by rw [hqdim]).symm
  refine ⟨e, hunit, fun a b c ↦ ?_, hqdim, hθ, hS⟩
  apply Nat.cast_injective (R := ℂ); rw [M₂.verlinde, M₁.verlinde, hdim]
  exact congrArg _ (Fintype.sum_equiv e _ _ fun x ↦ by rw [hS, hS, hS, hqdim]).symm

/-! ### Reversal, Deligne Product, and $S$-Orthogonal Subcategory Restriction -/
private lemma sum_prod_sq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] (f₁ : I₁ → ℝ) (f₂ : I₂ → ℝ) :
    (∑ m : I₁ × I₂, (f₁ m.1 * f₂ m.2) ^ 2) = (∑ m₁ : I₁, f₁ m₁ ^ 2) * ∑ m₂ : I₂, f₂ m₂ ^ 2 := by
  simp_rw [mul_pow, Fintype.sum_prod_type, Finset.sum_mul_sum]
private lemma sum_prod_mul_sum {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (f : I₁ × I₂ → ℂ) (g₁ : I₁ → ℂ) (g₂ : I₂ → ℂ) (h : ∀ a b, f (a, b) = g₁ a * g₂ b) :
    ∑ k : I₁ × I₂, f k = (∑ k₁ : I₁, g₁ k₁) * ∑ k₂ : I₂, g₂ k₂ := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ h a b

section Constructions
variable {I I₁ I₂ : Type*} [Fintype I] [DecidableEq I] [Fintype I₁] [DecidableEq I₁]
  [Fintype I₂] [DecidableEq I₂]
/-- Braiding reversal `M.rev` of a modular fusion ring, conjugating ribbon twists and the
$S$-matrix while keeping fusion rules and quantum dimensions unchanged. -/
def rev (M : ModularFusionRing I) : ModularFusionRing I :=
  ⟨M.unit, M.dual, M.fusion, M.qdim, fun i ↦ star (M.twist i),
    Matrix.of fun i j ↦ star (M.sMatrix i j), M.dual_unit, M.dual_dual, M.fusion_comm,
    M.fusion_unit_left, M.fusion_dual, M.qdim_pos, M.qdim_unit, M.qdim_dual,
    by simp [M.twist_unit], fun _ ↦ by simp [M.twist_dual], fun _ ↦ by simp [M.norm_twist],
    fun _ _ ↦ by simp [M.sMatrix_symm], fun _ ↦ by simp [M.sMatrix_unit_left],
    fun i j ↦ by
      have h := congrArg star (M.sMatrix_orthog i j)
      simp only [map_sum, map_mul, apply_ite star, Complex.star_def, Complex.conj_ofReal,
        map_zero] at h
      simpa only [Matrix.of_apply, Complex.star_def] using h,
    fun i j ↦ by
      have h := congrArg star (M.balancing i j)
      simp only [map_mul, map_inv₀, map_sum, Complex.star_def, map_natCast,
        Complex.conj_ofReal] at h
      simpa only [Matrix.of_apply, Complex.star_def] using h,
    fun a b c ↦ by
      have h := congrArg star (M.verlinde a b c)
      simp only [map_natCast, map_mul, map_inv₀, map_sum, map_div₀, Complex.star_def,
        Complex.conj_ofReal] at h
      simpa only [Matrix.of_apply, Complex.star_def] using h⟩
section RevSimp
variable (M : ModularFusionRing I)
/-- The tensor unit of `M.rev` agrees with `M.unit`. -/
@[simp, grind =] lemma rev_unit : M.rev.unit = M.unit := rfl
/-- The duality involution of `M.rev` agrees with `M.dual`. -/
@[simp, grind =] lemma rev_dual (i : I) : M.rev.dual i = M.dual i := rfl
/-- The fusion multiplicities of `M.rev` agree with `M.fusion`. -/
@[simp, grind =] lemma rev_fusion (a b c : I) : M.rev.fusion a b c = M.fusion a b c := rfl
/-- The quantum dimensions of `M.rev` agree with `M.qdim`. -/
@[simp, grind =] lemma rev_qdim (i : I) : M.rev.qdim i = M.qdim i := rfl
/-- The ribbon twists of `M.rev` are complex conjugates of `M.twist`. -/
@[simp, grind =] lemma rev_twist (i : I) : M.rev.twist i = star (M.twist i) := rfl
/-- The $S$-matrix of `M.rev` is entrywise complex conjugate to `M.sMatrix`. -/
@[simp, grind =] lemma rev_sMatrix (i j : I) : M.rev.sMatrix i j = star (M.sMatrix i j) := rfl
/-- Braiding reversal preserves the global dimension. -/
@[simp] theorem rev_globalDim : M.rev.globalDim = M.globalDim := rfl
end RevSimp

/-- Deligne product `M₁ ⊠ M₂` of two modular fusion rings on `I₁ × I₂`. -/
def deligneProd (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂) :
    ModularFusionRing (I₁ × I₂) :=
  ⟨(M₁.unit, M₂.unit), fun p ↦ (M₁.dual p.1, M₂.dual p.2),
    fun p q r ↦ M₁.fusion p.1 q.1 r.1 * M₂.fusion p.2 q.2 r.2,
    fun p ↦ M₁.qdim p.1 * M₂.qdim p.2, fun p ↦ M₁.twist p.1 * M₂.twist p.2,
    Matrix.of fun p q ↦ M₁.sMatrix p.1 q.1 * M₂.sMatrix p.2 q.2,
    Prod.ext M₁.dual_unit M₂.dual_unit, fun p ↦ Prod.ext (M₁.dual_dual p.1) (M₂.dual_dual p.2),
    fun _ _ _ ↦ by rw [M₁.fusion_comm, M₂.fusion_comm],
    fun p q ↦ by
      rw [M₁.fusion_unit_left, M₂.fusion_unit_left]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2],
    fun p q ↦ by
      rw [M₁.fusion_dual, M₂.fusion_dual]
      by_cases h1 : q.1 = M₁.dual p.1 <;> by_cases h2 : q.2 = M₂.dual p.2 <;>
        simp [Prod.ext_iff, h1, h2],
    fun p ↦ mul_pos (M₁.qdim_pos p.1) (M₂.qdim_pos p.2), by simp [M₁.qdim_unit, M₂.qdim_unit],
    fun _ ↦ by simp [M₁.qdim_dual, M₂.qdim_dual], by simp [M₁.twist_unit, M₂.twist_unit],
    fun _ ↦ by simp [M₁.twist_dual, M₂.twist_dual], fun _ ↦ by simp [M₁.norm_twist, M₂.norm_twist],
    fun _ _ ↦ by simp [M₁.sMatrix_symm, M₂.sMatrix_symm],
    fun _ ↦ by simp [M₁.sMatrix_unit_left, M₂.sMatrix_unit_left],
    fun p q ↦ by
      simp only [Matrix.of_apply]
      rw [sum_prod_mul_sum _ (fun k₁ ↦ M₁.sMatrix p.1 k₁ * star (M₁.sMatrix q.1 k₁))
          (fun k₂ ↦ M₂.sMatrix p.2 k₂ * star (M₂.sMatrix q.2 k₂))
          (fun _ _ ↦ by rw [star_mul']; ring),
        M₁.sMatrix_orthog, M₂.sMatrix_orthog, sum_prod_sq]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2],
    fun p q ↦ by
      simp only [Matrix.of_apply]; rw [M₁.balancing p.1 q.1, M₂.balancing p.2 q.2,
        sum_prod_mul_sum _ (fun k₁ ↦ (M₁.fusion p.1 q.1 k₁ : ℂ) * M₁.twist k₁ * (M₁.qdim k₁ : ℂ))
          (fun k₂ ↦ (M₂.fusion p.2 q.2 k₂ : ℂ) * M₂.twist k₂ * (M₂.qdim k₂ : ℂ))
          (fun _ _ ↦ by push_cast; ring)]; ring,
    fun a b c ↦ by
      simp only [Matrix.of_apply, Nat.cast_mul]
      rw [M₁.verlinde a.1 b.1 c.1, M₂.verlinde a.2 b.2 c.2, sum_prod_sq, Complex.ofReal_mul,
        mul_inv, sum_prod_mul_sum _
          (fun x₁ ↦ M₁.sMatrix a.1 x₁ * M₁.sMatrix b.1 x₁ * star (M₁.sMatrix c.1 x₁) /
            (M₁.qdim x₁ : ℂ))
          (fun x₂ ↦ M₂.sMatrix a.2 x₂ * M₂.sMatrix b.2 x₂ * star (M₂.sMatrix c.2 x₂) /
            (M₂.qdim x₂ : ℂ))
          (fun _ _ ↦ by rw [star_mul', Complex.ofReal_mul]; ring)]; ring⟩
section DeligneProdSimp
variable (M₁ : ModularFusionRing I₁) (M₂ : ModularFusionRing I₂)
/-- The tensor unit of `M₁.deligneProd M₂` is `(M₁.unit, M₂.unit)`. -/
@[simp, grind =] lemma deligneProd_unit : (M₁.deligneProd M₂).unit = (M₁.unit, M₂.unit) := rfl
/-- The duality involution of `M₁.deligneProd M₂` acts componentwise. -/
@[simp, grind =] lemma deligneProd_dual (p : I₁ × I₂) :
    (M₁.deligneProd M₂).dual p = (M₁.dual p.1, M₂.dual p.2) := rfl
/-- Fusion multiplicities of `M₁.deligneProd M₂` are products of factor multiplicities. -/
@[simp, grind =] lemma deligneProd_fusion (p q r : I₁ × I₂) :
    (M₁.deligneProd M₂).fusion p q r = M₁.fusion p.1 q.1 r.1 * M₂.fusion p.2 q.2 r.2 := rfl
/-- Quantum dimensions of `M₁.deligneProd M₂` are products of factor quantum dimensions. -/
@[simp, grind =] lemma deligneProd_qdim (p : I₁ × I₂) :
    (M₁.deligneProd M₂).qdim p = M₁.qdim p.1 * M₂.qdim p.2 := rfl
/-- Ribbon twists of `M₁.deligneProd M₂` are products of factor ribbon twists. -/
@[simp, grind =] lemma deligneProd_twist (p : I₁ × I₂) :
    (M₁.deligneProd M₂).twist p = M₁.twist p.1 * M₂.twist p.2 := rfl
/-- The $S$-matrix of `M₁.deligneProd M₂` is the Kronecker product of factor $S$-matrices. -/
@[simp, grind =] lemma deligneProd_sMatrix (p q : I₁ × I₂) :
    (M₁.deligneProd M₂).sMatrix p q = M₁.sMatrix p.1 q.1 * M₂.sMatrix p.2 q.2 := rfl
/-- The global dimension of a Deligne product is the product of global dimensions. -/
@[simp] theorem deligneProd_globalDim :
    (M₁.deligneProd M₂).globalDim = M₁.globalDim * M₂.globalDim := sum_prod_sq M₁.qdim M₂.qdim
end DeligneProdSimp

section Restrict
variable (M : ModularFusionRing I) (J : Finset I) (hunit : M.unit ∈ J)
  (hdual : ∀ i ∈ J, M.dual i ∈ J)
  (hfusion : ∀ i ∈ J, ∀ j ∈ J, ∀ k : I, M.fusion i j k ≠ 0 → k ∈ J)
  (horthog : ∀ i ∈ J, ∀ j ∈ J, ∑ k ∈ J, M.sMatrix i k * star (M.sMatrix j k) =
      if i = j then ((∑ m ∈ J, M.qdim m ^ 2 : ℝ) : ℂ) else 0)

/-- Restriction of a modular fusion ring `M` to an $S$-orthogonal fusion-closed subset
`J : Finset I`. -/
def restrict : ModularFusionRing {i // i ∈ J} :=
  ⟨⟨M.unit, hunit⟩, fun i ↦ ⟨M.dual i.val, hdual i.val i.property⟩,
    fun i j k ↦ M.fusion i.val j.val k.val,
    fun i ↦ M.qdim i.val, fun i ↦ M.twist i.val, Matrix.of fun i j ↦ M.sMatrix i.val j.val,
    Subtype.ext M.dual_unit, fun i ↦ Subtype.ext (M.dual_dual i.val),
    fun i j k ↦ M.fusion_comm i.val j.val k.val,
    fun i j ↦ by rw [M.fusion_unit_left]; by_cases h : i.val = j.val <;> simp [h, Subtype.ext_iff],
    fun i j ↦ by
      rw [M.fusion_dual]
      by_cases h : j.val = M.dual i.val <;> simp [h, Subtype.ext_iff],
    fun i ↦ M.qdim_pos i.val, M.qdim_unit, fun i ↦ M.qdim_dual i.val, M.twist_unit,
    fun i ↦ M.twist_dual i.val, fun i ↦ M.norm_twist i.val, fun i j ↦ M.sMatrix_symm i.val j.val,
    fun i ↦ M.sMatrix_unit_left i.val,
    fun i j ↦ by
      simp only [Matrix.of_apply, Finset.univ_eq_attach]
      rw [Finset.sum_attach J (fun k ↦ M.sMatrix i.val k * star (M.sMatrix j.val k)),
        Finset.sum_attach J (fun m ↦ M.qdim m ^ 2), horthog i.val i.property j.val j.property]
      by_cases h : i.val = j.val <;> simp [h, Subtype.ext_iff],
    fun i j ↦ by
      simp only [Matrix.of_apply, Finset.univ_eq_attach]
      rw [M.balancing i.val j.val,
        Finset.sum_attach J (fun k ↦ (M.fusion i.val j.val k : ℂ) * M.twist k * (M.qdim k : ℂ))]
      congr 1; refine (Finset.sum_subset (Finset.subset_univ J) fun k _ hk ↦ ?_).symm
      simp [show M.fusion i.val j.val k =
        0 by by_contra hne; exact hk (hfusion i.val i.property j.val j.property k hne)],
    fun a b c ↦ by
      simp only [Matrix.of_apply, Finset.univ_eq_attach]
      rw [Finset.sum_attach J (fun m ↦ M.qdim m ^ 2), Finset.sum_attach J (fun x ↦
        M.sMatrix a.val x * M.sMatrix b.val x * star (M.sMatrix c.val x) / (M.qdim x : ℂ))]
      have hDJ : ((∑ m ∈ J, M.qdim m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Finset.sum_pos (fun m _ ↦ sq_pos_of_pos (M.qdim_pos m)) ⟨M.unit, hunit⟩).ne'
      have hchar (x : I) : M.sMatrix a.val x * M.sMatrix b.val x / (M.qdim x : ℂ) =
          ∑ m ∈ J, (M.fusion a.val b.val m : ℂ) * M.sMatrix m x := by
        have hq : (M.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.qdim_ne_zero x)
        rw [div_eq_iff hq, M.verlinde_character_law a.val b.val x, mul_comm]; congr 1
        refine (Finset.sum_subset (Finset.subset_univ J) fun m _ hm ↦ ?_).symm
        simp [show M.fusion a.val b.val m = 0 by
          by_contra hne; exact hm (hfusion a.val a.property b.val b.property m hne)]
      have hsum :
          ∑ x ∈ J,
            M.sMatrix a.val x * M.sMatrix b.val x * star (M.sMatrix c.val x) / (M.qdim x : ℂ) =
            (M.fusion a.val b.val c.val : ℂ) * ((∑ m ∈ J, M.qdim m ^ 2 : ℝ) : ℂ) := by
        calc ∑ x ∈ J,
          M.sMatrix a.val x * M.sMatrix b.val x * star (M.sMatrix c.val x) / (M.qdim x : ℂ)
            = ∑ x ∈ J, (∑ m ∈ J, (M.fusion a.val b.val m : ℂ) * M.sMatrix m x) *
                star (M.sMatrix c.val x) :=
              Finset.sum_congr rfl fun x _ ↦ by rw [← hchar x, mul_div_right_comm]
          _ = ∑ m ∈ J, (M.fusion a.val b.val m : ℂ) *
                ∑ x ∈ J, M.sMatrix m x * star (M.sMatrix c.val x) := by
              simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
          _ = (M.fusion a.val b.val c.val : ℂ) * ((∑ m ∈ J, M.qdim m ^ 2 : ℝ) : ℂ) := by
              rw [Finset.sum_eq_single c.val (fun m hm hmc ↦
                by rw [horthog m hm c.val c.property]; simp [hmc])
                (fun hc ↦ (hc c.property).elim), horthog c.val c.property c.val c.property]; simp
      rw [hsum]; field_simp [hDJ]⟩

/-- The tensor unit of `M.restrict J ...` is `⟨M.unit, hunit⟩`. -/
@[simp, grind =] lemma restrict_unit :
    (M.restrict J hunit hdual hfusion horthog).unit = ⟨M.unit, hunit⟩ := rfl
/-- Fusion multiplicities of `M.restrict J ...` agree with `M.fusion`. -/
@[simp, grind =] lemma restrict_fusion (a b c : {i // i ∈ J}) :
    (M.restrict J hunit hdual hfusion horthog).fusion a b c = M.fusion a.val b.val c.val := rfl
/-- Quantum dimensions of `M.restrict J ...` agree with `M.qdim`. -/
@[simp, grind =] lemma restrict_qdim (i : {i // i ∈ J}) :
    (M.restrict J hunit hdual hfusion horthog).qdim i = M.qdim i.val := rfl
/-- Ribbon twists of `M.restrict J ...` agree with `M.twist`. -/
@[simp, grind =] lemma restrict_twist (i : {i // i ∈ J}) :
    (M.restrict J hunit hdual hfusion horthog).twist i = M.twist i.val := rfl
/-- The $S$-matrix of `M.restrict J ...` agrees with `M.sMatrix` on `J`. -/
@[simp, grind =] lemma restrict_sMatrix (i j : {i // i ∈ J}) :
    (M.restrict J hunit hdual hfusion horthog).sMatrix i j = M.sMatrix i.val j.val := rfl
/-- The global dimension of `M.restrict J ...` is `∑ i ∈ J, M.qdim i ^ 2`. -/
@[simp] theorem restrict_globalDim :
    (M.restrict J hunit hdual hfusion horthog).globalDim = ∑ i ∈ J, M.qdim i ^ 2 := by
  simp only [globalDim_def, restrict_qdim, Finset.univ_eq_attach]
  exact Finset.sum_attach J fun i ↦ M.qdim i ^ 2

end Restrict

end Constructions

end ModularFusionRing

/-! ### Categorical Modular Realizations -/

section ModularRealization

private lemma endAlgEquivOfSimple_braidedRev {C : Type u} [Category.{v} C] [Abelian C]
    [Linear ℂ C] [MonoidalCategory C] [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]
    (f : 𝟙_ C ⟶ 𝟙_ C) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ (BraidedRev C)) (End.of f) =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of f) := by
  rw [TauCeti.endAlgEquivOfSimple_apply_eq_iff]
  exact (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of f)).symm

private lemma end_of_sum {C : Type u} [Category.{v} C] [Preadditive C] {α : Type*} {X : C}
    (s : Finset α) (g : α → (X ⟶ X)) : End.of (∑ a ∈ s, g a) = ∑ a ∈ s, End.of (g a) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma twist_inv_conj {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [TauCeti.BalancedCategory C] {X Y : C} (e : X ≅ Y) :
    e.hom ≫ TauCeti.BalancedCategory.twist.inv.app Y ≫ e.inv =
      TauCeti.BalancedCategory.twist.inv.app X := by
  have hnat := TauCeti.BalancedCategory.twist.inv.naturality e.hom
  dsimp only [Functor.id_map, Functor.id_obj] at hnat
  rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A categorical modular realization of a modular fusion ring `M` on a `ℂ`-linear finite
semisimple spherical ribbon category `C` with simple tensor unit is a bijection
`e : I ≃ TauCeti.SimpleClasses C` matching the unit, tensor-product multiplicities, quantum
dimensions, ribbon twists, and Hopf links. -/
structure IsModularRealization {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (C : Type*) [Category* C] [Abelian C] [Linear ℂ C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
    [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]
    (e : I ≃ TauCeti.SimpleClasses C) : Prop where
  /-- The unit label maps to the simple class of the tensor unit. -/
  map_unit : e M.unit = TauCeti.SimpleClasses.classOf (𝟙_ C)
  /-- Tensor-product simple multiplicities match the fusion rules of `M`. -/
  map_fusion (i j k : I) :
    TauCeti.simpleMultiplicities ((e i).repr ⊗ (e j).repr) (e k) = M.fusion i j k
  /-- Categorical quantum dimensions match `M.qdim`. -/
  map_qdim (i : I) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim (e i).repr)) = (M.qdim i : ℂ)
  /-- Ribbon twists on simple representatives match `M.twist`. -/
  map_twist (i : I) :
    TauCeti.BalancedCategory.twist.hom.app (e i).repr = M.twist i • 𝟙 (e i).repr
  /-- Categorical Hopf links match `M.sMatrix`. -/
  map_sMatrix (i j : I) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink (e i).repr (e j).repr)) =
      M.sMatrix i j

/-- A category `C` has a modular realization of `M` if there exists a bijection
`e : I ≃ TauCeti.SimpleClasses C` witnessing `IsModularRealization M C e`. -/
def HasModularRealization {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) (C : Type*) [Category* C] [Abelian C] [Linear ℂ C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
    [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
    [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)] : Prop :=
  ∃ e : I ≃ TauCeti.SimpleClasses C, IsModularRealization M C e

/-- A modular Verlinde fusion ring `M` admits a categorical modular realization if there exists a
locally small (`Category.{0}`) `ℂ`-linear finite semisimple spherical ribbon category `C : Type 1`
carrying `HasModularRealization M C`. -/
def ExistsModularRealization {I : Type*} [Fintype I] [DecidableEq I]
    (M : ModularFusionRing I) : Prop :=
  ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
    (_ : TauCeti.IsFiniteSemisimpleCategory C) (_ : MonoidalCategory C)
    (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
    (_ : RigidCategory C) (_ : TauCeti.PivotalCategory C) (_ : TauCeti.SphericalCategory C)
    (_ : TauCeti.BalancedCategory C) (_ : TauCeti.RibbonCategory C)
    (_ : Simple (𝟙_ C)) (_ : FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)),
    HasModularRealization M C

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M M₁ : ModularFusionRing I} {M₂ : ModularFusionRing J}
  {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C]
  [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C] [TauCeti.RibbonCategory C]
  [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]

/-- Every category realizing a modular Verlinde fusion ring is a modular category. -/
theorem isModularCategory_of_isModularRealization [Fintype (TauCeti.SimpleClasses C)]
    {e : I ≃ TauCeti.SimpleClasses C} (h : IsModularRealization M C e) : IsModularCategory ℂ C := by
  classical
  rw [isModularCategory_iff]
  have hmat : Matrix.reindex e e M.sMatrix = categoricalSMatrix ℂ C := by
    ext S T; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, categoricalSMatrix_apply]
    simpa only [Equiv.apply_symm_apply] using (h.map_sMatrix (e.symm S) (e.symm T)).symm
  rw [← hmat, Matrix.det_reindex_self]; exact M.sMatrix_det_ne_zero

/-- Modular realizations transport along equivalences of modular fusion rings. -/
theorem IsModularRealization.of_equiv {e : I ≃ TauCeti.SimpleClasses C}
    (h : IsModularRealization M₁ C e) (φ : ModularFusionRing.Equiv M₁ M₂) :
    IsModularRealization M₂ C (φ.toEquiv.symm.trans e) where
  map_unit := by simp [Equiv.trans_apply, ← φ.map_unit, h.map_unit]
  map_fusion i j k := by
    simp only [Equiv.trans_apply, h.map_fusion]
    simpa only [Equiv.apply_symm_apply] using
      (φ.map_fusion (φ.toEquiv.symm i) (φ.toEquiv.symm j) (φ.toEquiv.symm k)).symm
  map_qdim i := by
    simp only [Equiv.trans_apply, h.map_qdim]
    simpa only [Equiv.apply_symm_apply] using congrArg Complex.ofReal
      (φ.map_qdim (φ.toEquiv.symm i)).symm
  map_twist i := by
    simp only [Equiv.trans_apply, h.map_twist]
    have ht := φ.map_twist (φ.toEquiv.symm i)
    rw [Equiv.apply_symm_apply] at ht; exact congrArg (· • 𝟙 _) ht.symm
  map_sMatrix i j := by
    simp only [Equiv.trans_apply, h.map_sMatrix]
    simpa only [Equiv.apply_symm_apply] using
      (φ.map_sMatrix (φ.toEquiv.symm i) (φ.toEquiv.symm j)).symm

/-- Reversing the braiding transports a categorical modular realization of `M` on `C` to a
categorical modular realization of `M.rev` on `BraidedRev C`. -/
theorem IsModularRealization.braidedRev {e : I ≃ TauCeti.SimpleClasses C}
    (h : IsModularRealization M C e) :
    IsModularRealization M.rev (BraidedRev C)
      (e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)) := by
  let θ := TauCeti.BalancedCategory.twist (C := C)
  let e' := e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm)
  let hη (i : I) : (e' i).repr ≅ BraidedRev.of (e i).repr :=
    TauCeti.SimpleClasses.equivApplyReprIso (BraidedRev.equiv C).symm (e i)
  have htw_inv (i : I) : θ.inv.app (e i).repr = star (M.twist i) • 𝟙 (e i).repr := by
    have h1 : θ.hom.app (e i).repr ≫ θ.inv.app (e i).repr = 𝟙 (e i).repr :=
      θ.hom_inv_id_app (e i).repr
    rw [h.map_twist i, Linear.smul_comp] at h1
    dsimp only [Functor.id_obj] at h1; rw [Category.id_comp] at h1
    have h2 := congrArg ((M.twist i)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ (M.twist_ne_zero i), one_smul] at h2
    rw [M.star_twist i, h2]
  refine ⟨?_, fun i j k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · let _ : Simple ((BraidedRev.equiv C).symm.functor.obj (𝟙_ C)) := BraidedRev.instSimpleOf (𝟙_ C)
    change TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm (e M.unit) = _
    rw [h.map_unit, TauCeti.SimpleClasses.equiv_apply_classOf]
    exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨Iso.refl _⟩
  · rw [TauCeti.simpleMultiplicities_eq_of_iso (tensorIso (hη i) (hη j))]
    exact (TauCeti.simpleMultiplicities_map_equivalence_apply (BraidedRev.equiv C).symm
      ((e i).repr ⊗ (e j).repr) (e k)).trans (h.map_fusion i j k)
  · rw [TauCeti.quantumDim_congr (hη i), BraidedRev.quantumDim_braidedRev,
      endAlgEquivOfSimple_braidedRev]; exact h.map_qdim i
  · change TauCeti.BalancedCategory.twist.hom.app (e' i).repr = star (M.twist i) • 𝟙 (e' i).repr
    have hnat := TauCeti.BalancedCategory.twist.hom.naturality (hη i).hom
    have happ : TauCeti.BalancedCategory.twist.hom.app (BraidedRev.of (e i).repr) =
        star (M.twist i) • 𝟙 (BraidedRev.of (e i).repr) := htw_inv i
    dsimp only [Functor.id_map, Functor.id_obj] at hnat
    rw [happ, Linear.comp_smul, Category.comp_id] at hnat
    simpa [Linear.smul_comp, Category.assoc] using congrArg (· ≫ (hη i).inv) hnat.symm
  · rw [hopfLink_eq_of_iso (hη i) (hη j), hopfLink_braidedRev, endAlgEquivOfSimple_braidedRev]
    have hinv_braid : (β_ (e j).repr (e i).repr).inv ≫ (β_ (e i).repr (e j).repr).inv =
        (M.twist i * M.twist j) • θ.inv.app ((e i).repr ⊗ (e j).repr) := by
      have htwt : θ.hom.app (e i).repr ⊗ₘ θ.hom.app (e j).repr =
          (M.twist i * M.twist j) • 𝟙 ((e i).repr ⊗ (e j).repr) := by
        rw [h.map_twist i, h.map_twist j, tensorHom_def, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_smul]
        dsimp only [Functor.id_obj]
        rw [id_whiskerRight, whiskerLeft_id, Category.comp_id, mul_comm]
      have hcomp := congrArg (· ≫ (θ.hom.app (e i).repr ⊗ₘ θ.hom.app (e j).repr))
        (TauCeti.BalancedCategory.twist_inv_tensor (e i).repr (e j).repr)
      dsimp only [Functor.id_obj] at hcomp
      rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
        θ.inv_hom_id_app (e i).repr, θ.inv_hom_id_app (e j).repr] at hcomp
      dsimp only [Functor.id_obj] at hcomp; rw [id_tensorHom_id, Category.comp_id, htwt,
        Linear.comp_smul, Category.comp_id] at hcomp; exact hcomp.symm
    rw [hinv_braid, TauCeti.trace_smul]
    obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples ((e i).repr ⊗ (e j).repr)
    let _ := hι; let _ := hf; let _ := hbf
    have htr_d : TauCeti.trace (θ.inv.app ((e i).repr ⊗ (e j).repr)) =
        ∑ a : ι, TauCeti.trace (θ.inv.app (f a)) := by
      have hcd : TauCeti.trace (θ.inv.app ((e i).repr ⊗ (e j).repr)) =
          TauCeti.trace (θ.inv.app (⨁ f)) := by
        rw [← twist_inv_conj d]; exact TauCeti.trace_conj d.symm _
      rw [hcd, TauCeti.trace_biproduct]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hna := θ.inv.naturality (biproduct.ι f a)
      dsimp only [Functor.id_map, Functor.id_obj] at hna
      rw [← Category.assoc, hna, Category.assoc, biproduct.ι_π_self, Category.comp_id]
    have htr_f (a : ι) : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C)
          (End.of (TauCeti.trace (θ.inv.app (f a)))) =
        star (M.twist (e.symm (TauCeti.SimpleClasses.classOf (f a)))) *
          (M.qdim (e.symm (TauCeti.SimpleClasses.classOf (f a))) : ℂ) := by
      let k := e.symm (TauCeti.SimpleClasses.classOf (f a))
      have hk : (e k).repr ≅ f a := by simpa [k] using TauCeti.SimpleClasses.classOfReprIso (f a)
      have htr : TauCeti.trace (θ.inv.app (f a)) =
          star (M.twist k) • TauCeti.quantumDim (e k).repr := by
        rw [← TauCeti.trace_conj hk.symm, Iso.symm_inv, Iso.symm_hom, twist_inv_conj hk, htw_inv k,
          TauCeti.trace_smul, TauCeti.trace_id]
      rw [htr, End.of_smul, map_smul, smul_eq_mul, h.map_qdim k]
    have hEnd : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of ((M.twist i * M.twist j) •
          TauCeti.trace (θ.inv.app ((e i).repr ⊗ (e j).repr)))) =
        M.twist i * M.twist j *
          ∑ k : I, (M.fusion i j k : ℂ) * star (M.twist k) * (M.qdim k : ℂ) := by
      rw [End.of_smul, map_smul, smul_eq_mul, htr_d, end_of_sum, map_sum]
      congr 1; simp_rw [htr_f]; classical
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset I))
        (g := fun a ↦ e.symm (TauCeti.SimpleClasses.classOf (f a))) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 2
      have hcard :
          (Finset.univ.filter (fun a ↦ e.symm (TauCeti.SimpleClasses.classOf (f a)) = k)).card =
            TauCeti.simpleMultiplicities ((e i).repr ⊗ (e j).repr) (e k) := by
        rw [TauCeti.simpleMultiplicities_apply_eq_card f d (e k), Nat.card_eq_fintype_card,
          Fintype.card_subtype]; congr 1; ext a; simp [Equiv.symm_apply_eq]
      rw [hcard, h.map_fusion i j k]
    have hbal := M.rev.balancing i j
    simp only [ModularFusionRing.rev_sMatrix, ModularFusionRing.rev_twist,
      ModularFusionRing.rev_fusion, ModularFusionRing.rev_qdim] at hbal
    rw [M.star_twist i, M.star_twist j, inv_inv, inv_inv] at hbal; exact hEnd.trans hbal.symm

/-- `HasModularRealization` transports along equivalences of modular fusion rings. -/
theorem HasModularRealization.of_equiv (h : HasModularRealization M₁ C)
    (φ : ModularFusionRing.Equiv M₁ M₂) : HasModularRealization M₂ C :=
  let ⟨e, he⟩ := h; ⟨φ.toEquiv.symm.trans e, he.of_equiv φ⟩
/-- Braiding reversal transports `HasModularRealization M C` to
`HasModularRealization M.rev (BraidedRev C)`. -/
theorem HasModularRealization.rev (h : HasModularRealization M C) :
    HasModularRealization M.rev (BraidedRev C) :=
  let ⟨e, he⟩ := h; ⟨e.trans (TauCeti.SimpleClasses.equiv (BraidedRev.equiv C).symm), he.braidedRev⟩

/-- `ExistsModularRealization` transports along equivalences of modular fusion rings. -/
theorem ExistsModularRealization.of_equiv (h : ExistsModularRealization M₁)
    (φ : ModularFusionRing.Equiv M₁ M₂) : ExistsModularRealization M₂ := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hR⟩ := h
  exact ⟨C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hR.of_equiv φ⟩
/-- Braiding reversal preserves `ExistsModularRealization`. -/
theorem ExistsModularRealization.rev (h : ExistsModularRealization M) :
    ExistsModularRealization M.rev := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hR⟩ := h
  exact ⟨BraidedRev C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hR.rev⟩
end ModularRealization

/-! ### Concrete Modular Verlinde Fusion Rings -/

namespace ModularFusionRing

/-- Construct a pointed modular fusion ring on a finite abelian group `G` from a quadratic twist
and its associated nondegenerate symmetric bicharacter. -/
def ofPointed {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (twist : G → ℂ) (s : G → G → ℂ)
    (ht0 : twist 0 = 1) (htneg : ∀ a, twist (-a) = twist a) (htnorm : ∀ a, ‖twist a‖ = 1)
    (hsym : ∀ a b, s a b = s b a) (hs0 : ∀ a, s 0 a = 1)
    (hchar : ∀ a b x, s a x * s b x = s (a + b) x)
    (horth : ∀ a b, ∑ x : G, s a x * star (s b x) = if a = b then (Fintype.card G : ℂ) else 0)
    (hbal : ∀ a b, s a b = (twist a)⁻¹ * (twist b)⁻¹ * twist (a + b)) : ModularFusionRing G :=
  ⟨0, (-·), fun a b c ↦ if a + b = c then 1 else 0, fun _ ↦ 1, twist, Matrix.of s, neg_zero,
    neg_neg, fun _ _ _ ↦ by rw [add_comm], fun _ _ ↦ by simp,
    fun a b ↦ by simp [add_eq_zero_iff_neg_eq, eq_comm],
    fun _ ↦ zero_lt_one, rfl, fun _ ↦ rfl, ht0, htneg, htnorm, hsym, fun _ ↦ by simp [hs0],
    fun a b ↦ by simpa [Matrix.of_apply] using horth a b,
    fun a b ↦ by
      simp only [Matrix.of_apply]
      rw [Finset.sum_eq_single (a + b) (fun k _ hk ↦ by simp [Ne.symm hk])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]; simp [hbal a b],
    fun a b c ↦ by
      simp only [Matrix.of_apply, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Complex.ofReal_natCast, Complex.ofReal_one, div_one]
      simp_rw [hchar, horth]; by_cases h : a + b = c <;> simp [h]⟩

/-- The rank-$1$ trivial modular fusion ring (`Vec(ℂ)`). -/
def trivial : ModularFusionRing Unit :=
  ⟨(), fun _ ↦ (), fun _ _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, Matrix.of fun _ _ ↦ 1, rfl, fun _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ zero_lt_one, rfl, fun _ ↦ rfl,
    rfl, fun _ ↦ rfl, fun _ ↦ by simp, fun _ _ ↦ rfl, fun _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
/-- The trivial modular fusion ring has global dimension `1`. -/
@[simp] theorem trivial_globalDim : trivial.globalDim = 1 := by simp [globalDim_def, trivial]

private lemma zmod3_eq (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

/-- The rank-$2$ semion modular fusion ring on `ZMod 2` with `θ_1 = i` and `dim = 2`. -/
def semion : ModularFusionRing (ZMod 2) :=
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ofPointed (fun i ↦ if i = 0 then 1 else Complex.I)
    (fun i j ↦ if i = 0 ∨ j = 0 then 1 else -1) (by simp)
    (fun i ↦ by rcases hz i with rfl | rfl <;> simp)
    (fun i ↦ by rcases hz i with rfl | rfl <;> simp)
    (fun i j ↦ by by_cases h1 : i = 0 <;> by_cases h2 : j = 0 <;> simp [h1, h2]) (fun _ ↦ by simp)
    (fun a b x ↦ by
      rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;>
        rcases hz x with rfl | rfl <;> simp [h10, h11])
    (fun a b ↦ by
      have hsum (f : ZMod 2 → ℂ) : ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two f
      simp only [hsum, ZMod.card, Nat.cast_ofNat]
      rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> simp [h10] <;> norm_num)
    (fun a b ↦ by rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> simp [h10, h11])
/-- The semion modular fusion ring has global dimension `2`. -/
@[simp] theorem semion_globalDim : semion.globalDim = 2 := by
  simp [globalDim_def, semion, ofPointed]

private lemma zmodExp_pow_nat (N : ℕ) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  rw [← Complex.exp_natCast_mul]; congr 1; ring
private lemma zmodExp_pow_card (N : ℕ) [NeZero N] :
    Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [zmodExp_pow_nat, show 2 * Real.pi * Complex.I * (N : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I by field_simp [hN], Complex.exp_two_pi_mul_I]
private lemma zmodExp_pow_val_add (N : ℕ) [NeZero N] (x y : ZMod N) :
    Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (x + y).val =
      Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ x.val *
        Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ y.val := by
  rw [ZMod.val_add]; conv_rhs =>
    rw [← pow_add, ← Nat.div_add_mod (x.val + y.val) N, pow_add, pow_mul, zmodExp_pow_card,
      one_pow, one_mul]
private lemma norm_zmodExp_pow (N : ℕ) (k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ k‖ = 1 := by
  rw [zmodExp_pow_nat, show 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
private lemma inv_zmodExp_pow_val (N : ℕ) [NeZero N] (x : ZMod N) :
    (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ x.val)⁻¹ =
      Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (-x).val :=
  (eq_inv_of_mul_eq_one_right (by
    rw [← zmodExp_pow_val_add, add_neg_cancel, ZMod.val_zero, pow_zero])).symm
private lemma star_zmodExp_pow_val (N : ℕ) [NeZero N] (x : ZMod N) :
    star (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ x.val) =
      Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (-x).val := by
  have hconj : Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ x.val *
      star (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ x.val) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_zmodExp_pow]; norm_num
  rw [eq_inv_of_mul_eq_one_right hconj, inv_zmodExp_pow_val]
private lemma sum_zmodExp_mul (N : ℕ) [NeZero N] (r : ZMod N) :
    ∑ t : ZMod N, Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (r * t).val =
      if r = 0 then (N : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp [ZMod.card]
  · simp only [hr, ↓reduceIte]
    have hshift : Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ r.val *
          ∑ t : ZMod N, Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (r * t).val =
        ∑ t : ZMod N, Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (r * t).val := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (_root_.Equiv.addLeft (1 : ZMod N)) _ _ fun t ↦ ?_
      simp only [_root_.Equiv.coe_addLeft]; rw [← zmodExp_pow_val_add]; congr 2; ring
    have hne : Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ r.val - 1 ≠ 0 := by
      intro h0; have h1 := sub_eq_zero.mp h0
      rw [zmodExp_pow_nat, Complex.exp_eq_one_iff] at h1; obtain ⟨n, hn⟩ := h1
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (r.val : ℂ) = (n : ℂ) * (N : ℂ) := mul_right_cancel₀ h2piI (by
        have h2' : 2 * Real.pi * Complex.I * (r.val : ℂ) =
            (n : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by
          simpa [div_mul_cancel₀ _ hN] using congrArg (· * (N : ℂ)) hn
        linear_combination h2')
      have hmul_int : (r.val : ℤ) = n * (N : ℤ) := by exact_mod_cast hmul
      have hlt : r.val < N := ZMod.val_lt r
      have hn0 : n = 0 := by
        by_contra hne
        have hpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
        rcases lt_or_gt_of_ne hne with hnlt | hngt
        · have : n * (N : ℤ) < 0 := mul_neg_of_neg_of_pos hnlt hpos; omega
        · have : (N : ℤ) ≤ n * (N : ℤ) := le_mul_of_one_le_left (le_of_lt hpos) (by omega); omega
      rw [hn0, zero_mul] at hmul_int; exact hr ((ZMod.val_eq_zero r).mp (by omega))
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self])).resolve_left hne

/-- The chiral pointed `ℤ/3ℤ` modular fusion ring (`dim = 3`, `θ_a = ω^{a²}`,
`S_{a, b} = ω^{2ab}`). -/
noncomputable def chiralZ3 : ModularFusionRing (ZMod 3) :=
  ofPointed (fun a ↦ Complex.exp (2 * Real.pi * Complex.I / 3) ^ (a * a).val)
    (fun a b ↦ Complex.exp (2 * Real.pi * Complex.I / 3) ^ (2 * a * b).val)
    (by simp) (fun _ ↦ by simp) (fun _ ↦ by exact norm_zmodExp_pow 3 _)
    (fun a b ↦ by congr 2; ring) (fun _ ↦ by simp)
    (fun a b x ↦ by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl, ← zmodExp_pow_val_add]; congr 2; ring)
    (fun a b ↦ by
      have hsum : ∑ c : ZMod 3, Complex.exp (2 * Real.pi * Complex.I / 3) ^ (2 * a * c).val *
            star (Complex.exp (2 * Real.pi * Complex.I / 3) ^ (2 * b * c).val) =
          ∑ c : ZMod 3, Complex.exp (2 * Real.pi * Complex.I / 3) ^ ((2 * (a - b)) * c).val :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl, star_zmodExp_pow_val, ← zmodExp_pow_val_add]
          congr 2; ring
      rw [hsum, show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl, sum_zmodExp_mul]
      have hiff : (2 : ZMod 3) * (a - b) = 0 ↔ a = b := by clear hsum; revert a b; decide
      simp [hiff, ZMod.card])
    (fun a b ↦ by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl, inv_zmodExp_pow_val, inv_zmodExp_pow_val,
        ← zmodExp_pow_val_add, ← zmodExp_pow_val_add]; congr 2; ring)
/-- The chiral pointed `ℤ/3ℤ` modular fusion ring has global dimension `3`. -/
@[simp] theorem chiralZ3_globalDim : chiralZ3.globalDim = 3 := by
  simp [globalDim_def, chiralZ3, ofPointed, ZMod.card]
/-- `chiralZ3` is strictly chiral: it is not equivalent to its braiding reversal
`chiralZ3.rev`. -/
theorem chiralZ3_not_equiv_rev : IsEmpty (Equiv chiralZ3 chiralZ3.rev) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 := e.map_twist (e.toEquiv.symm 1); rw [_root_.Equiv.apply_symm_apply] at h1
  have him_pos : 0 < (Complex.exp (2 * Real.pi * Complex.I / 3)).im := by
    rw [show (2 * Real.pi * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hval1 : ((1 : ZMod 3) * 1).val = 1 := by decide
  have hval2 : ((2 : ZMod 3) * 2).val = 1 := by decide
  have hrev1 : (chiralZ3.rev.twist 1).im = -(Complex.exp (2 * Real.pi * Complex.I / 3)).im := by
    simp only [rev_twist, chiralZ3, ofPointed, hval1, pow_one, Complex.star_def, Complex.conj_im]
  have hnonneg (i : ZMod 3) : 0 ≤ (chiralZ3.twist i).im := by
    rcases zmod3_eq i with rfl | rfl | rfl
    · simp [chiralZ3, ofPointed]
    · simp only [chiralZ3, ofPointed, hval1, pow_one]; exact le_of_lt him_pos
    · simp only [chiralZ3, ofPointed, hval2, pow_one]; exact le_of_lt him_pos
  have hcontra := hnonneg (e.toEquiv.symm 1); rw [← h1, hrev1] at hcontra; linarith

/-- The rank-$2$ Fibonacci modular fusion ring on `Bool` (`false = 1`, `true = τ`,
`d_τ = φ = (1 + √5) / 2`, `θ_τ = exp(4πi/5)`). -/
noncomputable def fibonacci : ModularFusionRing Bool :=
  ⟨false, id,
    fun a b c ↦ match a, b, c with
      | false, false, false | false, true, true | true, false, true
      | true, true, false | true, true, true => 1
      | _, _, _ => 0,
    fun b ↦ if b then Real.goldenRatio else 1,
    fun b ↦ if b then Complex.exp (4 * Real.pi * Complex.I / 5) else 1,
    Matrix.of fun a b ↦ match a, b with
      | false, false => 1 | false, true | true, false => (Real.goldenRatio : ℂ) | true, true => -1,
    rfl, fun _ ↦ rfl, fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl,
    fun a b ↦ by cases a <;> cases b <;> rfl, fun a b ↦ by cases a <;> cases b <;> rfl,
    fun b ↦ by cases b with | false => exact zero_lt_one | true => exact Real.goldenRatio_pos,
    rfl, fun _ ↦ rfl, rfl, fun _ ↦ rfl,
    fun b ↦ by
      cases b with | false => simp | true =>
        have harg : 4 * Real.pi * Complex.I / 5 = ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        simpa only [↓reduceIte, harg] using Complex.norm_exp_ofReal_mul_I (4 * Real.pi / 5),
    fun a b ↦ by cases a <;> cases b <;> rfl, fun b ↦ by cases b <;> simp,
    fun a b ↦ by
      cases a <;> cases b <;>
        simp only [Matrix.of_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false, one_pow, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one,
          Complex.star_def, Complex.conj_ofReal, map_one, map_neg] <;> ring,
    fun a b ↦ by
      set θ := Complex.exp (4 * Real.pi * Complex.I / 5)
      have hθ_add : θ + θ⁻¹ = -(Real.goldenRatio : ℂ) := by
        have harg : θ = Complex.exp (((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
          simp only [θ]; congr 1; push_cast; ring
        rw [harg, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg]
        have hcos : Real.cos (4 * Real.pi / 5) = -Real.goldenRatio / 2 := by
          rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
            Real.cos_pi_div_five, Real.goldenRatio]; ring
        apply Complex.ext
        · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re,
            Real.cos_neg, hcos]; ring
        · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
            Real.sin_neg]; ring
      have hne : θ ≠ 0 := Complex.exp_ne_zero _
      cases a <;> cases b <;>
        simp only [Matrix.of_apply, ↓reduceIte, Bool.false_eq_true, Fintype.sum_bool, inv_one,
          one_mul, mul_one, Nat.cast_zero, zero_mul, Nat.cast_one, Complex.ofReal_one, zero_add,
          add_zero, ← mul_assoc, inv_mul_cancel₀ hne]
      have hkey : θ⁻¹ + (Real.goldenRatio : ℂ) = -θ := by linear_combination hθ_add
      calc (-1 : ℂ) = θ⁻¹ * (-θ) := by rw [mul_neg, inv_mul_cancel₀ hne]
        _ = θ⁻¹ * (θ⁻¹ + (Real.goldenRatio : ℂ)) := by rw [hkey]
        _ = θ⁻¹ * θ⁻¹ * (θ * (Real.goldenRatio : ℂ) + 1) := by field_simp [hne]; ring,
    fun a b c ↦ by
      have hφne : (Real.goldenRatio : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero
      have hφsq : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
        exact_mod_cast Real.goldenRatio_sq
      have hDne : ((Real.goldenRatio : ℂ) ^ 2 + 1) ≠ 0 := by
        have : (0 : ℝ) < Real.goldenRatio ^ 2 + 1 := by positivity
        exact_mod_cast this.ne'
      cases a <;> cases b <;> cases c <;>
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_pow, Complex.ofReal_add,
          Complex.ofReal_pow, Complex.ofReal_one, Matrix.of_apply, Complex.star_def,
          Complex.conj_ofReal, map_one, map_neg, Nat.cast_one, Nat.cast_zero] <;>
        field_simp [hφne, hDne] <;> grind⟩
/-- The Fibonacci modular fusion ring has global dimension `φ² + 1`. -/
@[simp] theorem fibonacci_globalDim : fibonacci.globalDim = Real.goldenRatio ^ 2 + 1 := by
  simp [globalDim_def, fibonacci]

private def spin8SInt (p q : ZMod 2 × ZMod 2) : ℤ :=
  if p = (0, 0) ∨ q = (0, 0) ∨ p = q then 1 else -1
private def spin8TInt (p : ZMod 2 × ZMod 2) : ℤ := if p = (0, 0) then 1 else -1
private lemma spin8SInt_orthog : ∀ p q : ZMod 2 × ZMod 2,
    ∑ k : ZMod 2 × ZMod 2, spin8SInt p k * spin8SInt q k = if p = q then 4 else 0 := by decide
private lemma spin8SInt_bal : ∀ p q : ZMod 2 × ZMod 2,
    spin8SInt p q = spin8TInt p * spin8TInt q * spin8TInt (p + q) := by decide
private lemma spin8SInt_char : ∀ a b x : ZMod 2 × ZMod 2,
    spin8SInt a x * spin8SInt b x = spin8SInt (a + b) x := by decide
private lemma spin8S_eq_int (u v : ZMod 2 × ZMod 2) :
    (if u = (0, 0) ∨ v = (0, 0) ∨ u = v then (1 : ℂ) else -1) = (spin8SInt u v : ℂ) := by
  dsimp only [spin8SInt]; split_ifs <;> simp

/-- The rank-$4$ three-fermion `Spin(8)_1` modular fusion ring on `ZMod 2 × ZMod 2` (`dim = 4`,
`θ_0 = 1`, `θ_{ψ_a} = -1`). -/
def spin8Level1 : ModularFusionRing (ZMod 2 × ZMod 2) :=
  ofPointed (fun p ↦ if p = (0, 0) then 1 else -1)
    (fun p q ↦ if p = (0, 0) ∨ q = (0, 0) ∨ p = q then 1 else -1) rfl
    (fun p ↦ by have hneg : (-p = (0, 0)) ↔ p = (0, 0) := neg_eq_zero; simp [hneg])
    (fun p ↦ by by_cases h : p = (0, 0) <;> simp [h])
    (fun p q ↦ by
      by_cases h1 : p = (0, 0) <;> by_cases h2 : q = (0, 0) <;> by_cases h3 : p = q <;>
        simp [h1, h2, h3, eq_comm])
    (fun _ ↦ by change (if (0, 0) = (0, 0) ∨ _ then (1 : ℂ) else -1) = 1; simp)
    (fun a b x ↦ by simp only [spin8S_eq_int]; exact_mod_cast spin8SInt_char a b x)
    (fun p q ↦ by
      have h4 : (Fintype.card (ZMod 2 × ZMod 2) : ℂ) = 4 := by norm_num
      simp only [spin8S_eq_int, h4, Complex.star_def, map_intCast]
      simpa only [Int.cast_sum, Int.cast_mul, apply_ite Int.cast, Int.cast_ofNat, Int.cast_zero]
        using congrArg (Int.cast (R := ℂ)) (spin8SInt_orthog p q))
    (fun p q ↦ by
      have hT (u : ZMod 2 × ZMod 2) : (if u = (0, 0) then (1 : ℂ) else -1) = (spin8TInt u : ℂ) := by
        dsimp only [spin8TInt]; split_ifs <;> simp
      have hTinv (u : ZMod 2 × ZMod 2) : (spin8TInt u : ℂ)⁻¹ = (spin8TInt u : ℂ) := by
        dsimp only [spin8TInt]; split_ifs <;> norm_num
      simp only [spin8S_eq_int, hT, hTinv]; exact_mod_cast spin8SInt_bal p q)
/-- The `Spin(8)_1` modular fusion ring has global dimension `4`. -/
@[simp] theorem spin8Level1_globalDim : spin8Level1.globalDim = 4 := by
  simp [globalDim_def, spin8Level1, ofPointed]

/-- Kitaev's cyclic gauged quantum double `Z_N` on `ZMod N × ZMod N` (`rank = N²`,
`dim = N²`, `θ_{(a, b)} = ζ_N^{a b}`, `S_{(a₁, b₁), (a₂, b₂)} = ζ_N^{a₁ b₂ + a₂ b₁}`). -/
noncomputable def kitaevQuantumDouble (N : ℕ) [NeZero N] : ModularFusionRing (ZMod N × ZMod N) :=
  ofPointed (fun p ↦ Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (p.1 * p.2).val)
    (fun p q ↦ Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (p.1 * q.2 + q.1 * p.2).val)
    (by simp) (fun _ ↦ by simp) (fun _ ↦ by exact norm_zmodExp_pow N _)
    (fun p q ↦ by congr 2; ring) (fun _ ↦ by simp)
    (fun a b x ↦ by
      rw [← zmodExp_pow_val_add]; congr 2; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun p q ↦ by
      rw [sum_prod_mul_sum _
        (fun k₁ ↦ Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ ((p.2 - q.2) * k₁).val)
        (fun k₂ ↦ Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ ((p.1 - q.1) * k₂).val)
        (fun _ _ ↦ by
          rw [star_zmodExp_pow_val, ← zmodExp_pow_val_add, ← zmodExp_pow_val_add]; congr 2; ring),
        sum_zmodExp_mul, sum_zmodExp_mul]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
        simp [Prod.ext_iff, sub_eq_zero, h1, h2, Fintype.card_prod, ZMod.card])
    (fun p q ↦ by
      rw [inv_zmodExp_pow_val, inv_zmodExp_pow_val, ← zmodExp_pow_val_add, ← zmodExp_pow_val_add]
      congr 2; simp only [Prod.fst_add, Prod.snd_add]; ring)
/-- Kitaev's cyclic gauged quantum double `Z_N` has global dimension `N²`. -/
@[simp] theorem kitaevQuantumDouble_globalDim (N : ℕ) [NeZero N] :
    (kitaevQuantumDouble N).globalDim = (N : ℝ) ^ 2 := by
  simp [globalDim_def, kitaevQuantumDouble, ofPointed, sq, ZMod.card]
end ModularFusionRing

/-! ### Canonical Realization of `ModularFusionRing.trivial` on `FGModuleCat ℂ` -/

/-- The trivial modular fusion ring admits a canonical categorical modular realization on
`FGModuleCat ℂ`. -/
theorem existsModularRealization_trivial : ExistsModularRealization ModularFusionRing.trivial := by
  let FG := FGModuleCat.{0} ℂ
  let _ : TauCeti.BalancedCategory FG := TauCeti.balancedOfBraidedPivotal FG
  let _ : TauCeti.RibbonCategory FG := TauCeti.ribbonCategory_balancedOfBraidedPivotal
  let F := forget₂ FG (ModuleCat.{0} ℂ)
  have hunitSimple : Simple (𝟙_ FG) := by
    let _ : Simple (F.obj (𝟙_ FG)) := simple_of_isSimpleModule (R := ℂ) (M := ℂ)
    exact F.simple_of_simple_obj (𝟙_ FG)
  have hfinUnit : FiniteDimensional ℂ (𝟙_ FG ⟶ 𝟙_ FG) :=
    (LinearEquiv.mk ⟨⟨fun f : 𝟙_ FG ⟶ 𝟙_ FG ↦ f.hom.hom, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      (fun g ↦ ObjectProperty.homMk (ModuleCat.ofHom g))
      (fun _ ↦ rfl) (fun _ ↦ rfl)).symm.finiteDimensional
  have hisoUnit (S : TauCeti.SimpleClasses FG) : S = TauCeti.SimpleClasses.classOf (𝟙_ FG) := by
    obtain ⟨v, hv⟩ : ∃ v : S.repr, v ≠ 0 := by
      by_contra! hall; apply Simple.not_isZero S.repr
      rw [IsZero.iff_id_eq_zero]; ext x; exact hall x
    let f : 𝟙_ FG ⟶ S.repr :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ S.repr v))
    have hf : f ≠ 0 := fun h0 ↦ hv (by
      have h1 := congrArg (fun g : 𝟙_ FG ⟶ S.repr ↦ g.hom.hom (1 : ℂ)) h0
      change (1 : ℂ) • v = 0 at h1; simpa using h1)
    exact (TauCeti.SimpleClasses.classOf_repr S).symm.trans
      (TauCeti.SimpleClasses.classOf_eq_iff_exists_ne_zero.2 ⟨f, hf⟩).symm
  let e : Unit ≃ TauCeti.SimpleClasses FG :=
    ⟨fun _ ↦ TauCeti.SimpleClasses.classOf (𝟙_ FG), fun _ ↦ (), fun _ ↦ rfl,
      fun S ↦ (hisoUnit S).symm⟩
  refine ⟨FG, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hunitSimple, hfinUnit, e, ?_⟩
  have hrep : (e ()).repr ≅ 𝟙_ FG := TauCeti.SimpleClasses.classOfReprIso (𝟙_ FG)
  refine ⟨rfl, fun _ _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩
  · rw [TauCeti.simpleMultiplicities_eq_of_iso (tensorIso hrep hrep ≪≫ λ_ (𝟙_ FG))]
    simp [e, ModularFusionRing.trivial]
  · rw [TauCeti.quantumDim_congr hrep, TauCeti.quantumDim_unit]; simp [ModularFusionRing.trivial]
  · simp [TauCeti.balancedOfBraidedPivotal_twist_eq_refl, ModularFusionRing.trivial]
  · rw [hopfLink_eq_of_iso hrep hrep, hopfLink_unit_left, TauCeti.quantumDim_unit]
    simp [ModularFusionRing.trivial]

end CategoryTheory
