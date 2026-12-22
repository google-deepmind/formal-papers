module

public import PaperLib.CategoryTheory.Abelian.LocallyFinite.Basic
public import PaperLib.CategoryTheory.Linear.Prod
public import PaperLib.CategoryTheory.Linear.ScalarEndomorphism
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

import PaperLib.CategoryTheory.Abelian.ObjectLength.ModuleBridge
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Simple
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Multiring, Ring, Multitensor, and Tensor Categories and Two-Sided Serre Tensor-Ideals

This module introduces the standard categorical hierarchy of locally finite `k`-linear abelian
categories, biexact monoidal abelian categories, multiring, ring, multitensor, and tensor
categories over a field `k` (following Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*,
AMS 2015), together with two-sided tensor-ideals and two-sided Serre tensor-ideals.

## Main declarations

* `CategoryTheory.IsHomFiniteCategory`: every Hom-space in a `k`-linear preadditive category is
  finite-dimensional over `k`.
* `CategoryTheory.IsLocallyFiniteLinearAbelian`: a `k`-linear abelian category that is Hom-finite
  and in which every object has finite length (`IsLengthAbelianCat`).
* `CategoryTheory.IsBiexactMonoidal`: an abelian monoidal category whose left and right tensor
  functors `tensorLeft X` and `tensorRight X` preserve finite limits and finite colimits; proved
  automatically for every rigid abelian monoidal category (`instIsBiexactMonoidalOfRigidCategory`).
* `CategoryTheory.IsMultiringCategory`, `CategoryTheory.IsRingCategory`,
  `CategoryTheory.IsMultitensorCategory`, `CategoryTheory.IsTensorCategory`: the four standard
  EGNO classes, with `IsRingCategory.endUnitAlgEquiv`, `IsRingCategory.not_isZero_unit`,
  `IsRingCategory.indecomposable_unit`, `IsMultitensorCategory.isMultiringCategory`,
  `IsTensorCategory.isRingCategory`, and `IsTensorCategory.not_equiv_prod_nonzero` showing that
  `End (𝟙_ A) ≅ k` implies indecomposability as a direct sum of nonzero monoidal categories.
* `CategoryTheory.ObjectProperty.IsTwoSidedTensorIdeal` and
  `CategoryTheory.ObjectProperty.IsTwoSidedSerreTensorIdeal`: object properties (and Serre
  classes) closed under left and right tensoring with arbitrary objects, together with triviality
  when containing the unit object (`IsTwoSidedTensorIdeal.eq_top_of_prop_unit`).
* `FGModuleCat.isTensorCategory`: concrete non-degenerate witness showing that `FGModuleCat k`
  over any field `k` is a tensor category (and hence multitensor, ring, multiring, and locally
  finite `k`-linear abelian).

## References

* Zhenbang Zuo, Gongxiang Liu, *Quotient Category of a Multiring Category*, arXiv:2403.06244
  (2024) (source licensed under CC BY 4.0).
-/

public section

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject

namespace CategoryTheory

/-! ### Hom-finite and locally finite `k`-linear abelian categories -/

section LocallyFiniteLinear

variable (k : Type w) [Field k]

/-- A `k`-linear preadditive category is **Hom-finite** if every Hom-space `X ⟶ Y` is
finite-dimensional over `k`. -/
@[mk_iff]
class IsHomFiniteCategory (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A] : Prop where
  /-- Every Hom-space is finite-dimensional over `k`. -/
  finiteDimensional_hom : ∀ X Y : A, FiniteDimensional k (X ⟶ Y)

/-- A `k`-linear abelian category is **locally finite** (in the sense of Etingof–Gelaki–Nikshych–
Ostrik) if every Hom-space is finite-dimensional over `k` and every object has finite length. -/
@[mk_iff]
class IsLocallyFiniteLinearAbelian (A : Type u) [Category.{v} A] [Abelian A] [Linear k A] : Prop
    extends IsHomFiniteCategory k A, IsLengthAbelianCat A where

attribute [instance 10] IsLocallyFiniteLinearAbelian.toIsLengthAbelianCat

variable {k}

/-- A `k`-linear equivalence transfers `IsHomFiniteCategory`. -/
theorem Equivalence.isHomFiniteCategory_of_equiv {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear k B]
    (e : A ≌ B) [e.functor.Additive] [e.functor.Linear k] [IsHomFiniteCategory k A] :
    IsHomFiniteCategory k B where
  finiteDimensional_hom X Y := by
    have : FiniteDimensional k (e.inverse.obj X ⟶ e.inverse.obj Y) :=
      IsHomFiniteCategory.finiteDimensional_hom (k := k) _ _
    let f : (e.inverse.obj X ⟶ e.inverse.obj Y) ≃ₗ[k] (X ⟶ Y) :=
      { toFun g := (e.counitIso.inv.app X) ≫ e.functor.map g ≫ (e.counitIso.hom.app Y)
        invFun h := e.inverse.map h
        map_add' g₁ g₂ := by simp [Preadditive.comp_add, Preadditive.add_comp]
        map_smul' c g := by simp
        left_inv g := by
          apply e.functor.map_injective
          simp
        right_inv h := by simp [Equivalence.fun_inv_map] }
    exact Module.Finite.equiv f

private lemma inverse_linear_of_functor_linear {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear k B]
    (e : A ≌ B) [e.functor.Linear k] :
    e.inverse.Linear k where
  map_smul f r := by
    apply e.functor.map_injective
    have hc : ∀ {X Y : B} (g : X ⟶ Y),
        e.functor.map (e.inverse.map g) = e.counitIso.hom.app X ≫ g ≫ e.counitIso.inv.app Y := by
      intro X Y g
      have h := e.counitIso.hom.naturality g
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
      rw [← cancel_mono (e.counitIso.hom.app Y), h, Category.assoc, Category.assoc]
      simp
    rw [e.functor.map_smul, hc (r • f), hc f, Linear.smul_comp, Linear.comp_smul]

/-- A `k`-linear equivalence preserves and reflects `IsHomFiniteCategory`. -/
theorem Equivalence.isHomFiniteCategory_iff {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear k B]
    (e : A ≌ B) [e.functor.Additive] [e.functor.Linear k] [hia : e.inverse.Additive] :
    IsHomFiniteCategory k A ↔ IsHomFiniteCategory k B := by
  refine ⟨fun _ ↦ e.isHomFiniteCategory_of_equiv, fun _ ↦ ?_⟩
  have : e.symm.functor.Additive := hia
  have : e.symm.functor.Linear k := inverse_linear_of_functor_linear e
  exact e.symm.isHomFiniteCategory_of_equiv

/-- A `k`-linear equivalence preserves and reflects `IsLocallyFiniteLinearAbelian`. -/
theorem Equivalence.isLocallyFiniteLinearAbelian_iff {A : Type u} [Category.{v} A] [Abelian A]
    [Linear k A] {B : Type u'} [Category.{v'} B] [Abelian B] [Linear k B]
    (e : A ≌ B) [e.functor.Additive] [e.functor.Linear k] [e.inverse.Additive] :
    IsLocallyFiniteLinearAbelian k A ↔ IsLocallyFiniteLinearAbelian k B := by
  have h1 : IsHomFiniteCategory k A ↔ IsHomFiniteCategory k B :=
    Equivalence.isHomFiniteCategory_iff (k := k) e
  have h2 : IsLengthAbelianCat A ↔ IsLengthAbelianCat B := e.isLengthAbelianCat_iff
  constructor
  · intro _
    have : IsHomFiniteCategory k B := h1.mp inferInstance
    have : IsLengthAbelianCat B := h2.mp inferInstance
    exact {}
  · intro _
    have : IsHomFiniteCategory k A := h1.mpr inferInstance
    have : IsLengthAbelianCat A := h2.mpr inferInstance
    exact {}

end LocallyFiniteLinear

/-! ### Biexact monoidal categories -/

section Biexact

/-- An abelian monoidal category has **biexact tensor product** if for every object `X`, both
`tensorLeft X` (`X ⊗ -`) and `tensorRight X` (`- ⊗ X`) preserve finite limits and finite
colimits. -/
@[mk_iff]
class IsBiexactMonoidal (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A] :
    Prop where
  /-- Left tensoring preserves finite limits. -/
  preservesFiniteLimits_tensorLeft : ∀ X : A, PreservesFiniteLimits (tensorLeft X)
  /-- Left tensoring preserves finite colimits. -/
  preservesFiniteColimits_tensorLeft : ∀ X : A, PreservesFiniteColimits (tensorLeft X)
  /-- Right tensoring preserves finite limits. -/
  preservesFiniteLimits_tensorRight : ∀ X : A, PreservesFiniteLimits (tensorRight X)
  /-- Right tensoring preserves finite colimits. -/
  preservesFiniteColimits_tensorRight : ∀ X : A, PreservesFiniteColimits (tensorRight X)

/-- Every rigid abelian monoidal category has biexact tensor product, because `tensorLeft X` and
`tensorRight X` each have both a left and a right adjoint. -/
instance instIsBiexactMonoidalOfRigidCategory (A : Type u) [Category.{v} A] [Abelian A]
    [MonoidalCategory A] [RigidCategory A] : IsBiexactMonoidal A where
  preservesFiniteLimits_tensorLeft X :=
    have : (tensorLeft X).IsRightAdjoint := TauCeti.isRightAdjoint_tensorLeft (X := X)
    inferInstance
  preservesFiniteColimits_tensorLeft X :=
    have : (tensorLeft X).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorLeft (X := X)
    inferInstance
  preservesFiniteLimits_tensorRight X :=
    have : (tensorRight X).IsRightAdjoint := TauCeti.isRightAdjoint_tensorRight (X := X)
    inferInstance
  preservesFiniteColimits_tensorRight X :=
    have : (tensorRight X).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorRight (X := X)
    inferInstance

end Biexact

/-! ### Multiring, ring, multitensor, and tensor categories -/

section MultiringHierarchy

variable (k : Type w) [Field k]

/-- A **multiring category** over a field `k` is a locally finite `k`-linear abelian monoidal
category with `k`-bilinear (`MonoidalLinear k`) and biexact tensor product. -/
@[mk_iff]
class IsMultiringCategory (A : Type u) [Category.{v} A] [Abelian A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] : Prop
    extends IsLocallyFiniteLinearAbelian k A, IsBiexactMonoidal A where

attribute [instance 10] IsMultiringCategory.toIsBiexactMonoidal

/-- A **ring category** over a field `k` is a multiring category over `k` whose unit object
satisfies `End (𝟙_ A) ≅ k` (i.e. `c ↦ c • 𝟙 (𝟙_ A)` is bijective). -/
@[mk_iff]
class IsRingCategory (A : Type u) [Category.{v} A] [Abelian A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] : Prop
    extends IsMultiringCategory k A where
  /-- Every endomorphism of the tensor unit is a unique `k`-scalar multiple of the identity. -/
  bijective_toSpanSingleton_unit :
    Function.Bijective (LinearMap.toSpanSingleton k (𝟙_ A ⟶ 𝟙_ A) (𝟙 (𝟙_ A)))

/-- A **multitensor category** over a field `k` is a locally finite `k`-linear abelian rigid
monoidal category with `k`-bilinear tensor product. -/
@[mk_iff]
class IsMultitensorCategory (A : Type u) [Category.{v} A] [Abelian A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A] : Prop
    extends IsLocallyFiniteLinearAbelian k A where

/-- A **tensor category** over a field `k` is a multitensor category over `k` whose unit object
satisfies `End (𝟙_ A) ≅ k`. As shown in `IsTensorCategory.not_equiv_prod_nonzero`, this
automatically implies indecomposability as a direct sum of nonzero monoidal categories. -/
@[mk_iff]
class IsTensorCategory (A : Type u) [Category.{v} A] [Abelian A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A] : Prop
    extends IsMultitensorCategory k A where
  /-- Every endomorphism of the tensor unit is a unique `k`-scalar multiple of the identity. -/
  bijective_toSpanSingleton_unit :
    Function.Bijective (LinearMap.toSpanSingleton k (𝟙_ A ⟶ 𝟙_ A) (𝟙 (𝟙_ A)))

variable {k}

/-- Every multitensor category is a multiring category. -/
instance IsMultitensorCategory.isMultiringCategory {A : Type u} [Category.{v} A] [Abelian A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [RigidCategory A] [IsMultitensorCategory k A] : IsMultiringCategory k A where

/-- Every tensor category is a ring category. -/
instance IsTensorCategory.isRingCategory {A : Type u} [Category.{v} A] [Abelian A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [RigidCategory A] [IsTensorCategory k A] : IsRingCategory k A where
  bijective_toSpanSingleton_unit := IsTensorCategory.bijective_toSpanSingleton_unit (k := k)

section RingProperties

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The canonical `k`-algebra equivalence `End (𝟙_ A) ≃ₐ[k] k` in a ring category. -/
noncomputable def IsRingCategory.endUnitAlgEquiv [IsRingCategory k A] :
    End (𝟙_ A) ≃ₐ[k] k :=
  scalarEndAlgEquiv (k := k) (IsRingCategory.bijective_toSpanSingleton_unit (k := k) (A := A))

/-- Definitional formula for `IsRingCategory.endUnitAlgEquiv`. -/
theorem IsRingCategory.endUnitAlgEquiv_def [IsRingCategory k A] :
    IsRingCategory.endUnitAlgEquiv (k := k) (A := A) =
      scalarEndAlgEquiv (k := k)
        (IsRingCategory.bijective_toSpanSingleton_unit (k := k) (A := A)) := by
  unfold IsRingCategory.endUnitAlgEquiv
  rfl

/-- Applying `IsRingCategory.endUnitAlgEquiv.symm` sends `c : k` to `c • 𝟙 (𝟙_ A)`. -/
@[simp]
theorem IsRingCategory.endUnitAlgEquiv_symm_apply [IsRingCategory k A] (c : k) :
    ((IsRingCategory.endUnitAlgEquiv (k := k) (A := A)).symm c).asHom = c • 𝟙 (𝟙_ A) := by
  simp [IsRingCategory.endUnitAlgEquiv]

/-- In a ring category, `Module.finrank k (𝟙_ A ⟶ 𝟙_ A) = 1`. -/
theorem IsRingCategory.finrank_end_unit_eq_one [IsRingCategory k A] :
    Module.finrank k (𝟙_ A ⟶ 𝟙_ A) = 1 :=
  (bijective_toSpanSingleton_id_iff_finrank_eq_one (k := k) (E := 𝟙_ A)).mp
    (IsRingCategory.bijective_toSpanSingleton_unit (k := k) (A := A))

/-- In a ring category, the tensor unit is nonzero. -/
theorem IsRingCategory.not_isZero_unit [IsRingCategory k A] : ¬ IsZero (𝟙_ A) :=
  not_isZero_of_injective_toSpanSingleton_id (k := k)
    (IsRingCategory.bijective_toSpanSingleton_unit (k := k) (A := A)).injective

/-- In a ring category, the tensor unit is indecomposable. -/
theorem IsRingCategory.indecomposable_unit [IsRingCategory k A] : Indecomposable (𝟙_ A) :=
  indecomposable_of_bijective_toSpanSingleton_id_of_isDomain (k := k)
    (IsRingCategory.bijective_toSpanSingleton_unit (k := k) (A := A))

/-- In a ring category (in particular, a tensor category), the category cannot be equivalent
(via an additive equivalence) to a product `B × C` of two preadditive categories whose images
of the unit object have both projections nonzero. In particular, a tensor category is
indecomposable as a direct sum of nonzero multitensor categories. -/
theorem IsRingCategory.not_equiv_prod_nonzero [IsRingCategory k A]
    {B : Type u'} [Category.{v'} B] [Preadditive B]
    {C : Type*} [Category* C] [Preadditive C]
    (e : A ≌ B × C) [e.functor.Additive]
    (hB : ¬ IsZero (e.functor.obj (𝟙_ A)).1) (hC : ¬ IsZero (e.functor.obj (𝟙_ A)).2) :
    False := by
  let p₁ : End (e.functor.obj (𝟙_ A)) := End.of (𝟙 (e.functor.obj (𝟙_ A)).1, 0)
  have hp₁_idem : p₁ * p₁ = p₁ := by
    apply End.ext
    ext <;> simp [p₁]
  let q₁ : End (𝟙_ A) := End.of (e.fullyFaithfulFunctor.preimage p₁.asHom)
  have hq₁_map : e.functor.map q₁.asHom = p₁.asHom :=
    e.fullyFaithfulFunctor.map_preimage p₁.asHom
  have hq₁_idem : q₁.asHom ≫ q₁.asHom = q₁.asHom := by
    apply e.functor.map_injective
    rw [e.functor.map_comp, hq₁_map]
    exact congrArg End.asHom hp₁_idem
  have h01 := idempotent_eq_zero_or_id_of_bijective_toSpanSingleton_id (k := k)
    (IsRingCategory.bijective_toSpanSingleton_unit (k := k) (A := A))
    (fun c hc ↦ by
      have hsub : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hc, sub_self]
      rcases mul_eq_zero.mp hsub with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1))
    hq₁_idem
  rcases h01 with hzero | hid
  · have h1 : (𝟙 (e.functor.obj (𝟙_ A)).1 : (e.functor.obj (𝟙_ A)).1 ⟶ _) = 0 := by
      have := congrArg (fun f : e.functor.obj (𝟙_ A) ⟶ e.functor.obj (𝟙_ A) ↦ f.1)
        (hq₁_map.symm.trans (by rw [hzero, e.functor.map_zero]))
      simpa [p₁] using this
    exact hB (IsZero.iff_id_eq_zero _ |>.mpr h1)
  · have h2 : (0 : (e.functor.obj (𝟙_ A)).2 ⟶ _) = 𝟙 (e.functor.obj (𝟙_ A)).2 := by
      have := congrArg (fun f : e.functor.obj (𝟙_ A) ⟶ e.functor.obj (𝟙_ A) ↦ f.2)
        (hq₁_map.symm.trans (by rw [hid, e.functor.map_id]))
      simpa [p₁] using this
    exact hC (IsZero.iff_id_eq_zero _ |>.mpr h2.symm)

/-- Specialization of `IsRingCategory.not_equiv_prod_nonzero` to tensor categories: a tensor
category is indecomposable as a direct sum of nonzero categories. -/
theorem IsTensorCategory.not_equiv_prod_nonzero [RigidCategory A] [IsTensorCategory k A]
    {B : Type u'} [Category.{v'} B] [Preadditive B]
    {C : Type*} [Category* C] [Preadditive C]
    (e : A ≌ B × C) [e.functor.Additive]
    (hB : ¬ IsZero (e.functor.obj (𝟙_ A)).1) (hC : ¬ IsZero (e.functor.obj (𝟙_ A)).2) :
    False :=
  IsRingCategory.not_equiv_prod_nonzero (k := k) e hB hC

end RingProperties

end MultiringHierarchy

/-! ### Two-sided tensor-ideals and two-sided Serre tensor-ideals -/

namespace ObjectProperty

section TensorIdeal

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- An object property `P` on a monoidal category `A` is a **two-sided tensor-ideal** if it is
closed under left and right tensor products with arbitrary objects of `A`. -/
@[mk_iff]
class IsTwoSidedTensorIdeal (P : ObjectProperty A) : Prop where
  /-- Closure under left tensoring with any object of `A`. -/
  tensor_left : ∀ (X : A) {Y : A}, P Y → P (X ⊗ Y)
  /-- Closure under right tensoring with any object of `A`. -/
  tensor_right : ∀ {X : A} (Y : A), P X → P (X ⊗ Y)

/-- The universal property `⊤` is a two-sided tensor-ideal. -/
instance instIsTwoSidedTensorIdealTop : (⊤ : ObjectProperty A).IsTwoSidedTensorIdeal where
  tensor_left _ _ _ := trivial
  tensor_right _ _ := trivial

/-- In a monoidal preadditive category, the property `IsZero` of zero objects is a two-sided
tensor-ideal. -/
instance instIsTwoSidedTensorIdealIsZero [Preadditive A] [MonoidalPreadditive A] :
    IsTwoSidedTensorIdeal (IsZero (C := A)) where
  tensor_left X _ hY := by
    rw [IsZero.iff_id_eq_zero] at hY ⊢
    rw [← whiskerLeft_id, hY, MonoidalPreadditive.whiskerLeft_zero]
  tensor_right Y hX := by
    rw [IsZero.iff_id_eq_zero] at hX ⊢
    rw [← id_whiskerRight, hX, MonoidalPreadditive.zero_whiskerRight]

/-- If a two-sided tensor-ideal is closed under isomorphisms and contains the tensor unit `𝟙_ A`,
then it contains every object of `A`. -/
theorem IsTwoSidedTensorIdeal.eq_top_of_prop_unit (P : ObjectProperty A)
    [P.IsTwoSidedTensorIdeal] [P.IsClosedUnderIsomorphisms] (hunit : P (𝟙_ A)) :
    P = ⊤ := by
  ext X
  exact ⟨fun _ ↦ trivial,
    fun _ ↦ P.prop_of_iso (λ_ X) (IsTwoSidedTensorIdeal.tensor_right X hunit)⟩

end TensorIdeal

section SerreTensorIdeal

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]

/-- A Serre class `P` in an abelian monoidal category `A` is a **two-sided Serre tensor-ideal**
if it is also a two-sided tensor-ideal. -/
@[mk_iff]
class IsTwoSidedSerreTensorIdeal (P : ObjectProperty A) : Prop
    extends P.IsSerreClass, P.IsTwoSidedTensorIdeal where

/-- The universal property `⊤` is a two-sided Serre tensor-ideal. -/
instance instIsTwoSidedSerreTensorIdealTop :
    (⊤ : ObjectProperty A).IsTwoSidedSerreTensorIdeal where

/-- In an abelian monoidal preadditive category, `IsZero` is a two-sided Serre tensor-ideal. -/
instance instIsTwoSidedSerreTensorIdealIsZero [MonoidalPreadditive A] :
    IsTwoSidedSerreTensorIdeal (IsZero (C := A)) where

/-- A two-sided Serre tensor-ideal containing the tensor unit equals `⊤`. -/
theorem IsTwoSidedSerreTensorIdeal.eq_top_of_prop_unit (P : ObjectProperty A)
    [P.IsTwoSidedSerreTensorIdeal] (hunit : P (𝟙_ A)) : P = ⊤ :=
  IsTwoSidedTensorIdeal.eq_top_of_prop_unit P hunit

end SerreTensorIdeal

end ObjectProperty

end CategoryTheory

/-! ### Concrete non-degenerate witness: `FGModuleCat k` -/

namespace FGModuleCat

section Witness

variable (k : Type u) [Field k]

private lemma map_forget₂_subobject_strictMono (V : FGModuleCat.{u} k) :
    StrictMono (fun S : Subobject V ↦
      Subobject.mk ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map S.arrow)) := by
  intro S₁ S₂ hlt
  have hle : Subobject.mk ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map S₁.arrow) ≤
      Subobject.mk ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map S₂.arrow) := by
    refine Subobject.mk_le_mk_of_comm
      ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map (Subobject.ofLE S₁ S₂ hlt.le)) ?_
    rw [← Functor.map_comp, Subobject.ofLE_arrow]
  refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
  have hge : Subobject.mk ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map S₂.arrow) ≤
      Subobject.mk ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map S₁.arrow) := heq.ge
  let g := Subobject.ofLE _ _ hge
  have hg : ((Subobject.underlyingIso _).inv ≫ g ≫ (Subobject.underlyingIso _).hom) ≫
      (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map S₁.arrow =
      (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map S₂.arrow := by
    simp [g]
  let u : (S₂ : FGModuleCat.{u} k) ⟶ (S₁ : FGModuleCat.{u} k) :=
    (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).preimage
      ((Subobject.underlyingIso _).inv ≫ g ≫ (Subobject.underlyingIso _).hom)
  have hu : u ≫ S₁.arrow = S₂.arrow := by
    apply (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_injective
    simpa [u] using hg
  exact le_antisymm hlt.le (Subobject.le_of_comm u hu)

/-- Every finite-dimensional `k`-vector space in `FGModuleCat k` has finite length. -/
theorem isFiniteLengthObject_fgModule (V : FGModuleCat.{u} k) : IsFiniteLengthObject V := by
  have hfl : IsFiniteLength k V.obj :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hmod : IsFiniteLengthObject V.obj := (ModuleCat.isFiniteLengthObject_iff V.obj).mpr hfl
  let f : Subobject V → Subobject V.obj :=
    fun S ↦ Subobject.mk ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map S.arrow)
  have hsm : StrictMono f := map_forget₂_subobject_strictMono k V
  have hlt : WellFounded ((· < ·) : Subobject V.obj → Subobject V.obj → Prop) :=
    (isArtinianObject.is_iff V.obj).mp hmod.isArtinianObject
  have hgt : WellFounded ((· > ·) : Subobject V.obj → Subobject V.obj → Prop) :=
    (isNoetherianObject.is_iff V.obj).mp hmod.isNoetherianObject
  refine ⟨(isArtinianObject.is_iff V).mpr ?_, (isNoetherianObject.is_iff V).mpr ?_⟩
  · exact Subrelation.wf (r := InvImage (· < ·) f) (fun hab ↦ hsm hab) (InvImage.wf f hlt)
  · exact Subrelation.wf (r := InvImage (· > ·) f) (fun hab ↦ hsm hab) (InvImage.wf f hgt)

/-- `FGModuleCat k` over a field `k` is a length abelian category. -/
instance instIsLengthAbelianCat : IsLengthAbelianCat (FGModuleCat.{u} k) where
  isFiniteLengthObject V := isFiniteLengthObject_fgModule k V

/-- `FGModuleCat k` over a field `k` is Hom-finite. -/
instance instIsHomFiniteCategory : IsHomFiniteCategory k (FGModuleCat.{u} k) where
  finiteDimensional_hom _ _ := inferInstance

/-- `FGModuleCat k` over a field `k` is a locally finite `k`-linear abelian category. -/
instance instIsLocallyFiniteLinearAbelian :
    IsLocallyFiniteLinearAbelian k (FGModuleCat.{u} k) where

private lemma bijective_toSpanSingleton_unit_fgModule :
    Function.Bijective
      (LinearMap.toSpanSingleton k (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k))
        (𝟙 (𝟙_ (FGModuleCat.{u} k)))) := by
  have hmod : Function.Bijective
      (LinearMap.toSpanSingleton k (ModuleCat.of k k ⟶ ModuleCat.of k k)
        (𝟙 (ModuleCat.of k k))) :=
    (ModuleCat.selfEndLinearEquiv k).bijective
  refine ⟨fun c₁ c₂ h ↦ ?_, fun f ↦ ?_⟩
  · apply hmod.injective
    have h' : (c₁ • 𝟙 (𝟙_ (ModuleCat.{u} k))) = (c₂ • 𝟙 (𝟙_ (ModuleCat.{u} k))) :=
      congrArg (fun g : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k) ↦ g.hom) h
    change c₁ • 𝟙 (ModuleCat.of k k) = c₂ • 𝟙 (ModuleCat.of k k)
    exact h'
  · obtain ⟨c, hc⟩ := hmod.surjective (f.hom : ModuleCat.of k k ⟶ ModuleCat.of k k)
    refine ⟨c, ?_⟩
    apply (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_injective
    change c • 𝟙 (ModuleCat.of k k) = f.hom
    simpa [LinearMap.toSpanSingleton_apply] using hc

/-- `FGModuleCat k` over any field `k` is a tensor category (under its canonical rigid monoidal
structure derived from `RightRigidCategory` and `BraidedCategory`). -/
theorem isTensorCategory :
    @IsTensorCategory k _ (FGModuleCat.{u} k) _ _ _ _ _ _
      BraidedCategory.rigidCategoryOfRightRigidCategory := by
  let : RigidCategory (FGModuleCat.{u} k) :=
    BraidedCategory.rigidCategoryOfRightRigidCategory
  exact { bijective_toSpanSingleton_unit := bijective_toSpanSingleton_unit_fgModule k }

end Witness

end FGModuleCat
