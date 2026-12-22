module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.TensorProduct.Defs

import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Data.ZMod.Basic

/-!
# Functor Homology over Small and Locally Small Categories

This module develops functor homology for modules over an `r`-small (and, via equivalence
invariance, essentially `r`-small) category `C` with coefficients in a commutative ring `k`,
working in the module category `ModuleCat.{r} k` for an independent universe level `r`.

## Main declarations

* `CategoryTheory.FunctorHomology.CMod`, `CategoryTheory.FunctorHomology.ModC`: categories of
  covariant (`C ⥤ ModuleCat.{r} k`) and contravariant (`Cᵒᵖ ⥤ ModuleCat.{r} k`) `C`-modules.
* `CategoryTheory.FunctorHomology.constFunctor`, `CategoryTheory.FunctorHomology.constFunctorCov`:
  constant `C`-modules `k*` and `k_*` with evaluation isomorphisms and whiskering invariance.
* `CategoryTheory.FunctorHomology.externalTensor`,
  `CategoryTheory.FunctorHomology.functorTensor`,
  `CategoryTheory.FunctorHomology.functorTensorObj`,
  `CategoryTheory.FunctorHomology.functorTensorRight`: coend tensor product `- ⊗_C -`, universal
  cowedge API, right adjoint `rightHom`, colimit preservation, and additivity.
* `CategoryTheory.FunctorHomology.freeRep`,
  `CategoryTheory.FunctorHomology.freeRepHomEquiv`,
  `CategoryTheory.FunctorHomology.enoughProjectives`,
  `CategoryTheory.FunctorHomology.functorTor`,
  `CategoryTheory.FunctorHomology.functorTorIsoOfEquivalence`: projective representable modules
  `k[Hom_C(c, -)]`, enough projectives in `CMod`, left-derived functor homology `Tor_n^C(G, -)`,
  resolution computation, degree-zero identification, projective vanishing, naturality, and
  equivalence invariance.

## References

* Daniel Graves, *Pirashvili--Richter-type theorems for the reflexive and dihedral homology
  theories*, arXiv:2401.12884 (2024) (source licensed under CC BY 4.0).
-/

public section

universe r v u w v' u'

namespace CategoryTheory.FunctorHomology

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

/-! ### Section 1: Categories of `C`-Modules and the Constant Functor -/

section Categories

/-- The category of left `C`-modules (covariant functors `C ⥤ ModuleCat.{r} k`). -/
abbrev CMod.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k] :=
  C ⥤ ModuleCat.{r₁} k

/-- The category of right `C`-modules (contravariant functors `Cᵒᵖ ⥤ ModuleCat.{r} k`). -/
abbrev ModC.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k] :=
  Cᵒᵖ ⥤ ModuleCat.{r₁} k

end Categories

section ConstFunctor

/-- The constant right `C`-module `k* : Cᵒᵖ ⥤ ModuleCat.{r} k`, sending every object to
`ModuleCat.of k (Shrink.{r} k)` and every morphism to the identity. -/
@[expose]
noncomputable def constFunctor.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] : ModC.{r₁} C k :=
  (Functor.const Cᵒᵖ).obj (ModuleCat.of k (Shrink.{r₁} k))

/-- The constant left `C`-module `k_* : C ⥤ ModuleCat.{r} k`, sending every object to
`ModuleCat.of k (Shrink.{r} k)` and every morphism to the identity. -/
@[expose]
noncomputable def constFunctorCov.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] : CMod.{r₁} C k :=
  (Functor.const C).obj (ModuleCat.of k (Shrink.{r₁} k))

/-- Definitional expansion of `constFunctor`. -/
theorem constFunctor_def.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] :
    constFunctor.{r₁} C k = (Functor.const Cᵒᵖ).obj (ModuleCat.of k (Shrink.{r₁} k)) := rfl

/-- Definitional expansion of `constFunctorCov`. -/
theorem constFunctorCov_def.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] :
    constFunctorCov.{r₁} C k = (Functor.const C).obj (ModuleCat.of k (Shrink.{r₁} k)) := rfl

/-- Object evaluation of `constFunctor`. -/
@[simp]
theorem constFunctor_obj.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] (x : Cᵒᵖ) :
    (constFunctor.{r₁} C k).obj x = ModuleCat.of k (Shrink.{r₁} k) := rfl

/-- Morphism evaluation of `constFunctor`. -/
@[simp]
theorem constFunctor_map.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] {x y : Cᵒᵖ} (f : x ⟶ y) :
    (constFunctor.{r₁} C k).map f = 𝟙 (ModuleCat.of k (Shrink.{r₁} k)) := rfl

/-- Object evaluation of `constFunctorCov`. -/
@[simp]
theorem constFunctorCov_obj.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] (x : C) :
    (constFunctorCov.{r₁} C k).obj x = ModuleCat.of k (Shrink.{r₁} k) := rfl

/-- Morphism evaluation of `constFunctorCov`. -/
@[simp]
theorem constFunctorCov_map.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] {x y : C} (f : x ⟶ y) :
    (constFunctorCov.{r₁} C k).map f = 𝟙 (ModuleCat.of k (Shrink.{r₁} k)) := rfl

/-- The `k`-linear equivalence `(constFunctor C k).obj x ≃ₗ[k] k` at any object `x : Cᵒᵖ`. -/
noncomputable def constFunctorLinearEquiv.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] (x : Cᵒᵖ) :
    (constFunctor.{r₁} C k).obj x ≃ₗ[k] k := Shrink.linearEquiv k k

/-- The underlying bijection `(constFunctor C k).obj x ≃ k` at any object `x : Cᵒᵖ`. -/
noncomputable def constFunctorEquiv.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] (x : Cᵒᵖ) :
    (constFunctor.{r₁} C k).obj x ≃ k := (constFunctorLinearEquiv.{r₁} C k x).toEquiv

/-- The `k`-linear equivalence `(constFunctorCov C k).obj x ≃ₗ[k] k` at any object `x : C`. -/
noncomputable def constFunctorCovLinearEquiv.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] (x : C) :
    (constFunctorCov.{r₁} C k).obj x ≃ₗ[k] k := Shrink.linearEquiv k k

/-- The underlying bijection `(constFunctorCov C k).obj x ≃ k` at any object `x : C`. -/
noncomputable def constFunctorCovEquiv.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] (x : C) :
    (constFunctorCov.{r₁} C k).obj x ≃ k := (constFunctorCovLinearEquiv.{r₁} C k x).toEquiv

/-- Evaluation of `constFunctorLinearEquiv` on `(constFunctor C k).map f`. -/
theorem constFunctorLinearEquiv_map.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] {x y : Cᵒᵖ} (f : x ⟶ y)
    (a : (constFunctor.{r₁} C k).obj x) :
    constFunctorLinearEquiv.{r₁} C k y ((constFunctor.{r₁} C k).map f a) =
      constFunctorLinearEquiv.{r₁} C k x a := by dsimp [constFunctorLinearEquiv]; rfl

/-- Evaluation of `constFunctorCovLinearEquiv` on `(constFunctorCov C k).map f`. -/
theorem constFunctorCovLinearEquiv_map.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] {x y : C} (f : x ⟶ y)
    (a : (constFunctorCov.{r₁} C k).obj x) :
    constFunctorCovLinearEquiv.{r₁} C k y ((constFunctorCov.{r₁} C k).map f a) =
      constFunctorCovLinearEquiv.{r₁} C k x a := by dsimp [constFunctorCovLinearEquiv]; rfl

/-- Whiskering `constFunctor D k` by any functor `F : C ⥤ D` yields `constFunctor C k`. -/
noncomputable def constFunctorWhiskeringIso.{r₁, v₁, u₁, v₂, u₂, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k] [Small.{r₁} k]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F.op ⋙ constFunctor.{r₁} D k ≅ constFunctor.{r₁} C k :=
  NatIso.ofComponents (fun _ => Iso.refl _)

/-- Whiskering `constFunctorCov D k` by any functor `F : C ⥤ D` yields `constFunctorCov C k`. -/
noncomputable def constFunctorCovWhiskeringIso.{r₁, v₁, u₁, v₂, u₂, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k] [Small.{r₁} k]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) :
    F ⋙ constFunctorCov.{r₁} D k ≅ constFunctorCov.{r₁} C k :=
  NatIso.ofComponents (fun _ => Iso.refl _)

@[simp]
theorem constFunctorWhiskeringIso_hom_app.{r₁, v₁, u₁, v₂, u₂, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k] [Small.{r₁} k]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (x : Cᵒᵖ) :
    (constFunctorWhiskeringIso.{r₁} C k F).hom.app x = 𝟙 (ModuleCat.of k (Shrink.{r₁} k)) := by
  dsimp [constFunctorWhiskeringIso]; rfl

@[simp]
theorem constFunctorWhiskeringIso_inv_app.{r₁, v₁, u₁, v₂, u₂, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k] [Small.{r₁} k]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (x : Cᵒᵖ) :
    (constFunctorWhiskeringIso.{r₁} C k F).inv.app x = 𝟙 (ModuleCat.of k (Shrink.{r₁} k)) := by
  dsimp [constFunctorWhiskeringIso]; rfl

end ConstFunctor

/-! ### Section 2: Coend Tensor Product of Functors -/

section FunctorTensor

private noncomputable def externalTensorObjObj.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] (G : ModC.{r₁} C k) (F : CMod.{r₁} C k) (x : Cᵒᵖ) :
    C ⥤ ModuleCat.{r₁} k where
  obj y := ModuleCat.of k (G.obj x ⊗[k] F.obj y)
  map f := ModuleCat.ofHom ((F.map f).hom.lTensor (G.obj x))
  map_id y := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    simp

private noncomputable def externalTensorObj.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] (G : ModC.{r₁} C k) (F : CMod.{r₁} C k) :
    Cᵒᵖ ⥤ C ⥤ ModuleCat.{r₁} k where
  obj x := externalTensorObjObj.{r₁} C k G F x
  map g :=
    { app y := ModuleCat.ofHom ((G.map g).hom.rTensor (F.obj y))
      naturality y₁ y₂ f := by
        apply ModuleCat.hom_ext
        refine TensorProduct.ext' fun a b => ?_
        rfl }
  map_id x := by
    apply NatTrans.ext
    funext y
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    change ((G.map (𝟙 x)).hom.rTensor (F.obj y)) (a ⊗ₜ[k] b) = a ⊗ₜ[k] b
    simp
  map_comp g₁ g₂ := by
    apply NatTrans.ext
    funext y
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    change ((G.map (g₁ ≫ g₂)).hom.rTensor (F.obj y)) (a ⊗ₜ[k] b) =
      ((G.map g₂).hom.rTensor (F.obj y)) (((G.map g₁).hom.rTensor (F.obj y)) (a ⊗ₜ[k] b))
    simp

private noncomputable def externalTensorMapRight.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] (G : ModC.{r₁} C k) {F₁ F₂ : CMod.{r₁} C k} (β : F₁ ⟶ F₂) :
    externalTensorObj.{r₁} C k G F₁ ⟶ externalTensorObj.{r₁} C k G F₂ where
  app x :=
    { app y := ModuleCat.ofHom ((β.app y).hom.lTensor (G.obj x))
      naturality y₁ y₂ f := by
        apply ModuleCat.hom_ext
        refine TensorProduct.ext' fun a b => ?_
        change a ⊗ₜ[k] β.app y₂ (F₁.map f b) = a ⊗ₜ[k] F₂.map f (β.app y₁ b)
        rw [← NatTrans.naturality_apply β f b] }
  naturality x₁ x₂ g := by
    apply NatTrans.ext
    funext y
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    rfl

private noncomputable def externalTensorMapLeft.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] {G₁ G₂ : ModC.{r₁} C k} (α : G₁ ⟶ G₂) (F : CMod.{r₁} C k) :
    externalTensorObj.{r₁} C k G₁ F ⟶ externalTensorObj.{r₁} C k G₂ F where
  app x :=
    { app y := ModuleCat.ofHom ((α.app x).hom.rTensor (F.obj y))
      naturality y₁ y₂ f := by
        apply ModuleCat.hom_ext
        refine TensorProduct.ext' fun a b => ?_
        rfl }
  naturality x₁ x₂ g := by
    apply NatTrans.ext
    funext y
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    change α.app x₂ (G₁.map g a) ⊗ₜ[k] b = G₂.map g (α.app x₁ a) ⊗ₜ[k] b
    rw [← NatTrans.naturality_apply α g a]

/-- The external tensor product bifunctor sending `(G, F)` to `(x, y) ↦ G(x) ⊗_k F(y)`. -/
noncomputable def externalTensor.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] :
    ModC.{r₁} C k ⥤ CMod.{r₁} C k ⥤ (Cᵒᵖ ⥤ C ⥤ ModuleCat.{r₁} k) where
  obj G :=
    { obj F := externalTensorObj.{r₁} C k G F
      map β := externalTensorMapRight.{r₁} C k G β
      map_id F := by
        apply NatTrans.ext
        funext x
        apply NatTrans.ext
        funext y
        apply ModuleCat.hom_ext
        refine TensorProduct.ext' fun a b => ?_
        rfl
      map_comp β₁ β₂ := by
        apply NatTrans.ext
        funext x
        apply NatTrans.ext
        funext y
        apply ModuleCat.hom_ext
        refine TensorProduct.ext' fun a b => ?_
        rfl }
  map α :=
    { app F := externalTensorMapLeft.{r₁} C k α F
      naturality F₁ F₂ β := by
        apply NatTrans.ext
        funext x
        apply NatTrans.ext
        funext y
        apply ModuleCat.hom_ext
        refine TensorProduct.ext' fun a b => ?_
        rfl }
  map_id G := by
    apply NatTrans.ext
    funext F
    apply NatTrans.ext
    funext x
    apply NatTrans.ext
    funext y
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    rfl
  map_comp α₁ α₂ := by
    apply NatTrans.ext
    funext F
    apply NatTrans.ext
    funext x
    apply NatTrans.ext
    funext y
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    rfl

/-- The object isomorphism identifying `((((externalTensor C k).obj G).obj F).obj x).obj y`
with `ModuleCat.of k (G.obj x ⊗[k] F.obj y)`. -/
noncomputable def externalTensorEvalIso.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] (G : ModC.{r₁} C k) (F : CMod.{r₁} C k)
    (x : Cᵒᵖ) (y : C) :
    ((((externalTensor.{r₁} C k).obj G).obj F).obj x).obj y ≅
      ModuleCat.of k (G.obj x ⊗[k] F.obj y) :=
  Iso.refl _

/-- When `r = w`, `externalTensor` agrees objectwise with the monoidal tensor product in
`ModuleCat.{w} k`. -/
theorem externalTensor_obj_eq_tensor.{v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] (G : ModC.{w₁} C k) (F : CMod.{w₁} C k)
    (x : Cᵒᵖ) (y : C) :
    ((((externalTensor.{w₁} C k).obj G).obj F).obj x).obj y =
      MonoidalCategory.tensorObj (G.obj x) (F.obj y) := by
  dsimp [externalTensor, externalTensorObj, externalTensorObjObj]
  rfl

private lemma locallySmall_of_hom_small.{r₁, v₁, u₁} (C : Type u₁) [Category.{v₁} C]
    [h : ∀ X Y : C, Small.{r₁} (X ⟶ Y)] : LocallySmall.{r₁} C :=
  ⟨h⟩

private lemma hasCoend_of_small.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    (H : Cᵒᵖ ⥤ C ⥤ ModuleCat.{r₁} k) : HasCoend H := by
  have : LocallySmall.{r₁} C := locallySmall_of_hom_small.{r₁} C
  have : Small.{r₁} (multispanShapeCoend C).L := inferInstanceAs (Small.{r₁} (Arrow C))
  have : Small.{r₁} (multispanShapeCoend C).R := inferInstanceAs (Small.{r₁} C)
  have : Small.{r₁} (WalkingMultispan (multispanShapeCoend C)) := inferInstance
  have : HasColimitsOfShape (WalkingMultispan (multispanShapeCoend C)) (ModuleCat.{r₁} k) :=
    inferInstance
  infer_instance

/-- The coend tensor product bifunctor `ModC.{r} C k ⥤ CMod.{r} C k ⥤ ModuleCat.{r} k`. -/
noncomputable def functorTensor.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] :
    ModC.{r₁} C k ⥤ CMod.{r₁} C k ⥤ ModuleCat.{r₁} k where
  obj G :=
    { obj F := @Limits.coend _ _ _ _ (((externalTensor.{r₁} C k).obj G).obj F)
        (hasCoend_of_small.{r₁} C k _)
      map {F₁ F₂} β := @Limits.coend.map _ _ _ _ (((externalTensor.{r₁} C k).obj G).obj F₁)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G).obj F₂)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G).map β)
      map_id F := by
        rw [Functor.map_id]
        exact @Limits.coend.map_id _ _ _ _ (((externalTensor.{r₁} C k).obj G).obj F)
          (hasCoend_of_small.{r₁} C k _)
      map_comp {F₁ F₂ F₃} β₁ β₂ := by
        rw [Functor.map_comp]
        exact (@Limits.coend.map_comp _ _ _ _ (((externalTensor.{r₁} C k).obj G).obj F₁)
          (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G).obj F₂)
          (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G).map β₁)
          (((externalTensor.{r₁} C k).obj G).obj F₃) (hasCoend_of_small.{r₁} C k _)
          (((externalTensor.{r₁} C k).obj G).map β₂)).symm }
  map {G₁ G₂} α :=
    { app F := @Limits.coend.map _ _ _ _ (((externalTensor.{r₁} C k).obj G₁).obj F)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G₂).obj F)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).map α).app F)
      naturality {F₁ F₂} β := by
        dsimp
        have h₁ := @Limits.coend.map_comp _ _ _ _ (((externalTensor.{r₁} C k).obj G₁).obj F₁)
          (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G₁).obj F₂)
          (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G₁).map β)
          (((externalTensor.{r₁} C k).obj G₂).obj F₂) (hasCoend_of_small.{r₁} C k _)
          (((externalTensor.{r₁} C k).map α).app F₂)
        have h₂ := @Limits.coend.map_comp _ _ _ _ (((externalTensor.{r₁} C k).obj G₁).obj F₁)
          (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G₂).obj F₁)
          (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).map α).app F₁)
          (((externalTensor.{r₁} C k).obj G₂).obj F₂) (hasCoend_of_small.{r₁} C k _)
          (((externalTensor.{r₁} C k).obj G₂).map β)
        rw [h₁, h₂]
        congr 1
        exact ((externalTensor.{r₁} C k).map α).naturality β }
  map_id G := by
    apply NatTrans.ext
    funext F
    change @Limits.coend.map _ _ _ _ (((externalTensor.{r₁} C k).obj G).obj F)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G).obj F)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).map (𝟙 G)).app F) =
      𝟙 (@Limits.coend _ _ _ _ (((externalTensor.{r₁} C k).obj G).obj F)
        (hasCoend_of_small.{r₁} C k _))
    rw [(externalTensor.{r₁} C k).map_id]
    exact @Limits.coend.map_id _ _ _ _ (((externalTensor.{r₁} C k).obj G).obj F)
      (hasCoend_of_small.{r₁} C k _)
  map_comp {G₁ G₂ G₃} α₁ α₂ := by
    apply NatTrans.ext
    funext F
    change @Limits.coend.map _ _ _ _ (((externalTensor.{r₁} C k).obj G₁).obj F)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G₃).obj F)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).map (α₁ ≫ α₂)).app F) =
      @Limits.coend.map _ _ _ _ (((externalTensor.{r₁} C k).obj G₁).obj F)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G₂).obj F)
        (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).map α₁).app F) ≫
        @Limits.coend.map _ _ _ _ (((externalTensor.{r₁} C k).obj G₂).obj F)
          (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G₃).obj F)
          (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).map α₂).app F)
    rw [(externalTensor.{r₁} C k).map_comp]
    exact (@Limits.coend.map_comp _ _ _ _ (((externalTensor.{r₁} C k).obj G₁).obj F)
      (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).obj G₂).obj F)
      (hasCoend_of_small.{r₁} C k _) (((externalTensor.{r₁} C k).map α₁).app F)
      (((externalTensor.{r₁} C k).obj G₃).obj F) (hasCoend_of_small.{r₁} C k _)
      (((externalTensor.{r₁} C k).map α₂).app F)).symm

/-- For a fixed right `C`-module `G`, the covariant tensor functor
`G ⊗_C - : CMod C k ⥤ ModuleCat k`. -/
noncomputable abbrev functorTensorRight.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    (G : ModC.{r₁} C k) : CMod.{r₁} C k ⥤ ModuleCat.{r₁} k :=
  (functorTensor.{r₁} C k).obj G

/-- The coend tensor product object `G ⊗_C F` in `ModuleCat.{r} k`. -/
noncomputable abbrev functorTensorObj.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    (G : ModC.{r₁} C k) (F : CMod.{r₁} C k) : ModuleCat.{r₁} k :=
  ((functorTensor.{r₁} C k).obj G).obj F

namespace functorTensor

variable (C : Type u) [Category.{v} C] (k : Type w) [CommRing k]
variable [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)]

/-- The canonical cowedge inclusion `G(c) ⊗_k F(c) ⟶ G ⊗_C F` at an object `c : C`. -/
noncomputable def ι (G : ModC.{r} C k) (F : CMod.{r} C k) (c : C) :
    ModuleCat.of k (G.obj (op c) ⊗[k] F.obj c) ⟶ functorTensorObj.{r} C k G F :=
  @Limits.coend.ι _ _ _ _ (((externalTensor.{r} C k).obj G).obj F)
    (hasCoend_of_small.{r} C k _) c

/-- The cowedge condition for `functorTensor.ι`: for `h : c₁ ⟶ c₂`, precomposing by
`G(h) ⊗ id` agrees with precomposing by `id ⊗ F(h)`. -/
@[reassoc]
theorem condition (G : ModC.{r} C k) (F : CMod.{r} C k) {c₁ c₂ : C} (h : c₁ ⟶ c₂) :
    ModuleCat.ofHom ((G.map h.op).hom.rTensor (F.obj c₁)) ≫ ι.{r} C k G F c₁ =
      ModuleCat.ofHom ((F.map h).hom.lTensor (G.obj (op c₂))) ≫ ι.{r} C k G F c₂ := by
  exact @Limits.coend.condition _ _ _ _ (((externalTensor.{r} C k).obj G).obj F)
    (hasCoend_of_small.{r} C k _) c₁ c₂ h

/-- Elementwise cowedge relation on pure tensors `g ⊗ₜ[k] f`. -/
theorem condition_tmul (G : ModC.{r} C k) (F : CMod.{r} C k) {c₁ c₂ : C} (h : c₁ ⟶ c₂)
    (g : G.obj (op c₂)) (f : F.obj c₁) :
    ι.{r} C k G F c₁ (G.map h.op g ⊗ₜ[k] f) = ι.{r} C k G F c₂ (g ⊗ₜ[k] F.map h f) := by
  have hc := congrArg (fun φ : ModuleCat.of k (G.obj (op c₂) ⊗[k] F.obj c₁) ⟶
    functorTensorObj.{r} C k G F => φ (g ⊗ₜ[k] f)) (condition.{r} C k G F h)
  exact hc

/-- Universal morphism out of `G ⊗_C F` from a compatible family of linear maps. -/
noncomputable def desc (G : ModC.{r} C k) (F : CMod.{r} C k) {M : ModuleCat.{r} k}
    (φ : ∀ c : C, ModuleCat.of k (G.obj (op c) ⊗[k] F.obj c) ⟶ M)
    (hφ : ∀ ⦃c₁ c₂ : C⦄ (h : c₁ ⟶ c₂),
      ModuleCat.ofHom ((G.map h.op).hom.rTensor (F.obj c₁)) ≫ φ c₁ =
        ModuleCat.ofHom ((F.map h).hom.lTensor (G.obj (op c₂))) ≫ φ c₂) :
    functorTensorObj.{r} C k G F ⟶ M :=
  @Limits.coend.desc _ _ _ _ (((externalTensor.{r} C k).obj G).obj F)
    (hasCoend_of_small.{r} C k _) M φ hφ

@[reassoc (attr := simp)]
theorem ι_desc (G : ModC.{r} C k) (F : CMod.{r} C k) {M : ModuleCat.{r} k}
    (φ : ∀ c : C, ModuleCat.of k (G.obj (op c) ⊗[k] F.obj c) ⟶ M)
    (hφ : ∀ ⦃c₁ c₂ : C⦄ (h : c₁ ⟶ c₂),
      ModuleCat.ofHom ((G.map h.op).hom.rTensor (F.obj c₁)) ≫ φ c₁ =
        ModuleCat.ofHom ((F.map h).hom.lTensor (G.obj (op c₂))) ≫ φ c₂)
    (c : C) :
    ι.{r} C k G F c ≫ desc.{r} C k G F φ hφ = φ c :=
  @Limits.coend.ι_desc _ _ _ _ (((externalTensor.{r} C k).obj G).obj F)
    (hasCoend_of_small.{r} C k _) M φ hφ c

omit [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] in
private lemma descBilin_cond (G : ModC.{r} C k) (F : CMod.{r} C k) {M : ModuleCat.{r} k}
    (φ : ∀ c : C, G.obj (op c) →ₗ[k] F.obj c →ₗ[k] M)
    (hφ : ∀ ⦃c₁ c₂ : C⦄ (h : c₁ ⟶ c₂) (g : G.obj (op c₂)) (f : F.obj c₁),
      φ c₁ (G.map h.op g) f = φ c₂ g (F.map h f)) :
    ∀ ⦃c₁ c₂ : C⦄ (h : c₁ ⟶ c₂),
      ModuleCat.ofHom ((G.map h.op).hom.rTensor (F.obj c₁)) ≫
          ModuleCat.ofHom (TensorProduct.lift (φ c₁)) =
        ModuleCat.ofHom ((F.map h).hom.lTensor (G.obj (op c₂))) ≫
          ModuleCat.ofHom (TensorProduct.lift (φ c₂)) := by
  intro c₁ c₂ h
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun g f => ?_
  change φ c₁ (G.map h.op g) f = φ c₂ g (F.map h f)
  exact hφ h g f

/-- Bilinear constructor for morphisms out of `G ⊗_C F`. -/
noncomputable def descBilin (G : ModC.{r} C k) (F : CMod.{r} C k) {M : ModuleCat.{r} k}
    (φ : ∀ c : C, G.obj (op c) →ₗ[k] F.obj c →ₗ[k] M)
    (hφ : ∀ ⦃c₁ c₂ : C⦄ (h : c₁ ⟶ c₂) (g : G.obj (op c₂)) (f : F.obj c₁),
      φ c₁ (G.map h.op g) f = φ c₂ g (F.map h f)) :
    functorTensorObj.{r} C k G F ⟶ M :=
  desc.{r} C k G F (fun c => ModuleCat.ofHom (TensorProduct.lift (φ c)))
    (descBilin_cond.{r} C k G F φ hφ)

@[simp]
theorem ι_descBilin_tmul (G : ModC.{r} C k) (F : CMod.{r} C k) {M : ModuleCat.{r} k}
    (φ : ∀ c : C, G.obj (op c) →ₗ[k] F.obj c →ₗ[k] M)
    (hφ : ∀ ⦃c₁ c₂ : C⦄ (h : c₁ ⟶ c₂) (g : G.obj (op c₂)) (f : F.obj c₁),
      φ c₁ (G.map h.op g) f = φ c₂ g (F.map h f))
    (c : C) (g : G.obj (op c)) (f : F.obj c) :
    descBilin.{r} C k G F φ hφ (ι.{r} C k G F c (g ⊗ₜ[k] f)) = φ c g f := by
  have h := congrArg (fun ψ : ModuleCat.of k (G.obj (op c) ⊗[k] F.obj c) ⟶ M =>
    ψ (g ⊗ₜ[k] f))
      (ι_desc.{r} C k G F (fun d => ModuleCat.ofHom (TensorProduct.lift (φ d)))
        (descBilin_cond.{r} C k G F φ hφ) c)
  change (descBilin.{r} C k G F φ hφ) (ι.{r} C k G F c (g ⊗ₜ[k] f)) =
    TensorProduct.lift (φ c) (g ⊗ₜ[k] f) at h
  rw [h, TensorProduct.lift.tmul]

@[ext]
theorem hom_ext {G : ModC.{r} C k} {F : CMod.{r} C k} {M : ModuleCat.{r} k}
    {f g : functorTensorObj.{r} C k G F ⟶ M}
    (h : ∀ c : C, ι.{r} C k G F c ≫ f = ι.{r} C k G F c ≫ g) :
    f = g :=
  @Limits.coend.hom_ext _ _ _ _ (((externalTensor.{r} C k).obj G).obj F)
    (hasCoend_of_small.{r} C k _) M f g h

theorem hom_ext_tmul {G : ModC.{r} C k} {F : CMod.{r} C k} {M : ModuleCat.{r} k}
    {f g : functorTensorObj.{r} C k G F ⟶ M}
    (h : ∀ (c : C) (a : G.obj (op c)) (b : F.obj c),
      f (ι.{r} C k G F c (a ⊗ₜ[k] b)) = g (ι.{r} C k G F c (a ⊗ₜ[k] b))) :
    f = g := by
  refine hom_ext.{r} C k fun c => ?_
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun a b => ?_
  exact h c a b

@[reassoc (attr := simp)]
theorem ι_mapRight (G : ModC.{r} C k) {F₁ F₂ : CMod.{r} C k} (β : F₁ ⟶ F₂) (c : C) :
    ι.{r} C k G F₁ c ≫ (functorTensorRight.{r} C k G).map β =
      ModuleCat.ofHom ((β.app c).hom.lTensor (G.obj (op c))) ≫ ι.{r} C k G F₂ c := by
  exact @Limits.coend.ι_map _ _ _ _ (((externalTensor.{r} C k).obj G).obj F₁)
    (hasCoend_of_small.{r} C k _) (((externalTensor.{r} C k).obj G).obj F₂)
    (hasCoend_of_small.{r} C k _) (((externalTensor.{r} C k).obj G).map β) c

theorem mapRight_ι_tmul (G : ModC.{r} C k) {F₁ F₂ : CMod.{r} C k} (β : F₁ ⟶ F₂)
    (c : C) (g : G.obj (op c)) (f : F₁.obj c) :
    (functorTensorRight.{r} C k G).map β (ι.{r} C k G F₁ c (g ⊗ₜ[k] f)) =
      ι.{r} C k G F₂ c (g ⊗ₜ[k] β.app c f) := by
  have h := congrArg (fun ψ : ModuleCat.of k (G.obj (op c) ⊗[k] F₁.obj c) ⟶
    functorTensorObj.{r} C k G F₂ => ψ (g ⊗ₜ[k] f)) (ι_mapRight.{r} C k G β c)
  exact h

@[reassoc (attr := simp)]
theorem ι_mapLeft {G₁ G₂ : ModC.{r} C k} (α : G₁ ⟶ G₂) (F : CMod.{r} C k) (c : C) :
    ι.{r} C k G₁ F c ≫ ((functorTensor.{r} C k).map α).app F =
      ModuleCat.ofHom ((α.app (op c)).hom.rTensor (F.obj c)) ≫ ι.{r} C k G₂ F c := by
  exact @Limits.coend.ι_map _ _ _ _ (((externalTensor.{r} C k).obj G₁).obj F)
    (hasCoend_of_small.{r} C k _) (((externalTensor.{r} C k).obj G₂).obj F)
    (hasCoend_of_small.{r} C k _) (((externalTensor.{r} C k).map α).app F) c

theorem mapLeft_ι_tmul {G₁ G₂ : ModC.{r} C k} (α : G₁ ⟶ G₂) (F : CMod.{r} C k)
    (c : C) (g : G₁.obj (op c)) (f : F.obj c) :
    ((functorTensor.{r} C k).map α).app F (ι.{r} C k G₁ F c (g ⊗ₜ[k] f)) =
      ι.{r} C k G₂ F c (α.app (op c) g ⊗ₜ[k] f) := by
  have h := congrArg (fun ψ : ModuleCat.of k (G₁.obj (op c) ⊗[k] F.obj c) ⟶
    functorTensorObj.{r} C k G₂ F => ψ (g ⊗ₜ[k] f)) (ι_mapLeft.{r} C k α F c)
  exact h

/-- The universal cowedge exhibiting `functorTensorObj C k G F` as the coend of
`((externalTensor C k).obj G).obj F`. -/
noncomputable def cowedge (G : ModC.{r} C k) (F : CMod.{r} C k) :
    Cowedge (((externalTensor.{r} C k).obj G).obj F) :=
  Cowedge.mk (functorTensorObj.{r} C k G F) (ι.{r} C k G F) (fun _ _ h => condition.{r} C k G F h)

/-- `functorTensor.cowedge C k G F` is a colimit cowedge. -/
noncomputable def isColimitCowedge (G : ModC.{r} C k) (F : CMod.{r} C k) :
    IsColimit (cowedge.{r} C k G F) :=
  Multicofork.IsColimit.mk (cowedge.{r} C k G F)
    (fun E => desc.{r} C k G F (fun c => E.π c) (fun c₁ c₂ h => by
      have hc := Cowedge.condition E h
      dsimp [externalTensor, externalTensorObj, externalTensorObjObj] at hc
      exact hc))
    (fun E c => by
      change ι.{r} C k G F c ≫ desc.{r} C k G F (fun d => E.π d) _ = E.π c
      exact ι_desc.{r} C k G F _ _ c)
    (fun E m hm => by
      let m' : functorTensorObj.{r} C k G F ⟶ E.pt := m
      change m' = desc.{r} C k G F (fun d => E.π d) _
      apply hom_ext.{r} C k
      intro c
      exact (hm c).trans (ι_desc.{r} C k G F _ _ c).symm)

end functorTensor

/-- The right adjoint functor `M ↦ (c ↦ Hom_k(G(c), M))` to `functorTensorRight C k G`. -/
noncomputable def rightHom.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] (G : ModC.{r₁} C k) :
    ModuleCat.{r₁} k ⥤ CMod.{r₁} C k where
  obj M :=
    { obj c := ModuleCat.of k (G.obj (op c) →ₗ[k] M)
      map {c₁ c₂} f := ModuleCat.ofHom
        { toFun := fun φ => φ.comp (G.map f.op).hom
          map_add' := fun φ ψ => by ext g; simp
          map_smul' := fun a φ => by ext g; simp }
      map_id c := by
        apply ModuleCat.hom_ext
        ext φ g
        simp
      map_comp {c₁ c₂ c₃} f g := by
        apply ModuleCat.hom_ext
        ext φ x
        simp }
  map {M N} h :=
    { app c := ModuleCat.ofHom
        { toFun := fun φ => h.hom.comp φ
          map_add' := fun φ ψ => by ext g; simp
          map_smul' := fun a φ => by ext g; simp }
      naturality {c₁ c₂} f := by
        apply ModuleCat.hom_ext
        ext φ g
        simp }
  map_id M := by
    apply NatTrans.ext
    funext c
    apply ModuleCat.hom_ext
    ext φ g
    simp
  map_comp {M N P} h₁ h₂ := by
    apply NatTrans.ext
    funext c
    apply ModuleCat.hom_ext
    ext φ g
    simp

/-- Canonical `k`-linear equivalence identifying `((rightHom C k G).obj M).obj c` with
`G.obj (op c) →ₗ[k] M`. -/
noncomputable def rightHomObjEquiv.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] (G : ModC.{r₁} C k) (M : ModuleCat.{r₁} k) (c : C) :
    ((rightHom.{r₁} C k G).obj M).obj c ≃ₗ[k] (G.obj (op c) →ₗ[k] M) where
  toFun φ := φ
  invFun φ := φ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem rightHom_obj_map_apply.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] (G : ModC.{r₁} C k) (M : ModuleCat.{r₁} k)
    {c₁ c₂ : C} (f : c₁ ⟶ c₂) (φ : ((rightHom.{r₁} C k G).obj M).obj c₁)
    (g : G.obj (op c₂)) :
    rightHomObjEquiv.{r₁} C k G M c₂ (((rightHom.{r₁} C k G).obj M).map f φ) g =
      rightHomObjEquiv.{r₁} C k G M c₁ φ (G.map f.op g) := by
  dsimp [rightHom, rightHomObjEquiv]
  rfl

@[simp]
theorem rightHom_map_app_apply.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] (G : ModC.{r₁} C k) {M N : ModuleCat.{r₁} k} (h : M ⟶ N)
    (c : C) (φ : ((rightHom.{r₁} C k G).obj M).obj c) (g : G.obj (op c)) :
    rightHomObjEquiv.{r₁} C k G N c (((rightHom.{r₁} C k G).map h).app c φ) g =
      h (rightHomObjEquiv.{r₁} C k G M c φ g) := by
  dsimp [rightHom, rightHomObjEquiv]
  rfl

private noncomputable def functorTensorRightHomTo.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (G : ModC.{r₁} C k)
    (F : CMod.{r₁} C k) (M : ModuleCat.{r₁} k)
    (α : (functorTensorRight.{r₁} C k G).obj F ⟶ M) :
    F ⟶ (rightHom.{r₁} C k G).obj M where
  app c := ModuleCat.ofHom
    { toFun := fun y => (rightHomObjEquiv.{r₁} C k G M c).symm
        { toFun := fun g => α (functorTensor.ι.{r₁} C k G F c (g ⊗ₜ[k] y))
          map_add' := fun g₁ g₂ => by rw [TensorProduct.add_tmul, map_add, map_add]
          map_smul' := fun a g => by
            rw [← TensorProduct.smul_tmul', map_smul, map_smul]; rfl }
      map_add' := fun y₁ y₂ => by
        refine Eq.trans ?_ ((rightHomObjEquiv.{r₁} C k G M c).symm.map_add _ _)
        congr 1
        ext g
        simp [TensorProduct.tmul_add]
      map_smul' := fun a y => by
        refine Eq.trans ?_ ((rightHomObjEquiv.{r₁} C k G M c).symm.map_smul _ _)
        congr 1
        ext g
        simp [TensorProduct.tmul_smul] }
  naturality {c₁ c₂} h := by
    apply ModuleCat.hom_ext
    ext y
    apply (rightHomObjEquiv.{r₁} C k G M c₂).injective
    ext g
    change α (functorTensor.ι.{r₁} C k G F c₂ (g ⊗ₜ[k] F.map h y)) =
      α (functorTensor.ι.{r₁} C k G F c₁ (G.map h.op g ⊗ₜ[k] y))
    exact (congrArg α (functorTensor.condition_tmul.{r₁} C k G F h g y)).symm

private lemma functorTensorRightHomTo_apply.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (G : ModC.{r₁} C k)
    (F : CMod.{r₁} C k) (M : ModuleCat.{r₁} k)
    (α : (functorTensorRight.{r₁} C k G).obj F ⟶ M) (c : C) (y : F.obj c) (g : G.obj (op c)) :
    rightHomObjEquiv.{r₁} C k G M c ((functorTensorRightHomTo.{r₁} C k G F M α).app c y) g =
      α (functorTensor.ι.{r₁} C k G F c (g ⊗ₜ[k] y)) :=
  rfl

private noncomputable def functorTensorRightHomInv.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (G : ModC.{r₁} C k)
    (F : CMod.{r₁} C k) (M : ModuleCat.{r₁} k)
    (β : F ⟶ (rightHom.{r₁} C k G).obj M) :
    (functorTensorRight.{r₁} C k G).obj F ⟶ M :=
  functorTensor.descBilin.{r₁} C k G F
    (fun c =>
      { toFun := fun g =>
          { toFun := fun y => rightHomObjEquiv.{r₁} C k G M c (β.app c y) g
            map_add' := fun y₁ y₂ => by simp
            map_smul' := fun a y => by simp }
        map_add' := fun g₁ g₂ => by ext y; simp
        map_smul' := fun a g => by ext y; simp })
    (fun c₁ c₂ h g y => by
      have hnat := NatTrans.naturality_apply β h y
      have hev := congrArg (fun ψ => rightHomObjEquiv.{r₁} C k G M c₂ ψ g) hnat
      change rightHomObjEquiv.{r₁} C k G M c₁ (β.app c₁ y) (G.map h.op g) =
        rightHomObjEquiv.{r₁} C k G M c₂ (β.app c₂ (F.map h y)) g
      rw [← rightHom_obj_map_apply]
      exact hev.symm)

private lemma functorTensorRightHomInv_ι_tmul.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (G : ModC.{r₁} C k)
    (F : CMod.{r₁} C k) (M : ModuleCat.{r₁} k)
    (β : F ⟶ (rightHom.{r₁} C k G).obj M) (c : C) (g : G.obj (op c)) (y : F.obj c) :
    functorTensorRightHomInv.{r₁} C k G F M β (functorTensor.ι.{r₁} C k G F c (g ⊗ₜ[k] y)) =
      rightHomObjEquiv.{r₁} C k G M c (β.app c y) g := by
  dsimp [functorTensorRightHomInv]
  rw [functorTensor.ι_descBilin_tmul]
  rfl

private noncomputable def functorTensorRightHomEquiv.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (G : ModC.{r₁} C k)
    (F : CMod.{r₁} C k) (M : ModuleCat.{r₁} k) :
    ((functorTensorRight.{r₁} C k G).obj F ⟶ M) ≃ (F ⟶ (rightHom.{r₁} C k G).obj M) where
  toFun := functorTensorRightHomTo.{r₁} C k G F M
  invFun := functorTensorRightHomInv.{r₁} C k G F M
  left_inv α := by
    apply functorTensor.hom_ext_tmul.{r₁} C k
    intro c g y
    rw [functorTensorRightHomInv_ι_tmul, functorTensorRightHomTo_apply]
  right_inv β := by
    apply NatTrans.ext
    funext c
    apply ModuleCat.hom_ext
    ext y
    apply (rightHomObjEquiv.{r₁} C k G M c).injective
    ext g
    exact functorTensorRightHomInv_ι_tmul.{r₁} C k G F M β c g y

private lemma functorTensorRightHomEquiv_naturality_left_symm.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (G : ModC.{r₁} C k)
    {F₁ F₂ : CMod.{r₁} C k} {M : ModuleCat.{r₁} k}
    (γ : F₁ ⟶ F₂) (β : F₂ ⟶ (rightHom.{r₁} C k G).obj M) :
    (functorTensorRightHomEquiv.{r₁} C k G F₁ M).symm (γ ≫ β) =
      (functorTensorRight.{r₁} C k G).map γ ≫
        (functorTensorRightHomEquiv.{r₁} C k G F₂ M).symm β := by
  apply functorTensor.hom_ext_tmul.{r₁} C k
  intro c g y
  dsimp [functorTensorRightHomEquiv]
  rw [functorTensorRightHomInv_ι_tmul]
  change _ = functorTensorRightHomInv.{r₁} C k G F₂ M β
    ((functorTensorRight.{r₁} C k G).map γ (functorTensor.ι.{r₁} C k G F₁ c (g ⊗ₜ[k] y)))
  rw [functorTensor.mapRight_ι_tmul, functorTensorRightHomInv_ι_tmul]
  rfl

private lemma functorTensorRightHomEquiv_naturality_right.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (G : ModC.{r₁} C k)
    {F : CMod.{r₁} C k} {M N : ModuleCat.{r₁} k}
    (α : (functorTensorRight.{r₁} C k G).obj F ⟶ M) (ψ : M ⟶ N) :
    functorTensorRightHomEquiv.{r₁} C k G F N (α ≫ ψ) =
      functorTensorRightHomEquiv.{r₁} C k G F M α ≫ (rightHom.{r₁} C k G).map ψ := by
  apply NatTrans.ext
  funext c
  apply ModuleCat.hom_ext
  ext y
  apply (rightHomObjEquiv.{r₁} C k G N c).injective
  ext g
  rfl

/-- The tensor-hom adjunction `functorTensorRight C k G ⊣ rightHom C k G`. -/
noncomputable def functorTensorRightAdj.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (G : ModC.{r₁} C k) :
    functorTensorRight.{r₁} C k G ⊣ rightHom.{r₁} C k G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := functorTensorRightHomEquiv.{r₁} C k G
      homEquiv_naturality_left_symm := fun γ β =>
        functorTensorRightHomEquiv_naturality_left_symm.{r₁} C k G γ β
      homEquiv_naturality_right := fun α ψ =>
        functorTensorRightHomEquiv_naturality_right.{r₁} C k G α ψ }

noncomputable instance preservesColimitsOfSize_functorTensorRight
    (C : Type u) [Category.{v} C] (k : Type w) [CommRing k]
    [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] (G : ModC.{r} C k) :
    PreservesColimitsOfSize.{v', u'} (functorTensorRight.{r} C k G) :=
  (functorTensorRightAdj.{r} C k G).leftAdjoint_preservesColimits

noncomputable instance preservesFiniteColimits_functorTensorRight
    (C : Type u) [Category.{v} C] (k : Type w) [CommRing k]
    [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] (G : ModC.{r} C k) :
    PreservesFiniteColimits (functorTensorRight.{r} C k G) :=
  PreservesColimitsOfSize0.preservesFiniteColimits (functorTensorRight.{r} C k G)

instance additive_functorTensorRight
    (C : Type u) [Category.{v} C] (k : Type w) [CommRing k]
    [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] (G : ModC.{r} C k) :
    (functorTensorRight.{r} C k G).Additive where
  map_add {F₁ F₂ β₁ β₂} := by
    apply functorTensor.hom_ext_tmul.{r} C k
    intro c g f
    rw [functorTensor.mapRight_ι_tmul]
    change functorTensor.ι.{r} C k G F₂ c (g ⊗ₜ[k] (β₁.app c f + β₂.app c f)) =
      (functorTensorRight.{r} C k G).map β₁ (functorTensor.ι.{r} C k G F₁ c (g ⊗ₜ[k] f)) +
        (functorTensorRight.{r} C k G).map β₂ (functorTensor.ι.{r} C k G F₁ c (g ⊗ₜ[k] f))
    rw [functorTensor.mapRight_ι_tmul, functorTensor.mapRight_ι_tmul, TensorProduct.tmul_add,
      map_add]

instance additive_functorTensorFlip
    (C : Type u) [Category.{v} C] (k : Type w) [CommRing k]
    [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] (F : CMod.{r} C k) :
    ((functorTensor.{r} C k).flip.obj F).Additive where
  map_add {G₁ G₂ α₁ α₂} := by
    apply functorTensor.hom_ext_tmul.{r} C k
    intro c g f
    change ((functorTensor.{r} C k).map (α₁ + α₂)).app F
        (functorTensor.ι.{r} C k G₁ F c (g ⊗ₜ[k] f)) =
      ((functorTensor.{r} C k).map α₁).app F (functorTensor.ι.{r} C k G₁ F c (g ⊗ₜ[k] f)) +
        ((functorTensor.{r} C k).map α₂).app F (functorTensor.ι.{r} C k G₁ F c (g ⊗ₜ[k] f))
    rw [functorTensor.mapLeft_ι_tmul, functorTensor.mapLeft_ι_tmul, functorTensor.mapLeft_ι_tmul]
    change functorTensor.ι.{r} C k G₂ F c ((α₁.app (op c) g + α₂.app (op c) g) ⊗ₜ[k] f) = _
    rw [TensorProduct.add_tmul, map_add]

end FunctorTensor

/-! ### Section 3: Free Representable `C`-Modules, Enough Projectives, and `functorTor` -/

section Projectives

/-- Free representable covariant `C`-module `x ↦ k[Hom_C(c, x)]` in `CMod.{r} C k`. -/
@[expose]
noncomputable def freeRep.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (c : C) :
    CMod.{r₁} C k where
  obj x := ModuleCat.of k (Shrink.{r₁} (c ⟶ x) →₀ Shrink.{r₁} k)
  map {x y} f := ModuleCat.ofHom
    (Finsupp.lmapDomain (Shrink.{r₁} k) k fun s =>
      equivShrink.{r₁} (c ⟶ y) ((equivShrink.{r₁} (c ⟶ x)).symm s ≫ f))
  map_id x := by
    apply ModuleCat.hom_ext
    ext s a
    simp
  map_comp {x y z} f g := by
    apply ModuleCat.hom_ext
    ext s a
    simp [Category.assoc]

theorem freeRep_obj.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (c x : C) :
    (freeRep.{r₁} C k c).obj x = ModuleCat.of k (Shrink.{r₁} (c ⟶ x) →₀ Shrink.{r₁} k) :=
  rfl

@[simp]
theorem freeRep_map_single.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    (c : C) {x y : C} (f : x ⟶ y) (s : Shrink.{r₁} (c ⟶ x)) (a : Shrink.{r₁} k) :
    (freeRep.{r₁} C k c).map f (Finsupp.single s a) =
      Finsupp.single (equivShrink.{r₁} (c ⟶ y) ((equivShrink.{r₁} (c ⟶ x)).symm s ≫ f)) a := by
  change Finsupp.lmapDomain (Shrink.{r₁} k) k _ (Finsupp.single s a) = _
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private noncomputable def freeRepOne.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (c : C) :
    (freeRep.{r₁} C k c).obj c :=
  Finsupp.single (equivShrink.{r₁} (c ⟶ c) (𝟙 c)) ((Shrink.linearEquiv k k).symm 1)

private noncomputable def freeRepHomTo.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    (c : C) (F : CMod.{r₁} C k) (e : F.obj c) :
    freeRep.{r₁} C k c ⟶ F where
  app x := ModuleCat.ofHom
    (Finsupp.lsum k fun s : Shrink.{r₁} (c ⟶ x) =>
      (LinearMap.toSpanSingleton k (F.obj x) (F.map ((equivShrink.{r₁} (c ⟶ x)).symm s) e)).comp
        (Shrink.linearEquiv k k).toLinearMap)
  naturality {x y} f := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun s => LinearMap.ext fun a => ?_
    change ((Finsupp.lsum k _) ((freeRep.{r₁} C k c).map f (Finsupp.single s a))) =
      F.map f ((Finsupp.lsum k _) (Finsupp.single s a))
    rw [freeRep_map_single, Finsupp.lsum_single, Finsupp.lsum_single]
    simp only [LinearEquiv.coe_toLinearMap, LinearMap.toSpanSingleton_apply, Equiv.symm_apply_apply,
      Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, map_smul]

private lemma freeRepHomTo_app_single.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    (c : C) (F : CMod.{r₁} C k) (e : F.obj c) (x : C)
    (s : Shrink.{r₁} (c ⟶ x)) (a : Shrink.{r₁} k) :
    (freeRepHomTo.{r₁} C k c F e).app x (Finsupp.single s a) =
      (Shrink.linearEquiv k k a) • F.map ((equivShrink.{r₁} (c ⟶ x)).symm s) e := by
  change (Finsupp.lsum k _) (Finsupp.single s a) = _
  rw [Finsupp.lsum_single]
  rfl

/-- Yoneda linear equivalence `(freeRep C k c ⟶ F) ≃ₗ[k] F.obj c`. -/
noncomputable def freeRepHomEquiv.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    (c : C) (F : CMod.{r₁} C k) :
    (freeRep.{r₁} C k c ⟶ F) ≃ₗ[k] F.obj c where
  toFun α := α.app c (freeRepOne.{r₁} C k c)
  invFun := freeRepHomTo.{r₁} C k c F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv α := by
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun s => LinearMap.ext fun a => ?_
    change (freeRepHomTo.{r₁} C k c F (α.app c (freeRepOne.{r₁} C k c))).app x
        (Finsupp.single s a) =
      α.app x (Finsupp.single s a)
    rw [freeRepHomTo_app_single]
    have hnat := NatTrans.naturality_apply α ((equivShrink.{r₁} (c ⟶ x)).symm s)
      (freeRepOne.{r₁} C k c)
    have hmap : (freeRep.{r₁} C k c).map ((equivShrink.{r₁} (c ⟶ x)).symm s)
        (freeRepOne.{r₁} C k c) =
        Finsupp.single s ((Shrink.linearEquiv k k).symm 1) := by
      dsimp [freeRepOne]
      rw [freeRep_map_single]
      simp only [Equiv.symm_apply_apply, Category.id_comp, Equiv.apply_symm_apply]
      rfl
    rw [hmap] at hnat
    have hsmul : (Shrink.linearEquiv k k a) •
        Finsupp.single s ((Shrink.linearEquiv k k).symm (1 : k)) =
        Finsupp.single s a := by
      rw [Finsupp.smul_single]
      congr 1
      apply (Shrink.linearEquiv k k).injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    have hmap2 : (α.app x).hom (Finsupp.single s a) =
        (Shrink.linearEquiv k k a) •
          (α.app x).hom (Finsupp.single s ((Shrink.linearEquiv k k).symm (1 : k))) := by
      rw [← hsmul]
      exact map_smul (α.app x).hom (Shrink.linearEquiv k k a)
        (Finsupp.single s ((Shrink.linearEquiv k k).symm (1 : k)))
    change _ = (α.app x).hom (Finsupp.single s a)
    rw [hmap2]
    exact congrArg ((Shrink.linearEquiv k k a) • ·) hnat.symm
  right_inv e := by
    dsimp [freeRepOne]
    rw [freeRepHomTo_app_single, LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply,
      Functor.map_id, ModuleCat.id_apply, one_smul]

@[simp]
theorem freeRepHomEquiv_symm_app_single.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    (c : C) (F : CMod.{r₁} C k) (e : F.obj c) (x : C)
    (s : Shrink.{r₁} (c ⟶ x)) (a : Shrink.{r₁} k) :
    ((freeRepHomEquiv.{r₁} C k c F).symm e).app x (Finsupp.single s a) =
      (Shrink.linearEquiv k k a) • F.map ((equivShrink.{r₁} (c ⟶ x)).symm s) e :=
  freeRepHomTo_app_single.{r₁} C k c F e x s a

theorem freeRepHomEquiv_comp.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    (c : C) {E F : CMod.{r₁} C k} (α : freeRep.{r₁} C k c ⟶ E) (p : E ⟶ F) :
    freeRepHomEquiv.{r₁} C k c F (α ≫ p) = p.app c (freeRepHomEquiv.{r₁} C k c E α) := by
  dsimp [freeRepHomEquiv]

/-- Every representable free `C`-module `freeRep C k c` is projective in `CMod.{r} C k`. -/
instance projective_freeRep.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} k] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] (c : C) :
    Projective (freeRep.{r₁} C k c) where
  factors {E F} f p _ := by
    have hsurj : Function.Surjective (p.app c) :=
      (ModuleCat.epi_iff_surjective (p.app c)).mp inferInstance
    obtain ⟨e, he⟩ := hsurj (freeRepHomEquiv.{r₁} C k c F f)
    refine ⟨(freeRepHomEquiv.{r₁} C k c E).symm e, ?_⟩
    apply (freeRepHomEquiv.{r₁} C k c F).injective
    rw [freeRepHomEquiv_comp, LinearEquiv.apply_symm_apply, he]

/-- Any small coproduct of projective objects in `CMod.{r} C k` is projective. -/
theorem projective_sigma.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] {I : Type r₁} (f : I → CMod.{r₁} C k)
    [∀ i, Projective (f i)] : Projective (∐ f) where
  factors {A B} g e _ :=
    ⟨Sigma.desc fun i => Projective.factorThru (Sigma.ι f i ≫ g) e,
      Sigma.hom_ext _ _ fun i => by rw [Sigma.ι_comp_desc_assoc, Projective.factorThru_comp]⟩

/-- Canonical projective presentation of `F : CMod.{r} C k` by a coproduct of `freeRep`s. -/
noncomputable def freePresentation.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (F : CMod.{r₁} C k) : ProjectivePresentation F where
  p := ∐ fun p : Σ c : Shrink.{r₁} C, F.obj ((equivShrink.{r₁} C).symm c) =>
    freeRep.{r₁} C k ((equivShrink.{r₁} C).symm p.1)
  projective := projective_sigma.{r₁} C k _
  f := Sigma.desc fun p => (freeRepHomEquiv.{r₁} C k ((equivShrink.{r₁} C).symm p.1) F).symm p.2
  epi := by
    have : ∀ x : C, Epi ((Sigma.desc fun p : Σ c : Shrink.{r₁} C,
        F.obj ((equivShrink.{r₁} C).symm c) =>
        (freeRepHomEquiv.{r₁} C k ((equivShrink.{r₁} C).symm p.1) F).symm p.2).app x) := by
      intro x
      rw [ModuleCat.epi_iff_range_eq_top, LinearMap.range_eq_top]
      intro y
      let x' := (equivShrink.{r₁} C).symm (equivShrink.{r₁} C x)
      have hx : x' = x := (equivShrink.{r₁} C).symm_apply_apply x
      let p : Σ c : Shrink.{r₁} C, F.obj ((equivShrink.{r₁} C).symm c) :=
        ⟨equivShrink.{r₁} C x, F.map (eqToHom hx.symm) y⟩
      let s₀ : Shrink.{r₁} (x' ⟶ x) := equivShrink.{r₁} (x' ⟶ x) (eqToHom hx)
      let u : (freeRep.{r₁} C k x').obj x := Finsupp.single s₀ ((Shrink.linearEquiv k k).symm 1)
      let fams : (Σ c : Shrink.{r₁} C, F.obj ((equivShrink.{r₁} C).symm c)) → CMod.{r₁} C k :=
        fun q => freeRep.{r₁} C k ((equivShrink.{r₁} C).symm q.1)
      let ιp : fams p ⟶ ∐ fams := Sigma.ι fams p
      refine ⟨(ιp.app x) u, ?_⟩
      change ((ιp ≫ Sigma.desc fun q : Σ c : Shrink.{r₁} C, F.obj ((equivShrink.{r₁} C).symm c) =>
        (freeRepHomEquiv.{r₁} C k ((equivShrink.{r₁} C).symm q.1) F).symm q.2).app x) u = y
      have hcomp := congrArg (fun α : fams p ⟶ F => (α.app x) u)
        (Sigma.ι_comp_desc (fun q : Σ c : Shrink.{r₁} C, F.obj ((equivShrink.{r₁} C).symm c) =>
          (freeRepHomEquiv.{r₁} C k ((equivShrink.{r₁} C).symm q.1) F).symm q.2) p)
      change _ = ((freeRepHomEquiv.{r₁} C k x' F).symm (F.map (eqToHom hx.symm) y)).app x u
        at hcomp
      rw [hcomp]
      dsimp [u, s₀]
      rw [freeRepHomEquiv_symm_app_single, LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply,
        one_smul]
      change (F.map (eqToHom hx.symm) ≫ F.map (eqToHom hx)) y = y
      rw [← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id]
      rfl
    exact NatTrans.epi_of_epi_app _

/-- Scoped `EnoughProjectives` instance for `CMod.{r} C k`. -/
noncomputable scoped instance enoughProjectives.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k] :
    EnoughProjectives (CMod.{r₁} C k) where
  presentation F := ⟨freePresentation.{r₁} C k F⟩

/-- Scoped `HasProjectiveResolutions` instance for `CMod.{r} C k`. -/
noncomputable scoped instance hasProjectiveResolutions.{r₁, v₁, u₁, w₁}
    (C : Type u₁) [Category.{v₁} C] (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k] :
    HasProjectiveResolutions (CMod.{r₁} C k) :=
  let _ := enoughProjectives.{r₁} C k
  inferInstance

/-- Any projective object in `CMod.{r} C k` is a retract of a coproduct of `freeRep` modules. -/
noncomputable def retractSigmaFreeRepOfProjective.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (P : CMod.{r₁} C k) [Projective P] :
    Retract P (∐ fun p : Σ c : Shrink.{r₁} C, P.obj ((equivShrink.{r₁} C).symm c) =>
      freeRep.{r₁} C k ((equivShrink.{r₁} C).symm p.1)) :=
  { i := @Projective.factorThru _ _ P P (freePresentation.{r₁} C k P).p _ (𝟙 P)
      (freePresentation.{r₁} C k P).f (freePresentation.{r₁} C k P).epi
    r := (freePresentation.{r₁} C k P).f
    retract := @Projective.factorThru_comp _ _ P P (freePresentation.{r₁} C k P).p _ (𝟙 P)
      (freePresentation.{r₁} C k P).f (freePresentation.{r₁} C k P).epi }

end Projectives

section FunctorTor

open scoped CategoryTheory.FunctorHomology

/-- Functor homology `Tor_n^C(G, -)` defined as the `n`-th left derived functor of `G ⊗_C -`. -/
@[expose]
noncomputable def functorTor.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (n : ℕ) (G : ModC.{r₁} C k) : CMod.{r₁} C k ⥤ ModuleCat.{r₁} k :=
  (functorTensorRight.{r₁} C k G).leftDerived n

/-- Compute `(functorTor C k n G).obj F` via any projective resolution `P` of `F`. -/
noncomputable def functorTorObjIsoOfResolution.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (n : ℕ) (G : ModC.{r₁} C k) {F : CMod.{r₁} C k} (P : ProjectiveResolution F) :
    (functorTor.{r₁} C k n G).obj F ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{r₁} k) (ComplexShape.down ℕ) n).obj
        (((functorTensorRight.{r₁} C k G).mapHomologicalComplex _).obj P.complex) :=
  P.isoLeftDerivedObj (functorTensorRight.{r₁} C k G) n

/-- Natural isomorphism `Tor_0^C(G, -) ≅ G ⊗_C -`. -/
noncomputable def functorTorZeroIso.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (G : ModC.{r₁} C k) :
    functorTor.{r₁} C k 0 G ≅ functorTensorRight.{r₁} C k G :=
  (functorTensorRight.{r₁} C k G).leftDerivedZeroIsoSelf

/-- Higher `Tor_{n+1}^C(G, P)` vanishes on every projective `C`-module `P`. -/
theorem functorTor_isZero_of_projective.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (n : ℕ) (G : ModC.{r₁} C k) (P : CMod.{r₁} C k) [Projective P] :
    IsZero ((functorTor.{r₁} C k (n + 1) G).obj P) :=
  (functorTensorRight.{r₁} C k G).isZero_leftDerived_obj_projective_succ n P

/-- Naturality of `functorTor C k n` in the right `C`-module argument `G`. -/
noncomputable def natTransFunctorTor.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (n : ℕ) {G₁ G₂ : ModC.{r₁} C k} (α : G₁ ⟶ G₂) :
    functorTor.{r₁} C k n G₁ ⟶ functorTor.{r₁} C k n G₂ :=
  NatTrans.leftDerived ((functorTensor.{r₁} C k).map α) n

@[simp]
theorem natTransFunctorTor_id.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (n : ℕ) (G : ModC.{r₁} C k) :
    natTransFunctorTor.{r₁} C k n (𝟙 G) = 𝟙 (functorTor.{r₁} C k n G) := by
  dsimp [natTransFunctorTor, functorTor]
  rw [Functor.map_id, NatTrans.leftDerived_id]

@[simp, reassoc]
theorem natTransFunctorTor_comp.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (n : ℕ) {G₁ G₂ G₃ : ModC.{r₁} C k} (α : G₁ ⟶ G₂) (β : G₂ ⟶ G₃) :
    natTransFunctorTor.{r₁} C k n (α ≫ β) =
      natTransFunctorTor.{r₁} C k n α ≫ natTransFunctorTor.{r₁} C k n β := by
  dsimp [natTransFunctorTor]
  rw [Functor.map_comp, NatTrans.leftDerived_comp]
  rfl

/-- An isomorphism `G₁ ≅ G₂` of right `C`-modules induces
`functorTor C k n G₁ ≅ functorTor C k n G₂`. -/
noncomputable def natIsoFunctorTor.{r₁, v₁, u₁, w₁} (C : Type u₁) [Category.{v₁} C]
    (k : Type w₁) [CommRing k] [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)] [Small.{r₁} k]
    (n : ℕ) {G₁ G₂ : ModC.{r₁} C k} (e : G₁ ≅ G₂) :
    functorTor.{r₁} C k n G₁ ≅ functorTor.{r₁} C k n G₂ where
  hom := natTransFunctorTor.{r₁} C k n e.hom
  inv := natTransFunctorTor.{r₁} C k n e.inv
  hom_inv_id := by rw [← natTransFunctorTor_comp, e.hom_inv_id, natTransFunctorTor_id]
  inv_hom_id := by rw [← natTransFunctorTor_comp, e.inv_hom_id, natTransFunctorTor_id]

private noncomputable def functorTensorEquivHom.{r₁, v₁, u₁, v₂, u₂, w₁}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    [Small.{r₁} D] [∀ X Y : D, Small.{r₁} (X ⟶ Y)]
    (e : C ≌ D) (G : ModC.{r₁} D k) (F : CMod.{r₁} D k) :
    functorTensorObj.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F) ⟶
      functorTensorObj.{r₁} D k G F :=
  functorTensor.descBilin.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F)
    (fun c =>
      { toFun := fun g =>
          { toFun := fun f => functorTensor.ι.{r₁} D k G F (e.functor.obj c) (g ⊗ₜ[k] f)
            map_add' := fun f₁ f₂ => by rw [TensorProduct.tmul_add, map_add]
            map_smul' := fun a f => by rw [TensorProduct.tmul_smul, map_smul]; rfl }
        map_add' := fun g₁ g₂ => by ext f; simp [TensorProduct.add_tmul]
        map_smul' := fun a g => by
          ext f
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [← TensorProduct.smul_tmul', map_smul] })
    (fun c₁ c₂ h g f => functorTensor.condition_tmul.{r₁} D k G F (e.functor.map h) g f)

private lemma functorTensorEquivHom_ι.{r₁, v₁, u₁, v₂, u₂, w₁}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    [Small.{r₁} D] [∀ X Y : D, Small.{r₁} (X ⟶ Y)]
    (e : C ≌ D) (G : ModC.{r₁} D k) (F : CMod.{r₁} D k) (c : C)
    (g : (e.functor.op ⋙ G).obj (op c)) (f : (e.functor ⋙ F).obj c) :
    functorTensorEquivHom.{r₁} k e G F
        (functorTensor.ι.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F) c (g ⊗ₜ[k] f)) =
      functorTensor.ι.{r₁} D k G F (e.functor.obj c) (g ⊗ₜ[k] f) :=
  functorTensor.ι_descBilin_tmul.{r₁} C k _ _ _ _ c g f

private noncomputable def functorTensorEquivInv.{r₁, v₁, u₁, v₂, u₂, w₁}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    [Small.{r₁} D] [∀ X Y : D, Small.{r₁} (X ⟶ Y)]
    (e : C ≌ D) (G : ModC.{r₁} D k) (F : CMod.{r₁} D k) :
    functorTensorObj.{r₁} D k G F ⟶
      functorTensorObj.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F) :=
  functorTensor.descBilin.{r₁} D k G F
    (fun d =>
      { toFun := fun g =>
          { toFun := fun f =>
              functorTensor.ι.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F) (e.inverse.obj d)
                (G.map (e.counit.app d).op g ⊗ₜ[k] F.map (e.counitInv.app d) f)
            map_add' := fun f₁ f₂ => by rw [map_add, TensorProduct.tmul_add, map_add]
            map_smul' := fun a f => by rw [map_smul, TensorProduct.tmul_smul, map_smul]; rfl }
        map_add' := fun g₁ g₂ => by ext f; simp [TensorProduct.add_tmul]
        map_smul' := fun a g => by
          ext f
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul]
          rw [← TensorProduct.smul_tmul', map_smul] })
    (fun d₁ d₂ h g f => by
      have h₁ := functorTensor.condition_tmul.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F)
        (e.inverse.map h) (G.map (e.counit.app d₂).op g) (F.map (e.counitInv.app d₁) f)
      have hg : G.map (e.functor.map (e.inverse.map h)).op (G.map (e.counit.app d₂).op g) =
          G.map (e.counit.app d₁).op (G.map h.op g) := by
        change (G.map (e.counit.app d₂).op ≫ G.map (e.functor.map (e.inverse.map h)).op) g =
          (G.map h.op ≫ G.map (e.counit.app d₁).op) g
        rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, e.counit_naturality h]
      have hf : F.map (e.functor.map (e.inverse.map h)) (F.map (e.counitInv.app d₁) f) =
          F.map (e.counitInv.app d₂) (F.map h f) := by
        change (F.map (e.counitInv.app d₁) ≫ F.map (e.functor.map (e.inverse.map h))) f =
          (F.map h ≫ F.map (e.counitInv.app d₂)) f
        rw [← F.map_comp, ← F.map_comp, e.counitInv_naturality h]
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
        Quiver.Hom.unop_op] at h₁
      rw [hg, hf] at h₁
      exact h₁)

private lemma functorTensorEquivInv_ι.{r₁, v₁, u₁, v₂, u₂, w₁}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    [Small.{r₁} D] [∀ X Y : D, Small.{r₁} (X ⟶ Y)]
    (e : C ≌ D) (G : ModC.{r₁} D k) (F : CMod.{r₁} D k) (d : D)
    (g : G.obj (op d)) (f : F.obj d) :
    functorTensorEquivInv.{r₁} k e G F (functorTensor.ι.{r₁} D k G F d (g ⊗ₜ[k] f)) =
      functorTensor.ι.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F) (e.inverse.obj d)
        (G.map (e.counit.app d).op g ⊗ₜ[k] F.map (e.counitInv.app d) f) :=
  functorTensor.ι_descBilin_tmul.{r₁} D k _ _ _ _ d g f

/-- Any equivalence `e : C ≌ D` identifies coend tensor products
`(G ∘ e) ⊗_C (F ∘ e) ≅ G ⊗_D F`. -/
noncomputable def functorTensorNatIsoOfEquivalence.{r₁, v₁, u₁, v₂, u₂, w₁}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    [Small.{r₁} D] [∀ X Y : D, Small.{r₁} (X ⟶ Y)]
    (e : C ≌ D) (G : ModC.{r₁} D k) :
    (Functor.whiskeringLeft C D (ModuleCat.{r₁} k)).obj e.functor ⋙
        functorTensorRight.{r₁} C k (e.functor.op ⋙ G) ≅
      functorTensorRight.{r₁} D k G :=
  NatIso.ofComponents
    (fun F =>
      { hom := functorTensorEquivHom.{r₁} k e G F
        inv := functorTensorEquivInv.{r₁} k e G F
        hom_inv_id := by
          apply functorTensor.hom_ext_tmul.{r₁} C k
          intro c g f
          dsimp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj]
          rw [ModuleCat.comp_apply, functorTensorEquivHom_ι, functorTensorEquivInv_ι]
          have hcond := functorTensor.condition_tmul.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F)
            (e.unit.app c) (G.map (e.counit.app (e.functor.obj c)).op g) f
          have hg : (e.functor.op ⋙ G).map (e.unit.app c).op
              (G.map (e.counit.app (e.functor.obj c)).op g) = g := by
            change (G.map (e.counit.app (e.functor.obj c)).op ≫
              G.map (e.functor.map (e.unit.app c)).op) g = g
            rw [← G.map_comp, ← op_comp, e.functor_unit_comp c]
            simp
          have hf : (e.functor ⋙ F).map (e.unit.app c) f =
              F.map (e.counitInv.app (e.functor.obj c)) f := by
            change F.map (e.functor.map (e.unit.app c)) f =
              F.map (e.counitInv.app (e.functor.obj c)) f
            have heq : e.functor.map (e.unit.app c) = e.counitInv.app (e.functor.obj c) :=
              (cancel_mono (e.counit.app (e.functor.obj c))).mp (by simp)
            rw [heq]
          rw [hg, hf] at hcond
          exact hcond.symm
        inv_hom_id := by
          apply functorTensor.hom_ext_tmul.{r₁} D k
          intro d g f
          rw [ModuleCat.comp_apply, functorTensorEquivInv_ι, functorTensorEquivHom_ι]
          have hcond := functorTensor.condition_tmul.{r₁} D k G F (e.counit.app d) g
            (F.map (e.counitInv.app d) f)
          have hf : F.map (e.counit.app d) (F.map (e.counitInv.app d) f) = f := by
            change (F.map (e.counitInv.app d) ≫ F.map (e.counit.app d)) f = f
            rw [← F.map_comp, Iso.inv_hom_id_app, F.map_id]
            rfl
          rw [hf] at hcond
          dsimp only [Functor.comp_obj, Functor.id_obj] at hcond
          rw [ModuleCat.id_apply]
          exact hcond })
    (fun {F₁ F₂} β => by
      apply functorTensor.hom_ext_tmul.{r₁} C k
      intro c g f
      change functorTensorEquivHom.{r₁} k e G F₂
          ((functorTensorRight.{r₁} C k (e.functor.op ⋙ G)).map (Functor.whiskerLeft e.functor β)
            (functorTensor.ι.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F₁) c (g ⊗ₜ[k] f))) =
        (functorTensorRight.{r₁} D k G).map β
          (functorTensorEquivHom.{r₁} k e G F₁
            (functorTensor.ι.{r₁} C k (e.functor.op ⋙ G) (e.functor ⋙ F₁) c (g ⊗ₜ[k] f)))
      rw [functorTensor.mapRight_ι_tmul, functorTensorEquivHom_ι, functorTensorEquivHom_ι,
        functorTensor.mapRight_ι_tmul]
      rfl)

/-- Any equivalence `e : C ≌ D` induces an isomorphism
`Tor_n^C(G ∘ e, F ∘ e) ≅ Tor_n^D(G, F)`. -/
noncomputable def functorTorIsoOfEquivalence.{r₁, v₁, u₁, v₂, u₂, w₁}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    [Small.{r₁} D] [∀ X Y : D, Small.{r₁} (X ⟶ Y)]
    [Small.{r₁} k] (n : ℕ) (e : C ≌ D) (G : ModC.{r₁} D k) (F : CMod.{r₁} D k) :
    (functorTor.{r₁} C k n (e.functor.op ⋙ G)).obj (e.functor ⋙ F) ≅
      (functorTor.{r₁} D k n G).obj F :=
  let W : CMod.{r₁} D k ⥤ CMod.{r₁} C k :=
    (Functor.whiskeringLeft C D (ModuleCat.{r₁} k)).obj e.functor
  let _ : W.IsEquivalence := (e.congrLeft (E := ModuleCat.{r₁} k)).isEquivalence_inverse
  let _ : W.Additive := { map_add := fun {_ _ _ _} => by ext; rfl }
  let P : ProjectiveResolution F := projectiveResolution F
  let PW : ProjectiveResolution (e.functor ⋙ F) := W.mapProjectiveResolution P
  let η : W ⋙ functorTensorRight.{r₁} C k (e.functor.op ⋙ G) ≅
      functorTensorRight.{r₁} D k G := functorTensorNatIsoOfEquivalence.{r₁} k e G
  let hIso := (HomologicalComplex.homologyFunctor (ModuleCat.{r₁} k) (ComplexShape.down ℕ) n).mapIso
    ((Functor.mapHomologicalComplexCompIso η (ComplexShape.down ℕ)).app P.complex)
  (functorTorObjIsoOfResolution.{r₁} C k n (e.functor.op ⋙ G) PW) ≪≫
    hIso ≪≫
    (functorTorObjIsoOfResolution.{r₁} D k n G P).symm

/-- Equivalence invariance of functor homology with constant coefficients `k*`. -/
noncomputable def functorTorConstIsoOfEquivalence.{r₁, v₁, u₁, v₂, u₂, w₁}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (k : Type w₁) [CommRing k]
    [Small.{r₁} C] [∀ X Y : C, Small.{r₁} (X ⟶ Y)]
    [Small.{r₁} D] [∀ X Y : D, Small.{r₁} (X ⟶ Y)]
    [Small.{r₁} k] (n : ℕ) (e : C ≌ D) (F : CMod.{r₁} D k) :
    (functorTor.{r₁} C k n (constFunctor.{r₁} C k)).obj (e.functor ⋙ F) ≅
      (functorTor.{r₁} D k n (constFunctor.{r₁} D k)).obj F :=
  (natIsoFunctorTor.{r₁} C k n (constFunctorWhiskeringIso.{r₁} C k e.functor).symm).app
      (e.functor ⋙ F) ≪≫
    functorTorIsoOfEquivalence.{r₁} k n e (constFunctor.{r₁} D k) F

private noncomputable def freeRepPUnitObjEquiv.{r₁, w₁} (k : Type w₁) [CommRing k] [Small.{r₁} k]
    (x : Discrete PUnit.{1}) :
    (Shrink.{r₁} (Discrete.mk PUnit.unit ⟶ x) →₀ Shrink.{r₁} k) ≃ₗ[k] Shrink.{r₁} k where
  toFun f := f (equivShrink.{r₁} _ (eqToHom (by cases x; rfl)))
  invFun r := Finsupp.single (equivShrink.{r₁} _ (eqToHom (by cases x; rfl))) r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext s
    rw [show s = equivShrink.{r₁} _ (eqToHom (by cases x; rfl)) from
      (equivShrink.{r₁} _).symm.injective (Subsingleton.elim _ _)]
    simp
  right_inv r := by simp

private lemma freeRepPUnitObjEquiv_apply_single.{r₁, w₁} (k : Type w₁) [CommRing k] [Small.{r₁} k]
    (x : Discrete PUnit.{1}) (s : Shrink.{r₁} (Discrete.mk PUnit.unit ⟶ x)) (r : Shrink.{r₁} k) :
    freeRepPUnitObjEquiv.{r₁} k x (Finsupp.single s r) = r := by
  have hsub : equivShrink.{r₁} (Discrete.mk PUnit.unit ⟶ x) (eqToHom (by cases x; rfl)) = s :=
    (equivShrink.{r₁} _).symm.injective (Subsingleton.elim _ _)
  change (Finsupp.single s r) (equivShrink.{r₁} _ (eqToHom (by cases x; rfl))) = r
  rw [hsub]; exact Finsupp.single_eq_same

/-- Sanity check on `Discrete PUnit`: the free representable equals the constant module `k_*`. -/
noncomputable def freeRepPUnitIsoConst.{r₁, w₁} (k : Type w₁) [CommRing k] [Small.{r₁} k] :
    freeRep.{r₁} (Discrete PUnit.{1}) k ⟨PUnit.unit⟩ ≅
      constFunctorCov.{r₁} (Discrete PUnit.{1}) k :=
  NatIso.ofComponents
    (fun x => LinearEquiv.toModuleIso (freeRepPUnitObjEquiv.{r₁} k x))
    (fun {x y} f => by
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun s => LinearMap.ext fun r => ?_
      change freeRepPUnitObjEquiv.{r₁} k y
          ((freeRep.{r₁} (Discrete PUnit.{1}) k ⟨PUnit.unit⟩).map f (Finsupp.single s r)) =
        freeRepPUnitObjEquiv.{r₁} k x (Finsupp.single s r)
      rw [freeRep_map_single, freeRepPUnitObjEquiv_apply_single, freeRepPUnitObjEquiv_apply_single])

/-- On `Discrete PUnit`, the constant module `k_*` is projective, so higher `Tor` vanishes. -/
theorem functorTor_succ_punit_isZero.{r₁, w₁} (k : Type w₁) [CommRing k] [Small.{r₁} k] (n : ℕ) :
    IsZero ((functorTor.{r₁} (Discrete PUnit.{1}) k (n + 1)
      (constFunctor.{r₁} (Discrete PUnit.{1}) k)).obj
        (constFunctorCov.{r₁} (Discrete PUnit.{1}) k)) := by
  have : Projective (constFunctorCov.{r₁} (Discrete PUnit.{1}) k) :=
    Projective.of_iso (freeRepPUnitIsoConst.{r₁} k) inferInstance
  exact functorTor_isZero_of_projective.{r₁} (Discrete PUnit.{1}) k n
    (constFunctor.{r₁} (Discrete PUnit.{1}) k) (constFunctorCov.{r₁} (Discrete PUnit.{1}) k)

/-- On `Discrete PUnit`, `Tor_0(k*, k_*) ≅ k`. -/
noncomputable def functorTorZeroPUnitIso.{r₁, w₁} (k : Type w₁) [CommRing k] [Small.{r₁} k] :
    (functorTor.{r₁} (Discrete PUnit.{1}) k 0
      (constFunctor.{r₁} (Discrete PUnit.{1}) k)).obj
        (constFunctorCov.{r₁} (Discrete PUnit.{1}) k) ≅
      ModuleCat.of k (Shrink.{r₁} k) :=
  let φg (x : Discrete PUnit.{1}) :
      (constFunctor.{r₁} (Discrete PUnit.{1}) k).obj (op x) ≃ₗ[k] k :=
    constFunctorLinearEquiv.{r₁} (Discrete PUnit.{1}) k (op x)
  let φf (x : Discrete PUnit.{1}) :
      (constFunctorCov.{r₁} (Discrete PUnit.{1}) k).obj x ≃ₗ[k] k :=
    constFunctorCovLinearEquiv.{r₁} (Discrete PUnit.{1}) k x
  let mkF (x : Discrete PUnit.{1}) (a : k) :
      (constFunctorCov.{r₁} (Discrete PUnit.{1}) k).obj x →ₗ[k] Shrink.{r₁} k :=
    { toFun := fun f => (Shrink.linearEquiv k k).symm (a * (φf x f))
      map_add' := fun _ _ => by rw [map_add, mul_add, map_add]
      map_smul' := fun _ _ => by
        dsimp only [RingHom.id_apply]
        rw [map_smul, smul_eq_mul, mul_left_comm, ← smul_eq_mul, map_smul] }
  let homMap :
      (functorTensorRight.{r₁} (Discrete PUnit.{1}) k
          (constFunctor.{r₁} (Discrete PUnit.{1}) k)).obj
        (constFunctorCov.{r₁} (Discrete PUnit.{1}) k) ⟶ ModuleCat.of k (Shrink.{r₁} k) :=
    functorTensor.descBilin.{r₁} (Discrete PUnit.{1}) k _ _
      (fun x =>
        { toFun := fun g => mkF x (φg x g)
          map_add' := fun _ _ => by
            ext f; dsimp only [LinearMap.add_apply, mkF, LinearMap.coe_mk, AddHom.coe_mk]
            rw [map_add, add_mul, map_add]
          map_smul' := fun _ _ => by
            ext f
            dsimp only [LinearMap.smul_apply, RingHom.id_apply, mkF, LinearMap.coe_mk,
              AddHom.coe_mk]
            rw [map_smul, smul_eq_mul, mul_assoc, ← smul_eq_mul, map_smul] })
      (fun c₁ c₂ h g f => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, mkF, φg, φf]
        rw [constFunctorLinearEquiv_map, constFunctorCovLinearEquiv_map])
  let invMap :
      ModuleCat.of k (Shrink.{r₁} k) ⟶
        (functorTensorRight.{r₁} (Discrete PUnit.{1}) k
            (constFunctor.{r₁} (Discrete PUnit.{1}) k)).obj
          (constFunctorCov.{r₁} (Discrete PUnit.{1}) k) :=
    ModuleCat.ofHom
      { toFun := fun a =>
          functorTensor.ι.{r₁} (Discrete PUnit.{1}) k _ _ ⟨PUnit.unit⟩
            ((φg ⟨PUnit.unit⟩).symm (1 : k) ⊗ₜ[k]
              (φf ⟨PUnit.unit⟩).symm ((Shrink.linearEquiv k k) a))
        map_add' := fun a₁ a₂ => by
          have hadd : (φf ⟨PUnit.unit⟩).symm ((Shrink.linearEquiv k k) (a₁ + a₂)) =
              (φf ⟨PUnit.unit⟩).symm ((Shrink.linearEquiv k k) a₁) +
              (φf ⟨PUnit.unit⟩).symm ((Shrink.linearEquiv k k) a₂) := by
            simp only [map_add]
          dsimp only
          rw [hadd, TensorProduct.tmul_add]
          exact map_add _ _ _
        map_smul' := fun c a => by
          have hsmul : (φf ⟨PUnit.unit⟩).symm ((Shrink.linearEquiv k k) (c • a)) =
              c • (φf ⟨PUnit.unit⟩).symm ((Shrink.linearEquiv k k) a) := by
            simp only [map_smul]
          dsimp only [RingHom.id_apply]
          rw [hsmul, TensorProduct.tmul_smul]
          exact map_smul _ _ _ }
  have hinv (a : Shrink.{r₁} k) : invMap a =
      functorTensor.ι.{r₁} (Discrete PUnit.{1}) k _ _ ⟨PUnit.unit⟩
        ((φg ⟨PUnit.unit⟩).symm (1 : k) ⊗ₜ[k]
          (φf ⟨PUnit.unit⟩).symm ((Shrink.linearEquiv k k) a)) := rfl
  (functorTorZeroIso.{r₁} (Discrete PUnit.{1}) k _).app _ ≪≫
    { hom := homMap, inv := invMap
      hom_inv_id := by
        apply functorTensor.hom_ext_tmul.{r₁} (Discrete PUnit.{1}) k
        intro x g f
        rcases x with ⟨⟨⟩⟩
        rw [ModuleCat.comp_apply]
        dsimp only [homMap]
        rw [functorTensor.ι_descBilin_tmul, hinv]
        dsimp only [mkF, LinearMap.coe_mk, AddHom.coe_mk]
        rw [LinearEquiv.apply_symm_apply]
        have hg : g = (φg ⟨PUnit.unit⟩ g) • (φg ⟨PUnit.unit⟩).symm (1 : k) := by
          apply (φg ⟨PUnit.unit⟩).injective
          rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
        have hf : (φf ⟨PUnit.unit⟩).symm (φg ⟨PUnit.unit⟩ g * φf ⟨PUnit.unit⟩ f) =
            (φg ⟨PUnit.unit⟩ g) • f := by
          apply (φf ⟨PUnit.unit⟩).injective
          rw [LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul]
        rw [hf, ← TensorProduct.smul_tmul, ← hg, ModuleCat.id_apply]
      inv_hom_id := by
        refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
        change homMap (invMap a) = a
        rw [hinv]
        dsimp only [homMap]
        rw [functorTensor.ι_descBilin_tmul]
        dsimp only [mkF, LinearMap.coe_mk, AddHom.coe_mk]
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul,
          LinearEquiv.symm_apply_apply] }

end FunctorTor

end CategoryTheory.FunctorHomology
