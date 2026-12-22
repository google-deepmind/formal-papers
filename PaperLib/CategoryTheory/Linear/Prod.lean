module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.CategoryTheory.Products.Preadditive

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Componentwise Linear Structures on Product Categories

For preadditive categories `C` and `D` equipped with `R`-linear structures over a semiring `R`, this
module equips the Cartesian product category `C × D` (with `TauCeti`'s componentwise preadditive
structure `TauCeti.instPreadditiveProd`) with the componentwise `R`-module structure on morphism
spaces and the induced `R`-linear category structure.

We construct the canonical `R`-linear isomorphism identifying `(X ⟶ Y)` in `C × D` with the product
module `(X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)`, the product endomorphism ring isomorphism
`End X ≃+* End X.1 × End X.2` over preadditive categories, and (over a commutative semiring `R`)
the product endomorphism `R`-algebra isomorphism `End X ≃ₐ[R] End X.1 × End X.2`. We further prove
additivity and `R`-linearity of coordinate projections, the factor-swap functor, Cartesian products
of functors, paired functors (and diagonal functors), and zero-padded section functors, establish
finite generation, freeness, and rank additivity of product morphism modules, and realize the
coordinate endomorphism `R`-algebra `R × R`, finite generation, freeness, `R`-rank `2`, and
distinct orthogonal idempotent coordinate projectors on `(ModuleCat.of R R, ModuleCat.of R R)` in
`ModuleCat.{u} R × ModuleCat.{u} R`.

## Main declarations

* `CategoryTheory.instModuleProdHom`: the componentwise `R`-module structure on `X ⟶ Y` in `C × D`.
* `CategoryTheory.instLinearProd`: the componentwise `R`-linear structure on `C × D`.
* `CategoryTheory.fst_smul_hom`, `CategoryTheory.snd_smul_hom`: coordinate projections of scalar
  multiples of morphisms in `C × D`.
* `CategoryTheory.prodHomLinearEquiv`, `CategoryTheory.prodHomLinearEquiv_def`,
  `CategoryTheory.prodHomLinearEquiv_eq_refl`, `CategoryTheory.prodHomLinearEquiv_apply`,
  `CategoryTheory.prodHomLinearEquiv_symm_apply`: canonical `R`-linear equivalence
  `(X ⟶ Y) ≃ₗ[R] (X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)`.
* `CategoryTheory.prodEndRingEquiv`, `CategoryTheory.prodEndRingEquiv_def`,
  `CategoryTheory.prodEndRingEquiv_apply_fst`, `CategoryTheory.prodEndRingEquiv_apply_snd`,
  `CategoryTheory.prodEndRingEquiv_symm_apply_asHom`: canonical ring equivalence
  `End X ≃+* End X.1 × End X.2`.
* `CategoryTheory.prodEndAlgEquiv`, `CategoryTheory.prodEndAlgEquiv_def`,
  `CategoryTheory.prodEndAlgEquiv_toRingEquiv`, `CategoryTheory.prodEndAlgEquiv_apply_fst`,
  `CategoryTheory.prodEndAlgEquiv_apply_snd`, `CategoryTheory.prodEndAlgEquiv_symm_apply_asHom`:
  canonical `R`-algebra equivalence `End X ≃ₐ[R] End X.1 × End X.2`.
* `CategoryTheory.instAdditiveProdSwap`, `CategoryTheory.instAdditiveFunctorProd'`,
  `CategoryTheory.instLinearProdFst`, `CategoryTheory.instLinearProdSnd`,
  `CategoryTheory.instLinearProdSwap`, `CategoryTheory.instLinearFunctorProd`,
  `CategoryTheory.instLinearFunctorProd'`, `CategoryTheory.instLinearFunctorDiag`,
  `CategoryTheory.instLinearProdSectLZero`, `CategoryTheory.instLinearProdSectRZero`: additivity and
  `R`-linearity instances for canonical product functors.
* `CategoryTheory.instModuleFiniteProdHom`, `CategoryTheory.instModuleFreeProdHom`,
  `CategoryTheory.finrank_prod_hom`: transfer of `Module.Finite` and `Module.Free` and rank
  additivity for morphism modules in `C × D`.
* `ModuleCat.prodSelfEndAlgEquiv`, `ModuleCat.prodSelfEndAlgEquiv_def`,
  `ModuleCat.prodSelfEndAlgEquiv_apply_fst`, `ModuleCat.prodSelfEndAlgEquiv_apply_snd`,
  `ModuleCat.prodSelfEndAlgEquiv_symm_apply_asHom`, `ModuleCat.finite_prod_self_end`,
  `ModuleCat.free_prod_self_end`, `ModuleCat.finrank_prod_self_end`,
  `ModuleCat.exists_orthogonal_idempotents_prod_self`: concrete `R × R` endomorphism algebra
  equivalence, finite generation, freeness, rank-`2` identity, and nontrivial orthogonal idempotent
  coordinate projectors in `ModuleCat.{u} R × ModuleCat.{u} R`.
-/

@[expose] public section

open TauCeti

namespace CategoryTheory

open Limits ZeroObject

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- For preadditive categories `C` and `D` and an object `X : C × D`, the endomorphism ring `End X`
in the product category is canonically isomorphic as a ring to `End X.1 × End X.2`. -/
def prodEndRingEquiv (X : C × D) : End X ≃+* End X.1 × End X.2 where
  toFun u := (End.of u.asHom.1, End.of u.asHom.2)
  invFun p := End.of (p.1.asHom, p.2.asHom)
  left_inv u := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' u v := by ext <;> rfl
  map_add' u v := by ext <;> rfl

/-- Explicit formula for `prodEndRingEquiv X` on an endomorphism `u : End X`. -/
theorem prodEndRingEquiv_def (X : C × D) (u : End X) :
    prodEndRingEquiv X u = (End.of u.asHom.1, End.of u.asHom.2) :=
  rfl

/-- First coordinate of `prodEndRingEquiv X u`. -/
@[simp, grind =]
theorem prodEndRingEquiv_apply_fst (X : C × D) (u : End X) :
    (prodEndRingEquiv X u).1 = End.of u.asHom.1 :=
  rfl

/-- Second coordinate of `prodEndRingEquiv X u`. -/
@[simp, grind =]
theorem prodEndRingEquiv_apply_snd (X : C × D) (u : End X) :
    (prodEndRingEquiv X u).2 = End.of u.asHom.2 :=
  rfl

/-- Underlying morphism of `(prodEndRingEquiv X).symm p` as a coordinate pair. -/
@[simp, grind =]
theorem prodEndRingEquiv_symm_apply_asHom (X : C × D) (p : End X.1 × End X.2) :
    ((prodEndRingEquiv X).symm p).asHom = (p.1.asHom, p.2.asHom) :=
  rfl

/-- The factor-swap functor `Prod.swap C D : C × D ⥤ D × C` between preadditive categories is
additive. -/
instance instAdditiveProdSwap : (Prod.swap C D).Additive where
  map_add := rfl

section PairingAdditive

variable {B : Type u₃} [Category.{v₃} B] [Preadditive B]

/-- Pairing two additive functors `F : B ⥤ C` and `G : B ⥤ D` with a common preadditive source
yields an additive functor `F.prod' G : B ⥤ C × D`. -/
instance instAdditiveFunctorProd' (F : B ⥤ C) (G : B ⥤ D) [F.Additive] [G.Additive] :
    (F.prod' G).Additive where
  map_add {_ _} _ _ := by
    ext
    · exact F.map_add
    · exact G.map_add

end PairingAdditive

end Preadditive

section Linear

variable {R : Type w} [Semiring R]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear R D]

/-- The componentwise `R`-module structure on morphism spaces `X ⟶ Y` in a product `C × D` of
`R`-linear preadditive categories. -/
instance instModuleProdHom (X Y : C × D) : Module R (X ⟶ Y) :=
  inferInstanceAs (Module R ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))

/-- The componentwise `R`-linear category structure on a product `C × D` of `R`-linear preadditive
categories. -/
instance instLinearProd : Linear R (C × D) where
  homModule := instModuleProdHom
  smul_comp _ _ _ r f g := by
    ext
    · exact Linear.smul_comp _ _ _ r f.1 g.1
    · exact Linear.smul_comp _ _ _ r f.2 g.2
  comp_smul _ _ _ f r g := by
    ext
    · exact Linear.comp_smul _ _ _ f.1 r g.1
    · exact Linear.comp_smul _ _ _ f.2 r g.2

/-- The first coordinate of a scalar multiple `r • f` in `C × D` is `r • f.1`. -/
theorem fst_smul_hom {X Y : C × D} (r : R) (f : X ⟶ Y) :
    (r • f).1 = r • f.1 :=
  rfl

/-- The second coordinate of a scalar multiple `r • f` in `C × D` is `r • f.2`. -/
theorem snd_smul_hom {X Y : C × D} (r : R) (f : X ⟶ Y) :
    (r • f).2 = r • f.2 :=
  rfl

variable (R) in
/-- The canonical `R`-linear isomorphism between morphisms `X ⟶ Y` in `C × D` and pairs of
coordinate morphisms `(X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)`. -/
def prodHomLinearEquiv (X Y : C × D) :
    (X ⟶ Y) ≃ₗ[R] (X.1 ⟶ Y.1) × (X.2 ⟶ Y.2) where
  toFun f := (f.1, f.2)
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `prodHomLinearEquiv R X Y`. -/
theorem prodHomLinearEquiv_def (X Y : C × D) :
    prodHomLinearEquiv R X Y =
      { toFun := fun f ↦ (f.1, f.2)
        invFun := fun p ↦ (p.1, p.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

/-- Under `(X ⟶ Y) = ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2))`, `prodHomLinearEquiv R X Y` simplifies to
`LinearEquiv.refl R ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2))`. -/
@[simp, grind =]
theorem prodHomLinearEquiv_eq_refl (X Y : C × D) :
    prodHomLinearEquiv R X Y = LinearEquiv.refl R ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)) :=
  rfl

/-- Evaluating `prodHomLinearEquiv R X Y` on `f : X ⟶ Y` extracts its coordinate pair
`(f.1, f.2)`. -/
@[grind =]
theorem prodHomLinearEquiv_apply (X Y : C × D) (f : X ⟶ Y) :
    prodHomLinearEquiv R X Y f = (f.1, f.2) :=
  rfl

/-- Evaluating `(prodHomLinearEquiv R X Y).symm` on `p : (X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)` forms the
product morphism `(p.1, p.2) : X ⟶ Y`. -/
@[grind =]
theorem prodHomLinearEquiv_symm_apply (X Y : C × D) (p : (X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)) :
    (prodHomLinearEquiv R X Y).symm p = (p.1, p.2) :=
  rfl

/-- The first projection functor `Prod.fst C D : C × D ⥤ C` is `R`-linear. -/
instance instLinearProdFst : (Prod.fst C D).Linear R where
  map_smul _ _ := rfl

/-- The second projection functor `Prod.snd C D : C × D ⥤ D` is `R`-linear. -/
instance instLinearProdSnd : (Prod.snd C D).Linear R where
  map_smul _ _ := rfl

/-- The factor-swap functor `Prod.swap C D : C × D ⥤ D × C` is `R`-linear. -/
instance instLinearProdSwap : (Prod.swap C D).Linear R where
  map_smul _ _ := rfl

section FunctorProd

variable {C' : Type u₃} [Category.{v₃} C'] [Preadditive C'] [Linear R C']
  {D' : Type u₄} [Category.{v₄} D'] [Preadditive D'] [Linear R D']

/-- The Cartesian product `F.prod G : C × D ⥤ C' × D'` of two `R`-linear functors is `R`-linear. -/
instance instLinearFunctorProd (F : C ⥤ C') (G : D ⥤ D')
    [Functor.Linear R F] [Functor.Linear R G] :
    (F.prod G).Linear R where
  map_smul f r := by
    ext
    · exact F.map_smul r f.1
    · exact G.map_smul r f.2

end FunctorProd

section FunctorProd'

variable {B : Type u₃} [Category.{v₃} B] [Preadditive B] [Linear R B]

/-- Pairing two `R`-linear functors `F : B ⥤ C` and `G : B ⥤ D` with a common source yields an
`R`-linear functor `F.prod' G : B ⥤ C × D`. -/
instance instLinearFunctorProd' (F : B ⥤ C) (G : B ⥤ D)
    [Functor.Linear R F] [Functor.Linear R G] :
    (F.prod' G).Linear R where
  map_smul f r := by
    ext
    · exact F.map_smul r f
    · exact G.map_smul r f

end FunctorProd'

/-- The diagonal functor `Functor.diag C : C ⥤ C × C` on an `R`-linear category is `R`-linear. -/
instance instLinearFunctorDiag : (Functor.diag C).Linear R :=
  inferInstanceAs (((𝟭 C).prod' (𝟭 C)).Linear R)

/-- Inserting a zero object in the second coordinate defines an `R`-linear functor
`Prod.sectL C (0 : D) : C ⥤ C × D`. -/
instance instLinearProdSectLZero [HasZeroObject D] : (Prod.sectL C (0 : D)).Linear R where
  map_smul f r := by
    apply Prod.hom_ext
    · rfl
    · exact (isZero_zero D).eq_of_src _ _

/-- Inserting a zero object in the first coordinate defines an `R`-linear functor
`Prod.sectR (0 : C) D : D ⥤ C × D`. -/
instance instLinearProdSectRZero [HasZeroObject C] : (Prod.sectR (0 : C) D).Linear R where
  map_smul f r := by
    apply Prod.hom_ext
    · exact (isZero_zero C).eq_of_src _ _
    · rfl

/-- If both coordinate Hom-modules `X.1 ⟶ Y.1` and `X.2 ⟶ Y.2` are finitely generated over `R`,
then `X ⟶ Y` in `C × D` is finitely generated over `R`. -/
instance instModuleFiniteProdHom (X Y : C × D)
    [Module.Finite R (X.1 ⟶ Y.1)] [Module.Finite R (X.2 ⟶ Y.2)] :
    Module.Finite R (X ⟶ Y) :=
  Module.Finite.equiv (prodHomLinearEquiv R X Y).symm

/-- If both coordinate Hom-modules `X.1 ⟶ Y.1` and `X.2 ⟶ Y.2` are free over `R`, then `X ⟶ Y` in
`C × D` is free over `R`. -/
instance instModuleFreeProdHom (X Y : C × D)
    [Module.Free R (X.1 ⟶ Y.1)] [Module.Free R (X.2 ⟶ Y.2)] :
    Module.Free R (X ⟶ Y) :=
  Module.Free.of_equiv (prodHomLinearEquiv R X Y).symm

/-- Over a semiring `R` satisfying the strong rank condition, when both coordinate Hom-modules
`X.1 ⟶ Y.1` and `X.2 ⟶ Y.2` are finitely generated and free over `R`, the `R`-rank of `X ⟶ Y` in
`C × D` is the sum of the two coordinate `R`-ranks. -/
theorem finrank_prod_hom [StrongRankCondition R] (X Y : C × D)
    [Module.Free R (X.1 ⟶ Y.1)] [Module.Finite R (X.1 ⟶ Y.1)]
    [Module.Free R (X.2 ⟶ Y.2)] [Module.Finite R (X.2 ⟶ Y.2)] :
    Module.finrank R (X ⟶ Y) =
      Module.finrank R (X.1 ⟶ Y.1) + Module.finrank R (X.2 ⟶ Y.2) := by
  rw [(prodHomLinearEquiv R X Y).finrank_eq, Module.finrank_prod]

end Linear

section CommSemiring

variable {R : Type w} [CommSemiring R]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear R D]

variable (R) in
/-- Over a commutative semiring `R`, for `R`-linear preadditive categories `C` and `D` and an
object `X : C × D`, the endomorphism `R`-algebra `End X` is canonically isomorphic as an
`R`-algebra to `End X.1 × End X.2`. -/
def prodEndAlgEquiv (X : C × D) : End X ≃ₐ[R] End X.1 × End X.2 where
  __ := prodEndRingEquiv X
  map_smul' r u := by
    ext <;> simp

/-- Explicit coordinate formula for `prodEndAlgEquiv R X`. -/
theorem prodEndAlgEquiv_def (X : C × D) (u : End X) :
    prodEndAlgEquiv R X u = (End.of u.asHom.1, End.of u.asHom.2) :=
  rfl

/-- Forgetting the `R`-algebra structure on `prodEndAlgEquiv R X` recovers `prodEndRingEquiv X`. -/
@[simp, grind =]
theorem prodEndAlgEquiv_toRingEquiv (X : C × D) :
    (prodEndAlgEquiv R X).toRingEquiv = prodEndRingEquiv X :=
  rfl

/-- First coordinate of `prodEndAlgEquiv R X u`. -/
@[simp, grind =]
theorem prodEndAlgEquiv_apply_fst (X : C × D) (u : End X) :
    (prodEndAlgEquiv R X u).1 = End.of u.asHom.1 :=
  rfl

/-- Second coordinate of `prodEndAlgEquiv R X u`. -/
@[simp, grind =]
theorem prodEndAlgEquiv_apply_snd (X : C × D) (u : End X) :
    (prodEndAlgEquiv R X u).2 = End.of u.asHom.2 :=
  rfl

/-- Underlying morphism of `(prodEndAlgEquiv R X).symm p` as a coordinate pair. -/
@[simp, grind =]
theorem prodEndAlgEquiv_symm_apply_asHom (X : C × D) (p : End X.1 × End X.2) :
    ((prodEndAlgEquiv R X).symm p).asHom = (p.1.asHom, p.2.asHom) :=
  rfl

end CommSemiring

end CategoryTheory

namespace ModuleCat

open CategoryTheory

universe u

section CommRing

variable (R : Type u) [CommRing R]

/-- Over a commutative ring `R`, the endomorphism `R`-algebra of the rank-one pair
`(ModuleCat.of R R, ModuleCat.of R R)` in `ModuleCat.{u} R × ModuleCat.{u} R` is canonically
isomorphic to `R × R` via coordinate evaluation at `1`. -/
def prodSelfEndAlgEquiv :
    End (ModuleCat.of R R, ModuleCat.of R R) ≃ₐ[R] R × R where
  toFun u := (u.asHom.1.hom 1, u.asHom.2.hom 1)
  invFun p := End.of (p.1 • 𝟙 (ModuleCat.of R R), p.2 • 𝟙 (ModuleCat.of R R))
  left_inv u := by
    apply End.ext
    apply Prod.hom_ext
    · refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      change u.asHom.1.hom 1 * x = u.asHom.1.hom x
      simpa [mul_comm] using (u.asHom.1.hom.map_smul x 1).symm
    · refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      change u.asHom.2.hom 1 * x = u.asHom.2.hom x
      simpa [mul_comm] using (u.asHom.2.hom.map_smul x 1).symm
  right_inv p := by
    ext
    · change (p.1 • LinearMap.id : R →ₗ[R] R) 1 = p.1
      simp
    · change (p.2 • LinearMap.id : R →ₗ[R] R) 1 = p.2
      simp
  map_mul' u v := by
    ext
    · rw [End.mul_asHom]
      change u.asHom.1.hom (v.asHom.1.hom 1) = u.asHom.1.hom 1 * v.asHom.1.hom 1
      nth_rw 1 [← mul_one (v.asHom.1.hom 1), ← smul_eq_mul, u.asHom.1.hom.map_smul, smul_eq_mul,
        mul_comm]
    · rw [End.mul_asHom]
      change u.asHom.2.hom (v.asHom.2.hom 1) = u.asHom.2.hom 1 * v.asHom.2.hom 1
      nth_rw 1 [← mul_one (v.asHom.2.hom 1), ← smul_eq_mul, u.asHom.2.hom.map_smul, smul_eq_mul,
        mul_comm]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit coordinate evaluation formula for `ModuleCat.prodSelfEndAlgEquiv R`. -/
theorem prodSelfEndAlgEquiv_def (u : End (ModuleCat.of R R, ModuleCat.of R R)) :
    prodSelfEndAlgEquiv R u = (u.asHom.1.hom 1, u.asHom.2.hom 1) :=
  rfl

/-- First coordinate of `ModuleCat.prodSelfEndAlgEquiv R u`. -/
@[simp, grind =]
theorem prodSelfEndAlgEquiv_apply_fst (u : End (ModuleCat.of R R, ModuleCat.of R R)) :
    (prodSelfEndAlgEquiv R u).1 = u.asHom.1.hom 1 :=
  rfl

/-- Second coordinate of `ModuleCat.prodSelfEndAlgEquiv R u`. -/
@[simp, grind =]
theorem prodSelfEndAlgEquiv_apply_snd (u : End (ModuleCat.of R R, ModuleCat.of R R)) :
    (prodSelfEndAlgEquiv R u).2 = u.asHom.2.hom 1 :=
  rfl

/-- Underlying morphism of `(ModuleCat.prodSelfEndAlgEquiv R).symm p` as coordinate scalar
multiples of the identity. -/
@[simp, grind =]
theorem prodSelfEndAlgEquiv_symm_apply_asHom (p : R × R) :
    ((prodSelfEndAlgEquiv R).symm p).asHom =
      (p.1 • 𝟙 (ModuleCat.of R R), p.2 • 𝟙 (ModuleCat.of R R)) :=
  rfl

/-- Over a commutative ring `R`, the endomorphism `R`-module of
`(ModuleCat.of R R, ModuleCat.of R R)` in `ModuleCat.{u} R × ModuleCat.{u} R` is finitely generated
over `R`. -/
theorem finite_prod_self_end :
    Module.Finite R
      ((ModuleCat.of R R, ModuleCat.of R R) ⟶ (ModuleCat.of R R, ModuleCat.of R R)) := by
  have hEquiv : (ModuleCat.of R R ⟶ ModuleCat.of R R) ≃ₗ[R] R :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R)
  have : Module.Finite R (ModuleCat.of R R ⟶ ModuleCat.of R R) :=
    Module.Finite.equiv hEquiv.symm
  infer_instance

/-- Over a commutative ring `R`, the endomorphism `R`-module of
`(ModuleCat.of R R, ModuleCat.of R R)` in `ModuleCat.{u} R × ModuleCat.{u} R` is free over `R`. -/
theorem free_prod_self_end :
    Module.Free R
      ((ModuleCat.of R R, ModuleCat.of R R) ⟶ (ModuleCat.of R R, ModuleCat.of R R)) := by
  have hEquiv : (ModuleCat.of R R ⟶ ModuleCat.of R R) ≃ₗ[R] R :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R)
  have : Module.Free R (ModuleCat.of R R ⟶ ModuleCat.of R R) :=
    Module.Free.of_equiv hEquiv.symm
  infer_instance

/-- Over a nontrivial commutative ring `R`, the endomorphism `R`-module of
`(ModuleCat.of R R, ModuleCat.of R R)` in `ModuleCat.{u} R × ModuleCat.{u} R` has free `R`-rank
`2`. -/
theorem finrank_prod_self_end [Nontrivial R] :
    Module.finrank R
        ((ModuleCat.of R R, ModuleCat.of R R) ⟶ (ModuleCat.of R R, ModuleCat.of R R)) = 2 := by
  have hEquiv : (ModuleCat.of R R ⟶ ModuleCat.of R R) ≃ₗ[R] R :=
    ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R)
  have : Module.Free R (ModuleCat.of R R ⟶ ModuleCat.of R R) :=
    Module.Free.of_equiv hEquiv.symm
  have : Module.Finite R (ModuleCat.of R R ⟶ ModuleCat.of R R) :=
    Module.Finite.equiv hEquiv.symm
  rw [finrank_prod_hom, hEquiv.finrank_eq, Module.finrank_self]

/-- Over a nontrivial commutative ring `R`, the object `(ModuleCat.of R R, ModuleCat.of R R)` in
`ModuleCat.{u} R × ModuleCat.{u} R` admits two distinct, nonzero, non-identity orthogonal
idempotent endomorphisms summing to the identity, realized by the coordinate projectors
`(𝟙 (ModuleCat.of R R), 0)` and `(0, 𝟙 (ModuleCat.of R R))`. -/
theorem exists_orthogonal_idempotents_prod_self [Nontrivial R] :
    ∃ e₁ e₂ : (ModuleCat.of R R, ModuleCat.of R R) ⟶ (ModuleCat.of R R, ModuleCat.of R R),
      e₁ ≠ e₂ ∧ e₁ ≠ 0 ∧ e₂ ≠ 0 ∧
      e₁ ≠ 𝟙 (ModuleCat.of R R, ModuleCat.of R R) ∧
      e₂ ≠ 𝟙 (ModuleCat.of R R, ModuleCat.of R R) ∧
      e₁ ≫ e₁ = e₁ ∧ e₂ ≫ e₂ = e₂ ∧ e₁ ≫ e₂ = 0 ∧ e₂ ≫ e₁ = 0 ∧
      e₁ + e₂ = 𝟙 (ModuleCat.of R R, ModuleCat.of R R) := by
  refine ⟨(𝟙 (ModuleCat.of R R), 0), (0, 𝟙 (ModuleCat.of R R)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro h
    have h1 : (1 : R) = 0 :=
      congrArg (fun f : (ModuleCat.of R R, ModuleCat.of R R) ⟶ _ ↦ f.1.hom 1) h
    exact one_ne_zero h1
  · intro h
    have h1 : (1 : R) = 0 :=
      congrArg (fun f : (ModuleCat.of R R, ModuleCat.of R R) ⟶ _ ↦ f.1.hom 1) h
    exact one_ne_zero h1
  · intro h
    have h1 : (1 : R) = 0 :=
      congrArg (fun f : (ModuleCat.of R R, ModuleCat.of R R) ⟶ _ ↦ f.2.hom 1) h
    exact one_ne_zero h1
  · intro h
    have h1 : (0 : R) = 1 :=
      congrArg (fun f : (ModuleCat.of R R, ModuleCat.of R R) ⟶ _ ↦ f.2.hom 1) h
    exact zero_ne_one h1
  · intro h
    have h1 : (0 : R) = 1 :=
      congrArg (fun f : (ModuleCat.of R R, ModuleCat.of R R) ⟶ _ ↦ f.1.hom 1) h
    exact zero_ne_one h1
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp
  · ext <;> simp

end CommRing

end ModuleCat
