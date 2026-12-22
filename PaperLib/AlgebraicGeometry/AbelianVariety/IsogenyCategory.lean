/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.AbelianTangent
public import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyDegree
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import TauCeti.CategoryTheory.Linear.Conj

import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Elementary
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Opposite

/-!
# The Isogeny Category and Endomorphism `ℚ`-Algebras of Abelian Varieties

Tensoring the commutative homomorphism groups of abelian varieties over a field `K` with `ℚ`
converts isogenies into categorical isomorphisms. For abelian varieties `A` and `B` over `K`, this
module constructs the rational homomorphism `ℚ`-vector space
`AbelianVariety.RatHom A B := ℚ ⊗[ℤ] Additive (A ⟶ B)`, the endomorphism `ℚ`-algebra
`AbelianVariety.RatEnd A := ℚ ⊗[ℤ] End A`, `ℚ`-bilinear composition `RatHom.comp`, and the
`ℚ`-linear preadditive **isogeny category** `AbelianVariety.IsogenyCategory K` equipped with the
localization functor `AbelianVariety.toIsogenyCategory K`, zero object, and finite biproducts.

Using localization at `Submonoid.pos ℤ` and Deligne factorisation duals from `IsogenyDegree`, we
prove common denominators (`exists_nat_pos_smul_eq_toRatHom`), the torsion kernel criterion
(`toRatHom_eq_zero_iff`), invertibility of every isogeny in `IsogenyCategory K` with explicit
inverse `(degree f : ℚ)⁻¹ • toRatHom hf.dual` (`IsIsogeny.toIsogenyCategoryIso`) and induced
`ℚ`-algebra conjugation isomorphism (`IsIsogeny.ratEndAlgEquiv`), and the converse `mulBy`
factorisation (`exists_comp_eq_mulBy_of_isIso_map_toIsogenyCategory`). In characteristic zero, we
extend `tangentSpaceMap` uniquely to `ratTangentMap`, `ratTangentFunctor`, and
`RatEnd.tangentAlgHom`, deducing tangent linear equivalence and Krull dimension invariance across
`IsogenyCategory K` isomorphisms. Finally, we prove `ℤ`-torsion-freeness of `End W.toAbelianVariety`
for elliptic Weierstrass curves `W`, injectivity of `toRatEnd`, and `[Nontrivial]` witnesses over
`ℚ`.

## Main declarations

* `PaperLib.AlgebraicGeometry.AbelianVariety.RatHom`, `toRatHom`, `toRatHomAddHom`, `RatHom.comp`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.RatEnd`, `toRatEnd`, `ratEndAlgEquivEnd`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyCategory`, `toIsogenyCategory`,
  `prodBinaryBicone`, `prodBinaryBiconeIsBilimit`, `toIsogenyCategoryProdIsoBiprod`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.exists_nat_pos_smul_eq_toRatHom`,
  `toRatHom_eq_zero_iff`, `IsIsogeny.toIsogenyCategoryIso`,
  `isIso_map_toIsogenyCategory_of_isIsogeny`, `IsIsogeny.ratEndAlgEquiv`,
  `exists_comp_eq_mulBy_of_isIso_map_toIsogenyCategory`,
  `isIso_map_toIsogenyCategory_iff_of_isIsogeny_mulBy`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.ratTangentMap`, `ratTangentMap_unique`,
  `ratTangentFunctor`, `RatEnd.tangentAlgHom`, `isogenyCategoryIsoTangentLinearEquiv`,
  `dim_eq_of_isogenyCategory_iso`, `bijective_tangentMap_of_isIso_map_toIsogenyCategory`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.isTorsionFree_end_toAbelianVariety`,
  `injective_toRatEnd_toAbelianVariety`, `nontrivial_ratEnd_toAbelianVariety`,
  `isIso_map_toIsogenyCategory_toAbelianVariety_iff`, `subsingleton_ratEnd_trivial`,
  `exists_elliptic_rat_isIso_and_not_isIso`.

## References

* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer, 1986, pp. 103–150, doi:10.1007/978-1-4613-8655-1_5.
* S. Lang, *Abelian Varieties*, Springer, 1983, doi:10.1007/978-1-4419-8534-7.
* D. Mumford, *Abelian Varieties*, Oxford University Press, 1970.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

/-- The **isogeny category** `AV⁰_K` of abelian varieties over a field `K`: objects wrap abelian
varieties `of : AbelianVariety K`, and morphisms `X ⟶ Y` are rational homomorphisms
`RatHom X.of Y.of = ℚ ⊗[ℤ] Additive (X.of ⟶ Y.of)`. -/
@[ext]
structure IsogenyCategory (K : Type u) [Field K] where
  /-- The underlying abelian variety over `K` of an object in `IsogenyCategory K`. -/
  of : AbelianVariety K

variable {K : Type u} [Field K]

noncomputable section

/-! ### Rational homomorphism spaces and endomorphism `ℚ`-algebras -/

/-- The **rational homomorphism space** `ℚ ⊗[ℤ] Additive (A ⟶ B)` between abelian varieties `A`
and `B` over `K`, where `Additive (A ⟶ B)` writes the pointwise homomorphism group additively. -/
abbrev RatHom (A B : AbelianVariety K) : Type u :=
  ℚ ⊗[ℤ] Additive (A ⟶ B)

/-- The **endomorphism `ℚ`-algebra** `ℚ ⊗[ℤ] End A` of an abelian variety `A` over `K`. -/
abbrev RatEnd (A : AbelianVariety K) : Type u :=
  ℚ ⊗[ℤ] AbelianVariety.End A

section BasicMaps

variable {A B C D : AbelianVariety K}

/-- The canonical additive group homomorphism `Additive (A ⟶ B) →+ RatHom A B` sending `f` to
`1 ⊗ₜ f`. -/
def toRatHomAddHom (A B : AbelianVariety K) : Additive (A ⟶ B) →+ RatHom A B :=
  (TensorProduct.mk ℤ ℚ (Additive (A ⟶ B)) 1).toAddMonoidHom

/-- Defining equation of `toRatHomAddHom`. -/
theorem toRatHomAddHom_def (A B : AbelianVariety K) :
    toRatHomAddHom A B = (TensorProduct.mk ℤ ℚ (Additive (A ⟶ B)) 1).toAddMonoidHom := by
  rw [toRatHomAddHom]

@[simp, grind =]
theorem toRatHomAddHom_apply (f : Additive (A ⟶ B)) :
    toRatHomAddHom A B f = (1 : ℚ) ⊗ₜ[ℤ] f := by
  rw [toRatHomAddHom_def]; rfl

/-- Send a homomorphism `f : A ⟶ B` of abelian varieties to `1 ⊗ₜ Additive.ofMul f` in
`RatHom A B`. -/
def toRatHom (f : A ⟶ B) : RatHom A B :=
  toRatHomAddHom A B (Additive.ofMul f)

/-- Defining equation of `toRatHom` as `1 ⊗ₜ[ℤ] Additive.ofMul f`. -/
theorem toRatHom_def (f : A ⟶ B) :
    toRatHom f = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul f := by
  rw [toRatHom, toRatHomAddHom_apply]

@[simp, grind =]
theorem toRatHom_one (A B : AbelianVariety K) : toRatHom (1 : A ⟶ B) = 0 := by simp [toRatHom_def]

@[simp, grind =]
theorem toRatHom_mul (f g : A ⟶ B) : toRatHom (f * g) = toRatHom f + toRatHom g := by
  rw [toRatHom_def, toRatHom_def, toRatHom_def, ofMul_mul, tmul_add]

@[simp, grind =]
theorem toRatHom_inv (f : A ⟶ B) : toRatHom f⁻¹ = -toRatHom f := by
  rw [toRatHom_def, toRatHom_def, ofMul_inv, tmul_neg]

@[simp, grind =]
theorem toRatHom_div (f g : A ⟶ B) : toRatHom (f / g) = toRatHom f - toRatHom g := by
  rw [div_eq_mul_inv, toRatHom_mul, toRatHom_inv, sub_eq_add_neg]

@[simp, grind =]
theorem toRatHom_npow (f : A ⟶ B) (n : ℕ) : toRatHom (f ^ n) = (n : ℚ) • toRatHom f := by
  rw [toRatHom_def, toRatHom_def, ofMul_pow, tmul_smul, Nat.cast_smul_eq_nsmul]

@[simp, grind =]
theorem toRatHom_zpow (f : A ⟶ B) (n : ℤ) : toRatHom (f ^ n) = (n : ℚ) • toRatHom f := by
  rw [toRatHom_def, toRatHom_def, ofMul_zpow, tmul_smul, Int.cast_smul_eq_zsmul]

/-- Multiplication by `n : ℤ` maps under `toRatHom` to `(n : ℚ)` times `toRatHom (𝟙 A)`. -/
@[simp, grind =]
theorem toRatHom_mulBy (A : AbelianVariety K) (n : ℤ) :
    toRatHom (mulBy A n) = (n : ℚ) • toRatHom (𝟙 A) := by
  rw [mulBy_eq_zpow, toRatHom_zpow]

private def homCompBilin (A B C : AbelianVariety K) :
    Additive (A ⟶ B) →ₗ[ℤ] Additive (B ⟶ C) →ₗ[ℤ] Additive (A ⟶ C) :=
  LinearMap.mk₂ ℤ (fun f g ↦ Additive.ofMul (Additive.toMul f ≫ Additive.toMul g))
    (fun f₁ f₂ g ↦ by rw [toMul_add, Hom.mul_comp, ofMul_mul])
    (fun n f g ↦ by rw [toMul_zsmul, Hom.zpow_comp, ofMul_zpow])
    (fun f g₁ g₂ ↦ by rw [toMul_add, Hom.comp_mul, ofMul_mul])
    (fun n f g ↦ by rw [toMul_zsmul, Hom.comp_zpow, ofMul_zpow])

/-- `ℚ`-bilinear composition `RatHom A B →ₗ[ℚ] RatHom B C →ₗ[ℚ] RatHom A C` in categorical diagram
order, sending `(q ⊗ₜ f)` and `(r ⊗ₜ g)` to `(q * r) ⊗ₜ (f ≫ g)`. -/
def RatHom.comp : RatHom A B →ₗ[ℚ] RatHom B C →ₗ[ℚ] RatHom A C :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q ↦
        { toFun := fun f ↦
            q • TensorProduct.AlgebraTensorModule.map LinearMap.id (homCompBilin A B C f)
          map_add' := fun f₁ f₂ ↦ by ext g; simp [map_add, tmul_add]
          map_smul' := fun n f ↦ by ext g; simp [map_smul, smul_comm q n] }
      map_add' := fun q₁ q₂ ↦ by ext f g; simp [add_smul]
      map_smul' := fun q₁ q₂ ↦ by ext f g; simp [mul_smul] }

@[simp, grind =]
theorem RatHom.comp_tmul (q r : ℚ) (f : A ⟶ B) (g : B ⟶ C) :
    RatHom.comp (q ⊗ₜ[ℤ] Additive.ofMul f) (r ⊗ₜ[ℤ] Additive.ofMul g) =
      (q * r) ⊗ₜ[ℤ] Additive.ofMul (f ≫ g) := by
  simp [RatHom.comp, homCompBilin, smul_tmul']

@[simp, grind =]
theorem RatHom.comp_toRatHom (f : A ⟶ B) (g : B ⟶ C) :
    RatHom.comp (toRatHom f) (toRatHom g) = toRatHom (f ≫ g) := by
  rw [toRatHom_def, toRatHom_def, RatHom.comp_tmul, one_mul, ← toRatHom_def]

@[simp, grind =]
theorem RatHom.id_comp (φ : RatHom A B) : RatHom.comp (toRatHom (𝟙 A)) φ = φ :=
  TensorProduct.inductionOn φ
    (fun q f ↦ by rw [toRatHom_def, ← ofMul_toMul f, RatHom.comp_tmul, one_mul, Category.id_comp])
    (fun _ _ hx hy ↦ by rw [map_add, hx, hy])

@[simp, grind =]
theorem RatHom.comp_id (φ : RatHom A B) : RatHom.comp φ (toRatHom (𝟙 B)) = φ :=
  TensorProduct.inductionOn φ
    (fun q f ↦ by rw [toRatHom_def, ← ofMul_toMul f, RatHom.comp_tmul, mul_one, Category.comp_id])
    (fun _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply, hx, hy])

/-- Associativity of `ℚ`-bilinear composition on rational homomorphism spaces. -/
theorem RatHom.comp_assoc (φ : RatHom A B) (ψ : RatHom B C) (θ : RatHom C D) :
    RatHom.comp (RatHom.comp φ ψ) θ = RatHom.comp φ (RatHom.comp ψ θ) := by
  refine TensorProduct.inductionOn φ ?_ ?_
  · intro q f
    refine TensorProduct.inductionOn ψ ?_ ?_
    · intro r g
      refine TensorProduct.inductionOn θ ?_ ?_
      · intro s h
        rw [← ofMul_toMul f, ← ofMul_toMul g, ← ofMul_toMul h,
          RatHom.comp_tmul, RatHom.comp_tmul, RatHom.comp_tmul, RatHom.comp_tmul,
          mul_assoc, Category.assoc]
      · intro x y hx hy
        rw [map_add, map_add, map_add, hx, hy]
    · intro x y hx hy
      have h1 : RatHom.comp (RatHom.comp (q ⊗ₜ[ℤ] f) (x + y)) θ =
          RatHom.comp (RatHom.comp (q ⊗ₜ[ℤ] f) x) θ +
            RatHom.comp (RatHom.comp (q ⊗ₜ[ℤ] f) y) θ := by
        rw [map_add, map_add, LinearMap.add_apply]
      have h2 : RatHom.comp (q ⊗ₜ[ℤ] f) (RatHom.comp (x + y) θ) =
          RatHom.comp (q ⊗ₜ[ℤ] f) (RatHom.comp x θ) +
            RatHom.comp (q ⊗ₜ[ℤ] f) (RatHom.comp y θ) := by
        rw [map_add, LinearMap.add_apply, map_add]
      rw [h1, h2, hx, hy]
  · intro x y hx hy
    have h1 : RatHom.comp (RatHom.comp (x + y) ψ) θ =
        RatHom.comp (RatHom.comp x ψ) θ + RatHom.comp (RatHom.comp y ψ) θ := by
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
    have h2 : RatHom.comp (x + y) (RatHom.comp ψ θ) =
        RatHom.comp x (RatHom.comp ψ θ) + RatHom.comp y (RatHom.comp ψ θ) := by
      rw [map_add, LinearMap.add_apply]
    rw [h1, h2, hx, hy]

/-- The canonical unital ring homomorphism `End A →+* RatEnd A` sending an endomorphism `x` to
`1 ⊗ₜ x`. -/
def toRatEnd (A : AbelianVariety K) : AbelianVariety.End A →+* RatEnd A :=
  (Algebra.TensorProduct.includeRight : AbelianVariety.End A →ₐ[ℤ] RatEnd A).toRingHom

/-- Defining equation of `toRatEnd`. -/
theorem toRatEnd_def (A : AbelianVariety K) :
    toRatEnd A =
      (Algebra.TensorProduct.includeRight : AbelianVariety.End A →ₐ[ℤ] RatEnd A).toRingHom := by
  rw [toRatEnd]

@[simp, grind =]
theorem toRatEnd_apply (x : AbelianVariety.End A) :
    toRatEnd A x = (1 : ℚ) ⊗ₜ[ℤ] x := by
  rw [toRatEnd_def]; rfl

end BasicMaps

/-! ### The isogeny category `AV⁰_K`, zero object, and finite biproducts -/

/-- Category structure on `IsogenyCategory K` with hom-spaces `RatHom X.of Y.of`, identity
`toRatHom (𝟙 X.of)`, and `ℚ`-bilinear composition `RatHom.comp`. -/
instance instCategoryIsogenyCategory : Category (IsogenyCategory K) where
  Hom X Y := RatHom X.of Y.of
  id X := toRatHom (𝟙 X.of)
  comp φ ψ := RatHom.comp φ ψ
  id_comp φ := RatHom.id_comp φ
  comp_id φ := RatHom.comp_id φ
  assoc φ ψ θ := RatHom.comp_assoc φ ψ θ

/-- Preadditive category structure on `IsogenyCategory K` inherited from the tensor-product
additive group structure on `RatHom`. -/
instance instPreadditiveIsogenyCategory : Preadditive (IsogenyCategory K) :=
  let _ : ∀ X Y : IsogenyCategory K, AddCommGroup (X ⟶ Y) :=
    fun X Y ↦ inferInstanceAs (AddCommGroup (RatHom X.of Y.of))
  { homGroup := fun _ _ ↦ inferInstance
    add_comp := fun _ _ _ f f' g ↦ by
      change RatHom.comp (f + f') g = RatHom.comp f g + RatHom.comp f' g
      rw [map_add, LinearMap.add_apply]
    comp_add := fun _ _ _ f g g' ↦ by
      change RatHom.comp f (g + g') = RatHom.comp f g + RatHom.comp f g'
      rw [map_add] }

/-- `ℚ`-linear category structure on `IsogenyCategory K`. -/
instance instLinearRatIsogenyCategory : Linear ℚ (IsogenyCategory K) :=
  let _ : ∀ X Y : IsogenyCategory K, Module ℚ (X ⟶ Y) :=
    fun X Y ↦ inferInstanceAs (Module ℚ (RatHom X.of Y.of))
  { homModule := fun _ _ ↦ inferInstance
    smul_comp := fun _ _ _ r f g ↦ by
      change RatHom.comp (r • f) g = r • RatHom.comp f g
      rw [map_smul, LinearMap.smul_apply]
    comp_smul := fun _ _ _ f r g ↦ by
      change RatHom.comp f (r • g) = r • RatHom.comp f g
      rw [map_smul] }

section CategoryAPI

/-- Identity morphism in `IsogenyCategory K` is `toRatHom (𝟙 X.of)`. -/
theorem IsogenyCategory.id_def (X : IsogenyCategory K) :
    (𝟙 X : X ⟶ X) = toRatHom (𝟙 X.of) := rfl

/-- Composition in `IsogenyCategory K` is `RatHom.comp`. -/
theorem IsogenyCategory.comp_def {X Y Z : IsogenyCategory K} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ : X ⟶ Z) = RatHom.comp φ ψ := rfl

variable (K) in
/-- The canonical localization functor `Q_K : AbelianVariety K ⥤ IsogenyCategory K` sending `A` to
`⟨A⟩` and `f : A ⟶ B` to `toRatHom f = 1 ⊗ₜ f`. -/
@[expose]
def toIsogenyCategory : AbelianVariety K ⥤ IsogenyCategory K where
  obj A := ⟨A⟩
  map f := toRatHom f
  map_id _ := rfl
  map_comp f g := (RatHom.comp_toRatHom f g).symm

@[simp, grind =]
theorem toIsogenyCategory_obj_of (A : AbelianVariety K) :
    ((toIsogenyCategory K).obj A).of = A := rfl

@[simp, grind =]
theorem toIsogenyCategory_map {A B : AbelianVariety K} (f : A ⟶ B) :
    (toIsogenyCategory K).map f = toRatHom f := rfl

/-- Every object of `IsogenyCategory K` is definitionally in the image of `toIsogenyCategory K`. -/
theorem toIsogenyCategory_essSurj : (toIsogenyCategory K).EssSurj where
  mem_essImage X := ⟨X.of, ⟨Iso.refl X⟩⟩

private def endLinearEquivHomAdd (A : AbelianVariety K) :
    AbelianVariety.End A ≃ₗ[ℤ] Additive (A ⟶ A) :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun e ↦ Additive.ofMul e.toHom
      invFun := fun f ↦ End.ofHom (Additive.toMul f)
      left_inv := fun e ↦ by simp
      right_inv := fun f ↦ by simp
      map_add' := fun a b ↦ by simp [ofMul_mul] }

/-- The underlying `ℚ`-linear equivalence `RatEnd A ≃ₗ[ℚ] RatHom A A`. -/
def ratEndLinearEquivRatHom (A : AbelianVariety K) :
    RatEnd A ≃ₗ[ℚ] RatHom A A :=
  AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) (endLinearEquivHomAdd A)

@[simp, grind =]
theorem ratEndLinearEquivRatHom_tmul (A : AbelianVariety K) (q : ℚ) (e : AbelianVariety.End A) :
    ratEndLinearEquivRatHom A (q ⊗ₜ[ℤ] e) = q ⊗ₜ[ℤ] Additive.ofMul e.toHom := by
  rw [ratEndLinearEquivRatHom]; rfl

@[simp, grind =]
theorem ratEndLinearEquivRatHom_symm_tmul (A : AbelianVariety K) (q : ℚ) (f : A ⟶ A) :
    (ratEndLinearEquivRatHom A).symm (q ⊗ₜ[ℤ] Additive.ofMul f) = q ⊗ₜ[ℤ] End.ofHom f := by
  rw [ratEndLinearEquivRatHom]; rfl

private lemma ratEndLinearEquivRatHom_mul (A : AbelianVariety K) (x y : RatEnd A) :
    ratEndLinearEquivRatHom A (x * y) =
      RatHom.comp (ratEndLinearEquivRatHom A y) (ratEndLinearEquivRatHom A x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro q a
    refine TensorProduct.inductionOn y ?_ ?_
    · intro r b
      simp [ratEndLinearEquivRatHom, endLinearEquivHomAdd, RatHom.comp_tmul, mul_comm q r]
    · intro u v hu hv
      have hm : (q ⊗ₜ[ℤ] a) * (u + v) = (q ⊗ₜ[ℤ] a) * u + (q ⊗ₜ[ℤ] a) * v :=
        mul_add (q ⊗ₜ[ℤ] a) u v
      rw [hm, map_add, map_add, map_add, LinearMap.add_apply, hu, hv]
  · intro u v hu hv
    have hm : (u + v) * y = u * y + v * y :=
      add_mul u v y
    rw [hm, map_add, map_add, map_add, hu, hv]

/-- Canonical `ℚ`-algebra isomorphism identifying `RatEnd A = ℚ ⊗[ℤ] End A` with the categorical
endomorphism `ℚ`-algebra `CategoryTheory.End ((toIsogenyCategory K).obj A)` (where multiplication
in both algebras is composition in function/ring order). -/
def ratEndAlgEquivEnd (A : AbelianVariety K) :
    RatEnd A ≃ₐ[ℚ] CategoryTheory.End ((toIsogenyCategory K).obj A) :=
  AlgEquiv.ofLinearEquiv
    ((ratEndLinearEquivRatHom A).trans
      { toFun := fun φ ↦ CategoryTheory.End.of φ
        invFun := fun ψ ↦ ψ.asHom
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ CategoryTheory.End.ext rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })
    (fun x y ↦ CategoryTheory.End.ext (ratEndLinearEquivRatHom_mul A x y))

@[simp, grind =]
theorem ratEndAlgEquivEnd_apply_asHom (A : AbelianVariety K) (x : RatEnd A) :
    (ratEndAlgEquivEnd A x).asHom = ratEndLinearEquivRatHom A x := by
  rw [ratEndAlgEquivEnd]; rfl

@[simp, grind =]
theorem ratEndAlgEquivEnd_symm_apply (A : AbelianVariety K)
    (ψ : CategoryTheory.End ((toIsogenyCategory K).obj A)) :
    (ratEndAlgEquivEnd A).symm ψ = (ratEndLinearEquivRatHom A).symm ψ.asHom := by
  rw [ratEndAlgEquivEnd]; rfl

private lemma ratHom_eq_zero_of_subsingleton {A B : AbelianVariety K} [Subsingleton (A ⟶ B)]
    (φ : RatHom A B) : φ = 0 :=
  TensorProduct.inductionOn φ
    (fun _ f ↦ by
      have hf : f = (0 : Additive (A ⟶ B)) := Additive.toMul.injective (Subsingleton.elim _ _)
      rw [hf, tmul_zero])
    (fun _ _ hx hy ↦ by rw [hx, hy, add_zero])

/-- The image `(toIsogenyCategory K).obj (trivial K)` of the trivial abelian variety `Spec K` is a
zero object of `IsogenyCategory K`. -/
theorem isZero_trivial_isogenyCategory :
    IsZero ((toIsogenyCategory K).obj (trivial K)) where
  unique_to Y :=
    ⟨{ default := 0
       uniq := fun φ ↦ ratHom_eq_zero_of_subsingleton (A := trivial K) (B := Y.of) φ }⟩
  unique_from X :=
    ⟨{ default := 0
       uniq := fun φ ↦ ratHom_eq_zero_of_subsingleton (A := X.of) (B := trivial K) φ }⟩

/-- `IsogenyCategory K` has a zero object, witnessed by `(toIsogenyCategory K).obj (trivial K)`. -/
instance instHasZeroObjectIsogenyCategory : HasZeroObject (IsogenyCategory K) :=
  ⟨(toIsogenyCategory K).obj (trivial K), isZero_trivial_isogenyCategory⟩

/-- The binary bicone in `IsogenyCategory K` exhibiting `(toIsogenyCategory K).obj (prod A B)` as a
biproduct of `(toIsogenyCategory K).obj A` and `(toIsogenyCategory K).obj B`. -/
@[expose]
def prodBinaryBicone (A B : AbelianVariety K) :
    BinaryBicone ((toIsogenyCategory K).obj A) ((toIsogenyCategory K).obj B) where
  pt := (toIsogenyCategory K).obj (AbelianVariety.prod A B)
  fst := (toIsogenyCategory K).map (AbelianVariety.prod.fst A B)
  snd := (toIsogenyCategory K).map (AbelianVariety.prod.snd A B)
  inl := (toIsogenyCategory K).map (AbelianVariety.prod.inl A B)
  inr := (toIsogenyCategory K).map (AbelianVariety.prod.inr A B)
  inl_fst := by
    rw [← CategoryTheory.Functor.map_comp, AbelianVariety.prod.inl_fst,
      CategoryTheory.Functor.map_id]
  inl_snd := by
    rw [← CategoryTheory.Functor.map_comp, AbelianVariety.prod.inl_snd, toIsogenyCategory_map,
      toRatHom_one]
    rfl
  inr_fst := by
    rw [← CategoryTheory.Functor.map_comp, AbelianVariety.prod.inr_fst, toIsogenyCategory_map,
      toRatHom_one]
    rfl
  inr_snd := by
    rw [← CategoryTheory.Functor.map_comp, AbelianVariety.prod.inr_snd,
      CategoryTheory.Functor.map_id]

@[simp] theorem prodBinaryBicone_pt (A B : AbelianVariety K) :
    (prodBinaryBicone A B).pt = (toIsogenyCategory K).obj (AbelianVariety.prod A B) := rfl

@[simp] theorem prodBinaryBicone_fst (A B : AbelianVariety K) :
    (prodBinaryBicone A B).fst = (toIsogenyCategory K).map (AbelianVariety.prod.fst A B) := rfl

@[simp] theorem prodBinaryBicone_snd (A B : AbelianVariety K) :
    (prodBinaryBicone A B).snd = (toIsogenyCategory K).map (AbelianVariety.prod.snd A B) := rfl

@[simp] theorem prodBinaryBicone_inl (A B : AbelianVariety K) :
    (prodBinaryBicone A B).inl = (toIsogenyCategory K).map (AbelianVariety.prod.inl A B) := rfl

@[simp] theorem prodBinaryBicone_inr (A B : AbelianVariety K) :
    (prodBinaryBicone A B).inr = (toIsogenyCategory K).map (AbelianVariety.prod.inr A B) := rfl

/-- The binary product `prod A B` of abelian varieties maps under `toIsogenyCategory K` to a
categorical binary biproduct in `IsogenyCategory K`. -/
def prodBinaryBiconeIsBilimit (A B : AbelianVariety K) :
    (prodBinaryBicone A B).IsBilimit :=
  isBinaryBilimitOfTotal (prodBinaryBicone A B) <| by
    have htot :
        AbelianVariety.prod.fst A B ≫ AbelianVariety.prod.inl A B *
          AbelianVariety.prod.snd A B ≫ AbelianVariety.prod.inr A B =
          𝟙 (AbelianVariety.prod A B) := by
      apply AbelianVariety.prod.hom_ext <;> simp
    change RatHom.comp (toRatHom (AbelianVariety.prod.fst A B))
        (toRatHom (AbelianVariety.prod.inl A B)) +
      RatHom.comp (toRatHom (AbelianVariety.prod.snd A B))
        (toRatHom (AbelianVariety.prod.inr A B)) =
      toRatHom (𝟙 (AbelianVariety.prod A B))
    rw [RatHom.comp_toRatHom, RatHom.comp_toRatHom, ← toRatHom_mul, htot]

/-- `IsogenyCategory K` has binary biproducts, constructed from products of abelian varieties. -/
instance instHasBinaryBiproductsIsogenyCategory : HasBinaryBiproducts (IsogenyCategory K) where
  has_binary_biproduct X Y := HasBinaryBiproduct.mk
    { bicone := prodBinaryBicone X.of Y.of
      isBilimit := prodBinaryBiconeIsBilimit X.of Y.of }

/-- `IsogenyCategory K` has all finite biproducts. -/
instance instHasFiniteBiproductsIsogenyCategory : HasFiniteBiproducts (IsogenyCategory K) :=
  TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts

/-- Canonical isomorphism `(toIsogenyCategory K).obj (prod A B) ≅ Q_K(A) ⊞ Q_K(B)` in
`IsogenyCategory K`. -/
def toIsogenyCategoryProdIsoBiprod (A B : AbelianVariety K) :
    (toIsogenyCategory K).obj (AbelianVariety.prod A B) ≅
      (toIsogenyCategory K).obj A ⊞ (toIsogenyCategory K).obj B :=
  biprod.uniqueUpToIso _ _ (prodBinaryBiconeIsBilimit A B)

end CategoryAPI

/-! ### Common denominators, torsion kernel, and invertibility of isogenies -/

section LocalizationAndIsogenies

variable {A B C : AbelianVariety K}

/-- **Common denominator theorem for `RatHom`.** Every rational homomorphism `φ : RatHom A B` can
be written over a positive integer denominator as `φ = (n : ℚ)⁻¹ • toRatHom f` (equivalently
`(n : ℚ) • φ = toRatHom f`) for some `n > 0` and genuine homomorphism `f : A ⟶ B`. -/
theorem exists_nat_pos_smul_eq_toRatHom (φ : RatHom A B) :
    ∃ (n : ℕ) (f : A ⟶ B), 0 < n ∧ φ = (n : ℚ)⁻¹ • toRatHom f := by
  obtain ⟨⟨g, ⟨m, hm⟩⟩, hg⟩ :=
    IsLocalizedModule.surj (Submonoid.pos ℤ)
      (TensorProduct.mk ℤ ℚ (Additive (A ⟶ B)) 1) φ
  lift m to ℕ using le_of_lt (Submonoid.mem_pos.mp hm)
  have hm_pos : 0 < m := Int.natCast_pos.mp (Submonoid.mem_pos.mp hm)
  refine ⟨m, Additive.toMul g, hm_pos, ?_⟩
  have hg' : (m : ℚ) • φ = (1 : ℚ) ⊗ₜ[ℤ] g := by
    rw [Nat.cast_smul_eq_nsmul]
    simpa [natCast_zsmul] using hg
  rw [toRatHom_def, ofMul_toMul, ← hg', inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm_pos.ne')]

/-- Positive integer multiple form of `exists_nat_pos_smul_eq_toRatHom`. -/
theorem exists_nat_pos_smul_ratHom (φ : RatHom A B) :
    ∃ (n : ℕ) (f : A ⟶ B), 0 < n ∧ (n : ℚ) • φ = toRatHom f := by
  obtain ⟨n, f, hn, rfl⟩ := exists_nat_pos_smul_eq_toRatHom φ
  exact ⟨n, f, hn, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne') _⟩

/-- **Torsion kernel characterization of `toRatHom`.** A homomorphism `f : A ⟶ B` vanishes in
`RatHom A B` if and only if `[n]_B ∘ f = 1` for some positive integer `n ≥ 1`. -/
theorem toRatHom_eq_zero_iff (f : A ⟶ B) :
    toRatHom f = 0 ↔ ∃ n : ℕ, 0 < n ∧ f ≫ mulBy B n = 1 := by
  have h0 : (toRatHom f = 0) ↔
      TensorProduct.mk ℤ ℚ (Additive (A ⟶ B)) 1 (Additive.ofMul f) =
        TensorProduct.mk ℤ ℚ (Additive (A ⟶ B)) 1 0 := by
    simp [toRatHom_def]
  rw [h0, IsLocalizedModule.eq_iff_exists (Submonoid.pos ℤ)]
  constructor
  · rintro ⟨⟨m, hm⟩, heq⟩
    lift m to ℕ using le_of_lt (Submonoid.mem_pos.mp hm)
    have hm_pos : 0 < m := Int.natCast_pos.mp (Submonoid.mem_pos.mp hm)
    refine ⟨m, hm_pos, ?_⟩
    have hf : f ^ m = 1 := by
      simpa [Submonoid.smul_def, natCast_zsmul] using congrArg Additive.toMul heq
    rw [mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id, zpow_natCast, hf]
  · rintro ⟨n, hn, hfn⟩
    refine ⟨⟨(n : ℤ), Submonoid.mem_pos.mpr (Int.natCast_pos.mpr hn)⟩, ?_⟩
    apply Additive.toMul.injective
    have hf : f ^ n = 1 := by
      rwa [mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id, zpow_natCast] at hfn
    simpa [Submonoid.smul_def, natCast_zsmul] using hf

/-- Group-power reformulation of `toRatHom_eq_zero_iff`: `toRatHom f = 0` iff `f ^ n = 1` for some
`n > 0`. -/
theorem toRatHom_eq_zero_iff_pow_eq_one (f : A ⟶ B) :
    toRatHom f = 0 ↔ ∃ n : ℕ, 0 < n ∧ f ^ n = 1 := by
  rw [toRatHom_eq_zero_iff]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id, zpow_natCast]

/-- Every isogeny `f : A ⟶ B` of degree `d = degree f ≥ 1` induces an explicit isomorphism
`Q_K(A) ≅ Q_K(B)` in `IsogenyCategory K` with inverse
`(degree f : ℚ)⁻¹ • toRatHom (IsIsogeny.dual hf)`. -/
def IsIsogeny.toIsogenyCategoryIso {f : A ⟶ B} (hf : IsIsogeny f) :
    (toIsogenyCategory K).obj A ≅ (toIsogenyCategory K).obj B where
  hom := (toIsogenyCategory K).map f
  inv := (degree f : ℚ)⁻¹ • toRatHom (IsIsogeny.dual hf)
  hom_inv_id := by
    change RatHom.comp (toRatHom f) ((degree f : ℚ)⁻¹ • toRatHom (IsIsogeny.dual hf)) =
      toRatHom (𝟙 A)
    have hd : (degree f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (IsIsogeny.degree_pos hf).ne'
    rw [map_smul, RatHom.comp_toRatHom, IsIsogeny.comp_dual, toRatHom_mulBy, Int.cast_natCast,
      inv_smul_smul₀ hd]
  inv_hom_id := by
    change RatHom.comp ((degree f : ℚ)⁻¹ • toRatHom (IsIsogeny.dual hf)) (toRatHom f) =
      toRatHom (𝟙 B)
    have hd : (degree f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (IsIsogeny.degree_pos hf).ne'
    rw [map_smul, LinearMap.smul_apply, RatHom.comp_toRatHom, IsIsogeny.dual_comp, toRatHom_mulBy,
      Int.cast_natCast, inv_smul_smul₀ hd]

@[simp, grind =]
theorem IsIsogeny.toIsogenyCategoryIso_hom {f : A ⟶ B} (hf : IsIsogeny f) :
    (IsIsogeny.toIsogenyCategoryIso hf).hom = (toIsogenyCategory K).map f := by
  rw [IsIsogeny.toIsogenyCategoryIso]

@[simp, grind =]
theorem IsIsogeny.toIsogenyCategoryIso_inv {f : A ⟶ B} (hf : IsIsogeny f) :
    (IsIsogeny.toIsogenyCategoryIso hf).inv =
      (degree f : ℚ)⁻¹ • toRatHom (IsIsogeny.dual hf) := by
  rw [IsIsogeny.toIsogenyCategoryIso]

/-- Every isogeny `f : A ⟶ B` maps to a categorical isomorphism under `toIsogenyCategory K`. -/
theorem isIso_map_toIsogenyCategory_of_isIsogeny {f : A ⟶ B} (hf : IsIsogeny f) :
    IsIso ((toIsogenyCategory K).map f) :=
  (IsIsogeny.toIsogenyCategoryIso hf).isIso_hom

/-- Conjugation by an isogeny `f : A ⟶ B` in `IsogenyCategory K` induces a `ℚ`-algebra isomorphism
`RatEnd A ≃ₐ[ℚ] RatEnd B` between the endomorphism `ℚ`-algebras of `A` and `B`. -/
def IsIsogeny.ratEndAlgEquiv {f : A ⟶ B} (hf : IsIsogeny f) :
    RatEnd A ≃ₐ[ℚ] RatEnd B :=
  (ratEndAlgEquivEnd A).trans
    (((IsIsogeny.toIsogenyCategoryIso hf).conjAlgEquiv ℚ).trans (ratEndAlgEquivEnd B).symm)

@[simp]
theorem IsIsogeny.ratEndAlgEquiv_apply {f : A ⟶ B} (hf : IsIsogeny f) (x : RatEnd A) :
    (IsIsogeny.ratEndAlgEquiv hf) x =
      (ratEndAlgEquivEnd B).symm
        ((IsIsogeny.toIsogenyCategoryIso hf).conjAlgEquiv ℚ (ratEndAlgEquivEnd A x)) := by
  rw [IsIsogeny.ratEndAlgEquiv]
  rfl

@[simp]
theorem IsIsogeny.ratEndAlgEquiv_symm_apply {f : A ⟶ B} (hf : IsIsogeny f) (y : RatEnd B) :
    (IsIsogeny.ratEndAlgEquiv hf).symm y =
      (ratEndAlgEquivEnd A).symm
        ((IsIsogeny.toIsogenyCategoryIso hf).symm.conjAlgEquiv ℚ (ratEndAlgEquivEnd B y)) := by
  rw [IsIsogeny.ratEndAlgEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_trans_apply,
    AlgEquiv.symm_symm, Iso.symm_conjAlgEquiv]

private lemma exists_pos_comp_mulBy_eq {u : A ⟶ A} {n : ℕ}
    (hu : toRatHom u = (n : ℚ) • toRatHom (𝟙 A)) :
    ∃ m : ℕ, 0 < m ∧ u ≫ mulBy A m = mulBy A n ≫ mulBy A m := by
  have h0 : toRatHom (u / mulBy A n) = 0 := by
    rw [toRatHom_div, hu, toRatHom_mulBy, Int.cast_natCast, sub_self]
  obtain ⟨m, hm, hkill⟩ := (toRatHom_eq_zero_iff _).mp h0
  exact ⟨m, hm, div_eq_one.mp (by rwa [← Hom.div_comp])⟩

/-- If `Q_K(f)` is an isomorphism in `IsogenyCategory K`, clearing denominators on its inverse and
killing the resulting torsion defects yields a positive integer `N > 0` and a homomorphism
`g : B ⟶ A` such that `f ≫ g = mulBy A N` and `g ≫ f = mulBy B N`. -/
theorem exists_comp_eq_mulBy_of_isIso_map_toIsogenyCategory (f : A ⟶ B)
    [IsIso ((toIsogenyCategory K).map f)] :
    ∃ (N : ℕ) (g : B ⟶ A), 0 < N ∧ f ≫ g = mulBy A N ∧ g ≫ f = mulBy B N := by
  let e := asIso ((toIsogenyCategory K).map f)
  obtain ⟨n, h, hn, hinv⟩ := exists_nat_pos_smul_eq_toRatHom (A := B) (B := A) e.inv
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : toRatHom (f ≫ h) = (n : ℚ) • toRatHom (𝟙 A) := by
    simpa [map_smul, smul_inv_smul₀ hn0] using
      congrArg ((n : ℚ) • ·) (hinv ▸ e.hom_inv_id :
        RatHom.comp (toRatHom f) ((n : ℚ)⁻¹ • toRatHom h) = toRatHom (𝟙 A))
  have h2 : toRatHom (h ≫ f) = (n : ℚ) • toRatHom (𝟙 B) := by
    simpa [map_smul, LinearMap.smul_apply, smul_inv_smul₀ hn0] using
      congrArg ((n : ℚ) • ·) (hinv ▸ e.inv_hom_id :
        RatHom.comp ((n : ℚ)⁻¹ • toRatHom h) (toRatHom f) = toRatHom (𝟙 B))
  obtain ⟨m₁, hm₁, eq₁⟩ := exists_pos_comp_mulBy_eq h1
  obtain ⟨m₂, hm₂, eq₂⟩ := exists_pos_comp_mulBy_eq h2
  let M : ℕ := m₁ * m₂
  refine ⟨M * n, h ≫ mulBy A M, Nat.mul_pos (Nat.mul_pos hm₁ hm₂) hn, ?_, ?_⟩
  · calc
      f ≫ h ≫ mulBy A M = ((f ≫ h) ≫ mulBy A m₁) ≫ mulBy A m₂ := by
        simp [M, ← mulBy_mul, mul_comm (m₁ : ℤ) (m₂ : ℤ), Category.assoc]
      _ = (mulBy A n ≫ mulBy A m₁) ≫ mulBy A m₂ := by rw [eq₁]
      _ = mulBy A ↑(M * n) := by simp [M, ← mulBy_mul, mul_assoc, mul_comm]
  · calc
      (h ≫ mulBy A M) ≫ f = ((h ≫ f) ≫ mulBy B m₂) ≫ mulBy B m₁ := by
        rw [Category.assoc, mulBy_comp]
        simp [M, ← mulBy_mul, Category.assoc]
      _ = (mulBy B n ≫ mulBy B m₂) ≫ mulBy B m₁ := by rw [eq₂]
      _ = mulBy B ↑(M * n) := by simp [M, ← mulBy_mul, mul_comm, mul_left_comm]

/-- Whenever multiplication by every positive integer on `A` and `B` is an isogeny, a homomorphism
`f : A ⟶ B` maps to an isomorphism in `IsogenyCategory K` if and only if `f` is an isogeny. -/
theorem isIso_map_toIsogenyCategory_iff_of_isIsogeny_mulBy (f : A ⟶ B)
    (hA : ∀ n : ℕ, 0 < n → IsIsogeny (mulBy A n))
    (hB : ∀ n : ℕ, 0 < n → IsIsogeny (mulBy B n)) :
    IsIso ((toIsogenyCategory K).map f) ↔ IsIsogeny f := by
  refine ⟨fun hiso ↦ ?_, isIso_map_toIsogenyCategory_of_isIsogeny⟩
  obtain ⟨N, g, hN, hfg, hgf⟩ := exists_comp_eq_mulBy_of_isIso_map_toIsogenyCategory f
  have hfinA : IsFinite (Hom.toSchemeHom f ≫ Hom.toSchemeHom g) := by
    rw [← Hom.toSchemeHom_comp, hfg]
    exact (hA N hN).isFinite
  have hfin_f : IsFinite (Hom.toSchemeHom f) :=
    IsFinite.of_comp (Hom.toSchemeHom f) (Hom.toSchemeHom g)
  have hsurjB : Surjective (Hom.toSchemeHom g ≫ Hom.toSchemeHom f) := by
    rw [← Hom.toSchemeHom_comp, hgf]
    exact (hB N hN).surjective
  have hsurj_f : Surjective (Hom.toSchemeHom f) :=
    Surjective.of_comp (Hom.toSchemeHom g) (Hom.toSchemeHom f)
  exact (isIsogeny_iff f).mpr ⟨hfin_f, hsurj_f⟩

end LocalizationAndIsogenies

/-! ### Characteristic-zero rational tangent realization -/

section CharZero

variable [CharZero K]

/-- In characteristic zero, the Zariski tangent space `A.TangentSpace` at the identity is a
`ℚ`-vector space by restriction of scalars along `algebraMap ℚ K`. -/
scoped instance instModuleRatTangentSpace (A : AbelianVariety K) : Module ℚ A.TangentSpace :=
  Module.compHom A.TangentSpace (algebraMap ℚ K)

private def tangentMapIntLinear (A B : AbelianVariety K) :
    Additive (A ⟶ B) →ₗ[ℤ] (A.TangentSpace →ₗ[K] B.TangentSpace) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun f ↦ tangentSpaceMap (Additive.toMul f)
      map_zero' := by
        change tangentSpaceMap (1 : A ⟶ B) = 0
        exact tangentSpaceMap_one A B
      map_add' := fun f g ↦ by
        change tangentSpaceMap (Additive.toMul f * Additive.toMul g) = _
        exact tangentSpaceMap_mul _ _ }

/-- In characteristic zero, the tangent differential extends to a `ℚ`-linear map
`RatHom A B →ₗ[ℚ] (A.TangentSpace →ₗ[K] B.TangentSpace)` sending `q ⊗ₜ f` to
`(q : K) • tangentSpaceMap f`. -/
def ratTangentMap (A B : AbelianVariety K) :
    RatHom A B →ₗ[ℚ] (A.TangentSpace →ₗ[K] B.TangentSpace) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q ↦
        { toFun := fun f ↦ q • tangentMapIntLinear A B f
          map_add' := fun f₁ f₂ ↦ by simp [smul_add]
          map_smul' := fun n f ↦ by simp [smul_comm q n] }
      map_add' := fun q₁ q₂ ↦ by ext f v; simp [add_smul]
      map_smul' := fun q₁ q₂ ↦ by ext f v; simp [mul_smul] }

@[simp, grind =]
theorem ratTangentMap_tmul (A B : AbelianVariety K) (q : ℚ) (f : A ⟶ B) :
    ratTangentMap A B (q ⊗ₜ[ℤ] Additive.ofMul f) = (q : K) • tangentSpaceMap f := by
  rw [ratTangentMap, Rat.cast_smul_eq_qsmul K]; rfl

@[simp, grind =]
theorem ratTangentMap_toRatHom {A B : AbelianVariety K} (f : A ⟶ B) :
    ratTangentMap A B (toRatHom f) = tangentSpaceMap f := by
  simp [toRatHom_def]

/-- `ratTangentMap` sends `toRatHom (𝟙 A)` to `LinearMap.id`. -/
theorem ratTangentMap_id (A : AbelianVariety K) :
    ratTangentMap A A (toRatHom (𝟙 A)) = LinearMap.id := by
  simp

/-- Functoriality of `ratTangentMap` with respect to `RatHom.comp` (reversing from diagram order to
linear-map composition order). -/
@[simp]
theorem ratTangentMap_comp {A B C : AbelianVariety K} (φ : RatHom A B) (ψ : RatHom B C) :
    ratTangentMap A C (RatHom.comp φ ψ) = (ratTangentMap B C ψ).comp (ratTangentMap A B φ) := by
  refine TensorProduct.inductionOn φ ?_ ?_
  · intro q f
    refine TensorProduct.inductionOn ψ ?_ ?_
    · intro r g
      rw [← ofMul_toMul f, ← ofMul_toMul g, RatHom.comp_tmul, ratTangentMap_tmul,
        ratTangentMap_tmul, ratTangentMap_tmul]
      ext v
      simp [tangentSpaceMap_comp, mul_comm q r, mul_smul]
    · intro x y hx hy
      rw [map_add, map_add, map_add, LinearMap.add_comp, hx, hy]
  · intro x y hx hy
    rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.comp_add, hx, hy]

/-- Uniqueness of the `ℚ`-linear extension `ratTangentMap`: any `ℚ`-linear map out of `RatHom A B`
that agrees with `tangentSpaceMap` on `toRatHom f` equals `ratTangentMap A B`. -/
theorem ratTangentMap_unique {A B : AbelianVariety K}
    (L : RatHom A B →ₗ[ℚ] (A.TangentSpace →ₗ[K] B.TangentSpace))
    (hL : ∀ f : A ⟶ B, L (toRatHom f) = tangentSpaceMap f) :
    L = ratTangentMap A B := by
  apply LinearMap.ext
  intro φ
  refine TensorProduct.inductionOn φ ?_ ?_
  · intro q f
    have hq : (q ⊗ₜ[ℤ] f : RatHom A B) = q • toRatHom (Additive.toMul f) := by
      rw [toRatHom_def, ofMul_toMul, smul_tmul', smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, hL, ratTangentMap_toRatHom]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

variable (K) in
/-- The `ℚ`-linear tangent realization functor `IsogenyCategory K ⥤ ModuleCat K` in characteristic
zero, sending `X` to `X.of.TangentSpace` and `φ` to `ratTangentMap X.of Y.of φ`. -/
def ratTangentFunctor : IsogenyCategory K ⥤ ModuleCat.{u} K where
  obj X := ModuleCat.of K X.of.TangentSpace
  map {X Y} φ := ModuleCat.ofHom (ratTangentMap X.of Y.of φ)
  map_id X := ModuleCat.hom_ext (ratTangentMap_id X.of)
  map_comp {X Y Z} φ ψ := by
    apply ModuleCat.hom_ext
    ext v
    change ratTangentMap X.of Z.of (RatHom.comp φ ψ) v =
      ratTangentMap Y.of Z.of ψ (ratTangentMap X.of Y.of φ v)
    rw [ratTangentMap_comp, LinearMap.comp_apply]

/-- Additivity of `ratTangentFunctor K`. -/
instance instAdditiveRatTangentFunctor : (ratTangentFunctor K).Additive where
  map_add {X Y} φ ψ := ModuleCat.hom_ext (map_add (ratTangentMap X.of Y.of) φ ψ)

/-- `ℚ`-linearity of `ratTangentFunctor K`. -/
instance instLinearRatTangentFunctor : (ratTangentFunctor K).Linear ℚ where
  map_smul {X Y} φ q := by
    apply ModuleCat.hom_ext
    ext (v : X.of.TangentSpace)
    change ratTangentMap X.of Y.of (q • φ) v =
      algebraMap ℚ K q • ratTangentMap X.of Y.of φ v
    rw [map_smul, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

/-- In characteristic zero, the endomorphism tangent ring homomorphism extends to a unital
`ℚ`-algebra homomorphism `RatEnd A →ₐ[ℚ] Module.End K A.TangentSpace`. -/
def RatEnd.tangentAlgHom (A : AbelianVariety K) :
    RatEnd A →ₐ[ℚ] Module.End K A.TangentSpace :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ (Module.End K A.TangentSpace))
    (End.tangentSpaceRingHom A).toIntAlgHom
    (fun q _ ↦ Algebra.commutes q _)

@[simp, grind =]
theorem RatEnd.tangentAlgHom_tmul (A : AbelianVariety K) (q : ℚ) (x : AbelianVariety.End A) :
    RatEnd.tangentAlgHom A (q ⊗ₜ[ℤ] x) = (q : K) • tangentSpaceMap x.toHom := by
  have h :
      RatEnd.tangentAlgHom A (q ⊗ₜ[ℤ] x) =
        Algebra.ofId ℚ (Module.End K A.TangentSpace) q *
          (End.tangentSpaceRingHom A).toIntAlgHom x :=
    rfl
  rw [h, Algebra.ofId_apply, RingHom.toIntAlgHom_coe, End.tangentSpaceRingHom_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Rat.cast_smul_eq_qsmul K]

/-- `RatEnd.tangentAlgHom A` extends `End.tangentSpaceRingHom A` along `toRatEnd A`. -/
theorem RatEnd.tangentAlgHom_toRatEnd (A : AbelianVariety K) (x : AbelianVariety.End A) :
    RatEnd.tangentAlgHom A (toRatEnd A x) = tangentSpaceMap x.toHom := by
  simp

/-- `RatEnd.tangentAlgHom A` agrees with `ratTangentMap A A` along `ratEndLinearEquivRatHom A`. -/
theorem RatEnd.tangentAlgHom_eq_ratTangentMap (A : AbelianVariety K) (x : RatEnd A) :
    RatEnd.tangentAlgHom A x = ratTangentMap A A (ratEndLinearEquivRatHom A x) :=
  TensorProduct.inductionOn x (fun _ _ ↦ by simp)
    (fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, hu, hv])

/-- In characteristic zero, any isomorphism `X ≅ Y` in `IsogenyCategory K` induces a `K`-linear
isomorphism `X.of.TangentSpace ≃ₗ[K] Y.of.TangentSpace`. -/
def isogenyCategoryIsoTangentLinearEquiv {X Y : IsogenyCategory K} (e : X ≅ Y) :
    X.of.TangentSpace ≃ₗ[K] Y.of.TangentSpace :=
  LinearEquiv.ofLinearMap (ratTangentMap X.of Y.of e.hom) (ratTangentMap Y.of X.of e.inv)
    (by
      have h : (ratTangentMap X.of Y.of e.hom).comp (ratTangentMap Y.of X.of e.inv) =
          ratTangentMap Y.of Y.of (e.inv ≫ e.hom) :=
        (ratTangentMap_comp e.inv e.hom).symm
      exact h.trans
        ((congrArg (ratTangentMap Y.of Y.of) e.inv_hom_id).trans (ratTangentMap_id Y.of)))
    (by
      have h : (ratTangentMap Y.of X.of e.inv).comp (ratTangentMap X.of Y.of e.hom) =
          ratTangentMap X.of X.of (e.hom ≫ e.inv) :=
        (ratTangentMap_comp e.hom e.inv).symm
      exact h.trans
        ((congrArg (ratTangentMap X.of X.of) e.hom_inv_id).trans (ratTangentMap_id X.of)))

@[simp]
theorem isogenyCategoryIsoTangentLinearEquiv_apply {X Y : IsogenyCategory K} (e : X ≅ Y)
    (v : X.of.TangentSpace) :
    isogenyCategoryIsoTangentLinearEquiv e v = ratTangentMap X.of Y.of e.hom v := by
  rw [isogenyCategoryIsoTangentLinearEquiv]; rfl

@[simp]
theorem isogenyCategoryIsoTangentLinearEquiv_symm_apply {X Y : IsogenyCategory K} (e : X ≅ Y)
    (w : Y.of.TangentSpace) :
    (isogenyCategoryIsoTangentLinearEquiv e).symm w = ratTangentMap Y.of X.of e.inv w := by
  rw [isogenyCategoryIsoTangentLinearEquiv]; rfl

/-- In characteristic zero, any two abelian varieties isomorphic in `IsogenyCategory K` have
`K`-linearly isomorphic Zariski tangent spaces at the identity. -/
theorem nonempty_tangentSpace_linearEquiv_of_isogenyCategory_iso {A B : AbelianVariety K}
    (e : (toIsogenyCategory K).obj A ≅ (toIsogenyCategory K).obj B) :
    Nonempty (A.TangentSpace ≃ₗ[K] B.TangentSpace) :=
  ⟨isogenyCategoryIsoTangentLinearEquiv e⟩

/-- In characteristic zero, any isomorphism `X ≅ Y` in `IsogenyCategory K` preserves the
topological Krull dimension of the underlying abelian varieties. -/
theorem dim_eq_of_isogenyCategory_iso {X Y : IsogenyCategory K} (e : X ≅ Y) :
    X.of.dim = Y.of.dim := by
  rw [← finrank_tangentSpace_eq_dim, ← finrank_tangentSpace_eq_dim,
    (isogenyCategoryIsoTangentLinearEquiv e).finrank_eq]

/-- In characteristic zero, if `Q_K(f)` is an isomorphism in `IsogenyCategory K`, then `A` and `B`
have equal dimension and `tangentSpaceMap f : A.TangentSpace →ₗ[K] B.TangentSpace` is bijective. -/
theorem bijective_tangentMap_of_isIso_map_toIsogenyCategory {A B : AbelianVariety K}
    (f : A ⟶ B) [IsIso ((toIsogenyCategory K).map f)] :
    A.dim = B.dim ∧ Function.Bijective (tangentSpaceMap f) := by
  let iso := asIso ((toIsogenyCategory K).map f)
  refine ⟨dim_eq_of_isogenyCategory_iso iso, ?_⟩
  let e : A.TangentSpace ≃ₗ[K] B.TangentSpace := isogenyCategoryIsoTangentLinearEquiv iso
  have he : e.toLinearMap = tangentSpaceMap f := by
    change ratTangentMap A B (asIso ((toIsogenyCategory K).map f)).hom = tangentSpaceMap f
    have hhom : ((asIso ((toIsogenyCategory K).map f)).hom : RatHom A B) = toRatHom f := rfl
    rw [hhom, ratTangentMap_toRatHom]
  rw [← he]
  exact e.bijective

end CharZero

/-! ### Elliptic curve torsion-freeness and `[Nontrivial]` witnesses -/

section EllipticCurves

/-- Whenever `End A` is `ℤ`-torsion-free, the canonical ring homomorphism `toRatEnd A` into
`RatEnd A = ℚ ⊗[ℤ] End A` is injective. -/
theorem injective_toRatEnd_of_isTorsionFree (A : AbelianVariety K)
    [Module.IsTorsionFree ℤ (AbelianVariety.End A)] :
    Function.Injective (toRatEnd A) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 :
      TensorProduct.mk ℤ ℚ (AbelianVariety.End A) 1 x =
        TensorProduct.mk ℤ ℚ (AbelianVariety.End A) 1 0 := by
    simpa [toRatEnd_def] using hx
  obtain ⟨⟨m, hm⟩, heq⟩ :=
    (IsLocalizedModule.eq_iff_exists (Submonoid.pos ℤ) _).mp h0
  have hm_ne : m ≠ 0 := (Submonoid.mem_pos.mp hm).ne'
  have hmx : m • x = 0 := by simpa [Submonoid.smul_def] using heq
  exact (smul_eq_zero.mp hmx).resolve_left hm_ne

/-- For any elliptic Weierstrass curve `W` over an arbitrary field `K`, the endomorphism ring
`End W.toAbelianVariety` is `ℤ`-torsion-free: for `n ≠ 0`, `[n]` is a flat surjective isogeny and
hence an epimorphism of schemes. -/
scoped instance isTorsionFree_end_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    Module.IsTorsionFree ℤ (AbelianVariety.End W.toAbelianVariety) := by
  refine .of_smul_eq_zero fun n x hnx ↦ ?_
  by_cases hn : n = 0
  · exact Or.inl hn
  · right
    have hisog : IsIsogeny (mulBy W.toAbelianVariety n) := isIsogeny_mulBy_toAbelianVariety W hn
    have : Flat (Hom.toSchemeHom (mulBy W.toAbelianVariety n)) := IsIsogeny.flat hisog
    have : Surjective (Hom.toSchemeHom (mulBy W.toAbelianVariety n)) := hisog.surjective
    have : Epi (Hom.toSchemeHom (mulBy W.toAbelianVariety n)) :=
      Flat.epi_of_flat_of_surjective _
    apply AbelianVariety.End.ext
    apply Hom.ext
    rw [End.toHom_zero, ← cancel_epi (Hom.toSchemeHom (mulBy W.toAbelianVariety n)),
      ← Hom.toSchemeHom_comp, ← Hom.toSchemeHom_comp, Hom.comp_one, mulBy_comp]
    have hx : x.toHom ≫ mulBy W.toAbelianVariety n = 1 := by
      have h1 : End.toHom (n • x) = End.toHom 0 := congrArg End.toHom hnx
      rw [End.toHom_zsmul, End.toHom_zero] at h1
      rw [mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id, h1]
    rw [hx]

/-- For any elliptic Weierstrass curve `W` over `K`, the canonical ring homomorphism
`End W.toAbelianVariety →+* RatEnd W.toAbelianVariety` is injective. -/
theorem injective_toRatEnd_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    Function.Injective (toRatEnd W.toAbelianVariety) :=
  injective_toRatEnd_of_isTorsionFree W.toAbelianVariety

/-- For any elliptic Weierstrass curve `W` over `K`, the endomorphism `ℚ`-algebra
`RatEnd W.toAbelianVariety` is nontrivial. -/
instance nontrivial_ratEnd_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    Nontrivial (RatEnd W.toAbelianVariety) := by
  have h10 : (1 : AbelianVariety.End W.toAbelianVariety) ≠ 0 := by
    intro h
    have hid : 𝟙 W.toAbelianVariety = mulBy W.toAbelianVariety 0 := by
      have h' := congrArg End.toHom h
      simpa using h'
    have hisog0 : IsIsogeny (mulBy W.toAbelianVariety 0) :=
      hid ▸ isIsogeny_id W.toAbelianVariety
    have hdim0 : W.toAbelianVariety.dim = 0 :=
      (isIsogeny_mulBy_zero_iff W.toAbelianVariety).mp hisog0
    rw [W.dim_toAbelianVariety] at hdim0
    exact one_ne_zero hdim0
  refine ⟨⟨1, 0, fun heq ↦ h10 (injective_toRatEnd_toAbelianVariety W ?_)⟩⟩
  rwa [map_one, map_zero]

/-- Over any ground field `K`, a homomorphism `f : W.toAbelianVariety ⟶ W'.toAbelianVariety`
between elliptic abelian varieties maps to an isomorphism in `IsogenyCategory K` if and only if `f`
is an isogeny. -/
theorem isIso_map_toIsogenyCategory_toAbelianVariety_iff
    {W W' : WeierstrassCurve K} [W.IsElliptic] [W'.IsElliptic]
    (f : W.toAbelianVariety ⟶ W'.toAbelianVariety) :
    IsIso ((toIsogenyCategory K).map f) ↔ IsIsogeny f :=
  isIso_map_toIsogenyCategory_iff_of_isIsogeny_mulBy f
    (fun _ hn ↦ isIsogeny_mulBy_toAbelianVariety W (Int.natCast_ne_zero.mpr hn.ne'))
    (fun _ hn ↦ isIsogeny_mulBy_toAbelianVariety W' (Int.natCast_ne_zero.mpr hn.ne'))

variable (K) in
/-- On the zero-dimensional trivial abelian variety `trivial K`, the endomorphism `ℚ`-algebra
`RatEnd (trivial K)` is subsingleton (the zero ring), contrasting with
`nontrivial_ratEnd_toAbelianVariety`. -/
instance subsingleton_ratEnd_trivial : Subsingleton (RatEnd (trivial K)) :=
  ⟨fun x y ↦ by
    have hzero : ∀ z : RatEnd (trivial K), z = 0 := fun z ↦
      TensorProduct.inductionOn z
        (fun q e ↦ by rw [Subsingleton.elim e 0, tmul_zero])
        (fun a b ha hb ↦ by rw [ha, hb, add_zero])
    rw [hzero x, hzero y]⟩

/-- Domain-authentic non-vacuity and non-tautology witness over `ℚ`: on the `1`-dimensional
elliptic abelian variety `E` of $Y^2 = X^3 - X$ over `ℚ`, `RatEnd E` is nontrivial, `[2]_E` is not
an isomorphism in `AbelianVariety ℚ` yet `(toIsogenyCategory ℚ).map (mulBy E 2)` is an isomorphism
in `IsogenyCategory ℚ`, whereas `(toIsogenyCategory ℚ).map (mulBy E 0)` is not an isomorphism in
`IsogenyCategory ℚ`. -/
theorem exists_elliptic_rat_isIso_and_not_isIso :
    ∃ (E : AbelianVariety ℚ), E.dim = 1 ∧ Nontrivial (RatEnd E) ∧
      ¬ IsIso (mulBy E 2) ∧ IsIso ((toIsogenyCategory ℚ).map (mulBy E 2)) ∧
      ¬ IsIso ((toIsogenyCategory ℚ).map (mulBy E 0)) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hW : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  let E : AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
  have hdim : E.dim = 1 := @WeierstrassCurve.dim_toAbelianVariety ℚ _ W hW
  have hnt : Nontrivial (RatEnd E) := @nontrivial_ratEnd_toAbelianVariety ℚ _ W hW
  have hisog2 : IsIsogeny (mulBy E 2) :=
    @isIsogeny_mulBy_toAbelianVariety ℚ _ W hW 2 (by decide)
  have hdeg2 : degree (mulBy E 2) = 4 := by
    have h := @degree_mulBy_toAbelianVariety ℚ _ W hW 2 (by decide)
    change degree (mulBy E 2) = (2 : ℤ).natAbs ^ 2 at h
    exact h
  have hnotIso2 : ¬ IsIso (mulBy E 2) := by
    rw [IsIsogeny.isIso_iff_degree_eq_one hisog2, hdeg2]
    decide
  have hisoCat2 : IsIso ((toIsogenyCategory ℚ).map (mulBy E 2)) :=
    isIso_map_toIsogenyCategory_of_isIsogeny hisog2
  have hnotIsoCat0 : ¬ IsIso ((toIsogenyCategory ℚ).map (mulBy E 0)) := by
    rw [@isIso_map_toIsogenyCategory_toAbelianVariety_iff ℚ _ W W hW hW (mulBy E 0),
      isIsogeny_mulBy_zero_iff, hdim]
    exact one_ne_zero
  exact ⟨E, hdim, hnt, hnotIso2, hisoCat2, hnotIsoCat0⟩

end EllipticCurves

end

end PaperLib.AlgebraicGeometry.AbelianVariety
