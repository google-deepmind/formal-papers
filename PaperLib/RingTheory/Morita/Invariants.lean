module

public import PaperLib.CategoryTheory.Preadditive.CatCenter
public import PaperLib.RingTheory.SimpleRing.Corner
public import PaperLib.RingTheory.SimpleRing.Primitive
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.Algebra.Category.ModuleCat.Indecomposable

import PaperLib.RingTheory.Artinian.QuasiFrobenius
import Mathlib.RingTheory.Morita.Matrix
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.CategoryTheory.Functor.RingEquivEnd
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Categorical Centers, Commutative Rigidity, and Ring-Theoretic Morita Invariants

For any `R`-linear preadditive category `C` over a commutative semiring `R`, the categorical center
`CategoryTheory.CatCenter C` (`End (𝟭 C)`) inherits a canonical commutative `R`-algebra structure
from Mathlib (`CategoryTheory.Linear.Basic` + `CategoryTheory.Linear.FunctorCategory`), preserved
by `R`-linear equivalences of categories (`CategoryTheory.Equivalence.catCenterAlgEquiv`). When `A`
is a `v`-small `R`-algebra, central scalar multiplication and evaluation at `1` on `Shrink.{v} A`
identify `Subalgebra.center R A` with `CatCenter (ModuleCat.{v} A)` as `R`-algebras
(`ModuleCat.subalgebraCenterAlgEquiv`), yielding canonical center isomorphisms
(`MoritaEquivalence.subalgebraCenterAlgEquiv`) and commutative Morita rigidity
(`MoritaEquivalence.commAlgEquiv`, `isMoritaEquivalent_iff_nonempty_algEquiv_of_commRing`).

Equivalences `E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` preserve and reflect simple, semisimple,
Noetherian, Artinian, indecomposable, local-endomorphism, and (in a joint universe) faithful
modules. Consequently, `R`-Morita equivalence preserves and reflects semisimplicity, left
Noetherianity, left Artinianity, and left primitivity, and maps `(⊥ : TwoSidedIdeal A).jacobson`
onto `(⊥ : TwoSidedIdeal B).jacobson` under `MoritaEquivalence.twoSidedIdealOrderIso`. Separating
`[Nontrivial]` witnesses on `ℤ` vs. `Matrix (Fin 2) (Fin 2) ℤ` and `upperTriangularTwoRat` vs. `ℚ`
demonstrate the sharpness of these invariants.

## Main declarations

* `CategoryTheory.CatCenter.algebraMap_app`, `CategoryTheory.CatCenter.app_smul`,
  `CategoryTheory.Equivalence.catCenterAlgEquiv`.
* `ModuleCat.subringCenterRingEquiv`, `ModuleCat.subalgebraCenterAlgEquiv`,
  `CategoryTheory.Equivalence.subringCenterRingEquiv`,
  `MoritaEquivalence.subalgebraCenterAlgEquiv`, `MoritaEquivalence.subringCenterRingEquiv`.
* `MoritaEquivalence.commAlgEquiv`, `isMoritaEquivalent_iff_nonempty_algEquiv_of_commRing`,
  `CategoryTheory.Equivalence.commRingEquiv`,
  `ModuleCat.nonempty_equivalence_iff_nonempty_ringEquiv`.
* `CategoryTheory.Equivalence.isSimpleModule_functor_obj_iff`,
  `CategoryTheory.Equivalence.isSemisimpleModule_functor_obj_iff`,
  `CategoryTheory.Equivalence.isNoetherian_functor_obj_iff`,
  `CategoryTheory.Equivalence.isArtinian_functor_obj_iff`,
  `CategoryTheory.Equivalence.isIndecomposableModule_functor_obj_iff`,
  `CategoryTheory.Equivalence.moduleEndRingEquiv`,
  `CategoryTheory.Equivalence.isLocalRing_moduleEnd_functor_obj_iff`,
  `CategoryTheory.Equivalence.faithfulSMul_functor_obj_iff`.
* `MoritaEquivalence.isSemisimpleRing_iff`, `IsMoritaEquivalent.isSemisimpleRing_iff`,
  `MoritaEquivalence.isNoetherianRing_iff`, `IsMoritaEquivalent.isNoetherianRing_iff`,
  `MoritaEquivalence.isArtinianRing_iff`, `IsMoritaEquivalent.isArtinianRing_iff`,
  `MoritaEquivalence.isLeftPrimitiveRing_iff`, `IsMoritaEquivalent.isLeftPrimitiveRing_iff`,
  `MoritaEquivalence.twoSidedIdealOrderIso_jacobson_bot`, `MoritaEquivalence.jacobson_eq_bot_iff`,
  `IsMoritaEquivalent.jacobson_eq_bot_iff`.
* `Matrix.morita_invariant_witness_int_fin_two`, `upperTriangularTwoRat`,
  `centerUpperTriangularTwoRatAlgEquiv`, `jacobson_upperTriangularTwoRat_ne_bot`,
  `not_isSemisimpleRing_upperTriangularTwoRat`, `not_isMoritaEquivalent_upperTriangularTwoRat_rat`,
  `morita_separation_witness_upperTriangularTwoRat`.
-/

public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe w v v' v'' u u₀ u₁ u₂ u₃

/-! ### 1. Categorical `R`-algebra center and `R`-linear equivalence invariance -/

namespace CategoryTheory.CatCenter

section LinearAlgebra

variable {R : Type w} [CommSemiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- The `X`-component of `algebraMap R (CatCenter C) r` is `r • 𝟙 X`. -/
@[simp, grind =] theorem algebraMap_app (r : R) (X : C) :
    (algebraMap R (CatCenter C) r).app X = r • 𝟙 X := (rfl)

/-- The `X`-component of `r • z` in `CatCenter C` is `r • z.app X`. -/
@[simp, grind =] theorem app_smul (r : R) (z : CatCenter C) (X : C) :
    (r • z).app X = r • z.app X := (rfl)

end LinearAlgebra

end CategoryTheory.CatCenter

namespace CategoryTheory.Equivalence

section CatCenterAlgEquiv

variable {R : Type w} [CommSemiring R]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear R C]
  {D : Type u₂} [Category.{v'} D] [Preadditive D] [Linear R D]
  {G : Type u₃} [Category.{v''} G] [Preadditive G] [Linear R G]

/-- The forward functor of `Equivalence.refl` on an `R`-linear category is `R`-linear. -/
instance instLinearReflFunctor : (Equivalence.refl (C := C)).functor.Linear R :=
  Functor.instLinearId

/-- An equivalence `E : C ≌ D` between `R`-linear preadditive categories with additive `R`-linear
forward functor induces a canonical `R`-algebra isomorphism `CatCenter C ≃ₐ[R] CatCenter D`. -/
def catCenterAlgEquiv (E : C ≌ D) [E.functor.Additive] [E.functor.Linear R] :
    CatCenter C ≃ₐ[R] CatCenter D where
  __ := E.catCenterRingEquiv
  map_smul' _ _ := CatCenter.ext_of_essSurj E.functor fun _ ↦ by simp

/-- Definitional equation for `Equivalence.catCenterAlgEquiv`. -/
theorem catCenterAlgEquiv_def (E : C ≌ D) [E.functor.Additive] [E.functor.Linear R]
    (z : CatCenter C) : E.catCenterAlgEquiv (R := R) z = E.catCenterRingEquiv z := (rfl)

/-- The underlying ring equivalence of `E.catCenterAlgEquiv` is `E.catCenterRingEquiv`. -/
@[simp, grind =] theorem catCenterAlgEquiv_toRingEquiv (E : C ≌ D) [E.functor.Additive]
    [E.functor.Linear R] :
    (E.catCenterAlgEquiv (R := R) : CatCenter C ≃+* CatCenter D) = E.catCenterRingEquiv := (rfl)

/-- Component formula for `E.catCenterAlgEquiv z` at `Y : D`. -/
@[simp, grind =] theorem catCenterAlgEquiv_apply_app (E : C ≌ D) [E.functor.Additive]
    [E.functor.Linear R] (z : CatCenter C) (Y : D) :
    (E.catCenterAlgEquiv (R := R) z).app Y =
      E.counitIso.inv.app Y ≫ E.functor.map (z.app (E.inverse.obj Y)) ≫ E.counitIso.hom.app Y :=
  E.catCenterRingEquiv_apply_app z Y

/-- Component formula for `(E.catCenterAlgEquiv).symm w` at `X : C`. -/
@[simp, grind =] theorem catCenterAlgEquiv_symm_apply_app (E : C ≌ D) [E.functor.Additive]
    [E.functor.Linear R] (w : CatCenter D) (X : C) :
    ((E.catCenterAlgEquiv (R := R)).symm w).app X =
      E.unitIso.hom.app X ≫ E.inverse.map (w.app (E.functor.obj X)) ≫ E.unitIso.inv.app X :=
  E.catCenterRingEquiv_symm_apply_app w X

/-- Component of `E.catCenterAlgEquiv z` at `E.functor.obj X` equals `E.functor.map (z.app X)`. -/
@[simp high, grind =] theorem catCenterAlgEquiv_apply_app_functor (E : C ≌ D) [E.functor.Additive]
    [E.functor.Linear R] (z : CatCenter C) (X : C) :
    (E.catCenterAlgEquiv (R := R) z).app (E.functor.obj X) = E.functor.map (z.app X) :=
  E.catCenterRingEquiv_apply_app_functor z X

/-- Component of `(E.catCenterAlgEquiv).symm w` at `E.inverse.obj Y` equals
`E.inverse.map (w.app Y)`. -/
@[simp high, grind =] theorem catCenterAlgEquiv_symm_apply_app_inverse (E : C ≌ D)
    [E.functor.Additive] [E.functor.Linear R] (w : CatCenter D) (Y : D) :
    ((E.catCenterAlgEquiv (R := R)).symm w).app (E.inverse.obj Y) = E.inverse.map (w.app Y) :=
  E.catCenterRingEquiv_symm_apply_app_inverse w Y

/-- The center `R`-algebra equivalence induced by `Equivalence.refl` is `AlgEquiv.refl`. -/
@[simp, grind =] theorem catCenterAlgEquiv_refl :
    (Equivalence.refl (C := C)).catCenterAlgEquiv (R := R) = AlgEquiv.refl := by
  ext z : 1; exact DFunLike.congr_fun catCenterRingEquiv_refl z

/-- Reversing an `R`-linear equivalence `E` inverts `E.catCenterAlgEquiv`. -/
theorem catCenterAlgEquiv_symm (E : C ≌ D) [E.functor.Additive] [E.functor.Linear R] :
    have : E.symm.functor.Linear R := E.inverseLinear R
    E.symm.catCenterAlgEquiv (R := R) = (E.catCenterAlgEquiv (R := R)).symm := by
  have : E.symm.functor.Linear R := E.inverseLinear R
  ext w : 1; exact DFunLike.congr_fun E.catCenterRingEquiv_symm w

/-- Composing `R`-linear equivalences `E` and `F` composes their center `R`-algebra equivalences. -/
theorem catCenterAlgEquiv_trans (E : C ≌ D) (F : D ≌ G)
    [E.functor.Additive] [Functor.Linear R E.functor] [F.functor.Additive]
    [Functor.Linear R F.functor] :
    have : (E.trans F).functor.Linear R := E.functor.instLinearComp F.functor
    (E.trans F).catCenterAlgEquiv (R := R) =
      (E.catCenterAlgEquiv (R := R)).trans (F.catCenterAlgEquiv (R := R)) := by
  have : (E.trans F).functor.Linear R := E.functor.instLinearComp F.functor
  ext z : 1; exact DFunLike.congr_fun (E.catCenterRingEquiv_trans F) z

end CatCenterAlgEquiv

end CategoryTheory.Equivalence

/-! ### 2. Universe-polymorphic center of `ModuleCat.{v} A` and commutative Morita rigidity -/

private def commSubringCenterRingEquiv {A : Type u} [CommRing A] : Subring.center A ≃+* A :=
  (RingEquiv.subringCongr (Subring.center_eq_top A)).trans Subring.topEquiv

namespace ModuleCat

section UniversePolymorphicCenter

/-- **Universe-polymorphic ring center of `ModuleCat.{v} A`**: for any `v`-small unital ring `A`,
central scalar multiplication `c ↦ (m ↦ c • m)_M` and evaluation at `equivShrink A 1` on
`Shrink.{v} A` establish `Subring.center A ≃+* CatCenter (ModuleCat.{v} A)`. -/
noncomputable def subringCenterRingEquiv (A : Type u) [Ring A] [Small.{v} A] :
    Subring.center A ≃+* CatCenter (ModuleCat.{v} A) where
  toFun c := .of
    { app := fun M ↦ ModuleCat.ofHom
        { toFun := fun m ↦ c.val • m
          map_add' := fun m₁ m₂ ↦ smul_add c.val m₁ m₂
          map_smul' := fun a m ↦ by
            dsimp; rw [smul_smul, smul_smul, Subring.mem_center_iff.mp c.property a] }
      naturality := fun _ _ f ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦
        (f.hom.map_smul c.val m).symm }
  invFun z :=
    ⟨(equivShrink.{v} A).symm
        ((z.app (ModuleCat.of A (Shrink.{v} A))).hom (equivShrink.{v} A 1)), by
      rw [Subring.mem_center_iff]; intro a
      let α := Shrink.linearEquiv.{v} A A
      let ρ : ModuleCat.of A (Shrink.{v} A) ⟶ ModuleCat.of A (Shrink.{v} A) :=
        ModuleCat.ofHom
          (α.symm.toLinearMap.comp ((LinearMap.toSpanSingleton A A a).comp α.toLinearMap))
      have hnat := congrArg α
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (z.naturality ρ)) (α.symm 1))
      have h1 : α ((z.app (ModuleCat.of A (Shrink.{v} A))).hom (α.symm a)) =
          a * α ((z.app (ModuleCat.of A (Shrink.{v} A))).hom (α.symm 1)) := by
        have ha : α.symm a = a • α.symm 1 := by simp [← map_smul]
        rw [ha, map_smul, map_smul, smul_eq_mul]
      change a * α ((z.app (ModuleCat.of A (Shrink.{v} A))).hom (α.symm 1)) =
        α ((z.app (ModuleCat.of A (Shrink.{v} A))).hom (α.symm 1)) * a
      simpa [ρ, LinearMap.toSpanSingleton_apply, smul_eq_mul, h1] using hnat⟩
  left_inv c := Subtype.ext <| by
    let α := Shrink.linearEquiv.{v} A A
    change α (c.val • α.symm 1) = c.val
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  right_inv z := CatCenter.ext _ _ fun M ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ by
    let α := Shrink.linearEquiv.{v} A A
    change α ((z.app (ModuleCat.of A (Shrink.{v} A))).hom (α.symm 1)) • m = (z.app M).hom m
    let μ : ModuleCat.of A (Shrink.{v} A) ⟶ M :=
      ModuleCat.ofHom ((LinearMap.toSpanSingleton A M m).comp α.toLinearMap)
    have hnat := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (z.naturality μ)) (α.symm 1)
    simpa [μ, LinearMap.toSpanSingleton_apply] using hnat.symm
  map_mul' c₁ c₂ := CatCenter.ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦
    mul_smul c₁.val c₂.val m
  map_add' c₁ c₂ := CatCenter.ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦
    add_smul c₁.val c₂.val m

/-- Evaluation of `ModuleCat.subringCenterRingEquiv A c` on `m : M` is central multiplication
`c.1 • m`. -/
@[simp, grind =] theorem subringCenterRingEquiv_apply_app_hom_apply {A : Type u} [Ring A]
    [Small.{v} A] (c : Subring.center A) (M : ModuleCat.{v} A) (m : M) :
    ((subringCenterRingEquiv.{v} A c).app M).hom m = c.val • m := (rfl)

/-- Coercion of `(ModuleCat.subringCenterRingEquiv A).symm z` evaluates `z` at
`equivShrink A 1`. -/
@[simp, grind =] theorem subringCenterRingEquiv_symm_apply_coe {A : Type u} [Ring A] [Small.{v} A]
    (z : CatCenter (ModuleCat.{v} A)) :
    ((subringCenterRingEquiv.{v} A).symm z : A) =
      (equivShrink.{v} A).symm
        ((z.app (ModuleCat.of A (Shrink.{v} A))).hom (equivShrink.{v} A 1)) := (rfl)

/-- Compatibility in the native universe `v = u`: `(ModuleCat.subringCenterRingEquiv A).symm`
agrees with `ModuleCat.catCenterRingEquiv A`. -/
@[simp, grind =]
theorem subringCenterRingEquiv_symm_eq_catCenterRingEquiv (A : Type u) [Ring A] :
    (subringCenterRingEquiv.{u} A).symm = catCenterRingEquiv A := by
  ext z : 1; apply (subringCenterRingEquiv.{u} A).injective; rw [RingEquiv.apply_symm_apply]
  ext M m; change (z.app M).hom m = ((catCenterRingEquiv A z : A) • m)
  rw [← catCenterRingEquiv_symm_apply_app_hom_apply, RingEquiv.symm_apply_apply]

/-- **Universe-polymorphic `R`-algebra center of `ModuleCat.{v} A`**: for any `v`-small unital
`R`-algebra `A` over a commutative semiring `R`, central scalar multiplication and evaluation at
`equivShrink A 1` establish `Subalgebra.center R A ≃ₐ[R] CatCenter (ModuleCat.{v} A)`. -/
noncomputable def subalgebraCenterAlgEquiv (R : Type u₀) [CommSemiring R] (A : Type u) [Ring A]
    [Algebra R A] [Small.{v} A] :
    Subalgebra.center R A ≃ₐ[R] CatCenter (ModuleCat.{v} A) :=
  AlgEquiv.ofCommutes (e := subringCenterRingEquiv.{v} A) fun r ↦
    CatCenter.ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ algebraMap_smul A r m

/-- Evaluation of `ModuleCat.subalgebraCenterAlgEquiv R A c` on `m : M` is central multiplication
`c.1 • m`. -/
@[simp, grind =] theorem subalgebraCenterAlgEquiv_apply_app_hom_apply {R : Type u₀} [CommSemiring R]
    {A : Type u} [Ring A] [Algebra R A] [Small.{v} A]
    (c : Subalgebra.center R A) (M : ModuleCat.{v} A) (m : M) :
    ((subalgebraCenterAlgEquiv.{v} R A c).app M).hom m = c.val • m := (rfl)

/-- Coercion of `(ModuleCat.subalgebraCenterAlgEquiv R A).symm z` evaluates `z` at
`equivShrink A 1`. -/
@[simp, grind =] theorem subalgebraCenterAlgEquiv_symm_apply_coe {R : Type u₀} [CommSemiring R]
    {A : Type u} [Ring A] [Algebra R A] [Small.{v} A] (z : CatCenter (ModuleCat.{v} A)) :
    ((subalgebraCenterAlgEquiv.{v} R A).symm z : A) =
      (equivShrink.{v} A).symm
        ((z.app (ModuleCat.of A (Shrink.{v} A))).hom (equivShrink.{v} A 1)) := (rfl)

end UniversePolymorphicCenter

end ModuleCat

namespace CategoryTheory.Equivalence

/-- **Categorical center invariance for module categories**: any equivalence
`E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` with `[Small.{v} A] [Small.{v'} B]` induces a canonical
ring isomorphism `Subring.center A ≃+* Subring.center B`. -/
noncomputable def subringCenterRingEquiv {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
    [Small.{v} A] [Small.{v'} B] (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) :
    Subring.center A ≃+* Subring.center B :=
  have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  (ModuleCat.subringCenterRingEquiv.{v} A).trans <|
    E.catCenterRingEquiv.trans (ModuleCat.subringCenterRingEquiv.{v'} B).symm

/-- Definitional equation for `Equivalence.subringCenterRingEquiv`. -/
theorem subringCenterRingEquiv_def {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
    [Small.{v} A] [Small.{v'} B] (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) :
    have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
    E.subringCenterRingEquiv =
      (ModuleCat.subringCenterRingEquiv.{v} A).trans
        (E.catCenterRingEquiv.trans (ModuleCat.subringCenterRingEquiv.{v'} B).symm) := (rfl)

/-- **Commutative ring rigidity for module-category equivalences**: any equivalence
`E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` over commutative rings `A` and `B` with
`[Small.{v} A] [Small.{v'} B]` induces a canonical ring isomorphism `A ≃+* B`. -/
noncomputable def commRingEquiv {A : Type u₁} [CommRing A] {B : Type u₂} [CommRing B]
    [Small.{v} A] [Small.{v'} B] (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) : A ≃+* B :=
  commSubringCenterRingEquiv.symm.trans (E.subringCenterRingEquiv.trans commSubringCenterRingEquiv)

/-- Definitional equation for `Equivalence.commRingEquiv`. -/
theorem commRingEquiv_def {A : Type u₁} [CommRing A] {B : Type u₂} [CommRing B]
    [Small.{v} A] [Small.{v'} B] (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) (a : A) :
    E.commRingEquiv a =
      (E.subringCenterRingEquiv ⟨a, Subring.mem_center_iff.mpr fun x ↦ mul_comm x a⟩ : B) := (rfl)

end CategoryTheory.Equivalence

namespace MoritaEquivalence

section CenterAndRigidity

variable {R : Type u₀} [CommSemiring R]
  {A : Type u₁} [Ring A] [Algebra R A]
  {B : Type u₂} [Ring B] [Algebra R B]

/-- **Morita invariance of the `R`-algebra center**: every `e : MoritaEquivalence R A B` induces a
canonical `R`-algebra isomorphism `Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B`. -/
noncomputable def subalgebraCenterAlgEquiv (e : MoritaEquivalence R A B) :
    Subalgebra.center R A ≃ₐ[R] Subalgebra.center R B :=
  (ModuleCat.subalgebraCenterAlgEquiv.{max u₁ u₂} R A).trans <|
    (e.eqv.catCenterAlgEquiv (R := R)).trans
      (ModuleCat.subalgebraCenterAlgEquiv.{max u₁ u₂} R B).symm

/-- Definitional equation for `MoritaEquivalence.subalgebraCenterAlgEquiv`. -/
theorem subalgebraCenterAlgEquiv_def (e : MoritaEquivalence R A B) :
    e.subalgebraCenterAlgEquiv =
      (ModuleCat.subalgebraCenterAlgEquiv.{max u₁ u₂} R A).trans
        ((e.eqv.catCenterAlgEquiv (R := R)).trans
          (ModuleCat.subalgebraCenterAlgEquiv.{max u₁ u₂} R B).symm) := (rfl)

/-- **Morita invariance of the ring center**: every `e : MoritaEquivalence R A B` induces a
canonical ring isomorphism `Subring.center A ≃+* Subring.center B`. -/
noncomputable def subringCenterRingEquiv (e : MoritaEquivalence R A B) :
    Subring.center A ≃+* Subring.center B := e.eqv.subringCenterRingEquiv

/-- Coercion of `e.subalgebraCenterAlgEquiv c` agrees with `e.subringCenterRingEquiv`. -/
@[simp, grind =] theorem coe_subalgebraCenterAlgEquiv (e : MoritaEquivalence R A B)
    (c : Subalgebra.center R A) :
    (e.subalgebraCenterAlgEquiv c : B) =
      (e.subringCenterRingEquiv ⟨c.val, Subring.mem_center_iff.mpr
        (Subalgebra.mem_center_iff.mp c.property)⟩ : B) := (rfl)

end CenterAndRigidity

section CommRigidity

variable {R : Type u₀} [CommSemiring R]

/-- **Commutative Morita rigidity (explicit equivalence)**: an `R`-Morita equivalence between
commutative `R`-algebras `A` and `B` induces a canonical `R`-algebra isomorphism `A ≃ₐ[R] B`. -/
noncomputable def commAlgEquiv {A : Type u₁} [CommRing A] [Algebra R A]
    {B : Type u₂} [CommRing B] [Algebra R B] (e : MoritaEquivalence R A B) : A ≃ₐ[R] B :=
  (Subalgebra.centerEquivSelf R A).symm.trans
    (e.subalgebraCenterAlgEquiv.trans (Subalgebra.centerEquivSelf R B))

/-- Definitional equation for `MoritaEquivalence.commAlgEquiv`. -/
theorem commAlgEquiv_def {A : Type u₁} [CommRing A] [Algebra R A]
    {B : Type u₂} [CommRing B] [Algebra R B] (e : MoritaEquivalence R A B) (a : A) :
    e.commAlgEquiv a =
      (e.subalgebraCenterAlgEquiv
        ⟨a, Subalgebra.mem_center_iff.mpr fun x ↦ mul_comm x a⟩ : B) := by
  have h : (Subalgebra.centerEquivSelf R A).symm a =
      ⟨a, Subalgebra.mem_center_iff.mpr fun x ↦ mul_comm x a⟩ :=
    Subtype.ext (Subalgebra.coe_centerEquivSelf_symm_apply R A a)
  simp [commAlgEquiv, h]

end CommRigidity

end MoritaEquivalence

/-- **Commutative Morita rigidity (`iff` form)**: two commutative rings `A` and `B` equipped with
`R`-algebra structures over a commutative semiring `R` are `R`-Morita equivalent if and only if
they are isomorphic as `R`-algebras. -/
@[simp, grind =]
theorem isMoritaEquivalent_iff_nonempty_algEquiv_of_commRing
    {R : Type u₀} [CommSemiring R] {A : Type u₁} [CommRing A] [Algebra R A]
    {B : Type u₂} [CommRing B] [Algebra R B] :
    IsMoritaEquivalent R A B ↔ Nonempty (A ≃ₐ[R] B) :=
  ⟨fun ⟨⟨e⟩⟩ ↦ ⟨e.commAlgEquiv⟩, fun ⟨f⟩ ↦ IsMoritaEquivalent.of_algEquiv R f⟩

/-- **Categorical commutative ring rigidity**: for commutative rings `A : Type u₁` and
`B : Type u₂`, `ModuleCat.{max u₁ u₂} A` and `ModuleCat.{max u₁ u₂} B` are equivalent if and only
if `A` and `B` are isomorphic as rings. -/
theorem ModuleCat.nonempty_equivalence_iff_nonempty_ringEquiv
    {A : Type u₁} [CommRing A] {B : Type u₂} [CommRing B] :
    Nonempty (ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B) ↔ Nonempty (A ≃+* B) :=
  ⟨fun ⟨E⟩ ↦ ⟨E.commRingEquiv⟩,
    fun ⟨f⟩ ↦ ⟨ModuleCat.restrictScalarsEquivalenceOfRingEquiv f.symm⟩⟩

/-! ### 3. Module-level categorical Morita invariants -/

namespace ModuleCat

/-- **Birkhoff variety characterization of faithful modules**: `M : ModuleCat.{max u₁ u₂} A` is
faithful iff `I = ⊥` for every `I : TwoSidedIdeal A` with `M ∈ birkhoffClassOfTwoSidedIdeal I`. -/
theorem faithfulSMul_iff_forall_birkhoffClassOfTwoSidedIdeal {A : Type u₁} [Ring A]
    (M : ModuleCat.{max u₁ u₂} A) :
    FaithfulSMul A M ↔
      ∀ I : TwoSidedIdeal A, M ∈ birkhoffClassOfTwoSidedIdeal.{u₁, u₂} I → I = ⊥ := by
  rw [← Module.annihilator_eq_bot]
  refine ⟨fun hann I hM ↦ ?_, fun h ↦ ?_⟩
  · ext a; rw [TwoSidedIdeal.mem_bot]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ha ▸ I.zero_mem⟩
    have ha' : a ∈ Module.annihilator A M := Module.mem_annihilator.mpr (hM a ha)
    rwa [hann, Submodule.mem_bot] at ha'
  · have hmem : M ∈ birkhoffClassOfTwoSidedIdeal.{u₁, u₂}
        (Module.annihilator A M).toTwoSided := fun _ ha m ↦
      Module.mem_annihilator.mp (Ideal.mem_toTwoSided.mp ha) m
    have hbot := h (Module.annihilator A M).toTwoSided hmem
    ext a; rw [Submodule.mem_bot, ← TwoSidedIdeal.mem_bot A, ← hbot, Ideal.mem_toTwoSided]

end ModuleCat

namespace CategoryTheory.Equivalence

section ModuleInvariants

variable {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
  (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) (M : ModuleCat.{v} A)

/-- Equivalences of module categories preserve and reflect simple modules. -/
theorem isSimpleModule_functor_obj_iff :
    IsSimpleModule B (E.functor.obj M) ↔ IsSimpleModule A M := by
  rw [isSimpleModule_iff, isSimpleModule_iff]; exact (E.submoduleOrderIso M).symm.isSimpleOrder_iff

/-- Equivalences of module categories preserve and reflect semisimple modules. -/
theorem isSemisimpleModule_functor_obj_iff :
    IsSemisimpleModule B (E.functor.obj M) ↔ IsSemisimpleModule A M := by
  rw [isSemisimpleModule_iff, isSemisimpleModule_iff]
  exact ⟨fun _ ↦ (E.submoduleOrderIso M).symm.complementedLattice,
    fun _ ↦ (E.submoduleOrderIso M).complementedLattice⟩

/-- Equivalences of module categories preserve and reflect Noetherian modules. -/
theorem isNoetherian_functor_obj_iff :
    IsNoetherian B (E.functor.obj M) ↔ IsNoetherian A M := by
  rw [isNoetherian_iff, isNoetherian_iff]
  exact ⟨fun _ ↦ (E.submoduleOrderIso M).dual.toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (E.submoduleOrderIso M).symm.dual.toOrderEmbedding.wellFoundedLT⟩

/-- Equivalences of module categories preserve and reflect Artinian modules. -/
theorem isArtinian_functor_obj_iff :
    IsArtinian B (E.functor.obj M) ↔ IsArtinian A M :=
  ⟨fun _ ↦ (E.submoduleOrderIso M).toOrderEmbedding.wellFoundedLT,
    fun _ ↦ (E.submoduleOrderIso M).symm.toOrderEmbedding.wellFoundedLT⟩

/-- Equivalences of module categories preserve and reflect module indecomposability
(`TauCeti.IsIndecomposableModule`). -/
theorem isIndecomposableModule_functor_obj_iff :
    TauCeti.IsIndecomposableModule B (E.functor.obj M) ↔ TauCeti.IsIndecomposableModule A M := by
  rw [← TauCeti.indecomposable_iff_isIndecomposableModule,
    ← TauCeti.indecomposable_iff_isIndecomposableModule]
  exact E.indecomposable_functor_obj_iff M

/-- Canonical ring isomorphism `Module.End A M ≃+* Module.End B (E.functor.obj M)` induced by any
equivalence `E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` of module categories. -/
noncomputable def moduleEndRingEquiv :
    Module.End A M ≃+* Module.End B (E.functor.obj M) :=
  have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  (ModuleCat.endRingEquiv M).symm.trans <|
    (E.fullyFaithfulFunctor.ringEquivEnd M).trans (ModuleCat.endRingEquiv (E.functor.obj M))

/-- Evaluation of `E.moduleEndRingEquiv M` applies `E.functor.map` to `f`. -/
@[simp, grind =] theorem moduleEndRingEquiv_apply (f : Module.End A M) :
    E.moduleEndRingEquiv M f = (E.functor.map (ModuleCat.ofHom f)).hom :=
  have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  congrArg ModuleCat.Hom.hom <|
    E.fullyFaithfulFunctor.ringEquivEnd_apply_asHom M ((ModuleCat.endRingEquiv M).symm f)

/-- Evaluation of `(E.moduleEndRingEquiv M).symm` takes the preimage of `g` under `E.functor`. -/
@[simp, grind =] theorem moduleEndRingEquiv_symm_apply (g : Module.End B (E.functor.obj M)) :
    (E.moduleEndRingEquiv M).symm g =
      (E.fullyFaithfulFunctor.preimage (ModuleCat.ofHom g)).hom :=
  have : E.functor.Additive := E.functor.additive_of_preserves_binary_products
  congrArg ModuleCat.Hom.hom <|
    E.fullyFaithfulFunctor.ringEquivEnd_symm_apply_asHom M
      ((ModuleCat.endRingEquiv (E.functor.obj M)).symm g)

/-- Equivalences of module categories preserve and reflect locality of module endomorphism rings. -/
theorem isLocalRing_moduleEnd_functor_obj_iff :
    IsLocalRing (Module.End B (E.functor.obj M)) ↔ IsLocalRing (Module.End A M) :=
  ⟨fun _ ↦ (E.moduleEndRingEquiv M).symm.isLocalRing,
    fun _ ↦ (E.moduleEndRingEquiv M).isLocalRing⟩

end ModuleInvariants

section JointUniverseFaithful

variable {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]
  (E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B)

/-- Order isomorphism `TwoSidedIdeal A ≃o TwoSidedIdeal B` attached to an equivalence
`E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B` in the joint universe via Birkhoff
varieties. -/
def twoSidedIdealOrderIso : TwoSidedIdeal A ≃o TwoSidedIdeal B :=
  ModuleCat.twoSidedIdealBirkhoffOrderIso.{u₁, u₂}.trans <|
    (ModuleCat.birkhoffEquivalenceOrderIso E).dual.trans
      ModuleCat.twoSidedIdealBirkhoffOrderIso.{u₂, u₁}.symm

/-- Definitional equation for `Equivalence.twoSidedIdealOrderIso`. -/
theorem twoSidedIdealOrderIso_def (I : TwoSidedIdeal A) :
    E.twoSidedIdealOrderIso I =
      ModuleCat.twoSidedIdealOfBirkhoffClass.{u₂, u₁}
        (E.inverse.obj ⁻¹' ModuleCat.birkhoffClassOfTwoSidedIdeal.{u₁, u₂} I) := (rfl)

/-- `E.functor` matches membership in `birkhoffClassOfTwoSidedIdeal I` with membership in
`birkhoffClassOfTwoSidedIdeal (E.twoSidedIdealOrderIso I)`. -/
theorem functor_obj_mem_birkhoffClassOfTwoSidedIdeal_iff
    (I : TwoSidedIdeal A) (M : ModuleCat.{max u₁ u₂} A) :
    E.functor.obj M ∈
        ModuleCat.birkhoffClassOfTwoSidedIdeal.{u₂, u₁} (E.twoSidedIdealOrderIso I) ↔
      M ∈ ModuleCat.birkhoffClassOfTwoSidedIdeal.{u₁, u₂} I := by
  have hQ : ModuleCat.birkhoffClassOfTwoSidedIdeal.{u₂, u₁} (E.twoSidedIdealOrderIso I) =
      E.inverse.obj ⁻¹' ModuleCat.birkhoffClassOfTwoSidedIdeal.{u₁, u₂} I :=
    ModuleCat.birkhoffClassOfTwoSidedIdeal_twoSidedIdealOfBirkhoffClass
      ((ModuleCat.isBirkhoffClass_birkhoffClassOfTwoSidedIdeal I).preimage_functor E.symm)
  rw [hQ, Set.mem_preimage]
  let uIso : M ≅ E.inverse.obj (E.functor.obj M) := E.unitIso.app M
  exact ⟨(ModuleCat.isBirkhoffClass_birkhoffClassOfTwoSidedIdeal I).of_iso uIso,
    (ModuleCat.isBirkhoffClass_birkhoffClassOfTwoSidedIdeal I).of_iso uIso.symm⟩

/-- **Categorical invariance of module faithfulness**: in a joint universe containing `A` and `B`,
any equivalence `E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B` preserves and reflects
faithful modules (`FaithfulSMul`). -/
theorem faithfulSMul_functor_obj_iff (M : ModuleCat.{max u₁ u₂} A) :
    FaithfulSMul B (E.functor.obj M) ↔ FaithfulSMul A M := by
  rw [ModuleCat.faithfulSMul_iff_forall_birkhoffClassOfTwoSidedIdeal (E.functor.obj M),
    ModuleCat.faithfulSMul_iff_forall_birkhoffClassOfTwoSidedIdeal M]
  refine ⟨fun hB I hM ↦ ?_, fun hA J hFM ↦ ?_⟩
  · have hFM := (E.functor_obj_mem_birkhoffClassOfTwoSidedIdeal_iff I M).mpr hM
    exact E.twoSidedIdealOrderIso.injective
      ((hB (E.twoSidedIdealOrderIso I) hFM).trans E.twoSidedIdealOrderIso.map_bot.symm)
  · obtain ⟨I, rfl⟩ := E.twoSidedIdealOrderIso.surjective J
    rw [hA I ((E.functor_obj_mem_birkhoffClassOfTwoSidedIdeal_iff I M).mp hFM),
      E.twoSidedIdealOrderIso.map_bot]

end JointUniverseFaithful

/-! ### 4. Ring-level Morita invariants and Jacobson radical correspondence -/

section RingInvariants

variable {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]

private lemma isSemisimpleRing_of_equivalence [Small.{v} A]
    (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) [IsSemisimpleRing B] : IsSemisimpleRing A :=
  have : IsSemisimpleModule A (Shrink.{v} A) :=
    (E.isSemisimpleModule_functor_obj_iff (ModuleCat.of A (Shrink.{v} A))).mp inferInstance
  IsSemisimpleModule.congr (Shrink.linearEquiv.{v} A A).symm

/-- Any equivalence `E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` with `[Small.{v} A] [Small.{v'} B]`
preserves and reflects ring semisimplicity (`IsSemisimpleRing`). -/
theorem isSemisimpleRing_iff [Small.{v} A] [Small.{v'} B]
    (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) :
    IsSemisimpleRing A ↔ IsSemisimpleRing B :=
  ⟨fun _ ↦ isSemisimpleRing_of_equivalence E.symm,
    fun _ ↦ isSemisimpleRing_of_equivalence E⟩

private lemma isNoetherianRing_of_equivalence [Small.{v} A]
    (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) [IsNoetherianRing B] : IsNoetherianRing A :=
  let M₀ : ModuleCat.{v} A := ModuleCat.of A (Shrink.{v} A)
  have : Module.Finite B (E.functor.obj M₀) :=
    (E.finite_functor_obj_iff M₀).mpr (Module.Finite.equiv (Shrink.linearEquiv.{v} A A).symm)
  (Shrink.linearEquiv.{v} A A).isNoetherian_iff.mp
    ((E.isNoetherian_functor_obj_iff M₀).mp inferInstance)

/-- Any equivalence `E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` with `[Small.{v} A] [Small.{v'} B]`
preserves and reflects left Noetherianity (`IsNoetherianRing`). -/
theorem isNoetherianRing_iff [Small.{v} A] [Small.{v'} B]
    (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) :
    IsNoetherianRing A ↔ IsNoetherianRing B :=
  ⟨fun _ ↦ isNoetherianRing_of_equivalence E.symm,
    fun _ ↦ isNoetherianRing_of_equivalence E⟩

private lemma isArtinianRing_of_equivalence [Small.{v} A]
    (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) [IsArtinianRing B] : IsArtinianRing A :=
  let M₀ : ModuleCat.{v} A := ModuleCat.of A (Shrink.{v} A)
  have : Module.Finite B (E.functor.obj M₀) :=
    (E.finite_functor_obj_iff M₀).mpr (Module.Finite.equiv (Shrink.linearEquiv.{v} A A).symm)
  (Shrink.linearEquiv.{v} A A).isArtinian_iff.mp
    ((E.isArtinian_functor_obj_iff M₀).mp inferInstance)

/-- Any equivalence `E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` with `[Small.{v} A] [Small.{v'} B]`
preserves and reflects left Artinianity (`IsArtinianRing`). -/
theorem isArtinianRing_iff [Small.{v} A] [Small.{v'} B]
    (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) :
    IsArtinianRing A ↔ IsArtinianRing B :=
  ⟨fun _ ↦ isArtinianRing_of_equivalence E.symm, fun _ ↦ isArtinianRing_of_equivalence E⟩

private lemma isLeftPrimitiveRing_of_equivalence
    (E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B)
    (hA : IsLeftPrimitiveRing A) : IsLeftPrimitiveRing B := by
  rw [isLeftPrimitiveRing_iff_exists_faithful_simple_ulift.{u₁, u₂}] at hA
  rw [isLeftPrimitiveRing_iff_exists_faithful_simple_ulift.{u₂, u₁}]
  obtain ⟨M, instG, instM, hSM, hFM⟩ := hA
  let X : ModuleCat.{max u₁ u₂} A := @ModuleCat.of A _ M instG instM
  exact ⟨E.functor.obj X, inferInstance, inferInstance,
    (E.isSimpleModule_functor_obj_iff X).mpr hSM, (E.faithfulSMul_functor_obj_iff X).mpr hFM⟩

/-- Any equivalence `E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B` in the joint universe
preserves and reflects left primitivity (`IsLeftPrimitiveRing`). -/
theorem isLeftPrimitiveRing_iff
    (E : ModuleCat.{max u₁ u₂} A ≌ ModuleCat.{max u₁ u₂} B) :
    IsLeftPrimitiveRing A ↔ IsLeftPrimitiveRing B :=
  ⟨isLeftPrimitiveRing_of_equivalence E, isLeftPrimitiveRing_of_equivalence E.symm⟩

end RingInvariants

end CategoryTheory.Equivalence

section JacobsonBirkhoff

private lemma mem_jacobson_iff_forall_isSimpleModule_smul_eq_zero.{u_ring, v_mod}
    {A : Type u_ring} [Ring A] {a : A} :
    a ∈ Ring.jacobson A ↔
      ∀ S : ModuleCat.{max u_ring v_mod} A, IsSimpleModule A S → ∀ s : S, a • s = 0 := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  refine ⟨fun ha S hS s ↦ ?_, fun h M hM ↦ ?_⟩
  · by_cases hs : s = 0
    · rw [hs, smul_zero]
    · have : IsSimpleModule A S := hS
      let f : A →ₗ[A] S := LinearMap.toSpanSingleton A S s
      have hf : Function.Surjective f := IsSimpleModule.toSpanSingleton_surjective A hs
      have hker_max : Ideal.IsMaximal (LinearMap.ker f) := by
        rw [Ideal.isMaximal_def, ← isSimpleModule_iff_isCoatom]
        exact IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective f hf)
      simpa [f] using ha (LinearMap.ker f) hker_max
  · have : IsSimpleModule A (A ⧸ M) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM)
    have hSU : IsSimpleModule A (ULift.{v_mod} (A ⧸ M)) := IsSimpleModule.congr ULift.moduleEquiv
    have h0 := h (ModuleCat.of A (ULift.{v_mod} (A ⧸ M))) hSU
      (ULift.up (Submodule.Quotient.mk 1))
    have hmk : (Submodule.Quotient.mk a : A ⧸ M) = 0 := by
      simpa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] using congrArg ULift.down h0
    exact (Submodule.Quotient.mk_eq_zero M).mp hmk

private lemma asIdeal_jacobson_bot (A : Type u) [Ring A] :
    (⊥ : TwoSidedIdeal A).jacobson.asIdeal = Ring.jacobson A := by
  rw [TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot]

private lemma mem_jacobson_bot_iff {A : Type u} [Ring A] {a : A} :
    a ∈ (⊥ : TwoSidedIdeal A).jacobson ↔ a ∈ Ring.jacobson A := by
  rw [← TwoSidedIdeal.mem_asIdeal, asIdeal_jacobson_bot]

private lemma jacobson_bot_eq_bot_iff (A : Type u) [Ring A] :
    (⊥ : TwoSidedIdeal A).jacobson = ⊥ ↔ Ring.jacobson A = ⊥ :=
  ⟨fun h ↦ by rw [← asIdeal_jacobson_bot, h, TwoSidedIdeal.bot_asIdeal],
    fun h ↦ TwoSidedIdeal.asIdeal_injective <| by
      rw [asIdeal_jacobson_bot, h, TwoSidedIdeal.bot_asIdeal]⟩

/-- **Birkhoff characterization of the Jacobson radical**: `I ≤ (⊥ : TwoSidedIdeal A).jacobson`
iff every simple `S : ModuleCat.{max u_ring v_mod} A` belongs to
`ModuleCat.birkhoffClassOfTwoSidedIdeal I`. -/
theorem TwoSidedIdeal.le_jacobson_bot_iff_forall_isSimpleModule_mem_birkhoffClass.{u_ring, v_mod}
    {A : Type u_ring} [Ring A] (I : TwoSidedIdeal A) :
    I ≤ (⊥ : TwoSidedIdeal A).jacobson ↔
      ∀ S : ModuleCat.{max u_ring v_mod} A, IsSimpleModule A S →
        S ∈ ModuleCat.birkhoffClassOfTwoSidedIdeal.{u_ring, v_mod} I := by
  refine ⟨fun hle S hS a ha s ↦ ?_, fun h a ha ↦ ?_⟩
  · exact (mem_jacobson_iff_forall_isSimpleModule_smul_eq_zero.{u_ring, v_mod}.mp
      (mem_jacobson_bot_iff.mp (hle ha))) S hS s
  · rw [mem_jacobson_bot_iff,
      mem_jacobson_iff_forall_isSimpleModule_smul_eq_zero.{u_ring, v_mod}]
    exact fun S hS s ↦ h S hS a ha s

end JacobsonBirkhoff

namespace MoritaEquivalence

section Invariants

variable {R : Type u₀} [CommSemiring R]
  {A : Type u₁} [Ring A] [Algebra R A]
  {B : Type u₂} [Ring B] [Algebra R B]

/-- `MoritaEquivalence` preserves and reflects semisimplicity (`IsSemisimpleRing`). -/
theorem isSemisimpleRing_iff (e : MoritaEquivalence R A B) :
    IsSemisimpleRing A ↔ IsSemisimpleRing B := e.eqv.isSemisimpleRing_iff

/-- `MoritaEquivalence` preserves and reflects left Noetherianity (`IsNoetherianRing`). -/
theorem isNoetherianRing_iff (e : MoritaEquivalence R A B) :
    IsNoetherianRing A ↔ IsNoetherianRing B := e.eqv.isNoetherianRing_iff

/-- `MoritaEquivalence` preserves and reflects left Artinianity (`IsArtinianRing`). -/
theorem isArtinianRing_iff (e : MoritaEquivalence R A B) :
    IsArtinianRing A ↔ IsArtinianRing B := e.eqv.isArtinianRing_iff

/-- `MoritaEquivalence` preserves and reflects left primitivity (`IsLeftPrimitiveRing`). -/
theorem isLeftPrimitiveRing_iff (e : MoritaEquivalence R A B) :
    IsLeftPrimitiveRing A ↔ IsLeftPrimitiveRing B := e.eqv.isLeftPrimitiveRing_iff

private lemma twoSidedIdealOrderIso_eq_eqv (e : MoritaEquivalence R A B) :
    e.twoSidedIdealOrderIso = e.eqv.twoSidedIdealOrderIso :=
  OrderIso.ext rfl

/-- **Morita correspondence of the Jacobson radical**: under the canonical Birkhoff lattice
isomorphism `e.twoSidedIdealOrderIso : TwoSidedIdeal A ≃o TwoSidedIdeal B`, the Jacobson radical
`(⊥ : TwoSidedIdeal A).jacobson` maps to `(⊥ : TwoSidedIdeal B).jacobson`. -/
@[simp, grind =]
theorem twoSidedIdealOrderIso_jacobson_bot (e : MoritaEquivalence R A B) :
    e.twoSidedIdealOrderIso (⊥ : TwoSidedIdeal A).jacobson = (⊥ : TwoSidedIdeal B).jacobson := by
  rw [e.twoSidedIdealOrderIso_eq_eqv]
  apply le_antisymm
  · rw [TwoSidedIdeal.le_jacobson_bot_iff_forall_isSimpleModule_mem_birkhoffClass.{u₂, u₁}]
    intro T hT
    have hinv_simple : IsSimpleModule A (e.eqv.inverse.obj T) :=
      (e.eqv.symm.isSimpleModule_functor_obj_iff T).mpr hT
    have hmemA : e.eqv.inverse.obj T ∈
        ModuleCat.birkhoffClassOfTwoSidedIdeal.{u₁, u₂} (⊥ : TwoSidedIdeal A).jacobson :=
      (TwoSidedIdeal.le_jacobson_bot_iff_forall_isSimpleModule_mem_birkhoffClass.{u₁, u₂}
        (⊥ : TwoSidedIdeal A).jacobson).mp le_rfl _ hinv_simple
    have hmemB := (e.eqv.functor_obj_mem_birkhoffClassOfTwoSidedIdeal_iff _ _).mpr hmemA
    let cIso : T ≅ e.eqv.functor.obj (e.eqv.inverse.obj T) := (e.eqv.counitIso.app T).symm
    exact (ModuleCat.isBirkhoffClass_birkhoffClassOfTwoSidedIdeal _).of_iso cIso hmemB
  · obtain ⟨I, hI⟩ := e.eqv.twoSidedIdealOrderIso.surjective (⊥ : TwoSidedIdeal B).jacobson
    rw [← hI, e.eqv.twoSidedIdealOrderIso.le_iff_le,
      TwoSidedIdeal.le_jacobson_bot_iff_forall_isSimpleModule_mem_birkhoffClass.{u₁, u₂}]
    intro S hS
    have hFS : IsSimpleModule B (e.eqv.functor.obj S) :=
      (e.eqv.isSimpleModule_functor_obj_iff S).mpr hS
    have hmemB : e.eqv.functor.obj S ∈
        ModuleCat.birkhoffClassOfTwoSidedIdeal.{u₂, u₁} (e.eqv.twoSidedIdealOrderIso I) := by
      rw [hI]
      exact (TwoSidedIdeal.le_jacobson_bot_iff_forall_isSimpleModule_mem_birkhoffClass.{u₂, u₁}
        (⊥ : TwoSidedIdeal B).jacobson).mp le_rfl _ hFS
    exact (e.eqv.functor_obj_mem_birkhoffClassOfTwoSidedIdeal_iff I S).mp hmemB

/-- **Morita invariance of Jacobson semisimplicity (`J = 0`)**: along an explicit
`e : MoritaEquivalence R A B`, `Ring.jacobson A = ⊥ ↔ Ring.jacobson B = ⊥`. -/
theorem jacobson_eq_bot_iff (e : MoritaEquivalence R A B) :
    Ring.jacobson A = ⊥ ↔ Ring.jacobson B = ⊥ := by
  rw [← jacobson_bot_eq_bot_iff, ← jacobson_bot_eq_bot_iff,
    ← e.twoSidedIdealOrderIso_jacobson_bot]
  exact ⟨fun h ↦ by rw [h, e.twoSidedIdealOrderIso.map_bot],
    fun h ↦ e.twoSidedIdealOrderIso.injective (h.trans e.twoSidedIdealOrderIso.map_bot.symm)⟩

end Invariants

end MoritaEquivalence

namespace IsMoritaEquivalent

section Invariants

variable {R : Type u₀} [CommSemiring R]
  {A : Type u₁} [Ring A] [Algebra R A]
  {B : Type u₂} [Ring B] [Algebra R B]

/-- **Morita invariance of semisimplicity**: `IsSemisimpleRing A ↔ IsSemisimpleRing B`. -/
theorem isSemisimpleRing_iff (h : IsMoritaEquivalent R A B) :
    IsSemisimpleRing A ↔ IsSemisimpleRing B := let ⟨e⟩ := h.cond; e.isSemisimpleRing_iff

/-- **Morita invariance of left Noetherianity**: `IsNoetherianRing A ↔ IsNoetherianRing B`. -/
theorem isNoetherianRing_iff (h : IsMoritaEquivalent R A B) :
    IsNoetherianRing A ↔ IsNoetherianRing B := let ⟨e⟩ := h.cond; e.isNoetherianRing_iff

/-- **Morita invariance of left Artinianity**: `IsArtinianRing A ↔ IsArtinianRing B`. -/
theorem isArtinianRing_iff (h : IsMoritaEquivalent R A B) :
    IsArtinianRing A ↔ IsArtinianRing B := let ⟨e⟩ := h.cond; e.isArtinianRing_iff

/-- **Morita invariance of left primitivity**: `IsLeftPrimitiveRing A ↔ IsLeftPrimitiveRing B`. -/
theorem isLeftPrimitiveRing_iff (h : IsMoritaEquivalent R A B) :
    IsLeftPrimitiveRing A ↔ IsLeftPrimitiveRing B := let ⟨e⟩ := h.cond; e.isLeftPrimitiveRing_iff

/-- **Morita invariance of vanishing Jacobson radical**:
`Ring.jacobson A = ⊥ ↔ Ring.jacobson B = ⊥`. -/
theorem jacobson_eq_bot_iff (h : IsMoritaEquivalent R A B) :
    Ring.jacobson A = ⊥ ↔ Ring.jacobson B = ⊥ := let ⟨e⟩ := h.cond; e.jacobson_eq_bot_iff

end Invariants

end IsMoritaEquivalent

/-! ### 5. Separating `[Nontrivial]` witnesses: `ℤ` vs. `M₂(ℤ)` and `T₂(ℚ)` vs. `ℚ` -/

section SeparatingWitnesses

/-- `Matrix (Fin 2) (Fin 2) ℤ` is not left Artinian, transported from `¬ IsArtinianRing ℤ`. -/
theorem Matrix.not_isArtinianRing_int_fin_two : ¬ IsArtinianRing (Matrix (Fin 2) (Fin 2) ℤ) :=
  mt (IsMoritaEquivalent.matrix ℤ ℤ (ι := Fin 2)).isArtinianRing_iff.mpr not_isArtinianRing_int

/-- `Matrix (Fin 2) (Fin 2) ℤ` has zero Jacobson radical, transported from `Ring.jacobson ℤ = ⊥`. -/
theorem Matrix.jacobson_int_fin_two_eq_bot : Ring.jacobson (Matrix (Fin 2) (Fin 2) ℤ) = ⊥ :=
  (IsMoritaEquivalent.matrix ℤ ℤ (ι := Fin 2)).jacobson_eq_bot_iff.mp Int.jacobson_eq_bot

/-- Canonical ring isomorphism identifying `Subring.center (Matrix (Fin 2) (Fin 2) ℤ)` with `ℤ`. -/
noncomputable def Matrix.centerIntFinTwoRingEquiv :
    Subring.center (Matrix (Fin 2) (Fin 2) ℤ) ≃+* ℤ :=
  (moritaEquivalenceMatrix ℤ ℤ (0 : Fin 2)).subringCenterRingEquiv.symm.trans
    commSubringCenterRingEquiv

/-- `ℤ` and `Matrix (Fin 2) (Fin 2) ℤ` are not isomorphic as rings. -/
theorem Matrix.not_nonempty_ringEquiv_int_fin_two :
    ¬ Nonempty (ℤ ≃+* Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨e⟩
  let E00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  have hcomm : E00 * E01 = E01 * E00 := e.symm.injective (by rw [map_mul, map_mul, mul_comm])
  have h01 := congrFun (congrFun hcomm 0) 1
  have hl : (E00 * E01) 0 1 = 1 := by simp [E00, E01, Matrix.mul_apply, Matrix.single]
  have hr : (E01 * E00) 0 1 = 0 := by simp [E00, E01, Matrix.mul_apply, Matrix.single]
  omega

/-- **First separating `[Nontrivial]` witness**: `ℤ` and `Matrix (Fin 2) (Fin 2) ℤ` are
`ℤ`-Morita equivalent, share center isomorphic to `ℤ`, are both left Noetherian with zero Jacobson
radical, and are neither left Artinian nor ring-isomorphic. -/
theorem Matrix.morita_invariant_witness_int_fin_two :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) ∧ IsMoritaEquivalent ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      Nonempty (Subring.center (Matrix (Fin 2) (Fin 2) ℤ) ≃+* ℤ) ∧
      IsNoetherianRing ℤ ∧ IsNoetherianRing (Matrix (Fin 2) (Fin 2) ℤ) ∧
      Ring.jacobson ℤ = ⊥ ∧ Ring.jacobson (Matrix (Fin 2) (Fin 2) ℤ) = ⊥ ∧
      ¬ IsArtinianRing ℤ ∧ ¬ IsArtinianRing (Matrix (Fin 2) (Fin 2) ℤ) ∧
      ¬ Nonempty (ℤ ≃+* Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨inferInstance, IsMoritaEquivalent.matrix ℤ ℤ (ι := Fin 2), ⟨Matrix.centerIntFinTwoRingEquiv⟩,
    inferInstance, inferInstance, Int.jacobson_eq_bot, Matrix.jacobson_int_fin_two_eq_bot,
    not_isArtinianRing_int, Matrix.not_isArtinianRing_int_fin_two,
    Matrix.not_nonempty_ringEquiv_int_fin_two⟩

/-- The `2 × 2` upper-triangular rational matrix subalgebra
$T_2(\mathbb{Q}) = \{M \in M_2(\mathbb{Q}) \mid M_{1,0} = 0\}$. -/
def upperTriangularTwoRat : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change (A * B) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, zero_mul, mul_zero, add_zero]
  one_mem' := rfl
  add_mem' {A B} hA hB := by change A 1 0 + B 1 0 = 0; rw [hA, hB, add_zero]
  zero_mem' := rfl
  algebraMap_mem' _ := rfl

/-- Definitional carrier equation for `upperTriangularTwoRat`. -/
theorem upperTriangularTwoRat_def :
    (upperTriangularTwoRat : Set (Matrix (Fin 2) (Fin 2) ℚ)) = {M | M 1 0 = 0} := (rfl)

/-- Membership in `upperTriangularTwoRat` is equivalent to vanishing of the `(1, 0)` entry. -/
@[simp, grind =] theorem mem_upperTriangularTwoRat_iff {M : Matrix (Fin 2) (Fin 2) ℚ} :
    M ∈ upperTriangularTwoRat ↔ M 1 0 = 0 := Iff.rfl

namespace Matrix
/-- `upperTriangularTwoRat` is a finite-dimensional Artinian `ℚ`-algebra. -/
scoped instance instIsArtinianRingUpperTriangularTwoRat : IsArtinianRing upperTriangularTwoRat :=
  IsArtinianRing.of_finite ℚ upperTriangularTwoRat
end Matrix

private lemma mem_center_upperTriangularTwoRat_entries {M : upperTriangularTwoRat}
    (hM : M ∈ Subalgebra.center ℚ upperTriangularTwoRat) :
    M.val 0 1 = 0 ∧ M.val 1 1 = M.val 0 0 := by
  let E00 : upperTriangularTwoRat := ⟨Matrix.single 0 0 1, rfl⟩
  let E01 : upperTriangularTwoRat := ⟨Matrix.single 0 1 1, rfl⟩
  have h1 := congrArg (fun X : upperTriangularTwoRat ↦ X.val 0 1)
    (Subalgebra.mem_center_iff.mp hM E00)
  have h2 := congrArg (fun X : upperTriangularTwoRat ↦ X.val 0 1)
    (Subalgebra.mem_center_iff.mp hM E01)
  refine ⟨?_, ?_⟩
  · simpa [E00, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] using h1
  · simpa [E01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] using h2

/-- Canonical `ℚ`-algebra isomorphism `Subalgebra.center ℚ upperTriangularTwoRat ≃ₐ[ℚ] ℚ` given by
evaluating the `(0, 0)` diagonal entry. -/
def centerUpperTriangularTwoRatAlgEquiv :
    Subalgebra.center ℚ upperTriangularTwoRat ≃ₐ[ℚ] ℚ where
  toFun z := z.val.val 0 0
  invFun q := ⟨algebraMap ℚ upperTriangularTwoRat q, Subalgebra.algebraMap_mem _ q⟩
  left_inv z := by
    obtain ⟨h01, h11⟩ := mem_center_upperTriangularTwoRat_entries z.property
    have h10 : z.val.val 1 0 = 0 := mem_upperTriangularTwoRat_iff.mp z.val.property
    apply Subtype.ext; apply Subtype.ext; ext i j
    change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (z.val.val 0 0)) i j = z.val.val i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply, h01, h10, h11]
  right_inv q := by
    change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 0 0 = q
    simp [Matrix.algebraMap_matrix_apply]
  map_mul' z₁ z₂ := by
    change (z₁.val.val * z₂.val.val) 0 0 = z₁.val.val 0 0 * z₂.val.val 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, mem_upperTriangularTwoRat_iff.mp z₂.val.property,
      mul_zero, add_zero]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `centerUpperTriangularTwoRatAlgEquiv` extracts the `(0, 0)` entry. -/
@[simp, grind =] theorem centerUpperTriangularTwoRatAlgEquiv_apply
    (z : Subalgebra.center ℚ upperTriangularTwoRat) :
    centerUpperTriangularTwoRatAlgEquiv z = z.val.val 0 0 := (rfl)

/-- Coercion of `centerUpperTriangularTwoRatAlgEquiv.symm q` is `algebraMap ℚ _ q`. -/
@[simp, grind =] theorem centerUpperTriangularTwoRatAlgEquiv_symm_apply (q : ℚ) :
    (centerUpperTriangularTwoRatAlgEquiv.symm q : upperTriangularTwoRat) =
      algebraMap ℚ upperTriangularTwoRat q := (rfl)

/-- The Jacobson radical of `upperTriangularTwoRat` is nonzero (`≠ ⊥`), witnessed by `E₀₁`. -/
theorem jacobson_upperTriangularTwoRat_ne_bot :
    Ring.jacobson upperTriangularTwoRat ≠ ⊥ := by
  intro hbot
  let E01 : upperTriangularTwoRat :=
    ⟨Matrix.single 0 1 1, mem_upperTriangularTwoRat_iff.mpr rfl⟩
  have hmem : E01 ∈ Ring.jacobson upperTriangularTwoRat := by
    apply TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul
    intro Y; refine ⟨2, ?_⟩; rw [sq]; apply Subtype.ext; ext i j
    have hY10 : Y.val 1 0 = 0 := mem_upperTriangularTwoRat_iff.mp Y.property
    simp only [Subalgebra.coe_mul, Subalgebra.coe_zero, Matrix.zero_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [E01, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, hY10]
  rw [hbot, Submodule.mem_bot] at hmem
  have h01 : E01.val 0 1 = 0 := congrArg (fun X : upperTriangularTwoRat ↦ X.val 0 1) hmem
  simp [E01] at h01

/-- `upperTriangularTwoRat` is not a semisimple ring because its Jacobson radical is nonzero. -/
theorem not_isSemisimpleRing_upperTriangularTwoRat :
    ¬ IsSemisimpleRing upperTriangularTwoRat := fun hss ↦
  jacobson_upperTriangularTwoRat_ne_bot (@IsSemisimpleRing.jacobson_eq_bot _ _ hss)

/-- `upperTriangularTwoRat` is not `ℚ`-Morita equivalent to `ℚ`. -/
theorem not_isMoritaEquivalent_upperTriangularTwoRat_rat :
    ¬ IsMoritaEquivalent ℚ upperTriangularTwoRat ℚ := fun hM ↦
  jacobson_upperTriangularTwoRat_ne_bot
    (hM.jacobson_eq_bot_iff.mpr (IsLeftPrimitiveRing.jacobson_eq_bot ℚ))

/-- **Second separating `[Nontrivial]` witness**: `upperTriangularTwoRat` is a nontrivial
finite-dimensional Artinian `ℚ`-algebra with `Subalgebra.center ℚ upperTriangularTwoRat ≃ₐ[ℚ] ℚ`,
yet `Ring.jacobson upperTriangularTwoRat ≠ ⊥`, so it is neither semisimple nor `ℚ`-Morita
equivalent to `ℚ`. -/
theorem morita_separation_witness_upperTriangularTwoRat :
    Nontrivial upperTriangularTwoRat ∧ FiniteDimensional ℚ upperTriangularTwoRat ∧
      IsArtinianRing upperTriangularTwoRat ∧
      Nonempty (Subalgebra.center ℚ upperTriangularTwoRat ≃ₐ[ℚ] ℚ) ∧
      Ring.jacobson upperTriangularTwoRat ≠ ⊥ ∧ ¬ IsSemisimpleRing upperTriangularTwoRat ∧
      ¬ IsMoritaEquivalent ℚ upperTriangularTwoRat ℚ :=
  ⟨inferInstance, inferInstance, Matrix.instIsArtinianRingUpperTriangularTwoRat,
    ⟨centerUpperTriangularTwoRatAlgEquiv⟩,
    jacobson_upperTriangularTwoRat_ne_bot, not_isSemisimpleRing_upperTriangularTwoRat,
    not_isMoritaEquivalent_upperTriangularTwoRat_rat⟩

end SeparatingWitnesses
