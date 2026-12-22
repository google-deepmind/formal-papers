module

public import PaperLib.CategoryTheory.Equivalence.Center
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Preadditive.Mat

import Mathlib.Data.Matrix.Basis

/-!
# Categorical Centers, Morita Envelope Invariance, and Module Category Centers

For a category `C`, Mathlib's `CategoryTheory.CatCenter C` (`End (𝟭 C)`) is the commutative monoid
of natural endomorphisms of the identity functor `𝟭 C`. When `C` is preadditive, objectwise
addition and negation make `CatCenter C` a commutative ring
(`CategoryTheory.CatCenter.instCommRingCatCenter`) whose ring homomorphisms `R →+* CatCenter C`
parameterize `R`-linear enrichments of `C`.

Building on `PaperLib.CategoryTheory.Equivalence.Center` (which provides
`CategoryTheory.CatCenter.opRingEquiv`, `CategoryTheory.CatCenter.prodRingEquiv`, and
`CategoryTheory.Equivalence.catCenterRingEquiv`), this module establishes: (1) `CommMonoid` and
`CommRing` instances on `CatCenter C`, objectwise evaluation lemmas (`nsmul`, `zsmul`, `Nat.cast`,
`Int.cast`, `Finset.sum`, `z ^ n`), and central ring homomorphisms into `End X` and
`Subring.center (End X)`; (2) canonical ring isomorphisms for `SingleObj R`, the unconditional
Cartesian product ring homomorphism `prodFromFactors` (agreeing with `prodRingEquiv` on nonempty
factors) and an empty-factor sharpness witness; (3) Morita invariance for `Mat_ C` and
`Idempotents.Karoubi C`; and (4) `CatCenter (ModuleCat.{u} R) ≃+* Subring.center R` together with
noncommutative strictness witnesses on `Matrix (Fin 2) (Fin 2) ℤ`.

## Main declarations

* `CategoryTheory.CatCenter.instCommMonoidCatCenter`,
  `CategoryTheory.CatCenter.instCommRingCatCenter`: commutative monoid and commutative ring
  instances on `CatCenter C`.
* `CategoryTheory.CatCenter.app_nsmul`, `CategoryTheory.CatCenter.app_zsmul`,
  `CategoryTheory.CatCenter.app_natCast`, `CategoryTheory.CatCenter.app_intCast`,
  `CategoryTheory.CatCenter.app_sum`, `CategoryTheory.CatCenter.app_pow`: objectwise evaluation of
  ring and monoid operations on `CatCenter C`.
* `CategoryTheory.CatCenter.evalEndRingHom`, `CategoryTheory.CatCenter.evalEndRingHom_mem_center`,
  `CategoryTheory.CatCenter.evalCenterRingHom`: central endomorphism evaluation homomorphisms.
* `CategoryTheory.SingleObj.catCenterRingEquiv`, `CategoryTheory.SingleObj.catCenterCommRingEquiv`:
  ring equivalences `CatCenter (SingleObj R) ≃+* Subring.center R` and
  `CatCenter (SingleObj R) ≃+* R`.
* `CategoryTheory.CatCenter.prodFromFactors`, `CategoryTheory.CatCenter.prodRingEquiv_toRingHom`,
  `CategoryTheory.CatCenter.not_nonempty_ringEquiv_prod_discrete_pempty`: unconditional Cartesian
  product center ring homomorphism, compatibility with `CatCenter.prodRingEquiv`, and empty-factor
  sharpness witness (alongside re-exported `CatCenter.opRingEquiv`, `CatCenter.prodRingEquiv`, and
  `Equivalence.catCenterRingEquiv` from `PaperLib.CategoryTheory.Equivalence.Center`).
* `CategoryTheory.Mat_.diagEnd`, `CategoryTheory.Mat_.catCenterRingEquiv`: diagonal central matrix
  action and Morita invariance `CatCenter C ≃+* CatCenter (Mat_ C)`.
* `CategoryTheory.Idempotents.Karoubi.catCenterRingEquiv`: Morita invariance
  `CatCenter C ≃+* CatCenter (Idempotents.Karoubi C)`.
* `ModuleCat.catCenterRingEquiv`, `ModuleCat.catCenterCommRingEquiv`,
  `ModuleCat.instNontrivialCatCenterMatrixFinTwoInt`,
  `ModuleCat.injective_evalEndRingHom_matrix_fin_two_int`,
  `ModuleCat.not_surjective_evalEndRingHom_matrix_fin_two_int`,
  `ModuleCat.center_end_matrix_fin_two_int_ne_top`: center of `ModuleCat.{u} R` and noncommutative
  $2 \times 2$ integer matrix strictness witnesses.
-/

@[expose] public section

open Opposite TauCeti

universe v v₁ v₂ u u₁ u₂

namespace CategoryTheory

/-! ### 1. Commutative center ring and central endomorphism evaluation -/

namespace CatCenter

section Category

variable {C : Type u} [Category.{v} C]

/-- The categorical center `CatCenter C` of any category `C` is a commutative monoid under
natural-transformation composition. -/
instance instCommMonoidCatCenter : CommMonoid (CatCenter C) :=
  { (inferInstance : Monoid (CatCenter C)) with
    mul_comm := fun z₁ z₂ ↦ ext _ _ fun X ↦ by rw [mul_app' z₁ z₂, mul_app z₂ z₁] }

/-- Objectwise evaluation of natural powers `(z ^ n).app X` in `End X`. -/
@[simp, grind =]
theorem app_pow (z : CatCenter C) (n : ℕ) (X : C) :
    (z ^ n).app X = (End.of (z.app X) ^ n).asHom := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, mul_app', End.mul_asHom, ih]

/-- On an empty category `C`, the categorical center `CatCenter C` has a single element. -/
instance instSubsingletonOfIsEmpty [IsEmpty C] : Subsingleton (CatCenter C) where
  allEq z₁ z₂ := ext z₁ z₂ fun X ↦ isEmptyElim X

end Category

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- When `C` is preadditive, `CatCenter C` is a commutative ring extending its endomorphism ring
structure on `End (𝟭 C)`. -/
instance instCommRingCatCenter : CommRing (CatCenter C) :=
  { (inferInstance : Ring (CatCenter C)) with mul_comm := mul_comm }

/-- Objectwise evaluation of `ℕ`-scalar multiples `(n • z).app X`. -/
@[simp, grind =]
theorem app_nsmul (n : ℕ) (z : CatCenter C) (X : C) : (n • z).app X = n • z.app X := rfl

/-- Objectwise evaluation of `ℤ`-scalar multiples `(n • z).app X`. -/
@[simp, grind =]
theorem app_zsmul (n : ℤ) (z : CatCenter C) (X : C) : (n • z).app X = n • z.app X := rfl

/-- Objectwise evaluation of natural-number casts `(n : CatCenter C).app X`. -/
@[simp, grind =]
theorem app_natCast (n : ℕ) (X : C) : (n : CatCenter C).app X = n • 𝟙 X := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, succ_nsmul]

/-- Objectwise evaluation of integer casts `(n : CatCenter C).app X`. -/
@[simp, grind =]
theorem app_intCast (n : ℤ) (X : C) : (n : CatCenter C).app X = n • 𝟙 X := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp only [Int.cast_negSucc, app_neg, app_natCast, negSucc_zsmul]

/-- Objectwise evaluation of finite sums `(∑ i ∈ s, f i).app X`. -/
@[simp, grind =]
theorem app_sum {ι : Type*} (s : Finset ι) (f : ι → CatCenter C) (X : C) :
    (∑ i ∈ s, f i).app X = ∑ i ∈ s, (f i).app X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Evaluating central natural transformations at an object `X : C` defines a canonical ring
homomorphism `CatCenter C →+* End X`. -/
def evalEndRingHom (X : C) : CatCenter C →+* End X where
  toFun z := End.of (z.app X)
  map_one' := rfl
  map_mul' z₁ z₂ := End.ext (mul_app' z₁ z₂ X)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Explicit formula for `evalEndRingHom X` on `z : CatCenter C`. -/
theorem evalEndRingHom_def (X : C) (z : CatCenter C) :
    evalEndRingHom X z = End.of (z.app X) := rfl

/-- Underlying morphism of `evalEndRingHom X z` is the `X`-component `z.app X`. -/
@[simp, grind =]
theorem evalEndRingHom_apply_asHom (X : C) (z : CatCenter C) :
    (evalEndRingHom X z).asHom = z.app X := rfl

/-- For every `z : CatCenter C` and object `X : C`, the evaluated endomorphism `evalEndRingHom X z`
lies in the ring center `Subring.center (End X)`. -/
theorem evalEndRingHom_mem_center (z : CatCenter C) (X : C) :
    evalEndRingHom X z ∈ Subring.center (End X) := by
  rw [Subring.mem_center_iff]
  exact fun u ↦ End.ext (z.naturality u.asHom).symm

/-- Canonical ring homomorphism `CatCenter C →+* Subring.center (End X)` factoring
`evalEndRingHom X` through the center of the endomorphism ring of `X`. -/
def evalCenterRingHom (X : C) : CatCenter C →+* Subring.center (End X) :=
  (evalEndRingHom X).codRestrict (Subring.center (End X)) fun z ↦
    evalEndRingHom_mem_center z X

/-- Explicit subtype formula for `evalCenterRingHom X z`. -/
theorem evalCenterRingHom_def (X : C) (z : CatCenter C) :
    evalCenterRingHom X z = ⟨evalEndRingHom X z, evalEndRingHom_mem_center z X⟩ := rfl

/-- Coercing `evalCenterRingHom X z` to `End X` recovers `evalEndRingHom X z`. -/
@[simp, grind =]
theorem evalCenterRingHom_apply_coe (X : C) (z : CatCenter C) :
    (evalCenterRingHom X z : End X) = evalEndRingHom X z := rfl

/-- Underlying morphism of `(evalCenterRingHom X z : End X)`. -/
theorem evalCenterRingHom_apply_coe_asHom (X : C) (z : CatCenter C) :
    ((evalCenterRingHom X z : End X)).asHom = z.app X := rfl

end Preadditive

end CatCenter

/-! ### 2. Single-object, opposite, product, and equivalent preadditive categories -/

namespace SingleObj

/-- For any associative unital ring `R`, evaluating at the unique object `SingleObj.star R`
identifies the categorical center `CatCenter (SingleObj R)` with `Subring.center R`. -/
def catCenterRingEquiv (R : Type u) [Ring R] :
    CatCenter (SingleObj R) ≃+* Subring.center R where
  toFun z := ⟨z.app (SingleObj.star R), Subring.mem_center_iff.mpr fun r ↦
    (z.naturality (X := SingleObj.star R) (Y := SingleObj.star R) r).symm⟩
  invFun c := .of
    { app := fun _ ↦ c.val
      naturality := fun _ _ r ↦ (Subring.mem_center_iff.mp c.property r).symm }
  left_inv _ := CatCenter.ext _ _ fun ⟨⟩ ↦ rfl
  right_inv _ := rfl
  map_mul' z₁ z₂ := Subtype.ext (CatCenter.mul_app' z₁ z₂ (SingleObj.star R))
  map_add' _ _ := rfl

/-- Explicit subtype formula for `SingleObj.catCenterRingEquiv R`. -/
@[simp, grind =]
theorem catCenterRingEquiv_apply_coe {R : Type u} [Ring R] (z : CatCenter (SingleObj R)) :
    (catCenterRingEquiv R z : R) = z.app (SingleObj.star R) := rfl

/-- Evaluating `(SingleObj.catCenterRingEquiv R).symm c` at `X` yields `c.1`. -/
@[simp, grind =]
theorem catCenterRingEquiv_symm_apply_app {R : Type u} [Ring R] (c : Subring.center R)
    (X : SingleObj R) : ((catCenterRingEquiv R).symm c).app X = c.val := rfl

/-- When `R` is a commutative ring, evaluating at `SingleObj.star R` defines a canonical ring
isomorphism `CatCenter (SingleObj R) ≃+* R`. -/
def catCenterCommRingEquiv (R : Type u) [CommRing R] :
    CatCenter (SingleObj R) ≃+* R where
  toFun z := z.app (SingleObj.star R)
  invFun r := .of
    { app := fun _ ↦ r
      naturality := fun _ _ s ↦ show r * s = s * r from mul_comm r s }
  left_inv _ := CatCenter.ext _ _ fun ⟨⟩ ↦ rfl
  right_inv _ := rfl
  map_mul' z₁ z₂ := CatCenter.mul_app' z₁ z₂ (SingleObj.star R)
  map_add' _ _ := rfl

/-- Explicit formula for `SingleObj.catCenterCommRingEquiv R`. -/
@[simp, grind =]
theorem catCenterCommRingEquiv_apply {R : Type u} [CommRing R] (z : CatCenter (SingleObj R)) :
    catCenterCommRingEquiv R z = z.app (SingleObj.star R) := rfl

/-- Evaluating `(SingleObj.catCenterCommRingEquiv R).symm r` at `X` yields `r`. -/
@[simp, grind =]
theorem catCenterCommRingEquiv_symm_apply_app {R : Type u} [CommRing R] (r : R)
    (X : SingleObj R) : ((catCenterCommRingEquiv R).symm r).app X = r := rfl

/-- Over any nontrivial associative ring `R`, `CatCenter (SingleObj R)` is nontrivial. -/
instance instNontrivialCatCenter {R : Type u} [Ring R] [Nontrivial R] :
    Nontrivial (CatCenter (SingleObj R)) :=
  (catCenterRingEquiv R).toEquiv.nontrivial

end SingleObj

/-- Any discrete category on an empty index type carries a unique vacuous preadditive structure. -/
instance instPreadditiveDiscreteOfIsEmpty {α : Type u} [IsEmpty α] :
    Preadditive (Discrete α) where
  homGroup X := isEmptyElim X.as
  add_comp X := isEmptyElim X.as
  comp_add X := isEmptyElim X.as

namespace CatCenter

section Opposite

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Left-inverse identity `(opRingEquiv C).symm (opRingEquiv C z) = z`. -/
theorem opRingEquiv_symm_opRingEquiv (z : CatCenter C) :
    (opRingEquiv C).symm (opRingEquiv C z) = z :=
  (opRingEquiv C).symm_apply_apply z

/-- Evaluating `opRingEquiv C ((opRingEquiv C).symm w)` at `X : Cᵒᵖ` recovers `w.app X`. -/
theorem opRingEquiv_op_symm (w : CatCenter Cᵒᵖ) (X : Cᵒᵖ) :
    (opRingEquiv C ((opRingEquiv C).symm w)).app X = w.app X :=
  congrArg (fun u : CatCenter Cᵒᵖ ↦ u.app X) ((opRingEquiv C).apply_symm_apply w)

end Opposite

section ProductCoord

/-- For any central natural transformation `w : CatCenter (C × D)`, the first coordinate of
`w.app (X, Y)` is independent of `Y : D` whenever `D` has zero morphisms, by naturality along
`(𝟙 X, 0) : (X, Y₁) ⟶ (X, Y₂)`. -/
theorem app_fst_eq_of_prod {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [Limits.HasZeroMorphisms D]
    (w : CatCenter (C × D)) (X : C) (Y₁ Y₂ : D) :
    (w.app (X, Y₁)).1 = (w.app (X, Y₂)).1 := by
  have h := congrArg (fun p : (X, Y₁) ⟶ (X, Y₂) ↦ p.1)
    (w.naturality (X := (X, Y₁)) (Y := (X, Y₂)) (𝟙 X, 0))
  simpa using h.symm

/-- For any central natural transformation `w : CatCenter (C × D)`, the second coordinate of
`w.app (X, Y)` is independent of `X : C` whenever `C` has zero morphisms, by naturality along
`(0, 𝟙 Y) : (X₁, Y) ⟶ (X₂, Y)`. -/
theorem app_snd_eq_of_prod {C : Type u₁} [Category.{v₁} C] [Limits.HasZeroMorphisms C]
    {D : Type u₂} [Category.{v₂} D]
    (w : CatCenter (C × D)) (X₁ X₂ : C) (Y : D) :
    (w.app (X₁, Y)).2 = (w.app (X₂, Y)).2 := by
  have h := congrArg (fun p : (X₁, Y) ⟶ (X₂, Y) ↦ p.2)
    (w.naturality (X := (X₁, Y)) (Y := (X₂, Y)) (0, 𝟙 Y))
  simpa using h.symm

end ProductCoord

section Product

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D]

/-- Componentwise action `((z₁, z₂))_{(X, Y)} = ((z₁)_X, (z₂)_Y)` defines an unconditional canonical
ring homomorphism `CatCenter C × CatCenter D →+* CatCenter (C × D)`. -/
def prodFromFactors : CatCenter C × CatCenter D →+* CatCenter (C × D) where
  toFun p := .of
    { app := fun X ↦ (p.1.app X.1, p.2.app X.2)
      naturality := fun _ _ f ↦ Prod.ext (p.1.naturality f.1) (p.2.naturality f.2) }
  map_one' := ext _ _ fun _ ↦ rfl
  map_mul' _ _ := ext _ _ fun _ ↦ rfl
  map_zero' := ext _ _ fun _ ↦ rfl
  map_add' _ _ := ext _ _ fun _ ↦ rfl

variable {C D}

/-- Explicit component formula for `prodFromFactors C D`. -/
@[simp, grind =]
theorem prodFromFactors_apply_app (p : CatCenter C × CatCenter D) (X : C × D) :
    (prodFromFactors C D p).app X = (p.1.app X.1, p.2.app X.2) := rfl

/-- First coordinate of `(prodFromFactors C D p).app X`. -/
theorem prodFromFactors_apply_app_fst (p : CatCenter C × CatCenter D) (X : C × D) :
    ((prodFromFactors C D p).app X).1 = p.1.app X.1 := rfl

/-- Second coordinate of `(prodFromFactors C D p).app X`. -/
theorem prodFromFactors_apply_app_snd (p : CatCenter C × CatCenter D) (X : C × D) :
    ((prodFromFactors C D p).app X).2 = p.2.app X.2 := rfl

variable (C D) in
/-- Whenever `C` and `D` are nonempty preadditive categories, the ring homomorphism underlying
`CatCenter.prodRingEquiv C D` coincides with `prodFromFactors C D`. -/
@[simp]
theorem prodRingEquiv_toRingHom [Nonempty C] [Nonempty D] :
    (prodRingEquiv C D : CatCenter C × CatCenter D →+* CatCenter (C × D)) =
      prodFromFactors C D :=
  RingHom.ext fun p ↦ ext _ _ fun X ↦ by simp

/-- The product ring `CatCenter (SingleObj ℤ) × CatCenter (Discrete PEmpty.{1})` is nontrivial
even though the second factor is the zero ring. -/
theorem nontrivial_prod_singleObj_int_discrete_pempty :
    Nontrivial (CatCenter (SingleObj ℤ) × CatCenter (Discrete PEmpty.{1})) := inferInstance

/-- Sharpness of `[Nonempty C] [Nonempty D]` in `CatCenter.prodRingEquiv`: when the second factor is
the empty preadditive category `Discrete PEmpty.{1}`, `SingleObj ℤ × Discrete PEmpty.{1}` is empty
so its categorical center is subsingleton, whereas
`CatCenter (SingleObj ℤ) × CatCenter (Discrete PEmpty.{1})` is nontrivial, precluding any ring
isomorphism between them. -/
theorem not_nonempty_ringEquiv_prod_discrete_pempty :
    ¬ Nonempty
      (CatCenter (SingleObj ℤ × Discrete PEmpty.{1}) ≃+*
        CatCenter (SingleObj ℤ) × CatCenter (Discrete PEmpty.{1})) := by
  rintro ⟨e⟩
  have hn : Nontrivial (CatCenter (SingleObj ℤ × Discrete PEmpty.{1})) := e.toEquiv.nontrivial
  exact @false_of_nontrivial_of_subsingleton (CatCenter (SingleObj ℤ × Discrete PEmpty.{1})) hn _

end Product

end CatCenter

/-! ### 3. Morita envelope invariance: additive matrix envelope and Karoubi completion -/

namespace Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Diagonal endomorphism in `Mat_ C` induced by a central natural transformation `z : CatCenter C`
on a finite family `M : Mat_ C`. -/
noncomputable def diagEnd (z : CatCenter C) (M : Mat_ C) : M ⟶ M :=
  fun i j ↦
    @dite _ (i = j) (Classical.propDecidable (i = j))
      (fun h ↦ z.app (M.X i) ≫ eqToHom (congrArg M.X h)) (fun _ ↦ 0)

/-- Explicit matrix-entry formula for `Mat_.diagEnd z M` under `[DecidableEq M.ι]`. -/
theorem diagEnd_def (z : CatCenter C) (M : Mat_ C) [DecidableEq M.ι] (i j : M.ι) :
    diagEnd z M i j =
      if h : i = j then z.app (M.X i) ≫ eqToHom (congrArg M.X h) else 0 := by
  dsimp [diagEnd]
  by_cases h : i = j <;> simp [h]

/-- Diagonal `(i, i)` entry of `Mat_.diagEnd z M` is `z.app (M.X i)`. -/
@[simp, grind =]
theorem diagEnd_apply_self (z : CatCenter C) (M : Mat_ C) (i : M.ι) :
    diagEnd z M i i = z.app (M.X i) := by
  classical
  simp [diagEnd_def]

/-- Off-diagonal `(i, j)` entry of `Mat_.diagEnd z M` vanishes for `i ≠ j`. -/
@[simp, grind =]
theorem diagEnd_apply_of_ne (z : CatCenter C) (M : Mat_ C) {i j : M.ι} (h : i ≠ j) :
    diagEnd z M i j = 0 := by
  classical
  simp [diagEnd_def, h]

variable (C) in
/-- Morita invariance for the additive matrix envelope: extending `z : CatCenter C` to diagonal
matrices on finite families `M : Mat_ C` defines a canonical ring isomorphism
`CatCenter C ≃+* CatCenter (Mat_ C)` with inverse restricting along `Mat_.embedding C`. -/
noncomputable def catCenterRingEquiv : CatCenter C ≃+* CatCenter (Mat_ C) where
  toFun z := .of
    { app := fun M ↦ diagEnd z M
      naturality := fun M N f ↦
        hom_ext (M := M) (N := N) (f ≫ diagEnd z N) (diagEnd z M ≫ f) fun i j ↦ by
        rw [comp_apply, comp_apply, Finset.sum_eq_single j, Finset.sum_eq_single i]
        · rw [diagEnd_apply_self, diagEnd_apply_self]
          exact z.naturality (f i j)
        · exact fun k _ hk ↦ by rw [diagEnd_apply_of_ne z M (Ne.symm hk), Limits.zero_comp]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
        · exact fun k _ hk ↦ by rw [diagEnd_apply_of_ne z N hk, Limits.comp_zero]
        · exact fun hj ↦ absurd (Finset.mem_univ j) hj }
  invFun w := .of
    { app := fun X ↦ w.app ((embedding C).obj X) PUnit.unit PUnit.unit
      naturality := fun X Y f ↦ by
        have h : ∑ k : PUnit, f ≫ w.app ((embedding C).obj Y) k PUnit.unit =
            ∑ k : PUnit, w.app ((embedding C).obj X) PUnit.unit k ≫ f :=
          congrArg (fun g : (embedding C).obj X ⟶ (embedding C).obj Y ↦ g PUnit.unit PUnit.unit)
            (w.naturality ((embedding C).map f))
        rwa [Fintype.univ_punit, Finset.sum_singleton, Finset.sum_singleton] at h }
  left_inv z := CatCenter.ext _ _ fun X ↦ diagEnd_apply_self z ((embedding C).obj X) PUnit.unit
  right_inv w := CatCenter.ext _ _ fun M ↦ hom_ext (M := M) (N := M) _ _ fun i j ↦ by
    classical
    let E : Mat_ C := ⟨PUnit, fun _ ↦ M.X i⟩
    let inM : E ⟶ M := fun _ k ↦ if h : i = k then eqToHom (congrArg M.X h) else 0
    have hnat : (inM ≫ w.app M) PUnit.unit j = (w.app E ≫ inM) PUnit.unit j :=
      congrArg (fun g : E ⟶ M ↦ g PUnit.unit j) (w.naturality inM)
    rw [comp_apply, comp_apply, Finset.sum_eq_single i, Fintype.univ_punit,
      Finset.sum_singleton] at hnat
    · rw [show inM PUnit.unit i = 𝟙 (M.X i) from dite_eq_left rfl, Category.id_comp] at hnat
      change diagEnd _ M i j = w.app M i j
      rw [hnat, diagEnd_def]
      by_cases h : i = j
      · subst h
        rw [show inM PUnit.unit i = 𝟙 (M.X i) from dite_eq_left rfl]
        exact dite_eq_left rfl
      · rw [show inM PUnit.unit j = 0 from dite_eq_right h, Limits.comp_zero]
        exact dite_eq_right h
    · exact fun k _ hk ↦ by
        rw [show inM PUnit.unit k = 0 from dite_eq_right (Ne.symm hk), Limits.zero_comp]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  map_mul' z₁ z₂ := CatCenter.ext _ _ fun M ↦ hom_ext (M := M) (N := M) _ _ fun i j ↦ by
    change diagEnd (z₁ * z₂) M i j = (diagEnd z₂ M ≫ diagEnd z₁ M) i j
    rw [comp_apply, Finset.sum_eq_single i, diagEnd_apply_self]
    · by_cases h : i = j
      · subst h; simp [CatCenter.mul_app']
      · simp [h]
    · exact fun k _ hk ↦ by rw [diagEnd_apply_of_ne z₂ M (Ne.symm hk), Limits.zero_comp]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  map_add' z₁ z₂ := CatCenter.ext _ _ fun M ↦ hom_ext (M := M) (N := M) _ _ fun i j ↦ by
    change diagEnd (z₁ + z₂) M i j = diagEnd z₁ M i j + diagEnd z₂ M i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]

/-- Explicit matrix-entry formula for `Mat_.catCenterRingEquiv C z` under `[DecidableEq M.ι]`. -/
theorem catCenterRingEquiv_def (z : CatCenter C) (M : Mat_ C) [DecidableEq M.ι] (i j : M.ι) :
    (catCenterRingEquiv C z).app M i j =
      if h : i = j then z.app (M.X i) ≫ eqToHom (congrArg M.X h) else 0 :=
  diagEnd_def z M i j

/-- Diagonal `(i, i)` entry of `(Mat_.catCenterRingEquiv C z).app M` is `z.app (M.X i)`. -/
@[simp, grind =]
theorem catCenterRingEquiv_apply_app_self (z : CatCenter C) (M : Mat_ C) (i : M.ι) :
    (catCenterRingEquiv C z).app M i i = z.app (M.X i) :=
  diagEnd_apply_self z M i

/-- Off-diagonal `(i, j)` entry of `(Mat_.catCenterRingEquiv C z).app M` vanishes for `i ≠ j`. -/
@[simp, grind =]
theorem catCenterRingEquiv_apply_app_of_ne (z : CatCenter C) (M : Mat_ C) {i j : M.ι} (h : i ≠ j) :
    (catCenterRingEquiv C z).app M i j = 0 :=
  diagEnd_apply_of_ne z M h

/-- Evaluating `(Mat_.catCenterRingEquiv C).symm w` at `X` restricts along `Mat_.embedding C`. -/
@[simp, grind =]
theorem catCenterRingEquiv_symm_apply_app (w : CatCenter (Mat_ C)) (X : C) :
    ((catCenterRingEquiv C).symm w).app X =
      w.app ((embedding C).obj X) PUnit.unit PUnit.unit := rfl

end Mat_

namespace Idempotents.Karoubi

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable (C) in
/-- Morita invariance for the Karoubi idempotent completion: extending `z : CatCenter C` to act on
each idempotent object `P : Karoubi C` via `P.p ≫ z.app P.X` defines a canonical ring isomorphism
`CatCenter C ≃+* CatCenter (Karoubi C)` with inverse restricting along `Idempotents.toKaroubi C`. -/
def catCenterRingEquiv : CatCenter C ≃+* CatCenter (Karoubi C) where
  toFun z := .of
    { app := fun P ↦
        { f := P.p ≫ z.app P.X
          comm := by
            calc
              P.p ≫ (P.p ≫ z.app P.X) ≫ P.p
                = (P.p ≫ P.p) ≫ z.app P.X ≫ P.p := by simp only [Category.assoc]
              _ = P.p ≫ P.p ≫ z.app P.X := by rw [P.idem, ← z.naturality P.p]
              _ = (P.p ≫ P.p) ≫ z.app P.X := (Category.assoc _ _ _).symm
              _ = P.p ≫ z.app P.X := by rw [P.idem] }
      naturality := fun P Q g ↦ Hom.ext <| by
        change g.f ≫ Q.p ≫ z.app Q.X = (P.p ≫ z.app P.X) ≫ g.f
        calc
          g.f ≫ Q.p ≫ z.app Q.X = (g.f ≫ Q.p) ≫ z.app Q.X := (Category.assoc _ _ _).symm
          _ = g.f ≫ z.app Q.X := by rw [comp_p g]
          _ = (P.p ≫ g.f) ≫ z.app Q.X := by rw [p_comp g]
          _ = P.p ≫ g.f ≫ z.app Q.X := Category.assoc _ _ _
          _ = P.p ≫ z.app P.X ≫ g.f := by rw [z.naturality g.f]
          _ = (P.p ≫ z.app P.X) ≫ g.f := (Category.assoc _ _ _).symm }
  invFun w := .of
    { app := fun X ↦ (w.app ((toKaroubi C).obj X)).f
      naturality := fun _ _ g ↦ congrArg Hom.f (w.naturality ((toKaroubi C).map g)) }
  left_inv z := CatCenter.ext _ _ fun X ↦ Category.id_comp (z.app X)
  right_inv w := CatCenter.ext _ _ fun P ↦ Hom.ext <| by
    have hnat := congrArg Hom.f (w.naturality (decompId_i P))
    change P.p ≫ (w.app ((toKaroubi C).obj P.X)).f = (w.app P).f ≫ P.p at hnat
    rwa [comp_p (w.app P)] at hnat
  map_mul' z₁ z₂ := CatCenter.ext _ _ fun P ↦ Hom.ext <| by
    change P.p ≫ (z₁ * z₂).app P.X = (P.p ≫ z₂.app P.X) ≫ P.p ≫ z₁.app P.X
    calc
      P.p ≫ (z₁ * z₂).app P.X
        = P.p ≫ z₂.app P.X ≫ z₁.app P.X := by rw [CatCenter.mul_app']
      _ = (P.p ≫ P.p) ≫ z₂.app P.X ≫ z₁.app P.X := by rw [P.idem]
      _ = P.p ≫ (P.p ≫ z₂.app P.X) ≫ z₁.app P.X := by simp only [Category.assoc]
      _ = P.p ≫ (z₂.app P.X ≫ P.p) ≫ z₁.app P.X := by rw [← z₂.naturality P.p]
      _ = (P.p ≫ z₂.app P.X) ≫ P.p ≫ z₁.app P.X := by simp only [Category.assoc]
  map_add' z₁ z₂ := CatCenter.ext _ _ fun P ↦ Hom.ext <| by
    change P.p ≫ (z₁ + z₂).app P.X = P.p ≫ z₁.app P.X + P.p ≫ z₂.app P.X
    simp

/-- Explicit underlying-morphism formula for `Karoubi.catCenterRingEquiv C z` at `P`. -/
@[simp, grind =]
theorem catCenterRingEquiv_apply_app_f (z : CatCenter C) (P : Karoubi C) :
    ((catCenterRingEquiv C z).app P).f = P.p ≫ z.app P.X := rfl

/-- Evaluating `(Karoubi.catCenterRingEquiv C).symm w` at `X` restricts along `toKaroubi C`. -/
@[simp, grind =]
theorem catCenterRingEquiv_symm_apply_app (w : CatCenter (Karoubi C)) (X : C) :
    ((catCenterRingEquiv C).symm w).app X = (w.app ((toKaroubi C).obj X)).f := rfl

end Idempotents.Karoubi

end CategoryTheory

/-! ### 4. Center of the category of modules and noncommutative $2 \times 2$ matrix witness -/

namespace ModuleCat

open CategoryTheory

/-- For any associative unital ring `R : Type u`, evaluating a central natural transformation
`z : CatCenter (ModuleCat.{u} R)` at the regular module `ModuleCat.of R R` on `1 : R` defines a
canonical ring isomorphism `CatCenter (ModuleCat.{u} R) ≃+* Subring.center R`, whose inverse acts on
every left `R`-module `M` by left scalar multiplication `m ↦ c.1 • m`. -/
def catCenterRingEquiv (R : Type u) [Ring R] :
    CatCenter (ModuleCat.{u} R) ≃+* Subring.center R where
  toFun z := ⟨(z.app (ModuleCat.of R R)).hom 1, by
    rw [Subring.mem_center_iff]
    intro r
    let μ : ModuleCat.of R R ⟶ ModuleCat.of R R :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R R r)
    have hnat := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (z.naturality μ)) (1 : R)
    have h1 : (z.app (ModuleCat.of R R)).hom r = r * (z.app (ModuleCat.of R R)).hom 1 := by
      simpa using (z.app (ModuleCat.of R R)).hom.map_smul r (1 : R)
    simpa [μ, LinearMap.toSpanSingleton_apply, smul_eq_mul, h1] using hnat⟩
  invFun c := .of
    { app := fun M ↦ ModuleCat.ofHom
        { toFun := fun m ↦ c.val • m
          map_add' := fun m₁ m₂ ↦ smul_add c.val m₁ m₂
          map_smul' := fun r m ↦ by
            dsimp
            rw [smul_smul, smul_smul, Subring.mem_center_iff.mp c.property r] }
      naturality := fun _ _ f ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦
        (f.hom.map_smul c.val m).symm }
  left_inv z := CatCenter.ext _ _ fun M ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ by
    change (z.app (ModuleCat.of R R)).hom 1 • m = (z.app M).hom m
    let μ : ModuleCat.of R R ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
    have hnat := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (z.naturality μ)) (1 : R)
    simpa [μ, LinearMap.toSpanSingleton_apply] using hnat.symm
  right_inv c := Subtype.ext (mul_one c.val)
  map_mul' z₁ z₂ := Subtype.ext <| by
    change (z₁.app (ModuleCat.of R R)).hom ((z₂.app (ModuleCat.of R R)).hom 1) =
      (z₁.app (ModuleCat.of R R)).hom 1 * (z₂.app (ModuleCat.of R R)).hom 1
    let c₂ : R := (z₂.app (ModuleCat.of R R)).hom 1
    let μ : ModuleCat.of R R ⟶ ModuleCat.of R R :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R R c₂)
    have hnat := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (z₁.naturality μ)) (1 : R)
    simpa [μ, c₂, LinearMap.toSpanSingleton_apply, smul_eq_mul] using hnat
  map_add' _ _ := rfl

/-- Explicit subtype formula for `ModuleCat.catCenterRingEquiv R`. -/
@[simp, grind =]
theorem catCenterRingEquiv_apply_coe {R : Type u} [Ring R] (z : CatCenter (ModuleCat.{u} R)) :
    (catCenterRingEquiv R z : R) = (z.app (ModuleCat.of R R)).hom 1 := rfl

/-- Inverse evaluation of `ModuleCat.catCenterRingEquiv R` acts on `M` by scalar multiplication
by `c.1`. -/
@[simp, grind =]
theorem catCenterRingEquiv_symm_apply_app_hom_apply {R : Type u} [Ring R]
    (c : Subring.center R) (M : ModuleCat.{u} R) (m : M) :
    (((catCenterRingEquiv R).symm c).app M).hom m = c.val • m := rfl

/-- Over a commutative ring `R : Type u`, evaluating at `1 : R` on `ModuleCat.of R R` defines a
canonical ring isomorphism `CatCenter (ModuleCat.{u} R) ≃+* R`. -/
def catCenterCommRingEquiv (R : Type u) [CommRing R] :
    CatCenter (ModuleCat.{u} R) ≃+* R where
  toFun z := (z.app (ModuleCat.of R R)).hom 1
  invFun r := (catCenterRingEquiv R).symm ⟨r, Subring.mem_center_iff.mpr fun s ↦ mul_comm s r⟩
  left_inv z := (catCenterRingEquiv R).symm_apply_apply z
  right_inv r := mul_one r
  map_mul' z₁ z₂ := congrArg Subtype.val ((catCenterRingEquiv R).map_mul z₁ z₂)
  map_add' _ _ := rfl

/-- Explicit formula for `ModuleCat.catCenterCommRingEquiv R`. -/
@[simp, grind =]
theorem catCenterCommRingEquiv_apply {R : Type u} [CommRing R] (z : CatCenter (ModuleCat.{u} R)) :
    catCenterCommRingEquiv R z = (z.app (ModuleCat.of R R)).hom 1 := rfl

/-- Inverse evaluation of `ModuleCat.catCenterCommRingEquiv R` acts on `M` by scalar multiplication
by `r`. -/
@[simp, grind =]
theorem catCenterCommRingEquiv_symm_apply_app_hom_apply {R : Type u} [CommRing R]
    (r : R) (M : ModuleCat.{u} R) (m : M) :
    (((catCenterCommRingEquiv R).symm r).app M).hom m = r • m := rfl

/-- Over the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`, the categorical center of
`ModuleCat.{0} (Matrix (Fin 2) (Fin 2) ℤ)` is nontrivial. -/
scoped instance instNontrivialCatCenterMatrixFinTwoInt :
    Nontrivial (CatCenter (ModuleCat.{0} (Matrix (Fin 2) (Fin 2) ℤ))) :=
  (catCenterRingEquiv (Matrix (Fin 2) (Fin 2) ℤ)).toEquiv.nontrivial

/-- Evaluating central natural transformations at the regular module over
`Matrix (Fin 2) (Fin 2) ℤ` is injective. -/
theorem injective_evalEndRingHom_matrix_fin_two_int :
    Function.Injective
      (CatCenter.evalEndRingHom
        (ModuleCat.of (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ))) := by
  intro z₁ z₂ h
  apply (catCenterRingEquiv (Matrix (Fin 2) (Fin 2) ℤ)).injective
  ext i j
  have hhom := congrArg End.asHom h
  exact congr_fun (congr_fun (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hhom) 1) i) j

private def rightMulEndMatrixFinTwoInt (A : Matrix (Fin 2) (Fin 2) ℤ) :
    End (ModuleCat.of (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)) :=
  End.of (ModuleCat.ofHom
    (LinearMap.toSpanSingleton (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) A))

/-- For `R = Matrix (Fin 2) (Fin 2) ℤ`, the center of `End (ModuleCat.of R R)` is a proper subring
of `End (ModuleCat.of R R)`. -/
theorem center_end_matrix_fin_two_int_ne_top :
    Subring.center
      (End (ModuleCat.of (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ))) ≠ ⊤ := by
  intro htop
  let E00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  have hmem : rightMulEndMatrixFinTwoInt E00 ∈ Subring.center
      (End (ModuleCat.of (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ))) :=
    htop ▸ Subring.mem_top _
  have hcomm := Subring.mem_center_iff.mp hmem (rightMulEndMatrixFinTwoInt E01)
  have heval := congr_fun (congr_fun
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (congrArg End.asHom hcomm)) 1) 0) 1
  change (1 * E00 * E01 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 =
    (1 * E01 * E00 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 at heval
  rw [one_mul, one_mul] at heval
  have hl : (E00 * E01) 0 1 = 1 := by simp [E00, E01, Matrix.mul_apply, Matrix.single]
  have hr : (E01 * E00) 0 1 = 0 := by simp [E00, E01, Matrix.mul_apply, Matrix.single]
  omega

/-- Over `R = Matrix (Fin 2) (Fin 2) ℤ`, the central evaluation homomorphism
`CatCenter.evalEndRingHom (ModuleCat.of R R)` is not surjective onto `End (ModuleCat.of R R)`. -/
theorem not_surjective_evalEndRingHom_matrix_fin_two_int :
    ¬ Function.Surjective
      (CatCenter.evalEndRingHom
        (ModuleCat.of (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ))) := by
  intro hsurj
  apply center_end_matrix_fin_two_int_ne_top
  rw [eq_top_iff]
  intro u _
  obtain ⟨z, rfl⟩ := hsurj u
  exact CatCenter.evalEndRingHom_mem_center z _

end ModuleCat
