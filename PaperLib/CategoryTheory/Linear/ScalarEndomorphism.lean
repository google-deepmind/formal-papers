module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.CategoryTheory.Linear.Conj
public import TauCeti.CategoryTheory.Linear.FullyFaithful

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Scalar Endomorphisms and Simplicity Criteria in Linear Categories

In a `k`-linear preadditive category `C` over a semiring `k`, scalar multiplication of the identity
morphism `𝟙 E` of an object `E : C` defines the canonical `k`-linear map
`LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E) : k →ₗ[k] (E ⟶ E)` sending `c ↦ c • 𝟙 E`. Bijectivity of
this map expresses that every endomorphism of `E` is a unique scalar multiple of `𝟙 E` (often
called Schur simplicity or brick simplicity).

This module develops the general theory of scalar endomorphisms, functorial and duality invariance,
endomorphism `k`-algebra equivalences and composition pairings over commutative semirings,
biproduct obstructions, indecomposability criteria, division-ring dimension characterizations, and
concrete witnesses in `ModuleCat.{u} k`:

* Over any semiring `k`, bijectivity of `c ↦ c • 𝟙 E` promotes to the `k`-linear equivalence
  `CategoryTheory.toSpanSingletonIdLinearEquiv : k ≃ₗ[k] (E ⟶ E)`. Conjugation along an isomorphism
  `e : E ≅ E'`, application of an additive `k`-linear functor `F : C ⥤ D`, and passage to the
  opposite category `Cᵒᵖ` intertwine the canonical scalar maps and preserve or reflect injectivity,
  surjectivity, and bijectivity according to faithfulness and fullness.
* Over any commutative semiring `k`, `CategoryTheory.End.linearEquiv` identifies `algebraMap k
  (End E)` with `c ↦ c • 𝟙 E`, so bijectivity promotes to the canonical `k`-algebra equivalence
  `CategoryTheory.scalarEndAlgEquiv : End E ≃ₐ[k] k` (intertwining `CategoryTheory.Iso.conjAlgEquiv`
  and `CategoryTheory.Functor.mapEndAlgHom`) and induces the `k`-bilinear composition pairing
  `CategoryTheory.scalarHomPairing : (E ⟶ X) →ₗ[k] (X ⟶ E) →ₗ[k] k` generalizing
  `TauCeti.endAlgEquivOfSimple` and `TauCeti.homPairing` beyond simple objects over algebraically
  closed fields.
* Injectivity of `c ↦ c • 𝟙 E` over a nontrivial semiring forces `𝟙 E ≠ 0` and `¬ IsZero E`; on any
  nonzero object `E`, the self-biproduct `E ⊞ E` never has surjective scalar endomorphism map;
  bijectivity over a nontrivial semiring with only trivial idempotents (in particular any domain)
  forces triviality of idempotent endomorphisms and `CategoryTheory.Indecomposable E`; and over a
  division ring `k`, bijectivity is equivalent both to `Module.finrank k (E ⟶ E) = 1` and to
  `Nonempty ((E ⟶ E) ≃ₗ[k] k)`.
* In `ModuleCat.{u} k` over a commutative ring `k`, the rank-one free module `ModuleCat.of k k`
  carries explicit constructive `k`-linear and `k`-algebra equivalences
  `ModuleCat.selfEndLinearEquiv` and `ModuleCat.selfEndAlgEquiv` via evaluation at `1 : k` (agreeing
  with `CategoryTheory.toSpanSingletonIdLinearEquiv` and `CategoryTheory.scalarEndAlgEquiv`),
  whereas the rank-two free module `ModuleCat.of k (k × k)` has injective scalar endomorphism map
  that fails surjectivity and bijectivity whenever `[Nontrivial k]`.

## Main declarations

* `CategoryTheory.toSpanSingletonIdLinearEquiv`: canonical `k`-linear equivalence
  `k ≃ₗ[k] (E ⟶ E)` induced by `c ↦ c • 𝟙 E` when bijective.
* `CategoryTheory.Iso.homCongr_comp_toSpanSingleton_id`,
  `CategoryTheory.Iso.bijective_toSpanSingleton_id_iff`,
  `CategoryTheory.Iso.toSpanSingletonIdLinearEquiv_trans_homCongr`,
  `CategoryTheory.Iso.homCongr_trans_toSpanSingletonIdLinearEquiv_symm`,
  `CategoryTheory.Iso.conjAlgEquiv_trans_scalarEndAlgEquiv`: conjugation invariance of scalar
  endomorphisms along `e : E ≅ E'`.
* `CategoryTheory.Functor.mapLinearMap_comp_toSpanSingleton_id`,
  `CategoryTheory.Functor.injective_toSpanSingleton_id_of_obj`,
  `CategoryTheory.Functor.injective_toSpanSingleton_id_obj_iff_of_bijective`,
  `CategoryTheory.Functor.surjective_toSpanSingleton_id_obj_iff_of_bijective`,
  `CategoryTheory.Functor.bijective_toSpanSingleton_id_obj_iff`,
  `CategoryTheory.Functor.toSpanSingletonIdLinearEquiv_trans_homLinearEquiv`,
  `CategoryTheory.Functor.scalarEndAlgEquiv_comp_mapEndAlgHom`: intertwining of scalar
  endomorphisms along additive `k`-linear functors `F : C ⥤ D`.
* `CategoryTheory.injective_toSpanSingleton_id_op_iff`,
  `CategoryTheory.surjective_toSpanSingleton_id_op_iff`,
  `CategoryTheory.bijective_toSpanSingleton_id_op_iff`,
  `CategoryTheory.toSpanSingletonIdLinearEquiv_op_apply`: invariance under `Cᵒᵖ` duality.
* `CategoryTheory.scalarEndAlgEquiv`: canonical `k`-algebra equivalence `End E ≃ₐ[k] k` inverse to
  `Algebra.ofId k (End E)` when `c ↦ c • 𝟙 E` is bijective over a commutative semiring `k`.
* `CategoryTheory.scalarHomPairing`: canonical `k`-bilinear composition pairing
  `(E ⟶ X) →ₗ[k] (X ⟶ E) →ₗ[k] k` characterized by `scalarHomPairing h X f g • 𝟙 E = f ≫ g`.
* `CategoryTheory.not_surjective_toSpanSingleton_id_biprod_self`,
  `CategoryTheory.idempotent_eq_zero_or_id_of_bijective_toSpanSingleton_id`,
  `CategoryTheory.indecomposable_of_bijective_toSpanSingleton_id`,
  `CategoryTheory.indecomposable_of_bijective_toSpanSingleton_id_of_isDomain`: self-biproduct
  obstruction, idempotent rigidity, and indecomposability criteria.
* `CategoryTheory.bijective_toSpanSingleton_id_iff_finrank_eq_one`,
  `CategoryTheory.bijective_toSpanSingleton_id_iff_nonempty_linearEquiv`: division-ring dimension
  and linear-equivalence characterizations.
* `ModuleCat.selfEndLinearEquiv`, `ModuleCat.selfEndAlgEquiv`,
  `ModuleCat.selfEndLinearEquiv_eq_toSpanSingletonIdLinearEquiv`,
  `ModuleCat.selfEndAlgEquiv_eq_scalarEndAlgEquiv`,
  `ModuleCat.injective_toSpanSingleton_id_prod_self`,
  `ModuleCat.not_surjective_toSpanSingleton_id_prod_self`, `ModuleCat.finrank_end_self`: concrete
  constructive equivalences and positive/negative witnesses in `ModuleCat.{u} k`.

## References

* Linus Hamann, *Compatibility of the Fargues-Scholze and Gan-Takeda Local Langlands*,
  arXiv:2109.01210 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe w v v' u u'

section Semiring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- Let `C` be a `k`-linear preadditive category over a semiring `k`, and let `E : C` be an object
whose canonical scalar map `c ↦ c • 𝟙 E` from `k` to `E ⟶ E` is bijective. This promotes
`LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)` to a `k`-linear equivalence `k ≃ₗ[k] (E ⟶ E)`. -/
noncomputable def toSpanSingletonIdLinearEquiv {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    k ≃ₗ[k] (E ⟶ E) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) h

/-- Definitional unfolding of `CategoryTheory.toSpanSingletonIdLinearEquiv` as
`LinearEquiv.ofBijective` applied to `LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)`. -/
theorem toSpanSingletonIdLinearEquiv_def {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    toSpanSingletonIdLinearEquiv h =
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) h :=
  rfl

/-- In a `k`-linear preadditive category over a semiring `k`, evaluating
`CategoryTheory.toSpanSingletonIdLinearEquiv` at `c : k` yields `c • 𝟙 E`. -/
@[simp, grind =]
theorem toSpanSingletonIdLinearEquiv_apply {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (c : k) :
    toSpanSingletonIdLinearEquiv h c = c • 𝟙 E :=
  rfl

/-- In a `k`-linear preadditive category over a semiring `k`, applying the inverse of
`CategoryTheory.toSpanSingletonIdLinearEquiv` to `c • 𝟙 E` recovers `c`. -/
theorem toSpanSingletonIdLinearEquiv_symm_smul_id {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (c : k) :
    (toSpanSingletonIdLinearEquiv h).symm (c • 𝟙 E) = c :=
  (toSpanSingletonIdLinearEquiv h).symm_apply_apply c

/-- In a `k`-linear preadditive category over a semiring `k`, applying the inverse of
`CategoryTheory.toSpanSingletonIdLinearEquiv` to `𝟙 E` yields `1`. -/
@[simp, grind =]
theorem toSpanSingletonIdLinearEquiv_symm_id {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    (toSpanSingletonIdLinearEquiv h).symm (𝟙 E) = 1 := by
  simpa using toSpanSingletonIdLinearEquiv_symm_smul_id h (1 : k)

/-- In a `k`-linear preadditive category over a semiring `k`, scaling `𝟙 E` by the inverse image of
`f : E ⟶ E` under `CategoryTheory.toSpanSingletonIdLinearEquiv` recovers `f`. -/
@[simp, grind =]
theorem toSpanSingletonIdLinearEquiv_symm_apply_smul_id {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (f : E ⟶ E) :
    (toSpanSingletonIdLinearEquiv h).symm f • 𝟙 E = f :=
  (toSpanSingletonIdLinearEquiv h).apply_symm_apply f

/-- In a `k`-linear preadditive category over a semiring `k`, the inverse of
`CategoryTheory.toSpanSingletonIdLinearEquiv` maps `f : E ⟶ E` to `c : k` if and only if
`f = c • 𝟙 E`. -/
theorem toSpanSingletonIdLinearEquiv_symm_eq_iff {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (f : E ⟶ E) (c : k) :
    (toSpanSingletonIdLinearEquiv h).symm f = c ↔ f = c • 𝟙 E := by
  rw [LinearEquiv.symm_apply_eq, toSpanSingletonIdLinearEquiv_apply]

/-- Conjugating a scalar endomorphism `c • 𝟙 E` along an isomorphism `e : E ≅ E'` in a `k`-linear
preadditive category over a semiring `k` yields `c • 𝟙 E'`. -/
theorem Iso.conj_smul_id {E E' : C} (e : E ≅ E') (c : k) :
    e.inv ≫ (c • 𝟙 E) ≫ e.hom = c • 𝟙 E' := by
  simp

variable (k) in
/-- Any isomorphism `e : E ≅ E'` in a `k`-linear preadditive category over a semiring `k`
intertwines the canonical scalar maps `c ↦ c • 𝟙 E` and `c ↦ c • 𝟙 E'` via
`CategoryTheory.Linear.homCongr`. -/
theorem Iso.homCongr_comp_toSpanSingleton_id {E E' : C} (e : E ≅ E') :
    (Linear.homCongr k e e).toLinearMap.comp (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) =
      LinearMap.toSpanSingleton k (E' ⟶ E') (𝟙 E') := by
  ext
  simp [Linear.homCongr_apply]

variable (k) in
/-- Along an isomorphism `e : E ≅ E'` in a `k`-linear preadditive category over a semiring `k`,
the canonical scalar map `c ↦ c • 𝟙 E` is injective if and only if `c ↦ c • 𝟙 E'` is injective. -/
theorem Iso.injective_toSpanSingleton_id_iff {E E' : C} (e : E ≅ E') :
    Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ↔
      Function.Injective (LinearMap.toSpanSingleton k (E' ⟶ E') (𝟙 E')) := by
  rw [← e.homCongr_comp_toSpanSingleton_id k, LinearMap.coe_comp]
  exact ((Linear.homCongr k e e).toEquiv.comp_injective _).symm

variable (k) in
/-- Along an isomorphism `e : E ≅ E'` in a `k`-linear preadditive category over a semiring `k`,
the canonical scalar map `c ↦ c • 𝟙 E` is surjective if and only if `c ↦ c • 𝟙 E'` is surjective.
-/
theorem Iso.surjective_toSpanSingleton_id_iff {E E' : C} (e : E ≅ E') :
    Function.Surjective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ↔
      Function.Surjective (LinearMap.toSpanSingleton k (E' ⟶ E') (𝟙 E')) := by
  rw [← e.homCongr_comp_toSpanSingleton_id k, LinearMap.coe_comp]
  exact ((Linear.homCongr k e e).toEquiv.comp_surjective _).symm

variable (k) in
/-- Along an isomorphism `e : E ≅ E'` in a `k`-linear preadditive category over a semiring `k`,
the canonical scalar map `c ↦ c • 𝟙 E` is bijective if and only if `c ↦ c • 𝟙 E'` is bijective. -/
theorem Iso.bijective_toSpanSingleton_id_iff {E E' : C} (e : E ≅ E') :
    Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ↔
      Function.Bijective (LinearMap.toSpanSingleton k (E' ⟶ E') (𝟙 E')) := by
  rw [← e.homCongr_comp_toSpanSingleton_id k, LinearMap.coe_comp]
  exact ((Linear.homCongr k e e).bijective.of_comp_iff' _).symm

/-- Conjugation by `e : E ≅ E'` via `CategoryTheory.Linear.homCongr` intertwines the scalar
endomorphism `k`-linear equivalences `CategoryTheory.toSpanSingletonIdLinearEquiv` on `E` and `E'`
over a semiring `k`. -/
theorem Iso.toSpanSingletonIdLinearEquiv_trans_homCongr {E E' : C} (e : E ≅ E')
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    toSpanSingletonIdLinearEquiv h ≪≫ₗ Linear.homCongr k e e =
      toSpanSingletonIdLinearEquiv ((e.bijective_toSpanSingleton_id_iff k).mp h) := by
  ext
  simp [Linear.homCongr_apply]

/-- Precomposing the inverse of `CategoryTheory.toSpanSingletonIdLinearEquiv` on `E'` with
`CategoryTheory.Linear.homCongr k e e` along `e : E ≅ E'` recovers the inverse on `E`. -/
theorem Iso.homCongr_trans_toSpanSingletonIdLinearEquiv_symm {E E' : C} (e : E ≅ E')
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    Linear.homCongr k e e ≪≫ₗ
        (toSpanSingletonIdLinearEquiv ((e.bijective_toSpanSingleton_id_iff k).mp h)).symm =
      (toSpanSingletonIdLinearEquiv h).symm := by
  rw [← e.toSpanSingletonIdLinearEquiv_trans_homCongr h]
  ext f
  simp

section Functor

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear k D]

variable (k) in
/-- Any additive `k`-linear functor `F : C ⥤ D` over a semiring `k` intertwines the canonical
scalar maps on `E` and `F.obj E` via `F.mapLinearMap k`. -/
theorem Functor.mapLinearMap_comp_toSpanSingleton_id (F : C ⥤ D) [F.Additive] [F.Linear k]
    (E : C) :
    (F.mapLinearMap k).comp (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) =
      LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E)) := by
  ext
  simp

/-- For any additive `k`-linear functor `F : C ⥤ D` over a semiring `k`, if the canonical scalar
map on `F.obj E` is injective, then the canonical scalar map on `E` is injective. -/
theorem Functor.injective_toSpanSingleton_id_of_obj (F : C ⥤ D) [F.Additive] [F.Linear k] {E : C}
    (h : Function.Injective
      (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E)))) :
    Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← F.mapLinearMap_comp_toSpanSingleton_id k E, LinearMap.coe_comp] at h
  exact h.of_comp

variable (k) in
/-- For an additive `k`-linear functor `F : C ⥤ D` over a semiring `k` that is injective on
endomorphisms `E ⟶ E`, the canonical scalar map on `F.obj E` is injective if and only if the
canonical scalar map on `E` is injective. -/
theorem Functor.injective_toSpanSingleton_id_obj_iff_of_injective (F : C ⥤ D) [F.Additive]
    [F.Linear k] {E : C} (hF : Function.Injective (F.map : (E ⟶ E) → (F.obj E ⟶ F.obj E))) :
    Function.Injective (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E))) ↔
      Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← F.mapLinearMap_comp_toSpanSingleton_id k E, LinearMap.coe_comp]
  exact hF.of_comp_iff _

variable (k) in
/-- For a faithful additive `k`-linear functor `F : C ⥤ D` over a semiring `k`, the canonical
scalar map on `F.obj E` is injective if and only if the canonical scalar map on `E` is injective.
-/
theorem Functor.injective_toSpanSingleton_id_obj_iff (F : C ⥤ D) [F.Additive] [F.Linear k]
    [F.Faithful] (E : C) :
    Function.Injective (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E))) ↔
      Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) :=
  F.injective_toSpanSingleton_id_obj_iff_of_injective k F.map_injective

variable (k) in
/-- For an additive `k`-linear functor `F : C ⥤ D` over a semiring `k` that is bijective on
endomorphisms `E ⟶ E`, the canonical scalar map on `F.obj E` is injective if and only if the
canonical scalar map on `E` is injective. -/
theorem Functor.injective_toSpanSingleton_id_obj_iff_of_bijective (F : C ⥤ D) [F.Additive]
    [F.Linear k] {E : C} (hF : Function.Bijective (F.map : (E ⟶ E) → (F.obj E ⟶ F.obj E))) :
    Function.Injective (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E))) ↔
      Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) :=
  F.injective_toSpanSingleton_id_obj_iff_of_injective k hF.injective

/-- A full additive `k`-linear functor `F : C ⥤ D` over a semiring `k` preserves surjectivity of
the canonical scalar map from `E` to `F.obj E`. -/
theorem Functor.surjective_toSpanSingleton_id_obj_of_full (F : C ⥤ D) [F.Additive] [F.Linear k]
    [F.Full] {E : C}
    (h : Function.Surjective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    Function.Surjective (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E))) := by
  rw [← F.mapLinearMap_comp_toSpanSingleton_id k E, LinearMap.coe_comp]
  exact F.map_surjective.comp h

variable (k) in
/-- For an additive `k`-linear functor `F : C ⥤ D` over a semiring `k` that is bijective on
endomorphisms `E ⟶ E`, the canonical scalar map on `F.obj E` is surjective if and only if the
canonical scalar map on `E` is surjective. -/
theorem Functor.surjective_toSpanSingleton_id_obj_iff_of_bijective (F : C ⥤ D) [F.Additive]
    [F.Linear k] {E : C} (hF : Function.Bijective (F.map : (E ⟶ E) → (F.obj E ⟶ F.obj E))) :
    Function.Surjective (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E))) ↔
      Function.Surjective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← F.mapLinearMap_comp_toSpanSingleton_id k E, LinearMap.coe_comp]
  exact (Equiv.ofBijective _ hF).comp_surjective _

variable (k) in
/-- For a fully faithful additive `k`-linear functor `F : C ⥤ D` over a semiring `k`, the canonical
scalar map on `F.obj E` is surjective if and only if the canonical scalar map on `E` is surjective.
-/
theorem Functor.surjective_toSpanSingleton_id_obj_iff (F : C ⥤ D) [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] (E : C) :
    Function.Surjective (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E))) ↔
      Function.Surjective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) :=
  F.surjective_toSpanSingleton_id_obj_iff_of_bijective k ⟨F.map_injective, F.map_surjective⟩

variable (k) in
/-- For an additive `k`-linear functor `F : C ⥤ D` over a semiring `k` that is bijective on
endomorphisms `E ⟶ E`, the canonical scalar map on `F.obj E` is bijective if and only if the
canonical scalar map on `E` is bijective. -/
theorem Functor.bijective_toSpanSingleton_id_obj_iff_of_bijective (F : C ⥤ D) [F.Additive]
    [F.Linear k] {E : C} (hF : Function.Bijective (F.map : (E ⟶ E) → (F.obj E ⟶ F.obj E))) :
    Function.Bijective (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E))) ↔
      Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← F.mapLinearMap_comp_toSpanSingleton_id k E, LinearMap.coe_comp]
  exact hF.of_comp_iff' _

variable (k) in
/-- For a fully faithful additive `k`-linear functor `F : C ⥤ D` over a semiring `k`, the canonical
scalar map on `F.obj E` is bijective if and only if the canonical scalar map on `E` is bijective.
-/
theorem Functor.bijective_toSpanSingleton_id_obj_iff (F : C ⥤ D) [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] (E : C) :
    Function.Bijective (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E))) ↔
      Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) :=
  F.bijective_toSpanSingleton_id_obj_iff_of_bijective k ⟨F.map_injective, F.map_surjective⟩

/-- A fully faithful additive `k`-linear functor `F : C ⥤ D` over a semiring `k` intertwines
`CategoryTheory.toSpanSingletonIdLinearEquiv` on `E` and `F.obj E` via
`CategoryTheory.Functor.homLinearEquiv`. -/
theorem Functor.toSpanSingletonIdLinearEquiv_trans_homLinearEquiv (F : C ⥤ D) [F.Additive]
    [F.Linear k] [F.Full] [F.Faithful] {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    toSpanSingletonIdLinearEquiv h ≪≫ₗ F.homLinearEquiv k E E =
      toSpanSingletonIdLinearEquiv ((F.bijective_toSpanSingleton_id_obj_iff k E).mpr h) := by
  ext
  simp

/-- For a fully faithful additive `k`-linear functor `F : C ⥤ D` over a semiring `k`, precomposing
the inverse of `CategoryTheory.toSpanSingletonIdLinearEquiv` on `F.obj E` with
`F.homLinearEquiv k E E` recovers the inverse on `E`. -/
theorem Functor.homLinearEquiv_trans_toSpanSingletonIdLinearEquiv_symm (F : C ⥤ D) [F.Additive]
    [F.Linear k] [F.Full] [F.Faithful] {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    F.homLinearEquiv k E E ≪≫ₗ
        (toSpanSingletonIdLinearEquiv ((F.bijective_toSpanSingleton_id_obj_iff k E).mpr h)).symm =
      (toSpanSingletonIdLinearEquiv h).symm := by
  rw [← F.toSpanSingletonIdLinearEquiv_trans_homLinearEquiv h]
  ext f
  simp

end Functor

variable (k) in
private lemma opEquiv_comp_toSpanSingleton_id (E : C) :
    opEquiv (Opposite.op E) (Opposite.op E) ∘
        LinearMap.toSpanSingleton k (Opposite.op E ⟶ Opposite.op E) (𝟙 (Opposite.op E)) =
      LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E) :=
  rfl

variable (k) in
/-- In a `k`-linear preadditive category `C` over a semiring `k`, the canonical scalar map on
`Opposite.op E` in `Cᵒᵖ` is injective if and only if the canonical scalar map on `E` is injective.
-/
theorem injective_toSpanSingleton_id_op_iff (E : C) :
    Function.Injective
        (LinearMap.toSpanSingleton k (Opposite.op E ⟶ Opposite.op E) (𝟙 (Opposite.op E))) ↔
      Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← opEquiv_comp_toSpanSingleton_id k E]
  exact ((opEquiv (Opposite.op E) (Opposite.op E)).comp_injective _).symm

variable (k) in
/-- In a `k`-linear preadditive category `C` over a semiring `k`, the canonical scalar map on
`Opposite.op E` in `Cᵒᵖ` is surjective if and only if the canonical scalar map on `E` is
surjective. -/
theorem surjective_toSpanSingleton_id_op_iff (E : C) :
    Function.Surjective
        (LinearMap.toSpanSingleton k (Opposite.op E ⟶ Opposite.op E) (𝟙 (Opposite.op E))) ↔
      Function.Surjective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← opEquiv_comp_toSpanSingleton_id k E]
  exact ((opEquiv (Opposite.op E) (Opposite.op E)).comp_surjective _).symm

variable (k) in
/-- In a `k`-linear preadditive category `C` over a semiring `k`, the canonical scalar map on
`Opposite.op E` in `Cᵒᵖ` is bijective if and only if the canonical scalar map on `E` is bijective.
-/
theorem bijective_toSpanSingleton_id_op_iff (E : C) :
    Function.Bijective
        (LinearMap.toSpanSingleton k (Opposite.op E ⟶ Opposite.op E) (𝟙 (Opposite.op E))) ↔
      Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← opEquiv_comp_toSpanSingleton_id k E]
  exact ((opEquiv (Opposite.op E) (Opposite.op E)).bijective.of_comp_iff' _).symm

/-- Evaluating `CategoryTheory.toSpanSingletonIdLinearEquiv` on `Opposite.op E` in `Cᵒᵖ` at `c : k`
agrees with applying `Quiver.Hom.op` to `toSpanSingletonIdLinearEquiv h c`. -/
theorem toSpanSingletonIdLinearEquiv_op_apply {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (c : k) :
    toSpanSingletonIdLinearEquiv ((bijective_toSpanSingleton_id_op_iff k E).mpr h) c =
      (toSpanSingletonIdLinearEquiv h c).op :=
  rfl

end Semiring

section CommSemiring

variable {k : Type w} [CommSemiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

variable (k) in
/-- Over a commutative semiring `k`, postcomposing `Algebra.linearMap k (End E)` with
`CategoryTheory.End.linearEquiv` recovers the canonical scalar map
`LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)`. -/
theorem endLinearEquiv_comp_algebraLinearMap (E : C) :
    End.linearEquiv.toLinearMap.comp (Algebra.linearMap k (End E)) =
      LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E) := by
  ext
  simp [Algebra.linearMap_apply]

variable (k) in
/-- Over a commutative semiring `k`, `algebraMap k (End E)` is injective if and only if the
canonical scalar map `LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)` is injective. -/
theorem injective_algebraMap_end_iff (E : C) :
    Function.Injective (algebraMap k (End E)) ↔
      Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← endLinearEquiv_comp_algebraLinearMap k E, LinearMap.coe_comp]
  exact ((End.linearEquiv (R := k)).toEquiv.comp_injective _).symm

variable (k) in
/-- Over a commutative semiring `k`, `algebraMap k (End E)` is surjective if and only if the
canonical scalar map `LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)` is surjective. -/
theorem surjective_algebraMap_end_iff (E : C) :
    Function.Surjective (algebraMap k (End E)) ↔
      Function.Surjective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← endLinearEquiv_comp_algebraLinearMap k E, LinearMap.coe_comp]
  exact ((End.linearEquiv (R := k)).toEquiv.comp_surjective _).symm

variable (k) in
/-- Over a commutative semiring `k`, `algebraMap k (End E)` is bijective if and only if the
canonical scalar map `LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)` is bijective. -/
theorem bijective_algebraMap_end_iff (E : C) :
    Function.Bijective (algebraMap k (End E)) ↔
      Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := by
  rw [← endLinearEquiv_comp_algebraLinearMap k E, LinearMap.coe_comp]
  exact ((End.linearEquiv (R := k)).bijective.of_comp_iff' _).symm

/-- Over a commutative semiring `k`, when the canonical scalar map `c ↦ c • 𝟙 E` on `E : C` is
bijective, the endomorphism `k`-algebra `End E` is canonically isomorphic to `k` via the inverse of
`Algebra.ofId k (End E)`. -/
noncomputable def scalarEndAlgEquiv {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    End E ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End E)) <| by
    rw [show ⇑(Algebra.ofId k (End E)) = algebraMap k (End E) from funext (Algebra.ofId_apply _)]
    exact (bijective_algebraMap_end_iff k E).mpr h).symm

/-- Definitional unfolding of `CategoryTheory.scalarEndAlgEquiv` as the inverse of
`AlgEquiv.ofBijective (Algebra.ofId k (End E))`. -/
theorem scalarEndAlgEquiv_def {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    scalarEndAlgEquiv h =
      (AlgEquiv.ofBijective (Algebra.ofId k (End E)) <| by
        rw [show ⇑(Algebra.ofId k (End E)) = algebraMap k (End E) from
          funext (Algebra.ofId_apply _)]
        exact (bijective_algebraMap_end_iff k E).mpr h).symm :=
  rfl

/-- The inverse of `CategoryTheory.scalarEndAlgEquiv` is the structure map `algebraMap k (End E)`.
-/
@[simp, grind =]
theorem scalarEndAlgEquiv_symm_apply {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (c : k) :
    (scalarEndAlgEquiv h).symm c = algebraMap k (End E) c := by
  rw [scalarEndAlgEquiv_def, AlgEquiv.symm_symm, AlgEquiv.ofBijective_apply, Algebra.ofId_apply]

/-- Every endomorphism `f : End E` acts on `E` as `scalarEndAlgEquiv h f • 𝟙 E`. -/
@[simp, grind =]
theorem scalarEndAlgEquiv_smul_id {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (f : End E) :
    scalarEndAlgEquiv h f • 𝟙 E = f.asHom := by
  rw [← End.algebraMap_asHom, ← scalarEndAlgEquiv_symm_apply h, AlgEquiv.symm_apply_apply]

/-- For `f : End E` and `c : k`, `scalarEndAlgEquiv h f = c` holds if and only if
`f.asHom = c • 𝟙 E`. -/
theorem scalarEndAlgEquiv_apply_eq_iff {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (f : End E) (c : k) :
    scalarEndAlgEquiv h f = c ↔ f.asHom = c • 𝟙 E := by
  rw [← AlgEquiv.eq_symm_apply, End.ext_iff, scalarEndAlgEquiv_symm_apply, End.algebraMap_asHom]

/-- Evaluating `CategoryTheory.scalarEndAlgEquiv` at `End.of g` agrees with the inverse of
`CategoryTheory.toSpanSingletonIdLinearEquiv` at `g : E ⟶ E`. -/
theorem scalarEndAlgEquiv_of_eq {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (g : E ⟶ E) :
    scalarEndAlgEquiv h (End.of g) = (toSpanSingletonIdLinearEquiv h).symm g := by
  rw [scalarEndAlgEquiv_apply_eq_iff]
  exact (toSpanSingletonIdLinearEquiv_symm_apply_smul_id h g).symm

/-- Over a commutative semiring `k`, conjugation via `CategoryTheory.Iso.conjAlgEquiv` along
`e : E ≅ E'` maps `End.of (c • 𝟙 E)` to `End.of (c • 𝟙 E')`. -/
theorem Iso.conjAlgEquiv_smul_id {E E' : C} (e : E ≅ E') (c : k) :
    e.conjAlgEquiv k (End.of (c • 𝟙 E)) = End.of (c • 𝟙 E') := by
  ext
  simp

/-- Over a commutative semiring `k`, conjugation along `e : E ≅ E'` via
`CategoryTheory.Iso.conjAlgEquiv` intertwines `CategoryTheory.scalarEndAlgEquiv` on `E` and `E'`.
-/
theorem Iso.conjAlgEquiv_trans_scalarEndAlgEquiv {E E' : C} (e : E ≅ E')
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    (e.conjAlgEquiv k).trans
        (scalarEndAlgEquiv ((e.bijective_toSpanSingleton_id_iff k).mp h)) =
      scalarEndAlgEquiv h := by
  ext f
  rw [AlgEquiv.trans_apply, scalarEndAlgEquiv_apply_eq_iff, Iso.conjAlgEquiv_apply,
    Iso.conj_apply_asHom]
  nth_rw 1 [← scalarEndAlgEquiv_smul_id h f]
  exact e.conj_smul_id (scalarEndAlgEquiv h f)

/-- Over a commutative semiring `k`, for any additive `k`-linear functor `F : C ⥤ D` and object
`E : C` such that both `E` and `F.obj E` have bijective canonical scalar maps, precomposing
`CategoryTheory.scalarEndAlgEquiv` on `F.obj E` with `F.mapEndAlgHom k E` recovers
`CategoryTheory.scalarEndAlgEquiv` on `E`. -/
theorem Functor.scalarEndAlgEquiv_comp_mapEndAlgHom
    {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear k D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)))
    (hFE : Function.Bijective
      (LinearMap.toSpanSingleton k (F.obj E ⟶ F.obj E) (𝟙 (F.obj E)))) :
    (scalarEndAlgEquiv hFE).toAlgHom.comp (F.mapEndAlgHom k E) =
      (scalarEndAlgEquiv h).toAlgHom := by
  ext f
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
    scalarEndAlgEquiv_apply_eq_iff, Functor.mapEndAlgHom_asHom]
  nth_rw 1 [← scalarEndAlgEquiv_smul_id h f]
  rw [F.map_smul, F.map_id]

/-- Over a commutative semiring `k`, when `E : C` has bijective canonical scalar endomorphism map,
composition `(f, g) ↦ f ≫ g` followed by `CategoryTheory.scalarEndAlgEquiv` defines a canonical
`k`-bilinear pairing `(E ⟶ X) →ₗ[k] (X ⟶ E) →ₗ[k] k` for every `X : C`. -/
noncomputable def scalarHomPairing {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (X : C) :
    (E ⟶ X) →ₗ[k] (X ⟶ E) →ₗ[k] k :=
  (Linear.comp E X E).compr₂
    ((scalarEndAlgEquiv h).toLinearMap.comp End.linearEquiv.symm.toLinearMap)

/-- Definitional unfolding of `CategoryTheory.scalarHomPairing` via bilinear composition
`CategoryTheory.Linear.comp` and `CategoryTheory.scalarEndAlgEquiv`. -/
theorem scalarHomPairing_def {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (X : C) :
    scalarHomPairing h X =
      (Linear.comp E X E).compr₂
        ((scalarEndAlgEquiv h).toLinearMap.comp End.linearEquiv.symm.toLinearMap) :=
  rfl

/-- `CategoryTheory.scalarHomPairing` sends `(f, g)` to the scalar of `End.of (f ≫ g)` under
`CategoryTheory.scalarEndAlgEquiv`. -/
theorem scalarHomPairing_apply {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (X : C)
    (f : E ⟶ X) (g : X ⟶ E) :
    scalarHomPairing h X f g = scalarEndAlgEquiv h (End.of (f ≫ g)) :=
  rfl

/-- Composing `f : E ⟶ X` with `g : X ⟶ E` yields `scalarHomPairing h X f g • 𝟙 E`. -/
@[simp, grind =]
theorem scalarHomPairing_smul_id {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (X : C)
    (f : E ⟶ X) (g : X ⟶ E) :
    scalarHomPairing h X f g • 𝟙 E = f ≫ g :=
  scalarEndAlgEquiv_smul_id h (End.of (f ≫ g))

/-- For `f : E ⟶ X`, `g : X ⟶ E`, and `c : k`, `scalarHomPairing h X f g = c` holds if and only if
`f ≫ g = c • 𝟙 E`. -/
theorem scalarHomPairing_eq_iff {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) (X : C)
    (f : E ⟶ X) (g : X ⟶ E) (c : k) :
    scalarHomPairing h X f g = c ↔ f ≫ g = c • 𝟙 E :=
  scalarEndAlgEquiv_apply_eq_iff h (End.of (f ≫ g)) c

/-- Associativity of `CategoryTheory.scalarHomPairing`: any morphism `φ : X ⟶ Y` shifts between the
left and right arguments of the composition pairing. -/
theorem scalarHomPairing_comp {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) {X Y : C}
    (f : E ⟶ X) (φ : X ⟶ Y) (g : Y ⟶ E) :
    scalarHomPairing h Y (f ≫ φ) g = scalarHomPairing h X f (φ ≫ g) := by
  rw [scalarHomPairing_apply, scalarHomPairing_apply, Category.assoc]

end CommSemiring

section NontrivialSemiring

variable {k : Type w} [Semiring k] [Nontrivial k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- Over a nontrivial semiring `k`, any object `E : C` whose canonical scalar map `c ↦ c • 𝟙 E` is
injective has a nonzero identity morphism `𝟙 E ≠ 0`. -/
theorem id_ne_zero_of_injective_toSpanSingleton_id {E : C}
    (h : Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    𝟙 E ≠ 0 := by
  intro hid
  apply one_ne_zero (α := k)
  apply h
  simp [hid]

/-- Over a nontrivial semiring `k`, any object `E : C` whose canonical scalar map `c ↦ c • 𝟙 E` is
injective is not a zero object. -/
theorem not_isZero_of_injective_toSpanSingleton_id {E : C}
    (h : Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    ¬ IsZero E :=
  fun h0 ↦ id_ne_zero_of_injective_toSpanSingleton_id h ((IsZero.iff_id_eq_zero E).mp h0)

variable (k) in
/-- Over a nontrivial semiring `k`, the canonical scalar map `c ↦ c • 𝟙 E` on a zero object `E : C`
is not injective. -/
theorem not_injective_toSpanSingleton_id_of_isZero {E : C} (hE : IsZero E) :
    ¬ Function.Injective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) :=
  fun h ↦ not_isZero_of_injective_toSpanSingleton_id h hE

variable (k) in
/-- Over a nontrivial semiring `k`, the canonical scalar map `c ↦ c • 𝟙 E` on a zero object `E : C`
is not bijective. -/
theorem not_bijective_toSpanSingleton_id_of_isZero {E : C} (hE : IsZero E) :
    ¬ Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) :=
  fun h ↦ not_injective_toSpanSingleton_id_of_isZero k hE h.injective

end NontrivialSemiring

section BiproductObstruction

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Over any semiring `k`, for any nonzero object `E : C` admitting a binary self-biproduct `E ⊞ E`
in a `k`-linear preadditive category, the canonical scalar map `c ↦ c • 𝟙 (E ⊞ E)` on `E ⊞ E` is
not surjective. -/
theorem not_surjective_toSpanSingleton_id_biprod_self {E : C} [HasBinaryBiproduct E E]
    (hE : ¬ IsZero E) :
    ¬ Function.Surjective (LinearMap.toSpanSingleton k ((E ⊞ E) ⟶ (E ⊞ E)) (𝟙 (E ⊞ E))) := by
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj (biprod.fst ≫ biprod.inl)
  have h1 : c • (𝟙 E : E ⟶ E) = 𝟙 E := by
    simpa using congrArg (fun g : (E ⊞ E) ⟶ (E ⊞ E) ↦ biprod.inl ≫ g ≫ biprod.fst) hc
  have h0 : c • (𝟙 E : E ⟶ E) = 0 := by
    simpa using congrArg (fun g : (E ⊞ E) ⟶ (E ⊞ E) ↦ biprod.inr ≫ g ≫ biprod.snd) hc
  exact hE ((IsZero.iff_id_eq_zero E).mpr (h1.symm.trans h0))

/-- Over any semiring `k`, for any nonzero object `E : C` admitting a binary self-biproduct `E ⊞ E`
in a `k`-linear preadditive category, the canonical scalar map `c ↦ c • 𝟙 (E ⊞ E)` on `E ⊞ E` is
not bijective. -/
theorem not_bijective_toSpanSingleton_id_biprod_self {E : C} [HasBinaryBiproduct E E]
    (hE : ¬ IsZero E) :
    ¬ Function.Bijective (LinearMap.toSpanSingleton k ((E ⊞ E) ⟶ (E ⊞ E)) (𝟙 (E ⊞ E))) :=
  fun h ↦ not_surjective_toSpanSingleton_id_biprod_self k hE h.surjective

end BiproductObstruction

section IdempotentSemiring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Over any semiring `k` whose only idempotent elements are `0` and `1`, if the canonical scalar
map `c ↦ c • 𝟙 E` on `E : C` is bijective, then every idempotent endomorphism `e ≫ e = e` of `E`
equals `0` or `𝟙 E`. -/
theorem idempotent_eq_zero_or_id_of_bijective_toSpanSingleton_id {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)))
    (hidem : ∀ c : k, IsIdempotentElem c → c = 0 ∨ c = 1) {e : E ⟶ E} (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 E := by
  obtain ⟨c, rfl⟩ := h.surjective e
  have hc : IsIdempotentElem c := h.injective (by
    simpa [Linear.smul_comp, Linear.comp_smul, smul_smul] using he)
  rcases hidem c hc with rfl | rfl
  · exact Or.inl (zero_smul k (𝟙 E))
  · exact Or.inr (one_smul k (𝟙 E))

end IdempotentSemiring

section IndecomposableSemiring

variable {k : Type w} [Semiring k] [Nontrivial k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [HasBinaryBiproducts C]

/-- Over a nontrivial semiring `k` whose only idempotent elements are `0` and `1`, any object
`E : C` in a `k`-linear preadditive category with binary biproducts whose canonical scalar map
`c ↦ c • 𝟙 E` is bijective is indecomposable. -/
theorem indecomposable_of_bijective_toSpanSingleton_id {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)))
    (hidem : ∀ c : k, IsIdempotentElem c → c = 0 ∨ c = 1) :
    Indecomposable E :=
  TauCeti.indecomposable_of_idempotent_eq_zero_or_id
    (not_isZero_of_injective_toSpanSingleton_id h.injective)
    fun _ he ↦ idempotent_eq_zero_or_id_of_bijective_toSpanSingleton_id h hidem he

end IndecomposableSemiring

section IndecomposableDomain

variable {k : Type w} [Semiring k] [IsDomain k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [HasBinaryBiproducts C]

/-- Over a domain semiring `k` (in particular any domain ring or division ring), any object `E : C`
in a `k`-linear preadditive category with binary biproducts whose canonical scalar map
`c ↦ c • 𝟙 E` is bijective is indecomposable. -/
theorem indecomposable_of_bijective_toSpanSingleton_id_of_isDomain {E : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    Indecomposable E :=
  indecomposable_of_bijective_toSpanSingleton_id h fun _ hc ↦
    IsIdempotentElem.iff_eq_zero_or_one.mp hc

end IndecomposableDomain

section DivisionRing

variable (k : Type w) [DivisionRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Let `C` be a `k`-linear preadditive category over a division ring `k` and let `E : C`. The
canonical scalar map `c ↦ c • 𝟙 E` from `k` to `E ⟶ E` is bijective if and only if
`Module.finrank k (E ⟶ E) = 1`. -/
theorem bijective_toSpanSingleton_id_iff_finrank_eq_one (E : C) :
    Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ↔
      Module.finrank k (E ⟶ E) = 1 := by
  constructor
  · intro h
    exact Module.nonempty_linearEquiv_iff_finrank_eq_one.mp ⟨toSpanSingletonIdLinearEquiv h⟩
  · intro hfin
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hfin
    have hid : (𝟙 E : E ⟶ E) ≠ 0 := by
      intro h0
      apply hv0
      rw [← Category.comp_id v, h0, comp_zero]
    obtain ⟨d, hd⟩ := hv (𝟙 E)
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hid (by simpa using hd.symm)
    refine ⟨fun c₁ c₂ hc ↦ ?_, fun f ↦ ?_⟩
    · have hsub : (c₁ - c₂) • (𝟙 E : E ⟶ E) = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hc
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hid)
    · obtain ⟨c, rfl⟩ := hv f
      refine ⟨c * d⁻¹, ?_⟩
      rw [LinearMap.toSpanSingleton_apply, ← hd, smul_smul, mul_assoc, inv_mul_cancel₀ hd0,
        mul_one]

/-- Let `C` be a `k`-linear preadditive category over a division ring `k` and let `E : C`. The
canonical scalar map `c ↦ c • 𝟙 E` from `k` to `E ⟶ E` is bijective if and only if there exists a
`k`-linear equivalence `(E ⟶ E) ≃ₗ[k] k`. -/
theorem bijective_toSpanSingleton_id_iff_nonempty_linearEquiv (E : C) :
    Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ↔
      Nonempty ((E ⟶ E) ≃ₗ[k] k) := by
  rw [bijective_toSpanSingleton_id_iff_finrank_eq_one,
    ← Module.nonempty_linearEquiv_iff_finrank_eq_one]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

end DivisionRing

end CategoryTheory

namespace ModuleCat

open CategoryTheory

universe u

section CommRing

variable (k : Type u) [CommRing k]

/-- Over a commutative ring `k`, the rank-one free module `ModuleCat.of k k` has constructive
`k`-linear equivalence `k ≃ₗ[k] (ModuleCat.of k k ⟶ ModuleCat.of k k)` sending `c ↦ c • 𝟙 _` with
inverse evaluating at `1 : k`. -/
def selfEndLinearEquiv :
    k ≃ₗ[k] (ModuleCat.of k k ⟶ ModuleCat.of k k) where
  toLinearMap := LinearMap.toSpanSingleton k (ModuleCat.of k k ⟶ ModuleCat.of k k)
    (𝟙 (ModuleCat.of k k))
  invFun f := f.hom 1
  left_inv c := by
    change (c • LinearMap.id : k →ₗ[k] k) 1 = c
    simp
  right_inv f := by
    refine hom_ext (LinearMap.ext fun x ↦ ?_)
    change f.hom 1 * x = f.hom x
    simpa [mul_comm] using (f.hom.map_smul x 1).symm

/-- The `k`-linear map underlying `ModuleCat.selfEndLinearEquiv` is `LinearMap.toSpanSingleton` at
`𝟙 (ModuleCat.of k k)`. -/
theorem selfEndLinearEquiv_def :
    (selfEndLinearEquiv k).toLinearMap =
      LinearMap.toSpanSingleton k (ModuleCat.of k k ⟶ ModuleCat.of k k) (𝟙 (ModuleCat.of k k)) :=
  rfl

/-- Evaluating `ModuleCat.selfEndLinearEquiv` at `c : k` yields `c • 𝟙 (ModuleCat.of k k)`. -/
@[simp, grind =]
theorem selfEndLinearEquiv_apply (c : k) :
    selfEndLinearEquiv k c = c • 𝟙 (ModuleCat.of k k) :=
  rfl

/-- Applying the inverse of `ModuleCat.selfEndLinearEquiv` to an endomorphism `f` evaluates `f` at
`1 : k`. -/
@[simp, grind =]
theorem selfEndLinearEquiv_symm_apply (f : ModuleCat.of k k ⟶ ModuleCat.of k k) :
    (selfEndLinearEquiv k).symm f = f.hom 1 :=
  rfl

/-- Over a commutative ring `k`, the canonical scalar map `c ↦ c • 𝟙 (ModuleCat.of k k)` on the
rank-one free `k`-module `ModuleCat.of k k` is bijective. -/
theorem bijective_toSpanSingleton_id_self :
    Function.Bijective
      (LinearMap.toSpanSingleton k (ModuleCat.of k k ⟶ ModuleCat.of k k)
        (𝟙 (ModuleCat.of k k))) :=
  (selfEndLinearEquiv k).bijective

/-- `ModuleCat.selfEndLinearEquiv` agrees with `CategoryTheory.toSpanSingletonIdLinearEquiv`
applied to `ModuleCat.bijective_toSpanSingleton_id_self`. -/
theorem selfEndLinearEquiv_eq_toSpanSingletonIdLinearEquiv :
    selfEndLinearEquiv k = toSpanSingletonIdLinearEquiv (bijective_toSpanSingleton_id_self k) := by
  ext
  rfl

/-- Over a commutative ring `k`, the endomorphism `k`-algebra `End (ModuleCat.of k k)` is
constructively isomorphic to `k` via evaluation at `1 : k` with inverse `algebraMap`. -/
def selfEndAlgEquiv :
    End (ModuleCat.of k k) ≃ₐ[k] k where
  toFun u := u.asHom.hom 1
  invFun c := algebraMap k (End (ModuleCat.of k k)) c
  left_inv u := by
    apply End.ext
    dsimp only
    rw [End.algebraMap_asHom]
    exact (selfEndLinearEquiv k).right_inv u.asHom
  right_inv c := by
    dsimp only
    rw [End.algebraMap_asHom]
    change (c • LinearMap.id : k →ₗ[k] k) 1 = c
    simp
  map_mul' u v := by
    rw [End.mul_asHom, hom_comp, LinearMap.comp_apply]
    simp
  map_add' _ _ := rfl
  map_smul' r u := by
    change (r • u.asHom).hom 1 = r • u.asHom.hom 1
    simp

/-- Explicit evaluation formula for `ModuleCat.selfEndAlgEquiv` on `u : End (ModuleCat.of k k)`. -/
theorem selfEndAlgEquiv_def (u : End (ModuleCat.of k k)) :
    selfEndAlgEquiv k u = u.asHom.hom 1 :=
  rfl

/-- Evaluating `ModuleCat.selfEndAlgEquiv` at `f : End (ModuleCat.of k k)` yields `f.asHom.hom 1`.
-/
@[simp, grind =]
theorem selfEndAlgEquiv_apply (f : End (ModuleCat.of k k)) :
    selfEndAlgEquiv k f = f.asHom.hom 1 :=
  rfl

/-- The inverse of `ModuleCat.selfEndAlgEquiv` is `algebraMap k (End (ModuleCat.of k k))`. -/
@[simp, grind =]
theorem selfEndAlgEquiv_symm_apply (c : k) :
    (selfEndAlgEquiv k).symm c = algebraMap k (End (ModuleCat.of k k)) c :=
  rfl

/-- Underlying morphism of `(ModuleCat.selfEndAlgEquiv k).symm c` as `c • 𝟙 (ModuleCat.of k k)`. -/
@[grind =]
theorem selfEndAlgEquiv_symm_apply_asHom (c : k) :
    ((selfEndAlgEquiv k).symm c).asHom = c • 𝟙 (ModuleCat.of k k) := by
  simp

/-- `ModuleCat.selfEndAlgEquiv` agrees with `CategoryTheory.scalarEndAlgEquiv` applied to
`ModuleCat.bijective_toSpanSingleton_id_self`. -/
theorem selfEndAlgEquiv_eq_scalarEndAlgEquiv :
    selfEndAlgEquiv k = scalarEndAlgEquiv (bijective_toSpanSingleton_id_self k) := by
  ext f
  rw [selfEndAlgEquiv_apply,
    scalarEndAlgEquiv_of_eq (bijective_toSpanSingleton_id_self k) f.asHom,
    ← selfEndLinearEquiv_eq_toSpanSingletonIdLinearEquiv, selfEndLinearEquiv_symm_apply]

/-- Over any commutative ring `k`, the canonical scalar map on the rank-two free `k`-module
`ModuleCat.of k (k × k)` is injective. -/
theorem injective_toSpanSingleton_id_prod_self :
    Function.Injective
      (LinearMap.toSpanSingleton k (ModuleCat.of k (k × k) ⟶ ModuleCat.of k (k × k))
        (𝟙 (ModuleCat.of k (k × k)))) := by
  intro c₁ c₂ h
  simpa using congrArg
    (fun g : ModuleCat.of k (k × k) ⟶ ModuleCat.of k (k × k) ↦ (g.hom (1, 0)).1) h

/-- Over a nontrivial commutative ring `k`, the canonical scalar map on the rank-two free `k`-module
`ModuleCat.of k (k × k)` is not surjective. -/
theorem not_surjective_toSpanSingleton_id_prod_self [Nontrivial k] :
    ¬ Function.Surjective
      (LinearMap.toSpanSingleton k (ModuleCat.of k (k × k) ⟶ ModuleCat.of k (k × k))
        (𝟙 (ModuleCat.of k (k × k)))) := by
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj (ofHom ((LinearMap.inl k k k).comp (LinearMap.fst k k k)))
  have h10 : c = 1 := by
    simpa using congrArg
      (fun g : ModuleCat.of k (k × k) ⟶ ModuleCat.of k (k × k) ↦ (g.hom (1, 0)).1) hc
  have h01 : c = 0 := by
    simpa using congrArg
      (fun g : ModuleCat.of k (k × k) ⟶ ModuleCat.of k (k × k) ↦ (g.hom (0, 1)).2) hc
  exact one_ne_zero (h10.symm.trans h01)

/-- Over a nontrivial commutative ring `k`, the canonical scalar map on the rank-two free `k`-module
`ModuleCat.of k (k × k)` is not bijective. -/
theorem not_bijective_toSpanSingleton_id_prod_self [Nontrivial k] :
    ¬ Function.Bijective
      (LinearMap.toSpanSingleton k (ModuleCat.of k (k × k) ⟶ ModuleCat.of k (k × k))
        (𝟙 (ModuleCat.of k (k × k)))) :=
  fun h ↦ not_surjective_toSpanSingleton_id_prod_self k h.surjective

end CommRing

section Field

variable (k : Type u) [Field k]

/-- Over a field `k`, the endomorphism vector space of the rank-one free module `ModuleCat.of k k`
has `Module.finrank` equal to `1`. -/
theorem finrank_end_self :
    Module.finrank k (ModuleCat.of k k ⟶ ModuleCat.of k k) = 1 :=
  (bijective_toSpanSingleton_id_iff_finrank_eq_one k (ModuleCat.of k k)).mp
    (bijective_toSpanSingleton_id_self k)

end Field

end ModuleCat
