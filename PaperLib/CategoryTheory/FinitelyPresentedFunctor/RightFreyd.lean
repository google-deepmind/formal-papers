module

public import PaperLib.CategoryTheory.FinitelyPresentedFunctor.Basic
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Preadditive.FreydCategory.RightFreyd
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.WeakKernels

import Mathlib.Algebra.Category.Grp.Biproducts
import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveDimension

/-!
# Equivalence Between the Right Freyd Category and Finitely Presented Functors

For an arbitrary preadditive category `C`, Freyd realized the free cokernel completion of `C`
synthetically as the quotient `RightFreyd C` of `Arrow C` by right homotopies, whereas Auslander
realized the category `mod C = (isFinitelyPresentedFunctor C).FullSubcategory` inside the abelian
presheaf category `Cᵒᵖ ⥤ AddCommGrpCat`. This module constructs the cokernel presentation functor
`arrowToMod C : Arrow C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory`, proves that its morphism
congruence is exact right homotopy, descends it along `RightFreyd.quotient C` to a fully faithful
additive functor `RightFreyd.toMod C` (which is a canonical additive equivalence
`RightFreyd.equivalenceMod C` when `C` has finite biproducts), identifies the composite with
`RightFreyd.functor C` as `TauCeti.modYoneda` when `C` has a zero object, and establishes the
four-way Freyd–Auslander abelianity characterization on `RightFreyd C` when `C` has finite
biproducts.

## Main declarations

- `CategoryTheory.Preadditive.RightFreyd.arrowToMod`,
  `CategoryTheory.Preadditive.RightFreyd.arrowToModπ`,
  `CategoryTheory.Preadditive.RightFreyd.isColimitArrowToModCofork`: the additive cokernel
  presentation functor `Arrow C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory` and its universal
  cokernel cofork.
- `CategoryTheory.Preadditive.RightFreyd.arrowToMod_map_eq_zero_iff`,
  `CategoryTheory.Preadditive.RightFreyd.arrowToMod_map_eq_iff`: exact right-homotopy invariance and
  kernel characterization of `arrowToMod C`.
- `CategoryTheory.Preadditive.RightFreyd.toMod`,
  `CategoryTheory.Preadditive.RightFreyd.quotientCompToModIso`,
  `CategoryTheory.Preadditive.RightFreyd.equivalenceMod`: descent to the fully faithful additive
  functor `toMod C` and (under `[HasFiniteBiproducts C]`) the canonical additive equivalence
  `RightFreyd C ≌ (isFinitelyPresentedFunctor C).FullSubcategory`.
- `CategoryTheory.Preadditive.RightFreyd.rightFunctorCompArrowToModIso`,
  `CategoryTheory.Preadditive.RightFreyd.functorCompToModIso`,
  `CategoryTheory.Preadditive.RightFreyd.functorCompEquivalenceModFunctorIso`: natural isomorphism
  identifying `RightFreyd.functor C ⋙ toMod C` with `TauCeti.modYoneda` when `[HasZeroObject C]`.
- `TauCeti.hasWeakKernels_of_hasKernels_mod`,
  `TauCeti.hasWeakKernels_of_abelian_mod`,
  `CategoryTheory.Preadditive.RightFreyd.abelian`,
  `CategoryTheory.Preadditive.RightFreyd.tfae_abelian`: converse weak-kernel construction from
  kernels in `mod C`, transferred zero-object/biproduct/abelian structures on `RightFreyd C`, and
  the four-way `List.TFAE` abelianity theorem.
- `CategoryTheory.Preadditive.RightFreyd.singleObjIntZeroArrow`,
  `CategoryTheory.Preadditive.RightFreyd.addCommGrpIntObj`: domain-authentic `[Nontrivial]`
  object and endomorphism witnesses on `RightFreyd (SingleObj ℤ)` and
  `RightFreyd AddCommGrpCat.{0}`.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Preadditive Opposite TauCeti

/-! ### Weak kernels from kernels in `mod C` -/

namespace TauCeti

section WeakKernelsConverse

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- If `mod C = (isFinitelyPresentedFunctor C).FullSubcategory` has kernels for a preadditive
category `C` with finite biproducts, then `C` has weak kernels: choosing an epimorphism
`p : modYoneda.obj X ⟶ kernel (modYoneda.map g)` in `mod C` and lifting `p ≫ kernel.ι _` along the
full and faithful embedding `modYoneda` produces a weak kernel of `g`, because representable
functors are projective in `mod C`. -/
theorem hasWeakKernels_of_hasKernels_mod
    [HasKernels (isFinitelyPresentedFunctor C).FullSubcategory] : HasWeakKernels C where
  hasWeakLimit {Y Z} g := by
    obtain ⟨X, p, hp⟩ := exists_epi_modYoneda_obj (kernel (modYoneda.map g))
    obtain ⟨w, hw⟩ := modYoneda.map_surjective (p ≫ kernel.ι (modYoneda.map g))
    have hwg : w ≫ g = 0 := modYoneda.map_injective (by
      rw [Functor.map_comp, hw, Category.assoc, kernel.condition, comp_zero, Functor.map_zero])
    refine HasWeakLimit.mk ⟨KernelFork.ofι w hwg, Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩
    have hs : modYoneda.map s.ι ≫ modYoneda.map g = 0 := by
      rw [← Functor.map_comp, KernelFork.condition, Functor.map_zero]
    let ztilde : modYoneda.obj s.pt ⟶ kernel (modYoneda.map g) :=
      kernel.lift (modYoneda.map g) (modYoneda.map s.ι) hs
    have hu := modYoneda.map_surjective (Projective.factorThru ztilde p)
    refine ⟨hu.choose, modYoneda.map_injective ?_⟩
    rw [Fork.ι_ofι, Functor.map_comp, hw, ← Category.assoc, hu.choose_spec,
      Projective.factorThru_comp, kernel.lift_ι]

/-- If `mod C = (isFinitelyPresentedFunctor C).FullSubcategory` is an abelian category for a
preadditive category `C` with finite biproducts, then `C` has weak kernels. -/
theorem hasWeakKernels_of_abelian_mod
    [Abelian (isFinitelyPresentedFunctor C).FullSubcategory] : HasWeakKernels C :=
  hasWeakKernels_of_hasKernels_mod

end WeakKernelsConverse

end TauCeti

/-! ### Cokernel presentation functor on `Arrow C` -/

namespace CategoryTheory.Preadditive.RightFreyd

section CokernelPresentation

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable (C) in
/-- The cokernel presentation functor `Arrow C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory`,
sending each arrow `u : X_u ⟶ Y_u` in `C` to `cokernel (preadditiveYoneda.map u.hom)` and each
arrow morphism `f : u ⟶ v` to the induced morphism between cokernels. -/
noncomputable def arrowToMod :
    Arrow C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory where
  obj u := ⟨cokernel (preadditiveYoneda.map u.hom),
    TauCeti.isFinitelyPresentedFunctor_cokernel_preadditiveYoneda u.hom⟩
  map {u v} f := ObjectProperty.homMk <|
    cokernel.map (preadditiveYoneda.map u.hom) (preadditiveYoneda.map v.hom)
      (preadditiveYoneda.map f.left) (preadditiveYoneda.map f.right)
      (by simp [← Functor.map_comp])
  map_id u := by
    ext1
    apply coequalizer.hom_ext
    simp
  map_comp {u v w} f g := by
    ext1
    apply coequalizer.hom_ext
    simp

/-- Defining equation on objects for `arrowToMod C`. -/
theorem arrowToMod_def (u : Arrow C) :
    (arrowToMod C).obj u =
      ⟨cokernel (preadditiveYoneda.map u.hom),
        TauCeti.isFinitelyPresentedFunctor_cokernel_preadditiveYoneda u.hom⟩ :=
  rfl

/-- The underlying functor of `(arrowToMod C).obj u` is `cokernel (preadditiveYoneda.map u.hom)`. -/
@[simp, grind =]
theorem arrowToMod_obj_obj (u : Arrow C) :
    ((arrowToMod C).obj u).obj = cokernel (preadditiveYoneda.map u.hom) :=
  rfl

/-- Underlying natural transformation of `(arrowToMod C).map f`. -/
@[simp, grind =]
theorem arrowToMod_map_hom {u v : Arrow C} (f : u ⟶ v) :
    ((arrowToMod C).map f).hom =
      cokernel.map (preadditiveYoneda.map u.hom) (preadditiveYoneda.map v.hom)
        (preadditiveYoneda.map f.left) (preadditiveYoneda.map f.right)
        (by simp [← Functor.map_comp]) :=
  rfl

/-- The canonical cokernel projection `modYoneda.obj u.right ⟶ (arrowToMod C).obj u` in `mod C`
for an arrow `u : Arrow C`. -/
noncomputable def arrowToModπ (u : Arrow C) :
    modYoneda.obj u.right ⟶ (arrowToMod C).obj u :=
  ObjectProperty.homMk (cokernel.π (preadditiveYoneda.map u.hom))

/-- Defining equation for `arrowToModπ u`. -/
theorem arrowToModπ_def (u : Arrow C) :
    arrowToModπ u = ObjectProperty.homMk (cokernel.π (preadditiveYoneda.map u.hom)) :=
  rfl

/-- The underlying natural transformation of `arrowToModπ u` is
`cokernel.π (preadditiveYoneda.map u.hom)`. -/
@[simp, grind =]
theorem arrowToModπ_hom (u : Arrow C) :
    (arrowToModπ u).hom = cokernel.π (preadditiveYoneda.map u.hom) :=
  rfl

/-- The canonical cokernel projection `arrowToModπ u` annihilates `modYoneda.map u.hom`. -/
@[reassoc]
theorem modYoneda_map_comp_arrowToModπ (u : Arrow C) :
    modYoneda.map u.hom ≫ arrowToModπ u = 0 := by
  ext1
  exact cokernel.condition (preadditiveYoneda.map u.hom)

/-- Naturality of the canonical cokernel projection `arrowToModπ` with respect to morphisms in
`Arrow C`. -/
@[reassoc (attr := simp)]
theorem arrowToModπ_naturality {u v : Arrow C} (f : u ⟶ v) :
    arrowToModπ u ≫ (arrowToMod C).map f = modYoneda.map f.right ≫ arrowToModπ v := by
  ext1
  simp

/-- For every arrow `u : Arrow C`, `arrowToModπ u` exhibits `(arrowToMod C).obj u` as a cokernel of
`modYoneda.map u.hom` inside `mod C = (isFinitelyPresentedFunctor C).FullSubcategory`. -/
noncomputable def isColimitArrowToModCofork (u : Arrow C) :
    IsColimit (CokernelCofork.ofπ (arrowToModπ u) (modYoneda_map_comp_arrowToModπ u)) :=
  isColimitModYonedaCokernelCofork (w := cokernel.condition _)
    (cokernelIsCokernel (preadditiveYoneda.map u.hom))

/-- The canonical cokernel projection `arrowToModπ u` is an epimorphism in `mod C`. -/
instance instEpiArrowToModπ (u : Arrow C) : Epi (arrowToModπ u) :=
  Cofork.IsColimit.epi (isColimitArrowToModCofork u)

/-- The cokernel presentation functor `arrowToMod C` is additive. -/
instance instAdditiveArrowToMod : (arrowToMod C).Additive where
  map_add {u v f g} := by
    rw [← cancel_epi (arrowToModπ u), Preadditive.comp_add, arrowToModπ_naturality,
      arrowToModπ_naturality, arrowToModπ_naturality, Arrow.Hom.add_right, Functor.map_add,
      Preadditive.add_comp]

/-! ### Right-homotopy invariance, descent, and equivalence with `mod C` -/

/-- A morphism `f : u ⟶ v` in `Arrow C` is killed by `arrowToMod C` if and only if `f` is right
homotopic to `0`. -/
theorem arrowToMod_map_eq_zero_iff {u v : Arrow C} (f : u ⟶ v) :
    (arrowToMod C).map f = 0 ↔ Nonempty (Arrow.RightHomotopy f 0) := by
  constructor
  · intro hf
    have hπ : modYoneda.map f.right ≫ arrowToModπ v = 0 := by
      rw [← arrowToModπ_naturality f, hf, comp_zero]
    have hπ' := (isFinitelyPresentedFunctor C).ι.congr_map hπ
    rw [(isFinitelyPresentedFunctor C).ι.map_comp, (isFinitelyPresentedFunctor C).ι.map_zero,
      ObjectProperty.ι_obj_lift_map, ObjectProperty.ι_map, arrowToModπ_hom] at hπ'
    have happ := (preadditiveYoneda_map_comp_eq_zero_iff f.right
      (cokernel.π (preadditiveYoneda.map v.hom))).1 hπ'
    have hexact : (ShortComplex.mk (preadditiveYoneda.map v.hom)
        (cokernel.π (preadditiveYoneda.map v.hom)) (cokernel.condition _)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
    obtain ⟨s, hs⟩ := (exact_preadditiveYoneda_map_iff _ _ _).1 hexact f.right happ
    exact ⟨{ hom := s, comm := by simpa using hs.symm }⟩
  · rintro ⟨h⟩
    have hf : f.right = h.hom ≫ v.hom := by simpa using h.comm
    rw [← cancel_epi (arrowToModπ u), comp_zero, arrowToModπ_naturality, hf, Functor.map_comp,
      Category.assoc, modYoneda_map_comp_arrowToModπ, comp_zero]

/-- Two morphisms `f, g : u ⟶ v` in `Arrow C` have the same image under `arrowToMod C` if and only
if they are right homotopic. -/
theorem arrowToMod_map_eq_iff {u v : Arrow C} (f g : u ⟶ v) :
    (arrowToMod C).map f = (arrowToMod C).map g ↔ Nonempty (Arrow.RightHomotopy f g) := by
  rw [← sub_eq_zero, ← (arrowToMod C).map_sub, arrowToMod_map_eq_zero_iff]
  exact Arrow.RightHomotopy.equivSubZero.symm.nonempty_congr

/-- The cokernel presentation functor `arrowToMod C` is full: any morphism between cokernels of
representables lifts along the representable cokernel projections to a morphism in `Arrow C`. -/
instance instFullArrowToMod : (arrowToMod C).Full where
  map_surjective {u v} θ := by
    let θ' : cokernel (preadditiveYoneda.map u.hom) ⟶ cokernel (preadditiveYoneda.map v.hom) :=
      θ.hom
    obtain ⟨β, hβ⟩ := exists_preadditiveYoneda_map_comp_eq
      (cokernel.π (preadditiveYoneda.map v.hom))
      (cokernel.π (preadditiveYoneda.map u.hom) ≫ θ')
    have hβu : preadditiveYoneda.map (u.hom ≫ β) ≫
        cokernel.π (preadditiveYoneda.map v.hom) = 0 := by
      rw [Functor.map_comp, Category.assoc, hβ, cokernel.condition_assoc, zero_comp]
    have happ := (preadditiveYoneda_map_comp_eq_zero_iff (u.hom ≫ β)
      (cokernel.π (preadditiveYoneda.map v.hom))).1 hβu
    have hexact : (ShortComplex.mk (preadditiveYoneda.map v.hom)
        (cokernel.π (preadditiveYoneda.map v.hom)) (cokernel.condition _)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
    obtain ⟨α, hα⟩ := (exact_preadditiveYoneda_map_iff _ _ _).1 hexact (u.hom ≫ β) happ
    refine ⟨Arrow.homMk α β hα, ?_⟩
    rw [← cancel_epi (arrowToModπ u), arrowToModπ_naturality]
    ext1
    simpa [θ'] using hβ

/-- When `C` has finite biproducts, the cokernel presentation functor `arrowToMod C` is essentially
surjective onto `mod C`. -/
instance instEssSurjArrowToMod [HasFiniteBiproducts C] : (arrowToMod C).EssSurj where
  mem_essImage F := by
    obtain ⟨X, Y, f, p, hfp, ⟨hc⟩⟩ :=
      isFinitelyPresentedFunctor_iff_exists_single_isColimit.1 F.property
    refine ⟨Arrow.mk f, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact (cokernelIsCokernel (preadditiveYoneda.map f)).coconePointUniqueUpToIso hc

variable (C) in
/-- The descended functor `RightFreyd C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory` obtained
by factoring `arrowToMod C` across `RightFreyd.quotient C`. -/
noncomputable def toMod : RightFreyd C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory :=
  CategoryTheory.Quotient.lift (Arrow.rightHomotopic C) (arrowToMod C)
    (fun _ _ f g h ↦ (arrowToMod_map_eq_iff f g).2 h)

/-- Defining equation for `toMod C`. -/
theorem toMod_def :
    toMod C = CategoryTheory.Quotient.lift (Arrow.rightHomotopic C) (arrowToMod C)
      (fun _ _ f g h ↦ (arrowToMod_map_eq_iff f g).2 h) :=
  rfl

/-- `toMod C` sends `(quotient C).obj u` to `(arrowToMod C).obj u`. -/
@[simp, grind =]
theorem toMod_obj_quotient_obj (u : Arrow C) :
    (toMod C).obj ((quotient C).obj u) = (arrowToMod C).obj u :=
  rfl

/-- `toMod C` sends `(quotient C).map f` to `(arrowToMod C).map f`. -/
@[simp, grind =]
theorem toMod_map_quotient_map {u v : Arrow C} (f : u ⟶ v) :
    (toMod C).map ((quotient C).map f) = (arrowToMod C).map f :=
  rfl

variable (C) in
/-- Strict factorization `quotient C ⋙ toMod C = arrowToMod C`. -/
theorem quotient_comp_toMod : quotient C ⋙ toMod C = arrowToMod C :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- Uniqueness of the descent `toMod C` along `RightFreyd.quotient C`. -/
theorem toMod_unique (Φ : RightFreyd C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory)
    (hΦ : quotient C ⋙ Φ = arrowToMod C) : Φ = toMod C :=
  CategoryTheory.Quotient.lift_unique _ _ _ Φ hΦ

variable (C) in
/-- Canonical natural isomorphism `quotient C ⋙ toMod C ≅ arrowToMod C`. -/
noncomputable def quotientCompToModIso : quotient C ⋙ toMod C ≅ arrowToMod C :=
  CategoryTheory.Quotient.lift.isLift _ _ _

/-- The forward component of `quotientCompToModIso C` at `u` is the identity. -/
@[simp, grind =]
theorem quotientCompToModIso_hom_app (u : Arrow C) :
    (quotientCompToModIso C).hom.app u = 𝟙 ((arrowToMod C).obj u) :=
  rfl

/-- The inverse component of `quotientCompToModIso C` at `u` is the identity. -/
@[simp, grind =]
theorem quotientCompToModIso_inv_app (u : Arrow C) :
    (quotientCompToModIso C).inv.app u = 𝟙 ((arrowToMod C).obj u) :=
  rfl

/-- The descended functor `toMod C` is additive. -/
instance instAdditiveToMod : (toMod C).Additive where
  map_add {X Y} := by
    rintro ⟨f⟩ ⟨g⟩
    exact (arrowToMod C).map_add

/-- The descended functor `toMod C` is faithful. -/
instance instFaithfulToMod : (toMod C).Faithful where
  map_injective {X Y} := by
    rintro ⟨f⟩ ⟨g⟩ h
    exact CategoryTheory.Quotient.sound _ ((arrowToMod_map_eq_iff f g).1 h)

/-- The descended functor `toMod C` is full. -/
instance instFullToMod : (toMod C).Full where
  map_surjective {X Y} θ := by
    obtain ⟨f, hf⟩ := (arrowToMod C).map_surjective θ
    exact ⟨(quotient C).map f, hf⟩

section Equivalence

variable [HasFiniteBiproducts C]

/-- When `C` has finite biproducts, the descended functor `toMod C` is essentially surjective. -/
instance instEssSurjToMod : (toMod C).EssSurj where
  mem_essImage F :=
    ⟨(quotient C).obj ((arrowToMod C).objPreimage F), ⟨(arrowToMod C).objObjPreimageIso F⟩⟩

/-- When `C` has finite biproducts,
`toMod C : RightFreyd C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory` is an equivalence of
categories. -/
instance instIsEquivalenceToMod : (toMod C).IsEquivalence where

variable (C) in
/-- The canonical additive equivalence of categories `RightFreyd C ≌ mod C` between the synthetic
right Freyd category and the category of finitely presented contravariant additive functors when
`C` has finite biproducts. -/
noncomputable def equivalenceMod :
    RightFreyd C ≌ (isFinitelyPresentedFunctor C).FullSubcategory :=
  (toMod C).asEquivalence

/-- Defining equation for `equivalenceMod C`. -/
theorem equivalenceMod_def : equivalenceMod C = (toMod C).asEquivalence :=
  rfl

/-- The forward functor of `equivalenceMod C` is `toMod C`. -/
@[simp, grind =]
theorem equivalenceMod_functor : (equivalenceMod C).functor = toMod C :=
  rfl

/-- The forward functor of `equivalenceMod C` is additive. -/
instance instAdditiveEquivalenceModFunctor : (equivalenceMod C).functor.Additive :=
  inferInstanceAs (toMod C).Additive

/-- The quasi-inverse functor of `equivalenceMod C` is additive. -/
instance instAdditiveEquivalenceModInverse : (equivalenceMod C).inverse.Additive :=
  inferInstance

end Equivalence

/-! ### Compatibility with `RightFreyd.functor` and `TauCeti.modYoneda` -/

section ZeroObject

variable [HasZeroObject C]

open ZeroObject

/-- For each object `Y : C`, the canonical cokernel projection on `(rightFunctor C).obj Y = (0 ⟶ Y)`
is an isomorphism in `mod C`. -/
instance instIsIsoArrowToModπRightFunctorObj (Y : C) :
    IsIso (arrowToModπ ((rightFunctor C).obj Y)) := by
  have hc := isColimitArrowToModCofork ((rightFunctor C).obj Y)
  have h0 : modYoneda.map (((rightFunctor C).obj Y).hom) = 0 := by
    change modYoneda.map (0 : (0 : C) ⟶ Y) = 0
    exact Functor.map_zero _ _ _
  have hc0 : IsColimit (CokernelCofork.ofπ (𝟙 (modYoneda.obj (((rightFunctor C).obj Y).right)))
      (by rw [h0, zero_comp] : modYoneda.map (((rightFunctor C).obj Y).hom) ≫ 𝟙 _ = 0)) :=
    CokernelCofork.IsColimit.ofId _ h0
  let e : (arrowToMod C).obj ((rightFunctor C).obj Y) ≅
      modYoneda.obj (((rightFunctor C).obj Y).right) :=
    hc.coconePointUniqueUpToIso hc0
  have he : arrowToModπ ((rightFunctor C).obj Y) ≫ e.hom = 𝟙 _ :=
    hc.comp_coconePointUniqueUpToIso_hom hc0 .one
  exact ⟨⟨e.hom, he, by
    rw [← cancel_epi (arrowToModπ ((rightFunctor C).obj Y)), ← Category.assoc, he,
      Category.id_comp, Category.comp_id]⟩⟩

variable (C) in
/-- When `C` has a zero object, `rightFunctor C ⋙ arrowToMod C` is naturally isomorphic to the
Yoneda embedding `modYoneda : C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory`. -/
noncomputable def rightFunctorCompArrowToModIso :
    rightFunctor C ⋙ arrowToMod C ≅ modYoneda :=
  NatIso.ofComponents
    (fun Y ↦ (asIso (arrowToModπ ((rightFunctor C).obj Y))).symm)
    (fun {X Y} f ↦ by
      rw [← cancel_epi (arrowToModπ ((rightFunctor C).obj X))]
      have hnat := arrowToModπ_naturality ((rightFunctor C).map f)
      change arrowToModπ ((rightFunctor C).obj X) ≫
          ((arrowToMod C).map ((rightFunctor C).map f) ≫
            inv (arrowToModπ ((rightFunctor C).obj Y))) =
        arrowToModπ ((rightFunctor C).obj X) ≫
          (inv (arrowToModπ ((rightFunctor C).obj X)) ≫ modYoneda.map f)
      rw [← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
        IsIso.hom_inv_id_assoc]
      rfl)

/-- The forward component of `rightFunctorCompArrowToModIso C` at `Y` is the inverse of
`arrowToModπ ((rightFunctor C).obj Y)`. -/
@[simp, grind =]
theorem rightFunctorCompArrowToModIso_hom_app (Y : C) :
    (rightFunctorCompArrowToModIso C).hom.app Y =
      inv (arrowToModπ ((rightFunctor C).obj Y)) :=
  rfl

/-- The inverse component of `rightFunctorCompArrowToModIso C` at `Y` is
`arrowToModπ ((rightFunctor C).obj Y)`. -/
@[simp, grind =]
theorem rightFunctorCompArrowToModIso_inv_app (Y : C) :
    (rightFunctorCompArrowToModIso C).inv.app Y = arrowToModπ ((rightFunctor C).obj Y) :=
  rfl

variable (C) in
/-- When `C` has a zero object, the composite `RightFreyd.functor C ⋙ toMod C` is naturally
isomorphic to `modYoneda : C ⥤ (isFinitelyPresentedFunctor C).FullSubcategory`. -/
noncomputable def functorCompToModIso :
    functor C ⋙ toMod C ≅ modYoneda :=
  Functor.associator (rightFunctor C) (quotient C) (toMod C) ≪≫
    Functor.isoWhiskerLeft (rightFunctor C) (quotientCompToModIso C) ≪≫
      rightFunctorCompArrowToModIso C

/-- The forward component of `functorCompToModIso C` at `Y` is the inverse of
`arrowToModπ ((rightFunctor C).obj Y)`. -/
@[simp, grind =]
theorem functorCompToModIso_hom_app (Y : C) :
    (functorCompToModIso C).hom.app Y = inv (arrowToModπ ((rightFunctor C).obj Y)) := by
  change (𝟙 _ ≫ 𝟙 _) ≫ inv (arrowToModπ ((rightFunctor C).obj Y)) = _
  simp

/-- The inverse component of `functorCompToModIso C` at `Y` is
`arrowToModπ ((rightFunctor C).obj Y)`. -/
@[simp, grind =]
theorem functorCompToModIso_inv_app (Y : C) :
    (functorCompToModIso C).inv.app Y = arrowToModπ ((rightFunctor C).obj Y) := by
  change arrowToModπ ((rightFunctor C).obj Y) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

/-- Canceling `arrowToModπ ((rightFunctor C).obj Y)` against
`(functorCompToModIso C).hom.app Y` yields the identity. -/
@[reassoc]
theorem arrowToModπ_comp_functorCompToModIso_hom_app (Y : C) :
    arrowToModπ ((rightFunctor C).obj Y) ≫ (functorCompToModIso C).hom.app Y =
      𝟙 (modYoneda.obj Y) := by
  rw [functorCompToModIso_hom_app]
  exact IsIso.hom_inv_id (arrowToModπ ((rightFunctor C).obj Y))

end ZeroObject

/-! ### Finite biproducts and the Freyd–Auslander abelianity criterion on `RightFreyd C` -/

section BiproductsAndAbelian

variable [HasFiniteBiproducts C]

variable (C) in
/-- Compatibility of `equivalenceMod C` with `RightFreyd.functor C` and `TauCeti.modYoneda` when
`C` has finite biproducts. -/
noncomputable def functorCompEquivalenceModFunctorIso :
    functor C ⋙ (equivalenceMod C).functor ≅ modYoneda :=
  functorCompToModIso C

/-- The forward component of `functorCompEquivalenceModFunctorIso C` at `Y` is the inverse of
`arrowToModπ ((rightFunctor C).obj Y)`. -/
@[simp, grind =]
theorem functorCompEquivalenceModFunctorIso_hom_app (Y : C) :
    (functorCompEquivalenceModFunctorIso C).hom.app Y =
      inv (arrowToModπ ((rightFunctor C).obj Y)) :=
  functorCompToModIso_hom_app Y

/-- The inverse component of `functorCompEquivalenceModFunctorIso C` at `Y` is
`arrowToModπ ((rightFunctor C).obj Y)`. -/
@[simp, grind =]
theorem functorCompEquivalenceModFunctorIso_inv_app (Y : C) :
    (functorCompEquivalenceModFunctorIso C).inv.app Y =
      arrowToModπ ((rightFunctor C).obj Y) :=
  functorCompToModIso_inv_app Y

/-- When `C` has finite biproducts, `RightFreyd C` has a zero object. -/
instance instHasZeroObject : HasZeroObject (RightFreyd C) := by
  obtain ⟨Y, _⟩ := HasZeroObject.zero (C := C)
  refine ⟨⟨(quotient C).obj (Arrow.mk (𝟙 Y)), ?_⟩⟩
  refine IsZero.of_full_of_faithful_of_isZero (toMod C) _ ?_
  rw [toMod_obj_quotient_obj, IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  have h0 : IsZero (cokernel (preadditiveYoneda.map (𝟙 Y))) := by
    have : Epi (preadditiveYoneda.map (𝟙 Y)) := by
      rw [preadditiveYoneda.map_id]
      infer_instance
    exact isZero_cokernel_of_epi _
  exact (IsZero.iff_id_eq_zero _).1 h0

/-- When `C` has finite biproducts, `RightFreyd C` has all finite products. -/
instance instHasFiniteProducts : HasFiniteProducts (RightFreyd C) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toMod C)⟩

/-- When `C` has finite biproducts, `RightFreyd C` has all finite coproducts. -/
instance instHasFiniteCoproducts : HasFiniteCoproducts (RightFreyd C) :=
  ⟨fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence (toMod C)⟩

/-- When `C` has finite biproducts, `RightFreyd C` has binary biproducts. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (RightFreyd C) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- When `C` has finite biproducts, `RightFreyd C` has all finite biproducts. -/
instance instHasFiniteBiproducts : HasFiniteBiproducts (RightFreyd C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- For a preadditive category `C` with finite biproducts and weak kernels, `RightFreyd C` is an
abelian category, transferred along the additive equivalence `toMod C`. -/
@[instance_reducible]
noncomputable def abelian [HasWeakKernels C] : Abelian (RightFreyd C) :=
  abelianOfEquivalence (toMod C)

/-- When `C` has finite biproducts, `RightFreyd C` is abelian if and only if
`(isFinitelyPresentedFunctor C).FullSubcategory` (`mod C`) is abelian. -/
theorem nonempty_abelian_iff_nonempty_abelian_mod :
    Nonempty (Abelian (RightFreyd C)) ↔
      Nonempty (Abelian (isFinitelyPresentedFunctor C).FullSubcategory) :=
  ⟨fun ⟨_⟩ ↦ ⟨abelianOfEquivalence (equivalenceMod C).inverse⟩,
    fun ⟨_⟩ ↦ ⟨abelianOfEquivalence (toMod C)⟩⟩

/-- For a preadditive category `C` with finite biproducts, `C` has weak kernels if and only if
`mod C` is an abelian category. -/
theorem hasWeakKernels_iff_nonempty_abelian_mod :
    HasWeakKernels C ↔ Nonempty (Abelian (isFinitelyPresentedFunctor C).FullSubcategory) :=
  ⟨fun _ ↦ ⟨inferInstance⟩, fun ⟨_⟩ ↦ hasWeakKernels_of_abelian_mod⟩

/-- For a preadditive category `C` with finite biproducts, `C` has weak kernels if and only if
`RightFreyd C` is an abelian category. -/
theorem hasWeakKernels_iff_nonempty_abelian :
    HasWeakKernels C ↔ Nonempty (Abelian (RightFreyd C)) :=
  hasWeakKernels_iff_nonempty_abelian_mod.trans nonempty_abelian_iff_nonempty_abelian_mod.symm

/-- For a preadditive category `C` with finite biproducts, `isFinitelyPresentedFunctor C` is closed
under kernels in `Cᵒᵖ ⥤ AddCommGrpCat` if and only if `RightFreyd C` is abelian. -/
theorem isClosedUnderKernels_iff_nonempty_abelian :
    (isFinitelyPresentedFunctor C).IsClosedUnderKernels ↔ Nonempty (Abelian (RightFreyd C)) :=
  hasWeakKernels_iff_isClosedUnderKernels.symm.trans hasWeakKernels_iff_nonempty_abelian

variable (C) in
/-- **Freyd–Auslander Abelianity Criterion for `RightFreyd C`.** For a preadditive category `C`
with finite biproducts, the following assertions are equivalent:
1. `C` has weak kernels;
2. `isFinitelyPresentedFunctor C` is closed under kernels in `Cᵒᵖ ⥤ AddCommGrpCat`;
3. `(isFinitelyPresentedFunctor C).FullSubcategory` (`mod C`) is an abelian category;
4. `RightFreyd C` is an abelian category. -/
theorem tfae_abelian :
    [HasWeakKernels C,
      (isFinitelyPresentedFunctor C).IsClosedUnderKernels,
      Nonempty (Abelian (isFinitelyPresentedFunctor C).FullSubcategory),
      Nonempty (Abelian (RightFreyd C))].TFAE := by
  tfae_have 1 ↔ 2 := hasWeakKernels_iff_isClosedUnderKernels
  tfae_have 2 → 3 := fun _ ↦ ⟨inferInstance⟩
  tfae_have 3 ↔ 4 := nonempty_abelian_iff_nonempty_abelian_mod.symm
  tfae_have 3 → 1 := fun ⟨_⟩ ↦ hasWeakKernels_of_abelian_mod
  tfae_finish

end BiproductsAndAbelian

end CokernelPresentation

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- The class in `RightFreyd (SingleObj ℤ)` of the zero endomorphism `0 : ★ ⟶ ★`, representing the
rank-one free module `ℤ`. -/
noncomputable def singleObjIntZeroArrow : RightFreyd (SingleObj ℤ) :=
  (quotient (SingleObj ℤ)).obj (Arrow.mk (0 : SingleObj.star ℤ ⟶ SingleObj.star ℤ))

/-- The class in `RightFreyd (SingleObj ℤ)` of the identity endomorphism `𝟙 ★ : ★ ⟶ ★`,
representing the zero module. -/
noncomputable def singleObjIntIdArrow : RightFreyd (SingleObj ℤ) :=
  (quotient (SingleObj ℤ)).obj (Arrow.mk (𝟙 (SingleObj.star ℤ)))

/-- The identity arrow `𝟙 ★` represents a zero object in `RightFreyd (SingleObj ℤ)`. -/
theorem isZero_singleObjIntIdArrow : IsZero singleObjIntIdArrow := by
  rw [IsZero.iff_id_eq_zero]
  change (quotient (SingleObj ℤ)).map (𝟙 (Arrow.mk (𝟙 (SingleObj.star ℤ)))) = 0
  rw [quotient_map_eq_zero_iff]
  exact ⟨{ hom := 𝟙 (SingleObj.star ℤ), comm := by simp }⟩

/-- The zero arrow `0 : ★ ⟶ ★` is nonzero in `RightFreyd (SingleObj ℤ)`. -/
theorem not_isZero_singleObjIntZeroArrow : ¬ IsZero singleObjIntZeroArrow := by
  intro hZ
  have hid : (quotient (SingleObj ℤ)).map
      (𝟙 (Arrow.mk (0 : SingleObj.star ℤ ⟶ SingleObj.star ℤ))) = 0 :=
    (IsZero.iff_id_eq_zero _).1 hZ
  obtain ⟨s⟩ := (quotient_map_eq_zero_iff _).1 hid
  have hc : (1 : ℤ) - 0 = 0 * (s.hom : ℤ) := s.comm
  rw [sub_zero, zero_mul] at hc
  exact one_ne_zero hc

/-- `singleObjIntZeroArrow` and `singleObjIntIdArrow` are non-isomorphic in
`RightFreyd (SingleObj ℤ)`. -/
theorem not_nonempty_iso_singleObjIntZero_id :
    ¬ Nonempty (singleObjIntZeroArrow ≅ singleObjIntIdArrow) :=
  fun ⟨e⟩ ↦ not_isZero_singleObjIntZeroArrow (isZero_singleObjIntIdArrow.of_iso e)

/-- `RightFreyd (SingleObj ℤ)` is nontrivial on objects. -/
scoped instance instNontrivialRightFreydSingleObjInt : Nontrivial (RightFreyd (SingleObj ℤ)) :=
  ⟨singleObjIntZeroArrow, singleObjIntIdArrow, fun h ↦
    not_nonempty_iso_singleObjIntZero_id ⟨eqToIso h⟩⟩

/-- The endomorphism group of `singleObjIntZeroArrow` in `RightFreyd (SingleObj ℤ)` is
nontrivial. -/
scoped instance instNontrivialHomSingleObjIntZeroArrow :
    Nontrivial (singleObjIntZeroArrow ⟶ singleObjIntZeroArrow) :=
  ⟨0, 𝟙 singleObjIntZeroArrow, fun h ↦
    not_isZero_singleObjIntZeroArrow ((IsZero.iff_id_eq_zero _).2 h.symm)⟩

/-- The image of the trivial group `PUnit` in `RightFreyd AddCommGrpCat.{0}`. -/
noncomputable def addCommGrpZeroObj : RightFreyd AddCommGrpCat.{0} :=
  (functor AddCommGrpCat.{0}).obj (AddCommGrpCat.of PUnit)

/-- The image of `ℤ` in `RightFreyd AddCommGrpCat.{0}`. -/
noncomputable def addCommGrpIntObj : RightFreyd AddCommGrpCat.{0} :=
  (functor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)

/-- `addCommGrpZeroObj` is a zero object in `RightFreyd AddCommGrpCat.{0}`. -/
theorem isZero_addCommGrpZeroObj : IsZero addCommGrpZeroObj :=
  Functor.map_isZero (functor AddCommGrpCat.{0}) (by
    rw [IsZero.iff_id_eq_zero]
    ext x)

/-- `addCommGrpIntObj` is nonzero in `RightFreyd AddCommGrpCat.{0}`. -/
theorem not_isZero_addCommGrpIntObj : ¬ IsZero addCommGrpIntObj := by
  intro hZ
  have hZ' : IsZero (AddCommGrpCat.of ℤ) :=
    IsZero.of_full_of_faithful_of_isZero (functor AddCommGrpCat.{0}) _ hZ
  have hid := (IsZero.iff_id_eq_zero _).1 hZ'
  exact one_ne_zero (ConcreteCategory.congr_hom hid (1 : ℤ))

/-- `addCommGrpZeroObj` and `addCommGrpIntObj` are non-isomorphic in
`RightFreyd AddCommGrpCat.{0}`. -/
theorem not_nonempty_iso_addCommGrpZero_int :
    ¬ Nonempty (addCommGrpZeroObj ≅ addCommGrpIntObj) :=
  fun ⟨e⟩ ↦ not_isZero_addCommGrpIntObj (isZero_addCommGrpZeroObj.of_iso e.symm)

/-- `RightFreyd AddCommGrpCat.{0}` is nontrivial on objects. -/
scoped instance instNontrivialRightFreydAddCommGrpCat : Nontrivial (RightFreyd AddCommGrpCat.{0}) :=
  ⟨addCommGrpZeroObj, addCommGrpIntObj, fun h ↦
    not_nonempty_iso_addCommGrpZero_int ⟨eqToIso h⟩⟩

/-- The endomorphism group of `addCommGrpIntObj` in `RightFreyd AddCommGrpCat.{0}` is
nontrivial. -/
scoped instance instNontrivialHomAddCommGrpIntObj :
    Nontrivial (addCommGrpIntObj ⟶ addCommGrpIntObj) :=
  ⟨0, 𝟙 addCommGrpIntObj, fun h ↦
    not_isZero_addCommGrpIntObj ((IsZero.iff_id_eq_zero _).2 h.symm)⟩

/-- `RightFreyd AddCommGrpCat.{0}` is a nontrivial abelian category. -/
theorem nonempty_abelian_rightFreyd_addCommGrpCat :
    Nonempty (Abelian (RightFreyd AddCommGrpCat.{0})) :=
  ⟨abelian⟩

end Witnesses

end CategoryTheory.Preadditive.RightFreyd
