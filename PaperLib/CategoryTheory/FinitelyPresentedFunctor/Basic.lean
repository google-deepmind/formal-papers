module

public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic

/-!
# Shared Presentation and Cokernel Infrastructure for Finitely Presented Functors

For a preadditive category `C`, this module provides shared cokernel-presentation primitives for
`mod C = (TauCeti.isFinitelyPresentedFunctor C).FullSubcategory` used across the right Freyd
equivalence, universal cokernel completion, Auslander's formula, and injective-object modules:

- every cokernel `cokernel (preadditiveYoneda.map f)` of a representable morphism is finitely
  presented (`TauCeti.isFinitelyPresentedFunctor_cokernel_preadditiveYoneda`), yielding a canonical
  cokernel object `TauCeti.modCokernelObj f` in `mod C` with colimit cofork
  `TauCeti.modCokernelIsColimit f`;
- colimit cokernel coforks presenting `F : mod C` by `f : X ⟶ Y` transfer bidirectionally between
  `Cᵒᵖ ⥤ AddCommGrpCat` and `mod C` without biproduct hypotheses on `C`
  (`TauCeti.isColimitModYonedaCokernelCofork`, `TauCeti.isColimitPreadditiveYonedaOfModYoneda`),
  and under `[HasFiniteBiproducts C]` every object of `mod C` admits a single-representable
  colimit cokernel presentation (`TauCeti.isFinitelyPresentedFunctor_iff_exists_single_isColimit`,
  `TauCeti.exists_isColimit_cokernelCofork_modYoneda`);
- vanishing of a precomposition `preadditiveYoneda.map f ≫ p = 0` is characterized pointwise by
  `p.app (op Y) f = 0` (`TauCeti.preadditiveYoneda_map_comp_eq_zero_iff`).

## Main declarations

- `TauCeti.isFinitelyPresentedFunctor_cokernel_preadditiveYoneda`:
  `cokernel (preadditiveYoneda.map f)` is finitely presented for every morphism `f : X ⟶ Y` in `C`.
- `TauCeti.isColimitModYonedaCokernelCofork`: lifts a colimit cokernel cofork of
  `preadditiveYoneda.map f` in `Cᵒᵖ ⥤ AddCommGrpCat` to a colimit cokernel cofork of
  `modYoneda.map f` in `mod C`.
- `TauCeti.modCokernelObj`, `TauCeti.modCokernelObj_def`, `TauCeti.modCokernelObj_obj`,
  `TauCeti.modCokernelIsColimit`: canonical cokernel object of `modYoneda.map f` in `mod C` and
  its colimit cokernel cofork.
- `TauCeti.isColimitPreadditiveYonedaOfModYoneda`: projects a colimit cokernel cofork of
  `modYoneda.map f` in `mod C` back to a colimit cokernel cofork of `preadditiveYoneda.map f` in
  `Cᵒᵖ ⥤ AddCommGrpCat` without assuming binary biproducts in `C`.
- `TauCeti.isFinitelyPresentedFunctor_iff_exists_single_isColimit`,
  `TauCeti.exists_isColimit_cokernelCofork_modYoneda`: under `[HasFiniteBiproducts C]`, every
  `F : mod C` admits a single-representable colimit cokernel presentation
  `modYoneda.obj X ⟶ modYoneda.obj Y ⟶ F` inside `mod C`.
- `TauCeti.preadditiveYoneda_map_comp_eq_zero_iff`: Yoneda vanishing criterion
  `preadditiveYoneda.map f ≫ p = 0 ↔ p.app (op Y) f = 0`.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti

section CokernelPresentations

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- For every morphism `f : X ⟶ Y` in a preadditive category `C`, the cokernel of
`preadditiveYoneda.map f` is a finitely presented contravariant functor. -/
theorem isFinitelyPresentedFunctor_cokernel_preadditiveYoneda {X Y : C} (f : X ⟶ Y) :
    IsFinitelyPresentedFunctor (cokernel (preadditiveYoneda.map f)) :=
  IsFinitelyPresentedFunctor.cokernel (preadditiveYoneda.map f)
    (isFinitelyGeneratedFunctor_preadditiveYoneda_obj X)
    (isFinitelyPresentedFunctor_preadditiveYoneda_obj Y)

/-- A colimit cokernel cofork in `Cᵒᵖ ⥤ AddCommGrpCat` presenting `F.obj` as a cokernel of
`preadditiveYoneda.map f` lifts to a colimit cokernel cofork of `modYoneda.map f` in `mod C`. -/
noncomputable def isColimitModYonedaCokernelCofork
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : preadditiveYoneda.obj Y ⟶ F.obj} {w : preadditiveYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    IsColimit (CokernelCofork.ofπ (f := modYoneda.map f)
      (ObjectProperty.homMk p : modYoneda.obj Y ⟶ F) (ObjectProperty.hom_ext _ w)) :=
  isColimitOfReflects (isFinitelyPresentedFunctor C).ι
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (hc :))

/-- The canonical cokernel object of `modYoneda.map f` in `mod C`, realized by
`cokernel (preadditiveYoneda.map f)`. -/
noncomputable def modCokernelObj {X Y : C} (f : X ⟶ Y) :
    (isFinitelyPresentedFunctor C).FullSubcategory :=
  ⟨cokernel (preadditiveYoneda.map f), isFinitelyPresentedFunctor_cokernel_preadditiveYoneda f⟩

/-- Defining equation for `TauCeti.modCokernelObj`. -/
theorem modCokernelObj_def {X Y : C} (f : X ⟶ Y) :
    modCokernelObj f =
      ⟨cokernel (preadditiveYoneda.map f),
        isFinitelyPresentedFunctor_cokernel_preadditiveYoneda f⟩ :=
  rfl

/-- The underlying functor of `modCokernelObj f` is `cokernel (preadditiveYoneda.map f)`. -/
@[simp, grind =]
theorem modCokernelObj_obj {X Y : C} (f : X ⟶ Y) :
    (modCokernelObj f).obj = cokernel (preadditiveYoneda.map f) :=
  rfl

/-- The canonical cokernel projection `cokernel.π (preadditiveYoneda.map f)` exhibits
`modCokernelObj f` as a cokernel of `modYoneda.map f` inside `mod C`. -/
noncomputable def modCokernelIsColimit {X Y : C} (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (f := modYoneda.map f)
      (ObjectProperty.homMk (cokernel.π (preadditiveYoneda.map f)) :
        modYoneda.obj Y ⟶ modCokernelObj f)
      (ObjectProperty.hom_ext _ (cokernel.condition _))) :=
  isColimitModYonedaCokernelCofork (w := cokernel.condition _)
    (cokernelIsCokernel (preadditiveYoneda.map f))

/-- Conversely, every colimit cokernel cofork of `modYoneda.map f` in `mod C` projects to a colimit
cokernel cofork of `preadditiveYoneda.map f` in `Cᵒᵖ ⥤ AddCommGrpCat` (without assuming binary
biproducts in `C`, since `cokernel (preadditiveYoneda.map f)` already belongs to `mod C`). -/
noncomputable def isColimitPreadditiveYonedaOfModYoneda
    {F : (isFinitelyPresentedFunctor C).FullSubcategory} {X Y : C} {f : X ⟶ Y}
    {p : modYoneda.obj Y ⟶ F} {w : modYoneda.map f ≫ p = 0}
    (hc : IsColimit (CokernelCofork.ofπ p w)) :
    IsColimit (CokernelCofork.ofπ (f := preadditiveYoneda.map f) p.hom
      (by simpa using (isFinitelyPresentedFunctor C).ι.congr_map w)) := by
  let hcCf := modCokernelIsColimit f
  let e : modCokernelObj f ≅ F := hcCf.coconePointUniqueUpToIso hc
  have he : cokernel.π (preadditiveYoneda.map f) ≫ e.hom.hom = p.hom :=
    congrArg InducedCategory.Hom.hom
      (hcCf.comp_coconePointUniqueUpToIso_hom hc WalkingParallelPair.one)
  exact IsColimit.ofIsoColimit (cokernelIsCokernel (preadditiveYoneda.map f))
    (Cofork.ext ((isFinitelyPresentedFunctor C).ι.mapIso e) (by simpa using he))

/-- With finite biproducts, a functor `F : Cᵒᵖ ⥤ AddCommGrpCat` is finitely presented if and only
if it is a cokernel of `preadditiveYoneda.map f` for a single morphism `f : X ⟶ Y` in `C`. -/
theorem isFinitelyPresentedFunctor_iff_exists_single_isColimit [HasFiniteBiproducts C]
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} :
    IsFinitelyPresentedFunctor F ↔
      ∃ (X Y : C) (f : X ⟶ Y) (p : preadditiveYoneda.obj Y ⟶ F)
        (h : preadditiveYoneda.map f ≫ p = 0),
        Nonempty (IsColimit (CokernelCofork.ofπ p h)) := by
  rw [isFinitelyPresentedFunctor_iff_exists_single]
  constructor
  · rintro ⟨X, Y, f, p, h, _, hS⟩
    exact ⟨X, Y, f, p, h, ⟨hS.gIsCokernel⟩⟩
  · rintro ⟨X, Y, f, p, h, ⟨hc⟩⟩
    exact ⟨X, Y, f, p, h, Cofork.IsColimit.epi hc, ShortComplex.exact_of_g_is_cokernel _ hc⟩

/-- Under `[HasFiniteBiproducts C]`, every finitely presented functor `F : mod C` admits a colimit
cokernel presentation `modYoneda.obj X ⟶ modYoneda.obj Y ⟶ F` inside `mod C`. -/
theorem exists_isColimit_cokernelCofork_modYoneda [HasFiniteBiproducts C]
    (F : (isFinitelyPresentedFunctor C).FullSubcategory) :
    ∃ (X Y : C) (f : X ⟶ Y) (p : modYoneda.obj Y ⟶ F) (hfp : modYoneda.map f ≫ p = 0),
      Nonempty (IsColimit (CokernelCofork.ofπ p hfp)) := by
  obtain ⟨X, Y, f, p, hfp, ⟨hc⟩⟩ :=
    isFinitelyPresentedFunctor_iff_exists_single_isColimit.1 F.property
  exact ⟨X, Y, f, ObjectProperty.homMk p, ObjectProperty.hom_ext _ hfp,
    ⟨isColimitModYonedaCokernelCofork hc⟩⟩

/-- Precomposition of a natural transformation `p : preadditiveYoneda.obj Z ⟶ F` with
`preadditiveYoneda.map f` vanishes if and only if `p` kills `f` at `op Y`. -/
theorem preadditiveYoneda_map_comp_eq_zero_iff {Y Z : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    (f : Y ⟶ Z) (p : preadditiveYoneda.obj Z ⟶ F) :
    preadditiveYoneda.map f ≫ p = 0 ↔ p.app (op Y) f = 0 := by
  have key : (preadditiveYoneda.map f ≫ p).app (op Y) (𝟙 Y) = p.app (op Y) f := by
    rw [NatTrans.comp_app]
    refine (ConcreteCategory.comp_apply _ _ _).trans ?_
    rw [preadditiveYoneda_map_app_apply, Category.id_comp]
  have hzero (x : (preadditiveYoneda.obj Y).obj (op Y)) :
      (0 : preadditiveYoneda.obj Y ⟶ F).app (op Y) x = 0 := by
    simp
  refine ⟨fun h ↦ key.symm.trans ((congrArg (fun α ↦ α.app (op Y) (𝟙 Y)) h).trans (hzero _)),
    fun h ↦ preadditiveYoneda_obj_hom_ext (key.trans (h.trans (hzero _).symm))⟩

end CokernelPresentations

end TauCeti
