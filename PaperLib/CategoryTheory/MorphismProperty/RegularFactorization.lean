module

public import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
public import PaperLib.CategoryTheory.MorphismProperty.StrongEpiMono
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.RegularCategory.Basic
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs

/-!
# Strong Epimorphism–Monomorphism Orthogonal Factorization Systems

This module establishes the orthogonal factorization systems arising from strong epimorphisms,
strong monomorphisms, epimorphisms, monomorphisms, regular epimorphisms, and regular monomorphisms,
together with their characterizations and canonical specializations to regular categories, abelian
categories, categories with subobject classifiers, and thin categories.

## Main declarations
- `CategoryTheory.StrongEpiCategory.strongMonoCategory`,
  `CategoryTheory.StrongMonoCategory.strongEpiCategory`,
  `CategoryTheory.strongEpiCategory_iff_strongMonoCategory`,
  `CategoryTheory.instStrongEpiCategoryOfIsRegularMonoCategory`,
  `CategoryTheory.instStrongMonoCategoryOfIsRegularEpiCategory`,
  `CategoryTheory.strongEpiCategory_of_hasSubobjectClassifier`,
  `CategoryTheory.strongEpi_iff_isRegularEpi`,
  `CategoryTheory.strongEpiCategory_iff_isRegularEpiCategory`,
  `CategoryTheory.strongEpiCategory_of_balanced`,
  `CategoryTheory.strongEpiCategory_iff_balanced`:
  equivalence of `StrongEpiCategory` and `StrongMonoCategory` on any category, automatic strongness
  of epimorphisms in regular-monomorphism and subobject-classifier categories, coincidence of
  strong and regular epimorphisms in regular categories, and equivalence with `Balanced` under
  strong epi–mono factorizations.
- `MorphismProperty.instIsOrthogonalFactorizationStrongEpimorphismsMonomorphisms`,
  `MorphismProperty.isOrthogonalFactorization_strongEpimorphisms_monomorphisms_iff`,
  `MorphismProperty.instIsOrthogonalFactorizationEpimorphismsStrongMonomorphisms`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_strongMonomorphisms_iff`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_strongMonomorphisms_of_op`,
  `MorphismProperty.instIsOrthogonalFactorizationEpimorphismsMonomorphisms`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_monomorphisms_iff`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_monomorphisms_iff_op`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_monomorphisms_iff_balanced`:
  the `(strongEpimorphisms C, monomorphisms C)`, `(epimorphisms C, strongMonomorphisms C)`, and
  `(epimorphisms C, monomorphisms C)` orthogonal factorization systems and their exact
  necessary-and-sufficient characterizations.
- `MorphismProperty.imageMapFactorizationData`,
  `MorphismProperty.factorizationUniqueIso_strongEpiMono_eq_isoExt`,
  `MorphismProperty.factorizationUniqueIso_imageMapFactorizationData_eq_isoStrongEpiMono`,
  `MorphismProperty.factorizationUniqueIso_abelian_coimage_image`:
  canonical agreement between `factorizationUniqueIso` and categorical image comparison
  isomorphisms (`Limits.IsImage.isoExt`, `Limits.image.isoStrongEpiMono`, and
  `Abelian.coimageIsoImage`).
- `MorphismProperty.isOrthogonalFactorization_strongEpimorphisms_monomorphisms_of_regular`,
  `MorphismProperty.instIsOrthogonalFactorizationRegularEpiMonomorphisms`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_monomorphisms_iff_isRegularEpiCategory`,
  `MorphismProperty.isOrthogonalFactorization_strongEpimorphisms_monomorphisms_of_abelian`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_monomorphisms_of_abelian`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_strongMonomorphisms_of_abelian`,
  `MorphismProperty.isOrthogonalFactorization_regularEpi_regularMono_of_abelian`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_monomorphisms_of_isRegularMonoCategory`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_regularMono_of_isRegularMonoCategory`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_monomorphisms_of_hasSubobjectClassifier`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_monomorphisms_of_regular_of_classifier`:
  specializations to regular categories, abelian categories, regular-monomorphism categories, and
  categories with subobject classifiers (including elementary toposes).
- `MorphismProperty.hasStrongEpiMonoFactorisations_of_isThin`,
  `MorphismProperty.isOrthogonalFactorization_strongEpimorphisms_monomorphisms_fin2`,
  `MorphismProperty.isOrthogonalFactorization_epimorphisms_strongMonomorphisms_fin2`,
  `MorphismProperty.not_isOrthogonalFactorization_epimorphisms_monomorphisms_fin2`,
  `MorphismProperty.exists_epi_and_mono_not_isIso_fin2`:
  thin-category factorizations and concrete `[Nontrivial]` walking-arrow (`Fin 2`) witnesses
  separating `strongEpimorphisms` from `epimorphisms` and `strongMonomorphisms` from
  `monomorphisms` while refuting `(epimorphisms (Fin 2), monomorphisms (Fin 2))` orthogonality.

## References

* Wieslaw Kubiś, *Universal monoid actions: the power of freedom*, arXiv:2307.15937 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Category Limits

section StrongAndRegularCategories

variable {C : Type u} [Category.{v} C]

/-- If every epimorphism in `C` is strong, then every monomorphism in `C` is strong, since both
conditions express diagonal lifting of all epimorphisms against all monomorphisms. -/
theorem StrongEpiCategory.strongMonoCategory [StrongEpiCategory C] : StrongMonoCategory C where
  strongMono_of_mono m _ :=
    { mono := inferInstance
      rlp := fun _ _ e _ ↦ by
        have : StrongEpi e := strongEpi_of_epi e
        infer_instance }

/-- If every monomorphism in `C` is strong, then every epimorphism in `C` is strong, since both
conditions express diagonal lifting of all epimorphisms against all monomorphisms. -/
theorem StrongMonoCategory.strongEpiCategory [StrongMonoCategory C] : StrongEpiCategory C where
  strongEpi_of_epi e _ :=
    { epi := inferInstance
      llp := fun _ _ m _ ↦ by
        have : StrongMono m := strongMono_of_mono m
        infer_instance }

/-- On any category `C`, every epimorphism is strong if and only if every monomorphism is
strong. -/
theorem strongEpiCategory_iff_strongMonoCategory :
    StrongEpiCategory C ↔ StrongMonoCategory C :=
  ⟨fun _ ↦ StrongEpiCategory.strongMonoCategory, fun _ ↦ StrongMonoCategory.strongEpiCategory⟩

/-- In any category in which every monomorphism is regular, every epimorphism is automatically a
strong epimorphism. -/
instance (priority := 100) instStrongEpiCategoryOfIsRegularMonoCategory [IsRegularMonoCategory C] :
    StrongEpiCategory C :=
  StrongMonoCategory.strongEpiCategory

/-- In any category in which every epimorphism is regular, every monomorphism is automatically a
strong monomorphism. -/
instance (priority := 100) instStrongMonoCategoryOfIsRegularEpiCategory [IsRegularEpiCategory C] :
    StrongMonoCategory C :=
  StrongEpiCategory.strongMonoCategory

/-- Every category admitting a subobject classifier is a strong epimorphism category (since every
monomorphism is classified as the pullback of `truth` and is therefore regular). -/
theorem strongEpiCategory_of_hasSubobjectClassifier (C : Type*) [Category* C]
    [HasSubobjectClassifier C] : StrongEpiCategory C :=
  inferInstance

/-- In a regular category, a morphism is a strong epimorphism if and only if it is a regular
epimorphism. -/
theorem strongEpi_iff_isRegularEpi [Regular C] {X Y : C} (f : X ⟶ Y) :
    StrongEpi f ↔ IsRegularEpi f :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- A regular category is a strong epimorphism category if and only if every epimorphism in `C` is
regular. -/
theorem strongEpiCategory_iff_isRegularEpiCategory [Regular C] :
    StrongEpiCategory C ↔ IsRegularEpiCategory C :=
  ⟨fun _ ↦ ⟨fun f _ ↦ by
    have : StrongEpi f := strongEpi_of_epi f
    exact (strongEpi_iff_isRegularEpi f).mp this⟩,
   fun _ ↦ inferInstance⟩

/-- In a category admitting strong epimorphism–monomorphism factorizations, if `C` is balanced
(every morphism that is both epic and monic is an isomorphism), then every epimorphism in `C` is
strong. -/
theorem strongEpiCategory_of_balanced [HasStrongEpiMonoFactorisations C] [Balanced C] :
    StrongEpiCategory C where
  strongEpi_of_epi {X Y} e he := by
    let F : StrongEpiMonoFactorisation e := (HasStrongEpiMonoFactorisations.has_fac e).some
    have he_fac : Epi (F.e ≫ F.m) := F.fac.symm ▸ he
    have hm_epi : Epi F.m := epi_of_epi F.e F.m
    have hm_iso : IsIso F.m := isIso_of_mono_of_epi F.m
    exact F.fac ▸ strongEpi_comp F.e F.m

/-- Under `HasStrongEpiMonoFactorisations C`, `C` is a `StrongEpiCategory` if and only if `C` is
`Balanced`. -/
theorem strongEpiCategory_iff_balanced [HasStrongEpiMonoFactorisations C] :
    StrongEpiCategory C ↔ Balanced C :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ strongEpiCategory_of_balanced⟩

end StrongAndRegularCategories

namespace MorphismProperty

section OrthogonalSystems

variable {C : Type u} [Category.{v} C]

/-- Whenever every morphism in `C` factors as a strong epimorphism followed by a monomorphism,
`(strongEpimorphisms C, monomorphisms C)` is an orthogonal factorization system on `C`. -/
theorem isOrthogonalFactorization_strongEpimorphisms_monomorphisms_of_fac
    [HasFactorization (strongEpimorphisms C) (monomorphisms C)] :
    IsOrthogonalFactorization (strongEpimorphisms C) (monomorphisms C) :=
  IsOrthogonalFactorization.mk_of_ullp_urlp (strongEpimorphisms C) (monomorphisms C)
    strongEpimorphisms_eq_ullp_monomorphisms_of_hasFactorization.symm
    monomorphisms_eq_urlp_strongEpimorphisms_of_hasFactorization.symm

/-- In any category admitting strong epimorphism–monomorphism factorizations,
`(strongEpimorphisms C, monomorphisms C)` forms an orthogonal factorization system. -/
instance instIsOrthogonalFactorizationStrongEpimorphismsMonomorphisms
    [Limits.HasStrongEpiMonoFactorisations C] :
    IsOrthogonalFactorization (strongEpimorphisms C) (monomorphisms C) :=
  isOrthogonalFactorization_strongEpimorphisms_monomorphisms_of_fac

/-- `(strongEpimorphisms C, monomorphisms C)` is an orthogonal factorization system on `C` if and
only if `HasFactorization (strongEpimorphisms C) (monomorphisms C)` holds. -/
theorem isOrthogonalFactorization_strongEpimorphisms_monomorphisms_iff_fac :
    IsOrthogonalFactorization (strongEpimorphisms C) (monomorphisms C) ↔
      HasFactorization (strongEpimorphisms C) (monomorphisms C) :=
  ⟨fun h ↦ ((isOrthogonalFactorization_iff _ _).mp h).2.2.1,
   fun _ ↦ isOrthogonalFactorization_strongEpimorphisms_monomorphisms_of_fac⟩

/-- `(strongEpimorphisms C, monomorphisms C)` is an orthogonal factorization system on `C` if and
only if `C` admits strong epimorphism–monomorphism factorizations. -/
theorem isOrthogonalFactorization_strongEpimorphisms_monomorphisms_iff :
    IsOrthogonalFactorization (strongEpimorphisms C) (monomorphisms C) ↔
      Limits.HasStrongEpiMonoFactorisations C := by
  rw [isOrthogonalFactorization_strongEpimorphisms_monomorphisms_iff_fac,
    hasStrongEpiMonoFactorisations_iff_hasFactorization]

/-- Under `Limits.HasStrongEpiMonoFactorisations C`, the unique left lifting class of
`monomorphisms C` equals `strongEpimorphisms C`. -/
theorem ullp_monomorphisms_eq_strongEpimorphisms [Limits.HasStrongEpiMonoFactorisations C] :
    (monomorphisms C).ullp = strongEpimorphisms C :=
  ullp_eq_of_isOrthogonalFactorization (strongEpimorphisms C) (monomorphisms C)

/-- Under `Limits.HasStrongEpiMonoFactorisations C`, the unique right lifting class of
`strongEpimorphisms C` equals `monomorphisms C`. -/
theorem urlp_strongEpimorphisms_eq_monomorphisms [Limits.HasStrongEpiMonoFactorisations C] :
    (strongEpimorphisms C).urlp = monomorphisms C :=
  urlp_eq_of_isOrthogonalFactorization (strongEpimorphisms C) (monomorphisms C)

/-- In a category admitting strong epimorphism–monomorphism factorizations, a morphism is a strong
epimorphism if and only if it lies in `(monomorphisms C).ullp` (its epimorphism property is
automatic). -/
theorem strongEpi_iff_ullp_monomorphisms [Limits.HasStrongEpiMonoFactorisations C]
    {A B : C} (f : A ⟶ B) :
    StrongEpi f ↔ (monomorphisms C).ullp f := by
  rw [ullp_monomorphisms_eq_strongEpimorphisms, strongEpimorphisms.iff]

/-- Whenever every morphism in `C` factors as an epimorphism followed by a strong monomorphism,
`(epimorphisms C, strongMonomorphisms C)` forms an orthogonal factorization system on `C`. -/
instance instIsOrthogonalFactorizationEpimorphismsStrongMonomorphisms
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] :
    IsOrthogonalFactorization (epimorphisms C) (strongMonomorphisms C) :=
  IsOrthogonalFactorization.mk_of_ullp_urlp (epimorphisms C) (strongMonomorphisms C)
    epimorphisms_eq_ullp_strongMonomorphisms_of_hasFactorization.symm
    strongMonomorphisms_eq_urlp_epimorphisms_of_hasFactorization.symm

/-- `(epimorphisms C, strongMonomorphisms C)` is an orthogonal factorization system on `C` if and
only if `HasFactorization (epimorphisms C) (strongMonomorphisms C)` holds. -/
theorem isOrthogonalFactorization_epimorphisms_strongMonomorphisms_iff :
    IsOrthogonalFactorization (epimorphisms C) (strongMonomorphisms C) ↔
      HasFactorization (epimorphisms C) (strongMonomorphisms C) :=
  ⟨fun h ↦ ((isOrthogonalFactorization_iff _ _).mp h).2.2.1, fun _ ↦ inferInstance⟩

/-- Dual `(epimorphisms C, strongMonomorphisms C)` orthogonal factorization system on `C` induced
by strong epimorphism–monomorphism factorizations on `Cᵒᵖ`. -/
theorem isOrthogonalFactorization_epimorphisms_strongMonomorphisms_of_op
    [Limits.HasStrongEpiMonoFactorisations Cᵒᵖ] :
    IsOrthogonalFactorization (epimorphisms C) (strongMonomorphisms C) := by
  have := hasFactorization_epimorphisms_strongMonomorphisms_of_op (C := C)
  infer_instance

/-- `(epimorphisms C, strongMonomorphisms C)` is an orthogonal factorization system on `C` if and
only if `Cᵒᵖ` admits strong epimorphism–monomorphism factorizations. -/
theorem isOrthogonalFactorization_epimorphisms_strongMonomorphisms_iff_op :
    IsOrthogonalFactorization (epimorphisms C) (strongMonomorphisms C) ↔
      Limits.HasStrongEpiMonoFactorisations Cᵒᵖ := by
  rw [← isOrthogonalFactorization_op_iff, strongMonomorphisms_op, epimorphisms_op,
    isOrthogonalFactorization_strongEpimorphisms_monomorphisms_iff]

/-- Every morphism in `C` factors into `epimorphisms C` followed by `strongMonomorphisms C` if and
only if `Cᵒᵖ` admits strong epimorphism–monomorphism factorizations. -/
theorem hasFactorization_epimorphisms_strongMonomorphisms_iff_op :
    HasFactorization (epimorphisms C) (strongMonomorphisms C) ↔
      Limits.HasStrongEpiMonoFactorisations Cᵒᵖ := by
  rw [← isOrthogonalFactorization_epimorphisms_strongMonomorphisms_iff,
    isOrthogonalFactorization_epimorphisms_strongMonomorphisms_iff_op]

/-- Under `HasFactorization (epimorphisms C) (strongMonomorphisms C)`, the unique right
lifting class of `epimorphisms C` equals `strongMonomorphisms C`. -/
theorem urlp_epimorphisms_eq_strongMonomorphisms
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] :
    (epimorphisms C).urlp = strongMonomorphisms C :=
  urlp_eq_of_isOrthogonalFactorization (epimorphisms C) (strongMonomorphisms C)

/-- Under `HasFactorization (epimorphisms C) (strongMonomorphisms C)`, the unique left
lifting class of `strongMonomorphisms C` equals `epimorphisms C`. -/
theorem ullp_strongMonomorphisms_eq_epimorphisms
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] :
    (strongMonomorphisms C).ullp = epimorphisms C :=
  ullp_eq_of_isOrthogonalFactorization (epimorphisms C) (strongMonomorphisms C)

/-- Under `HasFactorization (epimorphisms C) (strongMonomorphisms C)`, a morphism is a strong
monomorphism if and only if it lies in `(epimorphisms C).urlp` (its monomorphism property is
automatic). -/
theorem strongMono_iff_urlp_epimorphisms
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] {X Y : C} (f : X ⟶ Y) :
    StrongMono f ↔ (epimorphisms C).urlp f := by
  rw [urlp_epimorphisms_eq_strongMonomorphisms, strongMonomorphisms.iff]

/-- In a `StrongEpiCategory` admitting strong epimorphism–monomorphism factorizations,
`(epimorphisms C, monomorphisms C)` forms an orthogonal factorization system on `C`. -/
instance instIsOrthogonalFactorizationEpimorphismsMonomorphisms
    [Limits.HasStrongEpiMonoFactorisations C] [StrongEpiCategory C] :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) := by
  rw [← strongEpimorphisms_eq_epimorphisms]
  infer_instance

/-- In a `StrongEpiCategory` where every morphism factors as an epimorphism followed by a
monomorphism, `(epimorphisms C, monomorphisms C)` is an orthogonal factorization system. -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_of_fac
    [HasFactorization (epimorphisms C) (monomorphisms C)] [StrongEpiCategory C] :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) := by
  have : HasFactorization (strongEpimorphisms C) (monomorphisms C) := by
    rwa [strongEpimorphisms_eq_epimorphisms]
  have := isOrthogonalFactorization_strongEpimorphisms_monomorphisms_of_fac (C := C)
  rwa [strongEpimorphisms_eq_epimorphisms] at this

/-- Exact characterization of the epimorphism–monomorphism orthogonal factorization system:
`(epimorphisms C, monomorphisms C)` is an orthogonal factorization system on `C` if and only if `C`
admits strong epimorphism–monomorphism factorizations and is a `StrongEpiCategory`. -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_iff :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) ↔
      Limits.HasStrongEpiMonoFactorisations C ∧ StrongEpiCategory C := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have hsec : StrongEpiCategory C :=
    strongEpiCategory_iff_epimorphisms_le_ullp_monomorphisms.mpr
      (@ullp_eq_of_isOrthogonalFactorization _ _ (epimorphisms C) (monomorphisms C) h).ge
  refine ⟨?_, hsec⟩
  rw [← isOrthogonalFactorization_strongEpimorphisms_monomorphisms_iff,
    strongEpimorphisms_eq_epimorphisms]
  exact h

/-- `(epimorphisms C, monomorphisms C)` is an orthogonal factorization system on `C` if and only if
every morphism factors into `epimorphisms C` followed by `monomorphisms C` and `C` is a
`StrongEpiCategory`. -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_iff_fac :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) ↔
      HasFactorization (epimorphisms C) (monomorphisms C) ∧ StrongEpiCategory C := by
  refine ⟨fun h ↦ ?_,
    fun ⟨_, _⟩ ↦ isOrthogonalFactorization_epimorphisms_monomorphisms_of_fac⟩
  exact ⟨((isOrthogonalFactorization_iff _ _).mp h).2.2.1,
    (isOrthogonalFactorization_epimorphisms_monomorphisms_iff.mp h).2⟩

/-- Dual characterization of the epimorphism–monomorphism orthogonal factorization system:
`(epimorphisms C, monomorphisms C)` is an orthogonal factorization system on `C` if and only if
`HasFactorization (epimorphisms C) (strongMonomorphisms C)` and `StrongMonoCategory C` hold. -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_iff_op :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) ↔
      HasFactorization (epimorphisms C) (strongMonomorphisms C) ∧ StrongMonoCategory C := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · have hsmc : StrongMonoCategory C :=
      strongMonoCategory_iff_monomorphisms_le_urlp_epimorphisms.mpr
        (@urlp_eq_of_isOrthogonalFactorization _ _ (epimorphisms C) (monomorphisms C) h).ge
    refine ⟨?_, hsmc⟩
    rw [strongMonomorphisms_eq_monomorphisms]
    exact ((isOrthogonalFactorization_iff _ _).mp h).2.2.1
  · rw [← strongMonomorphisms_eq_monomorphisms]
    infer_instance

/-- Balanced-category characterization of the epimorphism–monomorphism orthogonal factorization
system: `(epimorphisms C, monomorphisms C)` is an orthogonal factorization system on `C` if and
only if `C` admits strong epimorphism–monomorphism factorizations and `C` is `Balanced`. -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_iff_balanced :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) ↔
      Limits.HasStrongEpiMonoFactorisations C ∧ Balanced C := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · obtain ⟨hfac, hsec⟩ := isOrthogonalFactorization_epimorphisms_monomorphisms_iff.mp h
    exact ⟨hfac, inferInstance⟩
  · have := strongEpiCategory_of_balanced (C := C)
    infer_instance

end OrthogonalSystems

section ImageComparison

variable {C : Type u} [Category.{v} C] [Limits.HasStrongEpiMonoFactorisations C]

/-- Canonical `(strongEpimorphisms C, monomorphisms C)` factorization data of `f : X ⟶ Y` through
its categorical image `Limits.image f`. -/
noncomputable def imageMapFactorizationData {X Y : C} (f : X ⟶ Y) :
    MapFactorizationData (strongEpimorphisms C) (monomorphisms C) f where
  Z := Limits.image f
  i := Limits.factorThruImage f
  p := Limits.image.ι f
  fac := Limits.image.fac f
  hi := strongEpimorphisms.infer_property (Limits.factorThruImage f)
  hp := monomorphisms.infer_property (Limits.image.ι f)

/-- Definitional unfolding lemma for `imageMapFactorizationData`. -/
lemma imageMapFactorizationData_def {X Y : C} (f : X ⟶ Y) :
    imageMapFactorizationData f =
      { Z := Limits.image f
        i := Limits.factorThruImage f
        p := Limits.image.ι f
        fac := Limits.image.fac f
        hi := strongEpimorphisms.infer_property (Limits.factorThruImage f)
        hp := monomorphisms.infer_property (Limits.image.ι f) } := rfl

/-- The intermediate object of `imageMapFactorizationData f` is `Limits.image f`. -/
@[simp, grind =]
theorem imageMapFactorizationData_Z {X Y : C} (f : X ⟶ Y) :
    (imageMapFactorizationData f).Z = Limits.image f := rfl

/-- The left factor of `imageMapFactorizationData f` is `Limits.factorThruImage f`. -/
@[simp, grind =]
theorem imageMapFactorizationData_i {X Y : C} (f : X ⟶ Y) :
    (imageMapFactorizationData f).i = Limits.factorThruImage f := rfl

/-- The right factor of `imageMapFactorizationData f` is `Limits.image.ι f`. -/
@[simp, grind =]
theorem imageMapFactorizationData_p {X Y : C} (f : X ⟶ Y) :
    (imageMapFactorizationData f).p = Limits.image.ι f := rfl

/-- For any two `Limits.StrongEpiMonoFactorisation`s of `f`, the orthogonal-factorization
comparison isomorphism `factorizationUniqueIso` coincides with `Limits.IsImage.isoExt`. -/
theorem factorizationUniqueIso_strongEpiMono_eq_isoExt {X Y : C} {f : X ⟶ Y}
    (F₁ F₂ : Limits.StrongEpiMonoFactorisation f) :
    factorizationUniqueIso (mapFactorizationDataStrongEpiMonoEquiv f F₁)
        (mapFactorizationDataStrongEpiMonoEquiv f F₂) =
      Limits.IsImage.isoExt F₁.toMonoIsImage F₂.toMonoIsImage := by
  refine Iso.ext (factorizationUniqueIso_hom_uniq _ _ _ ?_ ?_).symm
  · exact Limits.IsImage.e_isoExt_hom F₁.toMonoIsImage F₂.toMonoIsImage
  · exact Limits.IsImage.isoExt_hom_m F₁.toMonoIsImage F₂.toMonoIsImage

/-- For any strong epi–mono decomposition `e ≫ m = f`, the orthogonal-factorization comparison
isomorphism to `imageMapFactorizationData f` coincides with `Limits.image.isoStrongEpiMono`. -/
theorem factorizationUniqueIso_imageMapFactorizationData_eq_isoStrongEpiMono
    {X Y I' : C} {f : X ⟶ Y} (e : X ⟶ I') (m : I' ⟶ Y) (comm : e ≫ m = f)
    [StrongEpi e] [Mono m] :
    factorizationUniqueIso
        (mapFactorizationDataStrongEpiMonoEquiv f { I := I', m := m, e := e, fac := comm })
        (imageMapFactorizationData f) =
      Limits.image.isoStrongEpiMono e m comm := by
  refine Iso.ext (factorizationUniqueIso_hom_uniq _ _ _ ?_ ?_).symm
  · change e ≫ (Limits.image.isoStrongEpiMono e m comm).hom = Limits.factorThruImage f
    apply (cancel_mono (Limits.image.ι f)).mp
    rw [assoc, Limits.image.isoStrongEpiMono_hom_comp_ι, comm, Limits.image.fac]
  · exact Limits.image.isoStrongEpiMono_hom_comp_ι e m comm

end ImageComparison

section RegularAbelianTopos

section RegularAndRegularMono

variable {C : Type u} [Category.{v} C]

/-- Every regular epimorphism is a strong epimorphism. -/
theorem regularEpi_le_strongEpimorphisms :
    regularEpi C ≤ strongEpimorphisms C :=
  fun _ _ f (_ : IsRegularEpi f) ↦ strongEpimorphisms.infer_property f

/-- Every regular monomorphism is a strong monomorphism. -/
theorem regularMono_le_strongMonomorphisms :
    regularMono C ≤ strongMonomorphisms C :=
  fun _ _ f (_ : IsRegularMono f) ↦ strongMonomorphisms.infer_property f

/-- Every regular epimorphism is an epimorphism. -/
theorem regularEpi_le_epimorphisms :
    regularEpi C ≤ epimorphisms C :=
  regularEpi_le_strongEpimorphisms.trans strongEpimorphisms_le_epimorphisms

/-- Every regular monomorphism is a monomorphism. -/
theorem regularMono_le_monomorphisms :
    regularMono C ≤ monomorphisms C :=
  regularMono_le_strongMonomorphisms.trans strongMonomorphisms_le_monomorphisms

/-- `C` is an `IsRegularEpiCategory` if and only if `regularEpi C = epimorphisms C`. -/
theorem isRegularEpiCategory_iff_regularEpi_eq_epimorphisms :
    IsRegularEpiCategory C ↔ regularEpi C = epimorphisms C :=
  ⟨fun _ ↦ le_antisymm regularEpi_le_epimorphisms
    fun _ _ f (_ : Epi f) ↦ (regularEpi_iff f).mpr (IsRegularEpiCategory.regularEpiOfEpi f),
   fun h ↦ ⟨fun f (hf : Epi f) ↦
    (regularEpi_iff f).mp (h.symm ▸ (epimorphisms.iff f).mpr hf)⟩⟩

/-- `C` is an `IsRegularMonoCategory` if and only if `regularMono C = monomorphisms C`. -/
theorem isRegularMonoCategory_iff_regularMono_eq_monomorphisms :
    IsRegularMonoCategory C ↔ regularMono C = monomorphisms C :=
  ⟨fun _ ↦ le_antisymm regularMono_le_monomorphisms
    fun _ _ f (_ : Mono f) ↦ (regularMono_iff f).mpr (IsRegularMonoCategory.regularMonoOfMono f),
   fun h ↦ ⟨fun f (hf : Mono f) ↦
    (regularMono_iff f).mp (h.symm ▸ (monomorphisms.iff f).mpr hf)⟩⟩

/-- In an `IsRegularEpiCategory`, `regularEpi C` coincides with `epimorphisms C`. -/
@[simp, grind =]
theorem regularEpi_eq_epimorphisms [IsRegularEpiCategory C] :
    regularEpi C = epimorphisms C :=
  isRegularEpiCategory_iff_regularEpi_eq_epimorphisms.mp inferInstance

/-- In an `IsRegularMonoCategory`, `regularMono C` coincides with `monomorphisms C`. -/
@[simp, grind =]
theorem regularMono_eq_monomorphisms [IsRegularMonoCategory C] :
    regularMono C = monomorphisms C :=
  isRegularMonoCategory_iff_regularMono_eq_monomorphisms.mp inferInstance

/-- In a regular category, `strongEpimorphisms C` coincides with `regularEpi C`. -/
theorem strongEpimorphisms_eq_regularEpi [Regular C] :
    strongEpimorphisms C = regularEpi C := by
  ext _ _ f
  exact strongEpi_iff_isRegularEpi f

/-- In every regular category, `(strongEpimorphisms C, monomorphisms C)` is an orthogonal
factorization system. -/
theorem isOrthogonalFactorization_strongEpimorphisms_monomorphisms_of_regular
    (C : Type*) [Category* C] [Regular C] :
    IsOrthogonalFactorization (strongEpimorphisms C) (monomorphisms C) :=
  inferInstance

/-- In every regular category, every morphism factors as a regular epimorphism followed by a
monomorphism. -/
instance instHasFactorizationRegularEpiMonomorphisms [Regular C] :
    HasFactorization (regularEpi C) (monomorphisms C) := by
  rw [← strongEpimorphisms_eq_regularEpi]
  infer_instance

/-- In every regular category, `(regularEpi C, monomorphisms C)` forms an orthogonal factorization
system. -/
instance instIsOrthogonalFactorizationRegularEpiMonomorphisms [Regular C] :
    IsOrthogonalFactorization (regularEpi C) (monomorphisms C) := by
  rw [← strongEpimorphisms_eq_regularEpi]
  infer_instance

/-- In a regular category, the unique left lifting class of `monomorphisms C` is precisely
`regularEpi C`. -/
theorem ullp_monomorphisms_eq_regularEpi [Regular C] :
    (monomorphisms C).ullp = regularEpi C :=
  ullp_eq_of_isOrthogonalFactorization (regularEpi C) (monomorphisms C)

/-- In a regular category `C`, `(epimorphisms C, monomorphisms C)` is an orthogonal factorization
system if and only if every epimorphism in `C` is regular (`IsRegularEpiCategory C`). -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_iff_isRegularEpiCategory
    [Regular C] :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) ↔ IsRegularEpiCategory C := by
  rw [isOrthogonalFactorization_epimorphisms_monomorphisms_iff,
    and_iff_right (inferInstance : Limits.HasStrongEpiMonoFactorisations C),
    strongEpiCategory_iff_isRegularEpiCategory]

end RegularAndRegularMono

section AbelianCategories

/-- In every abelian category, `(strongEpimorphisms C, monomorphisms C)` is an orthogonal
factorization system. -/
theorem isOrthogonalFactorization_strongEpimorphisms_monomorphisms_of_abelian
    (C : Type*) [Category* C] [Abelian C] :
    IsOrthogonalFactorization (strongEpimorphisms C) (monomorphisms C) :=
  inferInstance

/-- In every abelian category, `(epimorphisms C, monomorphisms C)` is an orthogonal factorization
system. -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_of_abelian
    (C : Type*) [Category* C] [Abelian C] :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) :=
  inferInstance

/-- In every abelian category, `(epimorphisms C, strongMonomorphisms C)` is an orthogonal
factorization system. -/
theorem isOrthogonalFactorization_epimorphisms_strongMonomorphisms_of_abelian
    (C : Type*) [Category* C] [Abelian C] :
    IsOrthogonalFactorization (epimorphisms C) (strongMonomorphisms C) := by
  rw [strongMonomorphisms_eq_monomorphisms]
  infer_instance

/-- In every abelian category, `(regularEpi C, regularMono C)` is an orthogonal factorization
system. -/
theorem isOrthogonalFactorization_regularEpi_regularMono_of_abelian
    (C : Type*) [Category* C] [Abelian C] :
    IsOrthogonalFactorization (regularEpi C) (regularMono C) := by
  rw [regularEpi_eq_epimorphisms, regularMono_eq_monomorphisms]
  infer_instance

/-- In an abelian category, the orthogonal-factorization comparison isomorphism from the coimage
factorization to the image factorization of `f` coincides with `Abelian.coimageIsoImage f`. -/
theorem factorizationUniqueIso_abelian_coimage_image {C : Type u} [Category.{v} C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) :
    factorizationUniqueIso
        (mapFactorizationDataStrongEpiMonoEquiv f (Abelian.coimageStrongEpiMonoFactorisation f))
        (mapFactorizationDataStrongEpiMonoEquiv f (Abelian.imageStrongEpiMonoFactorisation f)) =
      Abelian.coimageIsoImage f := by
  refine Iso.ext (factorizationUniqueIso_hom_uniq _ _ _ ?_ ?_).symm
  · change Abelian.coimage.π f ≫ Abelian.coimageImageComparison f = Abelian.factorThruImage f
    apply (cancel_mono (Abelian.image.ι f)).mp
    rw [assoc, Abelian.coimage_image_factorisation, Abelian.image.fac]
  · change Abelian.coimageImageComparison f ≫ Abelian.image.ι f = Abelian.factorThruCoimage f
    apply (cancel_epi (Abelian.coimage.π f)).mp
    rw [Abelian.coimage_image_factorisation, Abelian.coimage.fac]

end AbelianCategories

section ClassifierAndRegularMonoCategories

/-- In any category admitting strong epimorphism–monomorphism factorizations where every
monomorphism is regular, `(epimorphisms C, monomorphisms C)` is an orthogonal factorization
system. -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_of_isRegularMonoCategory
    (C : Type*) [Category* C] [Limits.HasStrongEpiMonoFactorisations C]
    [IsRegularMonoCategory C] :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) :=
  inferInstance

/-- In any category admitting strong epimorphism–monomorphism factorizations where every
monomorphism is regular, `(epimorphisms C, regularMono C)` is an orthogonal factorization
system. -/
theorem isOrthogonalFactorization_epimorphisms_regularMono_of_isRegularMonoCategory
    (C : Type*) [Category* C] [Limits.HasStrongEpiMonoFactorisations C]
    [IsRegularMonoCategory C] :
    IsOrthogonalFactorization (epimorphisms C) (regularMono C) := by
  rw [regularMono_eq_monomorphisms]
  infer_instance

/-- In any category admitting strong epimorphism–monomorphism factorizations and a subobject
classifier, `(epimorphisms C, monomorphisms C)` is an orthogonal factorization system. -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_of_hasSubobjectClassifier
    (C : Type*) [Category* C] [Limits.HasStrongEpiMonoFactorisations C]
    [HasSubobjectClassifier C] :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) :=
  inferInstance

/-- In any regular category admitting a subobject classifier (in particular, in any elementary
topos), `(epimorphisms C, monomorphisms C)` is an orthogonal factorization system. -/
theorem isOrthogonalFactorization_epimorphisms_monomorphisms_of_regular_of_classifier
    (C : Type*) [Category* C] [Regular C] [HasSubobjectClassifier C] :
    IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) :=
  inferInstance

end ClassifierAndRegularMonoCategories

end RegularAbelianTopos

section ThinAndFin2Witnesses

section ThinCategory

variable {C : Type u} [Category.{v} C] [Quiver.IsThin C]

/-- Every thin category admits strong epimorphism–monomorphism factorizations via `f = 𝟙 X ≫ f`,
since every morphism in a thin category is a monomorphism. -/
theorem hasStrongEpiMonoFactorisations_of_isThin :
    Limits.HasStrongEpiMonoFactorisations C :=
  Limits.HasStrongEpiMonoFactorisations.mk fun {X _} f ↦
    { I := X
      m := f
      e := 𝟙 X
      fac := id_comp f }

/-- Every thin category satisfies `HasFactorization (epimorphisms C) (strongMonomorphisms C)` via
`f = f ≫ 𝟙 Y`, since every morphism in a thin category is an epimorphism. -/
theorem hasFactorization_epimorphisms_strongMonomorphisms_of_isThin :
    HasFactorization (epimorphisms C) (strongMonomorphisms C) where
  nonempty_mapFactorizationData {_ Y} f :=
    ⟨{ Z := Y
       i := f
       p := 𝟙 Y
       fac := comp_id f
       hi := epimorphisms.infer_property f
       hp := strongMonomorphisms.infer_property (𝟙 Y) }⟩

/-- In a thin category, strong epimorphisms coincide with isomorphisms, since every morphism is a
monomorphism. -/
theorem strongEpimorphisms_eq_isomorphisms_of_isThin :
    strongEpimorphisms C = isomorphisms C := by
  have hmono : monomorphisms C = ⊤ := eq_top_iff.mpr fun _ _ f _ ↦ monomorphisms.infer_property f
  rw [← inf_top_eq (strongEpimorphisms C), ← hmono, strongEpimorphisms_inf_monomorphisms]

/-- In a thin category, strong monomorphisms coincide with isomorphisms, since every morphism is an
epimorphism. -/
theorem strongMonomorphisms_eq_isomorphisms_of_isThin :
    strongMonomorphisms C = isomorphisms C := by
  have hepi : epimorphisms C = ⊤ := eq_top_iff.mpr fun _ _ f _ ↦ epimorphisms.infer_property f
  rw [← top_inf_eq (strongMonomorphisms C), ← hepi, epimorphisms_inf_strongMonomorphisms]

end ThinCategory

section Fin2Counterexample

private def homZeroOneFin2 : (0 : Fin 2) ⟶ 1 :=
  homOfLE (by decide)

private lemma not_isIso_homZeroOneFin2 : ¬ IsIso homZeroOneFin2 := fun h ↦ by
  have hle : (1 : Fin 2) ≤ 0 := leOfHom (inv homZeroOneFin2)
  exact absurd hle (by decide)

private lemma not_strongEpi_homZeroOneFin2 : ¬ StrongEpi homZeroOneFin2 := fun _ ↦
  not_isIso_homZeroOneFin2 (isIso_of_mono_of_strongEpi homZeroOneFin2)

private lemma not_strongMono_homZeroOneFin2 : ¬ StrongMono homZeroOneFin2 := fun _ ↦
  not_isIso_homZeroOneFin2 (isIso_of_epi_of_strongMono homZeroOneFin2)

/-- The walking-arrow preorder category `Fin 2` admits strong epimorphism–monomorphism
factorizations. -/
scoped instance instHasStrongEpiMonoFactorisationsFin2 :
    Limits.HasStrongEpiMonoFactorisations (Fin 2) :=
  hasStrongEpiMonoFactorisations_of_isThin

/-- `(strongEpimorphisms (Fin 2), monomorphisms (Fin 2))` forms an orthogonal factorization system
on the nontrivial walking-arrow category `Fin 2`. -/
theorem isOrthogonalFactorization_strongEpimorphisms_monomorphisms_fin2 :
    IsOrthogonalFactorization (strongEpimorphisms (Fin 2)) (monomorphisms (Fin 2)) :=
  inferInstance

/-- `(epimorphisms (Fin 2), strongMonomorphisms (Fin 2))` forms an orthogonal factorization system
on the nontrivial walking-arrow category `Fin 2`. -/
theorem isOrthogonalFactorization_epimorphisms_strongMonomorphisms_fin2 :
    IsOrthogonalFactorization (epimorphisms (Fin 2)) (strongMonomorphisms (Fin 2)) := by
  have := hasFactorization_epimorphisms_strongMonomorphisms_of_isThin (C := Fin 2)
  infer_instance

/-- On `Fin 2`, `strongEpimorphisms (Fin 2)` is strictly smaller than `epimorphisms (Fin 2)`. -/
theorem strongEpimorphisms_fin2_ne_epimorphisms :
    strongEpimorphisms (Fin 2) ≠ epimorphisms (Fin 2) := fun h ↦ by
  have hmem : strongEpimorphisms (Fin 2) homZeroOneFin2 :=
    h.symm ▸ epimorphisms.infer_property homZeroOneFin2
  exact not_strongEpi_homZeroOneFin2 hmem

/-- On `Fin 2`, `strongMonomorphisms (Fin 2)` is strictly smaller than `monomorphisms (Fin 2)`. -/
theorem strongMonomorphisms_fin2_ne_monomorphisms :
    strongMonomorphisms (Fin 2) ≠ monomorphisms (Fin 2) := fun h ↦ by
  have hmem : strongMonomorphisms (Fin 2) homZeroOneFin2 :=
    h.symm ▸ monomorphisms.infer_property homZeroOneFin2
  exact not_strongMono_homZeroOneFin2 hmem

/-- The walking-arrow category `Fin 2` is not a `StrongEpiCategory`. -/
theorem not_strongEpiCategory_fin2 : ¬ StrongEpiCategory (Fin 2) := fun _ ↦
  strongEpimorphisms_fin2_ne_epimorphisms strongEpimorphisms_eq_epimorphisms

/-- The walking-arrow category `Fin 2` is not a `StrongMonoCategory`. -/
theorem not_strongMonoCategory_fin2 : ¬ StrongMonoCategory (Fin 2) := fun _ ↦
  strongMonomorphisms_fin2_ne_monomorphisms strongMonomorphisms_eq_monomorphisms

/-- Even though `Fin 2` admits strong epimorphism–monomorphism factorizations,
`(epimorphisms (Fin 2), monomorphisms (Fin 2))` is not an orthogonal factorization system on
`Fin 2`. -/
theorem not_isOrthogonalFactorization_epimorphisms_monomorphisms_fin2 :
    ¬ IsOrthogonalFactorization (epimorphisms (Fin 2)) (monomorphisms (Fin 2)) := fun h ↦
  not_strongEpiCategory_fin2
    (isOrthogonalFactorization_epimorphisms_monomorphisms_iff.mp h).2

/-- Concrete `[Nontrivial]` witness in `Fin 2` of a morphism that is simultaneously an epimorphism
and a monomorphism without being an isomorphism, strong epimorphism, or strong monomorphism. -/
theorem exists_epi_and_mono_not_isIso_fin2 :
    ∃ (X Y : Fin 2) (f : X ⟶ Y),
      Epi f ∧ Mono f ∧ ¬ IsIso f ∧ ¬ StrongEpi f ∧ ¬ StrongMono f :=
  ⟨0, 1, homZeroOneFin2, inferInstance, inferInstance,
    not_isIso_homZeroOneFin2, not_strongEpi_homZeroOneFin2, not_strongMono_homZeroOneFin2⟩

end Fin2Counterexample

end ThinAndFin2Witnesses

end MorphismProperty

end CategoryTheory
