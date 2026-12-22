module

public import PaperLib.CategoryTheory.Monoidal.CartesianLens.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Widesubcategory

/-!
# Wide Monoidal Subcategories and the Lawful Cartesian Lens Hierarchy

This module develops general wide symmetric monoidal subcategory criteria for braided-stable
morphism properties and applies them to assemble the diamond hierarchy of lawful cartesian lenses:

1. **Binary infima and strict functorial images of morphism properties**: closure of
   `MorphismProperty.IsMonoidal`, `MorphismProperty.IsStableUnderAssociator`,
   `MorphismProperty.IsStableUnderUnitor`, `MorphismProperty.IsMonoidalStable`, and
   `MorphismProperty.IsStableUnderBraiding` under binary infima (`⊓`), together with preservation
   of composition, multiplicativity, and monoidal/braided stability under
   `MorphismProperty.strictMap` along object-injective / object-bijective strict braided functors.
2. **Monoidal wide subcategory inclusions, functor lifts, and strict-image factorizations**:
   strict monoidal and braided functor scoped instances on `wideSubcategoryInclusion`, faithful
   strict braided inclusions `WideSubcategory.inclusionOfLe` along `P ≤ Q`, functorial lifts
   `WideSubcategory.lift` into wide subcategories, and hom-surjective strict braided corestrictions
   `WideSubcategory.strictMapFunctor` onto strict-image wide subcategories.
3. **Behavioral morphism properties and wide symmetric monoidal subcategories of lenses**:
   the five multiplicative, braided-stable morphism properties `putGetProp`, `getPutProp`,
   `wellBehavedProp`, `putGetPutPutProp`, and `veryWellBehavedProp` on `CartesianLensCat C`; the
   wide symmetric monoidal subcategories `PutGetLensCat C`, `WellBehavedLensCat C`,
   `PutGetPutPutLensCat C`, and `VeryWellBehavedLensCat C`; the commuting diamond of faithful
   strict symmetric monoidal inclusion functors (`vwb_inclusion_diamond`); the lifted core
   embedding `VeryWellBehavedLensCat.coreFunctor`; and strictness and mutual incomparability of the
   hierarchy in `Type`.

All proofs use only standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.MorphismProperty.IsMonoidal.inf`,
  `PaperLib.CategoryTheory.MorphismProperty.IsStableUnderAssociator.inf`,
  `PaperLib.CategoryTheory.MorphismProperty.IsStableUnderUnitor.inf`,
  `PaperLib.CategoryTheory.MorphismProperty.IsMonoidalStable.inf`,
  `PaperLib.CategoryTheory.MorphismProperty.IsStableUnderBraiding.inf`.
- `PaperLib.CategoryTheory.instMonoidalWideSubcategoryInclusion`,
  `PaperLib.CategoryTheory.instBraidedWideSubcategoryInclusion`,
  `PaperLib.CategoryTheory.WideSubcategory.inclusionOfLe`,
  `PaperLib.CategoryTheory.WideSubcategory.lift`,
  `PaperLib.CategoryTheory.WideSubcategory.monoidalLift`,
  `PaperLib.CategoryTheory.WideSubcategory.braidedLift`,
  `PaperLib.CategoryTheory.WideSubcategory.strictMapFunctor`,
  `PaperLib.CategoryTheory.WideSubcategory.monoidalStrictMapFunctor`,
  `PaperLib.CategoryTheory.WideSubcategory.braidedStrictMapFunctor`.
- `PaperLib.CategoryTheory.CartesianLensCat.putGetProp`,
  `PaperLib.CategoryTheory.CartesianLensCat.getPutProp`,
  `PaperLib.CategoryTheory.CartesianLensCat.wellBehavedProp`,
  `PaperLib.CategoryTheory.CartesianLensCat.putGetPutPutProp`,
  `PaperLib.CategoryTheory.CartesianLensCat.veryWellBehavedProp`,
  `PaperLib.CategoryTheory.PutGetLensCat`,
  `PaperLib.CategoryTheory.WellBehavedLensCat`,
  `PaperLib.CategoryTheory.PutGetPutPutLensCat`,
  `PaperLib.CategoryTheory.VeryWellBehavedLensCat`.
- `PaperLib.CategoryTheory.pgToLensFunctor`,
  `PaperLib.CategoryTheory.wbToPgFunctor`,
  `PaperLib.CategoryTheory.pgppToPgFunctor`,
  `PaperLib.CategoryTheory.vwbToWbFunctor`,
  `PaperLib.CategoryTheory.vwbToPgppFunctor`,
  `PaperLib.CategoryTheory.vwbToLensFunctor`,
  `PaperLib.CategoryTheory.VeryWellBehavedLensCat.coreFunctor`.

## Main results

- `PaperLib.CategoryTheory.MorphismProperty.strictMap_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.strictMap_of_arrow_mk_eq`,
  `PaperLib.CategoryTheory.MorphismProperty.strictMap_map_iff_of_injective`,
  `PaperLib.CategoryTheory.MorphismProperty.containsIdentities_strictMap`,
  `PaperLib.CategoryTheory.MorphismProperty.isStableUnderComposition_strictMap`,
  `PaperLib.CategoryTheory.MorphismProperty.isMultiplicative_strictMap`,
  `PaperLib.CategoryTheory.MorphismProperty.isMonoidal_strictMap`,
  `PaperLib.CategoryTheory.MorphismProperty.isStableUnderAssociator_strictMap`,
  `PaperLib.CategoryTheory.MorphismProperty.isStableUnderUnitor_strictMap`,
  `PaperLib.CategoryTheory.MorphismProperty.isMonoidalStable_strictMap`,
  `PaperLib.CategoryTheory.MorphismProperty.isStableUnderBraiding_strictMap`.
- `PaperLib.CategoryTheory.bijective_wideSubcategoryInclusion_obj`,
  `PaperLib.CategoryTheory.full_wideSubcategoryInclusion_iff`,
  `PaperLib.CategoryTheory.vwb_inclusion_diamond`,
  `PaperLib.CategoryTheory.CartesianLensCat.wellBehavedProp_lt_putGetProp_type`,
  `PaperLib.CategoryTheory.CartesianLensCat.putGetPutPutProp_lt_putGetProp_type`,
  `PaperLib.CategoryTheory.CartesianLensCat.veryWellBehavedProp_lt_wellBehavedProp_type`,
  `PaperLib.CategoryTheory.CartesianLensCat.veryWellBehavedProp_lt_putGetPutPutProp_type`,
  `PaperLib.CategoryTheory.CartesianLensCat.putGetProp_lt_top_type`,
  `PaperLib.CategoryTheory.not_full_vwbToWbFunctor_type`,
  `PaperLib.CategoryTheory.not_full_vwbToPgppFunctor_type`,
  `PaperLib.CategoryTheory.not_full_wbToPgFunctor_type`,
  `PaperLib.CategoryTheory.not_full_pgppToPgFunctor_type`,
  `PaperLib.CategoryTheory.not_full_pgToLensFunctor_type`.

## References

- Mitchell Riley, *Categories of Optics* (2018), `doi:10.48550/arxiv.1809.00738`.
- Bryce Clarke, Derek Elkins, Jeremy Gibbons, Fosco Loregian, Bartosz Milewski, Emily Pillmore,
  and Mario Román, *Profunctor Optics, a Categorical Update*, Compositionality **6** (2024),
  `doi:10.32408/compositionality-6-1`.
- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York (1971), `doi:10.1007/978-1-4612-9839-7`.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications **50**, Cambridge University Press (1994),
  `doi:10.1017/cbo9780511525858`.
* Matt Wilson, *Categories of tagged lenses*, arXiv:2607.25706 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open CartesianMonoidalCategory MonoidalCategory Opposite

universe v v₁ v₂ u u₁ u₂

/-! ### 1. Infimum Stability and Strict Functorial Images of Morphism Properties -/

namespace MorphismProperty

section InfStability

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Binary infima of monoidal morphism properties are monoidal. -/
scoped instance IsMonoidal.inf (P Q : MorphismProperty D) [P.IsMonoidal] [Q.IsMonoidal] :
    (P ⊓ Q).IsMonoidal where
  whiskerLeft X _ _ g hg := ⟨P.whiskerLeft_mem X g hg.1, Q.whiskerLeft_mem X g hg.2⟩
  whiskerRight f hf Y := ⟨P.whiskerRight_mem f hf.1 Y, Q.whiskerRight_mem f hf.2 Y⟩

/-- Binary infima of associator-stable morphism properties are associator-stable. -/
scoped instance IsStableUnderAssociator.inf (P Q : MorphismProperty D)
    [P.IsStableUnderAssociator] [Q.IsStableUnderAssociator] :
    (P ⊓ Q).IsStableUnderAssociator where
  associator_hom_mem X Y Z := ⟨P.associator_hom_mem X Y Z, Q.associator_hom_mem X Y Z⟩
  associator_inv_mem X Y Z := ⟨P.associator_inv_mem X Y Z, Q.associator_inv_mem X Y Z⟩

/-- Binary infima of unitor-stable morphism properties are unitor-stable. -/
scoped instance IsStableUnderUnitor.inf (P Q : MorphismProperty D) [P.IsStableUnderUnitor]
    [Q.IsStableUnderUnitor] : (P ⊓ Q).IsStableUnderUnitor where
  leftUnitor_hom_mem X := ⟨P.leftUnitor_hom_mem X, Q.leftUnitor_hom_mem X⟩
  leftUnitor_inv_mem X := ⟨P.leftUnitor_inv_mem X, Q.leftUnitor_inv_mem X⟩
  rightUnitor_hom_mem X := ⟨P.rightUnitor_hom_mem X, Q.rightUnitor_hom_mem X⟩
  rightUnitor_inv_mem X := ⟨P.rightUnitor_inv_mem X, Q.rightUnitor_inv_mem X⟩

/-- Binary infima of monoidal-stable morphism properties are monoidal-stable. -/
scoped instance IsMonoidalStable.inf (P Q : MorphismProperty D) [P.IsMonoidalStable]
    [Q.IsMonoidalStable] : (P ⊓ Q).IsMonoidalStable where
  toIsMonoidal := IsMonoidal.inf P Q
  toIsStableUnderAssociator := IsStableUnderAssociator.inf P Q
  toIsStableUnderUnitor := IsStableUnderUnitor.inf P Q

/-- Binary infima of braided-stable morphism properties are braided-stable. -/
scoped instance IsStableUnderBraiding.inf [BraidedCategory D] (P Q : MorphismProperty D)
    [P.IsStableUnderBraiding] [Q.IsStableUnderBraiding] : (P ⊓ Q).IsStableUnderBraiding where
  toIsMonoidalStable := IsMonoidalStable.inf P Q
  braiding_hom_mem X Y := ⟨P.braiding_hom_mem X Y, Q.braiding_hom_mem X Y⟩
  braiding_inv_mem X Y := ⟨P.braiding_inv_mem X Y, Q.braiding_inv_mem X Y⟩

end InfStability

section StrictMap

variable {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]

/-- Explicit `Arrow.mk` characterization of membership in the strict morphism image `P.strictMap F`
along a functor `F : D ⥤ E`. -/
lemma strictMap_iff (P : MorphismProperty D) (F : D ⥤ E) {Y₁ Y₂ : E} (g : Y₁ ⟶ Y₂) :
    P.strictMap F g ↔ ∃ (X₁ X₂ : D) (f : X₁ ⟶ X₂), P f ∧ Arrow.mk g = Arrow.mk (F.map f) := by
  refine ⟨fun ⟨hf⟩ ↦ ⟨_, _, _, hf, rfl⟩, fun ⟨_, _, _, hf, h⟩ ↦ ?_⟩
  rw [← (P.strictMap F).arrow_mk_mem_toSet_iff, h,
    _root_.CategoryTheory.MorphismProperty.arrow_mk_mem_toSet_iff]
  exact ⟨hf⟩

/-- Membership criterion for `P.strictMap F` from an arrow equality
`Arrow.mk g = Arrow.mk (F.map f)` with `P f`. -/
lemma strictMap_of_arrow_mk_eq (P : MorphismProperty D) (F : D ⥤ E)
    {X₁ X₂ : D} {f : X₁ ⟶ X₂} (hf : P f) {Y₁ Y₂ : E} {g : Y₁ ⟶ Y₂}
    (h : Arrow.mk g = Arrow.mk (F.map f)) : P.strictMap F g :=
  (strictMap_iff P F g).mpr ⟨X₁, X₂, f, hf, h⟩

/-- When `F : D ⥤ E` is injective on objects, a morphism `g : F.obj X₁ ⟶ F.obj X₂` belongs to
`P.strictMap F` if and only if `g = F.map f` for some `f : X₁ ⟶ X₂` satisfying `P f`. -/
lemma strictMap_map_iff_of_injective (P : MorphismProperty D) (F : D ⥤ E)
    (hInj : Function.Injective F.obj) {X₁ X₂ : D} (g : F.obj X₁ ⟶ F.obj X₂) :
    P.strictMap F g ↔ ∃ f : X₁ ⟶ X₂, P f ∧ F.map f = g := by
  rw [strictMap_iff]
  refine ⟨?_, fun ⟨f, hf, hfg⟩ ↦ ⟨X₁, X₂, f, hf, hfg ▸ rfl⟩⟩
  rintro ⟨X₁', X₂', f, hf, hArrow⟩
  obtain ⟨h₁, h₂, hg⟩ := (Arrow.mk_eq_mk_iff g (F.map f)).mp hArrow
  cases hInj h₁; cases hInj h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  exact ⟨f, hf, hg.symm⟩

/-- If `F : D ⥤ E` is surjective on objects and `P` contains identities, then `P.strictMap F`
contains identities. -/
theorem containsIdentities_strictMap (P : MorphismProperty D) [P.ContainsIdentities]
    (F : D ⥤ E) (hSurj : Function.Surjective F.obj) : (P.strictMap F).ContainsIdentities where
  id_mem Y := by
    obtain ⟨X, rfl⟩ := hSurj Y
    rw [← F.map_id X]
    exact P.map_mem_strictMap F (𝟙 X) (P.id_mem X)

/-- If `F : D ⥤ E` is injective on objects and `P` is stable under composition, then
`P.strictMap F` is stable under composition. -/
theorem isStableUnderComposition_strictMap (P : MorphismProperty D) [P.IsStableUnderComposition]
    (F : D ⥤ E) (hInj : Function.Injective F.obj) : (P.strictMap F).IsStableUnderComposition where
  comp_mem g₁ g₂ hg₁ hg₂ := by
    rcases hg₁ with ⟨hf₁⟩
    obtain ⟨X₂', X₃, f₂, hf₂, hArrow⟩ := (strictMap_iff P F g₂).mp hg₂
    obtain ⟨h₁, rfl, hg₂_eq⟩ := (Arrow.mk_eq_mk_iff g₂ (F.map f₂)).mp hArrow
    cases hInj h₁
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg₂_eq
    rw [hg₂_eq, ← F.map_comp]
    exact P.map_mem_strictMap F _ (P.comp_mem _ _ hf₁ hf₂)

/-- If `F : D ⥤ E` is bijective on objects and `P` is multiplicative, then `P.strictMap F` is
multiplicative. -/
theorem isMultiplicative_strictMap (P : MorphismProperty D) [P.IsMultiplicative]
    (F : D ⥤ E) (hObj : Function.Bijective F.obj) : (P.strictMap F).IsMultiplicative :=
  let _ := containsIdentities_strictMap P F hObj.2
  let _ := isStableUnderComposition_strictMap P F hObj.1
  {}

end StrictMap

section StrictMapMonoidal

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]

private lemma whiskerRight_eqToHom {A B : E} (h : A = B) (Z : E) :
    eqToHom h ▷ Z = eqToHom (congrArg (· ⊗ Z) h) := by subst h; simp

private lemma whiskerLeft_eqToHom (Z : E) {A B : E} (h : A = B) :
    Z ◁ eqToHom h = eqToHom (congrArg (Z ⊗ ·) h) := by subst h; simp

private lemma oplax_δ_eq_eqToHom (F : D ⥤ E) [F.Monoidal]
    (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y)
    (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm) (X Y : D) :
    Functor.OplaxMonoidal.δ F X Y = eqToHom (hμ_obj X Y) := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F X Y), Functor.Monoidal.μ_δ, hμ,
    eqToHom_trans, eqToHom_refl]

private lemma oplax_η_eq_eqToHom (F : D ⥤ E) [F.Monoidal] (hε_obj : F.obj (𝟙_ D) = 𝟙_ E)
    (hε : Functor.LaxMonoidal.ε F = eqToHom hε_obj.symm) :
    Functor.OplaxMonoidal.η F = eqToHom hε_obj := by
  rw [← cancel_epi (Functor.LaxMonoidal.ε F), Functor.Monoidal.ε_η, hε,
    eqToHom_trans, eqToHom_refl]

/-- If `F : D ⥤ E` is an object-bijective monoidal functor with strict tensorator `eqToHom` and `P`
is monoidal, then `P.strictMap F` is monoidal. -/
theorem isMonoidal_strictMap (P : MorphismProperty D) [P.IsMonoidal]
    (F : D ⥤ E) [F.Monoidal] (hObj : Function.Bijective F.obj)
    (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y := by intros; rfl)
    (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm := by
      intros; simp) :
    (P.strictMap F).IsMonoidal :=
  let _ := isMultiplicative_strictMap P F hObj
  have hδ := oplax_δ_eq_eqToHom F hμ_obj hμ
  { whiskerLeft := fun W _ _ g hg ↦ by
      rcases hg with ⟨hf⟩; obtain ⟨Z, rfl⟩ := hObj.2 W
      refine strictMap_of_arrow_mk_eq P F (P.whiskerLeft_mem Z _ hf) ?_
      rw [Functor.Monoidal.map_whiskerLeft, hδ, hμ]; simp
    whiskerRight := fun g hg W ↦ by
      rcases hg with ⟨hf⟩; obtain ⟨Z, rfl⟩ := hObj.2 W
      refine strictMap_of_arrow_mk_eq P F (P.whiskerRight_mem _ hf Z) ?_
      rw [Functor.Monoidal.map_whiskerRight, hδ, hμ]; simp }

/-- If `F : D ⥤ E` is an object-surjective monoidal functor with strict tensorator `eqToHom` and `P`
is stable under associators, then `P.strictMap F` is stable under associators. -/
theorem isStableUnderAssociator_strictMap (P : MorphismProperty D) [P.IsStableUnderAssociator]
    (F : D ⥤ E) [F.Monoidal] (hSurj : Function.Surjective F.obj)
    (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y := by intros; rfl)
    (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm := by
      intros; simp) :
    (P.strictMap F).IsStableUnderAssociator :=
  have hδ := oplax_δ_eq_eqToHom F hμ_obj hμ
  { associator_hom_mem := fun Y₁ Y₂ Y₃ ↦ by
      obtain ⟨X₁, rfl⟩ := hSurj Y₁; obtain ⟨X₂, rfl⟩ := hSurj Y₂; obtain ⟨X₃, rfl⟩ := hSurj Y₃
      refine strictMap_of_arrow_mk_eq P F (P.associator_hom_mem X₁ X₂ X₃) ?_
      rw [Functor.Monoidal.map_associator, hδ, hδ, hμ, hμ,
        whiskerRight_eqToHom, whiskerLeft_eqToHom]; simp
    associator_inv_mem := fun Y₁ Y₂ Y₃ ↦ by
      obtain ⟨X₁, rfl⟩ := hSurj Y₁; obtain ⟨X₂, rfl⟩ := hSurj Y₂; obtain ⟨X₃, rfl⟩ := hSurj Y₃
      refine strictMap_of_arrow_mk_eq P F (P.associator_inv_mem X₁ X₂ X₃) ?_
      rw [Functor.Monoidal.map_associator_inv, hδ, hδ, hμ, hμ,
        whiskerLeft_eqToHom, whiskerRight_eqToHom]; simp }

/-- If `F : D ⥤ E` is an object-surjective strict monoidal functor and `P` is stable under unitors,
then `P.strictMap F` is stable under unitors. -/
theorem isStableUnderUnitor_strictMap (P : MorphismProperty D) [P.IsStableUnderUnitor]
    (F : D ⥤ E) [F.Monoidal] (hSurj : Function.Surjective F.obj)
    (hε_obj : F.obj (𝟙_ D) = 𝟙_ E := by rfl)
    (hε : Functor.LaxMonoidal.ε F = eqToHom hε_obj.symm := by simp)
    (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y := by intros; rfl)
    (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm := by
      intros; simp) :
    (P.strictMap F).IsStableUnderUnitor :=
  have hδ := oplax_δ_eq_eqToHom F hμ_obj hμ
  have hη := oplax_η_eq_eqToHom F hε_obj hε
  { leftUnitor_hom_mem := fun Y ↦ by
      obtain ⟨X, rfl⟩ := hSurj Y
      refine strictMap_of_arrow_mk_eq P F (P.leftUnitor_hom_mem X) ?_
      rw [Functor.Monoidal.map_leftUnitor, hδ, hη, whiskerRight_eqToHom]; simp
    leftUnitor_inv_mem := fun Y ↦ by
      obtain ⟨X, rfl⟩ := hSurj Y
      refine strictMap_of_arrow_mk_eq P F (P.leftUnitor_inv_mem X) ?_
      rw [Functor.Monoidal.map_leftUnitor_inv, hε, hμ, whiskerRight_eqToHom,
        ← Category.assoc, Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_comp_eqToHom]
    rightUnitor_hom_mem := fun Y ↦ by
      obtain ⟨X, rfl⟩ := hSurj Y
      refine strictMap_of_arrow_mk_eq P F (P.rightUnitor_hom_mem X) ?_
      rw [Functor.Monoidal.map_rightUnitor, hδ, hη, whiskerLeft_eqToHom]; simp
    rightUnitor_inv_mem := fun Y ↦ by
      obtain ⟨X, rfl⟩ := hSurj Y
      refine strictMap_of_arrow_mk_eq P F (P.rightUnitor_inv_mem X) ?_
      rw [Functor.Monoidal.map_rightUnitor_inv, hε, hμ, whiskerLeft_eqToHom,
        ← Category.assoc, Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_comp_eqToHom] }

/-- If `F : D ⥤ E` is an object-bijective strict monoidal functor and `P` is monoidal-stable, then
`P.strictMap F` is monoidal-stable. -/
theorem isMonoidalStable_strictMap (P : MorphismProperty D) [P.IsMonoidalStable]
    (F : D ⥤ E) [F.Monoidal] (hObj : Function.Bijective F.obj)
    (hε_obj : F.obj (𝟙_ D) = 𝟙_ E := by rfl)
    (hε : Functor.LaxMonoidal.ε F = eqToHom hε_obj.symm := by simp)
    (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y := by intros; rfl)
    (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm := by
      intros; simp) :
    (P.strictMap F).IsMonoidalStable :=
  let _ := isMonoidal_strictMap P F hObj hμ_obj hμ
  let _ := isStableUnderAssociator_strictMap P F hObj.2 hμ_obj hμ
  let _ := isStableUnderUnitor_strictMap P F hObj.2 hε_obj hε hμ_obj hμ
  {}

/-- If `F : D ⥤ E` is an object-bijective strict braided monoidal functor and `P` is
braided-stable, then `P.strictMap F` is braided-stable. -/
theorem isStableUnderBraiding_strictMap [BraidedCategory D] [BraidedCategory E]
    (P : MorphismProperty D) [P.IsStableUnderBraiding]
    (F : D ⥤ E) [F.Braided] (hObj : Function.Bijective F.obj)
    (hε_obj : F.obj (𝟙_ D) = 𝟙_ E := by rfl)
    (hε : Functor.LaxMonoidal.ε F = eqToHom hε_obj.symm := by simp)
    (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y := by intros; rfl)
    (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm := by
      intros; simp) :
    (P.strictMap F).IsStableUnderBraiding :=
  let _ := isMonoidalStable_strictMap P F hObj hε_obj hε hμ_obj hμ
  have hδ := oplax_δ_eq_eqToHom F hμ_obj hμ
  { braiding_hom_mem := fun Y₁ Y₂ ↦ by
      obtain ⟨X₁, rfl⟩ := hObj.2 Y₁; obtain ⟨X₂, rfl⟩ := hObj.2 Y₂
      refine strictMap_of_arrow_mk_eq P F (P.braiding_hom_mem X₁ X₂) ?_
      rw [Functor.map_braiding, hδ, hμ]; simp
    braiding_inv_mem := fun Y₁ Y₂ ↦ by
      obtain ⟨X₁, rfl⟩ := hObj.2 Y₁; obtain ⟨X₂, rfl⟩ := hObj.2 Y₂
      refine strictMap_of_arrow_mk_eq P F (P.braiding_inv_mem X₁ X₂) ?_
      have hmap_inv : F.map (β_ X₁ X₂).inv =
          Functor.OplaxMonoidal.δ F X₂ X₁ ≫ (β_ (F.obj X₁) (F.obj X₂)).inv ≫
            Functor.LaxMonoidal.μ F X₁ X₂ := by
        rw [← cancel_epi (F.map (β_ X₁ X₂).hom), ← F.map_comp, Iso.hom_inv_id, F.map_id,
          Functor.map_braiding, Category.assoc, Category.assoc,
          Functor.Monoidal.μ_δ_assoc, Iso.hom_inv_id_assoc, Functor.Monoidal.δ_μ]
      rw [hmap_inv, hδ, hμ]; simp }

end StrictMapMonoidal

end MorphismProperty

/-! ### 2. Wide Subcategory Inclusions, Lifts, and Strict-Image Functors -/

section WideSubcategoryInclusion

variable {D : Type u} [Category.{v} D]

/-- `wideSubcategoryInclusion P : WideSubcategory P ⥤ D` is bijective on objects. -/
theorem bijective_wideSubcategoryInclusion_obj (P : MorphismProperty D) [P.IsMultiplicative] :
    Function.Bijective (wideSubcategoryInclusion P).obj :=
  ⟨fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _root_.CategoryTheory.WideSubcategory.mk h, fun X ↦ ⟨⟨X⟩, rfl⟩⟩

/-- `wideSubcategoryInclusion P` is full if and only if `P = ⊤`. -/
theorem full_wideSubcategoryInclusion_iff (P : MorphismProperty D) [P.IsMultiplicative] :
    (wideSubcategoryInclusion P).Full ↔ P = ⊤ := by
  refine ⟨fun hFull ↦ ?_, ?_⟩
  · ext X Y f
    obtain ⟨g, hg⟩ := hFull.map_surjective (X := ⟨X⟩) (Y := ⟨Y⟩) f
    have hghom : g.hom = f := hg
    simpa only [_root_.CategoryTheory.MorphismProperty.top_apply, iff_true] using
      hghom ▸ g.property
  · rintro rfl
    exact { map_surjective := fun f ↦ ⟨⟨f, trivial⟩, rfl⟩ }

/-- The forgetful inclusion `wideSubcategoryInclusion P : WideSubcategory P ⥤ D` of a
monoidal-stable wide subcategory is strict monoidal. -/
scoped instance instMonoidalWideSubcategoryInclusion [MonoidalCategory D]
    (P : MorphismProperty D) [P.IsMonoidalStable] : (wideSubcategoryInclusion P).Monoidal :=
  Functor.CoreMonoidal.toMonoidal { εIso := Iso.refl _, μIso := fun _ _ ↦ Iso.refl _ }

@[simp] lemma wideSubcategoryInclusion_ε [MonoidalCategory D]
    (P : MorphismProperty D) [P.IsMonoidalStable] :
    Functor.LaxMonoidal.ε (wideSubcategoryInclusion P) = 𝟙 (𝟙_ D) := rfl
@[simp] lemma wideSubcategoryInclusion_η [MonoidalCategory D]
    (P : MorphismProperty D) [P.IsMonoidalStable] :
    Functor.OplaxMonoidal.η (wideSubcategoryInclusion P) = 𝟙 (𝟙_ D) := rfl
@[simp] lemma wideSubcategoryInclusion_μ [MonoidalCategory D]
    (P : MorphismProperty D) [P.IsMonoidalStable] (X Y : WideSubcategory P) :
    Functor.LaxMonoidal.μ (wideSubcategoryInclusion P) X Y = 𝟙 (X.obj ⊗ Y.obj) := rfl
@[simp] lemma wideSubcategoryInclusion_δ [MonoidalCategory D]
    (P : MorphismProperty D) [P.IsMonoidalStable] (X Y : WideSubcategory P) :
    Functor.OplaxMonoidal.δ (wideSubcategoryInclusion P) X Y = 𝟙 (X.obj ⊗ Y.obj) := rfl

/-- The forgetful inclusion `wideSubcategoryInclusion P : WideSubcategory P ⥤ D` of a
braided-stable wide subcategory is braided monoidal. -/
scoped instance instBraidedWideSubcategoryInclusion [MonoidalCategory D] [BraidedCategory D]
    (P : MorphismProperty D) [P.IsStableUnderBraiding] :
    (wideSubcategoryInclusion P).Braided :=
  let _ := instMonoidalWideSubcategoryInclusion P
  {}

end WideSubcategoryInclusion

namespace WideSubcategory

open scoped PaperLib.CategoryTheory

section InclusionOfLe

variable {D : Type u} [Category.{v} D]

/-- Identity-on-objects faithful inclusion functor `WideSubcategory P ⥤ WideSubcategory Q` induced
by an inequality `P ≤ Q` of multiplicative morphism properties. -/
@[expose]
def inclusionOfLe {P Q : MorphismProperty D} [P.IsMultiplicative] [Q.IsMultiplicative]
    (h : P ≤ Q) : WideSubcategory P ⥤ WideSubcategory Q where
  obj X := ⟨X.obj⟩
  map f := ⟨f.hom, h _ f.property⟩

lemma inclusionOfLe_def {P Q : MorphismProperty D} [P.IsMultiplicative] [Q.IsMultiplicative]
    (h : P ≤ Q) :
    inclusionOfLe h = { obj := fun X ↦ ⟨X.obj⟩, map := fun f ↦ ⟨f.hom, h _ f.property⟩ } := rfl
@[simp, grind =] lemma inclusionOfLe_obj {P Q : MorphismProperty D} [P.IsMultiplicative]
    [Q.IsMultiplicative] (h : P ≤ Q) (X : WideSubcategory P) :
    (inclusionOfLe h).obj X = ⟨X.obj⟩ := rfl
@[simp, grind =] lemma inclusionOfLe_map_hom {P Q : MorphismProperty D} [P.IsMultiplicative]
    [Q.IsMultiplicative] (h : P ≤ Q) {X Y : WideSubcategory P} (f : X ⟶ Y) :
    ((inclusionOfLe h).map f).hom = f.hom := rfl

/-- `WideSubcategory.inclusionOfLe h` is bijective on objects. -/
theorem bijective_inclusionOfLe_obj {P Q : MorphismProperty D} [P.IsMultiplicative]
    [Q.IsMultiplicative] (h : P ≤ Q) : Function.Bijective (inclusionOfLe h).obj :=
  ⟨fun ⟨_⟩ ⟨_⟩ hX ↦ congrArg _root_.CategoryTheory.WideSubcategory.mk
      (congrArg _root_.CategoryTheory.WideSubcategory.obj hX),
    fun ⟨X⟩ ↦ ⟨⟨X⟩, rfl⟩⟩

/-- `WideSubcategory.inclusionOfLe h` is faithful. -/
instance instFaithfulInclusionOfLe {P Q : MorphismProperty D} [P.IsMultiplicative]
    [Q.IsMultiplicative] (h : P ≤ Q) : (inclusionOfLe h).Faithful where
  map_injective hfg := InducedWideCategory.Hom.ext (congrArg (wideSubcategoryInclusion Q).map hfg)

/-- `WideSubcategory.inclusionOfLe h` is full if and only if `P = Q`. -/
theorem full_inclusionOfLe_iff {P Q : MorphismProperty D} [P.IsMultiplicative]
    [Q.IsMultiplicative] (h : P ≤ Q) : (inclusionOfLe h).Full ↔ P = Q := by
  refine ⟨fun hFull ↦ le_antisymm h fun X Y f hf ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hFull.map_surjective (X := ⟨X⟩) (Y := ⟨Y⟩) ⟨f, hf⟩
    have hghom : g.hom = f := congrArg InducedWideCategory.Hom.hom hg
    exact hghom ▸ g.property
  · rintro rfl
    exact { map_surjective := fun f ↦ ⟨⟨f.hom, f.property⟩, rfl⟩ }

/-- `WideSubcategory.inclusionOfLe` on `le_refl P` is the identity functor. -/
@[simp] lemma inclusionOfLe_refl (P : MorphismProperty D) [P.IsMultiplicative] :
    inclusionOfLe (le_refl P) = 𝟭 (WideSubcategory P) := rfl

/-- Functoriality of `WideSubcategory.inclusionOfLe` with respect to transitivity `P ≤ Q ≤ R`. -/
lemma inclusionOfLe_comp {P Q R : MorphismProperty D} [P.IsMultiplicative] [Q.IsMultiplicative]
    [R.IsMultiplicative] (h₁ : P ≤ Q) (h₂ : Q ≤ R) :
    inclusionOfLe h₁ ⋙ inclusionOfLe h₂ = inclusionOfLe (h₁.trans h₂) := rfl

/-- Composing `inclusionOfLe h` with `wideSubcategoryInclusion Q` recovers
`wideSubcategoryInclusion P`. -/
lemma inclusionOfLe_wideSubcategoryInclusion {P Q : MorphismProperty D} [P.IsMultiplicative]
    [Q.IsMultiplicative] (h : P ≤ Q) :
    inclusionOfLe h ⋙ wideSubcategoryInclusion Q = wideSubcategoryInclusion P := rfl

private lemma wideSubcategoryInclusion_map_inclusionOfLe {P Q : MorphismProperty D}
    [P.IsMultiplicative] [Q.IsMultiplicative] (h : P ≤ Q) {X Y : WideSubcategory P} (f : X ⟶ Y) :
    (wideSubcategoryInclusion Q).map ((inclusionOfLe h).map f) =
      (wideSubcategoryInclusion P).map f := rfl

/-- When `P` and `Q` are monoidal-stable, `WideSubcategory.inclusionOfLe h` is strict monoidal. -/
instance instMonoidalInclusionOfLe [MonoidalCategory D] {P Q : MorphismProperty D}
    [P.IsMonoidalStable] [Q.IsMonoidalStable] (h : P ≤ Q) : (inclusionOfLe h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
          wideSubcategoryInclusion_map_inclusionOfLe]; simp
      μIso_hom_natural_right := fun _ _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
          wideSubcategoryInclusion_map_inclusionOfLe]; simp
      associativity := fun _ _ _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
          Functor.Monoidal.map_whiskerLeft, wideSubcategoryInclusion_map_inclusionOfLe,
          Functor.Monoidal.map_associator]; simp
      left_unitality := fun _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
          wideSubcategoryInclusion_map_inclusionOfLe, Functor.Monoidal.map_leftUnitor]; simp
      right_unitality := fun _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
          wideSubcategoryInclusion_map_inclusionOfLe, Functor.Monoidal.map_rightUnitor]; simp }

@[simp] lemma inclusionOfLe_ε [MonoidalCategory D] {P Q : MorphismProperty D}
    [P.IsMonoidalStable] [Q.IsMonoidalStable] (h : P ≤ Q) :
    Functor.LaxMonoidal.ε (inclusionOfLe h) = 𝟙 (𝟙_ (WideSubcategory Q)) := rfl
@[simp] lemma inclusionOfLe_η [MonoidalCategory D] {P Q : MorphismProperty D}
    [P.IsMonoidalStable] [Q.IsMonoidalStable] (h : P ≤ Q) :
    Functor.OplaxMonoidal.η (inclusionOfLe h) = 𝟙 (𝟙_ (WideSubcategory Q)) := rfl
@[simp] lemma inclusionOfLe_μ [MonoidalCategory D] {P Q : MorphismProperty D}
    [P.IsMonoidalStable] [Q.IsMonoidalStable] (h : P ≤ Q) (X Y : WideSubcategory P) :
    Functor.LaxMonoidal.μ (inclusionOfLe h) X Y = 𝟙 (⟨X.obj ⊗ Y.obj⟩ : WideSubcategory Q) := rfl
@[simp] lemma inclusionOfLe_δ [MonoidalCategory D] {P Q : MorphismProperty D}
    [P.IsMonoidalStable] [Q.IsMonoidalStable] (h : P ≤ Q) (X Y : WideSubcategory P) :
    Functor.OplaxMonoidal.δ (inclusionOfLe h) X Y = 𝟙 (⟨X.obj ⊗ Y.obj⟩ : WideSubcategory Q) := rfl

/-- When `P` and `Q` are braided-stable, `WideSubcategory.inclusionOfLe h` is braided monoidal. -/
instance instBraidedInclusionOfLe [MonoidalCategory D] [BraidedCategory D]
    {P Q : MorphismProperty D} [P.IsStableUnderBraiding] [Q.IsStableUnderBraiding]
    (h : P ≤ Q) : (inclusionOfLe h).Braided where
  braided _ _ := (wideSubcategoryInclusion Q).map_injective <| by
    simp only [Functor.map_comp, wideSubcategoryInclusion_map_inclusionOfLe, Functor.map_braiding]
    simp

end InclusionOfLe

section LiftAndStrictMap

variable {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]

/-- Lift a functor `F : D ⥤ E` whose morphism images all satisfy a multiplicative property `Q` on
`E` to a functor `D ⥤ WideSubcategory Q`. -/
@[expose]
def lift (Q : MorphismProperty E) [Q.IsMultiplicative] (F : D ⥤ E)
    (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f)) : D ⥤ WideSubcategory Q where
  obj X := ⟨F.obj X⟩
  map f := ⟨F.map f, hF f⟩
  map_id X := InducedWideCategory.Hom.ext (F.map_id X)
  map_comp f g := InducedWideCategory.Hom.ext (F.map_comp f g)

lemma lift_def (Q : MorphismProperty E) [Q.IsMultiplicative] (F : D ⥤ E)
    (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f)) :
    lift Q F hF =
      { obj := fun X ↦ ⟨F.obj X⟩, map := fun f ↦ ⟨F.map f, hF f⟩
        map_id := fun X ↦ InducedWideCategory.Hom.ext (F.map_id X)
        map_comp := fun f g ↦ InducedWideCategory.Hom.ext (F.map_comp f g) } := rfl
@[simp, grind =] lemma lift_obj (Q : MorphismProperty E) [Q.IsMultiplicative] (F : D ⥤ E)
    (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f)) (X : D) : (lift Q F hF).obj X = ⟨F.obj X⟩ := rfl
@[simp, grind =] lemma lift_map_hom (Q : MorphismProperty E) [Q.IsMultiplicative] (F : D ⥤ E)
    (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f)) {X Y : D} (f : X ⟶ Y) :
    ((lift Q F hF).map f).hom = F.map f := rfl
@[simp] lemma lift_comp_wideSubcategoryInclusion (Q : MorphismProperty E) [Q.IsMultiplicative]
    (F : D ⥤ E) (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f)) :
    lift Q F hF ⋙ wideSubcategoryInclusion Q = F := rfl

lemma lift_comp_inclusionOfLe {P Q : MorphismProperty E} [P.IsMultiplicative] [Q.IsMultiplicative]
    (F : D ⥤ E) (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), P (F.map f)) (h : P ≤ Q) :
    lift P F hF ⋙ inclusionOfLe h = lift Q F (fun _ _ f ↦ h _ (hF f)) := rfl

/-- `WideSubcategory.lift Q F hF` is bijective on objects whenever `F` is bijective on objects. -/
theorem bijective_lift_obj (Q : MorphismProperty E) [Q.IsMultiplicative] (F : D ⥤ E)
    (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f)) (hObj : Function.Bijective F.obj) :
    Function.Bijective (lift Q F hF).obj :=
  ⟨fun _ _ h ↦ hObj.1 (congrArg _root_.CategoryTheory.WideSubcategory.obj h),
    fun ⟨Y⟩ ↦ let ⟨X, hX⟩ := hObj.2 Y; ⟨X, congrArg _root_.CategoryTheory.WideSubcategory.mk hX⟩⟩

/-- `WideSubcategory.lift Q F hF` inherits faithfulness from `F`. -/
instance instFaithfulLift (Q : MorphismProperty E) [Q.IsMultiplicative] (F : D ⥤ E) [F.Faithful]
    (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f)) : (lift Q F hF).Faithful where
  map_injective h := F.map_injective (congrArg InducedWideCategory.Hom.hom h)

private lemma wideSubcategoryInclusion_map_lift (Q : MorphismProperty E) [Q.IsMultiplicative]
    (F : D ⥤ E) (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f)) {X Y : D} (f : X ⟶ Y) :
    (wideSubcategoryInclusion Q).map ((lift Q F hF).map f) = F.map f := rfl

/-- Strong monoidal structure on `WideSubcategory.lift Q F hF` whenever `F` is monoidal and its
unit and tensor comparison morphisms (and their inverses) lie in `Q`. -/
@[expose, implicit_reducible]
def monoidalLift [MonoidalCategory D] [MonoidalCategory E]
    (Q : MorphismProperty E) [Q.IsMonoidalStable] (F : D ⥤ E) [F.Monoidal]
    (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f))
    (hε : Q (Functor.LaxMonoidal.ε F)) (hη : Q (Functor.OplaxMonoidal.η F))
    (hμ : ∀ X Y : D, Q (Functor.LaxMonoidal.μ F X Y))
    (hδ : ∀ X Y : D, Q (Functor.OplaxMonoidal.δ F X Y)) : (lift Q F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := _root_.CategoryTheory.WideSubcategory.isoMk (Functor.Monoidal.εIso F) hε hη
      μIso := fun X Y ↦
        _root_.CategoryTheory.WideSubcategory.isoMk (Functor.Monoidal.μIso F X Y) (hμ X Y) (hδ X Y)
      μIso_hom_natural_left := fun _ _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
          wideSubcategoryInclusion_map_lift]; simp
      μIso_hom_natural_right := fun _ _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
          wideSubcategoryInclusion_map_lift]; simp
      associativity := fun _ _ _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
          Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator,
          wideSubcategoryInclusion_map_lift]; simp
      left_unitality := fun _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
          Functor.Monoidal.map_leftUnitor, wideSubcategoryInclusion_map_lift]; simp
      right_unitality := fun _ ↦ (wideSubcategoryInclusion Q).map_injective <| by
        simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
          Functor.Monoidal.map_rightUnitor, wideSubcategoryInclusion_map_lift]; simp }

/-- Braided monoidal structure on `WideSubcategory.lift Q F hF` whenever `F` is braided and its
unit and tensor comparison morphisms (and their inverses) lie in `Q`. -/
@[expose, implicit_reducible]
def braidedLift [MonoidalCategory D] [BraidedCategory D] [MonoidalCategory E] [BraidedCategory E]
    (Q : MorphismProperty E) [Q.IsStableUnderBraiding] (F : D ⥤ E) [F.Braided]
    (hF : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), Q (F.map f))
    (hε : Q (Functor.LaxMonoidal.ε F)) (hη : Q (Functor.OplaxMonoidal.η F))
    (hμ : ∀ X Y : D, Q (Functor.LaxMonoidal.μ F X Y))
    (hδ : ∀ X Y : D, Q (Functor.OplaxMonoidal.δ F X Y)) : (lift Q F hF).Braided :=
  let _ := monoidalLift Q F hF hε hη hμ hδ
  { braided := fun X Y ↦ InducedWideCategory.Hom.ext (Functor.LaxBraided.braided X Y) }

/-- Corestriction functor `WideSubcategory P ⥤ WideSubcategory (P.strictMap F)` induced by a
functor `F : D ⥤ E` when `P.strictMap F` is multiplicative. -/
@[expose]
def strictMapFunctor (P : MorphismProperty D) [P.IsMultiplicative] (F : D ⥤ E)
    [(P.strictMap F).IsMultiplicative] : WideSubcategory P ⥤ WideSubcategory (P.strictMap F) :=
  lift (P.strictMap F) (wideSubcategoryInclusion P ⋙ F)
    (fun _ _ f ↦ P.map_mem_strictMap F f.hom f.property)

lemma strictMapFunctor_def (P : MorphismProperty D) [P.IsMultiplicative] (F : D ⥤ E)
    [(P.strictMap F).IsMultiplicative] :
    strictMapFunctor P F = lift (P.strictMap F) (wideSubcategoryInclusion P ⋙ F)
      (fun _ _ f ↦ P.map_mem_strictMap F f.hom f.property) := rfl
@[simp, grind =] lemma strictMapFunctor_obj (P : MorphismProperty D) [P.IsMultiplicative]
    (F : D ⥤ E) [(P.strictMap F).IsMultiplicative] (X : WideSubcategory P) :
    (strictMapFunctor P F).obj X = ⟨F.obj X.obj⟩ := rfl
@[simp, grind =] lemma strictMapFunctor_map_hom (P : MorphismProperty D) [P.IsMultiplicative]
    (F : D ⥤ E) [(P.strictMap F).IsMultiplicative] {X Y : WideSubcategory P} (f : X ⟶ Y) :
    ((strictMapFunctor P F).map f).hom = F.map f.hom := rfl

/-- `WideSubcategory.strictMapFunctor P F` is bijective on objects whenever `F` is bijective on
objects. -/
theorem bijective_strictMapFunctor_obj (P : MorphismProperty D) [P.IsMultiplicative] (F : D ⥤ E)
    [(P.strictMap F).IsMultiplicative] (hObj : Function.Bijective F.obj) :
    Function.Bijective (strictMapFunctor P F).obj :=
  bijective_lift_obj _ _ _ (hObj.comp (bijective_wideSubcategoryInclusion_obj P))

/-- `WideSubcategory.strictMapFunctor P F` inherits faithfulness from `F`. -/
instance instFaithfulStrictMapFunctor (P : MorphismProperty D) [P.IsMultiplicative] (F : D ⥤ E)
    [F.Faithful] [(P.strictMap F).IsMultiplicative] : (strictMapFunctor P F).Faithful where
  map_injective h :=
    InducedWideCategory.Hom.ext (F.map_injective (congrArg InducedWideCategory.Hom.hom h))

/-- When `F : D ⥤ E` is injective on objects, `WideSubcategory.strictMapFunctor P F` is full
(surjective on every hom-set). -/
theorem full_strictMapFunctor (P : MorphismProperty D) [P.IsMultiplicative] (F : D ⥤ E)
    [(P.strictMap F).IsMultiplicative] (hInj : Function.Injective F.obj) :
    (strictMapFunctor P F).Full where
  map_surjective g := by
    obtain ⟨f, hf, hmap⟩ :=
      (MorphismProperty.strictMap_map_iff_of_injective P F hInj g.hom).mp g.property
    exact ⟨⟨f, hf⟩, InducedWideCategory.Hom.ext hmap⟩

/-- `strictMapFunctor P F` followed by `wideSubcategoryInclusion (P.strictMap F)` recovers
`wideSubcategoryInclusion P ⋙ F`. -/
@[simp] lemma strictMapFunctor_comp_wideSubcategoryInclusion (P : MorphismProperty D)
    [P.IsMultiplicative] (F : D ⥤ E) [(P.strictMap F).IsMultiplicative] :
    strictMapFunctor P F ⋙ wideSubcategoryInclusion (P.strictMap F) =
      wideSubcategoryInclusion P ⋙ F := rfl

/-- Whenever `P ≤ Q.inverseImage F` for a multiplicative morphism property `Q` on `E`, composing
`strictMapFunctor P F` with `inclusionOfLe` lifts `wideSubcategoryInclusion P ⋙ F` into
`WideSubcategory Q`. -/
lemma strictMapFunctor_comp_inclusionOfLe (P : MorphismProperty D) [P.IsMultiplicative]
    (F : D ⥤ E) [(P.strictMap F).IsMultiplicative] (Q : MorphismProperty E) [Q.IsMultiplicative]
    (hPQ : P ≤ Q.inverseImage F) :
    strictMapFunctor P F ⋙
        inclusionOfLe
          ((_root_.CategoryTheory.MorphismProperty.strictMap_le_iff_le_inverseImage F P Q).mpr hPQ)
      = lift Q (wideSubcategoryInclusion P ⋙ F) (fun _ _ f ↦ hPQ f.hom f.property) := rfl

private lemma eqToHom_hom {Q : MorphismProperty E} [Q.IsMultiplicative]
    {A B : WideSubcategory Q} (h : A = B) :
    (eqToHom h).hom = eqToHom (congrArg _root_.CategoryTheory.WideSubcategory.obj h) := by
  subst h; rfl

section MonoidalStrictMap

variable [MonoidalCategory D] [MonoidalCategory E]
  (P : MorphismProperty D) [P.IsMonoidalStable] (F : D ⥤ E) [F.Monoidal]

private lemma comp_inclusion_ε :
    Functor.LaxMonoidal.ε (wideSubcategoryInclusion P ⋙ F) = Functor.LaxMonoidal.ε F := by
  simp

private lemma comp_inclusion_η :
    Functor.OplaxMonoidal.η (wideSubcategoryInclusion P ⋙ F) = Functor.OplaxMonoidal.η F := by
  simp

private lemma comp_inclusion_μ (X Y : WideSubcategory P) :
    Functor.LaxMonoidal.μ (wideSubcategoryInclusion P ⋙ F) X Y =
      Functor.LaxMonoidal.μ F X.obj Y.obj := by
  simp

private lemma comp_inclusion_δ (X Y : WideSubcategory P) :
    Functor.OplaxMonoidal.δ (wideSubcategoryInclusion P ⋙ F) X Y =
      Functor.OplaxMonoidal.δ F X.obj Y.obj := by
  simp

variable [(P.strictMap F).IsMonoidalStable]

/-- Strong (strict) monoidal structure on `WideSubcategory.strictMapFunctor P F` induced by a
monoidal functor `F : D ⥤ E` with strict `eqToHom` unit and tensor comparison morphisms. -/
@[expose, implicit_reducible]
def monoidalStrictMapFunctor
    (hε_obj : F.obj (𝟙_ D) = 𝟙_ E := by rfl)
    (hε : Functor.LaxMonoidal.ε F = eqToHom hε_obj.symm := by rfl)
    (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y := by intros; rfl)
    (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm := by intros; rfl) :
    (strictMapFunctor P F).Monoidal :=
  monoidalLift (P.strictMap F) (wideSubcategoryInclusion P ⋙ F)
    (fun _ _ f ↦ P.map_mem_strictMap F f.hom f.property)
    (by
      rw [comp_inclusion_ε, hε]
      exact _root_.CategoryTheory.MorphismProperty.ContainsIdentities.eqToHom _ _)
    (by
      rw [comp_inclusion_η, MorphismProperty.oplax_η_eq_eqToHom F hε_obj hε]
      exact _root_.CategoryTheory.MorphismProperty.ContainsIdentities.eqToHom _ _)
    (fun X Y ↦ by
      rw [comp_inclusion_μ, hμ]
      exact _root_.CategoryTheory.MorphismProperty.ContainsIdentities.eqToHom _ _)
    (fun X Y ↦ by
      rw [comp_inclusion_δ, MorphismProperty.oplax_δ_eq_eqToHom F hμ_obj hμ]
      exact _root_.CategoryTheory.MorphismProperty.ContainsIdentities.eqToHom _ _)

section StrictMapComparison

variable (hε_obj : F.obj (𝟙_ D) = 𝟙_ E) (hε : Functor.LaxMonoidal.ε F = eqToHom hε_obj.symm)
  (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y)
  (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm)

/-- Underlying morphism of `Functor.LaxMonoidal.ε (strictMapFunctor P F)`. -/
lemma strictMapFunctor_ε_hom :
    let _ := monoidalStrictMapFunctor P F hε_obj hε hμ_obj hμ
    (Functor.LaxMonoidal.ε (strictMapFunctor P F)).hom = Functor.LaxMonoidal.ε F :=
  comp_inclusion_ε P F

/-- Underlying morphism of `Functor.OplaxMonoidal.η (strictMapFunctor P F)`. -/
lemma strictMapFunctor_η_hom :
    let _ := monoidalStrictMapFunctor P F hε_obj hε hμ_obj hμ
    (Functor.OplaxMonoidal.η (strictMapFunctor P F)).hom = Functor.OplaxMonoidal.η F :=
  comp_inclusion_η P F

/-- Underlying morphism of `Functor.LaxMonoidal.μ (strictMapFunctor P F) X Y`. -/
lemma strictMapFunctor_μ_hom (X Y : WideSubcategory P) :
    let _ := monoidalStrictMapFunctor P F hε_obj hε hμ_obj hμ
    (Functor.LaxMonoidal.μ (strictMapFunctor P F) X Y).hom = Functor.LaxMonoidal.μ F X.obj Y.obj :=
  comp_inclusion_μ P F X Y

/-- Underlying morphism of `Functor.OplaxMonoidal.δ (strictMapFunctor P F) X Y`. -/
lemma strictMapFunctor_δ_hom (X Y : WideSubcategory P) :
    let _ := monoidalStrictMapFunctor P F hε_obj hε hμ_obj hμ
    (Functor.OplaxMonoidal.δ (strictMapFunctor P F) X Y).hom =
      Functor.OplaxMonoidal.δ F X.obj Y.obj := comp_inclusion_δ P F X Y

/-- Under `monoidalStrictMapFunctor`, `Functor.LaxMonoidal.ε (strictMapFunctor P F)` is
`eqToHom (congrArg WideSubcategory.mk hε_obj.symm)`. -/
lemma strictMapFunctor_ε :
    let _ := monoidalStrictMapFunctor P F hε_obj hε hμ_obj hμ
    Functor.LaxMonoidal.ε (strictMapFunctor P F) =
      eqToHom (congrArg _root_.CategoryTheory.WideSubcategory.mk hε_obj.symm) :=
  InducedWideCategory.Hom.ext ((comp_inclusion_ε P F).trans (hε.trans (eqToHom_hom _).symm))

/-- Under `monoidalStrictMapFunctor`, `Functor.OplaxMonoidal.η (strictMapFunctor P F)` is
`eqToHom (congrArg WideSubcategory.mk hε_obj)`. -/
lemma strictMapFunctor_η :
    let _ := monoidalStrictMapFunctor P F hε_obj hε hμ_obj hμ
    Functor.OplaxMonoidal.η (strictMapFunctor P F) =
      eqToHom (congrArg _root_.CategoryTheory.WideSubcategory.mk hε_obj) :=
  InducedWideCategory.Hom.ext ((comp_inclusion_η P F).trans
    ((MorphismProperty.oplax_η_eq_eqToHom F hε_obj hε).trans (eqToHom_hom _).symm))

/-- Under `monoidalStrictMapFunctor`, `Functor.LaxMonoidal.μ (strictMapFunctor P F) X Y` is
`eqToHom (congrArg WideSubcategory.mk (hμ_obj X.obj Y.obj).symm)`. -/
lemma strictMapFunctor_μ (X Y : WideSubcategory P) :
    let _ := monoidalStrictMapFunctor P F hε_obj hε hμ_obj hμ
    Functor.LaxMonoidal.μ (strictMapFunctor P F) X Y =
      eqToHom (congrArg _root_.CategoryTheory.WideSubcategory.mk (hμ_obj X.obj Y.obj).symm) :=
  InducedWideCategory.Hom.ext
    ((comp_inclusion_μ P F X Y).trans ((hμ X.obj Y.obj).trans (eqToHom_hom _).symm))

/-- Under `monoidalStrictMapFunctor`, `Functor.OplaxMonoidal.δ (strictMapFunctor P F) X Y` is
`eqToHom (congrArg WideSubcategory.mk (hμ_obj X.obj Y.obj))`. -/
lemma strictMapFunctor_δ (X Y : WideSubcategory P) :
    let _ := monoidalStrictMapFunctor P F hε_obj hε hμ_obj hμ
    Functor.OplaxMonoidal.δ (strictMapFunctor P F) X Y =
      eqToHom (congrArg _root_.CategoryTheory.WideSubcategory.mk (hμ_obj X.obj Y.obj)) :=
  InducedWideCategory.Hom.ext ((comp_inclusion_δ P F X Y).trans
    ((MorphismProperty.oplax_δ_eq_eqToHom F hμ_obj hμ X.obj Y.obj).trans (eqToHom_hom _).symm))

end StrictMapComparison

end MonoidalStrictMap

/-- Braided monoidal structure on `WideSubcategory.strictMapFunctor P F` induced by a braided
functor `F : D ⥤ E` with strict `eqToHom` unit and tensor comparison morphisms. -/
@[expose, implicit_reducible]
def braidedStrictMapFunctor [MonoidalCategory D] [BraidedCategory D]
    [MonoidalCategory E] [BraidedCategory E]
    (P : MorphismProperty D) [P.IsStableUnderBraiding]
    (F : D ⥤ E) [F.Braided] [(P.strictMap F).IsStableUnderBraiding]
    (hε_obj : F.obj (𝟙_ D) = 𝟙_ E := by rfl)
    (hε : Functor.LaxMonoidal.ε F = eqToHom hε_obj.symm := by rfl)
    (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y := by intros; rfl)
    (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm := by intros; rfl) :
    (strictMapFunctor P F).Braided :=
  braidedLift (P.strictMap F) (wideSubcategoryInclusion P ⋙ F)
    (fun _ _ f ↦ P.map_mem_strictMap F f.hom f.property)
    (by
      rw [comp_inclusion_ε, hε]
      exact _root_.CategoryTheory.MorphismProperty.ContainsIdentities.eqToHom _ _)
    (by
      rw [comp_inclusion_η, MorphismProperty.oplax_η_eq_eqToHom F hε_obj hε]
      exact _root_.CategoryTheory.MorphismProperty.ContainsIdentities.eqToHom _ _)
    (fun X Y ↦ by
      rw [comp_inclusion_μ, hμ]
      exact _root_.CategoryTheory.MorphismProperty.ContainsIdentities.eqToHom _ _)
    (fun X Y ↦ by
      rw [comp_inclusion_δ, MorphismProperty.oplax_δ_eq_eqToHom F hμ_obj hμ]
      exact _root_.CategoryTheory.MorphismProperty.ContainsIdentities.eqToHom _ _)

/-- The underlying monoidal structure of `braidedStrictMapFunctor` coincides with
`monoidalStrictMapFunctor`. -/
lemma braidedStrictMapFunctor_toMonoidal [MonoidalCategory D] [BraidedCategory D]
    [MonoidalCategory E] [BraidedCategory E]
    (P : MorphismProperty D) [P.IsStableUnderBraiding]
    (F : D ⥤ E) [F.Braided] [(P.strictMap F).IsStableUnderBraiding]
    (hε_obj : F.obj (𝟙_ D) = 𝟙_ E := by rfl)
    (hε : Functor.LaxMonoidal.ε F = eqToHom hε_obj.symm := by rfl)
    (hμ_obj : ∀ X Y : D, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y := by intros; rfl)
    (hμ : ∀ X Y : D, Functor.LaxMonoidal.μ F X Y = eqToHom (hμ_obj X Y).symm := by intros; rfl) :
    (braidedStrictMapFunctor P F hε_obj hε hμ_obj hμ).toMonoidal =
      monoidalStrictMapFunctor P F hε_obj hε hμ_obj hμ := rfl

end LiftAndStrictMap

end WideSubcategory

/-! ### 3. Lawful Lens Morphism Properties on `CartesianLensCat C` -/

namespace CartesianLensCat

section LawfulProperties

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- Morphism property on `CartesianLensCat C` carving out lenses satisfying `IsPutGet`. -/
@[expose]
def putGetProp : MorphismProperty (CartesianLensCat C) := fun _ _ l ↦ l.IsPutGet
lemma putGetProp_def : putGetProp C = fun _ _ l ↦ l.IsPutGet := rfl
@[simp, grind =] lemma putGetProp_iff {X Y : CartesianLensCat C} (l : X ⟶ Y) :
    putGetProp C l ↔ l.IsPutGet := Iff.rfl

/-- Morphism property on `CartesianLensCat C` carving out lenses satisfying `IsGetPut`. -/
@[expose]
def getPutProp : MorphismProperty (CartesianLensCat C) := fun _ _ l ↦ l.IsGetPut
lemma getPutProp_def : getPutProp C = fun _ _ l ↦ l.IsGetPut := rfl
@[simp, grind =] lemma getPutProp_iff {X Y : CartesianLensCat C} (l : X ⟶ Y) :
    getPutProp C l ↔ l.IsGetPut := Iff.rfl

/-- Morphism property on `CartesianLensCat C` carving out well-behaved lenses (`IsWellBehaved`). -/
@[expose]
def wellBehavedProp : MorphismProperty (CartesianLensCat C) := fun _ _ l ↦ l.IsWellBehaved
lemma wellBehavedProp_def : wellBehavedProp C = fun _ _ l ↦ l.IsWellBehaved := rfl
@[simp, grind =] lemma wellBehavedProp_iff {X Y : CartesianLensCat C} (l : X ⟶ Y) :
    wellBehavedProp C l ↔ l.IsWellBehaved := Iff.rfl

/-- Morphism property on `CartesianLensCat C` carving out `IsPutGetPutPut` lenses (`IsPutGet` and
`IsPutPut`, without requiring `IsGetPut`). -/
@[expose]
def putGetPutPutProp : MorphismProperty (CartesianLensCat C) := fun _ _ l ↦ l.IsPutGetPutPut
lemma putGetPutPutProp_def : putGetPutPutProp C = fun _ _ l ↦ l.IsPutGetPutPut := rfl
@[simp, grind =] lemma putGetPutPutProp_iff {X Y : CartesianLensCat C} (l : X ⟶ Y) :
    putGetPutPutProp C l ↔ l.IsPutGetPutPut := Iff.rfl

/-- Morphism property on `CartesianLensCat C` carving out very well-behaved lenses
(`IsVeryWellBehaved`). -/
@[expose]
def veryWellBehavedProp : MorphismProperty (CartesianLensCat C) := fun _ _ l ↦ l.IsVeryWellBehaved
lemma veryWellBehavedProp_def : veryWellBehavedProp C = fun _ _ l ↦ l.IsVeryWellBehaved := rfl
@[simp, grind =] lemma veryWellBehavedProp_iff {X Y : CartesianLensCat C} (l : X ⟶ Y) :
    veryWellBehavedProp C l ↔ l.IsVeryWellBehaved := Iff.rfl

/-- Every very well-behaved lens is well-behaved (`veryWellBehavedProp C ≤ wellBehavedProp C`). -/
lemma veryWellBehavedProp_le_wellBehavedProp : veryWellBehavedProp C ≤ wellBehavedProp C :=
  fun _ _ _ h ↦ @CartesianLens.instIsWellBehavedOfIsVeryWellBehaved _ _ _ _ _ _ h

/-- Every very well-behaved lens satisfies `IsPutGetPutPut`
(`veryWellBehavedProp C ≤ putGetPutPutProp C`). -/
lemma veryWellBehavedProp_le_putGetPutPutProp : veryWellBehavedProp C ≤ putGetPutPutProp C :=
  fun _ _ _ h ↦ @CartesianLens.instIsPutGetPutPutOfIsVeryWellBehaved _ _ _ _ _ _ h

/-- Every well-behaved lens satisfies `IsPutGet` (`wellBehavedProp C ≤ putGetProp C`). -/
lemma wellBehavedProp_le_putGetProp : wellBehavedProp C ≤ putGetProp C :=
  fun _ _ _ h ↦ h.toIsPutGet

/-- Every well-behaved lens satisfies `IsGetPut` (`wellBehavedProp C ≤ getPutProp C`). -/
lemma wellBehavedProp_le_getPutProp : wellBehavedProp C ≤ getPutProp C :=
  fun _ _ _ h ↦ h.toIsGetPut

/-- Every `IsPutGetPutPut` lens satisfies `IsPutGet` (`putGetPutPutProp C ≤ putGetProp C`). -/
lemma putGetPutPutProp_le_putGetProp : putGetPutPutProp C ≤ putGetProp C :=
  fun _ _ _ h ↦ h.toIsPutGet

/-- Every very well-behaved lens satisfies `IsPutGet` (`veryWellBehavedProp C ≤ putGetProp C`). -/
lemma veryWellBehavedProp_le_putGetProp : veryWellBehavedProp C ≤ putGetProp C :=
  (veryWellBehavedProp_le_wellBehavedProp C).trans (wellBehavedProp_le_putGetProp C)

/-- Every very well-behaved lens satisfies `IsGetPut` (`veryWellBehavedProp C ≤ getPutProp C`). -/
lemma veryWellBehavedProp_le_getPutProp : veryWellBehavedProp C ≤ getPutProp C :=
  (veryWellBehavedProp_le_wellBehavedProp C).trans (wellBehavedProp_le_getPutProp C)

/-- `wellBehavedProp C` is the infimum `putGetProp C ⊓ getPutProp C`. -/
theorem wellBehavedProp_eq_inf : wellBehavedProp C = putGetProp C ⊓ getPutProp C := by
  ext X Y l; simp [CartesianLens.isWellBehaved_iff]

/-- `veryWellBehavedProp C` is the infimum `wellBehavedProp C ⊓ putGetPutPutProp C`. -/
theorem veryWellBehavedProp_eq_inf :
    veryWellBehavedProp C = wellBehavedProp C ⊓ putGetPutPutProp C := by
  ext X Y l
  simp [CartesianLens.isVeryWellBehaved_iff, CartesianLens.isWellBehaved_iff,
    CartesianLens.isPutGetPutPut_iff]
  tauto

/-- `putGetProp C` is multiplicative on `CartesianLensCat C`. -/
instance instIsMultiplicativePutGetProp : (putGetProp C).IsMultiplicative where
  id_mem _ := by rw [putGetProp_iff, id_eq]; infer_instance
  comp_mem _ _ hf hg := by rw [putGetProp_iff] at hf hg ⊢; rw [comp_eq]; infer_instance

/-- `getPutProp C` is multiplicative on `CartesianLensCat C`. -/
instance instIsMultiplicativeGetPutProp : (getPutProp C).IsMultiplicative where
  id_mem _ := by rw [getPutProp_iff, id_eq]; infer_instance
  comp_mem _ _ hf hg := by rw [getPutProp_iff] at hf hg ⊢; rw [comp_eq]; infer_instance

/-- `wellBehavedProp C` is multiplicative on `CartesianLensCat C`. -/
instance instIsMultiplicativeWellBehavedProp : (wellBehavedProp C).IsMultiplicative where
  id_mem _ := by rw [wellBehavedProp_iff, id_eq]; infer_instance
  comp_mem _ _ hf hg := by rw [wellBehavedProp_iff] at hf hg ⊢; rw [comp_eq]; infer_instance

/-- `putGetPutPutProp C` is multiplicative on `CartesianLensCat C`. -/
instance instIsMultiplicativePutGetPutPutProp : (putGetPutPutProp C).IsMultiplicative where
  id_mem _ := by rw [putGetPutPutProp_iff, id_eq]; infer_instance
  comp_mem _ _ hf hg := by rw [putGetPutPutProp_iff] at hf hg ⊢; rw [comp_eq]; infer_instance

/-- `veryWellBehavedProp C` is multiplicative on `CartesianLensCat C`. -/
instance instIsMultiplicativeVeryWellBehavedProp : (veryWellBehavedProp C).IsMultiplicative where
  id_mem _ := by rw [veryWellBehavedProp_iff, id_eq]; infer_instance
  comp_mem _ _ hf hg := by rw [veryWellBehavedProp_iff] at hf hg ⊢; rw [comp_eq]; infer_instance

section BraidedStability

variable [BraidedCategory C]

private lemma isStableUnderBraiding_of_le_of_isMonoidal
    {P : MorphismProperty (CartesianLensCat C)} [P.IsMonoidal]
    (hIso : veryWellBehavedProp C ≤ P) : P.IsStableUnderBraiding where
  associator_hom_mem _ _ _ :=
    hIso _ ((veryWellBehavedProp_iff C _).mpr (by rw [associator_hom]; infer_instance))
  associator_inv_mem _ _ _ :=
    hIso _ ((veryWellBehavedProp_iff C _).mpr (by rw [associator_inv]; infer_instance))
  leftUnitor_hom_mem _ :=
    hIso _ ((veryWellBehavedProp_iff C _).mpr (by rw [leftUnitor_hom]; infer_instance))
  leftUnitor_inv_mem _ :=
    hIso _ ((veryWellBehavedProp_iff C _).mpr (by rw [leftUnitor_inv]; infer_instance))
  rightUnitor_hom_mem _ :=
    hIso _ ((veryWellBehavedProp_iff C _).mpr (by rw [rightUnitor_hom]; infer_instance))
  rightUnitor_inv_mem _ :=
    hIso _ ((veryWellBehavedProp_iff C _).mpr (by rw [rightUnitor_inv]; infer_instance))
  braiding_hom_mem _ _ :=
    hIso _ ((veryWellBehavedProp_iff C _).mpr (by rw [braiding_hom]; infer_instance))
  braiding_inv_mem _ _ :=
    hIso _ ((veryWellBehavedProp_iff C _).mpr (by rw [braiding_inv]; infer_instance))

/-- `putGetProp C` is monoidal on `CartesianLensCat C`. -/
instance instIsMonoidalPutGetProp : (putGetProp C).IsMonoidal where
  whiskerLeft _ _ _ _ hg := by rw [putGetProp_iff] at hg ⊢; rw [whiskerLeft_eq]; infer_instance
  whiskerRight _ hf _ := by rw [putGetProp_iff] at hf ⊢; rw [whiskerRight_eq]; infer_instance

/-- `putGetProp C` is braided-stable on `CartesianLensCat C`. -/
instance instIsStableUnderBraidingPutGetProp : (putGetProp C).IsStableUnderBraiding :=
  isStableUnderBraiding_of_le_of_isMonoidal C (veryWellBehavedProp_le_putGetProp C)

/-- `getPutProp C` is monoidal on `CartesianLensCat C`. -/
instance instIsMonoidalGetPutProp : (getPutProp C).IsMonoidal where
  whiskerLeft _ _ _ _ hg := by rw [getPutProp_iff] at hg ⊢; rw [whiskerLeft_eq]; infer_instance
  whiskerRight _ hf _ := by rw [getPutProp_iff] at hf ⊢; rw [whiskerRight_eq]; infer_instance

/-- `getPutProp C` is braided-stable on `CartesianLensCat C`. -/
instance instIsStableUnderBraidingGetPutProp : (getPutProp C).IsStableUnderBraiding :=
  isStableUnderBraiding_of_le_of_isMonoidal C (veryWellBehavedProp_le_getPutProp C)

/-- `wellBehavedProp C` is braided-stable on `CartesianLensCat C`. -/
instance instIsStableUnderBraidingWellBehavedProp : (wellBehavedProp C).IsStableUnderBraiding :=
  wellBehavedProp_eq_inf C ▸ MorphismProperty.IsStableUnderBraiding.inf _ _

/-- `putGetPutPutProp C` is monoidal on `CartesianLensCat C`. -/
instance instIsMonoidalPutGetPutPutProp : (putGetPutPutProp C).IsMonoidal where
  whiskerLeft _ _ _ _ hg := by
    rw [putGetPutPutProp_iff] at hg ⊢; rw [whiskerLeft_eq]; infer_instance
  whiskerRight _ hf _ := by
    rw [putGetPutPutProp_iff] at hf ⊢; rw [whiskerRight_eq]; infer_instance

/-- `putGetPutPutProp C` is braided-stable on `CartesianLensCat C`. -/
instance instIsStableUnderBraidingPutGetPutPutProp : (putGetPutPutProp C).IsStableUnderBraiding :=
  isStableUnderBraiding_of_le_of_isMonoidal C (veryWellBehavedProp_le_putGetPutPutProp C)

/-- `veryWellBehavedProp C` is braided-stable on `CartesianLensCat C`. -/
instance instIsStableUnderBraidingVeryWellBehavedProp :
    (veryWellBehavedProp C).IsStableUnderBraiding :=
  veryWellBehavedProp_eq_inf C ▸ MorphismProperty.IsStableUnderBraiding.inf _ _

end BraidedStability

end LawfulProperties

end CartesianLensCat

/-! ### 4. Lawful Lens Categories, Diamond Inclusions, and Core Lift -/

/-- Wide subcategory `PutGetLensCat C` of `CartesianLensCat C` consisting of lenses satisfying
`IsPutGet`; inherits `SymmetricCategory` whenever `C` is braided cartesian monoidal. -/
abbrev PutGetLensCat (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :=
  WideSubcategory (CartesianLensCat.putGetProp C)

/-- Wide subcategory `WellBehavedLensCat C` of `CartesianLensCat C` consisting of well-behaved
lenses (`IsPutGet` and `IsGetPut`); inherits `SymmetricCategory` whenever `C` is braided cartesian
monoidal. -/
abbrev WellBehavedLensCat (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :=
  WideSubcategory (CartesianLensCat.wellBehavedProp C)

/-- Wide subcategory `PutGetPutPutLensCat C` of `CartesianLensCat C` consisting of lenses
satisfying `IsPutGetPutPut` (`IsPutGet` and `IsPutPut`); inherits `SymmetricCategory` whenever `C`
is braided cartesian monoidal. -/
abbrev PutGetPutPutLensCat (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :=
  WideSubcategory (CartesianLensCat.putGetPutPutProp C)

/-- Wide subcategory `VeryWellBehavedLensCat C` of `CartesianLensCat C` consisting of very
well-behaved lenses (`IsPutGet`, `IsGetPut`, and `IsPutPut`); inherits `SymmetricCategory` whenever
`C` is braided cartesian monoidal. -/
abbrev VeryWellBehavedLensCat (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :=
  WideSubcategory (CartesianLensCat.veryWellBehavedProp C)

section InclusionDiamond

open scoped PaperLib.CategoryTheory

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- Faithful inclusion functor `PutGetLensCat C ⥤ CartesianLensCat C`. -/
@[expose]
def pgToLensFunctor : PutGetLensCat C ⥤ CartesianLensCat C :=
  wideSubcategoryInclusion (CartesianLensCat.putGetProp C)

lemma pgToLensFunctor_def :
    pgToLensFunctor C = wideSubcategoryInclusion (CartesianLensCat.putGetProp C) := rfl
@[simp, grind =] lemma pgToLensFunctor_obj (X : PutGetLensCat C) :
    (pgToLensFunctor C).obj X = X.obj := rfl
@[simp, grind =] lemma pgToLensFunctor_map {X Y : PutGetLensCat C} (f : X ⟶ Y) :
    (pgToLensFunctor C).map f = f.hom := rfl
/-- `pgToLensFunctor C` is bijective on objects. -/
theorem bijective_pgToLensFunctor_obj : Function.Bijective (pgToLensFunctor C).obj :=
  bijective_wideSubcategoryInclusion_obj _
/-- `pgToLensFunctor C` is faithful. -/
instance instFaithfulPgToLensFunctor : (pgToLensFunctor C).Faithful :=
  inferInstanceAs (wideSubcategoryInclusion _).Faithful

/-- Faithful inclusion functor `WellBehavedLensCat C ⥤ PutGetLensCat C`. -/
@[expose]
def wbToPgFunctor : WellBehavedLensCat C ⥤ PutGetLensCat C :=
  WideSubcategory.inclusionOfLe (CartesianLensCat.wellBehavedProp_le_putGetProp C)

lemma wbToPgFunctor_def : wbToPgFunctor C =
    WideSubcategory.inclusionOfLe (CartesianLensCat.wellBehavedProp_le_putGetProp C) := rfl
@[simp, grind =] lemma wbToPgFunctor_obj (X : WellBehavedLensCat C) :
    (wbToPgFunctor C).obj X = ⟨X.obj⟩ := rfl
@[simp, grind =] lemma wbToPgFunctor_map_hom {X Y : WellBehavedLensCat C} (f : X ⟶ Y) :
    ((wbToPgFunctor C).map f).hom = f.hom := rfl
/-- `wbToPgFunctor C` is bijective on objects. -/
theorem bijective_wbToPgFunctor_obj : Function.Bijective (wbToPgFunctor C).obj :=
  WideSubcategory.bijective_inclusionOfLe_obj _
/-- `wbToPgFunctor C` is faithful. -/
instance instFaithfulWbToPgFunctor : (wbToPgFunctor C).Faithful :=
  inferInstanceAs (WideSubcategory.inclusionOfLe _).Faithful

/-- Faithful inclusion functor `PutGetPutPutLensCat C ⥤ PutGetLensCat C`. -/
@[expose]
def pgppToPgFunctor : PutGetPutPutLensCat C ⥤ PutGetLensCat C :=
  WideSubcategory.inclusionOfLe (CartesianLensCat.putGetPutPutProp_le_putGetProp C)

lemma pgppToPgFunctor_def : pgppToPgFunctor C =
    WideSubcategory.inclusionOfLe (CartesianLensCat.putGetPutPutProp_le_putGetProp C) := rfl
@[simp, grind =] lemma pgppToPgFunctor_obj (X : PutGetPutPutLensCat C) :
    (pgppToPgFunctor C).obj X = ⟨X.obj⟩ := rfl
@[simp, grind =] lemma pgppToPgFunctor_map_hom {X Y : PutGetPutPutLensCat C} (f : X ⟶ Y) :
    ((pgppToPgFunctor C).map f).hom = f.hom := rfl
/-- `pgppToPgFunctor C` is bijective on objects. -/
theorem bijective_pgppToPgFunctor_obj : Function.Bijective (pgppToPgFunctor C).obj :=
  WideSubcategory.bijective_inclusionOfLe_obj _
/-- `pgppToPgFunctor C` is faithful. -/
instance instFaithfulPgppToPgFunctor : (pgppToPgFunctor C).Faithful :=
  inferInstanceAs (WideSubcategory.inclusionOfLe _).Faithful

/-- Faithful inclusion functor `VeryWellBehavedLensCat C ⥤ WellBehavedLensCat C`. -/
@[expose]
def vwbToWbFunctor : VeryWellBehavedLensCat C ⥤ WellBehavedLensCat C :=
  WideSubcategory.inclusionOfLe (CartesianLensCat.veryWellBehavedProp_le_wellBehavedProp C)

lemma vwbToWbFunctor_def : vwbToWbFunctor C =
    WideSubcategory.inclusionOfLe
      (CartesianLensCat.veryWellBehavedProp_le_wellBehavedProp C) := rfl
@[simp, grind =] lemma vwbToWbFunctor_obj (X : VeryWellBehavedLensCat C) :
    (vwbToWbFunctor C).obj X = ⟨X.obj⟩ := rfl
@[simp, grind =] lemma vwbToWbFunctor_map_hom {X Y : VeryWellBehavedLensCat C} (f : X ⟶ Y) :
    ((vwbToWbFunctor C).map f).hom = f.hom := rfl
/-- `vwbToWbFunctor C` is bijective on objects. -/
theorem bijective_vwbToWbFunctor_obj : Function.Bijective (vwbToWbFunctor C).obj :=
  WideSubcategory.bijective_inclusionOfLe_obj _
/-- `vwbToWbFunctor C` is faithful. -/
instance instFaithfulVwbToWbFunctor : (vwbToWbFunctor C).Faithful :=
  inferInstanceAs (WideSubcategory.inclusionOfLe _).Faithful

/-- Faithful inclusion functor `VeryWellBehavedLensCat C ⥤ PutGetPutPutLensCat C`. -/
@[expose]
def vwbToPgppFunctor : VeryWellBehavedLensCat C ⥤ PutGetPutPutLensCat C :=
  WideSubcategory.inclusionOfLe (CartesianLensCat.veryWellBehavedProp_le_putGetPutPutProp C)

lemma vwbToPgppFunctor_def : vwbToPgppFunctor C =
    WideSubcategory.inclusionOfLe
      (CartesianLensCat.veryWellBehavedProp_le_putGetPutPutProp C) := rfl
@[simp, grind =] lemma vwbToPgppFunctor_obj (X : VeryWellBehavedLensCat C) :
    (vwbToPgppFunctor C).obj X = ⟨X.obj⟩ := rfl
@[simp, grind =] lemma vwbToPgppFunctor_map_hom {X Y : VeryWellBehavedLensCat C} (f : X ⟶ Y) :
    ((vwbToPgppFunctor C).map f).hom = f.hom := rfl
/-- `vwbToPgppFunctor C` is bijective on objects. -/
theorem bijective_vwbToPgppFunctor_obj : Function.Bijective (vwbToPgppFunctor C).obj :=
  WideSubcategory.bijective_inclusionOfLe_obj _
/-- `vwbToPgppFunctor C` is faithful. -/
instance instFaithfulVwbToPgppFunctor : (vwbToPgppFunctor C).Faithful :=
  inferInstanceAs (WideSubcategory.inclusionOfLe _).Faithful

/-- Direct faithful inclusion functor `VeryWellBehavedLensCat C ⥤ CartesianLensCat C`. -/
@[expose]
def vwbToLensFunctor : VeryWellBehavedLensCat C ⥤ CartesianLensCat C :=
  wideSubcategoryInclusion (CartesianLensCat.veryWellBehavedProp C)

lemma vwbToLensFunctor_def :
    vwbToLensFunctor C = wideSubcategoryInclusion (CartesianLensCat.veryWellBehavedProp C) := rfl
@[simp, grind =] lemma vwbToLensFunctor_obj (X : VeryWellBehavedLensCat C) :
    (vwbToLensFunctor C).obj X = X.obj := rfl
@[simp, grind =] lemma vwbToLensFunctor_map {X Y : VeryWellBehavedLensCat C} (f : X ⟶ Y) :
    (vwbToLensFunctor C).map f = f.hom := rfl
/-- `vwbToLensFunctor C` is bijective on objects. -/
theorem bijective_vwbToLensFunctor_obj : Function.Bijective (vwbToLensFunctor C).obj :=
  bijective_wideSubcategoryInclusion_obj _
/-- `vwbToLensFunctor C` is faithful. -/
instance instFaithfulVwbToLensFunctor : (vwbToLensFunctor C).Faithful :=
  inferInstanceAs (wideSubcategoryInclusion _).Faithful

/-- Strict commutation of the diamond of lawful lens inclusions into `PutGetLensCat C`. -/
theorem vwb_inclusion_diamond :
    vwbToWbFunctor C ⋙ wbToPgFunctor C = vwbToPgppFunctor C ⋙ pgppToPgFunctor C := rfl

/-- Factorization of `vwbToLensFunctor C` through `WellBehavedLensCat C` and `PutGetLensCat C`. -/
theorem vwbToWb_comp_wbToPg_comp_pgToLens :
    (vwbToWbFunctor C ⋙ wbToPgFunctor C) ⋙ pgToLensFunctor C = vwbToLensFunctor C := rfl

/-- Factorization of `vwbToLensFunctor C` through `PutGetPutPutLensCat C` and `PutGetLensCat C`. -/
theorem vwbToPgpp_comp_pgppToPg_comp_pgToLens :
    (vwbToPgppFunctor C ⋙ pgppToPgFunctor C) ⋙ pgToLensFunctor C = vwbToLensFunctor C := rfl

section MonoidalInclusions

variable [BraidedCategory C]

/-- `pgToLensFunctor C` is strict monoidal. -/
instance instMonoidalPgToLensFunctor : (pgToLensFunctor C).Monoidal :=
  inferInstanceAs (wideSubcategoryInclusion (CartesianLensCat.putGetProp C)).Monoidal
@[simp] lemma pgToLensFunctor_ε :
    Functor.LaxMonoidal.ε (pgToLensFunctor C) = 𝟙 (𝟙_ (CartesianLensCat C)) := rfl
@[simp] lemma pgToLensFunctor_η :
    Functor.OplaxMonoidal.η (pgToLensFunctor C) = 𝟙 (𝟙_ (CartesianLensCat C)) := rfl
@[simp] lemma pgToLensFunctor_μ (X Y : PutGetLensCat C) :
    Functor.LaxMonoidal.μ (pgToLensFunctor C) X Y = 𝟙 (X.obj ⊗ Y.obj) := rfl
@[simp] lemma pgToLensFunctor_δ (X Y : PutGetLensCat C) :
    Functor.OplaxMonoidal.δ (pgToLensFunctor C) X Y = 𝟙 (X.obj ⊗ Y.obj) := rfl
/-- `pgToLensFunctor C` is braided (hence symmetric) monoidal. -/
instance instBraidedPgToLensFunctor : (pgToLensFunctor C).Braided :=
  inferInstanceAs (wideSubcategoryInclusion (CartesianLensCat.putGetProp C)).Braided

/-- `wbToPgFunctor C` is strict monoidal. -/
instance instMonoidalWbToPgFunctor : (wbToPgFunctor C).Monoidal :=
  inferInstanceAs
    (WideSubcategory.inclusionOfLe (CartesianLensCat.wellBehavedProp_le_putGetProp C)).Monoidal
@[simp] lemma wbToPgFunctor_ε :
    Functor.LaxMonoidal.ε (wbToPgFunctor C) = 𝟙 (𝟙_ (PutGetLensCat C)) := rfl
@[simp] lemma wbToPgFunctor_η :
    Functor.OplaxMonoidal.η (wbToPgFunctor C) = 𝟙 (𝟙_ (PutGetLensCat C)) := rfl
@[simp] lemma wbToPgFunctor_μ (X Y : WellBehavedLensCat C) :
    Functor.LaxMonoidal.μ (wbToPgFunctor C) X Y = 𝟙 (⟨X.obj ⊗ Y.obj⟩ : PutGetLensCat C) := rfl
@[simp] lemma wbToPgFunctor_δ (X Y : WellBehavedLensCat C) :
    Functor.OplaxMonoidal.δ (wbToPgFunctor C) X Y = 𝟙 (⟨X.obj ⊗ Y.obj⟩ : PutGetLensCat C) := rfl
/-- `wbToPgFunctor C` is braided (hence symmetric) monoidal. -/
instance instBraidedWbToPgFunctor : (wbToPgFunctor C).Braided :=
  inferInstanceAs
    (WideSubcategory.inclusionOfLe (CartesianLensCat.wellBehavedProp_le_putGetProp C)).Braided

/-- `pgppToPgFunctor C` is strict monoidal. -/
instance instMonoidalPgppToPgFunctor : (pgppToPgFunctor C).Monoidal :=
  inferInstanceAs
    (WideSubcategory.inclusionOfLe (CartesianLensCat.putGetPutPutProp_le_putGetProp C)).Monoidal
@[simp] lemma pgppToPgFunctor_ε :
    Functor.LaxMonoidal.ε (pgppToPgFunctor C) = 𝟙 (𝟙_ (PutGetLensCat C)) := rfl
@[simp] lemma pgppToPgFunctor_η :
    Functor.OplaxMonoidal.η (pgppToPgFunctor C) = 𝟙 (𝟙_ (PutGetLensCat C)) := rfl
@[simp] lemma pgppToPgFunctor_μ (X Y : PutGetPutPutLensCat C) :
    Functor.LaxMonoidal.μ (pgppToPgFunctor C) X Y = 𝟙 (⟨X.obj ⊗ Y.obj⟩ : PutGetLensCat C) := rfl
@[simp] lemma pgppToPgFunctor_δ (X Y : PutGetPutPutLensCat C) :
    Functor.OplaxMonoidal.δ (pgppToPgFunctor C) X Y = 𝟙 (⟨X.obj ⊗ Y.obj⟩ : PutGetLensCat C) := rfl
/-- `pgppToPgFunctor C` is braided (hence symmetric) monoidal. -/
instance instBraidedPgppToPgFunctor : (pgppToPgFunctor C).Braided :=
  inferInstanceAs
    (WideSubcategory.inclusionOfLe (CartesianLensCat.putGetPutPutProp_le_putGetProp C)).Braided

/-- `vwbToWbFunctor C` is strict monoidal. -/
instance instMonoidalVwbToWbFunctor : (vwbToWbFunctor C).Monoidal :=
  inferInstanceAs
    (WideSubcategory.inclusionOfLe
      (CartesianLensCat.veryWellBehavedProp_le_wellBehavedProp C)).Monoidal
@[simp] lemma vwbToWbFunctor_ε :
    Functor.LaxMonoidal.ε (vwbToWbFunctor C) = 𝟙 (𝟙_ (WellBehavedLensCat C)) := rfl
@[simp] lemma vwbToWbFunctor_η :
    Functor.OplaxMonoidal.η (vwbToWbFunctor C) = 𝟙 (𝟙_ (WellBehavedLensCat C)) := rfl
@[simp] lemma vwbToWbFunctor_μ (X Y : VeryWellBehavedLensCat C) :
    Functor.LaxMonoidal.μ (vwbToWbFunctor C) X Y =
      𝟙 (⟨X.obj ⊗ Y.obj⟩ : WellBehavedLensCat C) := rfl
@[simp] lemma vwbToWbFunctor_δ (X Y : VeryWellBehavedLensCat C) :
    Functor.OplaxMonoidal.δ (vwbToWbFunctor C) X Y =
      𝟙 (⟨X.obj ⊗ Y.obj⟩ : WellBehavedLensCat C) := rfl
/-- `vwbToWbFunctor C` is braided (hence symmetric) monoidal. -/
instance instBraidedVwbToWbFunctor : (vwbToWbFunctor C).Braided :=
  inferInstanceAs
    (WideSubcategory.inclusionOfLe
      (CartesianLensCat.veryWellBehavedProp_le_wellBehavedProp C)).Braided

/-- `vwbToPgppFunctor C` is strict monoidal. -/
instance instMonoidalVwbToPgppFunctor : (vwbToPgppFunctor C).Monoidal :=
  inferInstanceAs
    (WideSubcategory.inclusionOfLe
      (CartesianLensCat.veryWellBehavedProp_le_putGetPutPutProp C)).Monoidal
@[simp] lemma vwbToPgppFunctor_ε :
    Functor.LaxMonoidal.ε (vwbToPgppFunctor C) = 𝟙 (𝟙_ (PutGetPutPutLensCat C)) := rfl
@[simp] lemma vwbToPgppFunctor_η :
    Functor.OplaxMonoidal.η (vwbToPgppFunctor C) = 𝟙 (𝟙_ (PutGetPutPutLensCat C)) := rfl
@[simp] lemma vwbToPgppFunctor_μ (X Y : VeryWellBehavedLensCat C) :
    Functor.LaxMonoidal.μ (vwbToPgppFunctor C) X Y =
      𝟙 (⟨X.obj ⊗ Y.obj⟩ : PutGetPutPutLensCat C) := rfl
@[simp] lemma vwbToPgppFunctor_δ (X Y : VeryWellBehavedLensCat C) :
    Functor.OplaxMonoidal.δ (vwbToPgppFunctor C) X Y =
      𝟙 (⟨X.obj ⊗ Y.obj⟩ : PutGetPutPutLensCat C) := rfl
/-- `vwbToPgppFunctor C` is braided (hence symmetric) monoidal. -/
instance instBraidedVwbToPgppFunctor : (vwbToPgppFunctor C).Braided :=
  inferInstanceAs
    (WideSubcategory.inclusionOfLe
      (CartesianLensCat.veryWellBehavedProp_le_putGetPutPutProp C)).Braided

/-- `vwbToLensFunctor C` is strict monoidal. -/
instance instMonoidalVwbToLensFunctor : (vwbToLensFunctor C).Monoidal :=
  inferInstanceAs (wideSubcategoryInclusion (CartesianLensCat.veryWellBehavedProp C)).Monoidal
@[simp] lemma vwbToLensFunctor_ε :
    Functor.LaxMonoidal.ε (vwbToLensFunctor C) = 𝟙 (𝟙_ (CartesianLensCat C)) := rfl
@[simp] lemma vwbToLensFunctor_η :
    Functor.OplaxMonoidal.η (vwbToLensFunctor C) = 𝟙 (𝟙_ (CartesianLensCat C)) := rfl
@[simp] lemma vwbToLensFunctor_μ (X Y : VeryWellBehavedLensCat C) :
    Functor.LaxMonoidal.μ (vwbToLensFunctor C) X Y = 𝟙 (X.obj ⊗ Y.obj) := rfl
@[simp] lemma vwbToLensFunctor_δ (X Y : VeryWellBehavedLensCat C) :
    Functor.OplaxMonoidal.δ (vwbToLensFunctor C) X Y = 𝟙 (X.obj ⊗ Y.obj) := rfl
/-- `vwbToLensFunctor C` is braided (hence symmetric) monoidal. -/
instance instBraidedVwbToLensFunctor : (vwbToLensFunctor C).Braided :=
  inferInstanceAs (wideSubcategoryInclusion (CartesianLensCat.veryWellBehavedProp C)).Braided

end MonoidalInclusions

end InclusionDiamond

namespace VeryWellBehavedLensCat

section CoreEmbedding

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- Canonical core groupoid embedding `Core C ⥤ VeryWellBehavedLensCat C` lifting
`CartesianLensCat.coreFunctor C`, since every isomorphism lens `CartesianLens.ofIso e` is very
well-behaved. -/
@[expose]
def coreFunctor : Core C ⥤ VeryWellBehavedLensCat C :=
  WideSubcategory.lift (CartesianLensCat.veryWellBehavedProp C) (CartesianLensCat.coreFunctor C)
    (fun _ _ _ ↦ (CartesianLensCat.veryWellBehavedProp_iff C _).mpr
      (by rw [CartesianLensCat.coreFunctor_map]; exact CartesianLens.instIsVeryWellBehavedOfIso _))

lemma coreFunctor_def :
    coreFunctor C =
      WideSubcategory.lift (CartesianLensCat.veryWellBehavedProp C)
        (CartesianLensCat.coreFunctor C)
        (fun _ _ _ ↦ (CartesianLensCat.veryWellBehavedProp_iff C _).mpr
          (by
            rw [CartesianLensCat.coreFunctor_map]
            exact CartesianLens.instIsVeryWellBehavedOfIso _)) := rfl
@[simp, grind =] lemma coreFunctor_obj (X : Core C) :
    (coreFunctor C).obj X = ⟨CartesianLensCat.of X.of⟩ := rfl
@[simp, grind =] lemma coreFunctor_map_hom {X Y : Core C} (f : X ⟶ Y) :
    ((coreFunctor C).map f).hom = CartesianLens.ofIso f.iso := rfl

/-- `VeryWellBehavedLensCat.coreFunctor C` is bijective on objects. -/
theorem bijective_coreFunctor_obj : Function.Bijective (coreFunctor C).obj :=
  WideSubcategory.bijective_lift_obj _ _ _ (CartesianLensCat.bijective_coreFunctor_obj C)

/-- `VeryWellBehavedLensCat.coreFunctor C` is faithful. -/
instance instFaithfulCoreFunctor : (coreFunctor C).Faithful :=
  inferInstanceAs
    (WideSubcategory.lift (CartesianLensCat.veryWellBehavedProp C)
      (CartesianLensCat.coreFunctor C) _).Faithful

/-- `VeryWellBehavedLensCat.coreFunctor C` followed by `vwbToLensFunctor C` recovers
`CartesianLensCat.coreFunctor C`. -/
@[simp] theorem coreFunctor_comp_vwbToLensFunctor :
    coreFunctor C ⋙ vwbToLensFunctor C = CartesianLensCat.coreFunctor C := rfl

section Braided

open scoped Core

variable [BraidedCategory C]

/-- `VeryWellBehavedLensCat.coreFunctor C` is strict monoidal. -/
instance instMonoidalCoreFunctor : (coreFunctor C).Monoidal :=
  WideSubcategory.monoidalLift (CartesianLensCat.veryWellBehavedProp C)
    (CartesianLensCat.coreFunctor C) _
    (by
      rw [CartesianLensCat.coreFunctor_ε]
      exact _root_.CategoryTheory.MorphismProperty.id_mem _ _)
    (by
      rw [CartesianLensCat.coreFunctor_η]
      exact _root_.CategoryTheory.MorphismProperty.id_mem _ _)
    (fun _ _ ↦ by
      rw [CartesianLensCat.coreFunctor_μ]
      exact _root_.CategoryTheory.MorphismProperty.id_mem _ _)
    (fun _ _ ↦ by
      rw [CartesianLensCat.coreFunctor_δ]
      exact _root_.CategoryTheory.MorphismProperty.id_mem _ _)

@[simp] lemma coreFunctor_ε :
    Functor.LaxMonoidal.ε (coreFunctor C) = 𝟙 (𝟙_ (VeryWellBehavedLensCat C)) := rfl
@[simp] lemma coreFunctor_η :
    Functor.OplaxMonoidal.η (coreFunctor C) = 𝟙 (𝟙_ (VeryWellBehavedLensCat C)) := rfl
@[simp] lemma coreFunctor_μ (X Y : Core C) :
    Functor.LaxMonoidal.μ (coreFunctor C) X Y =
      𝟙 (⟨CartesianLensCat.of (X.of ⊗ Y.of)⟩ : VeryWellBehavedLensCat C) := rfl
@[simp] lemma coreFunctor_δ (X Y : Core C) :
    Functor.OplaxMonoidal.δ (coreFunctor C) X Y =
      𝟙 (⟨CartesianLensCat.of (X.of ⊗ Y.of)⟩ : VeryWellBehavedLensCat C) := rfl

/-- `VeryWellBehavedLensCat.coreFunctor C` is braided (hence symmetric) monoidal. -/
instance instBraidedCoreFunctor : (coreFunctor C).Braided :=
  WideSubcategory.braidedLift (CartesianLensCat.veryWellBehavedProp C)
    (CartesianLensCat.coreFunctor C) _
    (by
      rw [CartesianLensCat.coreFunctor_ε]
      exact _root_.CategoryTheory.MorphismProperty.id_mem _ _)
    (by
      rw [CartesianLensCat.coreFunctor_η]
      exact _root_.CategoryTheory.MorphismProperty.id_mem _ _)
    (fun _ _ ↦ by
      rw [CartesianLensCat.coreFunctor_μ]
      exact _root_.CategoryTheory.MorphismProperty.id_mem _ _)
    (fun _ _ ↦ by
      rw [CartesianLensCat.coreFunctor_δ]
      exact _root_.CategoryTheory.MorphismProperty.id_mem _ _)

end Braided

end CoreEmbedding

end VeryWellBehavedLensCat

/-! ### 5. Strictness and Mutual Incomparability in `Type` -/

namespace CartesianLensCat

/-- In `Type`, `wellBehavedProp Type` is not contained in `putGetPutPutProp Type` (witnessed by
`CartesianLens.changeCounterLens`). -/
theorem not_wellBehavedProp_le_putGetPutPutProp_type :
    ¬ (wellBehavedProp Type ≤ putGetPutPutProp Type) := fun h ↦
  CartesianLens.not_isPutPut_changeCounterLens
    ((putGetPutPutProp_iff Type CartesianLens.changeCounterLens).mp
      (h (X := .of Bool) (Y := .of (ℕ × Bool)) CartesianLens.changeCounterLens
        ((wellBehavedProp_iff Type CartesianLens.changeCounterLens).mpr inferInstance))).toIsPutPut

/-- In `Type`, `putGetPutPutProp Type` is not contained in `wellBehavedProp Type` (witnessed by
`CartesianLens.resetCounterLens`). -/
theorem not_putGetPutPutProp_le_wellBehavedProp_type :
    ¬ (putGetPutPutProp Type ≤ wellBehavedProp Type) := fun h ↦
  CartesianLens.not_isGetPut_resetCounterLens
    ((wellBehavedProp_iff Type CartesianLens.resetCounterLens).mp
      (h (X := .of Bool) (Y := .of (ℕ × Bool)) CartesianLens.resetCounterLens
        ((putGetPutPutProp_iff Type CartesianLens.resetCounterLens).mpr inferInstance))).toIsGetPut

/-- Strict inequality `veryWellBehavedProp Type < wellBehavedProp Type`. -/
theorem veryWellBehavedProp_lt_wellBehavedProp_type :
    veryWellBehavedProp Type < wellBehavedProp Type :=
  lt_of_le_not_ge (veryWellBehavedProp_le_wellBehavedProp Type) fun h ↦
    not_wellBehavedProp_le_putGetPutPutProp_type
      (h.trans (veryWellBehavedProp_le_putGetPutPutProp Type))

/-- Strict inequality `veryWellBehavedProp Type < putGetPutPutProp Type`. -/
theorem veryWellBehavedProp_lt_putGetPutPutProp_type :
    veryWellBehavedProp Type < putGetPutPutProp Type :=
  lt_of_le_not_ge (veryWellBehavedProp_le_putGetPutPutProp Type) fun h ↦
    not_putGetPutPutProp_le_wellBehavedProp_type
      (h.trans (veryWellBehavedProp_le_wellBehavedProp Type))

/-- Strict inequality `wellBehavedProp Type < putGetProp Type` (witnessed by
`CartesianLens.counterBumpLens`). -/
theorem wellBehavedProp_lt_putGetProp_type :
    wellBehavedProp Type < putGetProp Type :=
  lt_of_le_not_ge (wellBehavedProp_le_putGetProp Type) fun h ↦
    CartesianLens.not_isGetPut_counterBumpLens
      ((wellBehavedProp_iff Type CartesianLens.counterBumpLens).mp
        (h (X := .of Bool) (Y := .of (ℕ × Bool)) CartesianLens.counterBumpLens
          ((putGetProp_iff Type CartesianLens.counterBumpLens).mpr inferInstance))).toIsGetPut

/-- Strict inequality `putGetPutPutProp Type < putGetProp Type` (witnessed by
`CartesianLens.counterBumpLens`). -/
theorem putGetPutPutProp_lt_putGetProp_type :
    putGetPutPutProp Type < putGetProp Type :=
  lt_of_le_not_ge (putGetPutPutProp_le_putGetProp Type) fun h ↦
    CartesianLens.not_isPutPut_counterBumpLens
      ((putGetPutPutProp_iff Type CartesianLens.counterBumpLens).mp
        (h (X := .of Bool) (Y := .of (ℕ × Bool)) CartesianLens.counterBumpLens
          ((putGetProp_iff Type CartesianLens.counterBumpLens).mpr inferInstance))).toIsPutPut

/-- Strict inequality `putGetProp Type < ⊤` (witnessed by `CartesianLens.constGetIdPutLens`). -/
theorem putGetProp_lt_top_type : putGetProp Type < ⊤ :=
  lt_of_le_of_ne le_top fun h ↦ CartesianLens.not_isPutGet_constGetIdPutLens <|
    (putGetProp_iff Type CartesianLens.constGetIdPutLens).mp
      (_root_.CategoryTheory.MorphismProperty.of_eq_top h
        (X := .of Bool) (Y := .of Bool) CartesianLens.constGetIdPutLens)

end CartesianLensCat

/-- The inclusion `vwbToWbFunctor Type` is not full. -/
theorem not_full_vwbToWbFunctor_type : ¬ (vwbToWbFunctor Type).Full := by
  rw [vwbToWbFunctor_def, WideSubcategory.full_inclusionOfLe_iff]
  exact CartesianLensCat.veryWellBehavedProp_lt_wellBehavedProp_type.ne

/-- The inclusion `vwbToPgppFunctor Type` is not full. -/
theorem not_full_vwbToPgppFunctor_type : ¬ (vwbToPgppFunctor Type).Full := by
  rw [vwbToPgppFunctor_def, WideSubcategory.full_inclusionOfLe_iff]
  exact CartesianLensCat.veryWellBehavedProp_lt_putGetPutPutProp_type.ne

/-- The inclusion `wbToPgFunctor Type` is not full. -/
theorem not_full_wbToPgFunctor_type : ¬ (wbToPgFunctor Type).Full := by
  rw [wbToPgFunctor_def, WideSubcategory.full_inclusionOfLe_iff]
  exact CartesianLensCat.wellBehavedProp_lt_putGetProp_type.ne

/-- The inclusion `pgppToPgFunctor Type` is not full. -/
theorem not_full_pgppToPgFunctor_type : ¬ (pgppToPgFunctor Type).Full := by
  rw [pgppToPgFunctor_def, WideSubcategory.full_inclusionOfLe_iff]
  exact CartesianLensCat.putGetPutPutProp_lt_putGetProp_type.ne

/-- The inclusion `pgToLensFunctor Type` is not full. -/
theorem not_full_pgToLensFunctor_type : ¬ (pgToLensFunctor Type).Full := by
  rw [pgToLensFunctor_def, full_wideSubcategoryInclusion_iff]
  exact CartesianLensCat.putGetProp_lt_top_type.ne

end PaperLib.CategoryTheory
