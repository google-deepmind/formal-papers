module

public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.FintypeCat

import PaperLib.CategoryTheory.Logic.FunctorTopos
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Equivalence Invariance of Elementary Topoi and Arrow Topoi

This module establishes the invariance of subobject classifiers and Lawvere–Tierney elementary
topoi under equivalence of categories, identifies the arrow category `Arrow C` with the finite
diagram category `Fin 2 ⥤ C`, and deduces that `Arrow C` is an elementary topos whenever `C` is
an elementary topos (in particular for `Arrow FintypeCat.{u}` and `Arrow (Type u)`), together
with a thin-poset non-topos witness `Arrow (Fin 2)`. All results hold under standard Lean axioms.

## Main declarations

- `CategoryTheory.Subobject.Classifier.pullbackOfEquivalence`,
  `CategoryTheory.Subobject.Classifier.pullbackOfEquivalence_def`,
  `CategoryTheory.Subobject.Classifier.pullbackOfEquivalence_Ω₀`,
  `CategoryTheory.Subobject.Classifier.pullbackOfEquivalence_Ω`,
  `CategoryTheory.Subobject.Classifier.pullbackOfEquivalence_truth`,
  `CategoryTheory.Subobject.Classifier.pullbackOfEquivalence_χ₀`,
  `CategoryTheory.Subobject.Classifier.pullbackOfEquivalence_χ`: pullback of a subobject classifier
  along a categorical equivalence `e : C ≌ D`.
- `CategoryTheory.HasSubobjectClassifier.ofEquivalence`,
  `CategoryTheory.HasSubobjectClassifier.iff_ofEquivalence`: invariance of `HasSubobjectClassifier`
  under equivalence of categories.
- `CategoryTheory.IsElementaryTopos.ofEquivalence`,
  `CategoryTheory.IsElementaryTopos.iff_ofEquivalence`: invariance of `IsElementaryTopos` under
  equivalence of categories.
- `CategoryTheory.Arrow.equivalenceFin2Functor` and its simp API: explicit categorical equivalence
  `Arrow C ≌ (Fin 2 ⥤ C)`.
- `CategoryTheory.Arrow.isElementaryTopos_of_isElementaryTopos`,
  `CategoryTheory.Arrow.instIsElementaryTopos`,
  `CategoryTheory.Arrow.isElementaryTopos_fintypeCat`,
  `CategoryTheory.Arrow.isElementaryTopos_type`: elementary topos structure on arrow categories
  `Arrow C`, `Arrow FintypeCat.{u}`, and `Arrow (Type u)`.
- `CategoryTheory.Arrow.not_hasSubobjectClassifier_fin2`,
  `CategoryTheory.Arrow.not_isElementaryTopos_fin2`: thin-poset separation witnesses showing that
  `Arrow (Fin 2)` admits no subobject classifier and is not an elementary topos.

## References

* David I. Spivak, David Jaz Myers, *Dirichlet Polynomials form a Topos*, arXiv:2003.04827
  (2020) (source licensed under CC BY 4.0).
-/

public section

universe v₁ v₂ v u₁ u₂ u

namespace CategoryTheory

open Category Limits

/-! ### 1. Equivalence Invariance of Subobject Classifiers -/

namespace Subobject.Classifier

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Pull back a subobject classifier `𝒞 : Subobject.Classifier D` along an equivalence
`e : C ≌ D`, dual to `Subobject.Classifier.ofEquivalence`. -/
@[expose]
def pullbackOfEquivalence (e : C ≌ D) (𝒞 : Classifier D) : Classifier C :=
  𝒞.ofEquivalence e.symm

/-- Definitional characterization of `pullbackOfEquivalence e 𝒞` as `𝒞.ofEquivalence e.symm`. -/
theorem pullbackOfEquivalence_def (e : C ≌ D) (𝒞 : Classifier D) :
    pullbackOfEquivalence e 𝒞 = 𝒞.ofEquivalence e.symm :=
  rfl

/-- The terminal truth domain `(pullbackOfEquivalence e 𝒞).Ω₀` is `e.inverse.obj 𝒞.Ω₀`. -/
@[simp, grind =]
theorem pullbackOfEquivalence_Ω₀ (e : C ≌ D) (𝒞 : Classifier D) :
    (pullbackOfEquivalence e 𝒞).Ω₀ = e.inverse.obj 𝒞.Ω₀ :=
  rfl

/-- The truth-value object `(pullbackOfEquivalence e 𝒞).Ω` is `e.inverse.obj 𝒞.Ω`. -/
@[simp, grind =]
theorem pullbackOfEquivalence_Ω (e : C ≌ D) (𝒞 : Classifier D) :
    (pullbackOfEquivalence e 𝒞).Ω = e.inverse.obj 𝒞.Ω :=
  rfl

/-- The truth arrow `(pullbackOfEquivalence e 𝒞).truth` is `e.inverse.map 𝒞.truth`. -/
@[simp, grind =]
theorem pullbackOfEquivalence_truth (e : C ≌ D) (𝒞 : Classifier D) :
    (pullbackOfEquivalence e 𝒞).truth = e.inverse.map 𝒞.truth :=
  rfl

/-- The terminal morphism `(pullbackOfEquivalence e 𝒞).χ₀ X` is
`e.unit.app X ≫ e.inverse.map (𝒞.χ₀ (e.functor.obj X))`. -/
@[simp, grind =]
theorem pullbackOfEquivalence_χ₀ (e : C ≌ D) (𝒞 : Classifier D) (X : C) :
    (pullbackOfEquivalence e 𝒞).χ₀ X =
      e.unit.app X ≫ e.inverse.map (𝒞.χ₀ (e.functor.obj X)) :=
  rfl

/-- The characteristic morphism `(pullbackOfEquivalence e 𝒞).χ m` is
`e.unit.app X ≫ e.inverse.map (𝒞.χ (e.functor.map m))`. -/
@[simp, grind =]
theorem pullbackOfEquivalence_χ (e : C ≌ D) (𝒞 : Classifier D)
    {U X : C} (m : U ⟶ X) [Mono m] :
    (pullbackOfEquivalence e 𝒞).χ m =
      e.unit.app X ≫ e.inverse.map (𝒞.χ (e.functor.map m)) :=
  rfl

end Equivalence

end Subobject.Classifier

section HasSubobjectClassifierEquivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Existence of a subobject classifier transfers backward across a categorical equivalence
`e : C ≌ D`. -/
theorem HasSubobjectClassifier.ofEquivalence (e : C ≌ D) [HasSubobjectClassifier D] :
    HasSubobjectClassifier C :=
  ⟨⟨Subobject.Classifier.pullbackOfEquivalence e
    (Classical.choice HasSubobjectClassifier.exists_classifier)⟩⟩

/-- Existence of a subobject classifier is invariant under equivalence of categories. -/
theorem HasSubobjectClassifier.iff_ofEquivalence (e : C ≌ D) :
    HasSubobjectClassifier C ↔ HasSubobjectClassifier D :=
  ⟨fun _ ↦ HasSubobjectClassifier.ofEquivalence e.symm,
    fun _ ↦ HasSubobjectClassifier.ofEquivalence e⟩

end HasSubobjectClassifierEquivalence

/-! ### 2. Equivalence Invariance of Elementary Topoi -/

section IsElementaryToposEquivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private noncomputable def prodFunctorConjugateIso [HasFiniteLimits C] [HasFiniteLimits D]
    (e : C ≌ D) (X : C) :
    e.functor ⋙ Limits.prod.functor.obj (e.functor.obj X) ⋙ e.inverse ≅
      Limits.prod.functor.obj X :=
  NatIso.ofComponents
    (fun Y ↦ e.inverse.mapIso (PreservesLimitPair.iso e.functor X Y).symm ≪≫
      (e.unitIso.app (Limits.prod X Y)).symm)
    (fun {Y₁ Y₂} f ↦ by
      dsimp
      rw [Category.assoc, ← e.unitInv_naturality, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [← e.inverse.map_comp, ← e.inverse.map_comp]
      congr 1
      rw [← Iso.cancel_iso_hom_left (PreservesLimitPair.iso e.functor X Y₁),
        Iso.hom_inv_id_assoc, ← Category.assoc,
        (PreservesLimitPair.iso e.functor X Y₂).comp_inv_eq]
      apply Limits.prod.hom_ext
      · simp only [Category.assoc, PreservesLimitPair.iso_hom, prodComparison_fst,
          Limits.prod.map_fst, Category.comp_id]
        rw [← e.functor.map_comp, Limits.prod.map_fst, Category.comp_id]
      · simp only [PreservesLimitPair.iso_hom]
        rw [Category.assoc, Limits.prod.map_snd, ← Category.assoc, prodComparison_snd,
          Category.assoc, prodComparison_snd, ← e.functor.map_comp, ← e.functor.map_comp,
          Limits.prod.map_snd])

/-- Being an elementary topos transfers backward across a categorical equivalence `e : C ≌ D`. -/
theorem IsElementaryTopos.ofEquivalence (e : C ≌ D) [IsElementaryTopos D] :
    IsElementaryTopos C := by
  have instFin : HasFiniteLimits C :=
    ⟨fun J _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  have instSub : HasSubobjectClassifier C := HasSubobjectClassifier.ofEquivalence e
  refine
    { toHasFiniteLimits := instFin
      toHasSubobjectClassifier := instSub
      isLeftAdjoint_prod := fun X ↦ ?_ }
  have _ : (Limits.prod.functor.obj (e.functor.obj X)).IsLeftAdjoint :=
    IsElementaryTopos.isLeftAdjoint_prod (e.functor.obj X)
  let R := (Limits.prod.functor.obj (e.functor.obj X)).rightAdjoint
  let adjD : Limits.prod.functor.obj (e.functor.obj X) ⊣ R :=
    Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj (e.functor.obj X))
  have _ : (e.functor ⋙ Limits.prod.functor.obj (e.functor.obj X) ⋙ e.inverse).IsLeftAdjoint :=
    ((e.toAdjunction.comp adjD).comp e.symm.toAdjunction).isLeftAdjoint
  exact Functor.isLeftAdjoint_of_iso (prodFunctorConjugateIso e X)

/-- Being an elementary topos is invariant under equivalence of categories. -/
theorem IsElementaryTopos.iff_ofEquivalence (e : C ≌ D) :
    IsElementaryTopos C ↔ IsElementaryTopos D :=
  ⟨fun _ ↦ IsElementaryTopos.ofEquivalence e.symm,
    fun _ ↦ IsElementaryTopos.ofEquivalence e⟩

end IsElementaryToposEquivalence

/-! ### 3. Arrow Categories as Finite-Diagram Functor Categories -/

namespace Arrow

section Fin2Equivalence

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- Explicit equivalence `Arrow C ≌ (Fin 2 ⥤ C)` identifying morphisms in `C` with diagrams
indexed by the two-element chain `Fin 2`. -/
@[expose]
def equivalenceFin2Functor : Arrow C ≌ (Fin 2 ⥤ C) where
  functor :=
    { obj f :=
        { obj
            | 0 => f.left
            | 1 => f.right
          map {i j} h :=
            match i, j with
            | 0, 0 => 𝟙 f.left
            | 0, 1 => f.hom
            | 1, 0 => False.elim (absurd (leOfHom h) (by decide))
            | 1, 1 => 𝟙 f.right
          map_id i := by fin_cases i <;> rfl
          map_comp {i j k} u v := by
            fin_cases i <;> fin_cases j <;> fin_cases k
            · simp
            · simp
            · exact absurd (leOfHom v) (by decide)
            · simp
            · exact absurd (leOfHom u) (by decide)
            · exact absurd (leOfHom u) (by decide)
            · exact absurd (leOfHom v) (by decide)
            · simp }
      map {f g} φ :=
        { app
            | 0 => φ.left
            | 1 => φ.right
          naturality {i j} h := by
            fin_cases i <;> fin_cases j
            · simp
            · exact φ.w.symm
            · exact absurd (leOfHom h) (by decide)
            · simp }
      map_id _ := NatTrans.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_comp _ _ := NatTrans.ext (funext fun i ↦ by fin_cases i <;> rfl) }
  inverse :=
    { obj F := Arrow.mk (F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
      map {F G} α := Arrow.homMk (α.app 0) (α.app 1)
        (α.naturality (homOfLE (by decide : (0 : Fin 2) ≤ 1))).symm }
  unitIso := NatIso.ofComponents
    (fun f ↦ Arrow.isoMk (Iso.refl f.left) (Iso.refl f.right) (by simp))
    (fun {f g} φ ↦ by ext <;> simp)
  counitIso := NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun i ↦ match i with
        | 0 => Iso.refl (F.obj 0)
        | 1 => Iso.refl (F.obj 1))
      (fun {i j} h ↦ by
        fin_cases i <;> fin_cases j
        · have heq : h = 𝟙 (0 : Fin 2) := Subsingleton.elim _ _
          subst heq
          simp
        · have heq : h = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
          subst heq
          simp
        · exact absurd (leOfHom h) (by decide)
        · have heq : h = 𝟙 (1 : Fin 2) := Subsingleton.elim _ _
          subst heq
          simp))
    (fun {F G} α ↦ NatTrans.ext (funext fun i ↦ by fin_cases i <;> simp))
  functor_unitIso_comp f := NatTrans.ext (funext fun i ↦ by fin_cases i <;> simp)

/-- Value of `(equivalenceFin2Functor C).functor.obj f` at `0 : Fin 2` is `f.left`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_functor_obj_zero (f : Arrow C) :
    ((equivalenceFin2Functor C).functor.obj f).obj 0 = f.left :=
  rfl

/-- Value of `(equivalenceFin2Functor C).functor.obj f` at `1 : Fin 2` is `f.right`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_functor_obj_one (f : Arrow C) :
    ((equivalenceFin2Functor C).functor.obj f).obj 1 = f.right :=
  rfl

/-- Action of `(equivalenceFin2Functor C).functor.obj f` on the unique non-identity morphism
`0 ≤ 1` is `f.hom`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_functor_obj_map (f : Arrow C) :
    ((equivalenceFin2Functor C).functor.obj f).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = f.hom :=
  rfl

/-- Component at `0 : Fin 2` of `(equivalenceFin2Functor C).functor.map φ` is `φ.left`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_functor_map_app_zero {f g : Arrow C} (φ : f ⟶ g) :
    ((equivalenceFin2Functor C).functor.map φ).app 0 = φ.left :=
  rfl

/-- Component at `1 : Fin 2` of `(equivalenceFin2Functor C).functor.map φ` is `φ.right`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_functor_map_app_one {f g : Arrow C} (φ : f ⟶ g) :
    ((equivalenceFin2Functor C).functor.map φ).app 1 = φ.right :=
  rfl

/-- Action of `(equivalenceFin2Functor C).inverse` on `F : Fin 2 ⥤ C` is
`Arrow.mk (F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_inverse_obj (F : Fin 2 ⥤ C) :
    (equivalenceFin2Functor C).inverse.obj F =
      Arrow.mk (F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) :=
  rfl

/-- Left component of `(equivalenceFin2Functor C).inverse.map α` is `α.app 0`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_inverse_map_left {F G : Fin 2 ⥤ C} (α : F ⟶ G) :
    ((equivalenceFin2Functor C).inverse.map α).left = α.app 0 :=
  rfl

/-- Right component of `(equivalenceFin2Functor C).inverse.map α` is `α.app 1`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_inverse_map_right {F G : Fin 2 ⥤ C} (α : F ⟶ G) :
    ((equivalenceFin2Functor C).inverse.map α).right = α.app 1 :=
  rfl

/-- Left component of `(equivalenceFin2Functor C).unitIso.hom.app f` is `𝟙 f.left`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_unitIso_app_hom_left (f : Arrow C) :
    ((equivalenceFin2Functor C).unitIso.hom.app f).left = 𝟙 f.left :=
  rfl

/-- Right component of `(equivalenceFin2Functor C).unitIso.hom.app f` is `𝟙 f.right`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_unitIso_app_hom_right (f : Arrow C) :
    ((equivalenceFin2Functor C).unitIso.hom.app f).right = 𝟙 f.right :=
  rfl

/-- Left component of `(equivalenceFin2Functor C).unitIso.inv.app f` is `𝟙 f.left`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_unitIso_app_inv_left (f : Arrow C) :
    ((equivalenceFin2Functor C).unitIso.inv.app f).left = 𝟙 f.left :=
  rfl

/-- Right component of `(equivalenceFin2Functor C).unitIso.inv.app f` is `𝟙 f.right`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_unitIso_app_inv_right (f : Arrow C) :
    ((equivalenceFin2Functor C).unitIso.inv.app f).right = 𝟙 f.right :=
  rfl

/-- Component at `0 : Fin 2` of `(equivalenceFin2Functor C).counitIso.hom.app F` is
`𝟙 (F.obj 0)`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_counitIso_app_hom_app_zero (F : Fin 2 ⥤ C) :
    ((equivalenceFin2Functor C).counitIso.hom.app F).app 0 = 𝟙 (F.obj 0) :=
  rfl

/-- Component at `1 : Fin 2` of `(equivalenceFin2Functor C).counitIso.hom.app F` is
`𝟙 (F.obj 1)`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_counitIso_app_hom_app_one (F : Fin 2 ⥤ C) :
    ((equivalenceFin2Functor C).counitIso.hom.app F).app 1 = 𝟙 (F.obj 1) :=
  rfl

/-- Component at `0 : Fin 2` of `(equivalenceFin2Functor C).counitIso.inv.app F` is
`𝟙 (F.obj 0)`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_counitIso_app_inv_app_zero (F : Fin 2 ⥤ C) :
    ((equivalenceFin2Functor C).counitIso.inv.app F).app 0 = 𝟙 (F.obj 0) :=
  rfl

/-- Component at `1 : Fin 2` of `(equivalenceFin2Functor C).counitIso.inv.app F` is
`𝟙 (F.obj 1)`. -/
@[simp, grind =]
theorem equivalenceFin2Functor_counitIso_app_inv_app_one (F : Fin 2 ⥤ C) :
    ((equivalenceFin2Functor C).counitIso.inv.app F).app 1 = 𝟙 (F.obj 1) :=
  rfl

end Fin2Equivalence

/-! ### 4. Arrow Categories as Elementary Topoi and Separation Witnesses -/

section ArrowTopos

/-- For any elementary topos `C`, the arrow category `Arrow C` is an elementary topos. -/
theorem isElementaryTopos_of_isElementaryTopos (C : Type u) [Category.{v} C]
    [IsElementaryTopos C] : IsElementaryTopos (Arrow C) := by
  have _ : IsElementaryTopos (Fin 2 ⥤ C) := Functor.isElementaryTopos_of_finCategory
  exact IsElementaryTopos.ofEquivalence (equivalenceFin2Functor C)

/-- Elementary topos instance for `Arrow C` when `C` is an elementary topos. -/
instance instIsElementaryTopos (C : Type u) [Category.{v} C] [IsElementaryTopos C] :
    IsElementaryTopos (Arrow C) :=
  isElementaryTopos_of_isElementaryTopos C

/-- The arrow category `Arrow FintypeCat.{u}` of finite sets is an elementary topos. -/
theorem isElementaryTopos_fintypeCat : IsElementaryTopos (Arrow FintypeCat.{u}) :=
  isElementaryTopos_of_isElementaryTopos FintypeCat.{u}

/-- The arrow category `Arrow (Type u)` of sets is an elementary topos. -/
theorem isElementaryTopos_type : IsElementaryTopos (Arrow (Type u)) :=
  isElementaryTopos_of_isElementaryTopos (Type u)

/-- **Thin-Poset Arrow Obstruction**: the arrow category `Arrow (Fin 2)` (a three-element chain)
admits no subobject classifier. -/
theorem not_hasSubobjectClassifier_fin2 : ¬ HasSubobjectClassifier (Arrow (Fin 2)) := by
  intro h
  obtain ⟨⟨𝒞⟩⟩ := h
  have hthin : ∀ a b : Arrow (Fin 2), Subsingleton (a ⟶ b) := fun a b ↦
    ⟨fun φ ψ ↦ Arrow.hom_ext φ ψ (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  let f₀ : Arrow (Fin 2) := Arrow.mk (𝟙 (0 : Fin 2))
  let f₁ : Arrow (Fin 2) := Arrow.mk (𝟙 (1 : Fin 2))
  let m : f₀ ⟶ f₁ :=
    Arrow.homMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have _ : Mono m := ⟨fun _ _ _ ↦ (hthin _ _).elim _ _⟩
  have hsq : 𝟙 f₁ ≫ 𝒞.χ m = 𝒞.χ₀ f₁ ≫ 𝒞.truth := (hthin f₁ 𝒞.Ω).elim _ _
  let g : f₁ ⟶ f₀ := (𝒞.isPullback m).lift (𝟙 f₁) (𝒞.χ₀ f₁) hsq
  exact absurd (leOfHom g.left) (by decide)

/-- The arrow category `Arrow (Fin 2)` is not an elementary topos. -/
theorem not_isElementaryTopos_fin2 : ¬ IsElementaryTopos (Arrow (Fin 2)) := fun h ↦
  not_hasSubobjectClassifier_fin2 h.toHasSubobjectClassifier

end ArrowTopos

end Arrow

end CategoryTheory
