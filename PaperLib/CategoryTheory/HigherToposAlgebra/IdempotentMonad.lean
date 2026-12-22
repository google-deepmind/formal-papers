module

public import PaperLib.CategoryTheory.Monad.Idempotent.Basic
public import PaperLib.CategoryTheory.Monad.Idempotent.ClosureOperator
public import PaperLib.CategoryTheory.Monad.Idempotent.Comonad
public import Mathlib.CategoryTheory.Limits.VanKampen
public import Mathlib.CategoryTheory.Monad.Types

import Mathlib.CategoryTheory.Monad.Limits

/-!
# Left-Exact Modal Reflective Localizations and Universal Colimit Permanence

Building on `PaperLib.CategoryTheory.Monad.Idempotent` (`CategoryTheory.Monad.IsIdempotent`,
`CategoryTheory.Monad.isLocalObj`, `CategoryTheory.Monad.LocalSubcategory`,
`CategoryTheory.Monad.isIdempotent_tfae`, `CategoryTheory.Monad.algebraEquivLocalSubcategory`,
`CategoryTheory.Monad.localReflector`, `CategoryTheory.Monad.localReflectorAdjunction`), this module
develops the higher-topos layer of idempotent monads at full universe-polymorphic generality:
limits and colimits in `T.LocalSubcategory` and `T.Algebra`, left-exactness equivalence between
`(T : C ⥤ C)` and `T.localReflector`, permanence of `IsUniversalColimit` across left-exact modal
localizations, and nontrivial separation witnesses (`sndTerminalMonad`, `pointedOptionMonad`).

## Main declarations

- `CategoryTheory.Monad.instHasLimitsOfShapeLocalSubcategory`,
  `CategoryTheory.Monad.instHasFiniteLimitsLocalSubcategory`,
  `CategoryTheory.Monad.instHasPullbacksLocalSubcategory`,
  `CategoryTheory.Monad.instHasColimitsOfShapeLocalSubcategory`,
  `CategoryTheory.Monad.instHasLimitsOfShapeAlgebra`,
  `CategoryTheory.Monad.instHasPullbacksAlgebra`,
  `CategoryTheory.Monad.instHasColimitsOfShapeAlgebra`:
  inheritance of limits and colimits in `T.LocalSubcategory` and `T.Algebra`.
- `CategoryTheory.Monad.preservesLimitsOfShape_iff_localReflector`,
  `CategoryTheory.Monad.preservesPullbacks_iff_localReflector`,
  `CategoryTheory.Monad.preservesFiniteLimits_iff_localReflector`,
  `CategoryTheory.Monad.isUniversalColimit_localSubcategory`,
  `CategoryTheory.Monad.isUniversalColimit_algebra`:
  left-exactness equivalence and permanence of universal colimits in `T.LocalSubcategory` and
  `T.Algebra`.
- `CategoryTheory.Monad.sndTerminalMonad`, `CategoryTheory.Monad.pointedOptionMonad`,
  `CategoryTheory.Monad.exists_nontrivial_isIdempotent_monad`,
  `CategoryTheory.Monad.exists_nontrivial_not_isIdempotent_monad`:
  left-exact modal localization and non-idempotent separation witnesses.

## References

* Owen Lynch, Markus Lohmayer, *Directories: A Convenient and Well-Behaved Formalism for
  Hierarchical Organization in Categorical Systems Theory*, arXiv:2504.19389 (2025) (source
  licensed under CC BY 4.0).
-/

public section

universe w' w v u

namespace CategoryTheory

open Category Limits

namespace Monad

section LeftExactModalities

variable {C : Type u} [Category.{v} C]

/-- When `C` has limits of shape `J` and `T` is an idempotent monad, the `T`-local subcategory
`T.LocalSubcategory` inherits limits of shape `J`. -/
noncomputable instance instHasLimitsOfShapeLocalSubcategory (T : Monad C) [T.IsIdempotent]
    (J : Type w) [Category.{w'} J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J T.LocalSubcategory :=
  hasLimitsOfShape_of_reflective T.isLocalObj.ι

/-- When `C` has finite limits and `T` is an idempotent monad, `T.LocalSubcategory` has finite
limits. -/
noncomputable instance instHasFiniteLimitsLocalSubcategory (T : Monad C) [T.IsIdempotent]
    [HasFiniteLimits C] : HasFiniteLimits T.LocalSubcategory :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- When `C` has pullbacks and `T` is an idempotent monad, `T.LocalSubcategory` has pullbacks. -/
noncomputable instance instHasPullbacksLocalSubcategory (T : Monad C) [T.IsIdempotent]
    [HasPullbacks C] : HasPullbacks T.LocalSubcategory :=
  inferInstance

/-- When `C` has colimits of shape `J` and `T` is an idempotent monad, `T.LocalSubcategory` has
colimits of shape `J`. -/
noncomputable instance instHasColimitsOfShapeLocalSubcategory (T : Monad C) [T.IsIdempotent]
    (J : Type w) [Category.{w'} J] [HasColimitsOfShape J C] :
    HasColimitsOfShape J T.LocalSubcategory :=
  hasColimitsOfShape_of_reflective T.isLocalObj.ι

/-- When `C` has limits of shape `J`, the Eilenberg–Moore category `T.Algebra` has limits of
shape `J`. -/
noncomputable instance instHasLimitsOfShapeAlgebra (T : Monad C)
    (J : Type w) [Category.{w'} J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J T.Algebra :=
  ⟨fun F ↦ hasLimit_of_comp_forget_hasLimit F⟩

/-- When `C` has pullbacks, `T.Algebra` has pullbacks. -/
noncomputable instance instHasPullbacksAlgebra (T : Monad C) [HasPullbacks C] :
    HasPullbacks T.Algebra :=
  inferInstance

/-- When `C` has colimits of shape `J` and `T` is an idempotent monad, `T.Algebra` has colimits of
shape `J`. -/
noncomputable instance instHasColimitsOfShapeAlgebra (T : Monad C) [T.IsIdempotent]
    (J : Type w) [Category.{w'} J] [HasColimitsOfShape J C] :
    HasColimitsOfShape J T.Algebra :=
  hasColimitsOfShape_of_reflective T.forget

/-- For an idempotent monad `T`, the underlying endofunctor `(T : C ⥤ C)` preserves limits of
shape `J` if and only if the modal reflector `T.localReflector : C ⥤ T.LocalSubcategory` preserves
limits of shape `J`. -/
theorem preservesLimitsOfShape_iff_localReflector (T : Monad C) [T.IsIdempotent]
    (J : Type w) [Category.{w'} J] :
    PreservesLimitsOfShape J (T : C ⥤ C) ↔ PreservesLimitsOfShape J T.localReflector := by
  have hcomp : T.localReflector ⋙ T.isLocalObj.ι = (T : C ⥤ C) := rfl
  constructor
  · intro hT
    rw [← hcomp] at hT
    exact preservesLimitsOfShape_of_reflects_of_preserves T.localReflector T.isLocalObj.ι
  · intro hL
    have : PreservesLimitsOfSize.{w', w} T.isLocalObj.ι :=
      T.localReflectorAdjunction.rightAdjoint_preservesLimits
    rw [← hcomp]
    infer_instance

/-- Pullback-preservation equivalence between an idempotent monad `T` and its modal reflector
`T.localReflector`. -/
theorem preservesPullbacks_iff_localReflector (T : Monad C) [T.IsIdempotent] :
    PreservesLimitsOfShape WalkingCospan (T : C ⥤ C) ↔
      PreservesLimitsOfShape WalkingCospan T.localReflector :=
  T.preservesLimitsOfShape_iff_localReflector WalkingCospan

/-- If `(T : C ⥤ C)` preserves finite limits for an idempotent monad `T`, then its modal reflector
`T.localReflector : C ⥤ T.LocalSubcategory` preserves finite limits. -/
theorem preservesFiniteLimits_localReflector_of_monad (T : Monad C) [T.IsIdempotent]
    [hT : PreservesFiniteLimits (T : C ⥤ C)] :
    PreservesFiniteLimits T.localReflector := by
  have hcomp : T.localReflector ⋙ T.isLocalObj.ι = (T : C ⥤ C) := rfl
  rw [← hcomp] at hT
  have : ReflectsLimitsOfSize.{0, 0} T.isLocalObj.ι := inferInstance
  exact preservesFiniteLimits_of_reflects_of_preserves T.localReflector T.isLocalObj.ι

/-- Automatic instance deriving `PreservesFiniteLimits T.localReflector` from
`PreservesFiniteLimits (T : C ⥤ C)` when `T` is idempotent. -/
instance instPreservesFiniteLimitsLocalReflector (T : Monad C) [T.IsIdempotent]
    [PreservesFiniteLimits (T : C ⥤ C)] :
    PreservesFiniteLimits T.localReflector :=
  T.preservesFiniteLimits_localReflector_of_monad

/-- If the modal reflector `T.localReflector` of an idempotent monad `T` preserves finite limits,
then `(T : C ⥤ C)` preserves finite limits. -/
theorem preservesFiniteLimits_monad_of_localReflector (T : Monad C) [T.IsIdempotent]
    [PreservesFiniteLimits T.localReflector] :
    PreservesFiniteLimits (T : C ⥤ C) := by
  have : PreservesLimitsOfSize.{0, 0} T.isLocalObj.ι :=
    T.localReflectorAdjunction.rightAdjoint_preservesLimits
  have hcomp : T.localReflector ⋙ T.isLocalObj.ι = (T : C ⥤ C) := rfl
  rw [← hcomp]
  infer_instance

/-- Left-exactness equivalence: for an idempotent monad `T`, `(T : C ⥤ C)` preserves finite limits
if and only if the modal reflector `T.localReflector : C ⥤ T.LocalSubcategory` preserves finite
limits. -/
theorem preservesFiniteLimits_iff_localReflector (T : Monad C) [T.IsIdempotent] :
    PreservesFiniteLimits (T : C ⥤ C) ↔ PreservesFiniteLimits T.localReflector :=
  ⟨fun _ ↦ T.preservesFiniteLimits_localReflector_of_monad,
   fun _ ↦ T.preservesFiniteLimits_monad_of_localReflector⟩

/-- `Nonempty`-wrapped left-exactness equivalence between `PreservesFiniteLimits (T : C ⥤ C)` and
`PreservesFiniteLimits T.localReflector` for an idempotent monad `T`. -/
theorem nonempty_preservesFiniteLimits_iff_localReflector (T : Monad C) [T.IsIdempotent] :
    Nonempty (PreservesFiniteLimits (T : C ⥤ C)) ↔
      Nonempty (PreservesFiniteLimits T.localReflector) := by
  simp only [nonempty_prop, preservesFiniteLimits_iff_localReflector]

/-- Permanence of universal colimits in the local subcategory: if `T` is an idempotent monad on a
category `C` with pullbacks and colimits of shape `J`, `(T : C ⥤ C)` preserves pullbacks, and
every colimit cocone of shape `J` in `C` is `IsUniversalColimit`, then every colimit cocone of
shape `J` in `T.LocalSubcategory` is `IsUniversalColimit`. -/
theorem isUniversalColimit_localSubcategory (T : Monad C) [T.IsIdempotent]
    [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan (T : C ⥤ C)]
    {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C]
    (hC : ∀ {F : J ⥤ C} (c : Cocone F), IsColimit c → IsUniversalColimit c)
    {F : J ⥤ T.LocalSubcategory} {d : Cocone F} (hd : IsColimit d) :
    IsUniversalColimit d := by
  have : PreservesLimitsOfShape WalkingCospan T.localReflector :=
    T.preservesPullbacks_iff_localReflector.mp inferInstance
  let c₀ : Cocone (F ⋙ T.isLocalObj.ι) := colimit.cocone (F ⋙ T.isLocalObj.ι)
  have hc₀ : IsUniversalColimit c₀ := hC c₀ (colimit.isColimit _)
  have hLc₀ : IsUniversalColimit (T.localReflector.mapCocone c₀) :=
    hc₀.map_reflective T.localReflectorAdjunction
  let β : (F ⋙ T.isLocalObj.ι) ⋙ T.localReflector ≅ F :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F (asIso T.localReflectorAdjunction.counit) ≪≫ F.rightUnitor
  have hd₀ : IsUniversalColimit
      ((Cocone.precompose β.inv).obj (T.localReflector.mapCocone c₀)) :=
    IsUniversalColimit.precompose_isIso β.inv hLc₀
  exact hd₀.of_iso (hd₀.isColimit.uniqueUpToIso hd)

/-- Permanence of universal colimits in Eilenberg–Moore algebras: if `T` is an idempotent monad on
a category `C` with pullbacks and colimits of shape `J`, `(T : C ⥤ C)` preserves pullbacks, and
every colimit cocone of shape `J` in `C` is `IsUniversalColimit`, then every colimit cocone of
shape `J` in `T.Algebra` is `IsUniversalColimit`. -/
theorem isUniversalColimit_algebra (T : Monad C) [T.IsIdempotent]
    [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan (T : C ⥤ C)]
    {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C]
    (hC : ∀ {F : J ⥤ C} (c : Cocone F), IsColimit c → IsUniversalColimit c)
    {F : J ⥤ T.Algebra} {d : Cocone F} (hd : IsColimit d) :
    IsUniversalColimit d := by
  have hMap : IsUniversalColimit (T.algebraEquivLocalSubcategory.functor.mapCocone d) :=
    T.isUniversalColimit_localSubcategory hC
      (isColimitOfPreserves T.algebraEquivLocalSubcategory.functor hd)
  exact IsUniversalColimit.of_mapCocone T.algebraEquivLocalSubcategory.functor hMap

end LeftExactModalities

section SeparationWitnesses

/-- The second-factor terminalization monad on `Type u × Type u`, sending `(X, Y)` to
`(X, PUnit.{u + 1})` with unit `(𝟙 X, fun _ ↦ PUnit.unit)` and identity multiplication. -/
@[expose] def sndTerminalMonad : Monad (Type u × Type u) where
  toFunctor := CategoryTheory.Prod.fst (Type u) (Type u) ⋙
    CategoryTheory.Prod.sectL (Type u) PUnit.{u + 1}
  η := { app := fun X ↦ ⟨𝟙 X.1, TypeCat.ofHom (fun _ ↦ PUnit.unit)⟩ }
  μ := { app := fun X ↦ ⟨𝟙 X.1, 𝟙 PUnit.{u + 1}⟩ }

/-- Explicit component formulas for `Monad.sndTerminalMonad`. -/
lemma sndTerminalMonad_def (X : Type u × Type u) :
    sndTerminalMonad.{u}.obj X = (X.1, PUnit.{u + 1}) ∧
      sndTerminalMonad.{u}.η.app X = ⟨𝟙 X.1, TypeCat.ofHom (fun _ ↦ PUnit.unit)⟩ ∧
      sndTerminalMonad.{u}.μ.app X = ⟨𝟙 X.1, 𝟙 PUnit.{u + 1}⟩ :=
  ⟨rfl, rfl, rfl⟩

@[simp, grind =]
lemma sndTerminalMonad_obj (X : Type u × Type u) :
    sndTerminalMonad.{u}.obj X = (X.1, PUnit.{u + 1}) := rfl

@[simp, grind =]
lemma sndTerminalMonad_map {X Y : Type u × Type u} (f : X ⟶ Y) :
    sndTerminalMonad.{u}.map f = ⟨f.1, 𝟙 PUnit.{u + 1}⟩ := rfl

@[simp, grind =]
lemma sndTerminalMonad_η_app (X : Type u × Type u) :
    sndTerminalMonad.{u}.η.app X = ⟨𝟙 X.1, TypeCat.ofHom (fun _ ↦ PUnit.unit)⟩ := rfl

@[simp, grind =]
lemma sndTerminalMonad_μ_app (X : Type u × Type u) :
    sndTerminalMonad.{u}.μ.app X = ⟨𝟙 X.1, 𝟙 PUnit.{u + 1}⟩ := rfl

/-- The second-factor terminalization monad `sndTerminalMonad` on `Type u × Type u` is
idempotent. -/
instance instIsIdempotentSndTerminalMonad : sndTerminalMonad.{u}.IsIdempotent :=
  IsIdempotent.of_isIso_μ_app fun X ↦ by
    change IsIso (𝟙 (X.1, PUnit.{u + 1}))
    infer_instance

private def sectLPUnitRightAdj :
    CategoryTheory.Prod.fst (Type u) (Type u) ⊣
      CategoryTheory.Prod.sectL (Type u) PUnit.{u + 1} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := ⟨f, TypeCat.ofHom (fun _ ↦ PUnit.unit)⟩
          invFun g := g.1
          left_inv _ := rfl
          right_inv g := CategoryTheory.Prod.hom_ext rfl (by ext; rfl) } }

private def prodFstRightAdj :
    CategoryTheory.Prod.sectL (Type u) PEmpty.{u + 1} ⊣
      CategoryTheory.Prod.fst (Type u) (Type u) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := f.1
          invFun g := ⟨g, TypeCat.ofHom PEmpty.elim⟩
          left_inv f := CategoryTheory.Prod.hom_ext rfl (by ext x; exact x.elim)
          right_inv _ := rfl } }

/-- The second-factor terminalization monad `sndTerminalMonad` preserves finite limits (is a
left-exact modality). -/
noncomputable instance instPreservesFiniteLimitsSndTerminalMonad :
    PreservesFiniteLimits (sndTerminalMonad.{u} : Type u × Type u ⥤ Type u × Type u) := by
  change PreservesFiniteLimits
    (CategoryTheory.Prod.fst (Type u) (Type u) ⋙
      CategoryTheory.Prod.sectL (Type u) PUnit.{u + 1})
  have : PreservesLimitsOfSize.{0, 0} (CategoryTheory.Prod.fst (Type u) (Type u)) :=
    prodFstRightAdj.{u}.rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} (CategoryTheory.Prod.sectL (Type u) PUnit.{u + 1}) :=
    sectLPUnitRightAdj.{u}.rightAdjoint_preservesLimits
  infer_instance

/-- An object `(X, Y)` of `Type u × Type u` is local for `sndTerminalMonad` if and only if `Y` is
a singleton (`Nonempty (Unique Y)`). -/
theorem isLocalObj_sndTerminalMonad_iff (X Y : Type u) :
    sndTerminalMonad.{u}.isLocalObj (X, Y) ↔ Nonempty (Unique Y) := by
  rw [isLocalObj_iff, isIso_prod_iff]
  change (IsIso (𝟙 X) ∧ IsIso (TypeCat.ofHom (fun _ : Y ↦ PUnit.unit))) ↔
    Nonempty (Unique Y)
  refine ⟨fun ⟨_, hY⟩ ↦ ?_, fun ⟨hY⟩ ↦ ⟨inferInstance, ?_⟩⟩
  · rw [isIso_iff_bijective] at hY
    obtain ⟨y₀, _⟩ := hY.2 PUnit.unit
    exact ⟨{ default := y₀, uniq := fun y ↦ hY.1 rfl }⟩
  · rw [isIso_iff_bijective]
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, rfl⟩⟩

/-- `(PEmpty, PUnit)` and `(PUnit, PUnit)` are distinct local objects of `sndTerminalMonad`,
making `sndTerminalMonad.LocalSubcategory` nontrivial. -/
instance instNontrivialLocalSubcategorySndTerminalMonad :
    Nontrivial sndTerminalMonad.{u}.LocalSubcategory := by
  have h₁ : sndTerminalMonad.{u}.isLocalObj (PEmpty.{u + 1}, PUnit.{u + 1}) :=
    (isLocalObj_sndTerminalMonad_iff _ _).mpr ⟨inferInstance⟩
  have h₂ : sndTerminalMonad.{u}.isLocalObj (PUnit.{u + 1}, PUnit.{u + 1}) :=
    (isLocalObj_sndTerminalMonad_iff _ _).mpr ⟨inferInstance⟩
  refine ⟨⟨(PEmpty.{u + 1}, PUnit.{u + 1}), h₁⟩,
    ⟨(PUnit.{u + 1}, PUnit.{u + 1}), h₂⟩, ?_⟩
  intro h
  have hfst : PEmpty.{u + 1} = PUnit.{u + 1} :=
    congrArg (fun Z : sndTerminalMonad.{u}.LocalSubcategory ↦ Z.obj.1) h
  exact PEmpty.elim (hfst.symm.mp PUnit.unit)

/-- Moreover, `(PEmpty, PUnit)` and `(PUnit, PUnit)` are non-isomorphic in
`sndTerminalMonad.LocalSubcategory`. -/
theorem not_nonempty_iso_localSubcategory_sndTerminalMonad :
    ¬ Nonempty
      ((⟨(PEmpty.{u + 1}, PUnit.{u + 1}),
          (isLocalObj_sndTerminalMonad_iff _ _).mpr ⟨inferInstance⟩⟩ :
            sndTerminalMonad.{u}.LocalSubcategory) ≅
       ⟨(PUnit.{u + 1}, PUnit.{u + 1}),
          (isLocalObj_sndTerminalMonad_iff _ _).mpr ⟨inferInstance⟩⟩) := by
  rintro ⟨e⟩
  exact PEmpty.elim (e.inv.hom.1 PUnit.unit)

/-- The object `(PUnit, PEmpty)` in `Type u × Type u` is not local for `sndTerminalMonad`, showing
that `sndTerminalMonad` is a proper localization. -/
theorem not_isLocalObj_sndTerminalMonad_punit_pempty :
    ¬ sndTerminalMonad.{u}.isLocalObj (PUnit.{u + 1}, PEmpty.{u + 1}) := by
  rw [isLocalObj_sndTerminalMonad_iff]
  rintro ⟨h⟩
  exact PEmpty.elim h.default

/-- Positive non-vacuity witness: there exists a category `C` and a left-exact idempotent monad
`T : Monad C` whose `T`-local subcategory is nontrivial and proper. -/
theorem exists_nontrivial_isIdempotent_monad :
    ∃ (C : Type (u + 1)) (_ : Category.{u} C) (T : Monad C),
      T.IsIdempotent ∧ PreservesFiniteLimits (T : C ⥤ C) ∧
        Nontrivial T.LocalSubcategory ∧ ∃ X : C, ¬ T.isLocalObj X :=
  ⟨Type u × Type u, inferInstance, sndTerminalMonad.{u}, inferInstance, inferInstance,
    inferInstance, (PUnit.{u + 1}, PEmpty.{u + 1}),
    not_isLocalObj_sndTerminalMonad_punit_pempty.{u}⟩

/-- The pointed-extension (`Option`) monad on `Type u`, sending `X ↦ Option X`. -/
@[expose] def pointedOptionMonad : Monad (Type u) :=
  ofTypeMonad Option

/-- Definitional characterization of `Monad.pointedOptionMonad`. -/
lemma pointedOptionMonad_def : pointedOptionMonad.{u} = ofTypeMonad Option := rfl

@[simp, grind =]
lemma pointedOptionMonad_obj (X : Type u) :
    pointedOptionMonad.{u}.obj X = Option X := rfl

/-- The pointed-extension (`Option`) monad on the nontrivial category `Type u` is not idempotent:
`Option (Option PEmpty)` has two elements `none` and `some none` mapped to `none` by `μ`. -/
theorem not_isIdempotent_pointedOptionMonad :
    ¬ pointedOptionMonad.{u}.IsIdempotent := by
  intro h
  have : IsIso (pointedOptionMonad.{u}.μ.app PEmpty.{u + 1}) :=
    @instIsIsoμAppOfIsIdempotent _ _ pointedOptionMonad.{u} h PEmpty.{u + 1}
  rw [isIso_iff_bijective] at this
  have hinj := this.1
  have heq : pointedOptionMonad.{u}.μ.app PEmpty.{u + 1} (none : Option (Option PEmpty.{u + 1})) =
      pointedOptionMonad.{u}.μ.app PEmpty.{u + 1} (some none) := rfl
  have hne : (none : Option (Option PEmpty.{u + 1})) ≠ some none := by simp
  exact hne (hinj heq)

/-- Negative non-vacuity witness: on the nontrivial category `Type u`, there exists a monad that
is not idempotent. -/
theorem exists_nontrivial_not_isIdempotent_monad :
    ∃ (C : Type (u + 1)) (_ : Category.{u} C) (_ : Nontrivial C) (T : Monad C),
      ¬ T.IsIdempotent := by
  refine ⟨Type u, inferInstance, ⟨PEmpty.{u + 1}, PUnit.{u + 1}, ?_⟩,
    pointedOptionMonad.{u}, not_isIdempotent_pointedOptionMonad.{u}⟩
  intro h
  exact PEmpty.elim (h.symm.mp PUnit.unit)

end SeparationWitnesses

end Monad

end CategoryTheory
