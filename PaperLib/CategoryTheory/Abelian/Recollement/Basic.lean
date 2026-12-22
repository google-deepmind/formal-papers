module

public import PaperLib.CategoryTheory.Semisimple.Permanence.Prod
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.ComposableArrows.Basic

import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import TauCeti.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Adjunction.Additive

/-!
# Recollements of Abelian Categories

This module develops Franjou–Pirashvili's theory of recollements of abelian categories.
A recollement `(A, B, C)` consists of six additive functors
`iStar : B ⥤ A`, `iLowerStar : A ⥤ B`, `iShriek : B ⥤ A`,
`jShriek : C ⥤ B`, `jStar : B ⥤ C`, `jLowerStar : C ⥤ B`
forming adjoint triples `iStar ⊣ iLowerStar ⊣ iShriek` and `jShriek ⊣ jStar ⊣ jLowerStar`
with `iLowerStar`, `jShriek`, and `jLowerStar` fully faithful and
`iLowerStar.essImage X ↔ IsZero (jStar.obj X)`.

## Main declarations

- `CategoryTheory.Abelian.Recollement`: bundled abelian recollement structure.
- `CategoryTheory.Abelian.Recollement.isZero_jStar_iLowerStar`,
  `CategoryTheory.Abelian.Recollement.iStarCompILowerStarIso`,
  `CategoryTheory.Abelian.Recollement.idIsoILowerStarCompIShriek`,
  `CategoryTheory.Abelian.Recollement.idIsoJShriekCompJStar`,
  `CategoryTheory.Abelian.Recollement.jStarCompJLowerStarIso`: basic vanishing and unit/counit
  isomorphisms.
- `CategoryTheory.Abelian.Recollement.op`: opposite abelian recollement on `(Aᵒᵖ, Bᵒᵖ, Cᵒᵖ)`.
- `CategoryTheory.Abelian.Recollement.isZero_iStar_jShriek`,
  `CategoryTheory.Abelian.Recollement.isZero_iShriek_jLowerStar`,
  `CategoryTheory.Abelian.Recollement.isZero_iShriek_jShriek`,
  `CategoryTheory.Abelian.Recollement.isZero_iStar_jLowerStar`: Franjou–Pirashvili vanishing
  lemmas.
- `Recollement.preservesFiniteLimits_jShriek_of_preservesFiniteLimits_iStar`,
  `Recollement.preservesFiniteColimits_jLowerStar_of_preservesFiniteColimits_iShriek`:
  exactness propagation for `jShriek` and `jLowerStar`.
- `CategoryTheory.Abelian.Recollement.shortExact_jShriek_iStar`,
  `CategoryTheory.Abelian.Recollement.shortExact_iShriek_jStar`: canonical short exact
  localization sequences.
- `CategoryTheory.Abelian.Recollement.IsGood`: predicate recording left exactness of `iStar` and
  right exactness of `iShriek`.
- `CategoryTheory.Abelian.Recollement.prod`, `CategoryTheory.Abelian.Recollement.isGood_prod`,
  `CategoryTheory.Abelian.Recollement.arrow`,
  `CategoryTheory.Abelian.Recollement.not_isGood_arrow_moduleCat_rat`: product recollement
  (good) and morphism-category recollement over `ModuleCat.{0} ℚ` (non-good with exact `iShriek`).

## References

* Yongduo Wang, Hongyang Luo, Yu-Zhe Liu, Jian He, Dejun Wu, *Wakamatsu tilting subcategories
  and weak support tau-tilting subcategories in recollements*, arXiv:2409.07026 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory.Abelian

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ### 1. Bundled abelian recollements -/

/-- A recollement of abelian categories `(A, B, C)` equipping six functors
`iStar ⊣ iLowerStar ⊣ iShriek` and `jShriek ⊣ jStar ⊣ jLowerStar` with full faithfulness of
`iLowerStar`, `jShriek`, and `jLowerStar` and `iLowerStar.essImage X ↔ IsZero (jStar.obj X)`. -/
structure Recollement (A : Type u₁) [Category.{v₁} A] [Abelian A]
    (B : Type u₂) [Category.{v₂} B] [Abelian B]
    (C : Type u₃) [Category.{v₃} C] [Abelian C] where
  /-- Closed pullback functor $i^* : B \to A$. -/
  iStar : B ⥤ A
  /-- Closed pushforward functor $i_* : A \to B$. -/
  iLowerStar : A ⥤ B
  /-- Closed exceptional pullback functor $i^! : B \to A$. -/
  iShriek : B ⥤ A
  /-- Open extension-by-zero functor $j_! : C \to B$. -/
  jShriek : C ⥤ B
  /-- Open restriction functor $j^* : B \to C$. -/
  jStar : B ⥤ C
  /-- Open pushforward functor $j_* : C \to B$. -/
  jLowerStar : C ⥤ B
  /-- Left adjunction $i^* \dashv i_*$. -/
  adjIStarILowerStar : iStar ⊣ iLowerStar
  /-- Right adjunction $i_* \dashv i^!$. -/
  adjILowerStarIShriek : iLowerStar ⊣ iShriek
  /-- Left adjunction $j_! \dashv j^*$. -/
  adjJShriekJStar : jShriek ⊣ jStar
  /-- Right adjunction $j^* \dashv j_*$. -/
  adjJStarJLowerStar : jStar ⊣ jLowerStar
  /-- Fullness of $i_*$. -/
  fullILowerStar : iLowerStar.Full := by infer_instance
  /-- Faithfulness of $i_*$. -/
  faithfulILowerStar : iLowerStar.Faithful := by infer_instance
  /-- Fullness of $j_!$. -/
  fullJShriek : jShriek.Full := by infer_instance
  /-- Faithfulness of $j_!$. -/
  faithfulJShriek : jShriek.Faithful := by infer_instance
  /-- Fullness of $j_*$. -/
  fullJLowerStar : jLowerStar.Full := by infer_instance
  /-- Faithfulness of $j_*$. -/
  faithfulJLowerStar : jLowerStar.Faithful := by infer_instance
  /-- The essential image of $i_*$ coincides with the objectwise kernel of $j^*$. -/
  essImage_iLowerStar_iff_isZero_jStar : ∀ X : B, iLowerStar.essImage X ↔ IsZero (jStar.obj X)

namespace Recollement

attribute [instance]
  fullILowerStar faithfulILowerStar
  fullJShriek faithfulJShriek
  fullJLowerStar faithfulJLowerStar

/-! ### 2. Adjointness, additivity, exactness, and unit/counit isomorphisms -/

section Basic

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (R : Recollement A B C)

/-- In an abelian recollement `R`, `R.iStar` is a left adjoint. -/
instance instIsLeftAdjointIStar : R.iStar.IsLeftAdjoint := R.adjIStarILowerStar.isLeftAdjoint

/-- In an abelian recollement `R`, `R.iLowerStar` is a right adjoint. -/
instance instIsRightAdjointILowerStar : R.iLowerStar.IsRightAdjoint :=
  R.adjIStarILowerStar.isRightAdjoint

/-- In an abelian recollement `R`, `R.iLowerStar` is a left adjoint. -/
instance instIsLeftAdjointILowerStar : R.iLowerStar.IsLeftAdjoint :=
  R.adjILowerStarIShriek.isLeftAdjoint

/-- In an abelian recollement `R`, `R.iShriek` is a right adjoint. -/
instance instIsRightAdjointIShriek : R.iShriek.IsRightAdjoint :=
  R.adjILowerStarIShriek.isRightAdjoint

/-- In an abelian recollement `R`, `R.jShriek` is a left adjoint. -/
instance instIsLeftAdjointJShriek : R.jShriek.IsLeftAdjoint := R.adjJShriekJStar.isLeftAdjoint

/-- In an abelian recollement `R`, `R.jStar` is a right adjoint. -/
instance instIsRightAdjointJStar : R.jStar.IsRightAdjoint := R.adjJShriekJStar.isRightAdjoint

/-- In an abelian recollement `R`, `R.jStar` is a left adjoint. -/
instance instIsLeftAdjointJStar : R.jStar.IsLeftAdjoint := R.adjJStarJLowerStar.isLeftAdjoint

/-- In an abelian recollement `R`, `R.jLowerStar` is a right adjoint. -/
instance instIsRightAdjointJLowerStar : R.jLowerStar.IsRightAdjoint :=
  R.adjJStarJLowerStar.isRightAdjoint

/-- In an abelian recollement `R`, `R.iLowerStar` is additive. -/
instance instAdditiveILowerStar : R.iLowerStar.Additive :=
  Functor.additive_of_isRightAdjoint R.iLowerStar

/-- In an abelian recollement `R`, `R.iStar` is additive. -/
instance instAdditiveIStar : R.iStar.Additive := R.adjIStarILowerStar.left_adjoint_additive

/-- In an abelian recollement `R`, `R.iShriek` is additive. -/
instance instAdditiveIShriek : R.iShriek.Additive := Functor.additive_of_isRightAdjoint R.iShriek

/-- In an abelian recollement `R`, `R.jStar` is additive. -/
instance instAdditiveJStar : R.jStar.Additive := Functor.additive_of_isRightAdjoint R.jStar

/-- In an abelian recollement `R`, `R.jShriek` is additive. -/
instance instAdditiveJShriek : R.jShriek.Additive := R.adjJShriekJStar.left_adjoint_additive

/-- In an abelian recollement `R`, `R.jLowerStar` is additive. -/
instance instAdditiveJLowerStar : R.jLowerStar.Additive :=
  Functor.additive_of_isRightAdjoint R.jLowerStar

/-- In an abelian recollement `R`, `R.iStar` preserves colimits of every size. -/
noncomputable instance instPreservesColimitsOfSizeIStar.{w, w'} :
    PreservesColimitsOfSize.{w, w'} R.iStar := R.adjIStarILowerStar.leftAdjoint_preservesColimits

/-- In an abelian recollement `R`, `R.iStar` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsIStar : PreservesFiniteColimits R.iStar :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} R.iStar

/-- In an abelian recollement `R`, `R.iLowerStar` preserves colimits of every size. -/
noncomputable instance instPreservesColimitsOfSizeILowerStar.{w, w'} :
    PreservesColimitsOfSize.{w, w'} R.iLowerStar :=
  R.adjILowerStarIShriek.leftAdjoint_preservesColimits

/-- In an abelian recollement `R`, `R.iLowerStar` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsILowerStar :
    PreservesFiniteColimits R.iLowerStar :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} R.iLowerStar

/-- In an abelian recollement `R`, `R.iLowerStar` preserves limits of every size. -/
noncomputable instance instPreservesLimitsOfSizeILowerStar.{w, w'} :
    PreservesLimitsOfSize.{w, w'} R.iLowerStar := R.adjIStarILowerStar.rightAdjoint_preservesLimits

/-- In an abelian recollement `R`, `R.iLowerStar` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsILowerStar : PreservesFiniteLimits R.iLowerStar :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} R.iLowerStar

/-- In an abelian recollement `R`, `R.iShriek` preserves limits of every size. -/
noncomputable instance instPreservesLimitsOfSizeIShriek.{w, w'} :
    PreservesLimitsOfSize.{w, w'} R.iShriek := R.adjILowerStarIShriek.rightAdjoint_preservesLimits

/-- In an abelian recollement `R`, `R.iShriek` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsIShriek : PreservesFiniteLimits R.iShriek :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} R.iShriek

/-- In an abelian recollement `R`, `R.jShriek` preserves colimits of every size. -/
noncomputable instance instPreservesColimitsOfSizeJShriek.{w, w'} :
    PreservesColimitsOfSize.{w, w'} R.jShriek := R.adjJShriekJStar.leftAdjoint_preservesColimits

/-- In an abelian recollement `R`, `R.jShriek` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsJShriek : PreservesFiniteColimits R.jShriek :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} R.jShriek

/-- In an abelian recollement `R`, `R.jStar` preserves colimits of every size. -/
noncomputable instance instPreservesColimitsOfSizeJStar.{w, w'} :
    PreservesColimitsOfSize.{w, w'} R.jStar := R.adjJStarJLowerStar.leftAdjoint_preservesColimits

/-- In an abelian recollement `R`, `R.jStar` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsJStar : PreservesFiniteColimits R.jStar :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} R.jStar

/-- In an abelian recollement `R`, `R.jStar` preserves limits of every size. -/
noncomputable instance instPreservesLimitsOfSizeJStar.{w, w'} :
    PreservesLimitsOfSize.{w, w'} R.jStar := R.adjJShriekJStar.rightAdjoint_preservesLimits

/-- In an abelian recollement `R`, `R.jStar` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsJStar : PreservesFiniteLimits R.jStar :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} R.jStar

/-- In an abelian recollement `R`, `R.jLowerStar` preserves limits of every size. -/
noncomputable instance instPreservesLimitsOfSizeJLowerStar.{w, w'} :
    PreservesLimitsOfSize.{w, w'} R.jLowerStar := R.adjJStarJLowerStar.rightAdjoint_preservesLimits

/-- In an abelian recollement `R`, `R.jLowerStar` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsJLowerStar : PreservesFiniteLimits R.jLowerStar :=
  PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} R.jLowerStar

/-- In an abelian recollement `R`, `R.iLowerStar` preserves homology (is exact). -/
noncomputable instance instPreservesHomologyILowerStar : R.iLowerStar.PreservesHomology :=
  Functor.preservesHomologyOfExact R.iLowerStar

/-- In an abelian recollement `R`, `R.jStar` preserves homology (is exact). -/
noncomputable instance instPreservesHomologyJStar : R.jStar.PreservesHomology :=
  Functor.preservesHomologyOfExact R.jStar

/-- For every `A₀ : A`, `R.jStar.obj (R.iLowerStar.obj A₀)` is a zero object in `C`. -/
@[simp]
theorem isZero_jStar_iLowerStar (A₀ : A) : IsZero (R.jStar.obj (R.iLowerStar.obj A₀)) :=
  (R.essImage_iLowerStar_iff_isZero_jStar (R.iLowerStar.obj A₀)).mp
    (R.iLowerStar.obj_mem_essImage A₀)

/-- An object `X : B` satisfies `IsZero (R.jStar.obj X)` iff `X` lies in `R.iLowerStar.essImage`. -/
@[grind =]
theorem isZero_jStar_iff_essImage_iLowerStar (X : B) :
    IsZero (R.jStar.obj X) ↔ R.iLowerStar.essImage X :=
  (R.essImage_iLowerStar_iff_isZero_jStar X).symm

/-- Full faithfulness of `R.iLowerStar` makes `R.adjIStarILowerStar.counit` an isomorphism. -/
instance instIsIsoCounitAdjIStarILowerStar : IsIso R.adjIStarILowerStar.counit :=
  Adjunction.counit_isIso_of_R_fully_faithful R.adjIStarILowerStar

/-- Each component `R.adjIStarILowerStar.counit.app A₀` is an isomorphism. -/
instance instIsIsoCounitAppAdjIStarILowerStar (A₀ : A) :
    IsIso (R.adjIStarILowerStar.counit.app A₀) := inferInstance

/-- Full faithfulness of `R.iLowerStar` makes `R.adjILowerStarIShriek.unit` an isomorphism. -/
instance instIsIsoUnitAdjILowerStarIShriek : IsIso R.adjILowerStarIShriek.unit :=
  Adjunction.unit_isIso_of_L_fully_faithful R.adjILowerStarIShriek

/-- Each component `R.adjILowerStarIShriek.unit.app A₀` is an isomorphism. -/
instance instIsIsoUnitAppAdjILowerStarIShriek (A₀ : A) :
    IsIso (R.adjILowerStarIShriek.unit.app A₀) := inferInstance

/-- Full faithfulness of `R.jShriek` makes `R.adjJShriekJStar.unit` an isomorphism. -/
instance instIsIsoUnitAdjJShriekJStar : IsIso R.adjJShriekJStar.unit :=
  Adjunction.unit_isIso_of_L_fully_faithful R.adjJShriekJStar

/-- Each component `R.adjJShriekJStar.unit.app C₀` is an isomorphism. -/
instance instIsIsoUnitAppAdjJShriekJStar (C₀ : C) :
    IsIso (R.adjJShriekJStar.unit.app C₀) := inferInstance

/-- Full faithfulness of `R.jLowerStar` makes `R.adjJStarJLowerStar.counit` an isomorphism. -/
instance instIsIsoCounitAdjJStarJLowerStar : IsIso R.adjJStarJLowerStar.counit :=
  Adjunction.counit_isIso_of_R_fully_faithful R.adjJStarJLowerStar

/-- Each component `R.adjJStarJLowerStar.counit.app C₀` is an isomorphism. -/
instance instIsIsoCounitAppAdjJStarJLowerStar (C₀ : C) :
    IsIso (R.adjJStarJLowerStar.counit.app C₀) := inferInstance

/-- Natural isomorphism `R.iLowerStar ⋙ R.iStar ≅ 𝟭 A` given by `R.adjIStarILowerStar.counit`. -/
noncomputable def iStarCompILowerStarIso : R.iLowerStar ⋙ R.iStar ≅ 𝟭 A :=
  asIso R.adjIStarILowerStar.counit

/-- Forward transformation of `R.iStarCompILowerStarIso` is `R.adjIStarILowerStar.counit`. -/
@[simp, grind =] lemma iStarCompILowerStarIso_hom :
    R.iStarCompILowerStarIso.hom = R.adjIStarILowerStar.counit := rfl

/-- Inverse transformation of `R.iStarCompILowerStarIso` is `inv R.adjIStarILowerStar.counit`. -/
@[grind =] lemma iStarCompILowerStarIso_inv :
    R.iStarCompILowerStarIso.inv = inv R.adjIStarILowerStar.counit := rfl

/-- Forward component of `R.iStarCompILowerStarIso` at `A₀ : A`. -/
@[simp, grind =] lemma iStarCompILowerStarIso_hom_app (A₀ : A) :
    R.iStarCompILowerStarIso.hom.app A₀ = R.adjIStarILowerStar.counit.app A₀ := rfl

/-- Inverse component of `R.iStarCompILowerStarIso` at `A₀ : A`. -/
@[simp, grind =] lemma iStarCompILowerStarIso_inv_app (A₀ : A) :
    R.iStarCompILowerStarIso.inv.app A₀ = inv (R.adjIStarILowerStar.counit.app A₀) :=
  (IsIso.inv_eq_of_hom_inv_id (R.iStarCompILowerStarIso.hom_inv_id_app A₀)).symm

/-- Natural isomorphism `𝟭 A ≅ R.iLowerStar ⋙ R.iShriek` given by `R.adjILowerStarIShriek.unit`. -/
noncomputable def idIsoILowerStarCompIShriek : 𝟭 A ≅ R.iLowerStar ⋙ R.iShriek :=
  asIso R.adjILowerStarIShriek.unit

/-- Forward transformation of `R.idIsoILowerStarCompIShriek` is `R.adjILowerStarIShriek.unit`. -/
@[simp, grind =] lemma idIsoILowerStarCompIShriek_hom :
    R.idIsoILowerStarCompIShriek.hom = R.adjILowerStarIShriek.unit := rfl

/-- Inverse transformation of `R.idIsoILowerStarCompIShriek` is
`inv R.adjILowerStarIShriek.unit`. -/
@[grind =] lemma idIsoILowerStarCompIShriek_inv :
    R.idIsoILowerStarCompIShriek.inv = inv R.adjILowerStarIShriek.unit := rfl

/-- Forward component of `R.idIsoILowerStarCompIShriek` at `A₀ : A`. -/
@[simp, grind =] lemma idIsoILowerStarCompIShriek_hom_app (A₀ : A) :
    R.idIsoILowerStarCompIShriek.hom.app A₀ = R.adjILowerStarIShriek.unit.app A₀ := rfl

/-- Inverse component of `R.idIsoILowerStarCompIShriek` at `A₀ : A`. -/
@[simp, grind =] lemma idIsoILowerStarCompIShriek_inv_app (A₀ : A) :
    R.idIsoILowerStarCompIShriek.inv.app A₀ = inv (R.adjILowerStarIShriek.unit.app A₀) :=
  (IsIso.inv_eq_of_hom_inv_id (R.idIsoILowerStarCompIShriek.hom_inv_id_app A₀)).symm

/-- Natural isomorphism `𝟭 C ≅ R.jShriek ⋙ R.jStar` given by `R.adjJShriekJStar.unit`. -/
noncomputable def idIsoJShriekCompJStar : 𝟭 C ≅ R.jShriek ⋙ R.jStar :=
  asIso R.adjJShriekJStar.unit

/-- Forward transformation of `R.idIsoJShriekCompJStar` is `R.adjJShriekJStar.unit`. -/
@[simp, grind =] lemma idIsoJShriekCompJStar_hom :
    R.idIsoJShriekCompJStar.hom = R.adjJShriekJStar.unit := rfl

/-- Inverse transformation of `R.idIsoJShriekCompJStar` is `inv R.adjJShriekJStar.unit`. -/
@[grind =] lemma idIsoJShriekCompJStar_inv :
    R.idIsoJShriekCompJStar.inv = inv R.adjJShriekJStar.unit := rfl

/-- Forward component of `R.idIsoJShriekCompJStar` at `C₀ : C`. -/
@[simp, grind =] lemma idIsoJShriekCompJStar_hom_app (C₀ : C) :
    R.idIsoJShriekCompJStar.hom.app C₀ = R.adjJShriekJStar.unit.app C₀ := rfl

/-- Inverse component of `R.idIsoJShriekCompJStar` at `C₀ : C`. -/
@[simp, grind =] lemma idIsoJShriekCompJStar_inv_app (C₀ : C) :
    R.idIsoJShriekCompJStar.inv.app C₀ = inv (R.adjJShriekJStar.unit.app C₀) :=
  (IsIso.inv_eq_of_hom_inv_id (R.idIsoJShriekCompJStar.hom_inv_id_app C₀)).symm

/-- Natural isomorphism `R.jLowerStar ⋙ R.jStar ≅ 𝟭 C` given by `R.adjJStarJLowerStar.counit`. -/
noncomputable def jStarCompJLowerStarIso : R.jLowerStar ⋙ R.jStar ≅ 𝟭 C :=
  asIso R.adjJStarJLowerStar.counit

/-- Forward transformation of `R.jStarCompJLowerStarIso` is `R.adjJStarJLowerStar.counit`. -/
@[simp, grind =] lemma jStarCompJLowerStarIso_hom :
    R.jStarCompJLowerStarIso.hom = R.adjJStarJLowerStar.counit := rfl

/-- Inverse transformation of `R.jStarCompJLowerStarIso` is `inv R.adjJStarJLowerStar.counit`. -/
@[grind =] lemma jStarCompJLowerStarIso_inv :
    R.jStarCompJLowerStarIso.inv = inv R.adjJStarJLowerStar.counit := rfl

/-- Forward component of `R.jStarCompJLowerStarIso` at `C₀ : C`. -/
@[simp, grind =] lemma jStarCompJLowerStarIso_hom_app (C₀ : C) :
    R.jStarCompJLowerStarIso.hom.app C₀ = R.adjJStarJLowerStar.counit.app C₀ := rfl

/-- Inverse component of `R.jStarCompJLowerStarIso` at `C₀ : C`. -/
@[simp, grind =] lemma jStarCompJLowerStarIso_inv_app (C₀ : C) :
    R.jStarCompJLowerStarIso.inv.app C₀ = inv (R.adjJStarJLowerStar.counit.app C₀) :=
  (IsIso.inv_eq_of_hom_inv_id (R.jStarCompJLowerStarIso.hom_inv_id_app C₀)).symm

/-! ### 3. Opposite recollement and Franjou–Pirashvili structural lemmas -/

/-- Opposite abelian recollement `R.op` on `(Aᵒᵖ, Bᵒᵖ, Cᵒᵖ)`. -/
@[simps iStar iLowerStar iShriek jShriek jStar jLowerStar
  adjIStarILowerStar adjILowerStarIShriek adjJShriekJStar adjJStarJLowerStar]
def op : Recollement Aᵒᵖ Bᵒᵖ Cᵒᵖ where
  iStar := R.iShriek.op
  iLowerStar := R.iLowerStar.op
  iShriek := R.iStar.op
  jShriek := R.jLowerStar.op
  jStar := R.jStar.op
  jLowerStar := R.jShriek.op
  adjIStarILowerStar := R.adjILowerStarIShriek.op
  adjILowerStarIShriek := R.adjIStarILowerStar.op
  adjJShriekJStar := R.adjJStarJLowerStar.op
  adjJStarJLowerStar := R.adjJShriekJStar.op
  essImage_iLowerStar_iff_isZero_jStar X := by
    have hEss : R.iLowerStar.op.essImage X ↔ R.iLowerStar.essImage X.unop :=
      ⟨fun ⟨A₀, ⟨e⟩⟩ ↦ ⟨A₀.unop, ⟨e.unop.symm⟩⟩,
        fun ⟨A₀, ⟨e⟩⟩ ↦ ⟨Opposite.op A₀, ⟨e.op.symm⟩⟩⟩
    exact hEss.trans ((R.essImage_iLowerStar_iff_isZero_jStar X.unop).trans
      ⟨fun h ↦ h.op, fun h ↦ h.unop⟩)

/-- Joint conservativity of `(jStar, iStar)` on objects of `B`. -/
theorem isZero_iff_jStar_and_iStar (X : B) :
    IsZero X ↔ IsZero (R.jStar.obj X) ∧ IsZero (R.iStar.obj X) := by
  refine ⟨fun hX ↦ ⟨R.jStar.map_isZero hX, R.iStar.map_isZero hX⟩, fun ⟨hj, hi⟩ ↦ ?_⟩
  obtain ⟨A₀, ⟨e⟩⟩ := (R.essImage_iLowerStar_iff_isZero_jStar X).mpr hj
  have hA₀ : IsZero A₀ :=
    hi.of_iso ((R.iStarCompILowerStarIso.app A₀).symm ≪≫ R.iStar.mapIso e)
  exact (R.iLowerStar.map_isZero hA₀).of_iso e.symm

/-- Joint conservativity of `(jStar, iShriek)` on objects of `B`. -/
theorem isZero_iff_jStar_and_iShriek (X : B) :
    IsZero X ↔ IsZero (R.jStar.obj X) ∧ IsZero (R.iShriek.obj X) :=
  ⟨fun hX ↦ ⟨R.jStar.map_isZero hX, R.iShriek.map_isZero hX⟩, fun ⟨hj, hi⟩ ↦
    ((R.op.isZero_iff_jStar_and_iStar (Opposite.op X)).mpr ⟨hj.op, hi.op⟩).unop⟩

/-- Franjou–Pirashvili (2): `R.iStar.obj (R.jShriek.obj X)` is zero for every `X : C`. -/
@[simp]
theorem isZero_iStar_jShriek (X : C) : IsZero (R.iStar.obj (R.jShriek.obj X)) := by
  rw [IsZero.iff_id_eq_zero]
  apply (R.adjIStarILowerStar.homEquiv (R.jShriek.obj X) _).injective
  apply (R.adjJShriekJStar.homEquiv X _).injective
  exact (R.isZero_jStar_iLowerStar _).eq_of_tgt _ _

/-- Franjou–Pirashvili (2'): `R.iShriek.obj (R.jLowerStar.obj X)` is zero for every `X : C`. -/
@[simp]
theorem isZero_iShriek_jLowerStar (X : C) : IsZero (R.iShriek.obj (R.jLowerStar.obj X)) :=
  (R.op.isZero_iStar_jShriek (Opposite.op X)).unop

/-- Franjou–Pirashvili (3): when `R.iStar` preserves finite limits, `R.iShriek ∘ R.jShriek`
vanishes on objects. -/
theorem isZero_iShriek_jShriek [PreservesFiniteLimits R.iStar] (X : C) :
    IsZero (R.iShriek.obj (R.jShriek.obj X)) := by
  let Z : A := R.iShriek.obj (R.jShriek.obj X)
  let ε : R.iLowerStar.obj Z ⟶ R.jShriek.obj X :=
    R.adjILowerStarIShriek.counit.app (R.jShriek.obj X)
  let I : B := Abelian.image ε
  have hjI : IsZero (R.jStar.obj I) := by
    have hEpi : Epi (R.jStar.map (Abelian.factorThruImage ε)) := inferInstance
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (R.jStar.map (Abelian.factorThruImage ε)), comp_zero]
    exact (R.isZero_jStar_iLowerStar Z).eq_of_src _ _
  have hiI : IsZero (R.iStar.obj I) :=
    (R.isZero_iStar_jShriek X).of_mono (R.iStar.map (Abelian.image.ι ε))
  have hI : IsZero I := (R.isZero_iff_jStar_and_iStar I).mpr ⟨hjI, hiI⟩
  have hε0 : R.adjILowerStarIShriek.counit.app (R.jShriek.obj X) = 0 := by
    change ε = 0
    rw [← Abelian.image.fac ε, hI.eq_of_tgt (Abelian.factorThruImage ε) 0, zero_comp]
  rw [IsZero.iff_id_eq_zero]
  apply (R.adjILowerStarIShriek.homEquiv Z (R.jShriek.obj X)).symm.injective
  rw [Adjunction.homEquiv_counit, R.iLowerStar.map_id, id_comp, hε0,
    Adjunction.homEquiv_counit, R.iLowerStar.map_zero, zero_comp]

/-- Franjou–Pirashvili (3'): when `R.iShriek` preserves finite colimits, `R.iStar ∘ R.jLowerStar`
vanishes on objects. -/
theorem isZero_iStar_jLowerStar [PreservesFiniteColimits R.iShriek] (X : C) :
    IsZero (R.iStar.obj (R.jLowerStar.obj X)) := by
  have hOp : PreservesFiniteLimits R.op.iStar := Limits.preservesFiniteLimits_op R.iShriek
  exact (R.op.isZero_iShriek_jShriek (Opposite.op X)).unop

private lemma isZero_kernel_of_mono {D : Type*} [Category* D] [Abelian D]
    {X Y : D} (f : X ⟶ Y) [Mono f] : IsZero (kernel f) := by
  have hι : kernel.ι f = 0 := by
    rw [← cancel_mono f, kernel.condition, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι f), hι, comp_zero, zero_comp]

private lemma isZero_cokernel_of_isIso {D : Type*} [Category* D] [Abelian D]
    {X Y : D} (f : X ⟶ Y) [IsIso f] : IsZero (cokernel f) := by
  have hπ : cokernel.π f = 0 := by
    rw [← cancel_epi f, cokernel.condition, comp_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π f), hπ, zero_comp, comp_zero]

/-- Franjou–Pirashvili (4): if `R.iStar` preserves finite limits, then `R.jShriek` preserves
finite limits (hence is exact). -/
theorem preservesFiniteLimits_jShriek_of_preservesFiniteLimits_iStar
    [PreservesFiniteLimits R.iStar] : PreservesFiniteLimits R.jShriek := by
  have hMono : R.jShriek.PreservesMonomorphisms := ⟨fun {X Y} f _ ↦ by
    let K : B := kernel (R.jShriek.map f)
    have hjK : IsZero (R.jStar.obj K) := by
      have hNat : f ≫ R.idIsoJShriekCompJStar.hom.app Y =
          R.idIsoJShriekCompJStar.hom.app X ≫ R.jStar.map (R.jShriek.map f) :=
        R.idIsoJShriekCompJStar.hom.naturality f
      have hCompMono : Mono (R.idIsoJShriekCompJStar.hom.app X ≫ R.jStar.map (R.jShriek.map f)) :=
        by rw [← hNat]; exact mono_comp _ _
      have hMonoMap : Mono (R.jStar.map (R.jShriek.map f)) := by
        rw [show R.jStar.map (R.jShriek.map f) = inv (R.idIsoJShriekCompJStar.hom.app X) ≫
            (R.idIsoJShriekCompJStar.hom.app X ≫ R.jStar.map (R.jShriek.map f)) by simp]
        exact mono_comp _ _
      exact (isZero_kernel_of_mono (R.jStar.map (R.jShriek.map f))).of_iso
        (PreservesKernel.iso R.jStar (R.jShriek.map f))
    have hiK : IsZero (R.iStar.obj K) :=
      (R.isZero_iStar_jShriek X).of_mono (R.iStar.map (kernel.ι (R.jShriek.map f)))
    have hK : IsZero K := (R.isZero_iff_jStar_and_iStar K).mpr ⟨hjK, hiK⟩
    exact Abelian.mono_of_kernel_ι_eq_zero (R.jShriek.map f) (hK.eq_of_src _ _)⟩
  exact R.jShriek.preservesFiniteLimits_of_preservesMonomorphisms

/-- Franjou–Pirashvili (4'): if `R.iShriek` preserves finite colimits, then `R.jLowerStar`
preserves finite colimits (hence is exact). -/
theorem preservesFiniteColimits_jLowerStar_of_preservesFiniteColimits_iShriek
    [PreservesFiniteColimits R.iShriek] : PreservesFiniteColimits R.jLowerStar := by
  have hOp : PreservesFiniteLimits R.op.iStar := Limits.preservesFiniteLimits_op R.iShriek
  have hOpLim : PreservesFiniteLimits R.jLowerStar.op :=
    R.op.preservesFiniteLimits_jShriek_of_preservesFiniteLimits_iStar
  exact Limits.preservesFiniteColimits_of_op R.jLowerStar

/-- Zero composition `R.adjJShriekJStar.counit.app X ≫ R.adjIStarILowerStar.unit.app X = 0`. -/
@[reassoc (attr := simp), grind =]
lemma jShriekCounit_comp_iStarUnit (X : B) :
    R.adjJShriekJStar.counit.app X ≫ R.adjIStarILowerStar.unit.app X = 0 := by
  apply (R.adjJShriekJStar.homEquiv (R.jStar.obj X) _).injective
  exact (R.isZero_jStar_iLowerStar (R.iStar.obj X)).eq_of_tgt _ _

/-- Zero composition `R.adjILowerStarIShriek.counit.app X ≫ R.adjJStarJLowerStar.unit.app X = 0`. -/
@[reassoc (attr := simp), grind =]
lemma iShriekCounit_comp_jStarUnit (X : B) :
    R.adjILowerStarIShriek.counit.app X ≫ R.adjJStarJLowerStar.unit.app X = 0 := by
  apply (R.adjJStarJLowerStar.homEquiv _ (R.jStar.obj X)).symm.injective
  exact (R.isZero_jStar_iLowerStar (R.iShriek.obj X)).eq_of_src _ _

/-- Franjou–Pirashvili (5): when `R.iStar` preserves finite limits, the canonical sequence
`0 ⟶ j_! j^* X ⟶ X ⟶ i_* i^* X ⟶ 0` is short exact for every `X : B`. -/
theorem shortExact_jShriek_iStar [PreservesFiniteLimits R.iStar] (X : B) :
    (ShortComplex.mk (R.adjJShriekJStar.counit.app X) (R.adjIStarILowerStar.unit.app X)
      (R.jShriekCounit_comp_iStarUnit X)).ShortExact := by
  let u : X ⟶ R.iLowerStar.obj (R.iStar.obj X) := R.adjIStarILowerStar.unit.app X
  let ε : R.jShriek.obj (R.jStar.obj X) ⟶ X := R.adjJShriekJStar.counit.app X
  have hCompIso : IsIso (R.iStar.map u ≫ R.adjIStarILowerStar.counit.app (R.iStar.obj X)) := by
    rw [R.adjIStarILowerStar.left_triangle_components X]
    exact inferInstanceAs (IsIso (𝟙 (R.iStar.obj X)))
  have hIsIsoIStarU : IsIso (R.iStar.map u) :=
    IsIso.of_isIso_comp_right (R.iStar.map u) (R.adjIStarILowerStar.counit.app (R.iStar.obj X))
  have hEpiU : Epi u := by
    let Q := cokernel u
    have hjQ : IsZero (R.jStar.obj Q) := by
      have hEpiMap : Epi (R.jStar.map (cokernel.π u)) := inferInstance
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (R.jStar.map (cokernel.π u)), comp_zero]
      exact (R.isZero_jStar_iLowerStar (R.iStar.obj X)).eq_of_src _ _
    have hiQ : IsZero (R.iStar.obj Q) :=
      (isZero_cokernel_of_isIso (R.iStar.map u)).of_iso (PreservesCokernel.iso R.iStar u)
    have hQ : IsZero Q := (R.isZero_iff_jStar_and_iStar Q).mpr ⟨hjQ, hiQ⟩
    exact Abelian.epi_of_cokernel_π_eq_zero u (hQ.eq_of_tgt _ _)
  let S₀ : ShortComplex B := ShortComplex.mk (kernel.ι u) u (kernel.condition u)
  have hS₀ : S₀.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel u)
      mono_f := inferInstance
      epi_g := hEpiU }
  let k : R.jShriek.obj (R.jStar.obj X) ⟶ kernel u :=
    kernel.lift u ε (R.jShriekCounit_comp_iStarUnit X)
  have hIsIsoJStarK : IsIso (R.jStar.map k) := by
    have hSJ := hS₀.map_of_exact R.jStar
    have hIsIsoJStarIota : IsIso (R.jStar.map (kernel.ι u)) :=
      hSJ.isIso_f_iff.mpr (R.isZero_jStar_iLowerStar (R.iStar.obj X))
    have hCompEps : IsIso (R.adjJShriekJStar.unit.app (R.jStar.obj X) ≫ R.jStar.map ε) := by
      rw [R.adjJShriekJStar.right_triangle_components X]
      exact inferInstanceAs (IsIso (𝟙 (R.jStar.obj X)))
    have hIsIsoJStarEps : IsIso (R.jStar.map ε) :=
      IsIso.of_isIso_comp_left (R.adjJShriekJStar.unit.app (R.jStar.obj X)) (R.jStar.map ε)
    have hFac : R.jStar.map k ≫ R.jStar.map (kernel.ι u) = R.jStar.map ε := by
      rw [← R.jStar.map_comp, kernel.lift_ι]
    have hCompKIota : IsIso (R.jStar.map k ≫ R.jStar.map (kernel.ι u)) := by
      rw [hFac]
      exact hIsIsoJStarEps
    exact IsIso.of_isIso_comp_right (R.jStar.map k) (R.jStar.map (kernel.ι u))
  have hEpiK : Epi k := by
    let Q₁ := cokernel k
    have hjQ₁ : IsZero (R.jStar.obj Q₁) :=
      (isZero_cokernel_of_isIso (R.jStar.map k)).of_iso (PreservesCokernel.iso R.jStar k)
    have hiQ₁ : IsZero (R.iStar.obj Q₁) := by
      have hSI := hS₀.map_of_exact R.iStar
      have hiKerU : IsZero (R.iStar.obj (kernel u)) := hSI.isIso_g_iff.mp hIsIsoIStarU
      have hEpiMap : Epi (R.iStar.map (cokernel.π k)) := inferInstance
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (R.iStar.map (cokernel.π k)), comp_zero]
      exact hiKerU.eq_of_src _ _
    have hQ₁ : IsZero Q₁ := (R.isZero_iff_jStar_and_iStar Q₁).mpr ⟨hjQ₁, hiQ₁⟩
    exact Abelian.epi_of_cokernel_π_eq_zero k (hQ₁.eq_of_tgt _ _)
  have hMonoK : Mono k := by
    let K₁ := kernel k
    have hjK₁ : IsZero (R.jStar.obj K₁) :=
      (isZero_kernel_of_mono (R.jStar.map k)).of_iso (PreservesKernel.iso R.jStar k)
    have hiK₁ : IsZero (R.iStar.obj K₁) :=
      (R.isZero_iStar_jShriek (R.jStar.obj X)).of_mono (R.iStar.map (kernel.ι k))
    have hK₁ : IsZero K₁ := (R.isZero_iff_jStar_and_iStar K₁).mpr ⟨hjK₁, hiK₁⟩
    exact Abelian.mono_of_kernel_ι_eq_zero k (hK₁.eq_of_src _ _)
  have hIsIsoK : IsIso k := isIso_of_mono_of_epi k
  let e : ShortComplex.mk ε u (R.jShriekCounit_comp_iStarUnit X) ≅ S₀ :=
    ShortComplex.isoMk (asIso k) (Iso.refl X) (Iso.refl _)
      ((kernel.lift_ι u ε (R.jShriekCounit_comp_iStarUnit X)).trans (comp_id ε).symm)
      ((id_comp u).trans (comp_id u).symm)
  exact ShortComplex.shortExact_of_iso e.symm hS₀

/-- Franjou–Pirashvili (5'): when `R.iShriek` preserves finite colimits, the canonical sequence
`0 ⟶ i_* i^! X ⟶ X ⟶ j_* j^* X ⟶ 0` is short exact for every `X : B`. -/
theorem shortExact_iShriek_jStar [PreservesFiniteColimits R.iShriek] (X : B) :
    (ShortComplex.mk (R.adjILowerStarIShriek.counit.app X) (R.adjJStarJLowerStar.unit.app X)
      (R.iShriekCounit_comp_jStarUnit X)).ShortExact := by
  have hOp : PreservesFiniteLimits R.op.iStar := Limits.preservesFiniteLimits_op R.iShriek
  have hSE := R.op.shortExact_jShriek_iStar (Opposite.op X)
  have hOpSE : (ShortComplex.mk (R.adjILowerStarIShriek.counit.app X)
      (R.adjJStarJLowerStar.unit.app X) (R.iShriekCounit_comp_jStarUnit X)).op.ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((id_comp _).trans (comp_id _).symm) ((id_comp _).trans (comp_id _).symm))
      hSE
  exact (ShortComplex.shortExact_iff_op _).mpr hOpSE

/-! ### 4. Good abelian recollements -/

/-- A recollement of abelian categories `R` is *good* if `R.iStar` preserves finite limits (hence
is exact) and `R.iShriek` preserves finite colimits (hence is exact). -/
class IsGood : Prop where
  /-- Left exactness of $i^*$. -/
  preservesFiniteLimits_iStar : PreservesFiniteLimits R.iStar := by infer_instance
  /-- Right exactness of $i^!$. -/
  preservesFiniteColimits_iShriek : PreservesFiniteColimits R.iShriek := by infer_instance

attribute [instance] IsGood.preservesFiniteLimits_iStar IsGood.preservesFiniteColimits_iShriek

/-- Characterization of `R.IsGood` as
`PreservesFiniteLimits R.iStar ∧ PreservesFiniteColimits R.iShriek`. -/
@[grind =]
lemma isGood_iff :
    R.IsGood ↔ PreservesFiniteLimits R.iStar ∧ PreservesFiniteColimits R.iShriek :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Definitional equality for `R.IsGood`. -/
lemma isGood_def :
    R.IsGood = (PreservesFiniteLimits R.iStar ∧ PreservesFiniteColimits R.iShriek) :=
  propext R.isGood_iff

/-- An abelian recollement `R` is good if and only if its opposite `R.op` is good. -/
@[simp, grind =]
lemma isGood_op_iff : R.op.IsGood ↔ R.IsGood := by
  rw [R.op.isGood_iff, R.isGood_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have : PreservesFiniteLimits R.iShriek.op := h₁
    have : PreservesFiniteColimits R.iStar.op := h₂
    exact ⟨Limits.preservesFiniteLimits_of_op R.iStar,
      Limits.preservesFiniteColimits_of_op R.iShriek⟩
  · rintro ⟨h₁, h₂⟩
    have : PreservesFiniteLimits R.iStar := h₁
    have : PreservesFiniteColimits R.iShriek := h₂
    exact ⟨Limits.preservesFiniteLimits_op R.iShriek,
      Limits.preservesFiniteColimits_op R.iStar⟩

end Basic

/-! ### 5. Canonical witnesses: product recollement and arrow recollement -/

section ProdWitness

variable (A : Type u₁) [Category.{v₁} A] [Abelian A]
  (C : Type u₃) [Category.{v₃} C] [Abelian C]

/-- First projection `Prod.fst A C` is left adjoint to `Prod.sectL A (0 : C)`. -/
@[simps! unit_app_fst unit_app_snd counit_app]
noncomputable def prodFstSectLAdj :
    CategoryTheory.Prod.fst A C ⊣ CategoryTheory.Prod.sectL A (0 : C) :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ (𝟙 X.1, 0)
          naturality := fun _ _ _ ↦ Prod.hom_ext
            ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((isZero_zero C).eq_of_tgt _ _) }
      counit :=
        { app := fun A₀ ↦ 𝟙 A₀
          naturality := fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm }
      left_triangle := NatTrans.ext (funext fun X ↦
        (Category.id_comp _).trans (Category.id_comp (𝟙 X.1)))
      right_triangle := NatTrans.ext (funext fun A₀ ↦ Prod.hom_ext
        ((Category.id_comp _).trans (Category.id_comp (𝟙 A₀)))
        ((isZero_zero C).eq_of_tgt _ _)) }

/-- Zero-padded section `Prod.sectL A (0 : C)` is left adjoint to `Prod.fst A C`. -/
@[simps! unit_app counit_app_fst counit_app_snd]
noncomputable def prodSectLFstAdj :
    CategoryTheory.Prod.sectL A (0 : C) ⊣ CategoryTheory.Prod.fst A C :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun A₀ ↦ 𝟙 A₀
          naturality := fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm }
      counit :=
        { app := fun X ↦ (𝟙 X.1, 0)
          naturality := fun _ _ _ ↦ Prod.hom_ext
            ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((isZero_zero C).eq_of_src _ _) }
      left_triangle := NatTrans.ext (funext fun A₀ ↦ Prod.hom_ext
        ((Category.id_comp _).trans (Category.id_comp (𝟙 A₀)))
        ((isZero_zero C).eq_of_src _ _))
      right_triangle := NatTrans.ext (funext fun X ↦
        (Category.id_comp _).trans (Category.id_comp (𝟙 X.1))) }

/-- Zero-padded section `Prod.sectR (0 : A) C` is left adjoint to `Prod.snd A C`. -/
@[simps! unit_app counit_app_fst counit_app_snd]
noncomputable def prodSectRSndAdj :
    CategoryTheory.Prod.sectR (0 : A) C ⊣ CategoryTheory.Prod.snd A C :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun C₀ ↦ 𝟙 C₀
          naturality := fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm }
      counit :=
        { app := fun X ↦ (0, 𝟙 X.2)
          naturality := fun _ _ _ ↦ Prod.hom_ext
            ((isZero_zero A).eq_of_src _ _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) }
      left_triangle := NatTrans.ext (funext fun C₀ ↦ Prod.hom_ext
        ((isZero_zero A).eq_of_src _ _)
        ((Category.id_comp _).trans (Category.id_comp (𝟙 C₀))))
      right_triangle := NatTrans.ext (funext fun X ↦
        (Category.id_comp _).trans (Category.id_comp (𝟙 X.2))) }

/-- Second projection `Prod.snd A C` is left adjoint to `Prod.sectR (0 : A) C`. -/
@[simps! unit_app_fst unit_app_snd counit_app]
noncomputable def prodSndSectRAdj :
    CategoryTheory.Prod.snd A C ⊣ CategoryTheory.Prod.sectR (0 : A) C :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ (0, 𝟙 X.2)
          naturality := fun _ _ _ ↦ Prod.hom_ext
            ((isZero_zero A).eq_of_tgt _ _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) }
      counit :=
        { app := fun C₀ ↦ 𝟙 C₀
          naturality := fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm }
      left_triangle := NatTrans.ext (funext fun X ↦
        (Category.id_comp _).trans (Category.id_comp (𝟙 X.2)))
      right_triangle := NatTrans.ext (funext fun C₀ ↦ Prod.hom_ext
        ((isZero_zero A).eq_of_tgt _ _)
        ((Category.id_comp _).trans (Category.id_comp (𝟙 C₀)))) }

private noncomputable def prodSectLZeroFullyFaithful :
    (CategoryTheory.Prod.sectL A (0 : C)).FullyFaithful where
  preimage f := f.1
  map_preimage _ := Prod.hom_ext rfl ((isZero_zero C).eq_of_tgt _ _)
  preimage_map _ := rfl

private noncomputable def prodSectRZeroFullyFaithful :
    (CategoryTheory.Prod.sectR (0 : A) C).FullyFaithful where
  preimage f := f.2
  map_preimage _ := Prod.hom_ext ((isZero_zero A).eq_of_tgt _ _) rfl
  preimage_map _ := rfl

/-- The canonical product abelian recollement on `A × C`. -/
@[simps iStar iLowerStar iShriek jShriek jStar jLowerStar]
noncomputable def prod : Recollement A (A × C) C where
  iStar := CategoryTheory.Prod.fst A C
  iLowerStar := CategoryTheory.Prod.sectL A (0 : C)
  iShriek := CategoryTheory.Prod.fst A C
  jShriek := CategoryTheory.Prod.sectR (0 : A) C
  jStar := CategoryTheory.Prod.snd A C
  jLowerStar := CategoryTheory.Prod.sectR (0 : A) C
  adjIStarILowerStar := prodFstSectLAdj A C
  adjILowerStarIShriek := prodSectLFstAdj A C
  adjJShriekJStar := prodSectRSndAdj A C
  adjJStarJLowerStar := prodSndSectRAdj A C
  fullILowerStar := private (prodSectLZeroFullyFaithful A C).full
  faithfulILowerStar := private (prodSectLZeroFullyFaithful A C).faithful
  fullJShriek := private (prodSectRZeroFullyFaithful A C).full
  faithfulJShriek := private (prodSectRZeroFullyFaithful A C).faithful
  fullJLowerStar := private (prodSectRZeroFullyFaithful A C).full
  faithfulJLowerStar := private (prodSectRZeroFullyFaithful A C).faithful
  essImage_iLowerStar_iff_isZero_jStar X := by
    constructor
    · rintro ⟨A₀, ⟨e⟩⟩
      exact (isZero_zero C).of_iso ((CategoryTheory.Prod.snd A C).mapIso e.symm)
    · intro hX
      exact ⟨X.1, ⟨Iso.prod (Iso.refl X.1) ((isZero_zero C).iso hX) ≪≫
        CategoryTheory.prod.etaIso X⟩⟩

/-- The canonical product recollement `Recollement.prod A C` is good. -/
theorem isGood_prod : (Recollement.prod A C).IsGood := by
  have hRight : (Recollement.prod A C).iStar.IsRightAdjoint :=
    (prodSectLFstAdj A C).isRightAdjoint
  have hLeft : (Recollement.prod A C).iShriek.IsLeftAdjoint :=
    (prodFstSectLAdj A C).isLeftAdjoint
  exact ⟨Limits.PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _,
    Limits.PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _⟩

/-- Typeclass instance registering that `Recollement.prod A C` is good. -/
instance instIsGoodProd : (Recollement.prod A C).IsGood := isGood_prod A C

end ProdWitness

section ArrowWitness

variable (C : Type u₁) [Category.{v₁} C] [Abelian C]

/-- Cokernel functor `(Fin 2 ⥤ C) ⥤ C` sending an arrow `X₀ ⟶ X₁` to its cokernel. -/
@[simps]
noncomputable def arrowCokernelFunctor : (Fin 2 ⥤ C) ⥤ C where
  obj X := cokernel (ComposableArrows.map' X 0 1)
  map {X Y} φ := cokernel.map (ComposableArrows.map' X 0 1) (ComposableArrows.map' Y 0 1)
    (φ.app 0) (φ.app 1) (φ.naturality (homOfLE (by decide : (0 : Fin 2) ≤ 1))).symm
  map_id _ := by apply coequalizer.hom_ext; simp
  map_comp _ _ := by apply coequalizer.hom_ext; simp

/-- Closed inclusion `C ⥤ (Fin 2 ⥤ C)` sending `M` to `0 ⟶ M`. -/
@[simps]
noncomputable def arrowZeroTarget : C ⥤ (Fin 2 ⥤ C) where
  obj M := ComposableArrows.mk₁ (0 : (0 : C) ⟶ M)
  map {M N} f := ComposableArrows.homMk₁ (0 : (0 : C) ⟶ 0) f (by simp)
  map_id _ := ComposableArrows.hom_ext₁ ((isZero_zero C).eq_of_src _ _) rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ ((isZero_zero C).eq_of_src _ _) rfl

/-- Open extension-by-zero `C ⥤ (Fin 2 ⥤ C)` sending `W` to `𝟙 W : W ⟶ W`. -/
@[simps]
noncomputable def arrowIdFunctor : C ⥤ (Fin 2 ⥤ C) where
  obj W := ComposableArrows.mk₁ (𝟙 W)
  map {W W'} f := ComposableArrows.homMk₁ f f (by simp)
  map_id _ := ComposableArrows.hom_ext₁ rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl rfl

/-- Open pushforward `C ⥤ (Fin 2 ⥤ C)` sending `W` to `W ⟶ 0`. -/
@[simps]
noncomputable def arrowZeroSource : C ⥤ (Fin 2 ⥤ C) where
  obj W := ComposableArrows.mk₁ (0 : W ⟶ (0 : C))
  map {W W'} f := ComposableArrows.homMk₁ f (0 : (0 : C) ⟶ 0) (by simp)
  map_id _ := ComposableArrows.hom_ext₁ rfl ((isZero_zero C).eq_of_tgt _ _)
  map_comp _ _ := ComposableArrows.hom_ext₁ rfl ((isZero_zero C).eq_of_tgt _ _)

private noncomputable def arrowZeroTargetFullyFaithful :
    (arrowZeroTarget C).FullyFaithful where
  preimage φ := φ.app 1
  map_preimage _ := ComposableArrows.hom_ext₁ ((isZero_zero C).eq_of_src _ _) rfl
  preimage_map _ := rfl

private noncomputable def arrowIdFunctorFullyFaithful :
    (arrowIdFunctor C).FullyFaithful where
  preimage φ := φ.app 0
  map_preimage {W W'} φ := by
    refine ComposableArrows.hom_ext₁ rfl ?_
    have hNat := ComposableArrows.naturality' φ 0 1
    dsimp [arrowIdFunctor] at hNat
    rw [id_comp, comp_id] at hNat
    exact hNat.symm
  preimage_map _ := rfl

private noncomputable def arrowZeroSourceFullyFaithful :
    (arrowZeroSource C).FullyFaithful where
  preimage φ := φ.app 0
  map_preimage _ := ComposableArrows.hom_ext₁ rfl ((isZero_zero C).eq_of_tgt _ _)
  preimage_map _ := rfl

/-- Adjunction `arrowCokernelFunctor C ⊣ arrowZeroTarget C`. -/
noncomputable def arrowCokernelAdj : arrowCokernelFunctor C ⊣ arrowZeroTarget C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X M ↦
        { toFun := fun g ↦
            let g' : cokernel (ComposableArrows.map' X 0 1) ⟶ M := g
            ComposableArrows.homMk₁ 0 (cokernel.π (ComposableArrows.map' X 0 1) ≫ g') (by
              dsimp [arrowZeroTarget]
              rw [← assoc, cokernel.condition, zero_comp]
              exact (zero_comp (C := C)).symm)
          invFun := fun φ ↦ cokernel.desc (ComposableArrows.map' X 0 1) (φ.app 1) (by
            have hNat := ComposableArrows.naturality' φ 0 1
            dsimp [arrowZeroTarget] at hNat
            rw [comp_zero] at hNat
            exact hNat)
          left_inv := fun g ↦ by
            dsimp [arrowCokernelFunctor] at g ⊢
            apply coequalizer.hom_ext
            exact cokernel.π_desc (ComposableArrows.map' X 0 1)
              (cokernel.π (ComposableArrows.map' X 0 1) ≫ g) _
          right_inv := fun φ ↦ by
            dsimp [arrowZeroTarget] at φ ⊢
            refine ComposableArrows.hom_ext₁ ((isZero_zero C).eq_of_tgt _ _) ?_
            exact cokernel.π_desc (ComposableArrows.map' X 0 1) (φ.app 1) _ }
      homEquiv_naturality_left_symm := fun {X' X M} f φ ↦ by
        apply coequalizer.hom_ext
        dsimp [arrowZeroTarget] at φ
        have hφ : ComposableArrows.map' X 0 1 ≫ φ.app 1 = 0 := by
          have hNat := ComposableArrows.naturality' φ 0 1
          change ComposableArrows.map' X 0 1 ≫ φ.app 1 = φ.app 0 ≫ (0 : (0 : C) ⟶ M) at hNat
          rw [comp_zero] at hNat
          exact hNat
        have hfφ : ComposableArrows.map' X' 0 1 ≫ (f ≫ φ).app 1 = 0 := by
          have hNat := ComposableArrows.naturality' (f ≫ φ) 0 1
          change ComposableArrows.map' X' 0 1 ≫ (f ≫ φ).app 1 =
            (f ≫ φ).app 0 ≫ (0 : (0 : C) ⟶ M) at hNat
          rw [comp_zero] at hNat
          exact hNat
        change cokernel.π (ComposableArrows.map' X' 0 1) ≫
            cokernel.desc (ComposableArrows.map' X' 0 1) ((f ≫ φ).app 1) hfφ =
          cokernel.π (ComposableArrows.map' X' 0 1) ≫
            cokernel.map (ComposableArrows.map' X' 0 1) (ComposableArrows.map' X 0 1)
              (f.app 0) (f.app 1) (f.naturality (homOfLE (by decide : (0 : Fin 2) ≤ 1))).symm ≫
            cokernel.desc (ComposableArrows.map' X 0 1) (φ.app 1) hφ
        rw [cokernel.π_desc, ← assoc, cokernel.π_desc, assoc, cokernel.π_desc]
        rfl
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
        dsimp [arrowCokernelFunctor] at f ⊢
        refine ComposableArrows.hom_ext₁ ((isZero_zero C).eq_of_tgt _ _) ?_
        dsimp [arrowZeroTarget]
        exact (assoc _ _ _).symm }

/-- Adjunction `arrowZeroTarget C ⊣ (evaluation (Fin 2) C).obj 1`. -/
noncomputable def arrowZeroTargetAdj :
    arrowZeroTarget C ⊣ (evaluation (Fin 2) C).obj 1 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun φ ↦ φ.app 1
          invFun := fun g ↦ ComposableArrows.homMk₁ 0 g ((isZero_zero C).eq_of_src _ _)
          left_inv := fun _ ↦ ComposableArrows.hom_ext₁ ((isZero_zero C).eq_of_src _ _) rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦
        ComposableArrows.hom_ext₁ ((isZero_zero C).eq_of_src _ _) rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Adjunction `arrowIdFunctor C ⊣ (evaluation (Fin 2) C).obj 0`. -/
noncomputable def arrowIdAdj : arrowIdFunctor C ⊣ (evaluation (Fin 2) C).obj 0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun W X ↦
        { toFun := fun φ ↦ φ.app 0
          invFun := fun g ↦ ComposableArrows.homMk₁ g (g ≫ ComposableArrows.map' X 0 1) (by
            dsimp [arrowIdFunctor]
            exact id_comp _)
          left_inv := fun φ ↦ by
            refine ComposableArrows.hom_ext₁ rfl ?_
            have hNat := ComposableArrows.naturality' φ 0 1
            dsimp [arrowIdFunctor] at hNat ⊢
            rw [id_comp] at hNat
            exact hNat.symm
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦
        ComposableArrows.hom_ext₁ rfl (by dsimp [arrowIdFunctor]; exact assoc _ _ _)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Adjunction `(evaluation (Fin 2) C).obj 0 ⊣ arrowZeroSource C`. -/
noncomputable def arrowZeroSourceAdj :
    (evaluation (Fin 2) C).obj 0 ⊣ arrowZeroSource C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X W ↦
        { toFun := fun g ↦ ComposableArrows.homMk₁ g 0 (by
            change ComposableArrows.map' X 0 1 ≫ (0 : X.obj 1 ⟶ (0 : C)) =
              g ≫ (0 : W ⟶ (0 : C))
            rw [comp_zero, comp_zero])
          invFun := fun φ ↦ φ.app 0
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ ComposableArrows.hom_ext₁ rfl ((isZero_zero C).eq_of_tgt _ _) }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦
        ComposableArrows.hom_ext₁ rfl ((isZero_zero C).eq_of_tgt _ _) }

/-- Canonical abelian recollement on the morphism category `Fin 2 ⥤ C`, with closed embedding
`M ↦ (0 ⟶ M)`, `iStar(X₀ ⟶ X₁) = cokernel`, `iShriek(X₀ ⟶ X₁) = X₁`, and open quotient
`jStar(X₀ ⟶ X₁) = X₀`. -/
@[simps iStar iLowerStar iShriek jShriek jStar jLowerStar]
noncomputable def arrow : Recollement C (Fin 2 ⥤ C) C where
  iStar := arrowCokernelFunctor C
  iLowerStar := arrowZeroTarget C
  iShriek := (evaluation (Fin 2) C).obj 1
  jShriek := arrowIdFunctor C
  jStar := (evaluation (Fin 2) C).obj 0
  jLowerStar := arrowZeroSource C
  adjIStarILowerStar := arrowCokernelAdj C
  adjILowerStarIShriek := arrowZeroTargetAdj C
  adjJShriekJStar := arrowIdAdj C
  adjJStarJLowerStar := arrowZeroSourceAdj C
  fullILowerStar := private (arrowZeroTargetFullyFaithful C).full
  faithfulILowerStar := private (arrowZeroTargetFullyFaithful C).faithful
  fullJShriek := private (arrowIdFunctorFullyFaithful C).full
  faithfulJShriek := private (arrowIdFunctorFullyFaithful C).faithful
  fullJLowerStar := private (arrowZeroSourceFullyFaithful C).full
  faithfulJLowerStar := private (arrowZeroSourceFullyFaithful C).faithful
  essImage_iLowerStar_iff_isZero_jStar X := by
    constructor
    · rintro ⟨M, ⟨e⟩⟩
      exact (isZero_zero C).of_iso (((evaluation (Fin 2) C).obj 0).mapIso e.symm)
    · intro hX
      refine ⟨X.obj 1, ⟨ComposableArrows.isoMk₁ (hX.iso (isZero_zero C)).symm (Iso.refl (X.obj 1))
        ((isZero_zero C).eq_of_src _ _)⟩⟩

/-- In `Recollement.arrow C`, `iShriek` preserves finite colimits (in fact is exact). -/
noncomputable instance instPreservesFiniteColimitsArrowIShriek :
    PreservesFiniteColimits (Recollement.arrow C).iShriek := by
  rw [arrow_iShriek]
  infer_instance

/-- In `Recollement.arrow C`, `iShriek` preserves finite limits (in fact is exact). -/
noncomputable instance instPreservesFiniteLimitsArrowIShriek :
    PreservesFiniteLimits (Recollement.arrow C).iShriek := by
  rw [arrow_iShriek]
  infer_instance

/-- In `Recollement.arrow C`, `iShriek` preserves homology (is exact). -/
noncomputable instance instPreservesHomologyArrowIShriek :
    (Recollement.arrow C).iShriek.PreservesHomology :=
  Functor.preservesHomologyOfExact (Recollement.arrow C).iShriek

variable {C}

/-- Whenever `C` has a nonzero object `M`, `(Recollement.arrow C).iStar` is not left exact. -/
theorem not_preservesFiniteLimits_arrow_iStar_of_not_isZero {M : C} (hM : ¬ IsZero M) :
    ¬ PreservesFiniteLimits (Recollement.arrow C).iStar := by
  intro hLim
  have hMonoPres : (Recollement.arrow C).iStar.PreservesMonomorphisms := inferInstance
  let X₀ : Fin 2 ⥤ C := ComposableArrows.mk₁ (0 : (0 : C) ⟶ M)
  let X₁ : Fin 2 ⥤ C := ComposableArrows.mk₁ (𝟙 M)
  let ι : X₀ ⟶ X₁ := ComposableArrows.homMk₁ (0 : (0 : C) ⟶ M) (𝟙 M) rfl
  have hMonoApp : ∀ i : Fin 2, Mono (ι.app i) := fun i ↦ by
    fin_cases i
    · exact ⟨fun {_} _ _ _ ↦ (isZero_zero C).eq_of_tgt _ _⟩
    · exact inferInstanceAs (Mono (𝟙 M))
  have hMonoι : Mono ι := NatTrans.mono_of_mono_app ι
  have hMonoMap : Mono ((Recollement.arrow C).iStar.map ι) := hMonoPres.preserves ι
  have hIdZero : IsZero ((Recollement.arrow C).iStar.obj X₁) := by
    rw [arrow_iStar]
    have hId : IsZero (cokernel (𝟙 M)) := by
      have hπ : cokernel.π (𝟙 M) = 0 := by
        rw [← id_comp (cokernel.π (𝟙 M)), cokernel.condition]
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π (𝟙 M)), hπ, zero_comp, comp_zero]
    exact hId.of_iso (cokernelIsoOfEq (show (𝟙 M : M ⟶ M) = ComposableArrows.map' X₁ 0 1 from rfl))
  have hSrcZero : IsZero ((Recollement.arrow C).iStar.obj X₀) :=
    hIdZero.of_mono ((Recollement.arrow C).iStar.map ι)
  have hMZero : IsZero M := by
    rw [arrow_iStar] at hSrcZero
    have hCokZero : IsZero (cokernel (0 : (0 : C) ⟶ M)) :=
      hSrcZero.of_iso
        (cokernelIsoOfEq (show ComposableArrows.map' X₀ 0 1 = (0 : (0 : C) ⟶ M) from rfl))
    exact hCokZero.of_iso (cokernelZeroIsoTarget (X := M) (Y := (0 : C))).symm
  exact hM hMZero

/-- Whenever `C` has a nonzero object `M`, `Recollement.arrow C` is not a good recollement. -/
theorem not_isGood_arrow_of_not_isZero {M : C} (hM : ¬ IsZero M) :
    ¬ (Recollement.arrow C).IsGood := fun hGood ↦
  not_preservesFiniteLimits_arrow_iStar_of_not_isZero hM hGood.preservesFiniteLimits_iStar

/-- Concrete non-good witness on `Fin 2 ⥤ ModuleCat.{0} ℚ`: `iShriek` is exact while `iStar` is
not left exact. -/
theorem not_preservesFiniteLimits_arrow_iStar_moduleCat_rat :
    ¬ PreservesFiniteLimits (Recollement.arrow (ModuleCat.{0} ℚ)).iStar :=
  not_preservesFiniteLimits_arrow_iStar_of_not_isZero fun h ↦
    not_subsingleton ℚ (ModuleCat.isZero_of_iff_subsingleton.mp h)

/-- Concrete non-good witness on `Fin 2 ⥤ ModuleCat.{0} ℚ`:
`¬ (Recollement.arrow (ModuleCat.{0} ℚ)).IsGood`. -/
theorem not_isGood_arrow_moduleCat_rat :
    ¬ (Recollement.arrow (ModuleCat.{0} ℚ)).IsGood :=
  not_isGood_arrow_of_not_isZero fun h ↦
    not_subsingleton ℚ (ModuleCat.isZero_of_iff_subsingleton.mp h)

end ArrowWitness

end Recollement

end CategoryTheory.Abelian
