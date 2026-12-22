module

public import PaperLib.AlgebraicGeometry.Birational.Contraction
public import PaperLib.AlgebraicGeometry.Normalization.Nagata

import PaperLib.AlgebraicGeometry.Cover.Refinement
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.Valuation.ValuationRing.AdicComplete
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.ValuationRing.Criterion
import TauCeti.RingTheory.Valuation.ValuationRing.Free
import TauCeti.RingTheory.Valuation.ValuationRing.Localization
import TauCeti.RingTheory.Valuation.ValuationRing.NoetherianQuotient
import TauCeti.RingTheory.Valuation.ValuationRing.Overring

/-!
# Desingularizations, Strong Resolutions, and One-Dimensional Curve Resolution

This module formalizes proper birational resolutions of singularities (`IsDesingularization`),
strong resolutions preserving the regular locus (`IsStrongResolution`), and their permanence,
open-subscheme restriction, and Zariski contraction properties at full scheme-theoretic generality
without global integrality, separatedness, or field-base hypotheses. Specializing to locally
Noetherian integral schemes `X` of Krull dimension `topologicalKrullDim X ≤ 1`, we prove the
equivalence between existence of a desingularization (or strong resolution) and finiteness of the
absolute normalization morphism `X.fromNormalization : X.normalization ⟶ X` (Stacks Project,
Tag 0BI4), establish canonical uniqueness of curve desingularizations up to isomorphism over `X`
via Krull–Akizuki and local valuation domination, deduce unconditional finite strong curve
resolution on integral Nagata schemes of dimension at most one, and exhibit nontrivial concrete
witnesses over `ℚ`.

## Main declarations

* `AlgebraicGeometry.IsDesingularization`, `AlgebraicGeometry.isDesingularization_iff`,
  `AlgebraicGeometry.isProper_and_isBirational_and_isRegular_iff`: desingularizations and their
  proper-birational-regular characterization.
* `AlgebraicGeometry.AdmitsDesingularization`, `AlgebraicGeometry.admitsDesingularization_def`,
  `AlgebraicGeometry.admitsDesingularization_iff`: existence of desingularizations.
* `AlgebraicGeometry.IsStrongResolution`, `AlgebraicGeometry.isStrongResolution_iff`,
  `AlgebraicGeometry.isStrongResolution_iff_interior_regularLocus_subset_maxIsoOpen`,
  `AlgebraicGeometry.isStrongResolution_iff_of_isOpen_regularLocus`,
  `AlgebraicGeometry.Scheme.Hom.exceptionalLocus_subset_preimage_compl_regularLocus`: strong
  resolutions of singularities, interior/open regular-locus criteria, and exceptional-locus bounds.
* `AlgebraicGeometry.AdmitsStrongResolution`, `AlgebraicGeometry.admitsStrongResolution_def`,
  `AlgebraicGeometry.admitsStrongResolution_iff`,
  `AlgebraicGeometry.AdmitsStrongResolution.admitsDesingularization`: existence of strong
  resolutions.
* `AlgebraicGeometry.IsStrongResolution.of_isIso`, `AlgebraicGeometry.isDesingularization_id_iff`,
  `AlgebraicGeometry.isStrongResolution_id_iff`,
  `AlgebraicGeometry.IsStrongResolution.isIso_of_isRegular`,
  `AlgebraicGeometry.IsDesingularization.comp`, `AlgebraicGeometry.IsStrongResolution.comp`,
  `AlgebraicGeometry.IsStrongResolution.comp_of_isLocallyNoetherian`: isomorphism invariance,
  identity criteria, regularity rigidity, and composition laws.
* `AlgebraicGeometry.IsDesingularization.morphismRestrict`,
  `AlgebraicGeometry.IsStrongResolution.morphismRestrict`,
  `AlgebraicGeometry.IsBirational.morphismRestrict_of_irreducibleSpace`,
  `AlgebraicGeometry.IsStrongResolution.morphismRestrict_of_subset_regularLocus`: open-subscheme
  restriction of birational morphisms, desingularizations, and strong resolutions.
* `AlgebraicGeometry.IsDesingularization.isIntegral_source`,
  `AlgebraicGeometry.IsDesingularization.toIsContraction`,
  `AlgebraicGeometry.IsDesingularization.isIso_c`,
  `AlgebraicGeometry.IsDesingularization.isIso_of_isFinite`,
  `AlgebraicGeometry.IsDesingularization.isRegular_of_isFinite`: Zariski pushforward, contraction
  property, and finite rigidity on normal integral targets.
* `AlgebraicGeometry.Scheme.isStrongResolution_fromNormalization_of_isFinite`,
  `AlgebraicGeometry.Scheme.liftNormalization_isIso_of_isDesingularization`,
  `AlgebraicGeometry.Scheme.liftNormalizationIso`,
  `AlgebraicGeometry.Scheme.curve_desingularization_tfae`,
  `AlgebraicGeometry.Scheme.admitsStrongResolution_iff_admitsDesingularization`,
  `AlgebraicGeometry.Scheme.admitsDesingularization_iff_isFinite_fromNormalization`,
  `AlgebraicGeometry.Scheme.admitsStrongResolution_iff_isFinite_fromNormalization`,
  `AlgebraicGeometry.Scheme.isFinite_fromNormalization_iff_forall_isN1`,
  `AlgebraicGeometry.Scheme.isFinite_fromNormalization_iff_forall_finite_integralClosure`,
  `AlgebraicGeometry.IsNagataScheme.isStrongResolution_fromNormalization`,
  `AlgebraicGeometry.IsNagataScheme.admitsStrongResolution_of_topologicalKrullDim_le_one`:
  Stacks Tag 0BI4 equivalence, canonical isomorphism with absolute normalization, and unconditional
  strong resolution of one-dimensional integral Nagata curves.
* `AlgebraicGeometry.not_isRegular_spec_nodeAlgebra_rat`,
  `AlgebraicGeometry.not_isDesingularization_id_spec_nodeAlgebra_rat`,
  `AlgebraicGeometry.isStrongResolution_fromNormalization_spec_cuspidalSubalgebraRat`,
  `AlgebraicGeometry.not_isDesingularization_affineLinePuncturedRatι`,
  `AlgebraicGeometry.exists_nontrivial_admitsStrongResolution_not_isRegular`,
  `AlgebraicGeometry.exists_nontrivial_isBirational_isRegular_not_isDesingularization`:
  nontrivial concrete witnesses over `ℚ`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MorphismProperty TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Polynomial

namespace AlgebraicGeometry

/-! ### 1. Desingularizations and Strong Resolutions of Singularities -/

section Definitions

variable {Y X : Scheme.{u}}

/-- A *desingularization* (or *resolution of singularities*) of a scheme `X` is a proper birational
morphism (modification) `f : Y ⟶ X` whose source `Y` is a regular scheme. -/
class IsDesingularization (f : Y ⟶ X) : Prop extends IsModification f where
  /-- The source scheme of a desingularization is regular. -/
  isRegular_source : IsRegular Y := by infer_instance

attribute [instance] IsDesingularization.isRegular_source

/-- A morphism `f : Y ⟶ X` is a desingularization if and only if it is a modification with
regular source `Y`. -/
@[simp, grind =]
theorem isDesingularization_iff (f : Y ⟶ X) :
    IsDesingularization f ↔ IsModification f ∧ IsRegular Y :=
  ⟨fun h ↦ ⟨h.toIsModification, h.isRegular_source⟩,
    fun ⟨hm, hr⟩ ↦ { toIsModification := hm, isRegular_source := hr }⟩

/-- Bridge characterization between `IsProper f ∧ IsBirational f ∧ IsRegular Y` and
`IsDesingularization f`. -/
theorem isProper_and_isBirational_and_isRegular_iff (f : Y ⟶ X) :
    IsProper f ∧ IsBirational f ∧ IsRegular Y ↔ IsDesingularization f := by
  rw [isDesingularization_iff, isModification_iff_isProper_and_isBirational, and_assoc]

/-- Constructor for `IsDesingularization f` from `[IsProper f]`, `[IsBirational f]`, and
`[IsRegular Y]`. -/
theorem IsBirational.isDesingularization (f : Y ⟶ X) [IsProper f] [IsBirational f] [IsRegular Y] :
    IsDesingularization f :=
  (isProper_and_isBirational_and_isRegular_iff f).mp ⟨inferInstance, inferInstance, inferInstance⟩

/-- A scheme `X` *admits a desingularization* if there exists a scheme `Y` and a desingularization
`f : Y ⟶ X` (whose source `Y` is regular by `IsDesingularization.isRegular_source`). -/
def AdmitsDesingularization (X : Scheme.{u}) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsDesingularization f

/-- Definitional unfolding of `AdmitsDesingularization`. -/
theorem admitsDesingularization_def (X : Scheme.{u}) :
    AdmitsDesingularization X = ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsDesingularization f := rfl

/-- A scheme `X` admits a desingularization if and only if there exists a scheme `Y` and a
desingularization `f : Y ⟶ X`. -/
@[grind =]
theorem admitsDesingularization_iff {X : Scheme.{u}} :
    AdmitsDesingularization X ↔ ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsDesingularization f := Iff.rfl

/-- Any desingularization `f : Y ⟶ X` witnesses `AdmitsDesingularization X`. -/
theorem IsDesingularization.admitsDesingularization (f : Y ⟶ X) [hf : IsDesingularization f] :
    AdmitsDesingularization X := ⟨Y, f, hf⟩

/-- A *strong resolution of singularities* of a scheme `X` is a desingularization `f : Y ⟶ X`
that restricts to an isomorphism `f ∣_ U : f ⁻¹ᵁ U ⟶ U` over every open subscheme `U ⊆ X`
contained in `X.regularLocus`. -/
class IsStrongResolution (f : Y ⟶ X) : Prop extends IsDesingularization f where
  /-- Restriction to an isomorphism over every open subscheme contained in `X.regularLocus`. -/
  isIso_morphismRestrict_of_subset_regularLocus :
    ∀ (U : X.Opens), (U : Set X) ⊆ X.regularLocus → IsIso (f ∣_ U)

/-- A morphism `f : Y ⟶ X` is a strong resolution of singularities if and only if it is a
desingularization restricting to an isomorphism over every open subscheme contained in
`X.regularLocus`. -/
@[grind =]
theorem isStrongResolution_iff (f : Y ⟶ X) :
    IsStrongResolution f ↔
      IsDesingularization f ∧ ∀ U : X.Opens, (U : Set X) ⊆ X.regularLocus → IsIso (f ∣_ U) :=
  ⟨fun h ↦ ⟨h.toIsDesingularization, h.isIso_morphismRestrict_of_subset_regularLocus⟩,
    fun ⟨hd, hreg⟩ ↦
      { toIsDesingularization := hd, isIso_morphismRestrict_of_subset_regularLocus := hreg }⟩

/-- An open subscheme contained in `X.regularLocus` lies inside `f.maxIsoOpen` whenever `f` is a
strong resolution of `X`. -/
theorem IsStrongResolution.le_maxIsoOpen_of_subset_regularLocus (f : Y ⟶ X) [IsStrongResolution f]
    {U : X.Opens} (hU : (U : Set X) ⊆ X.regularLocus) : U ≤ f.maxIsoOpen :=
  f.le_maxIsoOpen_iff.mpr (IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus U hU)

/-- For a strong resolution `f : Y ⟶ X`, `interior X.regularLocus ⊆ (f.maxIsoOpen : Set X)`. -/
theorem IsStrongResolution.interior_regularLocus_subset_maxIsoOpen (f : Y ⟶ X)
    [IsStrongResolution f] : interior X.regularLocus ⊆ (f.maxIsoOpen : Set X) :=
  IsStrongResolution.le_maxIsoOpen_of_subset_regularLocus f
    (U := ⟨interior X.regularLocus, isOpen_interior⟩) interior_subset

/-- A morphism `f : Y ⟶ X` is a strong resolution of singularities if and only if it is a
desingularization satisfying `interior X.regularLocus ⊆ (f.maxIsoOpen : Set X)`. -/
theorem isStrongResolution_iff_interior_regularLocus_subset_maxIsoOpen (f : Y ⟶ X) :
    IsStrongResolution f ↔
      IsDesingularization f ∧ interior X.regularLocus ⊆ (f.maxIsoOpen : Set X) := by
  rw [isStrongResolution_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h U hU ↦ ?_⟩
  · exact f.le_maxIsoOpen_iff.mpr (h ⟨interior X.regularLocus, isOpen_interior⟩ interior_subset)
  · exact f.le_maxIsoOpen_iff.mp ((interior_maximal hU U.isOpen).trans h)

/-- When `X.regularLocus` is open in `X`, a morphism `f : Y ⟶ X` is a strong resolution of `X` if
and only if `f` is a desingularization restricting to an isomorphism over `X.regularLocus`. -/
theorem isStrongResolution_iff_of_isOpen_regularLocus (f : Y ⟶ X) (hopen : IsOpen X.regularLocus) :
    IsStrongResolution f ↔
      IsDesingularization f ∧ IsIso (f ∣_ (⟨X.regularLocus, hopen⟩ : X.Opens)) := by
  rw [isStrongResolution_iff_interior_regularLocus_subset_maxIsoOpen, hopen.interior_eq,
    ← f.le_maxIsoOpen_iff (U := ⟨X.regularLocus, hopen⟩)]
  rfl

/-- For any strong resolution `f : Y ⟶ X`, `f.exceptionalLocus` is disjoint from
`f ⁻¹' (interior X.regularLocus)`: `f.exceptionalLocus ⊆ f ⁻¹' (interior X.regularLocus)ᶜ`. -/
theorem Scheme.Hom.exceptionalLocus_subset_preimage_compl_interior_regularLocus
    (f : Y ⟶ X) [IsStrongResolution f] :
    f.exceptionalLocus ⊆ f ⁻¹' (interior X.regularLocus)ᶜ := by
  rw [f.exceptionalLocus_eq_preimage_compl]
  exact Set.preimage_mono (Set.compl_subset_compl.mpr
    (IsStrongResolution.interior_regularLocus_subset_maxIsoOpen f))

/-- When `X.regularLocus` is open in `X` and `f : Y ⟶ X` is a strong resolution of `X`, the
exceptional locus of `f` lies over `X \ X.regularLocus`:
`f.exceptionalLocus ⊆ f ⁻¹' X.regularLocusᶜ`. -/
theorem Scheme.Hom.exceptionalLocus_subset_preimage_compl_regularLocus
    (f : Y ⟶ X) [IsStrongResolution f] (hopen : IsOpen X.regularLocus) :
    f.exceptionalLocus ⊆ f ⁻¹' X.regularLocusᶜ := by
  simpa only [hopen.interior_eq] using
    f.exceptionalLocus_subset_preimage_compl_interior_regularLocus

/-- A scheme `X` *admits a strong resolution of singularities* if there exists a scheme `Y` and a
strong resolution `f : Y ⟶ X`. -/
def AdmitsStrongResolution (X : Scheme.{u}) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsStrongResolution f

/-- Definitional unfolding of `AdmitsStrongResolution`. -/
theorem admitsStrongResolution_def (X : Scheme.{u}) :
    AdmitsStrongResolution X = ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsStrongResolution f := rfl

/-- A scheme `X` admits a strong resolution of singularities if and only if there exists a scheme
`Y` and a strong resolution `f : Y ⟶ X`. -/
@[grind =]
theorem admitsStrongResolution_iff {X : Scheme.{u}} :
    AdmitsStrongResolution X ↔ ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsStrongResolution f := Iff.rfl

/-- Any strong resolution `f : Y ⟶ X` witnesses `AdmitsStrongResolution X`. -/
theorem IsStrongResolution.admitsStrongResolution (f : Y ⟶ X) [hf : IsStrongResolution f] :
    AdmitsStrongResolution X := ⟨Y, f, hf⟩

/-- Every scheme admitting a strong resolution of singularities admits a desingularization. -/
theorem AdmitsStrongResolution.admitsDesingularization {X : Scheme.{u}}
    (h : AdmitsStrongResolution X) : AdmitsDesingularization X :=
  let ⟨Y, f, hf⟩ := h; ⟨Y, f, hf.toIsDesingularization⟩

end Definitions

/-! ### 2. Permanence, Open-Subscheme Restriction, and Contraction Properties -/

section Permanence

variable {Z Y X : Scheme.{u}}

/-- Isomorphism invariance of regularity: if `Y` is a regular scheme and `f : Y ⟶ X` is an
isomorphism of schemes, then `X` is a regular scheme. -/
theorem IsStrongResolution.isRegular_of_isIso (f : Y ⟶ X) [IsRegular Y] [IsIso f] : IsRegular X :=
  IsRegular.of_isOpenImmersion (inv f)

/-- Every isomorphism `f : Y ⟶ X` out of a regular scheme `Y` is a strong resolution of `X`. -/
theorem IsStrongResolution.of_isIso (f : Y ⟶ X) [IsRegular Y] [IsIso f] : IsStrongResolution f where
  isRegular_source := inferInstance
  isIso_morphismRestrict_of_subset_regularLocus _ _ := inferInstance

/-- Every isomorphism `f : Y ⟶ X` out of a regular scheme `Y` is a desingularization of `X`. -/
theorem IsDesingularization.of_isIso (f : Y ⟶ X) [IsRegular Y] [IsIso f] :
    IsDesingularization f := (IsStrongResolution.of_isIso f).toIsDesingularization

/-- `𝟙 X : X ⟶ X` is a desingularization of `X` if and only if `X` is a regular scheme. -/
@[grind =]
theorem isDesingularization_id_iff (X : Scheme.{u}) : IsDesingularization (𝟙 X) ↔ IsRegular X :=
  ⟨fun h ↦ h.isRegular_source, fun _ ↦ IsDesingularization.of_isIso (𝟙 X)⟩

/-- `𝟙 X : X ⟶ X` is a strong resolution of `X` if and only if `X` is a regular scheme. -/
@[grind =]
theorem isStrongResolution_id_iff (X : Scheme.{u}) : IsStrongResolution (𝟙 X) ↔ IsRegular X :=
  ⟨fun h ↦ h.isRegular_source, fun _ ↦ IsStrongResolution.of_isIso (𝟙 X)⟩

/-- Every regular scheme admits a strong resolution of singularities (namely `𝟙 X`). -/
theorem AdmitsStrongResolution.of_isRegular (X : Scheme.{u}) [IsRegular X] :
    AdmitsStrongResolution X := ⟨X, 𝟙 X, IsStrongResolution.of_isIso (𝟙 X)⟩

/-- Every regular scheme admits a desingularization (namely `𝟙 X`). -/
theorem AdmitsDesingularization.of_isRegular (X : Scheme.{u}) [IsRegular X] :
    AdmitsDesingularization X := (AdmitsStrongResolution.of_isRegular X).admitsDesingularization

/-- Every strong resolution `f : Y ⟶ X` of a regular scheme `X` is an isomorphism of schemes. -/
theorem IsStrongResolution.isIso_of_isRegular (f : Y ⟶ X) [IsRegular X] [IsStrongResolution f] :
    IsIso f :=
  f.maxIsoOpen_eq_top_iff.mp <| top_le_iff.mp <|
    IsStrongResolution.le_maxIsoOpen_of_subset_regularLocus f
      (by simp [Scheme.regularLocus_eq_univ])

namespace IsDesingularization

/-- Composition of a desingularization `g : Z ⟶ Y` with any modification `f : Y ⟶ X` yields a
desingularization `g ≫ f : Z ⟶ X`. -/
instance comp (g : Z ⟶ Y) (f : Y ⟶ X) [IsDesingularization g]
    [IsModification f] : IsDesingularization (g ≫ f) where
  isRegular_source := inferInstance

end IsDesingularization

/-- If `g : Z ⟶ Y` is a strong resolution of a regular scheme `Y` and `f : Y ⟶ X` is a
modification restricting to an isomorphism over every open subscheme contained in `X.regularLocus`,
then `g ≫ f : Z ⟶ X` is a strong resolution of `X`. -/
theorem IsStrongResolution.comp_of_isRegular (g : Z ⟶ Y) (f : Y ⟶ X) [IsStrongResolution g]
    [IsRegular Y] [IsModification f]
    (hf : ∀ U : X.Opens, (U : Set X) ⊆ X.regularLocus → IsIso (f ∣_ U)) :
    IsStrongResolution (g ≫ f) where
  isIso_morphismRestrict_of_subset_regularLocus U hU := by
    have hg : IsIso g := IsStrongResolution.isIso_of_isRegular g
    have hgU : IsIso (g ∣_ f ⁻¹ᵁ U) := (MorphismProperty.isomorphisms.iff _).mp
      (IsZariskiLocalAtTarget.restrict ((MorphismProperty.isomorphisms.iff _).mpr hg) (f ⁻¹ᵁ U))
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hgU (hf U hU)

namespace IsStrongResolution

/-- Composition of two strong resolutions `g : Z ⟶ Y` and `f : Y ⟶ X` is a strong resolution. -/
instance comp (g : Z ⟶ Y) (f : Y ⟶ X) [IsStrongResolution g]
    [IsStrongResolution f] : IsStrongResolution (g ≫ f) :=
  IsStrongResolution.comp_of_isRegular g f
    IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus

end IsStrongResolution

/-- If `X` is locally Noetherian, `g : Z ⟶ Y` is a strong resolution of `Y`, and `f : Y ⟶ X` is a
modification restricting to an isomorphism over every open subscheme `U ⊆ X` contained in
`X.regularLocus`, then `g ≫ f : Z ⟶ X` is a strong resolution of `X`. -/
theorem IsStrongResolution.comp_of_isLocallyNoetherian [IsLocallyNoetherian X]
    (g : Z ⟶ Y) (f : Y ⟶ X) [IsStrongResolution g] [IsModification f]
    (hf : ∀ U : X.Opens, (U : Set X) ⊆ X.regularLocus → IsIso (f ∣_ U)) :
    IsStrongResolution (g ≫ f) where
  isIso_morphismRestrict_of_subset_regularLocus U hU := by
    have hfU : IsIso (f ∣_ U) := hf U hU
    have : IsRegular (U : Scheme.{u}) := (X.isRegular_opens_iff_subset_regularLocus U).mpr hU
    have hregPre : IsRegular (f ⁻¹ᵁ U : Scheme.{u}) := IsRegular.of_isOpenImmersion (f ∣_ U)
    have hpre_sub : ((f ⁻¹ᵁ U : Y.Opens) : Set Y) ⊆ Y.regularLocus := fun y hy ↦ by
      let y' : (f ⁻¹ᵁ U : Scheme.{u}) := ⟨y, hy⟩
      have hyY := (isRegularLocalRing_stalk_iff_of_isOpenImmersion (f ⁻¹ᵁ U).ι y').mpr
        (hregPre.isRegularLocalRing_stalk y')
      rw [Scheme.Opens.ι_apply] at hyY
      exact Scheme.mem_regularLocus.mpr hyY
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso'
      (IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus (f ⁻¹ᵁ U) hpre_sub) hfU

/-! #### Open-subscheme restriction -/

/-- Restricting a desingularization `f : Y ⟶ X` to an open subscheme `W : X.Opens` over which
`f ∣_ W` is birational yields a desingularization of `W`. -/
theorem IsDesingularization.morphismRestrict (f : Y ⟶ X) (W : X.Opens) [IsDesingularization f]
    [IsBirational (f ∣_ W)] : IsDesingularization (f ∣_ W) :=
  IsBirational.isDesingularization (f ∣_ W)

/-- Restricting a strong resolution `f : Y ⟶ X` to an open subscheme `W : X.Opens` over which
`f ∣_ W` is birational yields a strong resolution of `W`. -/
theorem IsStrongResolution.morphismRestrict (f : Y ⟶ X) (W : X.Opens) [IsStrongResolution f]
    [IsBirational (f ∣_ W)] : IsStrongResolution (f ∣_ W) where
  toIsDesingularization := IsDesingularization.morphismRestrict f W
  isIso_morphismRestrict_of_subset_regularLocus V hV := by
    let V' : X.Opens := W.ι ''ᵁ V
    have hV'_sub : (V' : Set X) ⊆ X.regularLocus := by
      rintro _ ⟨v, hv, rfl⟩
      exact Scheme.mem_regularLocus.mpr
        ((isRegularLocalRing_stalk_iff_of_isOpenImmersion W.ι v).mpr
          (Scheme.mem_regularLocus.mp (hV hv)))
    have hfV' :=
      IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus (f := f) V' hV'_sub
    exact (MorphismProperty.isomorphisms.iff _).mp
      (((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictRestrict f W V)).mpr ((MorphismProperty.isomorphisms.iff _).mpr hfV'))

namespace IsBirational

/-- On an irreducible scheme `X`, the restriction `f ∣_ W` of any birational morphism `f : Y ⟶ X`
over a nonempty open subscheme `W ⊆ X` is automatically birational. -/
instance morphismRestrict_of_irreducibleSpace [IrreducibleSpace X] (f : Y ⟶ X)
    [hf : IsBirational f] (W : X.Opens) [Nonempty W] : IsBirational (f ∣_ W) where
  exists_isIso_morphismRestrict := by
    obtain ⟨U, hU, hfU, hiso⟩ := hf.exists_isIso_morphismRestrict
    let V : (W : Scheme.{u}).Opens := W.ι ⁻¹ᵁ U
    have himg : W.ι ''ᵁ V = U ⊓ W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨x, hxW, hxU⟩ := hU.inter_open_nonempty (W : Set X) W.isOpen ⟨w.val, w.property⟩
    have : IrreducibleSpace W := W.ι.isOpenEmbedding.irreducibleSpace
    have hdV : Dense (V : Set W) := V.isOpen.dense ⟨⟨x, hxW⟩, hxU⟩
    obtain ⟨y₀⟩ := (inferInstance : Nonempty (f ⁻¹ᵁ W))
    obtain ⟨y, hyW, hyU⟩ :=
      hfU.inter_open_nonempty (f ⁻¹ᵁ W : Set Y) (f ⁻¹ᵁ W).isOpen ⟨y₀.val, y₀.property⟩
    let y' : (f ⁻¹ᵁ W : Scheme.{u}) := ⟨y, hyW⟩
    have hy'V : y' ∈ (f ∣_ W) ⁻¹ᵁ V := by
      change ((f ∣_ W) ≫ W.ι) y' ∈ U
      rw [morphismRestrict_ι, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
      exact hyU
    have : IrreducibleSpace Y := (IsBirational.birational f).irreducibleSpace
    have : IrreducibleSpace (f ⁻¹ᵁ W) := (f ⁻¹ᵁ W).ι.isOpenEmbedding.irreducibleSpace
    have hisoUW : IsIso (f ∣_ (U ⊓ W)) :=
      IsZariskiLocalAtTarget.restrict_of_le (.isomorphisms Scheme) hiso inf_le_left
    exact ⟨V, hdV, ((f ∣_ W) ⁻¹ᵁ V).isOpen.dense ⟨y', hy'V⟩,
      (MorphismProperty.isomorphisms.iff _).mp
        (((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
          (morphismRestrictRestrict f W V ≪≫ morphismRestrictEq f himg)).mpr
          ((MorphismProperty.isomorphisms.iff _).mpr hisoUW))⟩

end IsBirational

/-- For a strong resolution `f : Y ⟶ X` and an open subscheme `W : X.Opens` contained in
`X.regularLocus`, `f ∣_ W` is an isomorphism and hence birational. -/
theorem IsStrongResolution.isBirational_morphismRestrict_of_subset_regularLocus (f : Y ⟶ X)
    [IsStrongResolution f] {W : X.Opens} (hW : (W : Set X) ⊆ X.regularLocus) :
    IsBirational (f ∣_ W) :=
  have := IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus (f := f) W hW
  inferInstance

namespace IsDesingularization

/-- On an irreducible scheme `X`, restricting a desingularization `f : Y ⟶ X` to any nonempty open
subscheme `W : X.Opens` yields a desingularization of `W`. -/
instance morphismRestrict_of_irreducibleSpace [IrreducibleSpace X]
    (f : Y ⟶ X) [IsDesingularization f] (W : X.Opens) [Nonempty W] :
    IsDesingularization (f ∣_ W) :=
  IsDesingularization.morphismRestrict f W

end IsDesingularization

namespace IsStrongResolution

/-- On an irreducible scheme `X`, restricting a strong resolution `f : Y ⟶ X` to any nonempty open
subscheme `W : X.Opens` yields a strong resolution of `W`. -/
instance morphismRestrict_of_irreducibleSpace [IrreducibleSpace X]
    (f : Y ⟶ X) [IsStrongResolution f] (W : X.Opens) [Nonempty W] :
    IsStrongResolution (f ∣_ W) :=
  IsStrongResolution.morphismRestrict f W

end IsStrongResolution

/-- Restricting a strong resolution `f : Y ⟶ X` to any open subscheme `W : X.Opens` contained in
`X.regularLocus` yields a strong resolution of `W` (which is in fact an isomorphism). -/
theorem IsStrongResolution.morphismRestrict_of_subset_regularLocus (f : Y ⟶ X)
    [IsStrongResolution f] {W : X.Opens} (hW : (W : Set X) ⊆ X.regularLocus) :
    IsStrongResolution (f ∣_ W) :=
  have := IsStrongResolution.isBirational_morphismRestrict_of_subset_regularLocus f hW
  IsStrongResolution.morphismRestrict f W

/-! #### Contraction and finite-rigidity properties on normal integral targets -/

/-- The source `Y` of any desingularization `f : Y ⟶ X` of an irreducible scheme `X` is an integral
scheme: `Y` is irreducible by birational invariance and reduced because all its stalks are regular
local rings (hence domains). -/
theorem IsDesingularization.isIntegral_source [IrreducibleSpace X] (f : Y ⟶ X)
    [IsDesingularization f] : IsIntegral Y := by
  have : IrreducibleSpace Y := (IsModification.birational f).irreducibleSpace
  have : IsReduced Y := Scheme.isReduced_of_regularLocus_eq_univ Y.regularLocus_eq_univ
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

namespace IsDesingularization

/-- Every desingularization `f : Y ⟶ X` of a normal integral scheme `X` is a contraction. -/
instance (priority := 100) toIsContraction [IsIntegral X] [IsNormalScheme X]
    (f : Y ⟶ X) [IsDesingularization f] : IsContraction f :=
  have := IsDesingularization.isIntegral_source f; inferInstance

/-- On a normal integral scheme `X`, `f.c : 𝒪_X ⟶ f_* 𝒪_Y` is an isomorphism for any
desingularization `f : Y ⟶ X`. -/
instance isIso_c [IsIntegral X] [IsNormalScheme X] (f : Y ⟶ X)
    [IsDesingularization f] : IsIso f.c :=
  (IsDesingularization.toIsContraction f).isIso_c

end IsDesingularization

/-- Any finite desingularization `f : Y ⟶ X` of a normal integral scheme `X` is an isomorphism of
schemes (`TauCeti.AlgebraicGeometry.IsModification.isIso_of_isFinite`). -/
theorem IsDesingularization.isIso_of_isFinite [IsIntegral X] [IsNormalScheme X] (f : Y ⟶ X)
    [IsDesingularization f] [IsFinite f] : IsIso f :=
  have : IsIntegral Y := IsDesingularization.isIntegral_source f
  IsModification.isIso_of_isFinite f

/-- If a normal integral scheme `X` admits a finite desingularization `f : Y ⟶ X`, then `X` is
already a regular scheme. -/
theorem IsDesingularization.isRegular_of_isFinite [IsIntegral X] [IsNormalScheme X] (f : Y ⟶ X)
    [IsDesingularization f] [IsFinite f] : IsRegular X :=
  have := IsDesingularization.isIso_of_isFinite f
  IsStrongResolution.isRegular_of_isIso f

end Permanence

/-! ### 3. Curve Desingularization and Finiteness of Normalization (Stacks Tag 0BI4) -/

section CurveResolution

private lemma topologicalKrullDim_le_of_isIntegralHom {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsIntegralHom f] : topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
  refine iSup_le fun y ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hfyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
  have hU' : IsAffineOpen U := hU
  let V : Y.Opens := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU'.preimage f
  let _ : Algebra Γ(X, U) Γ(Y, V) := (f.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(X, U) Γ(Y, V) := ⟨f.isIntegral_app U hU'⟩
  let yV : (V : Scheme.{u}) := ⟨y, hfyU⟩
  have h1 : (Order.coheight y : WithBot ℕ∞) ≤ topologicalKrullDim (V : Scheme.{u}) := by
    have hc : Order.coheight (V.ι yV) = Order.coheight yV := coheight_eq_of_isOpenImmersion V.ι
    rw [Scheme.Opens.ι_apply] at hc
    exact hc ▸ TauCeti.coheight_le_topologicalKrullDim yV
  have h2 : topologicalKrullDim (V : Scheme.{u}) = ringKrullDim Γ(Y, V) :=
    hV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
  have h3 : ringKrullDim Γ(X, U) = topologicalKrullDim (U : Scheme.{u}) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
      hU'.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm
  exact h1.trans (h2.le.trans (TauCeti.ringKrullDim_le_of_isIntegral.trans
    (h3.le.trans (Scheme.Opens.ι U).isOpenEmbedding.isInducing.topologicalKrullDim_le)))

/-- **Krull–Akizuki Noetherianity of Curve Normalization**: if `X` is a locally Noetherian integral
scheme with `topologicalKrullDim X ≤ 1`, then its absolute normalization `X.normalization` is
locally Noetherian (even without assuming `IsFinite X.fromNormalization`). -/
theorem Scheme.isLocallyNoetherian_normalization_of_topologicalKrullDim_le_one
    (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1) :
    IsLocallyNoetherian X.normalization := by
  let fS : X.affineOpens → X.normalization.affineOpens :=
    fun U ↦ ⟨X.fromNormalization ⁻¹ᵁ U.val, U.property.preimage X.fromNormalization⟩
  have hcov : (⨆ U : X.affineOpens, (fS U : X.normalization.Opens)) = ⊤ := by
    rw [eq_top_iff]; intro z _
    obtain ⟨_, ⟨U, hU, rfl⟩, hfzU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (X.fromNormalization z)) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hfzU⟩
  refine isLocallyNoetherian_of_affine_cover hcov fun U ↦ ?_
  by_cases hne : Nonempty U.val
  · have hU' : IsAffineOpen U.val := U.property
    have : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
    have : IsDomain Γ(X, U.val) :=
      (affine_isIntegral_iff Γ(X, U.val)).mp (isIntegral_of_isOpenImmersion hU'.fromSpec)
    have hdimU : ringKrullDim Γ(X, U.val) ≤ 1 := by
      have h1 : ringKrullDim Γ(X, U.val) = topologicalKrullDim (U.val : Scheme.{u}) :=
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
          hU'.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm
      exact h1.le.trans
        ((Scheme.Opens.ι U.val).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hX)
    have : Ring.KrullDimLE 1 Γ(X, U.val) := Ring.krullDimLE_iff.mpr hdimU
    have : IsFractionRing Γ(X, U.val) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X U.val hU'
    have : IsNoetherianRing (integralClosure Γ(X, U.val) X.functionField) :=
      TauCeti.integralClosure.isNoetherianRing X.functionField
    exact isNoetherianRing_of_ringEquiv _ (X.normalizationSectionRingEquiv hU').symm
  · have hUbot : U.val = ⊥ := eq_bot_iff.mpr fun x hx ↦ (hne ⟨⟨x, hx⟩⟩).elim
    have hbot : (fS U).val = ⊥ := by dsimp only [fS]; rw [hUbot, Scheme.Hom.preimage_bot]
    have : Subsingleton Γ(X.normalization, (fS U).val) := hbot ▸ inferInstance
    infer_instance

/-- **Regularity of Curve Normalization without Finiteness**: if `X` is a locally Noetherian
integral scheme with `topologicalKrullDim X ≤ 1`, then `X.normalization` is a regular scheme. -/
theorem Scheme.isRegular_normalization_of_topologicalKrullDim_le_one
    (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1) :
    IsRegular X.normalization := by
  have := X.isLocallyNoetherian_normalization_of_topologicalKrullDim_le_one hX
  exact IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one
    ((topologicalKrullDim_le_of_isIntegralHom X.fromNormalization).trans hX)

private lemma isIso_stalkMap_of_isModification_of_isRegular_le_one
    {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z] [IsRegular Z]
    (hZ : topologicalKrullDim Z ≤ 1) (h : Y ⟶ Z) [IsModification h] (y : Y) :
    IsIso (h.stalkMap y) := by
  let z := h y
  have hdimZ : ringKrullDim (Z.presheaf.stalk z) ≤ 1 := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact (TauCeti.coheight_le_topologicalKrullDim z).trans hZ
  have : ValuationRing (Z.presheaf.stalk z) :=
    TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one hdimZ
  let _ : Algebra (Z.presheaf.stalk z) (Y.presheaf.stalk y) := (h.stalkMap y).hom.toAlgebra
  let _ : Algebra Z.functionField Y.functionField := h.functionFieldMap.hom.toAlgebra
  have : IsLocalHom (algebraMap (Z.presheaf.stalk z) (Y.presheaf.stalk y)) := by
    rw [RingHom.algebraMap_toAlgebra]; infer_instance
  have hcomm : (algebraMap (Y.presheaf.stalk y) Y.functionField).comp
      (algebraMap (Z.presheaf.stalk z) (Y.presheaf.stalk y)) =
      (algebraMap Z.functionField Y.functionField).comp
        (algebraMap (Z.presheaf.stalk z) Z.functionField) := by
    ext a; exact (h.functionFieldMap_algebraMap_stalk y a).symm
  have hinj : Function.Injective (h.stalkMap y) := fun a b hab ↦ by
    have ha := h.functionFieldMap_algebraMap_stalk y a
    have hb := h.functionFieldMap_algebraMap_stalk y b
    rw [hab] at ha
    exact IsFractionRing.injective (Z.presheaf.stalk z) Z.functionField
      ((ConcreteCategory.bijective_of_isIso h.functionFieldMap).1 (ha.trans hb.symm))
  refine (ConcreteCategory.isIso_iff_bijective (h.stalkMap y)).mpr ⟨hinj, fun b ↦ ?_⟩
  let x : Z.functionField :=
    (IsBirational.functionFieldRingEquiv h).symm (algebraMap (Y.presheaf.stalk y) Y.functionField b)
  have hx : IsLocalization.IsInteger (Y.presheaf.stalk y)
      (algebraMap Z.functionField Y.functionField x) :=
    ⟨b, (IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply h _).symm⟩
  obtain ⟨a, ha⟩ := TauCeti.ValuationRing.isInteger_of_isInteger_algebraMap
    (R := Z.presheaf.stalk z) (S := Y.presheaf.stalk y)
    (K := Z.functionField) (L := Y.functionField)
    (IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField) hcomm hx
  refine ⟨a, IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField ?_⟩
  rw [← h.functionFieldMap_algebraMap_stalk y a, ha]
  exact IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply h _

private lemma isIso_of_isModification_of_isRegular_of_topologicalKrullDim_le_one
    {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z] [IsRegular Z]
    (hZ : topologicalKrullDim Z ≤ 1) (h : Y ⟶ Z) [IsModification h] :
    IsIso h := by
  have hstalk := isIso_stalkMap_of_isModification_of_isRegular_le_one hZ h
  have hinj_base : Function.Injective h := fun y₁ y₂ hy ↦ by
    have : IsIso (h.stalkMap y₁) := hstalk y₁
    have : IsIso (h.stalkMap y₂) := hstalk y₂
    have hy₂ : h y₂ = h y₁ := hy.symm
    let σ : Z.presheaf.stalk (h y₁) ⟶ Z.presheaf.stalk (h y₂) :=
      Z.presheaf.stalkSpecializes (specializes_of_eq hy₂)
    let σ' : Z.presheaf.stalk (h y₂) ⟶ Z.presheaf.stalk (h y₁) :=
      Z.presheaf.stalkSpecializes (specializes_of_eq hy₂.symm)
    let e : Y.presheaf.stalk y₂ ⟶ Y.presheaf.stalk y₁ :=
      inv (h.stalkMap y₂) ≫ σ' ≫ h.stalkMap y₁
    have : IsIso σ' := ⟨⟨σ, by simp [σ, σ'], by simp [σ, σ']⟩⟩
    have : IsIso e := by dsimp [e]; infer_instance
    have : IsLocalHom e.hom := isLocalHom_of_isIso e
    have hl_over : Y.fromSpecStalk y₁ ≫ h = (Spec.map e ≫ Y.fromSpecStalk y₂) ≫ h := by
      rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
        ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc]
      have he : h.stalkMap y₂ ≫ e = σ' ≫ h.stalkMap y₁ := by dsimp [e]; rw [IsIso.hom_inv_id_assoc]
      rw [he, Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    let g₁ := Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ y₁))
    let g₂ := Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ y₂))
    let ι : Spec Y.functionField ⟶ Spec (Y.presheaf.stalk y₁) := Spec.map g₁
    have : IsDominant ι := ⟨RingHom.denseRange_comap_of_injective _
      (IsFractionRing.injective (Y.presheaf.stalk y₁) Y.functionField)⟩
    have hl_gen : ι ≫ Y.fromSpecStalk y₁ = ι ≫ (Spec.map e ≫ Y.fromSpecStalk y₂) := by
      have hg₁ := Y.SpecMap_stalkSpecializes_fromSpecStalk
        ((genericPoint_spec Y).specializes (Set.mem_univ y₁))
      have hg₂ := Y.SpecMap_stalkSpecializes_fromSpecStalk
        ((genericPoint_spec Y).specializes (Set.mem_univ y₂))
      have hgen_eq : e ≫ g₁ = g₂ := by
        dsimp only [e]; rw [Category.assoc, Category.assoc, IsIso.inv_comp_eq]; ext a
        change (σ' ≫ h.stalkMap y₁ ≫ g₁) a = (h.stalkMap y₂ ≫ g₂) a
        have h1 := (h.functionFieldMap_algebraMap_stalk y₁ (σ' a)).symm
        have h2 := (h.functionFieldMap_algebraMap_stalk y₂ a).symm
        have hcomp := TopCat.Presheaf.stalkSpecializes_comp Z.presheaf
          ((genericPoint_spec Z).specializes (Set.mem_univ (h y₁))) (specializes_of_eq hy₂.symm)
        exact h1.trans ((congrArg h.functionFieldMap.hom congr($hcomp a)).trans h2.symm)
      dsimp only [ι]; rw [hg₁, ← Category.assoc, ← Spec.map_comp, hgen_eq, hg₂]
    have : IsReduced (Spec (Y.presheaf.stalk y₁)) := by
      have : _root_.IsReduced (Y.presheaf.stalk y₁) := inferInstance; infer_instance
    exact Scheme.eq_of_fromSpecStalk_eq_specMap_comp (CommRingCat.Hom.hom e)
      (ext_of_isDominant_of_isSeparated h hl_over ι hl_gen)
  exact (isIso_iff_isIso_stalkMap h).mpr
    ⟨(TopCat.isIso_iff_isHomeomorph h.base).mpr
      (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
        ⟨h.continuous, h.isClosedMap, hinj_base, h.surjective⟩), hstalk⟩

/-- If `X` is a locally Noetherian integral scheme with `topologicalKrullDim X ≤ 1` and
`IsFinite X.fromNormalization`, then `X.fromNormalization : X.normalization ⟶ X` is a strong
resolution of singularities of `X`. -/
@[stacks 0BI4]
theorem Scheme.isStrongResolution_fromNormalization_of_isFinite (X : Scheme.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1) [IsFinite X.fromNormalization] :
    IsStrongResolution X.fromNormalization := by
  have : IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
    inferInstanceAs (IsFinite X.fromNormalization)
  have : IsModification X.fromNormalization :=
    inferInstanceAs (IsModification (X.fromSpecStalk (genericPoint X)).fromNormalization)
  have : IsRegular X.normalization := X.isRegular_normalization_of_topologicalKrullDim_le_one hX
  refine { isIso_morphismRestrict_of_subset_regularLocus := fun U hU ↦ ?_ }
  have : IsRegular (U : Scheme.{u}) := (X.isRegular_opens_iff_subset_regularLocus U).mpr hU
  exact (X.isIso_morphismRestrict_fromNormalization_iff_isNormalScheme U).mpr inferInstance

/-- **Canonical Uniqueness of Curve Desingularizations**: if `X` is a locally Noetherian integral
scheme with `topologicalKrullDim X ≤ 1`, then for every desingularization `f : Y ⟶ X` (with
`[IsIntegral Y]`, which always holds by `IsDesingularization.isIntegral_source f`), the canonical
lift `f.liftNormalization : Y ⟶ X.normalization` is an isomorphism of schemes over `X`. -/
@[stacks 0BI4]
theorem Scheme.liftNormalization_isIso_of_isDesingularization (X : Scheme.{u}) {Y : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y] (hX : topologicalKrullDim X ≤ 1)
    (f : Y ⟶ X) [IsDesingularization f] : IsIso f.liftNormalization := by
  let h : Y ⟶ X.normalization := f.liftNormalization
  have hfac : h ≫ X.fromNormalization = f := f.liftNormalization_fromNormalization
  have : IsRegular X.normalization := X.isRegular_normalization_of_topologicalKrullDim_le_one hX
  have hdimN : topologicalKrullDim X.normalization ≤ 1 :=
    (topologicalKrullDim_le_of_isIntegralHom X.fromNormalization).trans hX
  have : IsProper (h ≫ X.fromNormalization) := hfac.symm ▸ inferInstance
  have : IsProper h := IsProper.of_comp h X.fromNormalization
  obtain ⟨V, hdV, hdfV, hfV⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  have : IsRegular (f ⁻¹ᵁ V : Scheme.{u}) := inferInstance
  have : IsRegular (V : Scheme.{u}) := IsRegular.of_isOpenImmersion (inv (f ∣_ V))
  have hνV : IsIso (X.fromNormalization ∣_ V) :=
    (X.isIso_morphismRestrict_fromNormalization_iff_isNormalScheme V).mpr inferInstance
  let W : X.normalization.Opens := X.fromNormalization ⁻¹ᵁ V
  have hfV' : IsIso ((h ≫ X.fromNormalization) ∣_ V) := hfac.symm ▸ hfV
  have hcompV : IsIso (h ∣_ W ≫ X.fromNormalization ∣_ V) := by rwa [morphismRestrict_comp] at hfV'
  have hhW : IsIso (h ∣_ W) := IsIso.of_isIso_comp_right (h ∣_ W) (X.fromNormalization ∣_ V)
  have : Nonempty V := hdV.nonempty.to_subtype
  have : Nonempty W := inferInstance
  have hdW : Dense (W : Set X.normalization) :=
    W.isOpen.dense ⟨(Classical.arbitrary W).val, (Classical.arbitrary W).property⟩
  have hhpre : h ⁻¹ᵁ W = f ⁻¹ᵁ V := by dsimp only [W]; rw [← Scheme.Hom.comp_preimage, hfac]
  have : IsBirational h := ⟨⟨W, hdW, hhpre ▸ hdfV, hhW⟩⟩
  have : IsModification h := IsBirational.isModification h
  exact isIso_of_isModification_of_isRegular_of_topologicalKrullDim_le_one hdimN h

/-- The canonical isomorphism `Y ≅ X.normalization` over `X` for any desingularization `f : Y ⟶ X`
of a locally Noetherian integral scheme `X` with `topologicalKrullDim X ≤ 1` (with
`[IsIntegral Y]`, supplied automatically when needed by `IsDesingularization.isIntegral_source`). -/
noncomputable def Scheme.liftNormalizationIso (X : Scheme.{u}) {Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral Y] (hX : topologicalKrullDim X ≤ 1) (f : Y ⟶ X)
    [IsDesingularization f] : Y ≅ X.normalization :=
  have : IsIso f.liftNormalization := X.liftNormalization_isIso_of_isDesingularization hX f
  asIso f.liftNormalization

/-- The forward morphism of `X.liftNormalizationIso hX f` is `f.liftNormalization`. -/
@[simp]
theorem Scheme.liftNormalizationIso_hom (X : Scheme.{u}) {Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral Y] (hX : topologicalKrullDim X ≤ 1) (f : Y ⟶ X)
    [IsDesingularization f] :
    (X.liftNormalizationIso hX f).hom = f.liftNormalization := rfl

/-- The forward morphism of `X.liftNormalizationIso hX f` commutes with `X.fromNormalization` and
`f`. -/
@[reassoc]
theorem Scheme.liftNormalizationIso_hom_fromNormalization (X : Scheme.{u}) {Y : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y] (hX : topologicalKrullDim X ≤ 1)
    (f : Y ⟶ X) [IsDesingularization f] :
    (X.liftNormalizationIso hX f).hom ≫ X.fromNormalization = f :=
  f.liftNormalization_fromNormalization

/-- Composing the inverse of `X.liftNormalizationIso hX f` with `f` recovers
`X.fromNormalization`. -/
@[reassoc (attr := simp)]
theorem Scheme.liftNormalizationIso_inv_comp (X : Scheme.{u}) {Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral Y] (hX : topologicalKrullDim X ≤ 1) (f : Y ⟶ X)
    [IsDesingularization f] :
    (X.liftNormalizationIso hX f).inv ≫ f = X.fromNormalization := by
  rw [Iso.inv_comp_eq, liftNormalizationIso_hom_fromNormalization]

/-- On any integral scheme `X`, `IsFinite X.fromNormalization` is equivalent to `TauCeti.Ring.IsN1
Γ(X, U)` for every nonempty affine open `U` of `X`. -/
theorem Scheme.isFinite_fromNormalization_iff_forall_isN1 (X : Scheme.{u}) [IsIntegral X] :
    IsFinite X.fromNormalization ↔
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U → TauCeti.Ring.IsN1 Γ(X, U) :=
  TauCeti.AlgebraicGeometry.isFinite_fromNormalization_fromSpecStalk_genericPoint_iff

/-- On any integral scheme `X`, `IsFinite X.fromNormalization` is equivalent to module-finiteness
of `integralClosure Γ(X, U) X.functionField` over `Γ(X, U)` for every nonempty affine open `U` of
`X`. -/
theorem Scheme.isFinite_fromNormalization_iff_forall_finite_integralClosure (X : Scheme.{u})
    [IsIntegral X] :
    IsFinite X.fromNormalization ↔
      ∀ (U : X.Opens), IsAffineOpen U → ∀ [Nonempty U],
        Module.Finite Γ(X, U) (integralClosure Γ(X, U) X.functionField) := by
  rw [X.isFinite_fromNormalization_iff_forall_isN1]
  refine forall₂_congr fun U hU ↦ ⟨fun h _ ↦ ?_, fun h hne ↦ ?_⟩
  · have : IsDomain Γ(X, U) :=
      (affine_isIntegral_iff Γ(X, U)).mp (isIntegral_of_isOpenImmersion hU.fromSpec)
    have : IsFractionRing Γ(X, U) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X U hU
    exact (h ‹_›).finite_integralClosure X.functionField
  · have : IsDomain Γ(X, U) :=
      (affine_isIntegral_iff Γ(X, U)).mp (isIntegral_of_isOpenImmersion hU.fromSpec)
    have : IsFractionRing Γ(X, U) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X U hU
    have := h
    exact TauCeti.Ring.IsN1.of_finite_integralClosure X.functionField

/-- **Curve Desingularization and Finiteness of Normalization (`List.TFAE`, Stacks Tag 0BI4)**:
for any locally Noetherian integral scheme `X` with `topologicalKrullDim X ≤ 1`, the following
conditions are equivalent:
1. `X` admits a strong resolution of singularities (`AdmitsStrongResolution X`);
2. `X` admits a desingularization (`AdmitsDesingularization X`);
3. the absolute normalization morphism `X.fromNormalization : X.normalization ⟶ X` is finite;
4. for every nonempty affine open `U ⊆ X`, `integralClosure Γ(X, U) X.functionField` is a finite
   `Γ(X, U)`-module;
5. for every nonempty affine open `U ⊆ X`, `Γ(X, U)` satisfies `TauCeti.Ring.IsN1`. -/
@[stacks 0BI4]
theorem Scheme.curve_desingularization_tfae (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) :
    List.TFAE
      [AdmitsStrongResolution X,
       AdmitsDesingularization X,
       IsFinite X.fromNormalization,
       ∀ (U : X.Opens), IsAffineOpen U → ∀ [Nonempty U],
         Module.Finite Γ(X, U) (integralClosure Γ(X, U) X.functionField),
       ∀ U : X.Opens, IsAffineOpen U → Nonempty U → TauCeti.Ring.IsN1 Γ(X, U)] := by
  tfae_have 1 → 2 := AdmitsStrongResolution.admitsDesingularization
  tfae_have 2 → 3 := by
    rintro ⟨Y, f, hf⟩
    let _ : IsIntegral Y := IsDesingularization.isIntegral_source f
    let e := X.liftNormalizationIso hX f
    have hfac : e.inv ≫ f = X.fromNormalization := X.liftNormalizationIso_inv_comp hX f
    have : LocallyOfFiniteType e.inv := locallyOfFiniteType_of_isOpenImmersion e.inv
    have : LocallyOfFiniteType f := hf.toIsProper.toLocallyOfFiniteType
    have : LocallyOfFiniteType (e.inv ≫ f) := locallyOfFiniteType_comp e.inv f
    have : LocallyOfFiniteType X.fromNormalization := hfac ▸ ‹_›
    exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType X.fromNormalization).mpr
      ⟨inferInstance, inferInstance⟩
  tfae_have 3 → 1 := fun _ ↦
    ⟨X.normalization, X.fromNormalization, X.isStrongResolution_fromNormalization_of_isFinite hX⟩
  tfae_have 3 ↔ 4 := X.isFinite_fromNormalization_iff_forall_finite_integralClosure
  tfae_have 3 ↔ 5 := X.isFinite_fromNormalization_iff_forall_isN1
  tfae_finish

/-- On a locally Noetherian integral scheme `X` of Krull dimension `≤ 1`, `X` admits a strong
resolution of singularities if and only if `X` admits a desingularization. -/
theorem Scheme.admitsStrongResolution_iff_admitsDesingularization (X : Scheme.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1) :
    AdmitsStrongResolution X ↔ AdmitsDesingularization X :=
  (X.curve_desingularization_tfae hX).out 1 2

/-- On a locally Noetherian integral scheme `X` of Krull dimension `≤ 1`, `X` admits a
desingularization if and only if `X.fromNormalization` is finite. -/
@[stacks 0BI4]
theorem Scheme.admitsDesingularization_iff_isFinite_fromNormalization (X : Scheme.{u})
    [IsIntegral X] [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1) :
    AdmitsDesingularization X ↔ IsFinite X.fromNormalization :=
  (X.curve_desingularization_tfae hX).out 2 3

/-- On a locally Noetherian integral scheme `X` of Krull dimension `≤ 1`, `X` admits a strong
resolution of singularities if and only if `X.fromNormalization` is finite. -/
@[stacks 0BI4]
theorem Scheme.admitsStrongResolution_iff_isFinite_fromNormalization (X : Scheme.{u})
    [IsIntegral X] [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1) :
    AdmitsStrongResolution X ↔ IsFinite X.fromNormalization :=
  (X.curve_desingularization_tfae hX).out 1 3

/-- On a locally Noetherian integral scheme `X` of Krull dimension `≤ 1`, `X` admits a
desingularization if and only if every nonempty affine open has `TauCeti.Ring.IsN1` sections. -/
theorem Scheme.admitsDesingularization_iff_forall_isN1 (X : Scheme.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] (hX : topologicalKrullDim X ≤ 1) :
    AdmitsDesingularization X ↔
      ∀ U : X.Opens, IsAffineOpen U → Nonempty U → TauCeti.Ring.IsN1 Γ(X, U) :=
  (X.curve_desingularization_tfae hX).out 2 5

/-- **Canonical Strong Curve Resolution on Integral Nagata Schemes**: for every integral Nagata
scheme `X` of Krull dimension `topologicalKrullDim X ≤ 1`, `X.fromNormalization` is a finite
strong resolution of singularities of `X`. -/
theorem IsNagataScheme.isStrongResolution_fromNormalization (X : Scheme.{u}) [IsIntegral X]
    [IsNagataScheme X] (hX : topologicalKrullDim X ≤ 1) :
    IsStrongResolution X.fromNormalization :=
  X.isStrongResolution_fromNormalization_of_isFinite hX

/-- Every integral Nagata scheme `X` of Krull dimension `≤ 1` admits a strong resolution. -/
theorem IsNagataScheme.admitsStrongResolution_of_topologicalKrullDim_le_one (X : Scheme.{u})
    [IsIntegral X] [IsNagataScheme X] (hX : topologicalKrullDim X ≤ 1) :
    AdmitsStrongResolution X :=
  ⟨X.normalization, X.fromNormalization, IsNagataScheme.isStrongResolution_fromNormalization X hX⟩

/-- Every integral Nagata scheme `X` of Krull dimension `≤ 1` admits a desingularization. -/
theorem IsNagataScheme.admitsDesingularization_of_topologicalKrullDim_le_one (X : Scheme.{u})
    [IsIntegral X] [IsNagataScheme X] (hX : topologicalKrullDim X ≤ 1) :
    AdmitsDesingularization X :=
  (IsNagataScheme.admitsStrongResolution_of_topologicalKrullDim_le_one X hX).admitsDesingularization

end CurveResolution

/-! ### 4. Concrete Desingularization Witnesses over `ℚ` -/

section Witnesses

/-- The split nodal plane curve `Spec (.of (TauCeti.NodeAlgebra ℚ 0))` has Krull dimension `1`. -/
theorem topologicalKrullDim_spec_nodeAlgebra_rat_eq_one :
    topologicalKrullDim (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) = 1 := by
  change topologicalKrullDim (PrimeSpectrum (TauCeti.NodeAlgebra ℚ 0)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact TauCeti.NodeAlgebra.ringKrullDim_eq_one (k := ℚ) (c := 0)

/-- The split nodal plane curve `Spec (.of (TauCeti.NodeAlgebra ℚ 0))` is not a regular scheme. -/
theorem not_isRegular_spec_nodeAlgebra_rat :
    ¬ IsRegular (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) := fun _ ↦
  Scheme.normalLocus_spec_nodeAlgebra_rat_ne_univ
    ((Scheme.normalLocus_eq_univ_iff).mpr inferInstance)

/-- Negative witness on the split nodal curve: `𝟙 (Spec (.of (TauCeti.NodeAlgebra ℚ 0)))` is not a
desingularization. -/
theorem not_isDesingularization_id_spec_nodeAlgebra_rat :
    ¬ IsDesingularization (𝟙 (Spec (.of (TauCeti.NodeAlgebra ℚ 0)))) := by
  rw [isDesingularization_id_iff]; exact not_isRegular_spec_nodeAlgebra_rat

/-- The rational cuspidal plane curve `Spec (.of cuspidalSubalgebraRat)` over `ℚ` is a Nagata
scheme, being of finite type over `ℚ`. -/
theorem isNagataScheme_spec_cuspidalSubalgebraRat :
    IsNagataScheme (Spec (.of cuspidalSubalgebraRat)) := by
  let f : Spec (.of cuspidalSubalgebraRat) ⟶ Spec (.of ℚ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℚ cuspidalSubalgebraRat))
  have hft : Algebra.FiniteType ℚ cuspidalSubalgebraRat := by
    rw [cuspidalSubalgebraRat_def]; exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
  have : LocallyOfFiniteType f :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr hft)
  exact IsNagataScheme.of_locallyOfFiniteType_field f

/-- The rational cuspidal plane curve `Spec (.of cuspidalSubalgebraRat)` has Krull dimension `1`. -/
theorem topologicalKrullDim_spec_cuspidalSubalgebraRat_eq_one :
    topologicalKrullDim (Spec (.of cuspidalSubalgebraRat)) = 1 := by
  change topologicalKrullDim (PrimeSpectrum cuspidalSubalgebraRat) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  let _ : Algebra cuspidalSubalgebraRat ℚ[X] := cuspidalSubalgebraRat.val.toRingHom.toAlgebra
  have hXint : _root_.IsIntegral cuspidalSubalgebraRat (Polynomial.X : ℚ[X]) := by
    let x2 : cuspidalSubalgebraRat := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩
    exact ⟨Polynomial.X ^ 2 - Polynomial.C x2, Polynomial.monic_X_pow_sub_C x2 two_ne_zero,
      by simp [RingHom.algebraMap_toAlgebra, x2]⟩
  have : Algebra.IsIntegral cuspidalSubalgebraRat ℚ[X] := ⟨fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => exact hf.add hg
    | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hq : algebraMap cuspidalSubalgebraRat ℚ[X] (algebraMap ℚ cuspidalSubalgebraRat q) =
          Polynomial.C q := rfl
      exact (hq ▸ isIntegral_algebraMap).mul (hXint.pow n)⟩
  have hFaithful : FaithfulSMul cuspidalSubalgebraRat ℚ[X] :=
    (faithfulSMul_iff_algebraMap_injective cuspidalSubalgebraRat ℚ[X]).mpr
      cuspidalSubalgebraRat.val_injective
  rw [← @TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
      cuspidalSubalgebraRat ℚ[X] _ _ _ ‹_› hFaithful,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℚ, zero_add]

/-- Positive non-trivial resolution witness: on `C = Spec (.of cuspidalSubalgebraRat)`,
`C.fromNormalization` is a finite strong resolution of singularities (and is not an isomorphism by
`Scheme.not_isIso_fromNormalization_spec_cuspidalSubalgebraRat`). -/
theorem isStrongResolution_fromNormalization_spec_cuspidalSubalgebraRat :
    IsStrongResolution (Spec (.of cuspidalSubalgebraRat)).fromNormalization :=
  have := isNagataScheme_spec_cuspidalSubalgebraRat
  IsNagataScheme.isStrongResolution_fromNormalization _
    topologicalKrullDim_spec_cuspidalSubalgebraRat_eq_one.le

/-- The rational cuspidal plane curve `Spec (.of cuspidalSubalgebraRat)` is not regular. -/
theorem not_isRegular_spec_cuspidalSubalgebraRat :
    ¬ IsRegular (Spec (.of cuspidalSubalgebraRat)) :=
  fun _ ↦ Scheme.not_isNormalScheme_spec_cuspidalSubalgebraRat inferInstance

/-- The punctured affine line `affineLineBasicOpenXRat.toScheme` (`𝔸¹_ℚ \ {0}`) is regular. -/
scoped instance isRegular_affineLineBasicOpenXRat : IsRegular affineLineBasicOpenXRat.toScheme :=
  have : IsRegularRing ℚ[X] := inferInstance
  IsRegular.of_isOpenImmersion affineLinePuncturedRatι

/-- Separation witness: `affineLinePuncturedRatι : 𝔸¹_ℚ \ {0} ↪ 𝔸¹_ℚ` has regular source and is
birational, yet is not a desingularization because it fails properness. -/
theorem not_isDesingularization_affineLinePuncturedRatι :
    ¬ IsDesingularization affineLinePuncturedRatι :=
  fun h ↦ not_isModification_affineLinePuncturedRatι h.toIsModification

/-- Non-vacuity and non-triviality summary witness: there exists a `Nontrivial` integral scheme `C`
that is not regular (`¬ IsRegular C`), yet admits a finite strong resolution of singularities
`f : Y ⟶ C` that is not an isomorphism (`¬ IsIso f`). -/
theorem exists_nontrivial_admitsStrongResolution_not_isRegular :
    ∃ (C Y : Scheme.{0}) (f : Y ⟶ C),
      Nontrivial C ∧ Nontrivial Y ∧ ¬ IsRegular C ∧ AdmitsStrongResolution C ∧
      IsStrongResolution f ∧ IsFinite f ∧ ¬ IsIso f := by
  let C : Scheme.{0} := Spec (.of cuspidalSubalgebraRat)
  have : IsNagataScheme C := isNagataScheme_spec_cuspidalSubalgebraRat
  have hsr := isStrongResolution_fromNormalization_spec_cuspidalSubalgebraRat
  obtain ⟨c₁, c₂, hne⟩ := Scheme.nontrivial_spec_cuspidalSubalgebraRat
  obtain ⟨y₁, rfl⟩ := C.fromNormalization.surjective c₁
  obtain ⟨y₂, rfl⟩ := C.fromNormalization.surjective c₂
  exact ⟨C, C.normalization, C.fromNormalization, Scheme.nontrivial_spec_cuspidalSubalgebraRat,
    ⟨⟨y₁, y₂, fun h ↦ hne (congrArg C.fromNormalization h)⟩⟩,
    not_isRegular_spec_cuspidalSubalgebraRat, hsr.admitsStrongResolution, hsr,
    inferInstance, Scheme.not_isIso_fromNormalization_spec_cuspidalSubalgebraRat⟩

/-- Separation summary witness: there exist `Nontrivial` regular schemes `Y` and `X` and a
birational morphism `f : Y ⟶ X` (`IsBirational f`, `IsRegular Y`, `IsRegular X`) that is not a
desingularization (`¬ IsDesingularization f`). -/
theorem exists_nontrivial_isBirational_isRegular_not_isDesingularization :
    ∃ (Y X : Scheme.{0}) (f : Y ⟶ X),
      Nontrivial Y ∧ Nontrivial X ∧ IsRegular Y ∧ IsRegular X ∧
      IsBirational f ∧ ¬ IsDesingularization f := by
  have : IsRegularRing ℚ[X] := inferInstance
  exact ⟨affineLineBasicOpenXRat.toScheme, Spec (.of ℚ[X]), affineLinePuncturedRatι,
    AlgebraicGeometry.nontrivial_affineLineBasicOpenXRat, Scheme.nontrivial_spec_polynomial ℚ,
    inferInstance, inferInstance, inferInstance,
    not_isDesingularization_affineLinePuncturedRatι⟩

end Witnesses

end AlgebraicGeometry
