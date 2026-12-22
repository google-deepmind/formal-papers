module

public import PaperLib.AlgebraicGeometry.Normalization.NormalLocus
public import PaperLib.AlgebraicGeometry.Normalization.Relative
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

import PaperLib.AlgebraicGeometry.GoodQueryLocally.ZariskiLocal
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.AlgebraicGeometry.Normalization.Regular

/-!
# Absolute Normalization of Integral Schemes and its Universal Property

Let $X$ be an integral scheme with generic point $\eta_X \in X$, function field
$k(X) = \mathcal{O}_{X, \eta_X}$, and canonical generic-point morphism
$\gamma_X = \mathrm{fromSpecStalk}(\eta_X) : \mathrm{Spec}\,k(X) \to X$. This module constructs
the absolute normalization $X^{\nu}$ of $X$ as the relative normalization of $X$ along $\gamma_X$,
establishes its structural, generic-fiber, affine-section, and open-subscheme properties without
any Noetherian, quasi-compactness, separatedness, or finiteness assumptions, proves the universal
property and functoriality of normalization for arbitrary normal integral schemes and dominant
morphisms, and exhibits domain-authentic nontrivial positive and negative witnesses.

1. **Absolute normalization (`DefinitionAndBasic`)**: `X.fromSpecStalk (genericPoint X)` is affine
   and scheme-theoretically dominant; we define `Scheme.normalization`, `Scheme.fromNormalization`,
   and `Scheme.toNormalization` with
   `X.toNormalization ≫ X.fromNormalization = X.fromSpecStalk (genericPoint X)`.
2. **Structural properties, affine sections, generic preimage, and open-subscheme criterion
   (`Properties`)**: `X.normalization` is normal and integral; `X.fromNormalization` is integral,
   affine, separated, universally closed, scheme-theoretically dominant, dominant, and surjective;
   over every nonempty affine open `U`, `Scheme.normalizationSectionAlgEquiv` identifies sections
   with `integralClosure Γ(X, U) X.functionField`; the preimage of `{genericPoint X}` is
   `{genericPoint X.normalization}`, characterizing dominance of `h ≫ X.fromNormalization`;
   `X.fromNormalization ∣_ W` is an isomorphism iff `W` is normal (iff `(W : Set X) ⊆
   X.normalLocus`); and `Scheme.opensNormalizationIso` identifies `(U : Scheme).normalization` with
   `(X.fromNormalization ⁻¹ᵁ U : Scheme)` via smooth base change.
3. **Universal property and functoriality (`UniversalProperty`)**: For any normal integral scheme
   `Z` and integral scheme `X` (neither assumed Noetherian, separated, or quasi-compact), every
   dominant morphism `f : Z ⟶ X` lifts uniquely to a dominant morphism
   `f.liftNormalization : Z ⟶ X.normalization`, giving `Scheme.dominantToNormalizationEquiv Z X`
   and `Scheme.Hom.normalizationDomMap`.
4. **Nontrivial witnesses (`Witnesses`)**: Positive and negative witnesses on `Spec (.of ℤ)` and
   on the rational cuspidal plane curve `Spec` of `ℚ[t², t³] ⊆ ℚ[t]`.

## Main declarations

* `AlgebraicGeometry.Scheme.isAffineHom_fromSpecStalk_genericPoint`,
  `AlgebraicGeometry.Scheme.normalization`, `AlgebraicGeometry.Scheme.fromNormalization`,
  `AlgebraicGeometry.Scheme.toNormalization`,
  `AlgebraicGeometry.Scheme.toNormalization_fromNormalization`
* `AlgebraicGeometry.Scheme.isNormalScheme_normalization`,
  `AlgebraicGeometry.Scheme.isIntegral_normalization`,
  `AlgebraicGeometry.Scheme.normalizationSectionAlgEquiv`,
  `AlgebraicGeometry.Scheme.normalizationSectionRingEquiv`
* `AlgebraicGeometry.Scheme.toNormalization_genericPoint`,
  `AlgebraicGeometry.Scheme.fromNormalization_genericPoint`,
  `AlgebraicGeometry.Scheme.fromNormalization_eq_genericPoint_iff`,
  `AlgebraicGeometry.Scheme.preimage_fromNormalization_singleton_genericPoint`,
  `AlgebraicGeometry.Scheme.isDominant_comp_fromNormalization_iff`
* `AlgebraicGeometry.Scheme.isIso_morphismRestrict_fromNormalization_iff_subset_normalLocus`,
  `AlgebraicGeometry.Scheme.isIso_morphismRestrict_fromNormalization_iff_isNormalScheme`,
  `AlgebraicGeometry.Scheme.isIso_fromNormalization_iff_isNormalScheme`,
  `AlgebraicGeometry.Scheme.isIso_fromNormalization`,
  `AlgebraicGeometry.Scheme.opensNormalizationIso`
* `AlgebraicGeometry.Scheme.Hom.liftNormalization`,
  `AlgebraicGeometry.Scheme.Hom.eq_liftNormalization`,
  `AlgebraicGeometry.Scheme.Hom.cancel_fromNormalization`,
  `AlgebraicGeometry.Scheme.Hom.existsUnique_liftNormalization`,
  `AlgebraicGeometry.Scheme.dominantToNormalizationEquiv`,
  `AlgebraicGeometry.Scheme.Hom.normalizationDomMap`
-/

@[expose] public section

open CategoryTheory Limits
open scoped nonZeroDivisors Polynomial

namespace AlgebraicGeometry

universe u

section DefinitionAndBasic

/-- For an integral scheme `X`, the canonical generic-point morphism
`X.fromSpecStalk (genericPoint X) : Spec X.functionField ⟶ X` is an affine morphism: the preimage
of an affine open `V` of `X` is `⊤` when `genericPoint X ∈ V` and `⊥` otherwise, both of which
are affine opens of `Spec X.functionField`. -/
instance Scheme.isAffineHom_fromSpecStalk_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    IsAffineHom (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨fun V _ ↦ ?_⟩
  by_cases hη : genericPoint X ∈ V
  · rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hη]
    exact isAffineOpen_top (Spec X.functionField)
  · rw [TauCeti.AlgebraicGeometry.Scheme.eq_bot_of_genericPoint_notMem hη,
      Scheme.Hom.preimage_bot]
    exact isAffineOpen_bot (Spec X.functionField)

/-- For integral `X`, `X.fromSpecStalk (genericPoint X)` is scheme-theoretically dominant. -/
instance Scheme.isSchemeTheoreticallyDominant_fromSpecStalk_genericPoint (X : Scheme.{u})
    [IsIntegral X] : IsSchemeTheoreticallyDominant (X.fromSpecStalk (genericPoint X)) :=
  IsSchemeTheoreticallyDominant.of_isDominant _

/-- The *absolute normalization* $X^{\nu}$ of an integral scheme $X$, defined as the relative
normalization of $X$ in its function field along the canonical generic-point morphism
`X.fromSpecStalk (genericPoint X) : Spec X.functionField ⟶ X`. -/
@[stacks 035E]
noncomputable def Scheme.normalization (X : Scheme.{u}) [IsIntegral X] : Scheme.{u} :=
  (X.fromSpecStalk (genericPoint X)).normalization

/-- Definitional characterization of `AlgebraicGeometry.Scheme.normalization`. -/
theorem Scheme.normalization_def (X : Scheme.{u}) [IsIntegral X] :
    X.normalization = (X.fromSpecStalk (genericPoint X)).normalization := rfl

/-- The *normalization morphism* $\nu_X : X^{\nu} \to X$ of an integral scheme $X$. -/
@[stacks 035E]
noncomputable def Scheme.fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    X.normalization ⟶ X :=
  (X.fromSpecStalk (genericPoint X)).fromNormalization

/-- Definitional characterization of `AlgebraicGeometry.Scheme.fromNormalization`. -/
theorem Scheme.fromNormalization_def (X : Scheme.{u}) [IsIntegral X] :
    X.fromNormalization = (X.fromSpecStalk (genericPoint X)).fromNormalization := rfl

/-- The canonical generic lift $\tilde{\gamma}_X : \mathrm{Spec}\,k(X) \to X^{\nu}$ of $X$. -/
noncomputable def Scheme.toNormalization (X : Scheme.{u}) [IsIntegral X] :
    Spec X.functionField ⟶ X.normalization :=
  (X.fromSpecStalk (genericPoint X)).toNormalization

/-- Definitional characterization of `AlgebraicGeometry.Scheme.toNormalization`. -/
theorem Scheme.toNormalization_def (X : Scheme.{u}) [IsIntegral X] :
    X.toNormalization = (X.fromSpecStalk (genericPoint X)).toNormalization := rfl

/-- `X.toNormalization ≫ X.fromNormalization` recovers `X.fromSpecStalk (genericPoint X)`. -/
@[reassoc (attr := simp)]
theorem Scheme.toNormalization_fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    X.toNormalization ≫ X.fromNormalization = X.fromSpecStalk (genericPoint X) :=
  (X.fromSpecStalk (genericPoint X)).toNormalization_fromNormalization

end DefinitionAndBasic

section Properties

/-- The absolute normalization `X.normalization` of an integral scheme `X` is a normal scheme. -/
instance Scheme.isNormalScheme_normalization (X : Scheme.{u}) [IsIntegral X] :
    TauCeti.AlgebraicGeometry.IsNormalScheme X.normalization :=
  TauCeti.AlgebraicGeometry.isNormalScheme_normalization_of_field _

/-- The absolute normalization `X.normalization` of an integral scheme `X` is an integral scheme. -/
instance Scheme.isIntegral_normalization (X : Scheme.{u}) [IsIntegral X] :
    IsIntegral X.normalization :=
  inferInstanceAs (IsIntegral (X.fromSpecStalk (genericPoint X)).normalization)

/-- The normalization morphism `X.fromNormalization` of an integral scheme `X` is integral. -/
instance Scheme.isIntegralHom_fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    IsIntegralHom X.fromNormalization :=
  inferInstanceAs (IsIntegralHom (X.fromSpecStalk (genericPoint X)).fromNormalization)

/-- The normalization morphism `X.fromNormalization` of an integral scheme `X` is affine. -/
instance Scheme.isAffineHom_fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    IsAffineHom X.fromNormalization := inferInstance

/-- The normalization morphism `X.fromNormalization` of an integral scheme `X` is separated. -/
instance Scheme.isSeparated_fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    IsSeparated X.fromNormalization := inferInstance

/-- The normalization morphism `X.fromNormalization` is universally closed. -/
instance Scheme.universallyClosed_fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    UniversallyClosed X.fromNormalization := inferInstance

/-- The normalization morphism `X.fromNormalization` is scheme-theoretically dominant. -/
instance Scheme.isSchemeTheoreticallyDominant_fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    IsSchemeTheoreticallyDominant X.fromNormalization :=
  inferInstanceAs
    (IsSchemeTheoreticallyDominant (X.fromSpecStalk (genericPoint X)).fromNormalization)

/-- The normalization morphism `X.fromNormalization` of an integral scheme `X` is dominant. -/
instance Scheme.isDominant_fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    IsDominant X.fromNormalization :=
  inferInstanceAs (IsDominant (X.fromSpecStalk (genericPoint X)).fromNormalization)

/-- The normalization morphism `X.fromNormalization` of an integral scheme `X` is surjective. -/
instance Scheme.surjective_fromNormalization (X : Scheme.{u}) [IsIntegral X] :
    Surjective X.fromNormalization := inferInstance

/-- The canonical generic lift `X.toNormalization` into `X.normalization` is dominant. -/
instance Scheme.isDominant_toNormalization (X : Scheme.{u}) [IsIntegral X] :
    IsDominant X.toNormalization :=
  inferInstanceAs (IsDominant (X.fromSpecStalk (genericPoint X)).toNormalization)

/-- The canonical generic lift `X.toNormalization` is scheme-theoretically dominant. -/
instance Scheme.isSchemeTheoreticallyDominant_toNormalization (X : Scheme.{u}) [IsIntegral X] :
    IsSchemeTheoreticallyDominant X.toNormalization :=
  inferInstanceAs
    (IsSchemeTheoreticallyDominant (X.fromSpecStalk (genericPoint X)).toNormalization)

/-- The canonical generic lift `X.toNormalization` into `X.normalization` is an affine morphism. -/
instance Scheme.isAffineHom_toNormalization (X : Scheme.{u}) [IsIntegral X] :
    IsAffineHom X.toNormalization :=
  inferInstanceAs (IsAffineHom (X.fromSpecStalk (genericPoint X)).toNormalization)

/-- For any open subscheme `U` of an integral scheme `X`, sections of `X.normalization` over
`X.fromNormalization ⁻¹ᵁ U` form a `Γ(X, U)`-algebra via `(X.fromNormalization.app U).hom`. -/
noncomputable instance Scheme.normalizationSectionAlgebra (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) : Algebra Γ(X, U) Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U) :=
  (X.fromNormalization.app U).hom.toAlgebra

/-- Explicit `algebraMap` characterization for `Scheme.normalizationSectionAlgebra`. -/
theorem Scheme.algebraMap_normalizationSection_def (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) :
    algebraMap Γ(X, U) Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U) =
      (X.fromNormalization.app U).hom := rfl

/-- Evaluation of the `Γ(X, U)`-algebra map into `Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U)`
recovers `X.fromNormalization.app U`. -/
@[simp, grind =]
theorem Scheme.algebraMap_normalizationSection_apply (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) (r : Γ(X, U)) :
    algebraMap Γ(X, U) Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U) r =
      X.fromNormalization.app U r := rfl

/-- Over every nonempty affine open `U` of an integral scheme `X`, the `Γ(X, U)`-algebra of
sections `Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U)` is canonically isomorphic to the
integral closure `integralClosure Γ(X, U) X.functionField` of `Γ(X, U)` in `X.functionField`. -/
noncomputable def Scheme.normalizationSectionAlgEquiv (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U) ≃ₐ[Γ(X, U)]
      integralClosure Γ(X, U) X.functionField :=
  let γX := X.fromSpecStalk (genericPoint X)
  let : Algebra Γ(X, U) Γ(Spec X.functionField, γX ⁻¹ᵁ U) := (γX.app U).hom.toAlgebra
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  let ι := (Scheme.ΓSpecIso X.functionField).inv ≫
    (Spec X.functionField).presheaf.map (homOfLE (le_top : γX ⁻¹ᵁ U ≤ ⊤)).op
  have := TauCeti.AlgebraicGeometry.Scheme.isIso_presheaf_map_fromSpecStalk_preimage_le_top hη
  have key : γX.app U = X.germToFunctionField U ≫ ι := Scheme.fromSpecStalk_app hη
  let eK : X.functionField ≃ₐ[Γ(X, U)] Γ(Spec X.functionField, γX ⁻¹ᵁ U) :=
    AlgEquiv.ofBijective
      { ι.hom with commutes' := fun a ↦ (ConcreteCategory.congr_hom key a).symm }
      (ConcreteCategory.bijective_of_isIso ι)
  let eN : Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U) ≃ₐ[Γ(X, U)]
      integralClosure Γ(X, U) Γ(Spec X.functionField, γX ⁻¹ᵁ U) :=
    AlgEquiv.ofCommutes (γX.normalizationObjIso hU).commRingCatIsoToRingEquiv fun r ↦ by
      change (γX.normalizationObjIso hU).hom (γX.fromNormalization.app U r) =
        algebraMap Γ(X, U) (integralClosure Γ(X, U) Γ(Spec X.functionField, γX ⁻¹ᵁ U)) r
      rw [γX.fromNormalization_app hU, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
      rfl
  eN.trans eK.mapIntegralClosure.symm

/-- Explicit characterization of `(X.normalizationSectionAlgEquiv hU).symm` via
`normalizationObjIso` and the canonical identification of `X.functionField` with sections over the
generic preimage. -/
theorem Scheme.normalizationSectionAlgEquiv_symm_apply_coe (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (x : integralClosure Γ(X, U) X.functionField) :
    let γX := X.fromSpecStalk (genericPoint X)
    let : Algebra Γ(X, U) Γ(Spec X.functionField, γX ⁻¹ᵁ U) := (γX.app U).hom.toAlgebra
    ((γX.normalizationObjIso hU).hom ((X.normalizationSectionAlgEquiv hU).symm x)).val =
      (Spec X.functionField).presheaf.map (homOfLE (le_top : γX ⁻¹ᵁ U ≤ ⊤)).op
        ((Scheme.ΓSpecIso X.functionField).inv x.val) := by
  dsimp [Scheme.normalizationSectionAlgEquiv]
  change (((X.fromSpecStalk (genericPoint X)).normalizationObjIso hU).hom
    (((X.fromSpecStalk (genericPoint X)).normalizationObjIso hU).inv _)).val = _
  rw [Iso.inv_hom_id_apply]
  rfl

/-- `X.normalizationSectionAlgEquiv hU` sends `X.fromNormalization.app U r` to the canonical
`algebraMap` image of `r` in `integralClosure Γ(X, U) X.functionField`. -/
@[simp]
theorem Scheme.normalizationSectionAlgEquiv_fromNormalization_app (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (r : Γ(X, U)) :
    X.normalizationSectionAlgEquiv hU (X.fromNormalization.app U r) =
      algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField) r :=
  (X.normalizationSectionAlgEquiv hU).commutes r

/-- Applying `(X.normalizationSectionAlgEquiv hU).symm` to `algebraMap Γ(X, U) _ r` recovers
`X.fromNormalization.app U r`. -/
theorem Scheme.normalizationSectionAlgEquiv_symm_algebraMap (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (r : Γ(X, U)) :
    (X.normalizationSectionAlgEquiv hU).symm
        (algebraMap Γ(X, U) (integralClosure Γ(X, U) X.functionField) r) =
      X.fromNormalization.app U r :=
  (X.normalizationSectionAlgEquiv hU).symm.commutes r

/-- Underlying ring isomorphism `Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U) ≃+*
integralClosure Γ(X, U) X.functionField` over any nonempty affine open `U` of `X`. -/
noncomputable def Scheme.normalizationSectionRingEquiv (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U) ≃+*
      integralClosure Γ(X, U) X.functionField :=
  (X.normalizationSectionAlgEquiv hU).toRingEquiv

/-- Definitional characterization of `AlgebraicGeometry.Scheme.normalizationSectionRingEquiv`. -/
theorem Scheme.normalizationSectionRingEquiv_def (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    X.normalizationSectionRingEquiv hU = (X.normalizationSectionAlgEquiv hU).toRingEquiv := rfl

/-- Evaluating `X.normalizationSectionRingEquiv hU` agrees with
`X.normalizationSectionAlgEquiv hU`. -/
@[simp]
theorem Scheme.normalizationSectionRingEquiv_apply (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (s : Γ(X.normalization, X.fromNormalization ⁻¹ᵁ U)) :
    X.normalizationSectionRingEquiv hU s = X.normalizationSectionAlgEquiv hU s := rfl

/-- Evaluating `(X.normalizationSectionRingEquiv hU).symm` agrees with
`(X.normalizationSectionAlgEquiv hU).symm`. -/
@[simp]
theorem Scheme.normalizationSectionRingEquiv_symm_apply (X : Scheme.{u}) [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (x : integralClosure Γ(X, U) X.functionField) :
    (X.normalizationSectionRingEquiv hU).symm x =
      (X.normalizationSectionAlgEquiv hU).symm x := rfl

/-- The canonical generic lift `X.toNormalization` sends the generic point of
`Spec X.functionField` to the generic point of `X.normalization`. -/
theorem Scheme.toNormalization_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    X.toNormalization (genericPoint (Spec X.functionField)) = genericPoint X.normalization :=
  X.toNormalization.genericPoint_eq_of_isDominant

/-- The canonical generic lift `X.toNormalization` sends the unique point `⊥` of
`Spec X.functionField` to `genericPoint X.normalization`. -/
@[simp]
theorem Scheme.toNormalization_bot (X : Scheme.{u}) [IsIntegral X] :
    X.toNormalization (⊥ : PrimeSpectrum X.functionField) = genericPoint X.normalization := by
  simpa [genericPoint_eq_bot_of_affine] using X.toNormalization_genericPoint

/-- The normalization morphism `X.fromNormalization` sends the generic point of `X.normalization`
to the generic point of `X`. -/
@[simp]
theorem Scheme.fromNormalization_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    X.fromNormalization (genericPoint X.normalization) = genericPoint X :=
  X.fromNormalization.genericPoint_eq_of_isDominant

/-- A point `z : X.normalization` maps to `genericPoint X` under `X.fromNormalization` if and only
if `z = genericPoint X.normalization`: by incomparability for the integral extension of domains on
an affine open containing `genericPoint X`, `(0)` is the unique prime lying over `(0)`. -/
theorem Scheme.fromNormalization_eq_genericPoint_iff (X : Scheme.{u}) [IsIntegral X]
    {z : X.normalization} :
    X.fromNormalization z = genericPoint X ↔ z = genericPoint X.normalization := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ X.fromNormalization_genericPoint⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have hU' : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  let V : X.normalization.Opens := X.fromNormalization ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU'.preimage X.fromNormalization
  have hzV : z ∈ V := by change X.fromNormalization z ∈ U; rw [hz]; exact hηU
  have hηNV : genericPoint X.normalization ∈ V := by
    change X.fromNormalization (genericPoint X.normalization) ∈ U
    rw [X.fromNormalization_genericPoint]; exact hηU
  have : Nonempty V := ⟨⟨z, hzV⟩⟩
  have : IsDomain Γ(X, U) :=
    (affine_isIntegral_iff Γ(X, U)).mp (isIntegral_of_isOpenImmersion hU'.fromSpec)
  have : IsDomain Γ(X.normalization, V) :=
    (affine_isIntegral_iff Γ(X.normalization, V)).mp (isIntegral_of_isOpenImmersion hV.fromSpec)
  have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := X.fromNormalization)
    U hU' V hV le_rfl hzV
  have htarget_bot :
      hU'.primeIdealOf ⟨X.fromNormalization z, hzV⟩ = (⊥ : PrimeSpectrum Γ(X, U)) := by
    have heq : (⟨X.fromNormalization z, hzV⟩ : U) = ⟨genericPoint X, hηU⟩ := Subtype.ext hz
    rw [heq, hU'.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
  have : Algebra.IsIntegral Γ(X, U) Γ(X.normalization, V) :=
    ⟨X.fromNormalization.isIntegral_app U hU'⟩
  have hunder : ((hV.primeIdealOf ⟨z, hzV⟩).asIdeal).under Γ(X, U) = ⊥ := by
    change ((hV.primeIdealOf ⟨z, hzV⟩).comap (X.fromNormalization.app U).hom).asIdeal = ⊥
    rw [Scheme.Hom.app_eq_appLE, hcomap, htarget_bot]; rfl
  have hbot : (hV.primeIdealOf ⟨z, hzV⟩).asIdeal = ⊥ :=
    Ideal.IsIntegral.eq_bot_of_under_eq_bot Γ(X, U) hunder
  have hp_eq :
      hV.primeIdealOf ⟨z, hzV⟩ = hV.primeIdealOf ⟨genericPoint X.normalization, hηNV⟩ := by
    rw [hV.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext hbot
  calc
    z = hV.fromSpec (hV.primeIdealOf ⟨z, hzV⟩) := (hV.fromSpec_primeIdealOf ⟨z, hzV⟩).symm
    _ = hV.fromSpec (hV.primeIdealOf ⟨genericPoint X.normalization, hηNV⟩) := by rw [hp_eq]
    _ = genericPoint X.normalization := hV.fromSpec_primeIdealOf _

/-- The set-theoretic preimage of `{genericPoint X}` under `X.fromNormalization` is the singleton
`{genericPoint X.normalization}`. -/
@[simp]
theorem Scheme.preimage_fromNormalization_singleton_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    X.fromNormalization ⁻¹' {genericPoint X} = {genericPoint X.normalization} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, X.fromNormalization_eq_genericPoint_iff]

/-- For any irreducible scheme `Z` and morphism `h : Z ⟶ X.normalization`, the composite
`h ≫ X.fromNormalization` is dominant if and only if `h` is dominant. -/
theorem Scheme.isDominant_comp_fromNormalization_iff {Z X : Scheme.{u}} [IrreducibleSpace Z]
    [IsIntegral X] (h : Z ⟶ X.normalization) :
    IsDominant (h ≫ X.fromNormalization) ↔ IsDominant h := by
  rw [isDominant_iff_genericPoint_eq, isDominant_iff_genericPoint_eq, Scheme.Hom.comp_apply,
    X.fromNormalization_eq_genericPoint_iff]

/-- **Open-subscheme isomorphism criterion (normal-locus form)**: for any integral scheme `X` and
open subscheme `W : X.Opens` (with no finiteness or Noetherian assumptions), the restricted
normalization morphism `X.fromNormalization ∣_ W` is an isomorphism if and only if
`(W : Set X) ⊆ X.normalLocus`. -/
theorem Scheme.isIso_morphismRestrict_fromNormalization_iff_subset_normalLocus
    (X : Scheme.{u}) [IsIntegral X] (W : X.Opens) :
    IsIso (X.fromNormalization ∣_ W) ↔ (W : Set X) ⊆ X.normalLocus := by
  rw [← X.isNormalScheme_opens_iff_subset_normalLocus]
  refine ⟨fun _ ↦ TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion
    (inv (X.fromNormalization ∣_ W)), fun hW ↦ ?_⟩
  have hW_sub : (W : Set X) ⊆ X.normalLocus :=
    X.isNormalScheme_opens_iff_subset_normalLocus.mp hW
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun x ↦ ?_
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset x.property
  have hUW' : U ≤ W := hUW
  let U' : (W : Scheme.{u}).Opens := W.ι ⁻¹ᵁ U
  have h_img : W.ι ''ᵁ U' = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hUW']
  have : Nonempty U := ⟨⟨x.val, hxU⟩⟩
  have : IsDomain Γ(X, U) :=
    (affine_isIntegral_iff Γ(X, U)).mp (isIntegral_of_isOpenImmersion hU.fromSpec)
  have : IsIntegrallyClosed Γ(X, U) :=
    hU.isIntegrallyClosed_iff_forall_stalk.mpr fun y hy ↦
      (X.mem_normalLocus_iff.mp (hW_sub (hUW hy))).2
  have hisoU : IsIso (X.fromNormalization ∣_ U) :=
    TauCeti.AlgebraicGeometry.isIso_morphismRestrict_fromNormalization_of_isIntegrallyClosed hU
  let eArrow := morphismRestrictRestrict X.fromNormalization W U' ≪≫
    morphismRestrictEq X.fromNormalization h_img
  refine ⟨U', hxU, ?_⟩
  rw [(MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff eArrow,
    MorphismProperty.isomorphisms.iff]
  exact hisoU

/-- **Open-subscheme isomorphism criterion (`IsNormalScheme` form)**: for any integral scheme `X`
and open subscheme `W : X.Opens` (with no finiteness or Noetherian assumptions),
`X.fromNormalization ∣_ W` is an isomorphism if and only if `W` is a normal scheme. -/
theorem Scheme.isIso_morphismRestrict_fromNormalization_iff_isNormalScheme
    (X : Scheme.{u}) [IsIntegral X] (W : X.Opens) :
    IsIso (X.fromNormalization ∣_ W) ↔ TauCeti.AlgebraicGeometry.IsNormalScheme W := by
  rw [X.isIso_morphismRestrict_fromNormalization_iff_subset_normalLocus,
    X.isNormalScheme_opens_iff_subset_normalLocus]

/-- On an integral scheme `X` (with no finiteness or Noetherian assumptions), the normalization
morphism `X.fromNormalization : X.normalization ⟶ X` is an isomorphism if and only if `X` is a
normal scheme. -/
theorem Scheme.isIso_fromNormalization_iff_isNormalScheme (X : Scheme.{u}) [IsIntegral X] :
    IsIso X.fromNormalization ↔ TauCeti.AlgebraicGeometry.IsNormalScheme X := by
  refine ⟨fun _ ↦ TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion
    (inv X.fromNormalization), fun _ ↦ ?_⟩
  have : IsIso (X.fromNormalization ∣_ ⊤) :=
    (X.isIso_morphismRestrict_fromNormalization_iff_isNormalScheme ⊤).mpr inferInstance
  have : IsIso (⊤ : X.Opens).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Scheme.Opens.opensRange_ι ⊤)
  have : IsIso (X.fromNormalization ⁻¹ᵁ ⊤).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Scheme.Opens.opensRange_ι _)
  have : IsIso ((X.fromNormalization ⁻¹ᵁ ⊤).ι ≫ X.fromNormalization) := by
    rw [← morphismRestrict_ι X.fromNormalization ⊤]
    infer_instance
  exact IsIso.of_isIso_comp_left (X.fromNormalization ⁻¹ᵁ ⊤).ι X.fromNormalization

/-- For any normal integral scheme `X`, `X.fromNormalization` is an isomorphism. -/
instance Scheme.isIso_fromNormalization (X : Scheme.{u}) [IsIntegral X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] : IsIso X.fromNormalization :=
  X.isIso_fromNormalization_iff_isNormalScheme.mpr inferInstance

/-- The open immersion `U.ι : U ⟶ X` of a nonempty open of an irreducible scheme is dominant. -/
instance Scheme.Opens.isDominant_ι_of_nonempty (X : Scheme.{u}) [IrreducibleSpace X]
    (U : X.Opens) [Nonempty U] : IsDominant U.ι :=
  have : IrreducibleSpace U := U.ι.isOpenEmbedding.irreducibleSpace
  isDominant_iff_genericPoint_eq.mpr (genericPoint_eq_of_isOpenImmersion U.ι)

/-- For a nonempty open subscheme `U` of an integral scheme `X`, the generic-point morphism of `U`
is the Cartesian pullback of `X.fromSpecStalk (genericPoint X)` along `U.ι`. -/
theorem Scheme.isPullback_fromSpecStalk_genericPoint_opens (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [Nonempty U] :
    IsPullback (Spec.map U.ι.functionFieldMap)
      ((U : Scheme.{u}).fromSpecStalk (genericPoint U))
      (X.fromSpecStalk (genericPoint X)) U.ι := by
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have htop : X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U.ι.opensRange = ⊤ := by
    rw [Scheme.Opens.opensRange_ι]
    exact TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hη
  let hspec : U.ι (genericPoint U) ⤳ genericPoint X :=
    specializes_of_eq U.ι.genericPoint_eq_of_isDominant
  let hspec_inv : genericPoint X ⤳ U.ι (genericPoint U) :=
    specializes_of_eq U.ι.genericPoint_eq_of_isDominant.symm
  have : IsIso (X.presheaf.stalkSpecializes hspec) :=
    ⟨⟨X.presheaf.stalkSpecializes hspec_inv, by simp, by simp⟩⟩
  have hφ :
      X.presheaf.stalkSpecializes hspec ≫ U.ι.stalkMap (genericPoint U) =
        U.ι.functionFieldMap := by
    rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hiso_map : IsIso (Spec.map U.ι.functionFieldMap) := by
    have : IsIso U.ι.functionFieldMap := by rw [← hφ]; infer_instance
    change IsIso (Scheme.Spec.map U.ι.functionFieldMap.op)
    infer_instance
  have hrange : (Spec.map U.ι.functionFieldMap).opensRange = ⊤ := by
    ext z
    exact ⟨fun _ ↦ trivial, fun _ ↦ (Spec.map U.ι.functionFieldMap).surjective z⟩
  exact (IsOpenImmersion.isPullback ((U : Scheme.{u}).fromSpecStalk (genericPoint U))
    (Spec.map U.ι.functionFieldMap) U.ι (X.fromSpecStalk (genericPoint X))
    U.ι.SpecMap_functionFieldMap_fromSpecStalk
    (htop.trans hrange.symm)).flip

/-- For every nonempty open subscheme `U` of an integral scheme `X`, the normalization
`(U : Scheme.{u}).normalization` is canonically isomorphic over `U` to the preimage open subscheme
`(X.fromNormalization ⁻¹ᵁ U : Scheme.{u})` of `X.normalization`. -/
noncomputable def Scheme.opensNormalizationIso (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [Nonempty U] :
    (U : Scheme.{u}).normalization ≅ (X.fromNormalization ⁻¹ᵁ U : Scheme.{u}) :=
  (Scheme.Hom.isPullback_normalizationMapSq_of_smooth
    (X.isPullback_fromSpecStalk_genericPoint_opens U)).isoPullback ≪≫
    pullbackRestrictIsoRestrict X.fromNormalization U

/-- Definitional characterization of `AlgebraicGeometry.Scheme.opensNormalizationIso`. -/
theorem Scheme.opensNormalizationIso_def (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [Nonempty U] :
    X.opensNormalizationIso U =
      (Scheme.Hom.isPullback_normalizationMapSq_of_smooth
        (X.isPullback_fromSpecStalk_genericPoint_opens U)).isoPullback ≪≫
        pullbackRestrictIsoRestrict X.fromNormalization U := rfl

/-- Compatibility of `(X.opensNormalizationIso U).hom` with the restricted normalization
projection `X.fromNormalization ∣_ U`. -/
@[reassoc (attr := simp)]
theorem Scheme.opensNormalizationIso_hom_morphismRestrict (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [Nonempty U] :
    (X.opensNormalizationIso U).hom ≫ (X.fromNormalization ∣_ U) =
      (U : Scheme.{u}).fromNormalization := by
  let e₁ : (U : Scheme.{u}).normalization ≅ pullback X.fromNormalization U.ι :=
    (Scheme.Hom.isPullback_normalizationMapSq_of_smooth
      (X.isPullback_fromSpecStalk_genericPoint_opens U)).isoPullback
  let e₂ : pullback X.fromNormalization U.ι ≅ (X.fromNormalization ⁻¹ᵁ U : Scheme.{u}) :=
    pullbackRestrictIsoRestrict X.fromNormalization U
  change (e₁ ≪≫ e₂).hom ≫ (X.fromNormalization ∣_ U) = _
  rw [Iso.trans_hom, Category.assoc, pullbackRestrictIsoRestrict_hom_morphismRestrict]
  exact (Scheme.Hom.isPullback_normalizationMapSq_of_smooth
    (X.isPullback_fromSpecStalk_genericPoint_opens U)).isoPullback_hom_snd

/-- Compatibility of `(X.opensNormalizationIso U).inv` with `(U : Scheme).fromNormalization`. -/
@[reassoc (attr := simp)]
theorem Scheme.opensNormalizationIso_inv_fromNormalization (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [Nonempty U] :
    (X.opensNormalizationIso U).inv ≫ (U : Scheme.{u}).fromNormalization =
      X.fromNormalization ∣_ U := by
  rw [Iso.inv_comp_eq, opensNormalizationIso_hom_morphismRestrict]

/-- Composing `(X.opensNormalizationIso U).hom` with `(X.fromNormalization ⁻¹ᵁ U).ι` recovers the
induced square-functoriality morphism between normalizations. -/
@[reassoc (attr := simp)]
theorem Scheme.opensNormalizationIso_hom_ι (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [Nonempty U] :
    (X.opensNormalizationIso U).hom ≫ (X.fromNormalization ⁻¹ᵁ U).ι =
      Scheme.Hom.normalizationMapSq
        ((U : Scheme.{u}).fromSpecStalk (genericPoint U))
        (X.fromSpecStalk (genericPoint X))
        (Spec.map U.ι.functionFieldMap)
        U.ι
        U.ι.SpecMap_functionFieldMap_fromSpecStalk.symm := by
  let e₁ : (U : Scheme.{u}).normalization ≅ pullback X.fromNormalization U.ι :=
    (Scheme.Hom.isPullback_normalizationMapSq_of_smooth
      (X.isPullback_fromSpecStalk_genericPoint_opens U)).isoPullback
  let e₂ : pullback X.fromNormalization U.ι ≅ (X.fromNormalization ⁻¹ᵁ U : Scheme.{u}) :=
    pullbackRestrictIsoRestrict X.fromNormalization U
  change (e₁ ≪≫ e₂).hom ≫ (X.fromNormalization ⁻¹ᵁ U).ι = _
  rw [Iso.trans_hom, Category.assoc, pullbackRestrictIsoRestrict_hom_ι]
  exact (Scheme.Hom.isPullback_normalizationMapSq_of_smooth
    (X.isPullback_fromSpecStalk_genericPoint_opens U)).isoPullback_hom_fst

end Properties

section UniversalProperty

private lemma spec_to_normalization_eq {W X : Scheme.{u}} [IsIntegral W] [IsIntegral X]
    (g₁ g₂ : Spec W.functionField ⟶ X.normalization)
    (hg : g₁ ≫ X.fromNormalization = g₂ ≫ X.fromNormalization)
    [IsDominant (g₁ ≫ X.fromNormalization)] :
    g₁ = g₂ := by
  let L : CommRingCat.{u} := W.functionField
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have hU' : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  let V : X.normalization.Opens := X.fromNormalization ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU'.preimage X.fromNormalization
  have hsub : Subsingleton (Spec L) := by
    refine ⟨fun p q ↦ PrimeSpectrum.ext ?_⟩
    have hbot (I : Ideal W.functionField) (hI : I ≠ ⊤) : I = ⊥ :=
      (Ideal.eq_bot_or_top I).resolve_right hI
    exact (hbot p.asIdeal p.isPrime.ne_top).trans (hbot q.asIdeal q.isPrime.ne_top).symm
  have hη : (g₁ ≫ X.fromNormalization) (IsLocalRing.closedPoint L) = genericPoint X := by
    rw [Subsingleton.elim (IsLocalRing.closedPoint L) (genericPoint (Spec L))]
    exact (g₁ ≫ X.fromNormalization).genericPoint_eq_of_isDominant
  have hg₁U : (g₁ ≫ X.fromNormalization) ⁻¹ᵁ U = ⊤ :=
    Scheme.preimage_eq_top_of_closedPoint_mem (g₁ ≫ X.fromNormalization) (hη.symm ▸ hηU)
  have hg₁V : g₁ ⁻¹ᵁ V = ⊤ := hg₁U
  have hg₂V : g₂ ⁻¹ᵁ V = ⊤ := by
    change (g₂ ≫ X.fromNormalization) ⁻¹ᵁ U = ⊤; rwa [← hg]
  have hfac₁ :
      Spec.map (g₁.appLE V ⊤ hg₁V.ge) ≫ hV.fromSpec = (Spec L).isoSpec.inv ≫ g₁ := by
    rw [← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec g₁ hV (isAffineOpen_top _) hg₁V.ge
  have hfac₂ :
      Spec.map (g₂.appLE V ⊤ hg₂V.ge) ≫ hV.fromSpec = (Spec L).isoSpec.inv ≫ g₂ := by
    rw [← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec g₂ hV (isAffineOpen_top _) hg₂V.ge
  rw [← cancel_epi (Spec L).isoSpec.inv, ← hfac₁, ← hfac₂]
  congr 2
  let φ₁ := g₁.appLE V ⊤ hg₁V.ge
  let φ₂ := g₂.appLE V ⊤ hg₂V.ge
  have hcomp : X.fromNormalization.app U ≫ φ₁ = X.fromNormalization.app U ≫ φ₂ := by
    dsimp [φ₁, φ₂]
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    congr 1
  let γX := X.fromSpecStalk (genericPoint X)
  let : Algebra Γ(X, U) Γ(Spec X.functionField, γX ⁻¹ᵁ U) := (γX.app U).hom.toAlgebra
  have hfrac : IsFractionRing Γ(X, U) Γ(Spec X.functionField, γX ⁻¹ᵁ U) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint hU'
  have : Nonempty (⊤ : (Spec L).Opens) := ⟨⟨genericPoint (Spec L), trivial⟩⟩
  have hinj_base : Function.Injective (X.fromNormalization.app U ≫ φ₁) := by
    have heq_app :
        X.fromNormalization.app U ≫ φ₁ =
          (g₁ ≫ X.fromNormalization).appLE U ⊤ hg₁U.ge := by
      dsimp [φ₁]; rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rw [heq_app]
    exact (g₁ ≫ X.fromNormalization).appLE_injective_of_isDominant U ⊤ hg₁U.ge
  let eObj : Γ(X.normalization, V) ≃+*
      integralClosure Γ(X, U) Γ(Spec X.functionField, γX ⁻¹ᵁ U) :=
    (γX.normalizationObjIso hU').commRingCatIsoToRingEquiv
  have h_alg (r : Γ(X, U)) :
      (eObj (X.fromNormalization.app U r)).val =
        algebraMap Γ(X, U) Γ(Spec X.functionField, γX ⁻¹ᵁ U) r := by
    change ((γX.normalizationObjIso hU').hom ((γX.fromNormalization).app U r)).val = _
    rw [γX.fromNormalization_app hU', CommRingCat.comp_apply, Iso.inv_hom_id_apply]; rfl
  ext b
  obtain ⟨⟨a, s⟩, hbs⟩ := IsLocalization.surj (Γ(X, U))⁰ (eObj b).val
  have hb_eq : b * X.fromNormalization.app U s.val = X.fromNormalization.app U a := by
    apply eObj.injective; apply Subtype.ext
    rw [map_mul, Subalgebra.coe_mul, h_alg, h_alg]; exact hbs
  have hmul :
      φ₁ b * (X.fromNormalization.app U ≫ φ₁) s.val =
        φ₂ b * (X.fromNormalization.app U ≫ φ₁) s.val := by
    calc
      φ₁ b * (X.fromNormalization.app U ≫ φ₁) s.val
          = φ₁ (b * X.fromNormalization.app U s.val) := by rw [CommRingCat.comp_apply, map_mul]
      _ = (X.fromNormalization.app U ≫ φ₁) a := by rw [hb_eq, CommRingCat.comp_apply]
      _ = (X.fromNormalization.app U ≫ φ₂) a := by rw [hcomp]
      _ = φ₂ (b * X.fromNormalization.app U s.val) := by rw [hb_eq, CommRingCat.comp_apply]
      _ = φ₂ b * (X.fromNormalization.app U ≫ φ₁) s.val := by
            rw [hcomp, CommRingCat.comp_apply, map_mul]
  have hs_ne : (X.fromNormalization.app U ≫ φ₁) s.val ≠ 0 := fun h0 ↦
    mem_nonZeroDivisors_iff_ne_zero.mp s.property (hinj_base (h0.trans (map_zero _).symm))
  have : IsDomain Γ(Spec L, ⊤) :=
    (Scheme.ΓSpecIso L).commRingCatIsoToRingEquiv.toMulEquiv.isDomain L
  exact mul_right_cancel₀ hs_ne hmul

/-- Cancellation on the right by `X.fromNormalization`: any two morphisms `g₁, g₂ : W ⟶
X.normalization` from an integral scheme `W` whose common post-composition with
`X.fromNormalization` is dominant are equal. -/
theorem Scheme.Hom.cancel_fromNormalization {W X : Scheme.{u}} [IsIntegral W] [IsIntegral X]
    {g₁ g₂ : W ⟶ X.normalization}
    (hg : g₁ ≫ X.fromNormalization = g₂ ≫ X.fromNormalization)
    [IsDominant (g₁ ≫ X.fromNormalization)] :
    g₁ = g₂ := by
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant
    (W.fromSpecStalk (genericPoint W)) X.fromNormalization hg ?_
  have hcomp :
      (W.fromSpecStalk (genericPoint W) ≫ g₁) ≫ X.fromNormalization =
        (W.fromSpecStalk (genericPoint W) ≫ g₂) ≫ X.fromNormalization := by
    rw [Category.assoc, Category.assoc, hg]
  have : IsDominant ((W.fromSpecStalk (genericPoint W) ≫ g₁) ≫ X.fromNormalization) := by
    rw [Category.assoc]; infer_instance
  exact spec_to_normalization_eq
    (W.fromSpecStalk (genericPoint W) ≫ g₁)
    (W.fromSpecStalk (genericPoint W) ≫ g₂) hcomp

/-- **Universal property of normalization (lift)**: for any normal integral scheme `Z`, integral
scheme `X` (with neither `Z` nor `X` assumed Noetherian, separated, or quasi-compact), and dominant
morphism `f : Z ⟶ X`, this is the unique dominant morphism `Z ⟶ X.normalization` lifting `f`
across `X.fromNormalization`. -/
@[stacks 035Q]
noncomputable def Scheme.Hom.liftNormalization {Z X : Scheme.{u}} [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X]
    (f : Z ⟶ X) [IsDominant f] : Z ⟶ X.normalization :=
  inv Z.fromNormalization ≫
    Scheme.Hom.normalizationMapSq
      (Z.fromSpecStalk (genericPoint Z))
      (X.fromSpecStalk (genericPoint X))
      (Spec.map f.functionFieldMap)
      f
      f.SpecMap_functionFieldMap_fromSpecStalk.symm

/-- Definitional characterization of `AlgebraicGeometry.Scheme.Hom.liftNormalization`. -/
theorem Scheme.Hom.liftNormalization_def {Z X : Scheme.{u}} [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X] (f : Z ⟶ X) [IsDominant f] :
    f.liftNormalization =
      inv Z.fromNormalization ≫
        Scheme.Hom.normalizationMapSq (Z.fromSpecStalk (genericPoint Z))
          (X.fromSpecStalk (genericPoint X)) (Spec.map f.functionFieldMap) f
          f.SpecMap_functionFieldMap_fromSpecStalk.symm := rfl

/-- Composing `f.liftNormalization` with `X.fromNormalization` recovers `f`. -/
@[reassoc (attr := simp)]
theorem Scheme.Hom.liftNormalization_fromNormalization {Z X : Scheme.{u}} [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X]
    (f : Z ⟶ X) [IsDominant f] :
    f.liftNormalization ≫ X.fromNormalization = f := by
  let m : Z.normalization ⟶ X.normalization :=
    Scheme.Hom.normalizationMapSq (Z.fromSpecStalk (genericPoint Z))
      (X.fromSpecStalk (genericPoint X)) (Spec.map f.functionFieldMap) f
      f.SpecMap_functionFieldMap_fromSpecStalk.symm
  have hm : m ≫ X.fromNormalization = Z.fromNormalization ≫ f :=
    Scheme.Hom.normalizationMapSq_fromNormalization _ _ _ _ _
  change (inv Z.fromNormalization ≫ m) ≫ X.fromNormalization = f
  rw [Category.assoc, hm, IsIso.inv_hom_id_assoc]

/-- The canonical lift `f.liftNormalization : Z ⟶ X.normalization` of a dominant morphism `f` is
dominant. -/
instance Scheme.Hom.isDominant_liftNormalization {Z X : Scheme.{u}} [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X]
    (f : Z ⟶ X) [IsDominant f] :
    IsDominant f.liftNormalization := by
  rw [← Scheme.isDominant_comp_fromNormalization_iff f.liftNormalization,
    f.liftNormalization_fromNormalization]
  infer_instance

/-- Compatibility of `f.liftNormalization` with the canonical generic-point morphisms and
`X.toNormalization`. -/
@[reassoc (attr := simp)]
theorem Scheme.fromSpecStalk_liftNormalization {Z X : Scheme.{u}} [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X]
    (f : Z ⟶ X) [IsDominant f] :
    Z.fromSpecStalk (genericPoint Z) ≫ f.liftNormalization =
      Spec.map f.functionFieldMap ≫ X.toNormalization := by
  let m : Z.normalization ⟶ X.normalization :=
    Scheme.Hom.normalizationMapSq (Z.fromSpecStalk (genericPoint Z))
      (X.fromSpecStalk (genericPoint X)) (Spec.map f.functionFieldMap) f
      f.SpecMap_functionFieldMap_fromSpecStalk.symm
  have hZ : Z.fromSpecStalk (genericPoint Z) ≫ inv Z.fromNormalization = Z.toNormalization := by
    rw [IsIso.comp_inv_eq, Z.toNormalization_fromNormalization]
  change Z.fromSpecStalk (genericPoint Z) ≫ inv Z.fromNormalization ≫ m =
    Spec.map f.functionFieldMap ≫ X.toNormalization
  rw [← Category.assoc, hZ]
  exact Scheme.Hom.toNormalization_normalizationMapSq _ _ _ _ _

/-- **Uniqueness of the normalization lift**: any morphism `g : Z ⟶ X.normalization` from a normal
integral scheme `Z` satisfying `g ≫ X.fromNormalization = f` for a dominant morphism `f : Z ⟶ X`
equals `f.liftNormalization`. -/
theorem Scheme.Hom.eq_liftNormalization {Z X : Scheme.{u}} [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X]
    {f : Z ⟶ X} [IsDominant f] {g : Z ⟶ X.normalization}
    (hg : g ≫ X.fromNormalization = f) :
    g = f.liftNormalization := by
  have : IsDominant (g ≫ X.fromNormalization) := by rw [hg]; infer_instance
  exact Scheme.Hom.cancel_fromNormalization (hg.trans f.liftNormalization_fromNormalization.symm)

/-- **Universal property of normalization (`∃!` form)**: for any normal integral scheme `Z`,
integral scheme `X`, and dominant morphism `f : Z ⟶ X`, there exists a unique dominant morphism
`g : Z ⟶ X.normalization` such that `g ≫ X.fromNormalization = f`. -/
@[stacks 035Q]
theorem Scheme.Hom.existsUnique_liftNormalization {Z X : Scheme.{u}} [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X]
    (f : Z ⟶ X) [IsDominant f] :
    ∃! g : Z ⟶ X.normalization, IsDominant g ∧ g ≫ X.fromNormalization = f :=
  ⟨f.liftNormalization, ⟨inferInstance, f.liftNormalization_fromNormalization⟩,
    fun _ ⟨_, hg⟩ ↦ Scheme.Hom.eq_liftNormalization hg⟩

/-- Post-composition with `X.fromNormalization` induces a canonical equivalence between dominant
morphisms `Z ⟶ X.normalization` and dominant morphisms `Z ⟶ X` for any normal integral scheme
`Z` and integral scheme `X`. -/
noncomputable def Scheme.dominantToNormalizationEquiv (Z X : Scheme.{u}) [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X] :
    {h : Z ⟶ X.normalization // IsDominant h} ≃ {f : Z ⟶ X // IsDominant f} where
  toFun h := have := h.property; ⟨h.val ≫ X.fromNormalization, inferInstance⟩
  invFun f := have := f.property; ⟨f.val.liftNormalization, inferInstance⟩
  left_inv h := by ext1; have := h.property; exact (Scheme.Hom.eq_liftNormalization rfl).symm
  right_inv f := by ext1; have := f.property; exact f.val.liftNormalization_fromNormalization

/-- Explicit forward and inverse characterizations of `Scheme.dominantToNormalizationEquiv`. -/
theorem Scheme.dominantToNormalizationEquiv_def (Z X : Scheme.{u}) [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X]
    (h : {h : Z ⟶ X.normalization // IsDominant h})
    (f : {f : Z ⟶ X // IsDominant f}) :
    (Scheme.dominantToNormalizationEquiv Z X h).val = h.val ≫ X.fromNormalization ∧
      ((Scheme.dominantToNormalizationEquiv Z X).symm f).val =
        (have := f.property; f.val.liftNormalization) := ⟨rfl, rfl⟩

/-- The underlying morphism of `Scheme.dominantToNormalizationEquiv Z X h` is
`h.1 ≫ X.fromNormalization`. -/
@[simp]
theorem Scheme.dominantToNormalizationEquiv_apply_coe {Z X : Scheme.{u}} [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X]
    (h : {h : Z ⟶ X.normalization // IsDominant h}) :
    (Scheme.dominantToNormalizationEquiv Z X h).val = h.val ≫ X.fromNormalization := rfl

/-- The underlying morphism of `(Scheme.dominantToNormalizationEquiv Z X).symm f` is
`f.1.liftNormalization`. -/
@[simp]
theorem Scheme.dominantToNormalizationEquiv_symm_apply_coe {Z X : Scheme.{u}} [IsIntegral Z]
    [TauCeti.AlgebraicGeometry.IsNormalScheme Z] [IsIntegral X]
    (f : {f : Z ⟶ X // IsDominant f}) :
    ((Scheme.dominantToNormalizationEquiv Z X).symm f).val =
      (have := f.property; f.val.liftNormalization) := rfl

/-- **Functoriality of absolute normalization**: every dominant morphism `f : X ⟶ Y` of integral
schemes induces a canonical dominant morphism `f.normalizationDomMap : X.normalization ⟶
Y.normalization` intertwining `X.fromNormalization` and `Y.fromNormalization`. -/
@[stacks 035Q]
noncomputable def Scheme.Hom.normalizationDomMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : X.normalization ⟶ Y.normalization :=
  (X.fromNormalization ≫ f).liftNormalization

/-- Definitional characterization of `AlgebraicGeometry.Scheme.Hom.normalizationDomMap`. -/
theorem Scheme.Hom.normalizationDomMap_def {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] :
    f.normalizationDomMap = (X.fromNormalization ≫ f).liftNormalization := rfl

/-- The induced morphism `f.normalizationDomMap` between normalizations is dominant. -/
instance Scheme.Hom.isDominant_normalizationDomMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] :
    IsDominant f.normalizationDomMap := by
  rw [normalizationDomMap_def]; infer_instance

/-- Commutativity of `f.normalizationDomMap` with `X.fromNormalization` and `Y.fromNormalization`.
-/
@[reassoc (attr := simp)]
theorem Scheme.Hom.normalizationDomMap_fromNormalization {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    f.normalizationDomMap ≫ Y.fromNormalization = X.fromNormalization ≫ f :=
  (X.fromNormalization ≫ f).liftNormalization_fromNormalization

/-- Uniqueness characterization of `f.normalizationDomMap`: any morphism
`g : X.normalization ⟶ Y.normalization` satisfying `g ≫ Y.fromNormalization =
X.fromNormalization ≫ f` equals `f.normalizationDomMap`. -/
theorem Scheme.Hom.eq_normalizationDomMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] {g : X.normalization ⟶ Y.normalization}
    (hg : g ≫ Y.fromNormalization = X.fromNormalization ≫ f) :
    g = f.normalizationDomMap :=
  Scheme.Hom.eq_liftNormalization hg

/-- Absolute normalization preserves identity morphisms. -/
@[simp]
theorem Scheme.Hom.normalizationDomMap_id (X : Scheme.{u}) [IsIntegral X] :
    Scheme.Hom.normalizationDomMap (𝟙 X) = 𝟙 X.normalization :=
  (Scheme.Hom.eq_normalizationDomMap (𝟙 X) (by rw [Category.id_comp, Category.comp_id])).symm

/-- Absolute normalization preserves compositions of dominant morphisms of integral schemes. -/
@[reassoc (attr := simp)]
theorem Scheme.Hom.normalizationDomMap_comp {X Y W : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral W] (f : X ⟶ Y) (g : Y ⟶ W) [IsDominant f] [IsDominant g] :
    f.normalizationDomMap ≫ g.normalizationDomMap = (f ≫ g).normalizationDomMap :=
  Scheme.Hom.eq_normalizationDomMap (f ≫ g)
    (by rw [Category.assoc, g.normalizationDomMap_fromNormalization,
      f.normalizationDomMap_fromNormalization_assoc])

end UniversalProperty

section Witnesses

/-- Domain-authentic positive witness: `Spec (.of ℤ)` is an integral scheme. -/
theorem Scheme.isIntegral_spec_int : IsIntegral (Spec (.of ℤ)) := inferInstance

/-- Domain-authentic positive witness: because `ℤ` is an integrally closed domain, the absolute
normalization morphism `(Spec (.of ℤ)).fromNormalization` is an isomorphism. -/
theorem Scheme.isIso_fromNormalization_spec_int : IsIso (Spec (.of ℤ)).fromNormalization :=
  inferInstance

/-- Non-vacuity witness: there exists a nontrivial integral scheme whose absolute normalization
morphism `fromNormalization` is an isomorphism. -/
theorem Scheme.exists_nontrivial_isIntegral_isIso_fromNormalization :
    ∃ X : Scheme.{0}, Nontrivial X ∧ ∃ (_ : IsIntegral X), IsIso X.fromNormalization :=
  ⟨Spec (.of ℤ), AlgebraicGeometry.nontrivial_spec_int, inferInstance, inferInstance⟩

/-- The coordinate subalgebra `ℚ[t², t³] ⊆ ℚ[t]` of the rational cuspidal plane curve. -/
noncomputable def cuspidalSubalgebraRat : Subalgebra ℚ ℚ[X] :=
  Algebra.adjoin ℚ {(Polynomial.X ^ 2 : ℚ[X]), Polynomial.X ^ 3}

/-- Definitional characterization of `AlgebraicGeometry.cuspidalSubalgebraRat`. -/
theorem cuspidalSubalgebraRat_def :
    cuspidalSubalgebraRat = Algebra.adjoin ℚ {(Polynomial.X ^ 2 : ℚ[X]), Polynomial.X ^ 3} :=
  rfl

private lemma coeff_one_eq_zero_of_mem_cuspidalSubalgebraRat {p : ℚ[X]}
    (hp : p ∈ cuspidalSubalgebraRat) : p.coeff 1 = 0 := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · rintro y (rfl | rfl) <;> simp
  · intro q; simp
  · intro f g _ _ hf hg; simp [hf, hg]
  · intro f g _ _ hf hg
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hf, hg]

private lemma X_notMem_cuspidalSubalgebraRat :
    (Polynomial.X : ℚ[X]) ∉ cuspidalSubalgebraRat := fun hX ↦
  one_ne_zero (by simpa using coeff_one_eq_zero_of_mem_cuspidalSubalgebraRat hX : (1 : ℚ) = 0)

/-- The rational cuspidal coordinate ring `cuspidalSubalgebraRat` is not integrally closed:
`t = t³ / t²` lies in its fraction field and satisfies `T² - t² = 0` without belonging to
`cuspidalSubalgebraRat`. -/
theorem not_isIntegrallyClosed_cuspidalSubalgebraRat :
    ¬ IsIntegrallyClosed cuspidalSubalgebraRat := by
  intro hIC
  let A := cuspidalSubalgebraRat
  let K := FractionRing A
  let x2 : A := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩
  let x3 : A := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩
  have hx2_ne : x2 ≠ 0 := fun h0 ↦
    pow_ne_zero 2 Polynomial.X_ne_zero (congrArg Subtype.val h0)
  have hx2K_ne : algebraMap A K x2 ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hx2_ne
  let t : K := algebraMap A K x3 / algebraMap A K x2
  have ht_mul : t * algebraMap A K x2 = algebraMap A K x3 := div_mul_cancel₀ _ hx2K_ne
  have ht_sq : t ^ 2 = algebraMap A K x2 := by
    have hrel : x3 ^ 2 = x2 ^ 3 := Subtype.ext (by dsimp [x2, x3]; ring)
    refine mul_right_cancel₀ (pow_ne_zero 2 hx2K_ne) ?_
    calc
      t ^ 2 * algebraMap A K x2 ^ 2 = (t * algebraMap A K x2) ^ 2 := by ring
      _ = algebraMap A K (x3 ^ 2) := by rw [ht_mul, map_pow]
      _ = algebraMap A K (x2 ^ 3) := by rw [hrel]
      _ = algebraMap A K x2 * algebraMap A K x2 ^ 2 := by rw [pow_succ', map_mul, map_pow]
  have ht_int : _root_.IsIntegral A t :=
    ⟨Polynomial.X ^ 2 - Polynomial.C x2, Polynomial.monic_X_pow_sub_C x2 two_ne_zero, by
      simp [ht_sq]⟩
  obtain ⟨a, ha⟩ := hIC.isIntegral_iff.mp ht_int
  have ha_mul : a * x2 = x3 := IsFractionRing.injective A K (by rw [map_mul, ha, ht_mul])
  have ha_val : a.val = Polynomial.X := by
    refine mul_right_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) ?_
    calc
      a.val * Polynomial.X ^ 2 = (a * x2).val := rfl
      _ = x3.val := congrArg Subtype.val ha_mul
      _ = Polynomial.X * Polynomial.X ^ 2 := by dsimp [x3]; ring
  exact X_notMem_cuspidalSubalgebraRat (ha_val ▸ a.property)

/-- The cuspidal curve `Spec (.of cuspidalSubalgebraRat)` has a nontrivial underlying topological
space (containing both the generic point and the singular origin). -/
theorem Scheme.nontrivial_spec_cuspidalSubalgebraRat :
    Nontrivial (Spec (.of cuspidalSubalgebraRat)) := by
  let φ : cuspidalSubalgebraRat →+* ℚ :=
    (Polynomial.evalRingHom 0).comp cuspidalSubalgebraRat.val.toRingHom
  have hsurj : Function.Surjective φ := fun q ↦
    ⟨algebraMap ℚ cuspidalSubalgebraRat q, by simp [φ]⟩
  let m : PrimeSpectrum cuspidalSubalgebraRat :=
    ⟨RingHom.ker φ, (RingHom.ker_isMaximal_of_surjective φ hsurj).isPrime⟩
  refine ⟨(⊥ : PrimeSpectrum cuspidalSubalgebraRat), m, fun heq ↦ ?_⟩
  let x2 : cuspidalSubalgebraRat := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩
  have hx2_mem : x2 ∈ m.asIdeal := by change φ x2 = 0; simp [φ, x2]
  have hm_bot : m.asIdeal = ⊥ := (congrArg PrimeSpectrum.asIdeal heq).symm
  rw [hm_bot] at hx2_mem
  exact pow_ne_zero 2 Polynomial.X_ne_zero (congrArg Subtype.val (Ideal.mem_bot.mp hx2_mem))

/-- The cuspidal curve `Spec (.of cuspidalSubalgebraRat)` is not a normal scheme. -/
theorem Scheme.not_isNormalScheme_spec_cuspidalSubalgebraRat :
    ¬ TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of cuspidalSubalgebraRat)) := by
  rw [TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff]
  exact not_isIntegrallyClosed_cuspidalSubalgebraRat

/-- Domain-authentic negative witness: the normalization morphism of the rational cuspidal curve
`Spec (.of cuspidalSubalgebraRat)` is not an isomorphism. -/
theorem Scheme.not_isIso_fromNormalization_spec_cuspidalSubalgebraRat :
    ¬ IsIso (Spec (.of cuspidalSubalgebraRat)).fromNormalization := by
  rw [(Spec (.of cuspidalSubalgebraRat)).isIso_fromNormalization_iff_isNormalScheme]
  exact Scheme.not_isNormalScheme_spec_cuspidalSubalgebraRat

/-- Non-tautology witness: there exists a nontrivial integral scheme whose absolute normalization
morphism `fromNormalization` is not an isomorphism. -/
theorem Scheme.exists_nontrivial_isIntegral_not_isIso_fromNormalization :
    ∃ X : Scheme.{0}, Nontrivial X ∧ ∃ (_ : IsIntegral X), ¬ IsIso X.fromNormalization :=
  ⟨Spec (.of cuspidalSubalgebraRat), Scheme.nontrivial_spec_cuspidalSubalgebraRat, inferInstance,
    Scheme.not_isIso_fromNormalization_spec_cuspidalSubalgebraRat⟩

end Witnesses

end AlgebraicGeometry
