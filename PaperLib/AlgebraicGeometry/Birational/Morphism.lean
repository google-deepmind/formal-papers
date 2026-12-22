module

public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

import PaperLib.AlgebraicGeometry.Cover.Refinement
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Birational Morphisms, Maximal Isomorphism Loci, and Exceptional Loci

This module develops birational morphisms of arbitrary schemes (`AlgebraicGeometry.IsBirational`),
their bridge with proper birational modifications (`TauCeti.AlgebraicGeometry.IsModification`),
their maximal base isomorphism open (`AlgebraicGeometry.Scheme.Hom.maxIsoOpen`) and closed
exceptional locus (`AlgebraicGeometry.Scheme.Hom.exceptionalLocus`), generic-stalk and
function-field isomorphisms on irreducible schemes, birationality of blowup projections away from
nowhere-dense centers at full scheme-theoretic generality, and concrete separation witnesses on the
affine line $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X]$.

## Main declarations

* `AlgebraicGeometry.IsBirational`, `AlgebraicGeometry.isBirational_iff`: Prop-valued mixin class
  for scheme morphisms restricting to an isomorphism over a topologically dense open subscheme of
  the target with topologically dense preimage in the source.
* `AlgebraicGeometry.IsModification.toIsBirational`,
  `AlgebraicGeometry.isModification_iff_isProper_and_isBirational`,
  `AlgebraicGeometry.IsBirational.isModification_iff_isProper`,
  `AlgebraicGeometry.IsBirational.isModification`: characterizations bridging `IsBirational` and
  `TauCeti.AlgebraicGeometry.IsModification`.
* `AlgebraicGeometry.Scheme.Hom.maxIsoOpen`, `AlgebraicGeometry.Scheme.Hom.exceptionalLocus`,
  `AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_maxIsoOpen`,
  `AlgebraicGeometry.Scheme.Hom.le_maxIsoOpen_iff`,
  `AlgebraicGeometry.Scheme.Hom.maxIsoOpen_eq_top_iff`,
  `AlgebraicGeometry.isBirational_iff_dense_maxIsoOpen`,
  `AlgebraicGeometry.Scheme.Hom.exceptionalLocus_eq_empty_iff_isIso`,
  `AlgebraicGeometry.Scheme.Hom.exceptionalLocus_comp_subset`: Zariski gluing over the maximal
  isomorphism open, density characterization of birationality, and closedness, emptiness,
  nontriviality, and composition properties of exceptional loci.
* `AlgebraicGeometry.IsBirational.of_isIso`,
  `AlgebraicGeometry.IsBirational.of_isOpenImmersion_of_isDominant`,
  `AlgebraicGeometry.IsBirational.dense_preimage`,
  `AlgebraicGeometry.IsBirational.toIsDominant`, `AlgebraicGeometry.IsBirational.comp`,
  `AlgebraicGeometry.IsBirational.partialIso`, `AlgebraicGeometry.IsBirational.birationalOver`,
  `AlgebraicGeometry.IsBirational.birational`: permanence, dominance, multiplicative morphism
  property instances, and partial-isomorphism bridges.
* `AlgebraicGeometry.IsBirational.genericPoint_eq`,
  `AlgebraicGeometry.IsBirational.isIso_stalkMap_genericPoint`,
  `AlgebraicGeometry.IsBirational.isIso_functionFieldMap`,
  `AlgebraicGeometry.IsBirational.functionFieldRingEquiv`: generic-point preservation and
  isomorphisms of generic stalks and function fields on irreducible schemes.
* `AlgebraicGeometry.Scheme.IdealSheafData.isBirational_blowupToBase`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isModification_blowupToBase_of_isProper`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isModification_blowupToBase_of_fg`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isModification_blowupToBase_of_isLocallyNoetherian`:
  birationality and modification criteria for blowups away from nowhere-dense centers.
* `AlgebraicGeometry.affineLinePuncturedRatι`, `AlgebraicGeometry.affineLineOriginRatι`,
  `AlgebraicGeometry.exists_isBirational_not_isModification`,
  `AlgebraicGeometry.exists_isProper_not_isBirational`: concrete witnesses on
  $\mathrm{Spec}\,\mathbb{Q}[X]$ and nontrivial separation witnesses over $\mathbb{Q}$.
-/

@[expose] public section

universe u

open CategoryTheory MorphismProperty TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Polynomial

namespace AlgebraicGeometry

/-! ### 1. Birational morphisms, modifications, maximal isomorphism open, and exceptional locus -/

section Definitions

variable {X Y : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ Y` is *birational* if there exists a topologically dense open
subscheme `U ⊆ Y` whose preimage `f ⁻¹ᵁ U ⊆ X` is topologically dense in `X` and over which the
restricted morphism `f ∣_ U : f ⁻¹ᵁ U ⟶ U` is an isomorphism of schemes. -/
@[mk_iff]
class IsBirational (f : X ⟶ Y) : Prop where
  /-- Existence of a dense target open with dense preimage over which `f` restricts to an
  isomorphism. -/
  exists_isIso_morphismRestrict :
    ∃ U : Y.Opens, Dense (U : Set Y) ∧ Dense (f ⁻¹ᵁ U : Set X) ∧ IsIso (f ∣_ U)

namespace IsModification

/-- Every modification `f : X ⟶ Y` is a birational morphism. -/
instance (priority := 100) toIsBirational {f : X ⟶ Y} [hf : IsModification f] :
    IsBirational f where
  exists_isIso_morphismRestrict := hf.exists_isIso_morphismRestrict

end IsModification

/-- A scheme morphism `f : X ⟶ Y` is a modification if and only if it is both proper and
birational. -/
theorem isModification_iff_isProper_and_isBirational {f : X ⟶ Y} :
    IsModification f ↔ IsProper f ∧ IsBirational f :=
  ⟨fun hf ↦ ⟨hf.toIsProper, inferInstance⟩,
    fun ⟨_, hf⟩ ↦ { exists_isIso_morphismRestrict := hf.exists_isIso_morphismRestrict }⟩

/-- A birational morphism `f : X ⟶ Y` is a modification if and only if `f` is proper. -/
theorem IsBirational.isModification_iff_isProper {f : X ⟶ Y} [IsBirational f] :
    IsModification f ↔ IsProper f := by
  rw [isModification_iff_isProper_and_isBirational]
  exact and_iff_left ‹_›

/-- A birational morphism that is proper is a modification. -/
theorem IsBirational.isModification (f : X ⟶ Y) [IsBirational f] [IsProper f] :
    IsModification f :=
  IsBirational.isModification_iff_isProper.mpr ‹_›

end Definitions

namespace Scheme.Hom

section LociDefs

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The *maximal base isomorphism open* `U_iso(f) ⊆ Y` of a scheme morphism `f : X ⟶ Y`: the
supremum of all open subschemes `U ⊆ Y` over which `f ∣_ U : f ⁻¹ᵁ U ⟶ U` is an isomorphism. -/
def maxIsoOpen : Y.Opens :=
  sSup { U : Y.Opens | IsIso (f ∣_ U) }

/-- Definitional equation for the maximal base isomorphism open `f.maxIsoOpen`. -/
theorem maxIsoOpen_def :
    f.maxIsoOpen = sSup { U : Y.Opens | IsIso (f ∣_ U) } :=
  rfl

/-- The *exceptional locus* `Exc(f) ⊆ X` of a scheme morphism `f : X ⟶ Y`: the complement in `X`
of the preimage `f ⁻¹ᵁ f.maxIsoOpen` of the maximal base isomorphism open. -/
def exceptionalLocus : Set X :=
  (f ⁻¹ᵁ f.maxIsoOpen : Set X)ᶜ

/-- Definitional equation for the exceptional locus `f.exceptionalLocus`. -/
theorem exceptionalLocus_def :
    f.exceptionalLocus = (f ⁻¹ᵁ f.maxIsoOpen : Set X)ᶜ :=
  rfl

/-- A point `x : X` belongs to the exceptional locus `f.exceptionalLocus` if and only if `f x`
does not belong to `f.maxIsoOpen`. -/
@[simp, grind =]
theorem mem_exceptionalLocus_iff {x : X} :
    x ∈ f.exceptionalLocus ↔ f x ∉ f.maxIsoOpen :=
  Iff.rfl

/-- The exceptional locus of `f : X ⟶ Y` equals the preimage of the complement of
`f.maxIsoOpen` in `Y`. -/
theorem exceptionalLocus_eq_preimage_compl :
    f.exceptionalLocus = f ⁻¹' (f.maxIsoOpen : Set Y)ᶜ :=
  rfl

end LociDefs

end Scheme.Hom

/-! ### 2. Closure properties, dominance, partial isomorphisms, generic stalks, and blowups -/

namespace IsBirational

section ClosureProperties

variable {X Y Z : Scheme.{u}}

/-- Every isomorphism of schemes is a birational morphism, witnessed over the whole target `⊤`. -/
instance (priority := 100) of_isIso (f : X ⟶ Y) [IsIso f] : IsBirational f where
  exists_isIso_morphismRestrict := ⟨⊤, dense_univ, by simp [dense_univ], inferInstance⟩

/-- Every dominant open immersion of schemes is a birational morphism, witnessed over its open
range. -/
instance (priority := 100) of_isOpenImmersion_of_isDominant (f : X ⟶ Y)
    [IsOpenImmersion f] [IsDominant f] : IsBirational f where
  exists_isIso_morphismRestrict := by
    refine ⟨f.opensRange, f.denseRange, ?_, f.isIso_morphismRestrict_of_le_opensRange le_rfl⟩
    have hpre : f ⁻¹ᵁ f.opensRange = ⊤ := by
      ext x
      exact iff_of_true ⟨x, rfl⟩ trivial
    rw [hpre]
    exact dense_univ

/-- Under a birational morphism `f : X ⟶ Y`, the preimage `f ⁻¹ᵁ W` of every topologically dense
open `W ⊆ Y` is topologically dense in `X`. -/
theorem dense_preimage {f : X ⟶ Y} (hf : IsBirational f) {W : Y.Opens}
    (hW : Dense (W : Set Y)) : Dense (f ⁻¹ᵁ W : Set X) := by
  obtain ⟨U, _, hfU, hiso⟩ := hf.exists_isIso_morphismRestrict
  have := Opens.isDominant_ι hfU
  have hd := (hW.preimage U.ι.isOpenEmbedding.isOpenMap).preimage
    (f ∣_ U).isOpenEmbedding.isOpenMap
  refine ((f ⁻¹ᵁ U).ι.denseRange.dense_image (f ⁻¹ᵁ U).ι.continuous hd).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (Scheme.Hom.mem_preimage f).mpr (by
    simpa only [Set.mem_preimage, SetLike.mem_coe, ← Scheme.Hom.comp_apply,
      morphismRestrict_ι] using hx)

/-- Every birational morphism `f : X ⟶ Y` admits a topologically dense target open `W ⊆ Y` over
which `f ∣_ W` is an isomorphism and whose entire preimage `f ⁻¹ᵁ W` is contained in a prescribed
dense open `V ⊆ X`. -/
theorem exists_isIso_morphismRestrict_preimage_le {f : X ⟶ Y} (hf : IsBirational f)
    {V : X.Opens} (hV : Dense (V : Set X)) :
    ∃ W : Y.Opens, Dense (W : Set Y) ∧ f ⁻¹ᵁ W ≤ V ∧ IsIso (f ∣_ W) := by
  obtain ⟨U, hU, _, hiso⟩ := hf.exists_isIso_morphismRestrict
  have := Opens.isDominant_ι hU
  let T := (f ⁻¹ᵁ U).ι ⁻¹ᵁ V
  let W := U.ι ''ᵁ ((f ∣_ U) ''ᵁ T)
  have hW : Dense (W : Set Y) :=
    U.ι.denseRange.dense_image U.ι.continuous <|
      (f ∣_ U).denseRange.dense_image (f ∣_ U).continuous <|
        hV.preimage (f ⁻¹ᵁ U).ι.isOpenEmbedding.isOpenMap
  have hWU : W ≤ U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hpre : f ⁻¹ᵁ W = (f ⁻¹ᵁ U) ⊓ V := by
    dsimp only [W]
    rw [← image_morphismRestrict_preimage, Scheme.Hom.preimage_image_eq,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  refine ⟨W, hW, hpre ▸ inf_le_right, ?_⟩
  exact IsZariskiLocalAtTarget.restrict_of_le (isomorphisms Scheme) hiso hWU

/-- Every birational morphism is topologically dominant. -/
instance (priority := 100) toIsDominant (f : X ⟶ Y) [hf : IsBirational f] :
    IsDominant f := by
  rw [isDominant_iff, denseRange_iff_closure_range]
  obtain ⟨U, hU, _, hiso⟩ := hf.exists_isIso_morphismRestrict
  refine Set.eq_univ_of_subset (closure_mono ?_) hU.closure_eq
  rintro y (hy : y ∈ U)
  obtain ⟨x, hx⟩ := (f ∣_ U).surjective ⟨y, hy⟩
  exact ⟨x.val, by simpa only [morphismRestrict_base_coe] using congrArg Subtype.val hx⟩

/-- The composite of two birational morphisms is a birational morphism. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsBirational f] [hg : IsBirational g] :
    IsBirational (f ≫ g) where
  exists_isIso_morphismRestrict := by
    obtain ⟨V, hV, _, hfV⟩ := hf.exists_isIso_morphismRestrict
    obtain ⟨W, hW, hWV, hgW⟩ := hg.exists_isIso_morphismRestrict_preimage_le hV
    have hfW : IsIso (f ∣_ g ⁻¹ᵁ W) :=
      IsZariskiLocalAtTarget.restrict_of_le (isomorphisms Scheme) hfV hWV
    refine ⟨W, hW, ?_, ?_⟩
    · simpa only [Scheme.Hom.comp_preimage] using hf.dense_preimage (hg.dense_preimage hW)
    · rw [morphismRestrict_comp]
      exact IsIso.comp_isIso' hfW hgW

/-- Birational morphisms of schemes are stable under composition. -/
instance instIsStableUnderComposition : IsStableUnderComposition @IsBirational where
  comp_mem _ _ _ _ := inferInstance

/-- Birational morphisms contain identities and are stable under composition. -/
instance instIsMultiplicative : IsMultiplicative @IsBirational where
  id_mem _ := inferInstance

/-- A chosen partial isomorphism between `X` and `Y` induced by a birational morphism `f : X ⟶ Y`
by restricting `f` over a witnessing dense open of `Y`. -/
noncomputable def partialIso (f : X ⟶ Y) [hf : IsBirational f] : X.PartialIso Y :=
  let h := hf.exists_isIso_morphismRestrict
  have : IsIso (f ∣_ h.choose) := h.choose_spec.2.2
  { source := f ⁻¹ᵁ h.choose
    dense_source := h.choose_spec.2.1
    target := h.choose
    dense_target := h.choose_spec.1
    iso := asIso (f ∣_ h.choose) }

/-- The partial isomorphism `IsBirational.partialIso f` lies over `Y` via `f` and `𝟙 Y`. -/
theorem partialIso_isOver (f : X ⟶ Y) [IsBirational f] :
    (partialIso f).IsOver f (𝟙 Y) := by
  dsimp only [partialIso, Scheme.PartialIso.IsOver]
  rw [asIso_hom, Category.comp_id, morphismRestrict_ι]

/-- If `f : X ⟶ Y` is a birational morphism, then `X` (via `f`) and `Y` (via `𝟙 Y`) are birational
over `Y`. -/
theorem birationalOver (f : X ⟶ Y) [IsBirational f] :
    Scheme.BirationalOver f (𝟙 Y) :=
  ⟨partialIso f, partialIso_isOver f⟩

/-- If `f : X ⟶ Y` is a birational morphism, then `X` and `Y` are birational schemes. -/
theorem birational (f : X ⟶ Y) [IsBirational f] : X.Birational Y :=
  ⟨partialIso f⟩

end ClosureProperties

section IrreducibleFunctionField

/-- A birational morphism `f : X ⟶ Y` from an irreducible scheme `X` induces an isomorphism on
stalks `𝒪_{Y, f(η_X)} ⟶ 𝒪_{X, η_X}` at the generic point `η_X` of `X`. -/
instance isIso_stalkMap_genericPoint {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) [hf : IsBirational f] : IsIso (f.stalkMap (genericPoint X)) := by
  obtain ⟨U, _, hfU, hiso⟩ := hf.exists_isIso_morphismRestrict
  have hηX : genericPoint X ∈ f ⁻¹ᵁ U := by
    by_contra hnot
    obtain ⟨x, hx⟩ := hfU.nonempty
    have hcl : x ∈ closure ({genericPoint X} : Set X) := by
      rw [genericPoint_closure]
      trivial
    exact ((f ⁻¹ᵁ U).isOpen.isClosed_compl.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hnot) hcl) hx
  have hstalk : IsIso ((f ∣_ U).stalkMap ⟨genericPoint X, hηX⟩) :=
    ((isIso_iff_isIso_stalkMap (f ∣_ U)).mp hiso).2 ⟨genericPoint X, hηX⟩
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f U ⟨genericPoint X, hηX⟩)).mp
    ((MorphismProperty.isomorphisms.iff _).mpr hstalk)

variable {X Y : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace Y]

/-- A birational morphism between irreducible schemes maps the generic point of `X` to the generic
point of `Y`. -/
theorem genericPoint_eq (f : X ⟶ Y) [IsBirational f] :
    f (genericPoint X) = genericPoint Y :=
  f.genericPoint_eq_of_isDominant

/-- A birational morphism `f : X ⟶ Y` between irreducible schemes induces an isomorphism
`f.functionFieldMap : K(Y) ⟶ K(X)` on generic stalks (function fields when `X` and `Y` are
integral). -/
instance isIso_functionFieldMap (f : X ⟶ Y) [IsBirational f] :
    IsIso f.functionFieldMap := by
  let e : Inseparable (f (genericPoint X)) (genericPoint Y) :=
    .of_eq f.genericPoint_eq_of_isDominant
  have heq : f.functionFieldMap = (Y.presheaf.stalkCongr e).inv ≫ f.stalkMap (genericPoint X) := by
    rw [eq_comm, f.eq_functionFieldMap_iff, Spec.map_comp_assoc]
    have hspec : Spec.map (Y.presheaf.stalkCongr e).inv ≫ Y.fromSpecStalk (genericPoint Y) =
        Y.fromSpecStalk (f (genericPoint X)) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk e.le
    rw [hspec, Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [heq]
  exact IsIso.comp_isIso

/-- The ring isomorphism `K(Y) ≃+* K(X)` between generic stalks (function fields when `X` and `Y`
are integral) induced by a birational morphism `f : X ⟶ Y` of irreducible schemes. -/
noncomputable def functionFieldRingEquiv (f : X ⟶ Y) [IsBirational f] :
    Y.functionField ≃+* X.functionField :=
  (asIso f.functionFieldMap).commRingCatIsoToRingEquiv

/-- On elements, `IsBirational.functionFieldRingEquiv f` agrees with `f.functionFieldMap`. -/
@[simp, grind =]
theorem functionFieldRingEquiv_apply (f : X ⟶ Y) [IsBirational f]
    (a : Y.functionField) :
    functionFieldRingEquiv f a = f.functionFieldMap a :=
  rfl

/-- Applying the inverse of `IsBirational.functionFieldRingEquiv f` after `f.functionFieldMap`
is the identity on `Y.functionField`. -/
@[simp, grind =]
theorem functionFieldRingEquiv_symm_apply_functionFieldMap (f : X ⟶ Y)
    [IsBirational f] (a : Y.functionField) :
    (functionFieldRingEquiv f).symm (f.functionFieldMap a) = a :=
  (functionFieldRingEquiv f).symm_apply_apply a

/-- Applying `f.functionFieldMap` after the inverse of `IsBirational.functionFieldRingEquiv f`
is the identity on `X.functionField`. -/
@[simp, grind =]
theorem functionFieldMap_functionFieldRingEquiv_symm_apply (f : X ⟶ Y)
    [IsBirational f] (b : X.functionField) :
    f.functionFieldMap ((functionFieldRingEquiv f).symm b) = b :=
  (functionFieldRingEquiv f).apply_symm_apply b

end IrreducibleFunctionField

end IsBirational

namespace Scheme.IdealSheafData

section Blowups

variable {X : Scheme.{u}} (I : X.IdealSheafData)

private lemma quasiCompact_support_compl_ι {Y : Scheme.{u}} {J : Y.IdealSheafData}
    (hJ : J.IsEffectiveCartier) : QuasiCompact (Scheme.Opens.ι J.support.compl) := by
  let j := Scheme.Opens.ι J.support.compl
  refine quasiCompact_iff_forall_isAffineOpen.mpr fun U hU ↦ ?_
  classical
  choose V hVU hxV a _ hVa using fun x : U ↦ hJ.exists_eq_span_singleton_le U x.property
  obtain ⟨t, ht⟩ := hU.isCompact.elim_finite_subcover (fun x : U ↦ (V x).val)
    (fun x ↦ (V x).val.isOpen) (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩)
  rw [j.isOpenEmbedding.isInducing.isCompact_iff]
  have himg : j '' (j ⁻¹ᵁ U : Set J.support.compl) = ⋃ x ∈ t, (Y.basicOpen (a x) : Set Y) := by
    change j '' (j ⁻¹' (U : Set Y)) = ⋃ x ∈ t, (Y.basicOpen (a x) : Set Y)
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Closeds.coe_compl, Set.mem_compl_iff,
      Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hyU, hyC⟩
      obtain ⟨x, hxt, hyV⟩ := Set.mem_iUnion₂.mp (ht hyU)
      refine ⟨x, hxt, ?_⟩
      by_contra hna
      refine hyC ((J.mem_support_iff_of_mem hyV).mpr ?_)
      rw [hVa x, Y.mem_zeroLocus_iff]
      rintro s hs hyac
      rcases Ideal.mem_span_singleton.mp hs with ⟨c, rfl⟩
      exact hna ((Y.basicOpen_mul (a x) c).le hyac).1
    · rintro ⟨x, _, hy⟩
      have hyV : y ∈ (V x).val := Y.basicOpen_le (a x) hy
      refine ⟨hVU x hyV, fun hyJ ↦ ?_⟩
      rw [J.mem_support_iff_of_mem hyV, hVa x, Y.mem_zeroLocus_iff] at hyJ
      exact hyJ (a x) (Ideal.mem_span_singleton_self _) hy
  rw [himg]
  exact t.finite_toSet.isCompact_biUnion fun x _ ↦ ((V x).property.basicOpen (a x)).isCompact

/-- On any scheme `X`, if an ideal sheaf `I` has topologically dense zero-locus complement
`X \ Supp(I)`, then the blowup projection `I.blowupToBase : Bl_I(X) ⟶ X` is a birational
morphism. Neither Noetherianity nor finite generation of `I` is needed. -/
theorem isBirational_blowupToBase (hI : Dense (I.support.compl : Set X)) :
    IsBirational I.blowupToBase where
  exists_isIso_morphismRestrict := by
    have := I.isEffectiveCartier_comap_blowupToBase.isSchemeTheoreticallyDominant_support_compl_ι
    have := quasiCompact_support_compl_ι I.isEffectiveCartier_comap_blowupToBase
    have hd : Dense (I.blowupToBase ⁻¹ᵁ I.support.compl : Set I.blowup) := by
      rw [← I.compl_support_comap I.blowupToBase, ← Scheme.Opens.range_ι]
      exact (Scheme.Opens.ι (I.comap I.blowupToBase).support.compl).denseRange
    exact ⟨I.support.compl, hI, hd, inferInstance⟩

/-- Convenience spelling of `isBirational_blowupToBase` taking `Dense (I.support : Set X)ᶜ`. -/
theorem isBirational_blowupToBase' (hI : Dense (I.support : Set X)ᶜ) :
    IsBirational I.blowupToBase :=
  I.isBirational_blowupToBase hI

/-- If `I.support.compl` is topologically dense in `X` and `I.blowupToBase` is proper, then
`I.blowupToBase : Bl_I(X) ⟶ X` is a modification. -/
theorem isModification_blowupToBase_of_isProper (hI : Dense (I.support.compl : Set X))
    [IsProper I.blowupToBase] : IsModification I.blowupToBase :=
  have := I.isBirational_blowupToBase hI
  IsBirational.isModification I.blowupToBase

/-- If `I.support.compl` is topologically dense in `X` and `I(U)` is finitely generated on every
affine open `U` of `X`, then `I.blowupToBase : Bl_I(X) ⟶ X` is a modification. -/
theorem isModification_blowupToBase_of_fg (hI : Dense (I.support.compl : Set X))
    (hfg : ∀ U : X.affineOpens, (I.ideal U).FG) : IsModification I.blowupToBase :=
  have := I.isProper_blowupToBase hfg
  I.isModification_blowupToBase_of_isProper hI

/-- On a locally Noetherian scheme `X`, if `I.support.compl` is topologically dense in `X`, then
`I.blowupToBase : Bl_I(X) ⟶ X` is a modification. -/
theorem isModification_blowupToBase_of_isLocallyNoetherian [IsLocallyNoetherian X]
    (hI : Dense (I.support.compl : Set X)) : IsModification I.blowupToBase :=
  I.isModification_blowupToBase_of_isProper hI

end Blowups

end Scheme.IdealSheafData

/-! ### 3. Gluing over the maximal isomorphism open and properties of exceptional loci -/

namespace Scheme.Hom

section GluingAndExceptional

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

/-- Zariski gluing of local inverses makes `f : X ⟶ Y` an isomorphism over its maximal base
isomorphism open `f.maxIsoOpen`. -/
instance isIso_morphismRestrict_maxIsoOpen : IsIso (f ∣_ f.maxIsoOpen) := by
  let S := { U : Y.Opens // IsIso (f ∣_ U) }
  let V : S → f.maxIsoOpen.toScheme.Opens := fun U ↦ f.maxIsoOpen.ι ⁻¹ᵁ U.val
  have hcov : ⨆ U : S, V U = ⊤ := by
    apply le_antisymm le_top
    rintro ⟨y, hy⟩ -
    rw [maxIsoOpen, Opens.mem_sSup] at hy
    obtain ⟨U, hU, hyU⟩ := hy
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hyU⟩
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms Scheme) V hcov]
  intro U
  have himg : f.maxIsoOpen.ι ''ᵁ V U = U.val := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr (le_sSup U.property)
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f f.maxIsoOpen (V U) ≪≫ morphismRestrictEq f himg)).mpr
    ((MorphismProperty.isomorphisms.iff _).mpr U.property)

/-- An open subscheme `U ⊆ Y` lies in `f.maxIsoOpen` if and only if `f ∣_ U : f ⁻¹ᵁ U ⟶ U` is an
isomorphism of schemes. -/
@[simp, grind =]
theorem le_maxIsoOpen_iff {f : X ⟶ Y} {U : Y.Opens} :
    U ≤ f.maxIsoOpen ↔ IsIso (f ∣_ U) := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_sSup h⟩
  exact (MorphismProperty.isomorphisms.iff _).mp
    (IsZariskiLocalAtTarget.restrict_of_le (.isomorphisms Scheme)
      ((MorphismProperty.isomorphisms.iff _).mpr f.isIso_morphismRestrict_maxIsoOpen) h)

/-- The maximal base isomorphism open of `f : X ⟶ Y` is `⊤` if and only if `f` is an isomorphism
of schemes. -/
@[simp, grind =]
theorem maxIsoOpen_eq_top_iff {f : X ⟶ Y} :
    f.maxIsoOpen = ⊤ ↔ IsIso f := by
  rw [← top_le_iff, le_maxIsoOpen_iff]
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hfac : (f ⁻¹ᵁ ⊤).ι ≫ f = f ∣_ ⊤ ≫ (⊤ : Y.Opens).ι :=
    (morphismRestrict_ι f ⊤).symm
  have : IsIso ((f ⁻¹ᵁ ⊤).ι) := by
    rw [show f ⁻¹ᵁ (⊤ : Y.Opens) = ⊤ from f.preimage_top]
    exact (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨inferInstance, ⟨fun x ↦ ⟨⟨x, trivial⟩, rfl⟩⟩⟩
  have : IsIso ((⊤ : Y.Opens).ι) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨inferInstance, ⟨fun y ↦ ⟨⟨y, trivial⟩, rfl⟩⟩⟩
  have : IsIso ((f ⁻¹ᵁ ⊤).ι ≫ f) := by
    rw [hfac]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left ((f ⁻¹ᵁ ⊤).ι) f

/-- For an open immersion `f : X ⟶ Y`, the maximal base isomorphism open equals `f.opensRange`. -/
theorem maxIsoOpen_eq_opensRange [IsOpenImmersion f] :
    f.maxIsoOpen = f.opensRange := by
  apply le_antisymm
  · refine sSup_le fun U hU y hy ↦ ?_
    have : IsIso (f ∣_ U) := hU
    obtain ⟨x, hx⟩ := (f ∣_ U).surjective ⟨y, hy⟩
    exact ⟨x.val, by simpa only [morphismRestrict_base_coe] using congrArg Subtype.val hx⟩
  · exact f.le_maxIsoOpen_iff.mpr (f.isIso_morphismRestrict_of_le_opensRange le_rfl)

/-- The exceptional locus `f.exceptionalLocus` is closed in `X`. -/
theorem isClosed_exceptionalLocus : IsClosed f.exceptionalLocus :=
  (f ⁻¹ᵁ f.maxIsoOpen).isOpen.isClosed_compl

/-- The exceptional locus of an isomorphism of schemes is empty. -/
@[simp, grind =]
theorem exceptionalLocus_eq_empty_of_isIso [IsIso f] :
    f.exceptionalLocus = ∅ := by
  rw [exceptionalLocus_def, f.maxIsoOpen_eq_top_iff.mpr ‹_›, f.preimage_top,
    TopologicalSpace.Opens.coe_top, Set.compl_univ]

/-- For a surjective scheme morphism `f : X ⟶ Y`, `f.exceptionalLocus = ∅` if and only if `f` is
an isomorphism of schemes. -/
theorem exceptionalLocus_eq_empty_iff_isIso {f : X ⟶ Y} [Surjective f] :
    f.exceptionalLocus = ∅ ↔ IsIso f := by
  refine ⟨fun hemp ↦ f.maxIsoOpen_eq_top_iff.mp ?_, fun _ ↦ f.exceptionalLocus_eq_empty_of_isIso⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := f.surjective y
  have hx : x ∉ f.exceptionalLocus := by simp [hemp]
  exact not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hx)

/-- Under composition `X ⟶ Y ⟶ Z` of scheme morphisms, the exceptional locus satisfies
`Exc(f ≫ g) ⊆ f ⁻¹' Exc(g) ∪ Exc(f)`. -/
theorem exceptionalLocus_comp_subset (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).exceptionalLocus ⊆ f ⁻¹' g.exceptionalLocus ∪ f.exceptionalLocus := by
  let T : (g ⁻¹ᵁ g.maxIsoOpen).toScheme.Opens :=
    (g ⁻¹ᵁ g.maxIsoOpen).ι ⁻¹ᵁ f.maxIsoOpen
  let W : Z.Opens := g.maxIsoOpen.ι ''ᵁ ((g ∣_ g.maxIsoOpen) ''ᵁ T)
  have hWg : W ≤ g.maxIsoOpen := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hpre : g ⁻¹ᵁ W = (g ⁻¹ᵁ g.maxIsoOpen) ⊓ f.maxIsoOpen := by
    dsimp only [W, T]
    rw [← image_morphismRestrict_preimage, Scheme.Hom.preimage_image_eq,
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  have hgW : IsIso (g ∣_ W) := g.le_maxIsoOpen_iff.mp hWg
  have hfW : IsIso (f ∣_ g ⁻¹ᵁ W) := f.le_maxIsoOpen_iff.mp (hpre ▸ inf_le_right)
  have hcompW : IsIso ((f ≫ g) ∣_ W) := by
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hfW hgW
  have hWle : W ≤ (f ≫ g).maxIsoOpen := (f ≫ g).le_maxIsoOpen_iff.mpr hcompW
  intro x hx
  by_contra hnot
  rcases not_or.mp hnot with ⟨hxg, hxf⟩
  have hfx1 : f x ∈ g ⁻¹ᵁ g.maxIsoOpen := not_not.mp ((g.mem_exceptionalLocus_iff).not.mp hxg)
  have hfx2 : f x ∈ f.maxIsoOpen := not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hxf)
  have hfxW : f x ∈ g ⁻¹ᵁ W := by
    rw [hpre]
    exact ⟨hfx1, hfx2⟩
  exact ((f ≫ g).mem_exceptionalLocus_iff.mp hx) (hWle hfxW)

end GluingAndExceptional

end Scheme.Hom

section MaxIsoOpenBirational

variable {X Y : Scheme.{u}}

/-- A scheme morphism `f : X ⟶ Y` is birational if and only if its maximal base isomorphism open
`f.maxIsoOpen` is topologically dense in `Y` and `f ⁻¹ᵁ f.maxIsoOpen` is topologically dense in
`X`. -/
theorem isBirational_iff_dense_maxIsoOpen {f : X ⟶ Y} :
    IsBirational f ↔ Dense (f.maxIsoOpen : Set Y) ∧ Dense (f ⁻¹ᵁ f.maxIsoOpen : Set X) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hdY, hdX⟩ ↦ ⟨⟨f.maxIsoOpen, hdY, hdX, inferInstance⟩⟩⟩
  obtain ⟨U, hU, hfU, hiso⟩ := hf.exists_isIso_morphismRestrict
  have hle : U ≤ f.maxIsoOpen := f.le_maxIsoOpen_iff.mpr hiso
  exact ⟨hU.mono hle, hfU.mono (f.preimage_mono hle)⟩

/-- For a birational morphism `f : X ⟶ Y`, `f.maxIsoOpen` is topologically dense in `Y`. -/
theorem IsBirational.dense_maxIsoOpen (f : X ⟶ Y) [IsBirational f] :
    Dense (f.maxIsoOpen : Set Y) :=
  (isBirational_iff_dense_maxIsoOpen.mp ‹_›).1

/-- For a birational morphism `f : X ⟶ Y`, `f ⁻¹ᵁ f.maxIsoOpen` is topologically dense in `X`. -/
theorem IsBirational.dense_preimage_maxIsoOpen (f : X ⟶ Y) [IsBirational f] :
    Dense (f ⁻¹ᵁ f.maxIsoOpen : Set X) :=
  (isBirational_iff_dense_maxIsoOpen.mp ‹_›).2

/-- For a birational morphism `f : X ⟶ Y` with nonempty source `X`, the exceptional locus is a
proper subset of `X` (`Exc(f) ≠ Set.univ`). -/
theorem Scheme.Hom.exceptionalLocus_ne_univ (f : X ⟶ Y) [Nonempty X] [IsBirational f] :
    f.exceptionalLocus ≠ Set.univ := by
  intro hall
  obtain ⟨x, hx⟩ := (IsBirational.dense_preimage_maxIsoOpen f).nonempty
  have hmem : x ∈ f.exceptionalLocus := hall ▸ Set.mem_univ x
  exact (f.mem_exceptionalLocus_iff.mp hmem) hx

/-- On an irreducible scheme `X`, the generic point never belongs to the exceptional locus of a
birational morphism `f : X ⟶ Y`. -/
theorem Scheme.Hom.genericPoint_notMem_exceptionalLocus (f : X ⟶ Y) [IrreducibleSpace X]
    [IsBirational f] : genericPoint X ∉ f.exceptionalLocus := by
  intro hmem
  have hcl : Set.univ ⊆ f.exceptionalLocus := by
    rw [← genericPoint_closure X]
    exact f.isClosed_exceptionalLocus.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem)
  exact f.exceptionalLocus_ne_univ (Set.univ_subset_iff.mp hcl)

end MaxIsoOpenBirational

/-! ### 4. Separation witnesses on the affine line over `ℚ` -/

section Witnesses

/-- The distinguished open subset `D(X) ⊆ Spec ℚ[X]` of the affine line over `ℚ`. -/
noncomputable def affineLineBasicOpenXRat : (Spec (.of ℚ[X])).Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X])

/-- Definitional equation for `affineLineBasicOpenXRat`. -/
theorem affineLineBasicOpenXRat_def :
    affineLineBasicOpenXRat = PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) :=
  rfl

/-- The canonical open immersion `j : D(X) ↪ Spec ℚ[X]` of the punctured affine line into the
affine line over `ℚ`. -/
noncomputable def affineLinePuncturedRatι :
    affineLineBasicOpenXRat.toScheme ⟶ Spec (.of ℚ[X]) :=
  affineLineBasicOpenXRat.ι

/-- Definitional equation for `affineLinePuncturedRatι`. -/
theorem affineLinePuncturedRatι_def :
    affineLinePuncturedRatι = affineLineBasicOpenXRat.ι :=
  rfl

/-- `affineLinePuncturedRatι` is an open immersion of schemes. -/
instance instIsOpenImmersionAffineLinePuncturedRatι : IsOpenImmersion affineLinePuncturedRatι := by
  dsimp only [affineLinePuncturedRatι]
  infer_instance

/-- `affineLinePuncturedRatι` is topologically dominant into `Spec ℚ[X]`. -/
instance instIsDominantAffineLinePuncturedRatι : IsDominant affineLinePuncturedRatι :=
  Opens.isDominant_ι <| affineLineBasicOpenXRat.isOpen.dense
    ⟨(⊥ : PrimeSpectrum ℚ[X]), fun h ↦ Polynomial.X_ne_zero (Ideal.mem_bot.mp h)⟩

/-- `affineLinePuncturedRatι : D(X) ↪ Spec ℚ[X]` is a birational morphism. -/
instance instIsBirationalAffineLinePuncturedRatι : IsBirational affineLinePuncturedRatι :=
  inferInstance

/-- The maximal base isomorphism open of `affineLinePuncturedRatι` equals `D(X)`. -/
@[simp, grind =]
theorem maxIsoOpen_affineLinePuncturedRatι :
    affineLinePuncturedRatι.maxIsoOpen = affineLineBasicOpenXRat :=
  (Scheme.Hom.maxIsoOpen_eq_opensRange affineLinePuncturedRatι).trans
    affineLineBasicOpenXRat.opensRange_ι

/-- The exceptional locus of `affineLinePuncturedRatι` is empty (`∅`). -/
@[simp, grind =]
theorem exceptionalLocus_affineLinePuncturedRatι :
    affineLinePuncturedRatι.exceptionalLocus = ∅ := by
  ext x
  simp only [Scheme.Hom.mem_exceptionalLocus_iff, maxIsoOpen_affineLinePuncturedRatι,
    Set.mem_empty_iff_false, iff_false, not_not]
  exact x.property

/-- `affineLinePuncturedRatι` is not surjective because its image misses the origin `(X)`. -/
theorem not_surjective_affineLinePuncturedRatι : ¬ Surjective affineLinePuncturedRatι := by
  intro hSurj
  let pX : Spec (.of ℚ[X]) := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := ℚ))).mpr Polynomial.prime_X⟩
  obtain ⟨u, hu⟩ := hSurj.surj pX
  have hmem : pX ∈ affineLineBasicOpenXRat := hu ▸ u.property
  exact hmem (Ideal.mem_span_singleton_self Polynomial.X)

/-- `affineLinePuncturedRatι` is not a modification (it is birational, yet not universally closed
and hence not proper). -/
theorem not_isModification_affineLinePuncturedRatι :
    ¬ IsModification affineLinePuncturedRatι := by
  rw [IsBirational.isModification_iff_isProper]
  intro _
  exact not_surjective_affineLinePuncturedRatι inferInstance

/-- `affineLinePuncturedRatι` is not an isomorphism of schemes, illustrating that surjectivity is
indispensable in `exceptionalLocus_eq_empty_iff_isIso`. -/
theorem not_isIso_affineLinePuncturedRatι : ¬ IsIso affineLinePuncturedRatι :=
  fun _ ↦ not_surjective_affineLinePuncturedRatι inferInstance

/-- The closed immersion `i : Spec ℚ ⟶ Spec ℚ[X]` of the origin `(X)` into the affine line over
`ℚ`, induced by evaluation at `0 : ℚ`. -/
noncomputable def affineLineOriginRatι : Spec (.of ℚ) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))

/-- Definitional equation for `affineLineOriginRatι`. -/
theorem affineLineOriginRatι_def :
    affineLineOriginRatι = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) :=
  rfl

/-- `affineLineOriginRatι` is a closed immersion of schemes. -/
scoped instance instIsClosedImmersionAffineLineOriginRatι :
    IsClosedImmersion affineLineOriginRatι :=
  IsClosedImmersion.spec_of_surjective _ fun q ↦ ⟨Polynomial.C q, Polynomial.eval_C⟩

/-- `affineLineOriginRatι` is a proper morphism of schemes. -/
scoped instance instIsProperAffineLineOriginRatι : IsProper affineLineOriginRatι :=
  inferInstance

/-- The maximal base isomorphism open of `affineLineOriginRatι` is empty (`⊥`). -/
@[simp, grind =]
theorem maxIsoOpen_affineLineOriginRatι :
    affineLineOriginRatι.maxIsoOpen = ⊥ := by
  refine eq_bot_iff.mpr (sSup_le fun U hU p hp ↦ False.elim ?_)
  have : IsIso (affineLineOriginRatι ∣_ U) := hU
  have hbot : (⊥ : PrimeSpectrum ℚ[X]) ∈ U := by
    by_contra hnot
    have hcl : p ∈ closure ({(⊥ : PrimeSpectrum ℚ[X])} : Set (PrimeSpectrum ℚ[X])) := by
      rw [PrimeSpectrum.closure_singleton]
      exact (bot_le : (⊥ : Ideal ℚ[X]) ≤ p.asIdeal)
    exact (U.isOpen.isClosed_compl.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hnot) hcl) hp
  obtain ⟨q, hq⟩ := (affineLineOriginRatι ∣_ U).surjective ⟨(⊥ : PrimeSpectrum ℚ[X]), hbot⟩
  have hq' : affineLineOriginRatι q.val = (⊥ : PrimeSpectrum ℚ[X]) := by
    simpa only [morphismRestrict_base_coe] using congrArg Subtype.val hq
  have hXmem : (Polynomial.X : ℚ[X]) ∈ (affineLineOriginRatι q.val).asIdeal := by
    change Polynomial.eval (0 : ℚ) Polynomial.X ∈ q.val.asIdeal
    rw [Polynomial.eval_X]
    exact q.val.asIdeal.zero_mem
  rw [hq'] at hXmem
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hXmem)

/-- `affineLineOriginRatι` is not a birational morphism. -/
theorem not_isBirational_affineLineOriginRatι : ¬ IsBirational affineLineOriginRatι := by
  rw [isBirational_iff_dense_maxIsoOpen, maxIsoOpen_affineLineOriginRatι]
  rintro ⟨hd, -⟩
  obtain ⟨p, hp⟩ := hd.nonempty
  exact hp

/-- `affineLineOriginRatι` is proper, yet not a modification. -/
theorem not_isModification_affineLineOriginRatι : ¬ IsModification affineLineOriginRatι := by
  rw [isModification_iff_isProper_and_isBirational]
  exact fun ⟨_, hb⟩ ↦ not_isBirational_affineLineOriginRatι hb

/-- The exceptional locus of `affineLineOriginRatι` is all of `Spec ℚ` (`Set.univ`). -/
@[simp, grind =]
theorem exceptionalLocus_affineLineOriginRatι :
    affineLineOriginRatι.exceptionalLocus = Set.univ := by
  ext x
  simp

/-- The punctured affine line `D(X) ⊆ Spec ℚ[X]` has at least two distinct points (the generic
point and the closed point `(X - 1)`). -/
theorem nontrivial_affineLineBasicOpenXRat :
    Nontrivial affineLineBasicOpenXRat.toScheme := by
  let p₀ : PrimeSpectrum ℚ[X] := ⊥
  have hp₀ : p₀ ∈ affineLineBasicOpenXRat :=
    fun h ↦ Polynomial.X_ne_zero (Ideal.mem_bot.mp h)
  have hne1 : (Polynomial.X - 1 : ℚ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  let p₁ : PrimeSpectrum ℚ[X] := ⟨Ideal.span {Polynomial.X - 1},
    (Ideal.span_singleton_prime hne1).mpr (Polynomial.irreducible_X_sub_C (1 : ℚ)).prime⟩
  have hp₁ : p₁ ∈ affineLineBasicOpenXRat := fun hX ↦ by
    rcases Ideal.mem_span_singleton.mp hX with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval (1 : ℚ)) hq
    simp at hev
  refine ⟨⟨⟨p₀, hp₀⟩, ⟨p₁, hp₁⟩, fun h ↦ hne1 ?_⟩⟩
  have hId : (⊥ : Ideal ℚ[X]) = Ideal.span {Polynomial.X - 1} :=
    congrArg (fun z ↦ z.val.asIdeal) h
  exact Ideal.mem_bot.mp (hId.symm ▸ Ideal.mem_span_singleton_self _)

/-- Over `ℚ`, there exist `Nontrivial` `ℚ`-schemes `X` and `Y` and a `ℚ`-morphism `f : X ⟶ Y` that
is birational (`IsBirational f`, with empty exceptional locus) yet neither a modification nor an
isomorphism. -/
theorem exists_isBirational_not_isModification :
    ∃ (X Y : Scheme.{0}) (sX : X ⟶ Spec (.of ℚ)) (sY : Y ⟶ Spec (.of ℚ)) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ f ≫ sY = sX ∧
      IsBirational f ∧ ¬ IsModification f ∧ ¬ IsIso f ∧ f.exceptionalLocus = ∅ := by
  let sY : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) :=
    Spec.map (CommRingCat.ofHom Polynomial.C)
  refine ⟨affineLineBasicOpenXRat.toScheme, Spec (.of ℚ[X]),
    affineLinePuncturedRatι ≫ sY, sY, affineLinePuncturedRatι,
    nontrivial_affineLineBasicOpenXRat, Scheme.nontrivial_spec_polynomial ℚ, rfl,
    inferInstance, not_isModification_affineLinePuncturedRatι,
    not_isIso_affineLinePuncturedRatι, exceptionalLocus_affineLinePuncturedRatι⟩

/-- Over `ℚ`, there exist `Nontrivial` `ℚ`-schemes `X` and `Y` and a `ℚ`-morphism `f : X ⟶ Y` that
is proper (`IsProper f`) yet not birational (`¬ IsBirational f`, hence `¬ IsModification f`, with
`f.maxIsoOpen = ⊥` and `f.exceptionalLocus = Set.univ`). -/
theorem exists_isProper_not_isBirational :
    ∃ (X Y : Scheme.{0}) (sX : X ⟶ Spec (.of ℚ)) (sY : Y ⟶ Spec (.of ℚ)) (f : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ f ≫ sY = sX ∧
      IsProper f ∧ ¬ IsBirational f ∧ ¬ IsModification f ∧
      f.maxIsoOpen = ⊥ ∧ f.exceptionalLocus = Set.univ := by
  let ev01 : ℚ[X] →+* ℚ × ℚ :=
    RingHom.prod (Polynomial.evalRingHom 0) (Polynomial.evalRingHom 1)
  have hev01_surj : Function.Surjective ev01 := fun ⟨a, b⟩ ↦
    ⟨Polynomial.C a * (1 - Polynomial.X) + Polynomial.C b * Polynomial.X, by
      ext <;> simp [ev01]⟩
  let f : Spec (.of (ℚ × ℚ)) ⟶ Spec (.of ℚ[X]) := Spec.map (CommRingCat.ofHom ev01)
  have : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ hev01_surj
  let sY : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom Polynomial.C)
  let sX : Spec (.of (ℚ × ℚ)) ⟶ Spec (.of ℚ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))
  have hf_over : f ≫ sY = sX := by
    dsimp only [f, sY, sX]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext q <;> simp [ev01]
  have hNontrivX : Nontrivial (Spec (.of (ℚ × ℚ))) := by
    let p₁ : Spec (.of (ℚ × ℚ)) := PrimeSpectrum.comap (RingHom.fst ℚ ℚ) (⊥ : PrimeSpectrum ℚ)
    let p₂ : Spec (.of (ℚ × ℚ)) := PrimeSpectrum.comap (RingHom.snd ℚ ℚ) (⊥ : PrimeSpectrum ℚ)
    refine ⟨⟨p₁, p₂, fun h ↦ ?_⟩⟩
    have hp₁ : ((1 : ℚ), (0 : ℚ)) ∉ p₁.asIdeal := fun hm ↦ one_ne_zero (Ideal.mem_bot.mp hm)
    have hp₂ : ((1 : ℚ), (0 : ℚ)) ∈ p₂.asIdeal := Ideal.mem_bot.mpr rfl
    exact hp₁ (h ▸ hp₂)
  have hmax : f.maxIsoOpen = ⊥ := by
    refine eq_bot_iff.mpr (sSup_le fun U hU p hp ↦ False.elim ?_)
    have : IsIso (f ∣_ U) := hU
    have hbot : (⊥ : PrimeSpectrum ℚ[X]) ∈ U := by
      by_contra hnot
      have hcl : p ∈ closure ({(⊥ : PrimeSpectrum ℚ[X])} : Set (PrimeSpectrum ℚ[X])) := by
        rw [PrimeSpectrum.closure_singleton]
        exact (bot_le : (⊥ : Ideal ℚ[X]) ≤ p.asIdeal)
      exact (U.isOpen.isClosed_compl.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hnot) hcl) hp
    obtain ⟨q, hq⟩ := (f ∣_ U).surjective ⟨(⊥ : PrimeSpectrum ℚ[X]), hbot⟩
    have hq' : f q.val = (⊥ : PrimeSpectrum ℚ[X]) := by
      simpa only [morphismRestrict_base_coe] using congrArg Subtype.val hq
    let g : ℚ[X] := Polynomial.X * (Polynomial.X - 1)
    have hgmem : g ∈ (f q.val).asIdeal := by
      change ev01 g ∈ q.val.asIdeal
      have hg0 : ev01 g = 0 := by ext <;> simp [ev01, g]
      rw [hg0]
      exact q.val.asIdeal.zero_mem
    rw [hq'] at hgmem
    have hg_ne : g ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 1)
    exact hg_ne (Ideal.mem_bot.mp hgmem)
  have hnotBir : ¬ IsBirational f := by
    rw [isBirational_iff_dense_maxIsoOpen, hmax]
    rintro ⟨hd, -⟩
    obtain ⟨p, hp⟩ := hd.nonempty
    exact hp
  have hnotMod : ¬ IsModification f := by
    rw [isModification_iff_isProper_and_isBirational]
    exact fun ⟨_, hb⟩ ↦ hnotBir hb
  have hexc : f.exceptionalLocus = Set.univ := by
    ext x
    simp [hmax]
  exact ⟨Spec (.of (ℚ × ℚ)), Spec (.of ℚ[X]), sX, sY, f, hNontrivX,
    Scheme.nontrivial_spec_polynomial ℚ,
    hf_over, inferInstance, hnotBir, hnotMod, hmax, hexc⟩

end Witnesses

end AlgebraicGeometry
