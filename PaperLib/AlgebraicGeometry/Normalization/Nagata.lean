module

public import PaperLib.AlgebraicGeometry.Normalization.Absolute
public import TauCeti.AlgebraicGeometry.Normalization.Modification
public import TauCeti.RingTheory.UniversallyJapanese

import PaperLib.AlgebraicGeometry.GoodQueryLocally.CanonicalProperties
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.RingTheory.IntegralClosure.Map
import TauCeti.RingTheory.IntegralClosure.Pi
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Nagata schemes, open normal loci, and finiteness of normalization

This module globalizes Nagata's theory of pseudo-geometric rings (`TauCeti.Ring.IsNagata`) to
schemes (`AlgebraicGeometry.IsNagataScheme`), establishes openness and density of the normal locus
on arbitrary reduced Nagata schemes (without irreducibility hypotheses), and proves finiteness of
both relative normalization along quasi-compact quasi-separated morphisms locally of finite type
and absolute normalization of integral Nagata schemes.

At the ring level, every reduced Nagata commutative ring `R` has a reduced total ring of fractions
`FractionRing R` essentially of finite type over `R`; consequently `R` satisfies `TauCeti.Ring.IsN1`
(`TauCeti.Ring.IsNagata.isN1_of_isReduced`), its normal locus equals the complement of
`PrimeSpectrum.zeroLocus (Ring.conductorIdeal R)`, and `Ring.normalLocus R` is Zariski-open
(`TauCeti.Ring.IsNagata.isOpen_normalLocus_of_isReduced`).

For schemes, `AlgebraicGeometry.IsNagataScheme X` requires `Γ(X, U)` to be a Nagata ring for every
affine open `U : X.affineOpens`. Every Nagata scheme is locally Noetherian; `Spec R` is a Nagata
scheme if and only if `R` is a Nagata ring; being Nagata is Zariski-local on open covers and
preserved by open immersions, open subschemes, isomorphisms, finite morphisms, closed immersions,
and morphisms locally of finite type over `Spec R` for any Noetherian universally Japanese ring `R`
(in particular over any field).

On any reduced Nagata scheme `X`, `X.normalLocus` is Zariski-open and topologically dense. Given a
quasi-compact quasi-separated morphism `f : X ⟶ Y` locally of finite type from a reduced scheme `X`
to a Nagata scheme `Y`, the relative normalization morphism
`f.fromNormalization : f.normalization ⟶ Y` is finite and `f.normalization` is again a Nagata
scheme. Specializing to an integral Nagata scheme
`X`, normalization in any finite extension of `X.functionField` is finite with Nagata source; in
particular `X.fromNormalization : X.normalization ⟶ X` is a finite modification with Nagata source
`X.normalization`, and `X.normalization` is regular whenever `topologicalKrullDim X ≤ 1`. Finally,
nontrivial positive and negative witnesses separate `AlgebraicGeometry.IsNagataScheme` via the
split nodal curve `Spec (TauCeti.NodeAlgebra ℚ 0)` and the infinite-variable polynomial scheme
`Spec (MvPolynomial ℕ ℚ)`.

## Main declarations

* `TauCeti.Ring.IsNagata.isN1_of_isReduced`,
  `TauCeti.Ring.IsNagata.finite_integralClosure_fractionRing_of_isReduced`,
  `TauCeti.Ring.IsNagata.normalLocus_eq_compl_zeroLocus_conductorIdeal`,
  `TauCeti.Ring.IsNagata.isOpen_normalLocus_of_isReduced`, and `RingEquiv.isNagata_iff`:
  ring-level N-1 property, conductor complement formula, and openness of the normal locus for
  reduced Nagata rings.
* `AlgebraicGeometry.IsNagataScheme`, `AlgebraicGeometry.isNagataScheme_def`,
  `AlgebraicGeometry.isNagataScheme_iff_forall_affineOpens`,
  `AlgebraicGeometry.IsNagataScheme.isNagata_of_isAffineOpen`,
  `AlgebraicGeometry.IsNagataScheme.isNagata_top`, and
  `AlgebraicGeometry.IsNagataScheme.toIsLocallyNoetherian`: definition of Nagata schemes, section
  accessors, and local Noetherianity.
* `AlgebraicGeometry.isNagataScheme_of_affine_cover`,
  `AlgebraicGeometry.isNagataScheme_iff_of_iSup_eq_top`,
  `AlgebraicGeometry.isNagataScheme_Spec_commRingCat_iff`,
  `AlgebraicGeometry.isNagataScheme_Spec_iff`, `AlgebraicGeometry.isNagataScheme_Spec`,
  `AlgebraicGeometry.isNagataScheme_iff_of_isAffine`,
  `AlgebraicGeometry.IsNagataScheme.of_isOpenImmersion`, `AlgebraicGeometry.IsNagataScheme.opens`,
  `AlgebraicGeometry.IsNagataScheme.of_isIso`, `AlgebraicGeometry.Scheme.Iso.isNagataScheme_iff`,
  `AlgebraicGeometry.isNagataScheme_iff_forall_exists_affineOpens`, and
  `AlgebraicGeometry.isNagataScheme_iff_openCover`, and
  `AlgebraicGeometry.isNagataScheme_iff_exists_openCover`: affine characterization and Zariski
  locality.
* `AlgebraicGeometry.IsNagataScheme.of_isFinite`,
  `AlgebraicGeometry.IsNagataScheme.of_isClosedImmersion`,
  `AlgebraicGeometry.IsNagataScheme.of_locallyOfFiniteType_spec`, and
  `AlgebraicGeometry.IsNagataScheme.of_locallyOfFiniteType_field`: permanence under finite
  morphisms and morphisms locally of finite type over Noetherian universally Japanese bases.
* `AlgebraicGeometry.IsNagataScheme.isOpen_normalLocus`,
  `AlgebraicGeometry.IsNagataScheme.dense_and_isOpen_normalLocus`, and
  `AlgebraicGeometry.IsNagataScheme.isNormalScheme_normalLocus_opens`: openness and density of the
  normal locus on arbitrary reduced Nagata schemes.
* `AlgebraicGeometry.Scheme.Hom.isFinite_fromNormalization_of_locallyOfFiniteType` and
  `AlgebraicGeometry.Scheme.Hom.isNagataScheme_normalization_of_locallyOfFiniteType`: finiteness and
  Nagata permanence of relative normalization.
* `AlgebraicGeometry.IsNagataScheme.isJapanese_of_isAffineOpen`,
  `AlgebraicGeometry.IsNagataScheme.isFinite_fromNormalization_spec_extension`,
  `AlgebraicGeometry.IsNagataScheme.isNagataScheme_normalization_spec_extension`,
  `AlgebraicGeometry.IsNagataScheme.isFinite_fromNormalization`,
  `AlgebraicGeometry.IsNagataScheme.isModification_fromNormalization`,
  `AlgebraicGeometry.IsNagataScheme.isNagataScheme_normalization`, and
  `AlgebraicGeometry.IsNagataScheme.isRegular_normalization_of_topologicalKrullDim_le_one`:
  finite modification and curve-resolution properties of normalization on integral Nagata schemes.
* `AlgebraicGeometry.isNagata_nodeAlgebra_rat`,
  `AlgebraicGeometry.isNagataScheme_spec_nodeAlgebra_rat`,
  `AlgebraicGeometry.not_isNagata_mvPolynomial_nat_rat`,
  `AlgebraicGeometry.exists_nontrivial_isReduced_isNagataScheme_not_isNormalScheme`,
  `AlgebraicGeometry.not_isNagataScheme_spec_mvPolynomial_nat_rat`,
  `AlgebraicGeometry.exists_nontrivial_isNagataScheme`, and
  `AlgebraicGeometry.exists_nontrivial_not_isNagataScheme`: domain-authentic nontrivial positive
  and negative witnesses (using `AlgebraicGeometry.nontrivial_spec_mvPolynomial_nat_rat` from
  `PaperLib.AlgebraicGeometry.GoodQueryLocally.CanonicalProperties`).
-/

public section

universe u v

namespace TauCeti.Ring

open scoped nonZeroDivisors

/-- Being a Nagata ring is invariant under ring isomorphisms. -/
theorem _root_.RingEquiv.isNagata_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsNagata R ↔ IsNagata S :=
  ⟨fun _ ↦ e.isNagata, fun _ ↦ e.symm.isNagata⟩

/-- Every reduced Nagata commutative ring satisfies `IsN1`: its total ring of fractions
`FractionRing R` is reduced and essentially of finite type over `R`, so the integral closure
`integralClosure R (FractionRing R)` is a finite `R`-module. -/
instance (priority := 100) IsNagata.isN1_of_isReduced {R : Type u} [CommRing R] [IsReduced R]
    [IsNagata R] : IsN1 R := by
  have : IsReduced (FractionRing R) := IsLocalization.isReduced R⁰ (FractionRing R)
  have : Algebra.EssFiniteType R (FractionRing R) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing R) R⁰
  exact ⟨IsNagata.finite_integralClosure (FractionRing R)⟩

/-- For every reduced Nagata commutative ring `R`, the integral closure of `R` in its total ring of
fractions `FractionRing R` is module-finite over `R`. -/
theorem IsNagata.finite_integralClosure_fractionRing_of_isReduced (R : Type u) [CommRing R]
    [IsReduced R] [IsNagata R] :
    Module.Finite R (integralClosure R (FractionRing R)) :=
  IsN1.finite_integralClosure_fractionRing

/-- For every reduced Nagata commutative ring `R`, `_root_.Ring.normalLocus R` equals the exact
complement of `PrimeSpectrum.zeroLocus (_root_.Ring.conductorIdeal R)`. -/
theorem IsNagata.normalLocus_eq_compl_zeroLocus_conductorIdeal (R : Type u) [CommRing R]
    [IsReduced R] [IsNagata R] :
    _root_.Ring.normalLocus R =
      (PrimeSpectrum.zeroLocus (_root_.Ring.conductorIdeal R : Set R))ᶜ :=
  _root_.Ring.normalLocus_eq_compl_zeroLocus_conductorIdeal R

/-- Every reduced Nagata commutative ring `R` has Zariski-open normal locus in `PrimeSpectrum R`. -/
theorem IsNagata.isOpen_normalLocus_of_isReduced {R : Type u} [CommRing R] [IsReduced R]
    [IsNagata R] : IsOpen (_root_.Ring.normalLocus R) :=
  _root_.Ring.isOpen_normalLocus_of_isReduced_of_isN1 R

end TauCeti.Ring

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

section DefinitionAndLocality

/-- A scheme `X` is a *Nagata scheme* if for every affine open subscheme `U ⊆ X`, the coordinate
ring of sections `Γ(X, U)` is a Nagata ring (`TauCeti.Ring.IsNagata`). -/
@[stacks 033R]
class IsNagataScheme (X : Scheme.{u}) : Prop where
  /-- The coordinate ring of sections over every affine open of a Nagata scheme is Nagata. -/
  isNagata_section_affineOpens (U : X.affineOpens) : TauCeti.Ring.IsNagata Γ(X, U)

attribute [instance] IsNagataScheme.isNagata_section_affineOpens

/-- Unfolded characterization of `IsNagataScheme` across all affine opens of `X`. -/
theorem isNagataScheme_def (X : Scheme.{u}) :
    IsNagataScheme X ↔ ∀ U : X.affineOpens, TauCeti.Ring.IsNagata Γ(X, U) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- A scheme `X` is a Nagata scheme if and only if `Γ(X, U)` is a Nagata ring for every affine
open `U : X.affineOpens`. -/
@[grind =]
theorem isNagataScheme_iff_forall_affineOpens {X : Scheme.{u}} :
    IsNagataScheme X ↔ ∀ U : X.affineOpens, TauCeti.Ring.IsNagata Γ(X, U) :=
  isNagataScheme_def X

/-- On a Nagata scheme `X`, the ring of sections `Γ(X, U)` over any affine open `U : X.Opens` is a
Nagata ring. -/
theorem IsNagataScheme.isNagata_of_isAffineOpen {X : Scheme.{u}} [IsNagataScheme X] {U : X.Opens}
    (hU : IsAffineOpen U) : TauCeti.Ring.IsNagata Γ(X, U) :=
  IsNagataScheme.isNagata_section_affineOpens ⟨U, hU⟩

/-- The global sections ring `Γ(X, ⊤)` of an affine Nagata scheme `X` is a Nagata ring. -/
instance IsNagataScheme.isNagata_top (X : Scheme.{u}) [IsAffine X] [IsNagataScheme X] :
    TauCeti.Ring.IsNagata Γ(X, ⊤) :=
  IsNagataScheme.isNagata_of_isAffineOpen (isAffineOpen_top X)

/-- Every Nagata scheme is locally Noetherian, since every Nagata ring is Noetherian. -/
instance (priority := 100) IsNagataScheme.toIsLocallyNoetherian (X : Scheme.{u})
    [IsNagataScheme X] : IsLocallyNoetherian X where
  component_noetherian U := (IsNagataScheme.isNagata_section_affineOpens U).toIsNoetherian

/-- Every empty scheme is a Nagata scheme, since its section rings are subsingleton rings of Krull
dimension zero. -/
instance IsNagataScheme.of_isEmpty (X : Scheme.{u}) [IsEmpty X] : IsNagataScheme X where
  isNagata_section_affineOpens U := by
    have hbot : U.val = ⊥ := eq_bot_iff.mpr fun z _ ↦ isEmptyElim z
    have : Subsingleton Γ(X, U) := by
      rw [hbot]
      infer_instance
    exact TauCeti.Ring.IsNagata.of_krullDimLE_zero

/-- If `X` is covered by affine opens `S i` whose section rings `Γ(X, S i)` are Nagata, then `X` is
a Nagata scheme. -/
theorem isNagataScheme_of_affine_cover {X : Scheme.{u}} {ι : Type*} {S : ι → X.affineOpens}
    (hS : (⨆ i, S i : X.Opens) = ⊤)
    (hS' : ∀ i, TauCeti.Ring.IsNagata Γ(X, S i)) : IsNagataScheme X := by
  refine ⟨fun U ↦ ?_⟩
  induction U using of_affine_open_cover S hS with
  | basicOpen U f hNag =>
    have := U.prop.isLocalization_basicOpen f
    exact TauCeti.Ring.IsNagata.of_isLocalization (.powers f) Γ(X, X.basicOpen f)
  | openCover U s hs hNag =>
    have htop : Ideal.span (s : Set Γ(X, U)) = ⊤ := hs
    refine TauCeti.Ring.IsNagata.of_span_eq_top htop fun f hf ↦ ?_
    have : TauCeti.Ring.IsNagata Γ(X, X.basicOpen f) := hNag ⟨f, hf⟩
    have := U.prop.isLocalization_basicOpen f
    let e := IsLocalization.algEquiv (.powers f) (Localization.Away f) Γ(X, X.basicOpen f)
    exact e.symm.toRingEquiv.isNagata
  | hU i => exact hS' i

/-- Given a family of affine opens `S i` covering `X`, `X` is a Nagata scheme if and only if every
section ring `Γ(X, S i)` is Nagata. -/
theorem isNagataScheme_iff_of_iSup_eq_top {X : Scheme.{u}} {ι : Type*} {S : ι → X.affineOpens}
    (hS : (⨆ i, S i : X.Opens) = ⊤) :
    IsNagataScheme X ↔ ∀ i, TauCeti.Ring.IsNagata Γ(X, S i) :=
  ⟨fun _ i ↦ IsNagataScheme.isNagata_section_affineOpens (S i), isNagataScheme_of_affine_cover hS⟩

/-- For `R : CommRingCat.{u}`, `Spec R` is a Nagata scheme if and only if `R` is a Nagata ring. -/
theorem isNagataScheme_Spec_commRingCat_iff (R : CommRingCat.{u}) :
    IsNagataScheme (Spec R) ↔ TauCeti.Ring.IsNagata R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have : TauCeti.Ring.IsNagata
        Γ(Spec R, (⟨⊤, isAffineOpen_top (Spec R)⟩ : (Spec R).affineOpens)) :=
      h.isNagata_section_affineOpens ⟨⊤, isAffineOpen_top (Spec R)⟩
    exact (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.isNagata
  · exact isNagataScheme_of_affine_cover (S := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top (Spec R)⟩)
      (by simp) fun _ ↦ (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.isNagata

/-- For any commutative ring `R`, the affine scheme `Spec (.of R)` is a Nagata scheme if and only
if `R` is a Nagata ring. -/
@[simp, grind =]
theorem isNagataScheme_Spec_iff {R : Type u} [CommRing R] :
    IsNagataScheme (Spec (.of R)) ↔ TauCeti.Ring.IsNagata R :=
  isNagataScheme_Spec_commRingCat_iff (.of R)

/-- The spectrum `Spec (.of R)` of a Nagata commutative ring `R` is a Nagata scheme. -/
instance isNagataScheme_Spec {R : Type u} [CommRing R] [TauCeti.Ring.IsNagata R] :
    IsNagataScheme (Spec (.of R)) :=
  isNagataScheme_Spec_iff.mpr ‹_›

/-- The source of an open immersion into a Nagata scheme is a Nagata scheme. -/
theorem IsNagataScheme.of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    [IsNagataScheme Y] : IsNagataScheme X where
  isNagata_section_affineOpens U :=
    have : TauCeti.Ring.IsNagata Γ(Y, f ''ᵁ U) :=
      IsNagataScheme.isNagata_section_affineOpens ⟨f ''ᵁ U, U.property.image_of_isOpenImmersion f⟩
    (f.appIso U).commRingCatIsoToRingEquiv.isNagata

/-- Every open subscheme of a Nagata scheme is a Nagata scheme. -/
instance IsNagataScheme.opens {X : Scheme.{u}} [IsNagataScheme X] (U : X.Opens) :
    IsNagataScheme U :=
  IsNagataScheme.of_isOpenImmersion U.ι

/-- Every piece of an open cover of a Nagata scheme is a Nagata scheme. -/
instance IsNagataScheme.openCover {X : Scheme.{u}} [IsNagataScheme X]
    (𝒰 : Scheme.OpenCover.{v, u} X) (i : 𝒰.I₀) : IsNagataScheme (𝒰.X i) :=
  IsNagataScheme.of_isOpenImmersion (𝒰.f i)

/-- The source of an isomorphism onto a Nagata scheme is a Nagata scheme. -/
theorem IsNagataScheme.of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] [IsNagataScheme Y] :
    IsNagataScheme X :=
  IsNagataScheme.of_isOpenImmersion f

/-- Being a Nagata scheme is invariant under scheme isomorphisms. -/
theorem Scheme.Iso.isNagataScheme_iff {X Y : Scheme.{u}} (e : X ≅ Y) :
    IsNagataScheme X ↔ IsNagataScheme Y :=
  ⟨fun _ ↦ IsNagataScheme.of_isIso e.inv, fun _ ↦ IsNagataScheme.of_isIso e.hom⟩

/-- An affine scheme `X` is a Nagata scheme if and only if its global sections ring `Γ(X, ⊤)` is a
Nagata ring. -/
theorem isNagataScheme_iff_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    IsNagataScheme X ↔ TauCeti.Ring.IsNagata Γ(X, ⊤) := by
  rw [Scheme.Iso.isNagataScheme_iff X.isoSpec, isNagataScheme_Spec_commRingCat_iff]

/-- A scheme `X` is a Nagata scheme as soon as every point of `X` lies in the range of an open
immersion from a Nagata scheme. -/
theorem IsNagataScheme.of_forall_exists_isOpenImmersion {X : Scheme.{u}}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (f : Y ⟶ X),
      IsOpenImmersion f ∧ IsNagataScheme Y ∧ x ∈ Set.range f) :
    IsNagataScheme X := by
  choose Y f hf hY hx using h
  let S_idx := Σ x : X, (Y x).affineOpens
  let fS : S_idx → X.affineOpens := fun ⟨x, V⟩ ↦
    ⟨(f x) ''ᵁ V.val, V.property.image_of_isOpenImmersion (f x)⟩
  refine isNagataScheme_of_affine_cover (S := fS) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := hx x
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      (Y x).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨x, ⟨V, hV⟩⟩, ⟨y, hyV, hy⟩⟩
  · rintro ⟨x, V⟩
    have : IsNagataScheme (Y x) := hY x
    have : TauCeti.Ring.IsNagata Γ(Y x, V) := inferInstance
    exact ((f x).appIso V.val).symm.commRingCatIsoToRingEquiv.isNagata

/-- A scheme `X` is a Nagata scheme if and only if every point `x : X` admits an affine open
neighbourhood `U` whose section ring `Γ(X, U)` is Nagata. -/
theorem isNagataScheme_iff_forall_exists_affineOpens {X : Scheme.{u}} :
    IsNagataScheme X ↔
      ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ TauCeti.Ring.IsNagata Γ(X, U) := by
  refine ⟨fun _ x ↦ ?_, fun h ↦ IsNagataScheme.of_forall_exists_isOpenImmersion fun x ↦ ?_⟩
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU, IsNagataScheme.isNagata_section_affineOpens ⟨U, hU⟩⟩
  · obtain ⟨U, hxU, hU⟩ := h x
    have : IsNagataScheme (Spec Γ(X, U)) := (isNagataScheme_Spec_commRingCat_iff _).mpr hU
    exact ⟨Spec Γ(X, U), U.property.fromSpec, U.property.isOpenImmersion_fromSpec, this,
      U.property.range_fromSpec.ge hxU⟩

/-- Being a Nagata scheme is local on open covers: for any open cover `𝒰` of `X`, `X` is a Nagata
scheme if and only if every cover piece `𝒰.X i` is a Nagata scheme. -/
theorem isNagataScheme_iff_openCover {X : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v, u} X) :
    IsNagataScheme X ↔ ∀ i, IsNagataScheme (𝒰.X i) :=
  ⟨fun _ i ↦ IsNagataScheme.openCover 𝒰 i, fun h ↦
    IsNagataScheme.of_forall_exists_isOpenImmersion fun x ↦
      ⟨𝒰.X (𝒰.idx x), 𝒰.f (𝒰.idx x), inferInstance, h (𝒰.idx x), 𝒰.covers x⟩⟩

/-- A scheme `X` is a Nagata scheme if and only if it admits an open cover by Nagata schemes. -/
theorem isNagataScheme_iff_exists_openCover {X : Scheme.{u}} :
    IsNagataScheme X ↔ ∃ 𝒰 : Scheme.OpenCover.{u, u} X, ∀ i, IsNagataScheme (𝒰.X i) :=
  ⟨fun _ ↦ ⟨X.affineCover, fun i ↦ IsNagataScheme.openCover X.affineCover i⟩,
    fun ⟨𝒰, h⟩ ↦ (isNagataScheme_iff_openCover 𝒰).mpr h⟩

end DefinitionAndLocality

section PermanenceAndNormalLocus

/-- Permanence of Nagata schemes under finite morphisms: if `f : X ⟶ Y` is finite and `Y` is a
Nagata scheme, then `X` is a Nagata scheme. -/
theorem IsNagataScheme.of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [IsNagataScheme Y] :
    IsNagataScheme X := by
  let fS : Y.affineOpens → X.affineOpens := fun U ↦ ⟨f ⁻¹ᵁ U.val, U.property.preimage f⟩
  refine isNagataScheme_of_affine_cover (S := fS) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hfxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hfxU⟩
  · intro U
    let : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U.val) := (f.app U.val).hom.toAlgebra
    have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U.val) :=
      RingHom.finite_algebraMap.mp (f.finite_app U.val U.property)
    exact TauCeti.Ring.IsNagata.of_finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U.val)

/-- Every closed subscheme (source of a closed immersion) of a Nagata scheme is a Nagata scheme. -/
theorem IsNagataScheme.of_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    [IsNagataScheme Y] : IsNagataScheme X :=
  IsNagataScheme.of_isFinite f

/-- Permanence over Noetherian universally Japanese bases: if `R` is a Noetherian universally
Japanese commutative ring and `f : X ⟶ Spec (.of R)` is locally of finite type, then `X` is a
Nagata scheme. -/
theorem IsNagataScheme.of_locallyOfFiniteType_spec {R : Type u} [CommRing R] [IsNoetherianRing R]
    [TauCeti.Ring.IsUniversallyJapanese R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [LocallyOfFiniteType f] : IsNagataScheme X where
  isNagata_section_affineOpens V := by
    let e : R ≃+* Γ(Spec (.of R), ⊤) :=
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
    have : IsNoetherianRing Γ(Spec (.of R), ⊤) := isNoetherianRing_of_ringEquiv R e
    have : TauCeti.Ring.IsUniversallyJapanese Γ(Spec (.of R), ⊤) := e.isUniversallyJapanese
    let : Algebra Γ(Spec (.of R), ⊤) Γ(X, V) := (f.appLE ⊤ V.val le_top).hom.toAlgebra
    have : Algebra.FiniteType Γ(Spec (.of R), ⊤) Γ(X, V) :=
      RingHom.finiteType_algebraMap.mp (f.finiteType_appLE (isAffineOpen_top _) V.property le_top)
    exact TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType Γ(Spec (.of R), ⊤) Γ(X, V)

/-- Every scheme locally of finite type over a field `k` is a Nagata scheme. -/
theorem IsNagataScheme.of_locallyOfFiniteType_field {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : IsNagataScheme X :=
  IsNagataScheme.of_locallyOfFiniteType_spec f

/-- **Openness of the normal locus on reduced Nagata schemes** (with no irreducibility assumption):
if `X` is a reduced Nagata scheme, then `X.normalLocus` is Zariski-open in `X`. -/
@[stacks 0357]
theorem IsNagataScheme.isOpen_normalLocus (X : Scheme.{u}) [IsReduced X] [IsNagataScheme X] :
    IsOpen X.normalLocus :=
  Scheme.isOpen_normalLocus_iff_forall_affineOpens.mpr fun U ↦
    TauCeti.Ring.IsNagata.isOpen_normalLocus_of_isReduced (R := Γ(X, U))

/-- On every reduced Nagata scheme `X`, `X.normalLocus` is both topologically dense and
Zariski-open in `X`. -/
theorem IsNagataScheme.dense_and_isOpen_normalLocus (X : Scheme.{u}) [IsReduced X]
    [IsNagataScheme X] : Dense X.normalLocus ∧ IsOpen X.normalLocus :=
  ⟨X.dense_normalLocus_of_isReduced, IsNagataScheme.isOpen_normalLocus X⟩

/-- On any reduced Nagata scheme `X`, the open subscheme cut out by `X.normalLocus` is a normal
scheme. -/
theorem IsNagataScheme.isNormalScheme_normalLocus_opens (X : Scheme.{u}) [IsReduced X]
    [IsNagataScheme X] :
    TauCeti.AlgebraicGeometry.IsNormalScheme
      (⟨X.normalLocus, IsNagataScheme.isOpen_normalLocus X⟩ : X.Opens) :=
  X.isNormalScheme_of_isOpen_normalLocus (IsNagataScheme.isOpen_normalLocus X)

end PermanenceAndNormalLocus

section RelativeNormalization

/-- **Finiteness of relative normalization over a Nagata base**: if `Y` is a Nagata scheme, `X` is
a reduced scheme, and `f : X ⟶ Y` is quasi-compact, quasi-separated, and locally of finite type,
then the relative normalization morphism `f.fromNormalization : f.normalization ⟶ Y` is finite. -/
@[stacks 035A]
instance Scheme.Hom.isFinite_fromNormalization_of_locallyOfFiniteType {X Y : Scheme.{u}}
    [IsReduced X] [IsNagataScheme Y] (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [LocallyOfFiniteType f] : IsFinite f.fromNormalization := by
  refine f.isFinite_fromNormalization_iff.mpr fun U hU ↦ ?_
  let A := Γ(Y, U)
  let : Algebra A Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have : TauCeti.Ring.IsNagata A := IsNagataScheme.isNagata_of_isAffineOpen hU
  obtain ⟨Us, hUs, hUf, hUc⟩ :=
    X.isBasis_affineOpens.exists_finite_of_isCompact (f.isCompact_preimage hU.isCompact)
  have : Finite Us := hUf.to_subtype
  have hle (V : Us) : V.val ≤ f ⁻¹ᵁ U := hUc.symm ▸ le_sSup V.property
  let B (V : Us) : Type u := Γ(X, V.val)
  let (V : Us) : Algebra A (B V) := (f.appLE U V.val (hle V)).hom.toAlgebra
  have (V : Us) : Algebra.FiniteType A (B V) :=
    RingHom.finiteType_algebraMap.mp (f.finiteType_appLE hU (hUs V.property) (hle V))
  have (V : Us) : Module.Finite A (integralClosure A (B V)) :=
    TauCeti.Ring.IsNagata.finite_integralClosure (B V)
  let ρV (V : Us) : Γ(X, f ⁻¹ᵁ U) →ₐ[A] B V :=
    { (X.presheaf.map (homOfLE (hle V)).op).hom with
      commutes' a := by
        change (f.app U ≫ X.presheaf.map (homOfLE (hle V)).op) a = (f.appLE U V.val (hle V)) a
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map] }
  let ρ : Γ(X, f ⁻¹ᵁ U) →ₐ[A] ∀ V : Us, B V := AlgHom.pi ρV
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    refine X.IsSheaf.section_ext fun x hx ↦ ?_
    obtain ⟨V, hVUs, hxV⟩ := Opens.mem_sSup.mp (hUc ▸ hx)
    have hV0 : (X.presheaf.map (homOfLE (hle ⟨V, hVUs⟩)).op) s = 0 := congrFun hs ⟨V, hVUs⟩
    exact ⟨V, hle ⟨V, hVUs⟩, hxV, hV0.trans (map_zero _).symm⟩
  have : Module.Finite A (integralClosure A (∀ V : Us, B V)) :=
    Module.Finite.equiv (TauCeti.integralClosurePiAlgEquiv A B).symm.toLinearEquiv
  exact Module.Finite.of_injective ρ.mapIntegralClosure.toLinearMap
    (AlgHom.mapIntegralClosure_injective hρ)

/-- Under the hypotheses of `Scheme.Hom.isFinite_fromNormalization_of_locallyOfFiniteType`, the
relative normalization scheme `f.normalization` is itself a Nagata scheme. -/
theorem Scheme.Hom.isNagataScheme_normalization_of_locallyOfFiniteType {X Y : Scheme.{u}}
    [IsReduced X] [IsNagataScheme Y] (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [LocallyOfFiniteType f] : IsNagataScheme f.normalization :=
  IsNagataScheme.of_isFinite f.fromNormalization

end RelativeNormalization

section IntegralNormalization

/-- On an integral Nagata scheme `X`, the coordinate domain `Γ(X, U)` of every nonempty affine open
`U` is a Japanese domain (`TauCeti.Ring.IsJapanese`). -/
theorem IsNagataScheme.isJapanese_of_isAffineOpen {X : Scheme.{u}} [IsIntegral X]
    [IsNagataScheme X] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    TauCeti.Ring.IsJapanese Γ(X, U) :=
  have := IsNagataScheme.isNagata_of_isAffineOpen hU
  inferInstance

/-- For an integral Nagata scheme `X` and any finite field extension `L` of `X.functionField`, the
normalization of `X` in `Spec L` along `Spec L ⟶ Spec k(X) ⟶ X` is finite over `X`. -/
@[stacks 035L]
instance IsNagataScheme.isFinite_fromNormalization_spec_extension {X : Scheme.{u}} [IsIntegral X]
    [IsNagataScheme X] (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization :=
  TauCeti.AlgebraicGeometry.isFinite_fromNormalization_of_isJapanese L fun _ hU _ ↦
    IsNagataScheme.isJapanese_of_isAffineOpen hU

/-- For an integral Nagata scheme `X` and any finite field extension `L` of `X.functionField`, the
normalization scheme of `X` in `Spec L` is a Nagata scheme. -/
instance IsNagataScheme.isNagataScheme_normalization_spec_extension {X : Scheme.{u}} [IsIntegral X]
    [IsNagataScheme X] (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L] :
    IsNagataScheme (Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
      X.fromSpecStalk (genericPoint X)).normalization :=
  IsNagataScheme.of_isFinite (Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
    X.fromSpecStalk (genericPoint X)).fromNormalization

/-- The absolute normalization morphism `X.fromNormalization : X.normalization ⟶ X` of an
integral Nagata scheme `X` in its function field is a finite morphism. -/
instance IsNagataScheme.isFinite_fromNormalization {X : Scheme.{u}} [IsIntegral X]
    [IsNagataScheme X] :
    IsFinite X.fromNormalization :=
  TauCeti.AlgebraicGeometry.isFinite_fromNormalization_fromSpecStalk_genericPoint_iff.mpr
    fun _ hU _ ↦
      have := IsNagataScheme.isNagata_of_isAffineOpen hU
      inferInstance

/-- The absolute normalization morphism `X.fromNormalization : X.normalization ⟶ X` of an
integral Nagata scheme `X` is a modification (`TauCeti.AlgebraicGeometry.IsModification`). -/
instance IsNagataScheme.isModification_fromNormalization {X : Scheme.{u}}
    [IsIntegral X] [IsNagataScheme X] :
    TauCeti.AlgebraicGeometry.IsModification X.fromNormalization :=
  have : IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
    inferInstanceAs (IsFinite X.fromNormalization)
  TauCeti.AlgebraicGeometry.isModification_fromNormalization_fromSpecStalk_genericPoint

/-- The absolute normalization `X.normalization` of an integral Nagata scheme `X` is again a
Nagata scheme. -/
instance IsNagataScheme.isNagataScheme_normalization {X : Scheme.{u}} [IsIntegral X]
    [IsNagataScheme X] :
    IsNagataScheme X.normalization :=
  IsNagataScheme.of_isFinite X.fromNormalization

/-- **Curve resolution by normalization on integral Nagata schemes**: if `X` is an integral Nagata
scheme with `topologicalKrullDim X ≤ 1`, then its normalization `X.normalization` is a regular
scheme. -/
@[stacks 0C45]
theorem IsNagataScheme.isRegular_normalization_of_topologicalKrullDim_le_one
    {X : Scheme.{u}} [IsIntegral X] [IsNagataScheme X] (hX : topologicalKrullDim X ≤ 1) :
    TauCeti.AlgebraicGeometry.IsRegular X.normalization :=
  have : IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
    inferInstanceAs (IsFinite X.fromNormalization)
  TauCeti.AlgebraicGeometry.isRegular_normalization_fromSpecStalk_genericPoint hX

end IntegralNormalization

section Witnesses

/-- The split nodal curve algebra `TauCeti.NodeAlgebra ℚ 0` is a Nagata ring, being of finite type
over the field `ℚ`. -/
theorem isNagata_nodeAlgebra_rat : TauCeti.Ring.IsNagata (TauCeti.NodeAlgebra ℚ 0) := by
  have : Algebra.FiniteType ℚ (TauCeti.NodeAlgebra ℚ 0) :=
    Algebra.FiniteType.of_surjective (TauCeti.NodeAlgebra.mk (0 : ℚ))
      (TauCeti.NodeAlgebra.mk_surjective (0 : ℚ))
  exact TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType ℚ (TauCeti.NodeAlgebra ℚ 0)

/-- Positive witness: the split nodal curve `Spec (.of (TauCeti.NodeAlgebra ℚ 0))` over `ℚ` is a
Nagata scheme. -/
theorem isNagataScheme_spec_nodeAlgebra_rat :
    IsNagataScheme (Spec (.of (TauCeti.NodeAlgebra ℚ 0))) :=
  isNagataScheme_Spec_iff.mpr isNagata_nodeAlgebra_rat

/-- Negative ring witness: `MvPolynomial ℕ ℚ` is not a Nagata ring, since it is not Noetherian. -/
theorem not_isNagata_mvPolynomial_nat_rat :
    ¬ TauCeti.Ring.IsNagata (MvPolynomial ℕ ℚ) :=
  fun h ↦ not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)
    (MvPolynomial.isNoetherianRing_iff.mp h.toIsNoetherian).2

/-- Negative scheme witness: `Spec (.of (MvPolynomial ℕ ℚ))` is not a Nagata scheme. -/
theorem not_isNagataScheme_spec_mvPolynomial_nat_rat :
    ¬ IsNagataScheme (Spec (.of (MvPolynomial ℕ ℚ))) := by
  rw [isNagataScheme_Spec_iff]
  exact not_isNagata_mvPolynomial_nat_rat

/-- Active openness witness: there exists a nontrivial reduced Nagata scheme that is not globally
normal yet has dense open normal locus (namely `Spec (.of (TauCeti.NodeAlgebra ℚ 0))`). -/
theorem exists_nontrivial_isReduced_isNagataScheme_not_isNormalScheme :
    ∃ X : Scheme.{0},
      Nontrivial X ∧ IsReduced X ∧ IsNagataScheme X ∧
        ¬ TauCeti.AlgebraicGeometry.IsNormalScheme X ∧
        Dense X.normalLocus ∧ IsOpen X.normalLocus := by
  let X : Scheme.{0} := Spec (.of (TauCeti.NodeAlgebra ℚ 0))
  have : _root_.IsReduced (TauCeti.NodeAlgebra ℚ 0) := Ring.isReduced_nodeAlgebra_rat
  have : IsReduced X := inferInstance
  have : IsNagataScheme X := isNagataScheme_spec_nodeAlgebra_rat
  have hnotNorm : ¬ TauCeti.AlgebraicGeometry.IsNormalScheme X := by
    rw [← Scheme.normalLocus_eq_univ_iff]
    exact Scheme.normalLocus_spec_nodeAlgebra_rat_ne_univ
  exact ⟨X, Scheme.nontrivial_spec_nodeAlgebra_rat, inferInstance, inferInstance, hnotNorm,
    IsNagataScheme.dense_and_isOpen_normalLocus X⟩

/-- Non-vacuity witness: there exists a nontrivial Nagata scheme. -/
theorem exists_nontrivial_isNagataScheme :
    ∃ X : Scheme.{0}, Nontrivial X ∧ IsNagataScheme X :=
  ⟨Spec (.of (TauCeti.NodeAlgebra ℚ 0)), Scheme.nontrivial_spec_nodeAlgebra_rat,
    isNagataScheme_spec_nodeAlgebra_rat⟩

/-- Non-tautology witness: there exists a nontrivial scheme that is not a Nagata scheme (namely
`Spec (.of (MvPolynomial ℕ ℚ))`). -/
theorem exists_nontrivial_not_isNagataScheme :
    ∃ X : Scheme.{0}, Nontrivial X ∧ ¬ IsNagataScheme X :=
  ⟨Spec (.of (MvPolynomial ℕ ℚ)), nontrivial_spec_mvPolynomial_nat_rat,
    not_isNagataScheme_spec_mvPolynomial_nat_rat⟩

end Witnesses

end AlgebraicGeometry
