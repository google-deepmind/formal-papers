module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module

import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Finiteness.Nakayama
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-!
# Finite-Type Ideal Sheaves, Finitely Presented Closed Immersions, and Clopen Idempotents

For a quasi-coherent ideal sheaf `I : X.IdealSheafData` on an arbitrary scheme `X`, this module
establishes the equivalence between finite-type generation of the `𝒪_X`-module `I.sheaf`, local
finite presentation of the closed immersion `I.subschemeι : V(I) ⟶ X`, and finite generation of the
component ideals `I.ideal U` on all (or on a covering family of) affine open subschemes `U ⊆ X`.

Building on this four-way equivalence, we prove algebraic and functorial closure properties of
finite-type ideal sheaves, the Nakayama determinant criterion characterizing when `I.subschemeι` is
an open (hence clopen) immersion via finite type and idempotence (`I ^ 2 = I`), retrocompactness of
the open complement `X \ Supp(I)`, and three non-Noetherian sharpness witnesses over infinite
polynomial and Boolean product rings.

## Main declarations

* `isFiniteType_sheaf_iff_forall_fg`, `isFiniteType_sheaf_iff_locallyOfFinitePresentation`,
  `isFiniteType_sheaf_iff_forall_exists_fg`, `isFiniteType_sheaf_tfae`: four-way equivalence for
  `I.sheaf.IsFiniteType`.
* `fg_ideal_of_isFiniteType_sheaf`, `locallyOfFinitePresentation_subschemeι_of_isFiniteType_sheaf`:
  projections from `I.sheaf.IsFiniteType` to affine finite generation and local finite presentation.
* `isFiniteType_sheaf_bot`, `isFiniteType_sheaf_top`, `isFiniteType_sheaf_sup`,
  `isFiniteType_sheaf_mul`, `isFiniteType_sheaf_pow`, `isFiniteType_sheaf_finset_prod`,
  `isFiniteType_sheaf_comap`, `isFiniteType_sheaf_ofIdealTop_of_fg`,
  `isFiniteType_sheaf_ofIdealTop_iff`, `IsEffectiveCartier.isFiniteType_sheaf`,
  `isFiniteType_sheaf_of_isLocallyNoetherian`: algebraic, pullback, global-section, effective
  Cartier, and locally Noetherian closure properties.
* `isOpenImmersion_subschemeι_iff`, `isOpenImmersion_subschemeι_iff_locallyOfFinitePresentation`:
  Nakayama idempotent characterization of clopen subscheme immersions.
* `quasiCompact_compl_ι_of_isFiniteType_sheaf`: quasi-compactness of
  `Scheme.Opens.ι I.support.compl` for finite-type `I`.
* `not_isFiniteType_sheaf_mvPolynomial_span_range_X`,
  `not_quasiCompact_compl_ι_mvPolynomial_span_range_X`,
  `support_compl_eq_bot_mvPolynomial_quotient_sq`,
  `quasiCompact_compl_ι_mvPolynomial_quotient_sq`,
  `not_isFiniteType_sheaf_mvPolynomial_quotient_sq`,
  `pow_two_eq_self_pi_zmod_two_iSup_single`,
  `not_isFiniteType_sheaf_pi_zmod_two_iSup_single`,
  `not_isOpenImmersion_subschemeι_pi_zmod_two_iSup_single`,
  `isOpenImmersion_subschemeι_pi_zmod_two_span_single`: sharp non-Noetherian counterexamples and
  nontrivial clopen witness.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

section General

variable {X Y : Scheme.{u}}

private noncomputable def sectionsLinearEquiv (I : X.IdealSheafData) (U : X.Opens) :
    Γ(I.sheaf, U) ≃ₗ[Γ(X, U)] I.sections U where
  toFun t := ⟨Scheme.Modules.Hom.app I.sheafι U t, I.sheafι_app_mem U t⟩
  invFun s := I.sectionMk s.val s.property
  left_inv t := I.sheafι_app_injective U
    (I.sheafι_app_sectionMk (Scheme.Modules.Hom.app I.sheafι U t) (I.sheafι_app_mem U t))
  right_inv s := Subtype.ext (I.sheafι_app_sectionMk s.val s.property)
  map_add' s t := Subtype.ext (map_add _ s t)
  map_smul' r t := Subtype.ext (Scheme.Modules.Hom.app_smul I.sheafι r t)

/-- Viewed as an `𝒪_X`-module, an ideal sheaf `I` on `X` is of finite type if and only if its
component ideal `I.ideal U` is finitely generated on every affine open `U ⊆ X`. -/
theorem isFiniteType_sheaf_iff_forall_fg (I : X.IdealSheafData) :
    I.sheaf.IsFiniteType ↔ ∀ U : X.affineOpens, (I.ideal U).FG := by
  rw [Scheme.Modules.isFiniteType_iff_finite_sections]
  refine ⟨fun h U ↦ ?_, fun h U hU ↦ ?_⟩
  · have hfin : Module.Finite Γ(X, U.val) Γ(I.sheaf, U.val) := h U.val U.property
    have hsec : Module.Finite Γ(X, U.val) (I.sections U.val) :=
      Module.Finite.equiv (sectionsLinearEquiv I U.val)
    have hfg : Submodule.FG (I.sections U.val) :=
      (Module.Finite.iff_fg (N := I.sections U.val)).mp hsec
    rwa [I.sections_eq_ideal U] at hfg
  · have hfg : Submodule.FG (I.sections U) := by
      rw [I.sections_eq_ideal ⟨U, hU⟩]
      exact h ⟨U, hU⟩
    have hsec : Module.Finite Γ(X, U) (I.sections U) :=
      (Module.Finite.iff_fg (N := I.sections U)).mpr hfg
    exact Module.Finite.equiv (sectionsLinearEquiv I U).symm

/-- Viewed as an `𝒪_X`-module, an ideal sheaf `I` on `X` is of finite type if and only if its
associated closed immersion `I.subschemeι : V(I) ⟶ X` is locally of finite presentation. -/
theorem isFiniteType_sheaf_iff_locallyOfFinitePresentation (I : X.IdealSheafData) :
    I.sheaf.IsFiniteType ↔ LocallyOfFinitePresentation I.subschemeι := by
  rw [isFiniteType_sheaf_iff_forall_fg, IsClosedImmersion.locallyOfFinitePresentation_iff,
    I.ker_subschemeι]

/-- Viewed as an `𝒪_X`-module, an ideal sheaf `I` on `X` is of finite type if and only if every
point `x : X` belongs to an affine open `U ⊆ X` on which `I.ideal U` is finitely generated. -/
theorem isFiniteType_sheaf_iff_forall_exists_fg (I : X.IdealSheafData) :
    I.sheaf.IsFiniteType ↔ ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ (I.ideal U).FG := by
  rw [isFiniteType_sheaf_iff_locallyOfFinitePresentation,
    IsClosedImmersion.locallyOfFinitePresentation_iff_exists_fg, I.ker_subschemeι]

/-- Four-way characterization of finite-type ideal sheaves: `I.sheaf` is of finite type as an
`𝒪_X`-module, `I.subschemeι` is locally of finite presentation, `I.ideal U` is finitely generated on
every affine open `U ⊆ X`, and `X` is covered by affine opens on which `I.ideal U` is finitely
generated. -/
theorem isFiniteType_sheaf_tfae (I : X.IdealSheafData) :
    List.TFAE
      [I.sheaf.IsFiniteType,
        LocallyOfFinitePresentation I.subschemeι,
        ∀ U : X.affineOpens, (I.ideal U).FG,
        ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ (I.ideal U).FG] := by
  tfae_have 1 ↔ 2 := isFiniteType_sheaf_iff_locallyOfFinitePresentation I
  tfae_have 1 ↔ 3 := isFiniteType_sheaf_iff_forall_fg I
  tfae_have 1 ↔ 4 := isFiniteType_sheaf_iff_forall_exists_fg I
  tfae_finish

/-- If `I.sheaf` is of finite type, then `I.ideal U` is finitely generated on every affine open
`U ⊆ X`. -/
theorem fg_ideal_of_isFiniteType_sheaf (I : X.IdealSheafData) [hI : I.sheaf.IsFiniteType]
    (U : X.affineOpens) : (I.ideal U).FG :=
  (isFiniteType_sheaf_iff_forall_fg I).mp hI U

/-- If `I.sheaf` is of finite type, then the closed immersion `I.subschemeι : V(I) ⟶ X` is locally
of finite presentation. -/
instance locallyOfFinitePresentation_subschemeι_of_isFiniteType_sheaf (I : X.IdealSheafData)
    [hI : I.sheaf.IsFiniteType] : LocallyOfFinitePresentation I.subschemeι :=
  (isFiniteType_sheaf_iff_locallyOfFinitePresentation I).mp hI

/-- The zero ideal sheaf `⊥` on `X` is of finite type as an `𝒪_X`-module. -/
instance isFiniteType_sheaf_bot : (⊥ : X.IdealSheafData).sheaf.IsFiniteType :=
  (isFiniteType_sheaf_iff_forall_fg ⊥).mpr fun _ ↦ Submodule.fg_bot

/-- The unit ideal sheaf `⊤` on `X` is of finite type as an `𝒪_X`-module. -/
instance isFiniteType_sheaf_top : (⊤ : X.IdealSheafData).sheaf.IsFiniteType :=
  (isFiniteType_sheaf_iff_forall_fg ⊤).mpr fun _ ↦ ⟨{1}, by simp⟩

/-- The sum `I ⊔ J` of two finite-type ideal sheaves on `X` is of finite type. -/
theorem isFiniteType_sheaf_sup (I J : X.IdealSheafData) [I.sheaf.IsFiniteType]
    [J.sheaf.IsFiniteType] : (I ⊔ J).sheaf.IsFiniteType :=
  (isFiniteType_sheaf_iff_forall_fg (I ⊔ J)).mpr fun U ↦
    Submodule.FG.sup (fg_ideal_of_isFiniteType_sheaf I U) (fg_ideal_of_isFiniteType_sheaf J U)

/-- The product `I * J` of two finite-type ideal sheaves on `X` is of finite type. -/
theorem isFiniteType_sheaf_mul (I J : X.IdealSheafData) [I.sheaf.IsFiniteType]
    [J.sheaf.IsFiniteType] : (I * J).sheaf.IsFiniteType :=
  (isFiniteType_sheaf_iff_forall_fg (I * J)).mpr fun U ↦
    Submodule.FG.mul (fg_ideal_of_isFiniteType_sheaf I U) (fg_ideal_of_isFiniteType_sheaf J U)

/-- Every natural power `I ^ n` of a finite-type ideal sheaf `I` on `X` is of finite type. -/
theorem isFiniteType_sheaf_pow (I : X.IdealSheafData) [I.sheaf.IsFiniteType] (n : ℕ) :
    (I ^ n).sheaf.IsFiniteType := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_top]
    infer_instance
  | succ n ih =>
    rw [pow_succ]
    have := ih
    exact isFiniteType_sheaf_mul (I ^ n) I

/-- A finite product of finite-type ideal sheaves on `X` is of finite type. -/
theorem isFiniteType_sheaf_finset_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData)
    (hI : ∀ i ∈ s, (I i).sheaf.IsFiniteType) : (∏ i ∈ s, I i).sheaf.IsFiniteType := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_eq_top]
    infer_instance
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have := hI a (Finset.mem_insert_self a s)
    have := ih fun b hb ↦ hI b (Finset.mem_insert_of_mem hb)
    exact isFiniteType_sheaf_mul (I a) (∏ i ∈ s, I i)

/-- Pulling back a finite-type ideal sheaf along an arbitrary scheme morphism `f : X ⟶ Y` yields a
finite-type ideal sheaf on `X`. -/
theorem isFiniteType_sheaf_comap (I : Y.IdealSheafData) [I.sheaf.IsFiniteType] (f : X ⟶ Y) :
    (I.comap f).sheaf.IsFiniteType := by
  rw [isFiniteType_sheaf_iff_forall_exists_fg]
  intro x
  obtain ⟨V, hV, hfx, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f x))
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := f ⁻¹ᵁ V) hfx
  refine ⟨⟨U, hU⟩, hxU, ?_⟩
  rw [ideal_comap_of_le I f ⟨V, hV⟩ ⟨U, hU⟩ hUV]
  exact (fg_ideal_of_isFiniteType_sheaf I ⟨V, hV⟩).map _

/-- For a finitely generated ideal `J` of global sections of `X`, the induced ideal sheaf
`ofIdealTop J` is of finite type. -/
theorem isFiniteType_sheaf_ofIdealTop_of_fg {J : Ideal Γ(X, ⊤)} (hJ : J.FG) :
    (ofIdealTop J).sheaf.IsFiniteType :=
  (isFiniteType_sheaf_iff_forall_fg (ofIdealTop J)).mpr fun U ↦ by
    rw [ofIdealTop_ideal]
    exact hJ.map _

/-- On an affine scheme `X`, the ideal sheaf `ofIdealTop J` generated by an ideal `J` of global
sections is of finite type if and only if `J` is finitely generated. -/
@[simp, grind =]
theorem isFiniteType_sheaf_ofIdealTop_iff [IsAffine X] {J : Ideal Γ(X, ⊤)} :
    (ofIdealTop J).sheaf.IsFiniteType ↔ J.FG := by
  refine ⟨fun h ↦ ?_, isFiniteType_sheaf_ofIdealTop_of_fg⟩
  have htop := fg_ideal_of_isFiniteType_sheaf (ofIdealTop J) ⟨⊤, isAffineOpen_top X⟩
  simpa using htop

/-- Every effective Cartier divisor ideal sheaf on `X` is of finite type as an `𝒪_X`-module. -/
theorem IsEffectiveCartier.isFiniteType_sheaf {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    I.sheaf.IsFiniteType :=
  (isFiniteType_sheaf_iff_locallyOfFinitePresentation I).mpr
    (TauCeti.locallyOfFinitePresentation_subschemeι_of_isEffectiveCartier hI)

/-- On a locally Noetherian scheme `X`, every quasi-coherent ideal sheaf is of finite type. -/
instance isFiniteType_sheaf_of_isLocallyNoetherian [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : I.sheaf.IsFiniteType :=
  (isFiniteType_sheaf_iff_forall_fg I).mpr fun U ↦
    (IsLocallyNoetherian.component_noetherian U).noetherian (I.ideal U)

private lemma isOpenImmersion_subschemeι_morphismRestrict_iff (I : X.IdealSheafData)
    (U : X.affineOpens) :
    IsOpenImmersion (I.subschemeι ∣_ U.val) ↔
      ∃ e : Γ(X, U), IsIdempotentElem e ∧ I.ideal U = Ideal.span {e} := by
  have : IsAffine U.val.toScheme := U.property
  have : IsAffine (I.subschemeι ⁻¹ᵁ U.val).toScheme := U.property.preimage I.subschemeι
  let f := I.subschemeι ∣_ U.val
  have hsurj : Function.Surjective f.appTop.hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine f).2
  rw [MorphismProperty.arrow_mk_iso_iff @IsOpenImmersion (arrowIsoSpecΓOfIsAffine f),
    isOpenImmersion_SpecMap_iff_of_surjective f.appTop hsurj]
  let W : X.affineOpens :=
    ⟨U.val.ι ''ᵁ ⊤, (isAffineOpen_top U.val.toScheme).image_of_isOpenImmersion _⟩
  have hker : RingHom.ker f.appTop.hom = I.ideal W := by
    change RingHom.ker ((I.subschemeι ∣_ U.val).appTop).hom = I.ideal W
    rw [morphismRestrict_appTop]
    change RingHom.ker ((I.subschemeι.app W.val ≫
      I.subscheme.presheaf.map
        (eqToHom (image_morphismRestrict_preimage I.subschemeι U.val ⊤)).op).hom) = I.ideal W
    rw [CommRingCat.hom_comp, RingHom.ker_comp_of_injective _
      (ConcreteCategory.bijective_of_isIso _).1]
    exact I.ker_subschemeι_app W
  rw [hker]
  let φ : Γ(X, U) ≃+* Γ(U.val.toScheme, ⊤) := U.val.topIso.symm.commRingCatIsoToRingEquiv
  have hmap : (I.ideal U).map φ.toRingHom = I.ideal W := by
    change (I.ideal U).map U.val.topIso.inv.hom = I.ideal W
    rw [Scheme.Opens.topIso_inv]
    exact I.map_ideal (U := W) (V := U) U.val.ι_image_top.le
  constructor
  · rintro ⟨e, he, hW⟩
    refine ⟨φ.symm e, he.map φ.symm.toRingHom, ?_⟩
    have h1 := congrArg (Ideal.map φ.symm.toRingHom) (hmap.trans hW)
    simpa [Ideal.map_map, Ideal.map_span] using h1
  · rintro ⟨e, he, hU⟩
    refine ⟨φ e, he.map φ.toRingHom, ?_⟩
    rw [← hmap, hU, Ideal.map_span, Set.image_singleton]
    rfl

/-- **Nakayama idempotent criterion for clopen subschemes.** For a quasi-coherent ideal sheaf `I` on
a scheme `X`, the closed immersion `I.subschemeι : V(I) ⟶ X` is an open immersion if and only if
`I.sheaf` is of finite type and `I` is idempotent (`I ^ 2 = I`). -/
theorem isOpenImmersion_subschemeι_iff (I : X.IdealSheafData) :
    IsOpenImmersion I.subschemeι ↔ I.sheaf.IsFiniteType ∧ I ^ 2 = I := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsOpenImmersion)
    (fun U : X.affineOpens ↦ U.val) (iSup_affineOpens_eq_top X)]
  constructor
  · intro h
    have hopen : IsOpenImmersion I.subschemeι :=
      (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsOpenImmersion)
        (fun U : X.affineOpens ↦ U.val) (iSup_affineOpens_eq_top X)).mpr h
    refine ⟨(isFiniteType_sheaf_iff_locallyOfFinitePresentation I).mpr inferInstance, ?_⟩
    ext U : 2
    obtain ⟨e, he, hU⟩ := (isOpenImmersion_subschemeι_morphismRestrict_iff I U).mp (h U)
    rw [ideal_pow, Pi.pow_apply, hU, pow_two, Ideal.span_singleton_mul_span_singleton, he.eq]
  · rintro ⟨hFT, hpow⟩ U
    rw [isOpenImmersion_subschemeι_morphismRestrict_iff]
    have hfg : (I.ideal U).FG := fg_ideal_of_isFiniteType_sheaf I U
    have hsq : I.ideal U ≤ I.ideal U • I.ideal U := by
      have hU : (I ^ 2).ideal U = I.ideal U := congrArg (fun K ↦ K.ideal U) hpow
      rw [ideal_pow, Pi.pow_apply, pow_two, ← smul_eq_mul] at hU
      exact hU.symm.le
    obtain ⟨e, heI, he⟩ :=
      Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul (I.ideal U) (I.ideal U) hfg hsq
    refine ⟨e, he e heI,
      le_antisymm (fun a ha ↦ ?_) ((Submodule.span_singleton_le_iff_mem e _).mpr heI)⟩
    exact Ideal.mem_span_singleton.mpr ⟨a, (he a ha).symm⟩

/-- Equivalent formulation of the Nakayama clopen criterion in terms of local finite presentation of
`I.subschemeι` and multiplicative idempotence `I * I = I`. -/
theorem isOpenImmersion_subschemeι_iff_locallyOfFinitePresentation (I : X.IdealSheafData) :
    IsOpenImmersion I.subschemeι ↔ LocallyOfFinitePresentation I.subschemeι ∧ I * I = I := by
  rw [isOpenImmersion_subschemeι_iff, isFiniteType_sheaf_iff_locallyOfFinitePresentation, pow_two]

/-- If `I.sheaf` is of finite type on `X`, then the open complement `X \ Supp(I)` is retrocompact in
`X`, that is, its canonical open immersion `Scheme.Opens.ι I.support.compl` is quasi-compact. -/
theorem quasiCompact_compl_ι_of_isFiniteType_sheaf (I : X.IdealSheafData)
    [I.sheaf.IsFiniteType] : QuasiCompact (Scheme.Opens.ι I.support.compl) := by
  let j := Scheme.Opens.ι I.support.compl
  have key (U : X.affineOpens) : IsCompact (j ⁻¹ᵁ U.val : Set I.support.compl) := by
    let hU : IsAffineOpen U.val := U.property
    rw [j.isOpenEmbedding.isInducing.isCompact_iff]
    obtain ⟨s, hs⟩ := fg_ideal_of_isFiniteType_sheaf I U
    have himg : j '' (j ⁻¹ᵁ U.val : Set I.support.compl) =
        ⋃ f ∈ s, (X.basicOpen f : Set X) := by
      change j '' (j ⁻¹' (U.val : Set X)) = ⋃ f ∈ s, (X.basicOpen f : Set X)
      rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      ext x
      simp only [SetLike.mem_coe, Closeds.coe_compl, Set.mem_compl_iff, Set.mem_inter_iff,
        Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxU, hx⟩
        rw [I.mem_support_iff_of_mem (U := U) hxU, ← hs, X.zeroLocus_span,
          X.mem_zeroLocus_iff] at hx
        push Not at hx
        exact hx
      · rintro ⟨f, hfs, hxf⟩
        have hxU : x ∈ U.val := X.basicOpen_le f hxf
        refine ⟨hxU, fun hx ↦ ?_⟩
        rw [I.mem_support_iff_of_mem (U := U) hxU, ← hs, X.zeroLocus_span,
          X.mem_zeroLocus_iff] at hx
        exact hx f hfs hxf
    rw [himg]
    exact s.finite_toSet.isCompact_biUnion fun f _ ↦ (hU.basicOpen f).isCompact
  exact quasiCompact_iff_forall_isAffineOpen.mpr fun U hU ↦ key ⟨U, hU⟩

end General

section SharpnessWitnesses

private lemma fg_map_ΓSpecIso_inv_iff {R : CommRingCat.{u}} {J : Ideal R} :
    (J.map (Scheme.ΓSpecIso R).inv.hom).FG ↔ J.FG := by
  constructor
  · intro h
    have hmap := h.map (Scheme.ΓSpecIso R).hom.hom
    simpa only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
      Ideal.map_id] using hmap
  · exact fun h ↦ h.map _

private lemma coe_support_ofIdealTop_map_ΓSpecIso_inv {R : CommRingCat.{u}} (J : Ideal R) :
    ((ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)).support : Set (Spec R)) =
      PrimeSpectrum.zeroLocus (J : Set R) := by
  change (Spec R).zeroLocus (J.map (Scheme.ΓSpecIso R).inv.hom : Set Γ(Spec R, ⊤)) =
    PrimeSpectrum.zeroLocus (J : Set R)
  rw [Spec_zeroLocus]
  congr 1
  change ((J.map (Scheme.ΓSpecIso R).inv.hom).comap (Scheme.ΓSpecIso R).inv.hom : Set R) = J
  rw [Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)]

/-- On `Spec (ℚ[X_n | n ∈ ℕ])`, the ideal sheaf generated by all indeterminates `X_n` is not of
finite type as an `𝒪`-module. -/
theorem not_isFiniteType_sheaf_mvPolynomial_span_range_X :
    ¬ (ofIdealTop ((Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))).map
      (Scheme.ΓSpecIso (.of (MvPolynomial ℕ ℚ))).inv.hom)).sheaf.IsFiniteType := by
  rw [isFiniteType_sheaf_ofIdealTop_iff, fg_map_ΓSpecIso_inv_iff]
  rintro ⟨s, hs⟩
  let N : ℕ := (s.biUnion MvPolynomial.vars).sup id + 1
  let φ : MvPolynomial ℕ ℚ →+* ℚ :=
    MvPolynomial.eval₂Hom (RingHom.id ℚ) fun n ↦ if n = N then 1 else 0
  have hconst : Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)) ≤
      RingHom.ker MvPolynomial.constantCoeff := by
    rw [Ideal.span_le]
    rintro p ⟨n, rfl⟩
    simp [RingHom.mem_ker]
  have hs_ker : (s : Set (MvPolynomial ℕ ℚ)) ⊆ RingHom.ker φ := by
    intro p hp
    have hp0 : MvPolynomial.constantCoeff p = 0 :=
      hconst (hs ▸ Ideal.subset_span hp)
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hvars : ∀ i ∈ p.vars, (if i = N then (1 : ℚ) else 0) = 0 := by
      intro i hi
      have hiN : i < N := Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨p, hp, hi⟩))
      simp [ne_of_lt hiN]
    rw [MvPolynomial.eval₂Hom_eq_constantCoeff_of_vars _ hvars, hp0, map_zero]
  have hX : (MvPolynomial.X N : MvPolynomial ℕ ℚ) ∈ RingHom.ker φ :=
    (Ideal.span_le.mpr hs_ker) (hs.symm ▸ Ideal.subset_span ⟨N, rfl⟩)
  rw [RingHom.mem_ker] at hX
  simp [φ] at hX

/-- On `Spec (ℚ[X_n | n ∈ ℕ])`, the open complement immersion of the ideal sheaf generated by all
indeterminates `X_n` is not quasi-compact. -/
theorem not_quasiCompact_compl_ι_mvPolynomial_span_range_X :
    ¬ QuasiCompact (Scheme.Opens.ι (ofIdealTop
      ((Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))).map
        (Scheme.ΓSpecIso (.of (MvPolynomial ℕ ℚ))).inv.hom)).support.compl) := by
  intro hqc
  let J : Ideal (MvPolynomial ℕ ℚ) :=
    Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))
  let I : (Spec (.of (MvPolynomial ℕ ℚ))).IdealSheafData :=
    ofIdealTop (J.map (Scheme.ΓSpecIso (.of (MvPolynomial ℕ ℚ))).inv.hom)
  have hcomp_sp : CompactSpace I.support.compl :=
    QuasiCompact.compactSpace_of_compactSpace (Scheme.Opens.ι I.support.compl)
  have hcomp : IsCompact (I.support.compl : Set (Spec (.of (MvPolynomial ℕ ℚ)))) :=
    isCompact_iff_compactSpace.mpr hcomp_sp
  have hset : (I.support.compl : Set (Spec (.of (MvPolynomial ℕ ℚ)))) =
      (PrimeSpectrum.zeroLocus (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)))ᶜ := by
    rw [Closeds.coe_compl, coe_support_ofIdealTop_map_ΓSpecIso_inv]
    exact congrArg compl (PrimeSpectrum.zeroLocus_span _)
  let Uset : Set (PrimeSpectrum (MvPolynomial ℕ ℚ)) :=
    (PrimeSpectrum.zeroLocus (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)))ᶜ
  have hcomp' : IsCompact Uset := Eq.mp (congrArg IsCompact hset) hcomp
  have hcov : Uset ⊆
      ⋃ n : ℕ, SetLike.coe (PrimeSpectrum.basicOpen (MvPolynomial.X n : MvPolynomial ℕ ℚ)) := by
    intro p hp
    rw [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff] at hp
    push Not at hp
    obtain ⟨n, hn⟩ := hp
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨t, ht⟩ := hcomp'.elim_finite_subcover
    (fun n : ℕ ↦ SetLike.coe (PrimeSpectrum.basicOpen (MvPolynomial.X n : MvPolynomial ℕ ℚ)))
    (fun n ↦ (PrimeSpectrum.basicOpen (MvPolynomial.X n : MvPolynomial ℕ ℚ)).isOpen) hcov
  let N : ℕ := t.sup id + 1
  let ψ : MvPolynomial ℕ ℚ →+* ℚ :=
    MvPolynomial.eval₂Hom (RingHom.id ℚ) fun n ↦ if n = N then 1 else 0
  let p : PrimeSpectrum (MvPolynomial ℕ ℚ) := PrimeSpectrum.comap ψ ⊥
  have hp_mem : p ∈ Uset := by
    rw [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus]
    intro hsub
    have hXN : MvPolynomial.X N ∈ p.asIdeal := hsub ⟨N, rfl⟩
    change ψ (MvPolynomial.X N) ∈ (⊥ : Ideal ℚ) at hXN
    simp [ψ] at hXN
  obtain ⟨n, hnt, hpn⟩ := Set.mem_iUnion₂.mp (ht hp_mem)
  have hnN : n ≠ N := ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hnt))
  apply hpn
  change ψ (MvPolynomial.X n) ∈ (⊥ : Ideal ℚ)
  simp [ψ, hnN]

/-- On `Spec (ℚ[X_n | n ∈ ℕ] / (X_n^2 | n ∈ ℕ))`, the ideal sheaf generated by the residue classes
of all `X_n` has empty open complement (`support.compl = ⊥`). -/
theorem support_compl_eq_bot_mvPolynomial_quotient_sq :
    let sqIdeal : Ideal (MvPolynomial ℕ ℚ) :=
      Ideal.span (Set.range fun n : ℕ ↦ (MvPolynomial.X n : MvPolynomial ℕ ℚ) ^ 2)
    let maxNil : Ideal (MvPolynomial ℕ ℚ ⧸ sqIdeal) :=
      Ideal.span (Set.range fun n : ℕ ↦ Ideal.Quotient.mk sqIdeal (MvPolynomial.X n))
    (ofIdealTop (maxNil.map
      (Scheme.ΓSpecIso (.of (MvPolynomial ℕ ℚ ⧸ sqIdeal))).inv.hom)).support.compl = ⊥ := by
  intro sqIdeal maxNil
  apply SetLike.coe_injective
  rw [Closeds.coe_compl, Opens.coe_bot, Set.compl_empty_iff,
    coe_support_ofIdealTop_map_ΓSpecIso_inv, PrimeSpectrum.zeroLocus_span]
  refine Set.eq_univ_of_forall fun p ↦ ?_
  rw [PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff]
  intro n
  apply p.isPrime.mem_of_pow_mem 2
  have h0 : Ideal.Quotient.mk sqIdeal ((MvPolynomial.X n : MvPolynomial ℕ ℚ) ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl⟩)
  rw [← map_pow, h0]
  exact p.asIdeal.zero_mem

/-- On `Spec (ℚ[X_n | n ∈ ℕ] / (X_n^2 | n ∈ ℕ))`, the open complement immersion of the ideal sheaf
generated by the residue classes of all `X_n` is quasi-compact. -/
theorem quasiCompact_compl_ι_mvPolynomial_quotient_sq :
    let sqIdeal : Ideal (MvPolynomial ℕ ℚ) :=
      Ideal.span (Set.range fun n : ℕ ↦ (MvPolynomial.X n : MvPolynomial ℕ ℚ) ^ 2)
    let maxNil : Ideal (MvPolynomial ℕ ℚ ⧸ sqIdeal) :=
      Ideal.span (Set.range fun n : ℕ ↦ Ideal.Quotient.mk sqIdeal (MvPolynomial.X n))
    QuasiCompact (Scheme.Opens.ι (ofIdealTop (maxNil.map
      (Scheme.ΓSpecIso (.of (MvPolynomial ℕ ℚ ⧸ sqIdeal))).inv.hom)).support.compl) := by
  intro sqIdeal maxNil
  rw [support_compl_eq_bot_mvPolynomial_quotient_sq]
  refine ⟨fun U _ _ ↦ ?_⟩
  have hempty : IsEmpty (⊥ : (Spec (.of (MvPolynomial ℕ ℚ ⧸ sqIdeal))).Opens) :=
    Subtype.isEmpty_false
  convert isCompact_empty
  exact Set.eq_empty_of_isEmpty _

/-- On `Spec (ℚ[X_n | n ∈ ℕ] / (X_n^2 | n ∈ ℕ))`, the ideal sheaf generated by the residue classes
of all `X_n` is not of finite type, despite having quasi-compact (empty) open complement. -/
theorem not_isFiniteType_sheaf_mvPolynomial_quotient_sq :
    let sqIdeal : Ideal (MvPolynomial ℕ ℚ) :=
      Ideal.span (Set.range fun n : ℕ ↦ (MvPolynomial.X n : MvPolynomial ℕ ℚ) ^ 2)
    let maxNil : Ideal (MvPolynomial ℕ ℚ ⧸ sqIdeal) :=
      Ideal.span (Set.range fun n : ℕ ↦ Ideal.Quotient.mk sqIdeal (MvPolynomial.X n))
    ¬ (ofIdealTop (maxNil.map
      (Scheme.ΓSpecIso (.of (MvPolynomial ℕ ℚ ⧸ sqIdeal))).inv.hom)).sheaf.IsFiniteType := by
  intro sqIdeal maxNil
  rw [isFiniteType_sheaf_ofIdealTop_iff, fg_map_ΓSpecIso_inv_iff]
  rintro ⟨s, hs⟩
  have hconst_sq : sqIdeal ≤ RingHom.ker MvPolynomial.constantCoeff := by
    rw [Ideal.span_le]
    rintro _ ⟨n, rfl⟩
    simp [RingHom.mem_ker]
  let ev0 : (MvPolynomial ℕ ℚ ⧸ sqIdeal) →+* ℚ :=
    Ideal.Quotient.lift sqIdeal MvPolynomial.constantCoeff fun p hp ↦ hconst_sq hp
  have hev0_mk (p : MvPolynomial ℕ ℚ) :
      ev0 (Ideal.Quotient.mk sqIdeal p) = MvPolynomial.constantCoeff p := rfl
  have hev0_max : maxNil ≤ RingHom.ker ev0 := by
    rw [Ideal.span_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hev0_mk, MvPolynomial.constantCoeff_X]
  let N : ℕ := (s.biUnion fun a ↦ (Quotient.out a).vars).sup id + 1
  let φ : MvPolynomial ℕ ℚ →+* DualNumber ℚ :=
    MvPolynomial.eval₂Hom (algebraMap ℚ (DualNumber ℚ))
      fun m ↦ if m = N then DualNumber.eps else 0
  have hφ_sq : sqIdeal ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow]
    by_cases hm : m = N
    · simp [φ, hm]
    · simp [φ, hm]
  let ψ : (MvPolynomial ℕ ℚ ⧸ sqIdeal) →+* DualNumber ℚ :=
    Ideal.Quotient.lift sqIdeal φ fun p hp ↦ hφ_sq hp
  have hψ_mk (p : MvPolynomial ℕ ℚ) : ψ (Ideal.Quotient.mk sqIdeal p) = φ p := rfl
  have hs_ker : (s : Set (MvPolynomial ℕ ℚ ⧸ sqIdeal)) ⊆ RingHom.ker ψ := by
    intro a ha
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hout : Ideal.Quotient.mk sqIdeal (Quotient.out a) = a := Quotient.out_eq a
    have hc0 : MvPolynomial.constantCoeff (Quotient.out a) = 0 := by
      have ha0 : ev0 a = 0 := hev0_max (hs ▸ Ideal.subset_span ha)
      rwa [← hout, hev0_mk] at ha0
    have hvars : ∀ i ∈ (Quotient.out a).vars,
        (if i = N then (DualNumber.eps : DualNumber ℚ) else 0) = 0 := by
      intro i hi
      have hiN : i < N := Nat.lt_succ_of_le
        (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨a, ha, hi⟩))
      simp [ne_of_lt hiN]
    rw [← hout, hψ_mk]
    change MvPolynomial.eval₂Hom (algebraMap ℚ (DualNumber ℚ))
      (fun m ↦ if m = N then DualNumber.eps else 0) (Quotient.out a) = 0
    rw [MvPolynomial.eval₂Hom_eq_constantCoeff_of_vars _ hvars, hc0, map_zero]
  have hXN : Ideal.Quotient.mk sqIdeal (MvPolynomial.X N) ∈ RingHom.ker ψ :=
    (Ideal.span_le.mpr hs_ker) (hs.symm ▸ Ideal.subset_span ⟨N, rfl⟩)
  rw [RingHom.mem_ker, hψ_mk] at hXN
  have heps : (DualNumber.eps : DualNumber ℚ) = 0 := by
    simpa [φ] using hXN
  have hsnd := congrArg TrivSqZeroExt.snd heps
  simp at hsnd

private lemma mul_self_pi_zmod_two (b : ℕ → ZMod 2) : b * b = b := by
  have hx : ∀ x : ZMod 2, x * x = x := by decide
  ext k
  exact hx (b k)

/-- On `Spec (∏_{n ∈ ℕ} 𝔽_2)`, the ideal sheaf generated by the ideal
`⨆ n : ℕ, Ideal.span {Pi.single n 1}` of finitely supported sequences is idempotent
(`I ^ 2 = I`). -/
theorem pow_two_eq_self_pi_zmod_two_iSup_single :
    let J : Ideal (ℕ → ZMod 2) := ⨆ n : ℕ, Ideal.span {Pi.single n (1 : ZMod 2)}
    (ofIdealTop (J.map (Scheme.ΓSpecIso (.of (ℕ → ZMod 2))).inv.hom)) ^ 2 =
      ofIdealTop (J.map (Scheme.ΓSpecIso (.of (ℕ → ZMod 2))).inv.hom) := by
  intro J
  have hJ : J ^ 2 = J := by
    refine le_antisymm (Ideal.pow_le_self (by decide)) fun b hb ↦ ?_
    rw [pow_two, ← mul_self_pi_zmod_two b]
    exact Ideal.mul_mem_mul hb hb
  rw [← ofIdealTop_pow, ← Ideal.map_pow, hJ]

/-- On `Spec (∏_{n ∈ ℕ} 𝔽_2)`, the ideal sheaf generated by `⨆ n : ℕ, Ideal.span {Pi.single n 1}`
is not of finite type as an `𝒪`-module. -/
theorem not_isFiniteType_sheaf_pi_zmod_two_iSup_single :
    let J : Ideal (ℕ → ZMod 2) := ⨆ n : ℕ, Ideal.span {Pi.single n (1 : ZMod 2)}
    ¬ (ofIdealTop (J.map (Scheme.ΓSpecIso (.of (ℕ → ZMod 2))).inv.hom)).sheaf.IsFiniteType := by
  intro J
  rw [isFiniteType_sheaf_ofIdealTop_iff, fg_map_ΓSpecIso_inv_iff]
  rintro ⟨s, hs⟩
  let bddIdeal : Ideal (ℕ → ZMod 2) :=
    { carrier := {f : ℕ → ZMod 2 | ∃ M : ℕ, ∀ k, M ≤ k → f k = 0}
      zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
      add_mem' := fun {f g} ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ ↦
        ⟨max M₁ M₂, fun k hk ↦ by
          simp [h₁ k ((le_max_left M₁ M₂).trans hk), h₂ k ((le_max_right M₁ M₂).trans hk)]⟩
      smul_mem' := fun c {f} ⟨M, h⟩ ↦
        ⟨M, fun k hk ↦ by simp [h k hk]⟩ }
  have hJ_bdd : J ≤ bddIdeal := by
    refine iSup_le fun n ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨n + 1, fun k hk ↦ ?_⟩
    exact Pi.single_eq_of_ne (by omega) 1
  have hs_bdd : ∀ f : s, ∃ M : ℕ, ∀ k, M ≤ k → f.val k = 0 :=
    fun f ↦ hJ_bdd (hs ▸ Ideal.subset_span f.property)
  choose M hM using hs_bdd
  let N : ℕ := s.attach.sup M
  have hs_ker : (s : Set (ℕ → ZMod 2)) ⊆ RingHom.ker (Pi.evalRingHom (fun _ : ℕ ↦ ZMod 2) N) := by
    intro f hf
    rw [SetLike.mem_coe, RingHom.mem_ker, Pi.evalRingHom_apply]
    exact hM ⟨f, hf⟩ N (Finset.le_sup (Finset.mem_attach s ⟨f, hf⟩))
  have hN_mem : Pi.single N (1 : ZMod 2) ∈ J :=
    le_iSup (fun n : ℕ ↦ Ideal.span {Pi.single n (1 : ZMod 2)}) N
      (Ideal.mem_span_singleton_self _)
  have hN_ker : Pi.single N (1 : ZMod 2) ∈ RingHom.ker (Pi.evalRingHom (fun _ : ℕ ↦ ZMod 2) N) :=
    (Ideal.span_le.mpr hs_ker) (hs.symm ▸ hN_mem)
  rw [RingHom.mem_ker, Pi.evalRingHom_apply, Pi.single_eq_same] at hN_ker
  exact one_ne_zero hN_ker

/-- On `Spec (∏_{n ∈ ℕ} 𝔽_2)`, the closed subscheme cut out by the idempotent ideal sheaf of
`⨆ n : ℕ, Ideal.span {Pi.single n 1}` is not openly immersed in `Spec (∏_{n ∈ ℕ} 𝔽_2)`. -/
theorem not_isOpenImmersion_subschemeι_pi_zmod_two_iSup_single :
    let J : Ideal (ℕ → ZMod 2) := ⨆ n : ℕ, Ideal.span {Pi.single n (1 : ZMod 2)}
    ¬ IsOpenImmersion
      (ofIdealTop (J.map (Scheme.ΓSpecIso (.of (ℕ → ZMod 2))).inv.hom)).subschemeι := by
  intro J hopen
  exact not_isFiniteType_sheaf_pi_zmod_two_iSup_single
    ((isOpenImmersion_subschemeι_iff _).mp hopen).1

/-- Active nontrivial clopen witness: for each coordinate `n : ℕ`, the principal ideal
`Ideal.span {Pi.single n 1}` on `Spec (∏_{k ∈ ℕ} 𝔽_2)` generates a nontrivial, proper, finite-type,
idempotent ideal sheaf whose closed subscheme inclusion is an open immersion. -/
theorem isOpenImmersion_subschemeι_pi_zmod_two_span_single (n : ℕ) :
    let I : (Spec (.of (ℕ → ZMod 2))).IdealSheafData :=
      ofIdealTop ((Ideal.span {Pi.single n (1 : ZMod 2)}).map
        (Scheme.ΓSpecIso (.of (ℕ → ZMod 2))).inv.hom)
    IsOpenImmersion I.subschemeι ∧ I.sheaf.IsFiniteType ∧ I ^ 2 = I ∧ I ≠ ⊥ ∧ I ≠ ⊤ := by
  intro I
  let e : ℕ → ZMod 2 := Pi.single n 1
  have hfg0 : (Ideal.span {e}).FG := ⟨{e}, by simp⟩
  have hFT : I.sheaf.IsFiniteType := isFiniteType_sheaf_ofIdealTop_of_fg (hfg0.map _)
  have hpow : I ^ 2 = I := by
    have he : e * e = e := mul_self_pi_zmod_two e
    change (ofIdealTop ((Ideal.span {e}).map (Scheme.ΓSpecIso (.of (ℕ → ZMod 2))).inv.hom)) ^ 2 =
      ofIdealTop ((Ideal.span {e}).map (Scheme.ΓSpecIso (.of (ℕ → ZMod 2))).inv.hom)
    rw [← ofIdealTop_pow, ← Ideal.map_pow, pow_two, Ideal.span_singleton_mul_span_singleton, he]
  have hopen : IsOpenImmersion I.subschemeι :=
    (isOpenImmersion_subschemeι_iff I).mpr ⟨hFT, hpow⟩
  have hbot : I ≠ ⊥ := by
    rw [ne_eq, ofIdealTop_eq_bot_iff]
    intro h0
    have hmem : e ∈ Ideal.span {e} := Ideal.mem_span_singleton_self e
    have hmap := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (.of (ℕ → ZMod 2))).inv.hom hmem
    rw [h0, Ideal.mem_bot] at hmap
    have hinj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (ℕ → ZMod 2))).inv).1
    have hzero : e = 0 := (map_eq_zero_iff _ hinj).mp hmap
    have hn : e n = 0 := congrFun hzero n
    rw [show e n = (1 : ZMod 2) from Pi.single_eq_same (M := fun _ : ℕ ↦ ZMod 2) n 1] at hn
    exact (by decide : (1 : ZMod 2) ≠ 0) hn
  have htop : I ≠ ⊤ := by
    let φ : CommRingCat.of (ℕ → ZMod 2) ⟶ CommRingCat.of (ZMod 2) :=
      CommRingCat.ofHom (Pi.evalRingHom (fun _ : ℕ ↦ ZMod 2) (n + 1))
    have hle : I ≤ (Spec.map φ).ker := by
      rw [Ideal.ofIdealTop_le_ker_Spec_map_iff, Submodule.span_singleton_le_iff_mem,
        RingHom.mem_ker]
      exact Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ZMod 2) (Nat.succ_ne_self n) 1
    intro h1
    rw [h1, top_le_iff, Scheme.Hom.ker_eq_top_iff_isEmpty] at hle
    have hne : Nonempty (Spec (.of (ZMod 2))) := inferInstance
    exact not_isEmpty_of_nonempty _ hle
  exact ⟨hopen, hFT, hpow, hbot, htop⟩

end SharpnessWitnesses

end AlgebraicGeometry.Scheme.IdealSheafData
