/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RealAlgebraic.AffineRegularChart

import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Zariski-Open Subsets and Regular Maps for Real Projective Schemes

This module develops functoriality of real projective algebraic models under Zariski-open
subschemes, scheme morphisms into projective space, and open scheme isomorphisms, under standard
Lean axioms:

1. **Zariski-open subschemes** (`isZariskiOpenIn_realProjectiveOpenImage`): for any integral
   closed subscheme `i : Z ⟶ projectiveSpace ℝ M` over `Spec ℝ` and any Zariski-open `V : Z.Opens`,
   `realProjectiveOpenImage i V` is Zariski-open in `realProjectiveImage i`.
2. **Regular maps from scheme morphisms** (`realProjectiveMapOnOpen`, `realProjectiveMap`,
   `isRegularMap_realProjectiveMapOnOpen`, `isRegularMap_realProjectiveMap`): every `Spec ℝ`-scheme
   morphism from an open subscheme `V` of `Z` into `projectiveSpace ℝ N` induces a regular map
   `realProjectiveOpenImage i V → MvPolynomial.projMatrixModel N`.
3. **Open biregular isomorphisms** (`realProjectiveOpenEquivOfIsIsoRestrict`,
   `isRegularMap_realProjectiveOpenEquivOfIsIsoRestrict`,
   `isRegularMap_realProjectiveOpenEquivOfIsIsoRestrict_symm`,
   `areBiregularlyIsomorphic_realProjectiveOpenImage_of_isIso_restrict`): if `f : Z₁ ⟶ Z₂` over
   `Spec ℝ` restricts to an isomorphism over `U : Z₂.Opens`, then the real open images of
   `f ⁻¹ᵁ U` and `U` are biregularly isomorphic.

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology Set

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

private lemma analytificationMap_congr' {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {f g : X ⟶ Y} [Scheme.Hom.IsOver f (Spec (.of K))] [Scheme.Hom.IsOver g (Spec (.of K))]
    (h : f = g) (p : X.Analytification K) :
    f.analytificationMap p = g.analytificationMap p := by
  subst h; rfl

private lemma isOver_projQuotientGradingChartIsoSpec_inv' {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    (k : Fin (n + 1)) :
    (projQuotientGradingChartIsoSpec R I k).inv.IsOver (Spec (.of R)) :=
  ⟨by rw [Iso.inv_comp_eq, ← comp_over (projQuotientGradingChartIsoSpec R I k).hom (Spec (.of R))]⟩

private lemma isOver_specMap_algHom' {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom)).IsOver (Spec (.of K)) :=
  ⟨by
    rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))⟩

private lemma projectiveSpaceChartAnalytificationEquiv_apply {K : Type u} [CommRing K]
    (n : ℕ) (i : Fin (n + 1))
    (q : (projectiveSpaceBasicOpen K n i : Scheme.{u}).Analytification K) (j : Fin n) :
    projectiveSpaceChartAnalytificationEquiv K n i q j =
      Spec.analytificationEquivAlgHom ((projectiveSpaceChartIsoSpec K n i).hom.analytificationMap q)
        (MvPolynomial.X j) := by
  let I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := ⊥
  let w := projectiveSpaceChartAnalytificationEquiv K n i q
  let pSpec := (projectiveSpaceChartIsoSpec K n i).hom.analytificationMap q
  let ψ := Spec.analytificationEquivAlgHom pSpec
  have hq_hom : q.hom =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (projectiveSpaceChartIsoSpec K n i).inv := by
    have hq := Scheme.Iso.inv_analytificationMap_hom_analytificationMap
      (projectiveSpaceChartIsoSpec K n i) q
    calc q.hom
        = ((projectiveSpaceChartIsoSpec K n i).inv.analytificationMap pSpec).hom :=
          congrArg (·.hom) hq.symm
      _ = pSpec.hom ≫ (projectiveSpaceChartIsoSpec K n i).inv :=
          Scheme.Hom.analytificationMap_hom _ _
      _ = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (projectiveSpaceChartIsoSpec K n i).inv := by
          rw [← Spec.analytificationEquivAlgHom.symm_apply_apply pSpec,
            Spec.analytificationEquivAlgHom_symm_hom]
  have hhom : (projectiveSpaceChartEmbedding K n i w).hom =
      q.hom ≫ projectiveSpaceChartι K n i := by
    rw [← Scheme.Hom.analytificationMap_hom]
    exact congrArg (·.hom) (projectiveSpaceChartEmbedding_chartAnalytificationEquiv q)
  rw [projectiveSpaceChartEmbedding_hom, hq_hom] at hhom
  change Spec.map _ ≫ Proj.awayι I.quotientGrading _ _ _ =
    (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial K n i).toRingHom) ≫
        (Proj.basicOpenIsoSpec I.quotientGrading _
          (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv)) ≫
      (Proj.basicOpen I.quotientGrading _).ι at hhom
  rw [← Proj.basicOpenIsoSpec_inv_ι] at hhom
  simp only [← Category.assoc] at hhom
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hhom
  have hspec :
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.lift I.quotientGrading
          (quotientEvalRingHom K n (Fin.insertNth (α := fun _ ↦ K) i 1 w))
          (isUnit_quotientEvalRingHom_self K n i w))) =
      Spec.map (CommRingCat.ofHom
        (ψ.toRingHom.comp (chartAwayEquivMvPolynomial K n i).toRingHom)) :=
    (cancel_mono (Proj.basicOpenIsoSpec I.quotientGrading _
        (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv).mp
      ((cancel_mono (Proj.basicOpen I.quotientGrading _).ι).mp hhom)
  have hring := Spec.map_injective hspec
  have heval := ConcreteCategory.congr_hom hring
    (HomogeneousLocalization.Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) 1
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (i.succAbove j)))
      (by simpa using I.mk_X_mem_quotientGrading (i.succAbove j)))
  have hu : (isUnit_quotientEvalRingHom_self K n i w).unit = 1 :=
    Units.ext (by
      rw [IsUnit.unit_spec, quotientEvalRingHom_mk, MvPolynomial.aeval_X,
        Fin.insertNth_apply_same, Units.val_one])
  change HomogeneousLocalization.Away.lift _ _ _ _ = ψ (chartAwayEquivMvPolynomial K n i _) at heval
  rw [HomogeneousLocalization.Away.lift_mk, quotientEvalRingHom_mk, MvPolynomial.aeval_X,
    Fin.insertNth_apply_succAbove, hu, one_pow, inv_one, Units.val_one, mul_one,
    chartAwayEquivMvPolynomial_mk, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove] at heval
  exact heval


/-! ### 4. Zariski-open subsets, regular maps from scheme morphisms, and open isomorphisms -/

section ZariskiOpenAndRegularMaps

private lemma chart_inv_toScheme {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (k : Fin (M + 1))
    (q : (Proj.basicOpen P.quotientGrading
      (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k)) : Scheme.{0}).Analytification ℝ) :
    (projQuotientGradingChartIsoSpec ℝ P k).inv
      ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme = q.toScheme := by
  rw [Scheme.Analytification.toScheme_analytificationMap, ← Scheme.Hom.comp_apply,
    Iso.hom_inv_id]
  rfl

private lemma isZariskiOpenIn_realProjectiveOpenImage_projQuotientGrading {M : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (V : (Proj P.quotientGrading).Opens) :
    MvPolynomial.IsZariskiOpenIn (realProjectiveOpenImage (projQuotClosedImm P) V)
      (realProjectiveImage (projQuotClosedImm P)) := by
  rw [realProjectiveImage_projQuotClosedImm]
  let Vk : Fin (M + 1) → (Proj P.quotientGrading).Opens := fun k ↦
    Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))
  let Wk : Fin (M + 1) → Set ((Fin (M + 1) × Fin (M + 1)) → ℝ) := fun k ↦
    realProjectiveOpenImage (projQuotClosedImm P) (V ⊓ Vk k)
  have hcov :
      realProjectiveOpenImage (projQuotClosedImm P) V = ⋃ k : Fin (M + 1), Wk k := by
    ext A; constructor
    · intro h
      obtain ⟨p, hpV, rfl⟩ := mem_realProjectiveOpenImage_iff.mp h
      have htop : p.toScheme ∈ ⨆ k : Fin (M + 1), Vk k := by
        rw [P.iSup_basicOpen_eq_top]; trivial
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
      exact Set.mem_iUnion.mpr ⟨k, mem_realProjectiveOpenImage_iff.mpr ⟨p, ⟨hpV, hk⟩, rfl⟩⟩
    · intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      obtain ⟨p, ⟨hpV, _⟩, rfl⟩ := mem_realProjectiveOpenImage_iff.mp hk
      exact mem_realProjectiveOpenImage_iff.mpr ⟨p, hpV, rfl⟩
  rw [hcov]
  refine MvPolynomial.IsZariskiOpenIn.iUnion fun k ↦ ?_
  let J := P.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := ℝ) k))
  let Uk := {A ∈ MvPolynomial.projModelZeroLocus M P | A (k, k) ≠ 0}
  refine MvPolynomial.IsZariskiOpenIn.trans ?_ (isZariskiOpenIn_projModelChart P k)
  let O : (Spec (.of (MvPolynomial (Fin M) ℝ ⧸ J))).Opens :=
    (projQuotientGradingChartIsoSpec ℝ P k).inv ⁻¹ᵁ ((Vk k).ι ⁻¹ᵁ V)
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp O.isOpen.isClosed_compl
  let I' : Ideal (MvPolynomial (Fin M) ℝ) := I.comap (Ideal.Quotient.mk J)
  have hopen_aff : MvPolynomial.IsZariskiOpenIn
      (MvPolynomial.zeroLocus ℝ J \ MvPolynomial.zeroLocus ℝ I') (MvPolynomial.zeroLocus ℝ J) :=
    ⟨MvPolynomial.zeroLocus ℝ I', ⟨I', rfl⟩, rfl⟩
  have hTS : ∀ A ∈ Uk, MvPolynomial.projMatrixChartBackward M k A ∈ MvPolynomial.zeroLocus ℝ J :=
    fun A hA ↦ (MvPolynomial.mem_projModelZeroLocus_iff_projMatrixChartBackward_mem
      (MvPolynomial.mem_projModelZeroLocus_iff.mp hA.1).1 hA.2).mp hA.1
  let back : Uk → MvPolynomial.zeroLocus ℝ J :=
    fun A ↦ ⟨MvPolynomial.projMatrixChartBackward M k A.val, hTS A.val A.property⟩
  have hpre := (isRegularMap_projMatrixChartBackward_subset k (T := Uk) (fun _ hA ↦ hA.2)
    hTS).preimage_isZariskiOpenIn hopen_aff
  have heq : Subtype.val '' (back ⁻¹'
      (Subtype.val ⁻¹' (MvPolynomial.zeroLocus ℝ J \ MvPolynomial.zeroLocus ℝ I'))) = Wk k := by
    ext A; constructor
    · rintro ⟨⟨A, hAUk⟩, hAback, rfl⟩
      obtain ⟨q, hq⟩ := exists_chart_point_of_mem_zeroLocus P k (hTS A hAUk)
      let p := (Vk k).ι.analytificationMap q
      have hp_pt :
          realProjectivePoint M ((projQuotClosedImm P).analytificationMap p) = A := by
        rw [hq, MvPolynomial.projMatrixChartForward_projMatrixChartBackward
          (MvPolynomial.mem_projModelZeroLocus_iff.mp hAUk.1).1 hAUk.2]
      have hpVk : p.toScheme ∈ Vk k := by
        have hm : p ∈ Set.range ((Vk k).ι.analytificationMap (K := ℝ)) := ⟨q, rfl⟩
        rwa [(Vk k).ι.range_analytificationMap_of_isOpenImmersion, (Vk k).opensRange_ι] at hm
      obtain ⟨_, _, _, hpt_q⟩ := chart_analytification_eval P k q
      obtain ⟨hJw, hqSpec_eq⟩ := chart_qSpec_toScheme_eq_quotientSpecPoint P k q
      have hw_eq : (fun j ↦ Spec.analytificationEquivAlgHom
            ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q)
            (Ideal.Quotient.mk J (MvPolynomial.X j))) =
          MvPolynomial.projMatrixChartBackward M k A := by
        rw [← hp_pt, hpt_q, MvPolynomial.projMatrixChartBackward_projMatrixChartForward]
      have hqO : ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme ∈
          O := by
        by_contra hnotO
        have hzero : ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme ∈
            PrimeSpectrum.zeroLocus (I : Set _) := by
          rw [← hI]; exact hnotO
        have hle : I ≤
            ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme.asIdeal :=
          fun a ha ↦ (PrimeSpectrum.mem_zeroLocus _ (I : Set _)).mp hzero ha
        rw [hqSpec_eq, quotientSpecPoint_asIdeal] at hle
        apply hAback.2
        rw [MvPolynomial.mem_zeroLocus_iff]; intro g hg
        obtain ⟨g', hg', hgg'⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hle hg)
        have hg_van : g ∈ MvPolynomial.pointVanishingIdeal
            (fun j ↦ Spec.analytificationEquivAlgHom
              ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q)
              (Ideal.Quotient.mk J (MvPolynomial.X j))) := by
          rw [← sub_add_cancel g g']
          exact Ideal.add_mem _ (hJw (Ideal.Quotient.eq.mp hgg'.symm)) hg'
        rw [hw_eq] at hg_van
        rw [MvPolynomial.aeval_eq_eval]
        exact MvPolynomial.mem_pointVanishingIdeal_iff.mp hg_van
      have hpV : p.toScheme ∈ V := by
        have hqO' : (Vk k).ι ((projQuotientGradingChartIsoSpec ℝ P k).inv
            ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme) ∈ V := hqO
        rw [chart_inv_toScheme] at hqO'
        simpa [p, Scheme.Analytification.toScheme_analytificationMap] using hqO'
      exact mem_realProjectiveOpenImage_iff.mpr ⟨p, ⟨hpV, hpVk⟩, hp_pt⟩
    · intro hWk
      obtain ⟨p, ⟨hpV, hpVk⟩, rfl⟩ := mem_realProjectiveOpenImage_iff.mp hWk
      have hmem : p ∈ Set.range ((Vk k).ι.analytificationMap (K := ℝ)) := by
        rw [(Vk k).ι.range_analytificationMap_of_isOpenImmersion, (Vk k).opensRange_ι]; exact hpVk
      obtain ⟨q, rfl⟩ := hmem
      obtain ⟨_, _, _, hpt_q⟩ := chart_analytification_eval P k q
      obtain ⟨hJw, hqSpec_eq⟩ := chart_qSpec_toScheme_eq_quotientSpecPoint P k q
      have hAUk : realProjectivePoint M
          ((projQuotClosedImm P).analytificationMap
            ((Vk k).ι.analytificationMap q)) ∈ Uk := by
        dsimp only [Uk]
        rw [← realProjectiveOpenImage_projQuotClosedImm_basicOpen P k]
        exact mem_realProjectiveOpenImage_iff.mpr ⟨(Vk k).ι.analytificationMap q, hpVk, rfl⟩
      refine ⟨⟨_, hAUk⟩, ⟨hTS _ hAUk, fun hmemI' ↦ ?_⟩, rfl⟩
      have hw_eq : MvPolynomial.projMatrixChartBackward M k
          (realProjectivePoint M
            ((projQuotClosedImm P).analytificationMap
              ((Vk k).ι.analytificationMap q))) =
          (fun j ↦ Spec.analytificationEquivAlgHom
            ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q)
            (Ideal.Quotient.mk J (MvPolynomial.X j))) := by
        rw [hpt_q, MvPolynomial.projMatrixChartBackward_projMatrixChartForward]
      have hqO : ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme ∈
          O := by
        change (Vk k).ι ((projQuotientGradingChartIsoSpec ℝ P k).inv
          ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme) ∈ V
        rw [chart_inv_toScheme]
        simpa [Scheme.Analytification.toScheme_analytificationMap] using hpV
      have hnot_zero : ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme ∉
          PrimeSpectrum.zeroLocus (I : Set _) := by rw [← hI]; exact not_not.mpr hqO
      apply hnot_zero
      refine (PrimeSpectrum.mem_zeroLocus
        ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme
        (I : Set _)).mpr fun y hyI ↦ ?_
      change y ∈ ((projQuotientGradingChartIsoSpec ℝ P k).hom.analytificationMap q).toScheme.asIdeal
      rw [hqSpec_eq, quotientSpecPoint_asIdeal]
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hgev := MvPolynomial.mem_zeroLocus_iff.mp hmemI' g hyI
      dsimp only [back] at hgev
      rw [MvPolynomial.aeval_eq_eval, hw_eq] at hgev
      exact Ideal.mem_map_of_mem _ (MvPolynomial.mem_pointVanishingIdeal_iff.mpr hgev)
  rwa [heq] at hpre

/-- For any integral closed subscheme `i : Z ⟶ projectiveSpace ℝ M` over `Spec ℝ` and any Zariski
open `V : Z.Opens`, `realProjectiveOpenImage i V` is Zariski-open in `realProjectiveImage i`. -/
theorem isZariskiOpenIn_realProjectiveOpenImage {M : ℕ} {Z : Scheme.{0}} [IsIntegral Z]
    [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i]
    [i.IsOver (Spec (.of ℝ))] (V : Z.Opens) :
    MvPolynomial.IsZariskiOpenIn (realProjectiveOpenImage i V) (realProjectiveImage i) := by
  obtain ⟨P, _, e, hcomm, hover⟩ := exists_iso_projQuotClosedImm_over_of_isIntegral i
  have : e.hom.IsOver (Spec (.of ℝ)) := ⟨hover⟩
  rw [realProjectiveOpenImage_of_iso e hcomm V, realProjectiveImage_of_iso e hcomm]
  exact isZariskiOpenIn_realProjectiveOpenImage_projQuotientGrading P (e.inv ⁻¹ᵁ V)

/-- Map on `realProjectiveOpenImage i V` into `MvPolynomial.projMatrixModel N` induced by a
`Spec ℝ`-morphism `g : (V : Scheme.{0}) ⟶ projectiveSpace ℝ N`. -/
noncomputable def realProjectiveMapOnOpen {M N : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [Scheme.Hom.IsOver i (Spec (.of ℝ))]
    (V : Z.Opens) (g : (V : Scheme.{0}) ⟶ projectiveSpace ℝ N)
    [Scheme.Hom.IsOver g (Spec (.of ℝ))] (x : realProjectiveOpenImage i V) :
    MvPolynomial.projMatrixModel N := by
  classical
  have hp : ∃ p : Z.Analytification ℝ,
      p.toScheme ∈ V ∧ realProjectivePoint M (i.analytificationMap p) = x.val :=
    mem_realProjectiveOpenImage_iff.mp x.property
  have hlift : hp.choose ∈ Set.range (V.ι.analytificationMap (K := ℝ)) := by
    rw [V.ι.range_analytificationMap_of_isOpenImmersion, V.opensRange_ι]
    exact hp.choose_spec.1
  exact MvPolynomial.projMatrixHomeomorphProjectiveSpace N (g.analytificationMap hlift.choose)

/-- Evaluation of `realProjectiveMapOnOpen i V g` at the image of a point
`pV : (V : Scheme.{0}).Analytification ℝ`. -/
@[simp]
theorem realProjectiveMapOnOpen_apply {M N : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i] [Scheme.Hom.IsOver i (Spec (.of ℝ))]
    (V : Z.Opens) (g : (V : Scheme.{0}) ⟶ projectiveSpace ℝ N)
    [Scheme.Hom.IsOver g (Spec (.of ℝ))] (pV : (V : Scheme.{0}).Analytification ℝ)
    (hx : realProjectivePoint M (i.analytificationMap (V.ι.analytificationMap pV)) ∈
      realProjectiveOpenImage i V) :
    realProjectiveMapOnOpen i V g
        ⟨realProjectivePoint M (i.analytificationMap (V.ι.analytificationMap pV)), hx⟩ =
      MvPolynomial.projMatrixHomeomorphProjectiveSpace N (g.analytificationMap pV) := by
  classical
  have hp : ∃ p : Z.Analytification ℝ, p.toScheme ∈ V ∧
      realProjectivePoint M (i.analytificationMap p) =
        realProjectivePoint M (i.analytificationMap (V.ι.analytificationMap pV)) :=
    mem_realProjectiveOpenImage_iff.mp hx
  have hp_eq : hp.choose = V.ι.analytificationMap pV :=
    i.analytificationMap_injective (realProjectivePoint_injective M hp.choose_spec.2)
  have hlift : hp.choose ∈ Set.range (V.ι.analytificationMap (K := ℝ)) := by
    rw [V.ι.range_analytificationMap_of_isOpenImmersion, V.opensRange_ι]; exact hp.choose_spec.1
  have hlift_eq : hlift.choose = pV :=
    V.ι.analytificationMap_injective (hlift.choose_spec.trans hp_eq)
  change MvPolynomial.projMatrixHomeomorphProjectiveSpace N (g.analytificationMap hlift.choose) = _
  rw [hlift_eq]

private lemma isRegularMap_realProjectiveMapOnOpen_projQuotientGrading {M N : ℕ}
    (P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℝ))
    (V : (Proj P.quotientGrading).Opens)
    (g : (V : Scheme.{0}) ⟶ projectiveSpace ℝ N) [g.IsOver (Spec (.of ℝ))] :
    MvPolynomial.IsRegularMap (realProjectiveMapOnOpen (projQuotClosedImm P) V g) := by
  let i := projQuotClosedImm P
  let F := realProjectiveMapOnOpen i V g
  have hlocal : ∀ x₀ : realProjectiveOpenImage i V,
      ∃ (W : Set ((Fin (M + 1) × Fin (M + 1)) → ℝ)) (hW : MvPolynomial.IsZariskiOpenIn W
        (realProjectiveOpenImage i V)),
        x₀.val ∈ W ∧ MvPolynomial.IsRegularMap (F ∘ Set.inclusion hW.subset) := by
    intro x₀
    obtain ⟨p₀, hp₀V, hx₀_eq⟩ := mem_realProjectiveOpenImage_iff.mp x₀.property
    have hp₀_range : p₀ ∈ Set.range (V.ι.analytificationMap (K := ℝ)) := by
      rw [V.ι.range_analytificationMap_of_isOpenImmersion, V.opensRange_ι]; exact hp₀V
    obtain ⟨pV₀, rfl⟩ := hp₀_range
    obtain ⟨k, hk⟩ := MvPolynomial.exists_diag_ne_zero_of_mem_projMatrixModel
      (realProjectiveImage_subset_projMatrixModel i
        (realProjectiveOpenImage_subset i V x₀.property))
    let Vk := Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X k))
    have hp₀Vk : (V.ι.analytificationMap pV₀).toScheme ∈ Vk := by
      have hx₀Uk : x₀.val ∈ realProjectiveOpenImage i Vk := by
        rw [realProjectiveOpenImage_projQuotClosedImm_basicOpen]
        exact ⟨by rw [← realProjectiveImage_projQuotClosedImm P]
                  exact realProjectiveOpenImage_subset i V x₀.property, hk⟩
      obtain ⟨p', hp'Vk, hp'_eq⟩ := mem_realProjectiveOpenImage_iff.mp hx₀Uk
      rwa [← i.analytificationMap_injective
        (realProjectivePoint_injective M (hp'_eq.trans hx₀_eq.symm))]
    have hcovN : (g.analytificationMap pV₀).toScheme ∈
        ⨆ l : Fin (N + 1), projectiveSpaceBasicOpen ℝ N l := by
      rw [iSup_projectiveSpaceBasicOpen]; trivial
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hcovN
    let Ul := projectiveSpaceBasicOpen ℝ N l
    let J := P.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := ℝ) k))
    let A := MvPolynomial (Fin M) ℝ ⧸ J
    let ek := projQuotientGradingChartIsoSpec ℝ P k
    have hek_inv : ek.inv.IsOver (Spec (.of ℝ)) := isOver_projQuotientGradingChartIsoSpec_inv' P k
    let OV : (Spec (.of A)).Opens := ek.inv ⁻¹ᵁ (Vk.ι ⁻¹ᵁ V)
    let φV : (OV : Scheme.{0}) ⟶ (V : Scheme.{0}) := (ek.inv ≫ Vk.ι).resLE V OV le_rfl
    have hφV_ι : φV ≫ V.ι = OV.ι ≫ ek.inv ≫ Vk.ι := Scheme.Hom.resLE_comp_ι (ek.inv ≫ Vk.ι) le_rfl
    have hφV_over : φV.IsOver (Spec (.of ℝ)) := ⟨by
      change φV ≫ V.ι ≫ (Proj P.quotientGrading ↘ Spec (.of ℝ)) =
        OV.ι ≫ (Spec (.of A) ↘ Spec (.of ℝ))
      rw [← Category.assoc, hφV_ι, Category.assoc, Category.assoc, comp_over, comp_over]⟩
    let Ol : (Spec (.of A)).Opens := OV.ι ''ᵁ ((φV ≫ g) ⁻¹ᵁ Ul)
    obtain ⟨q₀, hq₀_eq⟩ :
        V.ι.analytificationMap pV₀ ∈ Set.range (Vk.ι.analytificationMap (K := ℝ)) := by
      rw [Vk.ι.range_analytificationMap_of_isOpenImmersion, Vk.opensRange_ι]; exact hp₀Vk
    let qSpec₀ := ek.hom.analytificationMap q₀
    have hqSpec₀_OV : qSpec₀.toScheme ∈ OV := by
      change Vk.ι (ek.inv qSpec₀.toScheme) ∈ V
      rw [chart_inv_toScheme, ← Scheme.Analytification.toScheme_analytificationMap Vk.ι q₀, hq₀_eq]
      exact hp₀V
    have hqSpec₀_Ol : qSpec₀.toScheme ∈ Ol := by
      refine ⟨⟨qSpec₀.toScheme, hqSpec₀_OV⟩, ?_, rfl⟩
      have hpt_eq : φV ⟨qSpec₀.toScheme, hqSpec₀_OV⟩ = pV₀.toScheme :=
        V.ι.isOpenEmbedding.injective (by
          change (φV ≫ V.ι) ⟨qSpec₀.toScheme, hqSpec₀_OV⟩ = _
          rw [hφV_ι]
          change Vk.ι (ek.inv qSpec₀.toScheme) = _
          rw [chart_inv_toScheme, ← Scheme.Analytification.toScheme_analytificationMap Vk.ι q₀,
            hq₀_eq, Scheme.Analytification.toScheme_analytificationMap])
      change g (φV ⟨qSpec₀.toScheme, hqSpec₀_OV⟩) ∈ Ul
      rwa [hpt_eq, ← Scheme.Analytification.toScheme_analytificationMap g pV₀]
    obtain ⟨_, ⟨fbar, rfl⟩, hfbar_mem, hfbar_sub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqSpec₀_Ol Ol.isOpen
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective fbar
    let Dh : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen (Ideal.Quotient.mk J h)
    have hDh_OV : Dh ≤ OV := fun y hy ↦ let ⟨z, _, hz⟩ := hfbar_sub hy; hz ▸ z.property
    let ιh : (Dh : Scheme.{0}) ⟶ (OV : Scheme.{0}) := (Spec (.of A)).homOfLE hDh_OV
    have hιh_ι : ιh ≫ OV.ι = Dh.ι := Scheme.homOfLE_ι _ hDh_OV
    have hιh_over : ιh.IsOver (Spec (.of ℝ)) := ⟨by
      change ιh ≫ OV.ι ≫ (Spec (.of A) ↘ Spec (.of ℝ)) = Dh.ι ≫ (Spec (.of A) ↘ Spec (.of ℝ))
      rw [← Category.assoc, hιh_ι]⟩
    have hDh_range : Set.range (ιh ≫ φV ≫ g) ⊆ Set.range Ul.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Ul.range_ι]
      obtain ⟨y, hyUl, hyz⟩ := hfbar_sub z.property
      have hy_eq : ιh z = y := OV.ι.isOpenEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, hιh_ι]; exact hyz.symm)
      change (φV ≫ g) (ιh z) ∈ Ul; rwa [hy_eq]
    let map_Ul : (Dh : Scheme.{0}) ⟶ (Ul : Scheme.{0}) :=
      IsOpenImmersion.lift Ul.ι (ιh ≫ φV ≫ g) hDh_range
    have hmap_Ul_ι : map_Ul ≫ Ul.ι = ιh ≫ φV ≫ g := IsOpenImmersion.lift_fac _ _ _
    have hmap_Ul_over : map_Ul.IsOver (Spec (.of ℝ)) := ⟨by
      change map_Ul ≫ Ul.ι ≫ (projectiveSpace ℝ N ↘ Spec (.of ℝ)) =
        Dh.ι ≫ (Spec (.of A) ↘ Spec (.of ℝ))
      rw [← Category.assoc, hmap_Ul_ι, Category.assoc, Category.assoc, comp_over, comp_over,
        comp_over]
      rfl⟩
    let B := Localization.Away (Ideal.Quotient.mk J h)
    let eh : (Dh : Scheme.{0}) ≅ Spec (.of B) :=
      basicOpenIsoSpecAway (R := CommRingCat.of A) (Ideal.Quotient.mk J h)
    have hloc_over : (Spec.map (CommRingCat.ofHom (algebraMap A B))).IsOver (Spec (.of ℝ)) :=
      isOver_specMap_algHom' (IsScalarTower.toAlgHom ℝ A B)
    have heh_hom_over : eh.hom.IsOver (Spec (.of ℝ)) := ⟨by
      have hfac :=
        basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) (Ideal.Quotient.mk J h)
      rw [← comp_over (Spec.map (CommRingCat.ofHom (algebraMap A B))) (Spec (.of ℝ)),
        ← Category.assoc, hfac]
      rfl⟩
    have heh_inv_over : eh.inv.IsOver (Spec (.of ℝ)) :=
      ⟨by rw [Iso.inv_comp_eq, ← comp_over eh.hom (Spec (.of ℝ))]⟩
    let φ_scheme : Spec (.of B) ⟶ Spec (.of (MvPolynomial (Fin N) ℝ)) :=
      eh.inv ≫ map_Ul ≫ (projectiveSpaceChartIsoSpec ℝ N l).hom
    let φ_ring : CommRingCat.of (MvPolynomial (Fin N) ℝ) ⟶ CommRingCat.of B :=
      Spec.preimage φ_scheme
    have hcomm_ring : CommRingCat.ofHom (algebraMap ℝ (MvPolynomial (Fin N) ℝ)) ≫ φ_ring =
        CommRingCat.ofHom (algebraMap ℝ B) := Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage, ← specOverSpec_over, ← specOverSpec_over]
      exact comp_over φ_scheme (Spec (.of ℝ)))
    let φ_alg : MvPolynomial (Fin N) ℝ →ₐ[ℝ] B :=
      { φ_ring.hom with
        commutes' := fun r ↦ congrArg (fun f : CommRingCat.of ℝ ⟶ CommRingCat.of B ↦ f r)
          hcomm_ring }
    have hφ_map : Spec.map (CommRingCat.ofHom φ_alg.toRingHom) = φ_scheme :=
      Spec.map_preimage φ_scheme
    have hφ_over : (Spec.map (CommRingCat.ofHom φ_alg.toRingHom)).IsOver (Spec (.of ℝ)) :=
      isOver_specMap_algHom' φ_alg
    have hclear : ∀ j : Fin N, ∃ (num : MvPolynomial (Fin M) ℝ) (e : ℕ),
        φ_alg (MvPolynomial.X j) * algebraMap A B (Ideal.Quotient.mk J h ^ e) =
          algebraMap A B (Ideal.Quotient.mk J num) := fun j ↦ by
      obtain ⟨⟨a, ⟨_, ⟨e, rfl⟩⟩⟩, ha⟩ :=
        IsLocalization.surj (Submonoid.powers (Ideal.Quotient.mk J h)) (φ_alg (MvPolynomial.X j))
      obtain ⟨num, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨num, e, ha⟩
    choose num exp hclear_eq using hclear
    let UkV := {A' ∈ realProjectiveOpenImage i V | A' (k, k) ≠ 0}
    let W := {A' ∈ realProjectiveOpenImage i V |
      A' (k, k) ≠ 0 ∧ MvPolynomial.eval (MvPolynomial.projMatrixChartBackward M k A') h ≠ 0}
    have hUkV_open : MvPolynomial.IsZariskiOpenIn UkV (realProjectiveOpenImage i V) := by
      have hsub : realProjectiveOpenImage i V ⊆ MvPolynomial.projModelZeroLocus M P := by
        rw [← realProjectiveImage_projQuotClosedImm P]
        exact realProjectiveOpenImage_subset i V
      have h := (isZariskiOpenIn_projModelChart P k).mono_inter hsub
      have heq : realProjectiveOpenImage i V ∩
          {A' ∈ MvPolynomial.projModelZeroLocus M P | A' (k, k) ≠ 0} = UkV := by
        ext A'; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hsub h1, h2⟩⟩
      rwa [heq] at h
    have hW_open_UkV : MvPolynomial.IsZariskiOpenIn W UkV := by
      let back : UkV → (Set.univ : Set (Fin M → ℝ)) :=
        fun A' ↦ ⟨MvPolynomial.projMatrixChartBackward M k A'.val, trivial⟩
      have hWh : MvPolynomial.IsZariskiOpenIn
          (Set.univ \ MvPolynomial.zeroLocus ℝ (Ideal.span {h})) Set.univ :=
        ⟨MvPolynomial.zeroLocus ℝ (Ideal.span {h}), ⟨Ideal.span {h}, rfl⟩, rfl⟩
      have hpre := (isRegularMap_projMatrixChartBackward_subset k (T := UkV)
        (fun _ hA ↦ hA.2) (fun _ _ ↦ trivial)).preimage_isZariskiOpenIn hWh
      have heq : Subtype.val '' (back ⁻¹'
          (Subtype.val ⁻¹' (Set.univ \ MvPolynomial.zeroLocus ℝ (Ideal.span {h})))) = W := by
        ext A'; constructor
        · rintro ⟨⟨A', hAU⟩, hnot, rfl⟩
          refine ⟨hAU.1, hAU.2, fun h0 ↦ hnot.2 ?_⟩
          rw [MvPolynomial.mem_zeroLocus_iff]
          intro f hf
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
          simp [back, MvPolynomial.aeval_eq_eval, h0]
        · rintro ⟨hAV, hAk, hne⟩
          refine ⟨⟨A', hAV, hAk⟩, ⟨trivial, fun hmem ↦ hne ?_⟩, rfl⟩
          simpa [MvPolynomial.aeval_eq_eval] using
            MvPolynomial.mem_zeroLocus_iff.mp hmem h (Ideal.subset_span rfl)
      rwa [heq] at hpre
    have hW_open : MvPolynomial.IsZariskiOpenIn W (realProjectiveOpenImage i V) :=
      hW_open_UkV.trans hUkV_open
    have hx₀_W : x₀.val ∈ W := by
      refine ⟨x₀.property, hk, ?_⟩
      obtain ⟨heval₀, _, _, hpt₀⟩ := chart_analytification_eval P k q₀
      have hw₀_eq : MvPolynomial.projMatrixChartBackward M k x₀.val =
          fun j ↦ Spec.analytificationEquivAlgHom qSpec₀
            (Ideal.Quotient.mk J (MvPolynomial.X j)) := by
        rw [← hx₀_eq, ← hq₀_eq, hpt₀, MvPolynomial.projMatrixChartBackward_projMatrixChartForward]
      rw [hw₀_eq, ← heval₀ h]
      intro h0
      have hmem_ker : Ideal.Quotient.mk J h ∈ qSpec₀.toScheme.asIdeal := by
        rw [toScheme_specAnalytification_asIdeal]; exact h0
      exact hfbar_mem hmem_ker
    let Wh : Set (Fin M → ℝ) := {w | MvPolynomial.eval w h ≠ 0}
    let backW : W → Wh := fun A' ↦
      ⟨MvPolynomial.projMatrixChartBackward M k A'.val, A'.property.2.2⟩
    let rat : Wh → (Set.univ : Set (Fin N → ℝ)) := fun w ↦
      ⟨fun j ↦ MvPolynomial.eval w.val (num j) / (MvPolynomial.eval w.val h) ^ (exp j), trivial⟩
    let fwdN : ↑(Set.univ : Set (Fin N → ℝ)) → MvPolynomial.projMatrixModel N := fun y ↦
      ⟨MvPolynomial.projMatrixChartForward N l y.val,
        (MvPolynomial.projMatrixChartForward_mem N l y.val).1⟩
    have hreg_comp : MvPolynomial.IsRegularMap (fwdN ∘ rat ∘ backW) := by
      have h1 : MvPolynomial.IsRegularMap backW :=
        isRegularMap_projMatrixChartBackward_subset k (T := W) (fun _ hA ↦ hA.2.1)
          (fun _ hA ↦ hA.2.2)
      have h2 : MvPolynomial.IsRegularMap rat := fun j ↦
        (MvPolynomial.IsRegularFunction.div_mvPolynomial (P := num j) (Q := h ^ exp j)
          fun w ↦ by simpa using pow_ne_zero (exp j) w.property).congr fun w ↦ by simp [rat]
      have h3 : MvPolynomial.IsRegularMap fwdN :=
        isRegularMap_projMatrixChartForward_subset l
          (fun y _ ↦ (MvPolynomial.projMatrixChartForward_mem N l y).1)
      exact h3.comp (h2.comp h1)
    refine ⟨W, hW_open, hx₀_W, ?_⟩
    have hFeq : F ∘ Set.inclusion hW_open.subset = fwdN ∘ rat ∘ backW := by
      funext x
      obtain ⟨p, hpV, hpx⟩ := mem_realProjectiveOpenImage_iff.mp x.property.1
      obtain ⟨pV, rfl⟩ : p ∈ Set.range (V.ι.analytificationMap (K := ℝ)) := by
        rw [V.ι.range_analytificationMap_of_isOpenImmersion, V.opensRange_ι]; exact hpV
      have hpVk : (V.ι.analytificationMap pV).toScheme ∈ Vk := by
        have hxUk : x.val ∈ realProjectiveOpenImage i Vk := by
          rw [realProjectiveOpenImage_projQuotClosedImm_basicOpen]
          exact ⟨by rw [← realProjectiveImage_projQuotClosedImm P]
                    exact realProjectiveOpenImage_subset i V x.property.1, x.property.2.1⟩
        obtain ⟨p', hp'Vk, hp'_eq⟩ := mem_realProjectiveOpenImage_iff.mp hxUk
        rwa [← i.analytificationMap_injective
          (realProjectivePoint_injective M (hp'_eq.trans hpx.symm))]
      obtain ⟨q, hq_eq⟩ :
          V.ι.analytificationMap pV ∈ Set.range (Vk.ι.analytificationMap (K := ℝ)) := by
        rw [Vk.ι.range_analytificationMap_of_isOpenImmersion, Vk.opensRange_ι]; exact hpVk
      let qSpec := ek.hom.analytificationMap q
      obtain ⟨heval, _, _, hpt⟩ := chart_analytification_eval P k q
      have hw_eq : (backW x).val = fun j ↦
          Spec.analytificationEquivAlgHom qSpec (Ideal.Quotient.mk J (MvPolynomial.X j)) := by
        change MvPolynomial.projMatrixChartBackward M k x.val = _
        rw [← hpx, ← hq_eq, hpt, MvPolynomial.projMatrixChartBackward_projMatrixChartForward]
      have hqSpec_Dh : qSpec.toScheme ∈ Dh := by
        change Ideal.Quotient.mk J h ∉ qSpec.toScheme.asIdeal
        rw [toScheme_specAnalytification_asIdeal, RingHom.mem_ker]
        change Spec.analytificationEquivAlgHom qSpec (Ideal.Quotient.mk J h) ≠ 0
        rw [heval h, ← hw_eq]; exact x.property.2.2
      have hDh_ι_over : Dh.ι.IsOver (Spec (.of ℝ)) := ⟨rfl⟩
      obtain ⟨qDh, hqDh_eq⟩ : qSpec ∈ Set.range (Dh.ι.analytificationMap (K := ℝ)) := by
        rw [Dh.ι.range_analytificationMap_of_isOpenImmersion, Dh.opensRange_ι]; exact hqSpec_Dh
      let qAway := eh.hom.analytificationMap qDh
      have hfac_eh : eh.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = Dh.ι :=
        basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of A) (Ideal.Quotient.mk J h)
      have hspec_loc :
          (Spec.map (CommRingCat.ofHom (algebraMap A B))).analytificationMap qAway = qSpec := by
        rw [← Scheme.Hom.analytificationMap_comp, analytificationMap_congr' hfac_eh, hqDh_eq]
      have haway_alg : ∀ a : A, Spec.analytificationEquivAlgHom qAway (algebraMap A B a) =
          Spec.analytificationEquivAlgHom qSpec a := fun a ↦ by
        have hcomp := analytificationEquivAlgHom_specMap (IsScalarTower.toAlgHom ℝ A B) qAway
        have hspec_loc' :
            (Spec.map (CommRingCat.ofHom
              (IsScalarTower.toAlgHom ℝ A B).toRingHom)).analytificationMap qAway = qSpec :=
          hspec_loc
        rw [hspec_loc'] at hcomp
        exact (congrArg (fun f : A →ₐ[ℝ] ℝ ↦ f a) hcomp).symm
      have hcoord : projectiveSpaceChartAnalytificationEquiv ℝ N l
          (map_Ul.analytificationMap qDh) = (rat (backW x)).val := by
        funext j
        have h1 : (projectiveSpaceChartIsoSpec ℝ N l).hom.analytificationMap
            (map_Ul.analytificationMap qDh) =
            (Spec.map (CommRingCat.ofHom φ_alg.toRingHom)).analytificationMap qAway := by
          rw [analytificationMap_congr' hφ_map,
            Scheme.Hom.analytificationMap_comp, Scheme.Hom.analytificationMap_comp,
            Scheme.Iso.inv_analytificationMap_hom_analytificationMap]
        rw [projectiveSpaceChartAnalytificationEquiv_apply, h1]
        have hcomp := analytificationEquivAlgHom_specMap φ_alg qAway
        have hval :=
          congrArg (fun f : MvPolynomial (Fin N) ℝ →ₐ[ℝ] ℝ ↦ f (MvPolynomial.X j)) hcomp
        change Spec.analytificationEquivAlgHom _ (MvPolynomial.X j) =
          Spec.analytificationEquivAlgHom qAway (φ_alg (MvPolynomial.X j)) at hval
        rw [hval]
        have hmul := congrArg (Spec.analytificationEquivAlgHom qAway) (hclear_eq j)
        rw [map_mul, haway_alg, haway_alg, map_pow, heval h, heval (num j), ← hw_eq] at hmul
        exact eq_div_of_mul_eq (pow_ne_zero (exp j) x.property.2.2) hmul
      have hg_eq : g.analytificationMap pV =
          projectiveSpaceChartEmbedding ℝ N l (rat (backW x)).val := by
        have hpV_eq : (ιh ≫ φV).analytificationMap qDh = pV := V.ι.analytificationMap_injective (by
          have hcomp_eq : (ιh ≫ φV) ≫ V.ι = Dh.ι ≫ ek.inv ≫ Vk.ι := by
            rw [Category.assoc, hφV_ι, ← Category.assoc, hιh_ι]
          rw [← Scheme.Hom.analytificationMap_comp, analytificationMap_congr' hcomp_eq,
            Scheme.Hom.analytificationMap_comp, Scheme.Hom.analytificationMap_comp, hqDh_eq,
            Scheme.Iso.inv_analytificationMap_hom_analytificationMap, hq_eq])
        rw [← hcoord, projectiveSpaceChartEmbedding_chartAnalytificationEquiv,
          analytificationMap_congr' (projectiveSpaceChartι_def ℝ N l),
          ← Scheme.Hom.analytificationMap_comp, analytificationMap_congr' hmap_Ul_ι,
          analytificationMap_congr' (Category.assoc ιh φV g).symm,
          Scheme.Hom.analytificationMap_comp, hpV_eq]
      have hx_sub : Set.inclusion hW_open.subset x =
          ⟨realProjectivePoint M (i.analytificationMap (V.ι.analytificationMap pV)),
            by rw [hpx]; exact x.property.1⟩ := Subtype.ext hpx.symm
      rw [Function.comp_apply, hx_sub]
      dsimp only [F]
      rw [realProjectiveMapOnOpen_apply, hg_eq]
      exact Subtype.ext (MvPolynomial.projMatrixHomeomorphProjectiveSpace_val_chart N l _)
    rw [hFeq]; exact hreg_comp
  choose W hW hmem hreg using hlocal
  exact MvPolynomial.IsRegularMap.of_zariskiOpenIn_cover hW
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩) hreg

/-- Any `Spec ℝ`-morphism `g : (V : Scheme.{0}) ⟶ projectiveSpace ℝ N` from a Zariski open `V`
of an integral closed subscheme `i : Z ⟶ projectiveSpace ℝ M` induces a regular map
`realProjectiveMapOnOpen i V g : realProjectiveOpenImage i V → MvPolynomial.projMatrixModel N`. -/
theorem isRegularMap_realProjectiveMapOnOpen {M N : ℕ} {Z : Scheme.{0}} [IsIntegral Z]
    [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i]
    [Scheme.Hom.IsOver i (Spec (.of ℝ))] (V : Z.Opens)
    (g : (V : Scheme.{0}) ⟶ projectiveSpace ℝ N) [Scheme.Hom.IsOver g (Spec (.of ℝ))] :
    MvPolynomial.IsRegularMap (realProjectiveMapOnOpen i V g) := by
  obtain ⟨P, _, e, hcomm, hover⟩ := exists_iso_projQuotClosedImm_over_of_isIntegral i
  have : e.hom.IsOver (Spec (.of ℝ)) := ⟨hover⟩
  have heinv : e.inv.IsOver (Spec (.of ℝ)) :=
    ⟨by rw [Iso.inv_comp_eq, ← comp_over e.hom (Spec (.of ℝ))]⟩
  let V' : (Proj P.quotientGrading).Opens := e.inv ⁻¹ᵁ V
  let eV : (V' : Scheme.{0}) ⟶ (V : Scheme.{0}) := e.inv.resLE V V' le_rfl
  have heV_ι : eV ≫ V.ι = V'.ι ≫ e.inv := Scheme.Hom.resLE_comp_ι e.inv le_rfl
  have : eV.IsOver (Spec (.of ℝ)) := ⟨by
    change eV ≫ V.ι ≫ (Z ↘ Spec (.of ℝ)) = V'.ι ≫ (Proj P.quotientGrading ↘ Spec (.of ℝ))
    rw [← Category.assoc, heV_ι, Category.assoc, comp_over]⟩
  have hdom :
      realProjectiveOpenImage i V = realProjectiveOpenImage (projQuotClosedImm P) V' :=
    realProjectiveOpenImage_of_iso e hcomm V
  have hregP := isRegularMap_realProjectiveMapOnOpen_projQuotientGrading P V' (eV ≫ g)
  have hincl : MvPolynomial.IsRegularMap (Set.inclusion hdom.le) :=
    fun p ↦ MvPolynomial.IsRegularFunction.coord p
  have heq : realProjectiveMapOnOpen i V g =
      realProjectiveMapOnOpen (projQuotClosedImm P) V' (eV ≫ g) ∘
        Set.inclusion hdom.le := by
    funext x
    obtain ⟨p, hpV, hpx⟩ := mem_realProjectiveOpenImage_iff.mp x.property
    obtain ⟨pV, rfl⟩ : p ∈ Set.range (V.ι.analytificationMap (K := ℝ)) := by
      rw [V.ι.range_analytificationMap_of_isOpenImmersion, V.opensRange_ι]; exact hpV
    have hpV'_range : e.hom.analytificationMap (V.ι.analytificationMap pV) ∈
        Set.range (V'.ι.analytificationMap (K := ℝ)) := by
      rw [V'.ι.range_analytificationMap_of_isOpenImmersion, V'.opensRange_ι]
      change e.inv (e.hom.analytificationMap (V.ι.analytificationMap pV)).toScheme ∈ V
      rw [Scheme.Analytification.toScheme_analytificationMap, ← Scheme.Hom.comp_apply,
        e.hom_inv_id]
      exact hpV
    obtain ⟨pV', hpV'_eq⟩ := hpV'_range
    have heV_pV' : eV.analytificationMap pV' = pV := V.ι.analytificationMap_injective (by
      rw [← Scheme.Hom.analytificationMap_comp, analytificationMap_congr' heV_ι,
        Scheme.Hom.analytificationMap_comp, hpV'_eq,
        Scheme.Iso.inv_analytificationMap_hom_analytificationMap])
    have hpt_eq : realProjectivePoint M
        ((projQuotClosedImm P).analytificationMap (V'.ι.analytificationMap pV')) =
          x.val := by
      rw [hpV'_eq, ← Scheme.Hom.analytificationMap_comp, analytificationMap_congr' hcomm, hpx]
    have hx1 : x = ⟨realProjectivePoint M (i.analytificationMap (V.ι.analytificationMap pV)),
        by rw [hpx]; exact x.property⟩ := Subtype.ext hpx.symm
    have hx2 : Set.inclusion hdom.le x =
        ⟨realProjectivePoint M
          ((projQuotClosedImm P).analytificationMap (V'.ι.analytificationMap pV')),
          by rw [hpt_eq]; exact hdom.le x.property⟩ := Subtype.ext hpt_eq.symm
    have h1 := realProjectiveMapOnOpen_apply i V g pV (by rw [hpx]; exact x.property)
    have h2 := realProjectiveMapOnOpen_apply (projQuotClosedImm P) V' (eV ≫ g) pV'
      (by rw [hpt_eq]; exact hdom.le x.property)
    rw [Function.comp_apply, hx2, h2, hx1, h1, Scheme.Hom.analytificationMap_comp, heV_pV']
  rw [heq]; exact hregP.comp hincl

/-- Global map on `realProjectiveImage i` into `MvPolynomial.projMatrixModel N` induced by a
`Spec ℝ`-morphism `g : Z ⟶ projectiveSpace ℝ N`. -/
noncomputable def realProjectiveMap {M N : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [Scheme.Hom.IsOver i (Spec (.of ℝ))]
    (g : Z ⟶ projectiveSpace ℝ N) [Scheme.Hom.IsOver g (Spec (.of ℝ))]
    (x : realProjectiveImage i) : MvPolynomial.projMatrixModel N :=
  realProjectiveMapOnOpen i ⊤ ((⊤ : Z.Opens).ι ≫ g)
    ⟨x.val, by rw [realProjectiveOpenImage_top]; exact x.property⟩

/-- Evaluation of `realProjectiveMap i g` at the image of `p : Z.Analytification ℝ`. -/
@[simp]
theorem realProjectiveMap_apply {M N : ℕ} {Z : Scheme.{0}} [Z.Over (Spec (.of ℝ))]
    (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i] [Scheme.Hom.IsOver i (Spec (.of ℝ))]
    (g : Z ⟶ projectiveSpace ℝ N) [Scheme.Hom.IsOver g (Spec (.of ℝ))]
    (p : Z.Analytification ℝ)
    (hx : realProjectivePoint M (i.analytificationMap p) ∈ realProjectiveImage i) :
    realProjectiveMap i g ⟨realProjectivePoint M (i.analytificationMap p), hx⟩ =
      MvPolynomial.projMatrixHomeomorphProjectiveSpace N (g.analytificationMap p) := by
  obtain ⟨pT, hpT⟩ : p ∈ Set.range ((⊤ : Z.Opens).ι.analytificationMap (K := ℝ)) := by
    rw [(⊤ : Z.Opens).ι.range_analytificationMap_of_isOpenImmersion, (⊤ : Z.Opens).opensRange_ι]
    trivial
  dsimp only [realProjectiveMap]
  have hsub : (⟨realProjectivePoint M (i.analytificationMap p),
        by rw [realProjectiveOpenImage_top]; exact hx⟩ : realProjectiveOpenImage i ⊤) =
      ⟨realProjectivePoint M (i.analytificationMap ((⊤ : Z.Opens).ι.analytificationMap pT)),
        by rw [hpT, realProjectiveOpenImage_top]; exact hx⟩ := Subtype.ext (by simp [hpT])
  rw [hsub, realProjectiveMapOnOpen_apply, Scheme.Hom.analytificationMap_comp, hpT]

/-- Global specialization of `isRegularMap_realProjectiveMapOnOpen`. -/
theorem isRegularMap_realProjectiveMap {M N : ℕ} {Z : Scheme.{0}} [IsIntegral Z]
    [Z.Over (Spec (.of ℝ))] (i : Z ⟶ projectiveSpace ℝ M) [IsClosedImmersion i]
    [Scheme.Hom.IsOver i (Spec (.of ℝ))] (g : Z ⟶ projectiveSpace ℝ N)
    [Scheme.Hom.IsOver g (Spec (.of ℝ))] :
    MvPolynomial.IsRegularMap (realProjectiveMap i g) :=
  (isRegularMap_realProjectiveMapOnOpen i ⊤ ((⊤ : Z.Opens).ι ≫ g)).comp
    (fun p ↦ MvPolynomial.IsRegularFunction.coord p)

private lemma isOver_morphismRestrict {Z₁ Z₂ : Scheme.{0}}
    [Scheme.Over Z₁ (Spec (.of ℝ))] [Scheme.Over Z₂ (Spec (.of ℝ))]
    (f : Z₁ ⟶ Z₂) [Scheme.Hom.IsOver f (Spec (.of ℝ))] (U : Z₂.Opens) :
    (f ∣_ U).IsOver (Spec (.of ℝ)) := ⟨by
  change (f ∣_ U) ≫ U.ι ≫ (Z₂ ↘ Spec (.of ℝ)) = (f ⁻¹ᵁ U).ι ≫ (Z₁ ↘ Spec (.of ℝ))
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comp_over]⟩

private lemma realProjectiveMapOnOpen_morphismRestrict_mem {M N : ℕ} {Z₁ Z₂ : Scheme.{0}}
    [Scheme.Over Z₁ (Spec (.of ℝ))] [Scheme.Over Z₂ (Spec (.of ℝ))]
    (i₁ : Z₁ ⟶ projectiveSpace ℝ M) [IsClosedImmersion i₁] [Scheme.Hom.IsOver i₁ (Spec (.of ℝ))]
    (i₂ : Z₂ ⟶ projectiveSpace ℝ N) [Scheme.Hom.IsOver i₂ (Spec (.of ℝ))]
    (f : Z₁ ⟶ Z₂) [Scheme.Hom.IsOver f (Spec (.of ℝ))] (U : Z₂.Opens)
    (x : realProjectiveOpenImage i₁ (f ⁻¹ᵁ U)) :
    let _ : (f ∣_ U).IsOver (Spec (.of ℝ)) := isOver_morphismRestrict f U
    (realProjectiveMapOnOpen i₁ (f ⁻¹ᵁ U) ((f ∣_ U) ≫ U.ι ≫ i₂) x).val ∈
      realProjectiveOpenImage i₂ U := by
  intro _
  obtain ⟨p, hpU, hpx⟩ := mem_realProjectiveOpenImage_iff.mp x.property
  obtain ⟨pV, rfl⟩ : p ∈ Set.range ((f ⁻¹ᵁ U).ι.analytificationMap (K := ℝ)) := by
    rw [(f ⁻¹ᵁ U).ι.range_analytificationMap_of_isOpenImmersion, (f ⁻¹ᵁ U).opensRange_ι]; exact hpU
  have hx' : x = ⟨realProjectivePoint M
      (i₁.analytificationMap ((f ⁻¹ᵁ U).ι.analytificationMap pV)),
      by rw [hpx]; exact x.property⟩ :=
    Subtype.ext hpx.symm
  rw [hx', realProjectiveMapOnOpen_apply, Scheme.Hom.analytificationMap_comp,
    Scheme.Hom.analytificationMap_comp]
  refine mem_realProjectiveOpenImage_iff.mpr
    ⟨U.ι.analytificationMap ((f ∣_ U).analytificationMap pV), ?_, realProjectivePoint_def N _⟩
  have hm : U.ι.analytificationMap ((f ∣_ U).analytificationMap pV) ∈
      Set.range (U.ι.analytificationMap (K := ℝ)) := ⟨_, rfl⟩
  rwa [U.ι.range_analytificationMap_of_isOpenImmersion, U.opensRange_ι] at hm

private lemma realProjectiveMapOnOpen_inv_morphismRestrict_mem {M N : ℕ} {Z₁ Z₂ : Scheme.{0}}
    [Scheme.Over Z₁ (Spec (.of ℝ))] [Scheme.Over Z₂ (Spec (.of ℝ))]
    (i₁ : Z₁ ⟶ projectiveSpace ℝ M) [Scheme.Hom.IsOver i₁ (Spec (.of ℝ))]
    (i₂ : Z₂ ⟶ projectiveSpace ℝ N) [IsClosedImmersion i₂] [Scheme.Hom.IsOver i₂ (Spec (.of ℝ))]
    (f : Z₁ ⟶ Z₂) [Scheme.Hom.IsOver f (Spec (.of ℝ))] (U : Z₂.Opens) [IsIso (f ∣_ U)]
    (y : realProjectiveOpenImage i₂ U) :
    let _ : (f ∣_ U).IsOver (Spec (.of ℝ)) := isOver_morphismRestrict f U
    let _ : (inv (f ∣_ U)).IsOver (Spec (.of ℝ)) :=
      ⟨by rw [IsIso.inv_comp_eq, ← comp_over (f ∣_ U) (Spec (.of ℝ))]⟩
    (realProjectiveMapOnOpen i₂ U (inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι ≫ i₁) y).val ∈
      realProjectiveOpenImage i₁ (f ⁻¹ᵁ U) := by
  intro _ _
  obtain ⟨q, hqU, hqy⟩ := mem_realProjectiveOpenImage_iff.mp y.property
  obtain ⟨qU, rfl⟩ : q ∈ Set.range (U.ι.analytificationMap (K := ℝ)) := by
    rw [U.ι.range_analytificationMap_of_isOpenImmersion, U.opensRange_ι]; exact hqU
  have hy' : y = ⟨realProjectivePoint N (i₂.analytificationMap (U.ι.analytificationMap qU)),
      by rw [hqy]; exact y.property⟩ := Subtype.ext hqy.symm
  rw [hy', realProjectiveMapOnOpen_apply, Scheme.Hom.analytificationMap_comp,
    Scheme.Hom.analytificationMap_comp]
  refine mem_realProjectiveOpenImage_iff.mpr
    ⟨(f ⁻¹ᵁ U).ι.analytificationMap ((inv (f ∣_ U)).analytificationMap qU), ?_,
      realProjectivePoint_def M _⟩
  have hm : (f ⁻¹ᵁ U).ι.analytificationMap ((inv (f ∣_ U)).analytificationMap qU) ∈
      Set.range ((f ⁻¹ᵁ U).ι.analytificationMap (K := ℝ)) := ⟨_, rfl⟩
  rwa [(f ⁻¹ᵁ U).ι.range_analytificationMap_of_isOpenImmersion, (f ⁻¹ᵁ U).opensRange_ι] at hm

/-- Bijection between `realProjectiveOpenImage i₁ (f ⁻¹ᵁ U)` and `realProjectiveOpenImage i₂ U`
induced by a `Spec ℝ`-morphism `f : Z₁ ⟶ Z₂` whose restriction `f ∣_ U` is an isomorphism. -/
noncomputable def realProjectiveOpenEquivOfIsIsoRestrict {M N : ℕ} {Z₁ Z₂ : Scheme.{0}}
    [Scheme.Over Z₁ (Spec (.of ℝ))] [Scheme.Over Z₂ (Spec (.of ℝ))]
    (i₁ : Z₁ ⟶ projectiveSpace ℝ M) [IsClosedImmersion i₁] [Scheme.Hom.IsOver i₁ (Spec (.of ℝ))]
    (i₂ : Z₂ ⟶ projectiveSpace ℝ N) [IsClosedImmersion i₂] [Scheme.Hom.IsOver i₂ (Spec (.of ℝ))]
    (f : Z₁ ⟶ Z₂) [Scheme.Hom.IsOver f (Spec (.of ℝ))] (U : Z₂.Opens) [IsIso (f ∣_ U)] :
    realProjectiveOpenImage i₁ (f ⁻¹ᵁ U) ≃ realProjectiveOpenImage i₂ U := by
  have : (f ∣_ U).IsOver (Spec (.of ℝ)) := isOver_morphismRestrict f U
  have : (inv (f ∣_ U)).IsOver (Spec (.of ℝ)) :=
    ⟨by rw [IsIso.inv_comp_eq, ← comp_over (f ∣_ U) (Spec (.of ℝ))]⟩
  refine
    { toFun := fun x ↦ ⟨(realProjectiveMapOnOpen i₁ (f ⁻¹ᵁ U) ((f ∣_ U) ≫ U.ι ≫ i₂) x).val,
        realProjectiveMapOnOpen_morphismRestrict_mem i₁ i₂ f U x⟩
      invFun := fun y ↦ ⟨(realProjectiveMapOnOpen i₂ U (inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι ≫ i₁) y).val,
        realProjectiveMapOnOpen_inv_morphismRestrict_mem i₁ i₂ f U y⟩
      left_inv := fun x ↦ ?_
      right_inv := fun y ↦ ?_ }
  · obtain ⟨p, hpU, hpx⟩ := mem_realProjectiveOpenImage_iff.mp x.property
    obtain ⟨pV, rfl⟩ : p ∈ Set.range ((f ⁻¹ᵁ U).ι.analytificationMap (K := ℝ)) := by
      rw [(f ⁻¹ᵁ U).ι.range_analytificationMap_of_isOpenImmersion, (f ⁻¹ᵁ U).opensRange_ι]
      exact hpU
    have hx' : x = ⟨realProjectivePoint M
        (i₁.analytificationMap ((f ⁻¹ᵁ U).ι.analytificationMap pV)),
        by rw [hpx]; exact x.property⟩ :=
      Subtype.ext hpx.symm
    apply Subtype.ext
    dsimp only
    have hstep : (realProjectiveMapOnOpen i₁ (f ⁻¹ᵁ U) ((f ∣_ U) ≫ U.ι ≫ i₂) x).val =
        realProjectivePoint N (i₂.analytificationMap (U.ι.analytificationMap
          ((f ∣_ U).analytificationMap pV))) := by
      rw [hx', realProjectiveMapOnOpen_apply, Scheme.Hom.analytificationMap_comp,
        Scheme.Hom.analytificationMap_comp, ← realProjectivePoint_def]
    have hmem2 : realProjectivePoint N (i₂.analytificationMap (U.ι.analytificationMap
        ((f ∣_ U).analytificationMap pV))) ∈ realProjectiveOpenImage i₂ U := by
      rw [← hstep]; exact realProjectiveMapOnOpen_morphismRestrict_mem i₁ i₂ f U x
    have hsub : (⟨(realProjectiveMapOnOpen i₁ (f ⁻¹ᵁ U) ((f ∣_ U) ≫ U.ι ≫ i₂) x).val,
        realProjectiveMapOnOpen_morphismRestrict_mem i₁ i₂ f U x⟩ :
        realProjectiveOpenImage i₂ U) =
        ⟨realProjectivePoint N (i₂.analytificationMap (U.ι.analytificationMap
          ((f ∣_ U).analytificationMap pV))), hmem2⟩ := Subtype.ext hstep
    rw [hsub, realProjectiveMapOnOpen_apply, Scheme.Hom.analytificationMap_comp,
      Scheme.Hom.analytificationMap_comp,
      ← Scheme.Hom.analytificationMap_comp (f ∣_ U) (inv (f ∣_ U)),
      analytificationMap_congr' (IsIso.hom_inv_id (f ∣_ U)), Scheme.Hom.analytificationMap_id,
      ← realProjectivePoint_def]
    exact hpx
  · obtain ⟨q, hqU, hqy⟩ := mem_realProjectiveOpenImage_iff.mp y.property
    obtain ⟨qU, rfl⟩ : q ∈ Set.range (U.ι.analytificationMap (K := ℝ)) := by
      rw [U.ι.range_analytificationMap_of_isOpenImmersion, U.opensRange_ι]; exact hqU
    have hy' : y = ⟨realProjectivePoint N (i₂.analytificationMap (U.ι.analytificationMap qU)),
        by rw [hqy]; exact y.property⟩ := Subtype.ext hqy.symm
    apply Subtype.ext
    dsimp only
    have hstep : (realProjectiveMapOnOpen i₂ U (inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι ≫ i₁) y).val =
        realProjectivePoint M (i₁.analytificationMap ((f ⁻¹ᵁ U).ι.analytificationMap
          ((inv (f ∣_ U)).analytificationMap qU))) := by
      rw [hy', realProjectiveMapOnOpen_apply, Scheme.Hom.analytificationMap_comp,
        Scheme.Hom.analytificationMap_comp, ← realProjectivePoint_def]
    have hmem1 : realProjectivePoint M (i₁.analytificationMap ((f ⁻¹ᵁ U).ι.analytificationMap
        ((inv (f ∣_ U)).analytificationMap qU))) ∈ realProjectiveOpenImage i₁ (f ⁻¹ᵁ U) := by
      rw [← hstep]; exact realProjectiveMapOnOpen_inv_morphismRestrict_mem i₁ i₂ f U y
    have hsub : (⟨(realProjectiveMapOnOpen i₂ U (inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι ≫ i₁) y).val,
        realProjectiveMapOnOpen_inv_morphismRestrict_mem i₁ i₂ f U y⟩ :
        realProjectiveOpenImage i₁ (f ⁻¹ᵁ U)) =
        ⟨realProjectivePoint M (i₁.analytificationMap ((f ⁻¹ᵁ U).ι.analytificationMap
          ((inv (f ∣_ U)).analytificationMap qU))), hmem1⟩ := Subtype.ext hstep
    rw [hsub, realProjectiveMapOnOpen_apply, Scheme.Hom.analytificationMap_comp,
      Scheme.Hom.analytificationMap_comp,
      ← Scheme.Hom.analytificationMap_comp (inv (f ∣_ U)) (f ∣_ U),
      analytificationMap_congr' (IsIso.inv_hom_id (f ∣_ U)), Scheme.Hom.analytificationMap_id,
      ← realProjectivePoint_def]
    exact hqy

/-- Evaluation of `realProjectiveOpenEquivOfIsIsoRestrict i₁ i₂ f U` on the image of a point
`p : Z₁.Analytification ℝ` lying over `f ⁻¹ᵁ U`. -/
@[simp]
theorem realProjectiveOpenEquivOfIsIsoRestrict_apply_val {M N : ℕ} {Z₁ Z₂ : Scheme.{0}}
    [Scheme.Over Z₁ (Spec (.of ℝ))] [Scheme.Over Z₂ (Spec (.of ℝ))]
    (i₁ : Z₁ ⟶ projectiveSpace ℝ M) [IsClosedImmersion i₁] [Scheme.Hom.IsOver i₁ (Spec (.of ℝ))]
    (i₂ : Z₂ ⟶ projectiveSpace ℝ N) [IsClosedImmersion i₂] [Scheme.Hom.IsOver i₂ (Spec (.of ℝ))]
    (f : Z₁ ⟶ Z₂) [Scheme.Hom.IsOver f (Spec (.of ℝ))] (U : Z₂.Opens) [IsIso (f ∣_ U)]
    (p : Z₁.Analytification ℝ) (hp : p.toScheme ∈ f ⁻¹ᵁ U)
    (hx : realProjectivePoint M (i₁.analytificationMap p) ∈
      realProjectiveOpenImage i₁ (f ⁻¹ᵁ U)) :
    (realProjectiveOpenEquivOfIsIsoRestrict i₁ i₂ f U
        ⟨realProjectivePoint M (i₁.analytificationMap p), hx⟩).val =
      realProjectivePoint N (i₂.analytificationMap (f.analytificationMap p)) := by
  have : (f ∣_ U).IsOver (Spec (.of ℝ)) := isOver_morphismRestrict f U
  obtain ⟨pV, hpV⟩ : p ∈ Set.range ((f ⁻¹ᵁ U).ι.analytificationMap (K := ℝ)) := by
    rw [(f ⁻¹ᵁ U).ι.range_analytificationMap_of_isOpenImmersion, (f ⁻¹ᵁ U).opensRange_ι]
    exact hp
  subst hpV
  change (realProjectiveMapOnOpen i₁ (f ⁻¹ᵁ U) ((f ∣_ U) ≫ U.ι ≫ i₂)
    ⟨realProjectivePoint M (i₁.analytificationMap ((f ⁻¹ᵁ U).ι.analytificationMap pV)), hx⟩).val = _
  rw [realProjectiveMapOnOpen_apply, ← realProjectivePoint_def,
    Scheme.Hom.analytificationMap_comp, Scheme.Hom.analytificationMap_comp,
    ← Scheme.Hom.analytificationMap_comp (f ∣_ U) U.ι,
    analytificationMap_congr' (morphismRestrict_ι f U), Scheme.Hom.analytificationMap_comp]

/-- The forward map of `realProjectiveOpenEquivOfIsIsoRestrict` is a regular map. -/
theorem isRegularMap_realProjectiveOpenEquivOfIsIsoRestrict {M N : ℕ} {Z₁ Z₂ : Scheme.{0}}
    [IsIntegral Z₁] [Scheme.Over Z₁ (Spec (.of ℝ))] [Scheme.Over Z₂ (Spec (.of ℝ))]
    (i₁ : Z₁ ⟶ projectiveSpace ℝ M) [IsClosedImmersion i₁] [Scheme.Hom.IsOver i₁ (Spec (.of ℝ))]
    (i₂ : Z₂ ⟶ projectiveSpace ℝ N) [IsClosedImmersion i₂] [Scheme.Hom.IsOver i₂ (Spec (.of ℝ))]
    (f : Z₁ ⟶ Z₂) [Scheme.Hom.IsOver f (Spec (.of ℝ))] (U : Z₂.Opens) [IsIso (f ∣_ U)] :
    MvPolynomial.IsRegularMap (realProjectiveOpenEquivOfIsIsoRestrict i₁ i₂ f U) := by
  have : (f ∣_ U).IsOver (Spec (.of ℝ)) := isOver_morphismRestrict f U
  exact (isRegularMap_realProjectiveMapOnOpen i₁ (f ⁻¹ᵁ U) ((f ∣_ U) ≫ U.ι ≫ i₂)).codRestrict
    (realProjectiveMapOnOpen_morphismRestrict_mem i₁ i₂ f U)

/-- The inverse map of `realProjectiveOpenEquivOfIsIsoRestrict` is a regular map. -/
theorem isRegularMap_realProjectiveOpenEquivOfIsIsoRestrict_symm {M N : ℕ} {Z₁ Z₂ : Scheme.{0}}
    [IsIntegral Z₂] [Scheme.Over Z₁ (Spec (.of ℝ))] [Scheme.Over Z₂ (Spec (.of ℝ))]
    (i₁ : Z₁ ⟶ projectiveSpace ℝ M) [IsClosedImmersion i₁] [Scheme.Hom.IsOver i₁ (Spec (.of ℝ))]
    (i₂ : Z₂ ⟶ projectiveSpace ℝ N) [IsClosedImmersion i₂] [Scheme.Hom.IsOver i₂ (Spec (.of ℝ))]
    (f : Z₁ ⟶ Z₂) [Scheme.Hom.IsOver f (Spec (.of ℝ))] (U : Z₂.Opens) [IsIso (f ∣_ U)] :
    MvPolynomial.IsRegularMap (realProjectiveOpenEquivOfIsIsoRestrict i₁ i₂ f U).symm := by
  have : (f ∣_ U).IsOver (Spec (.of ℝ)) := isOver_morphismRestrict f U
  have : (inv (f ∣_ U)).IsOver (Spec (.of ℝ)) :=
    ⟨by rw [IsIso.inv_comp_eq, ← comp_over (f ∣_ U) (Spec (.of ℝ))]⟩
  exact (isRegularMap_realProjectiveMapOnOpen i₂ U
    (inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι ≫ i₁)).codRestrict
    (realProjectiveMapOnOpen_inv_morphismRestrict_mem i₁ i₂ f U)

/-- If `f : Z₁ ⟶ Z₂` is a `Spec ℝ`-morphism between integral closed subschemes of real projective
spaces whose restriction `f ∣_ U` over `U : Z₂.Opens` is an isomorphism, then
`realProjectiveOpenImage i₁ (f ⁻¹ᵁ U)` and `realProjectiveOpenImage i₂ U` are biregularly
isomorphic. -/
theorem areBiregularlyIsomorphic_realProjectiveOpenImage_of_isIso_restrict {M N : ℕ}
    {Z₁ Z₂ : Scheme.{0}} [IsIntegral Z₁] [IsIntegral Z₂]
    [Scheme.Over Z₁ (Spec (.of ℝ))] [Scheme.Over Z₂ (Spec (.of ℝ))]
    (i₁ : Z₁ ⟶ projectiveSpace ℝ M) [IsClosedImmersion i₁] [Scheme.Hom.IsOver i₁ (Spec (.of ℝ))]
    (i₂ : Z₂ ⟶ projectiveSpace ℝ N) [IsClosedImmersion i₂] [Scheme.Hom.IsOver i₂ (Spec (.of ℝ))]
    (f : Z₁ ⟶ Z₂) [Scheme.Hom.IsOver f (Spec (.of ℝ))] (U : Z₂.Opens) [IsIso (f ∣_ U)] :
    MvPolynomial.AreBiregularlyIsomorphic
      (realProjectiveOpenImage i₁ (f ⁻¹ᵁ U)) (realProjectiveOpenImage i₂ U) :=
  let e := realProjectiveOpenEquivOfIsIsoRestrict i₁ i₂ f U
  ⟨e, e.symm, isRegularMap_realProjectiveOpenEquivOfIsIsoRestrict i₁ i₂ f U,
    isRegularMap_realProjectiveOpenEquivOfIsIsoRestrict_symm i₁ i₂ f U,
    funext e.left_inv, funext e.right_inv⟩

end ZariskiOpenAndRegularMaps

end AlgebraicGeometry
