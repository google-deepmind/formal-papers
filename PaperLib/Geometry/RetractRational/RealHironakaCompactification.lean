/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RealAlgebraic.ProjectiveRegularMap
public import PaperLib.Geometry.RetractRational.AnalyticChart
public import PaperLib.Geometry.RetractRational.ApproximationSharpness
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.AlgebraicGeometry.LineBundle.EffectiveCartierDivision
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.BlowupProjectivity
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.RingTheory.MvPolynomial.Homogenization

/-!
# Real Hironaka Smooth Compactification and Resolution of Regular Maps

This module derives the real affine smooth compactification theorem and the real resolution of
indeterminacies of regular maps as `@[megatheorem_corollary]` consequences of the
characteristic-zero scheme-theoretic Hironaka resolution pillars
(`AlgebraicGeometry.hironaka_strongResolution` and `AlgebraicGeometry.hironaka_logResolution`), via
the projective-matrix affine realization
(`PaperLib.Geometry.RealAlgebraic.ProjectiveMatrixModel`), regular chart bridge
(`PaperLib.Geometry.RealAlgebraic.AffineRegularChart`), functoriality of real projective
regular maps (`PaperLib.Geometry.RealAlgebraic.ProjectiveRegularMap`), and line-bundle
effective Cartier division (`PaperLib.AlgebraicGeometry.LineBundle.EffectiveCartierDivision`).

## Main declarations

- `MvPolynomial.realSmoothCompactification_of_isNonsingular`: every nonsingular Zariski-irreducible
  real algebraic set embeds biregularly as a nonempty Zariski-open subset of a compact nonsingular
  Zariski-irreducible real algebraic set in `Fin m → ℝ`.
- `MvPolynomial.realRegularMapResolution_of_isCompact`: every regular map `r : V → Ybar` from a
  nonempty Zariski-open subset `V ⊆ Fin n → ℝ` into a compact subset `Ybar ⊆ τ → ℝ` resolves
  through a compact nonsingular rational variety `Z ⊆ Fin m → ℝ` containing a Zariski-open copy
  `W` biregularly isomorphic to `V`.

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Set TopologicalSpace Topology
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

/-! ### 1. Coordinate Reindexing, Homogenization, and Projective-Chart Helpers -/

section Helpers

private lemma isZariskiOpenIn_preimage_comp_equiv {σ τ : Type*} (e : σ ≃ τ)
    {U Y : Set (σ → ℝ)} (hU : IsZariskiOpenIn U Y) :
    IsZariskiOpenIn ((fun x : τ → ℝ ↦ x ∘ e) ⁻¹' U) ((fun x : τ → ℝ ↦ x ∘ e) ⁻¹' Y) := by
  obtain ⟨W, hW, rfl⟩ := isZariskiOpenIn_iff.mp hU
  exact isZariskiOpenIn_iff.mpr
    ⟨(fun x : τ → ℝ ↦ x ∘ e) ⁻¹' W, (isAlgebraicSet_preimage_comp_equiv e).mpr hW, rfl⟩

private lemma isCompact_preimage_comp_equiv {σ τ : Type*} (e : σ ≃ τ)
    {Y : Set (σ → ℝ)} (hY : IsCompact Y) :
    IsCompact ((fun x : τ → ℝ ↦ x ∘ e) ⁻¹' Y) := by
  let g : (σ → ℝ) → (τ → ℝ) := fun y ↦ y ∘ e.symm
  have hg : Continuous g := continuous_pi fun t ↦ continuous_apply (e.symm t)
  have hpre : (fun x : τ → ℝ ↦ x ∘ e) ⁻¹' Y = g '' Y := by
    ext x
    constructor
    · intro hx
      refine ⟨x ∘ e, hx, ?_⟩
      ext t; simp [g]
    · rintro ⟨y, hy, rfl⟩
      change g y ∘ e ∈ Y
      convert hy using 1
      ext s; simp [g]
  rw [hpre]
  exact hY.image hg

private lemma homogeneousComponent_mul_eq_sum {n : ℕ} (a b : MvPolynomial (Fin (n + 1)) ℝ)
    (k : ℕ) :
    homogeneousComponent k (a * b) =
      ∑ j ∈ Finset.range (k + 1), homogeneousComponent (k - j) a * homogeneousComponent j b := by
  conv_lhs => rw [← sum_homogeneousComponent b]
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ j, homogeneousComponent k (a * homogeneousComponent j b) =
      if j ≤ k then homogeneousComponent (k - j) a * homogeneousComponent j b else 0 := fun j ↦
    (homogeneousComponent_isHomogeneous j b).homogeneousComponent_mul_right a k
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hsub : (Finset.range (b.totalDegree + 1)).filter (· ≤ k) ⊆ Finset.range (k + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjgt : b.totalDegree < j := by
    by_contra hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)),
      hjle⟩)
  rw [homogeneousComponent_eq_zero j b hjgt, mul_zero]

private lemma isPrime_homogenization_zero {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℝ)}
    (hJ : J.IsPrime) : (J.homogenization 0).toIdeal.IsPrime := by
  have : J.IsPrime := hJ
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin (n + 1)) ℝ) ∈ J.homogenization 0 := by
      change (1 : MvPolynomial (Fin (n + 1)) ℝ) ∈ (J.homogenization 0).toIdeal
      rw [htop]; trivial
    have hd := Ideal.dehomogenize_mem_of_mem_homogenization h1
    rw [map_one] at hd
    exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J hd isUnit_one)
  · intro a b hab
    by_contra hnot
    push Not at hnot
    obtain ⟨ha, hb⟩ := hnot
    have ha' : ∃ d, TauCeti.dehomogenize 0 (homogeneousComponent d a) ∉ J := by
      by_contra hall; push Not at hall
      exact ha (Ideal.mem_homogenization_iff.mpr hall)
    have hb' : ∃ d, TauCeti.dehomogenize 0 (homogeneousComponent d b) ∉ J := by
      by_contra hall; push Not at hall
      exact hb (Ideal.mem_homogenization_iff.mpr hall)
    classical
    let d₁ := Nat.find ha'
    let d₂ := Nat.find hb'
    have hd₁ : TauCeti.dehomogenize 0 (homogeneousComponent d₁ a) ∉ J := Nat.find_spec ha'
    have hd₂ : TauCeti.dehomogenize 0 (homogeneousComponent d₂ b) ∉ J := Nat.find_spec hb'
    have hab_d : TauCeti.dehomogenize 0 (homogeneousComponent (d₁ + d₂) (a * b)) ∈ J :=
      Ideal.mem_homogenization_iff.mp hab (d₁ + d₂)
    rw [homogeneousComponent_mul_eq_sum, map_sum] at hab_d
    have hmem_d2 : d₂ ∈ Finset.range (d₁ + d₂ + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem_d2] at hab_d
    have hrest :
        ∑ j ∈ (Finset.range (d₁ + d₂ + 1)).erase d₂,
          TauCeti.dehomogenize 0
            (homogeneousComponent (d₁ + d₂ - j) a * homogeneousComponent j b) ∈ J := by
      refine Ideal.sum_mem J fun j hj ↦ ?_
      have hne : j ≠ d₂ := (Finset.mem_erase.mp hj).1
      have hle : j ≤ d₁ + d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
      rw [map_mul]
      by_cases h2 : j < d₂
      · exact J.mul_mem_left _ (by simpa using Nat.find_min hb' h2)
      · have h1 : d₁ + d₂ - j < d₁ := by omega
        exact J.mul_mem_right _ (by simpa using Nat.find_min ha' h1)
    have hprod :
        TauCeti.dehomogenize 0 (homogeneousComponent d₁ a) *
          TauCeti.dehomogenize 0 (homogeneousComponent d₂ b) ∈ J := by
      have hsub := J.sub_mem hab_d hrest
      have hcancel : d₁ + d₂ - d₂ = d₁ := Nat.add_sub_cancel d₁ d₂
      simpa [map_mul, hcancel] using hsub
    exact (hJ.mem_or_mem hprod).elim hd₁ hd₂

private lemma isIntegral_proj_quotientGrading_of_isPrime {n : ℕ}
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) ℝ))
    (hP : P.toIdeal.IsPrime) (hX0 : (X 0 : MvPolynomial (Fin (n + 1)) ℝ) ∉ P.toIdeal) :
    IsIntegral (Proj P.quotientGrading) := by
  have : P.toIdeal.IsPrime := hP
  have : IsDomain (MvPolynomial (Fin (n + 1)) ℝ ⧸ P.toIdeal) := Ideal.Quotient.isDomain P.toIdeal
  refine Proj.isIntegral_of_isDomain (𝒜 := P.quotientGrading) ?_
  intro hbot
  have hx0_mem :
      Ideal.Quotient.mk P.toIdeal (X 0) ∈ HomogeneousIdeal.irrelevant P.quotientGrading := by
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact DirectSum.decompose_of_mem_ne P.quotientGrading (P.mk_X_mem_quotientGrading 0)
      (by decide : (1 : ℕ) ≠ 0)
  rw [hbot] at hx0_mem
  have hx0_zero : Ideal.Quotient.mk P.toIdeal (X 0) = 0 := Ideal.mem_bot.mp hx0_mem
  exact hX0 (Ideal.Quotient.eq_zero_iff_mem.mp hx0_zero)

private lemma isIntegral_proj_homogenization_zero {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℝ)}
    (hJ : J.IsPrime) : IsIntegral (Proj (J.homogenization 0).quotientGrading) := by
  refine isIntegral_proj_quotientGrading_of_isPrime (J.homogenization 0)
    (isPrime_homogenization_zero hJ) fun hx0 ↦ ?_
  have hd : TauCeti.dehomogenize 0 (X 0 : MvPolynomial (Fin (n + 1)) ℝ) ∈ J :=
    Ideal.dehomogenize_mem_of_mem_homogenization hx0
  rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same] at hd
  exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J hd isUnit_one)

private lemma isIntegral_projectiveSpace (n : ℕ) : IsIntegral (projectiveSpace ℝ n) := by
  rw [projectiveSpace_def]
  exact isIntegral_proj_quotientGrading_of_isPrime ⊥
    (inferInstance : (⊥ : Ideal (MvPolynomial (Fin (n + 1)) ℝ)).IsPrime) (by
      change (X 0 : MvPolynomial (Fin (n + 1)) ℝ) ∉ (⊥ : Ideal _)
      rw [Ideal.mem_bot]; exact X_ne_zero 0)

private lemma isProjective_proj_quotientGrading {n : ℕ}
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) ℝ)) :
    IsProjective (Proj P.quotientGrading ↘ Spec (.of ℝ)) := by
  have hcomp : projQuotClosedImm P ≫ (projectiveSpace ℝ n ↘ Spec (.of ℝ)) =
      (Proj P.quotientGrading ↘ Spec (.of ℝ)) :=
    CategoryTheory.comp_over (projQuotClosedImm P) (Spec (.of ℝ))
  rw [← hcomp]
  exact IsProjective.comp_closedImmersion (projQuotClosedImm P)
    (projectiveSpace ℝ n ↘ Spec (.of ℝ))

private lemma toProjectiveSpace_universal_eq_id (n : ℕ) :
    (projectiveSpaceTwistingOne ℝ n).toProjectiveSpace ℝ (projectiveSpaceCoordSection ℝ n)
        (isGeneratingSectionFamily_projectiveSpaceCoordSection (R := ℝ) (n := n)) =
      𝟙 (projectiveSpace ℝ n) := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℝ (Fin (n + 1)))
  let UP := symUniversalPair ℝ (Fin (n + 1) → ℝ)
  let L₁ := projectiveSpaceTwistingOne ℝ n
  let L₂ := (UP.pullback e.inv).lineBundle
  have hL : L₁ = L₂ := projectiveSpaceTwistingOne_def (R := ℝ) (n := n)
  let φ : L₁ ≅ L₂ := eqToIso hL
  have hφ : ∀ m : Fin (n + 1) → ℝ,
      φ.hom.hom.app ⊤ ((Pi.basisFun ℝ (Fin (n + 1))).constr ℝ (projectiveSpaceCoordSection ℝ n) m) =
        (UP.pullback e.inv).linearMap m := by
    have hsmul : ∀ (a : Γ(projectiveSpace ℝ n, ⊤)) (s : Γ(L₁.obj, ⊤)),
        φ.hom.hom.app ⊤ (a • s) = a • φ.hom.hom.app ⊤ s := by
      intro a s; cases hL; rfl
    intro m
    rw [← (Pi.basisFun ℝ (Fin (n + 1))).sum_repr m, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, Module.Basis.constr_basis, Pi.basisFun_apply,
      Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      hsmul]
    congr 1
  rw [InvertibleSheaf.toProjectiveSpace_def]
  have h1 := InvertibleSheaf.toProjSym_eq_of_iso (R := ℝ)
    ((L₁.isGeneratingLinearMap_constr_iff ℝ (projectiveSpaceCoordSection ℝ n)).mpr
      (isGeneratingSectionFamily_projectiveSpaceCoordSection (R := ℝ) (n := n)))
    (UP.pullback e.inv).isGeneratingLinearMap φ hφ
  change L₁.toProjSym ℝ ((Pi.basisFun ℝ (Fin (n + 1))).constr ℝ
    (projectiveSpaceCoordSection ℝ n)) _ ≫ e.hom = 𝟙 (projectiveSpace ℝ n)
  rw [h1, InvertibleSheaf.toProjSym_pullback_symUniversalPair, e.inv_hom_id]

private lemma evalSection_appLE {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℝ))]
    [Scheme.Over Y (Spec (.of ℝ))] (f : X ⟶ Y) [f.IsOver (Spec (.of ℝ))]
    (U : Y.Opens) (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ U)
    (p : X.Analytification ℝ) (hpW : ⊤ ≤ p.hom ⁻¹ᵁ W) (s : Γ(Y, U)) :
    p.evalSection W hpW (f.appLE U W hW s) =
      (f.analytificationMap p).evalSection U
        (hpW.trans (Scheme.Hom.preimage_mono p.hom hW)) s := by
  have hp_fU : ⊤ ≤ p.hom ⁻¹ᵁ (f ⁻¹ᵁ U) := hpW.trans (Scheme.Hom.preimage_mono p.hom hW)
  have happ : f.appLE U W hW s = X.presheaf.map (homOfLE hW).op (f.app U s) := rfl
  rw [happ, Scheme.Analytification.evalSection_res hW p hpW hp_fU (f.app U s)]
  exact (Scheme.Hom.evalSection_analytificationMap f p U hp_fU s).symm

private lemma evalSection_congr_point {X : Scheme.{0}} [X.Over (Spec (.of ℝ))]
    {p q : X.Analytification ℝ} (h : p = q) (U : X.Opens)
    (hp : ⊤ ≤ p.hom ⁻¹ᵁ U) (hq : ⊤ ≤ q.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    p.evalSection U hp s = q.evalSection U hq s := by
  subst h; rfl

private lemma eval_chartAnalytificationEquiv_symm_comp_chartIsoSpec {N : ℕ}
    (y : Fin N → ℝ) (a : MvPolynomial (Fin N) ℝ) :
    (Scheme.ΓSpecIso (.of ℝ)).hom
        ((((projectiveSpaceChartAnalytificationEquiv ℝ N 0).symm y).hom ≫
          (projectiveSpaceChartIsoSpec ℝ N 0).hom).appTop ((Scheme.ΓSpecIso _).inv a)) =
      eval y a := by
  let I := (⊥ : HomogeneousIdeal (homogeneousSubmodule (Fin (N + 1)) ℝ))
  let x0 := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (0 : Fin (N + 1)))
  let liftHom : HomogeneousLocalization.Away I.quotientGrading x0 →+* ℝ :=
    HomogeneousLocalization.Away.lift I.quotientGrading
      (quotientEvalRingHom ℝ N ((0 : Fin (N + 1)).insertNth 1 y))
      (isUnit_quotientEvalRingHom_self ℝ N 0 y)
  have hchart :
      ((projectiveSpaceChartAnalytificationEquiv ℝ N 0).symm y).hom ≫
          (projectiveSpaceChartIsoSpec ℝ N 0).hom =
        Spec.map (CommRingCat.ofHom liftHom) ≫
          Spec.map (CommRingCat.ofHom
            (chartAwayEquivMvPolynomial ℝ N 0).symm.toRingEquiv.toRingHom) := by
    let e0 := Proj.basicOpenIsoSpec I.quotientGrading x0
      (I.mk_X_mem_quotientGrading 0) Nat.one_pos
    have h1 :
        ((projectiveSpaceChartAnalytificationEquiv ℝ N 0).symm y).hom =
          Spec.map (CommRingCat.ofHom liftHom) ≫ e0.inv := by
      refine (cancel_mono (Proj.basicOpen I.quotientGrading x0).ι).mp ?_
      rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
      change ((projectiveSpaceChartAnalytificationEquiv ℝ N 0).symm y).hom ≫
        (projectiveSpaceBasicOpen ℝ N 0).ι = _
      rw [← projectiveSpaceChartι_def, ← Scheme.Hom.analytificationMap_hom,
        ← projectiveSpaceChartEmbedding_def, projectiveSpaceChartEmbedding_hom]
    rw [h1, projectiveSpaceChartIsoSpec]
    change (Spec.map (CommRingCat.ofHom liftHom) ≫ e0.inv) ≫
      e0.hom ≫ Spec.map (CommRingCat.ofHom
        (chartAwayEquivMvPolynomial ℝ N 0).symm.toRingEquiv.toRingHom) = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  let φ : MvPolynomial (Fin N) ℝ →+* ℝ :=
    liftHom.comp (chartAwayEquivMvPolynomial ℝ N 0).symm.toRingEquiv.toRingHom
  rw [hchart, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) a
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
  change (Scheme.ΓSpecIso (.of ℝ)).hom
      ((Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso _).inv a)) = eval y a
  rw [← hnat, Iso.inv_hom_id_apply]
  change φ a = eval y a
  have hφ : φ = eval y := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [eval_C]
      change liftHom ((chartAwayEquivMvPolynomial ℝ N 0).symm (C r)) = r
      rw [show (C r : MvPolynomial (Fin N) ℝ) = algebraMap ℝ _ r from rfl, AlgEquiv.commutes]
      have h0 : algebraMap ℝ (HomogeneousLocalization.Away I.quotientGrading x0) r =
          HomogeneousLocalization.Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading 0) 0
            (Ideal.Quotient.mk I.toIdeal (C r)) (by
              simp) := by
        apply (chartAwayEquivMvPolynomial ℝ N 0).injective
        rw [AlgEquiv.commutes, chartAwayEquivMvPolynomial_mk,
          show (C r : MvPolynomial (Fin (N + 1)) ℝ) = algebraMap ℝ _ r from rfl,
          AlgHom.commutes]
      rw [h0, HomogeneousLocalization.Away.lift_mk, pow_zero, inv_one, Units.val_one, mul_one,
        quotientEvalRingHom_mk, aeval_C]
      rfl
    · intro j
      rw [eval_X]
      change liftHom ((chartAwayEquivMvPolynomial ℝ N 0).symm (MvPolynomial.X j)) = y j
      have hj : (chartAwayEquivMvPolynomial ℝ N 0).symm (MvPolynomial.X j) =
          HomogeneousLocalization.Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading 0) 1
            (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j.succ)) (by
              simpa using I.mk_X_mem_quotientGrading j.succ) := by
        apply (chartAwayEquivMvPolynomial ℝ N 0).injective
        rw [AlgEquiv.apply_symm_apply, chartAwayEquivMvPolynomial_mk, TauCeti.dehomogenize_X,
          show j.succ = Fin.succAbove 0 j from rfl, Fin.insertNth_apply_succAbove]
      rw [hj, HomogeneousLocalization.Away.lift_mk, pow_one, quotientEvalRingHom_mk, aeval_X,
        show j.succ = Fin.succAbove 0 j from rfl, Fin.insertNth_apply_succAbove]
      have h1 : (isUnit_quotientEvalRingHom_self ℝ N 0 y).unit.val = 1 := by
        change quotientEvalRingHom ℝ N ((0 : Fin (N + 1)).insertNth 1 y) x0 = 1
        rw [quotientEvalRingHom_mk, aeval_X, Fin.insertNth_apply_same]
      have hinv : ((isUnit_quotientEvalRingHom_self ℝ N 0 y).unit⁻¹ : ℝˣ).val = 1 := by
        have hmul : (isUnit_quotientEvalRingHom_self ℝ N 0 y).unit.val *
            ((isUnit_quotientEvalRingHom_self ℝ N 0 y).unit⁻¹ : ℝˣ).val = 1 := by
          exact_mod_cast Units.mul_inv (isUnit_quotientEvalRingHom_self ℝ N 0 y).unit
        rwa [h1, one_mul] at hmul
      rw [hinv, mul_one]
  exact congrArg (fun f : MvPolynomial (Fin N) ℝ →+* ℝ ↦ f a) hφ

private lemma evalSection_of_resLE_comp_chartIsoSpec {N : ℕ}
    {X : Scheme.{0}} [X.Over (Spec (.of ℝ))]
    (g : X ⟶ projectiveSpace ℝ N) [g.IsOver (Spec (.of ℝ))]
    (W : X.Opens) (hW : W ≤ g ⁻¹ᵁ projectiveSpaceBasicOpen ℝ N 0)
    (ψ : MvPolynomial (Fin N) ℝ →+* Γ(X, W))
    (hspec : g.resLE (projectiveSpaceBasicOpen ℝ N 0) W hW ≫
        (projectiveSpaceChartIsoSpec ℝ N 0).hom =
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ))
    (p : X.Analytification ℝ) (hpW : ⊤ ≤ p.hom ⁻¹ᵁ W) (y : Fin N → ℝ)
    (hy : g.analytificationMap p = projectiveSpaceChartEmbedding ℝ N 0 y)
    (a : MvPolynomial (Fin N) ℝ) :
    p.evalSection W hpW (ψ a) = eval y a := by
  have hpW_mem : p.toScheme ∈ W :=
    Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mp hpW
  obtain ⟨qW, hqW⟩ : p ∈ Set.range (W.ι.analytificationMap (K := ℝ)) := by
    rw [W.ι.range_analytificationMap_of_isOpenImmersion, W.opensRange_ι]
    exact hpW_mem
  have hqW_res :
      qW.hom ≫ g.resLE (projectiveSpaceBasicOpen ℝ N 0) W hW =
        ((projectiveSpaceChartAnalytificationEquiv ℝ N 0).symm y).hom := by
    rw [← cancel_mono (projectiveSpaceBasicOpen ℝ N 0).ι, Category.assoc,
      Scheme.Hom.resLE_comp_ι]
    have hq : qW.hom ≫ W.ι = p.hom := by
      simpa only [Scheme.Hom.analytificationMap_hom] using congrArg Scheme.Analytification.hom hqW
    have hg : p.hom ≫ g = (projectiveSpaceChartEmbedding ℝ N 0 y).hom := by
      simpa only [Scheme.Hom.analytificationMap_hom] using congrArg Scheme.Analytification.hom hy
    rw [← Category.assoc, hq, hg, projectiveSpaceChartEmbedding_def,
      Scheme.Hom.analytificationMap_hom, projectiveSpaceChartι_def]
  have hcomp :
      ((projectiveSpaceChartAnalytificationEquiv ℝ N 0).symm y).hom ≫
          (projectiveSpaceChartIsoSpec ℝ N 0).hom =
        qW.hom ≫ W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) := by
    rw [← hqW_res, Category.assoc, hspec]
  have happ := congrArg
    (fun h : Spec (.of ℝ) ⟶ Spec (.of (MvPolynomial (Fin N) ℝ)) ↦
      (Scheme.ΓSpecIso (.of ℝ)).hom (h.appTop ((Scheme.ΓSpecIso _).inv a))) hcomp
  have hLHS :
      (Scheme.ΓSpecIso (.of ℝ)).hom
          ((((projectiveSpaceChartAnalytificationEquiv ℝ N 0).symm y).hom ≫
            (projectiveSpaceChartIsoSpec ℝ N 0).hom).appTop ((Scheme.ΓSpecIso _).inv a)) =
        eval y a :=
    eval_chartAnalytificationEquiv_symm_comp_chartIsoSpec y a
  have hRHS :
      (Scheme.ΓSpecIso (.of ℝ)).hom
          ((qW.hom ≫ W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)).appTop
            ((Scheme.ΓSpecIso _).inv a)) =
        p.evalSection W hpW (ψ a) := by
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply,
      CategoryTheory.comp_apply]
    have hnat :
        (Spec.map (CommRingCat.ofHom ψ)).appTop ((Scheme.ΓSpecIso _).inv a) =
          (Scheme.ΓSpecIso Γ(X, W)).inv (ψ a) := by
      let ψHom : CommRingCat.of (MvPolynomial (Fin N) ℝ) ⟶ Γ(X, W) := CommRingCat.ofHom ψ
      have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality ψHom) a
      exact h.symm
    rw [hnat, Scheme.Opens.toSpecΓ_appTop, CategoryTheory.comp_apply, Iso.inv_hom_id_apply]
    have htop : (⊤ : (W : Scheme.{0}).Opens) ≤ W.ι ⁻¹ᵁ W := fun x _ ↦ x.property
    have hinv : W.topIso.inv (ψ a) = W.ι.appLE W ⊤ htop (ψ a) := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    rw [hinv, ← Scheme.Analytification.evalTop_apply,
      ← Scheme.Analytification.evalSection_top qW le_rfl]
    have hq_eval := evalSection_appLE W.ι W ⊤ htop qW le_rfl (ψ a)
    exact hq_eval.trans (by cases hqW; rfl)
  rw [← hRHS, ← happ, hLHS]

private lemma evalSection_projectiveSpaceChartHom {n : ℕ}
    (g : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : ⊤ ≤ (projectiveSpaceChartEmbedding ℝ n 0 v).hom ⁻¹ᵁ
      ((projectiveSpaceTwistingOne ℝ n).obj.nonvanishingLocus
        (projectiveSpaceCoordSection ℝ n 0))) :
    (projectiveSpaceChartEmbedding ℝ n 0 v).evalSection
        ((projectiveSpaceTwistingOne ℝ n).obj.nonvanishingLocus
          (projectiveSpaceCoordSection ℝ n 0)) hv
        ((projectiveSpaceTwistingOne ℝ n).projectiveSpaceChartHom ℝ
          (projectiveSpaceCoordSection ℝ n) 0 g) =
      eval v g := by
  let O1 := projectiveSpaceTwistingOne ℝ n
  let Z := projectiveSpaceCoordSection ℝ n
  let U0 := O1.obj.nonvanishingLocus (Z 0)
  let hgen := isGeneratingSectionFamily_projectiveSpaceCoordSection (R := ℝ) (n := n)
  have hres := O1.resLE_toProjectiveSpace_comp_chartIsoSpec (R := ℝ) Z hgen 0
  have hid : O1.toProjectiveSpace ℝ Z hgen = 𝟙 (projectiveSpace ℝ n) :=
    toProjectiveSpace_universal_eq_id n
  exact evalSection_of_resLE_comp_chartIsoSpec (O1.toProjectiveSpace ℝ Z hgen) U0 _
    (O1.projectiveSpaceChartHom ℝ Z 0) hres (projectiveSpaceChartEmbedding ℝ n 0 v) hv v
    (by
      ext
      simp only [Scheme.Hom.analytificationMap_hom, hid, Category.comp_id]) g

private lemma mem_basicOpen_projectiveSpaceChartHom_iff {n : ℕ}
    (g : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    (projectiveSpaceChartEmbedding ℝ n 0 v).toScheme ∈
        (projectiveSpace ℝ n).basicOpen
          ((projectiveSpaceTwistingOne ℝ n).projectiveSpaceChartHom ℝ
            (projectiveSpaceCoordSection ℝ n) 0 g) ↔
      eval v g ≠ 0 := by
  let O1 := projectiveSpaceTwistingOne ℝ n
  let Z := projectiveSpaceCoordSection ℝ n
  let U0 := O1.obj.nonvanishingLocus (Z 0)
  have hmemU0 : (projectiveSpaceChartEmbedding ℝ n 0 v).toScheme ∈ U0 := by
    rw [show U0 = projectiveSpaceBasicOpen ℝ n 0 from
      nonvanishingLocus_projectiveSpaceCoordSection (R := ℝ) (n := n) 0]
    have hr : projectiveSpaceChartEmbedding ℝ n 0 v ∈
        Set.range (projectiveSpaceChartEmbedding ℝ n 0) := ⟨v, rfl⟩
    rwa [range_projectiveSpaceChartEmbedding] at hr
  have hv : ⊤ ≤ (projectiveSpaceChartEmbedding ℝ n 0 v).hom ⁻¹ᵁ U0 :=
    Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hmemU0
  rw [Scheme.Analytification.toScheme_mem_basicOpen_iff (p := _) hv,
    evalSection_projectiveSpaceChartHom g v hv]


private lemma mem_regularLocus_projectiveSpace (n : ℕ) (x : projectiveSpace ℝ n) :
    x ∈ (projectiveSpace ℝ n).regularLocus := by
  have hx_top : x ∈ (⨆ i : Fin (n + 1), projectiveSpaceBasicOpen ℝ n i) := by
    rw [iSup_projectiveSpaceBasicOpen]; trivial
  rw [Opens.mem_iSup] at hx_top
  obtain ⟨i, hxi⟩ := hx_top
  let U : (projectiveSpace ℝ n).Opens := projectiveSpaceBasicOpen ℝ n i
  let e : (U : Scheme.{0}) ≅ Spec (.of (MvPolynomial (Fin n) ℝ)) :=
    projectiveSpaceChartIsoSpec ℝ n i
  let y : (U : Scheme.{0}) := ⟨x, hxi⟩
  let q : PrimeSpectrum (MvPolynomial (Fin n) ℝ) := e.hom y
  have h1 : (projectiveSpace ℝ n).presheaf.stalk x ≃+* (U : Scheme.{0}).presheaf.stalk y :=
    (asIso (U.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have h2 : (Spec (.of (MvPolynomial (Fin n) ℝ))).presheaf.stalk q ≃+*
      (U : Scheme.{0}).presheaf.stalk y :=
    (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  have h3 : Localization.AtPrime q.asIdeal ≃+*
      (Spec (.of (MvPolynomial (Fin n) ℝ))).presheaf.stalk q :=
    (StructureSheaf.stalkIso (MvPolynomial (Fin n) ℝ) q).toRingEquiv
  have : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := inferInstance
  rw [Scheme.mem_regularLocus]
  exact IsRegularLocalRing.of_ringEquiv ((h3.trans h2).trans h1.symm)

end Helpers

/-! ### 2. Real Hironaka Smooth Compactification -/

section SmoothCompactification

@[megatheorem_corollary]
private theorem realSmoothCompactification_fin {n : ℕ} {Y : Set (Fin n → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y) :
    ∃ (m : ℕ) (Ybar U_Y : Set (Fin m → ℝ)),
      IsAlgebraicSet ℝ Ybar ∧ IsCompact Ybar ∧ IsNonsingular ℝ Ybar ∧
        IsZariskiIrreducible Ybar ∧ IsZariskiOpenIn U_Y Ybar ∧ U_Y.Nonempty ∧
        AreBiregularlyIsomorphic Y U_Y := by
  let J : Ideal (MvPolynomial (Fin n) ℝ) := vanishingIdeal ℝ Y
  have hJprime : J.IsPrime := isZariskiIrreducible_iff_vanishingIdeal_isPrime.mp hYirr
  have hZY : zeroLocus ℝ J = Y := by
    simpa [J, zariskiClosure_apply] using isAlgebraicSet_iff_zariskiClosure_eq_self.mp hY
  let P : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) ℝ) := J.homogenization 0
  let X : Scheme.{0} := Proj P.quotientGrading
  have : IsIntegral X := isIntegral_proj_homogenization_zero hJprime
  have : IsProjective (X ↘ Spec (.of ℝ)) := isProjective_proj_quotientGrading P
  have : IsProper (X ↘ Spec (.of ℝ)) := inferInstance
  obtain ⟨X', _, f, _, nb, E, hf_res, hf_tower, hE_nc, -⟩ :=
    AlgebraicGeometry.hironaka_strongResolution ℝ X
  have : IsIntegral X' := IsDesingularization.isIntegral_source f
  have : Smooth (X' ↘ Spec (.of ℝ)) := hE_nc.smooth_over
  have : IsProjective (X' ↘ Spec (.of ℝ)) := hf_tower.isProjective_over
  obtain ⟨M, i', hi'_cl, hi'_over⟩ :=
    exists_closedImmersion_projectiveSpace_of_isProjective (R := ℝ) (X := X')
  let V₀ : X.Opens :=
    Proj.basicOpen P.quotientGrading (Ideal.Quotient.mk P.toIdeal (MvPolynomial.X 0))
  have hreg_open : IsOpen X.regularLocus :=
    Scheme.Hom.isOpen_regularLocus_of_perfectField (X ↘ Spec (.of ℝ))
  let U₀ : X.Opens := ⟨X.regularLocus, hreg_open⟩ ⊓ V₀
  have : IsIso (f ∣_ U₀) := ((isStrongResolution_iff f).mp hf_res).2 U₀ (fun _ hx ↦ hx.1)
  have hU₀_eq_V₀ :
      realProjectiveOpenImage (projQuotClosedImm P) U₀ =
        realProjectiveOpenImage (projQuotClosedImm P) V₀ := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) (fun A hA ↦ ?_)
    · obtain ⟨p, hpU₀, rfl⟩ := mem_realProjectiveOpenImage_iff.mp hA
      exact mem_realProjectiveOpenImage_iff.mpr ⟨p, hpU₀.2, rfl⟩
    · obtain ⟨p, hpV₀, rfl⟩ := mem_realProjectiveOpenImage_iff.mp hA
      refine mem_realProjectiveOpenImage_iff.mpr ⟨p, ⟨?_, hpV₀⟩, rfl⟩
      change p.toScheme ∈ (Proj P.quotientGrading).regularLocus
      rw [toScheme_mem_regularLocus_iff_isRegularLocalRing_projQuotientGrading P 0 p hpV₀]
      have hmapJ := Ideal.map_dehomogenize_homogenization (J := J) (i := (0 : Fin (n + 1)))
      have hA_mem : realProjectivePoint n ((projQuotClosedImm P).analytificationMap p) ∈
          realProjectiveOpenImage (projQuotClosedImm P) V₀ :=
        mem_realProjectiveOpenImage_iff.mpr ⟨p, hpV₀, rfl⟩
      rw [realProjectiveOpenImage_projQuotClosedImm_basicOpen] at hA_mem
      set w : Fin n → ℝ := projMatrixChartBackward n 0
        (realProjectivePoint n ((projQuotClosedImm P).analytificationMap p))
      have hw_mem : w ∈ Y := by
        have hw0 := (mem_projModelZeroLocus_iff_projMatrixChartBackward_mem
          (mem_projModelZeroLocus_iff.mp hA_mem.1).1 hA_mem.2).mp hA_mem.1
        rwa [hmapJ, hZY] at hw0
      rw [hmapJ]
      change IsRegularLocalRing
        (Localization.AtPrime (pointVanishingIdeal (⟨w, hw_mem⟩ : Y).val) ⧸
          (vanishingIdeal ℝ Y).map
            (algebraMap (MvPolynomial (Fin n) ℝ)
              (Localization.AtPrime (pointVanishingIdeal (⟨w, hw_mem⟩ : Y).val))))
      exact isNonsingularAt_iff_isRegularLocalRing_quotient_localization.mp
        (hYns ⟨w, hw_mem⟩)
  have hY_iso_U₀ :
      AreBiregularlyIsomorphic Y (realProjectiveOpenImage (projQuotClosedImm P) U₀) := by
    rw [hU₀_eq_V₀, ← hZY, ← Ideal.map_dehomogenize_homogenization (J := J) (i := 0)]
    exact areBiregularlyIsomorphic_zeroLocus_dehomogenize_realProjectiveOpenImage_basicOpen P 0
  let Z_mat : Set (Fin (M + 1) × Fin (M + 1) → ℝ) := realProjectiveImage i'
  let U_mat : Set (Fin (M + 1) × Fin (M + 1) → ℝ) := realProjectiveOpenImage i' (f ⁻¹ᵁ U₀)
  have hU_iso_U₀ :
      AreBiregularlyIsomorphic U_mat (realProjectiveOpenImage (projQuotClosedImm P) U₀) :=
    areBiregularlyIsomorphic_realProjectiveOpenImage_of_isIso_restrict
      i' (projQuotClosedImm P) f U₀
  have hY_iso_Umat : AreBiregularlyIsomorphic Y U_mat := hY_iso_U₀.trans hU_iso_U₀.symm
  have hUmat_open : IsZariskiOpenIn U_mat Z_mat :=
    isZariskiOpenIn_realProjectiveOpenImage i' (f ⁻¹ᵁ U₀)
  have hUmat_ne : U_mat.Nonempty := hY_iso_Umat.nonempty_iff.mp hYirr.nonempty
  have hZmat_ne : Z_mat.Nonempty := hUmat_ne.mono hUmat_open.subset
  have hZmat_alg : IsAlgebraicSet ℝ Z_mat := isAlgebraicSet_realProjectiveImage i'
  have hZmat_comp : IsCompact Z_mat := isCompact_realProjectiveImage i'
  have hZmat_ns : IsNonsingular ℝ Z_mat := isNonsingular_realProjectiveImage_of_smooth i'
  have hZmat_irr : IsZariskiIrreducible Z_mat :=
    isZariskiIrreducible_realProjectiveImage_of_smooth i' hZmat_ne
  let eFin : Fin (M + 1) × Fin (M + 1) ≃ Fin ((M + 1) * (M + 1)) := finProdFinEquiv
  let Ybar : Set (Fin ((M + 1) * (M + 1)) → ℝ) := (fun x ↦ x ∘ eFin) ⁻¹' Z_mat
  let U_Y : Set (Fin ((M + 1) * (M + 1)) → ℝ) := (fun x ↦ x ∘ eFin) ⁻¹' U_mat
  have hZmat_iso_Ybar : AreBiregularlyIsomorphic Z_mat Ybar :=
    AreBiregularlyIsomorphic.congr_equiv eFin fun A ↦ by
      simp [Ybar, Function.comp_assoc]
  have hUmat_iso_UY : AreBiregularlyIsomorphic U_mat U_Y :=
    AreBiregularlyIsomorphic.congr_equiv eFin fun A ↦ by
      simp [U_Y, Function.comp_assoc]
  exact ⟨(M + 1) * (M + 1), Ybar, U_Y,
    (isAlgebraicSet_preimage_comp_equiv eFin).mpr hZmat_alg,
    isCompact_preimage_comp_equiv eFin hZmat_comp,
    (isNonsingular_preimage_comp_equiv_iff eFin Z_mat).mpr hZmat_ns,
    hZmat_iso_Ybar.isZariskiIrreducible_iff.mp hZmat_irr,
    isZariskiOpenIn_preimage_comp_equiv eFin hUmat_open,
    hUmat_iso_UY.nonempty_iff.mp hUmat_ne,
    hY_iso_Umat.trans hUmat_iso_UY⟩

/-- **Real Hironaka smooth affine compactification** (derived from
`AlgebraicGeometry.hironaka_strongResolution`): for a finite index type `σ` and a nonsingular
Zariski-irreducible real algebraic set `Y : Set (σ → ℝ)`, there exist `m : ℕ`, a compact
nonsingular Zariski-irreducible real algebraic set `Ybar : Set (Fin m → ℝ)`, and a nonempty
Zariski-open subset `U_Y` of `Ybar` biregularly isomorphic to `Y`. -/
@[megatheorem_corollary]
theorem realSmoothCompactification_of_isNonsingular
    {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hYirr : IsZariskiIrreducible Y) (hYns : IsNonsingular ℝ Y) :
    ∃ (m : ℕ) (Ybar U_Y : Set (Fin m → ℝ)),
      IsAlgebraicSet ℝ Ybar ∧ IsCompact Ybar ∧ IsNonsingular ℝ Ybar ∧
        IsZariskiIrreducible Ybar ∧ IsZariskiOpenIn U_Y Ybar ∧ U_Y.Nonempty ∧
        AreBiregularlyIsomorphic Y U_Y := by
  let eσ : σ ≃ Fin (Nat.card σ) := Finite.equivFin σ
  let Y' : Set (Fin (Nat.card σ) → ℝ) := (fun x ↦ x ∘ eσ) ⁻¹' Y
  have hYY' : AreBiregularlyIsomorphic Y Y' :=
    AreBiregularlyIsomorphic.congr_equiv eσ fun x ↦ by
      simp [Y', Function.comp_assoc]
  have hY'alg : IsAlgebraicSet ℝ Y' := (isAlgebraicSet_preimage_comp_equiv eσ).mpr hY
  have hY'irr : IsZariskiIrreducible Y' := hYY'.isZariskiIrreducible_iff.mp hYirr
  have hY'ns : IsNonsingular ℝ Y' := (isNonsingular_preimage_comp_equiv_iff eσ Y).mpr hYns
  obtain ⟨m, Ybar, U_Y, h1, h2, h3, h4, h5, h6, h7⟩ :=
    realSmoothCompactification_fin hY'alg hY'irr hY'ns
  exact ⟨m, Ybar, U_Y, h1, h2, h3, h4, h5, h6, hYY'.trans h7⟩

end SmoothCompactification

/-! ### 3. Real Hironaka Resolution of Indeterminacies of Regular Maps -/

section RegularMapResolution

@[megatheorem_corollary]
private theorem realRegularMapResolution_fin {n N : ℕ} {V : Set (Fin n → ℝ)}
    {Ybar : Set (Fin N → ℝ)} (hV : IsZariskiOpenIn V Set.univ) (hVne : V.Nonempty)
    (hYcomp : IsCompact Ybar) {r : V → Ybar} (hr : IsRegularMap r) :
    ∃ (m : ℕ) (Z W : Set (Fin m → ℝ)) (hW : IsZariskiOpenIn W Z) (e : V ≃ W) (R : Z → Ybar),
      IsRationalVariety Z ∧ IsCompact Z ∧ IsNonsingular ℝ Z ∧
        IsRegularMap e ∧ IsRegularMap e.symm ∧
        IsRegularMap R ∧ ∀ v : V, R (Set.inclusion hW.subset (e v)) = r v := by
  obtain ⟨P, Q, hQ, hr_eq⟩ := hr.exists_common_denominator
  obtain ⟨P_V, hPV⟩ := isZariskiOpenIn_iff_exists_eval_ne_zero.mp hV
  have hPV_iff : ∀ v : Fin n → ℝ, v ∈ V ↔ eval v P_V ≠ 0 := fun v ↦ by
    rw [hPV]; simp
  let d : ℕ := max Q.totalDegree (Finset.univ.sup fun j : Fin N ↦ (P j).totalDegree)
  have hFQ_ex := TauCeti.exists_isHomogeneous_dehomogenize_eq (i := (0 : Fin (n + 1))) (N := d)
    (le_max_left _ _)
  have hFP_ex : ∀ j : Fin N, ∃ q : MvPolynomial (Fin (n + 1)) ℝ,
      q.IsHomogeneous d ∧ TauCeti.dehomogenize 0 q = P j := fun j ↦
    TauCeti.exists_isHomogeneous_dehomogenize_eq (i := (0 : Fin (n + 1))) (N := d)
      ((Finset.le_sup (f := fun j : Fin N ↦ (P j).totalDegree) (Finset.mem_univ j)).trans
        (le_max_right _ _))
  let F : Fin (N + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
    Fin.cases hFQ_ex.choose (fun j ↦ (hFP_ex j).choose)
  have hF_hom : ∀ k : Fin (N + 1), F k ∈ homogeneousSubmodule (Fin (n + 1)) ℝ d := by
    intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · exact (mem_homogeneousSubmodule _ _).mpr hFQ_ex.choose_spec.1
    · exact (mem_homogeneousSubmodule _ _).mpr (hFP_ex j).choose_spec.1
  have hF0_dehom : TauCeti.dehomogenize 0 (F 0) = Q := hFQ_ex.choose_spec.2
  have hFsucc_dehom : ∀ j : Fin N, TauCeti.dehomogenize 0 (F (Fin.succ j)) = P j := fun j ↦
    (hFP_ex j).choose_spec.2
  let O1 := projectiveSpaceTwistingOne ℝ n
  let Zc := projectiveSpaceCoordSection ℝ n
  let Od := O1.npow d
  let F_sec : Fin (N + 1) → Γ(Od.obj, ⊤) := fun k ↦ homogSection ℝ O1 Zc d (F k)
  let I : (projectiveSpace ℝ n).IdealSheafData :=
    ⨆ k : Fin (N + 1), Od.zeroLocusIdealSheaf (F_sec k)
  have hI_compl_ge : Od.obj.nonvanishingLocus (F_sec 0) ≤ I.support.compl := by
    have hle : Od.zeroLocusIdealSheaf (F_sec 0) ≤ I :=
      le_iSup (fun k : Fin (N + 1) ↦ Od.zeroLocusIdealSheaf (F_sec k)) 0
    have hsupp : I.support ≤ (Od.zeroLocusIdealSheaf (F_sec 0)).support :=
      Scheme.IdealSheafData.support_antitone hle
    have hcompl : (Od.zeroLocusIdealSheaf (F_sec 0)).support.compl ≤ I.support.compl :=
      fun _ hx hmem ↦ hx (hsupp hmem)
    rwa [InvertibleSheaf.compl_support_zeroLocusIdealSheaf] at hcompl
  have hU0_eq : O1.obj.nonvanishingLocus (Zc 0) = projectiveSpaceBasicOpen ℝ n 0 :=
    nonvanishingLocus_projectiveSpaceCoordSection (R := ℝ) (n := n) 0
  have hUQ_eq :
      (projectiveSpace ℝ n).basicOpen (O1.projectiveSpaceChartHom ℝ Zc 0 Q) =
        projectiveSpaceBasicOpen ℝ n 0 ⊓ Od.obj.nonvanishingLocus (F_sec 0) := by
    have hU0_d : O1.obj.nonvanishingLocus (Zc 0) ≤
        Od.obj.nonvanishingLocus (O1.npowSection d ⊤ (Zc 0)) :=
      le_nonvanishingLocus_npowSection O1 (Zc 0) le_rfl d
    have hrat :=
      sectionRatio_homogSection_eq_projectiveSpaceChartHom O1 Zc 0 d (F 0) (hF_hom 0) hU0_d
    rw [hF0_dehom] at hrat
    rw [← hrat, Scheme.basicOpen_res, InvertibleSheaf.basicOpen_sectionRatio,
      ← inf_assoc, inf_eq_left.mpr hU0_d, hU0_eq]
  let V_open : (projectiveSpace ℝ n).Opens :=
    (projectiveSpace ℝ n).basicOpen (O1.projectiveSpaceChartHom ℝ Zc 0 P_V)
  let U_Q : (projectiveSpace ℝ n).Opens :=
    projectiveSpaceBasicOpen ℝ n 0 ⊓ Od.obj.nonvanishingLocus (F_sec 0)
  let U_sch : (projectiveSpace ℝ n).Opens := V_open ⊓ U_Q
  have hUsch_le_I : U_sch ≤ I.support.compl :=
    inf_le_right.trans (inf_le_right.trans hI_compl_ge)
  have hUsch_le_b0 : U_sch ≤ projectiveSpaceBasicOpen ℝ n 0 :=
    inf_le_right.trans inf_le_left
  have : IsIntegral (projectiveSpace ℝ n) := isIntegral_projectiveSpace n
  have : IsProjective (projectiveSpace ℝ n ↘ Spec (.of ℝ)) := inferInstance
  have hI_dense : Dense (I.support.compl : Set (projectiveSpace ℝ n)) := by
    refine dense_support_compl_of_ne_bot_of_isIntegral fun hbot ↦ ?_
    obtain ⟨v₀, hv₀⟩ := hVne
    have hmemQ : (projectiveSpaceChartEmbedding ℝ n 0 v₀).toScheme ∈ U_Q := by
      dsimp only [U_Q]
      rw [← hUQ_eq, mem_basicOpen_projectiveSpaceChartHom_iff]
      exact hQ ⟨v₀, hv₀⟩
    have hmemI : (projectiveSpaceChartEmbedding ℝ n 0 v₀).toScheme ∈ I.support.compl :=
      hI_compl_ge hmemQ.2
    rw [hbot, Scheme.IdealSheafData.support_bot] at hmemI
    exact hmemI (Set.mem_univ _)
  have hU_sch_img :
      realProjectiveOpenImage (𝟙 (projectiveSpace ℝ n)) U_sch =
        projMatrixChartForward n 0 '' V := by
    ext A
    rw [mem_realProjectiveOpenImage_iff]
    constructor
    · rintro ⟨p, hpU, rfl⟩
      have hpb0 : p.toScheme ∈ projectiveSpaceBasicOpen ℝ n 0 := hUsch_le_b0 hpU
      have hr : p ∈ Set.range (projectiveSpaceChartEmbedding ℝ n 0) := by
        rwa [range_projectiveSpaceChartEmbedding]
      obtain ⟨v, rfl⟩ := hr
      have hvV : v ∈ V := by
        rw [hPV_iff, ← mem_basicOpen_projectiveSpaceChartHom_iff]
        exact hpU.1
      exact ⟨v, hvV, by rw [Scheme.Hom.analytificationMap_id, realProjectivePoint_chart]⟩
    · rintro ⟨v, hvV, rfl⟩
      refine ⟨projectiveSpaceChartEmbedding ℝ n 0 v, ⟨?_, ?_⟩, ?_⟩
      · exact (mem_basicOpen_projectiveSpaceChartHom_iff P_V v).mpr ((hPV_iff v).mp hvV)
      · change (projectiveSpaceChartEmbedding ℝ n 0 v).toScheme ∈ U_Q
        dsimp only [U_Q]
        rw [← hUQ_eq]
        exact (mem_basicOpen_projectiveSpaceChartHom_iff Q v).mpr (hQ ⟨v, hvV⟩)
      · rw [Scheme.Hom.analytificationMap_id, realProjectivePoint_chart]
  -- Apply Hironaka's characteristic-zero log resolution to `(ℙ^n_ℝ, I)`.
  obtain ⟨Z_sch, _, f, _, nb, E, hf_log, hf_tower, hE_nc, -, -⟩ :=
    AlgebraicGeometry.hironaka_logResolution ℝ (projectiveSpace ℝ n) I hI_dense
  have : IsIntegral Z_sch := IsDesingularization.isIntegral_source f
  have : Smooth (Z_sch ↘ Spec (.of ℝ)) := hE_nc.smooth_over
  have : IsProjective (Z_sch ↘ Spec (.of ℝ)) := hf_tower.isProjective_over
  obtain ⟨M, i, hi_cl, hi_over⟩ :=
    exists_closedImmersion_projectiveSpace_of_isProjective (R := ℝ) (X := Z_sch)
  have : IsIso (f ∣_ U_sch) :=
    (isPrincipalization_iff I f).mp hf_log.toIsPrincipalization |>.2.2 U_sch fun x hx ↦
      ⟨mem_regularLocus_projectiveSpace n x, hUsch_le_I hx⟩
  -- Extend `[F_0 : ... : F_N]` across `f : Z_sch ⟶ ℙ^n_ℝ` via effective Cartier division.
  obtain ⟨Φ, hΦ_over, hΦ_open, hΦ_chart⟩ :=
    exists_morphism_projectiveSpace_of_principalization F d hF_hom f
      hf_log.toIsPrincipalization.isEffectiveCartier_comap
  -- Chart agreement of `Φ` with `r` on every real point over `V`.
  have hΦ_eval : ∀ (p : Z_sch.Analytification ℝ) (v : V),
      f.analytificationMap p = projectiveSpaceChartEmbedding ℝ n 0 v.val →
        Φ.analytificationMap p = projectiveSpaceChartEmbedding ℝ N 0 (r v).val := by
    intro p v hfp
    let W0 : Z_sch.Opens := f ⁻¹ᵁ U_Q
    have hW0_le :
        W0 ≤ f ⁻¹ᵁ (projectiveSpaceBasicOpen ℝ n 0 ⊓ Od.obj.nonvanishingLocus (F_sec 0)) :=
      le_rfl
    have hW0_Phi : W0 ≤ Φ ⁻¹ᵁ projectiveSpaceBasicOpen ℝ N 0 :=
      (Scheme.Hom.preimage_mono f inf_le_right).trans (hΦ_open 0).1
    have hW0_i : W0 ≤ f ⁻¹ᵁ O1.obj.nonvanishingLocus (Zc 0) := by
      rw [hU0_eq]; exact Scheme.Hom.preimage_mono f inf_le_left
    obtain ⟨u0, ψ, hψ_spec, hψ_C, hu0_eq, hψ_X⟩ := hΦ_chart 0 0 W0 hW0_le hW0_Phi hW0_i
    have hp_W0 : p.toScheme ∈ W0 := by
      change f.base p.toScheme ∈ U_Q
      dsimp only [U_Q]
      rw [← Scheme.Analytification.toScheme_analytificationMap f p, hfp, ← hUQ_eq,
        mem_basicOpen_projectiveSpaceChartHom_iff]
      exact hQ v
    have hpW0 : ⊤ ≤ p.hom ⁻¹ᵁ W0 :=
      Scheme.Analytification.top_le_preimage_iff_toScheme_mem.mpr hp_W0
    have hΦp_b0 : (Φ.analytificationMap p).toScheme ∈ projectiveSpaceBasicOpen ℝ N 0 := by
      rw [Scheme.Analytification.toScheme_analytificationMap]
      exact hW0_Phi hp_W0
    obtain ⟨y, hy⟩ : Φ.analytificationMap p ∈ Set.range (projectiveSpaceChartEmbedding ℝ N 0) := by
      rwa [range_projectiveSpaceChartEmbedding]
    have heval_appLE : ∀ g : MvPolynomial (Fin n) ℝ,
        p.evalSection W0 hpW0
            (f.appLE (O1.obj.nonvanishingLocus (Zc 0)) W0 hW0_i
              (O1.projectiveSpaceChartHom ℝ Zc 0 g)) =
          eval v.val g := fun g ↦ by
      rw [evalSection_appLE f (O1.obj.nonvanishingLocus (Zc 0)) W0 hW0_i p hpW0]
      have hv_U0 : ⊤ ≤ (projectiveSpaceChartEmbedding ℝ n 0 v.val).hom ⁻¹ᵁ
          (O1.obj.nonvanishingLocus (Zc 0)) := by
        rw [← hfp]
        exact hpW0.trans (Scheme.Hom.preimage_mono p.hom hW0_i)
      rw [evalSection_congr_point hfp (O1.obj.nonvanishingLocus (Zc 0)) _ hv_U0,
        evalSection_projectiveSpaceChartHom]
    have hy_eq : y = (r v).val := by
      ext j
      have hyj : p.evalSection W0 hpW0 (ψ (X j)) = y j := by
        simpa [eval_X] using evalSection_of_resLE_comp_chartIsoSpec Φ W0 hW0_Phi ψ hψ_spec p hpW0
          y hy.symm (X j)
      have hmul := congrArg (p.evalSection W0 hpW0) (hψ_X j).2
      rw [map_mul, hyj, hu0_eq, hF0_dehom, Fin.succAbove_zero, hFsucc_dehom,
        heval_appLE Q, heval_appLE (P j)] at hmul
      rw [hr_eq v j, eq_div_iff (hQ v)]
      exact hmul
    rw [← hy, hy_eq]
  -- Assemble the matrix-model variety `Z_mat`, open `W_mat`, equiv `e_mat`, and map `R_mat`.
  let Z_mat : Set (Fin (M + 1) × Fin (M + 1) → ℝ) := realProjectiveImage i
  let W_mat : Set (Fin (M + 1) × Fin (M + 1) → ℝ) := realProjectiveOpenImage i (f ⁻¹ᵁ U_sch)
  have hW_mat : IsZariskiOpenIn W_mat Z_mat :=
    isZariskiOpenIn_realProjectiveOpenImage i (f ⁻¹ᵁ U_sch)
  let e_VU : V ≃ realProjectiveOpenImage (𝟙 (projectiveSpace ℝ n)) U_sch :=
    { toFun := fun v ↦ ⟨projMatrixChartForward n 0 v.val, by rw [hU_sch_img]; exact ⟨v.val,
        v.property, rfl⟩⟩
      invFun := fun A ↦ ⟨projMatrixChartBackward n 0 A.val, by
        obtain ⟨v, hv, hvA⟩ := (Set.ext_iff.mp hU_sch_img A.val).mp A.property
        rw [← hvA, projMatrixChartBackward_projMatrixChartForward]; exact hv⟩
      left_inv := fun v ↦ Subtype.ext (projMatrixChartBackward_projMatrixChartForward n 0 v.val)
      right_inv := fun A ↦ by
        obtain ⟨v, _, hvA⟩ := (Set.ext_iff.mp hU_sch_img A.val).mp A.property
        exact Subtype.ext (by
          dsimp only
          rw [← hvA, projMatrixChartBackward_projMatrixChartForward]) }
  have he_VU_reg : IsRegularMap e_VU :=
    isRegularMap_projMatrixChartForward_subset 0 (fun v hv ↦ by
      rw [hU_sch_img]; exact ⟨v, hv, rfl⟩)
  have he_VU_symm_reg : IsRegularMap e_VU.symm := by
    have hdiag : ∀ A ∈ realProjectiveOpenImage (𝟙 (projectiveSpace ℝ n)) U_sch, A (0, 0) ≠ 0 := by
      intro A hA
      rw [hU_sch_img] at hA; obtain ⟨v, _, rfl⟩ := hA
      exact (projMatrixChartForward_mem n 0 v).2
    exact isRegularMap_projMatrixChartBackward_subset 0 hdiag (fun A hA ↦ by
      rw [hU_sch_img] at hA; obtain ⟨v, hv, rfl⟩ := hA
      rwa [projMatrixChartBackward_projMatrixChartForward])
  let e_WU : W_mat ≃ realProjectiveOpenImage (𝟙 (projectiveSpace ℝ n)) U_sch :=
    realProjectiveOpenEquivOfIsIsoRestrict i (𝟙 (projectiveSpace ℝ n)) f U_sch
  have he_WU_reg : IsRegularMap e_WU :=
    isRegularMap_realProjectiveOpenEquivOfIsIsoRestrict i (𝟙 (projectiveSpace ℝ n)) f U_sch
  have he_WU_symm_reg : IsRegularMap e_WU.symm :=
    isRegularMap_realProjectiveOpenEquivOfIsIsoRestrict_symm i (𝟙 (projectiveSpace ℝ n)) f U_sch
  let e_mat : V ≃ W_mat := e_VU.trans e_WU.symm
  have he_mat_reg : IsRegularMap e_mat := he_WU_symm_reg.comp he_VU_reg
  have he_mat_symm_reg : IsRegularMap e_mat.symm := he_VU_symm_reg.comp he_WU_reg
  have hW_mat_ne : W_mat.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hVne
    exact ⟨(e_mat ⟨v₀, hv₀⟩).val, (e_mat ⟨v₀, hv₀⟩).property⟩
  have hZ_mat_ne : Z_mat.Nonempty := hW_mat_ne.mono hW_mat.subset
  have hZ_mat_alg : IsAlgebraicSet ℝ Z_mat := isAlgebraicSet_realProjectiveImage i
  have hZ_mat_comp : IsCompact Z_mat := isCompact_realProjectiveImage i
  have hZ_mat_ns : IsNonsingular ℝ Z_mat := isNonsingular_realProjectiveImage_of_smooth i
  have hZ_mat_irr : IsZariskiIrreducible Z_mat :=
    isZariskiIrreducible_realProjectiveImage_of_smooth i hZ_mat_ne
  have hZ_mat_rat : IsRationalVariety Z_mat :=
    ⟨hZ_mat_alg, hZ_mat_irr, n, W_mat, V, hW_mat, hW_mat_ne, hV, hVne,
      ⟨e_mat.symm, e_mat, he_mat_symm_reg, he_mat_reg,
        funext e_mat.apply_symm_apply, funext e_mat.symm_apply_apply⟩⟩
  let R_proj : Z_mat → projMatrixModel N := realProjectiveMap i Φ
  have hR_proj_reg : IsRegularMap R_proj := isRegularMap_realProjectiveMap i Φ
  have hR_proj_W : ∀ v : V,
      (R_proj (Set.inclusion hW_mat.subset (e_mat v))).val =
          projMatrixChartForward N 0 (r v).val := by
    intro v
    obtain ⟨p, hpU, hpw⟩ := mem_realProjectiveOpenImage_iff.mp (e_mat v).property
    have hfp : f.analytificationMap p = projectiveSpaceChartEmbedding ℝ n 0 v.val := by
      have h1 : (e_WU ⟨realProjectivePoint M (i.analytificationMap p),
          by rw [hpw]; exact (e_mat v).property⟩).val =
          realProjectivePoint n (f.analytificationMap p) := by
        simpa [e_WU, Scheme.Hom.analytificationMap_id] using
          realProjectiveOpenEquivOfIsIsoRestrict_apply_val i (𝟙 (projectiveSpace ℝ n)) f U_sch
            p hpU (by rw [hpw]; exact (e_mat v).property)
      have h2 : (e_WU ⟨realProjectivePoint M (i.analytificationMap p),
          by rw [hpw]; exact (e_mat v).property⟩).val = projMatrixChartForward n 0 v.val := by
        have hsub : (⟨realProjectivePoint M (i.analytificationMap p),
            by rw [hpw]; exact (e_mat v).property⟩ : W_mat) = e_mat v := Subtype.ext hpw
        rw [hsub]
        change (e_WU (e_WU.symm (e_VU v))).val = _
        rw [e_WU.apply_symm_apply]
        rfl
      apply realProjectivePoint_injective n
      rw [← h1, h2, realProjectivePoint_chart]
    have hΦp : Φ.analytificationMap p = projectiveSpaceChartEmbedding ℝ N 0 (r v).val :=
      hΦ_eval p v hfp
    have hsub : Set.inclusion hW_mat.subset (e_mat v) =
        ⟨realProjectivePoint M (i.analytificationMap p),
          by rw [hpw]; exact hW_mat.subset (e_mat v).property⟩ := Subtype.ext hpw.symm
    rw [hsub]
    change (realProjectiveMap i Φ ⟨realProjectivePoint M (i.analytificationMap p), _⟩).val = _
    rw [realProjectiveMap_apply, ← realProjectivePoint_def, hΦp, realProjectivePoint_chart]
  -- Compactness of `projMatrixChartForward N 0 '' Ybar` + density of `W_mat` in `Z_mat`
  -- forces `R_proj` to land globally inside `projMatrixChartForward N 0 '' Ybar`.
  let Ybar₀ : Set (Fin (N + 1) × Fin (N + 1) → ℝ) := projMatrixChartForward N 0 '' Ybar
  have hYbar₀_closed : IsClosed Ybar₀ := by
    have hreg_fwd := isRegularMap_projMatrixChartForward_subset (M := N) 0
      (S := Set.univ) (T := Set.univ) (fun _ _ ↦ Set.mem_univ _)
    have hcont_fwd : Continuous (projMatrixChartForward N 0) :=
      continuous_subtypeVal.comp
        (hreg_fwd.continuous.comp (continuous_id.subtype_mk (fun _ ↦ Set.mem_univ _)))
    exact (hYcomp.image hcont_fwd).isClosed
  have hR_proj_mem : ∀ z : Z_mat, (R_proj z).val ∈ Ybar₀ := by
    have hdense : Dense (Subtype.val ⁻¹' W_mat : Set Z_mat) :=
      IsNonsingular.dense_of_isZariskiOpenIn hZ_mat_alg hZ_mat_irr hZ_mat_ns hW_mat hW_mat_ne
    have hcont : Continuous (fun z : Z_mat ↦ (R_proj z).val) :=
      continuous_subtypeVal.comp hR_proj_reg.continuous
    have hsub_W :
        (Subtype.val ⁻¹' W_mat : Set Z_mat) ⊆ (fun z : Z_mat ↦ (R_proj z).val) ⁻¹' Ybar₀ := by
      intro z hz
      let v : V := e_mat.symm ⟨z.val, hz⟩
      have hz_eq : z = Set.inclusion hW_mat.subset (e_mat v) := by
        apply Subtype.ext
        change z.val = (e_mat (e_mat.symm ⟨z.val, hz⟩)).val
        rw [e_mat.apply_symm_apply]
      rw [Set.mem_preimage, hz_eq, hR_proj_W v]
      exact ⟨(r v).val, (r v).property, rfl⟩
    have hclosed_pre : IsClosed ((fun z : Z_mat ↦ (R_proj z).val) ⁻¹' Ybar₀) :=
      hYbar₀_closed.preimage hcont
    have huniv : ((fun z : Z_mat ↦ (R_proj z).val) ⁻¹' Ybar₀) = Set.univ :=
      Set.eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_minimal hsub_W hclosed_pre)
    intro z
    exact (Set.eq_univ_iff_forall.mp huniv) z
  let R_mat : Z_mat → Ybar := fun z ↦
    ⟨projMatrixChartBackward N 0 (R_proj z).val, by
      obtain ⟨y, hy, hyR⟩ := hR_proj_mem z
      rw [← hyR, projMatrixChartBackward_projMatrixChartForward]; exact hy⟩
  have hR_mat_reg : IsRegularMap R_mat := by
    let T_im : Set (Fin (N + 1) × Fin (N + 1) → ℝ) := Ybar₀
    have hdiag : ∀ A ∈ T_im, A (0, 0) ≠ 0 := by
      rintro A ⟨y, _, rfl⟩
      exact (projMatrixChartForward_mem N 0 y).2
    let R_to_T : Z_mat → T_im := fun z ↦ ⟨(R_proj z).val, hR_proj_mem z⟩
    have hR_to_T_reg : IsRegularMap R_to_T := hR_proj_reg
    have hback_reg : IsRegularMap (fun A : T_im ↦
        (⟨projMatrixChartBackward N 0 A.val, by
          obtain ⟨y, hy, hyA⟩ := A.property
          rw [← hyA, projMatrixChartBackward_projMatrixChartForward]; exact hy⟩ : Ybar)) :=
      isRegularMap_projMatrixChartBackward_subset 0 hdiag (fun A hA ↦ by
        obtain ⟨y, hy, rfl⟩ := hA
        rwa [projMatrixChartBackward_projMatrixChartForward])
    exact hback_reg.comp hR_to_T_reg
  have hR_mat_W : ∀ v : V, R_mat (Set.inclusion hW_mat.subset (e_mat v)) = r v := fun v ↦
    Subtype.ext (by
      change projMatrixChartBackward N 0
        (R_proj (Set.inclusion hW_mat.subset (e_mat v))).val = (r v).val
      rw [hR_proj_W v, projMatrixChartBackward_projMatrixChartForward])
  -- Reindex `Fin (M + 1) × Fin (M + 1)` to `Fin ((M + 1) * (M + 1))`.
  let eFin : Fin (M + 1) × Fin (M + 1) ≃ Fin ((M + 1) * (M + 1)) := finProdFinEquiv
  let Z : Set (Fin ((M + 1) * (M + 1)) → ℝ) := (fun x ↦ x ∘ eFin) ⁻¹' Z_mat
  let W : Set (Fin ((M + 1) * (M + 1)) → ℝ) := (fun x ↦ x ∘ eFin) ⁻¹' W_mat
  have hW : IsZariskiOpenIn W Z := isZariskiOpenIn_preimage_comp_equiv eFin hW_mat
  let e_ZW : Z_mat ≃ Z :=
    { toFun := fun z ↦ ⟨z.val ∘ eFin.symm, by simp [Z, Function.comp_assoc, z.property]⟩
      invFun := fun z ↦ ⟨z.val ∘ eFin, z.property⟩
      left_inv := fun z ↦ Subtype.ext (funext fun p ↦ by simp)
      right_inv := fun z ↦ Subtype.ext (funext fun k ↦ by simp) }
  let e_WW : W_mat ≃ W :=
    { toFun := fun w ↦ ⟨w.val ∘ eFin.symm, by simp [W, Function.comp_assoc, w.property]⟩
      invFun := fun w ↦ ⟨w.val ∘ eFin, w.property⟩
      left_inv := fun w ↦ Subtype.ext (funext fun p ↦ by simp)
      right_inv := fun w ↦ Subtype.ext (funext fun k ↦ by simp) }
  have he_WW_reg : IsRegularMap e_WW := fun k ↦ IsRegularFunction.coord (eFin.symm k)
  have he_WW_symm_reg : IsRegularMap e_WW.symm := fun p ↦ IsRegularFunction.coord (eFin p)
  have he_ZW_symm_reg : IsRegularMap e_ZW.symm := fun p ↦ IsRegularFunction.coord (eFin p)
  have hZ_iso : AreBiregularlyIsomorphic Z_mat Z :=
    AreBiregularlyIsomorphic.congr_equiv eFin fun A ↦ by simp [Z, Function.comp_assoc]
  let e : V ≃ W := e_mat.trans e_WW
  let R : Z → Ybar := R_mat ∘ e_ZW.symm
  exact ⟨(M + 1) * (M + 1), Z, W, hW, e, R,
    hZ_mat_rat.of_areBiregularlyIsomorphic
      ((isAlgebraicSet_preimage_comp_equiv eFin).mpr hZ_mat_alg) hZ_iso,
    isCompact_preimage_comp_equiv eFin hZ_mat_comp,
    (isNonsingular_preimage_comp_equiv_iff eFin Z_mat).mpr hZ_mat_ns,
    he_WW_reg.comp he_mat_reg,
    he_mat_symm_reg.comp he_WW_symm_reg,
    hR_mat_reg.comp he_ZW_symm_reg,
    fun v ↦ by
      have harg : e_ZW.symm (Set.inclusion hW.subset (e v)) =
          Set.inclusion hW_mat.subset (e_mat v) :=
        Subtype.ext (funext fun p ↦ by simp [e, e_ZW, e_WW])
      exact (congrArg R_mat harg).trans (hR_mat_W v)⟩

/-- **Real Hironaka resolution of indeterminacies of regular maps** (derived from
`AlgebraicGeometry.hironaka_logResolution`): for a finite index type `τ`, a nonempty Zariski-open
subset `V ⊆ Fin n → ℝ`, a compact subset `Ybar ⊆ τ → ℝ`, and a regular map `r : V → Ybar`, there
exist `m : ℕ`, a compact nonsingular rational variety `Z : Set (Fin m → ℝ)`, a Zariski-open subset
`W` of `Z`, a biregular equivalence `e : V ≃ W`, and a global regular map `R : Z → Ybar` extending
`r` along `e`. -/
@[megatheorem_corollary]
theorem realRegularMapResolution_of_isCompact
    {τ : Type*} [Finite τ] {n : ℕ} {V : Set (Fin n → ℝ)} {Ybar : Set (τ → ℝ)}
    (hV : IsZariskiOpenIn V Set.univ) (hVne : V.Nonempty)
    (hYcomp : IsCompact Ybar) {r : V → Ybar} (hr : IsRegularMap r) :
    ∃ (m : ℕ) (Z W : Set (Fin m → ℝ)) (hW : IsZariskiOpenIn W Z) (e : V ≃ W) (R : Z → Ybar),
      IsRationalVariety Z ∧ IsCompact Z ∧ IsNonsingular ℝ Z ∧
        IsRegularMap e ∧ IsRegularMap e.symm ∧
        IsRegularMap R ∧ ∀ v : V, R (Set.inclusion hW.subset (e v)) = r v := by
  let eτ : τ ≃ Fin (Nat.card τ) := Finite.equivFin τ
  let Ybar' : Set (Fin (Nat.card τ) → ℝ) := (fun x ↦ x ∘ eτ) ⁻¹' Ybar
  let toY' : Ybar → Ybar' :=
      fun y ↦ ⟨y.val ∘ eτ.symm, by simp [Ybar', Function.comp_assoc, y.property]⟩
  let fromY' : Ybar' → Ybar := fun y ↦ ⟨y.val ∘ eτ, y.property⟩
  have htoY'_reg : IsRegularMap toY' := fun k ↦ IsRegularFunction.coord (eτ.symm k)
  have hfromY'_reg : IsRegularMap fromY' := fun t ↦ IsRegularFunction.coord (eτ t)
  have hY'comp : IsCompact Ybar' := isCompact_preimage_comp_equiv eτ hYcomp
  obtain ⟨m, Z, W, hW, e, R', hZrat, hZcomp, hZns, he, he_symm, hR', hcomm⟩ :=
    realRegularMapResolution_fin hV hVne hY'comp (htoY'_reg.comp hr)
  exact ⟨m, Z, W, hW, e, fromY' ∘ R', hZrat, hZcomp, hZns, he, he_symm, hfromY'_reg.comp hR',
    fun v ↦ by
      rw [Function.comp_apply, hcomm v]
      exact Subtype.ext (funext fun t ↦ by simp [fromY', toY'])⟩

end RegularMapResolution

end MvPolynomial
