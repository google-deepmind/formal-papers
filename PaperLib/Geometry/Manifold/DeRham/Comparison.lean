/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.CompactFiniteDimensional
public import PaperLib.Geometry.Manifold.DeRham.DisjointUnion
public import PaperLib.Geometry.Manifold.DeRham.SmoothSingularComparison
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Betti
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Map
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Theorem
import PaperLib.Geometry.Manifold.DeRham.OpenCoverBootstrap
import PaperLib.Geometry.Manifold.DeRham.SmoothSmallChains
import PaperLib.Geometry.Manifold.DeRham.SmoothSingularHomotopy
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.Limit
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# De Rham's Theorem

This module proves de Rham's theorem under standard Lean axioms: for every Hausdorff, σ-compact,
finite-dimensional `C^∞` manifold `M` (possibly with boundary or corners) and every degree `k : ℕ`,
integration of differential forms over smooth singular simplices followed by the inverse of the
smooth-singular comparison isomorphism defines a natural `ℝ`-linear isomorphism
`H^k_dR(M) ≃ₗ[ℝ] H^k_sing(M; ℝ)` commuting with Mayer–Vietoris connecting morphisms.

## Main declarations

* `Manifold.DeRham.deRhamSingularMap`, `Manifold.DeRham.deRhamSingularMap_def`,
  `Manifold.DeRham.deRhamSingularMap_apply`: the de Rham comparison homomorphism
  `H^k_dR(M) →ₗ[ℝ] H^k_sing(M; ℝ)`.
* `Manifold.DeRham.deRhamSingularMap_naturality`: naturality under smooth maps.
* `Manifold.DeRham.deRhamSingularMap_mayerVietorisδ`: compatibility with the de Rham and
  singular cohomology Mayer–Vietoris connecting morphisms.
* `Manifold.DeRham.bijective_deRhamSingularMap`, `Manifold.DeRham.deRhamCohomologyEquivSingular`,
  `Manifold.DeRham.deRhamCohomologyEquivSingular_apply`: de Rham's theorem establishing that
  `deRhamSingularMap` is a linear isomorphism.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Set Function Topology TopologicalSpace Simplicial Opposite
open scoped Manifold ContDiff

namespace Manifold.DeRham

open TauCeti

/-! ### Comparison homomorphism, naturality, and Mayer–Vietoris compatibility -/

private lemma smoothSingularSubcomplexMap_congr {E H E' H' M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] {f g : M → N} (h : f = g)
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g) :
    smoothSingularSubcomplexMap f hf = smoothSingularSubcomplexMap g hg := by
  subst h; rfl

section ComparisonMap

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **De Rham comparison homomorphism.** The `ℝ`-linear map from degree-`k` de Rham cohomology to
degree-`k` real singular cohomology obtained by composing smooth-simplex integration with the
inverse of Lee's smooth-singular comparison isomorphism. -/
def deRhamSingularMap {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (k : ℕ) :
    deRhamCohomology I M k →ₗ[ℝ]
      (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k :=
  (smoothSingularCohomologyIso (I := I) M (ModuleCat.of ℝ ℝ) ℝ
    (ModuleCat.of ℝ ℝ) k).inv.hom.comp (TauCeti.deRhamCohomology.integration I M k)

/-- Unapplied unfolding of `deRhamSingularMap`. -/
theorem deRhamSingularMap_def {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (k : ℕ) :
    deRhamSingularMap I (M := M) k =
      (smoothSingularCohomologyIso (I := I) M (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ) k).inv.hom.comp (TauCeti.deRhamCohomology.integration I M k) := by
  dsimp only [deRhamSingularMap]

/-- Elementwise formula for `deRhamSingularMap`. -/
theorem deRhamSingularMap_apply {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (k : ℕ)
    (c : deRhamCohomology I M k) :
    deRhamSingularMap I (M := M) k c =
      (smoothSingularCohomologyIso (I := I) M (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ) k).inv (TauCeti.deRhamCohomology.integration I M k c) := by
  dsimp only [deRhamSingularMap]
  rfl

/-- **Naturality of the de Rham comparison homomorphism** with respect to `C^∞` maps. -/
theorem deRhamSingularMap_naturality {E' H' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    (J : ModelWithCorners ℝ E' H') {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (k : ℕ) (c : deRhamCohomology J N k) :
    deRhamSingularMap I (M := M) k (deRhamCohomology.map f hf k c) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
        (TopCat.ofHom ⟨f, hf.continuous⟩) k).hom (deRhamSingularMap J (M := N) k c) := by
  rw [deRhamSingularMap_apply, deRhamSingularMap_apply, deRhamCohomology.integration_naturality]
  exact ConcreteCategory.congr_hom
    (smoothSingularCohomologyIso_inv_naturality I J (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) hf k)
    (deRhamCohomology.integration J N k c)

/-- **Compatibility with the Mayer–Vietoris connecting morphism.** For an open cover
`U ⊔ V = ⊤` of `M`, `deRhamSingularMap` intertwines the de Rham Mayer–Vietoris connecting
homomorphism with the singular cohomology Mayer–Vietoris connecting homomorphism. -/
theorem deRhamSingularMap_mayerVietorisδ {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (U V : Opens M) (hUV : U ⊔ V = ⊤)
    [SigmaCompactSpace ↥(U ⊓ V)] (k : ℕ) (c : deRhamCohomology I ↥(U ⊓ V) k) :
    deRhamSingularMap I (M := M) (k + 1)
        (deRhamCohomology.map (Diffeomorph.ofTop (U ⊔ V) hUV).symm
          (Diffeomorph.ofTop (U ⊔ V) hUV).symm.contMDiff (k + 1)
          (deRhamCohomology.mayerVietorisδ I U V k c)) =
      (TopCat.singularCohomologyMayerVietorisδ (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
        (X := TopCat.of M) U.isOpen V.isOpen
        (by rw [← Opens.coe_sup, hUV, Opens.coe_top] : (U : Set M) ∪ (V : Set M) = Set.univ)
        k (k + 1) rfl).hom
        (deRhamSingularMap I (M := ↥(U ⊓ V)) k c) := by
  let Φ := Diffeomorph.ofTop (I := I) (n := ∞) (U ⊔ V) hUV
  have hUV' : (U : Set M) ∪ (V : Set M) = Set.univ := by
    rw [← Opens.coe_sup, hUV, Opens.coe_top]
  have : Mono (smoothSingularSubcomplexMap (I := I) (J := I)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U))) :=
    mono_smoothSingularSubcomplexMap_of_injective _ (Set.inclusion_injective _)
  let sqS := isPushout_smoothSingularSubcomplex_inter_small (I := I) U V
  let ιSmall := smoothSmallSingularSubcomplexι (I := I) (M := M) ![(U : Set M), (V : Set M)]
  let φTop := smoothSingularSubcomplexMap (I := I) (J := I) Φ.symm Φ.symm.contMDiff
  have hS₁ : (mayerVietorisShortComplex I U V).ShortExact :=
    mayerVietorisShortComplex_shortExact (I := I) U V
  let hS₂ :=
    SSet.shortExact_mayerVietorisCochainShortComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) sqS
  have hU_incl :
      toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          (Matrix.cons_val_zero (U : Set M) ![(V : Set M)]).superset ≫
        (ιSmall ≫ φTop) =
      smoothSingularSubcomplexMap (I := I) (J := I)
        (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
        (contMDiff_inclusion (le_sup_left : U ≤ U ⊔ V)) := by
    rw [← Category.assoc, toSmoothSmallSingularSubcomplex_homOfLE,
      ← smoothSingularSubcomplexMap_comp]
    have hfun : (Φ.symm ∘ Subtype.val : ↥U → ↥(U ⊔ V)) =
        Opens.inclusion (le_sup_left : U ≤ U ⊔ V) :=
      funext fun x ↦ Subtype.ext (Diffeomorph.coe_ofTop_symm_apply x.val)
    exact smoothSingularSubcomplexMap_congr hfun _ _
  have hV_incl :
      toSmoothSmallSingularSubcomplex (I := I) ![(U : Set M), (V : Set M)]
          ((Matrix.cons_val_one (U : Set M) ![(V : Set M)]).trans
            (Matrix.cons_val_zero (V : Set M) ![])).superset ≫
        (ιSmall ≫ φTop) =
      smoothSingularSubcomplexMap (I := I) (J := I)
        (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
        (contMDiff_inclusion (le_sup_right : V ≤ U ⊔ V)) := by
    rw [← Category.assoc, toSmoothSmallSingularSubcomplex_homOfLE,
      ← smoothSingularSubcomplexMap_comp]
    have hfun : (Φ.symm ∘ Subtype.val : ↥V → ↥(U ⊔ V)) =
        Opens.inclusion (le_sup_right : V ≤ U ⊔ V) :=
      funext fun x ↦ Subtype.ext (Diffeomorph.coe_ofTop_symm_apply x.val)
    exact smoothSingularSubcomplexMap_congr hfun _ _
  have hcomm₁₂ :
      (deRhamIntegration I ↥(U ⊔ V) ≫ SSet.cochainComplexMap (ιSmall ≫ φTop)) ≫
        (SSet.mayerVietorisCochainShortComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
          sqS.toCommSq).f =
      biprod.lift
          (deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (le_sup_left : U ≤ U ⊔ V)) (contMDiff_inclusion _))
          (deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (le_sup_right : V ≤ U ⊔ V)) (contMDiff_inclusion _)) ≫
        biprod.map (deRhamIntegration I ↥U) (deRhamIntegration I ↥V) := by
    apply biprod.hom_ext
    · dsimp only
      simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
        ← SSet.cochainComplexMap_comp, hU_incl]
      exact (deRhamIntegration_naturality I ↥U (contMDiff_inclusion _)).symm
    · dsimp only
      simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        ← SSet.cochainComplexMap_comp, hV_incl]
      exact (deRhamIntegration_naturality I ↥V (contMDiff_inclusion _)).symm
  have hcomm₂₃ :
      biprod.map (deRhamIntegration I ↥U) (deRhamIntegration I ↥V) ≫
        (SSet.mayerVietorisCochainShortComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
          sqS.toCommSq).g =
      biprod.desc
          (deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _))
          (-deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _)) ≫
        deRhamIntegration I ↥(U ⊓ V) := by
    apply biprod.hom_ext'
    · dsimp only
      simp only [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc,
        deRhamIntegration_naturality]
    · dsimp only
      simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc,
        Preadditive.neg_comp, Preadditive.comp_neg, deRhamIntegration_naturality]
  let ψ : mayerVietorisShortComplex I U V ⟶
      SSet.mayerVietorisCochainShortComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
        sqS.toCommSq :=
    { τ₁ := deRhamIntegration I ↥(U ⊔ V) ≫ SSet.cochainComplexMap (ιSmall ≫ φTop)
      τ₂ := biprod.map (deRhamIntegration I ↥U) (deRhamIntegration I ↥V)
      τ₃ := deRhamIntegration I ↥(U ⊓ V)
      comm₁₂ := by rw [mayerVietorisShortComplex_f]; exact hcomm₁₂
      comm₂₃ := by rw [mayerVietorisShortComplex_g]; exact hcomm₂₃ }
  have hnat :
      HomologicalComplex.homologyMap
          (deRhamIntegration I ↥(U ⊔ V) ≫ SSet.cochainComplexMap (ιSmall ≫ φTop)) (k + 1)
          ((hS₁.δ k (k + 1) rfl) c) =
        (hS₂.δ k (k + 1) rfl)
          (HomologicalComplex.homologyMap (deRhamIntegration I ↥(U ⊓ V)) k c) :=
    ConcreteCategory.congr_hom
      (HomologicalComplex.HomologySequence.δ_naturality ψ hS₁ hS₂ k (k + 1) rfl) c
  let eSm := smoothSmallSingularCohomologyIso (I := I) (M := M) (ModuleCat.of ℝ ℝ)
    ![(U : Set M), (V : Set M)] (U.isOpen.vecCons V.isOpen)
    (((U : Set M).iUnion_vecCons_pair V).trans hUV') ℝ (ModuleCat.of ℝ ℝ) (k + 1)
  let eCmp := smoothSingularCohomologyIso (I := I) M (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
    (k + 1)
  apply (ModuleCat.mono_iff_injective eCmp.hom).mp inferInstance
  apply (ModuleCat.mono_iff_injective eSm.hom).mp inferInstance
  have hRHS :
      eSm.hom (eCmp.hom ((TopCat.singularCohomologyMayerVietorisδ (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ) (X := TopCat.of M) U.isOpen V.isOpen hUV' k (k + 1) rfl).hom
          (deRhamSingularMap I (M := ↥(U ⊓ V)) k c))) =
        (SSet.mayerVietorisCochainδ (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) sqS k (k + 1) rfl)
          (TauCeti.deRhamCohomology.integration I ↥(U ⊓ V) k c) := by
    have hsm_ι :
        ιSmall ≫ (smoothSingularSubcomplex I M).ι =
          smoothSmallSingularToSmallSingular (I := I) ![(U : Set M), (V : Set M)] ≫
            ((TopCat.of M).smallSingularSubcomplex ![(U : Set M), (V : Set M)]).ι :=
      rfl
    have he_comp :
        eCmp.hom ≫ eSm.hom =
          HomologicalComplex.homologyMap
              (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
                ((TopCat.of M).smallSingularSubcomplex ![(U : Set M), (V : Set M)]).ι) (k + 1) ≫
            HomologicalComplex.homologyMap
              (SSet.cochainComplexMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
                (smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)])) (k + 1) := by
      dsimp only [eCmp, eSm]
      rw [smoothSingularCohomologyIso_hom, smoothSmallSingularCohomologyIso_hom,
        ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        ← SSet.cochainComplexMap_comp, ← SSet.cochainComplexMap_comp, hsm_ι]
    have hsq1 :
        smoothSingularSubcomplexMap (I := I) (J := I)
            (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
            (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U)) ≫
          (smoothSingularSubcomplex I ↥U).ι =
        (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
          TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_left (s := (U : Set M)) (t := (V : Set M))))) :=
      smoothSingularSubcomplexMap_ι _
    have hsq2 :
        smoothSingularSubcomplexMap (I := I) (J := I)
            (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
            (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)) ≫
          (smoothSingularSubcomplex I ↥V).ι =
        (smoothSingularSubcomplex I ↥(U ⊓ V)).ι ≫
          TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_right (s := (U : Set M)) (t := (V : Set M))))) :=
      smoothSingularSubcomplexMap_ι _
    have hnat_sq := SSet.mayerVietorisCochainδ_naturality (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
      (smoothSingularSubcomplex I ↥(U ⊓ V)).ι
      (smoothSingularSubcomplex I ↥U).ι
      (smoothSingularSubcomplex I ↥V).ι
      (smoothSmallSingularToSmallSingular ![(U : Set M), (V : Set M)])
      sqS (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex
        (X := TopCat.of M) (U : Set M) (V : Set M))
      hsq1 hsq2 (toSmoothSmallSingularSubcomplex_comp_toSmall _ _)
      (toSmoothSmallSingularSubcomplex_comp_toSmall _ _) k (k + 1) rfl
    have hcomp :
        TopCat.singularCohomologyMayerVietorisδ (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
            (X := TopCat.of M) U.isOpen V.isOpen hUV' k (k + 1) rfl ≫
          eCmp.hom ≫ eSm.hom =
        (smoothSingularCohomologyIso I ↥(U ⊓ V) (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k).hom ≫
          SSet.mayerVietorisCochainδ (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) sqS k (k + 1) rfl := by
      rw [he_comp, TopCat.singularCohomologyMayerVietorisδ_comp_homologyMap_assoc
          (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) U.isOpen V.isOpen hUV' k (k + 1) rfl,
        hnat_sq, smoothSingularCohomologyIso_hom]
    have hpt := ConcreteCategory.congr_hom hcomp (deRhamSingularMap I (M := ↥(U ⊓ V)) k c)
    simp only [ConcreteCategory.comp_apply] at hpt
    rw [deRhamSingularMap_apply, Iso.inv_hom_id_apply] at hpt
    exact hpt
  have hLHS :
      eSm.hom (eCmp.hom (deRhamSingularMap I (M := M) (k + 1)
          (deRhamCohomology.map Φ.symm Φ.symm.contMDiff (k + 1)
            (deRhamCohomology.mayerVietorisδ I U V k c)))) =
        HomologicalComplex.homologyMap
            (deRhamIntegration I ↥(U ⊔ V) ≫ SSet.cochainComplexMap (ιSmall ≫ φTop)) (k + 1)
            ((hS₁.δ k (k + 1) rfl) c) := by
    have hδ : (hS₁.δ k (k + 1) rfl) c = deRhamCohomology.mayerVietorisδ I U V k c :=
      (congrArg (fun f ↦ f.hom c)
        (TauCeti.deRhamCohomology.ofHom_mayerVietorisδ (I := I) U V k)).symm
    have hτ₁ :
        HomologicalComplex.homologyMap
            (deRhamIntegration I ↥(U ⊔ V) ≫ SSet.cochainComplexMap (ιSmall ≫ φTop)) (k + 1) =
          ModuleCat.ofHom (TauCeti.deRhamCohomology.integration I ↥(U ⊔ V) (k + 1)) ≫
            HomologicalComplex.homologyMap (SSet.cochainComplexMap φTop) (k + 1) ≫
              HomologicalComplex.homologyMap (SSet.cochainComplexMap ιSmall) (k + 1) := by
      rw [HomologicalComplex.homologyMap_comp,
        TauCeti.deRhamCohomology.homologyMap_deRhamIntegration,
        SSet.cochainComplexMap_comp, HomologicalComplex.homologyMap_comp]
    have hτ₁_c := ConcreteCategory.congr_hom hτ₁ ((hS₁.δ k (k + 1) rfl) c)
    rw [hτ₁_c, hδ, deRhamSingularMap_apply, Iso.inv_hom_id_apply,
      deRhamCohomology.integration_naturality]
    dsimp only [eSm]
    rw [smoothSmallSingularCohomologyIso_hom]
    rfl
  have hτ₃ :
      (HomologicalComplex.homologyMap (deRhamIntegration I ↥(U ⊓ V)) k) c =
        TauCeti.deRhamCohomology.integration I ↥(U ⊓ V) k c := by
    rw [TauCeti.deRhamCohomology.homologyMap_deRhamIntegration]
    rfl
  rw [hLHS, hRHS, hnat, hτ₃,
    SSet.mayerVietorisCochainδ_def (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) sqS k (k + 1) rfl]

end ComparisonMap

/-! ### Open-cover bootstrap proof of de Rham's theorem -/

section BootstrapProof

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

private lemma bijective_deRhamSingularMap_of_isEmpty {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [IsEmpty M]
    (k : ℕ) : Function.Bijective (deRhamSingularMap I (M := M) k) := by
  have : Subsingleton (deRhamCohomology I M k) := ⟨fun a b ↦ by
    obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k a
    obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I k b
    congr 1; exact Subtype.ext (Subtype.ext (funext fun x ↦ IsEmpty.elim inferInstance x))⟩
  have : Subsingleton ((TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
      (ModuleCat.of ℝ ℝ) k) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
        (TopCat.of M) k)
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

private lemma bijective_deRhamSingularMap_of_diffeomorph {M N : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    (Φ : M ≃ₘ⟮I, I⟯ N) (k : ℕ)
    (hN : Function.Bijective (deRhamSingularMap I (M := N) k)) :
    Function.Bijective (deRhamSingularMap I (M := M) k) := by
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let g := deRhamCohomology.equivOfDiffeomorph Φ k
  let s₁ := TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
    (TopCat.ofHom ⟨Φ, Φ.continuous⟩) k
  let s₂ := TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
    (TopCat.ofHom ⟨Φ.symm, Φ.symm.continuous⟩) k
  have hs₁₂ : s₁ ≫ s₂ = 𝟙 _ := by
    have hcomp : TopCat.ofHom ⟨Φ.symm, Φ.symm.continuous⟩ ≫
        TopCat.ofHom ⟨Φ, Φ.continuous⟩ = 𝟙 _ := by
      ext x; exact Φ.apply_symm_apply x
    rw [← TopCat.singularCohomologyMap_comp, hcomp, TopCat.singularCohomologyMap_id]
  have hs₂₁ : s₂ ≫ s₁ = 𝟙 _ := by
    have hcomp : TopCat.ofHom ⟨Φ, Φ.continuous⟩ ≫
        TopCat.ofHom ⟨Φ.symm, Φ.symm.continuous⟩ = 𝟙 _ := by
      ext x; exact Φ.symm_apply_apply x
    rw [← TopCat.singularCohomologyMap_comp, hcomp, TopCat.singularCohomologyMap_id]
  have hs₁_bi : Function.Bijective s₁.hom :=
    ⟨fun a b hab ↦ by
      have h1 : (s₁ ≫ s₂).hom a = (s₁ ≫ s₂).hom b := congrArg s₂.hom hab
      simpa [hs₁₂] using h1,
     fun y ↦ ⟨s₂.hom y, by
       have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hs₂₁) y
       simpa using h2⟩⟩
  have hcomp :
      (deRhamSingularMap I (M := M) k : deRhamCohomology I M k →
          (TopCat.of M).singularCohomology R₀ ℝ R₀ k) =
        s₁.hom ∘ deRhamSingularMap I (M := N) k ∘ g.symm := by
    funext c
    conv_lhs => rw [← g.apply_symm_apply c]
    dsimp only [Function.comp_def, g]
    rw [deRhamCohomology.equivOfDiffeomorph_apply]
    exact deRhamSingularMap_naturality I I Φ.contMDiff k (g.symm c)
  rw [hcomp]
  exact hs₁_bi.comp (hN.comp g.symm.bijective)

omit [FiniteDimensional ℝ E] in
private lemma contractibleSpace_of_convex (V : Opens H) (hV : Convex ℝ (I '' (V : Set H)))
    (v₀ : V) : ContractibleSpace ↥V := by
  have hmem (t : unitInterval) (x : ↥V) :
      I.symm ((1 - (t : ℝ)) • I x.val + (t : ℝ) • I v₀.val) ∈ (V : Set H) := by
    rcases hV (mem_image_of_mem I x.property) (mem_image_of_mem I v₀.property)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ)) with ⟨y, hyV, hy⟩
    rwa [← hy, I.left_inv]
  refine (contractible_iff_id_nullhomotopic ↥V).mpr ⟨v₀, ⟨{
    toFun := fun p ↦ ⟨I.symm ((1 - (p.1 : ℝ)) • I p.2.val + (p.1 : ℝ) • I v₀.val), hmem p.1 p.2⟩
    continuous_toFun := Continuous.subtype_mk
      (I.continuous_symm.comp
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
          (I.continuous.comp (continuous_subtypeVal.comp continuous_snd))).add
          ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)))
      (fun p ↦ hmem p.1 p.2)
    map_zero_left := fun x ↦ Subtype.ext (by simp [I.left_inv])
    map_one_left := fun x ↦ Subtype.ext (by simp [I.left_inv]) }⟩⟩

private lemma bijective_of_linearEquiv_real {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (eA : A ≃ₗ[ℝ] ℝ) (eB : B ≃ₗ[ℝ] ℝ) (T : A →ₗ[ℝ] B)
    (hT : T (eA.symm 1) ≠ 0) : Function.Bijective T := by
  set u : ℝ := eB (T (eA.symm 1))
  have hu : u ≠ 0 := fun h ↦ hT (eB.injective (h.trans (map_zero eB).symm))
  have hval (z : A) : eB (T z) = eA z * u := by
    conv_lhs => rw [← eA.symm_apply_apply z, ← mul_one (eA z), ← smul_eq_mul]
    rw [map_smul, map_smul, map_smul, smul_eq_mul]
  refine ⟨fun x y hxy ↦ eA.injective (mul_right_cancel₀ hu ?_),
    fun b ↦ ⟨eA.symm (u⁻¹ * eB b), eB.injective ?_⟩⟩
  · rw [← hval x, ← hval y, hxy]
  · rw [hval, LinearEquiv.apply_symm_apply, mul_right_comm, inv_mul_cancel₀ hu, one_mul]

private lemma bijective_deRhamSingularMap_of_convex (V : Opens H)
    (hV : Convex ℝ (I '' (V : Set H))) (k : ℕ)
    [T2Space H] [SigmaCompactSpace H] :
    let _ := sigmaCompactSpace_opens I V
    Function.Bijective (deRhamSingularMap I (M := ↥V) k) := by
  let _ := sigmaCompactSpace_opens I V
  by_cases hne : Nonempty ↥V
  · obtain ⟨v₀⟩ := hne
    have : ContractibleSpace ↥V := contractibleSpace_of_convex I V hV v₀
    let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
    cases k with
    | succ k =>
      have : Subsingleton (deRhamCohomology I ↥V (k + 1)) :=
        deRhamCohomology_convex_subsingleton_succ V hV k
      have : Subsingleton ((TopCat.of ↥V).singularCohomology R₀ ℝ R₀ (k + 1)) :=
        ModuleCat.subsingleton_of_isZero
          (TauCeti.isZero_singularCohomology_of_contractibleSpace R₀ ℝ R₀ (TopCat.of ↥V)
            (Nat.succ_ne_zero k))
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    | zero =>
      have : PreconnectedSpace ↥V := preconnectedSpace_of_convex V hV
      let eA : deRhamCohomology I ↥V 0 ≃ₗ[ℝ] ℝ :=
        (LinearEquiv.ofBijective (deRhamCohomology.const I ↥V)
          ⟨deRhamCohomology.const_injective,
            fun c ↦ (deRhamCohomology.exists_eq_const c).imp fun _ h ↦ h.symm⟩).symm
      obtain ⟨hEq⟩ := ContractibleSpace.hequiv_unit ↥V
      have : IsIso (TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
          (TopCat.ofHom hEq.toFun) 0) :=
        ContinuousMap.HomotopyEquiv.isIso_singularCohomologyMap hEq R₀ ℝ R₀ 0
      let eEnd : (R₀ ⟶ R₀) ≃ₗ[ℝ] ℝ :=
        { toFun := fun f ↦ f.hom (1 : ℝ)
          invFun := fun r ↦ ModuleCat.ofHom (r • LinearMap.id)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun f ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
            change f.hom 1 • x = f.hom x
            rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one])
          right_inv := fun r ↦ mul_one r }
      let eB : (TopCat.of ↥V).singularCohomology R₀ ℝ R₀ 0 ≃ₗ[ℝ] ℝ :=
        ((asIso (TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
            (TopCat.ofHom hEq.toFun) 0)).symm ≪≫
          TauCeti.singularCohomologyPointZeroIso R₀ ℝ R₀ (TopCat.of Unit)).toLinearEquiv.trans
          eEnd
      refine bijective_of_linearEquiv_real eA eB (deRhamSingularMap I (M := ↥V) 0) ?_
      have heA1 : eA.symm 1 = deRhamCohomology.const I ↥V 1 := rfl
      rw [heA1]
      intro hzero
      rw [deRhamSingularMap_apply, deRhamCohomology.const_eq_mk,
        deRhamCohomology.integration_mk] at hzero
      have hint0 := (ModuleCat.mono_iff_injective (smoothSingularCohomologyIso (I := I) ↥V R₀ ℝ R₀
        0).inv).mp inferInstance (hzero.trans (map_zero _).symm)
      have hcyc0 := HomologicalComplex.moduleCat_eq_zero_of_homologyπ_eq_zero
        (K := ((smoothSingularSubcomplex I ↥V : SSet).chainComplex R₀).linearYonedaObj ℝ R₀)
        (n := 0) (by simp) _ hint0
      have hiCyc0 := congrArg ((((smoothSingularSubcomplex I ↥V : SSet).chainComplex
        R₀).linearYonedaObj ℝ R₀).iCycles 0) hcyc0
      rw [iCycles_integrationCocycle, map_zero] at hiCyc0
      let σ : SmoothSimplex I ↥V 0 :=
        SmoothSimplex.mk (ContinuousMap.const _ v₀)
          ((contMDiff_const (c := v₀)).contMDiffOn.contMDiffOnSubset Filter.univ_mem)
      have h1 := deRhamIntegration_f_inv_apply_one (I := I) (M := ↥V) σ
      rw [deRhamIntegration_f_inv_apply] at h1
      have hform :
          (((closedFormsZeroEquiv I ↥V).symm (LocallyConstant.const ↥V 1)).val.val :
            RoughForm I ↥V ℝ 0) =
            (SmoothForm.ofFunction (ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) 1)).val := by
        rw [coe_closedFormsZeroEquiv_symm_apply, SmoothForm.coe_ofFunction]
        rfl
      rw [← hform] at h1
      have h0 :
          (integrationCochain
              (((closedFormsZeroEquiv I ↥V).symm (LocallyConstant.const ↥V 1)).val.val)).hom
            (((smoothSingularSubcomplex I ↥V : SSet).ιChainComplex (R := R₀) σ).hom 1) = 0 := by
        rw [hiCyc0]
        rfl
      exact one_ne_zero (h1.symm.trans h0)
  · have : IsEmpty ↥V := not_nonempty_iff.mp hne
    exact bijective_deRhamSingularMap_of_isEmpty I k

omit [FiniteDimensional ℝ E] in
private lemma deRhamCohomology_map_congr {M M' : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
    {f g : M → M'} (h : f = g) (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g) (k : ℕ) :
    deRhamCohomology.map f hf k = deRhamCohomology.map g hg k := by
  subst h; rfl

private lemma singularMV_fromBiprod_apply {M : Type} [TopologicalSpace M] (U V : Opens M) (n : ℕ)
    (x : (TopCat.of (U : Set M)).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n)
    (y : (TopCat.of (V : Set M)).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n) :
    (TopCat.singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
        (X := TopCat.of M) (U : Set M) (V : Set M) n).hom
      ((ModuleCat.biprodIsoProd
          ((TopCat.of (U : Set M)).singularCohomology
            (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n)
          ((TopCat.of (V : Set M)).singularCohomology
            (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) n)).inv
        (x, y)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_left (s := (U : Set M)) (t := (V : Set M))))) n).hom x -
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℝ ℝ) (k := ℝ) (M := ModuleCat.of ℝ ℝ)
          (TopCat.ofHom (ContinuousMap.inclusion
            (Set.inter_subset_right (s := (U : Set M)) (t := (V : Set M))))) n).hom y := by
  let R₀ := ModuleCat.of ℝ ℝ
  let A_s := (TopCat.of (U : Set M)).singularCohomology R₀ ℝ R₀ n
  let B_s := (TopCat.of (V : Set M)).singularCohomology R₀ ℝ R₀ n
  have hsplit : (x, y) = LinearMap.inl ℝ A_s B_s x + LinearMap.inr ℝ A_s B_s y := by
    ext <;> simp
  have hinv_inl :
      (ModuleCat.biprodIsoProd A_s B_s).inv (LinearMap.inl ℝ A_s B_s x) =
        (biprod.inl : A_s ⟶ A_s ⊞ B_s) x := by
    change (ModuleCat.biprodIsoProd A_s B_s).inv ((ModuleCat.ofHom (LinearMap.inl ℝ A_s B_s)) x) = _
    rw [← ModuleCat.inl_comp_biprodIsoProd_hom, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  have hinv_inr :
      (ModuleCat.biprodIsoProd A_s B_s).inv (LinearMap.inr ℝ A_s B_s y) =
        (biprod.inr : B_s ⟶ A_s ⊞ B_s) y := by
    change (ModuleCat.biprodIsoProd A_s B_s).inv ((ModuleCat.ofHom (LinearMap.inr ℝ A_s B_s)) y) = _
    rw [← ModuleCat.inr_comp_biprodIsoProd_hom, ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  dsimp only [A_s, B_s, R₀] at hinv_inl hinv_inr ⊢
  have h_inl := ConcreteCategory.congr_hom
    (TopCat.inl_singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
      (X := TopCat.of M) (U : Set M) (V : Set M) n) x
  have h_inr := ConcreteCategory.congr_hom
    (TopCat.inr_singularCohomologyMayerVietorisFromBiprod (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)
      (X := TopCat.of M) (U : Set M) (V : Set M) n) y
  simp only [ConcreteCategory.comp_apply] at h_inl h_inr
  rw [hsplit, map_add, hinv_inl, hinv_inr, map_add, h_inl, h_inr, sub_eq_add_neg]
  rfl

private lemma bijective_deRhamSingularMap_of_union {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (hU : let _ := sigmaCompactSpace_opens I U
      ∀ k, Function.Bijective (deRhamSingularMap I (M := ↥U) k))
    (hV : let _ := sigmaCompactSpace_opens I V
      ∀ k, Function.Bijective (deRhamSingularMap I (M := ↥V) k))
    (hUV_bi : let _ := sigmaCompactSpace_opens I (U ⊓ V)
      ∀ k, Function.Bijective (deRhamSingularMap I (M := ↥(U ⊓ V)) k)) :
    ∀ k, Function.Bijective (deRhamSingularMap I (M := M) k) := by
  let _ := sigmaCompactSpace_opens I U
  let _ := sigmaCompactSpace_opens I V
  let _ := sigmaCompactSpace_opens I (U ⊓ V)
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let Φ := Diffeomorph.ofTop (I := I) (n := ∞) (U ⊔ V) hUV
  have hUV' : (U : Set M) ∪ (V : Set M) = Set.univ := by
    rw [← Opens.coe_sup, hUV, Opens.coe_top]
  let dTo (n : ℕ) :
      deRhamCohomology I M n →ₗ[ℝ] deRhamCohomology I ↥U n × deRhamCohomology I ↥V n :=
    (deRhamCohomology.map (Subtype.val : U → M) contMDiff_subtypeVal n).prod
      (deRhamCohomology.map (Subtype.val : V → M) contMDiff_subtypeVal n)
  let dFrom (n : ℕ) :
      deRhamCohomology I ↥U n × deRhamCohomology I ↥V n →ₗ[ℝ]
        deRhamCohomology I ↥(U ⊓ V) n :=
    (deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion _) n).coprod
      (-deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion _) n)
  let dδ (n : ℕ) : deRhamCohomology I ↥(U ⊓ V) n →ₗ[ℝ] deRhamCohomology I M (n + 1) :=
    (deRhamCohomology.map Φ.symm Φ.symm.contMDiff (n + 1)).comp
      (deRhamCohomology.mayerVietorisδ I U V n)
  let sTo (n : ℕ) :
      (TopCat.of M).singularCohomology R₀ ℝ R₀ n →ₗ[ℝ]
        (TopCat.of ↥U).singularCohomology R₀ ℝ R₀ n ×
          (TopCat.of ↥V).singularCohomology R₀ ℝ R₀ n :=
    ((ModuleCat.biprodIsoProd ((TopCat.of ↥U).singularCohomology R₀ ℝ R₀ n)
      ((TopCat.of ↥V).singularCohomology R₀ ℝ R₀ n)).hom.hom).comp
      (TopCat.singularCohomologyMayerVietorisToBiprod R₀ ℝ R₀ (X := TopCat.of M)
        (U : Set M) (V : Set M) n).hom
  let sFrom (n : ℕ) :
      (TopCat.of ↥U).singularCohomology R₀ ℝ R₀ n ×
          (TopCat.of ↥V).singularCohomology R₀ ℝ R₀ n →ₗ[ℝ]
        (TopCat.of ↥(U ⊓ V)).singularCohomology R₀ ℝ R₀ n :=
    (TopCat.singularCohomologyMayerVietorisFromBiprod R₀ ℝ R₀ (X := TopCat.of M)
      (U : Set M) (V : Set M) n).hom.comp
      ((ModuleCat.biprodIsoProd ((TopCat.of ↥U).singularCohomology R₀ ℝ R₀ n)
        ((TopCat.of ↥V).singularCohomology R₀ ℝ R₀ n)).inv.hom)
  let sδ (n : ℕ) :
      (TopCat.of ↥(U ⊓ V)).singularCohomology R₀ ℝ R₀ n →ₗ[ℝ]
        (TopCat.of M).singularCohomology R₀ ℝ R₀ (n + 1) :=
    (TopCat.singularCohomologyMayerVietorisδ R₀ ℝ R₀ (X := TopCat.of M)
      U.isOpen V.isOpen hUV' n (n + 1) rfl).hom
  let iM (n : ℕ) := deRhamSingularMap I (M := M) n
  let iUV (n : ℕ) := (deRhamSingularMap I (M := ↥U) n).prodMap
    (deRhamSingularMap I (M := ↥V) n)
  let iCap (n : ℕ) := deRhamSingularMap I (M := ↥(U ⊓ V)) n
  have hdTo_eq (n : ℕ) :
      dTo n =
        ((deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
            (contMDiff_inclusion _) n).prod
          (deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
            (contMDiff_inclusion _) n)).comp
          (deRhamCohomology.equivOfDiffeomorph Φ n).toLinearMap := by
    ext c
    · change deRhamCohomology.map Subtype.val contMDiff_subtypeVal n c =
        deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
          (contMDiff_inclusion _) n (deRhamCohomology.equivOfDiffeomorph Φ n c)
      rw [deRhamCohomology.equivOfDiffeomorph_apply, ← LinearMap.comp_apply,
        ← deRhamCohomology.map_comp]
      exact LinearMap.congr_fun
        (deRhamCohomology_map_congr I (by rw [Diffeomorph.coe_ofTop]; rfl) _ _ n) c
    · change deRhamCohomology.map Subtype.val contMDiff_subtypeVal n c =
        deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
          (contMDiff_inclusion _) n (deRhamCohomology.equivOfDiffeomorph Φ n c)
      rw [deRhamCohomology.equivOfDiffeomorph_apply, ← LinearMap.comp_apply,
        ← deRhamCohomology.map_comp]
      exact LinearMap.congr_fun
        (deRhamCohomology_map_congr I (by rw [Diffeomorph.coe_ofTop]; rfl) _ _ n) c
  have hd_inj0 : Function.Injective (dTo 0) := by
    rw [hdTo_eq 0]
    exact (mayerVietoris_injective_zero I U V).comp
      (deRhamCohomology.equivOfDiffeomorph Φ 0).injective
  have hd_ex1 (n : ℕ) : Function.Exact (dδ n) (dTo (n + 1)) := by
    intro x
    rw [hdTo_eq (n + 1)]
    have hex := ((mayerVietoris_longExact I U V n).1
      (deRhamCohomology.equivOfDiffeomorph Φ (n + 1) x))
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := hex.mp hx
      refine ⟨z, ?_⟩
      dsimp only [dδ, LinearMap.comp_apply]
      rw [← deRhamCohomology.equivOfDiffeomorph_symm_apply Φ (n + 1), hz,
        LinearEquiv.symm_apply_apply]
    · rintro ⟨z, rfl⟩
      refine hex.mpr ⟨z, ?_⟩
      dsimp only [dδ, LinearMap.comp_apply]
      rw [← deRhamCohomology.equivOfDiffeomorph_symm_apply Φ (n + 1), LinearEquiv.apply_symm_apply]
  have hd_ex2 (n : ℕ) : Function.Exact (dTo n) (dFrom n) := by
    intro p
    rw [hdTo_eq n]
    have hex := (mayerVietoris_longExact I U V n).2.1 p
    refine hex.trans ⟨fun ⟨y, hy⟩ ↦ ⟨(deRhamCohomology.equivOfDiffeomorph Φ n).symm y, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨deRhamCohomology.equivOfDiffeomorph Φ n x, hx⟩⟩
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rwa [LinearEquiv.apply_symm_apply]
  have hd_ex3 (n : ℕ) : Function.Exact (dFrom n) (dδ n) := by
    intro z
    have hex := (mayerVietoris_longExact I U V n).2.2 z
    refine Iff.trans ?_ hex
    dsimp only [dδ, LinearMap.comp_apply]
    rw [← deRhamCohomology.equivOfDiffeomorph_symm_apply Φ (n + 1)]
    exact (deRhamCohomology.equivOfDiffeomorph Φ (n + 1)).symm.map_eq_zero_iff
  have hs_inj0 : Function.Injective (sTo 0) := by
    have : Mono (TopCat.singularCohomologyMayerVietorisToBiprod R₀ ℝ R₀ (X := TopCat.of M)
        (U : Set M) (V : Set M) 0) :=
      TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero R₀ ℝ R₀ (X := TopCat.of M)
        U.isOpen V.isOpen hUV'
    exact (ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective.comp
      ((ModuleCat.mono_iff_injective _).mp this)
  have hs_ex1 (n : ℕ) : Function.Exact (sδ n) (sTo (n + 1)) := by
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.singularCohomologyMayerVietoris_exact₁ R₀ ℝ R₀ (X := TopCat.of M)
        U.isOpen V.isOpen hUV' n (n + 1) rfl)
    intro x
    have hex' := hex x
    constructor
    · intro hx
      exact hex'.mp ((ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective
        (hx.trans (map_zero _).symm))
    · rintro ⟨z, rfl⟩
      change (ModuleCat.biprodIsoProd _ _).hom
        ((TopCat.singularCohomologyMayerVietorisToBiprod R₀ ℝ R₀ (X := TopCat.of M)
          (U : Set M) (V : Set M) (n + 1)).hom (sδ n z)) = 0
      rw [hex'.mpr ⟨z, rfl⟩, map_zero]
  have hs_ex2 (n : ℕ) : Function.Exact (sTo n) (sFrom n) := by
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.singularCohomologyMayerVietoris_exact₂ R₀ ℝ R₀ (X := TopCat.of M)
        U.isOpen V.isOpen hUV' n)
    intro p
    let eBip := (ModuleCat.biprodIsoProd
      ((TopCat.of ↥U).singularCohomology R₀ ℝ R₀ n)
      ((TopCat.of ↥V).singularCohomology R₀ ℝ R₀ n)).toLinearEquiv
    have hex' := hex (eBip.symm p)
    refine hex'.trans ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, eBip.injective ?_⟩⟩
    · change eBip ((TopCat.singularCohomologyMayerVietorisToBiprod R₀ ℝ R₀ (X := TopCat.of M)
          (U : Set M) (V : Set M) n) y) = p
      rw [hy, LinearEquiv.apply_symm_apply]
    · rw [LinearEquiv.apply_symm_apply]
      exact hy
  have hs_ex3 (n : ℕ) : Function.Exact (sFrom n) (sδ n) := by
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (TopCat.singularCohomologyMayerVietoris_exact₃ R₀ ℝ R₀ (X := TopCat.of M)
        U.isOpen V.isOpen hUV' n (n + 1) rfl)
    intro z
    let eBip := (ModuleCat.biprodIsoProd
      ((TopCat.of ↥U).singularCohomology R₀ ℝ R₀ n)
      ((TopCat.of ↥V).singularCohomology R₀ ℝ R₀ n)).toLinearEquiv
    refine (hex z).trans ⟨fun ⟨q, hq⟩ ↦ ⟨eBip q, ?_⟩,
      fun ⟨p, hp⟩ ↦ ⟨eBip.symm p, hp⟩⟩
    change (TopCat.singularCohomologyMayerVietorisFromBiprod R₀ ℝ R₀ (X := TopCat.of M)
      (U : Set M) (V : Set M) n) (eBip.symm (eBip q)) = z
    rw [LinearEquiv.symm_apply_apply, hq]
  have hcTo (n : ℕ) : (sTo n).comp (iM n) = (iUV n).comp (dTo n) := by
    ext c
    · change ((TopCat.singularCohomologyMayerVietorisToBiprod R₀ ℝ R₀ (X := TopCat.of M)
          (U : Set M) (V : Set M) n ≫ biprod.fst) (iM n c)) =
        deRhamSingularMap I (M := ↥U) n
          (deRhamCohomology.map Subtype.val contMDiff_subtypeVal n c)
      rw [TopCat.singularCohomologyMayerVietorisToBiprod_fst,
        deRhamSingularMap_naturality I I contMDiff_subtypeVal n c]
      rfl
    · change ((TopCat.singularCohomologyMayerVietorisToBiprod R₀ ℝ R₀ (X := TopCat.of M)
          (U : Set M) (V : Set M) n ≫ biprod.snd) (iM n c)) =
        deRhamSingularMap I (M := ↥V) n
          (deRhamCohomology.map Subtype.val contMDiff_subtypeVal n c)
      rw [TopCat.singularCohomologyMayerVietorisToBiprod_snd,
        deRhamSingularMap_naturality I I contMDiff_subtypeVal n c]
      rfl
  have hcFrom (n : ℕ) : (sFrom n).comp (iUV n) = (iCap n).comp (dFrom n) := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    dsimp only [sFrom, dFrom, iUV, iCap, R₀]
    simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.neg_apply,
      LinearMap.prodMap_apply, ← sub_eq_add_neg]
    refine (singularMV_fromBiprod_apply U V n
      (deRhamSingularMap I (M := ↥U) n a) (deRhamSingularMap I (M := ↥V) n b)).trans ?_
    rw [map_sub,
      deRhamSingularMap_naturality I I (contMDiff_inclusion (inf_le_left : U ⊓ V ≤ U)) n a,
      deRhamSingularMap_naturality I I (contMDiff_inclusion (inf_le_right : U ⊓ V ≤ V)) n b]
    rfl
  have hcδ (n : ℕ) : (sδ n).comp (iCap n) = (iM (n + 1)).comp (dδ n) := by
    ext c
    exact (deRhamSingularMap_mayerVietorisδ I U V hUV n c).symm
  intro k
  cases k with
  | zero =>
    exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
      (dTo 0) (dFrom 0) (sTo 0) (sFrom 0) (iM 0) (iUV 0) (iCap 0)
      (hcTo 0) (hcFrom 0) (hd_ex2 0) (hs_ex2 0)
      ((hU 0).prodMap (hV 0)) (hUV_bi 0).1 hd_inj0 hs_inj0
  | succ k =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (dFrom k) (dδ k) (dTo (k + 1)) (dFrom (k + 1))
      (sFrom k) (sδ k) (sTo (k + 1)) (sFrom (k + 1))
      (iUV k) (iCap k) (iM (k + 1)) (iUV (k + 1)) (iCap (k + 1))
      (hcFrom k) (hcδ k) (hcTo (k + 1)) (hcFrom (k + 1))
      (hd_ex3 k) (hd_ex1 k) (hd_ex2 (k + 1))
      (hs_ex3 k) (hs_ex1 k) (hs_ex2 (k + 1))
      ((hU k).2.prodMap (hV k).2) (hUV_bi k) ((hU (k + 1)).prodMap (hV (k + 1)))
      (hUV_bi (k + 1)).1

private lemma bijective_deRhamSingularMap_of_disjointUnion {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (U : ℕ → Opens M) (hU : Pairwise (Disjoint on U)) (htop : ⨆ m, U m = ⊤)
    (hbi : ∀ m, let _ := sigmaCompactSpace_opens I (U m)
      ∀ k, Function.Bijective (deRhamSingularMap I (M := ↥(U m)) k)) :
    ∀ k, Function.Bijective (deRhamSingularMap I (M := M) k) := by
  intro k
  let R₀ : ModuleCat.{0} ℝ := ModuleCat.of ℝ ℝ
  let eD := deRhamCohomologyTopEquivOfDisjoint (I := I) U hU htop k
  let hlimC : IsLimit (Fan.mk ((TopCat.of M).singularCochainComplex R₀ ℝ R₀)
      (fun m ↦ SSet.cochainComplexMap (R := R₀) (k := ℝ) (M := R₀)
        (TopCat.toSSet.map (TopCat.ofHom ⟨(Subtype.val : U m → M), continuous_subtypeVal⟩))) :
      Fan fun m ↦ (TopCat.of ↥(U m)).singularCochainComplex R₀ ℝ R₀) :=
    isLimitFanMkObjOfIsLimit (TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) ℝ R₀) _ _
      (Cofan.IsColimit.op (isColimitCofanMkObjOfIsColimit
        ((SSet.chainComplexFunctor.{0} (ModuleCat.{0} ℝ)).obj R₀)
        _ _ (isColimitCofanToSSetOpens U hU htop)))
  have : HasLimitsOfShape (Discrete ℕ) (ModuleCat.{0} ℝ) := ModuleCat.hasLimitsOfShape
  let hcT : IsLimit (Fan.mk ((TopCat.of M).singularCohomology R₀ ℝ R₀ k)
      (fun m ↦ TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
        (TopCat.ofHom ⟨(Subtype.val : U m → M), continuous_subtypeVal⟩) k) :
      Fan fun m ↦ (TopCat.of ↥(U m)).singularCohomology R₀ ℝ R₀ k) :=
    isLimitFanMkObjOfIsLimit
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (ComplexShape.up ℕ) k) _ _ hlimC
  let eS : (TopCat.of M).singularCohomology R₀ ℝ R₀ k ≃ₗ[ℝ]
      ∀ m, (TopCat.of ↥(U m)).singularCohomology R₀ ℝ R₀ k :=
    (IsLimit.conePointUniqueUpToIso hcT (ModuleCat.productConeIsLimit _)).toLinearEquiv
  have heS_apply (y : (TopCat.of M).singularCohomology R₀ ℝ R₀ k) (m : ℕ) :
      eS y m = (TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
        (TopCat.ofHom ⟨(Subtype.val : U m → M), continuous_subtypeVal⟩) k).hom y := by
    have hfac := IsLimit.conePointUniqueUpToIso_hom_comp hcT (ModuleCat.productConeIsLimit _)
      ⟨m⟩
    exact ConcreteCategory.congr_hom hfac y
  let f (m : ℕ) :
      deRhamCohomology I ↥(U m) k → (TopCat.of ↥(U m)).singularCohomology R₀ ℝ R₀ k :=
    let _ := sigmaCompactSpace_opens I (U m)
    deRhamSingularMap I (M := ↥(U m)) k
  have hcomp :
      (deRhamSingularMap I (M := M) k : deRhamCohomology I M k →
          (TopCat.of M).singularCohomology R₀ ℝ R₀ k) =
        eS.symm ∘ Pi.map f ∘ eD := by
    funext c
    apply eS.injective
    rw [Function.comp_apply, Function.comp_apply, eS.apply_symm_apply]
    ext m
    rw [heS_apply, Pi.map_apply, deRhamCohomologyTopEquivOfDisjoint_apply]
    let _ := sigmaCompactSpace_opens I (U m)
    exact (deRhamSingularMap_naturality I I (contMDiff_subtypeVal (U := U m)) k c).symm
  rw [hcomp]
  have hpi : Function.Bijective (Pi.map f) :=
    ⟨fun g₁ g₂ h ↦ funext fun m ↦ (let _ := sigmaCompactSpace_opens I (U m); (hbi m k).1)
        (congrFun h m),
     fun g ↦ ⟨fun m ↦ (let _ := sigmaCompactSpace_opens I (U m); (hbi m k).2 (g m)).choose,
       funext fun m ↦ (let _ := sigmaCompactSpace_opens I (U m); (hbi m k).2 (g m)).choose_spec⟩⟩
  exact eS.symm.bijective.comp (hpi.comp eD.bijective)

end BootstrapProof

/-! ### Main theorem: de Rham's theorem -/

section MainTheorem

/-- **De Rham's theorem (bijectivity).** For every Hausdorff, σ-compact, finite-dimensional `C^∞`
manifold `M` (possibly with boundary or corners) and every degree `k : ℕ`, the de Rham comparison
homomorphism `deRhamSingularMap I M k` is bijective. -/
theorem bijective_deRhamSingularMap {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (k : ℕ) :
    Function.Bijective (deRhamSingularMap I (M := M) k) := by
  have : T2Space H := I.isClosedEmbedding.toIsEmbedding.t2Space
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  let P_H : Opens H → Prop := fun V ↦
    let _ := sigmaCompactSpace_opens I V
    ∀ n, Function.Bijective (deRhamSingularMap I (M := ↥V) n)
  let P_M : Opens M → Prop := fun W ↦
    let _ := sigmaCompactSpace_opens I W
    ∀ n, Function.Bijective (deRhamSingularMap I (M := ↥W) n)
  have hsup_gen : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
      [T2Space N] [SigmaCompactSpace N] (U V : Opens N),
      (let _ := sigmaCompactSpace_opens I U
        ∀ n, Function.Bijective (deRhamSingularMap I (M := ↥U) n)) →
      (let _ := sigmaCompactSpace_opens I V
        ∀ n, Function.Bijective (deRhamSingularMap I (M := ↥V) n)) →
      (let _ := sigmaCompactSpace_opens I (U ⊓ V)
        ∀ n, Function.Bijective (deRhamSingularMap I (M := ↥(U ⊓ V)) n)) →
      (let _ := sigmaCompactSpace_opens I (U ⊔ V)
        ∀ n, Function.Bijective (deRhamSingularMap I (M := ↥(U ⊔ V)) n)) := by
    intro N _ _ _ _ _ U V hU hV hUV
    let W := U ⊔ V
    let U' := opensComapSubtype W U
    let V' := opensComapSubtype W V
    let _ := sigmaCompactSpace_opens I W
    let _ := sigmaCompactSpace_opens I U
    let _ := sigmaCompactSpace_opens I V
    let _ := sigmaCompactSpace_opens I (U ⊓ V)
    let _ := sigmaCompactSpace_opens I U'
    let _ := sigmaCompactSpace_opens I V'
    let _ := sigmaCompactSpace_opens I (U' ⊓ V')
    have htop : U' ⊔ V' = ⊤ := by
      ext x
      simp only [SetLike.mem_coe, Opens.mem_sup, Opens.mem_top, iff_true, U', V',
        mem_opensComapSubtype]
      exact Opens.mem_sup.mp x.property
    have hinf : U' ⊓ V' = opensComapSubtype W (U ⊓ V) := by
      ext x
      simp only [SetLike.mem_coe, Opens.mem_inf, U', V', mem_opensComapSubtype]
    exact bijective_deRhamSingularMap_of_union I U' V' htop
      (fun n ↦ bijective_deRhamSingularMap_of_diffeomorph I
        (opensSubtypeEquiv (I := I) (n := ∞) (le_sup_left : U ≤ W)).symm n (hU n))
      (fun n ↦ bijective_deRhamSingularMap_of_diffeomorph I
        (opensSubtypeEquiv (I := I) (n := ∞) (le_sup_right : V ≤ W)).symm n (hV n))
      (fun n ↦ bijective_deRhamSingularMap_of_diffeomorph I
        ((opensEqDiffeomorph hinf).trans
          (opensSubtypeEquiv (I := I) (n := ∞) (inf_le_left.trans le_sup_left : U ⊓ V ≤ W)).symm)
        n (hUV n))
  have hiSup_gen : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
      [T2Space N] [SigmaCompactSpace N] (U : ℕ → Opens N),
      Pairwise (Disjoint on U) →
      (∀ m, let _ := sigmaCompactSpace_opens I (U m)
        ∀ n, Function.Bijective (deRhamSingularMap I (M := ↥(U m)) n)) →
      (let _ := sigmaCompactSpace_opens I (⨆ m, U m)
        ∀ n, Function.Bijective (deRhamSingularMap I (M := ↥(⨆ m, U m)) n)) := by
    intro N _ _ _ _ _ U hUd hU
    let W := ⨆ m, U m
    let U' (m : ℕ) := opensComapSubtype W (U m)
    let _ := sigmaCompactSpace_opens I W
    have hdisj' : Pairwise (Disjoint on U') := fun i j hij ↦ by
      rw [Function.onFun, disjoint_iff]
      ext x
      simp only [SetLike.mem_coe, Opens.mem_inf, U', mem_opensComapSubtype,
        Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
      intro hi hj
      have hbot : (x : N) ∈ (U i ⊓ U j : Opens N) := ⟨hi, hj⟩
      rw [(hUd hij).eq_bot] at hbot
      exact hbot
    have htop' : ⨆ m, U' m = ⊤ := by
      ext x
      simp only [SetLike.mem_coe, Opens.mem_iSup, Opens.mem_top, iff_true, U',
        mem_opensComapSubtype]
      exact Opens.mem_iSup.mp x.property
    exact bijective_deRhamSingularMap_of_disjointUnion I U' hdisj' htop' fun m ↦ by
      let _ := sigmaCompactSpace_opens I (U m)
      let _ := sigmaCompactSpace_opens I (U' m)
      exact fun n ↦ bijective_deRhamSingularMap_of_diffeomorph I
        (opensSubtypeEquiv (I := I) (n := ∞) (le_iSup U m)).symm n (hU m n)
  have htop : P_M ⊤ := opens_bootstrap_of_convex_model I P_H P_M
    (by
      let _ := sigmaCompactSpace_opens I (⊥ : Opens H)
      have : IsEmpty ↥(⊥ : Opens H) := ⟨fun x ↦ x.property⟩
      exact fun n ↦ bijective_deRhamSingularMap_of_isEmpty I n)
    (fun V hV n ↦ bijective_deRhamSingularMap_of_convex I V hV n)
    (fun U V hU hV hUV ↦ hsup_gen U V hU hV hUV)
    (fun U hUd hU ↦ hiSup_gen U hUd hU)
    (by
      let _ := sigmaCompactSpace_opens I (⊥ : Opens M)
      have : IsEmpty ↥(⊥ : Opens M) := ⟨fun x ↦ x.property⟩
      exact fun n ↦ bijective_deRhamSingularMap_of_isEmpty I n)
    (fun U V ⟨Φ⟩ hV n ↦ by
      let _ := sigmaCompactSpace_opens I U
      let _ := sigmaCompactSpace_opens I V
      exact bijective_deRhamSingularMap_of_diffeomorph I Φ n (hV n))
    (fun U V hU hV hUV ↦ hsup_gen U V hU hV hUV)
    (fun U hUd hU ↦ hiSup_gen U hUd hU) ⊤
  let _ := sigmaCompactSpace_opens I (⊤ : Opens M)
  exact bijective_deRhamSingularMap_of_diffeomorph I
    (Diffeomorph.ofTop (⊤ : Opens M) rfl).symm k (htop k)

/-- **De Rham's theorem.** For every Hausdorff, σ-compact, finite-dimensional `C^∞` manifold `M`
(possibly with boundary or corners) and every degree `k : ℕ`, `deRhamSingularMap I M k` upgrades
to an `ℝ`-linear equivalence `H^k_dR(M) ≃ₗ[ℝ] H^k_sing(M; ℝ)`. -/
def deRhamCohomologyEquivSingular {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (k : ℕ) :
    deRhamCohomology I M k ≃ₗ[ℝ]
      (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k :=
  LinearEquiv.ofBijective (deRhamSingularMap I (M := M) k)
    (bijective_deRhamSingularMap I M k)

/-- Evaluating `deRhamCohomologyEquivSingular` recovers `deRhamSingularMap`. -/
@[simp]
theorem deRhamCohomologyEquivSingular_apply {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (k : ℕ)
    (c : deRhamCohomology I M k) :
    deRhamCohomologyEquivSingular I M k c = deRhamSingularMap I (M := M) k c := by
  dsimp only [deRhamCohomologyEquivSingular]
  rfl

end MainTheorem

end Manifold.DeRham
