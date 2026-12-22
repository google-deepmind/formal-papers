/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
import PaperLib.Geometry.IndexTheory.BoxCover
import PaperLib.Geometry.Manifold.DeRham.OpenCoverBootstrap
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Smooth Contractibility, Convexity, and Compact Finite-Dimensionality

This module proves smooth homotopy contraction of relatively convex model open subsets, packages
the Mayer–Vietoris long exact sequence for de Rham cohomology on `Opens M`, and establishes
finite-dimensionality of de Rham cohomology in every degree for arbitrary compact Hausdorff
finite-dimensional `C^∞` manifolds (possibly with boundary or corners).

## Main declarations

* `Manifold.DeRham.deRhamCohomologyEquivProdOfConvex`,
  `Manifold.DeRham.deRhamCohomologyEquivProdOfConvex_symm_apply`:
  product contraction isomorphism `H^k_dR(V × N) ≃ₗ[ℝ] H^k_dR(N)` for convex `I '' V`.
* `Manifold.DeRham.deRhamCohomology_convex_subsingleton_succ`,
  `Manifold.DeRham.preconnectedSpace_of_convex`,
  `Manifold.DeRham.finiteDimensional_deRhamCohomology_of_convex`:
  Poincaré lemma and finite-dimensionality on relatively convex open subsets of a model space.
* `Manifold.DeRham.mayerVietoris_longExact`, `Manifold.DeRham.mayerVietoris_injective_zero`,
  `Manifold.DeRham.opensEqDiffeomorph`: Mayer–Vietoris exactness on `Opens M` and diffeomorphism
  between equal open subsets.
* `Manifold.DeRham.finiteDimensional_deRhamCohomology_of_compact`: every compact Hausdorff
  finite-dimensional `C^∞` manifold (possibly with boundary or corners) has finite-dimensional
  de Rham cohomology in every degree `k`.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Manifold.DeRham

open TauCeti

private theorem deRhamCohomology_map_congr' {E H E' H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M'] {f g : M → M'} (h : f = g)
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g) (k : ℕ) :
    deRhamCohomology.map f hf k = deRhamCohomology.map g hg k := by
  subst h; rfl

/-! ### Smooth contractibility and cohomology of relatively convex model open subsets -/

private theorem contMDiff_linearHomotopy_of_convex {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) (v₀ : V) :
    ContMDiff (I.prod (𝓡∂ 1)) I ∞
      (fun p : ↥V × Icc (0 : ℝ) 1 ↦
        (⟨I.symm ((1 - (p.2 : ℝ)) • I v₀.val + (p.2 : ℝ) • I p.1.val), by
          rcases hV (mem_image_of_mem I v₀.property) (mem_image_of_mem I p.1.property)
            (sub_nonneg.mpr p.2.property.2) p.2.property.1 (sub_add_cancel 1
                (p.2 : ℝ)) with ⟨y, hyV, hy⟩
          rwa [← hy, I.left_inv]⟩ : ↥V)) := by
  refine (ContMDiff.subtypeVal_comp_iff V _).mp ?_
  have hI : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ (fun p : ↥V × Icc (0 : ℝ) 1 ↦ I p.1.val) :=
    I.contMDiff.comp (contMDiff_subtypeVal.comp contMDiff_fst)
  have ht :
      ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun p : ↥V × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := (1 : ℝ))).comp contMDiff_snd
  refine I.contMDiffOn_symm.comp_contMDiff
    (((contMDiff_const.sub ht).smul contMDiff_const).add (ht.smul hI)) fun p ↦ ?_
  rcases hV (mem_image_of_mem I v₀.property) (mem_image_of_mem I p.1.property)
    (sub_nonneg.mpr p.2.property.2) p.2.property.1 (sub_add_cancel 1 (p.2 : ℝ)) with ⟨y, _, hy⟩
  exact ⟨y, hy⟩

/-- **Product contraction for a convex open subset.** If `V : Opens H` has convex image
`I '' (V : Set H)` in the model space `E` and `v₀ : V`, then projection onto `N` and slice
inclusion `y ↦ (v₀, y)` induce a linear equivalence `H^k_dR(V × N) ≃ₗ[ℝ] H^k_dR(N)`. -/
def deRhamCohomologyEquivProdOfConvex {E H E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) (v₀ : V) (k : ℕ) :
    deRhamCohomology (I.prod J) (↥V × N) k ≃ₗ[ℝ] deRhamCohomology J N k := by
  let G : (↥V × N) × Icc (0 : ℝ) 1 → ↥V × N := fun p ↦
    (⟨I.symm ((1 - (p.2 : ℝ)) • I v₀.val + (p.2 : ℝ) • I p.1.1.val), by
      rcases hV (mem_image_of_mem I v₀.property) (mem_image_of_mem I p.1.1.property)
        (sub_nonneg.mpr p.2.property.2) p.2.property.1 (sub_add_cancel 1
            (p.2 : ℝ)) with ⟨y, hyV, hy⟩
      rwa [← hy, I.left_inv]⟩, p.1.2)
  exact deRhamCohomology.equivOfHomotopy
    (f := fun y : N ↦ (v₀, y)) (g := Prod.snd) (contMDiff_const.prodMk contMDiff_id)
    contMDiff_snd (F := fun p : N × Icc (0 : ℝ) 1 ↦ p.1) contMDiff_fst
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (G := G) (((contMDiff_linearHomotopy_of_convex V hV v₀).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst))
    (fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (by simp [G])) rfl)
    (fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (by simp [G])) rfl) k

/-- The inverse of `deRhamCohomologyEquivProdOfConvex` is pullback along `Prod.snd`. -/
@[simp]
theorem deRhamCohomologyEquivProdOfConvex_symm_apply {E H E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) (v₀ : V) (k : ℕ)
    (c : deRhamCohomology J N k) :
    (deRhamCohomologyEquivProdOfConvex (J := J) V hV v₀ k).symm c =
      deRhamCohomology.map (I := I.prod J) (I' := J) Prod.snd contMDiff_snd k c := by
  rw [deRhamCohomologyEquivProdOfConvex, deRhamCohomology.equivOfHomotopy_symm_apply]

/-- A relatively convex open subset `V : Opens H` has trivial de Rham cohomology in every
positive degree `k + 1`. -/
theorem deRhamCohomology_convex_subsingleton_succ {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) (k : ℕ) :
    Subsingleton (deRhamCohomology I ↥V (k + 1)) := by
  by_cases hne : Nonempty ↥V
  · obtain ⟨v₀⟩ := hne
    let E₀ := EuclideanSpace ℝ (Fin 0)
    let e := deRhamCohomology.equivOfHomotopy
      (f := fun _ : E₀ ↦ v₀) (g := fun _ : ↥V ↦ (0 : E₀))
      (I := 𝓘(ℝ, E₀)) (I' := I) contMDiff_const contMDiff_const
      (F := fun _ : E₀ × Icc (0 : ℝ) 1 ↦ (0 : E₀)) contMDiff_const
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
      (G := fun p : ↥V × Icc (0 : ℝ) 1 ↦
        ⟨I.symm ((1 - (p.2 : ℝ)) • I v₀.val + (p.2 : ℝ) • I p.1.val), by
          rcases hV (mem_image_of_mem I v₀.property) (mem_image_of_mem I p.1.property)
            (sub_nonneg.mpr p.2.property.2) p.2.property.1 (sub_add_cancel 1
                (p.2 : ℝ)) with ⟨y, hyV, hy⟩
          rwa [← hy, I.left_inv]⟩)
      (contMDiff_linearHomotopy_of_convex V hV v₀)
      (fun _ ↦ Subtype.ext (by simp)) (fun _ ↦ Subtype.ext (by simp)) (k + 1)
    have hpt : Subsingleton (deRhamCohomology 𝓘(ℝ, E₀) E₀ (k + 1)) := ⟨fun a b ↦ by
      obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ, E₀) (k + 1) a
      obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ, E₀) (k + 1) b
      congr 1; apply Subtype.ext; apply Subtype.ext; funext x; ext v
      have hv : v 0 = 0 := PiLp.ext fun i ↦ Fin.elim0 i
      rw [ContinuousAlternatingMap.map_coord_zero (φ.val.val x) 0 hv,
        ContinuousAlternatingMap.map_coord_zero (ψ.val.val x) 0 hv]⟩
    exact e.toEquiv.subsingleton
  · have : IsEmpty ↥V := not_nonempty_iff.mp hne
    exact subsingleton_deRhamCohomology_of_isEmpty I (k + 1)

/-- Every open subset `V : Opens H` with convex image `I '' (V : Set H)` is preconnected. -/
theorem preconnectedSpace_of_convex {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (V : Opens H)
    (hV : Convex ℝ (I '' (V : Set H))) : PreconnectedSpace ↥V := by
  have hhomeo : IsPreconnected (V : Set H) := by
    rw [show (V : Set H) = I.symm '' (I '' (V : Set H)) from by ext z; simp [I.left_inv]]
    exact hV.isPreconnected.image I.symm I.continuous_symm.continuousOn
  exact isPreconnected_iff_preconnectedSpace.mp hhomeo

/-- Every relatively convex open subset `V : Opens H` has finite-dimensional de Rham cohomology
in every degree `k`. -/
theorem finiteDimensional_deRhamCohomology_of_convex {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (V : Opens H) (hV : Convex ℝ (I '' (V : Set H))) (k : ℕ) :
    Module.Finite ℝ (deRhamCohomology I ↥V k) := by
  cases k with
  | zero =>
    by_cases hne : Nonempty ↥V
    · have := preconnectedSpace_of_convex V hV
      exact Module.Finite.of_surjective (deRhamCohomology.const I ↥V) fun c ↦
        let ⟨r, hr⟩ := deRhamCohomology.exists_eq_const c; ⟨r, hr.symm⟩
    · have : IsEmpty ↥V := not_nonempty_iff.mp hne
      have := subsingleton_deRhamCohomology_of_isEmpty I (M := ↥V) 0; infer_instance
  | succ k =>
    have := deRhamCohomology_convex_subsingleton_succ V hV k; infer_instance

/-! ### Mayer–Vietoris long exact sequence and compact finite-dimensionality -/

/-- **Mayer–Vietoris long exact sequence for de Rham cohomology.** For open subsets `U, V` of
a Hausdorff σ-compact finite-dimensional `C^∞` manifold `M`, the connecting map
`mayerVietorisδ`, the restriction product `(iU, iV)`, and the difference `(jU, -jV)` are
exact around every degree `k`. -/
theorem mayerVietoris_longExact {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (U V : Opens M) (k : ℕ) :
    let iU := deRhamCohomology.map (I := I) (I' := I)
      (Opens.inclusion (le_sup_left : U ≤ U ⊔ V)) (contMDiff_inclusion _)
    let iV := deRhamCohomology.map (I := I) (I' := I)
      (Opens.inclusion (le_sup_right : V ≤ U ⊔ V)) (contMDiff_inclusion _)
    let jU := deRhamCohomology.map (I := I) (I' := I)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _)
    let jV := deRhamCohomology.map (I := I) (I' := I)
      (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _)
    Function.Exact (deRhamCohomology.mayerVietorisδ I U V k)
      ((iU (k + 1)).prod (iV (k + 1))) ∧
    Function.Exact ((iU k).prod (iV k)) ((jU k).coprod (-jV k)) ∧
    Function.Exact ((jU k).coprod (-jV k)) (deRhamCohomology.mayerVietorisδ I U V k) := by
  have hS := mayerVietorisShortComplex_shortExact (I := I) U V
  have hex := exact_biprod_homology_seq hS k
  have hδ : (hS.δ k (k + 1) rfl).hom = deRhamCohomology.mayerVietorisδ I U V k :=
    (congrArg (fun f ↦ f.hom) (deRhamCohomology.ofHom_mayerVietorisδ (I := I) U V k)).symm
  have hmap {A B : Opens M} (h : A ≤ B) (n : ℕ) :
      (HomologicalComplex.homologyMap
        (deRhamComplex.map (I := I) (I' := I) (Opens.inclusion h)
          (contMDiff_inclusion h)) n).hom =
      deRhamCohomology.map (I := I) (I' := I)
        (Opens.inclusion h) (contMDiff_inclusion h) n := by
    rw [deRhamComplex.homologyMap_map]; rfl
  have hneg (n : ℕ) :
      (HomologicalComplex.homologyMap
        (-deRhamComplex.map (I := I) (I' := I)
          (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _)) n).hom =
      -deRhamCohomology.map (I := I) (I' := I)
        (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _) n := by
    rw [HomologicalComplex.homologyMap_neg, deRhamComplex.homologyMap_map]; rfl
  refine ⟨?_, ?_, ?_⟩
  · convert hex.1 using 1
    · exact congrArg DFunLike.coe hδ.symm
    · exact congrArg DFunLike.coe (congrArg₂ LinearMap.prod (hmap _ _).symm (hmap _ _).symm)
  · convert hex.2.1 using 1
    · exact congrArg DFunLike.coe (congrArg₂ LinearMap.prod (hmap _ _).symm (hmap _ _).symm)
    · exact congrArg DFunLike.coe (congrArg₂ LinearMap.coprod (hmap _ _).symm (hneg _).symm)
  · convert hex.2.2 using 1
    · exact congrArg DFunLike.coe (congrArg₂ LinearMap.coprod (hmap _ _).symm (hneg _).symm)
    · exact congrArg DFunLike.coe hδ.symm

/-- **Degree-zero injectivity of Mayer–Vietoris restriction.** Restricting a degree-`0` de Rham
cohomology class on `U ⊔ V` to `(U, V)` is injective. -/
theorem mayerVietoris_injective_zero {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (U V : Opens M) :
    Function.Injective
      ((deRhamCohomology.map (I := I) (I' := I)
          (Opens.inclusion (le_sup_left : U ≤ U ⊔ V)) (contMDiff_inclusion _) 0).prod
        (deRhamCohomology.map (I := I) (I' := I)
          (Opens.inclusion (le_sup_right : V ≤ U ⊔ V)) (contMDiff_inclusion _) 0)) := by
  have hS := mayerVietorisShortComplex_shortExact (I := I) U V
  have hmap {A B : Opens M} (h : A ≤ B) :
      (HomologicalComplex.homologyMap
        (deRhamComplex.map (I := I) (I' := I) (Opens.inclusion h)
          (contMDiff_inclusion h)) 0).hom =
      deRhamCohomology.map (I := I) (I' := I)
        (Opens.inclusion h) (contMDiff_inclusion h) 0 := by
    rw [deRhamComplex.homologyMap_map]; rfl
  simpa only [hmap] using injective_biprod_homology_zero hS

private theorem finite_range_restriction_sup_of_sub {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] {U₁ U₂ V₁ V₂ W₁ W₂ : Opens M} (hUV₁ : U₁ ≤ V₁) (hVW₁ : V₁ ≤ W₁)
    (hUV₂ : U₂ ≤ V₂) (hVW₂ : V₂ ≤ W₂)
    (hfin₁ : ∀ k, Module.Finite ℝ (LinearMap.range
      (deRhamCohomology.map (I := I) (I' := I)
        (Opens.inclusion hVW₁) (contMDiff_inclusion hVW₁) k)))
    (hfin₂ : ∀ k, Module.Finite ℝ (LinearMap.range
      (deRhamCohomology.map (I := I) (I' := I)
        (Opens.inclusion hVW₂) (contMDiff_inclusion hVW₂) k)))
    (hfin₁₂ : ∀ k, Module.Finite ℝ (LinearMap.range
      (deRhamCohomology.map (I := I) (I' := I)
        (Opens.inclusion (inf_le_inf hUV₁ hUV₂)) (contMDiff_inclusion _) k))) (k : ℕ) :
    Module.Finite ℝ (LinearMap.range
      (deRhamCohomology.map (I := I) (I' := I)
        (Opens.inclusion (sup_le_sup (hUV₁.trans hVW₁) (hUV₂.trans hVW₂)))
        (contMDiff_inclusion _) k)) := by
  let r {A B : Opens M} (h : A ≤ B) (n : ℕ) :=
    deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion h) (contMDiff_inclusion h) n
  let rUW := r (sup_le_sup (hUV₁.trans hVW₁) (hUV₂.trans hVW₂)) k
  let rUV := r (sup_le_sup hUV₁ hUV₂) k; let rVW := r (sup_le_sup hVW₁ hVW₂) k
  let r₁ := r hVW₁ k; let r₂ := r hVW₂ k
  let iV₁ := r (le_sup_left : V₁ ≤ V₁ ⊔ V₂) k
  let iV₂ := r (le_sup_right : V₂ ≤ V₁ ⊔ V₂) k
  let iW₁ := r (le_sup_left : W₁ ≤ W₁ ⊔ W₂) k
  let iW₂ := r (le_sup_right : W₂ ≤ W₁ ⊔ W₂) k
  have hcomp_sup : rUV.comp rVW = rUW := by rw [← deRhamCohomology.map_comp]; rfl
  have hcomm₁ : iV₁.comp rVW = r₁.comp iW₁ := by
    rw [← deRhamCohomology.map_comp, ← deRhamCohomology.map_comp]; rfl
  have hcomm₂ : iV₂.comp rVW = r₂.comp iW₂ := by
    rw [← deRhamCohomology.map_comp, ← deRhamCohomology.map_comp]; rfl
  let Φ := (r₁.rangeRestrict.comp iW₁).prod (r₂.rangeRestrict.comp iW₂)
  have hΦ_val (c) (hc : Φ c = 0) : (iV₁.prod iV₂) (rVW c) = 0 := Prod.ext
    ((LinearMap.congr_fun hcomm₁ c).trans (congrArg (fun p : _ × _ ↦ p.1.val) hc))
    ((LinearMap.congr_fun hcomm₂ c).trans (congrArg (fun p : _ × _ ↦ p.2.val) hc))
  have := hfin₁ k; have := hfin₂ k
  let K := LinearMap.ker Φ
  have : Module.Finite ℝ (deRhamCohomology I ↥(W₁ ⊔ W₂) k ⧸ K) :=
    Module.Finite.equiv Φ.quotKerEquivRange.symm
  have himK_fin : Module.Finite ℝ (K.map rUW) := by
    cases k with
    | zero =>
      have hbot : K.map rUW = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨c, hcK, hc⟩ ↦ by
        subst hc
        have h0 : rVW c = 0 :=
          mayerVietoris_injective_zero I V₁ V₂ (by simpa using hΦ_val c hcK)
        rw [← hcomp_sup, LinearMap.comp_apply, h0, map_zero]
      rw [hbot]; infer_instance
    | succ k =>
      let rInf := r (inf_le_inf hUV₁ hUV₂) k; have := hfin₁₂ k
      let Ψ := (deRhamCohomology.mayerVietorisδ I U₁ U₂ k).comp (LinearMap.range rInf).subtype
      have hle : K.map rUW ≤ LinearMap.range Ψ := fun _ ⟨c, hcK, hc⟩ ↦ by
        subst hc
        obtain ⟨z, hz⟩ := ((mayerVietoris_longExact I V₁ V₂ k).1 (rVW c)).mp (hΦ_val c hcK)
        refine ⟨⟨rInf z, ⟨z, rfl⟩⟩, ?_⟩
        change deRhamCohomology.mayerVietorisδ I U₁ U₂ k (rInf z) = rUW c
        rw [deRhamCohomology.mayerVietorisδ_naturality_of_le hUV₁ hUV₂ z]
        change rUV (deRhamCohomology.mayerVietorisδ I V₁ V₂ k z) = rUW c
        rw [hz, ← LinearMap.comp_apply, hcomp_sup]
      exact Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle)
  let S : Submodule ℝ (LinearMap.range rUW) := (K.map rUW).comap (LinearMap.range rUW).subtype
  have : Module.Finite ℝ S := Module.Finite.of_injective
    ({ toFun := fun x ↦ ⟨x.val.val, x.property⟩,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : S →ₗ[ℝ] K.map rUW)
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : K.map rUW ↦ z.val) h))
  have : Module.Finite ℝ (LinearMap.range rUW ⧸ S) := Module.Finite.of_surjective
    (Submodule.liftQ K (S.mkQ.comp rUW.rangeRestrict) fun c hc ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]; exact ⟨c, hc, rfl⟩)
    fun q ↦ Quotient.inductionOn q fun ⟨_, ⟨c, hc⟩⟩ ↦
      ⟨Submodule.Quotient.mk c, by subst hc; rfl⟩
  exact Module.Finite.of_submodule_quotient S

private theorem exists_compact_open_between {M : Type*} [TopologicalSpace M]
    [LocallyCompactSpace M] [T2Space M] {K : Set M} (hK : IsCompact K) {W : Opens M}
    (hKW : K ⊆ (W : Set M)) :
    ∃ O : Opens M, K ⊆ (O : Set M) ∧ IsCompact (closure (O : Set M)) ∧
      closure (O : Set M) ⊆ (W : Set M) := by
  have hpt : ∀ x ∈ K, ∃ s : Set M, IsOpen s ∧ x ∈ s ∧ IsCompact (closure s) ∧
      closure s ⊆ (W : Set M) := fun x hx ↦ by
    obtain ⟨L, hLc, hxL, hLW⟩ := exists_compact_subset W.isOpen (hKW hx)
    exact ⟨interior L, isOpen_interior, hxL,
      hLc.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hLc.isClosed),
      (closure_minimal interior_subset hLc.isClosed).trans hLW⟩
  choose s hso hsm hsc hssub using hpt
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x (hx : x ∈ K) ↦ s x hx)
    (fun x hx ↦ (hso x hx).mem_nhds (hsm x hx))
  refine ⟨⟨⋃ x ∈ t, s x x.property, isOpen_biUnion fun x _ ↦ hso x.val x.property⟩, ht, ?_, ?_⟩
  · change IsCompact (closure (⋃ x ∈ t, s x x.property)); rw [t.closure_biUnion]
    exact t.isCompact_biUnion fun x _ ↦ hsc x.val x.property
  · change closure (⋃ x ∈ t, s x x.property) ⊆ (W : Set M); rw [t.closure_biUnion]
    exact Set.iUnion₂_subset fun x _ ↦ hssub x.val x.property

private theorem exists_disjoint_opens_of_isCompact {M : Type*} [TopologicalSpace M] [T2Space M]
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hd : Disjoint K₁ K₂) :
    ∃ U₁ U₂ : Set M, IsOpen U₁ ∧ IsOpen U₂ ∧ K₁ ⊆ U₁ ∧ K₂ ⊆ U₂ ∧ Disjoint U₁ U₂ := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hds⟩ := Filter.disjoint_iff.mp <|
    hK₁.disjoint_nhdsSet_left.mpr fun _ hx ↦
      (hK₂.disjoint_nhdsSet_nhds (Set.disjoint_left.mp hd hx)).symm
  obtain ⟨U₁, hU₁o, hK₁U₁, hU₁s₁⟩ := mem_nhdsSet_iff_exists.mp hs₁
  obtain ⟨U₂, hU₂o, hK₂U₂, hU₂s₂⟩ := mem_nhdsSet_iff_exists.mp hs₂
  exact ⟨U₁, U₂, hU₁o, hU₂o, hK₁U₁, hK₂U₂, hds.mono hU₁s₁ hU₂s₂⟩

private theorem finite_deRhamCohomology_of_finset_convex {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (s : Finset (Opens H))
    (hs : (↑s : Set (Opens H)) ⊆ {V : Opens H | RelativelyConvex I (V : Set H)}) (k : ℕ) :
    Module.Finite ℝ (deRhamCohomology I ↥(s.sup id) k) := by
  have := I.isClosedEmbedding.toIsEmbedding.t2Space; have := I.locallyCompactSpace
  have := I.secondCountableTopology
  have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  exact opens_finset_sup_induction
    (P := fun W : Opens H ↦ ∀ j, Module.Finite ℝ (deRhamCohomology I ↥W j))
    (fun j ↦ by
      have : IsEmpty ↥(⊥ : Opens H) := ⟨fun x ↦ x.property⟩
      have := subsingleton_deRhamCohomology_of_isEmpty I (M := ↥(⊥ : Opens H)) j
      infer_instance)
    (fun U V hU hV hUV j ↦ by
      cases j with
      | zero =>
        have := hU 0; have := hV 0
        exact Module.Finite.of_injective _ (mayerVietoris_injective_zero I U V)
      | succ j =>
        have := hUV j; have := hU (j + 1); have := hV (j + 1)
        exact abFiniteDim_of_exact (mayerVietoris_longExact I U V j).1)
    (B := {V : Opens H | RelativelyConvex I (V : Set H)})
    (fun V (hV : RelativelyConvex I (V : Set H)) j ↦
      finiteDimensional_deRhamCohomology_of_convex V hV.convex_image j)
    (fun U (hU : RelativelyConvex I (U : Set H)) V (hV : RelativelyConvex I (V : Set H)) ↦
      hU.inter hV) s hs k

private theorem exists_fin_range_inside_chart {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {K : Set M} (hK : IsCompact K) {W : Opens M} (hKW : K ⊆ (W : Set M))
    {O : Opens H} (Φ : ↥W ≃ₘ⟮I, I⟯ ↥O) :
    ∃ (V : Opens M) (hVW : V ≤ W), K ⊆ (V : Set M) ∧
      ∀ k, Module.Finite ℝ (LinearMap.range
        (deRhamCohomology.map (I := I) (I' := I)
          (Opens.inclusion hVW) (contMDiff_inclusion hVW) k)) := by
  let K_W : Set ↥W := (Subtype.val : ↥W → M) ⁻¹' K
  have hKW_c : IsCompact K_W := (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr <| by
    rwa [show Subtype.val '' K_W = K from
      Set.ext fun x ↦ ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hKW hx⟩, hx, rfl⟩⟩]
  obtain ⟨s, hsB, hKH_s, hsO⟩ :=
    (RelativelyConvex.isBasis_opens I).exists_finset_sup_le_of_isCompact
      (hKW_c.image (continuous_subtypeVal.comp Φ.contMDiff.continuous))
      (fun _ ⟨x, _, hx⟩ ↦ by subst hx; exact (Φ x).property)
  let S : Opens H := s.sup id; let S' : Opens ↥O := opensComapSubtype O S
  let V' : Opens ↥W := Φ.symm.opensImage S'; let V : Opens M := opensMapSubtype W V'
  refine ⟨V, fun _ hx ↦ (mem_opensMapSubtype.mp hx).1,
    fun x hx ↦ mem_opensMapSubtype.mpr ⟨hKW hx, by
      rw [Diffeomorph.mem_opensImage, mem_opensComapSubtype]
      exact hKH_s ⟨⟨x, hKW hx⟩, hx, rfl⟩⟩, fun k ↦ ?_⟩
  have := finite_deRhamCohomology_of_finset_convex I s hsB k
  have := Module.Finite.equiv (deRhamCohomology.equivOfDiffeomorph
    (((opensMapSubtypeDiffeomorph W V').symm.trans
      (Φ.symm.restrictToOpensImage S').symm).trans (opensSubtypeEquiv hsO).symm) k)
  infer_instance

/-- Canonical diffeomorphism between two equal open subsets of a manifold. -/
@[expose]
def opensEqDiffeomorph {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {U V : Opens M} (h : U = V) : ↥U ≃ₘ⟮I, I⟯ ↥V where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun x := ⟨x.val, h.symm ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtypeVal
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtypeVal

/-- The coercion of `opensEqDiffeomorph` to the ambient manifold is the identity. -/
@[simp]
theorem opensEqDiffeomorph_apply_coe {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {U V : Opens M} (h : U = V) (x : ↥U) :
    ((opensEqDiffeomorph (I := I) h x : ↥V) : M) = x.val := rfl

/-- The coercion of `(opensEqDiffeomorph _).symm` to the ambient manifold is the identity. -/
@[simp]
theorem opensEqDiffeomorph_symm_apply_coe {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {U V : Opens M} (h : U = V) (y : ↥V) :
    (((opensEqDiffeomorph (I := I) h).symm y : ↥U) : M) = y.val := rfl

private theorem exists_fin_range_of_fin_chart_cover {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] :
    ∀ n : ℕ, ∀ (K : Set M) (_hK : IsCompact K) (W : Fin n → Opens M),
      (K ⊆ ⋃ i, (W i : Set M)) →
      (∀ i, ∃ O : Opens H, Nonempty (↥(W i) ≃ₘ⟮I, I⟯ ↥O)) →
      ∃ (V : Opens M) (hVW : V ≤ ⨆ i, W i), K ⊆ (V : Set M) ∧
        ∀ k, Module.Finite ℝ (LinearMap.range
          (deRhamCohomology.map (I := I) (I' := I)
            (Opens.inclusion hVW) (contMDiff_inclusion hVW) k)) := by
  intro n; induction n with
  | zero =>
    intro K _ W hcov _
    refine ⟨⊥, bot_le, by simp [Set.subset_empty_iff.mp (by simpa using hcov)], fun k ↦ ?_⟩
    have : IsEmpty ↥(⊥ : Opens M) := ⟨fun x ↦ x.property⟩
    have := subsingleton_deRhamCohomology_of_isEmpty I (M := ↥(⊥ : Opens M)) k
    infer_instance
  | succ n ih =>
    intro K hK W hcov hWchart
    have : LocallyCompactSpace M := by
      have := I.locallyCompactSpace; exact ChartedSpace.locallyCompactSpace H M
    let W0 := W 0; let Wrest := ⨆ i : Fin n, W i.succ
    have hsup_eq : W0 ⊔ Wrest = ⨆ i : Fin (n + 1), W i := by
      ext x
      simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, Opens.mem_iSup, W0, Wrest]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩,
        fun ⟨i, hi⟩ ↦ Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi⟩
    obtain ⟨O0, hKdiff_O0, _, hO0_cl_W0⟩ :=
      exists_compact_open_between (hK.diff Wrest.isOpen) fun x hx ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx.1)
        exact Fin.cases id (fun j hj ↦ False.elim (hx.2 (Opens.mem_iSup.mpr ⟨j, hj⟩))) i hi
    let K1 := K ∩ closure (O0 : Set M); let K2 := K \ (O0 : Set M)
    have hK1_c : IsCompact K1 := hK.inter_right isClosed_closure
    have hK2_c : IsCompact K2 := hK.diff O0.isOpen
    obtain ⟨O_H0, ⟨Φ0⟩⟩ := hWchart 0
    obtain ⟨V1, hV1_W0, hK1_V1, hfin_V1⟩ :=
      exists_fin_range_inside_chart I hK1_c (fun _ hx ↦ hO0_cl_W0 hx.2) Φ0
    obtain ⟨V2, hV2_Wrest, hK2_V2, hfin_V2⟩ := ih K2 hK2_c (fun i ↦ W i.succ)
      (fun x ⟨hxK, hxO0⟩ ↦ by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (by_contra fun hxr ↦ hxO0 (hKdiff_O0 ⟨hxK, hxr⟩))
        exact Set.mem_iUnion.mpr ⟨i, hi⟩)
      (fun i ↦ hWchart i.succ)
    obtain ⟨U12, hU12_le, hK12_U12, hfin_U12⟩ := exists_fin_range_inside_chart I
      (hK1_c.inter hK2_c) (W := V1 ⊓ V2) (fun _ hx ↦ ⟨hK1_V1 hx.1, hK2_V2 hx.2⟩)
      (((opensSubtypeEquiv (inf_le_left.trans hV1_W0)).trans
        (Φ0.restrictToOpensImage (opensComapSubtype W0 (V1 ⊓ V2)))).trans
        (opensMapSubtypeDiffeomorph O_H0 _))
    obtain ⟨A1s, A2s, hA1o, hA2o, hK1_A1, hK2_A2, hAdisj⟩ :=
      exists_disjoint_opens_of_isCompact (hK1_c.diff U12.isOpen) (hK2_c.diff U12.isOpen)
        (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 (hK12_U12 ⟨hx1.1, hx2.1⟩))
    let U1 : Opens M := (⟨A1s, hA1o⟩ ⊓ V1) ⊔ U12
    let U2 : Opens M := (⟨A2s, hA2o⟩ ⊓ V2) ⊔ U12
    have hU1_V1 : U1 ≤ V1 := sup_le inf_le_right (hU12_le.trans inf_le_left)
    have hU2_V2 : U2 ≤ V2 := sup_le inf_le_right (hU12_le.trans inf_le_right)
    have hU12_eq : U1 ⊓ U2 = U12 := by
      ext x
      exact ⟨fun ⟨hx1, hx2⟩ ↦ hx1.elim (fun h1 ↦ hx2.elim
        (fun h2 ↦ False.elim (Set.disjoint_left.mp hAdisj h1.1 h2.1)) id) id,
        fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩⟩
    have hfin_inf (k : ℕ) : Module.Finite ℝ (LinearMap.range (deRhamCohomology.map (I := I)
        (I' := I) (Opens.inclusion (inf_le_inf hU1_V1 hU2_V2))
        (contMDiff_inclusion _) k)) := by
      have hfac : deRhamCohomology.map (I := I) (I' := I)
            (Opens.inclusion (inf_le_inf hU1_V1 hU2_V2)) (contMDiff_inclusion _) k =
          LinearMap.comp
            (deRhamCohomology.equivOfDiffeomorph
              (opensEqDiffeomorph (I := I) hU12_eq) k).toLinearMap
            (deRhamCohomology.map (I := I) (I' := I)
              (Opens.inclusion hU12_le) (contMDiff_inclusion _) k) := by
        ext c
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          deRhamCohomology.equivOfDiffeomorph_apply, ← LinearMap.comp_apply,
          ← deRhamCohomology.map_comp]
        exact LinearMap.congr_fun (deRhamCohomology_map_congr' rfl _ _ k) c
      rw [hfac, LinearMap.range_comp]; have := hfin_U12 k; exact inferInstance
    have hU_le : U1 ⊔ U2 ≤ ⨆ i : Fin (n + 1), W i :=
      hsup_eq ▸ sup_le_sup (hU1_V1.trans hV1_W0) (hU2_V2.trans hV2_Wrest)
    refine ⟨U1 ⊔ U2, hU_le, fun x hx ↦ by
      by_cases hU : x ∈ (U12 : Set M)
      · exact Or.inl (Or.inr hU)
      · by_cases hO : x ∈ (O0 : Set M)
        · exact Or.inl (Or.inl ⟨hK1_A1 ⟨⟨hx, subset_closure hO⟩, hU⟩,
            hK1_V1 ⟨hx, subset_closure hO⟩⟩)
        · exact Or.inr (Or.inl ⟨hK2_A2 ⟨⟨hx, hO⟩, hU⟩, hK2_V2 ⟨hx, hO⟩⟩), fun k ↦ ?_⟩
    have hfin_sup := finite_range_restriction_sup_of_sub I hU1_V1 hV1_W0 hU2_V2 hV2_Wrest
      hfin_V1 hfin_V2 hfin_inf k
    have hfac : deRhamCohomology.map (I := I) (I' := I)
          (Opens.inclusion hU_le) (contMDiff_inclusion _) k =
        LinearMap.comp
          (deRhamCohomology.map (I := I) (I' := I)
            (Opens.inclusion (sup_le_sup (hU1_V1.trans hV1_W0) (hU2_V2.trans hV2_Wrest)))
            (contMDiff_inclusion _) k)
          (deRhamCohomology.equivOfDiffeomorph
            (opensEqDiffeomorph (I := I) hsup_eq) k).toLinearMap := by
      ext c
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        deRhamCohomology.equivOfDiffeomorph_apply, ← LinearMap.comp_apply,
        ← deRhamCohomology.map_comp]
      exact LinearMap.congr_fun (deRhamCohomology_map_congr' rfl _ _ k) c
    rw [hfac, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]; exact hfin_sup

/-- **Compact finite-dimensionality of de Rham cohomology.** Every compact Hausdorff
finite-dimensional `C^∞` manifold `M` (possibly with boundary or corners) has finite-dimensional
de Rham cohomology in every degree `k`. -/
theorem finiteDimensional_deRhamCohomology_of_compact {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (k : ℕ) : Module.Finite ℝ (deRhamCohomology I M k) := by
  classical
  have hchart : ∀ x : M, ∃ (W : Opens M) (O : Opens H),
      x ∈ W ∧ Nonempty (↥W ≃ₘ⟮I, I⟯ ↥O) := fun x ↦
    ⟨⟨(chartAt H x).source, (chartAt H x).open_source⟩,
     ⟨(chartAt H x).target, (chartAt H x).open_target⟩, mem_chart_source H x,
     ⟨{ toFun := fun u ↦ ⟨chartAt H x u.val, (chartAt H x).map_source u.property⟩
        invFun := fun v ↦ ⟨(chartAt H x).symm v.val, (chartAt H x).map_target v.property⟩
        left_inv := fun u ↦ Subtype.ext ((chartAt H x).left_inv u.property)
        right_inv := fun v ↦ Subtype.ext ((chartAt H x).right_inv v.property)
        contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp <|
          (contMDiffOn_chart (I := I) (x := x)).comp_contMDiff contMDiff_subtypeVal
            fun u ↦ u.property
        contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp <|
          (contMDiffOn_chart_symm (I := I) (x := x)).comp_contMDiff contMDiff_subtypeVal
            fun v ↦ v.property }⟩⟩
  choose W O hxW hΦ using hchart
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ (W x : Set M))
    (fun x _ ↦ (W x).isOpen.mem_nhds (hxW x))
  let e := (Fintype.equivFin t).symm
  let Wfin : Fin (Fintype.card t) → Opens M := fun i ↦ W (e i).val
  have hcov : (Set.univ : Set M) ⊆ ⋃ i, (Wfin i : Set M) := fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨y, hy⟩, by simpa [Wfin] using hxy⟩
  obtain ⟨V, hV_le, huniv_V, hfin_V⟩ := exists_fin_range_of_fin_chart_cover I (Fintype.card t)
    Set.univ isCompact_univ Wfin hcov fun i ↦ ⟨O (e i).val, hΦ (e i).val⟩
  let ΦV : ↥V ≃ₘ⟮I, I⟯ M :=
    Diffeomorph.ofTop V (eq_top_iff.mpr fun x _ ↦ huniv_V (Set.mem_univ x))
  let ΦW : ↥(⨆ i, Wfin i) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop (⨆ i, Wfin i) <|
    eq_top_iff.mpr fun x _ ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
    Opens.mem_iSup.mpr ⟨i, hi⟩
  have hinc : (Opens.inclusion hV_le : ↥V → ↥(⨆ i, Wfin i)) = ΦV.trans ΦW.symm :=
    funext fun x ↦ Subtype.ext (by
      change (x : M) = ((ΦW.symm (ΦV x) : ↥(⨆ i, Wfin i)) : M); simp [ΦV, ΦW])
  have hrange_top : LinearMap.range (deRhamCohomology.map (I := I) (I' := I)
      (Opens.inclusion hV_le) (contMDiff_inclusion _) k) = ⊤ := by
    rw [show deRhamCohomology.map (I := I) (I' := I) (Opens.inclusion hV_le)
          (contMDiff_inclusion _) k =
        (deRhamCohomology.equivOfDiffeomorph (ΦV.trans ΦW.symm) k).toLinearMap from
      LinearMap.ext fun c ↦ by
        rw [LinearEquiv.coe_toLinearMap, deRhamCohomology.equivOfDiffeomorph_apply]
        exact LinearMap.congr_fun (deRhamCohomology_map_congr' hinc _ _ k) c]
    exact LinearEquiv.range _
  have : Module.Finite ℝ (deRhamCohomology I ↥V k) := by
    have := hfin_V k; rw [hrange_top] at this; exact Module.Finite.equiv Submodule.topEquiv
  exact Module.Finite.equiv (deRhamCohomology.equivOfDiffeomorph ΦV k).symm

end Manifold.DeRham
