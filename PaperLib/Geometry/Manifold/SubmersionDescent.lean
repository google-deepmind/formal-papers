/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Submersion.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Submersion Open Descent, Quotient Uniqueness, and Restricted Submersions

This module develops topological and differentiable descent for `C^n` submersions on boundaryless
manifolds together with the intrinsic tangent-space characterization of restricted submersions on
embedded submanifolds:

1. **Submersion open-map, quotient-map, smooth descent, and uniqueness**: on a boundaryless
   manifold `(M, I)`, every `C^n` submersion is open
   (`Manifold.IsSubmersion.isOpenMap_of_boundaryless`), so surjective `C^n` submersions are open
   quotient maps (`Manifold.IsSubmersion.isOpenQuotientMap`), preserve second-countability
   (`Manifold.IsSubmersion.secondCountableTopology`), satisfy `C^m` descent for `m ≤ n`
   (`Manifold.IsSubmersion.contMDiff_iff_comp`), and determine target `C^n` manifold structures up
   to canonical diffeomorphism (`Manifold.IsSubmersion.quotientDiffeomorph`).
2. **Restricted submersions on embedded submanifolds**: every `d`-dimensional `C^r` embedded
   submanifold `Z ⊆ M` of a finite-dimensional boundaryless `C^r` manifold `(M, I)` carries an
   induced `C^r` manifold structure modeled on `Fin d → ℝ` making `Subtype.val : Z → M` a `C^r`
   smooth embedding
   (`Manifold.IsEmbeddedSubmanifold.exists_inducedManifold_isSmoothEmbedding_of_boundaryless`), with
   tangent image `Manifold.submanifoldTangentSubspace I Z p.1` (`1 ≤ r`), characterizing restricted
   `C^r` submersions intrinsically
   (`Manifold.IsEmbeddedSubmanifold.isSubmersion_comp_subtypeVal_iff`).

## Main declarations

- `Manifold.IsSubmersion.isOpenMap_of_boundaryless`,
  `Manifold.IsSubmersion.isOpenQuotientMap`, `Manifold.IsSubmersion.isQuotientMap`,
  `Manifold.IsSubmersion.secondCountableTopology`, `Manifold.IsSubmersion.contMDiff_iff_comp`,
  `Manifold.IsSubmersion.quotientDiffeomorph`, `Manifold.IsSubmersion.quotientDiffeomorph_apply`,
  `Manifold.IsSubmersion.quotientDiffeomorph_symm_apply`,
  `Manifold.IsSubmersion.quotientDiffeomorph_unique`.
- `Manifold.IsEmbeddedSubmanifold.exists_inducedManifold_isSmoothEmbedding_of_boundaryless`,
  `Manifold.IsEmbeddedSubmanifold.range_mfderiv_subtypeVal`,
  `Manifold.IsEmbeddedSubmanifold.isSubmersion_comp_subtypeVal_iff`.

## References

* Alessandro Benfenati, Alessio Marta, *A singular Riemannian geometry approach to Deep Neural
  Networks I. Theoretical foundations*, arXiv:2201.09656 (2021) (source licensed under CC BY
  4.0).
-/

public noncomputable section

open Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### 1. Submersion open-map, quotient-map, smooth descent, and uniqueness API -/

section SubmersionOpenAndDescent

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {E' G N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 E' G} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

/-- Every `C^n` submersion from a boundaryless manifold is an open map. -/
theorem IsSubmersion.isOpenMap_of_boundaryless {f : M → N} (hf : IsSubmersion I J n f) :
    IsOpenMap f := by
  intro U hU; rw [isOpen_iff_forall_mem_open]; rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨V, hV, hfxV, s, hsx, hs_smooth, hsec⟩ :=
    (hf.isSubmersionAt x).exists_contMDiffOn_section
  exact ⟨V ∩ s ⁻¹' U, fun z ⟨hzV, hszU⟩ ↦ ⟨s z, hszU, hsec z hzV⟩,
    hs_smooth.continuousOn.isOpen_inter_preimage hV hU,
    ⟨hfxV, by simpa only [mem_preimage, hsx] using hxU⟩⟩

/-- Every surjective `C^n` submersion from a boundaryless manifold is an open quotient map. -/
theorem IsSubmersion.isOpenQuotientMap {f : M → N} (hf : IsSubmersion I J n f)
    (hsurj : Surjective f) : IsOpenQuotientMap f :=
  ⟨hsurj, hf.contMDiff.continuous, hf.isOpenMap_of_boundaryless⟩

/-- Every surjective `C^n` submersion from a boundaryless manifold is a topological quotient map. -/
theorem IsSubmersion.isQuotientMap {f : M → N} (hf : IsSubmersion I J n f)
    (hsurj : Surjective f) : IsQuotientMap f :=
  (hf.isOpenQuotientMap hsurj).isQuotientMap

/-- If `f : M → N` is a surjective `C^n` submersion from a second-countable boundaryless manifold,
then `N` is also second-countable. -/
theorem IsSubmersion.secondCountableTopology [SecondCountableTopology M] {f : M → N}
    (hf : IsSubmersion I J n f) (hsurj : Surjective f) : SecondCountableTopology N := by
  let B : Set (Set M) := TopologicalSpace.countableBasis M
  have hB_basis := TopologicalSpace.isBasis_countableBasis M
  have hB'_basis : TopologicalSpace.IsTopologicalBasis ((fun U ↦ f '' U) '' B) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨U, hUB, hEq⟩ ↦ hEq ▸ hf.isOpenMap_of_boundaryless U (hB_basis.isOpen hUB))
      fun y W hyW hW ↦ ?_
    rcases hsurj y with ⟨x, rfl⟩
    obtain ⟨U, hUB, hxU, hUW⟩ :=
      hB_basis.exists_subset_of_mem_open (a := x) hyW (hW.preimage hf.contMDiff.continuous)
    exact ⟨f '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, image_subset_iff.2 hUW⟩
  exact ⟨⟨(fun U ↦ f '' U) '' B, (TopologicalSpace.countable_countableBasis M).image _,
    hB'_basis.eq_generateFrom⟩⟩

/-- **Smooth descent along surjective submersions**: for `m ≤ n` and a surjective `C^n` submersion
`π : M → N` on a boundaryless domain `M`, a map `g : N → P` is `C^m` if and only if `g ∘ π` is
`C^m`. -/
theorem IsSubmersion.contMDiff_iff_comp
    {E'' G' P : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace G']
    {K : ModelWithCorners 𝕜 E'' G'} [TopologicalSpace P] [ChartedSpace G' P]
    {π : M → N} (hπ : IsSubmersion I J n π) (hsurj : Surjective π) {m : ℕ∞ω} (hm : m ≤ n)
    {g : N → P} : ContMDiff J K m g ↔ ContMDiff I K m (g ∘ π) := by
  refine ⟨fun hg ↦ hg.comp (hπ.contMDiff.of_le hm), fun hg y ↦ ?_⟩
  rcases hsurj y with ⟨x, rfl⟩
  obtain ⟨V, hV, hxV, s, -, hs_smooth, hsec⟩ := (hπ.isSubmersionAt x).exists_contMDiffOn_section
  refine ((hg (s (π x))).comp (π x)
    ((hs_smooth.of_le hm).contMDiffAt (hV.mem_nhds hxV))).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hxV] with z hz
  simp only [Function.comp_apply, hsec z hz]

section QuotientUniqueness

variable {E₂ G₂ Q₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace G₂]
  {J₂ : ModelWithCorners 𝕜 E₂ G₂} [TopologicalSpace Q₂] [ChartedSpace G₂ Q₂]
  {π₁ : M → N} {π₂ : M → Q₂}

/-- **Uniqueness of quotient manifold structures**: given two surjective `C^n` submersions
`π₁ : M → N` and `π₂ : M → Q₂` from a boundaryless manifold `M` having identical fibers, the
induced bijection `N ≃ Q₂` is a `C^n` diffeomorphism. -/
def IsSubmersion.quotientDiffeomorph
    (hπ₁ : IsSubmersion I J n π₁) (hsurj₁ : Surjective π₁)
    (hπ₂ : IsSubmersion I J₂ n π₂) (hsurj₂ : Surjective π₂)
    (hfib : ∀ x y, π₁ x = π₁ y ↔ π₂ x = π₂ y) : N ≃ₘ^n⟮J, J₂⟯ Q₂ := by
  let f : N → Q₂ := fun q₁ ↦ π₂ (surjInv hsurj₁ q₁)
  let g : Q₂ → N := fun q₂ ↦ π₁ (surjInv hsurj₂ q₂)
  have hf_comp : f ∘ π₁ = π₂ := funext fun x ↦ (hfib _ _).1 (surjInv_eq hsurj₁ (π₁ x))
  have hg_comp : g ∘ π₂ = π₁ := funext fun x ↦ (hfib _ _).2 (surjInv_eq hsurj₂ (π₂ x))
  refine { toFun := f, invFun := g
           left_inv := fun q₁ ↦ by
             rcases hsurj₁ q₁ with ⟨x, rfl⟩
             exact (congrArg g (congrFun hf_comp x)).trans (congrFun hg_comp x)
           right_inv := fun q₂ ↦ by
             rcases hsurj₂ q₂ with ⟨x, rfl⟩
             exact (congrArg f (congrFun hg_comp x)).trans (congrFun hf_comp x)
           contMDiff_toFun :=
             (hπ₁.contMDiff_iff_comp hsurj₁ le_rfl).2 (hf_comp.symm ▸ hπ₂.contMDiff)
           contMDiff_invFun :=
             (hπ₂.contMDiff_iff_comp hsurj₂ le_rfl).2 (hg_comp.symm ▸ hπ₁.contMDiff) }

@[simp]
theorem IsSubmersion.quotientDiffeomorph_apply
    (hπ₁ : IsSubmersion I J n π₁) (hsurj₁ : Surjective π₁)
    (hπ₂ : IsSubmersion I J₂ n π₂) (hsurj₂ : Surjective π₂)
    (hfib : ∀ x y, π₁ x = π₁ y ↔ π₂ x = π₂ y) (x : M) :
    hπ₁.quotientDiffeomorph hsurj₁ hπ₂ hsurj₂ hfib (π₁ x) = π₂ x :=
  (hfib _ _).1 (surjInv_eq hsurj₁ (π₁ x))

@[simp]
theorem IsSubmersion.quotientDiffeomorph_symm_apply
    (hπ₁ : IsSubmersion I J n π₁) (hsurj₁ : Surjective π₁)
    (hπ₂ : IsSubmersion I J₂ n π₂) (hsurj₂ : Surjective π₂)
    (hfib : ∀ x y, π₁ x = π₁ y ↔ π₂ x = π₂ y) (x : M) :
    (hπ₁.quotientDiffeomorph hsurj₁ hπ₂ hsurj₂ hfib).symm (π₂ x) = π₁ x :=
  (hfib _ _).2 (surjInv_eq hsurj₂ (π₂ x))

/-- Uniqueness of the induced quotient diffeomorphism: any map `Ψ : N → Q₂` satisfying
`Ψ ∘ π₁ = π₂` coincides with `Manifold.IsSubmersion.quotientDiffeomorph`. -/
theorem IsSubmersion.quotientDiffeomorph_unique
    (hπ₁ : IsSubmersion I J n π₁) (hsurj₁ : Surjective π₁)
    (hπ₂ : IsSubmersion I J₂ n π₂) (hsurj₂ : Surjective π₂)
    (hfib : ∀ x y, π₁ x = π₁ y ↔ π₂ x = π₂ y) {Ψ : N → Q₂} (hΨ : ∀ x, Ψ (π₁ x) = π₂ x) :
    Ψ = ⇑(hπ₁.quotientDiffeomorph hsurj₁ hπ₂ hsurj₂ hfib) := by
  ext q₁; rcases hsurj₁ q₁ with ⟨x, rfl⟩; rw [hΨ x, hπ₁.quotientDiffeomorph_apply]

end QuotientUniqueness

end SubmersionOpenAndDescent

/-! ### 2. Smooth embeddings and restricted submersions on embedded submanifolds -/

section EmbeddedSubmanifoldSubmersion

private theorem transHomeomorph_mem_maximalAtlas_descent
    {E H M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {r : ℕ∞ω} [IsManifold I r M]
    (e : OpenPartialHomeomorph M B) (A : B ≃L[ℝ] E) (he : ContMDiffOn I 𝓘(ℝ, B) r e e.source)
    (he_symm : ContMDiffOn 𝓘(ℝ, B) I r e.symm e.target) :
    e.transHomeomorph (A.toHomeomorph.trans I.toHomeomorph.symm) ∈
      IsManifold.maximalAtlas I r M := by
  let c := e.transHomeomorph (A.toHomeomorph.trans I.toHomeomorph.symm)
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c ?_ ?_
  · rw [show (⇑c : M → H) = I.symm ∘ A ∘ e from funext fun _ ↦ rfl,
      show c.source = e.source from rfl]
    exact I.contMDiffOn_symm.comp (A.contDiff.contMDiff.comp_contMDiffOn he)
      fun _ _ ↦ ModelWithCorners.Boundaryless.range_eq_univ (I := I) ▸ mem_univ _
  · rw [show (⇑c.symm : H → M) = e.symm ∘ A.symm ∘ I from funext fun _ ↦ rfl]
    exact he_symm.comp (A.symm.contDiff.contMDiff.comp I.contMDiff).contMDiffOn fun _ hw ↦ hw

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Every `d`-dimensional `C^r` embedded submanifold `Z` of a finite-dimensional boundaryless `C^r`
manifold `(M, I)` carries an induced `C^r` manifold structure modeled on `Fin d → ℝ` (with its
subspace topology) for which `Subtype.val : Z → M` is a `C^r` smooth embedding. -/
theorem IsEmbeddedSubmanifold.exists_inducedManifold_isSmoothEmbedding_of_boundaryless
    {r : ℕ∞ω} [IsManifold I r M] {d : ℕ} {Z : Set M} (hZ : IsEmbeddedSubmanifold I r d Z) :
    ∃ C : ChartedSpace (Fin d → ℝ) Z,
      let _ := C
      IsManifold 𝓘(ℝ, Fin d → ℝ) r Z ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) I r (Subtype.val : Z → M) := by
  classical
  obtain ⟨hd, hZ_charts⟩ := (isEmbeddedSubmanifold_def I r d Z).1 hZ
  choose e hcover hslice hs hi using fun y : Z ↦ hZ_charts y y.property
  let F := Fin d → ℝ
  let G := Fin (Module.finrank ℝ E - d) → ℝ
  have hdim : Module.finrank ℝ (F × G) = Module.finrank ℝ E := by
    simp only [F, G, Module.finrank_prod, Module.finrank_fin_fun]; exact Nat.add_sub_of_le hd
  let A : (F × G) ≃L[ℝ] E := (LinearEquiv.ofFinrankEq (F × G) E hdim).toContinuousLinearEquiv
  let C : ChartedSpace F Z := TauCeti.linearSliceChartedSpace e hslice hcover
  have hM : IsManifold 𝓘(ℝ, F) r Z := TauCeti.isManifold_linearSliceChartedSpace e hslice
    (fun x z hz ↦ (hs x).contMDiffAt ((e x).open_source.mem_nhds hz))
    (fun x z hz ↦ (hi x).contMDiffAt ((e x).open_target.mem_nhds hz)) hcover
  refine ⟨C, hM, ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_,
    IsEmbedding.subtypeVal⟩⟩
  let c := (e x).transHomeomorph (A.toHomeomorph.trans I.toHomeomorph.symm)
  refine (IsImmersionAtOfComplement.mk_of_charts A (TauCeti.linearSliceChart e hslice x) c
    (by simpa only [TauCeti.linearSliceChart_source, mem_preimage] using hcover x) (hcover x)
    (by rw [← TauCeti.linearSliceChartedSpace_chartAt e hslice hcover x]
        exact IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) x)
    (transHomeomorph_mem_maximalAtlas_descent (e x) A (hs x) (hi x))
    (by simpa only [TauCeti.linearSliceChart_source, c,
          OpenPartialHomeomorph.transHomeomorph_source] using Subset.rfl) ?_).isImmersionAt
  intro v hv; rw [OpenPartialHomeomorph.extend_target] at hv
  have hv' : (v, (0 : G)) ∈ (e x).target := by
    have h1 := hv.1; rwa [TauCeti.linearSliceChart_target] at h1
  change I (I.toHomeomorph.symm (A (e x ((TauCeti.linearSliceChart e hslice x).symm v)))) = A (v, 0)
  rw [TauCeti.coe_linearSliceChart_symm_apply e hslice x hv', (e x).right_inv hv']
  exact I.toHomeomorph.apply_symm_apply _

/-- For `1 ≤ r` and any `d`-dimensional `C^r` smooth-embedding manifold structure on a
`d`-dimensional `C^r` embedded submanifold `Z ⊆ M`, the image of `mfderiv Subtype.val p` equals
`Manifold.submanifoldTangentSubspace I Z p.1`. -/
theorem IsEmbeddedSubmanifold.range_mfderiv_subtypeVal
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞ω} [IsManifold I r M] (hr : 1 ≤ r) {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I r d Z) [ChartedSpace F Z] [IsManifold 𝓘(ℝ, F) r Z]
    (hdim : Module.finrank ℝ F = d)
    (hι : IsSmoothEmbedding 𝓘(ℝ, F) I r (Subtype.val : Z → M)) (p : Z) :
    LinearMap.range (mfderiv 𝓘(ℝ, F) I (Subtype.val : Z → M) p).toLinearMap =
      submanifoldTangentSubspace I Z p.val := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hinj : Injective (mfderiv 𝓘(ℝ, F) I (Subtype.val : Z → M) p) :=
    (hι.contMDiff.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (mem_univ p) hr).1
      (TauCeti.isImmersion_iff_forall_isImmersionAt.1 hι.isImmersion p)
  obtain ⟨U, g, hU, hpU, hg, hZU, -, hker⟩ := hZ.exists_local_submersion hr p.property
  have hg_zero :
      g ∘ (Subtype.val : Z → M) =ᶠ[𝓝 p] fun _ ↦ (0 : Fin (Module.finrank ℝ E - d) → ℝ) := by
    filter_upwards [(hU.preimage continuous_subtypeVal).mem_nhds hpU] with q hqU
    have hqZU : (q : M) ∈ Z ∩ U := ⟨q.property, hqU⟩; rw [hZU] at hqZU; exact hqZU.2
  have hcomp_zero : (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) g p.val).comp
      (mfderiv 𝓘(ℝ, F) I (Subtype.val : Z → M) p) = 0 := by
    rw [← mfderiv_comp p ((hg.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt hr0)
      ((hι.contMDiff p).mdifferentiableAt hr0), hg_zero.mfderiv_eq]
    simp only [mfderiv_const, ContinuousLinearMap.comp_zero]
  refine Submodule.eq_of_le_of_finrank_eq
    (by rw [← hker]; rintro _ ⟨v, rfl⟩; exact DFunLike.congr_fun hcomp_zero v) ?_
  rw [LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_tangentSpace, hdim,
    hZ.finrank_submanifoldTangentSubspace hr p.property]

/-- **Intrinsic tangent characterization of restricted submersions**: for `1 ≤ r`, a `C^r` map
`f : M → N` into a finite-dimensional `C^r` manifold `N` restricts to a `C^r` submersion on a
`d`-dimensional `C^r` embedded submanifold `Z ⊆ M` if and only if `mfderiv I J f p` maps
`submanifoldTangentSubspace I Z p` onto `TangentSpace J (f p)` for every `p ∈ Z`. -/
theorem IsEmbeddedSubmanifold.isSubmersion_comp_subtypeVal_iff
    {F E' G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace G]
    {J : ModelWithCorners ℝ E' G} [TopologicalSpace N] [ChartedSpace G N]
    {r : ℕ∞ω} [IsManifold I r M] [IsManifold J r N] (hr : 1 ≤ r) {d : ℕ} {Z : Set M}
    (hZ : IsEmbeddedSubmanifold I r d Z) [ChartedSpace F Z] [IsManifold 𝓘(ℝ, F) r Z]
    (hdim : Module.finrank ℝ F = d) (hι : IsSmoothEmbedding 𝓘(ℝ, F) I r (Subtype.val : Z → M))
    {f : M → N} (hf : ContMDiff I J r f) :
    IsSubmersion 𝓘(ℝ, F) J r (f ∘ (Subtype.val : Z → M)) ↔
      ∀ p ∈ Z, (submanifoldTangentSubspace I Z p).map (mfderiv I J f p).toLinearMap = ⊤ := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hfZ : ContMDiff 𝓘(ℝ, F) J r (f ∘ (Subtype.val : Z → M)) := hf.comp hι.contMDiff
  constructor
  · intro hsub p hpZ
    let q : Z := ⟨p, hpZ⟩
    have hsurj : Surjective (mfderiv 𝓘(ℝ, F) J (f ∘ (Subtype.val : Z → M)) q) :=
      hsub.surjective_mfderiv hr0 q
    rw [mfderiv_comp q ((hf p).mdifferentiableAt hr0) ((hι.contMDiff q).mdifferentiableAt hr0)]
      at hsurj
    rw [← hZ.range_mfderiv_subtypeVal hr hdim hι q, ← LinearMap.range_comp]
    exact LinearMap.range_eq_top.2 hsurj
  · intro htop
    refine (hfZ.isSubmersionOfComplement_of_surjective_mfderiv hr fun q ↦ ?_).isSubmersion
    rw [mfderiv_comp q ((hf q.val).mdifferentiableAt hr0) ((hι.contMDiff q).mdifferentiableAt hr0)]
    refine LinearMap.range_eq_top.1 ?_
    change LinearMap.range ((mfderiv I J f q.val).toLinearMap.comp
      (mfderiv 𝓘(ℝ, F) I (Subtype.val : Z → M) q).toLinearMap) = ⊤
    rw [LinearMap.range_comp, hZ.range_mfderiv_subtypeVal hr hdim hι q]
    exact htop q.val q.property

end EmbeddedSubmanifoldSubmersion

end Manifold
