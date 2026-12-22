/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.DeRham.OpenCoverBootstrap
public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.Instances.Sigma
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Ordinary and Compactly Supported de Rham Cohomology of Disjoint Unions

This module establishes the smooth gluing diffeomorphism `(Σ i, U i) ≃ₘ⟮I, I⟯ ⨆ i, U i` for a
pairwise-disjoint family of open subsets `U : ι → Opens M`, together with the direct-product
identification of ordinary de Rham cohomology and the direct-sum identification of compactly
supported de Rham cohomology on sigma types and pairwise-disjoint open unions.

## Main declarations

* `Manifold.DeRham.isProperMap_sigmaMk`, `Manifold.DeRham.isProperMap_inclusion_iSup_of_disjoint`:
  properness of component inclusions into disjoint unions.
* `Manifold.DeRham.diffeomorphSigmaOfDisjoint`: smooth gluing diffeomorphism
  `(Σ i, U i) ≃ₘ⟮I, I⟯ ⨆ i, U i`.
* `Manifold.DeRham.smoothFormSigmaEquiv`, `Manifold.DeRham.closedFormsSigmaEquiv`:
  forms and closed forms on `Σ i, M i`.
* `Manifold.DeRham.deRhamCohomologySigmaEquiv`,
  `Manifold.DeRham.deRhamCohomologyISupEquivOfDisjoint`,
  `Manifold.DeRham.deRhamCohomologyTopEquivOfDisjoint`:
  `H^k_dR(Σ i, M i) ≃ₗ[ℝ] ∀ i, H^k_dR(M i)` and `H^k_dR(⨆ i, U i) ≃ₗ[ℝ] ∀ i, H^k_dR(U i)`.
* `Manifold.DeRham.csFormsSigmaEquiv`, `Manifold.DeRham.csClosedFormsSigmaEquiv`,
  `Manifold.DeRham.csDeRhamSigmaEquiv`,
  `Manifold.DeRham.csDeRhamISupEquivOfDisjoint`,
  `Manifold.DeRham.csDeRhamTopEquivOfDisjoint`:
  `H^k_c(Σ i, M i) ≃ₗ[ℝ] ⨁ i, H^k_c(M i)` and `H^k_c(⨆ i, U i) ≃ₗ[ℝ] ⨁ i, H^k_c(U i)`.

## References

* Alice Petrov, *The Essence of de Rham Cohomology*, arXiv:2411.06296 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold DirectSum

namespace Manifold.DeRham

open TauCeti

/-! ### Smooth gluing of pairwise-disjoint open subsets and sigma-type helpers -/

section DisjointUnionManifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
/-- `Sigma.mk i : M i → Σ j, M j` is a proper map (being a closed embedding). -/
theorem isProperMap_sigmaMk {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] (i : ι) :
    IsProperMap (Sigma.mk i : M i → Σ j, M j) := Topology.IsClosedEmbedding.sigmaMk.isProperMap
section OpensDisjoint
variable [TopologicalSpace M] [ChartedSpace H M]
/-- For a pairwise-disjoint family `U : ι → Opens M`, `Opens.inclusion (le_iSup U i)` has closed
image and is therefore proper. -/
theorem isProperMap_inclusion_iSup_of_disjoint {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (i : ι) : IsProperMap (Opens.inclusion (le_iSup U i)) := by
  have hcl : IsClosed (Set.range (Opens.inclusion (le_iSup U i))) := by
    rw [← isOpen_compl_iff, show (Set.range (Opens.inclusion (le_iSup U i)))ᶜ =
        ⋃ (j : ι), ⋃ (_ : j ≠ i), {x : ↥(⨆ k, U k) | (x : M) ∈ U j} from by
      ext x; simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hx; obtain ⟨j, hj⟩ := Opens.mem_iSup.mp x.property
        exact ⟨j, fun hji ↦ hx ⟨⟨x.val, hji ▸ hj⟩, Subtype.ext rfl⟩, hj⟩
      · rintro ⟨j, hji, hxj⟩ ⟨y, rfl⟩
        have hbot : (y : M) ∈ (U j ⊓ U i : Opens M) := ⟨hxj, y.property⟩
        rw [(hU hji).eq_bot] at hbot; exact hbot]
    exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (U j).isOpen.preimage continuous_subtypeVal
  exact (Topology.IsClosedEmbedding.mk (Topology.IsEmbedding.inclusion (le_iSup U i))
    hcl).isProperMap

private def sigmaOfDisjointInv {ι : Type*} (U : ι → Opens M) (x : ↥(⨆ i, U i)) : Σ i, U i :=
  ⟨(Opens.mem_iSup.mp x.property).choose, ⟨x.val, (Opens.mem_iSup.mp x.property).choose_spec⟩⟩

private theorem sigmaOfDisjointInv_eq_mk {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) {i : ι} {x : M} (hxU : x ∈ U i) (hx : x ∈ ⨆ j, U j) :
    sigmaOfDisjointInv U ⟨x, hx⟩ = ⟨i, ⟨x, hxU⟩⟩ := by
  have hj := (Opens.mem_iSup.mp hx).choose_spec
  have hij : (Opens.mem_iSup.mp hx).choose = i := by
    by_contra hne; have hbot : x ∈ (U _ ⊓ U i : Opens M) := ⟨hj, hxU⟩
    rw [(hU hne).eq_bot] at hbot; exact hbot
  exact Sigma.ext hij (by cases hij; rfl)

private theorem contMDiff_sigmaOfDisjointInv {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) : ContMDiff I I ∞ (sigmaOfDisjointInv U) := fun x ↦ by
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp x.property
  let V : Opens ↥(⨆ k, U k) := opensComapSubtype (⨆ k, U k) (U i)
  have hloc : sigmaOfDisjointInv U ∘ (Subtype.val : V → ↥(⨆ k, U k)) =
      Sigma.mk i ∘ (opensSubtypeEquiv (I := I) (n := ∞) (le_iSup U i)).symm := by
    funext y
    have hyV : (y.val : M) ∈ U i := (mem_opensComapSubtype (⨆ k, U k) (U i) y.val).mp y.property
    refine (sigmaOfDisjointInv_eq_mk U hU hyV y.val.property).trans ?_
    congr 1; exact Subtype.ext (opensSubtypeEquiv_symm_apply_coe (le_iSup U i) y).symm
  have hcomp : ContMDiffAt I I ∞ (sigmaOfDisjointInv U ∘ (Subtype.val : V → ↥(⨆ k, U k)))
      ⟨x, (mem_opensComapSubtype _ _ _).mpr hxi⟩ := by
    rw [hloc]; exact ((contMDiff_sigmaMk (M := fun j ↦ ↥(U j)) i).comp
      (opensSubtypeEquiv (I := I) (n := ∞) (le_iSup U i)).symm.contMDiff)
      ⟨x, (mem_opensComapSubtype _ _ _).mpr hxi⟩
  have hi := isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U := V)
    ⟨x, (mem_opensComapSubtype _ _ _).mpr hxi⟩
  exact (hcomp.comp_of_eq hi.contMDiffAt_localInverse
    (hi.localInverse_left_inv hi.localInverse_mem_target)).congr_of_eventuallyEq
    (hi.localInverse_eventuallyEq_right.mono fun _ hy ↦ congrArg (sigmaOfDisjointInv U) hy.symm)

/-- **Smooth gluing of pairwise-disjoint open subsets.** A pairwise-disjoint family
`U : ι → Opens M` glues smoothly to identify `Σ i, U i` with `⨆ i, U i`. -/
def diffeomorphSigmaOfDisjoint {ι : Type*} (U : ι → Opens M) (hU : Pairwise (Disjoint on U)) :
    (Σ i, U i) ≃ₘ⟮I, I⟯ ↥(⨆ i, U i) where
  toFun p := Opens.inclusion (le_iSup U p.1) p.2; invFun := sigmaOfDisjointInv U
  left_inv := fun ⟨i, x⟩ ↦ sigmaOfDisjointInv_eq_mk U hU x.property (Opens.inclusion
      (le_iSup U i) x).property
  right_inv _ := Subtype.ext rfl
  contMDiff_toFun := contMDiff_sigma_iff.mpr fun i ↦ contMDiff_inclusion (le_iSup U i)
  contMDiff_invFun := contMDiff_sigmaOfDisjointInv (I := I) U hU

@[simp] theorem diffeomorphSigmaOfDisjoint_mk {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (i : ι) (x : U i) :
    diffeomorphSigmaOfDisjoint (I := I) U hU ⟨i, x⟩ = Opens.inclusion (le_iSup U i) x := by
  rw [diffeomorphSigmaOfDisjoint]; rfl

@[simp] theorem diffeomorphSigmaOfDisjoint_symm_inclusion {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (i : ι) (x : U i) :
    (diffeomorphSigmaOfDisjoint (I := I) U hU).symm (Opens.inclusion (le_iSup U i) x) = ⟨i, x⟩ :=
  (diffeomorphSigmaOfDisjoint (I := I) U hU).symm_apply_apply ⟨i, x⟩
end OpensDisjoint
end DisjointUnionManifold

/-! ### Ordinary and compactly supported de Rham cohomology of disjoint unions -/

section DisjointUnionCohomology
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
private theorem deRhamCohomology_map_congr {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 2 M']
    {f g : M → M'} (h : f = g) (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g) (k : ℕ) :
    deRhamCohomology.map f hf k = deRhamCohomology.map g hg k := by subst h; rfl

private theorem csDeRham_map_congr {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I 2 M'] {f g : M → M'} (h : f = g) (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) (hfp : IsProperMap f) (hgp : IsProperMap g) (k : ℕ) :
    compactlySupportedDeRhamCohomology.map f hf hfp k =
      compactlySupportedDeRhamCohomology.map g hg hgp k := by subst h; rfl

private def sigmaRetract {ι : Type*} {M : ι → Type*} (dec : DecidableEq ι) {i : ι} (x₀ : M i)
    (p : Σ j, M j) : M i := if h : p.1 = i then h ▸ p.2 else x₀

private theorem contMDiff_sigmaRetract {ι : Type*} {M : ι → Type*} (dec : DecidableEq ι)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] {i : ι} (x₀ : M i) :
    ContMDiff I I ∞ (sigmaRetract dec x₀) := contMDiff_sigma_iff.mpr fun j ↦ by
  by_cases h : j = i
  · subst h; rw [show sigmaRetract dec x₀ ∘ Sigma.mk j = id from
      funext fun _ ↦ by simp [sigmaRetract]]; exact contMDiff_id
  · rw [show sigmaRetract dec x₀ ∘ Sigma.mk j = fun _ ↦ x₀ from
      funext fun _ ↦ by simp [sigmaRetract, h]]; exact contMDiff_const

private theorem sigmaRetract_comp_sigmaMk {ι : Type*} {M : ι → Type*} (dec : DecidableEq ι)
    {i : ι} (x₀ : M i) : sigmaRetract dec x₀ ∘ Sigma.mk i = id :=
  funext fun _ ↦ by simp [sigmaRetract]

private theorem sigmaRetract_apply_mk {ι : Type*} {M : ι → Type*} (dec : DecidableEq ι)
    {i : ι} (x₀ x : M i) : sigmaRetract dec x₀ ⟨i, x⟩ = x := by simp [sigmaRetract]

private def sigmaChoice {ι : Type*} {M : ι → Type*} {i : ι} (h : Nonempty (M i)) : M i :=
  Classical.choice h

private theorem mpullback_apply_eventuallyEq_id {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f : M → M} {x : M} (hfg : f =ᶠ[𝓝 x] id) (φ : RoughForm I M F k) :
    TauCeti.mpullback I I f φ x = φ x := by
  have hder : ∀ u : TangentSpace I x, mfderiv I I f x u = u := fun _ ↦ by
    rw [hfg.mfderiv_eq, mfderiv_id]; rfl
  ext v; rw [TauCeti.mpullback_apply]; simp_rw [hder]
  exact DFunLike.congr_fun (congrArg (show M → E [⋀^Fin k]→L[ℝ] F from φ) hfg.eq_of_nhds) _

section SigmaForms
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] {k : ℕ}

private def sigmaAssemble (ψ : ∀ i, SmoothForm I (M i) F k) : SmoothForm I (Σ i, M i) F k := by
  refine ⟨fun p ↦ (SmoothForm.mpullback (sigmaRetract (Classical.decEq ι) (sigmaChoice ⟨p.2⟩))
    (contMDiff_sigmaRetract _ _) (ψ p.1)).val p, ?_⟩
  refine ((isSmoothForm_def (I := I) (F := F) ∞ _).mpr ?_).mem_smoothBundleForms
  rintro ⟨i, x₀⟩; let r := sigmaRetract (Classical.decEq ι) (sigmaChoice (M := M) ⟨x₀⟩)
  refine (SmoothForm.mpullback r (contMDiff_sigmaRetract _ _) (ψ i)).contMDiff.contMDiffAt
    |>.congr_of_eventuallyEq ?_
  filter_upwards [IsOpenEmbedding.sigmaMk.isOpen_range.mem_nhds ⟨x₀, rfl⟩] with q ⟨_, hq⟩
  subst hq; rfl

private theorem sigmaAssemble_apply_mk (ψ : ∀ i, SmoothForm I (M i) F k) (i : ι) (x : M i) :
    (sigmaAssemble ψ).val ⟨i, x⟩ = (SmoothForm.mpullback (sigmaRetract (Classical.decEq ι)
      (sigmaChoice (M := M) ⟨x⟩)) (contMDiff_sigmaRetract _ _) (ψ i)).val ⟨i, x⟩ := rfl

private theorem mpullback_sigmaMk_sigmaAssemble (ψ : ∀ i, SmoothForm I (M i) F k) (i : ι) :
    SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) (sigmaAssemble ψ) = ψ i := by
  apply Subtype.ext; funext x; let r := sigmaRetract (Classical.decEq ι) (sigmaChoice (M := M) ⟨x⟩)
  have h1 : (SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) (sigmaAssemble ψ)).val x =
      TauCeti.mpullback I I (Sigma.mk i) (TauCeti.mpullback I I r (ψ i).val) x := by
    ext v; rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply, TauCeti.mpullback_apply,
      sigmaAssemble_apply_mk, SmoothForm.coe_mpullback]
  rw [h1, ← TauCeti.mpullback_comp ((contMDiff_sigmaMk (n := ∞) i).mdifferentiable (by simp))
    ((contMDiff_sigmaRetract (M := M) _ _).mdifferentiable (by simp)),
    sigmaRetract_comp_sigmaMk, TauCeti.mpullback_id]

private theorem sigmaAssemble_mpullback_sigmaMk (φ : SmoothForm I (Σ i, M i) F k) :
    sigmaAssemble (fun i ↦ SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) φ) = φ := by
  apply Subtype.ext; funext ⟨i, x⟩
  let r := sigmaRetract (Classical.decEq ι) (sigmaChoice (M := M) ⟨x⟩)
  have hev : (Sigma.mk i ∘ r : (Σ j, M j) → Σ j, M j) =ᶠ[𝓝 ⟨i, x⟩] id := by
    filter_upwards [IsOpenEmbedding.sigmaMk.isOpen_range.mem_nhds ⟨x, rfl⟩] with q ⟨y, hq⟩
    subst hq; change Sigma.mk i (r ⟨i, y⟩) = ⟨i, y⟩; dsimp only [r]; rw [sigmaRetract_apply_mk]
  rw [sigmaAssemble_apply_mk, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
    ← TauCeti.mpullback_comp ((contMDiff_sigmaRetract (M := M) _ _).mdifferentiable (by simp))
      ((contMDiff_sigmaMk (n := ∞) i).mdifferentiable (by simp))]
  exact mpullback_apply_eventuallyEq_id hev φ.val
end SigmaForms

section SigmaEquiv
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (M : ι → Type*)
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]

/-- **Smooth forms on a disjoint union.** Smooth `k`-forms on `Σ i, M i` identify linearly with
families of smooth `k`-forms on the components `M i`. -/
def smoothFormSigmaEquiv (k : ℕ) :
    SmoothForm I (Σ i, M i) F k ≃ₗ[ℝ] ∀ i, SmoothForm I (M i) F k where
  toFun φ i := SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) φ
  invFun := sigmaAssemble; map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _; left_inv := sigmaAssemble_mpullback_sigmaMk
  right_inv ψ := funext fun i ↦ mpullback_sigmaMk_sigmaAssemble ψ i

variable {F M} in
@[simp] theorem smoothFormSigmaEquiv_apply {k : ℕ} (φ : SmoothForm I (Σ i, M i) F k) (i : ι) :
    smoothFormSigmaEquiv F M k φ i =
      SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) φ := by
  rw [smoothFormSigmaEquiv]; rfl

variable {F M} in
@[simp] theorem mpullback_sigmaMk_smoothFormSigmaEquiv_symm {k : ℕ}
    (ψ : ∀ i, SmoothForm I (M i) F k) (i : ι) :
    SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i)
      ((smoothFormSigmaEquiv F M k).symm ψ) = ψ i := by
  rw [smoothFormSigmaEquiv]; exact mpullback_sigmaMk_sigmaAssemble ψ i

variable {F M} in
theorem mextDerivₗ_smoothFormSigmaEquiv_symm {k : ℕ} (ψ : ∀ i, SmoothForm I (M i) F k) :
    mextDerivₗ I k ((smoothFormSigmaEquiv F M k).symm ψ) =
      (smoothFormSigmaEquiv F M (k + 1)).symm fun i ↦ mextDerivₗ I k (ψ i) := by
  apply (smoothFormSigmaEquiv F M (k + 1)).injective; ext i : 1
  rw [smoothFormSigmaEquiv_apply, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_sigmaMk_smoothFormSigmaEquiv_symm, smoothFormSigmaEquiv_apply,
    mpullback_sigmaMk_smoothFormSigmaEquiv_symm]
end SigmaEquiv

section OrdinarySigma
variable {ι : Type*} (M : ι → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]
/-- **Closed forms on a disjoint union.** -/
def closedFormsSigmaEquiv (k : ℕ) :
    closedForms I (Σ i, M i) k ≃ₗ[ℝ] ∀ i, closedForms I (M i) k where
  toFun φ i := ⟨SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) φ.val,
    (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr <| by
      rw [SmoothForm.mextDerivₗ_mpullback,
          (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp φ.property,
        map_zero]⟩
  invFun ψ := ⟨(smoothFormSigmaEquiv ℝ M k).symm fun i ↦ (ψ i).val,
    (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr <| by
      rw [mextDerivₗ_smoothFormSigmaEquiv_symm, show (fun i ↦ mextDerivₗ I k (ψ i).val) = 0 from
        funext fun i ↦ (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp (ψ i).property, map_zero]⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (map_add _ _ _)
  map_smul' _ _ := funext fun _ ↦ Subtype.ext (map_smul _ _ _)
  left_inv φ := Subtype.ext ((smoothFormSigmaEquiv ℝ M k).left_inv φ.val)
  right_inv ψ := funext fun i ↦ Subtype.ext
    (mpullback_sigmaMk_smoothFormSigmaEquiv_symm (fun j ↦ (ψ j).val) i)

@[simp] theorem closedFormsSigmaEquiv_apply (k : ℕ) (φ : closedForms I (Σ i, M i) k) (i : ι) :
    closedFormsSigmaEquiv M k φ i =
      closedForms.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) k φ := by
  apply Subtype.ext; rw [closedForms.coe_mpullback, closedFormsSigmaEquiv]; rfl

/-- **Ordinary de Rham cohomology of a disjoint union is the direct product.** For any family of
`C^∞` manifolds `(M : ι → Type*)`, pullback along component inclusions induces
`H^k_dR(Σ i, M i) ≃ₗ[ℝ] ∀ i, H^k_dR(M i)`. -/
def deRhamCohomologySigmaEquiv (k : ℕ) :
    deRhamCohomology I (Σ i, M i) k ≃ₗ[ℝ] ∀ i, deRhamCohomology I (M i) k :=
  let mkPi : (∀ i, closedForms I (M i) k) →ₗ[ℝ] ∀ i, deRhamCohomology I (M i) k :=
    LinearMap.pi fun i ↦ (deRhamCohomology.mk I k).comp (LinearMap.proj i)
  let hsurj : Function.Surjective mkPi := fun ψ ↦ by
    choose φ hφ using fun i ↦ deRhamCohomology.mk_surjective I k (ψ i); exact ⟨φ, funext hφ⟩
  let invLin : (∀ i, deRhamCohomology I (M i) k) →ₗ[ℝ] deRhamCohomology I (Σ i, M i) k :=
    LinearMap.liftOfSurjective (R := ℝ) (M := ∀ i, closedForms I (M i) k) (f := mkPi) hsurj
      ⟨(deRhamCohomology.mk I k).comp (closedFormsSigmaEquiv M k).symm.toLinearMap, fun ψ hψ ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          deRhamCohomology.mk_eq_zero_iff]
        have hex (i : ι) : (ψ i).val ∈ exactForms I (M i) k :=
          (deRhamCohomology.mk_eq_zero_iff I k (ψ i)).mp (congrFun hψ i)
        cases k with
        | zero =>
          rw [exactForms_zero, Submodule.mem_bot]; change ((smoothFormSigmaEquiv ℝ M 0).symm _) = 0
          rw [show (fun i ↦ (ψ i).val) = 0 from funext fun i ↦
            (Submodule.mem_bot ℝ).mp (by simpa [exactForms_zero] using hex i), map_zero]
        | succ k =>
          simp only [exactForms_succ, LinearMap.mem_range] at hex; choose α hα using hex
          rw [exactForms_succ, LinearMap.mem_range]; refine ⟨(smoothFormSigmaEquiv ℝ M k).symm α,
            by rw [mextDerivₗ_smoothFormSigmaEquiv_symm]
               exact congrArg (smoothFormSigmaEquiv ℝ M (k + 1)).symm (funext hα)⟩⟩
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun i ↦ deRhamCohomology.map (Sigma.mk i) (contMDiff_sigmaMk i) k) invLin
    (LinearMap.ext fun ψ ↦ by
      obtain ⟨φ, rfl⟩ := hsurj ψ
      change (LinearMap.pi fun i ↦ deRhamCohomology.map (Sigma.mk i) (contMDiff_sigmaMk i) k)
        (invLin (mkPi φ)) = mkPi φ
      rw [LinearMap.equivOfSurjective_apply]; ext i
      change deRhamCohomology.map (Sigma.mk i) (contMDiff_sigmaMk i) k
        (deRhamCohomology.mk I k ((closedFormsSigmaEquiv M k).symm φ)) =
        deRhamCohomology.mk I k (φ i)
      rw [deRhamCohomology.map_mk, ← closedFormsSigmaEquiv_apply M k,
        (closedFormsSigmaEquiv M k).apply_symm_apply])
    (LinearMap.ext fun c ↦ by
      obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
      have hmk : (LinearMap.pi fun i ↦ deRhamCohomology.map (Sigma.mk i) (contMDiff_sigmaMk i) k)
          (deRhamCohomology.mk I k φ) = mkPi (closedFormsSigmaEquiv M k φ) := by
        ext i; rw [LinearMap.pi_apply, deRhamCohomology.map_mk, ← closedFormsSigmaEquiv_apply M k]
        rfl
      rw [LinearMap.comp_apply, hmk]; change invLin (mkPi _) = deRhamCohomology.mk I k φ
      rw [LinearMap.equivOfSurjective_apply]
      exact congrArg (deRhamCohomology.mk I k) ((closedFormsSigmaEquiv M k).symm_apply_apply φ))

@[simp] theorem deRhamCohomologySigmaEquiv_apply (k : ℕ) (c : deRhamCohomology I (Σ i, M i) k)
    (i : ι) : deRhamCohomologySigmaEquiv M k c i =
      deRhamCohomology.map (Sigma.mk i) (contMDiff_sigmaMk i) k c := by
  rw [deRhamCohomologySigmaEquiv, LinearEquiv.coe_ofLinearMap]; rfl
end OrdinarySigma
section OrdinaryOpens
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- **Ordinary de Rham cohomology of a pairwise-disjoint union of open subsets is the direct
product.** -/
def deRhamCohomologyISupEquivOfDisjoint {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    deRhamCohomology I ↥(⨆ i, U i) k ≃ₗ[ℝ] ∀ i, deRhamCohomology I ↥(U i) k :=
  (deRhamCohomology.equivOfDiffeomorph (diffeomorphSigmaOfDisjoint U hU) k).trans
    (deRhamCohomologySigmaEquiv (fun i ↦ ↥(U i)) k)

@[simp] theorem deRhamCohomologyISupEquivOfDisjoint_apply {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (k : ℕ) (c : deRhamCohomology I ↥(⨆ i, U i) k) (i : ι) :
    deRhamCohomologyISupEquivOfDisjoint U hU k c i =
      deRhamCohomology.map (Opens.inclusion (le_iSup U i))
        (contMDiff_inclusion (le_iSup U i)) k c := by
  rw [deRhamCohomologyISupEquivOfDisjoint, LinearEquiv.trans_apply,
    deRhamCohomologySigmaEquiv_apply, deRhamCohomology.equivOfDiffeomorph_apply,
    ← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
  exact congrFun (congrArg DFunLike.coe
    (deRhamCohomology_map_congr (I := I) (funext fun x ↦ by simp) _ _ k)) c

/-- When a pairwise-disjoint family `U : ι → Opens M` covers `M` (`⨆ i, U i = ⊤`), ordinary
de Rham cohomology of `M` is the direct product of the cohomologies of the `U i`. -/
def deRhamCohomologyTopEquivOfDisjoint {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤) (k : ℕ) :
    deRhamCohomology I M k ≃ₗ[ℝ] ∀ i, deRhamCohomology I ↥(U i) k :=
  (deRhamCohomology.equivOfDiffeomorph (Diffeomorph.ofTop (⨆ i, U i) htop) k).trans
    (deRhamCohomologyISupEquivOfDisjoint U hU k)

@[simp] theorem deRhamCohomologyTopEquivOfDisjoint_apply {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤) (k : ℕ)
    (c : deRhamCohomology I M k) (i : ι) :
    deRhamCohomologyTopEquivOfDisjoint U hU htop k c i =
      deRhamCohomology.map (Subtype.val : U i → M) contMDiff_subtypeVal k c := by
  rw [deRhamCohomologyTopEquivOfDisjoint, LinearEquiv.trans_apply,
    deRhamCohomologyISupEquivOfDisjoint_apply, deRhamCohomology.equivOfDiffeomorph_apply,
    ← LinearMap.comp_apply, ← deRhamCohomology.map_comp]
  exact congrFun (congrArg DFunLike.coe
    (deRhamCohomology_map_congr (I := I) (by ext; simp [Diffeomorph.coe_ofTop]) _ _ k)) c
end OrdinaryOpens

section CompactSupportSigma
private theorem finset_sum_single_apply {ι : Type*} [DecidableEq ι] {Y : ι → Type*}
    [∀ i, AddCommMonoid (Y i)] (s : Finset ι) (f : ∀ i, Y i)
    (hf : ∀ i, f i ≠ 0 → i ∈ s) (j : ι) : (∑ i ∈ s, DFinsupp.single i (f i)) j = f j := by
  rw [DirectSum.sum_apply]; by_cases hjs : j ∈ s
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ DFinsupp.single_eq_of_ne hij.symm)
      (fun h ↦ absurd hjs h), DFinsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun i hi ↦ DFinsupp.single_eq_of_ne (by rintro rfl; exact hjs hi)]
    by_contra hne; exact hjs (hf j (Ne.symm hne))

private def dfinsuppFiniteLinear {ι : Type*} [DecidableEq ι] {X : Type*} {Y : ι → Type*}
    [AddCommMonoid X] [Module ℝ X] [∀ i, AddCommMonoid (Y i)] [∀ i, Module ℝ (Y i)]
    (comp : X →ₗ[ℝ] ∀ i, Y i) (hfin : ∀ x : X, {i | comp x i ≠ 0}.Finite) : X →ₗ[ℝ] ⨁ i, Y i where
  toFun x := ∑ i ∈ (hfin x).toFinset, DFinsupp.single i (comp x i)
  map_add' x y := DFinsupp.ext fun j ↦ by
    have h {z} := finset_sum_single_apply (hfin z).toFinset (comp z)
      (fun _ hi ↦ (Set.Finite.mem_toFinset _).mpr hi) j
    rw [DFinsupp.add_apply, h, h, h, map_add, Pi.add_apply]
  map_smul' c x := DFinsupp.ext fun j ↦ by
    have h {z} := finset_sum_single_apply (hfin z).toFinset (comp z)
      (fun _ hi ↦ (Set.Finite.mem_toFinset _).mpr hi) j
    rw [DFinsupp.smul_apply, RingHom.id_apply, h, h, map_smul, Pi.smul_apply]

private theorem dfinsuppFiniteLinear_apply {ι : Type*} [DecidableEq ι] {X : Type*} {Y : ι → Type*}
    [AddCommMonoid X] [Module ℝ X] [∀ i, AddCommMonoid (Y i)] [∀ i, Module ℝ (Y i)]
    (comp : X →ₗ[ℝ] ∀ i, Y i) (hfin : ∀ x : X, {i | comp x i ≠ 0}.Finite) (x : X) (j : ι) :
    dfinsuppFiniteLinear comp hfin x j = comp x j :=
  finset_sum_single_apply _ _ (fun _ hi ↦ (Set.Finite.mem_toFinset _).mpr hi) j

private def linearEquivDirectSumOfFinite {ι : Type*} [DecidableEq ι] {X : Type*} {Y : ι → Type*}
    [AddCommMonoid X] [Module ℝ X] [∀ i, AddCommMonoid (Y i)] [∀ i, Module ℝ (Y i)]
    [∀ i, DecidableEq (Y i)] (comp : X →ₗ[ℝ] ∀ i, Y i) (hfin : ∀ x : X, {i | comp x i ≠ 0}.Finite)
    (ext : ∀ i, Y i →ₗ[ℝ] X)
    (hright : ∀ i (y : Y i) j, comp (ext i y) j = if h : j = i then h ▸ y else 0)
    (hleft : ∀ x : X, (∑ i ∈ (dfinsuppFiniteLinear comp hfin x).support,
      ext i (dfinsuppFiniteLinear comp hfin x i)) = x) : X ≃ₗ[ℝ] ⨁ i, Y i :=
  LinearEquiv.ofLinearMap (dfinsuppFiniteLinear comp hfin) (DirectSum.toModule ℝ ι X ext)
    (DFinsupp.lhom_ext fun i y ↦ DFinsupp.ext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        show DirectSum.toModule ℝ ι X ext (DFinsupp.single i y) = ext i y from
          DirectSum.toModule_lof (M := Y) (φ := ext) ℝ i y,
        dfinsuppFiniteLinear_apply, hright i y j]
      by_cases hji : j = i <;> [ (subst hji; simp) ; simp [hji, Ne.symm hji] ])
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      have h : DirectSum.toModule ℝ ι X ext (dfinsuppFiniteLinear comp hfin x) =
          ∑ i ∈ (dfinsuppFiniteLinear comp hfin x).support,
            ext i (dfinsuppFiniteLinear comp hfin x i) := by
        change DFinsupp.sumAddHom _ (dfinsuppFiniteLinear comp hfin x) = _
        rw [DFinsupp.sumAddHom_apply, DFinsupp.sum]; rfl
      exact h.trans (hleft x))

variable {ι : Type*} (M : ι → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)]

private theorem sigma_compact_left_inv_aux [DecidableEq ι] {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
    {k : ℕ} {Y : ι → Type*} [∀ i, AddCommMonoid (Y i)] [∀ i, Module ℝ (Y i)]
    [∀ i, DecidableEq (Y i)] (toSmooth : ∀ i, Y i →ₗ[ℝ] SmoothForm I (M i) ℝ k)
    (ext : ∀ i, Y i → SmoothForm I (Σ j, M j) ℝ k)
    (hext : ∀ i y, ext i y = (smoothFormSigmaEquiv ℝ M k).symm (Pi.single i (toSmooth i y)))
    (φ : SmoothForm I (Σ i, M i) ℝ k) (f : ⨁ i, Y i)
    (hf : ∀ i, toSmooth i (f i) = SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) φ) :
    (∑ j ∈ f.support, ext j (f j)) = φ := by
  apply (smoothFormSigmaEquiv ℝ M k).injective; ext i : 1
  rw [map_sum, smoothFormSigmaEquiv_apply, Finset.sum_apply]; simp_rw [smoothFormSigmaEquiv_apply]
  have hsum : ∀ j ∈ f.support,
      SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) (ext j (f j)) =
        if j = i then SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) φ else 0 := by
    intro j _; rw [hext, mpullback_sigmaMk_smoothFormSigmaEquiv_symm]; split_ifs with hji
    · subst hji; rw [Pi.single_eq_same, hf]
    · rw [Pi.single_eq_of_ne (Ne.symm hji)]
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq']; split_ifs with hi
  · rfl
  · have h0 := DFinsupp.notMem_support_iff.mp hi; have hfi := hf i; rw [h0, map_zero] at hfi
    exact hfi

private theorem mem_compactlySupportedForms_mpullback_sigmaMk {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
    {k : ℕ} (φ : compactlySupportedForms I (Σ i, M i) k) (i : ι) :
    SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) φ.val ∈
      compactlySupportedForms I (M i) k := by
  rw [mem_compactlySupportedForms, SmoothForm.coe_mpullback]
  exact RoughForm.isCompact_tsupport_mpullback (isProperMap_sigmaMk i)
    ((mem_compactlySupportedForms I).mp φ.property)

private theorem finite_support_mpullback_sigmaMk {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] {k : ℕ}
    (φ : compactlySupportedForms I (Σ i, M i) k) :
    {i : ι | SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) φ.val ≠ 0}.Finite := by
  have hK : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ.val.val) :=
    (mem_compactlySupportedForms I).mp φ.property
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun i ↦ Set.range (Sigma.mk i : M i → Σ j, M j))
    (fun i ↦ IsOpenEmbedding.sigmaMk.isOpen_range) fun p _ ↦ Set.mem_iUnion.mpr ⟨p.1, p.2, rfl⟩
  refine s.finite_toSet.subset fun i hi ↦ ?_; by_contra his; apply hi; apply Subtype.ext; funext x
  have hxK : (⟨i, x⟩ : Σ j, M j) ∉ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) φ.val.val := fun h ↦ by
    obtain ⟨j, hj, y, hy⟩ := Set.mem_iUnion₂.mp (hs h); exact his ((Sigma.mk.inj_iff.mp hy).1 ▸ hj)
  rw [SmoothForm.coe_mpullback]; exact TauCeti.mpullback_apply_eq_zero
    (_root_.image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) hxK)

private theorem isCompact_tsupport_extendByZeroSigma_aux [DecidableEq ι] {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
    {k : ℕ} (i : ι) (ψ : compactlySupportedForms I (M i) k) :
    IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      ((smoothFormSigmaEquiv ℝ M k).symm (Pi.single i ψ.val)).val) := by
  have hK : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ψ.val.val) :=
    (mem_compactlySupportedForms I).mp ψ.property
  refine (hK.image continuous_sigmaMk).of_isClosed_subset (_root_.isClosed_tsupport _) ?_
  rintro ⟨j, y⟩ hp
  have hj : j = i := by
    by_contra hji; refine absurd hp (_root_.notMem_tsupport_iff_eventuallyEq.mpr ?_)
    filter_upwards [IsOpenEmbedding.sigmaMk.isOpen_range.mem_nhds ⟨y, rfl⟩] with q ⟨z, hz⟩
    subst hz; change (sigmaAssemble (Pi.single i ψ.val)).val ⟨j, z⟩ = 0
    rw [sigmaAssemble_apply_mk, Pi.single_eq_of_ne hji, map_zero]; rfl
  subst hj; refine ⟨y, ?_, rfl⟩; by_contra hyK
  refine absurd hp (_root_.notMem_tsupport_iff_eventuallyEq.mpr ?_)
  have hopen : IsOpen (Sigma.mk j '' (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ψ.val.val)ᶜ) :=
    IsOpenEmbedding.sigmaMk.isOpenMap _ (_root_.isClosed_tsupport _).isOpen_compl
  filter_upwards [hopen.mem_nhds ⟨y, hyK, rfl⟩] with q ⟨z, hz, hq⟩
  subst hq; change (sigmaAssemble (Pi.single j ψ.val)).val ⟨j, z⟩ = 0
  rw [sigmaAssemble_apply_mk, Pi.single_eq_same, SmoothForm.coe_mpullback]
  apply TauCeti.mpullback_apply_eq_zero; rw [sigmaRetract_apply_mk]
  exact _root_.image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) hz

/-- Extension by zero of a compactly supported smooth form from a component `M i` to `Σ j, M j`. -/
def csFormsExtendByZeroSigma (k : ℕ) (i : ι) :
    compactlySupportedForms I (M i) k →ₗ[ℝ] compactlySupportedForms I (Σ j, M j) k :=
  { toFun := fun ψ ↦ by
      classical
      exact ⟨(smoothFormSigmaEquiv ℝ M k).symm (Pi.single i ψ.val),
        (mem_compactlySupportedForms I).mpr (isCompact_tsupport_extendByZeroSigma_aux i ψ)⟩
    map_add' := fun _ _ ↦ by
      classical
      exact Subtype.ext <| by simp [Pi.single_add]
    map_smul' := fun _ _ ↦ by
      classical
      exact Subtype.ext <| by simp [Pi.single_smul] }

@[simp] theorem coe_csFormsExtendByZeroSigma (k : ℕ) [DecidableEq ι] (i : ι)
    (ψ : compactlySupportedForms I (M i) k) :
    (csFormsExtendByZeroSigma M k i ψ : SmoothForm I (Σ j, M j) ℝ k) =
      (smoothFormSigmaEquiv ℝ M k).symm (Pi.single i ψ.val) := by
  classical
  change (smoothFormSigmaEquiv ℝ M k).symm (@Pi.single ι _ _ (Classical.decEq ι) i ψ.val) = _
  congr 2; exact Subsingleton.elim _ _

@[simp] theorem mpullback_sigmaMk_csFormsExtendByZeroSigma_same (k : ℕ) (i : ι)
    (ψ : compactlySupportedForms I (M i) k) :
    SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i)
        (csFormsExtendByZeroSigma M k i ψ).val = ψ.val := by
  classical
  rw [coe_csFormsExtendByZeroSigma, mpullback_sigmaMk_smoothFormSigmaEquiv_symm,
    Pi.single_eq_same]

@[simp] theorem mpullback_sigmaMk_csFormsExtendByZeroSigma_of_ne (k : ℕ) {i j : ι}
    (hij : j ≠ i) (ψ : compactlySupportedForms I (M i) k) :
    SmoothForm.mpullback (Sigma.mk j) (contMDiff_sigmaMk j)
        (csFormsExtendByZeroSigma M k i ψ).val = 0 := by
  classical
  rw [coe_csFormsExtendByZeroSigma, mpullback_sigmaMk_smoothFormSigmaEquiv_symm,
    Pi.single_eq_of_ne hij]

/-- **Compactly supported smooth forms on a disjoint union form the direct sum.** -/
def csFormsSigmaEquiv (k : ℕ) :
    compactlySupportedForms I (Σ i, M i) k ≃ₗ[ℝ] ⨁ i, compactlySupportedForms I (M i) k := by
  classical
  let comp : compactlySupportedForms I (Σ i, M i) k →ₗ[ℝ]
      ∀ i, compactlySupportedForms I (M i) k := LinearMap.pi fun i ↦
    { toFun := fun φ ↦ ⟨SmoothForm.mpullback (Sigma.mk i) (contMDiff_sigmaMk i) φ.val,
        mem_compactlySupportedForms_mpullback_sigmaMk φ i⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let hfin : ∀ φ, {i | comp φ i ≠ 0}.Finite := fun φ ↦
    (finite_support_mpullback_sigmaMk φ).subset fun i hi ↦ by simpa [comp, Subtype.ext_iff] using hi
  refine linearEquivDirectSumOfFinite comp hfin
    (csFormsExtendByZeroSigma (I := I) M k) ?_ ?_
  · intro i ψ j; apply Subtype.ext; rw [LinearMap.pi_apply]; split_ifs with hji
    · subst hji; exact mpullback_sigmaMk_csFormsExtendByZeroSigma_same M k j ψ
    · exact mpullback_sigmaMk_csFormsExtendByZeroSigma_of_ne M k hji ψ
  · intro φ; apply Subtype.ext; rw [Submodule.coe_sum]
    exact sigma_compact_left_inv_aux (I := I) (fun i ↦ (compactlySupportedForms I (M i) k).subtype)
      (fun i y ↦ (csFormsExtendByZeroSigma M k i y).val)
      (fun i y ↦ coe_csFormsExtendByZeroSigma M k i y) φ.val
      (dfinsuppFiniteLinear comp hfin φ) fun i ↦ by rw [dfinsuppFiniteLinear_apply]; rfl

theorem mextDerivₗ_csFormsExtendByZeroSigma (k : ℕ) (i : ι)
    (ψ : compactlySupportedForms I (M i) k) :
    compactlySupportedForms.mextDerivₗ I (Σ j, M j) k
        (csFormsExtendByZeroSigma M k i ψ) =
      csFormsExtendByZeroSigma M (k + 1) i
        (compactlySupportedForms.mextDerivₗ I (M i) k ψ) := by
  classical
  apply Subtype.ext; rw [compactlySupportedForms.coe_mextDerivₗ,
    coe_csFormsExtendByZeroSigma, coe_csFormsExtendByZeroSigma,
    compactlySupportedForms.coe_mextDerivₗ, mextDerivₗ_smoothFormSigmaEquiv_symm]
  congr 1; ext j : 1; by_cases hji : j = i <;> [ (subst hji; simp) ; simp [hji] ]

/-- Extension by zero of compactly supported closed forms from a component `M i` to `Σ j, M j`. -/
def csClosedFormsExtendByZeroSigma (k : ℕ) (i : ι) :
    compactlySupportedClosedForms I (M i) k →ₗ[ℝ] compactlySupportedClosedForms I (Σ j, M j) k :=
  LinearMap.codRestrict _ ((compactlySupportedForms I (Σ j, M j) k).subtype ∘ₗ
      csFormsExtendByZeroSigma M k i ∘ₗ
      Submodule.inclusion (compactlySupportedClosedForms_le_compactlySupportedForms I k))
    fun ψ ↦ by
      have hcs := compactlySupportedClosedForms_le_compactlySupportedForms I k ψ.property
      have h0 : compactlySupportedForms.mextDerivₗ I (M i) k ⟨ψ.val, hcs⟩ = 0 := Subtype.ext <| by
        rw [compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero]
        exact (mem_closedForms_iff_mextDerivₗ_eq_zero I ψ.val).mp
          (compactlySupportedClosedForms_le_closedForms I k ψ.property)
      have hd := congrArg Subtype.val
        (mextDerivₗ_csFormsExtendByZeroSigma M k i ⟨ψ.val, hcs⟩)
      rw [h0, map_zero, compactlySupportedForms.coe_mextDerivₗ, Submodule.coe_zero] at hd
      exact (mem_compactlySupportedClosedForms I).mpr
        ⟨(csFormsExtendByZeroSigma M k i ⟨ψ.val, hcs⟩).property,
          (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr hd⟩

@[simp] theorem coe_csClosedFormsExtendByZeroSigma (k : ℕ) [DecidableEq ι] (i : ι)
    (ψ : compactlySupportedClosedForms I (M i) k) :
    (csClosedFormsExtendByZeroSigma M k i ψ : SmoothForm I (Σ j, M j) ℝ k) =
      (smoothFormSigmaEquiv ℝ M k).symm (Pi.single i ψ.val) :=
  coe_csFormsExtendByZeroSigma M k i
    ⟨ψ.val, compactlySupportedClosedForms_le_compactlySupportedForms I k ψ.property⟩

/-- **Compactly supported closed forms on a disjoint union form the direct sum.** -/
def csClosedFormsSigmaEquiv (k : ℕ) :
    compactlySupportedClosedForms I (Σ i, M i) k ≃ₗ[ℝ]
      ⨁ i, compactlySupportedClosedForms I (M i) k := by
  classical
  let incl := Submodule.inclusion (compactlySupportedClosedForms_le_compactlySupportedForms
    (I := I) (M := Σ i, M i) k)
  let comp : compactlySupportedClosedForms I (Σ i, M i) k →ₗ[ℝ]
      ∀ i, compactlySupportedClosedForms I (M i) k := LinearMap.pi fun i ↦
    compactlySupportedClosedForms.mpullback (Sigma.mk i) (contMDiff_sigmaMk i)
      (isProperMap_sigmaMk i) k
  let hfin : ∀ φ, {i | comp φ i ≠ 0}.Finite := fun φ ↦
    (finite_support_mpullback_sigmaMk (incl φ)).subset fun i hi ↦ by
      simpa [comp, incl, Subtype.ext_iff] using hi
  refine linearEquivDirectSumOfFinite comp hfin
    (csClosedFormsExtendByZeroSigma (I := I) M k) ?_ ?_
  · intro i ψ j; apply Subtype.ext
    rw [LinearMap.pi_apply, compactlySupportedClosedForms.coe_mpullback,
      coe_csClosedFormsExtendByZeroSigma,
      mpullback_sigmaMk_smoothFormSigmaEquiv_symm]
    by_cases hji : j = i <;> [ (subst hji; simp) ; simp [hji] ]
  · intro φ; apply Subtype.ext; rw [Submodule.coe_sum]
    exact sigma_compact_left_inv_aux (I := I)
      (fun i ↦ (compactlySupportedClosedForms I (M i) k).subtype)
      (fun i y ↦ (csClosedFormsExtendByZeroSigma M k i y).val)
      (fun i y ↦ coe_csClosedFormsExtendByZeroSigma M k i y) φ.val
      (dfinsuppFiniteLinear comp hfin φ) fun i ↦ by
        rw [Submodule.coe_subtype, dfinsuppFiniteLinear_apply, LinearMap.pi_apply,
          compactlySupportedClosedForms.coe_mpullback]

@[simp] theorem csClosedFormsSigmaEquiv_apply (k : ℕ)
    (φ : compactlySupportedClosedForms I (Σ i, M i) k) (i : ι) :
    csClosedFormsSigmaEquiv M k φ i = compactlySupportedClosedForms.mpullback
      (Sigma.mk i) (contMDiff_sigmaMk i) (isProperMap_sigmaMk i) k φ := by
  classical
  rw [csClosedFormsSigmaEquiv, linearEquivDirectSumOfFinite,
    LinearEquiv.coe_ofLinearMap, dfinsuppFiniteLinear_apply, LinearMap.pi_apply]

/-- Extension by zero from a component `M i` to `Σ j, M j` on compactly supported de Rham
cohomology. -/
def csDeRhamExtendByZeroSigma (k : ℕ) (i : ι) :
    compactlySupportedDeRhamCohomology I (M i) k →ₗ[ℝ]
      compactlySupportedDeRhamCohomology I (Σ j, M j) k :=
  LinearMap.liftOfSurjective (R := ℝ) (M := compactlySupportedClosedForms I (M i) k)
    (f := compactlySupportedDeRhamCohomology.mk I k)
    (compactlySupportedDeRhamCohomology.mk_surjective I k)
    ⟨(compactlySupportedDeRhamCohomology.mk I k).comp
        (csClosedFormsExtendByZeroSigma M k i), fun ψ hψ ↦ by
      rw [LinearMap.mem_ker, compactlySupportedDeRhamCohomology.mk_eq_zero_iff] at hψ
      rw [LinearMap.mem_ker, LinearMap.comp_apply,
        compactlySupportedDeRhamCohomology.mk_eq_zero_iff]
      cases k with
      | zero =>
        rw [exactCompactlySupportedForms_zero, Submodule.mem_bot] at hψ ⊢
        classical
        change (csClosedFormsExtendByZeroSigma M 0 i ψ).val = 0
        rw [coe_csClosedFormsExtendByZeroSigma, hψ, Pi.single_zero, map_zero]
      | succ k =>
        rw [exactCompactlySupportedForms_succ] at hψ ⊢; obtain ⟨α, hαc, hα⟩ := hψ
        refine ⟨(csFormsExtendByZeroSigma M k i ⟨α, hαc⟩).val,
          (csFormsExtendByZeroSigma M k i ⟨α, hαc⟩).property, ?_⟩
        have harg : compactlySupportedForms.mextDerivₗ I (M i) k ⟨α, hαc⟩ = ⟨ψ.val,
            compactlySupportedClosedForms_le_compactlySupportedForms I (k + 1) ψ.property⟩ :=
          Subtype.ext ((compactlySupportedForms.coe_mextDerivₗ I k ⟨α, hαc⟩).trans hα)
        have hd := congrArg Subtype.val
          (mextDerivₗ_csFormsExtendByZeroSigma M k i ⟨α, hαc⟩)
        rw [compactlySupportedForms.coe_mextDerivₗ, harg] at hd; exact hd⟩

@[simp] theorem csDeRhamExtendByZeroSigma_mk (k : ℕ) (i : ι)
    (ψ : compactlySupportedClosedForms I (M i) k) :
    csDeRhamExtendByZeroSigma M k i
        (compactlySupportedDeRhamCohomology.mk I k ψ) =
      compactlySupportedDeRhamCohomology.mk I k
        (csClosedFormsExtendByZeroSigma M k i ψ) := by
  rw [csDeRhamExtendByZeroSigma, LinearMap.equivOfSurjective_apply]; rfl

/-- **Compactly supported de Rham cohomology of a disjoint union is the direct sum.** For any
family of `C^∞` manifolds `(M : ι → Type*)`, pullback along component inclusions and extension by
zero from components induce `H^k_c(Σ i, M i) ≃ₗ[ℝ] ⨁ i, H^k_c(M i)`. -/
def csDeRhamSigmaEquiv (k : ℕ) :
    compactlySupportedDeRhamCohomology I (Σ i, M i) k ≃ₗ[ℝ]
      ⨁ i, compactlySupportedDeRhamCohomology I (M i) k :=
  let _ := Classical.decEq ι
  let mkS := compactlySupportedDeRhamCohomology.mk (I := I) (M := Σ i, M i) k
  let mkC (i) := compactlySupportedDeRhamCohomology.mk (I := I) (M := M i) k
  let extC := csClosedFormsExtendByZeroSigma (I := I) M k
  let toClosed := (DirectSum.lmap mkC) ∘ₗ (csClosedFormsSigmaEquiv M k).toLinearMap
  have htoC (φ) (i : ι) : toClosed φ i = mkC i (compactlySupportedClosedForms.mpullback
      (Sigma.mk i) (contMDiff_sigmaMk i) (isProperMap_sigmaMk i) k φ) := by
    change (DirectSum.lmap mkC (csClosedFormsSigmaEquiv M k φ)) i = _
    rw [DirectSum.lmap_apply, csClosedFormsSigmaEquiv_apply]
  let toFun : compactlySupportedDeRhamCohomology I (Σ i, M i) k →ₗ[ℝ]
      ⨁ i, compactlySupportedDeRhamCohomology I (M i) k :=
    LinearMap.liftOfSurjective (R := ℝ) (M := compactlySupportedClosedForms I (Σ i, M i) k)
      (f := mkS) (compactlySupportedDeRhamCohomology.mk_surjective I k)
      ⟨toClosed, fun φ hφ ↦ by
        rw [LinearMap.mem_ker] at hφ ⊢; apply DFinsupp.ext; intro i
        rw [htoC φ i, ← compactlySupportedDeRhamCohomology.map_mk, hφ, map_zero,
          DFinsupp.zero_apply]⟩
  let invFun := DirectSum.toModule ℝ ι _
    (csDeRhamExtendByZeroSigma (I := I) M k)
  have hto (d) (j) : toFun (mkS d) j = toClosed d j := by
    dsimp only [toFun]; rw [LinearMap.equivOfSurjective_apply]
  have hinv (i : ι) (ψ : compactlySupportedClosedForms I (M i) k) :
      invFun (DFinsupp.single i (mkC i ψ)) = mkS (extC i ψ) := by
    change DirectSum.toModule ℝ ι _
        (csDeRhamExtendByZeroSigma (I := I) M k)
        (DirectSum.lof ℝ ι (fun j ↦ compactlySupportedDeRhamCohomology I (M j) k) i (mkC i ψ)) = _
    rw [DirectSum.toModule_lof]
    exact csDeRhamExtendByZeroSigma_mk M k i ψ
  LinearEquiv.ofLinearMap toFun invFun
    (DFinsupp.lhom_ext fun i c ↦ DFinsupp.ext fun j ↦ by
      obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I k c
      rw [LinearMap.comp_apply, LinearMap.id_apply, hinv, hto, htoC]
      by_cases hji : j = i
      · subst hji; rw [DFinsupp.single_eq_same]; congr 1; apply Subtype.ext
        rw [compactlySupportedClosedForms.coe_mpullback,
          coe_csClosedFormsExtendByZeroSigma,
          mpullback_sigmaMk_smoothFormSigmaEquiv_symm, Pi.single_eq_same]
      · rw [DFinsupp.single_eq_of_ne hji]
        have h0 : compactlySupportedClosedForms.mpullback (Sigma.mk j) (contMDiff_sigmaMk j)
            (isProperMap_sigmaMk j) k (extC i ψ) = 0 := Subtype.ext <| by
          rw [compactlySupportedClosedForms.coe_mpullback,
            coe_csClosedFormsExtendByZeroSigma,
            mpullback_sigmaMk_smoothFormSigmaEquiv_symm, Pi.single_eq_of_ne hji]; rfl
        rw [h0, map_zero])
    (LinearMap.ext fun c ↦ by
      classical
      obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I k c
      let d := csClosedFormsSigmaEquiv M k φ
      have h1 : toFun (mkS φ) = toClosed φ := by
        dsimp only [toFun]; rw [LinearMap.equivOfSurjective_apply]
      rw [LinearMap.comp_apply, h1, LinearMap.id_apply]; dsimp only [toClosed]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; change invFun
          (DirectSum.lmap mkC d) = _
      have hterm (i : ι) :
          invFun (DirectSum.lmap mkC (DFinsupp.single i (d i))) = mkS (extC i (d i)) := by
        have hsin : DirectSum.lmap mkC (DFinsupp.single i (d i)) =
            DFinsupp.single i (mkC i (d i)) := DFinsupp.ext fun j ↦ by
          rw [DirectSum.lmap_apply]; by_cases hij : i = j <;> [ (subst hij; simp) ; simp [hij] ]
        rw [hsin, hinv]
      conv_lhs =>
        rw [← DFinsupp.sum_single (f := d)]; dsimp only [DFinsupp.sum]; rw [map_sum, map_sum]
      simp_rw [hterm, ← map_sum]; congr 1
      have hs : (csClosedFormsSigmaEquiv M k).symm d =
          ∑ i ∈ d.support, extC i (d i) := by
        rw [csClosedFormsSigmaEquiv]; change DFinsupp.sumAddHom _ d = _
        rw [DFinsupp.sumAddHom_apply, DFinsupp.sum]; rfl
      exact hs.symm.trans ((csClosedFormsSigmaEquiv M k).left_inv φ))

@[simp] theorem csDeRhamSigmaEquiv_apply (k : ℕ)
    (c : compactlySupportedDeRhamCohomology I (Σ i, M i) k) (i : ι) :
    csDeRhamSigmaEquiv M k c i = compactlySupportedDeRhamCohomology.map
      (Sigma.mk i) (contMDiff_sigmaMk i) (isProperMap_sigmaMk i) k c := by
  classical
  obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I k c
  rw [csDeRhamSigmaEquiv, LinearEquiv.coe_ofLinearMap]
  dsimp only
  rw [LinearMap.equivOfSurjective_apply]
  change (DirectSum.lmap (fun j ↦ compactlySupportedDeRhamCohomology.mk (I := I) (M := M j) k)
      (csClosedFormsSigmaEquiv M k φ)) i = _
  rw [DirectSum.lmap_apply, csClosedFormsSigmaEquiv_apply,
    compactlySupportedDeRhamCohomology.map_mk]

@[simp] theorem csDeRhamSigmaEquiv_symm_lof [DecidableEq ι] (k : ℕ)
    (i : ι) (d : compactlySupportedDeRhamCohomology I (M i) k) :
    (csDeRhamSigmaEquiv M k).symm
        (DirectSum.lof ℝ ι (fun j ↦ compactlySupportedDeRhamCohomology I (M j) k) i d) =
      csDeRhamExtendByZeroSigma M k i d := by
  rw [csDeRhamSigmaEquiv, LinearEquiv.symm_ofLinearMap,
    LinearEquiv.coe_ofLinearMap]
  exact DirectSum.toModule_lof (M := fun j ↦ compactlySupportedDeRhamCohomology I (M j) k)
    (φ := csDeRhamExtendByZeroSigma (I := I) M k) ℝ i d
end CompactSupportSigma

section CompactSupportOpens
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Compactly supported de Rham cohomology of a pairwise-disjoint union of open subsets is the
direct sum.** -/
def csDeRhamISupEquivOfDisjoint {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (k : ℕ) :
    compactlySupportedDeRhamCohomology I ↥(⨆ i, U i) k ≃ₗ[ℝ]
      ⨁ i, compactlySupportedDeRhamCohomology I ↥(U i) k :=
  (compactlySupportedDeRhamCohomology.equivOfDiffeomorph (diffeomorphSigmaOfDisjoint U hU) k).trans
    (csDeRhamSigmaEquiv (fun i ↦ ↥(U i)) k)

@[simp] theorem csDeRhamISupEquivOfDisjoint_apply {ι : Type*}
    (U : ι → Opens M) (hU : Pairwise (Disjoint on U)) (k : ℕ)
    (c : compactlySupportedDeRhamCohomology I ↥(⨆ i, U i) k) (i : ι) :
    csDeRhamISupEquivOfDisjoint U hU k c i =
      compactlySupportedDeRhamCohomology.map (Opens.inclusion (le_iSup U i))
        (contMDiff_inclusion (le_iSup U i))
        (isProperMap_inclusion_iSup_of_disjoint U hU i) k c := by
  rw [csDeRhamISupEquivOfDisjoint, LinearEquiv.trans_apply,
    csDeRhamSigmaEquiv_apply,
    compactlySupportedDeRhamCohomology.equivOfDiffeomorph_apply, ← LinearMap.comp_apply]
  let Φ := diffeomorphSigmaOfDisjoint (I := I) U hU
  rw [← compactlySupportedDeRhamCohomology.map_comp (Sigma.mk i) Φ
    (contMDiff_sigmaMk (M := fun j ↦ ↥(U j)) i) Φ.contMDiff (isProperMap_sigmaMk i)
    Φ.toHomeomorph.isProperMap k]
  exact congrFun (congrArg DFunLike.coe (csDeRham_map_congr (I := I)
    (funext fun x ↦ by simp [Φ]) _ _ _ _ k)) c

@[simp] theorem csDeRhamISupEquivOfDisjoint_symm_lof [T2Space M]
    {ι : Type*} [DecidableEq ι] (U : ι → Opens M) (hU : Pairwise (Disjoint on U)) (k : ℕ) (i : ι)
    (d : compactlySupportedDeRhamCohomology I ↥(U i) k) :
    (csDeRhamISupEquivOfDisjoint U hU k).symm
        (DirectSum.lof ℝ ι (fun j ↦ compactlySupportedDeRhamCohomology I ↥(U j) k) i d) =
      compactlySupportedDeRhamCohomology.extendByZero (le_iSup U i) k d := by
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I k d
  rw [csDeRhamISupEquivOfDisjoint, LinearEquiv.symm_trans_apply,
    csDeRhamSigmaEquiv_symm_lof]
  let Φ := diffeomorphSigmaOfDisjoint (I := I) U hU
  apply (compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ k).injective
  rw [LinearEquiv.apply_symm_apply, csDeRhamExtendByZeroSigma_mk,
    compactlySupportedDeRhamCohomology.extendByZero_mk,
    compactlySupportedDeRhamCohomology.equivOfDiffeomorph_mk]
  congr 1; apply Subtype.ext; apply (smoothFormSigmaEquiv ℝ (fun j ↦ ↥(U j)) k).injective
  ext j : 1; rw [smoothFormSigmaEquiv_apply, smoothFormSigmaEquiv_apply,
    coe_csClosedFormsExtendByZeroSigma,
    mpullback_sigmaMk_smoothFormSigmaEquiv_symm,
    compactlySupportedClosedForms.coe_mpullback (f := Φ) Φ.contMDiff Φ.toHomeomorph.isProperMap,
    ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp,
    show SmoothForm.mpullback (⇑Φ ∘ Sigma.mk j) (Φ.contMDiff.comp (contMDiff_sigmaMk j))
        (compactlySupportedClosedForms.extendByZero (le_iSup U i) k ψ).val =
      SmoothForm.mpullback (Opens.inclusion (le_iSup U j)) (contMDiff_inclusion (le_iSup U j))
        (compactlySupportedClosedForms.extendByZero (le_iSup U i) k ψ).val from rfl]
  by_cases hji : j = i
  · subst hji; rw [Pi.single_eq_same]; apply Subtype.ext
    rw [SmoothForm.coe_mpullback, compactlySupportedClosedForms.coe_extendByZero,
      RoughForm.mpullback_inclusion_extendByZero]
  · rw [Pi.single_eq_of_ne hji]; apply Subtype.ext; funext y
    rw [SmoothForm.coe_mpullback, compactlySupportedClosedForms.coe_extendByZero]
    have hnot : (Opens.inclusion (le_iSup U j) y : M) ∉ U i := fun hyi ↦ by
      have hbot : (y : M) ∈ (U j ⊓ U i : Opens M) := ⟨y.property, hyi⟩
      rw [(hU hji).eq_bot] at hbot; exact hbot
    change (0 : TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) = _
    exact (TauCeti.mpullback_apply_eq_zero (RoughForm.extendByZero_apply_of_notMem _ hnot)).symm

/-- When a pairwise-disjoint family `U : ι → Opens M` covers `M` (`⨆ i, U i = ⊤`), compactly
supported de Rham cohomology of `M` is the direct sum of the compactly supported cohomologies of
the `U i`. -/
def csDeRhamTopEquivOfDisjoint {ι : Type*} (U : ι → Opens M)
    (hU : Pairwise (Disjoint on U)) (htop : ⨆ i, U i = ⊤) (k : ℕ) :
    compactlySupportedDeRhamCohomology I M k ≃ₗ[ℝ]
      ⨁ i, compactlySupportedDeRhamCohomology I ↥(U i) k :=
  (compactlySupportedDeRhamCohomology.equivOfDiffeomorph
    (Diffeomorph.ofTop (⨆ i, U i) htop) k).trans
    (csDeRhamISupEquivOfDisjoint U hU k)
end CompactSupportOpens
end DisjointUnionCohomology
end Manifold.DeRham
