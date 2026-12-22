/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Geometric Properties of the Variational Neumann Spectrum

Rigid isometry invariance, dilation scaling laws, Netrusov–Safarov finite cover subadditivity, and
variational subdomain / hole-removal eigenvalue comparisons for the Neumann Laplacian on open
subsets `Ω ⊆ ℝ^n`.

## Main declarations

* `TauCeti.PDE.mapOpen`, `TauCeti.PDE.scaleOpen`: affine isometry image and positive dilation of an
  open subset of `ℝ^n`.
* `TauCeti.PDE.neumannEigenvalue_mapOpen`, `TauCeti.PDE.neumannCounting_mapOpen`,
  `TauCeti.PDE.isCompactOperator_valueL_mapOpen`: rigid isometry invariance of Neumann eigenvalues,
  counting function, and Rellich compactness.
* `TauCeti.PDE.neumannEigenvalue_scaleOpen`, `TauCeti.PDE.neumannCounting_scaleOpen`,
  `TauCeti.PDE.isCompactOperator_valueL_scaleOpen`: dilation scaling `μ_k(a Ω) = μ_k(Ω) / a²`,
  `N^N_{a Ω}(λ) = N^N_Ω(a² λ)`, and preservation of Rellich compactness.
* `TauCeti.PDE.neumannCounting_le_sum_of_cover`,
  `TauCeti.PDE.neumannCounting_le_sum_of_pairwiseDisjoint`: Netrusov–Safarov finite cover
  subadditivity `N^N_Ω(λ) ≤ ∑ i, N^N_{Ω_i}(h λ)`.
* `TauCeti.PDE.neumannEigenvalue_le_div_one_sub_of_l2_small`,
  `TauCeti.PDE.neumannEigenvalue_le_div_one_sub_of_linfty`: variational subdomain / hole-removal
  eigenvalue upper bounds `μ_i(Ω') ≤ μ_i(Ω) / (1 - ε)`.

## References

* Xiang He, Renjin Jiang, Fanghua Lin, Zuoqin Wang, *New Qualitative and Quantitative Estimates
  for Neumann Eigenvalues toward Pólya's Conjecture*, arXiv:2610.19455 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### Section 1: Rigid Isometry and Dilation Invariance -/

section IsometryAndScaling

variable {n : ℕ}

/-- Image of an open subset of `ℝ^n` under an affine isometry equivalence. -/
@[expose] def mapOpen (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin n))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩

/-- Scaling `a • Ω` of an open subset of `ℝ^n` by `a > 0`. -/
@[expose] def scaleOpen (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨(fun x ↦ a • x) '' (Ω : Set (EuclideanSpace ℝ (Fin n))), by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ a • x) '' (Ω : Set _) =
        (fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y) ⁻¹' (Ω : Set _) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx,
        fun hy ↦ ⟨a⁻¹ • y, hy, smul_inv_smul₀ ha.ne' y⟩⟩
    rw [heq]
    exact Ω.isOpen.preimage
      ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦ a⁻¹).smul continuous_id)⟩

@[simp, grind =]
theorem coe_mapOpen (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (mapOpen e Ω : Set (EuclideanSpace ℝ (Fin n))) = e '' (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

@[simp, grind =]
theorem coe_scaleOpen (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (scaleOpen a ha Ω : Set (EuclideanSpace ℝ (Fin n))) =
      (fun x ↦ a • x) '' (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- Transfer of `negDefDims` along a linear equivalence scaling a bilinear form by a positive
constant. -/
private theorem negDefDims_eq_of_linearEquiv_smul {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {aX : LinearMap.BilinForm ℝ X} {aY : LinearMap.BilinForm ℝ Y}
    (T : X ≃ₗ[ℝ] Y) {c : ℝ} (hc : 0 < c) (hT : ∀ u : X, aY (T u) (T u) = c * aX u u) :
    aX.negDefDims ⊤ = aY.negDefDims ⊤ := by
  ext d
  simp only [LinearMap.BilinForm.mem_negDefDims_iff, le_top, true_and]
  constructor
  · rintro ⟨W, hFin, hNeg, rfl⟩
    refine ⟨W.map T.toLinearMap, inferInstance, fun y hy hyne ↦ ?_,
      (T.submoduleMap W).symm.finrank_eq⟩
    obtain ⟨u, huW, rfl⟩ := Submodule.mem_map.mp hy
    have hune : u ≠ 0 := fun h ↦ hyne (h ▸ map_zero T.toLinearMap)
    change aY (T u) (T u) < 0
    rw [hT u]
    exact mul_neg_of_pos_of_neg hc (hNeg u huW hune)
  · rintro ⟨W, hFin, hNeg, rfl⟩
    refine ⟨W.map T.symm.toLinearMap, inferInstance, fun x hx hxne ↦ ?_,
      (T.symm.submoduleMap W).symm.finrank_eq⟩
    obtain ⟨y, hyW, rfl⟩ := Submodule.mem_map.mp hx
    have hyne : y ≠ 0 := fun h ↦ hxne (h ▸ map_zero T.symm.toLinearMap)
    have h := hT (T.symm y)
    rw [T.apply_symm_apply] at h
    have hneg := hNeg y hyW hyne
    change aX (T.symm y) (T.symm y) < 0
    nlinarith

/-- Transfer of `courantFischer` along a linear equivalence scaling Rayleigh quotients by
`c > 0`. -/
private theorem courantFischer_eq_of_linearEquiv_smul {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (aX bX : LinearMap.BilinForm ℝ X) (aY bY : LinearMap.BilinForm ℝ Y)
    (T : X ≃ₗ[ℝ] Y) {c : ℝ} (hc : 0 < c)
    (hR : ∀ u : X, aX.rayleighQuotient bX u = c * aY.rayleighQuotient bY (T u)) (k : ℕ) :
    aX.courantFischer bX ⊤ k = c * aY.courantFischer bY ⊤ k := by
  have hset_W (W : Submodule ℝ X) :
      aX.subspaceRayleighSet bX W = c • (aY.subspaceRayleighSet bY (W.map T.toLinearMap)) := by
    ext r
    simp only [LinearMap.BilinForm.mem_subspaceRayleighSet_iff, Set.mem_smul_set, smul_eq_mul,
      Submodule.mem_map]
    constructor
    · rintro ⟨u, huW, hune, rfl⟩
      refine ⟨aY.rayleighQuotient bY (T u), ⟨T u, ⟨u, huW, rfl⟩,
        fun h ↦ hune (T.injective (h.trans (map_zero T).symm)), rfl⟩, (hR u).symm⟩
    · rintro ⟨_, ⟨y, ⟨u, huW, rfl⟩, hyne, rfl⟩, rfl⟩
      exact ⟨u, huW, fun h ↦ hyne (h ▸ map_zero T.toLinearMap), hR u⟩
  have hsup_W (W : Submodule ℝ X) :
      aX.subspaceRayleighSup bX W = c * aY.subspaceRayleighSup bY (W.map T.toLinearMap) := by
    rw [LinearMap.BilinForm.subspaceRayleighSup_def, LinearMap.BilinForm.subspaceRayleighSup_def,
      hset_W, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]
  have hcf_set : aX.courantFischerSet bX ⊤ k = c • (aY.courantFischerSet bY ⊤ k) := by
    ext r
    simp only [LinearMap.BilinForm.mem_courantFischerSet_iff, le_top, true_and, Set.mem_smul_set,
      smul_eq_mul]
    constructor
    · rintro ⟨W, hFin, hDim, rfl⟩
      refine ⟨aY.subspaceRayleighSup bY (W.map T.toLinearMap),
        ⟨W.map T.toLinearMap, inferInstance,
          ((T.submoduleMap W).symm.finrank_eq).trans hDim, rfl⟩, (hsup_W W).symm⟩
    · rintro ⟨_, ⟨W', hFin', hDim', rfl⟩, rfl⟩
      refine ⟨W'.map T.symm.toLinearMap, inferInstance,
        ((T.symm.submoduleMap W').symm.finrank_eq).trans hDim', ?_⟩
      rw [hsup_W]
      have hmap : (W'.map T.symm.toLinearMap).map T.toLinearMap = W' := by
        ext y
        simp only [Submodule.mem_map]
        exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw,
          fun hy ↦ ⟨T.symm y, ⟨y, hy, rfl⟩, T.apply_symm_apply y⟩⟩
      rw [hmap]
  rw [LinearMap.BilinForm.courantFischer_def, LinearMap.BilinForm.courantFischer_def, hcf_set,
    Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

/-- Pullback continuous linear map `W^{1,2}(e Ω) →L[ℝ] W^{1,2}(Ω)` for an affine isometry `e`. -/
private def mapOpenPullL (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume (mapOpen e Ω) 2 →L[ℝ] W1p volume Ω 2 :=
  W1p.compAffineIsometryEquivL (p := 2) e (e.injective.preimage_image _).symm

/-- Pushforward continuous linear map `W^{1,2}(Ω) →L[ℝ] W^{1,2}(e Ω)` for an affine isometry `e`. -/
private def mapOpenPushL (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume Ω 2 →L[ℝ] W1p volume (mapOpen e Ω) 2 :=
  W1p.compAffineIsometryEquivL (p := 2) e.symm (e.toEquiv.image_eq_preimage_symm _)

/-- Pullback linear equivalence `W^{1,2}(e Ω) ≃ₗ[ℝ] W^{1,2}(Ω)` for an affine isometry `e`. -/
private def mapOpenW1pEquiv (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume (mapOpen e Ω) 2 ≃ₗ[ℝ] W1p volume Ω 2 :=
  LinearEquiv.ofLinearMap (mapOpenPullL e Ω).toLinearMap (mapOpenPushL e Ω).toLinearMap
    (LinearMap.ext fun u ↦ W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm
      (e.toEquiv.image_eq_preimage_symm _) (e.injective.preimage_image _).symm u)
    (LinearMap.ext fun u ↦ W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e
      (e.injective.preimage_image _).symm (e.toEquiv.image_eq_preimage_symm _) u)

private theorem mapOpenW1pEquiv_apply
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume (mapOpen e Ω) 2) :
    mapOpenW1pEquiv e Ω u = mapOpenPullL e Ω u :=
  rfl

private theorem mapOpenW1pEquiv_forms
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume (mapOpen e Ω) 2) :
    neumannDirichletBilin Ω (mapOpenW1pEquiv e Ω u) (mapOpenW1pEquiv e Ω u) =
      neumannDirichletBilin (mapOpen e Ω) u u ∧
    neumannL2Bilin Ω (mapOpenW1pEquiv e Ω u) (mapOpenW1pEquiv e Ω u) =
      neumannL2Bilin (mapOpen e Ω) u u := by
  have hpre : (Ω : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' (mapOpen e Ω : Set _) :=
    (e.injective.preimage_image _).symm
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hgrad := W1p.gradient_compAffineIsometryEquivL_ae (p := 2) e hpre u
  have hval := W1p.value_compAffineIsometryEquivL_ae (p := 2) e hpre u
  rw [mapOpenW1pEquiv_apply]
  have hint_eq : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ∫ x in (Ω : Set _), f (e x) = ∫ y in (mapOpen e Ω : Set _), f y := fun f ↦ by
    rw [hpre, hmp.setIntegral_preimage_emb hemb f (mapOpen e Ω : Set _)]
  constructor
  · rw [neumannDirichletBilin_self, neumannDirichletBilin_self,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    calc ∫ x in (Ω : Set _), ‖W1p.gradient (mapOpenPullL e Ω u) x‖ ^ 2
        = ∫ x in (Ω : Set _), ‖W1p.gradient u (e x)‖ ^ 2 :=
          integral_congr_ae (hgrad.mono fun x hx ↦ by
            dsimp only; rw [mapOpenPullL, hx, e.linearIsometryEquiv.symm.norm_map])
      _ = ∫ y in (mapOpen e Ω : Set _), ‖W1p.gradient u y‖ ^ 2 :=
          hint_eq fun y ↦ ‖W1p.gradient u y‖ ^ 2
  · rw [neumannL2Bilin_self, neumannL2Bilin_self,
      ← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_value_sq_eq_norm_value_sq]
    calc ∫ x in (Ω : Set _), (W1p.value (mapOpenPullL e Ω u) x) ^ 2
        = ∫ x in (Ω : Set _), (W1p.value u (e x)) ^ 2 :=
          integral_congr_ae (hval.mono fun x hx ↦ by dsimp only; rw [mapOpenPullL, hx])
      _ = ∫ y in (mapOpen e Ω : Set _), (W1p.value u y) ^ 2 :=
          hint_eq fun y ↦ (W1p.value u y) ^ 2

/-- Rigid isometry invariance of variational Neumann eigenvalues. -/
theorem neumannEigenvalue_mapOpen
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    neumannEigenvalue (mapOpen e Ω) k = neumannEigenvalue Ω k := by
  rw [neumannEigenvalue_def, neumannEigenvalue_def]
  have h := courantFischer_eq_of_linearEquiv_smul
    (neumannDirichletBilin (mapOpen e Ω)) (neumannL2Bilin (mapOpen e Ω))
    (neumannDirichletBilin Ω) (neumannL2Bilin Ω)
    (mapOpenW1pEquiv e Ω) one_pos (fun u ↦ ?_) k
  · simpa only [one_mul] using h
  · obtain ⟨hg, hv⟩ := mapOpenW1pEquiv_forms e Ω u
    rw [one_mul, LinearMap.BilinForm.rayleighQuotient_def, LinearMap.BilinForm.rayleighQuotient_def,
      hg, hv]

/-- Rigid isometry invariance of the variational Neumann counting function. -/
theorem neumannCounting_mapOpen
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    neumannCounting (mapOpen e Ω) lam = neumannCounting Ω lam := by
  rw [neumannCounting_def, neumannCounting_def, LinearMap.BilinForm.negInertiaIndex_def,
    LinearMap.BilinForm.negInertiaIndex_def]
  congr 1
  refine negDefDims_eq_of_linearEquiv_smul (mapOpenW1pEquiv e Ω) one_pos fun u ↦ ?_
  obtain ⟨hg, hv⟩ := mapOpenW1pEquiv_forms e Ω u
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, one_mul, hg, hv]

/-- Rigid isometries preserve compactness of the embedding `W^{1,2}(Ω) ↪ L²(Ω)`. -/
theorem isCompactOperator_valueL_mapOpen
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := mapOpen e Ω) (p := 2)) :=
  W1p.isCompactOperator_value_of_affineIsometryEquiv e.symm
    (e.toEquiv.image_eq_preimage_symm _) hK

/-- Helper: scalar dilation as a continuous linear map `x ↦ a • x` on `ℝ^n`. -/
private def smulCLM (a : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))

private theorem fderiv_smul_eq (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ a • y) x = smulCLM a :=
  (smulCLM a).hasFDerivAt.fderiv

private theorem norm_fderiv_smul_le {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ a • y) x‖ ≤ a := by
  rw [fderiv_smul_eq, smulCLM, norm_smul, Real.norm_of_nonneg ha.le]
  exact mul_le_of_le_one_right ha.le ContinuousLinearMap.norm_id_le

private theorem abs_det_fderiv_smul {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin n)) :
    a ^ n ≤ |(fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ a • y) x).det| := by
  rw [fderiv_smul_eq, smulCLM, ContinuousLinearMap.det]
  have hcoe : ((a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      a • LinearMap.id := rfl
  rw [hcoe, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_pos (pow_pos ha n)]

/-- Scaling pullback operator `W^{1,2}(a Ω) →L[ℝ] W^{1,2}(Ω)` sending `u ↦ (x ↦ u(a x))`. -/
private def scalePullL (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume (scaleOpen a ha Ω) 2 →L[ℝ] W1p volume Ω 2 :=
  W1p.compL (U := Ω) (V := scaleOpen a ha Ω)
    (fun x : EuclideanSpace ℝ (Fin n) ↦ a • x) ENNReal.ofNat_ne_top
    (smulCLM a).differentiable.differentiableOn
    ((smul_right_injective _ ha.ne').injOn)
    (fun _ hx ↦ ⟨_, hx, rfl⟩)
    (fun x _ ↦ norm_fderiv_smul_le ha x)
    (pow_pos ha n)
    (fun x _ ↦ abs_det_fderiv_smul ha x)

/-- Inverse scaling operator `W^{1,2}(Ω) →L[ℝ] W^{1,2}(a Ω)` sending `u ↦ (y ↦ u(a⁻¹ y))`. -/
private def scalePushL (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume Ω 2 →L[ℝ] W1p volume (scaleOpen a ha Ω) 2 :=
  W1p.compL (U := scaleOpen a ha Ω) (V := Ω)
    (fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y) ENNReal.ofNat_ne_top
    (smulCLM a⁻¹).differentiable.differentiableOn
    ((smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
    (by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
    (fun y _ ↦ norm_fderiv_smul_le (inv_pos.mpr ha) y)
    (pow_pos (inv_pos.mpr ha) n)
    (fun y _ ↦ abs_det_fderiv_smul (inv_pos.mpr ha) y)

private theorem value_scalePullL_ae (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p volume (scaleOpen a ha Ω) 2) :
    W1p.value (scalePullL a ha Ω u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ W1p.value u (a • x) :=
  W1p.value_compL_ae (U := Ω) (V := scaleOpen a ha Ω) _ _ _ _ _ _ _ _ u

private theorem gradient_scalePullL_ae (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p volume (scaleOpen a ha Ω) 2) :
    W1p.gradient (scalePullL a ha Ω u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ a • W1p.gradient u (a • x) := by
  have h := W1p.gradient_compL_ae (U := Ω) (V := scaleOpen a ha Ω)
    (fun x : EuclideanSpace ℝ (Fin n) ↦ a • x)
    ENNReal.ofNat_ne_top (smulCLM a).differentiable.differentiableOn
    ((smul_right_injective _ ha.ne').injOn) (fun _ hx ↦ ⟨_, hx, rfl⟩)
    (fun x _ ↦ norm_fderiv_smul_le ha x) (pow_pos ha n)
    (fun x _ ↦ abs_det_fderiv_smul ha x) u
  filter_upwards [h] with x hx
  rw [scalePullL, hx, fderiv_smul_eq, smulCLM, map_smul, ContinuousLinearMap.adjoint_id,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]

/-- Scaling linear equivalence `W^{1,2}(a Ω) ≃ₗ[ℝ] W^{1,2}(Ω)`. -/
private def scaleOpenW1pEquiv (a : ℝ) (ha : 0 < a) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p volume (scaleOpen a ha Ω) 2 ≃ₗ[ℝ] W1p volume Ω 2 :=
  LinearEquiv.ofLinearMap (scalePullL a ha Ω).toLinearMap (scalePushL a ha Ω).toLinearMap
    (LinearMap.ext fun u ↦ W1p.compL_compL_of_leftInvOn (U := Ω) (V := scaleOpen a ha Ω)
      (Φ := fun x : EuclideanSpace ℝ (Fin n) ↦ a • x)
      (Ψ := fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y)
      (hp := ENNReal.ofNat_ne_top)
      (hΦ := (smulCLM a).differentiable.differentiableOn)
      (hinj := (smul_right_injective _ ha.ne').injOn)
      (hmaps := fun _ hx ↦ ⟨_, hx, rfl⟩)
      (hL := fun x _ ↦ norm_fderiv_smul_le ha x)
      (hc := pow_pos ha n)
      (hdet := fun x _ ↦ abs_det_fderiv_smul ha x)
      (hΨ := (smulCLM a⁻¹).differentiable.differentiableOn)
      (hΨinj := (smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
      (hΨmaps := by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
      (hΨL := fun y _ ↦ norm_fderiv_smul_le (inv_pos.mpr ha) y)
      (hc' := pow_pos (inv_pos.mpr ha) n)
      (hΨdet := fun y _ ↦ abs_det_fderiv_smul (inv_pos.mpr ha) y)
      (fun x _ ↦ inv_smul_smul₀ ha.ne' x) u)
    (LinearMap.ext fun u ↦ W1p.compL_compL_of_leftInvOn (U := scaleOpen a ha Ω) (V := Ω)
      (Φ := fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y)
      (Ψ := fun x : EuclideanSpace ℝ (Fin n) ↦ a • x)
      (hp := ENNReal.ofNat_ne_top)
      (hΦ := (smulCLM a⁻¹).differentiable.differentiableOn)
      (hinj := (smul_right_injective _ (inv_ne_zero ha.ne')).injOn)
      (hmaps := by rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx)
      (hL := fun y _ ↦ norm_fderiv_smul_le (inv_pos.mpr ha) y)
      (hc := pow_pos (inv_pos.mpr ha) n)
      (hdet := fun y _ ↦ abs_det_fderiv_smul (inv_pos.mpr ha) y)
      (hΨ := (smulCLM a).differentiable.differentiableOn)
      (hΨinj := (smul_right_injective _ ha.ne').injOn)
      (hΨmaps := fun _ hx ↦ ⟨_, hx, rfl⟩)
      (hΨL := fun x _ ↦ norm_fderiv_smul_le ha x)
      (hc' := pow_pos ha n)
      (hΨdet := fun x _ ↦ abs_det_fderiv_smul ha x)
      (fun y _ ↦ smul_inv_smul₀ ha.ne' y) u)

private theorem scaleOpenW1pEquiv_apply (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume (scaleOpen a ha Ω) 2) :
    scaleOpenW1pEquiv a ha Ω u = scalePullL a ha Ω u :=
  rfl

private theorem scaleOpenW1pEquiv_forms (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume (scaleOpen a ha Ω) 2) :
    a ^ n * neumannDirichletBilin Ω (scaleOpenW1pEquiv a ha Ω u) (scaleOpenW1pEquiv a ha Ω u) =
      a ^ 2 * neumannDirichletBilin (scaleOpen a ha Ω) u u ∧
    a ^ n * neumannL2Bilin Ω (scaleOpenW1pEquiv a ha Ω u) (scaleOpenW1pEquiv a ha Ω u) =
      neumannL2Bilin (scaleOpen a ha Ω) u u := by
  have hscale_int : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      a ^ n * ∫ x in (Ω : Set _), f (a • x) = ∫ y in (scaleOpen a ha Ω : Set _), f y := by
    intro f
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun y ↦ (scaleOpen a ha Ω : Set _).indicator f y) a (hR := ha.le)
    rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hsmul
    have hpre : (fun x ↦ (scaleOpen a ha Ω : Set _).indicator f (a • x)) =
        (Ω : Set _).indicator (fun x ↦ f (a • x)) := by
      funext x
      by_cases hx : x ∈ (Ω : Set _)
      · have hax : a • x ∈ (scaleOpen a ha Ω : Set _) := ⟨x, hx, rfl⟩
        rw [Set.indicator_of_mem hax, Set.indicator_of_mem hx]
      · have hax : a • x ∉ (scaleOpen a ha Ω : Set _) := by
          rintro ⟨z, hz, hzx⟩
          exact hx ((smul_right_injective _ ha.ne' hzx) ▸ hz)
        rw [Set.indicator_of_notMem hax, Set.indicator_of_notMem hx]
    rw [hpre, integral_indicator Ω.isOpen.measurableSet,
      integral_indicator (scaleOpen a ha Ω).isOpen.measurableSet] at hsmul
    have hpow : a ^ n ≠ 0 := (pow_pos ha n).ne'
    calc a ^ n * ∫ x in (Ω : Set _), f (a • x)
        = a ^ n * ((a ^ n)⁻¹ * ∫ y in (scaleOpen a ha Ω : Set _), f y) := by rw [hsmul]
      _ = ∫ y in (scaleOpen a ha Ω : Set _), f y := by field_simp [hpow]
  rw [scaleOpenW1pEquiv_apply]
  constructor
  · rw [neumannDirichletBilin_self, neumannDirichletBilin_self,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have heq : ∫ x in (Ω : Set _), ‖W1p.gradient (scalePullL a ha Ω u) x‖ ^ 2 =
        a ^ 2 * ∫ x in (Ω : Set _), ‖W1p.gradient u (a • x)‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((gradient_scalePullL_ae a ha Ω u).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
    rw [heq, mul_left_comm, hscale_int (fun y ↦ ‖W1p.gradient u y‖ ^ 2)]
  · rw [neumannL2Bilin_self, neumannL2Bilin_self,
      ← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_value_sq_eq_norm_value_sq]
    have heq : ∫ x in (Ω : Set _), (W1p.value (scalePullL a ha Ω u) x) ^ 2 =
        ∫ x in (Ω : Set _), (W1p.value u (a • x)) ^ 2 :=
      integral_congr_ae ((value_scalePullL_ae a ha Ω u).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [heq, hscale_int (fun y ↦ (W1p.value u y) ^ 2)]

private theorem scale_rayleigh_helper {a_n a2 g' g v' v : ℝ} (hpow : a_n ≠ 0) (ha2 : a2 ≠ 0)
    (hg : a_n * g = a2 * g') (hv : a_n * v = v') :
    g' / v' = a2⁻¹ * (g / v) := by
  have hg' : g' = a2⁻¹ * (a_n * g) := by rw [hg, inv_mul_cancel_left₀ ha2]
  rw [hg', ← hv, mul_div_assoc, mul_div_mul_left _ _ hpow]

private theorem scale_negDef_helper {a_n a2 lam g' g v' v : ℝ} (hpow : a_n ≠ 0)
    (hg : a_n * g = a2 * g') (hv : a_n * v = v') :
    g - a2 * lam * v = (a2 / a_n) * (g' - lam * v') := by
  have h1 : g = (a2 / a_n) * g' := by rw [div_mul_eq_mul_div, ← hg, mul_div_cancel_left₀ _ hpow]
  have h2 : v = a_n⁻¹ * v' := by rw [← hv, inv_mul_cancel_left₀ hpow]
  rw [h1, h2]
  ring

/-- Scaling law for variational Neumann eigenvalues: `μ_k(a Ω) = μ_k(Ω) / a²`. -/
theorem neumannEigenvalue_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    neumannEigenvalue (scaleOpen a ha Ω) k = neumannEigenvalue Ω k / a ^ 2 := by
  rw [neumannEigenvalue_def, neumannEigenvalue_def, div_eq_inv_mul]
  exact courantFischer_eq_of_linearEquiv_smul
    (neumannDirichletBilin (scaleOpen a ha Ω)) (neumannL2Bilin (scaleOpen a ha Ω))
    (neumannDirichletBilin Ω) (neumannL2Bilin Ω)
    (scaleOpenW1pEquiv a ha Ω) (inv_pos.mpr (sq_pos_of_pos ha)) (fun u ↦ by
      obtain ⟨hg, hv⟩ := scaleOpenW1pEquiv_forms a ha Ω u
      rw [LinearMap.BilinForm.rayleighQuotient_def, LinearMap.BilinForm.rayleighQuotient_def]
      exact scale_rayleigh_helper (pow_pos ha n).ne' (sq_pos_of_pos ha).ne' hg hv) k

/-- Scaling law for the variational Neumann counting function: `N^N_{a Ω}(λ) = N^N_Ω(a² λ)`. -/
theorem neumannCounting_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    neumannCounting (scaleOpen a ha Ω) lam = neumannCounting Ω (a ^ 2 * lam) := by
  rw [neumannCounting_def, neumannCounting_def, LinearMap.BilinForm.negInertiaIndex_def,
    LinearMap.BilinForm.negInertiaIndex_def]
  congr 1
  refine negDefDims_eq_of_linearEquiv_smul (scaleOpenW1pEquiv a ha Ω)
    (div_pos (sq_pos_of_pos ha) (pow_pos ha n)) fun u ↦ ?_
  obtain ⟨hg, hv⟩ := scaleOpenW1pEquiv_forms a ha Ω u
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  exact scale_negDef_helper (pow_pos ha n).ne' hg hv

private theorem map_restrict_scaleOpen_le (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (volume.restrict (scaleOpen a ha Ω : Set (EuclideanSpace ℝ (Fin n)))).map (fun y ↦ a⁻¹ • y) ≤
      ENNReal.ofReal (a ^ n) • volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hmaps : Set.MapsTo (fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y)
      (scaleOpen a ha Ω : Set (EuclideanSpace ℝ (Fin n)))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro _ ⟨x, hx, rfl⟩; simpa [inv_smul_smul₀ ha.ne'] using hx
  have h := MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume
    (scaleOpen a ha Ω).isOpen (smulCLM a⁻¹).differentiable.differentiableOn
    ((smul_right_injective _ (inv_ne_zero ha.ne')).injOn) hmaps
    (pow_pos (inv_pos.mpr ha) n) (fun y _ ↦ abs_det_fderiv_smul (inv_pos.mpr ha) y)
  have hinv : (ENNReal.ofReal (a⁻¹ ^ n))⁻¹ = ENNReal.ofReal (a ^ n) := by
    rw [← ENNReal.ofReal_inv_of_pos (pow_pos (inv_pos.mpr ha) n), inv_pow, inv_inv]
  rwa [hinv] at h

private theorem exists_scaleOpen_backL (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    ∃ backL : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
        Lp ℝ 2 (volume.restrict (scaleOpen a ha Ω : Set (EuclideanSpace ℝ (Fin n)))),
      W1p.value (mu := volume) (Omega := scaleOpen a ha Ω) (p := 2) =
        backL.comp ((W1p.value (mu := volume) (Omega := Ω) (p := 2)).comp
          (scalePullL a ha Ω)) := by
  have hmap := map_restrict_scaleOpen_le a ha Ω
  have hm : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ a⁻¹ • y)
      (volume.restrict (scaleOpen a ha Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (smulCLM a⁻¹).continuous.aemeasurable
  have hmem (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
      MemLp (fun y ↦ f (a⁻¹ • y)) 2
        (volume.restrict (scaleOpen a ha Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    refine (MeasureTheory.eLpNorm_comp_le_of_map_le_smul hm hmap 2).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      ENNReal.ofReal_ne_top) (Lp.eLpNorm_lt_top f)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [MeasureTheory.ae_comp_of_map_absolutelyContinuous hm
          (Measure.absolutelyContinuous_of_le_smul hmap) (Lp.coeFn_add f g)] with y hy
        rw [hy, Pi.add_apply, Pi.add_apply]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [MeasureTheory.ae_comp_of_map_absolutelyContinuous hm
          (Measure.absolutelyContinuous_of_le_smul hmap) (Lp.coeFn_smul c f)] with y hy
        rw [hy, Pi.smul_apply, Pi.smul_apply] }
    ((ENNReal.ofReal (a ^ n) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
        (Lp.eLpNorm_ne_top f))
        (MeasureTheory.eLpNorm_comp_le_of_map_le_smul hm hmap 2), ?_⟩
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(hmem (W1p.value (scalePullL a ha Ω u))).coeFn_toLp,
    MeasureTheory.ae_comp_of_map_absolutelyContinuous hm
      (Measure.absolutelyContinuous_of_le_smul hmap) (value_scalePullL_ae a ha Ω u)] with y h1 h2
  simp only [ContinuousLinearMap.comp_apply]
  change W1p.value u y = ((hmem (W1p.value (scalePullL a ha Ω u))).toLp _) y
  rw [h1, h2, smul_inv_smul₀ ha.ne']

/-- Positive dilations preserve compactness of the embedding `W^{1,2}(Ω) ↪ L²(Ω)`. -/
theorem isCompactOperator_valueL_scaleOpen (a : ℝ) (ha : 0 < a)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := scaleOpen a ha Ω) (p := 2)) := by
  obtain ⟨backL, hfac⟩ := exists_scaleOpen_backL a ha Ω
  rw [hfac]
  exact (hK.comp_clm (scalePullL a ha Ω)).clm_comp backL

end IsometryAndScaling

/-! ### Section 2: Cover Subadditivity and Variational Subdomain Comparison -/

section CoverAndSubdomain

variable {n : ℕ}

/-- **Finite cover subadditivity (Netrusov–Safarov)**: if open subsets `Ω_i ≤ Ω` cover `Ω` up to
a null set with covering multiplicity `|{i | x ∈ Ω_i}| ≤ h` (`h ≥ 1`) a.e. on `Ω`, and each
`W^{1,2}(Ω_i) ↪ L²(Ω_i)` is compact, then `N^N_Ω(λ) ≤ ∑ i, N^N_{Ω_i}(h λ)` for every `λ > 0`. -/
theorem neumannCounting_le_sum_of_cover (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ i, IsCompactOperator (W1p.value (mu := volume) (Omega := Ωi i) (p := 2)))
    (hsub : ∀ i, Ωi i ≤ Ω)
    (hcover : volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      ⋃ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n)))) = 0)
    {h : ℕ} (hh : 1 ≤ h)
    (hmult : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ({i : Fin m | x ∈ (Ωi i : Set (EuclideanSpace ℝ (Fin n)))}).ncard ≤ h)
    {lam : ℝ} (hlam : 0 < lam) :
    neumannCounting Ω lam ≤ ∑ i : Fin m, neumannCounting (Ωi i) ((h : ℝ) * lam) := by
  classical
  have hpiece (i : Fin m) :
      ∃ F : W1p volume (Ωi i) 2 →ₗ[ℝ] (Fin (neumannCounting (Ωi i) ((h : ℝ) * lam)) → ℝ),
        ∀ v : W1p volume (Ωi i) 2, F v = 0 →
          ((h : ℝ) * lam) * ‖W1p.value v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 := by
    by_cases hne : (Ωi i : Set (EuclideanSpace ℝ (Fin n))).Nonempty
    · obtain ⟨basis, μ, eigvec, _, hmono, htend, hval, heig, hμ⟩ :=
        exists_neumann_hilbertBasis hn hne (hK i)
      set Ni := neumannCounting (Ωi i) ((h : ℝ) * lam)
      refine ⟨LinearMap.pi fun j : Fin Ni ↦
        ((innerSL ℝ (basis j.val)).comp
          (W1p.value (mu := volume) (Omega := Ωi i) (p := 2))).toLinearMap,
        fun v hv ↦ ?_⟩
      have hge : (h : ℝ) * lam ≤ μ Ni := by
        by_contra hlt
        push Not at hlt
        rw [hμ Ni, neumannEigenvalue_lt_iff hn hne (hK i) Ni ((h : ℝ) * lam)] at hlt
        omega
      have hlow := mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono hval heig Ni v fun j hj ↦ by
        simpa using congr_fun hv ⟨j, hj⟩
      nlinarith [sq_nonneg ‖W1p.value v‖]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun v _ ↦ ?_⟩
      have hv0 : W1p.value v = 0 := Lp.ext <| by
        rw [ae_eq_bot.mpr (by rw [hne, Measure.restrict_empty])]; exact eventually_bot
      rw [hv0, norm_zero]
      simp
  choose Fi hFi using hpiece
  rw [neumannCounting_def]
  refine LinearMap.BilinForm.negInertiaIndex_le_of_forall_le
    (∑ i : Fin m, neumannCounting (Ωi i) ((h : ℝ) * lam)) fun W _ hFin hNeg ↦ ?_
  by_contra hgt
  push Not at hgt
  let Φ : W →ₗ[ℝ] ((i : Fin m) → Fin (neumannCounting (Ωi i) ((h : ℝ) * lam)) → ℝ) :=
    LinearMap.pi fun i ↦ (Fi i).comp ((W1p.restrictL (hsub i)).toLinearMap.comp W.subtype)
  have hfin_cod :
      Module.finrank ℝ ((i : Fin m) → Fin (neumannCounting (Ωi i) ((h : ℝ) * lam)) → ℝ) =
        ∑ i : Fin m, neumannCounting (Ωi i) ((h : ℝ) * lam) := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.finrank_pi, Fintype.card_fin]
  have hnot_inj : ¬ Function.Injective Φ := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦ hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨uW, huW_ker, huW_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  have hΦu : Φ uW = 0 := LinearMap.mem_ker.mp huW_ker
  let u : W1p volume Ω 2 := uW.val
  have hu_ne : u ≠ 0 := fun h0 ↦ huW_ne (Subtype.ext h0)
  have hpiece_ineq (i : Fin m) :
      ((h : ℝ) * lam) * ∫ x in (Ωi i : Set _), (W1p.value u x) ^ 2 ≤
        ∫ x in (Ωi i : Set _), ‖W1p.gradient u x‖ ^ 2 := by
    have h0 : Fi i (W1p.restrictL (hsub i) u) = 0 := congr_fun hΦu i
    have hle := hFi i (W1p.restrictL (hsub i) u) h0
    rw [← W1p.integral_value_sq_eq_norm_value_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hle
    have hv_eq : ∫ x in (Ωi i : Set _), (W1p.value (W1p.restrictL (hsub i) u) x) ^ 2 =
        ∫ x in (Ωi i : Set _), (W1p.value u x) ^ 2 :=
      integral_congr_ae ((W1p.value_restrictL_ae (hsub i) u).mono fun _ hx ↦ by
        dsimp only; rw [hx])
    have hg_eq : ∫ x in (Ωi i : Set _), ‖W1p.gradient (W1p.restrictL (hsub i) u) x‖ ^ 2 =
        ∫ x in (Ωi i : Set _), ‖W1p.gradient u x‖ ^ 2 :=
      integral_congr_ae ((W1p.gradient_restrictL_ae (hsub i) u).mono fun _ hx ↦ by
        dsimp only; rw [hx])
    rwa [hv_eq, hg_eq] at hle
  have hsum_piece :
      ((h : ℝ) * lam) * ∑ i : Fin m, ∫ x in (Ωi i : Set _), (W1p.value u x) ^ 2 ≤
        ∑ i : Fin m, ∫ x in (Ωi i : Set _), ‖W1p.gradient u x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hpiece_ineq i
  let mult : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ((Finset.univ.filter fun i : Fin m ↦ x ∈ (Ωi i : Set _)).card : ℝ)
  have hmult_eq_ncard (x : EuclideanSpace ℝ (Fin n)) :
      (Finset.univ.filter fun i : Fin m ↦ x ∈ (Ωi i : Set _)).card =
        ({i : Fin m | x ∈ (Ωi i : Set _)}).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext i; simp
  have hsum_ind (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      ∑ i : Fin m, (Ωi i : Set _).indicator f x = mult x * f x := by
    simp only [Set.indicator_apply, mult, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  have hint_ind_val (i : Fin m) :
      Integrable ((Ωi i : Set _).indicator fun x ↦ (W1p.value u x) ^ 2)
        (volume.restrict (Ω : Set _)) :=
    (Lp.memLp (W1p.value u)).integrable_sq.indicator (Ωi i).isOpen.measurableSet
  have hint_ind_grad (i : Fin m) :
      Integrable ((Ωi i : Set _).indicator fun x ↦ ‖W1p.gradient u x‖ ^ 2)
        (volume.restrict (Ω : Set _)) :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_sq.indicator (Ωi i).isOpen.measurableSet
  have hsum_val :
      ∑ i : Fin m, ∫ x in (Ωi i : Set _), (W1p.value u x) ^ 2 =
        ∫ x in (Ω : Set _), mult x * (W1p.value u x) ^ 2 := by
    calc ∑ i : Fin m, ∫ x in (Ωi i : Set _), (W1p.value u x) ^ 2
        = ∑ i : Fin m, ∫ x in (Ω : Set _),
            (Ωi i : Set _).indicator (fun y ↦ (W1p.value u y) ^ 2) x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_indicator (Ωi i).isOpen.measurableSet,
            Measure.restrict_restrict (Ωi i).isOpen.measurableSet,
            Set.inter_eq_self_of_subset_left (SetLike.coe_subset_coe.mpr (hsub i))]
      _ = ∫ x in (Ω : Set _), ∑ i : Fin m,
            (Ωi i : Set _).indicator (fun y ↦ (W1p.value u y) ^ 2) x :=
          (integral_finsetSum Finset.univ fun i _ ↦ hint_ind_val i).symm
      _ = ∫ x in (Ω : Set _), mult x * (W1p.value u x) ^ 2 :=
          integral_congr_ae (.of_forall fun x ↦ hsum_ind _ x)
  have hsum_grad :
      ∑ i : Fin m, ∫ x in (Ωi i : Set _), ‖W1p.gradient u x‖ ^ 2 =
        ∫ x in (Ω : Set _), mult x * ‖W1p.gradient u x‖ ^ 2 := by
    calc ∑ i : Fin m, ∫ x in (Ωi i : Set _), ‖W1p.gradient u x‖ ^ 2
        = ∑ i : Fin m, ∫ x in (Ω : Set _),
            (Ωi i : Set _).indicator (fun y ↦ ‖W1p.gradient u y‖ ^ 2) x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_indicator (Ωi i).isOpen.measurableSet,
            Measure.restrict_restrict (Ωi i).isOpen.measurableSet,
            Set.inter_eq_self_of_subset_left (SetLike.coe_subset_coe.mpr (hsub i))]
      _ = ∫ x in (Ω : Set _), ∑ i : Fin m,
            (Ωi i : Set _).indicator (fun y ↦ ‖W1p.gradient u y‖ ^ 2) x :=
          (integral_finsetSum Finset.univ fun i _ ↦ hint_ind_grad i).symm
      _ = ∫ x in (Ω : Set _), mult x * ‖W1p.gradient u x‖ ^ 2 :=
          integral_congr_ae (.of_forall fun x ↦ hsum_ind _ x)
  have hmult_ge_one : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 : ℝ) ≤ mult x := by
    have hae_cov : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        x ∈ ⋃ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [ae_iff, Measure.restrict_apply' (s := (Ω : Set (EuclideanSpace ℝ (Fin n))))
        Ω.isOpen.measurableSet]
      have hset : {x | ¬ x ∈ ⋃ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n)))} ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n))) =
          (Ω : Set (EuclideanSpace ℝ (Fin n))) \
            ⋃ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n))) := by
        ext x; simp [and_comm]
      rw [hset]
      exact hcover
    filter_upwards [hae_cov] with x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hpos : 1 ≤ (Finset.univ.filter fun j : Fin m ↦ x ∈ (Ωi j : Set _)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    dsimp only [mult]
    exact_mod_cast hpos
  have hval_le : ‖W1p.value u‖ ^ 2 ≤ ∫ x in (Ω : Set _), mult x * (W1p.value u x) ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    have hint_mult : Integrable (fun x ↦ mult x * (W1p.value u x) ^ 2)
        (volume.restrict (Ω : Set _)) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_ind_val i).congr
        (.of_forall fun x ↦ hsum_ind _ x)
    refine integral_mono_ae (Lp.memLp (W1p.value u)).integrable_sq hint_mult ?_
    filter_upwards [hmult_ge_one] with x hx
    nlinarith [sq_nonneg (W1p.value u x)]
  have hgrad_le : ∫ x in (Ω : Set _), mult x * ‖W1p.gradient u x‖ ^ 2 ≤
      (h : ℝ) * ‖W1p.gradient u‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
    have hint_mult : Integrable (fun x ↦ mult x * ‖W1p.gradient u x‖ ^ 2)
        (volume.restrict (Ω : Set _)) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_ind_grad i).congr
        (.of_forall fun x ↦ hsum_ind _ x)
    refine integral_mono_ae hint_mult
      ((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul (h : ℝ)) ?_
    filter_upwards [hmult] with x hx
    have hx' : mult x ≤ (h : ℝ) := by
      dsimp only [mult]; rw [hmult_eq_ncard]; exact_mod_cast hx
    exact mul_le_mul_of_nonneg_right hx' (sq_nonneg _)
  have hneg := hNeg u uW.property hu_ne
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    neumannDirichletBilin_self, neumannL2Bilin_self] at hneg
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  rw [hsum_val, hsum_grad] at hsum_piece
  have hcomb : ((h : ℝ) * lam) * ‖W1p.value u‖ ^ 2 ≤ (h : ℝ) * ‖W1p.gradient u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hval_le (by positivity)).trans (hsum_piece.trans hgrad_le)
  nlinarith

/-- Pairwise-disjoint cover subadditivity (`h = 1`): if pairwise disjoint open subsets `Ω_i ≤ Ω`
cover `Ω` up to a null set and each `W^{1,2}(Ω_i) ↪ L²(Ω_i)` is compact, then
`N^N_Ω(λ) ≤ ∑ i, N^N_{Ω_i}(λ)` for every `λ > 0`. -/
theorem neumannCounting_le_sum_of_pairwiseDisjoint (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {m : ℕ}
    (Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ i, IsCompactOperator (W1p.value (mu := volume) (Omega := Ωi i) (p := 2)))
    (hsub : ∀ i, Ωi i ≤ Ω)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ωi i : Set (EuclideanSpace ℝ (Fin n)))
      (Ωi j : Set (EuclideanSpace ℝ (Fin n))))
    (hcover : volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      ⋃ i : Fin m, (Ωi i : Set (EuclideanSpace ℝ (Fin n)))) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    neumannCounting Ω lam ≤ ∑ i : Fin m, neumannCounting (Ωi i) lam := by
  classical
  simpa only [Nat.cast_one, one_mul] using
    neumannCounting_le_sum_of_cover hn Ωi hK hsub hcover (h := 1) le_rfl
      (.of_forall fun x ↦ by
        have hsub' : ({i : Fin m | x ∈ (Ωi i : Set _)}).Subsingleton := fun i hi j hj ↦ by
          by_contra hij
          exact Set.disjoint_left.mp (hdisj hij) hi hj
        rcases hsub'.eq_empty_or_singleton with h0 | ⟨i, h1⟩
        · rw [h0]; simp
        · rw [h1]; simp) hlam

/-- **Variational subdomain / hole-removal comparison (`L²` form)**: if `Ω' ≤ Ω`, `eigvec` is an
`L²(Ω)`-orthonormal Neumann eigenbasis of `Ω` with eigenvalues `neumannEigenvalue Ω`, and the
first `N` eigenfunctions carry total `L²` mass at most `ε ∈ [0, 1)` on `Ω \ Ω'`, then
`μ_i(Ω') ≤ μ_i(Ω) / (1 - ε)` for every `i < N`. -/
theorem neumannEigenvalue_le_div_one_sub_of_l2_small
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω' ≤ Ω)
    {ε : ℝ} (hε1 : ε < 1) {N : ℕ}
    {eigvec : ℕ → W1p volume Ω 2}
    (hmono : Monotone (neumannEigenvalue Ω))
    (hortho : ∀ i j, neumannL2Bilin Ω (eigvec i) (eigvec j) = if i = j then 1 else 0)
    (heig : ∀ k (v : W1p volume Ω 2),
      neumannDirichletBilin Ω (eigvec k) v =
        neumannEigenvalue Ω k * neumannL2Bilin Ω (eigvec k) v)
    (hsmall : ∑ k : Fin N, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) \
        (Ω' : Set (EuclideanSpace ℝ (Fin n))), (W1p.value (eigvec k.val) x) ^ 2 ≤ ε) :
    ∀ i : Fin N, neumannEigenvalue Ω' i.val ≤ neumannEigenvalue Ω i.val / (1 - ε) := by
  intro i
  set k : ℕ := i.val
  let ψ : Fin (k + 1) → W1p volume Ω' 2 := fun j ↦ W1p.restrictL hsub (eigvec j.val)
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have hlower (c : Fin (k + 1) → ℝ) :
      (1 - ε) * ∑ j : Fin (k + 1), (c j) ^ 2 ≤
        ‖W1p.value (∑ j : Fin (k + 1), c j • ψ j)‖ ^ 2 := by
    let u : W1p volume Ω 2 := ∑ j : Fin (k + 1), c j • eigvec j.val
    have hu' : ∑ j : Fin (k + 1), c j • ψ j = W1p.restrictL hsub u := by
      simp [u, ψ, map_sum, map_smul]
    rw [hu', ← W1p.integral_value_sq_eq_norm_value_sq]
    have hres_eq : ∫ x in (Ω' : Set _), (W1p.value (W1p.restrictL hsub u) x) ^ 2 =
        ∫ x in (Ω' : Set _), (W1p.value u x) ^ 2 :=
      integral_congr_ae ((W1p.value_restrictL_ae hsub u).mono fun _ hx ↦ by dsimp only; rw [hx])
    rw [hres_eq]
    have hsplit : ∫ x in (Ω : Set _), (W1p.value u x) ^ 2 =
        (∫ x in (Ω' : Set _), (W1p.value u x) ^ 2) +
          ∫ x in (Ω : Set _) \ (Ω' : Set _), (W1p.value u x) ^ 2 := by
      have hunion : (Ω' : Set (EuclideanSpace ℝ (Fin n))) ∪
          ((Ω : Set (EuclideanSpace ℝ (Fin n))) \ (Ω' : Set (EuclideanSpace ℝ (Fin n)))) =
            (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
        ext x
        simp only [Set.mem_union, Set.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hx ↦ SetLike.coe_subset_coe.mpr hsub hx) And.left,
          fun hx ↦ by by_cases hx' : x ∈ (Ω' : Set _) <;> simp [hx, hx']⟩
      have hint_Ω : IntegrableOn (fun x ↦ (W1p.value u x) ^ 2) (Ω : Set _) volume :=
        (Lp.memLp (W1p.value u)).integrable_sq
      rw [← setIntegral_union disjoint_sdiff_self_right
        (Ω.isOpen.measurableSet.diff Ω'.isOpen.measurableSet)
        (hint_Ω.mono_set (SetLike.coe_subset_coe.mpr hsub))
        (hint_Ω.mono_set Set.sdiff_subset), hunion]
    have hu_norm : ∫ x in (Ω : Set _), (W1p.value u x) ^ 2 = ∑ j : Fin (k + 1), (c j) ^ 2 := by
      rw [W1p.integral_value_sq_eq_norm_value_sq, ← neumannL2Bilin_self]
      exact LinearMap.BilinForm.b_apply_sum_smul_of_b_orthonormal
        (fun a b ↦ by simpa [Fin.ext_iff] using hortho a.val b.val) c
    have hdiff_le : ∫ x in (Ω : Set _) \ (Ω' : Set _), (W1p.value u x) ^ 2 ≤
        ε * ∑ j : Fin (k + 1), (c j) ^ 2 := by
      have hu_ae : ∀ᵐ x ∂volume.restrict ((Ω : Set _) \ (Ω' : Set _)),
          W1p.value u x = ∑ j : Fin (k + 1), c j * W1p.value (eigvec j.val) x := by
        have h := W1p.value_finsetSum_ae (Finset.univ : Finset (Fin (k + 1)))
          (fun j ↦ c j • eigvec j.val)
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset h,
          ae_all_iff.mpr fun j : Fin (k + 1) ↦
            ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset
              (W1p.value_smul_ae (c j) (eigvec j.val))] with x hsum hsmul
        rw [hsum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsmul j, Pi.smul_apply, smul_eq_mul]
      have hint_each (j : Fin (k + 1)) :
          Integrable (fun x ↦ (W1p.value (eigvec j.val) x) ^ 2)
            (volume.restrict ((Ω : Set _) \ (Ω' : Set _))) :=
        ((Lp.memLp (W1p.value (eigvec j.val))).integrable_sq).mono_measure
          (Measure.restrict_mono Set.sdiff_subset le_rfl)
      have hcs_ae : ∀ᵐ x ∂volume.restrict ((Ω : Set _) \ (Ω' : Set _)),
          (W1p.value u x) ^ 2 ≤ (∑ j : Fin (k + 1), (c j) ^ 2) *
            ∑ j : Fin (k + 1), (W1p.value (eigvec j.val) x) ^ 2 := by
        filter_upwards [hu_ae] with x hx
        rw [hx]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun j ↦ W1p.value (eigvec j.val) x)
      have hint_u_diff : Integrable (fun x ↦ (W1p.value u x) ^ 2)
          (volume.restrict ((Ω : Set _) \ (Ω' : Set _))) :=
        ((Lp.memLp (W1p.value u)).integrable_sq).mono_measure
          (Measure.restrict_mono Set.sdiff_subset le_rfl)
      have hle1 : ∫ x in (Ω : Set _) \ (Ω' : Set _), (W1p.value u x) ^ 2 ≤
          (∑ j : Fin (k + 1), (c j) ^ 2) *
            ∑ j : Fin (k + 1), ∫ x in (Ω : Set _) \ (Ω' : Set _),
              (W1p.value (eigvec j.val) x) ^ 2 := by
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_each j, ← integral_const_mul]
        exact integral_mono_ae hint_u_diff
          ((integrable_finsetSum Finset.univ fun j _ ↦ hint_each j).const_mul _) hcs_ae
      have hsub_sum : ∑ j : Fin (k + 1), ∫ x in (Ω : Set _) \ (Ω' : Set _),
            (W1p.value (eigvec j.val) x) ^ 2 ≤
          ∑ j : Fin N, ∫ x in (Ω : Set _) \ (Ω' : Set _),
            (W1p.value (eigvec j.val) x) ^ 2 := by
        let g : ℕ → ℝ := fun m ↦ ∫ x in (Ω : Set _) \ (Ω' : Set _), (W1p.value (eigvec m) x) ^ 2
        have hkN : k + 1 ≤ N := i.isLt
        change ∑ j : Fin (k + 1), g j.val ≤ ∑ j : Fin N, g j.val
        rw [Fin.sum_univ_eq_sum_range g (k + 1), Fin.sum_univ_eq_sum_range g N]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
          fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      calc ∫ x in (Ω : Set _) \ (Ω' : Set _), (W1p.value u x) ^ 2
          ≤ (∑ j : Fin (k + 1), (c j) ^ 2) *
              ∑ j : Fin (k + 1), ∫ x in (Ω : Set _) \ (Ω' : Set _),
                (W1p.value (eigvec j.val) x) ^ 2 := hle1
        _ ≤ (∑ j : Fin (k + 1), (c j) ^ 2) * ε :=
            mul_le_mul_of_nonneg_left (hsub_sum.trans hsmall)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ε * ∑ j : Fin (k + 1), (c j) ^ 2 := mul_comm _ _
    linarith
  have hupper (c : Fin (k + 1) → ℝ) :
      ‖W1p.gradient (∑ j : Fin (k + 1), c j • ψ j)‖ ^ 2 ≤
        neumannEigenvalue Ω k * ∑ j : Fin (k + 1), (c j) ^ 2 := by
    let u : W1p volume Ω 2 := ∑ j : Fin (k + 1), c j • eigvec j.val
    have hu' : ∑ j : Fin (k + 1), c j • ψ j = W1p.restrictL hsub u := by
      simp [u, ψ, map_sum, map_smul]
    rw [hu', ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hres_eq : ∫ x in (Ω' : Set _), ‖W1p.gradient (W1p.restrictL hsub u) x‖ ^ 2 =
        ∫ x in (Ω' : Set _), ‖W1p.gradient u x‖ ^ 2 :=
      integral_congr_ae ((W1p.gradient_restrictL_ae hsub u).mono fun _ hx ↦ by
        dsimp only; rw [hx])
    rw [hres_eq]
    have hmono_int : ∫ x in (Ω' : Set _), ‖W1p.gradient u x‖ ^ 2 ≤
        ∫ x in (Ω : Set _), ‖W1p.gradient u x‖ ^ 2 :=
      setIntegral_mono_set (Lp.memLp (W1p.gradient u)).norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _) (.of_forall (SetLike.coe_subset_coe.mpr hsub))
    refine hmono_int.trans ?_
    rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← neumannDirichletBilin_self]
    have hdiag := LinearMap.BilinForm.apply_sum_smul_of_b_orthonormal_eigenvecs
      (a := neumannDirichletBilin Ω) (b := neumannL2Bilin Ω) (V := ⊤)
      (e := fun j : Fin (k + 1) ↦ eigvec j.val)
      (μ := fun j : Fin (k + 1) ↦ neumannEigenvalue Ω j.val)
      (fun j ↦ ⟨trivial, fun v _ ↦ heig j.val v⟩)
      (fun a b ↦ by simpa [Fin.ext_iff] using hortho a.val b.val) c
    rw [hdiag, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hjle : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    rw [mul_comm (neumannEigenvalue Ω k)]
    exact mul_le_mul_of_nonneg_left (hmono hjle) (sq_nonneg _)
  have hli : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := hlower c
    rw [hc, map_zero, norm_zero, zero_pow two_ne_zero] at h0
    have hsum0 : ∑ j : Fin (k + 1), (c j) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    intro j
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp hsum0 j (Finset.mem_univ j))
  let W : Submodule ℝ (W1p volume Ω' 2) := Submodule.span ℝ (Set.range ψ)
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range ψ)
  have hdim : Module.finrank ℝ W = k + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine neumannEigenvalue_le_of_finrank (W := W) hdim fun u hu _ ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have hup := hupper c
  have hlo := hlower c
  have hnn : 0 ≤ neumannEigenvalue Ω k := neumannEigenvalue_nonneg Ω k
  rw [div_mul_eq_mul_div, le_div_iff₀ h1mε]
  nlinarith

/-- **Variational subdomain / hole-removal comparison (`L^∞` form)**: if the first `N` orthonormal
Neumann eigenfunctions of `Ω` are bounded a.e. by `Φ` on `Ω \ Ω'` and
`volume.real (Ω \ Ω') * Φ² * N ≤ ε < 1`, then `μ_i(Ω') ≤ μ_i(Ω) / (1 - ε)` for all `i < N`. -/
theorem neumannEigenvalue_le_div_one_sub_of_linfty
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω' ≤ Ω)
    (hfin : volume ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      (Ω' : Set (EuclideanSpace ℝ (Fin n)))) ≠ ⊤)
    {ε Φ : ℝ} (hε1 : ε < 1) {N : ℕ}
    {eigvec : ℕ → W1p volume Ω 2}
    (hmono : Monotone (neumannEigenvalue Ω))
    (hortho : ∀ i j, neumannL2Bilin Ω (eigvec i) (eigvec j) = if i = j then 1 else 0)
    (heig : ∀ k (v : W1p volume Ω 2),
      neumannDirichletBilin Ω (eigvec k) v =
        neumannEigenvalue Ω k * neumannL2Bilin Ω (eigvec k) v)
    (hΦ : ∀ k : Fin N, ∀ᵐ x ∂volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      (Ω' : Set (EuclideanSpace ℝ (Fin n)))), |W1p.value (eigvec k.val) x| ≤ Φ)
    (hvol : volume.real ((Ω : Set (EuclideanSpace ℝ (Fin n))) \
      (Ω' : Set (EuclideanSpace ℝ (Fin n)))) * Φ ^ 2 * (N : ℝ) ≤ ε) :
    ∀ i : Fin N, neumannEigenvalue Ω' i.val ≤ neumannEigenvalue Ω i.val / (1 - ε) := by
  refine neumannEigenvalue_le_div_one_sub_of_l2_small hsub hε1 hmono hortho heig ?_
  let D : Set (EuclideanSpace ℝ (Fin n)) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))) \ (Ω' : Set (EuclideanSpace ℝ (Fin n)))
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hfin
  have heach (k : Fin N) :
      ∫ x in D, (W1p.value (eigvec k.val) x) ^ 2 ≤ volume.real D * Φ ^ 2 := by
    have hint : Integrable (fun x ↦ (W1p.value (eigvec k.val) x) ^ 2) (volume.restrict D) :=
      ((Lp.memLp (W1p.value (eigvec k.val))).integrable_sq).mono_measure
        (Measure.restrict_mono Set.sdiff_subset le_rfl)
    calc ∫ x in D, (W1p.value (eigvec k.val) x) ^ 2
        ≤ ∫ _ in D, Φ ^ 2 := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [hΦ k] with x hx
          have h1 : |W1p.value (eigvec k.val) x| ≤ |Φ| := hx.trans (le_abs_self Φ)
          exact sq_le_sq.mpr h1
      _ = volume.real D * Φ ^ 2 := by
          rw [setIntegral_const (μ := volume) (s := D), smul_eq_mul]
  calc ∑ k : Fin N, ∫ x in D, (W1p.value (eigvec k.val) x) ^ 2
      ≤ ∑ _ : Fin N, volume.real D * Φ ^ 2 := Finset.sum_le_sum fun k _ ↦ heach k
    _ = volume.real D * Φ ^ 2 * (N : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ε := hvol

end CoverAndSubdomain

end TauCeti.PDE
