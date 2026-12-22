/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.MStructure

import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Isometric Transport of Alfsen--Effros $M$-Structure

This module proves that linear isometry equivalences between normed spaces over `𝕜` (`[RCLike 𝕜]`)
preserve and reflect $L$-projections, $M$-projections (under conjugation), $L$-summands,
$M$-summands, and $M$-ideals (via the induced dual linear isometry equivalence on `StrongDual 𝕜`).

## Main declarations

* `LinearIsometryEquiv.isLProjection_conj_iff`, `LinearIsometryEquiv.isMProjection_conj_iff`
* `LinearIsometryEquiv.isLSummand_map`, `Submodule.IsLSummand.map_linearIsometryEquiv`
* `LinearIsometryEquiv.isMSummand_map`, `Submodule.IsMSummand.map_linearIsometryEquiv`
* `LinearIsometryEquiv.isMIdeal_map`, `Submodule.IsMIdeal.map_linearIsometryEquiv`

## References

* Charalampos Magiatis, *Ideals with approximate unit in semicrossed products*, arXiv:2301.04380
  (2023) (source licensed under CC BY 4.0).
-/

public section

section IsometricTransport

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma linearIsometryEquiv_norm_comp_le {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (f : Y →L[𝕜] Z) (e : X ≃ₗᵢ[𝕜] Y) :
    ‖f.comp e.toLinearIsometry.toContinuousLinearMap‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ by
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, e.norm_map] using f.le_opNorm (e x)

private noncomputable def dualLinearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) :
    StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 F where
  toFun f := f.comp e.symm.toLinearIsometry.toContinuousLinearMap
  invFun g := g.comp e.toLinearIsometry.toContinuousLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  norm_map' f := le_antisymm (linearIsometryEquiv_norm_comp_le f e.symm) <| by
    have h : f = (f.comp e.symm.toLinearIsometry.toContinuousLinearMap).comp
        e.toLinearIsometry.toContinuousLinearMap := by ext x; simp
    calc ‖f‖ = ‖(f.comp e.symm.toLinearIsometry.toContinuousLinearMap).comp
          e.toLinearIsometry.toContinuousLinearMap‖ := by nth_rw 1 [h]
      _ ≤ ‖f.comp e.symm.toLinearIsometry.toContinuousLinearMap‖ :=
        linearIsometryEquiv_norm_comp_le _ e

private lemma conj_idem_iff (e : E ≃ₗᵢ[𝕜] F) (P : E →L[𝕜] E) :
    IsIdempotentElem (e.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp e.symm.toLinearIsometry.toContinuousLinearMap)) ↔
      IsIdempotentElem P := by
  constructor <;> intro h <;> ext z
  · exact e.injective <| by simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun h (e z)
  · exact congrArg e <| by simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun h (e.symm z)

private lemma conj_norm_eq_iff (e : E ≃ₗᵢ[𝕜] F) (P : E →L[𝕜] E) (g : ℝ → ℝ → ℝ) :
    (∀ y : F, ‖y‖ = g
      ‖(e.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp e.symm.toLinearIsometry.toContinuousLinearMap)) y‖
      ‖(1 - e.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp e.symm.toLinearIsometry.toContinuousLinearMap)) y‖) ↔
    (∀ x : E, ‖x‖ = g ‖P x‖ ‖(1 - P) x‖) := by
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · simpa only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.symm_apply_apply, ← e.map_sub, e.norm_map] using h (e x)
  · have hx := h (e.symm y)
    rw [e.symm.norm_map, ← e.norm_map (P (e.symm y)), ← e.norm_map ((1 - P) (e.symm y)),
      sub_apply, one_apply_eq_self, map_sub, e.apply_symm_apply] at hx
    simpa only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] using hx

/-- Conjugating a bounded linear operator by a linear isometry equivalence preserves and reflects
being an $L$-projection. -/
theorem LinearIsometryEquiv.isLProjection_conj_iff (e : E ≃ₗᵢ[𝕜] F) (P : E →L[𝕜] E) :
    IsLprojection F (e.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp e.symm.toLinearIsometry.toContinuousLinearMap)) ↔
      IsLprojection E P := by
  refine ⟨fun h ↦ ⟨(conj_idem_iff e P).mp h.proj, ?_⟩,
    fun h ↦ ⟨(conj_idem_iff e P).mpr h.proj, ?_⟩⟩
  · simpa only [ContinuousLinearMap.smul_def] using
      (conj_norm_eq_iff e P (· + ·)).mp fun y ↦ by simpa using h.Lnorm y
  · simpa only [ContinuousLinearMap.smul_def] using
      (conj_norm_eq_iff e P (· + ·)).mpr fun x ↦ by simpa using h.Lnorm x

/-- Conjugating a bounded linear operator by a linear isometry equivalence preserves and reflects
being an $M$-projection. -/
theorem LinearIsometryEquiv.isMProjection_conj_iff (e : E ≃ₗᵢ[𝕜] F) (P : E →L[𝕜] E) :
    IsMprojection F (e.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp e.symm.toLinearIsometry.toContinuousLinearMap)) ↔
      IsMprojection E P := by
  refine ⟨fun h ↦ ⟨(conj_idem_iff e P).mp h.proj, ?_⟩,
    fun h ↦ ⟨(conj_idem_iff e P).mpr h.proj, ?_⟩⟩
  · simpa only [ContinuousLinearMap.smul_def] using
      (conj_norm_eq_iff e P max).mp fun y ↦ by simpa using h.Mnorm y
  · simpa only [ContinuousLinearMap.smul_def] using
      (conj_norm_eq_iff e P max).mpr fun x ↦ by simpa using h.Mnorm x

private lemma range_conj_eq_map (e : E ≃ₗᵢ[𝕜] F) (P : E →L[𝕜] E) :
    LinearMap.range (e.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp e.symm.toLinearIsometry.toContinuousLinearMap)).toLinearMap =
      (LinearMap.range P.toLinearMap).map (e : E →ₗ[𝕜] F) := by
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    Submodule.mem_map]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨P (e.symm x), ⟨e.symm x, rfl⟩, hx⟩,
    fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨e x, by simpa using hy⟩⟩

/-- A linear isometry equivalence preserves and reflects $L$-summands. -/
theorem LinearIsometryEquiv.isLSummand_map (e : E ≃ₗᵢ[𝕜] F) {J : Submodule 𝕜 E} :
    (J.map (e : E →ₗ[𝕜] F)).IsLSummand ↔ J.IsLSummand := by
  rw [Submodule.isLSummand_iff, Submodule.isLSummand_iff]
  refine ⟨fun ⟨Q, hQ, hQr⟩ ↦ ⟨_, (e.symm.isLProjection_conj_iff Q).mpr hQ, ?_⟩,
    fun ⟨P, hP, hPr⟩ ↦ ⟨_, (e.isLProjection_conj_iff P).mpr hP, ?_⟩⟩
  · rw [range_conj_eq_map e.symm Q, hQr]; ext x; simp
  · rw [range_conj_eq_map, hPr]

/-- A linear isometry equivalence preserves and reflects $M$-summands. -/
theorem LinearIsometryEquiv.isMSummand_map (e : E ≃ₗᵢ[𝕜] F) {J : Submodule 𝕜 E} :
    (J.map (e : E →ₗ[𝕜] F)).IsMSummand ↔ J.IsMSummand := by
  rw [Submodule.isMSummand_iff, Submodule.isMSummand_iff]
  refine ⟨fun ⟨Q, hQ, hQr⟩ ↦ ⟨_, (e.symm.isMProjection_conj_iff Q).mpr hQ, ?_⟩,
    fun ⟨P, hP, hPr⟩ ↦ ⟨_, (e.isMProjection_conj_iff P).mpr hP, ?_⟩⟩
  · rw [range_conj_eq_map e.symm Q, hQr]; ext x; simp
  · rw [range_conj_eq_map, hPr]

/-- A linear isometry equivalence preserves and reflects $M$-ideals. -/
theorem LinearIsometryEquiv.isMIdeal_map (e : E ≃ₗᵢ[𝕜] F) {J : Submodule 𝕜 E} :
    (J.map (e : E →ₗ[𝕜] F)).IsMIdeal ↔ J.IsMIdeal := by
  rw [Submodule.isMIdeal_iff, Submodule.isMIdeal_iff]
  have hclosed : IsClosed ((J.map (e : E →ₗ[𝕜] F) : Submodule 𝕜 F) : Set F) ↔
      IsClosed (J : Set E) := by
    have himg : ((J.map (e : E →ₗ[𝕜] F) : Submodule 𝕜 F) : Set F) = e '' (J : Set E) := by
      ext y; simp
    exact himg ▸ e.toHomeomorph.isClosed_image
  have hann : (J.map (e : E →ₗ[𝕜] F)).orthogonalBilin (topDualPairing 𝕜 F).flip =
      (J.orthogonalBilin (topDualPairing 𝕜 E).flip).map
        (dualLinearIsometryEquiv e : StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 F) := by
    ext g
    simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply,
      Submodule.mem_map]
    refine ⟨fun hg ↦ ⟨(dualLinearIsometryEquiv e).symm g, fun x hx ↦ hg (e x) ⟨x, hx, rfl⟩,
        by simp⟩, fun ⟨f, hf, hfg⟩ _ ⟨x, hx, hxy⟩ ↦ ?_⟩
    rw [← hfg, ← hxy]
    change f (e.symm (e x)) = 0
    rw [e.symm_apply_apply]
    exact hf x hx
  rw [hclosed, hann, (dualLinearIsometryEquiv e).isLSummand_map]

/-- Forward transport of an $L$-summand along a linear isometry equivalence. -/
private theorem Submodule.IsLSummand.map_linearIsometryEquiv {J : Submodule 𝕜 E} (hJ : J.IsLSummand)
    (e : E ≃ₗᵢ[𝕜] F) : (J.map (e : E →ₗ[𝕜] F)).IsLSummand :=
  (e.isLSummand_map).mpr hJ

/-- Forward transport of an $M$-summand along a linear isometry equivalence. -/
theorem Submodule.IsMSummand.map_linearIsometryEquiv {J : Submodule 𝕜 E} (hJ : J.IsMSummand)
    (e : E ≃ₗᵢ[𝕜] F) : (J.map (e : E →ₗ[𝕜] F)).IsMSummand :=
  (e.isMSummand_map).mpr hJ

/-- Forward transport of an $M$-ideal along a linear isometry equivalence. -/
theorem Submodule.IsMIdeal.map_linearIsometryEquiv {J : Submodule 𝕜 E} (hJ : J.IsMIdeal)
    (e : E ≃ₗᵢ[𝕜] F) : (J.map (e : E →ₗ[𝕜] F)).IsMIdeal :=
  (e.isMIdeal_map).mpr hJ

end IsometricTransport
