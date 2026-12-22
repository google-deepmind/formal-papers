/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.ShearChart

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Neumann Boundary Trace Localization and Integration by Parts

Transfers boundary traction functionals on a Neumann boundary chart `x₀ ∈ Γ_N` into flattened
half-space volume divergence and forcing terms via the graph area formula and half-space
Gauss--Green integration by parts (`TauCeti.PDE.frontierTrace_chart_eq_volume_ibp`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Section 1: Surface Jacobian Smoothness and Half-Space Trace Integration by Parts -/

section NeumannTraceIBP

variable {d : ℕ}

/-- The graph surface area Jacobian `y' ↦ √(1 + ‖Dψ(y')‖²)` is `C^m` whenever `ψ` is `C^{m+1}`. -/
theorem contDiff_surfaceFactor {m : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) ψ) :
    ContDiff ℝ (m : WithTop ℕ∞)
      fun y' : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 + ‖fderiv ℝ ψ y'‖ ^ 2) := by
  have hnorm_sq : ∀ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
      ‖L‖ ^ 2 = ∑ i : Fin d, (L (EuclideanSpace.single i (1 : ℝ))) ^ 2 := fun L ↦ by
    let v : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L
    have hv_norm : ‖L‖ = ‖v‖ := by simp [v]
    rw [hv_norm, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    have hi : v i = ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    rw [hi, InnerProductSpace.toDual_symm_apply]
  have hfun : (fun y' : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 + ‖fderiv ℝ ψ y'‖ ^ 2)) =
      fun y' ↦ Real.sqrt (1 + ∑ i : Fin d,
        (fderiv ℝ ψ y' (EuclideanSpace.single i (1 : ℝ))) ^ 2) :=
    funext fun y' ↦ by rw [hnorm_sq]
  rw [hfun]
  have hfd : ContDiff ℝ (m : WithTop ℕ∞) (fderiv ℝ ψ) :=
    hψ.fderiv_right (by norm_cast)
  have hsum : ContDiff ℝ (m : WithTop ℕ∞) fun y' : EuclideanSpace ℝ (Fin d) ↦
      1 + ∑ i : Fin d, (fderiv ℝ ψ y' (EuclideanSpace.single i (1 : ℝ))) ^ 2 :=
    contDiff_const.add <| ContDiff.sum fun i _ ↦
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hfd).pow 2
  exact hsum.sqrt fun y' ↦
    ne_of_gt <| add_pos_of_pos_of_nonneg zero_lt_one <|
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private lemma measurePreserving_affine_euclideanHausdorff
    (h : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving h
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨h.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply h.continuous.measurable hs, finrank_euclideanSpace_fin]
  have hpre : h ⁻¹' s = h.symm '' s := by
    ext p
    exact ⟨fun hp ↦ ⟨h p, hp, h.symm_apply_apply p⟩,
      fun ⟨x, hx, hxp⟩ ↦ by rw [← hxp, mem_preimage, h.apply_symm_apply]; exact hx⟩
  rw [hpre]
  exact h.symm.isometry.euclideanHausdorffMeasure_image s

private lemma euclideanSplitEquiv_symm_toLp_one_zero (hd : 0 < d) :
    (euclideanSplitEquiv hd).symm (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (d - 1))))) =
      EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ) := by
  ext i
  rw [euclideanSplitEquiv_symm_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, euclideanSplitJoin_apply, PiLp.zero_apply,
    PiLp.single_apply]
  by_cases hi : i.val < d - 1
  · have hne : i ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [hi, hne]
  · have heq : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
      ext; have := i.isLt; simp; omega
    subst heq; simp

private lemma euclideanSplitEquiv_symm_normalGraphEmbedding (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (y' : EuclideanSpace ℝ (Fin (d - 1))) :
    (euclideanSplitEquiv hd).symm (normalGraphEmbedding ψ y') =
      shearFwd ψ (euclideanSplitJoin y' 0) := by
  rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (shearFwd ψ (euclideanSplitJoin y' 0)),
    tangentialCoord_shearFwd, verticalCoord_shearFwd hd, tangentialCoord_euclideanSplitJoin,
    verticalCoord_euclideanSplitJoin hd, zero_add, euclideanSplitEquiv_symm_apply,
    normalGraphEmbedding_fst, normalGraphEmbedding_snd]

private lemma continuous_euclideanSplitJoin_zero (hd : 0 < d) :
    Continuous (fun y' : EuclideanSpace ℝ (Fin (d - 1)) ↦ euclideanSplitJoin y' 0) := by
  have heq : (fun y' : EuclideanSpace ℝ (Fin (d - 1)) ↦ euclideanSplitJoin y' 0) =
      fun y' ↦ (euclideanSplitEquiv hd).symm (WithLp.toLp 2 ((0 : ℝ), y')) :=
    funext fun y' ↦ by simp [euclideanSplitEquiv_symm_apply]
  rw [heq]
  exact (euclideanSplitEquiv hd).symm.continuous.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous.comp
      (continuous_const.prodMk continuous_id))

private lemma fderiv_surfaceFactor_mul_test_dir (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (2 : ℕ) ψ)
    {W : Opens (EuclideanSpace ℝ (Fin d))} (φ : 𝓓(W, ℝ))
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
    let J : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦
      Real.sqrt (1 + ‖fderiv ℝ ψ y'‖ ^ 2)
    let χ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun q ↦
      J q.snd * (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm q)
    let v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := WithLp.toLp 2 (1, 0)
    fderiv ℝ χ p v =
      J p.snd * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p)
        (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)) := by
  intro e J χ v
  have hJ_cd : ContDiff ℝ (1 : ℕ) J := contDiff_surfaceFactor (m := 1) hψ
  let sndCLM : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin (d - 1)) :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap
  have h1 : HasFDerivAt (fun q ↦ J q.snd) ((fderiv ℝ J p.snd).comp sndCLM) p :=
    (hJ_cd.differentiable one_ne_zero p.snd).hasFDerivAt.comp p sndCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun q ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm q))
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p)).comp
        (euclideanSplitEquiv hd).symm.toContinuousLinearMap) p := by
    have he_symm : (e.symm : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → _) =
        (euclideanSplitEquiv hd).symm := rfl
    rw [he_symm]
    exact (φ.contDiff.differentiable (by simp) (e.symm p)).hasFDerivAt.comp p
      (euclideanSplitEquiv hd).symm.toContinuousLinearMap.hasFDerivAt
  have hmul := h1.mul h2
  have hv_snd : sndCLM v = 0 := by simp [sndCLM, v]
  change fderiv ℝ ((fun q ↦ J q.snd) *
      fun q ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm q)) p v = _
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hv_snd, map_zero, smul_eq_mul,
    mul_zero, add_zero]
  change J p.snd * fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p)
    ((euclideanSplitEquiv hd).symm v) = _
  rw [euclideanSplitEquiv_symm_toLp_one_zero hd]

private lemma neumann_top_pull_exists (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {M : ℝ} (hM0 : 0 ≤ M)
    (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (hM1 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 C.profile y'‖ ≤ M) :
    ∃ (E_Ω : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
      (T_top : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2),
      ((W1p.restrictL (le_top : Ω ≤ ⊤)).comp E_Ω = ContinuousLinearMap.id ℝ _) ∧
      ∀ u : W1p volume Ω 2,
        (W1p.value (T_top u) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume]
            fun z ↦ W1p.value (E_Ω u) (chartAffineIsometry C (shearFwd C.profile z)) := by
  let g := chartAffineIsometry C
  let hψ := hcd.continuous
  let hcd1 : ContDiff ℝ (1 : ℕ) C.profile := hcd.of_le (by exact_mod_cast (show 1 ≤ 2 by omega))
  obtain ⟨E_Ω, hE_Ω⟩ := exists_extensionL_euclid hd hLip
  have htop_g : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) =
      g ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) := by ext y; simp
  have hcov_top := isChangeOfVariables_shearFwd hd le_rfl hM0 hcd1
    (fun i hi hin y' ↦ by obtain rfl : i = 1 := (by omega); exact hM1 y')
    (show MapsTo (shearFwd C.profile) ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) from fun _ _ ↦ trivial)
  let S_top : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 →L[ℝ]
      W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 :=
    W1p.compL (shearFwd C.profile) (by simp) hcov_top.differentiableOn hcov_top.injOn
      hcov_top.mapsTo (fun z hz ↦ hcov_top.norm_fderiv_le z hz) hcov_top.pos hcov_top.le_abs_det
  let G_top : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 →L[ℝ]
      W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 :=
    W1p.compAffineIsometryEquivL g htop_g
  refine ⟨E_Ω, S_top.comp (G_top.comp E_Ω), hE_Ω, fun u ↦ ?_⟩
  have h1 : (W1p.value (S_top (G_top (E_Ω u))) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume] fun z ↦ W1p.value (G_top (E_Ω u)) (shearFwd C.profile z) := by
    simpa [Opens.coe_top, Measure.restrict_univ] using
      W1p.value_compL_ae (shearFwd C.profile) (by simp) hcov_top.differentiableOn
        hcov_top.injOn hcov_top.mapsTo (fun z hz ↦ hcov_top.norm_fderiv_le z hz)
        hcov_top.pos hcov_top.le_abs_det (G_top (E_Ω u))
  have h2_raw : (W1p.value (G_top (E_Ω u)) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume] fun y ↦ W1p.value (E_Ω u) (g y) := by
    simpa [G_top, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_compAffineIsometryEquivL_ae g htop_g (E_Ω u)
  have h2 : (fun z ↦ W1p.value (G_top (E_Ω u)) (shearFwd C.profile z))
      =ᵐ[volume] fun z ↦ W1p.value (E_Ω u) (g (shearFwd C.profile z)) :=
    (measurePreserving_shearFwd hd hψ).quasiMeasurePreserving.ae h2_raw
  exact h1.trans h2

private lemma neumann_cutoff_pull_exists (hd : 0 < d) {r_flat : ℝ} (hr_flat0 : 0 < r_flat) :
    ∃ (η : EuclideanSpace ℝ (Fin d) → ℝ) (Mη : ℝ),
      ContDiff ℝ ∞ η ∧
      (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2), η z = 1) ∧
      tsupport η ⊆ (ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat : Set _) ∧
      0 ≤ Mη ∧ (∀ z, |η z| ≤ Mη) ∧
      ContDiff ℝ ∞ (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
        η ((euclideanSplitEquiv hd).symm p)) ∧
      (∀ p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))),
        ‖∇ (fun q ↦ η ((euclideanSplitEquiv hd).symm q)) p‖ ≤ Mη) := by
  let W_flat := ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat
  obtain ⟨η, Mη, hη, _, hη1, _, hηs, hMη, hηM, hηgM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (r_flat / 2)).exists_contDiff_cutoff_with_bounds
      W_flat.isOpen (closedBall_subset_ball (by linarith))
  let η' : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun p ↦
    η ((euclideanSplitEquiv hd).symm p)
  have hη' : ContDiff ℝ ∞ η' :=
    hη.comp (euclideanSplitEquiv hd).symm.toContinuousLinearMap.contDiff
  have hη'gM : ∀ p, ‖∇ η' p‖ ≤ Mη := fun p ↦ by
    have hfd : fderiv ℝ η' p =
        (fderiv ℝ η ((euclideanSplitEquiv hd).symm p)).comp
          (euclideanSplitEquiv hd).symm.toContinuousLinearMap :=
      ((hη.differentiable (by simp) ((euclideanSplitEquiv hd).symm p)).hasFDerivAt.comp p
        (euclideanSplitEquiv hd).symm.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [_root_.gradient, LinearIsometryEquiv.norm_map, hfd]
    have hnorm : ‖(fderiv ℝ η ((euclideanSplitEquiv hd).symm p)).comp
        (euclideanSplitEquiv hd).symm.toContinuousLinearMap‖ ≤
        ‖fderiv ℝ η ((euclideanSplitEquiv hd).symm p)‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hle : ‖(euclideanSplitEquiv hd).symm.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
          rw [one_mul]; exact ((euclideanSplitEquiv hd).symm.norm_map q).le
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (mul_one _)
    exact hnorm.trans <| by
      simpa [_root_.gradient, LinearIsometryEquiv.norm_map] using
        hηgM ((euclideanSplitEquiv hd).symm p)
  exact ⟨η, Mη, hη, fun z hz ↦ interior_subset (hη1 hz), hηs, hMη, hηM, hη', hη'gM⟩

private lemma neumann_locH_of_top (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (T_top : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) {Mη : ℝ} (hMη : 0 ≤ Mη) (hηM : ∀ z, |η z| ≤ Mη)
    (hη' : ContDiff ℝ ∞ (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
      η ((euclideanSplitEquiv hd).symm p)))
    (hη'gM : ∀ p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))),
      ‖∇ (fun q ↦ η ((euclideanSplitEquiv hd).symm q)) p‖ ≤ Mη) :
    ∃ locH : W1p volume Ω 2 →L[ℝ]
        W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2,
      ∀ u : W1p volume Ω 2,
        (W1p.value (locH u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
          =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
            fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
              W1p.value (T_top u) ((euclideanSplitEquiv hd).symm p) := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have htop_e : ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) : Set _) =
      e.symm ⁻¹' ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) := by ext p; simp
  let E_split : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 →L[ℝ]
      W1p volume (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) 2 :=
    W1p.compAffineIsometryEquivL e.symm htop_e
  let R_H : W1p volume (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 :=
    W1p.restrictL (le_top : normalHalfSpace 0 ≤ ⊤)
  let M_η : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 :=
    W1p.contDiffSMulL (fun p ↦ η ((euclideanSplitEquiv hd).symm p)) hη' hMη
      (fun p _ ↦ hηM _) (fun p _ ↦ hη'gM p)
  refine ⟨M_η.comp (R_H.comp (E_split.comp T_top)), fun u ↦ ?_⟩
  have h1 := W1p.value_contDiffSMul_ae hη' hMη (fun p _ ↦ hηM _) (fun p _ ↦ hη'gM p)
    (R_H (E_split (T_top u)))
  have h2 := W1p.value_restrictL_ae (le_top : normalHalfSpace 0 ≤ ⊤) (E_split (T_top u))
  have h3_raw : (W1p.value (E_split (T_top u)) :
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
      =ᵐ[volume] fun p ↦ W1p.value (T_top u) (e.symm p) := by
    simpa [E_split, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_compAffineIsometryEquivL_ae e.symm htop_e (T_top u)
  filter_upwards [h1, h2, ae_restrict_of_ae h3_raw] with p hp1 hp2 hp3
  simp only [ContinuousLinearMap.comp_apply, M_η, W1p.contDiffSMulL_apply]
  rw [hp1, smul_eq_mul, hp2, hp3]
  rfl

private lemma neumann_locH_compose_ae (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (C : BoundaryGraphChart d)
    (E_Ω T_top : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (hT_val : ∀ u : W1p volume Ω 2,
      (W1p.value (T_top u) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume] fun z ↦ W1p.value (E_Ω u) (chartAffineIsometry C (shearFwd C.profile z)))
    (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (locH : W1p volume Ω 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hlocH : ∀ u : W1p volume Ω 2,
      (W1p.value (locH u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
          fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
            W1p.value (T_top u) ((euclideanSplitEquiv hd).symm p))
    (u : W1p volume Ω 2) :
    (W1p.value (locH u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
        fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
          W1p.value (E_Ω u)
            (chartAffineIsometry C (shearFwd C.profile ((euclideanSplitEquiv hd).symm p))) := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have h4_raw := e.symm.measurePreserving.quasiMeasurePreserving.ae (hT_val u)
  have he_eq : ∀ q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))),
      (euclideanSplitEquiv hd).symm q = e.symm q := fun _ ↦ rfl
  filter_upwards [hlocH u, ae_restrict_of_ae h4_raw] with p hp1 hp4
  rw [hp1, he_eq]
  exact congrArg (η (e.symm p) * ·) hp4

private structure NeumannLocHData (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (C : BoundaryGraphChart d) (r_flat : ℝ) where
  E_Ω : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2
  η : EuclideanSpace ℝ (Fin d) → ℝ
  locH : W1p volume Ω 2 →L[ℝ]
    W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2
  hE_Ω : (W1p.restrictL (le_top : Ω ≤ ⊤)).comp E_Ω = ContinuousLinearMap.id ℝ _
  hη : ContDiff ℝ ∞ η
  hη1 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2), η z = 1
  hηs : tsupport η ⊆ (ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat : Set _)
  hlocH_val : ∀ u : W1p volume Ω 2,
    (W1p.value (locH u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
        fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
          W1p.value (E_Ω u)
            (chartAffineIsometry C (shearFwd C.profile ((euclideanSplitEquiv hd).symm p)))

private lemma neumann_locH_exists (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {r_flat M : ℝ} (hr_flat0 : 0 < r_flat) (hM0 : 0 ≤ M)
    (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (hM1 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 C.profile y'‖ ≤ M) :
    Nonempty (NeumannLocHData hd Ω C r_flat) :=
  (neumann_top_pull_exists hd hLip C hM0 hcd hM1).elim fun E_Ω h1 ↦
  h1.elim fun T_top ⟨hE_Ω, hT_val⟩ ↦
  (neumann_cutoff_pull_exists hd hr_flat0).elim fun η h2 ↦
  h2.elim fun _Mη ⟨hη, hη1, hηs, hMη, hηM, hη', hη'gM⟩ ↦
  (neumann_locH_of_top hd T_top η hMη hηM hη' hη'gM).elim fun locH hlocH ↦
  ⟨⟨E_Ω, η, locH, hE_Ω, hη, hη1, hηs,
    neumann_locH_compose_ae hd C E_Ω T_top hT_val η locH hlocH⟩⟩

private lemma frontierTrace_chart_smooth_eq (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓN_sub : ΓN ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcover : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {r₀ r_b r_sep M : ℝ}
    (hr₀ : 0 < r₀) (hrb0 : 0 < r_b) (hrb_r₀ : r_b ≤ r₀) (hrb_sep : r_b ≤ r_sep)
    (hM0 : 0 ≤ M) (hr_sep : ∀ x ∈ ball C.center r_sep, x ∉ ΓD)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), ℝ))
    (ψ_t : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let g := chartAffineIsometry C
    let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    ∫ x in ΓN, (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x)) ∂σ =
      ∫ y' : EuclideanSpace ℝ (Fin (d - 1)),
        (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ)
          (g (shearFwd C.profile (euclideanSplitJoin y' 0))) *
          (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0)) := by
  intro g σ
  let r_flat : ℝ := r_b / (2 * (1 + M))
  have hr_flat0 : 0 < r_flat := div_pos hrb0 (by positivity)
  let W_flat := ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hψ := hcd.continuous
  let hcd1 : ContDiff ℝ (1 : ℕ) C.profile := hcd.of_le (by exact_mod_cast (show 1 ≤ 2 by omega))
  let J : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦
    Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)
  let test_bdry : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))
  have hW_mid_sub_flat :
      (W_mid : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W_flat : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_ballOpens, coe_ballOpens]; exact Metric.ball_subset_ball (by linarith)
  let U_x := chartPreOpen hd C hψ W_mid
  let U' : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
    {y' | euclideanSplitJoin y' 0 ∈ (W_mid : Set _)}
  have hU'_open : IsOpen U' := W_mid.isOpen.preimage (continuous_euclideanSplitJoin_zero hd)
  have hcl_Ux : closure (U_x : Set _) ⊆ ball C.center r_b :=
    closure_chartPreOpen_subset_ball hd C hψ hrb0 hM0 h0 hlip hW_mid_sub_flat
  have hUx_inter : (U_x : Set _) ∩ ΓN = (U_x : Set _) ∩ frontier (Ω : Set _) := by
    ext x
    refine ⟨fun ⟨hxU, hxN⟩ ↦ ⟨hxU, hΓN_sub hxN⟩, fun ⟨hxU, hxfr⟩ ↦ ⟨hxU, ?_⟩⟩
    rw [← hcover] at hxfr
    rcases hxfr with hxD | hxN
    · exfalso
      exact hr_sep x ((Metric.ball_subset_ball hrb_sep) (hcl_Ux (subset_closure hxU))) hxD
    · exact hxN
  let h_aff : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    e.symm.trans g
  have haff_eq : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      h_aff (normalGraphEmbedding C.profile y') =
        g (shearFwd C.profile (euclideanSplitJoin y' 0)) := fun y' ↦ by
    change g (e.symm (normalGraphEmbedding C.profile y')) = _
    rw [show e.symm (normalGraphEmbedding C.profile y') =
        shearFwd C.profile (euclideanSplitJoin y' 0) from
      euclideanSplitEquiv_symm_normalGraphEmbedding hd C.profile y']
  have hUx_img : (U_x : Set _) ∩ frontier (Ω : Set _) =
      h_aff '' (normalGraphEmbedding C.profile '' U') := by
    ext x
    constructor
    · rintro ⟨hxU, hxfr⟩
      let z : EuclideanSpace ℝ (Fin d) := shearInv C.profile (g.symm x)
      have hzW : z ∈ (W_mid : Set _) := by
        simpa only [U_x, coe_chartPreOpen, coe_chartMidOpen, mem_preimage, z] using hxU
      have hz_cb : z ∈ closedBall 0 r_flat := ball_subset_closedBall (hW_mid_sub_flat hzW)
      have hgx : g (shearFwd C.profile z) = x := by simp [z, shearFwd_shearInv hd]
      have hv0 : verticalCoord z = 0 :=
        (chart_frontier_iff hd C hr₀ hrb0 hrb_r₀ hM0 h0 hlip hmatch hz_cb).mp (hgx.symm ▸ hxfr)
      have hz_eq : euclideanSplitJoin (tangentialCoord z) 0 = z := by
        rw [← hv0]; exact euclideanSplitJoin_tangentialCoord_verticalCoord z
      refine ⟨normalGraphEmbedding C.profile (tangentialCoord z),
        ⟨tangentialCoord z, by simpa [U', hz_eq] using hzW, rfl⟩, ?_⟩
      rw [haff_eq, hz_eq, hgx]
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      rw [haff_eq]
      refine ⟨?_, ?_⟩
      · rw [coe_chartPreOpen, mem_preimage, coe_chartMidOpen, mem_preimage, g.symm_apply_apply,
          shearInv_shearFwd hd]
        exact hy'
      · exact (chart_frontier_iff hd C hr₀ hrb0 hrb_r₀ hM0 h0 hlip hmatch
          (ball_subset_closedBall (hW_mid_sub_flat hy'))).mpr
          (verticalCoord_euclideanSplitJoin hd y' 0)
  have hσ_ΓN : σ.restrict ΓN =
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict ΓN := by
    dsimp only [σ]
    rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict_of_subset hΓN_sub]
  rw [hσ_ΓN]
  have hzero_out : ∀ x, x ∉ (U_x : Set _) →
      (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ) x * test_bdry x = 0 := fun x hx ↦ by
    have hnot : shearInv C.profile (g.symm x) ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      fun ht ↦ hx (by
        rw [coe_chartPreOpen, mem_preimage, coe_chartMidOpen, mem_preimage]
        exact φ.tsupport_subset ht)
    simp only [test_bdry, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hrestrict_Ux : (∫ x in ΓN, (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ) x * test_bdry x
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))) =
      ∫ x in (U_x : Set _) ∩ ΓN, (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ) x * test_bdry x
        ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [← Measure.restrict_restrict U_x.isOpen.measurableSet,
      ← integral_indicator U_x.isOpen.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (U_x : Set _)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact hzero_out x hx
  rw [hrestrict_Ux, hUx_inter, hUx_img]
  have hmp_aff := measurePreserving_affine_euclideanHausdorff h_aff
  have harea1 := hmp_aff.setIntegral_image_emb h_aff.toHomeomorph.measurableEmbedding
    (fun x ↦ (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ) x * test_bdry x)
    (normalGraphEmbedding C.profile '' U')
  rw [harea1, integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
    hU'_open.measurableSet (fun y' _ ↦ hcd1.differentiable one_ne_zero y')]
  rw [← integral_indicator hU'_open.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
  by_cases hy' : y' ∈ U'
  · rw [indicator_of_mem hy', smul_eq_mul, haff_eq]
    simp only [test_bdry, AffineIsometryEquiv.symm_apply_apply, shearInv_shearFwd hd]
    ring
  · rw [indicator_of_notMem hy']
    have hnot : euclideanSplitJoin y' 0 ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      fun ht ↦ hy' (φ.tsupport_subset ht)
    simp only [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

private lemma neumann_locH_smooth_ae (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : BoundaryGraphChart d) {r₀ r_b M : ℝ}
    (hr₀ : 0 < r₀) (hrb0 : 0 < r_b) (hrb_r₀ : r_b ≤ r₀) (hM0 : 0 ≤ M)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E_Ω : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (hE_Ω : (W1p.restrictL (le_top : Ω ≤ ⊤)).comp E_Ω = ContinuousLinearMap.id ℝ _)
    (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hηs : tsupport η ⊆ (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M))) : Set _))
    (locH : W1p volume Ω 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hlocH_val : ∀ u : W1p volume Ω 2,
      (W1p.value (locH u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
          fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
            W1p.value (E_Ω u)
              (chartAffineIsometry C (shearFwd C.profile ((euclideanSplitEquiv hd).symm p))))
    (ψ_t : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let u_t : W1p volume Ω 2 :=
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ_t)
    (W1p.value (locH u_t) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
        fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
          (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ)
            (chartAffineIsometry C (shearFwd C.profile ((euclideanSplitEquiv hd).symm p))) := by
  intro u_t
  let g := chartAffineIsometry C
  let r_flat : ℝ := r_b / (2 * (1 + M))
  let W_flat := ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat
  let H := modelDomain d true
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hψ := hcd.continuous
  have hpre_H_flat : ((H ⊓ W_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd C hψ W_flat : Opens _) : Set _) :=
    chart_domain_preimage_eq hd C hψ hr₀ hrb0 hrb_r₀ hM0 h0 hlip hmatch Subset.rfl
  let Φ_tot : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ g (shearFwd C.profile (e.symm p))
  have hmp_tot : MeasurePreserving Φ_tot volume volume :=
    g.measurePreserving.comp ((measurePreserving_shearFwd hd hψ).comp e.symm.measurePreserving)
  have hEu_ae : (W1p.value (E_Ω u_t) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hres : W1p.restrictL (le_top : Ω ≤ ⊤) (E_Ω u_t) = u_t := by
      simpa using congrArg (· u_t) hE_Ω
    have hval_eq : W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) (E_Ω u_t)) = W1p.value u_t :=
      congrArg W1p.value hres
    exact (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (E_Ω u_t)).symm.trans <|
      (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) hval_eq)).trans
        (W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) (le_top : Ω ≤ ⊤) ψ_t)
  have hpre_Ω := hmp_tot.quasiMeasurePreserving.ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp
    hEu_ae)
  have he_eq : ∀ q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))),
      (euclideanSplitEquiv hd).symm q = e.symm q := fun _ ↦ rfl
  filter_upwards [hlocH_val u_t, ae_restrict_of_ae hpre_Ω,
    ae_restrict_mem
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0).isOpen.measurableSet]
    with p hp1 hp2 hpH
  rw [hp1, he_eq]
  change η (e.symm p) * W1p.value (E_Ω u_t) (Φ_tot p) =
    η (e.symm p) * (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ) (Φ_tot p)
  by_cases hW : e.symm p ∈ (W_flat : Set _)
  · have hzH : e.symm p ∈ (H : Set _) := by
      have hp0 : 0 < p.fst := (mem_normalHalfSpace 0 p).mp hpH
      have hv : verticalCoord (e.symm p) = p.fst := by
        rw [show e.symm p = euclideanSplitJoin p.snd p.fst from euclideanSplitEquiv_symm_apply hd p]
        exact verticalCoord_euclideanSplitJoin hd p.snd p.fst
      simpa [H, modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
        mem_euclideanUpperHalfSpace, hv] using hp0
    have hmem_pre : e.symm p ∈ shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd C hψ W_flat : Opens _) : Set _) := by
      rw [← hpre_H_flat]; exact ⟨hzH, hW⟩
    have hΦΩ : Φ_tot p ∈ (Ω : Set _) := by
      simpa [Φ_tot, g, coe_chartDomainMid] using hmem_pre.1
    rw [hp2 hΦΩ]
  · have hnot : e.symm p ∉ tsupport η := fun ht ↦ hW (hηs ht)
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul]

private lemma frontierTrace_chart_halfSpace_smooth (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓN_sub : ΓN ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcover : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {r₀ r_b r_sep M : ℝ}
    (hr₀ : 0 < r₀) (hrb0 : 0 < r_b) (hrb_r₀ : r_b ≤ r₀) (hrb_sep : r_b ≤ r_sep)
    (hM0 : 0 ≤ M) (hr_sep : ∀ x ∈ ball C.center r_sep, x ∉ ΓD)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E_Ω : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (hE_Ω : (W1p.restrictL (le_top : Ω ≤ ⊤)).comp E_Ω = ContinuousLinearMap.id ℝ _)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη1 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), η z = 1)
    (hηs : tsupport η ⊆ (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M))) : Set _))
    (locH : W1p volume Ω 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hlocH_val : ∀ u : W1p volume Ω 2,
      (W1p.value (locH u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
          fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
            W1p.value (E_Ω u)
              (chartAffineIsometry C (shearFwd C.profile ((euclideanSplitEquiv hd).symm p))))
    (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), ℝ))
    (ψ_t : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let g := chartAffineIsometry C
    let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    let u_t : W1p volume Ω 2 :=
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ_t)
    ∫ x in ΓN, frontierTraceEuclidL hd hLip u_t x *
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x)) ∂σ =
      ∫ y' : EuclideanSpace ℝ (Fin (d - 1)),
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (locH u_t) y' *
          (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0)) := by
  intro g σ u_t
  let r_flat : ℝ := r_b / (2 * (1 + M))
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)
  let hψ := hcd.continuous
  let test_bdry : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))
  let test_half : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦
    Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0)
  have hloc_ut := neumann_locH_smooth_ae hd C hr₀ hrb0 hrb_r₀ hM0 h0 hcd hlip hmatch
    E_Ω hE_Ω η hηs locH hlocH_val ψ_t
  have hcont_ut : ContinuousOn
      (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
        η ((euclideanSplitEquiv hd).symm p) *
          (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ)
            (g (shearFwd C.profile ((euclideanSplitEquiv hd).symm p))))
      {p | (0 : ℝ) ≤ p.fst} :=
    ((hη.continuous.comp (euclideanSplitEquiv hd).symm.continuous).mul
      (ψ_t.continuous.comp (g.continuous.comp
        (((shearFwdHomeomorph hd hψ).continuous.congr
          (fun z ↦ shearFwdHomeomorph_apply hd hψ z)).comp
          (euclideanSplitEquiv hd).symm.continuous)))).continuousOn
  have htr_half := W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top 0
    hcont_ut hloc_ut
  have hRHS_val : (∫ y' : EuclideanSpace ℝ (Fin (d - 1)),
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (locH u_t) y' * test_half y') =
      ∫ y' : EuclideanSpace ℝ (Fin (d - 1)),
        (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ)
          (g (shearFwd C.profile (euclideanSplitJoin y' 0))) * test_half y' := by
    refine integral_congr_ae ?_
    filter_upwards [htr_half] with y' hy'
    rw [hy']
    have he0 : (euclideanSplitEquiv hd).symm (WithLp.toLp 2 ((0 : ℝ), y')) =
        euclideanSplitJoin y' 0 :=
      euclideanSplitEquiv_symm_apply hd (WithLp.toLp 2 ((0 : ℝ), y'))
    rw [he0]
    by_cases hφ0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0) = 0
    · simp [test_half, hφ0]
    · have hzW : euclideanSplitJoin y' 0 ∈ (W_mid : Set _) :=
        φ.tsupport_subset (subset_tsupport _ hφ0)
      have hηeq : η (euclideanSplitJoin y' 0) = 1 := hη1 _ (ball_subset_closedBall hzW)
      rw [hηeq, one_mul]
  have htr_euclid : (frontierTraceEuclidL hd hLip u_t : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[σ] (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ) :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hd hLip ψ_t.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) (le_top : Ω ≤ ⊤) ψ_t)
  have hLHS_val : (∫ x in ΓN, frontierTraceEuclidL hd hLip u_t x * test_bdry x ∂σ) =
      ∫ x in ΓN, (ψ_t : EuclideanSpace ℝ (Fin d) → ℝ) x * test_bdry x ∂σ :=
    integral_congr_ae (ae_restrict_of_ae htr_euclid |>.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hLHS_val, hRHS_val]
  exact frontierTrace_chart_smooth_eq hd hΓN_sub hcover C hr₀ hrb0 hrb_r₀ hrb_sep hM0 hr_sep
    h0 hcd hlip hmatch φ ψ_t

private lemma l2_mul_integral_eq_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) {g : α → ℝ} (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) = ⟪f, hg.toLp g⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private lemma frontierTrace_chart_eq_halfSpaceTrace (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓN_sub : ΓN ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcover : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {r₀ r_b r_sep M : ℝ}
    (hr₀ : 0 < r₀) (hrb0 : 0 < r_b) (hrb_r₀ : r_b ≤ r₀) (hrb_sep : r_b ≤ r_sep)
    (hM0 : 0 ≤ M) (hr_sep : ∀ x ∈ ball C.center r_sep, x ∉ ΓD)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E_Ω : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (hE_Ω : (W1p.restrictL (le_top : Ω ≤ ⊤)).comp E_Ω = ContinuousLinearMap.id ℝ _)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη1 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), η z = 1)
    (hηs : tsupport η ⊆ (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M))) : Set _))
    (locH : W1p volume Ω 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hlocH_val : ∀ u : W1p volume Ω 2,
      (W1p.value (locH u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
          fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
            W1p.value (E_Ω u)
              (chartAffineIsometry C (shearFwd C.profile ((euclideanSplitEquiv hd).symm p))))
    (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), ℝ))
    (u : W1p volume Ω 2) :
    let g := chartAffineIsometry C
    let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    ∫ x in ΓN, frontierTraceEuclidL hd hLip u x *
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x)) ∂σ =
      ∫ y' : EuclideanSpace ℝ (Fin (d - 1)),
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (locH u) y' *
          (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0)) := by
  intro g σ
  let r_flat : ℝ := r_b / (2 * (1 + M))
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)
  let hψ := hcd.continuous
  let J : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦
    Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)
  have hJ_cd : ContDiff ℝ (1 : ℕ) J := contDiff_surfaceFactor (m := 1) hcd
  let test_bdry : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (shearInv C.profile (g.symm x))
  let test_half : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦
    J y' * (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0)
  have htb_cont : Continuous test_bdry :=
    φ.continuous.comp (((shearFwdHomeomorph hd hψ).symm.continuous.congr
      fun y ↦ shearFwdHomeomorph_symm_apply hd hψ y).comp g.symm.continuous)
  have htb_cpt : HasCompactSupport test_bdry := by
    let hH_homeo : Homeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
      g.symm.toHomeomorph.trans (shearFwdHomeomorph hd hψ).symm
    have heq : test_bdry = (φ : EuclideanSpace ℝ (Fin d) → ℝ) ∘ hH_homeo :=
      funext fun x ↦ by simp [test_bdry, hH_homeo, shearFwdHomeomorph_symm_apply]
    rw [heq]
    exact φ.hasCompactSupport.comp_homeomorph hH_homeo
  have hσ_fin : IsFiniteMeasure (σ.restrict ΓN) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hΓN_sub).trans_lt
          (euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hLip)⟩
  have htb_mem : MemLp test_bdry 2 (σ.restrict ΓN) :=
    htb_cont.memLp_of_hasCompactSupport (p := 2) (μ := σ.restrict ΓN) htb_cpt
  have hth_cont : Continuous test_half :=
    hJ_cd.continuous.mul (φ.continuous.comp (continuous_euclideanSplitJoin_zero hd))
  have hth_cpt : HasCompactSupport test_half := by
    have hcomp_emb : HasCompactSupport (fun y' : EuclideanSpace ℝ (Fin (d - 1)) ↦
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (r_flat / 2)) fun y' hy' ↦ ?_
      have hmem : euclideanSplitJoin y' 0 ∈ (W_mid : Set _) :=
        φ.tsupport_subset (subset_tsupport _ hy')
      rw [coe_ballOpens, mem_ball_zero_iff] at hmem
      rw [mem_closedBall_zero_iff]
      exact (by simpa using norm_tangentialCoord_le (euclideanSplitJoin y' 0) :
        ‖y'‖ ≤ ‖euclideanSplitJoin y' 0‖).trans hmem.le
    exact hcomp_emb.mul_left
  have hth_mem : MemLp test_half 2 (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) :=
    hth_cont.memLp_of_hasCompactSupport (p := 2)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))) hth_cpt
  let L1 : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (σ.restrict ΓN) := partialBoundaryTraceL hd hLip ΓN
  let L2 : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) :=
    (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).comp locH
  have hLHS_inner : ∀ w : W1p volume Ω 2,
      (∫ x in ΓN, frontierTraceEuclidL hd hLip w x * test_bdry x ∂σ) =
        ⟪L1 w, htb_mem.toLp test_bdry⟫_ℝ := fun w ↦
    (integral_congr_ae ((partialBoundaryTraceL_ae_eq hd hLip ΓN w).mono fun x hx ↦ by
        rw [← hx])).trans
      (l2_mul_integral_eq_inner (L1 w) htb_mem)
  have hRHS_inner : ∀ w : W1p volume Ω 2,
      (∫ y' : EuclideanSpace ℝ (Fin (d - 1)),
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (locH w) y' * test_half y') =
        ⟪L2 w, hth_mem.toLp test_half⟫_ℝ :=
    fun w ↦ l2_mul_integral_eq_inner (L2 w) hth_mem
  have hcont1 : Continuous fun v : W1p volume Ω 2 ↦ ⟪L1 v, htb_mem.toLp test_bdry⟫_ℝ :=
    ((innerSL ℝ (htb_mem.toLp test_bdry)).comp L1).continuous.congr fun v ↦
      real_inner_comm (L1 v) (htb_mem.toLp test_bdry)
  have hcont2 : Continuous fun v : W1p volume Ω 2 ↦ ⟪L2 v, hth_mem.toLp test_half⟫_ℝ :=
    ((innerSL ℝ (hth_mem.toLp test_half)).comp L2).continuous.congr fun v ↦
      real_inner_comm (L2 v) (hth_mem.toLp test_half)
  have hdense : ⟪L1 u, htb_mem.toLp test_bdry⟫_ℝ = ⟪L2 u, hth_mem.toLp test_half⟫_ℝ := by
    refine (denseRange_restrictL_ofTestFunctionₗ_euclid hd hLip).induction_on u
      (isClosed_eq hcont1 hcont2) fun ψ_t ↦ ?_
    let u_t : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ_t)
    exact (hLHS_inner u_t).symm.trans <|
      (frontierTrace_chart_halfSpace_smooth hd hLip hΓN_sub hcover C hr₀ hrb0 hrb_r₀ hrb_sep
        hM0 hr_sep h0 hcd hlip hmatch E_Ω hE_Ω η hη hη1 hηs locH hlocH_val φ ψ_t).trans
        (hRHS_inner u_t)
  exact (hLHS_inner u).trans (hdense.trans (hRHS_inner u).symm)

private lemma neumann_ext_value_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (E_Ω : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (hE_Ω : (W1p.restrictL (le_top : Ω ≤ ⊤)).comp E_Ω = ContinuousLinearMap.id ℝ _)
    (w : W1p volume Ω 2) :
    (W1p.value (E_Ω w) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] W1p.value w := by
  have hres : W1p.restrictL (le_top : Ω ≤ ⊤) (E_Ω w) = w := by
    simpa using congrArg (· w) hE_Ω
  have hval_eq : W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) (E_Ω w)) = W1p.value w :=
    congrArg W1p.value hres
  exact (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (E_Ω w)).symm.trans
    (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) hval_eq))

private lemma neumann_locH_restrict_eq_comp (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : BoundaryGraphChart d) {r_flat : ℝ} (hr_flat0 : 0 < r_flat)
    (hψ : Continuous C.profile)
    (hpre_H_flat : ((modelDomain d true ⊓
        ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd C hψ
          (ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat) : Opens _) : Set _))
    (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη1 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2), η z = 1)
    (w : W1p volume Ω 2)
    (E_Ω_w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (hEw_ae : (W1p.value E_Ω_w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] W1p.value w)
    (locH_w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hlocH_w : (W1p.value locH_w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
        fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
          W1p.value E_Ω_w
            (chartAffineIsometry C (shearFwd C.profile ((euclideanSplitEquiv hd).symm p))))
    (w_flat : W1p volume (modelDomain d true ⊓
      ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)) 2)
    (hw_flat : (W1p.value w_flat : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict
        ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2) : Opens _) : Set _)]
        fun z ↦ W1p.value w (chartAffineIsometry C (shearFwd C.profile z)))
    (U_half : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
    (hU_half_le : U_half ≤ normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
    (hU_half_pre : (U_half : Set _) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2) : Opens _) : Set _)) :
    W1p.restrictL hU_half_le locH_w =
      W1p.compAffineIsometryEquivL
        (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm hU_half_pre w_flat := by
  let W_flat := ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)
  let H := modelDomain d true
  let g := chartAffineIsometry C
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have hW_mid_sub_flat :
      (W_mid : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W_flat : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_ballOpens, coe_ballOpens]; exact Metric.ball_subset_ball (by linarith)
  let Φ_tot : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ g (shearFwd C.profile (e.symm p))
  have hmp_tot : MeasurePreserving Φ_tot volume volume :=
    g.measurePreserving.comp ((measurePreserving_shearFwd hd hψ).comp e.symm.measurePreserving)
  have hmp_eU : MeasurePreserving e.symm (volume.restrict (U_half : Set _))
      (volume.restrict ((H ⊓ W_mid : Opens _) : Set _)) := by
    have h1 := e.symm.measurePreserving.restrict_preimage (H ⊓ W_mid).isOpen.measurableSet
    rwa [← hU_half_pre] at h1
  refine W1p.ext_value (Lp.ext ?_)
  have hpre_Ω := hmp_tot.quasiMeasurePreserving.ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp
    hEw_ae)
  have h4_ae := hmp_eU.quasiMeasurePreserving.ae hw_flat
  filter_upwards [W1p.value_restrictL_ae hU_half_le locH_w,
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU_half_le) hlocH_w,
    W1p.value_compAffineIsometryEquivL_ae e.symm hU_half_pre w_flat,
    h4_ae, ae_restrict_of_ae hpre_Ω,
    ae_restrict_mem U_half.isOpen.measurableSet] with p h1 h2 h3 h4 h5 hpU
  rw [hU_half_pre] at hpU
  have hpW : e.symm p ∈ (W_mid : Set _) := hpU.2
  have hηeq : η (e.symm p) = 1 := hη1 _ (ball_subset_closedBall hpW)
  have hΦΩ : Φ_tot p ∈ (Ω : Set _) := by
    have hmem_pre : e.symm p ∈ shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd C hψ W_flat : Opens _) : Set _) := by
      rw [← hpre_H_flat]; exact ⟨hpU.1, hW_mid_sub_flat hpW⟩
    simpa [Φ_tot, g, coe_chartDomainMid] using hmem_pre.1
  have h2' : W1p.value locH_w p = η (e.symm p) * W1p.value E_Ω_w (Φ_tot p) := h2
  have h4' : W1p.value w_flat (e.symm p) = W1p.value w (Φ_tot p) := h4
  calc W1p.value (W1p.restrictL hU_half_le locH_w) p
      = W1p.value locH_w p := h1
    _ = η (e.symm p) * W1p.value E_Ω_w (Φ_tot p) := h2'
    _ = 1 * W1p.value E_Ω_w (Φ_tot p) := congrArg (· * W1p.value E_Ω_w (Φ_tot p)) hηeq
    _ = W1p.value E_Ω_w (Φ_tot p) := one_mul _
    _ = W1p.value w (Φ_tot p) := h5 hΦΩ
    _ = W1p.value w_flat (e.symm p) := h4'.symm
    _ = W1p.value (W1p.compAffineIsometryEquivL e.symm hU_half_pre w_flat) p := h3.symm

private lemma neumann_locH_val_grad_of_eq (hd : 0 < d) {r_mid : ℝ}
    (locH_w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (w_flat : W1p volume (modelDomain d true ⊓
      ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid) 2)
    (U_half : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
    (hU_half_le : U_half ≤ normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
    (hU_half_pre : (U_half : Set _) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        ((modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid : Opens _) : Set _))
    (hloc_eq : W1p.restrictL hU_half_le locH_w =
      W1p.compAffineIsometryEquivL
        (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm hU_half_pre w_flat) :
    ((W1p.value locH_w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
      =ᵐ[volume.restrict (U_half : Set _)]
        fun p ↦ W1p.value w_flat ((euclideanSplitEquiv hd).symm p)) ∧
    ((fun p ↦ ⟪WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (d - 1)))),
        W1p.gradient locH_w p⟫_ℝ)
      =ᵐ[volume.restrict (U_half : Set _)]
        fun p ↦ w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ w_flat
          ((euclideanSplitEquiv hd).symm p)) := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := WithLp.toLp 2 (1, 0)
  have hmp_eU : MeasurePreserving e.symm (volume.restrict (U_half : Set _))
      (volume.restrict ((modelDomain d true ⊓
        ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid : Opens _) : Set _)) := by
    have h1 := e.symm.measurePreserving.restrict_preimage
      (modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid).isOpen.measurableSet
    rwa [← hU_half_pre] at h1
  refine ⟨?_, ?_⟩
  · have hv_eq := congrArg W1p.value hloc_eq
    exact (W1p.value_restrictL_ae hU_half_le locH_w).symm.trans <|
      (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) hv_eq)).trans
        (W1p.value_compAffineIsometryEquivL_ae e.symm hU_half_pre w_flat)
  · have hg_eq := congrArg W1p.gradient hloc_eq
    have hgr : (W1p.gradient locH_w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → _)
        =ᵐ[volume.restrict (U_half : Set _)]
          fun p ↦ e.symm.linearIsometryEquiv.symm (W1p.gradient w_flat (e.symm p)) :=
      (W1p.gradient_restrictL_ae hU_half_le locH_w).symm.trans <|
        (EventuallyEq.of_eq (congrArg (fun f : Lp _ 2 _ ↦ (f : _ → _)) hg_eq)).trans
          (W1p.gradient_compAffineIsometryEquivL_ae e.symm hU_half_pre w_flat)
    filter_upwards [hgr, hmp_eU.quasiMeasurePreserving.ae
      (w1pPartialDerivL_apply_ae ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ w_flat)] with p hp1 hp2
    have he_eq : (euclideanSplitEquiv hd).symm p = e.symm p := rfl
    rw [hp1, he_eq, hp2]
    have hsymm : e.symm.linearIsometryEquiv.symm = (euclideanSplitEquiv hd) := rfl
    rw [hsymm, real_inner_comm]
    have hinner := (euclideanSplitEquiv hd).symm.inner_map_map
      (euclideanSplitEquiv hd (W1p.gradient w_flat (e.symm p))) v
    rw [LinearIsometryEquiv.symm_apply_apply, euclideanSplitEquiv_symm_toLp_one_zero hd] at hinner
    exact hinner.symm

private lemma neumann_halfSpace_ibp_restrict (hd : 0 < d)
    (C : BoundaryGraphChart d) {r_mid : ℝ}
    (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (locH_w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid, ℝ))
    (U_half : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
    (hU_half_le : U_half ≤ normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
    (hU_half_pre : (U_half : Set _) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        ((modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid : Opens _) : Set _)) :
    let J : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦
      Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)
    let χ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun p ↦
      J p.snd * (φ : EuclideanSpace ℝ (Fin d) → ℝ)
        ((euclideanSplitEquiv hd).toAffineIsometryEquiv.symm p)
    let v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := WithLp.toLp 2 (1, 0)
    (∫ y' : EuclideanSpace ℝ (Fin (d - 1)),
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 locH_w y' *
          (J y' * (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0))) =
      ∫ p in (U_half : Set _),
        -(fderiv ℝ χ p v * W1p.value locH_w p + χ p * ⟪v, W1p.gradient locH_w p⟫_ℝ) := by
  intro J χ v
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid
  let H := modelDomain d true
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have hJ_cd : ContDiff ℝ (1 : ℕ) J := contDiff_surfaceFactor (m := 1) hcd
  have hχ_cd : ContDiff ℝ (1 : ℕ) χ := by
    let sndCLM : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin (d - 1)) :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
          (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap
    have h1 : ContDiff ℝ (1 : ℕ) (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
        J p.snd) :=
      hJ_cd.comp sndCLM.contDiff
    have h2 : ContDiff ℝ (1 : ℕ) (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p)) :=
      (φ.contDiff.of_le (by simp)).comp
        (euclideanSplitEquiv hd).symm.toContinuousLinearMap.contDiff
    exact h1.mul h2
  have hχ_cpt : HasCompactSupport χ :=
    (φ.hasCompactSupport.comp_homeomorph (euclideanSplitEquiv hd).symm.toHomeomorph).mul_left
  have hibp := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient ENNReal.ofNat_ne_top 0
    locH_w hχ_cd hχ_cpt v
  have hv_fst : v.fst = 1 := rfl
  rw [hv_fst, one_mul] at hibp
  have htr_neg : (∫ y' : EuclideanSpace ℝ (Fin (d - 1)),
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 locH_w y' *
          (J y' * (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0))) =
      -(∫ p in (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
        (fderiv ℝ χ p v * W1p.value locH_w p + χ p * ⟪v, W1p.gradient locH_w p⟫_ℝ)) := by
    have hχ0 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
        χ (WithLp.toLp 2 ((0 : ℝ), y')) =
          J y' * (φ : EuclideanSpace ℝ (Fin d) → ℝ) (euclideanSplitJoin y' 0) := fun y' ↦
      congrArg (fun z ↦ J y' * (φ : _ → ℝ) z)
        (euclideanSplitEquiv_symm_apply hd (WithLp.toLp 2 ((0 : ℝ), y')))
    simp_rw [← hχ0]
    linarith [hibp]
  rw [htr_neg, ← integral_neg]
  have hzero_Uhalf : ∀ p, p ∉ (U_half : Set _) →
      p ∈ (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _) →
      -(fderiv ℝ χ p v * W1p.value locH_w p + χ p * ⟪v, W1p.gradient locH_w p⟫_ℝ) = 0 := by
    intro p hpnot hpH
    have hp_notW : e.symm p ∉ (W_mid : Set _) := fun hpW ↦ by
      refine hpnot ?_
      rw [hU_half_pre]
      refine ⟨?_, hpW⟩
      change e.symm p ∈ (H : Set _)
      have hv : verticalCoord (e.symm p) = p.fst := by
        rw [show e.symm p = euclideanSplitJoin p.snd p.fst from euclideanSplitEquiv_symm_apply hd p]
        exact verticalCoord_euclideanSplitJoin hd p.snd p.fst
      simpa only [H, modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
        mem_euclideanUpperHalfSpace, hv] using (mem_normalHalfSpace 0 p).mp hpH
    have hnot_ts : e.symm p ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      fun ht ↦ hp_notW (φ.tsupport_subset ht)
    have hφ0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p) = 0 :=
      image_eq_zero_of_notMem_tsupport hnot_ts
    have hdφ0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p) = 0 :=
      fderiv_of_notMem_tsupport ℝ hnot_ts
    have hfdχ : fderiv ℝ χ p v = J p.snd *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p)
          (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)) :=
      fderiv_surfaceFactor_mul_test_dir hd hcd φ p
    dsimp only [χ]
    rw [hfdχ, hdφ0, show (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm p = e.symm p from rfl,
      hφ0]
    simp
  have hsplit : (U_half : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (U_half : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) ∩
        (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _) :=
    (Set.inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hU_half_le)).symm
  rw [hsplit, ← Measure.restrict_restrict U_half.isOpen.measurableSet,
    ← integral_indicator U_half.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem
    (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0).isOpen.measurableSet] with p hpH
  by_cases hpU : p ∈ (U_half : Set _)
  · rw [indicator_of_mem hpU]
  · rw [indicator_of_notMem hpU, hzero_Uhalf p hpU hpH]

private lemma neumann_ibp_pullback_to_flat (hd : 0 < d)
    (C : BoundaryGraphChart d) {r_mid : ℝ}
    (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (locH_w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (w_flat : W1p volume (modelDomain d true ⊓
      ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid) 2)
    (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid, ℝ))
    (U_half : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
    (hU_half_pre : (U_half : Set _) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        ((modelDomain d true ⊓ ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid : Opens _) : Set _))
    (hval_U : (W1p.value locH_w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
      =ᵐ[volume.restrict (U_half : Set _)]
        fun p ↦ W1p.value w_flat ((euclideanSplitEquiv hd).symm p))
    (hgrad_U : (fun p ↦ ⟪WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (d - 1)))),
        W1p.gradient locH_w p⟫_ℝ)
      =ᵐ[volume.restrict (U_half : Set _)]
        fun p ↦ w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ w_flat
          ((euclideanSplitEquiv hd).symm p)) :
    let J : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y' ↦
      Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)
    let χ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ := fun p ↦
      J p.snd * (φ : EuclideanSpace ℝ (Fin d) → ℝ)
        ((euclideanSplitEquiv hd).toAffineIsometryEquiv.symm p)
    let v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := WithLp.toLp 2 (1, 0)
    (∫ p in (U_half : Set _),
        -(fderiv ℝ χ p v * W1p.value locH_w p + χ p * ⟪v, W1p.gradient locH_w p⟫_ℝ)) =
      ∫ z in ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid : Opens _) : Set _),
        (-(J (tangentialCoord z) *
            w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ w_flat z) *
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) z +
        (-(J (tangentialCoord z) * W1p.value w_flat z)) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) z
            (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ))) := by
  intro J χ v
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let H := modelDomain d true
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_mid
  have hcov_e : (∫ p in (U_half : Set _),
        -(fderiv ℝ χ p v * W1p.value locH_w p + χ p * ⟪v, W1p.gradient locH_w p⟫_ℝ)) =
      ∫ p in (U_half : Set _),
        (-(J (tangentialCoord (e.symm p)) *
            w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ w_flat (e.symm p)) *
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p) +
        (-(J (tangentialCoord (e.symm p)) * W1p.value w_flat (e.symm p))) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p)
            (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ))) := by
    refine integral_congr_ae ?_
    filter_upwards [hval_U, hgrad_U] with p hpv hpg
    have hfdχ : fderiv ℝ χ p v = J p.snd *
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p)
          (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)) :=
      fderiv_surfaceFactor_mul_test_dir hd hcd φ p
    have ht : tangentialCoord (e.symm p) = p.snd := by
      rw [show e.symm p = euclideanSplitJoin p.snd p.fst from euclideanSplitEquiv_symm_apply hd p]
      exact tangentialCoord_euclideanSplitJoin p.snd p.fst
    have he_eq : (euclideanSplitEquiv hd).symm p = e.symm p := rfl
    rw [he_eq] at hpv hpg
    change -(fderiv ℝ χ p v * W1p.value locH_w p +
        J p.snd * (φ : EuclideanSpace ℝ (Fin d) → ℝ) (e.symm p) *
          ⟪v, W1p.gradient locH_w p⟫_ℝ) = _
    rw [hfdχ, hpv, hpg, ht]
    ring
  rw [hcov_e]
  have hpull := e.symm.measurePreserving.setIntegral_preimage_emb
    e.symm.toHomeomorph.measurableEmbedding
    (fun z ↦ (-(J (tangentialCoord z) *
        w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ w_flat z) *
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) z +
    (-(J (tangentialCoord z) * W1p.value w_flat z)) *
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) z
        (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ))))
    ((H ⊓ W_mid : Opens _) : Set _)
  rwa [← hU_half_pre] at hpull

private lemma frontierTrace_chart_eq_volume_ibp_of_locH (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓN_sub : ΓN ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcover : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {r₀ r_b r_sep M : ℝ}
    (hr₀ : 0 < r₀) (hrb0 : 0 < r_b) (hrb_r₀ : r_b ≤ r₀) (hrb_sep : r_b ≤ r_sep)
    (hM0 : 0 ≤ M) (hr_sep : ∀ x ∈ ball C.center r_sep, x ∉ ΓD)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E_Ω : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (hE_Ω : (W1p.restrictL (le_top : Ω ≤ ⊤)).comp E_Ω = ContinuousLinearMap.id ℝ _)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (hη : ContDiff ℝ ∞ η)
    (hη1 : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), η z = 1)
    (hηs : tsupport η ⊆ (ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M))) : Set _))
    (locH : W1p volume Ω 2 →L[ℝ]
      W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2)
    (hlocH_val : ∀ u : W1p volume Ω 2,
      (W1p.value (locH u) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)]
          fun p ↦ η ((euclideanSplitEquiv hd).symm p) *
            W1p.value (E_Ω u)
              (chartAffineIsometry C (shearFwd C.profile ((euclideanSplitEquiv hd).symm p))))
    (w : W1p volume Ω 2)
    (w_flat : W1p volume (modelDomain d true ⊓
      ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)) 2)
    (hw_flat : (W1p.value w_flat : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict
        ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _)]
        fun z ↦ W1p.value w (chartAffineIsometry C (shearFwd C.profile z)))
    (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), ℝ)) :
    ∫ x in ΓN, frontierTraceEuclidL hd hLip w x *
        (φ : EuclideanSpace ℝ (Fin d) → ℝ)
          (shearInv C.profile ((chartAffineIsometry C).symm x))
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      ∫ z in ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _),
        (-(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
            w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ w_flat z) *
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) z +
        (-(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
            W1p.value w_flat z)) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) z
            (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ))) := by
  let r_flat : ℝ := r_b / (2 * (1 + M))
  have hr_flat0 : 0 < r_flat := div_pos hrb0 (by positivity)
  let W_flat := ballOpens (0 : EuclideanSpace ℝ (Fin d)) r_flat
  let W_mid := ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_flat / 2)
  let H := modelDomain d true
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let U_half : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e.symm ⁻¹' ((H ⊓ W_mid : Opens _) : Set _), (H ⊓ W_mid).isOpen.preimage e.symm.continuous⟩
  have hU_half_le : U_half ≤ normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 := by
    intro p hp
    have hpH : e.symm p ∈ (H : Set _) := hp.1
    have hv : verticalCoord (e.symm p) = p.fst := by
      rw [show e.symm p = euclideanSplitJoin p.snd p.fst from euclideanSplitEquiv_symm_apply hd p]
      exact verticalCoord_euclideanSplitJoin hd p.snd p.fst
    simpa [H, modelDomain_true, coe_euclideanUpperHalfSpaceOpens, mem_euclideanUpperHalfSpace,
      hv, mem_normalHalfSpace] using hpH
  have hU_half_pre : (U_half : Set _) = e.symm ⁻¹' ((H ⊓ W_mid : Opens _) : Set _) := rfl
  have hpre_H_flat : ((H ⊓ W_flat : Opens _) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd C hcd.continuous W_flat : Opens _) : Set _) :=
    chart_domain_preimage_eq hd C hcd.continuous hr₀ hrb0 hrb_r₀ hM0 h0 hlip hmatch Subset.rfl
  have hstep1 := frontierTrace_chart_eq_halfSpaceTrace hd hLip hΓN_sub hcover C hr₀ hrb0 hrb_r₀
    hrb_sep hM0 hr_sep h0 hcd hlip hmatch E_Ω hE_Ω η hη hη1 hηs locH hlocH_val φ w
  have hstep2 := neumann_halfSpace_ibp_restrict hd C hcd (locH w) φ U_half hU_half_le hU_half_pre
  have hloc_eq := neumann_locH_restrict_eq_comp hd C hr_flat0 hcd.continuous hpre_H_flat η hη1
    w (E_Ω w) (neumann_ext_value_ae E_Ω hE_Ω w) (locH w) (hlocH_val w) w_flat hw_flat
    U_half hU_half_le hU_half_pre
  have hvg := neumann_locH_val_grad_of_eq hd (locH w) w_flat U_half hU_half_le hU_half_pre hloc_eq
  have hstep3 := neumann_ibp_pullback_to_flat hd C hcd (locH w) w_flat φ U_half hU_half_pre
    hvg.1 hvg.2
  exact hstep1.trans (hstep2.trans hstep3)

/-- **Neumann Chart Boundary-Trace Integration by Parts**: on a `C^2` boundary graph chart centered
at `C.center ∈ Γ_N` separated from `Γ_D`, pairing the Euclidean frontier trace
`frontierTraceEuclidL` of `w ∈ W^{1,2}(Ω)` on `Γ_N` against a chart-pushed test function
`φ ∈ 𝓓(W_mid, ℝ)` equals the flattened half-space volume divergence/forcing pairing of `w_flat`. -/
theorem frontierTrace_chart_eq_volume_ibp (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hΓN_sub : ΓN ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcover : ΓD ∪ ΓN = frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (C : BoundaryGraphChart d) {r₀ r_b r_sep M : ℝ}
    (hr₀ : 0 < r₀) (hrb0 : 0 < r_b) (hrb_r₀ : r_b ≤ r₀) (hrb_sep : r_b ≤ r_sep)
    (hM0 : 0 ≤ M) (hr_sep : ∀ x ∈ ball C.center r_sep, x ∉ ΓD)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ (2 : ℕ) C.profile)
    (hM1 : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 C.profile y'‖ ≤ M)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : W1p volume Ω 2)
    (w_flat : W1p volume (modelDomain d true ⊓
      ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2)) 2)
    (hw_flat : (W1p.value w_flat : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict
        ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _)]
        fun z ↦ W1p.value w (chartAffineIsometry C (shearFwd C.profile z)))
    (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2), ℝ)) :
    ∫ x in ΓN, frontierTraceEuclidL hd hLip w x *
        (φ : EuclideanSpace ℝ (Fin d) → ℝ)
          (shearInv C.profile ((chartAffineIsometry C).symm x))
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      ∫ z in ((modelDomain d true ⊓
          ballOpens (0 : EuclideanSpace ℝ (Fin d)) (r_b / (2 * (1 + M)) / 2) : Opens _) : Set _),
        (-(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
            w1pPartialDerivL ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ w_flat z) *
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) z +
        (-(Real.sqrt (1 + ‖fderiv ℝ C.profile (tangentialCoord z)‖ ^ 2) *
            W1p.value w_flat z)) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) z
            (EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ))) :=
  (neumann_locH_exists hd hLip C (div_pos hrb0 (by positivity)) hM0 hcd hM1).elim fun D ↦
    frontierTrace_chart_eq_volume_ibp_of_locH hd hLip hΓN_sub hcover C hr₀ hrb0 hrb_r₀ hrb_sep
      hM0 hr_sep h0 hcd hlip hmatch D.E_Ω D.hE_Ω D.η D.hη D.hη1 D.hηs D.locH D.hlocH_val
      w w_flat hw_flat φ

end NeumannTraceIBP

end TauCeti.PDE
