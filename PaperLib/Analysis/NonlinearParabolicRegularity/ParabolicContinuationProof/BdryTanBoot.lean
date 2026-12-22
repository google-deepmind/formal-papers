/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.BoundaryTangentialStep
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.JetLocalization

import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HalfSpaceDirichlet
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.InteriorBaseStep
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction

/-!
# Tangential Spatial-Temporal Bootstrap on Half-Balls

Under standard Lean axioms, provides the all-order tangential spatial and temporal regularity
bootstrap for `v : ℕ → ParabolicC2HolderSpace (1 / 2)` solving autonomous smooth uniformly
parabolic Dirichlet systems on the half-ball `{y ∈ ball 0 r₀ | 0 ≤ y (lastIdx hn)} × [0, τ]`
(for arbitrary positive time horizon `τ > 0`) with zero boundary trace on `{y (lastIdx hn) = 0}`
and `C^∞` initial slices on `ball 0 r₀`.

## Main declarations

* `boundary_tangential_bootstrap`
  (in `PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof`)
-/

public section

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

/-! ### Section 1: Half-ball continuity & restriction helpers -/

section HalfBallHelpers

variable {n : ℕ}

private lemma bootJetOf_restrictL {α : ℝ≥0} {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ') (hle : τ' ≤ τ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (y : EuclideanSpace ℝ (Fin n)) (t : Icc (0 : ℝ) τ') :
    bootJetOf (restrictL le_rfl hle hτ' w) y t =
      bootJetOf w y ⟨t.val, t.property.1, t.property.2.trans hle⟩ := by
  simp only [bootJetOf_apply, jet4Of_apply, restrictL_apply, inclusion_slabMk]

private lemma halfBall_eq_of_open_eq (hn : 0 < n) {r : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hg : ContinuousOn g (ball (0 : EuclideanSpace ℝ (Fin n)) r))
    (hop : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, 0 < y (lastIdx hn) → f y = g y) :
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, 0 ≤ y (lastIdx hn) → f y = g y := by
  intro y hy hy_nn
  rcases eq_or_lt_of_le hy_nn with hy0 | hy_pos
  · have hy_dist : ‖y‖ < r := by simpa [mem_ball, dist_zero_right] using hy
    let δ : ℝ := r - ‖y‖
    have hδ : 0 < δ := sub_pos.mpr hy_dist
    let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (lastIdx hn) 1
    have he_norm : ‖e_last‖ = 1 := by simp [e_last]
    let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ y + (δ / ((m : ℝ) + 2)) • e_last
    have hseq_mem : ∀ m : ℕ, seq m ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := fun m ↦ by
      have hm_pos : (0 : ℝ) < δ / ((m : ℝ) + 2) := by positivity
      have hm_lt : δ / ((m : ℝ) + 2) < δ :=
        div_lt_self hδ (by linarith [show (0 : ℝ) ≤ m by positivity])
      rw [mem_ball, dist_zero_right]
      calc ‖seq m‖ ≤ ‖y‖ + ‖(δ / ((m : ℝ) + 2)) • e_last‖ := norm_add_le _ _
        _ = ‖y‖ + δ / ((m : ℝ) + 2) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos, he_norm, mul_one]
        _ < ‖y‖ + δ := by linarith
        _ = r := by dsimp only [δ]; ring
    have hseq_pos : ∀ m : ℕ, 0 < seq m (lastIdx hn) := fun m ↦ by
      have hm_pos : (0 : ℝ) < δ / ((m : ℝ) + 2) := by positivity
      simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_last,
        PiLp.single_apply, ↓reduceIte, mul_one, ← hy0]
      linarith
    have hseq_lim : Tendsto seq atTop (𝓝 y) := by
      have h0 : Tendsto (fun m : ℕ ↦ δ / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add (h0.smul_const e_last)
    have hf_lim := (hf.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.comp hseq_lim
    have hg_lim := (hg.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.comp hseq_lim
    exact tendsto_nhds_unique hf_lim
      (hg_lim.congr' (Eventually.of_forall fun m ↦ (hop (seq m) (hseq_mem m) (hseq_pos m)).symm))
  · exact hop y hy hy_pos

private lemma deriv_tangential_zero_of_bdy (hn : 0 < n) {α : ℝ≥0} {τ r : ℝ} {hτ : 0 < τ}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw_bdy : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, y (lastIdx hn) = 0 →
      ∀ t : Icc (0 : ℝ) τ, w (slabMk y t) = 0)
    {s : Fin n} (hs : s ≠ lastIdx hn)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r)
    (hy_last : y (lastIdx hn) = 0) (t : Icc (0 : ℝ) τ) :
    spatialFDerivL w (slabMk y t) (EuclideanSpace.single s 1) = 0 := by
  have hline : HasDerivAt (fun θ : ℝ ↦ y + θ • EuclideanSpace.single s (1 : ℝ))
      (EuclideanSpace.single s (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single s (1 : ℝ))).const_add y
  have hfd₀ : HasFDerivAt (fun z ↦ w (slabMk z t)) (spatialFDerivL w (slabMk y t))
      (y + (0 : ℝ) • EuclideanSpace.single s 1) := by
    simpa only [zero_smul, add_zero] using w.hasSpatialFDerivAt t y
  have hd : HasDerivAt (fun θ : ℝ ↦ w (slabMk (y + θ • EuclideanSpace.single s 1) t))
      (spatialFDerivL w (slabMk y t) (EuclideanSpace.single s 1)) 0 := by
    simpa [Function.comp_def] using hfd₀.comp_hasDerivAt 0 hline
  have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)]
      fun θ : ℝ ↦ w (slabMk (y + θ • EuclideanSpace.single s 1) t) := by
    have hc : ContinuousAt (fun θ : ℝ ↦ y + θ • EuclideanSpace.single s (1 : ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hmem : {θ : ℝ | y + θ • EuclideanSpace.single s 1 ∈ ball 0 r} ∈ 𝓝 (0 : ℝ) :=
      hc.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hy))
    filter_upwards [hmem] with θ hθ
    exact (hw_bdy _ hθ (by simp [PiLp.add_apply, PiLp.smul_apply, hs.symm, hy_last]) t).symm
  exact (hd.congr_of_eventuallyEq hev).unique (hasDerivAt_const 0 (0 : ℝ))

end HalfBallHelpers

/-! ### Section 2: All-order tangential spatial-temporal bootstrap -/

section TangentialBootstrapMain

private def tangFrozenMa (n : ℕ) (M₁ M₂ M_w₀ : ℝ) : ℝ :=
  M₁ + max (2 * M₁) (M₂ * (2 + 2 * (((n : ℝ) + 6) * M_w₀)))

private lemma tangFrozenMa_nonneg {n : ℕ} {M₁ M₂ M_w₀ : ℝ} (hM₁ : 0 ≤ M₁) :
    0 ≤ tangFrozenMa n M₁ M₂ M_w₀ := by
  dsimp only [tangFrozenMa]
  positivity

private lemma tangFrozenMa_mono {n : ℕ} {M₁ M₂ M_w₀ M_w₁ : ℝ}
    (hM₂ : 0 ≤ M₂) (hle : M_w₀ ≤ M_w₁) :
    tangFrozenMa n M₁ M₂ M_w₀ ≤ tangFrozenMa n M₁ M₂ M_w₁ := by
  dsimp only [tangFrozenMa]
  gcongr

private def tangInitSlice {n : ℕ} (φ_init : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) :
    List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | [], k => φ_init k
  | s :: L', k => fun y ↦ fderiv ℝ (tangInitSlice φ_init L' k) y (EuclideanSpace.single s 1)

private lemma norm_le_of_continuous_compactSupport_btb {E G : Type*} [TopologicalSpace E]
    [NormedAddCommGroup G] {g : E → G} (hcg : Continuous g) (hcs : HasCompactSupport g) :
    ∃ M ≥ 0, ∀ q, ‖g q‖ ≤ M := by
  by_cases hne : (tsupport g).Nonempty
  · obtain ⟨q₀, -, hq₀⟩ := hcs.isCompact.exists_isMaxOn hne hcg.continuousOn.norm
    refine ⟨max 0 ‖g q₀‖, le_max_left _ _, fun q ↦ ?_⟩
    by_cases hq : q ∈ tsupport g
    · exact (hq₀ hq).trans (le_max_right _ _)
    · simp [image_eq_zero_of_notMem_tsupport hq]
  · exact ⟨0, le_rfl, fun q ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hne ⟨q, h⟩]⟩

private lemma exists_fderiv_global_bounds_bootJet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F_ext : E → ℝ}
    (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ (v q : E), |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖) ∧
      (∀ (v q₁ q₂ : E),
        |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂) := by
  obtain ⟨M₁, hM₁, hF_bd1⟩ := norm_le_of_continuous_compactSupport_btb
    (hF_cd.fderiv_right (m := ∞) (by simp)).continuous (hF_cs.fderiv ℝ)
  obtain ⟨M₂, hM₂, hF_bd2⟩ := norm_le_of_continuous_compactSupport_btb
    ((hF_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
    ((hF_cs.fderiv ℝ).fderiv ℝ)
  refine ⟨M₁, M₂, hM₁, hM₂, fun v q ↦ ?_, fun v q₁ q₂ ↦ ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hF_bd1 q) (norm_nonneg v))
  · have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ F_ext) (f' := fderiv ℝ (fderiv ℝ F_ext)) (s := univ) (C := M₂)
      (fun z _ ↦ ((hF_cd.fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (fun z _ ↦ hF_bd2 z) convex_univ (mem_univ q₁) (mem_univ q₂)
    have h1 : |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| =
        ‖(fderiv ℝ F_ext q₁ - fderiv ℝ F_ext q₂) v‖ := by
      rw [Real.norm_eq_abs, _root_.sub_apply]
    rw [h1]
    calc ‖(fderiv ℝ F_ext q₁ - fderiv ℝ F_ext q₂) v‖
        ≤ ‖fderiv ℝ F_ext q₁ - fderiv ℝ F_ext q₂‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ F_ext q₂ - fderiv ℝ F_ext q₁‖ * ‖v‖ := by rw [norm_sub_rev]
      _ ≤ (M₂ * ‖q₂ - q₁‖) * ‖v‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg v)
      _ = M₂ * ‖v‖ * dist q₁ q₂ := by rw [dist_eq_norm, norm_sub_rev q₁ q₂]; ring

private def tangRad (r_bdy : ℝ) (s : ℕ) : ℝ := r_bdy * (1 / 2 + 1 / ((2 : ℝ) ^ (s + 2)))

private lemma tangRad_pos {r_bdy : ℝ} (hr : 0 < r_bdy) (s : ℕ) : 0 < tangRad r_bdy s := by
  dsimp only [tangRad]; positivity

private lemma half_lt_tangRad {r_bdy : ℝ} (hr : 0 < r_bdy) (s : ℕ) :
    r_bdy / 2 < tangRad r_bdy s := by
  dsimp only [tangRad]
  have hpow : (0 : ℝ) < 1 / (2 : ℝ) ^ (s + 2) := by positivity
  nlinarith

private lemma tangRad_le {r_bdy : ℝ} (hr : 0 < r_bdy) (s : ℕ) : tangRad r_bdy s ≤ r_bdy := by
  dsimp only [tangRad]
  have hpow : (1 : ℝ) / (2 : ℝ) ^ (s + 2) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (s + 2) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (s + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact one_div_le_one_div_of_le (by norm_num) h4
  nlinarith

private lemma tangRad_anti {r_bdy : ℝ} (hr : 0 < r_bdy) (s₁ s₂ : ℕ) (hlt : s₁ < s₂) :
    tangRad r_bdy s₂ < tangRad r_bdy s₁ := by
  dsimp only [tangRad]
  have hpow : (2 : ℝ) ^ (s₁ + 2) < (2 : ℝ) ^ (s₂ + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hinv : (1 : ℝ) / (2 : ℝ) ^ (s₂ + 2) < 1 / (2 : ℝ) ^ (s₁ + 2) :=
    one_div_lt_one_div_of_lt (by positivity) hpow
  nlinarith

private def tangBoxProp {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (r_bdy : ℝ) {τ_bdy : ℝ}
    (hτ_bdy_pos : 0 < τ_bdy)
    (v_res : ℕ → ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos)
    (φ_of : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (M m : ℕ)
    (W : List (Fin n) → ℕ →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos) : Prop :=
  let t0 : Icc (0 : ℝ) τ_bdy := ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩
  (∀ k, W [] k = v_res k) ∧
  (∀ (i : Fin n) L, (∀ q ∈ L, q ≠ lastIdx hn) → i ≠ lastIdx hn →
    (i :: L).length ≤ m → ∀ k ≤ 2 * M - (i :: L).length,
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (tangRad r_bdy ((i :: L).length * (2 * M + 1) + k)),
      0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ_bdy,
      W (i :: L) k (slabMk y t) =
        spatialFDerivL (W L k) (slabMk y t) (EuclideanSpace.single i 1)) ∧
  (∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length ≤ m → ∀ k < 2 * M - L.length,
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (tangRad r_bdy (L.length * (2 * M + 1) + (k + 1))),
      0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ_bdy,
      W L (k + 1) (slabMk y t) = timeDerivL (W L k) (slabMk y t)) ∧
  (∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length ≤ m → ∀ k ≤ 2 * M - L.length,
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (tangRad r_bdy (L.length * (2 * M + 1) + k)),
      y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ_bdy, W L k (slabMk y t) = 0) ∧
  (∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length ≤ m → ∀ k ≤ 2 * M - L.length,
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (tangRad r_bdy (L.length * (2 * M + 1) + k)),
      0 ≤ y (lastIdx hn) → W L k (slabMk y t0) = φ_of L k y)

private def tangStepProp {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (r_bdy : ℝ) {τ_bdy : ℝ}
    (hτ_bdy_pos : 0 < τ_bdy)
    (W_prev : List (Fin n) → ℕ →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos)
    (φ_of : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (M m K : ℕ)
    (W : List (Fin n) → ℕ →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos) : Prop :=
  let t0 : Icc (0 : ℝ) τ_bdy := ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩
  (∀ L k, L.length ≤ m → W L k = W_prev L k) ∧
  (∀ (i : Fin n) L, (∀ q ∈ L, q ≠ lastIdx hn) → i ≠ lastIdx hn →
    (i :: L).length ≤ m + 1 → ∀ k,
    ((i :: L).length ≤ m → k ≤ 2 * M - (i :: L).length) →
    ((i :: L).length = m + 1 → k ≤ K) →
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (tangRad r_bdy ((i :: L).length * (2 * M + 1) + k)),
      0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ_bdy,
      W (i :: L) k (slabMk y t) =
        spatialFDerivL (W L k) (slabMk y t) (EuclideanSpace.single i 1)) ∧
  (∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length ≤ m + 1 → ∀ k,
    (L.length ≤ m → k < 2 * M - L.length) →
    (L.length = m + 1 → k < K) →
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (tangRad r_bdy (L.length * (2 * M + 1) + (k + 1))),
      0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ_bdy,
      W L (k + 1) (slabMk y t) = timeDerivL (W L k) (slabMk y t)) ∧
  (∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length ≤ m + 1 → ∀ k,
    (L.length ≤ m → k ≤ 2 * M - L.length) →
    (L.length = m + 1 → k ≤ K) →
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (tangRad r_bdy (L.length * (2 * M + 1) + k)),
      y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ_bdy, W L k (slabMk y t) = 0) ∧
  (∀ L, (∀ q ∈ L, q ≠ lastIdx hn) → L.length ≤ m + 1 → ∀ k,
    (L.length ≤ m → k ≤ 2 * M - L.length) →
    (L.length = m + 1 → k ≤ K) →
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (tangRad r_bdy (L.length * (2 * M + 1) + k)),
      0 ≤ y (lastIdx hn) → W L k (slabMk y t0) = φ_of L k y)

private lemma boundary_tangential_box_succ_zero {n : ℕ} (hn : 0 < n)
    {F_ext : BootJetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    {M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hF_bd_dir : ∀ v q : BootJetSpace n, |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖)
    (hF_lip_dir : ∀ v q₁ q₂ : BootJetSpace n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂)
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁) (hδ_par : 0 < δ_par)
    {K_tube : Set (BootJetSpace n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : BootJetSpace n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {C_hs : ℝ} (hChs_pos : 0 < C_hs)
    (hsolve : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁) A →
        ∀ (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, v (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', v (slabMk y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              timeDerivL v (slabMk y t) -
                ∑ i, ∑ j, A i j * spatialSecondFDerivL v (slabMk y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f (slabMk y t)) ∧
            ‖v‖ ≤ C_hs * ‖f‖)
    {r₀ r_bdy τ_bdy δ_fr : ℝ} (hr_bdy_pos : 0 < r_bdy) (hr_bdy_lt_r0 : r_bdy < r₀)
    (hτ_bdy_pos : 0 < τ_bdy) (hτ_bdy_le1 : τ_bdy ≤ 1) (hδ_fr_pos : 0 < δ_fr)
    (ζ₀ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy) ℝ)
    (hζ_le : ∀ p, ‖ζ₀ p‖ ≤ 1)
    (hζ_supp : ∀ p, p.val.space ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) → ζ₀ p = 0)
    (hζ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_bdy,
      ∀ t : Icc (0 : ℝ) τ_bdy, ζ₀ (slabMk x t) = 1)
    (v_res : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos)
    (hsmall : C_hs * (n : ℝ) ^ 2 *
      (δ_fr * (1 + (nnHolderNorm (1 / 2 : ℝ≥0) (ζ₀ : _ → _) : ℝ) * τ_bdy ^ (1 / 4 : ℝ)) +
        tangFrozenMa n M₁ M₂ ‖v_res 0‖ * τ_bdy ^ (1 / 4 : ℝ)) ≤ 1 / 2)
    (ha_osc : ∀ (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy) ℝ),
      (∀ i j, ‖a i j‖ ≤ tangFrozenMa n M₁ M₂ ‖v_res 0‖) →
      ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy),
        p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) →
        ‖a i j p - a i j (slabMk 0 ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩)‖ ≤ δ_fr)
    (hv_res_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, bootJetOf (v_res 0) y t ∈ K_tube)
    (hv_res_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, timeDerivL (v_res 0) (slabMk y t) =
        F_ext (bootJetOf (v_res 0) y t))
    (hv_res_succ : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, v_res (k + 1) (slabMk y t) = timeDerivL (v_res k) (slabMk y t))
    (hv_res_bdy : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, y (lastIdx hn) = 0 →
      ∀ t : Icc (0 : ℝ) τ_bdy, v_res k (slabMk y t) = 0)
    (φ_of : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ_of_cd : ∀ L k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀,
      ContDiffAt ℝ ∞ (φ_of L k) y)
    (hφ_deriv : ∀ (s : Fin n) L k y,
      fderiv ℝ (φ_of L k) y (EuclideanSpace.single s 1) = φ_of (s :: L) k y)
    (hv_res_init : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      v_res k (slabMk y ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩) = φ_of [] k y)
    {M m : ℕ} (hm : m + 1 ≤ M)
    (W_prev : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos)
    (hW_prev : tangBoxProp hn r_bdy hτ_bdy_pos v_res φ_of M m W_prev) :
    ∃ W : List (Fin n) → ℕ →
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos,
      tangStepProp hn r_bdy hτ_bdy_pos W_prev φ_of M m 0 W := by
  let t0 : Icc (0 : ℝ) τ_bdy := ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩
  obtain ⟨hW0, hWdx, hWdt, hWbdy, hWinit⟩ := hW_prev
  have hrad_pos := tangRad_pos hr_bdy_pos
  have hrad_le_bdy := tangRad_le hr_bdy_pos
  have hrad_lt_r0 : ∀ s, tangRad r_bdy s < r₀ := fun s ↦ (hrad_le_bdy s).trans_lt hr_bdy_lt_r0
  have hrad_anti := tangRad_anti hr_bdy_pos
  let r_in := tangRad r_bdy ((m + 1) * (2 * M + 1))
  let r_hi := tangRad r_bdy (m * (2 * M + 1) + 1)
  have hr_lt : r_in < r_hi :=
    hrad_anti (m * (2 * M + 1) + 1) ((m + 1) * (2 * M + 1))
      (by rw [Nat.add_mul, one_mul]; omega)
  let r_out := (r_in + r_hi) / 2
  have hbuild : ∀ (s : Fin n) (L : List (Fin n)), s ≠ lastIdx hn →
      (∀ q ∈ L, q ≠ lastIdx hn) → L.length = m →
      ∃ w_s : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos,
        ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in,
        0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ_bdy,
          w_s (slabMk y t) =
            spatialFDerivL (W_prev L 0) (slabMk y t) (EuclideanSpace.single s 1) := by
    intro s L hs hL_tan hL
    by_cases hm0 : m = 0
    · subst hm0
      rw [List.length_eq_zero_iff] at hL; subst hL
      refine PaperLib.Analysis.PDE.boundary_tangential_diffQuot_base hn
        (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        hF_cd hM₁_nn hM₂_nn hF_bd_dir hF_lip_dir
        hlam₁ hLam₁ hδ_par hpar_thick hChs_pos hsolve hτ_bdy_pos hτ_bdy_le1
        (δ_fr := δ_fr) (r_in := r_in) (r_out := r_out) (r_hi := r_hi)
        hδ_fr_pos.le (hrad_pos _) (by dsimp only [r_out]; linarith only [hr_lt])
        (by dsimp only [r_out]; linarith only [hr_lt]) (hrad_le_bdy _)
        ζ₀ hζ_le hζ_supp hζ_one (W_prev [] 0) (W_prev [] 1) le_rfl
        (by rw [hW0 0, show ((1 / 2 : ℝ≥0) : ℝ) / 2 = 1 / 4 by norm_num]; exact hsmall)
        (by rw [hW0 0]; exact ha_osc)
        (fun y hy hy_l t ↦ by
          rw [hW0 1, hW0 0]
          exact hv_res_succ 0 y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l t)
        (fun y hy hy_l t ↦ by
          rw [hW0 1, hW0 0, hv_res_succ 0 y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l t]
          exact hv_res_pde y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l t)
        (fun y hy hy_l t ↦ by
          rw [hW0 0]
          exact hv_res_mem y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l t)
        (fun y hy hy_l t ↦ by
          rw [hW0 0]
          exact hv_res_bdy 0 y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l t)
        (fun y hy ↦ hφ_of_cd [] 0 y (ball_subset_ball (hrad_lt_r0 _).le hy))
        (fun y hy hy_l ↦ by
          rw [hW0 0]
          exact hv_res_init 0 y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l)
        hs
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      refine boundary_tangential_diffQuot_step hn hF_cd hF_cs hM₁_nn hM₂_nn hF_bd_dir hF_lip_dir
        hlam₁ hLam₁ hK_par hChs_pos hsolve hτ_bdy_pos hτ_bdy_le1
        (δ_fr := δ_fr) (r_in := r_in) (r_out := r_out) (r_hi := r_hi)
        hδ_fr_pos.le (hrad_pos _) (by dsimp only [r_out]; linarith only [hr_lt])
        (by dsimp only [r_out]; linarith only [hr_lt]) (hrad_le_bdy _)
        ζ₀ hζ_le hζ_supp hζ_one W_prev (fun L' k' ↦ W_prev L' (k' + 1)) 0 L (fun _ ↦ by omega)
        le_rfl (by rw [hW0 0]; exact hsmall) (by rw [hW0 0]; exact ha_osc)
        (fun y hy hy_l t ↦ hWdt L hL_tan (by omega) 0 (by omega) y
          (by simpa only [r_hi, hL] using hy) hy_l t)
        (fun y hy hy_l t ↦ ?_)
        (fun y hy hy_l t ↦ by
          rw [hW0 0]
          exact hv_res_mem y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l t)
        (fun y hy hy_l t ↦ hWbdy L hL_tan (by omega) 0 (by omega) y
          (ball_subset_ball (hrad_anti _ _ (by rw [hL]; omega)).le hy) hy_l t)
        (fun y hy ↦ hφ_of_cd L 0 y (ball_subset_ball (hrad_lt_r0 _).le hy))
        (fun y hy hy_l ↦ hWinit L hL_tan (by omega) 0 (by omega) y
          (ball_subset_ball (hrad_anti _ _ (by rw [hL]; omega)).le hy) hy_l)
        hs
        (fun y hy hy_l t ↦ hWdx s [] (by simp) hs (by simp; omega) 0 (Nat.zero_le _) y
          (ball_subset_ball (hrad_anti _ _ (by
            simp only [List.length_cons, List.length_nil, zero_add, one_mul]
            have := Nat.mul_le_mul_right (2 * M + 1) hm_pos
            omega)).le hy) hy_l t)
        (fun l σ j _ y hy hy_l t ↦ Fin.elim0 j)
        (fun l σ hσ_tan y hy hy_l t ↦ hWdx s (List.ofFn σ)
          (fun q hq ↦ by rw [List.mem_ofFn] at hq; rcases hq with ⟨r, rfl⟩; exact hσ_tan r)
          hs (by simp; omega) 0 (Nat.zero_le _) y
          (ball_subset_ball (hrad_anti _ _ (by
            simp only [List.length_cons, List.length_ofFn]
            have := Nat.mul_le_mul_right (2 * M + 1) (show l.val + 1 ≤ m by omega)
            omega)).le hy) hy_l t)
      exact tangential_lowerPDEForcing_eq_on_halfBall hn hF_cd W_prev
        (fun L' hL'_t hL' j hj y hy' hy_l' t' ↦
          hWdt L' hL'_t (by omega) j (by omega) y
            (ball_subset_ball (by
              have hL'_le : L'.length ≤ m := by omega
              have hj_le : L'.length + j ≤ m := by omega
              by_cases hLm : L'.length = m
              · have hj0 : j = 0 := by omega
                simp only [hLm, hj0, zero_add]
                exact le_rfl
              · have hlt : L'.length + 1 ≤ m := by omega
                have hml := Nat.mul_le_mul_right (2 * M + 1) hlt
                simp only [Nat.add_mul, one_mul] at hml
                exact (hrad_anti _ _ (by omega)).le) hy')
            hy_l' t')
        (fun L' hL'_t hL' j hj p hp y hy' hy_l' t' ↦
          hWdx p L' hL'_t hp (by simp; omega) j (by simp; omega) y
            (ball_subset_ball (by
              have hL'_lt : L'.length < m := by omega
              have hj_le : L'.length + j ≤ m := by omega
              by_cases hLm : L'.length + 1 = m
              · have hj1 : j ≤ 1 := by omega
                have hidx : (p :: L').length * (2 * M + 1) + j ≤ m * (2 * M + 1) + 1 := by
                  simp only [List.length_cons, hLm]; omega
                rcases eq_or_lt_of_le hidx with heq | hlt
                · exact (congrArg (tangRad r_bdy) heq).symm.le
                · exact (hrad_anti _ _ hlt).le
              · have hlt : L'.length + 2 ≤ m := by omega
                have hml := Nat.mul_le_mul_right (2 * M + 1) hlt
                simp only [List.length_cons, Nat.add_mul, one_mul] at hml ⊢
                exact (hrad_anti _ _ (by omega)).le) hy') hy_l' t')
        (fun y hy' hy_l' t' ↦ by
          rw [hW0 1, hW0 0, hv_res_succ 0 y (ball_subset_ball (hrad_lt_r0 _).le hy') hy_l' t']
          exact hv_res_pde y (ball_subset_ball (hrad_lt_r0 _).le hy') hy_l' t')
        L hL_tan (by omega) 0 (le_refl _) (fun _ ↦ by omega) y hy hy_l t
  choose W_new hW_new using fun
      (p : {s : Fin n // s ≠ lastIdx hn} ×
        {L : List (Fin n) // (∀ q ∈ L, q ≠ lastIdx hn) ∧ L.length = m}) ↦
    hbuild p.1.val p.2.val p.1.property p.2.property.1 p.2.property.2
  let W : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos := fun L k ↦
    if hL : L.length = m + 1 then
      if k = 0 then
        match L with
        | s :: L' =>
          if hs : s ≠ lastIdx hn then
            if hL' : ∀ q ∈ L', q ≠ lastIdx hn then
              W_new ⟨⟨s, hs⟩, ⟨L', hL',
                by simp only [List.length_cons, Nat.add_right_cancel_iff] at hL; exact hL⟩⟩
            else W_prev L k
          else W_prev L k
        | [] => W_prev L k
      else W_prev L k
    else W_prev L k
  refine ⟨W, fun L k hL ↦ by dsimp only [W]; rw [dite_eq_right (by omega)], ?_, ?_, ?_, ?_⟩
  · intro i L hL_tan hi hlen k h1 h2 y hy hy_l t
    by_cases hmL : (i :: L).length ≤ m
    · have hL_ne : (i :: L).length ≠ m + 1 := by omega
      have hL_ne' : L.length ≠ m + 1 := by simp at hmL; omega
      dsimp only [W]; simp only [hL_ne, hL_ne', ↓reduceDIte]
      exact hWdx i L hL_tan hi hmL k (h1 hmL) y hy hy_l t
    · have heq_m1 : (i :: L).length = m + 1 := by omega
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (h2 heq_m1)
      subst hk0
      have hL_m : L.length = m := by simp at heq_m1; omega
      have hL_ne' : L.length ≠ m + 1 := by omega
      dsimp only [W]
      rw [dite_eq_left heq_m1, ite_eq_left rfl, dite_eq_left hi, dite_eq_left hL_tan,
        dite_eq_right hL_ne']
      have hy' : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in := by
        simpa only [r_in, heq_m1, add_zero] using hy
      exact hW_new ⟨⟨i, hi⟩, ⟨L, hL_tan, hL_m⟩⟩ y (ball_subset_closedBall hy') hy_l t
  · intro L hL_tan hlen k h1 h2 y hy hy_l t
    have hLm : L.length ≤ m := by by_contra hlt; push Not at hlt; have := h2 (by omega); omega
    have hL_ne : L.length ≠ m + 1 := by omega
    dsimp only [W]; simp only [hL_ne, ↓reduceDIte]
    exact hWdt L hL_tan hLm k (h1 hLm) y hy hy_l t
  · intro L hL_tan hlen k h1 h2 y hy hy_l t
    by_cases hmL : L.length ≤ m
    · dsimp only [W]; simp only [show L.length ≠ m + 1 by omega, ↓reduceDIte]
      exact hWbdy L hL_tan hmL k (h1 hmL) y hy hy_l t
    · have heq_m1 : L.length = m + 1 := by omega
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (h2 heq_m1)
      subst hk0
      rcases L with _ | ⟨s, L'⟩
      · simp at heq_m1
      · have hs : s ≠ lastIdx hn := hL_tan s (by simp)
        have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
        have hL'_m : L'.length = m := by simp at heq_m1; omega
        dsimp only [W]
        rw [dite_eq_left heq_m1, ite_eq_left rfl, dite_eq_left hs, dite_eq_left hL'_tan]
        have hy' : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in := by
          simpa only [r_in, heq_m1, add_zero] using hy
        rw [hW_new ⟨⟨s, hs⟩, ⟨L', hL'_tan, hL'_m⟩⟩ y (ball_subset_closedBall hy') hy_l.ge t]
        refine deriv_tangential_zero_of_bdy hn (W_prev L' 0) (fun z hz hz_l s' ↦ ?_)
          hs hy' hy_l t
        exact hWbdy L' hL'_tan (by omega) 0 (by omega) z
          (ball_subset_ball (hrad_anti _ _ (by
            simp only [hL'_m, Nat.add_mul, one_mul]; omega)).le hz) hz_l s'
  · intro L hL_tan hlen k h1 h2 y hy hy_l
    by_cases hmL : L.length ≤ m
    · dsimp only [W]; simp only [show L.length ≠ m + 1 by omega, ↓reduceDIte]
      exact hWinit L hL_tan hmL k (h1 hmL) y hy hy_l
    · have heq_m1 : L.length = m + 1 := by omega
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (h2 heq_m1)
      subst hk0
      rcases L with _ | ⟨s, L'⟩
      · simp at heq_m1
      · have hs : s ≠ lastIdx hn := hL_tan s (by simp)
        have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
        have hL'_m : L'.length = m := by simp at heq_m1; omega
        have hL'_in : tangRad r_bdy ((s :: L').length * (2 * M + 1) + 0) = r_in := by
          simp [r_in, heq_m1]
        have hy_in : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in := by rwa [← hL'_in]
        have hf_cont : ContinuousOn (fun z ↦ W (s :: L') 0 (slabMk z t0))
            (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) :=
          ((valueL (W (s :: L') 0)).continuous.comp
            (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).continuousOn
        have hg_cont : ContinuousOn (φ_of (s :: L') 0)
            (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) := fun z hz ↦
          (hφ_of_cd (s :: L') 0 z (ball_subset_ball
            (hrad_lt_r0 _).le hz)).continuousAt.continuousWithinAt
        refine halfBall_eq_of_open_eq hn hf_cont hg_cont (fun z hz hz_pos ↦ ?_) y hy_in hy_l
        dsimp only [W]
        rw [dite_eq_left heq_m1, ite_eq_left rfl, dite_eq_left hs, dite_eq_left hL'_tan]
        rw [hW_new ⟨⟨s, hs⟩, ⟨L', hL'_tan, hL'_m⟩⟩ z (ball_subset_closedBall hz) hz_pos.le t0]
        have hU_op : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) r_in ∩
            {w | 0 < w (lastIdx hn)}) :=
          isOpen_ball.inter
            (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
        have hev : (fun w ↦ W_prev L' 0 (slabMk w t0)) =ᶠ[𝓝 z] φ_of L' 0 := by
          refine Filter.eventually_of_mem (hU_op.mem_nhds ⟨hz, hz_pos⟩) fun w hw ↦ ?_
          exact hWinit L' hL'_tan (by omega) 0 (by omega) w
            (ball_subset_ball (hrad_anti _ _ (by
              simp only [hL'_m, Nat.add_mul, one_mul]; omega)).le hw.1)
            hw.2.le
        rw [← ((W_prev L' 0).hasSpatialFDerivAt t0 z).fderiv, hev.fderiv_eq]
        exact hφ_deriv s L' 0 z

private lemma boundary_tangential_box_succ_step {n : ℕ} (hn : 0 < n)
    {F_ext : BootJetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    {M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hF_bd_dir : ∀ v q : BootJetSpace n, |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖)
    (hF_lip_dir : ∀ v q₁ q₂ : BootJetSpace n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂)
    {lam₁ Lam₁ : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁)
    {K_tube : Set (BootJetSpace n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    {C_hs : ℝ} (hChs_pos : 0 < C_hs)
    (hsolve : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁) A →
        ∀ (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, v (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', v (slabMk y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              timeDerivL v (slabMk y t) -
                ∑ i, ∑ j, A i j * spatialSecondFDerivL v (slabMk y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f (slabMk y t)) ∧
            ‖v‖ ≤ C_hs * ‖f‖)
    {r₀ r_bdy τ_bdy δ_fr : ℝ} (hr_bdy_pos : 0 < r_bdy) (hr_bdy_lt_r0 : r_bdy < r₀)
    (hτ_bdy_pos : 0 < τ_bdy) (hτ_bdy_le1 : τ_bdy ≤ 1) (hδ_fr_pos : 0 < δ_fr)
    (ζ₀ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy) ℝ)
    (hζ_le : ∀ p, ‖ζ₀ p‖ ≤ 1)
    (hζ_supp : ∀ p, p.val.space ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) → ζ₀ p = 0)
    (hζ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_bdy,
      ∀ t : Icc (0 : ℝ) τ_bdy, ζ₀ (slabMk x t) = 1)
    (v_res : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos)
    (hsmall : C_hs * (n : ℝ) ^ 2 *
      (δ_fr * (1 + (nnHolderNorm (1 / 2 : ℝ≥0) (ζ₀ : _ → _) : ℝ) * τ_bdy ^ (1 / 4 : ℝ)) +
        tangFrozenMa n M₁ M₂ ‖v_res 0‖ * τ_bdy ^ (1 / 4 : ℝ)) ≤ 1 / 2)
    (ha_osc : ∀ (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy) ℝ),
      (∀ i j, ‖a i j‖ ≤ tangFrozenMa n M₁ M₂ ‖v_res 0‖) →
      ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy),
        p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) →
        ‖a i j p - a i j (slabMk 0 ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩)‖ ≤ δ_fr)
    (hv_res_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, bootJetOf (v_res 0) y t ∈ K_tube)
    (hv_res_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, timeDerivL (v_res 0) (slabMk y t) =
        F_ext (bootJetOf (v_res 0) y t))
    (hv_res_succ : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, v_res (k + 1) (slabMk y t) = timeDerivL (v_res k) (slabMk y t))
    (φ_of : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ_of_cd : ∀ L k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀,
      ContDiffAt ℝ ∞ (φ_of L k) y)
    (hφ_deriv : ∀ (s : Fin n) L k y,
      fderiv ℝ (φ_of L k) y (EuclideanSpace.single s 1) = φ_of (s :: L) k y)
    {M m K : ℕ} (hm : m + 1 ≤ M) (hK : K + 1 ≤ 2 * M - (m + 1))
    (W_prev : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos)
    (hW0 : ∀ k, W_prev [] k = v_res k)
    (W_k : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos)
    (hW_k : tangStepProp hn r_bdy hτ_bdy_pos W_prev φ_of M m K W_k) :
    ∃ W : List (Fin n) → ℕ →
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos,
      tangStepProp hn r_bdy hτ_bdy_pos W_prev φ_of M m (K + 1) W := by
  let t0 : Icc (0 : ℝ) τ_bdy := ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩
  obtain ⟨hWk_prev, hWk_dx, hWk_dt, hWk_bdy, hWk_init⟩ := hW_k
  have hrad_pos := tangRad_pos hr_bdy_pos
  have hrad_le_bdy := tangRad_le hr_bdy_pos
  have hrad_lt_r0 : ∀ s, tangRad r_bdy s < r₀ := fun s ↦ (hrad_le_bdy s).trans_lt hr_bdy_lt_r0
  have hrad_anti := tangRad_anti hr_bdy_pos
  let r_in := tangRad r_bdy ((m + 1) * (2 * M + 1) + (K + 1))
  let r_hi := tangRad r_bdy ((m + 1) * (2 * M + 1) + K)
  have hr_lt : r_in < r_hi :=
    hrad_anti ((m + 1) * (2 * M + 1) + K) ((m + 1) * (2 * M + 1) + (K + 1)) (by omega)
  let r_out := (r_in + r_hi) / 2
  have hbuild : ∀ (s : Fin n) (L : List (Fin n)), s ≠ lastIdx hn →
      (∀ q ∈ L, q ≠ lastIdx hn) → L.length = m →
      ∃ w_s : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos,
        ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in,
        0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ_bdy,
          w_s (slabMk y t) =
            spatialFDerivL (W_k L (K + 1)) (slabMk y t) (EuclideanSpace.single s 1) := by
    intro s L hs hL_tan hL
    refine boundary_tangential_diffQuot_step hn hF_cd hF_cs hM₁_nn hM₂_nn hF_bd_dir hF_lip_dir
      hlam₁ hLam₁ hK_par hChs_pos hsolve hτ_bdy_pos hτ_bdy_le1
      (δ_fr := δ_fr) (r_in := r_in) (r_out := r_out) (r_hi := r_hi)
      hδ_fr_pos.le (hrad_pos _) (by dsimp only [r_out]; linarith only [hr_lt])
      (by dsimp only [r_out]; linarith only [hr_lt]) (hrad_le_bdy _)
      ζ₀ hζ_le hζ_supp hζ_one W_k (fun L' k' ↦ W_k L' (k' + 1)) (K + 1) L (fun _ ↦ by omega)
      le_rfl (by rw [hWk_prev [] 0 (Nat.zero_le _), hW0 0]; exact hsmall)
      (by rw [hWk_prev [] 0 (Nat.zero_le _), hW0 0]; exact ha_osc)
      (fun y hy hy_l t ↦ hWk_dt L hL_tan (by omega) (K + 1) (fun _ ↦ by omega)
        (fun heq ↦ by omega) y (ball_subset_ball (hrad_anti _ _ (by
          rw [hL, Nat.add_mul, one_mul]; omega)).le hy) hy_l t)
      (fun y hy hy_l t ↦ ?_)
      (fun y hy hy_l t ↦ by
        rw [hWk_prev [] 0 (Nat.zero_le _), hW0 0]
        exact hv_res_mem y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l t)
      (fun y hy hy_l t ↦ hWk_bdy L hL_tan (by omega) (K + 1) (fun _ ↦ by omega)
        (fun heq ↦ by omega) y (ball_subset_ball (hrad_anti _ _ (by
          rw [hL, Nat.add_mul, one_mul]; omega)).le hy) hy_l t)
      (fun y hy ↦ hφ_of_cd L (K + 1) y (ball_subset_ball (hrad_lt_r0 _).le hy))
      (fun y hy hy_l ↦ hWk_init L hL_tan (by omega) (K + 1) (fun _ ↦ by omega)
        (fun heq ↦ by omega) y (ball_subset_ball (hrad_anti _ _ (by
          rw [hL, Nat.add_mul, one_mul]; omega)).le hy) hy_l)
      hs
      (fun y hy hy_l t ↦ hWk_dx s [] (by simp) hs (by simp) 0 (fun _ ↦ by omega)
        (fun heq ↦ by omega) y (ball_subset_ball (by
          have hle : (s :: ([] : List (Fin n))).length * (2 * M + 1) + 0 ≤
              (m + 1) * (2 * M + 1) + K := by
            simp only [List.length_cons, List.length_nil, zero_add, one_mul, add_zero]
            have := Nat.mul_le_mul_right (2 * M + 1) (show 1 ≤ m + 1 by omega)
            omega
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact (congrArg (tangRad r_bdy) heq).symm.le
          · exact (hrad_anti _ _ hlt).le) hy) hy_l t)
      (fun l σ j hσ_tan y hy hy_l t ↦ hWk_dx s (List.ofFn σ)
        (fun q hq ↦ by rw [List.mem_ofFn] at hq; rcases hq with ⟨r, rfl⟩; exact hσ_tan r)
        hs (by simp; omega) j.val (fun _ ↦ by simp; omega) (fun _ ↦ by omega) y
        (ball_subset_ball (by
          have hle : (s :: List.ofFn σ).length * (2 * M + 1) + j.val ≤
              (m + 1) * (2 * M + 1) + K := by
            simp only [List.length_cons, List.length_ofFn]
            have hl : l.val + 1 ≤ m + 1 := by omega
            have hj : j.val ≤ K := by omega
            exact Nat.add_le_add (Nat.mul_le_mul_right _ hl) hj
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact (congrArg (tangRad r_bdy) heq).symm.le
          · exact (hrad_anti _ _ hlt).le) hy) hy_l t)
      (fun l σ hσ_tan y hy hy_l t ↦ hWk_dx s (List.ofFn σ)
        (fun q hq ↦ by rw [List.mem_ofFn] at hq; rcases hq with ⟨r, rfl⟩; exact hσ_tan r)
        hs (by simp; omega) (K + 1) (fun _ ↦ by simp; omega)
        (fun heq ↦ by simp at heq; omega) y
        (ball_subset_ball (hrad_anti _ _ (by
          simp only [List.length_cons, List.length_ofFn]
          have hl : l.val + 1 ≤ m := by omega
          have hml := Nat.mul_le_mul_right (2 * M + 1) hl
          simp only [Nat.add_mul, one_mul] at hml ⊢
          omega)).le hy) hy_l t)
    exact tangential_lowerPDEForcing_eq_on_halfBall (M := m) (K := K + 1) hn hF_cd W_k
      (fun L' hL'_t hL' j hj y hy' hy_l' t' ↦
        hWk_dt L' hL'_t (by omega) j
          (fun _ ↦ by
            have : L'.length + j ≤ m + K + 1 := by omega
            omega)
          (fun heq ↦ by omega)
          y (ball_subset_ball (by
            have hml := Nat.mul_le_mul_right (2 * M + 1) hL'
            have hmul : (m + 1) * (2 * M + 1) = m * (2 * M + 1) + (2 * M + 1) := by
              rw [Nat.add_mul, one_mul]
            have hj_le : j ≤ m + K + 1 := by omega
            have hle : L'.length * (2 * M + 1) + (j + 1) ≤ (m + 1) * (2 * M + 1) + K := by omega
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact (congrArg (tangRad r_bdy) heq).symm.le
            · exact (hrad_anti _ _ hlt).le) hy') hy_l' t')
      (fun L' hL'_t hL' j hj p hp y hy' hy_l' t' ↦
        hWk_dx p L' hL'_t hp (by simp; omega) j
          (fun _ ↦ by
            have : L'.length + j ≤ m + K + 1 := by omega
            simp only [List.length_cons]; omega)
          (fun heq ↦ by
            simp only [List.length_cons] at heq; omega)
          y (ball_subset_ball (by
            have hl : L'.length + 1 ≤ m := by omega
            have hml := Nat.mul_le_mul_right (2 * M + 1) hl
            have hmul : (m + 1) * (2 * M + 1) = m * (2 * M + 1) + (2 * M + 1) := by
              rw [Nat.add_mul, one_mul]
            have hj_le : j ≤ m + K + 1 := by omega
            have hle : (p :: L').length * (2 * M + 1) + j ≤ (m + 1) * (2 * M + 1) + K := by
              simp only [List.length_cons]; omega
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact (congrArg (tangRad r_bdy) heq).symm.le
            · exact (hrad_anti _ _ hlt).le) hy') hy_l' t')
      (fun y hy' hy_l' t' ↦ by
        rw [hWk_prev [] 1 (Nat.zero_le _), hWk_prev [] 0 (Nat.zero_le _),
          hW0 1, hW0 0, hv_res_succ 0 y (ball_subset_ball (hrad_lt_r0 _).le hy') hy_l' t']
        exact hv_res_pde y (ball_subset_ball (hrad_lt_r0 _).le hy') hy_l' t')
      L hL_tan hL.le (K + 1) (le_refl _) (fun _ ↦ by omega) y hy hy_l t
  choose W_new hW_new using fun
      (p : {s : Fin n // s ≠ lastIdx hn} ×
        {L : List (Fin n) // (∀ q ∈ L, q ≠ lastIdx hn) ∧ L.length = m}) ↦
    hbuild p.1.val p.2.val p.1.property p.2.property.1 p.2.property.2
  let W : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos := fun L k ↦
    if hL : L.length = m + 1 then
      if k = K + 1 then
        match L with
        | s :: L' =>
          if hs : s ≠ lastIdx hn then
            if hL' : ∀ q ∈ L', q ≠ lastIdx hn then
              W_new ⟨⟨s, hs⟩, ⟨L', hL',
                by simp only [List.length_cons, Nat.add_right_cancel_iff] at hL; exact hL⟩⟩
            else W_k L k
          else W_k L k
        | [] => W_k L k
      else W_k L k
    else W_k L k
  refine ⟨W, fun L k hL ↦ by dsimp only [W]; rw [dite_eq_right (by omega)]; exact hWk_prev L k hL,
    ?_, ?_, ?_, ?_⟩
  · intro i L hL_tan hi hlen k h1 h2 y hy hy_l t
    by_cases hmL : (i :: L).length ≤ m
    · have hL_ne' : L.length ≠ m + 1 := by simp at hmL; omega
      dsimp only [W]; simp only [show (i :: L).length ≠ m + 1 by omega, hL_ne', ↓reduceDIte]
      exact hWk_dx i L hL_tan hi hlen k h1 (fun heq ↦ by omega) y hy hy_l t
    · have heq_m1 : (i :: L).length = m + 1 := by omega
      have hL_m : L.length = m := by simp at heq_m1; omega
      have hk_le := h2 heq_m1
      by_cases hk_eq : k = K + 1
      · subst hk_eq
        dsimp only [W]
        rw [dite_eq_left heq_m1, ite_eq_left rfl, dite_eq_left hi, dite_eq_left hL_tan,
          dite_eq_right (by omega : L.length ≠ m + 1)]
        have hy' : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in := by
          simpa only [r_in, heq_m1, add_zero] using hy
        exact hW_new ⟨⟨i, hi⟩, ⟨L, hL_tan, hL_m⟩⟩ y (ball_subset_closedBall hy') hy_l t
      · have hL_ne' : L.length ≠ m + 1 := by omega
        dsimp only [W]; simp only [heq_m1, ↓reduceDIte, hk_eq, ↓reduceIte, hL_ne']
        exact hWk_dx i L hL_tan hi hlen k h1 (fun _ ↦ by omega) y hy hy_l t
  · intro L hL_tan hlen k h1 h2 y hy hy_l t
    by_cases hmL : L.length ≤ m
    · dsimp only [W]; simp only [show L.length ≠ m + 1 by omega, ↓reduceDIte]
      exact hWk_dt L hL_tan hlen k h1 (fun heq ↦ by omega) y hy hy_l t
    · have heq_m1 : L.length = m + 1 := by omega
      rcases L with _ | ⟨s, L'⟩
      · simp at heq_m1
      · have hs : s ≠ lastIdx hn := hL_tan s (by simp)
        have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
        have hL' : L'.length = m := by simp at heq_m1; omega
        have hk_lt := h2 heq_m1
        by_cases hk_eq : k = K
        · subst k
          have heq_r : tangRad r_bdy ((s :: L').length * (2 * M + 1) + (K + 1)) = r_in := by
            simp [r_in, heq_m1]
          have hy_in : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in := by rwa [← heq_r]
          have hf_cont : ContinuousOn (fun z ↦ W (s :: L') (K + 1) (slabMk z t))
              (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) :=
            ((valueL (W (s :: L') (K + 1))).continuous.comp
              (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).continuousOn
          have hg_cont : ContinuousOn (fun z ↦ timeDerivL (W (s :: L') K) (slabMk z t))
              (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) :=
            ((timeDerivL (W (s :: L') K)).continuous.comp
              (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).continuousOn
          refine halfBall_eq_of_open_eq hn hf_cont hg_cont (fun z hz hz_pos ↦ ?_) y hy_in hy_l
          have hdx1 : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in,
              0 ≤ w (lastIdx hn) → ∀ s' : Icc (0 : ℝ) τ_bdy,
                W (s :: L') (K + 1) (slabMk w s') =
                  spatialFDerivL (W_k L' (K + 1)) (slabMk w s')
                    (EuclideanSpace.single s 1) := fun w hw hw_l s' ↦ by
            dsimp only [W]
            rw [dite_eq_left heq_m1, ite_eq_left rfl, dite_eq_left hs, dite_eq_left hL'_tan]
            exact hW_new ⟨⟨s, hs⟩, ⟨L', hL'_tan, hL'⟩⟩ w (ball_subset_closedBall hw) hw_l s'
          have hdx0 : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in,
              0 ≤ w (lastIdx hn) → ∀ s' : Icc (0 : ℝ) τ_bdy,
                W (s :: L') K (slabMk w s') =
                  spatialFDerivL (W_k L' K) (slabMk w s')
                    (EuclideanSpace.single s 1) := fun w hw hw_l s' ↦ by
            have hk_ne : K ≠ K + 1 := by omega
            dsimp only [W]; simp only [heq_m1, ↓reduceDIte, hk_ne, ↓reduceIte]
            exact hWk_dx s L' hL'_tan hs hlen K (fun _ ↦ by omega) (fun _ ↦ by omega) w
              (ball_subset_ball (hrad_anti _ _ (by rw [heq_m1]; omega)).le hw) hw_l s'
          have hdt' : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in ∩ {u | 0 < u (lastIdx hn)},
              ∀ s' : Icc (0 : ℝ) τ_bdy,
                W_k L' (K + 1) (slabMk w s') = timeDerivL (W_k L' K) (slabMk w s') :=
            fun w hw s' ↦ hWk_dt L' hL'_tan (by omega) K (fun _ ↦ by omega)
              (fun heq ↦ by omega) w
              (ball_subset_ball (hrad_anti _ _ (by
                simp only [hL', Nat.add_mul, one_mul]; omega)).le hw.1) hw.2.le s'
          have hU_op : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) r_in ∩
              {u | 0 < u (lastIdx hn)}) :=
            isOpen_ball.inter
              (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
          have hcomm := timeDeriv_jet_comm_open hU_op hdt' z ⟨hz, hz_pos⟩ t
          have hev_t : timeExtension hτ_bdy_pos.le (valueL (W (s :: L') K)) z =
              fun r ↦ timeExtension hτ_bdy_pos.le (spatialFDerivL (W_k L' K)) z r
                (EuclideanSpace.single s 1) := funext fun r ↦ by
            rw [timeExtension_def, timeExtension_def]
            dsimp only
            exact hdx0 z hz hz_pos.le _
          have hd_L : HasDerivWithinAt
              (fun r ↦ timeExtension hτ_bdy_pos.le (spatialFDerivL (W_k L' K)) z r
                (EuclideanSpace.single s 1))
              (timeDerivL (W (s :: L') K) (slabMk z t)) (Icc 0 τ_bdy) t.val :=
            ((W (s :: L') K).hasTimeDerivWithinAt z t).congr_of_eventuallyEq
              (Eventually.of_forall (congrFun hev_t.symm)) (congrFun hev_t.symm t.val)
          have hd_R : HasDerivWithinAt
              (fun r ↦ timeExtension hτ_bdy_pos.le (spatialFDerivL (W_k L' K)) z r
                (EuclideanSpace.single s 1))
              (spatialFDerivL (W_k L' (K + 1)) (slabMk z t) (EuclideanSpace.single s 1))
              (Icc 0 τ_bdy) t.val := by
            simpa [Function.comp_def] using
              ((ContinuousLinearMap.apply ℝ ℝ
                (EuclideanSpace.single s 1)).hasFDerivAt.comp_hasDerivWithinAt t.val hcomm.2.1)
          rw [hdx1 z hz hz_pos.le t]
          exact (hd_R.derivWithin (uniqueDiffOn_Icc hτ_bdy_pos _ t.property)).symm.trans
            (hd_L.derivWithin (uniqueDiffOn_Icc hτ_bdy_pos _ t.property))
        · have hk_ne : k ≠ K + 1 := by omega
          have hk1_ne : k + 1 ≠ K + 1 := by omega
          dsimp only [W]; simp only [heq_m1, ↓reduceDIte, hk_ne, hk1_ne, ↓reduceIte]
          exact hWk_dt (s :: L') hL_tan hlen k h1 (fun _ ↦ by omega) y hy hy_l t
  · intro L hL_tan hlen k h1 h2 y hy hy_l t
    by_cases hmL : L.length ≤ m
    · dsimp only [W]; simp only [show L.length ≠ m + 1 by omega, ↓reduceDIte]
      exact hWk_bdy L hL_tan hlen k h1 (fun heq ↦ by omega) y hy hy_l t
    · have heq_m1 : L.length = m + 1 := by omega
      rcases L with _ | ⟨s, L'⟩
      · simp at heq_m1
      · have hs : s ≠ lastIdx hn := hL_tan s (by simp)
        have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
        have hL' : L'.length = m := by simp at heq_m1; omega
        by_cases hk_eq : k = K + 1
        · subst hk_eq
          dsimp only [W]
          rw [dite_eq_left heq_m1, ite_eq_left rfl, dite_eq_left hs, dite_eq_left hL'_tan]
          have hy' : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in := by
            simpa only [r_in, heq_m1] using hy
          rw [hW_new ⟨⟨s, hs⟩, ⟨L', hL'_tan, hL'⟩⟩ y (ball_subset_closedBall hy') hy_l.ge t]
          refine deriv_tangential_zero_of_bdy hn (W_k L' (K + 1)) (fun z hz hz_l s' ↦ ?_)
            hs hy' hy_l t
          exact hWk_bdy L' hL'_tan (by omega) (K + 1) (fun _ ↦ by omega)
            (fun heq ↦ by omega) z
            (ball_subset_ball (hrad_anti _ _ (by
              simp only [hL', Nat.add_mul, one_mul]; omega)).le hz) hz_l s'
        · dsimp only [W]; simp only [heq_m1, ↓reduceDIte, hk_eq, ↓reduceIte]
          exact hWk_bdy (s :: L') hL_tan hlen k h1 (fun _ ↦ by omega) y hy hy_l t
  · intro L hL_tan hlen k h1 h2 y hy hy_l
    by_cases hmL : L.length ≤ m
    · dsimp only [W]; simp only [show L.length ≠ m + 1 by omega, ↓reduceDIte]
      exact hWk_init L hL_tan hlen k h1 (fun heq ↦ by omega) y hy hy_l
    · have heq_m1 : L.length = m + 1 := by omega
      rcases L with _ | ⟨s, L'⟩
      · simp at heq_m1
      · have hs : s ≠ lastIdx hn := hL_tan s (by simp)
        have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
        have hL' : L'.length = m := by simp at heq_m1; omega
        by_cases hk_eq : k = K + 1
        · subst hk_eq
          have hr_in' : tangRad r_bdy ((s :: L').length * (2 * M + 1) + (K + 1)) = r_in := by
            simp [r_in, heq_m1]
          have hy_in : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in := by rwa [← hr_in']
          have hf_cont : ContinuousOn (fun z ↦ W (s :: L') (K + 1) (slabMk z t0))
              (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) :=
            ((valueL (W (s :: L') (K + 1))).continuous.comp
              (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).continuousOn
          have hg_cont : ContinuousOn (φ_of (s :: L') (K + 1))
              (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) := fun z hz ↦
            (hφ_of_cd (s :: L') (K + 1) z (ball_subset_ball
              (hrad_lt_r0 _).le hz)).continuousAt.continuousWithinAt
          refine halfBall_eq_of_open_eq hn hf_cont hg_cont (fun z hz hz_pos ↦ ?_) y hy_in hy_l
          dsimp only [W]
          rw [dite_eq_left heq_m1, ite_eq_left rfl, dite_eq_left hs, dite_eq_left hL'_tan]
          rw [hW_new ⟨⟨s, hs⟩, ⟨L', hL'_tan, hL'⟩⟩ z (ball_subset_closedBall hz) hz_pos.le t0]
          have hU_op : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) r_in ∩
              {w | 0 < w (lastIdx hn)}) :=
            isOpen_ball.inter
              (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
          have hev : (fun w ↦ W_k L' (K + 1) (slabMk w t0)) =ᶠ[𝓝 z] φ_of L' (K + 1) :=
            Filter.eventually_of_mem (hU_op.mem_nhds ⟨hz, hz_pos⟩) fun w hw ↦
              hWk_init L' hL'_tan (by omega) (K + 1) (fun _ ↦ by omega)
                (fun heq ↦ by omega) w
                (ball_subset_ball (hrad_anti _ _ (by
                  simp only [hL', Nat.add_mul, one_mul]; omega)).le hw.1)
                hw.2.le
          rw [← ((W_k L' (K + 1)).hasSpatialFDerivAt t0 z).fderiv, hev.fderiv_eq]
          exact hφ_deriv s L' (K + 1) z
        · dsimp only [W]; simp only [heq_m1, ↓reduceDIte, hk_eq, ↓reduceIte]
          exact hWk_init (s :: L') hL_tan hlen k h1 (fun _ ↦ by omega) y hy hy_l

private lemma boundary_tangential_box_exists {n : ℕ} (hn : 0 < n)
    {F_ext : BootJetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    {M₁ M₂ : ℝ} (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hF_bd_dir : ∀ v q : BootJetSpace n, |fderiv ℝ F_ext q v| ≤ M₁ * ‖v‖)
    (hF_lip_dir : ∀ v q₁ q₂ : BootJetSpace n,
      |fderiv ℝ F_ext q₁ v - fderiv ℝ F_ext q₂ v| ≤ M₂ * ‖v‖ * dist q₁ q₂)
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁) (hδ_par : 0 < δ_par)
    {K_tube : Set (BootJetSpace n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : BootJetSpace n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {C_hs : ℝ} (hChs_pos : 0 < C_hs)
    (hsolve : ∀ {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUniformlyParabolicMatrix (lam₁ / 2) (2 * Lam₁) A →
        ∀ (f : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ') ℝ),
          (∀ y, y (lastIdx hn) = 0 → f (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) →
          ∃ v : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ',
            (∀ y, v (slabMk y ⟨0, left_mem_Icc.mpr hτ'.le⟩) = 0) ∧
            (∀ y, y (lastIdx hn) = 0 → ∀ t : Icc (0 : ℝ) τ', v (slabMk y t) = 0) ∧
            (∀ y, 0 ≤ y (lastIdx hn) → ∀ t : Icc (0 : ℝ) τ',
              timeDerivL v (slabMk y t) -
                ∑ i, ∑ j, A i j * spatialSecondFDerivL v (slabMk y t)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = f (slabMk y t)) ∧
            ‖v‖ ≤ C_hs * ‖f‖)
    {r₀ r_bdy τ_bdy δ_fr : ℝ} (hr_bdy_pos : 0 < r_bdy) (hr_bdy_lt_r0 : r_bdy < r₀)
    (hτ_bdy_pos : 0 < τ_bdy) (hτ_bdy_le1 : τ_bdy ≤ 1) (hδ_fr_pos : 0 < δ_fr)
    (ζ₀ : HolderSpace (1 / 2 : ℝ≥0) (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy) ℝ)
    (hζ_le : ∀ p, ‖ζ₀ p‖ ≤ 1)
    (hζ_supp : ∀ p, p.val.space ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) → ζ₀ p = 0)
    (hζ_one : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_bdy,
      ∀ t : Icc (0 : ℝ) τ_bdy, ζ₀ (slabMk x t) = 1)
    (v_res : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos)
    (hsmall : C_hs * (n : ℝ) ^ 2 *
      (δ_fr * (1 + (nnHolderNorm (1 / 2 : ℝ≥0) (ζ₀ : _ → _) : ℝ) * τ_bdy ^ (1 / 4 : ℝ)) +
        tangFrozenMa n M₁ M₂ ‖v_res 0‖ * τ_bdy ^ (1 / 4 : ℝ)) ≤ 1 / 2)
    (ha_osc : ∀ (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
        (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy) ℝ),
      (∀ i j, ‖a i j‖ ≤ tangFrozenMa n M₁ M₂ ‖v_res 0‖) →
      ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy),
        p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) →
        ‖a i j p - a i j (slabMk 0 ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩)‖ ≤ δ_fr)
    (hv_res_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, bootJetOf (v_res 0) y t ∈ K_tube)
    (hv_res_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, timeDerivL (v_res 0) (slabMk y t) =
        F_ext (bootJetOf (v_res 0) y t))
    (hv_res_succ : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, v_res (k + 1) (slabMk y t) = timeDerivL (v_res k) (slabMk y t))
    (hv_res_bdy : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, y (lastIdx hn) = 0 →
      ∀ t : Icc (0 : ℝ) τ_bdy, v_res k (slabMk y t) = 0)
    (φ_of : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ_of_cd : ∀ L k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀,
      ContDiffAt ℝ ∞ (φ_of L k) y)
    (hφ_deriv : ∀ (s : Fin n) L k y,
      fderiv ℝ (φ_of L k) y (EuclideanSpace.single s 1) = φ_of (s :: L) k y)
    (hv_res_init : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      v_res k (slabMk y ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩) = φ_of [] k y)
    (M : ℕ) :
    ∀ m ≤ M, ∃ W : List (Fin n) → ℕ →
        ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos,
      tangBoxProp hn r_bdy hτ_bdy_pos v_res φ_of M m W := by
  have hrad_lt_r0 : ∀ s, tangRad r_bdy s < r₀ :=
    fun s ↦ (tangRad_le hr_bdy_pos s).trans_lt hr_bdy_lt_r0
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun _ k ↦ v_res k, fun _ ↦ rfl, fun i L _ _ hlen ↦ by simp at hlen, ?_, ?_, ?_⟩
    · intro L _ hlen k _ y hy hy_l t
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)]
      exact hv_res_succ k y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l t
    · intro L _ hlen k _ y hy hy_l t
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)]
      exact hv_res_bdy k y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l t
    · intro L _ hlen k _ y hy hy_l
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)]
      exact hv_res_init k y (ball_subset_ball (hrad_lt_r0 _).le hy) hy_l
  | succ m ih =>
    obtain ⟨W_prev, hW_prev⟩ := ih (Nat.le_of_succ_le hm)
    have hW0 := hW_prev.1
    have hstep_k : ∀ K : ℕ, K ≤ 2 * M - (m + 1) →
        ∃ W : List (Fin n) → ℕ →
            ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos,
          tangStepProp hn r_bdy hτ_bdy_pos W_prev φ_of M m K W := by
      intro K
      induction K with
      | zero =>
        intro _
        exact boundary_tangential_box_succ_zero hn hF_cd hF_cs hM₁_nn hM₂_nn hF_bd_dir
          hF_lip_dir hlam₁ hLam₁ hδ_par hK_par hpar_thick hChs_pos hsolve hr_bdy_pos
          hr_bdy_lt_r0 hτ_bdy_pos hτ_bdy_le1 hδ_fr_pos ζ₀ hζ_le hζ_supp hζ_one v_res hsmall
          ha_osc hv_res_mem hv_res_pde hv_res_succ hv_res_bdy φ_of hφ_of_cd hφ_deriv
          hv_res_init hm W_prev hW_prev
      | succ K ihK =>
        intro hK
        obtain ⟨W_k, hW_k⟩ := ihK (Nat.le_of_succ_le hK)
        exact boundary_tangential_box_succ_step hn hF_cd hF_cs hM₁_nn hM₂_nn hF_bd_dir
          hF_lip_dir hlam₁ hLam₁ hK_par hChs_pos hsolve hr_bdy_pos hr_bdy_lt_r0 hτ_bdy_pos
          hτ_bdy_le1 hδ_fr_pos ζ₀ hζ_le hζ_supp hζ_one v_res hsmall ha_osc hv_res_mem
          hv_res_pde hv_res_succ φ_of hφ_of_cd hφ_deriv hm hK W_prev hW0 W_k hW_k
    obtain ⟨W_fin, hWfin_prev, hWfin_dx, hWfin_dt, hWfin_bdy, hWfin_init⟩ :=
      hstep_k (2 * M - (m + 1)) (le_refl _)
    refine ⟨W_fin, fun k ↦ (hWfin_prev [] k (Nat.zero_le _)).trans (hW0 k), ?_, ?_, ?_, ?_⟩
    · intro i L hL_tan hi hlen k hk y hy hy_l t
      exact hWfin_dx i L hL_tan hi hlen k (fun _ ↦ by omega) (fun heq ↦ by rw [← heq]; exact hk)
        y hy hy_l t
    · intro L hL_tan hlen k hk y hy hy_l t
      exact hWfin_dt L hL_tan hlen k (fun _ ↦ by omega) (fun heq ↦ by rw [← heq]; exact hk)
        y hy hy_l t
    · intro L hL_tan hlen k hk y hy hy_l t
      exact hWfin_bdy L hL_tan hlen k (fun _ ↦ by omega) (fun heq ↦ by rw [← heq]; exact hk)
        y hy hy_l t
    · intro L hL_tan hlen k hk y hy hy_l
      exact hWfin_init L hL_tan hlen k (fun _ ↦ by omega) (fun heq ↦ by rw [← heq]; exact hk)
        y hy hy_l

/-- **All-order tangential spatial-temporal bootstrap on half-balls**:
Given a hierarchy `v : ℕ → ParabolicC2HolderSpace (1 / 2)` solving an autonomous smooth uniformly
parabolic PDE on `ball 0 r₀ ∩ {0 ≤ y (lastIdx hn)} × [0, τ]` with `v (k + 1) = ∂_t (v k)`,
homogeneous Dirichlet trace along `{y (lastIdx hn) = 0}`, and `C^∞` initial slices on `ball 0 r₀`,
produces a shrunk radius `0 < r_tan ≤ r₀ / 8`, time `0 < τ_bdy ≤ min τ 1`, and a family
`W_tan L k : ParabolicC2HolderSpace (1 / 2)` on `[0, τ_bdy]` closed under all tangential spatial
derivatives (`s ≠ lastIdx hn`) and time derivatives (`∂_t`) on
`(ball 0 r_tan ∩ {0 ≤ y (lastIdx hn)}) × [0, τ_bdy]`. -/
theorem boundary_tangential_bootstrap {n : ℕ} (hn : 0 < n)
    {F_ext : BootJetSpace n → ℝ} (hF_cd : ContDiff ℝ ∞ F_ext) (hF_cs : HasCompactSupport F_ext)
    {lam₁ Lam₁ δ_par : ℝ} (hlam₁ : 0 < lam₁) (hLam₁ : lam₁ ≤ Lam₁) (hδ_par : 0 < δ_par)
    {K_tube : Set (BootJetSpace n)}
    (hK_par : ∀ q ∈ K_tube, IsUniformlyParabolicMatrix lam₁ Lam₁
      (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2))
    (hpar_thick : ∀ q₀ ∈ K_tube, ∀ q : BootJetSpace n, dist q q₀ ≤ δ_par →
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        (lam₁ / 2) * ‖ξ‖ ^ 2 ≤
          (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ∧
        (matrixPartialDeriv (fun R ↦ F_ext (q.1, q.2.1, q.2.2.1, R)) q.2.2.2).toQuadraticForm' ξ ≤
          (2 * Lam₁) * ‖ξ‖ ^ 2)
    {τ : ℝ} (hτ : 0 < τ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (v : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hv_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, bootJetOf (v 0) y t ∈ K_tube)
    (hv_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, timeDerivL (v 0) (slabMk y t) = F_ext (bootJetOf (v 0) y t))
    (hv_succ : ∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ, v (k + 1) (slabMk y t) = timeDerivL (v k) (slabMk y t))
    (hv_bdy : ∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, y (lastIdx hn) = 0 →
      ∀ t : Icc (0 : ℝ) τ, v k (slabMk y t) = 0)
    (φ_init : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ_cd : ∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, ContDiffAt ℝ ∞ (φ_init k) y)
    (hv_init : ∀ k : ℕ, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      v k (slabMk y ⟨0, left_mem_Icc.mpr hτ.le⟩) = φ_init k y) :
    ∃ (r_tan τ_bdy : ℝ), 0 < r_tan ∧ ∃ (hτ_bdy : 0 < τ_bdy) (hτ_le : τ_bdy ≤ τ),
      r_tan ≤ r₀ / 8 ∧ τ_bdy ≤ 1 ∧
      ∃ W_tan : List (Fin n) → ℕ →
          ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy,
        (∀ k, ∀ y (t : Icc (0 : ℝ) τ_bdy),
          W_tan [] k (slabMk y t) =
            v k (slabMk y ⟨t.val, t.property.1, t.property.2.trans hτ_le⟩)) ∧
        (∀ (L : List (Fin n)) (s : Fin n) (k : ℕ),
          (∀ q ∈ L, q ≠ lastIdx hn) → s ≠ lastIdx hn →
          ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_tan, 0 ≤ y (lastIdx hn) →
          ∀ t : Icc (0 : ℝ) τ_bdy,
            W_tan (s :: L) k (slabMk y t) =
              spatialFDerivL (W_tan L k) (slabMk y t) (EuclideanSpace.single s 1)) ∧
        (∀ (L : List (Fin n)) (k : ℕ),
          (∀ q ∈ L, q ≠ lastIdx hn) →
          ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_tan, 0 ≤ y (lastIdx hn) →
          ∀ t : Icc (0 : ℝ) τ_bdy,
            W_tan L (k + 1) (slabMk y t) = timeDerivL (W_tan L k) (slabMk y t)) ∧
        (∀ (L : List (Fin n)) (k : ℕ),
          (∀ q ∈ L, q ≠ lastIdx hn) →
          ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_tan, y (lastIdx hn) = 0 →
          ∀ t : Icc (0 : ℝ) τ_bdy, W_tan L k (slabMk y t) = 0) := by
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hF_bd_dir, hF_lip_dir⟩ :=
    exists_fderiv_global_bounds_bootJet hF_cd hF_cs
  obtain ⟨C_hs, hChs_pos, hsolve⟩ := exists_halfSpace_dirichlet_const (n := n) hn
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
    (lam := lam₁ / 2) (Lam := 2 * Lam₁)
    (half_pos hlam₁) (by linarith only [hlam₁, hLam₁])
  let M_a : ℝ := tangFrozenMa n M₁ M₂ ‖v 0‖
  have hMa_nn : 0 ≤ M_a := tangFrozenMa_nonneg hM₁_nn
  obtain ⟨r_bdy, τ_bdy, δ_fr, _, _, hr_bdy_pos, hr_bdy_max, hτ_bdy_pos, hτ_bdy_min,
      hδ_fr_pos, -, -, -, -, -, -, hζ_all⟩ :=
    PaperLib.Analysis.PDE.exists_halfSpace_frozen_params (n := n)
      (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      hτ hr₀ hChs_pos hMa_nn
  have hτ_bdy_le : τ_bdy ≤ τ := hτ_bdy_min.trans (min_le_left _ _)
  have hτ_bdy_le1 : τ_bdy ≤ 1 := hτ_bdy_min.trans (min_le_right _ _)
  have hr_bdy_lt_r0 : r_bdy < r₀ := by linarith
  obtain ⟨ζ₀, _, hζ_le, hζ_supp, hζ_one, _, hsmall_Ma, ha_osc_Ma⟩ := hζ_all hτ_bdy_pos le_rfl
  let v_res : ℕ → ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos :=
    fun k ↦ restrictL le_rfl hτ_bdy_le hτ_bdy_pos (v k)
  have hv_res_norm : ‖v_res 0‖ ≤ ‖v 0‖ := by
    obtain ⟨r, hr_def⟩ :
        ∃ r : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos,
          r = restrictL le_rfl hτ_bdy_le hτ_bdy_pos (v 0) := ⟨_, rfl⟩
    have h1 := norm_restrictL_le (α := (1 / 2 : ℝ≥0)) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
      (hab := hτ) le_rfl hτ_bdy_le hτ_bdy_pos (v 0)
    rw [← hr_def, ParabolicC2HolderSpace.norm_eq r,
      ParabolicC2HolderSpace.norm_eq (v 0)] at h1
    dsimp only [v_res]
    rw [← hr_def, ParabolicC2HolderSpace.norm_eq r, ParabolicC2HolderSpace.norm_eq (v 0)]
    exact h1
  have hMa_res : tangFrozenMa n M₁ M₂ ‖v_res 0‖ ≤ M_a := by
    exact tangFrozenMa_mono hM₂_nn hv_res_norm
  have hsmall : C_hs * (n : ℝ) ^ 2 *
      (δ_fr * (1 + (nnHolderNorm (1 / 2 : ℝ≥0) (ζ₀ : _ → _) : ℝ) * τ_bdy ^ (1 / 4 : ℝ)) +
        tangFrozenMa n M₁ M₂ ‖v_res 0‖ * τ_bdy ^ (1 / 4 : ℝ)) ≤ 1 / 2 := by
    have hmul : tangFrozenMa n M₁ M₂ ‖v_res 0‖ * τ_bdy ^ (1 / 4 : ℝ) ≤
        M_a * τ_bdy ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hMa_res (Real.rpow_nonneg hτ_bdy_pos.le _)
    have hadd : C_hs * (n : ℝ) ^ 2 *
        (δ_fr * (1 + (nnHolderNorm (1 / 2 : ℝ≥0) (ζ₀ : _ → _) : ℝ) * τ_bdy ^ (1 / 4 : ℝ)) +
          tangFrozenMa n M₁ M₂ ‖v_res 0‖ * τ_bdy ^ (1 / 4 : ℝ)) ≤
        C_hs * (n : ℝ) ^ 2 *
          (δ_fr * (1 + (nnHolderNorm (1 / 2 : ℝ≥0) (ζ₀ : _ → _) : ℝ) * τ_bdy ^ (1 / 4 : ℝ)) +
            M_a * τ_bdy ^ (1 / 4 : ℝ)) := by
      gcongr
    exact hadd.trans (by
      rw [show ((1 / 2 : ℝ≥0) : ℝ) / 2 = 1 / 4 by norm_num] at hsmall_Ma
      exact hsmall_Ma)
  have ha_osc : ∀ (a : Fin n → Fin n → HolderSpace (1 / 2 : ℝ≥0)
      (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy) ℝ),
      (∀ i j, ‖a i j‖ ≤ tangFrozenMa n M₁ M₂ ‖v_res 0‖) →
      ∀ i j (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ_bdy),
        p.val.space ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * r_bdy) →
        ‖a i j p - a i j (slabMk 0 ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩)‖ ≤ δ_fr :=
    fun a ha_n i j p hp ↦ ha_osc_Ma a (fun i' j' ↦ (ha_n i' j').trans hMa_res) i j p hp
  let φ_of : List (Fin n) → ℕ → EuclideanSpace ℝ (Fin n) → ℝ := tangInitSlice φ_init
  have hφ_of_cd : ∀ L k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀,
      ContDiffAt ℝ ∞ (φ_of L k) y := by
    intro L
    induction L with
    | nil => exact fun k y hy ↦ hφ_cd k y hy
    | cons s L' ih =>
      intro k y hy
      exact ((ih k y hy).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  let t0 : Icc (0 : ℝ) τ_bdy := ⟨0, left_mem_Icc.mpr hτ_bdy_pos.le⟩
  have hv_res_mem : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, bootJetOf (v_res 0) y t ∈ K_tube := fun y hy hy_l t ↦ by
    rw [bootJetOf_restrictL]; exact hv_mem y hy hy_l _
  have hv_res_pde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, timeDerivL (v_res 0) (slabMk y t) =
        F_ext (bootJetOf (v_res 0) y t) := fun y hy hy_l t ↦ by
    rw [bootJetOf_restrictL]; dsimp only [v_res]; rw [timeDerivL_restrictL, inclusion_slabMk]
    exact hv_pde y hy hy_l _
  have hv_res_succ : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, v_res (k + 1) (slabMk y t) =
        timeDerivL (v_res k) (slabMk y t) := fun k y hy hy_l t ↦ by
    dsimp only [v_res]; rw [restrictL_apply, timeDerivL_restrictL, inclusion_slabMk]
    exact hv_succ k y hy hy_l _
  have hv_res_bdy : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, y (lastIdx hn) = 0 →
      ∀ t : Icc (0 : ℝ) τ_bdy, v_res k (slabMk y t) = 0 := fun k y hy hy_l t ↦ by
    dsimp only [v_res]; rw [restrictL_apply, inclusion_slabMk]
    exact hv_bdy k y hy hy_l _
  have hv_res_init : ∀ k, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, 0 ≤ y (lastIdx hn) →
      v_res k (slabMk y t0) = φ_of [] k y := fun k y hy hy_l ↦ by
    dsimp only [v_res, φ_of, tangInitSlice]; rw [restrictL_apply, inclusion_slabMk]
    exact hv_init k y hy hy_l
  have hrad_half : ∀ s, r_bdy / 2 < tangRad r_bdy s := half_lt_tangRad hr_bdy_pos
  have hbox_ex : ∀ M : ℕ, ∀ m ≤ M, ∃ W : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos,
      tangBoxProp hn r_bdy hτ_bdy_pos v_res φ_of M m W :=
    boundary_tangential_box_exists hn hF_cd hF_cs hM₁_nn hM₂_nn hF_bd_dir hF_lip_dir hlam₁ hLam₁
      hδ_par hK_par hpar_thick hChs_pos hsolve hr_bdy_pos hr_bdy_lt_r0 hτ_bdy_pos hτ_bdy_le1
      hδ_fr_pos ζ₀ hζ_le hζ_supp hζ_one v_res hsmall ha_osc hv_res_mem hv_res_pde hv_res_succ
      hv_res_bdy φ_of hφ_of_cd (fun _ _ _ _ ↦ rfl) hv_res_init
  choose W_of hW_of using fun M : ℕ ↦ hbox_ex (max 1 M) (max 1 M) (le_refl _)
  have huniq : ∀ (M₁ M₂ : ℕ) (L : List (Fin n)) (k : ℕ),
      (∀ q ∈ L, q ≠ lastIdx hn) → L.length + k ≤ M₁ → L.length + k ≤ M₂ →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r_bdy / 2), 0 ≤ y (lastIdx hn) →
      ∀ t : Icc (0 : ℝ) τ_bdy, W_of M₁ L k (slabMk y t) = W_of M₂ L k (slabMk y t) := by
    intro M₁ M₂ L
    induction L with
    | nil =>
      intro k _ _ _ y _ _ t
      rw [(hW_of M₁).1 k, (hW_of M₂).1 k]
    | cons i L' ih =>
      intro k hL_tan h1 h2 y hy hy_l t
      have hi : i ≠ lastIdx hn := hL_tan i (by simp)
      have hL'_tan : ∀ q ∈ L', q ≠ lastIdx hn := fun q hq ↦ hL_tan q (by simp [hq])
      have hM₁_le : (i :: L').length ≤ max 1 M₁ := by
        simp only [List.length_cons] at h1 ⊢; omega
      have hk₁_le : k ≤ 2 * max 1 M₁ - (i :: L').length := by
        simp only [List.length_cons] at h1 ⊢; omega
      have hM₂_le : (i :: L').length ≤ max 1 M₂ := by
        simp only [List.length_cons] at h2 ⊢; omega
      have hk₂_le : k ≤ 2 * max 1 M₂ - (i :: L').length := by
        simp only [List.length_cons] at h2 ⊢; omega
      have hf_cont : ContinuousOn (fun z ↦ W_of M₁ (i :: L') k (slabMk z t))
          (ball (0 : EuclideanSpace ℝ (Fin n)) (r_bdy / 2)) :=
        ((valueL (W_of M₁ (i :: L') k)).continuous.comp
          (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).continuousOn
      have hg_cont : ContinuousOn (fun z ↦ W_of M₂ (i :: L') k (slabMk z t))
          (ball (0 : EuclideanSpace ℝ (Fin n)) (r_bdy / 2)) :=
        ((valueL (W_of M₂ (i :: L') k)).continuous.comp
          (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).continuousOn
      refine halfBall_eq_of_open_eq hn hf_cont hg_cont (fun z hz hz_pos ↦ ?_) y hy hy_l
      have hz₁ := ball_subset_ball (hrad_half ((i :: L').length * (2 * max 1 M₁ + 1) + k)).le hz
      have hz₂ := ball_subset_ball (hrad_half ((i :: L').length * (2 * max 1 M₂ + 1) + k)).le hz
      rw [(hW_of M₁).2.1 i L' hL'_tan hi hM₁_le k hk₁_le z hz₁ hz_pos.le t,
        (hW_of M₂).2.1 i L' hL'_tan hi hM₂_le k hk₂_le z hz₂ hz_pos.le t]
      have hU_op : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) (r_bdy / 2) ∩
          {w | 0 < w (lastIdx hn)}) :=
        isOpen_ball.inter
          (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
      have hev : (fun w ↦ W_of M₁ L' k (slabMk w t)) =ᶠ[𝓝 z]
          fun w ↦ W_of M₂ L' k (slabMk w t) :=
        Filter.eventually_of_mem (hU_op.mem_nhds ⟨hz, hz_pos⟩) fun w hw ↦
          ih k hL'_tan (by simp only [List.length_cons] at h1; omega)
            (by simp only [List.length_cons] at h2; omega) w hw.1 hw.2.le t
      rw [← ((W_of M₁ L' k).hasSpatialFDerivAt t z).fderiv,
        ← ((W_of M₂ L' k).hasSpatialFDerivAt t z).fderiv, hev.fderiv_eq]
  let W_tan : List (Fin n) → ℕ →
      ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hτ_bdy_pos :=
    fun L k ↦ W_of (L.length + k + 1) L k
  refine ⟨r_bdy / 2, τ_bdy, half_pos hr_bdy_pos, hτ_bdy_pos, hτ_bdy_le, by linarith,
    hτ_bdy_le1, W_tan, ?_, ?_, ?_, ?_⟩
  · intro k y t
    dsimp only [W_tan]
    rw [(hW_of ([].length + k + 1)).1 k]
    dsimp only [v_res]; rw [restrictL_apply, inclusion_slabMk]
  · intro L s k hL_tan hs y hy hy_l t
    let M₁ := L.length + k + 1
    let M₂ := (s :: L).length + k + 1
    have hM₂_le : (s :: L).length ≤ max 1 M₂ := by simp only [M₂, List.length_cons]; omega
    have hk₂_le : k ≤ 2 * max 1 M₂ - (s :: L).length := by
      simp only [M₂, List.length_cons]; omega
    have hf_cont : ContinuousOn (fun z ↦ W_tan (s :: L) k (slabMk z t))
        (ball (0 : EuclideanSpace ℝ (Fin n)) (r_bdy / 2)) :=
      ((valueL (W_tan (s :: L) k)).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))).continuousOn
    have hg_cont : ContinuousOn
        (fun z ↦ spatialFDerivL (W_tan L k) (slabMk z t) (EuclideanSpace.single s 1))
        (ball (0 : EuclideanSpace ℝ (Fin n)) (r_bdy / 2)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single s 1)).continuous.comp
        ((spatialFDerivL (W_tan L k)).continuous.comp
          (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))).continuousOn
    refine halfBall_eq_of_open_eq hn hf_cont hg_cont (fun z hz hz_pos ↦ ?_) y hy hy_l
    have hU_op : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) (r_bdy / 2) ∩
        {w | 0 < w (lastIdx hn)}) :=
      isOpen_ball.inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (lastIdx hn)).continuous)
    have hev : (fun w ↦ W_of M₁ L k (slabMk w t)) =ᶠ[𝓝 z]
        fun w ↦ W_of M₂ L k (slabMk w t) :=
      Filter.eventually_of_mem (hU_op.mem_nhds ⟨hz, hz_pos⟩) fun w hw ↦
        huniq M₁ M₂ L k hL_tan (by simp only [M₁]; omega)
          (by simp only [M₂, List.length_cons]; omega) w hw.1 hw.2.le t
    dsimp only [W_tan]
    rw [← ((W_of M₁ L k).hasSpatialFDerivAt t z).fderiv, hev.fderiv_eq,
      ((W_of M₂ L k).hasSpatialFDerivAt t z).fderiv]
    exact (hW_of M₂).2.1 s L hL_tan hs hM₂_le k hk₂_le z
      (ball_subset_ball (hrad_half ((s :: L).length * (2 * max 1 M₂ + 1) + k)).le hz)
      hz_pos.le t
  · intro L k hL_tan y hy hy_l t
    let M₁ := L.length + k + 1
    let M₂ := L.length + (k + 1) + 1
    have hM₂_le : L.length ≤ max 1 M₂ := le_trans (by simp only [M₂]; omega) (le_max_right _ _)
    have hk₂_lt : k < 2 * max 1 M₂ - L.length := by simp only [M₂]; omega
    have hy₂ := ball_subset_ball (hrad_half (L.length * (2 * max 1 M₂ + 1) + (k + 1))).le hy
    have hev_t : timeExtension hτ_bdy_pos.le (W_of M₁ L k) y =
        timeExtension hτ_bdy_pos.le (W_of M₂ L k) y := funext fun r ↦ by
      rw [timeExtension_def, timeExtension_def]
      exact huniq M₁ M₂ L k hL_tan (by simp only [M₁]; omega) (by simp only [M₂]; omega) y hy hy_l _
    have hd₁ := (W_of M₁ L k).hasTimeDerivWithinAt y t
    have hd₂ := (W_of M₂ L k).hasTimeDerivWithinAt y t
    rw [hev_t] at hd₁
    have heq_td := (hd₁.derivWithin (uniqueDiffOn_Icc hτ_bdy_pos _ t.property)).symm.trans
      (hd₂.derivWithin (uniqueDiffOn_Icc hτ_bdy_pos _ t.property))
    dsimp only [W_tan]
    rw [heq_td]
    exact (hW_of M₂).2.2.1 L hL_tan hM₂_le k hk₂_lt y hy₂ hy_l t
  · intro L k hL_tan y hy hy_l t
    let M := L.length + k + 1
    have hM_le : L.length ≤ max 1 M := le_trans (by simp only [M]; omega) (le_max_right _ _)
    have hk_le : k ≤ 2 * max 1 M - L.length := by simp only [M]; omega
    exact (hW_of M).2.2.2.1 L hL_tan hM_le k hk_le y
      (ball_subset_ball (hrad_half (L.length * (2 * max 1 M + 1) + k)).le hy) hy_l t

end TangentialBootstrapMain

end PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof

end
