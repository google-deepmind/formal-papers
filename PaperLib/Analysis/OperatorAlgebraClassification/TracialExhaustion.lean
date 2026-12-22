/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TracialQuantization

import PaperLib.Analysis.OperatorAlgebraClassification.PopaBlock
import PaperLib.Analysis.OperatorAlgebraClassification.PopaExhaustion

/-!
# Popa Exhaustion Theorem for Diffuse Finite Tracial Injective von Neumann Algebras

This module proves the non-factor diffuse finite tracial version of Popa's algebraic exhaustion
theorem (`VonNeumannAlgebra.exists_finDim_matrixSum_approx_tracial`): in any injective diffuse
concrete von Neumann algebra `M` equipped with a faithful ultraweak-norm-limit tracial state `τ`,
any finite subset of `M` can be approximated arbitrarily well in `‖·‖₂` by a finite direct sum of
finite-dimensional matrix subalgebras `⊕_l M_{k_l}(ℂ) ⊆ M` whose units partition `1`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal
open Filter Topology

namespace VonNeumannAlgebra

section TracialExhaustion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- For any family of pairwise orthogonal projections `p : S → M`, the trace of `projSupFamily p`
under a faithful normal state `τ` equals the supremum of all finite partial trace sums. -/
private lemma tracial_projSupFamily_trace_eq_sSup
    {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {S : Type*} (p : S → M) (hp : ∀ x, IsStarProjection (p x))
    (horth : ∀ x y, x ≠ y → p x * p y = 0) :
    (τ (projSupFamily p)).re =
      sSup { r : ℝ | ∃ F : Finset S, r = ∑ x ∈ F, (τ (p x)).re } := by
  have hhas := hasSum_trace_projSupFamily_of_isUltraweakNormLimit hτ_ul hfaith p hp horth
  have hnn : ∀ x : S, 0 ≤ (τ (p x)).re := fun x ↦
    (positiveLinearMap_map_proj_nonneg_im_zero τ (hp x)).1
  set E : Set ℝ := { r : ℝ | ∃ F : Finset S, r = ∑ x ∈ F, (τ (p x)).re }
  have hE_ne : E.Nonempty := ⟨0, ∅, by simp⟩
  have hfin_le : ∀ F : Finset S, ∑ x ∈ F, (τ (p x)).re ≤ (τ (projSupFamily p)).re := fun F ↦
    sum_le_hasSum F (fun x _ ↦ hnn x) hhas
  have hE_bdd : BddAbove E := ⟨(τ (projSupFamily p)).re, fun _ ⟨F, hF⟩ ↦ hF ▸ hfin_le F⟩
  refine le_antisymm ?_ (csSup_le hE_ne fun _ ⟨F, hF⟩ ↦ hF ▸ hfin_le F)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmem := hhas (Ioi_mem_nhds (sub_lt_self (τ (projSupFamily p)).re hε))
  rw [Filter.mem_map, SummationFilter.unconditional_filter, Filter.mem_atTop_sets] at hmem
  obtain ⟨F₀, hF₀⟩ := hmem
  have hF₀_gt : (τ (projSupFamily p)).re - ε < ∑ x ∈ F₀, (τ (p x)).re := hF₀ F₀ le_rfl
  have hF₀_le : ∑ x ∈ F₀, (τ (p x)).re ≤ sSup E := le_csSup hE_bdd ⟨F₀, rfl⟩
  linarith

/-- Off-diagonal $L^2$-defect bound for the supremum projection `P` of an orthogonal family of
quantized blocks and its complement `Q = 1 - P`. -/
private lemma tracial_popaBlock_offDiag_sum_le
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {α t : ℝ} (S : Set (PopaBlock M m))
    (hS_orth : S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0)
    (ht_def : t = sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re })
    (hS_err : ∀ F : Finset S,
      ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤ popaBarrier α t)
    {P : M} (hP_def : P = projSupFamily (fun β : S ↦ β.val.p))
    (hPp : IsStarProjection P) (hP_τ : (τ P).re = t) :
    ∑ j : Fin m, ‖τ.toGNS (P * u j * (1 - P))‖ ^ 2 ≤ popaBarrier α t := by
  let Q : M := 1 - P
  have hQp : IsStarProjection Q := hPp.one_sub
  have hQP : Q * P = 0 := by
    dsimp only [Q]; rw [sub_mul, one_mul, hPp.isIdempotentElem.eq, sub_self]
  have h_QuP_le : ∑ j : Fin m, ‖τ.toGNS (Q * u j * P)‖ ^ 2 ≤ popaBarrier α t := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let δ₀ : ℝ := min 1 (δ / (3 * ((m : ℝ) + 1)))
    have hδ₀_pos : 0 < δ₀ := lt_min one_pos (by positivity)
    have hF_ex : ∃ F : Finset S, t - δ₀ ^ 2 < ∑ β ∈ F, (τ β.val.p).re := by
      have hne : { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re }.Nonempty := ⟨0, ∅, by simp⟩
      have hlt : t - δ₀ ^ 2 < sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re } := by
        rw [← ht_def]; nlinarith [sq_pos_of_pos hδ₀_pos]
      obtain ⟨_, ⟨F, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
      exact ⟨F, hr⟩
    obtain ⟨F, hF_gt⟩ := hF_ex
    let P_F : M := ∑ β ∈ F, β.val.p
    have hPFp : IsStarProjection P_F :=
      isStarProjection_finset_sum F (fun β : S ↦ β.val.p) (fun β _ ↦ β.val.hp)
        (fun β₁ _ β₂ _ hne ↦ hS_orth β₁.property β₂.property (Subtype.coe_ne_coe.mpr hne))
    have hPFle : StarProjection.ProjLe P_F P := by
      rw [StarProjection.projLe_iff, Finset.sum_mul, hP_def]
      exact Finset.sum_congr rfl fun β _ ↦
        (projLe_projSupFamily _ (fun b : S ↦ b.val.hp) β).mul_eq
    have hdiffp := projLe_isStarProjection_sub hPp hPFp hPFle
    have hdiff_norm : ‖τ.toGNS (P - P_F)‖ ≤ δ₀ := by
      have hsq : ‖τ.toGNS (P - P_F)‖ ^ 2 ≤ δ₀ ^ 2 := by
        rw [norm_toGNS_proj_sq τ hdiffp, map_sub, map_sum, Complex.sub_re, Complex.re_sum, hP_τ]
        linarith
      nlinarith [norm_nonneg (τ.toGNS (P - P_F)), hδ₀_pos]
    have hQp0 : ∀ β ∈ F, Q * β.val.p = 0 := fun β _ ↦ by
      have hle : StarProjection.ProjLe β.val.p P :=
        hP_def ▸ projLe_projSupFamily (fun b : S ↦ b.val.p) (fun b ↦ b.val.hp) β
      calc Q * β.val.p = Q * (P * β.val.p) := by rw [hle.mul_eq_right β.val.hp hPp]
        _ = (Q * P) * β.val.p := by rw [mul_assoc]
        _ = 0 := by rw [hQP, zero_mul]
    have hPF_le1 : (τ P_F).re ≤ 1 := by
      have hP_le1 : (τ P).re ≤ 1 := by
        have h1P : IsStarProjection (1 - P) := hPp.one_sub
        have hnn : 0 ≤ (τ (1 - P)).re := (positiveLinearMap_map_proj_nonneg_im_zero τ h1P).1
        rw [map_sub, hτ.map_one, Complex.sub_re, Complex.one_re] at hnn
        linarith
      have hdiff_nn : 0 ≤ (τ (P - P_F)).re :=
        (positiveLinearMap_map_proj_nonneg_im_zero τ hdiffp).1
      rw [map_sub, Complex.sub_re] at hdiff_nn
      linarith
    have hmδ : (m : ℝ) * (3 * δ₀) ≤ δ := by
      have h1 : δ₀ ≤ δ / (3 * ((m : ℝ) + 1)) := min_le_right _ _
      have h2 : 3 * ((m : ℝ) + 1) * δ₀ ≤ δ := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * ((m : ℝ) + 1) by positivity)
        rwa [mul_div_cancel₀ _ (show 3 * ((m : ℝ) + 1) ≠ 0 by positivity)] at this
      nlinarith
    exact popaBlock_offDiag_delta_le hτ u hu hQp F hS_orth hQp0 rfl hPFp hPF_le1
      (hS_err F) (min_le_left _ _) hmδ hdiff_norm
  have heq : ∑ j : Fin m, ‖τ.toGNS (P * u j * (1 - P))‖ ^ 2 =
      ∑ j : Fin m, ‖τ.toGNS (Q * u j * P)‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ norm_toGNS_proj_unitary_orth_eq hτ hPp (hu j)
  exact heq.trans_le h_QuP_le

/-- Corner quantization step in a diffuse finite tracial injective von Neumann algebra. -/
private lemma tracial_popaBlock_from_corner
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N : VonNeumannAlgebra K}
    (hN_inj : N.IsInjective) (hN_no_ab : ∀ q : N, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ}
    (ι : N →⋆ₙₐ[ℂ] M) {P Q : M} (hPp : IsStarProjection P) (hQp : IsStarProjection Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hPQ1 : P + Q = 1)
    (hι_mul_Q : ∀ x : N, ι x * Q = ι x ∧ Q * ι x = ι x)
    {c : ℝ} (hc_pos : 0 < c)
    (hτ_N_fn : ∀ hc : 0 ≤ c, (scaledPullbackState τ ι hc).IsTracialState ∧
      (scaledPullbackState τ ι hc).IsFaithful ∧
      IsUltraweakNormLimit (scaledPullbackState τ ι hc))
    {α γ t : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ht_nn : 0 ≤ t) (ht_lt : t < 1 - γ)
    (hc_eq : c = (1 - t)⁻¹)
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    (X : Fin m → N) (hιX : ∀ j, ι (X j) = Q * u j * Q) (hX_norm : ∀ j, ‖X j‖ ≤ 1)
    (hι1 : ι 1 = Q)
    (h_PuQ_le : ∑ j : Fin m, ‖τ.toGNS (P * u j * Q)‖ ^ 2 ≤ popaBarrier α t) :
    ∃ β₀ : PopaBlock M m,
      0 < (τ β₀.p).re ∧
      P * β₀.p = 0 ∧ β₀.p * P = 0 ∧
      t + (τ β₀.p).re ≤ 1 - γ ∧
      ∑ j : Fin m, ‖τ.toGNS (u j * β₀.p - β₀.b j)‖ ^ 2 ≤
        popaBarrier α (t + (τ β₀.p).re) - popaBarrier α t := by
  let τ_N : N →ₚ[ℂ] ℂ := scaledPullbackState τ ι hc_pos.le
  obtain ⟨hτ_N, hfaith_N, hτ_ul_N⟩ := hτ_N_fn hc_pos.le
  have hτ_N_re : ∀ x : N, (τ_N x).re = (1 - t)⁻¹ * (τ (ι x)).re := fun x ↦ by
    rw [scaledPullbackState_re, hc_eq]
  have hτ_N_norm : ∀ x : N, ‖τ_N.toGNS x‖ ^ 2 = (1 - t)⁻¹ * ‖τ.toGNS (ι x)‖ ^ 2 := fun x ↦ by
    rw [scaledPullbackState_norm_sq, hc_eq]
  have hι_defect : ∀ j : Fin m, ι (1 - star (X j) * X j) = star (P * u j * Q) * (P * u j * Q) :=
    fun j ↦ corner_defect_eq ι hPp hQp hPQ1 (hu j).1 hι1 (hιX j)
  choose v hv1 hv2 hv_bound using fun j : Fin m ↦
    PaperLib.VonNeumannAlgebra.exists_unitary_polar_completion_tracial
      hτ_N hfaith_N hτ_ul_N (hX_norm j)
  let h_N : N := ∑ j : Fin m, (1 - star (X j) * X j)
  have hh_N : 0 ≤ h_N := Finset.sum_nonneg fun j _ ↦
    sub_nonneg.mpr (star_mul_self_le_one_of_norm_le_one (hX_norm j))
  have hh_N_tr : (τ_N h_N).re ≤ popaBarrier α t / (1 - t) := by
    rw [hτ_N_re, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
    dsimp only [h_N]
    rw [nu_map_sum ι, map_sum, Complex.re_sum]
    calc ∑ j : Fin m, (τ (ι (1 - star (X j) * X j))).re
        = ∑ j : Fin m, ‖τ.toGNS (P * u j * Q)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hι_defect j, norm_toGNS_sq_eq_re]
      _ ≤ popaBarrier α t := h_PuQ_le
  have hτ_max_pos : 0 < (1 - γ - t) / (1 - t) := div_pos (by linarith) (by linarith)
  obtain ⟨p_N, k, e_N, b_N, hp_N, hp_N_pos, hp_N_le, hk_pos, he_N_star, he_N_mul, he_N_sum,
      hb_N_span, hb_N_err, hh_N_bound⟩ :=
    exists_quantized_matrix_subalgebra_tracial hN_inj hN_no_ab hτ_N hfaith_N hτ_ul_N
      v (fun j ↦ ⟨hv1 j, hv2 j⟩) hh_N (div_pos hα (by norm_num : (0 : ℝ) < 6))
      (div_pos hα (by norm_num : (0 : ℝ) < 4)) hτ_max_pos
  exact popaBlock_lift_from_corner ι hPp hQp hPQ hQP hPQ1 hι_mul_Q u X v hιX hι_defect hv_bound
    hα hγ ht_nn ht_lt hτ_N_re hτ_N_norm rfl hh_N_tr hp_N hp_N_pos hp_N_le hk_pos he_N_star
    he_N_mul he_N_sum hb_N_span hb_N_err hh_N_bound

/-- Corner extension step for Popa's Zorn exhaustion in diffuse finite tracial `M`. -/
private lemma tracial_popaBlock_extension_step (hM : M.IsInjective)
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (S : Set (PopaBlock M m))
    (hS_orth : S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0)
    (t : ℝ) (ht_def : t = sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re })
    (ht_lt : t < 1 - γ)
    (hS_err : ∀ F : Finset S,
      ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤ popaBarrier α t) :
    ∃ β₀ : PopaBlock M m,
      0 < (τ β₀.p).re ∧
      (∀ β ∈ S, β.p * β₀.p = 0 ∧ β₀.p * β.p = 0) ∧
      t + (τ β₀.p).re ≤ 1 - γ ∧
      ∑ j : Fin m, ‖τ.toGNS (u j * β₀.p - β₀.b j)‖ ^ 2 ≤
        popaBarrier α (t + (τ β₀.p).re) - popaBarrier α t := by
  let P : M := projSupFamily (fun β : S ↦ β.val.p)
  have hPp : IsStarProjection P := isStarProjection_projSupFamily _
  let Q : M := 1 - P
  have hQp : IsStarProjection Q := hPp.one_sub
  have hPQ : P * Q = 0 := by
    dsimp only [Q]; rw [mul_sub, mul_one, hPp.isIdempotentElem.eq, sub_self]
  have hQP : Q * P = 0 := by
    dsimp only [Q]; rw [sub_mul, one_mul, hPp.isIdempotentElem.eq, sub_self]
  have hPQ1 : P + Q = 1 := by dsimp only [Q]; abel
  have hP_τ : (τ P).re = t := by
    rw [ht_def]
    exact tracial_projSupFamily_trace_eq_sSup hfaith hτ_ul (fun β : S ↦ β.val.p)
      (fun β ↦ β.val.hp) (fun β₁ β₂ hne ↦ hS_orth β₁.property β₂.property
          (Subtype.coe_ne_coe.mpr hne))
  have ht_nn : 0 ≤ t := by
    rw [← hP_τ]; exact (positiveLinearMap_map_proj_nonneg_im_zero τ hPp).1
  have hQ_τ : (τ Q).re = 1 - t := by
    dsimp only [Q]; rw [map_sub, hτ.map_one, Complex.sub_re, Complex.one_re, hP_τ]
  have hQ_pos : 0 < (τ Q).re := by rw [hQ_τ]; linarith
  have h_PuQ_le : ∑ j : Fin m, ‖τ.toGNS (P * u j * Q)‖ ^ 2 ≤ popaBarrier α t :=
    tracial_popaBlock_offDiag_sum_le hτ u hu S hS_orth ht_def hS_err rfl hPp hP_τ
  let hQp' := isStarProjection_coe hQp
  let N := cornerVonNeumannAlgebra M Q.property hQp'
  let ι := cornerEmbed M Q.property hQp'
  have hN_no_ab : ∀ q : N, StarProjection.IsAbelianProjection q → q = 0 :=
    no_abelian_corner hno_ab Q.property hQp'
  let X : Fin m → N := fun j ↦
    ⟨compressOp Q.val (u j).val, compressOp_mem_cornerVonNeumannAlgebra Q.property hQp'
        (u j).property⟩
  have hX_norm : ∀ j, ‖X j‖ ≤ 1 := fun j ↦ by
    have hQ1 : ‖Q.val‖ ≤ 1 := by change ‖Q‖ ≤ 1; exact norm_le_one_of_isStarProjection hQp
    have hu1 : ‖(u j).val‖ ≤ 1 := by
      change ‖u j‖ ≤ 1; exact norm_le_one_of_star_mul_self_eq_one (hu j).1
    change ‖compressOp Q.val (u j).val‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    calc ‖compressOp Q.val (u j).val x‖
        = ‖(cornerSubspace Q.val).starProjection ((u j).val x.val)‖ := rfl
      _ = ‖Q.val ((u j).val x.val)‖ := by rw [starProjection_cornerSubspace_eq hQp']
      _ ≤ ‖Q.val‖ * ‖(u j).val x.val‖ := Q.val.le_opNorm _
      _ ≤ 1 * (‖(u j).val‖ * ‖x.val‖) :=
          mul_le_mul hQ1 ((u j).val.le_opNorm x.val) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu1 (norm_nonneg _)) zero_le_one
      _ = 1 * ‖x‖ := by ring
  obtain ⟨β₀, hp_pos, hPp0, hpP0, hts_le, herr⟩ := tracial_popaBlock_from_corner
    (hM.cornerVonNeumannAlgebra Q.property hQp') hN_no_ab ι hPp hQp hPQ hQP hPQ1
    (fun x ↦ ⟨Subtype.ext (mul_liftCornerOp_eq hQp' x.val).2,
              Subtype.ext (mul_liftCornerOp_eq hQp' x.val).1⟩)
    (inv_pos.mpr hQ_pos)
    (fun _ ↦ ⟨isTracialState_scaledPullback_corner hτ hQp hQ_pos,
      isFaithful_scaledPullback_corner hfaith Q.property hQp' (inv_pos.mpr hQ_pos),
      isUltraweakNormLimit_scaledPullback_corner hτ_ul Q.property hQp' (inv_nonneg.mpr hQ_pos.le)⟩)
    hα hγ ht_nn ht_lt (by rw [hQ_τ])
    u hu X (fun j ↦ Subtype.ext (liftCornerOp_compressOp hQp' (u j).val)) hX_norm
    (Subtype.ext (liftCornerOp_one hQp')) h_PuQ_le
  refine ⟨β₀, hp_pos, fun β hβ ↦ ?_, hts_le, herr⟩
  have hle := projLe_projSupFamily (fun b : S ↦ b.val.p) (fun b ↦ b.val.hp) ⟨β, hβ⟩
  refine ⟨?_, ?_⟩
  · calc β.p * β₀.p = (β.p * P) * β₀.p := by rw [hle.mul_eq]
      _ = β.p * (P * β₀.p) := by rw [mul_assoc]
      _ = 0 := by rw [hPp0, mul_zero]
  · calc β₀.p * β.p = β₀.p * (P * β.p) := by rw [hle.mul_eq_right β.hp hPp]
      _ = (β₀.p * P) * β.p := by rw [mul_assoc]
      _ = 0 := by rw [hpP0, zero_mul]

/-- Zorn exhaustion producing a finite set `F₀` of pairwise orthogonal quantized blocks whose
total trace exceeds `1 - 2 * γ` and whose total error is bounded by `popaBarrier α (1 - γ)`. -/
private lemma tracial_popaBlock_zorn_exhaustion (hM : M.IsInjective)
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {α γ : ℝ} (hα_pos : 0 < α) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) :
    ∃ (S : Set (PopaBlock M m)) (F₀ : Finset S),
      (∀ β ∈ S, 0 < (τ β.p).re) ∧
      (S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0) ∧
      1 - 2 * γ < ∑ β ∈ F₀, (τ β.val.p).re ∧
      ∑ β ∈ F₀, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤
        popaBarrier α (1 - γ) := by
  let tot : Set (PopaBlock M m) → ℝ :=
    fun S ↦ sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re }
  let 𝔓 : Set (Set (PopaBlock M m)) :=
    { S | (∀ β ∈ S, 0 < (τ β.p).re) ∧
          (S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0) ∧
          (∀ F : Finset S, ∑ β ∈ F, (τ β.val.p).re ≤ 1 - γ) ∧
          (∀ F : Finset S,
            ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤
                popaBarrier α (tot S)) }
  have htot_nonneg : ∀ S ∈ 𝔓, 0 ≤ tot S := fun S hS ↦
    le_csSup ⟨1 - γ, fun _ ⟨F, hF⟩ ↦ hF ▸ hS.2.2.1 F⟩ ⟨∅, by simp⟩
  have htot_le : ∀ S ∈ 𝔓, tot S ≤ 1 - γ := fun S hS ↦
    csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨F, hF⟩ ↦ hF ▸ hS.2.2.1 F
  obtain ⟨S, hSmax⟩ := zorn_subset 𝔓 fun c hc hch ↦ by
    by_cases hc_ne : c.Nonempty
    · let U := ⋃₀ c
      have hU_pos : ∀ β ∈ U, 0 < (τ β.p).re := fun β ⟨T, hTc, hβT⟩ ↦ (hc hTc).1 β hβT
      have hU_orth : U.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0 :=
        fun β₁ ⟨T₁, hT₁, h1⟩ β₂ ⟨T₂, hT₂, h2⟩ hne ↦
          (hch.total hT₁ hT₂).elim (fun h ↦ (hc hT₂).2.1 (h h1) h2 hne)
            (fun h ↦ (hc hT₁).2.1 h1 (h h2) hne)
      have hU_tr : ∀ F : Finset U, ∑ β ∈ F, (τ β.val.p).re ≤ 1 - γ := fun F ↦ by
        obtain ⟨T, hTc, FT, hsum⟩ := exists_finset_mem_chain_of_sUnion hc_ne hch F
        rw [hsum fun β ↦ (τ β.p).re]; exact (hc hTc).2.2.1 FT
      have hU_err : ∀ F : Finset U,
          ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤ popaBarrier α (tot U) :=
        fun F ↦ by
          obtain ⟨T, hTc, FT, hsum⟩ := exists_finset_mem_chain_of_sUnion hc_ne hch F
          rw [hsum fun β ↦ ∑ j : Fin m, ‖τ.toGNS (u j * β.p - β.b j)‖ ^ 2]
          have hT_le_U : tot T ≤ tot U := by
            refine csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨G, hG⟩ ↦ ?_
            rw [hG]
            let GU : Finset U := G.map ⟨fun β ↦ ⟨β.val, Set.subset_sUnion_of_mem hTc β.property⟩,
              fun a b h ↦ Subtype.ext (by simpa using h)⟩
            have hsum' : ∑ β ∈ G, (τ β.val.p).re = ∑ β ∈ GU, (τ β.val.p).re := by
              rw [Finset.sum_map]; rfl
            rw [hsum']
            exact le_csSup ⟨1 - γ, fun _ ⟨H, hH⟩ ↦ hH ▸ hU_tr H⟩ ⟨GU, rfl⟩
          have hU_le : tot U ≤ 1 - γ := csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨H, hH⟩ ↦ hH ▸ hU_tr H
          exact ((hc hTc).2.2.2 FT).trans
            (popaBarrier_mono hα_pos.le (htot_nonneg T (hc hTc)) hT_le_U (by linarith))
      exact ⟨U, ⟨hU_pos, hU_orth, hU_tr, hU_err⟩, fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
    · refine ⟨∅, ⟨by simp, by simp, fun F ↦ ?_, fun F ↦ ?_⟩, fun T hTc ↦ (hc_ne ⟨T, hTc⟩).elim⟩
      · rw [Finset.eq_empty_of_isEmpty F, Finset.sum_empty]; linarith
      · have htot0 : tot ∅ = 0 := by
          dsimp only [tot]
          have hset : { r : ℝ | ∃ G : Finset (∅ : Set (PopaBlock M m)),
              r = ∑ β ∈ G, (τ β.val.p).re } = {0} := by
            ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨fun ⟨G, hG⟩ ↦ by rw [Finset.eq_empty_of_isEmpty G] at hG; simpa using hG,
              fun hr ↦ ⟨∅, by simpa using hr⟩⟩
          rw [hset, csSup_singleton]
        rw [Finset.eq_empty_of_isEmpty F, Finset.sum_empty, htot0, popaBarrier_zero]
  have hSP := hSmax.prop
  have htot_eq : tot S = 1 - γ := by
    refine le_antisymm (htot_le S hSP) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨β₀, hβ₀_pos, hβ₀_orth, hts_le, hβ₀_err⟩ :=
      tracial_popaBlock_extension_step hM hno_ab hτ hfaith hτ_ul u hu hα_pos hγ_pos S hSP.2.1
        (tot S) rfl hlt hSP.2.2.2
    have hβ₀_not_mem : β₀ ∉ S := fun hmem ↦ by
      have h0 := (hβ₀_orth β₀ hmem).1
      rw [β₀.hp.isIdempotentElem.eq] at h0
      rw [h0, map_zero, Complex.zero_re] at hβ₀_pos
      linarith
    let S' : Set (PopaBlock M m) := insert β₀ S
    have hS'_pos : ∀ β ∈ S', 0 < (τ β.p).re := by
      rintro β (rfl | hβ)
      · exact hβ₀_pos
      · exact hSP.1 β hβ
    have hS'_orth : S'.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0 := by
      rintro β₁ (rfl | h1) β₂ (rfl | h2) hne
      · exact absurd rfl hne
      · exact (hβ₀_orth β₂ h2).2
      · exact (hβ₀_orth β₁ h1).1
      · exact hSP.2.1 h1 h2 hne
    have hS'_tr : ∀ F' : Finset S', ∑ β ∈ F', (τ β.val.p).re ≤ 1 - γ := fun F' ↦ by
      obtain ⟨F, hsplit⟩ := finset_insert_split_sum S β₀ F'
      have h1 := hsplit (fun β ↦ (τ β.p).re) hβ₀_pos.le
      have hF_le : ∑ β ∈ F, (τ β.val.p).re ≤ tot S :=
        le_csSup ⟨1 - γ, fun _ ⟨G, hG⟩ ↦ hG ▸ hSP.2.2.1 G⟩ ⟨F, rfl⟩
      linarith
    have htot_S'_ge : tot S + (τ β₀.p).re ≤ tot S' := by
      have hbdd : BddAbove { r : ℝ | ∃ F' : Finset S', r = ∑ β ∈ F', (τ β.val.p).re } :=
        ⟨1 - γ, fun _ ⟨F', hF'⟩ ↦ hF' ▸ hS'_tr F'⟩
      have hsub : tot S ≤ tot S' - (τ β₀.p).re := by
        refine csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨F, hF⟩ ↦ ?_
        rw [hF]
        let β₀' : S' := ⟨β₀, Set.mem_insert β₀ S⟩
        let F_in : Finset S' := F.map
          ⟨fun β ↦ ⟨β.val, Set.mem_insert_of_mem β₀ β.property⟩,
            fun a b h ↦ Subtype.ext (by simpa using h)⟩
        have hnot : β₀' ∉ F_in := fun hm ↦ by
          obtain ⟨β, _, hβ⟩ := Finset.mem_map.mp hm
          have heq : β.val = β₀ := congrArg Subtype.val hβ
          exact hβ₀_not_mem (heq ▸ β.property)
        classical
        let F' : Finset S' := insert β₀' F_in
        have hsum : ∑ β ∈ F', (τ β.val.p).re = (τ β₀.p).re + ∑ β ∈ F, (τ β.val.p).re := by
          rw [Finset.sum_insert hnot, Finset.sum_map]; rfl
        have hle := le_csSup hbdd ⟨F', rfl⟩
        linarith
      linarith
    have hS'_err : ∀ F' : Finset S',
        ∑ β ∈ F', ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤ popaBarrier α (tot S') :=
      fun F' ↦ by
        obtain ⟨F, hsplit⟩ := finset_insert_split_sum S β₀ F'
        have h2 := hsplit (fun β ↦ ∑ j : Fin m, ‖τ.toGNS (u j * β.p - β.b j)‖ ^ 2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have htot_S'_le : tot S' ≤ 1 - γ :=
          csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨G, hG⟩ ↦ hG ▸ hS'_tr G
        calc ∑ β ∈ F', ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2
            ≤ (∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2) +
                ∑ j : Fin m, ‖τ.toGNS (u j * β₀.p - β₀.b j)‖ ^ 2 := h2
          _ ≤ popaBarrier α (tot S) +
                (popaBarrier α (tot S + (τ β₀.p).re) - popaBarrier α (tot S)) :=
              add_le_add (hSP.2.2.2 F) hβ₀_err
          _ = popaBarrier α (tot S + (τ β₀.p).re) := by ring
          _ ≤ popaBarrier α (tot S') :=
              popaBarrier_mono hα_pos.le (by linarith [htot_nonneg S hSP]) htot_S'_ge (by linarith)
    have hS'_mem : S' ∈ 𝔓 := ⟨hS'_pos, hS'_orth, hS'_tr, hS'_err⟩
    have heq := hSmax.eq_of_le hS'_mem (Set.subset_insert β₀ S)
    exact hβ₀_not_mem (heq ▸ Set.mem_insert β₀ S)
  have hne : { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re }.Nonempty := ⟨0, ∅, by simp⟩
  have hlt : 1 - 2 * γ < sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re } := by
    change 1 - 2 * γ < tot S; linarith
  obtain ⟨_, ⟨F₀, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨S, F₀, hSP.1, hSP.2.1, hr, htot_eq ▸ hSP.2.2.2 F₀⟩

/-- **Popa's algebraic exhaustion theorem for unitaries in diffuse finite tracial algebras**: any
finite family of unitaries in an injective diffuse finite tracial von Neumann algebra is
approximated in total $L^2$-error by a finite direct sum of matrix algebras whose units partition
$1$. -/
theorem exists_finDim_matrixSum_approx_unitaries_tracial (hM : M.IsInjective)
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (k : Fin L → ℕ) (e : (l : Fin L) → Fin (k l) → Fin (k l) → M)
      (c : Fin m → (l : Fin L) → Fin (k l) → Fin (k l) → ℂ),
      (∀ l, 0 < k l) ∧
      (∀ l r s, star (e l r s) = e l s r) ∧
      (∀ l r s t w, e l r s * e l t w = if s = t then e l r w else 0) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → ∀ r s t w, e l₁ r s * e l₂ t w = 0) ∧
      (∑ l : Fin L, ∑ r : Fin (k l), e l r r = 1) ∧
      (∀ l r, 0 < (τ (e l r r)).re) ∧
      ∑ j : Fin m, ‖τ.toGNS (u j -
        ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c j l r s • e l r s)‖ ^ 2 < ε := by
  set γ : ℝ := min (1 / 4 : ℝ) (ε / (8 * ((m : ℝ) + 1)))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le : γ ≤ 1 / 4 := min_le_left _ _
  have hγ_eps : 2 * (m : ℝ) * γ ≤ ε / 2 := by
    have h1 : γ ≤ ε / (8 * ((m : ℝ) + 1)) := min_le_right _ _
    have h2 : 8 * ((m : ℝ) + 1) * γ ≤ ε := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 * ((m : ℝ) + 1) by positivity)
      rwa [mul_div_cancel₀ _ (show 8 * ((m : ℝ) + 1) ≠ 0 by positivity)] at this
    nlinarith
  set α : ℝ := (ε / 2) * γ ^ 4
  have hα_pos : 0 < α := by positivity
  obtain ⟨S, F₀, hS_pos, hS_orth, hF₀_gt, hF₀_err⟩ :=
    tracial_popaBlock_zorn_exhaustion hM hno_ab hτ hfaith hτ_ul u hu hα_pos hγ_pos hγ_le
  let P₀ : M := ∑ β ∈ F₀, β.val.p
  have hP₀p : IsStarProjection P₀ :=
    isStarProjection_finset_sum F₀ (fun β : S ↦ β.val.p) (fun β _ ↦ β.val.hp)
      (fun β₁ _ β₂ _ hne ↦ hS_orth β₁.property β₂.property (Subtype.coe_ne_coe.mpr hne))
  let q₀ : M := 1 - P₀
  have hq₀p : IsStarProjection q₀ := hP₀p.one_sub
  have hB_err : ∑ j : Fin m, ‖τ.toGNS (u j - ∑ β ∈ F₀, β.val.b j)‖ ^ 2 < ε :=
    popaBlock_finset_approx_err_lt hτ u hu F₀ hS_orth hγ_pos rfl hγ_eps hε hF₀_gt hF₀_err
  by_cases hq₀_zero : q₀ = 0
  · have hP₀_one : P₀ = 1 := by dsimp only [q₀] at hq₀_zero; exact (sub_eq_zero.mp hq₀_zero).symm
    let L : ℕ := F₀.card
    let eqL : Fin L ≃ F₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe F₀)).symm
    let k : Fin L → ℕ := fun l ↦ (eqL l).val.val.k
    let e : (l : Fin L) → Fin (k l) → Fin (k l) → M := fun l ↦ (eqL l).val.val.e
    choose c_fn hc_fn using fun (l : Fin L) (j : Fin m) ↦ (eqL l).val.val.hb_span j
    refine ⟨L, k, e, fun j l ↦ c_fn l j, fun l ↦ (eqL l).val.val.hk,
      fun l ↦ (eqL l).val.val.he_star, fun l ↦ (eqL l).val.val.he_mul,
      fun l₁ l₂ hne ↦ PopaBlock.e_mul_e_eq_zero (hS_orth (eqL l₁).val.property (eqL l₂).val.property
        (fun h ↦ hne (eqL.injective (Subtype.ext (Subtype.ext h))))), ?_,
      fun l r ↦ PopaBlock.diag_pos hτ _ (hS_pos _ (eqL l).val.property) r, ?_⟩
    · calc ∑ l : Fin L, ∑ r : Fin (k l), e l r r
          = ∑ l : Fin L, (eqL l).val.val.p := Finset.sum_congr rfl fun l _ ↦ (eqL l).val.val.he_sum
        _ = ∑ β : F₀, β.val.val.p := Equiv.sum_comp eqL (fun β : F₀ ↦ β.val.val.p)
        _ = P₀ := Finset.sum_coe_sort F₀ (fun β : S ↦ β.val.p)
        _ = 1 := hP₀_one
    · have hB_eq : ∀ j : Fin m,
          ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c_fn l j r s • e l r s =
            ∑ β ∈ F₀, β.val.b j := fun j ↦ by
        calc ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c_fn l j r s • e l r s
            = ∑ l : Fin L, (eqL l).val.val.b j :=
              Finset.sum_congr rfl fun l _ ↦ (hc_fn l j).symm
          _ = ∑ β : F₀, β.val.val.b j := Equiv.sum_comp eqL (fun β : F₀ ↦ β.val.val.b j)
          _ = ∑ β ∈ F₀, β.val.b j := Finset.sum_coe_sort F₀ (fun β : S ↦ β.val.b j)
      simpa only [hB_eq] using hB_err
  · have hq₀_pos : 0 < (τ q₀).re := by
      have hnn := (positiveLinearMap_map_proj_nonneg_im_zero τ hq₀p).1
      have him := (positiveLinearMap_map_proj_nonneg_im_zero τ hq₀p).2
      refine lt_of_le_of_ne hnn fun h0 ↦ hq₀_zero (hfaith q₀ ?_)
      rw [hq₀p.isSelfAdjoint.star_eq, hq₀p.isIdempotentElem.eq]
      exact Complex.ext h0.symm him
    let β_extra : PopaBlock M m :=
      { p := q₀
        k := 1
        e := fun _ _ ↦ q₀
        b := fun _ ↦ 0
        hp := hq₀p
        hk := one_pos
        he_star := fun _ _ ↦ hq₀p.isSelfAdjoint.star_eq
        he_mul := fun _ s t _ ↦ by
          have hst : s = t := Subsingleton.elim s t
          subst hst; simp only [↓reduceIte]; exact hq₀p.isIdempotentElem.eq
        he_sum := by simp
        hb_span := fun _ ↦ ⟨fun _ _ ↦ 0, by simp⟩ }
    let L : ℕ := F₀.card + 1
    let eqF : Fin F₀.card ≃ F₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe F₀)).symm
    let blk : Fin L → PopaBlock M m := Fin.lastCases β_extra (fun l ↦ (eqF l).val.val)
    have hblk_pos : ∀ l : Fin L, 0 < (τ (blk l).p).re := fun l ↦
      Fin.lastCases (by simpa [blk, β_extra] using hq₀_pos)
        (fun i ↦ by simpa [blk] using hS_pos _ (eqF i).val.property) l
    have hblk_orth : ∀ l₁ l₂ : Fin L, l₁ ≠ l₂ → (blk l₁).p * (blk l₂).p = 0 := by
      have hβq : ∀ β ∈ F₀, β.val.p * q₀ = 0 := fun β hβ ↦ by
        have hle : StarProjection.ProjLe β.val.p P₀ :=
          projLe_finset_sum (fun b _ ↦ b.val.hp)
            (fun b₁ _ b₂ _ hne ↦ hS_orth b₁.property b₂.property (Subtype.coe_ne_coe.mpr hne)) hβ
        dsimp only [q₀]; rw [mul_sub, mul_one, hle.mul_eq, sub_self]
      intro l₁
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) l₁
      · intro l₂
        refine Fin.lastCases (fun h ↦ absurd rfl h) (fun i₂ _ ↦ ?_) l₂
        simp only [blk, Fin.lastCases_last, Fin.lastCases_castSucc, β_extra]
        exact StarProjection.mul_eq_zero_symm_of_isStarProjection (eqF i₂).val.val.hp hq₀p
          (hβq (eqF i₂).val (eqF i₂).property)
      · intro l₂
        refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ h ↦ ?_) l₂
        · simp only [blk, Fin.lastCases_last, Fin.lastCases_castSucc, β_extra]
          exact hβq (eqF i₁).val (eqF i₁).property
        · simp only [blk, Fin.lastCases_castSucc]
          exact hS_orth (eqF i₁).val.property (eqF i₂).val.property (fun heq ↦
            h (congrArg Fin.castSucc (eqF.injective (Subtype.ext (Subtype.ext heq)))))
    choose c_fn hc_fn using fun (l : Fin L) (j : Fin m) ↦ (blk l).hb_span j
    refine ⟨L, fun l ↦ (blk l).k, fun l ↦ (blk l).e, fun j l ↦ c_fn l j,
      fun l ↦ (blk l).hk, fun l ↦ (blk l).he_star, fun l ↦ (blk l).he_mul,
      fun l₁ l₂ hne ↦ PopaBlock.e_mul_e_eq_zero (hblk_orth l₁ l₂ hne), ?_,
      fun l r ↦ PopaBlock.diag_pos hτ _ (hblk_pos l) r, ?_⟩
    · calc ∑ l : Fin L, ∑ r : Fin (blk l).k, (blk l).e r r
          = ∑ l : Fin L, (blk l).p := Finset.sum_congr rfl fun l _ ↦ (blk l).he_sum
        _ = (∑ l : Fin F₀.card, (eqF l).val.val.p) + q₀ := by
            rw [Fin.sum_univ_castSucc]; simp [blk, β_extra]
        _ = P₀ + q₀ := by
            rw [Equiv.sum_comp eqF (fun β : F₀ ↦ β.val.val.p),
              Finset.sum_coe_sort F₀ (fun β : S ↦ β.val.p)]
        _ = 1 := by dsimp only [q₀]; abel
    · have hB_eq : ∀ j : Fin m,
          ∑ l : Fin L, ∑ r : Fin (blk l).k, ∑ s : Fin (blk l).k, c_fn l j r s • (blk l).e r s =
            ∑ β ∈ F₀, β.val.b j := fun j ↦ by
        calc ∑ l : Fin L, ∑ r : Fin (blk l).k, ∑ s : Fin (blk l).k,
                c_fn l j r s • (blk l).e r s
            = ∑ l : Fin L, (blk l).b j := Finset.sum_congr rfl fun l _ ↦ (hc_fn l j).symm
          _ = (∑ l : Fin F₀.card, (eqF l).val.val.b j) + 0 := by
              rw [Fin.sum_univ_castSucc]; simp [blk, β_extra]
          _ = ∑ β ∈ F₀, β.val.b j := by
              rw [add_zero, Equiv.sum_comp eqF (fun β : F₀ ↦ β.val.val.b j),
                Finset.sum_coe_sort F₀ (fun β : S ↦ β.val.b j)]
      simpa only [hB_eq] using hB_err

/-- **Popa's algebraic exhaustion theorem for diffuse finite tracial injective von Neumann
algebras**: for any finite family $x_0, \dots, x_{n-1} \in M$ and $\varepsilon > 0$, there exists a
finite direct sum of matrix subalgebras $\bigoplus_l M_{k_l}(\mathbb{C}) \subseteq M$ whose
diagonal matrix units are nonzero and partition $1$, approximating every $x_i$ within $\varepsilon$
in $\|\cdot\|_2$. -/
theorem exists_finDim_matrixSum_approx_tracial (hM : M.IsInjective)
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {n : ℕ} (x : Fin n → M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (k : Fin L → ℕ) (e : (l : Fin L) → Fin (k l) → Fin (k l) → M)
      (c : Fin n → (l : Fin L) → Fin (k l) → Fin (k l) → ℂ),
      (∀ l, 0 < k l) ∧
      (∀ l r s, star (e l r s) = e l s r) ∧
      (∀ l r s t w, e l r s * e l t w = if s = t then e l r w else 0) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → ∀ r s t w, e l₁ r s * e l₂ t w = 0) ∧
      (∑ l : Fin L, ∑ r : Fin (k l), e l r r = 1) ∧
      (∀ l r, 0 < (τ (e l r r)).re) ∧
      ∀ i : Fin n, ‖τ.toGNS (x i -
        ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c i l r s • e l r s)‖ < ε := by
  choose ux cx hux_u hux_eq using fun i : Fin n ↦ decompose_four_unitaries (x i)
  let eqP : Fin (n * 4) ≃ Fin n × Fin 4 := finProdFinEquiv.symm
  let u : Fin (n * 4) → M := fun idx ↦ ux (eqP idx).1 (eqP idx).2
  have hu : ∀ idx, star (u idx) * u idx = 1 ∧ u idx * star (u idx) = 1 :=
    fun idx ↦ hux_u (eqP idx).1 (eqP idx).2
  set C_max : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin 4, ‖cx i j‖
  have hC_pos : 0 < C_max := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin 4, ‖cx i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [C_max]; linarith
  set ε' : ℝ := (ε / C_max) ^ 2
  have hε'_pos : 0 < ε' := sq_pos_of_pos (div_pos hε hC_pos)
  obtain ⟨L, k, e, cu, hk, he_star, he_mul, he_orth, he_sum, hdiag_pos, herr⟩ :=
    exists_finDim_matrixSum_approx_unitaries_tracial hM hno_ab hτ hfaith hτ_ul u hu hε'_pos
  let c : Fin n → (l : Fin L) → Fin (k l) → Fin (k l) → ℂ :=
    fun i l r s ↦ ∑ j : Fin 4, cx i j * cu (eqP.symm (i, j)) l r s
  refine ⟨L, k, e, c, hk, he_star, he_mul, he_orth, he_sum, hdiag_pos, fun i ↦ ?_⟩
  have hbu_lt : ∀ j : Fin 4,
      ‖τ.toGNS (ux i j - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
        cu (eqP.symm (i, j)) l r s • e l r s)‖ < ε / C_max := fun j ↦ by
    have hsq : ‖τ.toGNS (u (eqP.symm (i, j)) - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
        cu (eqP.symm (i, j)) l r s • e l r s)‖ ^ 2 < ε' := by
      have hsingle : ‖τ.toGNS (u (eqP.symm (i, j)) -
          ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
            cu (eqP.symm (i, j)) l r s • e l r s)‖ ^ 2 ≤
          ∑ idx : Fin (n * 4), ‖τ.toGNS (u idx -
            ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
              cu idx l r s • e l r s)‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun idx ↦ ‖τ.toGNS (u idx -
            ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), cu idx l r s • e l r s)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (eqP.symm (i, j)))
      exact hsingle.trans_lt herr
    have hu_eq : u (eqP.symm (i, j)) = ux i j := by simp [u]
    rw [hu_eq] at hsq
    dsimp only [ε'] at hsq
    nlinarith [norm_nonneg (τ.toGNS (ux i j - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
      cu (eqP.symm (i, j)) l r s • e l r s)), div_pos hε hC_pos]
  have hdiff : x i - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c i l r s • e l r s =
      ∑ j : Fin 4, cx i j • (ux i j -
        ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
          cu (eqP.symm (i, j)) l r s • e l r s) := by
    have h1 : ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c i l r s • e l r s =
        ∑ j : Fin 4, cx i j • ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
          cu (eqP.symm (i, j)) l r s • e l r s := by
      dsimp only [c]
      simp_rw [Finset.sum_smul, mul_smul]
      calc ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), ∑ j : Fin 4,
              cx i j • cu (eqP.symm (i, j)) l r s • e l r s
          = ∑ l : Fin L, ∑ r : Fin (k l), ∑ j : Fin 4, ∑ s : Fin (k l),
              cx i j • cu (eqP.symm (i, j)) l r s • e l r s :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ l : Fin L, ∑ j : Fin 4, ∑ r : Fin (k l), ∑ s : Fin (k l),
              cx i j • cu (eqP.symm (i, j)) l r s • e l r s :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j : Fin 4, ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
              cx i j • cu (eqP.symm (i, j)) l r s • e l r s := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ ↦ by
            simp_rw [← Finset.smul_sum]
    rw [hux_eq i, h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have hsum_cx : ∑ j : Fin 4, ‖cx i j‖ < C_max := by
    have hle : ∑ j : Fin 4, ‖cx i j‖ ≤ ∑ i' : Fin n, ∑ j : Fin 4, ‖cx i' j‖ :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i)
    dsimp only [C_max]; linarith
  calc ‖τ.toGNS (x i - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c i l r s • e l r s)‖
      = ‖∑ j : Fin 4, cx i j • τ.toGNS (ux i j -
          ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
            cu (eqP.symm (i, j)) l r s • e l r s)‖ := by
        rw [hdiff, map_sum τ.toGNS]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ map_smul τ.toGNS _ _
    _ ≤ ∑ j : Fin 4, ‖cx i j‖ * ‖τ.toGNS (ux i j -
          ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
            cu (eqP.symm (i, j)) l r s • e l r s)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
    _ ≤ ∑ j : Fin 4, ‖cx i j‖ * (ε / C_max) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbu_lt j).le (norm_nonneg _)
    _ = (∑ j : Fin 4, ‖cx i j‖) * (ε / C_max) := (Finset.sum_mul _ _ _).symm
    _ < C_max * (ε / C_max) := mul_lt_mul_of_pos_right hsum_cx (div_pos hε hC_pos)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end TracialExhaustion

end VonNeumannAlgebra
