/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CentralBisection

import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Hypertrace on General Injective Finite Tracial von Neumann Algebras

This module generalizes the hypertrace construction from `StandardHypertrace` to arbitrary
injective concrete von Neumann algebras `M : VonNeumannAlgebra H` equipped with a faithful
normal (`IsUltraweakNormLimit`) tracial state `τ : M →ₚ[ℂ] ℂ`, without assuming `M` is a factor
or has a dimension function `D`.

## Main theorems

* `VonNeumannAlgebra.exists_hypertrace_of_isInjective_tracial`: every injective concrete von
  Neumann algebra admitting a faithful ultraweak-norm-limit tracial state `τ` admits a hypertrace
  `Φ : (τ.GNS →L[ℂ] τ.GNS) →ₚ[ℂ] ℂ` extending `τ` and centralizing `τ.gnsStarAlgHom`.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped ComplexOrder ENNReal InnerProductSpace InnerProduct ContinuousLinearMap

namespace VonNeumannAlgebra

section FiniteHypertrace

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Given a unit vector `ξ : H` and a faithful ultraweak-norm-limit state `τ` on `M`, produces a
nonzero projection `e₁ : M` and a constant `0 < c` such that `(e₁ : H →L[ℂ] H) ξ ≠ 0` and for
every subprojection `p ≤ e₁`, `(⟪ξ, (p : H →L[ℂ] H) ξ⟫_ℂ).re ≤ c * (τ p).re`. -/
lemma exists_proj_oscillation_bound_tracial {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (ξ : H) (hξ_norm : ‖ξ‖ = 1) :
    ∃ (e₁ : M) (c : ℝ), IsStarProjection e₁ ∧ 0 < c ∧
      (e₁ : H →L[ℂ] H) ξ ≠ 0 ∧
      ∀ p : M, IsStarProjection p → StarProjection.ProjLe p e₁ →
        (⟪ξ, (p : H →L[ℂ] H) ξ⟫_ℂ).re ≤ c * (τ p).re := by
  let P₀ : Set (Set M) :=
    {S | (∀ z ∈ S, IsStarProjection z ∧ z ≠ 0 ∧ (z : H →L[ℂ] H) ξ = 0) ∧
      S.Pairwise fun z₁ z₂ ↦ z₁ * z₂ = 0}
  obtain ⟨S₀, hS₀P, hS₀max⟩ := zorn_subset P₀ fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun z ⟨T, hTc, hzT⟩ ↦ (hc hTc).1 z hzT,
      fun z₁ ⟨T₁, hT₁, hz₁⟩ z₂ ⟨T₂, hT₂, hz₂⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hz₁) hz₂ hne) (fun h ↦ (hc hT₁).2 hz₁ (h hz₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let N₀ : M := projSupFamily fun u : S₀ ↦ u.val
  have hN₀_proj : IsStarProjection N₀ := isStarProjection_projSupFamily _
  have hN₀_ξ : (N₀ : H →L[ℂ] H) ξ = 0 := by
    let K₀ : Submodule ℂ H := ⨆ u : S₀, (u.val : H →L[ℂ] H).range.topologicalClosure
    have hN₀_def : (N₀ : H →L[ℂ] H) = K₀.topologicalClosure.starProjection :=
      projSupFamily_def _
    rw [hN₀_def, Submodule.starProjection_apply_eq_zero_iff K₀.topologicalClosure,
      Submodule.mem_orthogonal]
    intro y hy
    have hker : K₀.topologicalClosure ≤ LinearMap.ker (innerSL ℂ ξ).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun u ↦ ?_)
        (isClosed_singleton.preimage (innerSL ℂ ξ).continuous)
      refine Submodule.topologicalClosure_minimal _ ?_
        (isClosed_singleton.preimage (innerSL ℂ ξ).continuous)
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change ⟪ξ, (u.val : H →L[ℂ] H) v⟫_ℂ = 0
      have hu_sa := (M.isStarProjection_coe (hS₀P.1 u.val u.property).1).isSelfAdjoint
      have huξ : (u.val : H →L[ℂ] H) ξ = 0 := (hS₀P.1 u.val u.property).2.2
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hu_sa.star_eq, huξ, inner_zero_left]
    exact inner_eq_zero_symm.mp (hker hy)
  let s : M := 1 - N₀
  have hs_proj : IsStarProjection s := hN₀_proj.one_sub
  have hs_ξ : (s : H →L[ℂ] H) ξ = ξ := by
    change (1 - (N₀ : H →L[ℂ] H)) ξ = ξ
    rw [sub_apply, one_apply_eq_self, hN₀_ξ, sub_zero]
  have hs_ne : s ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : M ↦ (x : H →L[ℂ] H) ξ) h0
    rw [hs_ξ] at h1
    change ξ = 0 at h1
    rw [h1, norm_zero] at hξ_norm
    norm_num at hξ_norm
  have hs_nz_ξ : ∀ p : M, IsStarProjection p → StarProjection.ProjLe p s →
      p ≠ 0 → (p : H →L[ℂ] H) ξ ≠ 0 := by
    intro p hp hps hp0 hpξ
    have hpN₀ : p * N₀ = 0 := by
      have h1 := hps.mul_eq
      dsimp [s] at h1
      rw [mul_sub, mul_one] at h1
      exact sub_eq_self.mp h1
    have horth : ∀ u ∈ S₀, p * u = 0 ∧ u * p = 0 := fun u hu ↦ by
      have huN₀ : StarProjection.ProjLe u N₀ :=
        projLe_projSupFamily (fun v : S₀ ↦ v.val) (fun v ↦ (hS₀P.1 v.val v.property).1) ⟨u, hu⟩
      have hpu : p * u = 0 := by
        calc p * u = p * (u * N₀) := by rw [huN₀.mul_eq]
          _ = p * (N₀ * u) := by
              rw [huN₀.mul_eq, huN₀.mul_eq_right (hS₀P.1 u hu).1 hN₀_proj]
          _ = (p * N₀) * u := by rw [mul_assoc]
          _ = 0 := by rw [hpN₀, zero_mul]
      exact ⟨hpu, StarProjection.mul_eq_zero_symm_of_isStarProjection hp (hS₀P.1 u hu).1 hpu⟩
    have hp_not_mem : p ∉ S₀ := fun hmem ↦
      hp0 (by rw [← hp.isIdempotentElem.eq]; exact (horth p hmem).1)
    have hins : insert p S₀ ∈ P₀ := by
      refine ⟨?_, ?_⟩
      · rintro z (rfl | hz)
        · exact ⟨hp, hp0, hpξ⟩
        · exact hS₀P.1 z hz
      · rintro z₁ (rfl | hz₁) z₂ (rfl | hz₂) hne
        · exact absurd rfl hne
        · exact (horth z₂ hz₂).1
        · exact (horth z₁ hz₁).2
        · exact hS₀P.2 hz₁ hz₂ hne
    exact hp_not_mem (hS₀max hins (Set.subset_insert _ _) (Set.mem_insert _ _))
  have hτs_pos : 0 < (τ s).re := by
    have hτs_nn : 0 ≤ (τ s).re := (positiveLinearMap_map_proj_nonneg_im_zero τ hs_proj).1
    have hτs_ne : (τ s).re ≠ 0 := by
      intro h0
      have hτs_zero : τ (star s * s) = 0 := by
        rw [hs_proj.isSelfAdjoint.star_eq, hs_proj.isIdempotentElem.eq]
        exact Complex.ext h0 (positiveLinearMap_map_proj_nonneg_im_zero τ hs_proj).2
      exact hs_ne (hfaith s hτs_zero)
    exact lt_of_le_of_ne hτs_nn hτs_ne.symm
  let c : ℝ := 2 / (τ s).re
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let P₁ : Set (Set M) :=
    {S | (∀ q ∈ S, IsStarProjection q ∧ q ≠ 0 ∧ StarProjection.ProjLe q s ∧
        c * (τ q).re ≤ (⟪ξ, (q : H →L[ℂ] H) ξ⟫_ℂ).re) ∧
      S.Pairwise fun q₁ q₂ ↦ q₁ * q₂ = 0}
  obtain ⟨S₁, hS₁P, hS₁max⟩ := zorn_subset P₁ fun ch hch hchain ↦
    ⟨⋃₀ ch, ⟨fun q ⟨T, hTc, hqT⟩ ↦ (hch hTc).1 q hqT,
      fun q₁ ⟨T₁, hT₁, hq₁⟩ q₂ ⟨T₂, hT₂, hq₂⟩ hne ↦ (hchain.total hT₁ hT₂).elim
        (fun h ↦ (hch hT₂).2 (h hq₁) hq₂ hne) (fun h ↦ (hch hT₁).2 hq₁ (h hq₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let Q : M := projSupFamily fun u : S₁ ↦ u.val
  have hQ_proj : IsStarProjection Q := isStarProjection_projSupFamily _
  have hQ_le : StarProjection.ProjLe Q s :=
    projSupFamily_projLe (fun u : S₁ ↦ (hS₁P.1 u.val u.property).1) hs_proj
      fun u ↦ (hS₁P.1 u.val u.property).2.2.1
  have hτQ_bound : c * (τ Q).re ≤ 1 := by
    have hhas : HasSum (fun u : S₁ ↦ c * (τ u.val).re) (c * (τ Q).re) :=
      (hasSum_trace_projSupFamily_of_isUltraweakNormLimit hτ_ul hfaith
        (fun u : S₁ ↦ u.val) (fun u ↦ (hS₁P.1 u.val u.property).1)
        (fun u₁ u₂ hne ↦ hS₁P.2 u₁.property u₂.property (fun h ↦ hne (Subtype.ext h)))).mul_left c
    refine le_of_tendsto hhas (Filter.Eventually.of_forall fun F ↦ ?_)
    have hF_proj : IsStarProjection (∑ u ∈ F, u.val) :=
      isStarProjection_finset_sum F (fun u : S₁ ↦ u.val)
        (fun u _ ↦ (hS₁P.1 u.val u.property).1)
        (fun u₁ _ u₂ _ hne ↦ hS₁P.2 u₁.property u₂.property (fun h ↦ hne (Subtype.ext h)))
    have hF_norm : ‖(∑ u ∈ F, u.val : M)‖ ≤ 1 := norm_isStarProjection_le_one hF_proj
    have hF_inner_le : (⟪ξ, ((∑ u ∈ F, u.val : M) : H →L[ℂ] H) ξ⟫_ℂ).re ≤ 1 := by
      calc (⟪ξ, ((∑ u ∈ F, u.val : M) : H →L[ℂ] H) ξ⟫_ℂ).re
          ≤ ‖⟪ξ, ((∑ u ∈ F, u.val : M) : H →L[ℂ] H) ξ⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖ξ‖ * ‖((∑ u ∈ F, u.val : M) : H →L[ℂ] H) ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖(∑ u ∈ F, u.val : M)‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left
              (((∑ u ∈ F, u.val : M) : H →L[ℂ] H).le_opNorm ξ) (norm_nonneg _)
        _ ≤ 1 * (1 * 1) := by
            rw [hξ_norm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hF_norm zero_le_one) zero_le_one
        _ = 1 := by norm_num
    have hF_inner_sum : (⟪ξ, ((∑ u ∈ F, u.val : M) : H →L[ℂ] H) ξ⟫_ℂ).re =
        ∑ u ∈ F, (⟪ξ, (u.val : H →L[ℂ] H) ξ⟫_ℂ).re := by
      have hcoe : ((∑ u ∈ F, u.val : M) : H →L[ℂ] H) = ∑ u ∈ F, (u.val : H →L[ℂ] H) :=
        map_sum M.toStarSubalgebra.subtype _ _
      rw [hcoe, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    calc ∑ u ∈ F, c * (τ u.val).re
        ≤ ∑ u ∈ F, (⟪ξ, (u.val : H →L[ℂ] H) ξ⟫_ℂ).re :=
          Finset.sum_le_sum fun u _ ↦ (hS₁P.1 u.val u.property).2.2.2
      _ = (⟪ξ, ((∑ u ∈ F, u.val : M) : H →L[ℂ] H) ξ⟫_ℂ).re := hF_inner_sum.symm
      _ ≤ 1 := hF_inner_le
  have hτQ_half : (τ Q).re ≤ (τ s).re / 2 := by
    have h1 : c * (τ Q).re ≤ 1 := hτQ_bound
    dsimp [c] at h1
    rw [div_mul_eq_mul_div, div_le_one hτs_pos] at h1
    linarith
  let e₁ : M := s - Q
  have he₁_proj : IsStarProjection e₁ := hQ_le.isStarProjection_sub hQ_proj hs_proj
  have he₁_le : StarProjection.ProjLe e₁ s := by
    rw [StarProjection.projLe_iff]; dsimp [e₁]
    rw [sub_mul, hs_proj.isIdempotentElem.eq, hQ_le.mul_eq]
  have hτe₁_pos : 0 < (τ e₁).re := by
    have hsub : (τ e₁).re = (τ s).re - (τ Q).re := by
      dsimp [e₁]; rw [map_sub, Complex.sub_re]
    linarith
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have hz : (τ e₁).re = 0 := by rw [h0, map_zero, Complex.zero_re]
    linarith
  have he₁_ξ : (e₁ : H →L[ℂ] H) ξ ≠ 0 := hs_nz_ξ e₁ he₁_proj he₁_le he₁_ne
  refine ⟨e₁, c, he₁_proj, hc_pos, he₁_ξ, fun p hp hpe₁ ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    rw [h0, ZeroMemClass.coe_zero, zero_apply, inner_zero_right, Complex.zero_re,
      map_zero, Complex.zero_re, mul_zero] at hgt
    exact lt_irrefl 0 hgt
  have hps : StarProjection.ProjLe p s := hpe₁.trans he₁_le
  have hpQ : p * Q = 0 := by
    have h1 := hpe₁.mul_eq
    dsimp [e₁] at h1
    rw [mul_sub, hps.mul_eq] at h1
    exact sub_eq_self.mp h1
  have horth : ∀ u ∈ S₁, p * u = 0 ∧ u * p = 0 := fun u hu ↦ by
    have huQ : StarProjection.ProjLe u Q :=
      projLe_projSupFamily (fun v : S₁ ↦ v.val) (fun v ↦ (hS₁P.1 v.val v.property).1) ⟨u, hu⟩
    have hpu : p * u = 0 := by
      calc p * u = p * (u * Q) := by rw [huQ.mul_eq]
        _ = p * (Q * u) := by
            rw [huQ.mul_eq, huQ.mul_eq_right (hS₁P.1 u hu).1 hQ_proj]
        _ = (p * Q) * u := by rw [mul_assoc]
        _ = 0 := by rw [hpQ, zero_mul]
    exact ⟨hpu, StarProjection.mul_eq_zero_symm_of_isStarProjection hp (hS₁P.1 u hu).1 hpu⟩
  have hp_not_mem : p ∉ S₁ := fun hmem ↦
    hp_ne (by rw [← hp.isIdempotentElem.eq]; exact (horth p hmem).1)
  have hins : insert p S₁ ∈ P₁ := by
    refine ⟨?_, ?_⟩
    · rintro q (rfl | hq)
      · exact ⟨hp, hp_ne, hps, hgt.le⟩
      · exact hS₁P.1 q hq
    · rintro q₁ (rfl | hq₁) q₂ (rfl | hq₂) hne
      · exact absurd rfl hne
      · exact (horth q₂ hq₂).1
      · exact (horth q₁ hq₁).2
      · exact hS₁P.2 hq₁ hq₂ hne
  exact hp_not_mem (hS₁max hins (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- On an injective von Neumann algebra with a faithful ultraweak-norm-limit tracial state `τ`,
every nonzero projection `P ∈ M'` dominates the initial projection of a nonzero `M`-equivariant
partial isometry `V : H →L[ℂ] K`. -/
private lemma exists_equivariant_partialIsometry_under_tracial {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    (π : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hπ_apply : ∀ a b : M, π a (ι b) = ι (a * b))
    (hnorm_sq : ∀ a : M, ‖ι a‖ ^ 2 = (τ (star a * a)).re)
    (hdense : DenseRange ι)
    (P : H →L[ℂ] H) (hPp : IsStarProjection P) (hPnz : P ≠ 0)
    (hPcomm : ∀ a : M, P * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * P) :
    ∃ V : H →L[ℂ] K,
      V ≠ 0 ∧ IsStarProjection (V† ∘L V) ∧
      P ∘L (V† ∘L V) = V† ∘L V ∧
      (∀ a : M, V ∘L (a : H →L[ℂ] H) = π a ∘L V) := by
  have ⟨v₀, hv₀⟩ : ∃ v₀ : H, P v₀ ≠ 0 := by
    by_contra h; push Not at h; exact hPnz (ContinuousLinearMap.ext h)
  set w₀ : H := P v₀
  set ξ : H := (‖w₀‖⁻¹ : ℂ) • w₀
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hPξ : P ξ = ξ := by
    change P ((‖w₀‖⁻¹ : ℂ) • P v₀) = (‖w₀‖⁻¹ : ℂ) • P v₀
    rw [map_smul]
    congr 1
    exact congrArg (fun T : H →L[ℂ] H ↦ T v₀) hPp.isIdempotentElem.eq
  obtain ⟨e₁, c, he₁p, hc_pos, he₁_ξ, hosc⟩ :=
    exists_proj_oscillation_bound_tracial hfaith hτ_ul ξ hξ_norm
  have he₁_norm_pos : 0 < ‖(e₁ : H →L[ℂ] H) ξ‖ ^ 2 :=
    sq_pos_iff.mpr (norm_ne_zero_iff.mpr he₁_ξ)
  have hbound_sq : ∀ x : M,
      ‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ^ 2 ≤ c * ‖ι x‖ ^ 2 := fun x ↦ by
    set A : M := e₁ * (star x * x) * e₁
    have hA_eq : A = star (x * e₁) * (x * e₁) := by
      simp only [A, star_mul, he₁p.isSelfAdjoint.star_eq, mul_assoc]
    have hA : 0 ≤ A := hA_eq ▸ star_mul_self_nonneg (x * e₁)
    have he₁A : e₁ * A = A := by
      simp only [A, ← mul_assoc, he₁p.isIdempotentElem.eq]
    have hnorm_eq : ‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ^ 2 =
        (⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ).re := by
      have h1 : ⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ =
          ((‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hA_eq]
        change ⟪ξ, (star ((x * e₁ : M) : H →L[ℂ] H) *
          ((x * e₁ : M) : H →L[ℂ] H)) ξ⟫_ℂ = _
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        simp [mul_apply_eq_comp]
      rw [h1, Complex.ofReal_re]
    have hw_le_τA : (⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ).re ≤ c * (τ A).re := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set C : ℝ := ‖A‖ + 1
      have hC : 0 < C := by positivity
      have hA_le : A ≤ (C : ℂ) • (1 : M) := by
        have h1 : A ≤ (‖A‖ : ℂ) • (1 : M) := by
          have := hA.isSelfAdjoint.le_algebraMap_norm_self
          simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using this
        have h2 : (‖A‖ : ℂ) • (1 : M) ≤ (C : ℂ) • (1 : M) := by
          have hsub : (0 : M) ≤ ((C - ‖A‖ : ℝ) : ℂ) • (1 : M) := by
            have hnn : 0 ≤ C - ‖A‖ := by linarith
            have hsq : ((C - ‖A‖ : ℝ) : ℂ) • (1 : M) =
                star ((Real.sqrt (C - ‖A‖) : ℂ) • (1 : M)) *
                  ((Real.sqrt (C - ‖A‖) : ℂ) • (1 : M)) := by
              rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
                smul_mul_smul, one_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
            rw [hsq]; exact star_mul_self_nonneg _
          have heq : (C : ℂ) • (1 : M) - (‖A‖ : ℂ) • (1 : M) =
              ((C - ‖A‖ : ℝ) : ℂ) • (1 : M) := by
            rw [← sub_smul, Complex.ofReal_sub]
          exact sub_nonneg.mp (heq ▸ hsub)
        exact h1.trans h2
      obtain ⟨Knat, hK_gt⟩ := exists_nat_gt (C / δ)
      have hK_pos : 0 < Knat := by
        by_contra h0
        have hK0 : Knat = 0 := Nat.eq_zero_of_not_pos h0
        rw [hK0, Nat.cast_zero] at hK_gt
        exact not_lt.mpr (by positivity : (0 : ℝ) ≤ C / δ) hK_gt
      have hCK_lt : C / (Knat : ℝ) < δ :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < Knat)).mpr
          (by have := (div_lt_iff₀ hδ).mp hK_gt; linarith)
      obtain ⟨hlo, hhi⟩ := spectral_sandwich hA hC hA_le hK_pos
      have hw_mono : ∀ {a b : M}, a ≤ b →
          (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re ≤
            (⟪ξ, (b : H →L[ℂ] H) ξ⟫_ℂ).re := by
        intro a b hab
        have h0 : 0 ≤ ((b - a : M) : H →L[ℂ] H) :=
          Subtype.coe_le_coe.mpr (sub_nonneg.mpr hab)
        have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).inner_nonneg_right ξ
        have hre := (Complex.nonneg_iff.mp hpos).1
        change 0 ≤ (⟪ξ, ((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) ξ⟫_ℂ).re at hre
        rw [sub_apply, inner_sub_right, Complex.sub_re] at hre
        linarith
      have hτ_mono : ∀ {a b : M}, a ≤ b → (τ a).re ≤ (τ b).re := fun {a b} hab ↦ by
        have h0 := map_nonneg τ (sub_nonneg.mpr hab)
        rw [map_sub] at h0
        have hre := (Complex.nonneg_iff.mp h0).1
        rw [Complex.sub_re] at hre
        linarith
      let pStep : ℕ → M := fun m ↦ spectralProjGt A hA ((m : ℝ) * C / (Knat : ℝ))
      have hw_upper : (⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ).re ≤
          C / (Knat : ℝ) + (C / (Knat : ℝ)) *
            ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re := by
        have h := hw_mono hhi
        have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → M),
            (⟪ξ, ((∑ m ∈ s, f m : M) : H →L[ℂ] H) ξ⟫_ℂ).re =
              ∑ m ∈ s, (⟪ξ, (f m : H →L[ℂ] H) ξ⟫_ℂ).re := fun s f ↦ by
          have hval : ((∑ m ∈ s, f m : M) : H →L[ℂ] H) =
              ∑ m ∈ s, (f m : H →L[ℂ] H) :=
            map_sum M.toStarSubalgebra.subtype f s
          rw [hval, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
        have hrhs : (⟪ξ, ((((C / (Knat : ℝ) : ℝ) : ℂ) •
            ∑ m ∈ Finset.range Knat, pStep m : M) : H →L[ℂ] H) ξ⟫_ℂ).re =
            (C / (Knat : ℝ)) *
              ∑ m ∈ Finset.range Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re := by
          change (⟪ξ, (((C / (Knat : ℝ) : ℝ) : ℂ) •
            ((∑ m ∈ Finset.range Knat, pStep m : M) : H →L[ℂ] H)) ξ⟫_ℂ).re = _
          rw [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hsum_apply]
        have hrange : Finset.range Knat = insert 0 (Finset.Ico 1 Knat) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have hsum_split :
            ∑ m ∈ Finset.range Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re =
            (⟪ξ, (pStep 0 : H →L[ℂ] H) ξ⟫_ℂ).re +
              ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re := by
          rw [hrange, Finset.sum_insert (by simp)]
        have hp0_le : (⟪ξ, (pStep 0 : H →L[ℂ] H) ξ⟫_ℂ).re ≤ 1 := by
          have h1 : (⟪ξ, (pStep 0 : H →L[ℂ] H) ξ⟫_ℂ).re ≤
              (⟪ξ, ((1 : M) : H →L[ℂ] H) ξ⟫_ℂ).re :=
            hw_mono (isStarProjection_spectralProjGt A hA
              ((0 : ℕ) * C / (Knat : ℝ))).le_one
          have h2 : (⟪ξ, ((1 : M) : H →L[ℂ] H) ξ⟫_ℂ).re = 1 := by
            change (⟪ξ, (1 : H →L[ℂ] H) ξ⟫_ℂ).re = 1
            rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ_norm]
            norm_num
          linarith
        have hstep1 : (⟪ξ, (A : H →L[ℂ] H) ξ⟫_ℂ).re ≤
            (C / (Knat : ℝ)) * ((⟪ξ, (pStep 0 : H →L[ℂ] H) ξ⟫_ℂ).re +
              ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re) := by
          rw [← hsum_split, ← hrhs]; exact h
        have hCK_nn : 0 ≤ C / (Knat : ℝ) := by positivity
        nlinarith
      have hsum_le :
          ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re ≤
          c * ∑ m ∈ Finset.Ico 1 Knat, (τ (pStep m)).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have htm_pos : 0 < (m : ℝ) * C / (Knat : ℝ) := by
          have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
          positivity
        have hple := spectralProjGt_projLe_of_corner he₁p hA he₁A htm_pos
        have hpp := isStarProjection_spectralProjGt A hA ((m : ℝ) * C / (Knat : ℝ))
        exact hosc _ hpp hple
      have hτ_lo : (C / (Knat : ℝ)) *
          ∑ m ∈ Finset.Ico 1 Knat, (τ (pStep m)).re ≤ (τ A).re := by
        have h := hτ_mono hlo
        rw [map_smul, map_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum] at h
        exact h
      have hstep : (C / (Knat : ℝ)) *
          ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re ≤
          c * (τ A).re := by
        calc (C / (Knat : ℝ)) *
              ∑ m ∈ Finset.Ico 1 Knat, (⟪ξ, (pStep m : H →L[ℂ] H) ξ⟫_ℂ).re
            ≤ (C / (Knat : ℝ)) * (c * ∑ m ∈ Finset.Ico 1 Knat, (τ (pStep m)).re) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = c * ((C / (Knat : ℝ)) * ∑ m ∈ Finset.Ico 1 Knat, (τ (pStep m)).re) := by ring
          _ ≤ c * (τ A).re := mul_le_mul_of_nonneg_left hτ_lo hc_pos.le
      linarith
    have hτA_le : (τ A).re ≤ ‖ι x‖ ^ 2 := by
      rw [hnorm_sq, hA_eq, hτ_tr.2 (star (x * e₁)) (x * e₁)]
      have hdiff_nn : 0 ≤ x * star x - (x * e₁) * star (x * e₁) := by
        have heq : x * star x - (x * e₁) * star (x * e₁) = x * (1 - e₁) * star x := by
          rw [star_mul, he₁p.isSelfAdjoint.star_eq]
          have h1 : x * e₁ * (e₁ * star x) = x * e₁ * star x := by
            rw [mul_assoc, ← mul_assoc e₁ e₁, he₁p.isIdempotentElem.eq, mul_assoc]
          rw [h1, mul_sub, sub_mul, mul_one]
        rw [heq]
        exact star_right_conjugate_nonneg he₁p.one_sub.nonneg x
      have h0 := map_nonneg τ hdiff_nn
      rw [map_sub, hτ_tr.2 x (star x)] at h0
      have hre := (Complex.nonneg_iff.mp h0).1
      rw [Complex.sub_re] at hre
      linarith
    rw [hnorm_eq]
    exact hw_le_τA.trans (mul_le_mul_of_nonneg_left hτA_le hc_pos.le)
  have hbound : ∀ x : M,
      ‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ≤ Real.sqrt c * ‖ι x‖ := fun x ↦ by
    have hsq := hbound_sq x
    have hrhs : (Real.sqrt c * ‖ι x‖) ^ 2 = c * ‖ι x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_pos.le]
    have hle : ‖(x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)‖ ^ 2 ≤
        (Real.sqrt c * ‖ι x‖) ^ 2 := hrhs ▸ hsq
    exact le_of_sq_le_sq hle (by positivity)
  let f : M →ₗ[ℂ] H :=
    { toFun := fun x ↦ (x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)
      map_add' := fun x y ↦ by
        change ((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) _ = _
        rw [add_apply]
      map_smul' := fun r x ↦ by
        change (r • (x : H →L[ℂ] H)) _ = _
        rw [smul_apply, RingHom.id_apply] }
  let T : K →L[ℂ] H := f.extendOfNorm ι.toLinearMap
  have hT_eq : ∀ x : M, T (ι x) = (x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ) := fun x ↦
    LinearMap.extendOfNorm_eq hdense ⟨Real.sqrt c, hbound⟩ x
  have hT_nz : T ≠ 0 := by
    intro h0
    have h1 := congrArg (fun S : K →L[ℂ] H ↦ S (ι 1)) h0
    rw [hT_eq 1, zero_apply] at h1
    change (e₁ : H →L[ℂ] H) ξ = 0 at h1
    rw [h1, norm_zero, zero_pow two_ne_zero] at he₁_norm_pos
    exact lt_irrefl 0 he₁_norm_pos
  have hT_equiv : ∀ a : M, T ∘L π a = (a : H →L[ℂ] H) ∘L T := fun a ↦ by
    ext z
    refine hdense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) z
    rintro _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, hπ_apply, hT_eq]
    rfl
  have hPT : P ∘L T = T := by
    ext z
    refine hdense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) z
    rintro _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, hT_eq]
    have h1 : P ((x : H →L[ℂ] H) ((e₁ : H →L[ℂ] H) ξ)) =
        (x : H →L[ℂ] H) (P ((e₁ : H →L[ℂ] H) ξ)) :=
      congrArg (fun S : H →L[ℂ] H ↦ S ((e₁ : H →L[ℂ] H) ξ)) (hPcomm x)
    have h2 : P ((e₁ : H →L[ℂ] H) ξ) = (e₁ : H →L[ℂ] H) (P ξ) :=
      congrArg (fun S : H →L[ℂ] H ↦ S ξ) (hPcomm e₁)
    rw [h1, h2, hPξ]
  set U : K →L[ℂ] H := T.polarFactor
  set V : H →L[ℂ] K := U†
  have hU_nz : U ≠ 0 := by
    intro h0
    have h1 : U ∘L T.modulus = T := T.polarFactor_comp_modulus
    rw [h0, ContinuousLinearMap.zero_comp] at h1
    exact hT_nz h1.symm
  have hV_nz : V ≠ 0 := fun h0 ↦
    hU_nz (by simpa [V] using congrArg ContinuousLinearMap.adjoint h0)
  have hV_proj : IsStarProjection (V† ∘L V) := by
    have heq : V† ∘L V = T.range.topologicalClosure.starProjection := by
      simpa [V, ContinuousLinearMap.adjoint_adjoint] using T.polarFactor_comp_adjoint_polarFactor
    rw [heq]
    exact _root_.isStarProjection_starProjection
  have hPV : P ∘L (V† ∘L V) = V† ∘L V := by
    have hPU : P ∘L U = U := by
      ext z
      have hz : U z ∈ T.range.topologicalClosure := by
        rw [← T.range_polarFactor]; exact ⟨z, rfl⟩
      have hclosed : IsClosed {y : H | P y = y} :=
        isClosed_eq P.continuous continuous_id
      have hsub : (T.range : Set H) ⊆ {y : H | P y = y} := by
        rintro _ ⟨w, rfl⟩
        exact congrArg (fun S : K →L[ℂ] H ↦ S w) hPT
      exact (hclosed.closure_subset_iff.mpr hsub) hz
    change P ∘L (U†† ∘L U†) = U†† ∘L U†
    rw [ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_assoc, hPU]
  have hU_equiv : ∀ a : M, U ∘L π a = (a : H →L[ℂ] H) ∘L U := fun a ↦ by
    have hTadj_equiv : ∀ b : M, T† ∘L (b : H →L[ℂ] H) = π b ∘L T† := fun b ↦ by
      have h := congrArg ContinuousLinearMap.adjoint (hT_equiv (star b))
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, star_star] at h
      have hsb : star ((star b : M) : H →L[ℂ] H) = (b : H →L[ℂ] H) := by
        change star (star (b : H →L[ℂ] H)) = (b : H →L[ℂ] H); exact star_star _
      rw [hsb] at h
      exact h.symm
    have hcomm_gram : Commute (π a) (T† ∘L T) := by
      change π a ∘L (T† ∘L T) = (T† ∘L T) ∘L π a
      rw [← ContinuousLinearMap.comp_assoc, ← hTadj_equiv a,
        ContinuousLinearMap.comp_assoc, ← hT_equiv a, ← ContinuousLinearMap.comp_assoc]
    have hcomm_mod : T.modulus ∘L π a = π a ∘L T.modulus :=
      (T.commute_modulus_of_commute hcomm_gram).symm
    have hon_ker : ∀ z ∈ T.ker,
        (U ∘L π a) z = ((a : H →L[ℂ] H) ∘L U) z := fun z hz ↦ by
      have haz : π a z ∈ T.ker := by
        rw [LinearMap.mem_ker] at hz ⊢
        change T z = 0 at hz
        change T (π a z) = 0
        have h := congrArg (fun S : K →L[ℂ] H ↦ S z) (hT_equiv a)
        simp only [ContinuousLinearMap.comp_apply] at h
        rw [h, hz, map_zero]
      simp only [ContinuousLinearMap.comp_apply, U, T.polarFactor_apply_of_mem_ker hz,
        T.polarFactor_apply_of_mem_ker haz, map_zero]
    have hon_orth : ∀ z ∈ T.kerᗮ, (U ∘L π a) z = ((a : H →L[ℂ] H) ∘L U) z := by
      have hclosed : IsClosed {z : K | (U ∘L π a) z = ((a : H →L[ℂ] H) ∘L U) z} :=
        isClosed_eq (by fun_prop) (by fun_prop)
      have hsub : (T.modulus.range : Set K) ⊆
          {z : K | (U ∘L π a) z = ((a : H →L[ℂ] H) ∘L U) z} := by
        rintro _ ⟨w, rfl⟩
        change U (π a (T.modulus w)) = (a : H →L[ℂ] H) (U (T.modulus w))
        have h1 : π a (T.modulus w) = T.modulus (π a w) :=
          congrArg (fun S : K →L[ℂ] K ↦ S w) hcomm_mod.symm
        rw [h1]
        have h2 : ∀ u : K, U (T.modulus u) = T u := fun u ↦
          congrArg (fun S : K →L[ℂ] H ↦ S u) T.polarFactor_comp_modulus
        rw [h2, h2]
        exact congrArg (fun S : K →L[ℂ] H ↦ S w) (hT_equiv a)
      intro z hz
      rw [← T.topologicalClosure_range_modulus] at hz
      exact (hclosed.closure_subset_iff.mpr hsub) hz
    ext z
    have hsplit : z = T.ker.starProjection z + (z - T.ker.starProjection z) := by abel
    have h1 : T.ker.starProjection z ∈ T.ker := Submodule.starProjection_apply_mem T.ker z
    have h2 : z - T.ker.starProjection z ∈ T.kerᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (K := T.ker) z
    rw [hsplit, map_add, map_add, hon_ker _ h1, hon_orth _ h2]
  have hV_equiv : ∀ a : M, V ∘L (a : H →L[ℂ] H) = π a ∘L V := fun a ↦ by
    have h := congrArg ContinuousLinearMap.adjoint (hU_equiv (star a))
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, star_star] at h
    have hsa : star ((star a : M) : H →L[ℂ] H) = (a : H →L[ℂ] H) := by
      change star (star (a : H →L[ℂ] H)) = (a : H →L[ℂ] H); exact star_star _
    rw [hsa] at h
    exact h.symm
  exact ⟨V, hV_nz, hV_proj, hPV, hV_equiv⟩

/-- Zorn maximality produces a set of `M`-equivariant partial isometries `V : H →L[ℂ] K` whose
initial projections are pairwise orthogonal and resolve the identity strongly. -/
private lemma exists_equivariant_isometry_resolution_tracial {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    (π : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hπ_apply : ∀ a b : M, π a (ι b) = ι (a * b))
    (hnorm_sq : ∀ a : M, ‖ι a‖ ^ 2 = (τ (star a * a)).re)
    (hdense : DenseRange ι) :
    ∃ s : Set (H →L[ℂ] K),
      (∀ V ∈ s, ∀ a : M, V ∘L (a : H →L[ℂ] H) = π a ∘L V) ∧
      (∀ x : H, HasSum (fun V : s ↦ ‖V.val x‖ ^ 2) (‖x‖ ^ 2)) ∧
      (∀ x : H, HasSum (fun V : s ↦ (V.val† ∘L V.val) x) x) := by
  let ℱ : Set (Set (H →L[ℂ] K)) :=
    {s | (∀ V ∈ s, V ≠ 0 ∧ IsStarProjection (V† ∘L V) ∧
            ∀ a : M, V ∘L (a : H →L[ℂ] H) = π a ∘L V) ∧
         (∀ V₁ ∈ s, ∀ V₂ ∈ s, V₁ ≠ V₂ →
            (V₁† ∘L V₁) ∘L (V₂† ∘L V₂) = 0)}
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c →
      ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := fun c hc hch ↦ by
    refine ⟨⋃₀ c, ⟨fun V ⟨s, hsc, hVs⟩ ↦ (hc hsc).1 V hVs,
      fun V₁ ⟨s₁, hs₁, hV₁⟩ V₂ ⟨s₂, hs₂, hV₂⟩ hne ↦ ?_⟩,
      fun s hsc ↦ Set.subset_sUnion_of_mem hsc⟩
    rcases hch.total hs₁ hs₂ with h12 | h21
    · exact (hc hs₂).2 V₁ (h12 hV₁) V₂ hV₂ hne
    · exact (hc hs₁).2 V₁ hV₁ V₂ (h21 hV₂) hne
  obtain ⟨s, hs_mem, hs_max⟩ := zorn_subset ℱ hchain
  have : DecidableEq s := Classical.decEq s
  set K₀ : Submodule ℂ H := ⨆ V ∈ s, (V† ∘L V).range
  set Ksub : Submodule ℂ H := K₀.topologicalClosure
  have hK_closed : IsClosed (Ksub : Set H) := K₀.isClosed_topologicalClosure
  have : CompleteSpace Ksub := hK_closed.completeSpace_coe
  set Q : H →L[ℂ] H := Ksub.starProjection
  set P : H →L[ℂ] H := 1 - Q
  have hQp : IsStarProjection Q := _root_.isStarProjection_starProjection
  have hPp : IsStarProjection P := hQp.one_sub
  have hcomm_V : ∀ V ∈ s, ∀ a : M,
      (V† ∘L V) * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * (V† ∘L V) := fun V hVs a ↦ by
    have heq := (hs_mem.1 V hVs).2.2 a
    have heq_adj : V† ∘L π a = (a : H →L[ℂ] H) ∘L V† := by
      have h := congrArg ContinuousLinearMap.adjoint ((hs_mem.1 V hVs).2.2 (star a))
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, star_star] at h
      have hsa : star ((star a : M) : H →L[ℂ] H) = (a : H →L[ℂ] H) := by
        change star (star (a : H →L[ℂ] H)) = (a : H →L[ℂ] H); exact star_star _
      rw [hsa] at h
      exact h.symm
    change (V† ∘L V) ∘L (a : H →L[ℂ] H) = (a : H →L[ℂ] H) ∘L (V† ∘L V)
    rw [ContinuousLinearMap.comp_assoc, heq, ← ContinuousLinearMap.comp_assoc,
      heq_adj, ContinuousLinearMap.comp_assoc]
  have hK_inv : ∀ a : M, ∀ y ∈ Ksub, (a : H →L[ℂ] H) y ∈ Ksub := fun a ↦ by
    have hclosed : IsClosed {y : H | (a : H →L[ℂ] H) y ∈ Ksub} :=
      hK_closed.preimage (a : H →L[ℂ] H).continuous
    have hK0 : (K₀ : Set H) ⊆ {y : H | (a : H →L[ℂ] H) y ∈ Ksub} := by
      have hsub : K₀ ≤ Submodule.comap (a : H →L[ℂ] H).toLinearMap Ksub := by
        refine iSup₂_le fun V hVs ↦ ?_
        rintro _ ⟨x, rfl⟩
        change (a : H →L[ℂ] H) ((V† ∘L V) x) ∈ Ksub
        have h1 : (a : H →L[ℂ] H) ((V† ∘L V) x) = (V† ∘L V) ((a : H →L[ℂ] H) x) :=
          (congrArg (fun S : H →L[ℂ] H ↦ S x) (hcomm_V V hVs a)).symm
        rw [h1]
        exact K₀.le_topologicalClosure (Submodule.mem_iSup_of_mem V
          (Submodule.mem_iSup_of_mem hVs ⟨(a : H →L[ℂ] H) x, rfl⟩))
      exact fun y hy ↦ hsub hy
    exact fun y hy ↦ (hclosed.closure_subset_iff.mpr hK0) hy
  have hQcomm : ∀ a : M, Q * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * Q := fun a ↦ by
    ext x
    change Q ((a : H →L[ℂ] H) x) = (a : H →L[ℂ] H) (Q x)
    have hsplit : x = Q x + (x - Q x) := by abel
    have hQx : Q x ∈ Ksub := Submodule.starProjection_apply_mem Ksub x
    have hQx_orth : x - Q x ∈ Ksubᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have haQx : (a : H →L[ℂ] H) (Q x) ∈ Ksub := hK_inv a (Q x) hQx
    have ha_orth : (a : H →L[ℂ] H) (x - Q x) ∈ Ksubᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu' : (star a : H →L[ℂ] H) u ∈ Ksub := hK_inv (star a) u hu
      have hadj : ⟪u, (a : H →L[ℂ] H) (x - Q x)⟫_ℂ =
          ⟪(star a : H →L[ℂ] H) u, x - Q x⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [hadj]
      exact (Submodule.mem_orthogonal Ksub _).mp hQx_orth _ hu'
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, Submodule.starProjection_eq_self_iff.mpr haQx,
      (Submodule.starProjection_apply_eq_zero_iff Ksub).mpr ha_orth, add_zero]
  have hPcomm : ∀ a : M, P * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * P := fun a ↦ by
    change (1 - Q) * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * (1 - Q)
    rw [sub_mul, mul_sub, one_mul, mul_one, hQcomm a]
  have hP0 : P = 0 := by
    by_contra hPnz
    obtain ⟨V₀, hV₀_nz, hV₀_proj, hPV₀, hV₀_equiv⟩ :=
      exists_equivariant_partialIsometry_under_tracial hτ_tr hfaith hτ_ul π ι hπ_apply
        hnorm_sq hdense P hPp hPnz hPcomm
    have hP_orth_s : ∀ V ∈ s, P ∘L (V† ∘L V) = 0 := fun V hVs ↦ by
      ext x
      have hxK : (V† ∘L V) x ∈ Ksub :=
        K₀.le_topologicalClosure (Submodule.mem_iSup_of_mem V
          (Submodule.mem_iSup_of_mem hVs ⟨x, rfl⟩))
      change (1 - Ksub.starProjection) ((V† ∘L V) x) = 0
      rw [sub_apply, one_apply_eq_self, Submodule.starProjection_eq_self_iff.mpr hxK, sub_self]
    have horth_left : ∀ V ∈ s, (V₀† ∘L V₀) ∘L (V† ∘L V) = 0 := fun V hVs ↦ by
      have hV₀P : (V₀† ∘L V₀) ∘L P = V₀† ∘L V₀ := by
        have h := congrArg ContinuousLinearMap.adjoint hPV₀
        rw [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.star_eq_adjoint, hPp.isSelfAdjoint.star_eq,
          hV₀_proj.isSelfAdjoint.star_eq] at h
        exact h
      calc (V₀† ∘L V₀) ∘L (V† ∘L V)
          = ((V₀† ∘L V₀) ∘L P) ∘L (V† ∘L V) := by rw [hV₀P]
        _ = (V₀† ∘L V₀) ∘L (P ∘L (V† ∘L V)) := by rw [ContinuousLinearMap.comp_assoc]
        _ = 0 := by rw [hP_orth_s V hVs, ContinuousLinearMap.comp_zero]
    have horth_right : ∀ V ∈ s, (V† ∘L V) ∘L (V₀† ∘L V₀) = 0 := fun V hVs ↦ by
      have h := congrArg ContinuousLinearMap.adjoint (horth_left V hVs)
      rw [ContinuousLinearMap.adjoint_comp, map_zero, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint, hV₀_proj.isSelfAdjoint.star_eq,
        (hs_mem.1 V hVs).2.1.isSelfAdjoint.star_eq] at h
      exact h
    have hV₀_not_mem : V₀ ∉ s := fun hmem ↦ by
      have h0 := horth_left V₀ hmem
      have hidem : (V₀† ∘L V₀) ∘L (V₀† ∘L V₀) = V₀† ∘L V₀ := hV₀_proj.isIdempotentElem.eq
      rw [hidem] at h0
      have hnorm : ‖V₀‖ ^ 2 = 0 := by
        rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, h0, norm_zero]
      exact hV₀_nz (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    have hins_mem : insert V₀ s ∈ ℱ := by
      refine ⟨?_, ?_⟩
      · rintro V (rfl | hVs)
        · exact ⟨hV₀_nz, hV₀_proj, hV₀_equiv⟩
        · exact hs_mem.1 V hVs
      · rintro V₁ (rfl | hV₁) V₂ (rfl | hV₂) hne
        · exact (hne rfl).elim
        · exact horth_left V₂ hV₂
        · exact horth_right V₁ hV₁
        · exact hs_mem.2 V₁ hV₁ V₂ hV₂ hne
    exact hV₀_not_mem (hs_max hins_mem (Set.subset_insert V₀ s) (Set.mem_insert V₀ s))
  have hQ1 : Q = 1 := (sub_eq_zero.mp hP0).symm
  have hK_top : Ksub = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx := Submodule.starProjection_apply_mem Ksub x
    simpa [Q, hQ1] using hx
  have hQF_proj : ∀ F : Finset s, IsStarProjection (∑ V ∈ F, (V.val† ∘L V.val)) := fun F ↦ by
    refine ⟨?_, ?_⟩
    · change (∑ V ∈ F, (V.val† ∘L V.val)) * (∑ V ∈ F, (V.val† ∘L V.val)) =
        ∑ V ∈ F, (V.val† ∘L V.val)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun V hVF ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single V]
      · exact (hs_mem.1 V.val V.property).2.1.isIdempotentElem.eq
      · intro W _ hWV
        exact hs_mem.2 V.val V.property W.val W.property (fun h ↦ hWV (Subtype.ext h.symm))
      · intro h; exact (h hVF).elim
    · rw [IsSelfAdjoint, star_sum]
      exact Finset.sum_congr rfl fun V _ ↦ (hs_mem.1 V.val V.property).2.1.isSelfAdjoint.star_eq
  have hQF_vec : ∀ (F : Finset s) (x : H),
      ‖x - (∑ V ∈ F, (V.val† ∘L V.val)) x‖ ^ 2 = ‖x‖ ^ 2 - ∑ V ∈ F, ‖V.val x‖ ^ 2 := fun F x ↦ by
    set QF : H →L[ℂ] H := ∑ V ∈ F, (V.val† ∘L V.val)
    have hQpF : IsStarProjection QF := hQF_proj F
    have hre_sq : ∀ r : ℝ, ((RCLike.ofReal (K := ℂ) r) ^ 2).re = r ^ 2 := fun r ↦ by
      rw [← map_pow]; exact Complex.ofReal_re (r ^ 2)
    have h1 : ‖x - QF x‖ ^ 2 = ‖x‖ ^ 2 - (⟪x, QF x⟫_ℂ).re := by
      have h0 : ⟪x - QF x, x - QF x⟫_ℂ = ⟪x, x⟫_ℂ - ⟪x, QF x⟫_ℂ := by
        have hself : ⟪QF x, QF x⟫_ℂ = ⟪x, QF x⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            hQpF.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hQpF.isIdempotentElem.eq]
        have hsym : ⟪QF x, x⟫_ℂ = ⟪x, QF x⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            hQpF.isSelfAdjoint.star_eq]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hself, hsym]
        ring
      have hre := congrArg Complex.re h0
      simp only [inner_self_eq_norm_sq_to_K, Complex.sub_re, hre_sq] at hre
      exact hre
    have h2 : (⟪x, QF x⟫_ℂ).re = ∑ V ∈ F, ‖V.val x‖ ^ 2 := by
      simp only [QF, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact hre_sq ‖V.val x‖
    rw [h1, h2]
  have hK0_fin : ∀ y ∈ K₀, ∃ F₀ : Finset s,
      ∀ F : Finset s, F₀ ⊆ F → (∑ V ∈ F, (V.val† ∘L V.val)) y = y := by
    intro y hy
    have hmem : y ∈ Submodule.span ℂ (⋃ V ∈ s, ((V† ∘L V).range : Set H)) := by
      have hspan : K₀ ≤ Submodule.span ℂ (⋃ V ∈ s, ((V† ∘L V).range : Set H)) :=
        iSup₂_le fun V hVs _ hx ↦ Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨V, hVs, hx⟩)
      exact hspan hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro z hz
      rw [Set.mem_iUnion₂] at hz
      obtain ⟨V, hVs, x, rfl⟩ := hz
      refine ⟨{⟨V, hVs⟩}, fun F hF ↦ ?_⟩
      have hVF : (⟨V, hVs⟩ : s) ∈ F := hF (Finset.mem_singleton_self _)
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single ⟨V, hVs⟩]
      · exact congrArg (fun S : H →L[ℂ] H ↦ S x) (hs_mem.1 V hVs).2.1.isIdempotentElem.eq
      · intro W _ hWV
        exact congrArg (fun S : H →L[ℂ] H ↦ S x)
          (hs_mem.2 W.val W.property V hVs (fun h ↦ hWV (Subtype.ext h)))
      · intro h; exact (h hVF).elim
    · exact ⟨∅, fun _ _ ↦ map_zero _⟩
    · rintro y₁ y₂ _ _ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
      refine ⟨F₁ ∪ F₂, fun F hF ↦ ?_⟩
      rw [map_add, hF₁ F (Finset.subset_union_left.trans hF),
        hF₂ F (Finset.subset_union_right.trans hF)]
    · rintro c y₁ _ ⟨F₁, hF₁⟩
      exact ⟨F₁, fun F hF ↦ by rw [map_smul, hF₁ F hF]⟩
  have hhasSum_vec : ∀ x : H, HasSum (fun V : s ↦ (V.val† ∘L V.val) x) x := fun x ↦ by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hx_mem : x ∈ closure (K₀ : Set H) := by
      have h : x ∈ Ksub := hK_top ▸ Submodule.mem_top
      exact h
    rw [Metric.mem_closure_iff] at hx_mem
    obtain ⟨y, hyK0, hxy⟩ := hx_mem ε hε
    obtain ⟨F₀, hF₀⟩ := hK0_fin y hyK0
    refine ⟨F₀, fun F hF ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hsum_eq : ∑ V ∈ F, (V.val† ∘L V.val) x = (∑ V ∈ F, (V.val† ∘L V.val)) x := by
      rw [FunLike.coe_sum, Finset.sum_apply]
    rw [hsum_eq]
    have hdiff : x - (∑ V ∈ F, (V.val† ∘L V.val)) x =
        (1 - ∑ V ∈ F, (V.val† ∘L V.val)) (x - y) := by
      rw [sub_apply, one_apply_eq_self, map_sub, hF₀ F hF]
      abel
    rw [hdiff]
    have hPnorm : ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val))‖ ≤ 1 := by
      have hp := (hQF_proj F).one_sub
      have hsq : ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val))‖ ^ 2 = ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val))‖ := by
        rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
      nlinarith [norm_nonneg (1 - ∑ V ∈ F, (V.val† ∘L V.val))]
    calc ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val)) (x - y)‖
        ≤ ‖(1 - ∑ V ∈ F, (V.val† ∘L V.val))‖ * ‖x - y‖ :=
          (1 - ∑ V ∈ F, (V.val† ∘L V.val)).le_opNorm _
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hPnorm (norm_nonneg _)
      _ = dist x y := by rw [one_mul, dist_eq_norm]
      _ < ε := hxy
  have hhasSum_norm : ∀ x : H,
      HasSum (fun V : s ↦ ‖V.val x‖ ^ 2) (‖x‖ ^ 2) := fun x ↦ by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hv := hhasSum_vec x
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hv
    obtain ⟨F₀, hF₀⟩ := hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨F₀, fun F hF ↦ ?_⟩
    have hdist : ‖x - (∑ V ∈ F, (V.val† ∘L V.val)) x‖ < Real.sqrt ε := by
      have h := hF₀ F hF
      rw [dist_eq_norm, norm_sub_rev] at h
      simpa [FunLike.coe_sum, Finset.sum_apply] using h
    have hdiff_eq := hQF_vec F x
    rw [Real.dist_eq, abs_sub_comm]
    have hnn : 0 ≤ ‖x‖ ^ 2 - ∑ V ∈ F, ‖V.val x‖ ^ 2 := by rw [← hdiff_eq]; positivity
    rw [abs_of_nonneg hnn, ← hdiff_eq]
    calc ‖x - (∑ V ∈ F, (V.val† ∘L V.val)) x‖ ^ 2
        < (Real.sqrt ε) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg (x - (∑ V ∈ F, (V.val† ∘L V.val)) x)]) hdist
      _ = ε := Real.sq_sqrt hε.le
  exact ⟨s, fun V hV ↦ (hs_mem.1 V hV).2.2, hhasSum_norm, hhasSum_vec⟩

/-- Representation-generalized hypertrace on `B(K)` for any injective finite tracial `(M, τ)`. -/
lemma exists_hypertrace_of_rep_tracial {M : VonNeumannAlgebra H}
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    (π : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : M →L[ℂ] K)
    (hπ_apply : ∀ a b : M, π a (ι b) = ι (a * b))
    (hnorm_sq : ∀ a : M, ‖ι a‖ ^ 2 = (τ (star a * a)).re)
    (hdense : DenseRange ι) :
    ∃ Φ : (K →L[ℂ] K) →ₚ[ℂ] ℂ,
      Φ 1 = 1 ∧
      (∀ a : M, Φ (π a) = τ a) ∧
      (∀ (a : M) (S : K →L[ℂ] K), Φ (π a * S) = Φ (S * π a)) := by
  obtain ⟨s, hs_equiv, hs_norm, hs_vec⟩ :=
    exists_equivariant_isometry_resolution_tracial hτ_tr hfaith hτ_ul π ι hπ_apply hnorm_sq hdense
  have hs_summable : ∀ (S : K →L[ℂ] K) (x y : H),
      Summable (fun V : s ↦ ⟪S (V.val y), V.val x⟫_ℂ) := fun S x y ↦ by
    have hmaj : Summable (fun V : s ↦ (‖S‖ / 2) * (‖V.val y‖ ^ 2 + ‖V.val x‖ ^ 2)) :=
      ((hs_norm y).summable.add (hs_norm x).summable).mul_left (‖S‖ / 2)
    refine Summable.of_norm_bounded hmaj fun V ↦ ?_
    have hsq : ‖V.val y‖ * ‖V.val x‖ ≤ (‖V.val y‖ ^ 2 + ‖V.val x‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖V.val y‖ - ‖V.val x‖)]
    calc ‖⟪S (V.val y), V.val x⟫_ℂ‖
        ≤ ‖S (V.val y)‖ * ‖V.val x‖ := norm_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖V.val y‖) * ‖V.val x‖ :=
          mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
      _ = ‖S‖ * (‖V.val y‖ * ‖V.val x‖) := by ring
      _ ≤ ‖S‖ * ((‖V.val y‖ ^ 2 + ‖V.val x‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hsq (norm_nonneg S)
      _ = (‖S‖ / 2) * (‖V.val y‖ ^ 2 + ‖V.val x‖ ^ 2) := by ring
  have hs_bound : ∀ (S : K →L[ℂ] K) (x y : H),
      ‖∑' V : s, ⟪S (V.val y), V.val x⟫_ℂ‖ ≤ ‖S‖ * ‖y‖ * ‖x‖ := fun S x y ↦ by
    refine le_of_tendsto (hs_summable S x y).hasSum.norm
      (Filter.Eventually.of_forall fun F ↦ ?_)
    have hcs : ∑ V ∈ F, ‖V.val y‖ * ‖V.val x‖ ≤
        Real.sqrt (∑ V ∈ F, ‖V.val y‖ ^ 2) * Real.sqrt (∑ V ∈ F, ‖V.val x‖ ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq F
        (fun V : s ↦ ‖V.val y‖) (fun V : s ↦ ‖V.val x‖)
      have hr : (Real.sqrt (∑ V ∈ F, ‖V.val y‖ ^ 2) *
          Real.sqrt (∑ V ∈ F, ‖V.val x‖ ^ 2)) ^ 2 =
          (∑ V ∈ F, ‖V.val y‖ ^ 2) * (∑ V ∈ F, ‖V.val x‖ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have h1 : (∑ V ∈ F, ‖V.val y‖ * ‖V.val x‖) ^ 2 ≤
          (Real.sqrt (∑ V ∈ F, ‖V.val y‖ ^ 2) *
            Real.sqrt (∑ V ∈ F, ‖V.val x‖ ^ 2)) ^ 2 :=
        hr.symm ▸ h
      exact le_of_sq_le_sq h1 (by positivity)
    have hFy : ∑ V ∈ F, ‖V.val y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← (hs_norm y).tsum_eq]
      exact (hs_norm y).summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
    have hFx : ∑ V ∈ F, ‖V.val x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← (hs_norm x).tsum_eq]
      exact (hs_norm x).summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
    calc ‖∑ V ∈ F, ⟪S (V.val y), V.val x⟫_ℂ‖
        ≤ ∑ V ∈ F, ‖⟪S (V.val y), V.val x⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ V ∈ F, ‖S‖ * (‖V.val y‖ * ‖V.val x‖) := Finset.sum_le_sum fun V _ ↦ by
          calc ‖⟪S (V.val y), V.val x⟫_ℂ‖
              ≤ ‖S (V.val y)‖ * ‖V.val x‖ := norm_inner_le_norm _ _
            _ ≤ (‖S‖ * ‖V.val y‖) * ‖V.val x‖ :=
                mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
            _ = ‖S‖ * (‖V.val y‖ * ‖V.val x‖) := by ring
      _ = ‖S‖ * ∑ V ∈ F, ‖V.val y‖ * ‖V.val x‖ := by rw [← Finset.mul_sum]
      _ ≤ ‖S‖ * (Real.sqrt (∑ V ∈ F, ‖V.val y‖ ^ 2) *
            Real.sqrt (∑ V ∈ F, ‖V.val x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (norm_nonneg S)
      _ ≤ ‖S‖ * (Real.sqrt (‖y‖ ^ 2) * Real.sqrt (‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt hFy) (Real.sqrt_le_sqrt hFx)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg S)
      _ = ‖S‖ * ‖y‖ * ‖x‖ := by
          rw [Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x)]; ring
  let φ_func : (K →L[ℂ] K) → H → StrongDual ℂ H := fun S y ↦
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' V : s, ⟪S (V.val y), V.val x⟫_ℂ
        map_add' := fun x₁ x₂ ↦ by
          simp_rw [map_add, inner_add_right]
          exact (hs_summable S x₁ y).tsum_add (hs_summable S x₂ y)
        map_smul' := fun c x ↦ by
          simp_rw [map_smul, inner_smul_right, RingHom.id_apply]
          exact tsum_mul_left }
      (‖S‖ * ‖y‖) (fun x ↦ hs_bound S x y)
  let Ψfun : (K →L[ℂ] K) → (H →L[ℂ] H) := fun S ↦
    LinearMap.mkContinuous
      { toFun := fun y ↦ (InnerProductSpace.toDual ℂ H).symm (φ_func S y)
        map_add' := fun y₁ y₂ ↦ by
          refine ext_inner_right ℂ fun x ↦ ?_
          rw [inner_add_left]
          have h : ∀ y : H, ⟪(InnerProductSpace.toDual ℂ H).symm (φ_func S y), x⟫_ℂ =
              ∑' V : s, ⟪S (V.val y), V.val x⟫_ℂ := fun y ↦ by
            have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
              ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func S y))
            rw [InnerProductSpace.toDual_apply_apply] at h0
            exact h0
          rw [h, h, h]
          simp_rw [map_add, inner_add_left]
          exact (hs_summable S x y₁).tsum_add (hs_summable S x y₂)
        map_smul' := fun c y ↦ by
          refine ext_inner_right ℂ fun x ↦ ?_
          rw [RingHom.id_apply, inner_smul_left]
          have h : ∀ w : H, ⟪(InnerProductSpace.toDual ℂ H).symm (φ_func S w), x⟫_ℂ =
              ∑' V : s, ⟪S (V.val w), V.val x⟫_ℂ := fun w ↦ by
            have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
              ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func S w))
            rw [InnerProductSpace.toDual_apply_apply] at h0
            exact h0
          rw [h, h]
          simp_rw [map_smul, inner_smul_left]
          exact tsum_mul_left }
      ‖S‖ (fun y ↦ by
        change ‖(InnerProductSpace.toDual ℂ H).symm (φ_func S y)‖ ≤ _
        rw [(InnerProductSpace.toDual ℂ H).symm.norm_map]
        exact LinearMap.mkContinuous_norm_le _ (by positivity) _)
  have hΨ_inner : ∀ (S : K →L[ℂ] K) (x y : H),
      ⟪x, Ψfun S y⟫_ℂ = ∑' V : s, ⟪V.val x, S (V.val y)⟫_ℂ := fun S x y ↦ by
    have h1 : ⟪Ψfun S y, x⟫_ℂ = ∑' V : s, ⟪S (V.val y), V.val x⟫_ℂ := by
      have h0 := congrArg (fun f : StrongDual ℂ H ↦ f x)
        ((InnerProductSpace.toDual ℂ H).apply_symm_apply (φ_func S y))
      rw [InnerProductSpace.toDual_apply_apply] at h0
      exact h0
    rw [← inner_conj_symm, h1]
    have hconj := (Complex.conjCLE.toContinuousLinearMap.map_tsum (hs_summable S x y))
    simpa [inner_conj_symm] using hconj
  have hΨ_summable_xy : ∀ (S : K →L[ℂ] K) (x y : H),
      Summable (fun V : s ↦ ⟪V.val x, S (V.val y)⟫_ℂ) := fun S x y ↦ by
    have h := ((hs_summable S x y).hasSum.map Complex.conjCLE.toLinearMap
      Complex.conjCLE.continuous).summable
    simpa [Function.comp_def, inner_conj_symm] using h
  let Ψ : (K →L[ℂ] K) →ₚ[ℂ] (H →L[ℂ] H) :=
    PositiveLinearMap.mk₀
      { toFun := Ψfun
        map_add' := fun S₁ S₂ ↦ by
          refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
          rw [add_apply, inner_add_right, hΨ_inner, hΨ_inner, hΨ_inner]
          simp_rw [add_apply, inner_add_right]
          exact (hΨ_summable_xy S₁ x y).tsum_add (hΨ_summable_xy S₂ x y)
        map_smul' := fun c S ↦ by
          refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
          rw [RingHom.id_apply, smul_apply, inner_smul_right, hΨ_inner, hΨ_inner]
          simp_rw [smul_apply, inner_smul_right]
          exact tsum_mul_left }
      (fun S hS ↦ by
        rw [ContinuousLinearMap.nonneg_iff_isPositive]
        have hSpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hS
        refine ⟨?_, fun x ↦ ?_⟩
        · intro x y
          change ⟪Ψfun S x, y⟫_ℂ = ⟪x, Ψfun S y⟫_ℂ
          rw [← inner_conj_symm (Ψfun S x) y, hΨ_inner, hΨ_inner]
          have hconj := Complex.conjCLE.toContinuousLinearMap.map_tsum (hΨ_summable_xy S y x)
          change Complex.conjCLE.toContinuousLinearMap (∑' V : s, ⟪V.val y, S (V.val x)⟫_ℂ) = _
          rw [hconj]
          refine tsum_congr fun V ↦ ?_
          change (starRingEnd ℂ) ⟪V.val y, S (V.val x)⟫_ℂ = ⟪V.val x, S (V.val y)⟫_ℂ
          rw [inner_conj_symm]
          exact hSpos.1 (V.val x) (V.val y)
        · change 0 ≤ (Ψfun S).reApplyInnerSelf x
          rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm,
            RCLike.conj_re, RCLike.re_eq_complex_re,
            hΨ_inner, ← Complex.reCLM_apply, Complex.reCLM.map_tsum (hΨ_summable_xy S x x)]
          refine tsum_nonneg fun V ↦ ?_
          have hV := hSpos.2 (V.val x)
          rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm,
            RCLike.conj_re, RCLike.re_eq_complex_re] at hV
          exact hV)
  have hΨ1 : Ψ 1 = 1 := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    change ⟪x, Ψfun 1 y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hΨ_inner]
    have h1 : ∀ V : s, ⟪V.val x, (1 : K →L[ℂ] K) (V.val y)⟫_ℂ =
        ⟪x, (V.val† ∘L V.val) y⟫_ℂ := fun V ↦ by
      simp [ContinuousLinearMap.adjoint_inner_right]
    simp_rw [h1]
    have hinner := (InnerProductSpace.toDual ℂ H x).map_tsum (hs_vec y).summable
    rw [(hs_vec y).tsum_eq] at hinner
    simpa [InnerProductSpace.toDual_apply_apply] using hinner.symm
  have hΨ_left : ∀ (a : M) (S : K →L[ℂ] K),
      Ψ (π a * S) = (a : H →L[ℂ] H) * Ψ S := fun a S ↦ by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    change ⟪x, Ψfun (π a * S) y⟫_ℂ = ⟪x, ((a : H →L[ℂ] H) * Ψfun S) y⟫_ℂ
    rw [hΨ_inner, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hΨ_inner]
    refine tsum_congr fun V ↦ ?_
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    have heq := congrArg (fun T : H →L[ℂ] K ↦ T x) (hs_equiv V.val V.property (star a))
    simp only [ContinuousLinearMap.comp_apply] at heq
    rw [← heq]
    rfl
  have hΨ_right : ∀ (S : K →L[ℂ] K) (a : M),
      Ψ (S * π a) = Ψ S * (a : H →L[ℂ] H) := fun S a ↦ by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    change ⟪x, Ψfun (S * π a) y⟫_ℂ = ⟪x, (Ψfun S * (a : H →L[ℂ] H)) y⟫_ℂ
    rw [hΨ_inner, mul_apply_eq_comp, hΨ_inner]
    refine tsum_congr fun V ↦ ?_
    rw [mul_apply_eq_comp]
    have heq := congrArg (fun T : H →L[ℂ] K ↦ T y) (hs_equiv V.val V.property a)
    simp only [ContinuousLinearMap.comp_apply] at heq
    rw [← heq]
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hM
  let Φ : (K →L[ℂ] K) →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun S ↦ τ (E (Ψ S))
        map_add' := fun S₁ S₂ ↦ by rw [map_add, map_add, map_add]
        map_smul' := fun c S ↦ by rw [map_smul, map_smul, map_smul, RingHom.id_apply] }
      (fun S hS ↦ map_nonneg τ (map_nonneg E (map_nonneg Ψ hS)))
  refine ⟨Φ, ?_, ?_, ?_⟩
  · change τ (E (Ψ 1)) = 1
    rw [hΨ1, map_one E, hτ_tr.1]
  · intro a
    change τ (E (Ψ (π a))) = τ a
    have h1 : Ψ (π a) = (a : H →L[ℂ] H) * Ψ 1 := by
      simpa using hΨ_left a 1
    rw [h1, hΨ1, mul_one]
    change τ (E (M.toStarSubalgebra.subtype a)) = τ a
    rw [E.map_inclusion a]
  · intro a S
    change τ (E (Ψ (π a * S))) = τ (E (Ψ (S * π a)))
    rw [hΨ_left a S, hΨ_right S a]
    change τ (E (M.toStarSubalgebra.subtype a * Ψ S)) =
      τ (E (Ψ S * M.toStarSubalgebra.subtype a))
    rw [E.map_mul_left a (Ψ S), E.map_mul_right (Ψ S) a, hτ_tr.2]

/-- **Existence of a hypertrace on an injective finite tracial von Neumann algebra**:
if `M` is injective and admits a faithful ultraweak-norm-limit tracial state `τ`, then there exists
a positive linear functional `Φ : (τ.GNS →L[ℂ] τ.GNS) →ₚ[ℂ] ℂ` with `Φ 1 = 1`,
`Φ (τ.gnsStarAlgHom a) = τ a`, and `Φ (τ.gnsStarAlgHom a * S) = Φ (S * τ.gnsStarAlgHom a)`. -/
theorem exists_hypertrace_of_isInjective_tracial {M : VonNeumannAlgebra H}
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ) :
    ∃ Φ : (τ.GNS →L[ℂ] τ.GNS) →ₚ[ℂ] ℂ,
      Φ 1 = 1 ∧
      (∀ a : M, Φ (τ.gnsStarAlgHom a) = τ a) ∧
      (∀ (a : M) (S : τ.GNS →L[ℂ] τ.GNS),
        Φ (τ.gnsStarAlgHom a * S) = Φ (S * τ.gnsStarAlgHom a)) :=
  exists_hypertrace_of_rep_tracial hM hτ_tr hfaith hτ_ul τ.gnsStarAlgHom τ.toGNS
    (gnsStarAlgHom_apply_toGNS τ) (norm_toGNS_sq_eq_re τ) τ.denseRange_toGNS

end FiniteHypertrace

end VonNeumannAlgebra
