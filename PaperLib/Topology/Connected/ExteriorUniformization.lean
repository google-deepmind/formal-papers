/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular

/-!
# Exterior Uniformization Connectivity Criterion and Open Annuli

This module establishes the connectivity of open annuli `{w : E | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` in
real normed spaces of dimension strictly greater than `1` (and in particular `ℂ`) for all
`0 ≤ r₁ < r₂`, together with a point-set topological connectivity criterion for nonempty compact
sets `K` admitting an exterior uniformization `Φ : Kᶜ → {w | r₀ < ‖w‖}` with continuous
inverse, continuous modulus `z ↦ ‖Φ z‖` on `Kᶜ` tending to `r₀` at `K`, and separation from `r₀`
near infinity.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Topology.Connected.isConnected_norm_Ioo`: open annuli
  `{w : E | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` are connected for all `0 ≤ r₁ < r₂` when `1 < Module.rank ℝ E`.
* `PaperLib.Topology.Connected.isConnected_complex_annulus`: open planar annuli
  `{w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` are connected for all `0 ≤ r₁ < r₂`.
* `PaperLib.Topology.Connected.isConnected_of_exterior_uniformization_normed`: general normed-space
  connectivity criterion for nonempty compact sets admitting an exterior uniformization.
* `PaperLib.Topology.Connected.isConnected_of_exterior_uniformization`: planar (`ℂ`) exterior
  uniformization connectivity criterion for exterior maps onto `{w : ℂ | 1 < ‖w‖}`.
* `PaperLib.Topology.Connected.isConnected_of_exterior_uniformization_of_potential`: Green-potential
  specialization with `‖Φ z‖ = Real.exp (G z)` for a continuous function `G` vanishing on `K`.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Chapter 10.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, Chapter 3.
* Nicolae Mihalache, Francois Vigneron, *Factorization of the quadratic Misiurewicz-Thurston
  polynomials*, arXiv:2506.17662 (2025) (source licensed under CC BY 4.0).
-/

open Filter Metric Set
open scoped Topology

namespace PaperLib.Topology.Connected

public section

/-- In any real normed space of dimension strictly greater than `1`, the open annulus
`{w : E | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` is connected for all `0 ≤ r₁ < r₂`. -/
theorem isConnected_norm_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    IsConnected {w : E | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
  have himg : (fun p : ℝ × E ↦ p.1 • p.2) '' (Ioo r₁ r₂ ×ˢ sphere (0 : E) 1) =
      {w : E | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := by
    ext w
    simp only [mem_image, mem_prod, mem_Ioo, mem_sphere_zero_iff_norm, Prod.exists, mem_ofPred_eq]
    constructor
    · rintro ⟨t, v, ⟨⟨ht₁, ht₂⟩, hv⟩, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (hr₁.trans_lt ht₁).le, hv, mul_one]
      exact ⟨ht₁, ht₂⟩
    · rintro ⟨hw₁, hw₂⟩
      have hw_pos : 0 < ‖w‖ := hr₁.trans_lt hw₁
      refine ⟨‖w‖, ‖w‖⁻¹ • w, ⟨⟨hw₁, hw₂⟩, ?_⟩, smul_inv_smul₀ hw_pos.ne' w⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  rw [← himg]
  exact ((isConnected_Ioo hr).prod (isConnected_sphere hE 0 zero_le_one)).image _
    (continuous_fst.smul continuous_snd).continuousOn

/-- For all `0 ≤ r₁ < r₂`, the open planar annulus `{w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` is connected. -/
theorem isConnected_complex_annulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    IsConnected {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} :=
  isConnected_norm_Ioo (by rw [Complex.rank_real_complex]; norm_num) hr₁ hr

private lemma exists_non_interior_of_nonempty_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) :
    ∃ p ∈ K, p ∉ interior K := by
  by_contra h
  push Not at h
  have hopen : IsOpen K := interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset h)
  have hclopen : IsClopen K := ⟨hK_compact.isClosed, hopen⟩
  have huniv : K = univ := hclopen.eq_univ hK_ne
  obtain ⟨R, hR⟩ := hK_compact.isBounded.subset_closedBall (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : E := ((max R 0 + 1) / ‖v‖) • v
  have hx_mem : x ∈ closedBall (0 : E) R := hR (huniv ▸ mem_univ x)
  have hx_norm : ‖x‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
  rw [mem_closedBall, dist_zero_right, hx_norm] at hx_mem
  linarith [le_max_left R 0]

private lemma exists_annulus_preimage_in_open {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup F]
    {K K₁ U₁ U₂ : Set E} {Φ : E → F} {Ψ : F → E} {r₀ r : ℝ} (hr : r₀ < r)
    (hK₁_ne : K₁.Nonempty) (hK₁_compact : IsCompact K₁)
    (hK₁_sub_K : K₁ ⊆ K) (hK₁_sub_U₁ : K₁ ⊆ U₁) (hU₁_open : IsOpen U₁)
    (hK_sub : K ⊆ K₁ ∪ U₂) (hU_disj : Disjoint U₁ U₂)
    (hΦ_maps : MapsTo Φ Kᶜ {w : F | r₀ < ‖w‖})
    (hΨ_left : LeftInvOn Ψ Φ Kᶜ)
    (hΦ_norm_bdry : ∀ p ∈ K, Tendsto (fun z : E ↦ ‖Φ z‖) (𝓝[Kᶜ] p) (𝓝 r₀)) :
    ((Ψ '' {w : F | r₀ < ‖w‖ ∧ ‖w‖ < r}) ∩ U₁).Nonempty := by
  obtain ⟨p, hpK₁, hp_nint⟩ := exists_non_interior_of_nonempty_compact hK₁_ne hK₁_compact
  have hpU₁ : p ∈ U₁ := hK₁_sub_U₁ hpK₁
  have hpK : p ∈ K := hK₁_sub_K hpK₁
  have hev_norm : ∀ᶠ z in 𝓝 p, z ∈ Kᶜ → ‖Φ z‖ < r :=
    eventually_nhdsWithin_iff.mp ((hΦ_norm_bdry p hpK).eventually (isOpen_Iio.mem_nhds hr))
  have hev_both : ∀ᶠ z in 𝓝 p, z ∈ U₁ ∧ (z ∈ Kᶜ → ‖Φ z‖ < r) :=
    Filter.Eventually.and (hU₁_open.mem_nhds hpU₁) hev_norm
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hev_both
  have hnot_sub : ¬ ball p ρ ⊆ K₁ := fun hsub ↦
    hp_nint (mem_interior.mpr ⟨ball p ρ, hsub, isOpen_ball, mem_ball_self hρ_pos⟩)
  rw [not_subset] at hnot_sub
  obtain ⟨z, hz_ball, hz_nK₁⟩ := hnot_sub
  have ⟨hzU₁, hznorm⟩ := hρ hz_ball
  have hz_nK : z ∉ K := by
    intro hzK
    rcases hK_sub hzK with hzK₁ | hzU₂
    · exact hz_nK₁ hzK₁
    · exact Set.disjoint_left.mp hU_disj hzU₁ hzU₂
  have hz_gt : r₀ < ‖Φ z‖ := hΦ_maps hz_nK
  have hz_lt : ‖Φ z‖ < r := hznorm hz_nK
  exact ⟨z, ⟨Φ z, ⟨hz_gt, hz_lt⟩, hΨ_left hz_nK⟩, hzU₁⟩

/-- A nonempty compact subset `K` of a proper nontrivial real normed space `E` is connected if its
complement admits an exterior uniformization `Φ : Kᶜ → {w : F | r₀ < ‖w‖}` into a real normed
space `F` of dimension strictly greater than `1` with continuous right/left inverse `Ψ`, such that
`z ↦ ‖Φ z‖` is continuous on `Kᶜ`, tends to `r₀` along `𝓝[Kᶜ] p` at every `p ∈ K`, and stays
bounded strictly above `r₀` outside some ball. -/
theorem isConnected_of_exterior_uniformization_normed
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : 1 < Module.rank ℝ F)
    {K : Set E} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    {Φ : E → F} {Ψ : F → E} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hΦ_bij : BijOn Φ Kᶜ {w : F | r₀ < ‖w‖})
    (hΨ_left : LeftInvOn Ψ Φ Kᶜ)
    (hΨ_right : RightInvOn Ψ Φ {w : F | r₀ < ‖w‖})
    (hΨ_cont : ContinuousOn Ψ {w : F | r₀ < ‖w‖})
    (hΦ_norm_cont : ContinuousOn (fun z : E ↦ ‖Φ z‖) Kᶜ)
    (hΦ_norm_bdry : ∀ p ∈ K, Tendsto (fun z : E ↦ ‖Φ z‖) (𝓝[Kᶜ] p) (𝓝 r₀))
    (hΦ_sep : ∃ R₀ : ℝ, ∃ m > r₀, ∀ z ∈ Kᶜ, R₀ < ‖z‖ → m ≤ ‖Φ z‖) :
    IsConnected K := by
  refine ⟨hK_ne, ?_⟩
  intro U V hU_open hV_open hK_sub hKU hKV
  by_contra hdisj_UV
  rw [not_nonempty_iff_eq_empty] at hdisj_UV
  set K₁ : Set E := K \ V
  set K₂ : Set E := K \ U
  have hK₁_eq : K₁ = K ∩ U := by
    ext z
    simp only [K₁, Set.mem_sdiff, mem_inter_iff]
    refine ⟨fun ⟨hzK, hzV⟩ ↦ ⟨hzK, (hK_sub hzK).resolve_right hzV⟩, fun ⟨hzK, hzU⟩ ↦ ⟨hzK, ?_⟩⟩
    intro hzV
    have : z ∈ (∅ : Set E) := hdisj_UV ▸ ⟨hzK, hzU, hzV⟩
    exact this
  have hK₂_eq : K₂ = K ∩ V := by
    ext z
    simp only [K₂, Set.mem_sdiff, mem_inter_iff]
    refine ⟨fun ⟨hzK, hzU⟩ ↦ ⟨hzK, (hK_sub hzK).resolve_left hzU⟩, fun ⟨hzK, hzV⟩ ↦ ⟨hzK, ?_⟩⟩
    intro hzU
    have : z ∈ (∅ : Set E) := hdisj_UV ▸ ⟨hzK, hzU, hzV⟩
    exact this
  have hK₁_ne : K₁.Nonempty := hK₁_eq.symm ▸ hKU
  have hK₂_ne : K₂.Nonempty := hK₂_eq.symm ▸ hKV
  have hK₁_compact : IsCompact K₁ := hK_compact.diff hV_open
  have hK₂_compact : IsCompact K₂ := hK_compact.diff hU_open
  have hK₁₂_disj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact hz₂.2 (hK₁_eq ▸ hz₁).2
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hK₁_sub_U₁, hK₂_sub_U₂, hU₁₂_disj⟩ :=
    normal_separation hK₁_compact.isClosed hK₂_compact.isClosed hK₁₂_disj
  rcases hΦ_sep with ⟨R₀, m, hm_gt, hsep⟩
  set F₁ : Set E := closedBall (0 : E) R₀ \ (U₁ ∪ U₂)
  have hF₁_compact : IsCompact F₁ :=
    (isCompact_closedBall (0 : E) R₀).diff (hU₁_open.union hU₂_open)
  have hK_eq_union : K = K₁ ∪ K₂ := by
    ext z
    simp only [K₁, K₂, mem_union, Set.mem_sdiff]
    constructor
    · intro hzK
      rcases hK_sub hzK with hzU | hzV
      · exact Or.inl ⟨hzK, fun hzV ↦ by
          have : z ∈ (∅ : Set E) := hdisj_UV ▸ ⟨hzK, hzU, hzV⟩
          exact this⟩
      · exact Or.inr ⟨hzK, fun hzU ↦ by
          have : z ∈ (∅ : Set E) := hdisj_UV ▸ ⟨hzK, hzU, hzV⟩
          exact this⟩
    · rintro (⟨hzK, _⟩ | ⟨hzK, _⟩) <;> exact hzK
  have hF₁_sub_Kc : F₁ ⊆ Kᶜ := by
    intro z hzF₁ hzK
    rw [hK_eq_union] at hzK
    rcases hzK with hz₁ | hz₂
    · exact hzF₁.2 (Or.inl (hK₁_sub_U₁ hz₁))
    · exact hzF₁.2 (Or.inr (hK₂_sub_U₂ hz₂))
  have hm₁_ex : ∃ m₁ > r₀, ∀ z ∈ F₁, m₁ ≤ ‖Φ z‖ := by
    by_cases hne : F₁.Nonempty
    · obtain ⟨z₀, hz₀F₁, hmin⟩ :=
        hF₁_compact.exists_isMinOn hne (hΦ_norm_cont.mono hF₁_sub_Kc)
      exact ⟨‖Φ z₀‖, hΦ_bij.mapsTo (hF₁_sub_Kc hz₀F₁), fun z hz ↦ hmin hz⟩
    · exact ⟨r₀ + 1, by linarith, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩
  obtain ⟨m₁, hm₁_gt, hm₁_bound⟩ := hm₁_ex
  set r : ℝ := min m m₁
  have hr_gt : r₀ < r := lt_min hm_gt hm₁_gt
  set A_r : Set F := {w : F | r₀ < ‖w‖ ∧ ‖w‖ < r}
  have hAr_sub : A_r ⊆ {w : F | r₀ < ‖w‖} := fun _ hw ↦ hw.1
  have hAr_conn : IsConnected A_r := isConnected_norm_Ioo hF hr₀ hr_gt
  set B_r : Set E := Ψ '' A_r
  have hBr_conn : IsConnected B_r := hAr_conn.image Ψ (hΨ_cont.mono hAr_sub)
  have hBr_sub : B_r ⊆ U₁ ∪ U₂ := by
    rintro z ⟨w, hwAr, rfl⟩
    have hwE : w ∈ {w : F | r₀ < ‖w‖} := hAr_sub hwAr
    obtain ⟨z', hz'Kc, hz'eq⟩ := hΦ_bij.surjOn hwE
    have hΨw_eq : Ψ w = z' := by rw [← hz'eq]; exact hΨ_left hz'Kc
    have hΨw_Kc : Ψ w ∈ Kᶜ := hΨw_eq ▸ hz'Kc
    have hΦΨ : Φ (Ψ w) = w := hΨ_right hwE
    have hnorm_le : ‖Ψ w‖ ≤ R₀ := by
      by_contra hgt
      push Not at hgt
      have h1 : m ≤ ‖Φ (Ψ w)‖ := hsep (Ψ w) hΨw_Kc hgt
      have h2 : r ≤ m := min_le_left _ _
      rw [hΦΨ] at h1
      linarith [hwAr.2]
    by_contra hnotU
    have hmemF₁ : Ψ w ∈ F₁ := ⟨by rwa [mem_closedBall, dist_zero_right], hnotU⟩
    have h1 : m₁ ≤ ‖Φ (Ψ w)‖ := hm₁_bound (Ψ w) hmemF₁
    have h2 : r ≤ m₁ := min_le_right _ _
    rw [hΦΨ] at h1
    linarith [hwAr.2]
  have hK_sub₁ : K ⊆ K₁ ∪ U₂ := by
    rw [hK_eq_union]
    exact union_subset_union_right K₁ hK₂_sub_U₂
  have hK_sub₂ : K ⊆ K₂ ∪ U₁ := by
    rw [hK_eq_union, union_comm]
    exact union_subset_union_right K₂ hK₁_sub_U₁
  have hBr_U₁ : (B_r ∩ U₁).Nonempty :=
    exists_annulus_preimage_in_open hr_gt hK₁_ne hK₁_compact sdiff_subset hK₁_sub_U₁ hU₁_open
      hK_sub₁ hU₁₂_disj hΦ_bij.mapsTo hΨ_left hΦ_norm_bdry
  have hBr_U₂ : (B_r ∩ U₂).Nonempty :=
    exists_annulus_preimage_in_open hr_gt hK₂_ne hK₂_compact sdiff_subset hK₂_sub_U₂ hU₂_open
      hK_sub₂ hU₁₂_disj.symm hΦ_bij.mapsTo hΨ_left hΦ_norm_bdry
  have hBr_sub_U₁ : B_r ⊆ U₁ :=
    hBr_conn.isPreconnected.subset_left_of_subset_union hU₁_open hU₂_open hU₁₂_disj hBr_sub hBr_U₁
  obtain ⟨z₂, hz₂Br, hz₂U₂⟩ := hBr_U₂
  exact Set.disjoint_left.mp hU₁₂_disj (hBr_sub_U₁ hz₂Br) hz₂U₂

/-- A nonempty compact planar set `K ⊆ ℂ` admitting an exterior uniformization
`Φ : Kᶜ → {w : ℂ | 1 < ‖w‖}` with continuous inverse `Ψ`, continuous modulus `z ↦ ‖Φ z‖` on
`Kᶜ` tending to `1` along `𝓝[Kᶜ] p` at every `p ∈ K`, and separation from `1` near infinity is
connected. -/
theorem isConnected_of_exterior_uniformization
    {K : Set ℂ} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    {Φ Ψ : ℂ → ℂ}
    (hΦ_bij : BijOn Φ Kᶜ {w : ℂ | 1 < ‖w‖})
    (hΨ_left : LeftInvOn Ψ Φ Kᶜ)
    (hΨ_right : RightInvOn Ψ Φ {w : ℂ | 1 < ‖w‖})
    (hΨ_cont : ContinuousOn Ψ {w : ℂ | 1 < ‖w‖})
    (hΦ_norm_cont : ContinuousOn (fun z : ℂ ↦ ‖Φ z‖) Kᶜ)
    (hΦ_norm_bdry : ∀ p ∈ K, Tendsto (fun z : ℂ ↦ ‖Φ z‖) (𝓝[Kᶜ] p) (𝓝 1))
    (hΦ_sep : ∃ R₀ : ℝ, ∃ m > (1 : ℝ), ∀ z ∈ Kᶜ, R₀ < ‖z‖ → m ≤ ‖Φ z‖) :
    IsConnected K :=
  isConnected_of_exterior_uniformization_normed
    (by rw [Complex.rank_real_complex]; norm_num)
    hK_ne hK_compact zero_le_one hΦ_bij hΨ_left hΨ_right hΨ_cont
    hΦ_norm_cont hΦ_norm_bdry hΦ_sep

/-- Green-potential specialization of `isConnected_of_exterior_uniformization`: a nonempty compact
planar set `K ⊆ ℂ` admitting an exterior uniformization `Φ : Kᶜ → {w : ℂ | 1 < ‖w‖}` with
continuous inverse `Ψ`, modulus `‖Φ z‖ = Real.exp (G z)` for a continuous function `G : ℂ → ℝ`
vanishing on `K`, and separation from `1` near infinity is connected. -/
theorem isConnected_of_exterior_uniformization_of_potential
    {K : Set ℂ} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    {G : ℂ → ℝ} (hG_cont : Continuous G) (hG_zero : ∀ z ∈ K, G z = 0)
    {Φ Ψ : ℂ → ℂ}
    (hΦ_bij : BijOn Φ Kᶜ {w : ℂ | 1 < ‖w‖})
    (hΨ_left : LeftInvOn Ψ Φ Kᶜ)
    (hΨ_right : RightInvOn Ψ Φ {w : ℂ | 1 < ‖w‖})
    (hΨ_cont : ContinuousOn Ψ {w : ℂ | 1 < ‖w‖})
    (hΦ_norm : ∀ z ∈ Kᶜ, ‖Φ z‖ = Real.exp (G z))
    (hΦ_sep : ∃ R₀ : ℝ, ∃ m > (1 : ℝ), ∀ z ∈ Kᶜ, R₀ < ‖z‖ → m ≤ ‖Φ z‖) :
    IsConnected K := by
  have hexp_cont : Continuous (fun z : ℂ ↦ Real.exp (G z)) := Real.continuous_exp.comp hG_cont
  refine isConnected_of_exterior_uniformization hK_ne hK_compact hΦ_bij hΨ_left hΨ_right hΨ_cont
    (hexp_cont.continuousOn.congr fun z hz ↦ hΦ_norm z hz) ?_ hΦ_sep
  intro p hp
  have hlim : Tendsto (fun z : ℂ ↦ Real.exp (G z)) (𝓝[Kᶜ] p) (𝓝 1) := by
    have h1 : Real.exp (G p) = 1 := by simp [hG_zero p hp]
    simpa only [h1] using (hexp_cont.continuousAt (x := p)).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hΦ_norm z hz).symm)

end

end PaperLib.Topology.Connected
