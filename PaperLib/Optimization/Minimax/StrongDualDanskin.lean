/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MetricRegularity.ConeExcess
public import PaperLib.Optimization.VariationalAnalysis.ConvexSubtransversality

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Strong-Dual Compact Danskin Subdifferential Calculus

This module establishes the compact Danskin subdifferential theorem for real-valued pointwise
suprema on finite-dimensional real normed spaces paired with their strong dual `StrongDual ℝ E`,
together with its specialization to the one-sided Hausdorff excess `eExcess` of a compactly
generated linear fan:

1. **Compact Danskin subdifferential theorem**:
   `VariationalAnalysis.subdifferential_sSup_of_isCompact`
   proves that for a nonempty compact index space `Ω` and a jointly continuous family
   `f : Ω → E → ℝ` of globally convex functions on a finite-dimensional real normed space `E`, the
   pointwise supremum `φ z := ⨆ ω, f ω z` has nonempty compact active set `Ωact`, nonempty compact
   active subgradient union `S` with compact convex hull, and exact subdifferential
   `∂φ(zBar) = convexHull ℝ S = closure (convexHull ℝ S)`.
2. **Compact linear-fan excess subdifferential**:
   `VariationalAnalysis.eExcess_image_continuousLinearMap_eq_ofReal_iSup`,
   `VariationalAnalysis.subdifferential_eExcess_compact_linear`, and the feasible-core
   specialization `VariationalAnalysis.subdifferential_eExcess_compact_linear_of_mem_core`.
3. **Non-vacuity witnesses on $\mathbb{R}$**: concrete evaluation of `∂(z ↦ |z|)(0)` as a two-point
   compact supremum and concrete evaluation of the linear-fan excess subdifferential for `[-1, 1]`
   against `[0, ∞)` at `0`.

## Main declarations

- `VariationalAnalysis.subdifferential_sSup_of_isCompact`.
- `VariationalAnalysis.eExcess_image_continuousLinearMap_eq_ofReal_iSup`.
- `VariationalAnalysis.subdifferential_eExcess_compact_linear`,
  `VariationalAnalysis.subdifferential_eExcess_compact_linear_of_mem_core`.
- `VariationalAnalysis.subdifferential_abs_zero_danskin_witness`,
  `VariationalAnalysis.subdifferential_eExcess_id_neg_id_zero_witness`.

## References

* Amos Uderzo, *Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion
  Constraints*, arXiv:2412.04155 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal Pointwise Topology

namespace VariationalAnalysis

section CompactDanskin

private lemma convexOn_infDist_univ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hSne : S.Nonempty) :
    ConvexOn ℝ Set.univ (fun x ↦ Metric.infDist x S) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  obtain ⟨s₁, hs₁, hs₁d⟩ := (Metric.infDist_lt_iff hSne).mp
    (by linarith : Metric.infDist x₁ S < Metric.infDist x₁ S + ε / 2)
  obtain ⟨s₂, hs₂, hs₂d⟩ := (Metric.infDist_lt_iff hSne).mp
    (by linarith : Metric.infDist x₂ S < Metric.infDist x₂ S + ε / 2)
  have hdist : Metric.infDist (a • x₁ + b • x₂) S ≤ a * dist x₁ s₁ + b * dist x₂ s₂ := by
    refine (Metric.infDist_le_dist_of_mem (hS hs₁ hs₂ ha hb hab)).trans ?_
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show (a • x₁ + b • x₂) - (a • s₁ + b • s₂) = a • (x₁ - s₁) + b • (x₂ - s₂) by
        simp only [smul_sub]; abel]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hεeq : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hs₁d.le ha, mul_le_mul_of_nonneg_left hs₂d.le hb]

private lemma continuous_iSup_of_compact {E Ω : Type*} [TopologicalSpace E] [TopologicalSpace Ω]
    [CompactSpace Ω] [Nonempty Ω] {f : Ω → E → ℝ} (hf_cont : Continuous (Function.uncurry f)) :
    Continuous (fun z : E ↦ ⨆ ω : Ω, f ω z) := by
  rw [continuous_iff_continuousAt]; intro z₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hcov : ∀ ω : Ω, ∃ U : Set Ω, IsOpen U ∧ ω ∈ U ∧ ∃ V : Set E, IsOpen V ∧ z₀ ∈ V ∧
      ∀ ω' ∈ U, ∀ z ∈ V, |f ω' z - f ω z₀| < ε / 4 := fun ω ↦ by
    have hcat : ContinuousAt (Function.uncurry f) (ω, z₀) := hf_cont.continuousAt
    rw [ContinuousAt, nhds_prod_eq, Filter.Tendsto] at hcat
    obtain ⟨U₀, hU₀, V₀, hV₀, huv⟩ := Filter.mem_prod_iff.mp
      (hcat (Metric.ball_mem_nhds (f ω z₀) (by positivity : 0 < ε / 4)))
    obtain ⟨U, hU_sub, hU_open, hωU⟩ := mem_nhds_iff.mp hU₀
    obtain ⟨V, hV_sub, hV_open, hzV⟩ := mem_nhds_iff.mp hV₀
    refine ⟨U, hU_open, hωU, V, hV_open, hzV, fun ω' hω' z hz ↦ ?_⟩
    have hmem : (ω', z) ∈ U₀ ×ˢ V₀ := ⟨hU_sub hω', hV_sub hz⟩
    simpa [Function.uncurry, Real.dist_eq] using huv hmem
  choose U hU_open hωU V hV_open hzV hbound using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun ω _ ↦ mem_iUnion.mpr ⟨ω, hωU ω⟩)
  filter_upwards [(isOpen_biInter_finset fun ω _ ↦ hV_open ω).mem_nhds
    (mem_iInter₂.mpr fun ω _ ↦ hzV ω)] with z hz
  have hunif : ∀ ω' : Ω, |f ω' z - f ω' z₀| < ε / 2 := fun ω' ↦ by
    have hmem := ht (mem_univ ω')
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨ω, hωt, hω'U⟩ := hmem
    have h1 := hbound ω ω' hω'U z (mem_iInter₂.mp hz ω hωt)
    have h2 := hbound ω ω' hω'U z₀ (hzV ω)
    rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
  have hbdd : ∀ w : E, BddAbove (Set.range fun ω : Ω ↦ f ω w) := fun w ↦ by
    have himg : (fun ω : Ω ↦ f ω w) '' Set.univ = Set.range (fun ω : Ω ↦ f ω w) := Set.image_univ
    rw [← himg]
    exact (isCompact_univ.image (hf_cont.comp (continuous_id.prodMk continuous_const))).bddAbove
  have hup : (⨆ ω, f ω z) ≤ (⨆ ω, f ω z₀) + ε / 2 := ciSup_le fun ω' ↦ by
    linarith [(abs_lt.mp (hunif ω')).2, le_ciSup (hbdd z₀) ω']
  have hlo : (⨆ ω, f ω z₀) ≤ (⨆ ω, f ω z) + ε / 2 := ciSup_le fun ω' ↦ by
    linarith [(abs_lt.mp (hunif ω')).1, le_ciSup (hbdd z) ω']
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma exists_eval_eq_of_strongDual_bidual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Φ : StrongDual ℝ (StrongDual ℝ E)) :
    ∃ v : E, ∀ ξ : StrongDual ℝ E, Φ ξ = ξ v := by
  let ψ : Module.Dual ℝ (Module.Dual ℝ E) :=
    Φ.toLinearMap.comp
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E).toLinearMap
  let v : E := (Module.evalEquiv ℝ E).symm ψ
  refine ⟨v, fun ξ ↦ ?_⟩
  have heq : LinearMap.toContinuousLinearMap ξ.toLinearMap = ξ :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  calc Φ ξ = Φ (LinearMap.toContinuousLinearMap ξ.toLinearMap) := by rw [heq]
    _ = ψ ξ.toLinearMap := rfl
    _ = ξ.toLinearMap v := (Module.apply_evalEquiv_symm_apply ℝ E ξ.toLinearMap ψ).symm
    _ = ξ v := rfl

/-- **Compact Danskin subdifferential theorem**: for a finite-dimensional real normed space `E`, a
nonempty compact space `Ω`, and a jointly continuous family `f : Ω → E → ℝ` convex on `Set.univ`
for each `ω : Ω`, the pointwise supremum `φ z := ⨆ ω, f ω z` has nonempty compact active set
`Ωact := {ω | f ω zBar = φ zBar}`, nonempty compact active subgradient union
`S := ⋃ ω ∈ Ωact, ∂(f ω)(zBar)` with compact convex hull, and exact subdifferential
`∂φ(zBar) = convexHull ℝ S = closure (convexHull ℝ S)`. -/
theorem subdifferential_sSup_of_isCompact {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_cont : Continuous (Function.uncurry f)) (zBar : E) :
    let φ : E → ℝ := fun z ↦ ⨆ ω : Ω, f ω z
    let Ωact : Set Ω := {ω | f ω zBar = φ zBar}
    let S : Set (StrongDual ℝ E) := ⋃ ω ∈ Ωact,
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f ω z : EReal)) zBar
    Ωact.Nonempty ∧ IsCompact Ωact ∧ S.Nonempty ∧ IsCompact S ∧
      IsCompact (convexHull ℝ S) ∧
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (φ z : EReal)) zBar =
        convexHull ℝ S ∧
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (φ z : EReal)) zBar =
        closure (convexHull ℝ S) := by
  intro φ Ωact S
  have hf_cont_ω : ∀ z : E, Continuous (fun ω : Ω ↦ f ω z) := fun z ↦
    hf_cont.comp (continuous_id.prodMk continuous_const)
  have hf_cont_z : ∀ ω : Ω, Continuous (f ω) := fun ω ↦
    hf_cont.comp (continuous_const.prodMk continuous_id)
  have hbdd_z : ∀ z : E, BddAbove (Set.range fun ω : Ω ↦ f ω z) := fun z ↦ by
    have himg : (fun ω : Ω ↦ f ω z) '' Set.univ = Set.range (fun ω : Ω ↦ f ω z) := Set.image_univ
    rw [← himg]; exact (isCompact_univ.image (hf_cont_ω z)).bddAbove
  have hΩact_ne : Ωact.Nonempty := by
    obtain ⟨ω₀, _, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (hf_cont_ω zBar).continuousOn
    exact ⟨ω₀, le_antisymm (le_ciSup (hbdd_z zBar) ω₀) (ciSup_le fun ω ↦ hmax (mem_univ ω))⟩
  have hΩact_cpt : IsCompact Ωact := (isClosed_singleton.preimage (hf_cont_ω zBar)).isCompact
  have hS_ne : S.Nonempty := by
    obtain ⟨ω₀, hω₀⟩ := hΩact_ne
    obtain ⟨ξ, hξ, _⟩ :=
      (TauCeti.isGreatest_eval_subdifferential_coe (hf_conv ω₀) (hf_cont_z ω₀).continuousAt 0).1
    exact ⟨ξ, Set.mem_biUnion hω₀ hξ⟩
  have hS_bdd : Bornology.IsBounded S := by
    let Kprod : Set (Ω × E) := Set.univ ×ˢ Metric.closedBall zBar 1
    have hKprod_ne : Kprod.Nonempty :=
      ⟨(Classical.arbitrary Ω, zBar), mem_univ _, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨⟨ωM, zM⟩, _, hmax⟩ := (isCompact_univ.prod (isCompact_closedBall zBar 1)).exists_isMaxOn
      hKprod_ne (hf_cont.sub ((hf_cont_ω zBar).comp continuous_fst)).continuousOn
    let M : ℝ := max (f ωM zM - f ωM zBar) 0
    refine (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).mpr ⟨M, fun ξ hξ ↦ ?_⟩
    obtain ⟨ω, _, hξω⟩ := Set.mem_iUnion₂.mp hξ
    rw [TauCeti.mem_subdifferential_coe_iff] at hξω
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound ξ (le_max_right _ 0) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := ‖v‖⁻¹ • v
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have h1 : ξ u ≤ M := by
        have hsub := hξω (zBar + u); rw [add_sub_cancel_left] at hsub
        change f ω zBar + ξ u ≤ f ω (zBar + u) at hsub
        have hmem_K : (ω, zBar + u) ∈ Kprod := ⟨mem_univ ω, by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hu_norm⟩
        exact (by linarith : ξ u ≤ f ω (zBar + u) - f ω zBar).trans
          ((hmax hmem_K).trans (le_max_left _ 0))
      have h2 : -ξ u ≤ M := by
        have hsub := hξω (zBar - u); rw [sub_sub_cancel_left, map_neg] at hsub
        change f ω zBar + -(ξ u) ≤ f ω (zBar - u) at hsub
        have hmem_K : (ω, zBar - u) ∈ Kprod := ⟨mem_univ ω, by
          rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hu_norm⟩
        exact (by linarith : -ξ u ≤ f ω (zBar - u) - f ω zBar).trans
          ((hmax hmem_K).trans (le_max_left _ 0))
      have hscaled : |ξ v| = ‖v‖ * |ξ u| := by
        dsimp [u]; rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos),
          ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
      rw [Real.norm_eq_abs, hscaled, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, h1⟩) hv_pos.le
  have hS_cl : IsClosed S := by
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun ξ hξ ↦ ?_) subset_closure
    obtain ⟨ξSeq, hξSeq_mem, hξSeq_lim⟩ := mem_closure_iff_seq_limit.mp hξ
    choose ωSeq hωSeq_act hωSeq_sub using fun n ↦ Set.mem_iUnion₂.mp (hξSeq_mem n)
    obtain ⟨ω, hω_act, hω_cl⟩ := hΩact_cpt.exists_clusterPt (f := Filter.map ωSeq atTop)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hωSeq_act)))
    refine Set.mem_biUnion hω_act ((TauCeti.mem_subdifferential_coe_iff _ _).mpr fun z ↦
      le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    have hε3 : 0 < ε / 3 := by positivity
    have hev_z : ∀ᶠ ω' in 𝓝 ω, |f ω' z - f ω z| < ε / 3 :=
      (((hf_cont_ω z).continuousAt (x := ω)).eventually (Metric.ball_mem_nhds (f ω z) hε3)).mono
        fun _ h ↦ by simpa [Real.dist_eq] using h
    have hev_zBar : ∀ᶠ ω' in 𝓝 ω, |f ω' zBar - f ω zBar| < ε / 3 :=
      (((hf_cont_ω zBar).continuousAt (x := ω)).eventually
        (Metric.ball_mem_nhds (f ω zBar) hε3)).mono fun _ h ↦ by simpa [Real.dist_eq] using h
    have hev_ξ : ∀ᶠ n in atTop, |ξSeq n (z - zBar) - ξ (z - zBar)| < ε / 3 := by
      have hlim : Tendsto (fun n ↦ ξSeq n (z - zBar)) atTop (𝓝 (ξ (z - zBar))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (z - zBar)).continuous.continuousAt.tendsto).comp hξSeq_lim
      filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) hε3] with n hn
      rwa [Real.dist_eq] at hn
    have hfreq_ω : ∃ᶠ n in atTop,
        |f (ωSeq n) z - f ω z| < ε / 3 ∧ |f (ωSeq n) zBar - f ω zBar| < ε / 3 :=
      Filter.frequently_map.mp (hω_cl.frequently (hev_z.and hev_zBar))
    obtain ⟨n, ⟨hn_z, hn_zBar⟩, hn_ξ⟩ := (hfreq_ω.and_eventually hev_ξ).exists
    have hsub_n := (TauCeti.mem_subdifferential_coe_iff _ _).mp (hωSeq_sub n) z
    change f (ωSeq n) zBar + ξSeq n (z - zBar) ≤ f (ωSeq n) z at hsub_n
    rw [abs_lt] at hn_z hn_zBar hn_ξ
    change f ω zBar + ξ (z - zBar) < f ω z + ε
    linarith
  have hS_cpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_cl hS_bdd
  have hK_cpt : IsCompact (convexHull ℝ S) := hS_cpt.convexHull
  have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦
    ciSup_le fun ω ↦ ((hf_conv ω).2 (mem_univ z₁) (mem_univ z₂) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd_z z₁) ω) ha)
        (mul_le_mul_of_nonneg_left (le_ciSup (hbdd_z z₂) ω) hb))⟩
  have hφ_cont : Continuous φ := continuous_iSup_of_compact hf_cont
  have h_sub_eq :
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (φ z : EReal)) zBar =
        convexHull ℝ S := by
    refine Subset.antisymm (fun ξ₀ hξ₀ ↦ ?_) ?_
    · by_contra hnot
      obtain ⟨Φ, u, hK_lt, hu_lt⟩ :=
        geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hK_cpt.isClosed hnot
      obtain ⟨v, hΦ⟩ := exists_eval_eq_of_strongDual_bidual Φ
      have hdir_le : ∃ ω₀ ∈ Ωact, TauCeti.rightDirDeriv φ zBar v ≤
          TauCeti.rightDirDeriv (f ω₀) zBar v := by
        let ω_t : ℝ → Ω := fun t ↦ Classical.choose (isCompact_univ.exists_isMaxOn Set.univ_nonempty
          (hf_cont_ω (zBar + t • v)).continuousOn)
        have hω_t_spec : ∀ t : ℝ, f (ω_t t) (zBar + t • v) = φ (zBar + t • v) := fun t ↦
          le_antisymm (le_ciSup (hbdd_z (zBar + t • v)) (ω_t t)) (ciSup_le fun ω ↦
            (Classical.choose_spec (isCompact_univ.exists_isMaxOn Set.univ_nonempty
              (hf_cont_ω (zBar + t • v)).continuousOn)).2 (mem_univ ω))
        obtain ⟨ω₀, hω₀_cl⟩ := exists_clusterPt_of_compactSpace (Filter.map ω_t (𝓝[>] (0 : ℝ)))
        have hω₀_act : ω₀ ∈ Ωact := by
          refine le_antisymm (le_ciSup (hbdd_z zBar) ω₀) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
          have hε2 : 0 < ε / 2 := by positivity
          have hcat : ContinuousAt (Function.uncurry f) (ω₀, zBar) := hf_cont.continuousAt
          rw [ContinuousAt, nhds_prod_eq, Filter.Tendsto] at hcat
          obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp
            (hcat (Metric.ball_mem_nhds (f ω₀ zBar) hε2))
          have ht_cont : ContinuousAt (fun t : ℝ ↦ zBar + t • v) 0 := by fun_prop
          have ht_V : ∀ᶠ t : ℝ in 𝓝[>] 0, zBar + t • v ∈ V :=
            ((by simpa using ht_cont.tendsto : Tendsto (fun t : ℝ ↦ zBar + t • v) (𝓝 0)
              (𝓝 zBar)).mono_left nhdsWithin_le_nhds).eventually hV
          have ht_φ : ∀ᶠ t : ℝ in 𝓝[>] 0, |φ (zBar + t • v) - φ zBar| < ε / 2 := by
            have hφ0 : ContinuousAt (fun t : ℝ ↦ φ (zBar + t • v)) 0 :=
              hφ_cont.continuousAt.comp ht_cont
            have hlim : Tendsto (fun t : ℝ ↦ φ (zBar + t • v)) (𝓝 0) (𝓝 (φ zBar)) := by
              simpa using hφ0.tendsto
            exact ((hlim.mono_left nhdsWithin_le_nhds).eventually
              (Metric.ball_mem_nhds (φ zBar) hε2)).mono fun _ h ↦ by simpa [Real.dist_eq] using h
          have hfreq_U : ∃ᶠ t : ℝ in 𝓝[>] 0, ω_t t ∈ U :=
            Filter.frequently_map.mp (hω₀_cl.frequently hU)
          obtain ⟨t, htU, htV, htφ⟩ := (hfreq_U.and_eventually (ht_V.and ht_φ)).exists
          have hf_close : |f (ω_t t) (zBar + t • v) - f ω₀ zBar| < ε / 2 := by
            simpa [Function.uncurry, Real.dist_eq] using
              hUV (⟨htU, htV⟩ : (ω_t t, zBar + t • v) ∈ U ×ˢ V)
          rw [hω_t_spec t] at hf_close; rw [abs_lt] at hf_close htφ; linarith
        refine ⟨ω₀, hω₀_act, ?_⟩
        rw [TauCeti.rightDirDeriv_def (f ω₀)]
        refine le_csInf ⟨_, ⟨1, mem_Ioi.mpr zero_lt_one, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have htend_φ := TauCeti.tendsto_rightDirDerivOn hφ_conv (mem_univ zBar)
          ⟨1, zero_lt_one, trivial, trivial⟩ (u := v)
        rw [TauCeti.rightDirDerivOn_univ] at htend_φ
        have hev_φ := htend_φ.eventually (lt_mem_nhds (by linarith :
          TauCeti.rightDirDeriv φ zBar v - ε / 2 < TauCeti.rightDirDeriv φ zBar v))
        have hcont_s : ContinuousAt (fun ω : Ω ↦ (f ω (zBar + s • v) - f ω zBar) / s) ω₀ :=
          (((hf_cont_ω (zBar + s • v)).sub (hf_cont_ω zBar)).div_const s).continuousAt
        have hfreq_s : ∃ᶠ t : ℝ in 𝓝[>] 0,
            (f (ω_t t) (zBar + s • v) - f (ω_t t) zBar) / s <
              (f ω₀ (zBar + s • v) - f ω₀ zBar) / s + ε / 2 :=
          Filter.frequently_map.mp (hω₀_cl.frequently (hcont_s.eventually (gt_mem_nhds (by
            linarith : (f ω₀ (zBar + s • v) - f ω₀ zBar) / s <
              (f ω₀ (zBar + s • v) - f ω₀ zBar) / s + ε / 2))))
        obtain ⟨t, hts_bd, ht_lim, ht_Ioo⟩ :=
          (hfreq_s.and_eventually (hev_φ.and (Ioo_mem_nhdsGT hs))).exists
        have hsec := TauCeti.secant_mono_forward (hf_conv (ω_t t)) (mem_univ zBar) ht_Ioo.1
          ht_Ioo.2.le (mem_univ (zBar + s • v))
        have hle_t : (φ (zBar + t • v) - φ zBar) / t ≤
            (f (ω_t t) (zBar + t • v) - f (ω_t t) zBar) / t := by
          rw [hω_t_spec t]
          exact div_le_div_of_nonneg_right (sub_le_sub_left (le_ciSup (hbdd_z zBar) (ω_t t)) _)
            ht_Ioo.1.le
        linarith
      obtain ⟨ω₀, hω₀_act, hdir_le⟩ := hdir_le
      obtain ⟨ξ₁, hξ₁_sub, hξ₁_eq⟩ := (TauCeti.isGreatest_eval_subdifferential_coe (hf_conv ω₀)
        (hf_cont_z ω₀).continuousAt v).1
      have hξ₁_K : ξ₁ ∈ convexHull ℝ S := subset_convexHull ℝ S (Set.mem_biUnion hω₀_act hξ₁_sub)
      have hξ₀_le : ξ₀ v ≤ ξ₁ v := by
        have h1 := (TauCeti.mem_subdifferential_coe_iff_forall_le_rightDirDeriv hφ_conv).mp hξ₀ v
        linarith
      have hsep := (hK_lt ξ₁ hξ₁_K).trans hu_lt
      rw [hΦ, hΦ] at hsep; linarith
    · refine convexHull_min ?_ (TauCeti.convex_subdifferential _ _ _)
      rintro ξ hξ; obtain ⟨ω, hω, hξω⟩ := Set.mem_iUnion₂.mp hξ
      rw [TauCeti.mem_subdifferential_coe_iff] at hξω ⊢
      intro z
      have hω' : φ zBar = f ω zBar := hω.symm
      rw [hω']
      exact (hξω z).trans (le_ciSup (hbdd_z z) ω)
  exact ⟨hΩact_ne, hΩact_cpt, hS_ne, hS_cpt, hK_cpt, h_sub_eq,
    h_sub_eq.trans hK_cpt.isClosed.closure_eq.symm⟩

/-- For a nonempty compact set `G : Set (E →L[ℝ] Y)` and a subset `C : Set Y` containing `0`, the
excess `eExcess ((fun Λ ↦ Λ z) '' G) C` is finite and equals
`ENNReal.ofReal (⨆ Λ : G, Metric.infDist (Λ.1 z) C)`. -/
theorem eExcess_image_continuousLinearMap_eq_ofReal_iSup {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set (E →L[ℝ] Y)} (hGne : G.Nonempty) (hGcpt : IsCompact G) {C : Set Y}
    (hC0 : (0 : Y) ∈ C) (z : E) :
    eExcess ((fun Λ : E →L[ℝ] Y ↦ Λ z) '' G) C < ⊤ ∧
      eExcess ((fun Λ : E →L[ℝ] Y ↦ Λ z) '' G) C =
        ENNReal.ofReal (⨆ Λ : G, Metric.infDist (Λ.val z) C) := by
  have : Nonempty G := ⟨⟨hGne.some, hGne.some_mem⟩⟩
  have : CompactSpace G := isCompact_iff_compactSpace.mp hGcpt
  have hcont : Continuous (fun Λ : G ↦ Metric.infDist (Λ.val z) C) :=
    (Metric.continuous_infDist_pt (s := C)).comp
      ((ContinuousLinearMap.apply ℝ Y z).continuous.comp continuous_subtypeVal)
  have hbdd : BddAbove (Set.range fun Λ : G ↦ Metric.infDist (Λ.val z) C) := by
    have himg : (fun Λ : G ↦ Metric.infDist (Λ.val z) C) '' Set.univ =
        Set.range (fun Λ : G ↦ Metric.infDist (Λ.val z) C) := Set.image_univ
    rw [← himg]; exact (isCompact_univ.image hcont).bddAbove
  have hne_top : eExcess ((fun Λ : E →L[ℝ] Y ↦ Λ z) '' G) C ≠ ⊤ :=
    (eExcess_lt_top_of_isCBounded hC0 (isCBounded_of_isBounded
      ((hGcpt.image (ContinuousLinearMap.apply ℝ Y z).continuous).isBounded))).ne
  have h_eq : eExcess ((fun Λ : E →L[ℝ] Y ↦ Λ z) '' G) C =
      ENNReal.ofReal (⨆ Λ : G, Metric.infDist (Λ.val z) C) := by
    refine le_antisymm ?_ (ENNReal.ofReal_le_iff_le_toReal hne_top |>.mpr (ciSup_le fun Λ ↦ ?_))
    · rw [eExcess_le_iff]
      rintro _ ⟨Λ, hΛ, rfl⟩
      rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨0, hC0⟩), ← Metric.infDist]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨Λ, hΛ⟩)
    · exact (ENNReal.toReal_le_toReal (Metric.infEDist_ne_top ⟨0, hC0⟩) hne_top).mpr
        (infEDist_le_eExcess ⟨Λ.val, Λ.property, rfl⟩)
  exact ⟨h_eq ▸ ENNReal.ofReal_lt_top, h_eq⟩

/-- **Compact Danskin formula for `eExcess (H_G(z); C)`** where `G : Set (E →L[ℝ] Y)` is nonempty
and compact, and `C : Set Y` is a convex set containing `0`. -/
theorem subdifferential_eExcess_compact_linear {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set (E →L[ℝ] Y)} (hGne : G.Nonempty) (hGcpt : IsCompact G) {C : Set Y}
    (hC0 : (0 : Y) ∈ C) (hCconv : Convex ℝ C) (zBar : E) :
    let H : E → Set Y := fun z ↦ (fun Λ : E →L[ℝ] Y ↦ Λ z) '' G
    let Gact : Set (E →L[ℝ] Y) := {Λ ∈ G |
      ENNReal.ofReal (Metric.infDist (Λ zBar) C) = eExcess (H zBar) C}
    let S : Set (StrongDual ℝ E) := ⋃ Λ ∈ Gact,
      adjointCLM Λ '' TauCeti.subdifferential (topDualPairing ℝ Y).flip
        (fun y ↦ (Metric.infDist y C : EReal)) (Λ zBar)
    TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (eExcess (H z) C : EReal)) zBar = convexHull ℝ S ∧
      TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (eExcess (H z) C : EReal)) zBar = closure (convexHull ℝ S) := by
  intro H Gact S
  have : Nonempty G := ⟨⟨hGne.some, hGne.some_mem⟩⟩
  have : CompactSpace G := isCompact_iff_compactSpace.mp hGcpt
  let f : G → E → ℝ := fun Λ z ↦ Metric.infDist (Λ.val z) C
  have hf_conv : ∀ Λ : G, ConvexOn ℝ Set.univ (f Λ) := fun Λ ↦
    ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
      simpa only [f, map_add, map_smul] using (convexOn_infDist_univ hCconv ⟨0, hC0⟩).2
        (mem_univ (Λ.val z₁)) (mem_univ (Λ.val z₂)) ha hb hab⟩
  have hf_cont : Continuous (Function.uncurry f) := (Metric.continuous_infDist_pt (s := C)).comp
    (isBoundedBilinearMap_apply.continuous.comp (continuous_subtypeVal.prodMap continuous_id))
  obtain ⟨_, _, _, _, _, h_eq1, h_eq2⟩ := subdifferential_sSup_of_isCompact f hf_conv hf_cont zBar
  dsimp only at h_eq1 h_eq2
  have hsup_nonneg : ∀ z : E, 0 ≤ ⨆ Λ : G, f Λ z := fun z ↦ by
    have himg : (fun Λ : G ↦ f Λ z) '' Set.univ = Set.range (fun Λ : G ↦ f Λ z) := Set.image_univ
    have hbdd : BddAbove (Set.range fun Λ : G ↦ f Λ z) := by
      rw [← himg]
      exact (isCompact_univ.image (hf_cont.comp (continuous_id.prodMk continuous_const))).bddAbove
    exact Metric.infDist_nonneg.trans (le_ciSup hbdd (Classical.arbitrary G))
  have hfun_eq : (fun z : E ↦ (eExcess (H z) C : EReal)) =
      fun z : E ↦ ((⨆ Λ : G, f Λ z : ℝ) : EReal) := by
    ext z
    rw [(eExcess_image_continuousLinearMap_eq_ofReal_iSup hGne hGcpt hC0 z).2,
      EReal.coe_ennreal_ofReal, max_eq_left (hsup_nonneg z)]
  have hS_eq : (⋃ Λ ∈ ({Λ : G | f Λ zBar = ⨆ Λ' : G, f Λ' zBar} : Set G),
      TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (f Λ z : EReal)) zBar) = S := by
    ext ξ; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, S, Gact]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨Λ, hΛG⟩, hΛ_act, hξ⟩
      have hcomp := subdifferential_coe_comp_continuousLinearMap Λ
        (convexOn_infDist_univ hCconv ⟨0, hC0⟩)
        (Metric.continuous_infDist_pt (s := C)).continuousAt (xBar := zBar)
      refine ⟨Λ, ⟨hΛG, ?_⟩, hcomp ▸ hξ⟩
      rw [(eExcess_image_continuousLinearMap_eq_ofReal_iSup hGne hGcpt hC0 zBar).2]
      exact congrArg ENNReal.ofReal hΛ_act
    · rintro ⟨Λ, ⟨hΛG, hΛ_act⟩, hξ⟩
      rw [(eExcess_image_continuousLinearMap_eq_ofReal_iSup hGne hGcpt hC0 zBar).2] at hΛ_act
      have hcomp := subdifferential_coe_comp_continuousLinearMap Λ
        (convexOn_infDist_univ hCconv ⟨0, hC0⟩)
        (Metric.continuous_infDist_pt (s := C)).continuousAt (xBar := zBar)
      exact ⟨⟨Λ, hΛG⟩, (ENNReal.ofReal_eq_ofReal_iff Metric.infDist_nonneg
        (hsup_nonneg zBar)).mp hΛ_act, hcomp.symm ▸ hξ⟩
  rw [← hfun_eq, hS_eq] at h_eq1 h_eq2
  exact ⟨h_eq1, h_eq2⟩

/-- Core-point specialization of `subdifferential_eExcess_compact_linear`: when
`zBar ∈ SetValuedMap.core H C` (so `Λ zBar ∈ C` for every `Λ ∈ G`), the active set is all of
`G` and each subdifferential simplifies to `dualNormalCone C (Λ zBar) ∩ Metric.closedBall 0 1`. -/
theorem subdifferential_eExcess_compact_linear_of_mem_core {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set (E →L[ℝ] Y)} (hGne : G.Nonempty) (hGcpt : IsCompact G) {C : Set Y}
    (hC0 : (0 : Y) ∈ C) (hCconv : Convex ℝ C) {zBar : E}
    (hzBar : zBar ∈ SetValuedMap.core (fun z ↦ (fun Λ : E →L[ℝ] Y ↦ Λ z) '' G) C) :
    let H : E → Set Y := fun z ↦ (fun Λ : E →L[ℝ] Y ↦ Λ z) '' G
    let S₀ : Set (StrongDual ℝ E) := ⋃ Λ ∈ G,
      adjointCLM Λ '' (dualNormalCone C (Λ zBar) ∩ Metric.closedBall (0 : StrongDual ℝ Y) 1)
    TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (eExcess (H z) C : EReal)) zBar = convexHull ℝ S₀ ∧
      TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ (eExcess (H z) C : EReal)) zBar = closure (convexHull ℝ S₀) := by
  intro H S₀
  obtain ⟨h1, h2⟩ := subdifferential_eExcess_compact_linear hGne hGcpt hC0 hCconv zBar
  have hmemC : ∀ Λ ∈ G, Λ zBar ∈ C := fun Λ hΛ ↦ SetValuedMap.mem_core_iff.mp hzBar ⟨Λ, hΛ, rfl⟩
  have hexc0 : eExcess (H zBar) C = 0 := by
    rw [← nonpos_iff_eq_zero, eExcess_le_iff]; rintro _ ⟨Λ, hΛ, rfl⟩
    simp [infEDist_zero_of_mem (hmemC Λ hΛ)]
  have hS_eq : (⋃ Λ ∈ ({Λ ∈ G |
        ENNReal.ofReal (Metric.infDist (Λ zBar) C) = eExcess (H zBar) C} : Set (E →L[ℝ] Y)),
      adjointCLM Λ '' TauCeti.subdifferential (topDualPairing ℝ Y).flip
        (fun y ↦ (Metric.infDist y C : EReal)) (Λ zBar)) = S₀ := by
    ext ξ; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, S₀]
    refine exists_congr fun Λ ↦ ⟨fun ⟨⟨hΛG, _⟩, hξ⟩ ↦
      ⟨hΛG, subdifferential_infDist_of_mem (hmemC Λ hΛG) ▸ hξ⟩, fun ⟨hΛG, hξ⟩ ↦
      ⟨⟨hΛG, by rw [Metric.infDist_zero_of_mem (hmemC Λ hΛG), ENNReal.ofReal_zero, hexc0]⟩,
        (subdifferential_infDist_of_mem (hmemC Λ hΛG)).symm ▸ hξ⟩⟩
  rw [hS_eq] at h1 h2; exact ⟨h1, h2⟩

end CompactDanskin

/-! ### Non-Vacuity Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Concrete witness for `subdifferential_sSup_of_isCompact` on `ℝ`: representing `|z| = max(z, -z)`
over `Bool` yields nonempty compact active set and exact subdifferential at `0` whose evaluations at
`1` span `[-1, 1]`. -/
theorem subdifferential_abs_zero_danskin_witness :
    let f : Bool → ℝ → ℝ := fun b z ↦ if b then z else -z
    let S : Set (StrongDual ℝ ℝ) := ⋃ b ∈ ({b : Bool | f b 0 = ⨆ b', f b' 0} : Set Bool),
      TauCeti.subdifferential (topDualPairing ℝ ℝ).flip (fun z ↦ (f b z : EReal)) 0
    TauCeti.subdifferential (topDualPairing ℝ ℝ).flip (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) 0 =
      convexHull ℝ S := by
  intro f S
  have hf_conv : ∀ b : Bool, ConvexOn ℝ Set.univ (f b) := fun b ↦ by
    cases b
    · exact (-LinearMap.id (R := ℝ) (M := ℝ)).convexOn convex_univ
    · exact (LinearMap.id (R := ℝ) (M := ℝ)).convexOn convex_univ
  have hf_cont : Continuous (Function.uncurry f) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨b, z⟩
    have hb : ({b} : Set Bool) ∈ 𝓝 b := isOpen_discrete ({b} : Set Bool) |>.mem_nhds rfl
    cases b
    · have hcont : ContinuousAt (fun q : Bool × ℝ ↦ -q.2) (false, z) :=
        continuous_snd.neg.continuousAt
      refine hcont.congr_of_eventuallyEq (Filter.mem_of_superset
        (prod_mem_nhds hb (univ_mem : Set.univ ∈ 𝓝 z)) ?_)
      rintro ⟨b', _⟩ ⟨hb', _⟩
      rw [mem_singleton_iff] at hb'; subst hb'; rfl
    · have hcont : ContinuousAt (fun q : Bool × ℝ ↦ q.2) (true, z) := continuous_snd.continuousAt
      refine hcont.congr_of_eventuallyEq (Filter.mem_of_superset
        (prod_mem_nhds hb (univ_mem : Set.univ ∈ 𝓝 z)) ?_)
      rintro ⟨b', _⟩ ⟨hb', _⟩
      rw [mem_singleton_iff] at hb'; subst hb'; rfl
  obtain ⟨_, _, _, _, _, h_eq, _⟩ := subdifferential_sSup_of_isCompact f hf_conv hf_cont 0
  dsimp only at h_eq
  have hsup_eq : (fun z : ℝ ↦ ((⨆ b : Bool, f b z : ℝ) : EReal)) =
      fun z : ℝ ↦ ((|z| : ℝ) : EReal) := by
    ext z; congr 1
    rw [abs_eq_max_neg]
    refine le_antisymm (ciSup_le fun b ↦ by cases b <;> simp [f]) (max_le ?_ ?_)
    · exact le_ciSup (f := fun b : Bool ↦ f b z) (Set.finite_range _).bddAbove true
    · exact le_ciSup (f := fun b : Bool ↦ f b z) (Set.finite_range _).bddAbove false
  rwa [hsup_eq] at h_eq

/-- Concrete witness for `subdifferential_eExcess_compact_linear_of_mem_core` on `ℝ`: for the
two-element compact fan `G = {id, -id}` and cone `C = [0, ∞)` at `zBar = 0`, the core condition
holds and the excess subdifferential equals the convex hull of the adjoint normal-ball images. -/
theorem subdifferential_eExcess_id_neg_id_zero_witness :
    let G : Set (ℝ →L[ℝ] ℝ) := {ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ}
    let C : Set ℝ := Ici 0
    let H : ℝ → Set ℝ := fun z ↦ (fun Λ : ℝ →L[ℝ] ℝ ↦ Λ z) '' G
    let S₀ : Set (StrongDual ℝ ℝ) := ⋃ Λ ∈ G,
      adjointCLM Λ '' (dualNormalCone C (Λ 0) ∩ Metric.closedBall (0 : StrongDual ℝ ℝ) 1)
    (0 : ℝ) ∈ SetValuedMap.core H C ∧
      TauCeti.subdifferential (topDualPairing ℝ ℝ).flip
        (fun z ↦ (eExcess (H z) C : EReal)) 0 = convexHull ℝ S₀ := by
  intro G C H S₀
  have hGne : G.Nonempty := ⟨ContinuousLinearMap.id ℝ ℝ, Or.inl rfl⟩
  have hGcpt : IsCompact G := ((Set.finite_singleton _).insert _).isCompact
  have hzBar : (0 : ℝ) ∈ SetValuedMap.core H C := by
    rw [SetValuedMap.mem_core_iff]
    rintro _ ⟨Λ, _, rfl⟩
    simp [C]
  exact ⟨hzBar, (subdifferential_eExcess_compact_linear_of_mem_core hGne hGcpt
    (le_rfl : (0 : ℝ) ∈ C) (convex_Ici 0) hzBar).1⟩

end Witnesses

end VariationalAnalysis
