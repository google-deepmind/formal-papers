module

public import PaperLib.Probability.RegularVariation.MultivariateTail

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.ConditionalProbability

/-!
# Multivariate Regular Variation: Equivariance, Conditional Scaling, and Witnesses

This module builds on `PaperLib.Probability.RegularVariation.MultivariateTail` to establish
invertible linear equivariance, conditional weak convergence on `EuclideanSpace ℝ (Fin d)`, and
separation witnesses (symmetric zero-mean Pareto vectors vs. Gaussian / bounded-norm vectors) for
multivariate regular variation $Z \in \mathrm{RV}(\nu, \alpha)$.

## Main declarations

* `ProbabilityTheory.IsVaguelyRegularlyVarying.le_liminf_map_tail_ratio`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.limsup_map_tail_ratio_le`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_map_tail_ratio`: Portmanteau
  tail-scaling bounds under invertible continuous linear operators.
* `ProbabilityTheory.IsVaguelyRegularlyVarying.eventually_pos_measure_mem_smul_map`,
  `ProbabilityTheory.isProbabilityMeasure_cond_map_tailMeasureEuclidean`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_probabilityMeasure_cond_smul_map`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_probabilityMeasure_cond_smul`:
  conditional weak convergence of $u^{-1} \mathcal{A} Z \mid \{\mathcal{A} Z \in u \Gamma\}$
  in `ProbabilityMeasure (EuclideanSpace ℝ (Fin d))`.
* `ProbabilityTheory.mapContinuousLinearEquivTailMeasure`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.comp_continuousLinearEquiv`: transformed tail
  measure and invertible linear equivariance of `IsVaguelyRegularlyVarying`.
* `ProbabilityTheory.symmetricParetoProbMeasure`, `ProbabilityTheory.symmetricParetoVec`,
  `ProbabilityTheory.symmetricParetoTailMeasure`,
  `ProbabilityTheory.isVaguelyRegularlyVarying_symmetricParetoVec`,
  `ProbabilityTheory.integral_symmetricParetoVec_eq_zero`,
  `ProbabilityTheory.exists_isVaguelyRegularlyVarying`,
  `ProbabilityTheory.not_isVaguelyRegularlyVarying_of_ae_norm_le`,
  `ProbabilityTheory.gaussianVec`,
  `ProbabilityTheory.not_isVaguelyRegularlyVarying_gaussianVec`,
  `ProbabilityTheory.exists_not_isVaguelyRegularlyVarying`: positive zero-mean Pareto
  witnesses and negative Gaussian / bounded-norm separation witnesses.

## References

* Jiaqi Wang, Gennady Samorodnitsky, *Clustering of large deviations events in heavy-tailed
  moving average processes: The catastrophe principle in the short-memory case*,
  arXiv:2506.10256 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 4. Linear equivariance and conditional weak convergence -/

section EquivarianceAndCond

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma subset_compl_closedBall_preimage_equiv
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    ∃ δ₁ > 0, 𝒜 ⁻¹' Γ ⊆ (Metric.closedBall 0 δ₁)ᶜ := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := hΓ
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 𝒜.toContinuousLinearMap
  let M : ℝ := max ‖T‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨δ₀ / M, div_pos hδ₀ hM, fun x hx hxb ↦ hsub hx ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hxb ⊢
  calc ‖𝒜 x‖ = ‖T x‖ := rfl
    _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ ≤ M * (δ₀ / M) := mul_le_mul (le_max_left ‖T‖ 1) hxb (norm_nonneg x) hM.le
    _ = δ₀ := mul_div_cancel₀ δ₀ hM.ne'

private lemma preimage_smul_equiv (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d))) : 𝒜 ⁻¹' (u • Γ) = u • (𝒜 ⁻¹' Γ) := by
  ext x; simp only [Set.mem_preimage, Set.mem_smul_set]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨𝒜.symm y, by simpa using hy,
      by rw [← map_smul, hyx, 𝒜.symm_apply_apply]⟩,
    fun ⟨z, hz, hzx⟩ ↦ ⟨𝒜 z, hz, by rw [← map_smul, hzx]⟩⟩

/-- Portmanteau lower bound under an invertible continuous linear transformation $\mathcal{A}$. -/
theorem IsVaguelyRegularlyVarying.le_liminf_map_tail_ratio {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsFiniteMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    (tailMeasureEuclidean ν).real (𝒜 ⁻¹' interior Γ) ≤
      Filter.liminf (fun u ↦ P.real {ω | 𝒜 (Z ω) ∈ u • Γ} / P.real {ω | u < ‖Z ω‖}) atTop := by
  have heq : ∀ u : ℝ, {ω | 𝒜 (Z ω) ∈ u • Γ} = {ω | Z ω ∈ u • (𝒜 ⁻¹' Γ)} := fun u ↦ by
    change Z ⁻¹' (𝒜 ⁻¹' (u • Γ)) = Z ⁻¹' (u • (𝒜 ⁻¹' Γ)); rw [preimage_smul_equiv]
  have hint : 𝒜 ⁻¹' interior Γ = interior (𝒜 ⁻¹' Γ) := by
    simpa using 𝒜.toHomeomorph.preimage_interior Γ
  rw [hint]; simp_rw [heq]
  exact hRV.le_liminf_tail_ratio hZ (subset_compl_closedBall_preimage_equiv 𝒜 hΓ_bdd)

/-- Portmanteau upper bound under an invertible continuous linear transformation $\mathcal{A}$. -/
theorem IsVaguelyRegularlyVarying.limsup_map_tail_ratio_le {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsFiniteMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Filter.limsup (fun u ↦ P.real {ω | 𝒜 (Z ω) ∈ u • Γ} / P.real {ω | u < ‖Z ω‖}) atTop ≤
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Γ) := by
  have heq : ∀ u : ℝ, {ω | 𝒜 (Z ω) ∈ u • Γ} = {ω | Z ω ∈ u • (𝒜 ⁻¹' Γ)} := fun u ↦ by
    change Z ⁻¹' (𝒜 ⁻¹' (u • Γ)) = Z ⁻¹' (u • (𝒜 ⁻¹' Γ)); rw [preimage_smul_equiv]
  have hcl : 𝒜 ⁻¹' closure Γ = closure (𝒜 ⁻¹' Γ) := by
    simpa using 𝒜.toHomeomorph.preimage_closure Γ
  rw [hcl]; simp_rw [heq]
  exact hRV.limsup_tail_ratio_le hZ (subset_compl_closedBall_preimage_equiv 𝒜 hΓ_bdd)

/-- Continuity-set scaling limit under an invertible continuous linear map $\mathcal{A}$. -/
theorem IsVaguelyRegularlyVarying.tendsto_map_tail_ratio {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsFiniteMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_meas : MeasurableSet Γ)
    (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_front : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) = 0) :
    Filter.Tendsto (fun u ↦ P.real {ω | 𝒜 (Z ω) ∈ u • Γ} / P.real {ω | u < ‖Z ω‖}) atTop
      (𝓝 ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ))) := by
  have heq : ∀ u : ℝ, {ω | 𝒜 (Z ω) ∈ u • Γ} = {ω | Z ω ∈ u • (𝒜 ⁻¹' Γ)} := fun u ↦ by
    change Z ⁻¹' (𝒜 ⁻¹' (u • Γ)) = Z ⁻¹' (u • (𝒜 ⁻¹' Γ)); rw [preimage_smul_equiv]
  simp_rw [heq]
  exact hRV.tendsto_tail_ratio hZ (𝒜.continuous.measurable hΓ_meas)
    (subset_compl_closedBall_preimage_equiv 𝒜 hΓ_bdd) hΓ_front

/-- Under the continuity-set hypotheses of conditional scaling, the conditioning event
$\{\mathcal{A} Z \in u \Gamma\}$ eventually has positive probability. -/
theorem IsVaguelyRegularlyVarying.eventually_pos_measure_mem_smul_map
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsFiniteMeasure P]
    (hZ : AEMeasurable Z P) {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_meas : MeasurableSet Γ)
    (hΓ_bdd : ∃ δ₀ : ℝ, 0 < δ₀ ∧ Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ))
    (hΓ_front : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) = 0) :
    ∀ᶠ u : ℝ in atTop, P {ω | 𝒜 (Z ω) ∈ u • Γ} ≠ 0 ∧
      IsProbabilityMeasure (P[|{ω | 𝒜 (Z ω) ∈ u • Γ}]) := by
  have hlim := hRV.tendsto_map_tail_ratio hZ 𝒜 hΓ_meas hΓ_bdd hΓ_front
  filter_upwards [hRV.2.1, hlim.eventually (lt_mem_nhds hΓ_pos)] with u hu hrat
  have hreal_pos : 0 < P.real {ω | 𝒜 (Z ω) ∈ u • Γ} := (div_pos_iff_of_pos_right hu).mp hrat
  have hmeas_ne : P {ω | 𝒜 (Z ω) ∈ u • Γ} ≠ 0 :=
    fun h0 ↦ hreal_pos.ne' (by simp [measureReal_def, h0])
  exact ⟨hmeas_ne, cond_isProbabilityMeasure hmeas_ne⟩

/-- Normalized restricted pushforward tail measure $((\nu_{\mathbb{R}^d} \circ \mathcal{A}^{-1})
[\cdot \mid \Gamma])$ is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_cond_map_tailMeasureEuclidean
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_meas : MeasurableSet Γ)
    (hΓ_pos : 0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ)) :
    IsProbabilityMeasure (((tailMeasureEuclidean ν).map 𝒜)[|Γ]) := by
  have hmap_eq : ((tailMeasureEuclidean ν).map 𝒜) Γ = tailMeasureEuclidean ν (𝒜 ⁻¹' Γ) :=
    Measure.map_apply 𝒜.continuous.measurable hΓ_meas
  rw [measureReal_def, ENNReal.toReal_pos_iff] at hΓ_pos
  exact cond_isProbabilityMeasure_of_finite (hmap_eq ▸ hΓ_pos.1.ne') (hmap_eq ▸ hΓ_pos.2.ne)

/-- Conditional weak convergence on `EuclideanSpace ℝ (Fin d)` under an invertible continuous
linear map $\mathcal{A}$. -/
theorem IsVaguelyRegularlyVarying.tendsto_probabilityMeasure_cond_smul_map
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_meas : MeasurableSet Γ)
    (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ))
    (hΓ_front : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) = 0) :
    Tendsto
      (fun u : ℝ ↦ FiniteMeasure.normalize
        (⟨(P[|{ω | 𝒜 (Z ω) ∈ u • Γ}]).map (fun ω ↦ u⁻¹ • 𝒜 (Z ω)), inferInstance⟩ :
          FiniteMeasure (EuclideanSpace ℝ (Fin d))))
      atTop
      (𝓝 (⟨((tailMeasureEuclidean ν).map 𝒜)[|Γ],
        isProbabilityMeasure_cond_map_tailMeasureEuclidean ν 𝒜 hΓ_meas hΓ_pos⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) := by
  refine tendsto_of_forall_isClosed_limsup_real_le' fun F hF ↦ ?_
  let cΓ : ℝ := (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ)
  have hden_lim := hRV.tendsto_map_tail_ratio hZ 𝒜 hΓ_meas hΓ_bdd hΓ_front
  obtain ⟨δ₀, hδ₀, hΓ_sub⟩ := hΓ_bdd
  have hΓF_bdd : ∃ δ > 0, Γ ∩ F ⊆ (Metric.closedBall 0 δ)ᶜ :=
    ⟨δ₀, hδ₀, inter_subset_left.trans hΓ_sub⟩
  have hcl_le : (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure (Γ ∩ F)) ≤
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' (Γ ∩ F)) := by
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := subset_compl_closedBall_preimage_equiv 𝒜 (Γ := closure (Γ ∩ F))
      ⟨δ₀ / 2, half_pos hδ₀, fun x hx hxb ↦
        (closure_minimal (inter_subset_left.trans
          (hΓ_sub.trans (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall)))
          Metric.isOpen_ball.isClosed_compl hx)
          (Metric.closedBall_subset_ball (half_lt_self hδ₀) hxb)⟩
    have hfin : tailMeasureEuclidean ν (𝒜 ⁻¹' closure (Γ ∩ F)) ≠ ∞ :=
      ((measure_mono (hsub₁.trans
        (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))).trans_lt
        (tailMeasureEuclidean_compl_ball_lt_top ν hδ₁)).ne
    have hdiff_null : tailMeasureEuclidean ν (𝒜 ⁻¹' closure (Γ ∩ F) \ 𝒜 ⁻¹' (Γ ∩ F)) = 0 := by
      refine measure_mono_null (fun x ⟨hx_cl, hx_not⟩ ↦ ?_) hΓ_front
      have hfeq : frontier (𝒜 ⁻¹' Γ) = 𝒜 ⁻¹' frontier Γ := by
        simpa using (𝒜.toHomeomorph.preimage_frontier Γ).symm
      rw [hfeq]
      have hxF : 𝒜 x ∈ F := hF.closure_eq ▸ closure_mono inter_subset_right hx_cl
      exact ⟨closure_mono inter_subset_left hx_cl,
        fun hx_int ↦ hx_not ⟨interior_subset hx_int, hxF⟩⟩
    have hmeas_le : tailMeasureEuclidean ν (𝒜 ⁻¹' closure (Γ ∩ F)) ≤
        tailMeasureEuclidean ν (𝒜 ⁻¹' (Γ ∩ F)) := calc
      tailMeasureEuclidean ν (𝒜 ⁻¹' closure (Γ ∩ F))
          ≤ tailMeasureEuclidean ν (𝒜 ⁻¹' (Γ ∩ F)) +
              tailMeasureEuclidean ν (𝒜 ⁻¹' closure (Γ ∩ F) \ 𝒜 ⁻¹' (Γ ∩ F)) :=
        (measure_mono fun x hx ↦ by by_cases h : x ∈ 𝒜 ⁻¹' (Γ ∩ F) <;> simp [hx]).trans
          (measure_union_le _ _)
      _ = tailMeasureEuclidean ν (𝒜 ⁻¹' (Γ ∩ F)) := by rw [hdiff_null, add_zero]
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := subset_compl_closedBall_preimage_equiv 𝒜 hΓF_bdd
    have hfin2 : tailMeasureEuclidean ν (𝒜 ⁻¹' (Γ ∩ F)) ≠ ∞ :=
      ((measure_mono (hsub₂.trans
        (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))).trans_lt
        (tailMeasureEuclidean_compl_ball_lt_top ν hδ₂)).ne
    exact ENNReal.toReal_mono hfin2 hmeas_le
  have htarget_real : (((tailMeasureEuclidean ν).map 𝒜)[|Γ]).real F =
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' (Γ ∩ F)) / cΓ := by
    rw [measureReal_def, cond_apply hΓ_meas, Measure.map_apply 𝒜.continuous.measurable hΓ_meas,
      Measure.map_apply 𝒜.continuous.measurable (hΓ_meas.inter hF.measurableSet),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      div_eq_inv_mul]
  change limsup _ atTop ≤ (((tailMeasureEuclidean ν).map 𝒜)[|Γ]).real F
  rw [htarget_real]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : ContinuousAt
      (fun δ : ℝ ↦ ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' (Γ ∩ F)) + δ) / (cΓ - δ)) 0 :=
    (continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by simpa using hΓ_pos.ne')
  have hlim0 : Tendsto
      (fun δ : ℝ ↦ ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' (Γ ∩ F)) + δ) / (cΓ - δ))
      (𝓝[>] 0) (𝓝 ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' (Γ ∩ F)) / cΓ)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev := (hlim0.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).and
    (eventually_nhdsWithin_iff.mpr ((gt_mem_nhds hΓ_pos).mono fun x hx _ ↦ hx))
  obtain ⟨η, ⟨hη1, hη2⟩, hη_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine (limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ measureReal_nonneg))
    ?_).trans hη1.le
  obtain ⟨δ₁, hδ₁, hΓF_pre_sub⟩ := subset_compl_closedBall_preimage_equiv 𝒜 hΓF_bdd
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRV.2.1,
    hRV.eventually_pos_measure_mem_smul_map hZ 𝒜 hΓ_meas ⟨δ₀, hδ₀, hΓ_sub⟩ hΓ_pos hΓ_front,
    eventually_tail_ratio_le_closure_add hZ hRV ⟨δ₁, hδ₁, hΓF_pre_sub⟩ hη_pos,
    hden_lim.eventually (lt_mem_nhds (sub_lt_self cΓ hη_pos))] with u hu hZpos hcond hnum hden
  let νu : FiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨(P[|{ω | 𝒜 (Z ω) ∈ u • Γ}]).map (fun ω ↦ u⁻¹ • 𝒜 (Z ω)), inferInstance⟩
  have hae_map : AEMeasurable (fun ω ↦ u⁻¹ • 𝒜 (Z ω)) (P[|{ω | 𝒜 (Z ω) ∈ u • Γ}]) :=
    ((continuous_const_smul u⁻¹).measurable.comp 𝒜.continuous.measurable).comp_aemeasurable
      (hZ.mono_ac cond_absolutelyContinuous)
  have hprob_map : IsProbabilityMeasure (νu : Measure (EuclideanSpace ℝ (Fin d))) :=
    ⟨by change ((P[|{ω | 𝒜 (Z ω) ∈ u • Γ}]).map (fun ω ↦ u⁻¹ • 𝒜 (Z ω))) Set.univ = 1
        rw [Measure.map_apply_of_aemeasurable hae_map MeasurableSet.univ, Set.preimage_univ]
        exact hcond.2.measure_univ⟩
  have hnorm_eq : (νu.normalize : Measure (EuclideanSpace ℝ (Fin d))) =
      (νu : Measure (EuclideanSpace ℝ (Fin d))) :=
    congr_arg ProbabilityMeasure.toMeasure (ProbabilityMeasure.toFiniteMeasure_normalize_eq_self
      (⟨(νu : Measure (EuclideanSpace ℝ (Fin d))), hprob_map⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
  rw [measureReal_def, hnorm_eq, ← measureReal_def]
  change ((P[|{ω | 𝒜 (Z ω) ∈ u • Γ}]).map (fun ω ↦ u⁻¹ • 𝒜 (Z ω))).real F ≤ _
  have hEu_meas : MeasurableSet (u • Γ) :=
    ((Homeomorph.smulOfNeZero u hu.ne').isOpenEmbedding.measurableEmbedding.measurableSet_image).mpr
      hΓ_meas
  have hinter_eq : {ω | 𝒜 (Z ω) ∈ u • Γ} ∩ (fun ω ↦ u⁻¹ • 𝒜 (Z ω)) ⁻¹' F =
      {ω | 𝒜 (Z ω) ∈ u • (Γ ∩ F)} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_smul_set]
    exact ⟨fun ⟨⟨y, hyΓ, hy⟩, hFω⟩ ↦
        ⟨y, ⟨hyΓ, by rwa [← hy, inv_smul_smul₀ hu.ne'] at hFω⟩, hy⟩,
      fun ⟨y, ⟨hyΓ, hyF⟩, hy⟩ ↦ ⟨⟨y, hyΓ, hy⟩, by rw [← hy, inv_smul_smul₀ hu.ne']; exact hyF⟩⟩
  have hs_null : NullMeasurableSet {ω | 𝒜 (Z ω) ∈ u • Γ} P :=
    hZ.nullMeasurable (𝒜.continuous.measurable hEu_meas)
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hae_map hF.measurableSet,
    ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply₀' hs_null,
    Set.inter_comm, hinter_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, ← div_eq_inv_mul,
    show P.real {ω | 𝒜 (Z ω) ∈ u • (Γ ∩ F)} / P.real {ω | 𝒜 (Z ω) ∈ u • Γ} =
      (P.real {ω | Z ω ∈ u • (𝒜 ⁻¹' (Γ ∩ F))} / P.real {ω | u < ‖Z ω‖}) /
        (P.real {ω | 𝒜 (Z ω) ∈ u • Γ} / P.real {ω | u < ‖Z ω‖}) by
      rw [div_div_div_cancel_right₀ hZpos.ne']
      congr 2; change Z ⁻¹' (𝒜 ⁻¹' (u • (Γ ∩ F))) = _; rw [preimage_smul_equiv]; rfl]
  have hcl_eq : closure (𝒜 ⁻¹' (Γ ∩ F)) = 𝒜 ⁻¹' closure (Γ ∩ F) := by
    simpa using (𝒜.toHomeomorph.preimage_closure (Γ ∩ F)).symm
  rw [hcl_eq] at hnum
  exact div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hη2) hden.le

/-- Identity specialization of conditional weak convergence on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsVaguelyRegularlyVarying.tendsto_probabilityMeasure_cond_smul
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_meas : MeasurableSet Γ)
    (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_pos : 0 < (tailMeasureEuclidean ν).real Γ)
    (hΓ_front : tailMeasureEuclidean ν (frontier Γ) = 0) :
    Tendsto
      (fun u : ℝ ↦ FiniteMeasure.normalize
        (⟨(P[|{ω | Z ω ∈ u • Γ}]).map (fun ω ↦ u⁻¹ • Z ω), inferInstance⟩ :
          FiniteMeasure (EuclideanSpace ℝ (Fin d))))
      atTop
      (𝓝 (⟨(tailMeasureEuclidean ν)[|Γ], by
          rw [measureReal_def, ENNReal.toReal_pos_iff] at hΓ_pos
          exact cond_isProbabilityMeasure_of_finite hΓ_pos.1.ne' hΓ_pos.2.ne⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) := by
  have h := hRV.tendsto_probabilityMeasure_cond_smul_map hZ
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) hΓ_meas hΓ_bdd
    (by simpa using hΓ_pos) (by simpa using hΓ_front)
  convert h using 2 <;> · ext1; simp

/-- Transformed homogeneous tail measure on `PuncturedERealSpace d` under an invertible continuous
linear transformation `𝒜`. -/
@[expose] def mapContinuousLinearEquivTailMeasure
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    LocallyFiniteMeasure (PuncturedERealSpace d) :=
  ⟨(((tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖})⁻¹.toNNReal) •
      ((((tailMeasureEuclidean ν).map 𝒜).comap Subtype.val).map ofEuclideanNE), by
    have hbase : IsLocallyFiniteMeasure
        ((((tailMeasureEuclidean ν).map 𝒜).comap Subtype.val).map ofEuclideanNE) := ⟨fun y ↦ by
      obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds y
      obtain ⟨_, δ₀, hδ₀, hK_sub⟩ :=
        exists_pos_preimageEuclidean_subset_compl_closedBall hK_comp
      obtain ⟨δ₁, hδ₁, hpre_sub⟩ := subset_compl_closedBall_preimage_equiv 𝒜 ⟨δ₀, hδ₀, hK_sub⟩
      refine ⟨K, hK_nhds, ?_⟩
      rw [Measure.map_apply isOpenEmbedding_ofEuclideanNE.continuous.measurable
        hK_comp.isClosed.measurableSet,
        isOpenEmbedding_euclideanNEVal.measurableEmbedding.comap_apply,
        ← preimageEuclidean_eq_image,
        Measure.map_apply 𝒜.continuous.measurable
          (measurableSet_preimageEuclidean hK_comp.isClosed.measurableSet)]
      exact (measure_mono (hpre_sub.trans
        (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))).trans_lt
        (tailMeasureEuclidean_compl_ball_lt_top ν hδ₁)⟩
    infer_instance⟩

@[simp]
theorem mapContinuousLinearEquivTailMeasure_apply
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Φ : Set (PuncturedERealSpace d)} (hΦ : MeasurableSet Φ) :
    (mapContinuousLinearEquivTailMeasure ν 𝒜 : Measure (PuncturedERealSpace d)) Φ =
      (((tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖})⁻¹.toNNReal : ℝ≥0∞) *
        tailMeasureEuclidean ν (𝒜 ⁻¹' preimageEuclidean Φ) := by
  change ((((tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖})⁻¹.toNNReal) •
      ((((tailMeasureEuclidean ν).map 𝒜).comap Subtype.val).map ofEuclideanNE)) Φ = _
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.map_apply isOpenEmbedding_ofEuclideanNE.continuous.measurable hΦ,
    isOpenEmbedding_euclideanNEVal.measurableEmbedding.comap_apply, ← preimageEuclidean_eq_image,
    Measure.map_apply 𝒜.continuous.measurable (measurableSet_preimageEuclidean hΦ)]

/-- Invertible linear equivariance: if $Z \in \mathrm{RV}(\nu, \alpha)$ under a probability measure
$P$ and $\mathcal{A}$ is an invertible continuous linear operator on $\mathbb{R}^d$, then
$\mathcal{A} \circ Z \in \mathrm{RV}(\nu_{\mathcal{A}}, \alpha)$ with
$\nu_{\mathbb{R}^d}(\{x : \|\mathcal{A} x\| > 1\}) > 0$. -/
theorem IsVaguelyRegularlyVarying.comp_continuousLinearEquiv
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    0 < (tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖} ∧
      IsVaguelyRegularlyVarying (𝒜 ∘ Z) P (mapContinuousLinearEquivTailMeasure ν 𝒜) α := by
  let c₀ : ℝ := (tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖}
  have hsphereA : ∀ {r : ℝ}, 0 < r → tailMeasureEuclidean ν {x | ‖𝒜 x‖ = r} = 0 := fun {r} hr ↦
    null_level_of_posHomogeneous hRV.1 (continuous_norm.comp 𝒜.continuous)
      (fun c hc x ↦ by
        dsimp only [Function.comp_apply]
        rw [map_smul, norm_smul, Real.norm_of_nonneg hc.le])
      (fun t ht ↦ by
        obtain ⟨δ₁, hδ₁, hsub⟩ := subset_compl_closedBall_preimage_equiv 𝒜 (Γ := {y | t < ‖y‖})
          ⟨t / 2, half_pos ht, fun y (hy : y ∈ {y : EuclideanSpace ℝ (Fin d) | t < ‖y‖}) hyb ↦ by
            simp only [Set.mem_ofPred_eq] at hy
            simp only [Metric.mem_closedBall, dist_zero_right] at hyb; linarith⟩
        exact ⟨δ₁, hδ₁, hsub.trans (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall)⟩) hr
  have hc₀_pos : 0 < c₀ := by
    let Tinv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      𝒜.symm.toContinuousLinearMap
    let M : ℝ := max ‖Tinv‖ 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨δ₁, hδ₁, hpre1⟩ := subset_compl_closedBall_preimage_equiv 𝒜 (Γ := {y | 1 < ‖y‖})
      ⟨1 / 2, by positivity, fun y (hy : y ∈ {y : EuclideanSpace ℝ (Fin d) | 1 < ‖y‖}) hyb ↦ by
        simp only [Set.mem_ofPred_eq] at hy
        simp only [Metric.mem_closedBall, dist_zero_right] at hyb; linarith⟩
    have hfin1 : tailMeasureEuclidean ν {x | 1 < ‖𝒜 x‖} ≠ ∞ :=
      ((measure_mono (hpre1.trans
        (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))).trans_lt
        (tailMeasureEuclidean_compl_ball_lt_top ν hδ₁)).ne
    have hsubM : {x : EuclideanSpace ℝ (Fin d) | M < ‖x‖} ⊆ {x | 1 < ‖𝒜 x‖} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hle : ‖x‖ ≤ M * ‖𝒜 x‖ := calc
        ‖x‖ = ‖Tinv (𝒜 x)‖ := by change ‖x‖ = ‖𝒜.symm (𝒜 x)‖; rw [𝒜.symm_apply_apply]
        _ ≤ ‖Tinv‖ * ‖𝒜 x‖ := Tinv.le_opNorm _
        _ ≤ M * ‖𝒜 x‖ := mul_le_mul_of_nonneg_right (le_max_left ‖Tinv‖ 1) (norm_nonneg _)
      exact (lt_mul_iff_one_lt_right hM).mp (hx.trans_le hle)
    calc 0 < M ^ (-α) := Real.rpow_pos_of_pos hM _
      _ = (tailMeasureEuclidean ν).real {x | M < ‖x‖} :=
        (hRV.tailMeasureEuclidean_real_norm_gt hZ hM).symm
      _ ≤ c₀ := measureReal_mono hsubM hfin1
  have hfront_gt : ∀ {r : ℝ}, 0 < r →
      tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' {y | r < ‖y‖})) = 0 := fun {r} hr ↦ by
    have hfeq : frontier (𝒜 ⁻¹' {y | r < ‖y‖}) = 𝒜 ⁻¹' frontier {y | r < ‖y‖} := by
      simpa using (𝒜.toHomeomorph.preimage_frontier
        {y : EuclideanSpace ℝ (Fin d) | r < ‖y‖}).symm
    rw [hfeq]; refine measure_mono_null (fun x ⟨hx_cl, hx_int⟩ ↦ ?_) (hsphereA hr)
    have hsub : {z : EuclideanSpace ℝ (Fin d) | r < ‖z‖} ⊆ {z | r ≤ ‖z‖} := fun _ hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz ⊢; exact hz.le
    have hge : r ≤ ‖𝒜 x‖ :=
      closure_minimal hsub (isClosed_le continuous_const continuous_norm) hx_cl
    have hle : ‖𝒜 x‖ ≤ r := not_lt.mp fun hgt ↦ hx_int <| by
      have ho : IsOpen {z : EuclideanSpace ℝ (Fin d) | r < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      rwa [ho.interior_eq]
    exact le_antisymm hle hge
  have hbdd_gt : ∀ {r : ℝ}, 0 < r →
      ∃ δ₀ > 0, {y : EuclideanSpace ℝ (Fin d) | r < ‖y‖} ⊆ (Metric.closedBall 0 δ₀)ᶜ :=
    fun {r} hr ↦ ⟨r / 2, half_pos hr,
      fun y (hy : y ∈ {y : EuclideanSpace ℝ (Fin d) | r < ‖y‖}) hyb ↦ by
        simp only [Set.mem_ofPred_eq] at hy
        simp only [Metric.mem_closedBall, dist_zero_right] at hyb; linarith⟩
  have hnorm_lim : Tendsto (fun u ↦ P.real {ω | u < ‖𝒜 (Z ω)‖} / P.real {ω | u < ‖Z ω‖})
      atTop (𝓝 c₀) := by
    refine (hRV.tendsto_map_tail_ratio hZ 𝒜
      (isOpen_lt continuous_const continuous_norm).measurableSet (hbdd_gt zero_lt_one)
      (hfront_gt zero_lt_one)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [← setOf_norm_gt_eq_smul hu]; rfl
  have hev_pos : ∀ᶠ u in atTop, 0 < P.real {ω | u < ‖(𝒜 ∘ Z) ω‖} := by
    filter_upwards [hRV.2.1, hnorm_lim.eventually (lt_mem_nhds hc₀_pos)] with u hu hrat
    exact (div_pos_iff_of_pos_right hu).mp hrat
  have hν_hom : IsHomogeneousTailMeasure (mapContinuousLinearEquivTailMeasure ν 𝒜) α := by
    refine ⟨hRV.1.1, fun c hc Φ hΦ ↦ ?_⟩
    have hcΦ : MeasurableSet (posScale c hc '' Φ) :=
      (posScale c hc).isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hΦ
    rw [mapContinuousLinearEquivTailMeasure_apply ν 𝒜 hcΦ,
      mapContinuousLinearEquivTailMeasure_apply ν 𝒜 hΦ, preimageEuclidean_image_posScale c hc Φ]
    have hpre_c : 𝒜 ⁻¹' (c • preimageEuclidean Φ) = c • (𝒜 ⁻¹' preimageEuclidean Φ) :=
      preimage_smul_equiv 𝒜 c _
    rw [hpre_c, tailMeasureEuclidean_smul hRV.1 hc]; ring
  refine ⟨hc₀_pos, hν_hom, hev_pos, ?_⟩
  rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  obtain ⟨_, δ₀, hδ₀, hK_sub⟩ :=
    exists_pos_preimageEuclidean_subset_compl_closedBall f.hasCompactSupport
  let r : ℝ := min (δ₀ / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hδ₀) (by positivity)
  let Γ₀ : Set (EuclideanSpace ℝ (Fin d)) := {y | r < ‖y‖}
  have hΓ₀_meas : MeasurableSet Γ₀ := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hΓ₀_pos : 0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ₀) := by
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := subset_compl_closedBall_preimage_equiv 𝒜 (hbdd_gt hr)
    have hfin_r : tailMeasureEuclidean ν (𝒜 ⁻¹' Γ₀) ≠ ∞ :=
      ((measure_mono (hsub₁.trans
        (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))).trans_lt
        (tailMeasureEuclidean_compl_ball_lt_top ν hδ₁)).ne
    exact hc₀_pos.trans_le <| measureReal_mono (fun x (hx : 1 < ‖𝒜 x‖) ↦
      lt_of_le_of_lt ((min_le_right _ _).trans (by norm_num)) hx) hfin_r
  let gf : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    if hy : y = 0 then 0 else f (ofEuclideanNE ⟨y, hy⟩)
  have hgf_zero : ∀ {y : EuclideanSpace ℝ (Fin d)}, ‖y‖ ≤ δ₀ → gf y = 0 := fun {y} hy ↦ by
    dsimp only [gf]; split_ifs with hy0
    · rfl
    · refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      exact hK_sub ⟨hy0, hm⟩ (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
  have hgf_cont : Continuous gf := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy0 : y = 0
    · subst hy0
      have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ₀ ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hδ₀
      exact continuousAt_const.congr (Filter.eventuallyEq_of_mem hmem fun z hz ↦
        (hgf_zero (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz))).symm)
    · have hcon : ContinuousOn gf ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((f.continuous.comp isOpenEmbedding_ofEuclideanNE.continuous).comp
          (Continuous.subtype_mk continuous_subtypeVal fun z : ↥({0}ᶜ : Set _) ↦ z.prop)).congr
          fun z ↦ ?_
        change f (ofEuclideanNE ⟨z.val, z.prop⟩) =
          if hy : z.val = 0 then 0 else f (ofEuclideanNE ⟨z.val, hy⟩)
        exact (dite_eq_right_iff.mpr fun h0 ↦ (z.prop h0).elim).symm
      exact hcon.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hy0)
  let gf_bcf : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup gf hgf_cont ‖f.toBoundedContinuousFunction‖
      fun y ↦ by
        dsimp only [gf]; split_ifs with hy0
        · simp
        · exact BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction _
  have hcond_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hRV.tendsto_probabilityMeasure_cond_smul_map hZ 𝒜 hΓ₀_meas (hbdd_gt hr) hΓ₀_pos
      (hfront_gt hr))) gf_bcf
  have hscale_lim := (hRV.tendsto_map_tail_ratio hZ 𝒜 hΓ₀_meas (hbdd_gt hr)
    (hfront_gt hr)).div hnorm_lim hc₀_pos.ne'
  have hprod := hscale_lim.mul hcond_lim
  have hrhs : ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ₀) / c₀) *
      ∫ y, gf_bcf y ∂(⟨((tailMeasureEuclidean ν).map 𝒜)[|Γ₀],
        isProbabilityMeasure_cond_map_tailMeasureEuclidean ν 𝒜 hΓ₀_meas hΓ₀_pos⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
        ∫ z, f z ∂(mapContinuousLinearEquivTailMeasure ν 𝒜 : Measure _) := by
    have hmap_Γ₀ : ((tailMeasureEuclidean ν).map 𝒜).real Γ₀ =
        (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ₀) := by
      rw [measureReal_def, Measure.map_apply 𝒜.continuous.measurable hΓ₀_meas, ← measureReal_def]
    have hmap_fin : ((tailMeasureEuclidean ν).map 𝒜) Γ₀ ≠ ∞ := by
      intro htop
      have : ((tailMeasureEuclidean ν).map 𝒜).real Γ₀ = 0 := by simp [measureReal_def, htop]
      linarith [hmap_Γ₀]
    have h1 := Measure.toNNReal_smul_integral_cond_eq_setIntegral
      ((tailMeasureEuclidean ν).map 𝒜) Γ₀ (fun y ↦ gf y) hmap_fin
    rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def,
      hmap_Γ₀] at h1
    have h2 : ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ₀) / c₀) *
        ∫ y, gf y ∂(((tailMeasureEuclidean ν).map 𝒜)[|Γ₀]) =
        c₀⁻¹ * ∫ y in Γ₀, gf y ∂((tailMeasureEuclidean ν).map 𝒜) := by
      rw [div_eq_mul_inv, mul_comm _ c₀⁻¹, mul_assoc, h1]
    change ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ₀) / c₀) *
        ∫ y, gf y ∂(((tailMeasureEuclidean ν).map 𝒜)[|Γ₀]) = _
    rw [h2]
    have hset_all : ∫ y in Γ₀, gf y ∂((tailMeasureEuclidean ν).map 𝒜) =
        ∫ y, gf y ∂((tailMeasureEuclidean ν).map 𝒜) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hgf_zero <|
        (not_lt.mp hy).trans ((min_le_left _ _).trans (half_le_self hδ₀.le))
    rw [hset_all]
    change c₀⁻¹ * _ = ∫ z, f z ∂(((c₀⁻¹.toNNReal) •
      ((((tailMeasureEuclidean ν).map 𝒜).comap Subtype.val).map ofEuclideanNE)))
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (inv_nonneg.mpr hc₀_pos.le),
      integral_map isOpenEmbedding_ofEuclideanNE.continuous.aemeasurable
        (map_continuous f).aestronglyMeasurable]
    congr 1
    have hmap_sub : (((tailMeasureEuclidean ν).map 𝒜).comap
        (Subtype.val : {y : EuclideanSpace ℝ (Fin d) // y ≠ 0} → EuclideanSpace ℝ (Fin d))).map
        Subtype.val = (tailMeasureEuclidean ν).map 𝒜 := by
      ext B hB
      have himg : (Subtype.val : {y : EuclideanSpace ℝ (Fin d) // y ≠ 0} → _) ''
          (Subtype.val ⁻¹' B) = B \ {0} := by ext y; simp
      rw [Measure.map_apply measurable_subtypeVal hB,
        isOpenEmbedding_euclideanNEVal.measurableEmbedding.comap_apply, himg,
        Measure.map_apply 𝒜.continuous.measurable (hB.diff (measurableSet_singleton 0)),
        Measure.map_apply 𝒜.continuous.measurable hB]
      have h0_pre : 𝒜 ⁻¹' (B \ {0}) = (𝒜 ⁻¹' B) \ {0} := by
        ext x; simp [map_eq_zero_iff 𝒜 𝒜.injective]
      rw [h0_pre, measure_sdiff_null (tailMeasureEuclidean_singleton_zero ν)]
    conv_lhs => rw [← hmap_sub]
    rw [integral_map measurable_subtypeVal.aemeasurable hgf_cont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [gf, x.prop])
  refine (hrhs ▸ hprod).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRV.2.1, hev_pos,
    hRV.eventually_pos_measure_mem_smul_map hZ 𝒜 hΓ₀_meas (hbdd_gt hr) hΓ₀_pos (hfront_gt hr)]
    with u hu hZpos hAZpos hcond
  let νu : FiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨(P[|{ω | 𝒜 (Z ω) ∈ u • Γ₀}]).map (fun ω ↦ u⁻¹ • 𝒜 (Z ω)), inferInstance⟩
  have hae_map : AEMeasurable (fun ω ↦ u⁻¹ • 𝒜 (Z ω)) (P[|{ω | 𝒜 (Z ω) ∈ u • Γ₀}]) :=
    ((continuous_const_smul u⁻¹).measurable.comp 𝒜.continuous.measurable).comp_aemeasurable
      (hZ.mono_ac cond_absolutelyContinuous)
  have hprob_map : IsProbabilityMeasure (νu : Measure (EuclideanSpace ℝ (Fin d))) :=
    ⟨by change ((P[|{ω | 𝒜 (Z ω) ∈ u • Γ₀}]).map (fun ω ↦ u⁻¹ • 𝒜 (Z ω))) Set.univ = 1
        rw [Measure.map_apply_of_aemeasurable hae_map MeasurableSet.univ, Set.preimage_univ]
        exact hcond.2.measure_univ⟩
  have hnorm_eq : (νu.normalize : Measure (EuclideanSpace ℝ (Fin d))) =
      (νu : Measure (EuclideanSpace ℝ (Fin d))) :=
    congr_arg ProbabilityMeasure.toMeasure (ProbabilityMeasure.toFiniteMeasure_normalize_eq_self
      (⟨(νu : Measure (EuclideanSpace ℝ (Fin d))), hprob_map⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
  change ((P.real {ω | 𝒜 (Z ω) ∈ u • Γ₀} / P.real {ω | u < ‖Z ω‖}) /
      (P.real {ω | u < ‖𝒜 (Z ω)‖} / P.real {ω | u < ‖Z ω‖})) *
    ∫ y, gf y ∂(νu.normalize : Measure (EuclideanSpace ℝ (Fin d))) = _
  rw [hnorm_eq, div_div_div_cancel_right₀ hZpos.ne']
  change (P.real {ω | 𝒜 (Z ω) ∈ u • Γ₀} / P.real {ω | u < ‖𝒜 (Z ω)‖}) *
    ∫ y, gf y ∂((P[|{ω | 𝒜 (Z ω) ∈ u • Γ₀}]).map (fun ω ↦ u⁻¹ • 𝒜 (Z ω))) = _
  rw [integral_map hae_map hgf_cont.aestronglyMeasurable]
  have h1 := Measure.toNNReal_smul_integral_cond_eq_setIntegral P {ω | 𝒜 (Z ω) ∈ u • Γ₀}
    (fun ω ↦ gf (u⁻¹ • 𝒜 (Z ω))) (measure_ne_top P _)
  rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at h1
  rw [div_eq_inv_mul, mul_assoc, h1]
  have hset_u : ∫ ω in {ω | 𝒜 (Z ω) ∈ u • Γ₀}, gf (u⁻¹ • 𝒜 (Z ω)) ∂P =
      ∫ ω, gf (u⁻¹ • 𝒜 (Z ω)) ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω ↦ hgf_zero <| by
      have hnot : u⁻¹ • 𝒜 (Z ω) ∉ Γ₀ := fun hm ↦ hω ⟨u⁻¹ • 𝒜 (Z ω), hm, smul_inv_smul₀ hu.ne' _⟩
      exact (not_lt.mp hnot).trans ((min_le_left _ _).trans (half_le_self hδ₀.le))
  rw [hset_u]
  have hcond_AZ : 0 < u ∧ 0 < P.real {ω | u < ‖(𝒜 ∘ Z) ω‖} ∧
      ∀ r' > 0, (P.map (𝒜 ∘ Z)) (Metric.ball 0 r')ᶜ < ⊤ :=
    ⟨hu, hAZpos, fun _ _ ↦ measure_lt_top _ _⟩
  rw [rescaledTailMeasure_def, dite_eq_left_of_eq_true (eq_true hcond_AZ),
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (inv_nonneg.mpr hAZpos.le)]
  congr 1
  have hg_cont_u : Continuous fun x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} ↦
      ofEuclideanNE ⟨u⁻¹ • x.val, smul_ne_zero (inv_ne_zero hu.ne') x.prop⟩ :=
    isOpenEmbedding_ofEuclideanNE.continuous.comp
      (((continuous_const_smul u⁻¹).comp continuous_subtypeVal).subtype_mk _)
  rw [integral_map hg_cont_u.aemeasurable (map_continuous f).aestronglyMeasurable]
  have hAZ_ae : AEMeasurable (𝒜 ∘ Z) P := 𝒜.continuous.measurable.comp_aemeasurable hZ
  have hcomap_eq : ∫ x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0}, f (ofEuclideanNE ⟨u⁻¹ • x.val,
        smul_ne_zero (inv_ne_zero hu.ne') x.prop⟩) ∂((P.map (𝒜 ∘ Z)).comap Subtype.val) =
      ∫ y, gf (u⁻¹ • y) ∂(P.map (𝒜 ∘ Z)) := by
    have hdec : P.map (𝒜 ∘ Z) =
        ((P.map (𝒜 ∘ Z)).restrict {0}ᶜ) + ((P.map (𝒜 ∘ Z)).restrict {0}) := by
      rw [add_comm, Measure.restrict_add_restrict_compl (measurableSet_singleton 0)]
    have hzero_part : ∫ y, gf (u⁻¹ • y) ∂((P.map (𝒜 ∘ Z)).restrict {0}) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy, smul_zero]; simp [gf]
    have hne_map : (((P.map (𝒜 ∘ Z)).comap
        (Subtype.val : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} → _)).map Subtype.val) =
        (P.map (𝒜 ∘ Z)).restrict {0}ᶜ := by
      ext B hB
      have himg : (Subtype.val : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} → _) ''
          (Subtype.val ⁻¹' B) = B \ {0} := by ext y; simp
      rw [Measure.map_apply measurable_subtypeVal hB,
        isOpenEmbedding_euclideanNEVal.measurableEmbedding.comap_apply, himg,
        Measure.restrict_apply hB]
      rfl
    have hint_bcf : Integrable (fun y ↦ gf (u⁻¹ • y)) (P.map (𝒜 ∘ Z)) :=
      BoundedContinuousFunction.integrable _
        (gf_bcf.compContinuous ⟨_, continuous_const_smul u⁻¹⟩)
    have hcont_smul : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ gf (u⁻¹ • x) :=
      hgf_cont.comp (continuous_const_smul u⁻¹)
    conv_rhs => rw [hdec]
    rw [integral_add_measure (hint_bcf.mono_measure Measure.restrict_le_self)
        (hint_bcf.mono_measure Measure.restrict_le_self),
      hzero_part, add_zero, ← hne_map,
      integral_map measurable_subtypeVal.aemeasurable hcont_smul.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [gf, smul_ne_zero (inv_ne_zero hu.ne') x.prop])
  have hcont_smul : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ gf (u⁻¹ • x) :=
    hgf_cont.comp (continuous_const_smul u⁻¹)
  rw [hcomap_eq, integral_map hAZ_ae hcont_smul.aestronglyMeasurable]
  rfl

end EquivarianceAndCond

/-! ### 5. Symmetric zero-mean Pareto and Gaussian separation witnesses -/

/-- Uniform probability measure on $(-1, 1)$ serving as the base law for the symmetric Pareto
random vector. -/
def symmetricParetoProbMeasure : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (-1 : ℝ) 1)

/-- `symmetricParetoProbMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureSymmetricPareto :
    IsProbabilityMeasure symmetricParetoProbMeasure := by
  refine ⟨?_⟩
  rw [symmetricParetoProbMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioo, show (1 : ℝ) - -1 = 2 by ring, smul_eq_mul,
    ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Symmetric Pareto random vector $\omega |\omega|^{-1/\alpha - 1} e_0$ in
`EuclideanSpace ℝ (Fin d)` with tail index $\alpha$. -/
def symmetricParetoVec (d : ℕ) [NeZero d] (α : ℝ) (ω : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (ω * |ω| ^ (-1 / α - 1)) • EuclideanSpace.single 0 1

private lemma norm_symmetricParetoVec {d : ℕ} [NeZero d] {α ω : ℝ} (hω : ω ≠ 0) :
    ‖symmetricParetoVec d α ω‖ = |ω| ^ (-1 / α) := by
  have hw : 0 < |ω| := abs_pos.mpr hω
  rw [symmetricParetoVec, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw _)]
  calc |ω| * |ω| ^ (-1 / α - 1) = |ω| ^ (1 : ℝ) * |ω| ^ (-1 / α - 1) := by rw [Real.rpow_one]
    _ = |ω| ^ (-1 / α) := by rw [← Real.rpow_add hw]; ring_nf

private def paretoAxisEmbed (d : ℕ) [NeZero d] (α : ℝ) (v : {v : ℝ // v ≠ 0}) :
    PuncturedERealSpace d :=
  ofEuclideanNE ⟨symmetricParetoVec d α v.val, fun h0 ↦
    (Real.rpow_pos_of_pos (abs_pos.mpr v.prop) (-1 / α)).ne'
      (by rw [← norm_symmetricParetoVec (d := d) v.prop, h0, norm_zero])⟩

private lemma continuous_paretoAxisEmbed (d : ℕ) [NeZero d] (α : ℝ) :
    Continuous (paretoAxisEmbed d α) :=
  isOpenEmbedding_ofEuclideanNE.continuous.comp <| Continuous.subtype_mk
    ((continuous_subtypeVal.mul (continuous_subtypeVal.abs.rpow_const fun v ↦
      Or.inl (abs_ne_zero.mpr v.prop))).smul continuous_const) _

private lemma symmetricParetoVec_scale {d : ℕ} [NeZero d] {α c v : ℝ} (hα : 0 < α) (hc : 0 < c) :
    symmetricParetoVec d α (c ^ (-α) * v) = c • symmetricParetoVec d α v := by
  by_cases hv : v = 0
  · simp [symmetricParetoVec, hv]
  · have hcα_pos : 0 < c ^ (-α) := Real.rpow_pos_of_pos hc _
    dsimp only [symmetricParetoVec]; rw [smul_smul]; congr 1
    rw [abs_mul, abs_of_pos hcα_pos, Real.mul_rpow hcα_pos.le (abs_nonneg v),
      ← Real.rpow_mul hc.le]
    calc c ^ (-α) * v * (c ^ (-α * (-1 / α - 1)) * |v| ^ (-1 / α - 1))
        = (c ^ (-α) * c ^ (-α * (-1 / α - 1))) * (v * |v| ^ (-1 / α - 1)) := by ring
      _ = c * (v * |v| ^ (-1 / α - 1)) := by
          rw [← Real.rpow_add hc, show -α + -α * (-1 / α - 1) = 1 by field_simp [hα.ne']; ring,
            Real.rpow_one]

/-- Homogeneous tail measure of `symmetricParetoVec d α` on `PuncturedERealSpace d`. -/
def symmetricParetoTailMeasure (d : ℕ) [NeZero d] (α : ℝ) :
    LocallyFiniteMeasure (PuncturedERealSpace d) :=
  ⟨@dite (Measure (PuncturedERealSpace d)) (0 < α) (Classical.propDecidable _)
      (fun _ ↦ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) •
        ((volume.comap (Subtype.val : {v : ℝ // v ≠ 0} → ℝ)).map (paretoAxisEmbed d α)))
      (fun _ ↦ 0), by
    classical split_ifs with hα
    · have hsub_emb : MeasurableEmbedding (Subtype.val : {v : ℝ // v ≠ 0} → ℝ) :=
        (isClosed_singleton
          (x := (0 : ℝ))).isOpen_compl.isOpenEmbedding_subtypeVal.measurableEmbedding
      have hbase : IsLocallyFiniteMeasure
          ((volume.comap (Subtype.val : {v : ℝ // v ≠ 0} → ℝ)).map (paretoAxisEmbed d α)) :=
        ⟨fun y ↦ by
          obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds y
          obtain ⟨_, δ₀, hδ₀, hK_sub⟩ :=
            exists_pos_preimageEuclidean_subset_compl_closedBall hK_comp
          refine ⟨K, hK_nhds, ?_⟩
          rw [Measure.map_apply (continuous_paretoAxisEmbed d α).measurable
            hK_comp.isClosed.measurableSet, hsub_emb.comap_apply]
          refine (measure_mono ?_).trans_lt
            (measure_Ioo_lt_top (a := -(δ₀ ^ (-α))) (b := δ₀ ^ (-α)))
          rintro _ ⟨v, hvK, rfl⟩
          have hnorm : δ₀ < |v.val| ^ (-1 / α) := norm_symmetricParetoVec (d := d) v.prop ▸
            by simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub ⟨_, hvK⟩
          have hv_pos : 0 < |v.val| := abs_pos.mpr v.prop
          exact abs_lt.mp <| calc
            |v.val| = (|v.val| ^ (-1 / α)) ^ (-α) := by
              rw [← Real.rpow_mul hv_pos.le, show -1 / α * -α = 1 by field_simp [hα.ne'],
                Real.rpow_one]
            _ < δ₀ ^ (-α) := Real.rpow_lt_rpow_of_neg hδ₀ hnorm (neg_lt_zero.mpr hα)⟩
      change IsLocallyFiniteMeasure
        ((2⁻¹ : ℝ≥0) • Measure.map (paretoAxisEmbed d α) (Measure.comap Subtype.val volume))
      infer_instance
    · infer_instance⟩

/-- Positive witness: `symmetricParetoVec d α` under `symmetricParetoProbMeasure` satisfies
`IsVaguelyRegularlyVarying` for every $\alpha > 0$ and $d \ge 1$. -/
theorem isVaguelyRegularlyVarying_symmetricParetoVec {d : ℕ} [NeZero d] {α : ℝ}
    (hα : 0 < α) :
    IsVaguelyRegularlyVarying (symmetricParetoVec d α) symmetricParetoProbMeasure
      (symmetricParetoTailMeasure d α) α := by
  have hZ_meas : Measurable (symmetricParetoVec d α) :=
    (measurable_id.mul (measurable_id.norm.pow_const _)).smul measurable_const
  have hsub_emb : MeasurableEmbedding (Subtype.val : {v : ℝ // v ≠ 0} → ℝ) :=
    (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hν_eq : (symmetricParetoTailMeasure d α : Measure (PuncturedERealSpace d)) =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) •
        ((volume.comap (Subtype.val : {v : ℝ // v ≠ 0} → ℝ)).map (paretoAxisEmbed d α)) := by
    change dite (0 < α) _ _ = _; exact dite_eq_left_of_eq_true (eq_true hα)
  have htail_u : ∀ {u : ℝ}, 1 ≤ u →
      symmetricParetoProbMeasure.real {ω | u < ‖symmetricParetoVec d α ω‖} = u ^ (-α) := by
    intro u hu1
    have hu_pos : 0 < u := zero_lt_one.trans_le hu1
    have hr_le1 : u ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (neg_nonpos.mpr hα.le)
    have hset : {ω | u < ‖symmetricParetoVec d α ω‖} ∩ Ioo (-1 : ℝ) 1 =
        Ioo (-(u ^ (-α))) 0 ∪ Ioo 0 (u ^ (-α)) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union]
      refine ⟨fun ⟨hnorm, _⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hω0 : ω ≠ 0 := fun h0 ↦ by simp [symmetricParetoVec, h0] at hnorm; linarith
        rw [norm_symmetricParetoVec hω0] at hnorm
        have habs_lt : |ω| < u ^ (-α) := calc
          |ω| = (|ω| ^ (-1 / α)) ^ (-α) := by
            rw [← Real.rpow_mul (abs_pos.mpr hω0).le,
              show -1 / α * -α = 1 by field_simp [hα.ne'], Real.rpow_one]
          _ < u ^ (-α) := Real.rpow_lt_rpow_of_neg hu_pos hnorm (neg_lt_zero.mpr hα)
        exact (lt_or_gt_of_ne hω0).imp (fun hn ↦ ⟨(abs_lt.mp habs_lt).1, hn⟩)
          (fun hp ↦ ⟨hp, (abs_lt.mp habs_lt).2⟩)
      · have hω0 : ω ≠ 0 := h.elim (fun h1 ↦ h1.2.ne) (fun h2 ↦ h2.1.ne')
        have habs : |ω| < u ^ (-α) :=
          h.elim (fun h1 ↦ by rw [abs_of_neg h1.2]; linarith)
            (fun h2 ↦ by rw [abs_of_pos h2.1]; exact h2.2)
        refine ⟨?_, by rcases h with h1 | h2 <;> constructor <;> linarith⟩
        rw [norm_symmetricParetoVec hω0]
        calc u = (u ^ (-α)) ^ (-1 / α) := by
              rw [← Real.rpow_mul hu_pos.le, show -α * (-1 / α) = 1 by field_simp [hα.ne'],
                Real.rpow_one]
          _ < |ω| ^ (-1 / α) := Real.rpow_lt_rpow_of_neg (abs_pos.mpr hω0) habs
            (div_neg_of_neg_of_pos (by norm_num) hα)
    have hdisj : Disjoint (Ioo (-(u ^ (-α))) 0) (Ioo 0 (u ^ (-α))) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_gt hx2.1
    rw [measureReal_def, symmetricParetoProbMeasure, smul_apply,
      Measure.restrict_apply' measurableSet_Ioo, hset, measure_union hdisj measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo, sub_neg_eq_add, zero_add, sub_zero, ← two_mul, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hu_pos.le _)]
    ring
  refine ⟨⟨hα, fun c hc Φ hΦ ↦ ?_⟩, ?_, ?_⟩
  · have hcΦ_meas : MeasurableSet (posScale c hc '' Φ) :=
      (posScale c hc).isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hΦ
    rw [hν_eq, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (continuous_paretoAxisEmbed d α).measurable hcΦ_meas,
      Measure.map_apply (continuous_paretoAxisEmbed d α).measurable hΦ,
      hsub_emb.comap_apply, hsub_emb.comap_apply]
    have hset_scale : Subtype.val '' (paretoAxisEmbed d α ⁻¹' (posScale c hc '' Φ)) =
        (fun x : ℝ ↦ c ^ α * x) ⁻¹' (Subtype.val '' (paretoAxisEmbed d α ⁻¹' Φ)) := by
      ext v; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
      have hcα_pos : 0 < c ^ α := Real.rpow_pos_of_pos hc α
      have hsc_id : ∀ {w : ℝ} (hw : w ≠ 0),
          posScale c hc (paretoAxisEmbed d α ⟨c ^ α * w, mul_ne_zero hcα_pos.ne' hw⟩) =
            paretoAxisEmbed d α ⟨w, hw⟩ := fun {w} hw ↦ by
        dsimp only [paretoAxisEmbed]; rw [posScale_ofEuclideanNE]; congr 1; ext1
        have h1 := symmetricParetoVec_scale (d := d) hα hc (v := c ^ α * w)
        rw [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul] at h1
        exact h1.symm
      refine ⟨?_, ?_⟩
      · rintro ⟨u₀, hv0, ⟨y, hyΦ, hy_eq⟩, rfl⟩
        exact ⟨c ^ α * u₀, mul_ne_zero hcα_pos.ne' hv0,
          (posScale c hc).injective ((hsc_id hv0).trans hy_eq.symm) ▸ hyΦ, rfl⟩
      · rintro ⟨w, hcv0, hΦ_mem, heq⟩
        have hv0 : v ≠ 0 := fun h0 ↦ hcv0 (by rw [heq, h0, mul_zero])
        refine ⟨v, hv0, ⟨paretoAxisEmbed d α ⟨c ^ α * v, mul_ne_zero hcα_pos.ne' hv0⟩, ?_,
          hsc_id hv0⟩, rfl⟩
        convert hΦ_mem using 2; exact Subtype.ext heq.symm
    rw [hset_scale, Real.volume_preimage_mul_left (Real.rpow_pos_of_pos hc α).ne',
      abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hc α)), ← Real.rpow_neg hc.le]
    ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu1
    rw [htail_u hu1]; exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hu1) _
  · rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    let K : Set (PuncturedERealSpace d) := tsupport f
    obtain ⟨_, δ₀, hδ₀, hK_sub⟩ :=
      exists_pos_preimageEuclidean_subset_compl_closedBall f.hasCompactSupport
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 δ₀⁻¹)] with u hu_max
    have hu1 : 1 ≤ u := (le_max_left 1 δ₀⁻¹).trans hu_max.le
    have hu_pos : 0 < u := zero_lt_one.trans_le hu1
    have huδ : 1 < u * δ₀ :=
      (inv_lt_iff_one_lt_mul₀ hδ₀).mp ((le_max_right 1 δ₀⁻¹).trans_lt hu_max)
    have hrestrict_eq :
        (rescaledTailMeasure (symmetricParetoVec d α) symmetricParetoProbMeasure u :
          Measure (PuncturedERealSpace d)).restrict K =
        (symmetricParetoTailMeasure d α : Measure (PuncturedERealSpace d)).restrict K := by
      ext Φ hΦ
      rw [Measure.restrict_apply hΦ, Measure.restrict_apply hΦ]
      have hpos_u : 0 < symmetricParetoProbMeasure.real {ω | u < ‖symmetricParetoVec d α ω‖} :=
        (htail_u hu1).symm ▸ Real.rpow_pos_of_pos hu_pos _
      have hΦK := hΦ.inter f.hasCompactSupport.isClosed.measurableSet
      rw [rescaledTailMeasure_apply hZ_meas.aemeasurable hu_pos hpos_u hΦK, htail_u hu1, hν_eq,
        smul_apply, smul_eq_mul,
        Measure.map_apply (continuous_paretoAxisEmbed d α).measurable hΦK, hsub_emb.comap_apply]
      let S : Set ℝ := Subtype.val '' (paretoAxisEmbed d α ⁻¹' (Φ ∩ K))
      have hpre_eq : {ω | symmetricParetoVec d α ω ∈ u • preimageEuclidean (Φ ∩ K)} ∩
          Ioo (-1 : ℝ) 1 = (fun x : ℝ ↦ u ^ α * x) ⁻¹' S := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_preimage,
          Set.mem_image, Subtype.exists, S]
        have huα_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu_pos α
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨x, ⟨hx0, hxΦK⟩, hux⟩, _⟩
          have hω0 : ω ≠ 0 := fun h0 ↦ hx0 <| by
            have := congr_arg (u⁻¹ • ·) hux
            simpa [symmetricParetoVec, h0, inv_smul_smul₀ hu_pos.ne'] using this
          refine ⟨u ^ α * ω, mul_ne_zero huα_pos.ne' hω0, ?_, rfl⟩
          have hsc := symmetricParetoVec_scale (d := d) hα hu_pos (v := u ^ α * ω)
          rw [← mul_assoc, ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hsc
          have hx_eq : symmetricParetoVec d α (u ^ α * ω) = x :=
            (Homeomorph.smulOfNeZero u hu_pos.ne').injective (hsc.symm.trans hux.symm)
          dsimp only [paretoAxisEmbed]
          have hsub_eq : (⟨symmetricParetoVec d α (u ^ α * ω),
              fun h0 ↦ (Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero huα_pos.ne' hω0))
                (-1 / α)).ne' (by
                  rw [← norm_symmetricParetoVec (d := d) (mul_ne_zero huα_pos.ne' hω0), h0,
                    norm_zero])⟩ :
              {y : EuclideanSpace ℝ (Fin d) // y ≠ 0}) = ⟨x, hx0⟩ := Subtype.ext hx_eq
          exact (congr_arg ofEuclideanNE hsub_eq).symm ▸ hxΦK
        · rintro ⟨_, hv0, hvΦK, rfl⟩
          have hsc := symmetricParetoVec_scale (d := d) hα hu_pos (v := u ^ α * ω)
          rw [← mul_assoc, ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hsc
          have hv_norm : δ₀ < |u ^ α * ω| ^ (-1 / α) := norm_symmetricParetoVec (d := d) hv0 ▸
            by simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub ⟨_, hvΦK.2⟩
          have habs_lt1 : |ω| < 1 := by
            have hud_lt : 1 < |ω| ^ (-1 / α) := by
              have h1 := mul_lt_mul_of_pos_left hv_norm hu_pos
              rw [abs_mul, abs_of_pos huα_pos, Real.mul_rpow huα_pos.le (abs_nonneg ω),
                ← Real.rpow_mul hu_pos.le, show α * (-1 / α) = -1 by field_simp [hα.ne'],
                Real.rpow_neg_one, mul_inv_cancel_left₀ hu_pos.ne'] at h1
              exact huδ.trans h1
            by_contra hge1; push Not at hge1
            exact hud_lt.not_ge (Real.rpow_le_one_of_one_le_of_nonpos hge1
              (le_of_lt (div_neg_of_neg_of_pos (by norm_num) hα)))
          exact ⟨⟨symmetricParetoVec d α (u ^ α * ω), ⟨_, hvΦK⟩, hsc.symm⟩, abs_lt.mp habs_lt1⟩
      have hS_fin : volume S ≠ ∞ := by
        refine ((measure_mono ?_).trans_lt (measure_Ioo_lt_top (a := -(δ₀ ^ (-α)))
          (b := δ₀ ^ (-α)))).ne
        rintro _ ⟨v, hvΦK, rfl⟩
        have hnorm : δ₀ < |v.val| ^ (-1 / α) := norm_symmetricParetoVec (d := d) v.prop ▸
          by simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub ⟨_, hvΦK.2⟩
        exact abs_lt.mp <| calc
          |v.val| = (|v.val| ^ (-1 / α)) ^ (-α) := by
            rw [← Real.rpow_mul (abs_pos.mpr v.prop).le,
              show -1 / α * -α = 1 by field_simp [hα.ne'], Real.rpow_one]
          _ < δ₀ ^ (-α) := Real.rpow_lt_rpow_of_neg hδ₀ hnorm (neg_lt_zero.mpr hα)
      have hprob_apply : symmetricParetoProbMeasure
          {ω | symmetricParetoVec d α ω ∈ u • preimageEuclidean (Φ ∩ K)} =
          (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (u ^ (-α)) * volume S) := by
        rw [symmetricParetoProbMeasure, smul_apply, smul_eq_mul,
          Measure.restrict_apply' measurableSet_Ioo, hpre_eq,
          Real.volume_preimage_mul_left (Real.rpow_pos_of_pos hu_pos α).ne',
          abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hu_pos α)), ← Real.rpow_neg hu_pos.le]
      rw [measureReal_def, hprob_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hu_pos.le _)]
      have hring : 2⁻¹ * (u ^ (-α) * (volume S).toReal) / u ^ (-α) = 2⁻¹ * (volume S).toReal := by
        field_simp [(Real.rpow_pos_of_pos hu_pos (-α)).ne']
      rw [hring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hS_fin]
      change _ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * volume S
      rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    have hint_K : ∀ μ : Measure (PuncturedERealSpace d), ∫ y, f y ∂μ = ∫ y in K, f y ∂μ :=
      fun μ ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy).symm
    rw [hint_K (symmetricParetoTailMeasure d α : Measure _),
      hint_K (rescaledTailMeasure (symmetricParetoVec d α) symmetricParetoProbMeasure u :
        Measure _), hrestrict_eq]

/-- When $\alpha > 1$, `symmetricParetoVec d α` is integrable and has mean zero under
`symmetricParetoProbMeasure`. -/
theorem integral_symmetricParetoVec_eq_zero {d : ℕ} [NeZero d] {α : ℝ} (hα : 1 < α) :
    Integrable (symmetricParetoVec d α) symmetricParetoProbMeasure ∧
      ∫ ω, symmetricParetoVec d α ω ∂symmetricParetoProbMeasure = 0 := by
  have hZ_meas : Measurable (symmetricParetoVec d α) :=
    (measurable_id.mul (measurable_id.norm.pow_const _)).smul measurable_const
  have hint := (isVaguelyRegularlyVarying_symmetricParetoVec
    (d := d) (zero_lt_one.trans hα)).integrable hZ_meas.aemeasurable hα
  refine ⟨hint, ?_⟩
  have hneg_map : symmetricParetoProbMeasure.map Neg.neg = symmetricParetoProbMeasure := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, symmetricParetoProbMeasure, smul_apply, smul_apply,
      Measure.restrict_apply hs, Measure.restrict_apply (measurable_neg hs)]
    have hpre : Neg.neg ⁻¹' s ∩ Ioo (-1 : ℝ) 1 = ((-1 : ℝ) * ·) ⁻¹' (s ∩ Ioo (-1 : ℝ) 1) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, neg_one_mul]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [hpre, Real.volume_preimage_mul_left (by norm_num)]; simp
  have hodds : ∀ ω : ℝ, symmetricParetoVec d α (-ω) = -symmetricParetoVec d α ω := fun ω ↦ by
    simp [symmetricParetoVec, neg_smul]
  have hself : ∫ ω, symmetricParetoVec d α ω ∂symmetricParetoProbMeasure =
      -∫ ω, symmetricParetoVec d α ω ∂symmetricParetoProbMeasure := calc
    ∫ ω, symmetricParetoVec d α ω ∂symmetricParetoProbMeasure
        = ∫ ω, symmetricParetoVec d α ω ∂(symmetricParetoProbMeasure.map Neg.neg) := by
          rw [hneg_map]
    _ = ∫ ω, symmetricParetoVec d α (-ω) ∂symmetricParetoProbMeasure :=
        integral_map measurable_neg.aemeasurable
          (hneg_map.symm ▸ hint.aestronglyMeasurable)
    _ = -∫ ω, symmetricParetoVec d α ω ∂symmetricParetoProbMeasure := by
        simp_rw [hodds]; exact integral_neg _
  have h2 : (2 : ℝ) • ∫ ω, symmetricParetoVec d α ω ∂symmetricParetoProbMeasure = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]; exact hself
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Non-vacuity witness: zero-mean integrable random vector satisfying
`IsVaguelyRegularlyVarying`. -/
theorem exists_isVaguelyRegularlyVarying (d : ℕ) [NeZero d] {α : ℝ} (hα : 1 < α) :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (Z : ℝ → EuclideanSpace ℝ (Fin d))
      (ν : LocallyFiniteMeasure (PuncturedERealSpace d)),
      Measurable Z ∧ Integrable Z P ∧ ∫ ω, Z ω ∂P = 0 ∧
        IsVaguelyRegularlyVarying Z P ν α := by
  obtain ⟨hint, hzero⟩ := integral_symmetricParetoVec_eq_zero (d := d) hα
  exact ⟨symmetricParetoProbMeasure, inferInstance, symmetricParetoVec d α,
    symmetricParetoTailMeasure d α,
    (measurable_id.mul (measurable_id.norm.pow_const _)).smul measurable_const, hint, hzero,
    isVaguelyRegularlyVarying_symmetricParetoVec (zero_lt_one.trans hα)⟩

/-- Any a.e.-bounded random vector fails `IsVaguelyRegularlyVarying`. -/
theorem not_isVaguelyRegularlyVarying_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} {C : ℝ}
    (hbdd : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) (ν : LocallyFiniteMeasure (PuncturedERealSpace d)) (α : ℝ) :
    ¬ IsVaguelyRegularlyVarying Z P ν α := by
  intro hRV
  obtain ⟨u, huC, hpos⟩ := ((eventually_ge_atTop C).and hRV.2.1).exists
  have h0 : P {ω | u < ‖Z ω‖} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hbdd] with ω hω (hgt : u < ‖Z ω‖) using by linarith
  exact hpos.ne' (by simp [measureReal_def, h0])

/-- Standard Gaussian random vector along the first coordinate axis in
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianVec (d : ℕ) [NeZero d] (ω : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ω • EuclideanSpace.single 0 1

/-- Negative separation witness: a Gaussian random vector fails `IsVaguelyRegularlyVarying`. -/
theorem not_isVaguelyRegularlyVarying_gaussianVec {d : ℕ} [NeZero d]
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d)) (α : ℝ) :
    ¬ IsVaguelyRegularlyVarying (gaussianVec d) (gaussianReal 0 1) ν α := by
  intro hRV
  have hZ_meas : Measurable (gaussianVec d) := measurable_id.smul measurable_const
  let f : ℝ → ℝ := fun u ↦ (gaussianReal 0 1).real {ω | u < ‖gaussianVec d ω‖}
  have hf_anti : Antitone f := fun u₁ u₂ hu ↦
    measureReal_mono fun ω (hω : ω ∈ {ω | u₂ < ‖gaussianVec d ω‖}) ↦ lt_of_le_of_lt hu hω
  let L : ℝ → ℝ := fun u ↦ u ^ α * f u
  have hL : IsSlowlyVarying L := by
    simpa only [neg_neg] using isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (isRegularlyVarying_norm_tail hZ_meas.aemeasurable hRV)
  have h_atTop := hL.tendsto_rpow_mul_atTop
    ((measurable_id.pow_const α).mul hf_anti.measurable) zero_lt_one
  let g : ℝ → ℝ := fun ω ↦ Real.exp (1 * ω) + Real.exp (-1 * ω)
  have hg_int : Integrable g (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal 1).add (integrable_exp_mul_gaussianReal (-1))
  have hmarkov : ∀ u > 0, Real.exp u * f u ≤ ∫ ω, g ω ∂(gaussianReal 0 1) := fun u hu ↦ by
    have hE_meas : MeasurableSet {ω : ℝ | u < ‖gaussianVec d ω‖} :=
      (isOpen_lt continuous_const (continuous_norm.comp
        (continuous_id.smul continuous_const))).measurableSet
    have hind : Real.exp u * f u =
        ∫ ω, {ω | u < ‖gaussianVec d ω‖}.indicator (fun _ ↦ Real.exp u) ω ∂(gaussianReal 0 1) := by
      dsimp only [f]
      rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]
    rw [hind]
    refine integral_mono
      ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hE_meas) hg_int
      fun ω ↦ ?_
    by_cases hω : ω ∈ {ω | u < ‖gaussianVec d ω‖}
    · simp only [Set.indicator_of_mem hω]
      simp only [Set.mem_ofPred_eq, gaussianVec, norm_smul, PiLp.norm_single, norm_one,
        mul_one, Real.norm_eq_abs] at hω
      rcases le_total 0 ω with h0 | h0
      · rw [abs_of_nonneg h0] at hω
        exact (by rw [one_mul]; exact Real.exp_le_exp.mpr hω.le :
          Real.exp u ≤ Real.exp (1 * ω)).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
      · rw [abs_of_nonpos h0] at hω
        exact (by rw [neg_one_mul]; exact Real.exp_le_exp.mpr hω.le :
          Real.exp u ≤ Real.exp (-1 * ω)).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
    · simp only [Set.indicator_of_notMem hω]
      exact add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h_zero : Tendsto (fun u : ℝ ↦ (∫ ω, g ω ∂gaussianReal 0 1) / (Real.exp u / u ^ (α + 1)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_exp_div_rpow_atTop (α + 1))
  obtain ⟨u, ⟨hu1, hub⟩, hlt1⟩ := (((eventually_gt_atTop (0 : ℝ)).and
    (h_atTop.eventually_gt_atTop 1)).and (h_zero.eventually (gt_mem_nhds zero_lt_one))).exists
  have hle_u : u ^ (1 : ℝ) * L u ≤
      (∫ ω, g ω ∂gaussianReal 0 1) / (Real.exp u / u ^ (α + 1)) := by
    have hu_rpow : u ^ (1 : ℝ) * L u = u ^ (α + 1) * f u := by
      dsimp only [L]; rw [← mul_assoc, ← Real.rpow_add hu1, add_comm]
    rw [hu_rpow, div_div_eq_mul_div, mul_comm _ (u ^ (α + 1)), le_div_iff₀ (Real.exp_pos u)]
    calc u ^ (α + 1) * f u * Real.exp u = u ^ (α + 1) * (Real.exp u * f u) := by ring
      _ ≤ u ^ (α + 1) * ∫ ω, g ω ∂gaussianReal 0 1 :=
        mul_le_mul_of_nonneg_left (hmarkov u hu1) (Real.rpow_nonneg hu1.le _)
  linarith

/-- Non-tautology witness on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$). -/
theorem exists_not_isVaguelyRegularlyVarying (d : ℕ) [NeZero d] :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (Z : ℝ → EuclideanSpace ℝ (Fin d)),
      Measurable Z ∧ ∀ (ν : LocallyFiniteMeasure (PuncturedERealSpace d)) (α : ℝ),
        ¬ IsVaguelyRegularlyVarying Z P ν α :=
  ⟨gaussianReal 0 1, inferInstance, gaussianVec d, measurable_id.smul measurable_const,
    not_isVaguelyRegularlyVarying_gaussianVec⟩

end ProbabilityTheory
