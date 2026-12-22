module

public import PaperLib.Analysis.PDE.NavierSlip.EnergyEstimates

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

/-!
# Uniqueness and Symmetry Preservation for Periodic Navier-Slip Solutions

Time-differentiation of the period-cell $L^2$ energy functional, Gronwall uniqueness for classical
global horizontally periodic Navier-slip Navier-Stokes solutions on the channel slab
$\mathbb{R} \times [-1, 1]$, and preservation of odd-even reflection symmetry and zero horizontal
mean (standard Lean axioms).

## Main declarations

* `NavierSlip.hasDerivAt_cellL2NormSq`, `NavierSlip.hasDerivAt_energy_diff`: parametric
  differentiation of the period-cell $L^2$ energy functional for $C^2$ fields and differences.
* `NavierSlip.unique_isGlobalPeriodicNavierSlipSolution`: $L^2$ energy Gronwall uniqueness for
  global horizontally $2\pi L$-periodic Navier-slip Navier-Stokes solutions with $L, \mu > 0$.
* `NavierSlip.isOddEvenSymmetric_of_isGlobalPeriodicNavierSlipSolution`: preservation of odd-even
  reflection symmetry along global periodic Navier-slip solutions.
* `NavierSlip.hasZeroHorizMean_of_isGlobalPeriodicNavierSlipSolution`: preservation of zero
  horizontal mean for global periodic Navier-slip solutions with odd-even initial data.

## References

* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace NavierSlip

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff ENNReal InnerProductSpace Gradient Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- **Time-Differentiation of the Period-Cell $L^2$ Energy.** For $L > 0$, an open neighborhood
`U` of `closedChannelStrip`, and a $C^2$ velocity field `v` on `(0, ∞) × U`, the period-cell
squared $L^2$ energy $t \mapsto \mathrm{cellL2NormSq}\, L\, (v(t, \cdot))$ is differentiable at
every `t₀ > 0` with derivative given by twice the period-cell $L^2$ inner product of
$\partial_t v(t_0, \cdot)$ with $v(t_0, \cdot)$. -/
theorem hasDerivAt_cellL2NormSq {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {v : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffOn ℝ 2 v (Set.Ioi (0 : ℝ) ×ˢ U)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ cellL2NormSq L (fun x ↦ v (t, x)))
      (2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ v (s, pt2 x₁ x₂)) t₀, v (t₀, pt2 x₁ x₂)⟫_ℝ) t₀ := by
  let K : Set E2 :=
    (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi * L) ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image contDiff_pt2_uncurry.continuous
  have hK_U : K ⊆ U := by
    rintro _ ⟨⟨_, _⟩, ⟨_, h⟩, rfl⟩
    exact hstrip (mem_closedChannelStrip_iff.2 (by simpa [pt2_apply_one] using h))
  let s : Set ℝ := Set.Icc (t₀ / 2) (t₀ + 1)
  have hs_nhds : s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hs_pos : s ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le (half_pos ht₀) ht.1
  have hda (t : ℝ) (ht : 0 < t) (z : E2) (hz : z ∈ U) :
      DifferentiableAt ℝ (fun τ ↦ v (τ, z)) t :=
    ((hv.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_Ioi.prod hU).mem_nhds ⟨by exact ht, hz⟩) |>.comp t
      (hasFDerivAt_prodMk_left t z).differentiableAt
  have hv_dt_cont : ContinuousOn (fun q : ℝ × E2 ↦ fderiv ℝ v q (1, 0)) (s ×ˢ K) := by
    have hf : ContDiffOn ℝ 1 (fderiv ℝ v) (Set.Ioi (0 : ℝ) ×ˢ U) :=
      hv.fderiv_of_isOpen (isOpen_Ioi.prod hU) (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
    exact (hf.continuousOn.clm_apply continuousOn_const).mono (Set.prod_mono hs_pos hK_U)
  have hv_cont : ContinuousOn v (s ×ˢ K) := hv.continuousOn.mono (Set.prod_mono hs_pos hK_U)
  obtain ⟨Md, hMd⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hv_dt_cont
  obtain ⟨Mv, hMv⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hv_cont
  have hdt_eq (t : ℝ) (ht : 0 < t) (z : E2) (hz : z ∈ U) :
      deriv (fun τ ↦ v (τ, z)) t = fderiv ℝ v (t, z) (1, 0) := by
    have hdf : DifferentiableAt ℝ v (t, z) :=
      ((hv.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod hU).mem_nhds ⟨ht, hz⟩)
    have hcomp := (hdf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t z)).hasDerivAt
    exact hcomp.deriv.trans (by simp)
  have hderiv_pt : ∀ t ∈ s, ∀ z ∈ K,
      HasDerivAt (fun τ ↦ ‖v (τ, z)‖ ^ 2)
        (2 * ⟪deriv (fun τ ↦ v (τ, z)) t, v (t, z)⟫_ℝ) t := fun t ht z hz ↦ by
    have h1 := (hda t (hs_pos ht) z (hK_U hz)).hasDerivAt.norm_sq
    simpa only [real_inner_comm] using h1
  have hcell_sub : (periodicCell L : Set E2) ⊆ K := fun z hz ↦ by
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hz
    exact ⟨(z 0, z 1), ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩, pt2_coords z⟩
  have hderiv_bound : ∀ z ∈ (periodicCell L : Set E2), ∀ t ∈ s,
      ‖2 * ⟪deriv (fun τ ↦ v (τ, z)) t, v (t, z)⟫_ℝ‖ ≤ 2 * (max Md 0 * max Mv 0) := by
    intro z hz t ht; have hzK := hcell_sub hz
    have h1 : ‖deriv (fun τ ↦ v (τ, z)) t‖ ≤ max Md 0 := by
      rw [hdt_eq t (hs_pos ht) z (hK_U hzK)]; exact (hMd (t, z) ⟨ht, hzK⟩).trans (le_max_left _ _)
    have h2 : ‖v (t, z)‖ ≤ max Mv 0 := (hMv (t, z) ⟨ht, hzK⟩).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _))) (by norm_num)
  let μL := volume.restrict (periodicCell L : Set E2)
  have hfin : MeasureTheory.IsFiniteMeasure μL :=
    isFiniteMeasure_restrict.2 (isBounded_channelSlice 0 (2 * Real.pi * L)).measure_lt_top.ne
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun z ↦ ‖v (t, z)‖ ^ 2) μL := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
    exact ((hv.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx ↦ ⟨ht, hstrip (periodicCell_subset_closedChannelStrip L hx)⟩)).norm.pow
      2).aestronglyMeasurable (periodicCell L).isOpen.measurableSet
  have hF_int : Integrable (fun z ↦ ‖v (t₀, z)‖ ^ 2) μL :=
    integrableOn_periodicCell_of_continuousOn L ((hv.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hx ↦ ⟨ht₀, hstrip hx⟩)).norm.pow 2)
  have hc_Fp0 : ContinuousOn
      (fun z ↦ 2 * ⟪deriv (fun τ ↦ v (τ, z)) t₀, v (t₀, z)⟫_ℝ) closedChannelStrip := by
    refine continuousOn_const.mul ((ContinuousOn.congr (f := fun z ↦
      fderiv ℝ v (t₀, z) (1, 0)) ?_ fun z hz ↦ hdt_eq t₀ ht₀ z (hstrip hz)).inner
      (hv.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx ↦ ⟨ht₀, hstrip hx⟩))
    have hf := hv.fderiv_of_isOpen (isOpen_Ioi.prod hU) (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
    exact (hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx ↦ ⟨ht₀, hstrip hx⟩)).clm_apply continuousOn_const
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) hs_nhds
    hF_meas hF_int ((hc_Fp0.mono (periodicCell_subset_closedChannelStrip L)).aestronglyMeasurable
      (periodicCell L).isOpen.measurableSet)
    ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2
      (Filter.Eventually.of_forall hderiv_bound))
    (MeasureTheory.integrable_const _)
    ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2
      (Filter.Eventually.of_forall fun z hz t ht ↦ hderiv_pt t ht z (hcell_sub hz)))).2
  have hL_eq : (fun t ↦ ∫ z in (periodicCell L : Set E2), ‖v (t, z)‖ ^ 2) =ᶠ[𝓝 t₀]
      fun t ↦ cellL2NormSq L (fun x ↦ v (t, x)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
    rw [cellL2NormSq_apply]
    exact (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L) (by positivity)
      (integrableOn_periodicCell_of_continuousOn L ((hv.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ hx ↦ ⟨ht, hstrip hx⟩)).norm.pow 2))).1
  have hR_eq : (∫ z in (periodicCell L : Set E2), 2 * ⟪deriv (fun τ ↦ v (τ, z)) t₀, v (t₀, z)⟫_ℝ) =
      2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ v (s, pt2 x₁ x₂)) t₀, v (t₀, pt2 x₁ x₂)⟫_ℝ := by
    rw [(setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L) (by positivity)
      (integrableOn_periodicCell_of_continuousOn L hc_Fp0)).1,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x₁ _ ↦ by rw [← intervalIntegral.integral_const_mul]
  rw [hR_eq] at hmain
  exact hmain.congr_of_eventuallyEq hL_eq.symm

/-- **Time-Differentiation of the Difference Energy.** Corollary of `hasDerivAt_cellL2NormSq` for
the difference `u₁ - u₂` of two $C^2$ space-time velocity fields on `(0, ∞) × U`. -/
theorem hasDerivAt_energy_diff {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ContDiffOn ℝ 2 u₁ (Set.Ioi (0 : ℝ) ×ˢ U))
    (hu₂ : ContDiffOn ℝ 2 u₂ (Set.Ioi (0 : ℝ) ×ˢ U))
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ cellL2NormSq L (fun x ↦ u₁ (t, x) - u₂ (t, x)))
      (2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ u₁ (s, pt2 x₁ x₂)) t₀ - deriv (fun s ↦ u₂ (s, pt2 x₁ x₂)) t₀,
          u₁ (t₀, pt2 x₁ x₂) - u₂ (t₀, pt2 x₁ x₂)⟫_ℝ) t₀ := by
  have hmain := hasDerivAt_cellL2NormSq (v := fun p ↦ u₁ p - u₂ p) hL hU hstrip (hu₁.sub hu₂) ht₀
  have hda (v : ℝ × E2 → E2) (hv : ContDiffOn ℝ 2 v (Set.Ioi (0 : ℝ) ×ˢ U))
      (z : E2) (hz : z ∈ U) : DifferentiableAt ℝ (fun τ ↦ v (τ, z)) t₀ :=
    ((hv.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_Ioi.prod hU).mem_nhds ⟨by exact ht₀, hz⟩) |>.comp t₀
      (hasFDerivAt_prodMk_left t₀ z).differentiableAt
  have hEq : (2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪deriv (fun s ↦ u₁ (s, pt2 x₁ x₂) - u₂ (s, pt2 x₁ x₂)) t₀,
        u₁ (t₀, pt2 x₁ x₂) - u₂ (t₀, pt2 x₁ x₂)⟫_ℝ) =
      2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ u₁ (s, pt2 x₁ x₂)) t₀ - deriv (fun s ↦ u₂ (s, pt2 x₁ x₂)) t₀,
          u₁ (t₀, pt2 x₁ x₂) - u₂ (t₀, pt2 x₁ x₂)⟫_ℝ := by
    congr 1
    refine intervalIntegral.integral_congr fun x₁ _ ↦
      intervalIntegral.integral_congr fun x₂ hx₂ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx₂
    have hz_cs : pt2 x₁ x₂ ∈ closedChannelStrip :=
      mem_closedChannelStrip_iff.2 (by simpa [pt2_apply_one] using hx₂)
    have hsub := deriv_sub (hda u₁ hu₁ _ (hstrip hz_cs)) (hda u₂ hu₂ _ (hstrip hz_cs))
    rw [show (fun s ↦ u₁ (s, pt2 x₁ x₂) - u₂ (s, pt2 x₁ x₂)) =
      (fun s ↦ u₁ (s, pt2 x₁ x₂)) - (fun s ↦ u₂ (s, pt2 x₁ x₂)) from rfl, hsub]
  rw [hEq] at hmain
  exact hmain

private theorem continuousOn_energy_diff {L T : ℝ} (hL : 0 < L) {U : Set E2}
    (hstrip : closedChannelStrip ⊆ U) {u₀ : E2 → E2} {u₁ u₂ : ℝ × E2 → E2}
    (hu1_0 : ∀ x ∈ closedChannelStrip, u₁ (0, x) = u₀ x)
    (hu2_0 : ∀ x ∈ closedChannelStrip, u₂ (0, x) = u₀ x)
    (hu1U : ContDiffOn ℝ 2 u₁ (Set.Ioi (0 : ℝ) ×ˢ U))
    (hu2U : ContDiffOn ℝ 2 u₂ (Set.Ioi (0 : ℝ) ×ˢ U))
    (hH1 : ∀ t : Set.Ici (0 : ℝ), IsInChannelH2 (fun x ↦ u₁ (t.val, x)))
    (hH2 : ∀ t : Set.Ici (0 : ℝ), IsInChannelH2 (fun x ↦ u₂ (t.val, x)))
    (hcont1 : Continuous fun t : Set.Ici (0 : ℝ) ↦ cellH2Vec L (hH1 t))
    (hcont2 : Continuous fun t : Set.Ici (0 : ℝ) ↦ cellH2Vec L (hH2 t)) :
    ContinuousOn (fun t ↦ cellL2NormSq L (fun z ↦ u₁ (t, z) - u₂ (t, z))) (Set.Icc 0 T) := by
  let w (t : ℝ) (z : E2) : E2 := u₁ (t, z) - u₂ (t, z)
  have hcont_sub : Continuous (fun t : Set.Ici (0 : ℝ) ↦
      cellH2Vec L (hH1 t) - cellH2Vec L (hH2 t)) := hcont1.sub hcont2
  have hcont_norm : Continuous (fun t : Set.Ici (0 : ℝ) ↦ cellL2Norm L (w t.val)) := by
    rw [continuous_iff_continuousAt]; intro t₀
    refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont_sub.continuousAt (ε / Real.sqrt 2)
      (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hdiff_h2 : IsInChannelH2 (fun z ↦ w t.val z - w t₀.val z) :=
      ((hH1 t).sub (hH2 t)).sub ((hH1 t₀).sub (hH2 t₀))
    have hcont_fn (s : Set.Ici (0 : ℝ)) : ContinuousOn (w s.val) closedChannelStrip := by
      by_cases hs0 : s.val = 0
      · exact (continuousOn_const (c := (0 : E2))).congr fun z hz ↦ by
          simp [w, hs0, hu1_0 z hz, hu2_0 z hz]
      · exact (hu1U.sub hu2U).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hz ↦ ⟨lt_of_le_of_ne s.property (Ne.symm hs0), hstrip hz⟩
    have hsym : cellL2Norm L (fun z ↦ w t₀.val z - w t.val z) =
        cellL2Norm L (fun z ↦ w t.val z - w t₀.val z) := by
      simp only [cellL2Norm_apply, cellL2NormSq_apply]; congr 1
      refine intervalIntegral.integral_congr fun x₁ _ ↦
        intervalIntegral.integral_congr fun x₂ _ ↦ by rw [← norm_neg]; simp [neg_sub]
    have h_l2_le : cellL2Norm L (fun z ↦ w t.val z - w t₀.val z) < ε := by
      refine (cellL2Norm_le_sqrt_two_mul_cellH2Norm hL.le hdiff_h2).trans_lt ?_
      rw [cellH2Norm_of_isInChannelH2 L hdiff_h2,
        cellH2Vec_sub L ((hH1 t).sub (hH2 t)) ((hH1 t₀).sub (hH2 t₀)),
        cellH2Vec_sub L (hH1 t) (hH2 t), cellH2Vec_sub L (hH1 t₀) (hH2 t₀)]
      have hdist : ‖(cellH2Vec L (hH1 t) - cellH2Vec L (hH2 t)) -
          (cellH2Vec L (hH1 t₀) - cellH2Vec L (hH2 t₀))‖ < ε / Real.sqrt 2 := by
        simpa only [dist_eq_norm] using hball ht
      exact (mul_lt_mul_of_pos_left hdist (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    have hd1 : cellL2Norm L (w t.val) - cellL2Norm L (w t₀.val) < ε := by
      have : cellL2Norm L (w t.val) ≤
          cellL2Norm L (fun z ↦ w t.val z - w t₀.val z) + cellL2Norm L (w t₀.val) := by
        simpa [sub_add_cancel] using cellL2Norm_add_le hL.le
          ((hcont_fn t).sub (hcont_fn t₀)) (hcont_fn t₀)
      linarith
    have hd2 : cellL2Norm L (w t₀.val) - cellL2Norm L (w t.val) < ε := by
      have : cellL2Norm L (w t₀.val) ≤
          cellL2Norm L (fun z ↦ w t₀.val z - w t.val z) + cellL2Norm L (w t.val) := by
        simpa [sub_add_cancel] using cellL2Norm_add_le hL.le
          ((hcont_fn t₀).sub (hcont_fn t)) (hcont_fn t)
      linarith [hsym]
    exact abs_lt.2 ⟨by linarith, hd1⟩
  have hsq : Continuous (fun t : Set.Ici (0 : ℝ) ↦ cellL2NormSq L (w t.val)) := by
    have heq : (fun t : Set.Ici (0 : ℝ) ↦ cellL2NormSq L (w t.val)) =
        fun t ↦ (cellL2Norm L (w t.val)) ^ 2 := funext fun t ↦ by
      rw [cellL2Norm_apply]; exact (Real.sq_sqrt (cellL2NormSq_nonneg hL.le _)).symm
    rw [heq]; exact hcont_norm.pow 2
  exact (continuousOn_iff_continuous_domRestrict.2 hsq).mono Set.Icc_subset_Ici_self

private theorem integral_convective_self_eq_zero {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {u w : E2 → E2} (hu_cd : ContDiffOn ℝ 2 u U)
    (hw_cd : ContDiffOn ℝ 2 w U) (hdiv_u : IsClassicalDivergenceFreeOn channelStrip u)
    (hu_per : IsHorizPeriodic L u) (hw_per : IsHorizPeriodic L w)
    (hu_top : ∀ x₁ : ℝ, u (pt2 x₁ 1) 1 = 0) (hu_bot : ∀ x₁ : ℝ, u (pt2 x₁ (-1)) 1 = 0) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪directionalConvection u w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) = 0 := by
  let F (z : E2) : E2 := ‖w z‖ ^ 2 • u z
  have hF_cd : ContDiffOn ℝ 1 F U := ((hw_cd.of_le one_le_two).norm_sq ℝ).smul
    (hu_cd.of_le one_le_two)
  have hF_per : IsHorizPeriodic L F := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
    simp only [F, isHorizPeriodic_iff.1 hw_per x₁ x₂, isHorizPeriodic_iff.1 hu_per x₁ x₂]
  have hFi := periodicCell_integral_div_eq hL.le hU hstrip hF_cd hF_per
  have hFb : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (F (pt2 x₁ 1) 1 - F (pt2 x₁ (-1)) 1)) = 0 := by
    refine (intervalIntegral.integral_congr fun x₁ _ ↦ ?_).trans intervalIntegral.integral_zero
    simp [F, hu_top x₁, hu_bot x₁]
  rw [hFb] at hFi
  have hF_pt : ∀ z ∈ (periodicCell L : Set E2),
      (fderiv ℝ F z e₀) 0 + (fderiv ℝ F z e₁) 1 = 2 * ⟪directionalConvection u w z, w z⟫_ℝ := by
    intro z hz
    have hz_cs : z ∈ (channelStrip : Set E2) :=
      channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hz
    have hzU := hstrip (channelStrip_subset_closedChannelStrip hz_cs)
    have hdu := ((hu_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hzU)
    have hdw := ((hw_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hzU)
    have hdn : HasFDerivAt (fun y ↦ ‖w y‖ ^ 2)
        ((fderivInnerCLM ℝ (w z, w z)).comp ((fderiv ℝ w z).prod (fderiv ℝ w z))) z := by
      have h1 := hdw.hasFDerivAt.inner ℝ hdw.hasFDerivAt
      simpa only [real_inner_self_eq_norm_sq, hdw.hasFDerivAt.fderiv] using h1
    have htot : fderiv ℝ F z = ‖w z‖ ^ 2 • fderiv ℝ u z +
        (fderiv ℝ (fun y ↦ ‖w y‖ ^ 2) z).smulRight (u z) :=
      (hdn.smul hdu.hasFDerivAt).fderiv.trans (by rw [hdn.fderiv])
    have hdiv_u1 : (fderiv ℝ u z e₀) 0 + (fderiv ℝ u z e₁) 1 = 0 := by
      simpa only [pointwiseDiv_eq_coord_sum] using hdiv_u.pointwiseDiv_eq_zero hz_cs
    have hdn_v (v : E2) : fderiv ℝ (fun y ↦ ‖w y‖ ^ 2) z v = 2 * ⟪w z, fderiv ℝ w z v⟫_ℝ := by
      rw [hdn.fderiv]; simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, real_inner_comm (fderiv ℝ w z v) (w z)]; ring
    have hu_exp : u z = u z 0 • e₀ + u z 1 • e₁ := by ext k; fin_cases k <;> simp
    have hfw : fderiv ℝ w z (u z) = u z 0 • fderiv ℝ w z e₀ + u z 1 • fderiv ℝ w z e₁ := by
      conv_lhs => rw [hu_exp, map_add, map_smul, map_smul]
    have hinn (a b : E2) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    have hdiv_sc := congrArg (‖w z‖ ^ 2 * ·) hdiv_u1
    simp only [mul_zero] at hdiv_sc
    rw [htot, directionalConvection_apply, hfw]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hdn_v e₀, hdn_v e₁]; simp only [hinn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination hdiv_sc
  have hcF : ContinuousOn (fun z ↦ (fderiv ℝ F z e₀) 0 + (fderiv ℝ F z e₁) 1)
      closedChannelStrip :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      ((hF_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      ((hF_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const))).mono hstrip
  have hcC : ContinuousOn (fun z ↦ ⟪directionalConvection u w z, w z⟫_ℝ) closedChannelStrip :=
    ((funext fun z ↦ directionalConvection_apply u w z :
      directionalConvection u w = fun z ↦ fderiv ℝ w z (u z)) ▸
      ((hw_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply hu_cd.continuousOn)).inner
      hw_cd.continuousOn |>.mono hstrip
  have hiF := integrableOn_periodicCell_of_continuousOn L hcF
  have hiC := integrableOn_periodicCell_of_continuousOn L hcC
  have hP : 0 ≤ 2 * Real.pi * L := by positivity
  rw [← (setIntegral_channelSlice_eq_iterated hP hiF).1] at hFi
  rw [← (setIntegral_channelSlice_eq_iterated hP hiC).1]
  have hset_eq : ∫ z in (periodicCell L : Set E2), ((fderiv ℝ F z e₀) 0 + (fderiv ℝ F z e₁) 1) =
      2 * ∫ z in (periodicCell L : Set E2), ⟪directionalConvection u w z, w z⟫_ℝ := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_channelSlice _ _) fun z hz ↦ hF_pt z hz
  linarith [hFi, hset_eq]

private theorem eq_zero_on_closedChannelStrip_of_cellL2NormSq_eq_zero {L : ℝ} (hL : 0 < L)
    {w : E2 → E2} (hw_cont : ContinuousOn w closedChannelStrip) (hw_per : IsHorizPeriodic L w)
    (hE0 : cellL2NormSq L w = 0) {x : E2} (hx : x ∈ closedChannelStrip) : w x = 0 := by
  have hnorm_ae : (fun z ↦ ‖w z‖ ^ 2) =ᵐ[volume.restrict (periodicCell L : Set E2)] 0 := by
    have hi := integrableOn_periodicCell_of_continuousOn L (hw_cont.norm.pow 2)
    refine (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hi).1 ?_
    rw [← hE0, cellL2NormSq_apply]
    exact (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
      (by positivity) hi).1
  have hzero_cell : ∀ z ∈ (periodicCell L : Set E2), w z = 0 := by
    intro z hz; by_contra hne
    obtain ⟨W, hW_open, hUW⟩ := continuousOn_iff'.1
      ((hw_cont.norm.pow 2).mono (periodicCell_subset_closedChannelStrip L))
      (Set.Ioi 0) isOpen_Ioi
    have hres := ae_iff.1 hnorm_ae
    rw [Measure.restrict_apply' (measurableSet_channelSlice 0 (2 * Real.pi * L))] at hres
    have hzW : z ∈ W ∩ (periodicCell L : Set E2) := by
      rw [← hUW]; exact ⟨pow_pos (norm_pos_iff.2 hne) 2, hz⟩
    refine (hW_open.inter (periodicCell L).isOpen).measure_ne_zero volume ⟨z, hzW⟩
      (measure_mono_null (fun y hy ↦ ?_) hres)
    rw [← hUW] at hy; exact ⟨ne_of_gt hy.1, hy.2⟩
  have hzero_strip : ∀ z ∈ (channelStrip : Set E2), w z = 0 := by
    intro z hz; rw [SetLike.mem_coe, mem_channelStrip_iff] at hz
    set P := 2 * Real.pi * L; have hP : 0 < P := by positivity
    set m : ℤ := ⌊z 0 / P⌋
    have hm1 : 0 ≤ z 0 - (m : ℝ) * P := by linarith [(le_div_iff₀ hP).1 (Int.floor_le (z 0 / P))]
    have hm2 : z 0 - (m : ℝ) * P < P := by
      linarith [(div_lt_iff₀ hP).1 (Int.lt_floor_add_one (z 0 / P))]
    rw [show w z = w (z + horizShift ((-m : ℝ) * P)) from by
      simpa only [Int.cast_neg] using (hw_per.add_horizShift_int (-m) z).symm]
    by_cases h0 : z 0 - (m : ℝ) * P = 0
    · have hpt : z + horizShift ((-m : ℝ) * P) = pt2 0 (z 1) := by
        ext i; fin_cases i
        · simp [horizShift_apply_zero]; linarith
        · simp [horizShift_apply_one]
      have ht : Tendsto (fun n : ℕ ↦ pt2 (1 / ((n : ℝ) + 2) * P) (z 1)) atTop
          (𝓝 (z + horizShift ((-m : ℝ) * P))) := by
        have hlim0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) * P) atTop (𝓝 (0 * P)) :=
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul tendsto_const_nhds
        rw [zero_mul] at hlim0
        simpa only [Function.comp_def, hpt] using
          (contDiff_pt2_uncurry.continuous.tendsto (0, z 1)).comp
            (hlim0.prodMk_nhds tendsto_const_nhds)
      have hz_mem : z + horizShift ((-m : ℝ) * P) ∈ closedChannelStrip := by
        rw [hpt, mem_closedChannelStrip_iff, pt2_apply_one]; exact ⟨hz.1.le, hz.2.le⟩
      have hn_mem : ∀ n : ℕ, pt2 (1 / ((n : ℝ) + 2) * P) (z 1) ∈ (periodicCell L : Set E2) :=
        fun n ↦ by
          rw [SetLike.mem_coe, mem_channelSlice_iff, pt2_apply_zero, pt2_apply_one]
          exact ⟨mul_pos (one_div_pos.2 (by positivity)) hP,
            mul_lt_of_lt_one_left hP ((div_lt_one (by positivity)).2 (by linarith)), hz.1, hz.2⟩
      have hlim_val := (hw_cont _ hz_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
          (Filter.Eventually.of_forall fun n ↦ periodicCell_subset_closedChannelStrip L (hn_mem n)))
      exact tendsto_nhds_unique hlim_val (tendsto_const_nhds.congr'
        (Filter.Eventually.of_forall fun n ↦ (hzero_cell _ (hn_mem n)).symm))
    · refine hzero_cell _ ?_
      rw [SetLike.mem_coe, mem_channelSlice_iff]
      have hadd0 : (z + horizShift ((-m : ℝ) * P)) 0 = z 0 - (m : ℝ) * P := by
        simp [horizShift_apply_zero, sub_eq_add_neg]
      rw [hadd0, show (z + horizShift ((-m : ℝ) * P)) 1 = z 1 by simp [horizShift_apply_one]]
      exact ⟨lt_of_le_of_ne hm1 (Ne.symm h0), hm2, hz.1, hz.2⟩
  have hlim_cs := (hw_cont x hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_interior_pt2 x)
      (Filter.Eventually.of_forall fun n ↦
        channelStrip_subset_closedChannelStrip (seq_interior_mem_channelStrip hx n)))
  exact tendsto_nhds_unique hlim_cs (tendsto_const_nhds.congr'
    (Filter.Eventually.of_forall fun n ↦ (hzero_strip _ (seq_interior_mem_channelStrip hx n)).symm))

/-- **Uniqueness of Global Periodic Navier-Slip Solutions.** If `(u₁, q₁)` and `(u₂, q₂)` both
satisfy `IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ uᵢ qᵢ` with `0 < L` and `0 < μ`, then
`u₁ (t, x) = u₂ (t, x)` for all `t ≥ 0` and `x ∈ closedChannelStrip`. -/
theorem unique_isGlobalPeriodicNavierSlipSolution {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {Ξ : ℝ × ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q₁ q₂ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (h1 : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u₁ q₁)
    (h2 : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u₂ q₂) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ x ∈ closedChannelStrip, u₁ (t, x) = u₂ (t, x) := by
  intro T hT x hx
  by_cases hT0 : T = 0
  · subst hT0; rw [(isGlobalPeriodicNavierSlipSolution_iff.1 h1).1 x hx,
      (isGlobalPeriodicNavierSlipSolution_iff.1 h2).1 x hx]
  have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  obtain ⟨hu1_0, hns1, hbc1, hperq1, ⟨U₁, hU₁, hs₁, hu1_cd, hq1_cd⟩, ⟨hH1, hcont1⟩⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 h1
  obtain ⟨hu2_0, hns2, hbc2, hperq2, ⟨U₂, hU₂, hs₂, hu2_cd, hq2_cd⟩, ⟨hH2, hcont2⟩⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 h2
  let U : Set E2 := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hstrip : closedChannelStrip ⊆ U := Set.subset_inter hs₁ hs₂
  have hu1U : ContDiffOn ℝ 2 u₁ (Set.Ioi (0 : ℝ) ×ˢ U) :=
    hu1_cd.mono (Set.prod_mono Subset.rfl Set.inter_subset_left)
  have hu2U : ContDiffOn ℝ 2 u₂ (Set.Ioi (0 : ℝ) ×ˢ U) :=
    hu2_cd.mono (Set.prod_mono Subset.rfl Set.inter_subset_right)
  have hq1U : ContDiffOn ℝ 1 q₁ (Set.Ioi (0 : ℝ) ×ˢ U) :=
    hq1_cd.mono (Set.prod_mono Subset.rfl Set.inter_subset_left)
  have hq2U : ContDiffOn ℝ 1 q₂ (Set.Ioi (0 : ℝ) ×ˢ U) :=
    hq2_cd.mono (Set.prod_mono Subset.rfl Set.inter_subset_right)
  let E (t : ℝ) : ℝ := cellL2NormSq L (fun z ↦ u₁ (t, z) - u₂ (t, z))
  have hE0 : E 0 = 0 := by
    rw [show E 0 = ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, (0 : ℝ) from by
      simp only [E, cellL2NormSq_apply]
      refine intervalIntegral.integral_congr fun x₁ _ ↦
        intervalIntegral.integral_congr fun x₂ hx₂ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx₂
      have hx_cs : pt2 x₁ x₂ ∈ closedChannelStrip :=
        mem_closedChannelStrip_iff.2 (by simpa [pt2_apply_one] using hx₂)
      simp [hu1_0 _ hx_cs, hu2_0 _ hx_cs]]
    simp
  have hE_cont : ContinuousOn E (Set.Icc 0 T) :=
    continuousOn_energy_diff hL hstrip hu1_0 hu2_0 hu1U hu2U hH1 hH2 hcont1 hcont2
  have hM2_ex : ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, (periodicSupConst L + 1) * cellH2Norm L (fun z ↦ u₂ (t, z)) ≤ M₂ :=
    by
    let f2 : Set.Ici (0 : ℝ) → ℝ := fun t ↦ (periodicSupConst L + 1) * ‖cellH2Vec L (hH2 t)‖
    have hf2_cont : Continuous f2 := continuous_const.mul hcont2.norm
    have hcomp : IsCompact {t : Set.Ici (0 : ℝ) | t.val ∈ Set.Icc 0 T} :=
      (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
    obtain ⟨t_max, _, ht_max⟩ := hcomp.exists_isMaxOn ⟨⟨0, le_rfl⟩, ⟨le_rfl, hT⟩⟩
      hf2_cont.continuousOn
    refine ⟨max (f2 t_max) 0, le_max_right _ _, fun t ht ↦ ?_⟩
    rw [cellH2Norm_of_isInChannelH2 L (hH2 ⟨t, ht.1⟩)]
    exact (ht_max ⟨ht.1, ht.2⟩).trans (le_max_left _ _)
  obtain ⟨M₂, hM2_nn, hM2⟩ := hM2_ex
  let B : ℝ := max Ξ.2 0 + max Ξ.1 0
  let εb : ℝ := μ / (2 * max B 1)
  have hεb : 0 < εb := by dsimp [εb]; positivity
  let K_gron : ℝ := M₂ ^ 2 / μ + 2 * B * (1 + 4 / εb)
  have hK_nn : 0 ≤ K_gron := by dsimp [K_gron, B]; positivity
  have hderiv_ineq : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ Ep : ℝ, HasDerivAt E Ep t ∧ Ep ≤ K_gron * E t := by
    intro t ht
    have hEd := hasDerivAt_energy_diff hL hU hstrip hu1U hu2U ht.1
    refine ⟨_, hEd, ?_⟩
    let u1t (z : E2) : E2 := u₁ (t, z); let u2t (z : E2) : E2 := u₂ (t, z)
    let w (z : E2) : E2 := u1t z - u2t z; let r (z : E2) : ℝ := q₁ (t, z) - q₂ (t, z)
    have hu1t_cd : ContDiffOn ℝ 2 u1t U :=
      hu1U.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨ht.1, hz⟩)
    have hu2t_cd : ContDiffOn ℝ 2 u2t U :=
      hu2U.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨ht.1, hz⟩)
    have hw_cd : ContDiffOn ℝ 2 w U := hu1t_cd.sub hu2t_cd
    have hr_cd : ContDiffOn ℝ 1 r U :=
      (hq1U.sub hq2U).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨ht.1, hz⟩)
    have hw_bc : IsNavierSlipVelocity L μ Ξ w := (hbc1 t ht.1.le).sub (hbc2 t ht.1.le)
    have hr_per : IsHorizPeriodic L r := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
      simp only [r, isHorizPeriodic_iff.1 (hperq1 t ht.1) x₁ x₂,
        isHorizPeriodic_iff.1 (hperq2 t ht.1) x₁ x₂]
    obtain ⟨_, hdiv1, hq1_diff, hm1⟩ := (isClassicalNavierStokesOn_iff.1 hns1) t ht.1
    obtain ⟨_, hdiv2, hq2_diff, hm2⟩ := (isClassicalNavierStokesOn_iff.1 hns2) t ht.1
    have hdiv_w : IsClassicalDivergenceFreeOn channelStrip w := by
      refine isClassicalDivergenceFreeOn_iff.2 ⟨((hw_cd.of_le one_le_two).differentiableOn
        one_ne_zero).mono (channelStrip_subset_closedChannelStrip.trans hstrip), fun z hz ↦ ?_⟩
      have hzU := hstrip (channelStrip_subset_closedChannelStrip hz)
      have hd1 := ((hu1t_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hzU)
      have hd2 := ((hu2t_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hzU)
      rw [pointwiseDiv_eq_coord_sum]
      change (fderiv ℝ (u1t - u2t) z e₀) 0 + (fderiv ℝ (u1t - u2t) z e₁) 1 = 0
      rw [fderiv_sub hd1 hd2, sub_apply, sub_apply, PiLp.sub_apply, PiLp.sub_apply]
      have h1z := hdiv1.pointwiseDiv_eq_zero hz; have h2z := hdiv2.pointwiseDiv_eq_zero hz
      rw [pointwiseDiv_eq_coord_sum] at h1z h2z; linarith
    have hibp := periodicCell_stokes_ibp hL hU hstrip hw_cd hr_cd hdiv_w hw_bc hr_per
    have hbc1_t := isNavierSlipVelocity_iff.1 (hbc1 t ht.1.le)
    have hbc2_t := isNavierSlipVelocity_iff.1 (hbc2 t ht.1.le)
    have hw_bc' := isNavierSlipVelocity_iff.1 hw_bc
    have hconv1 := abs_integral_convective_diff_le hL hμ hU hstrip hu2t_cd hw_cd hdiv_w
      hw_bc'.1 (fun x₁ ↦ (hw_bc'.2 x₁).1) (fun x₁ ↦ (hw_bc'.2 x₁).2.1) hbc2_t.1
    have htrace := periodicCell_boundary_trace_le hL hU hstrip (hw_cd.of_le one_le_two) εb hεb
    have hmom_pt : ∀ z ∈ (periodicCell L : Set E2),
        ⟪deriv (fun s ↦ u₁ (s, z)) t - deriv (fun s ↦ u₂ (s, z)) t, w z⟫_ℝ =
          -(⟪∇ r z - μ • Δ w z, w z⟫_ℝ) - ⟪directionalConvection w u2t z, w z⟫_ℝ -
          ⟪directionalConvection u1t w z, w z⟫_ℝ := by
      intro z hz
      have hz_cs : z ∈ (channelStrip : Set E2) :=
        channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hz
      have hzU := hstrip (channelStrip_subset_closedChannelStrip hz_cs)
      have hm1z := (hm1 z hz_cs).2; have hm2z := (hm2 z hz_cs).2
      have hsub_dt : deriv (fun s ↦ u₁ (s, z)) t - deriv (fun s ↦ u₂ (s, z)) t =
          (∇ (fun y ↦ q₂ (t, y)) z - ∇ (fun y ↦ q₁ (t, y)) z) -
          (μ • Δ (fun y ↦ u₂ (t, y)) z - μ • Δ (fun y ↦ u₁ (t, y)) z) -
          (directionalConvection u1t u1t z - directionalConvection u2t u2t z) := by
        have hm := congrArg₂ (· - ·) hm1z hm2z
        dsimp [u1t, u2t] at hm ⊢
        rw [← sub_eq_zero]; rw [sub_zero] at hm; rw [← hm]; abel
      have hgrad_sub : ∇ r z = ∇ (fun y ↦ q₁ (t, y)) z - ∇ (fun y ↦ q₂ (t, y)) z :=
        gradient_sub ((hq1_diff z hz_cs).differentiableAt (channelStrip.isOpen.mem_nhds hz_cs))
          ((hq2_diff z hz_cs).differentiableAt (channelStrip.isOpen.mem_nhds hz_cs))
      have hlap_sub : Δ w z = Δ u1t z - Δ u2t z := by
        have hd1 := (hu1t_cd.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)).differentiableOn
          one_ne_zero |>.differentiableAt (hU.mem_nhds hzU)
        have hd2 := (hu2t_cd.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)).differentiableOn
          one_ne_zero |>.differentiableAt (hU.mem_nhds hzU)
        rw [laplacian_eq_traceL, laplacian_eq_traceL, laplacian_eq_traceL]
        have heq_f : fderiv ℝ w =ᶠ[𝓝 z] fderiv ℝ u1t - fderiv ℝ u2t := by
          filter_upwards [hU.mem_nhds hzU] with y hy
          have hy1 := ((hu1t_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
            (hU.mem_nhds hy)
          have hy2 := ((hu2t_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
            (hU.mem_nhds hy)
          exact fderiv_sub hy1 hy2
        rw [heq_f.fderiv_eq, fderiv_sub hd1 hd2, map_sub]
      have hconv_split : directionalConvection u1t u1t z - directionalConvection u2t u2t z =
          directionalConvection w u2t z + directionalConvection u1t w z := by
        have hd1 := ((hu1t_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds hzU)
        have hd2 := ((hu2t_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds hzU)
        have hw_eq : w = u1t - u2t := rfl
        rw [directionalConvection_apply, directionalConvection_apply, directionalConvection_apply,
          directionalConvection_apply, hw_eq, fderiv_sub hd1 hd2, sub_apply]
        simp only [Pi.sub_apply, map_sub]; abel
      rw [hsub_dt, hgrad_sub, hlap_sub, hconv_split]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
      dsimp [u1t, u2t]; ring
    have hskew_u1 := integral_convective_self_eq_zero hL hU hstrip hu1t_cd hw_cd hdiv1
      hbc1_t.1 hw_bc'.1 (fun x₁ ↦ (hbc1_t.2 x₁).1) (fun x₁ ↦ (hbc1_t.2 x₁).2.1)
    have hsplit_dt : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ u₁ (s, pt2 x₁ x₂)) t - deriv (fun s ↦ u₂ (s, pt2 x₁ x₂)) t,
          w (pt2 x₁ x₂)⟫_ℝ) =
        -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪∇ r (pt2 x₁ x₂) - μ • Δ w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) -
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪directionalConvection w u2t (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) := by
      have hc1 : ContinuousOn (fun z ↦ ⟪∇ r z - μ • Δ w z, w z⟫_ℝ) closedChannelStrip :=
        (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
          (hr_cd.continuousOn_fderiv_of_isOpen hU le_rfl)).sub ((continuousOn_const (c := μ)).smul
          (continuousOn_laplacian_of_contDiffOn hU
            (hw_cd.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2))))).inner
          hw_cd.continuousOn |>.mono hstrip
      have hc2 : ContinuousOn (fun z ↦ ⟪directionalConvection w u2t z, w z⟫_ℝ)
          closedChannelStrip :=
        ((funext fun z ↦ directionalConvection_apply w u2t z :
          directionalConvection w u2t = fun z ↦ fderiv ℝ u2t z (w z)) ▸
          ((hu2t_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
            hw_cd.continuousOn)).inner hw_cd.continuousOn |>.mono hstrip
      have hc3 : ContinuousOn (fun z ↦ ⟪directionalConvection u1t w z, w z⟫_ℝ)
          closedChannelStrip :=
        ((funext fun z ↦ directionalConvection_apply u1t w z :
          directionalConvection u1t w = fun z ↦ fderiv ℝ w z (u1t z)) ▸
          ((hw_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
            hu1t_cd.continuousOn)).inner hw_cd.continuousOn |>.mono hstrip
      have hi1 := integrableOn_periodicCell_of_continuousOn L hc1
      have hi2 := integrableOn_periodicCell_of_continuousOn L hc2
      have hi3 := integrableOn_periodicCell_of_continuousOn L hc3
      have hi_lhs : IntegrableOn (fun z ↦ ⟪deriv (fun s ↦ u₁ (s, z)) t -
          deriv (fun s ↦ u₂ (s, z)) t, w z⟫_ℝ) (periodicCell L : Set E2) volume := by
        refine ((hi1.neg.sub hi2).sub hi3).congr_fun ?_ (measurableSet_channelSlice _ _)
        intro z hz; exact (hmom_pt z hz).symm
      have hP : 0 ≤ 2 * Real.pi * L := by positivity
      rw [← (setIntegral_channelSlice_eq_iterated hP hi_lhs).1,
        ← (setIntegral_channelSlice_eq_iterated hP hi1).1,
        ← (setIntegral_channelSlice_eq_iterated hP hi2).1]
      rw [← (setIntegral_channelSlice_eq_iterated hP hi3).1] at hskew_u1
      have hset : ∫ z in (periodicCell L : Set E2),
          ⟪deriv (fun s ↦ u₁ (s, z)) t - deriv (fun s ↦ u₂ (s, z)) t, w z⟫_ℝ =
          -(∫ z in (periodicCell L : Set E2), ⟪∇ r z - μ • Δ w z, w z⟫_ℝ) -
          (∫ z in (periodicCell L : Set E2), ⟪directionalConvection w u2t z, w z⟫_ℝ) -
          (∫ z in (periodicCell L : Set E2), ⟪directionalConvection u1t w z, w z⟫_ℝ) := by
        rw [setIntegral_congr_fun (measurableSet_channelSlice _ _) fun z hz ↦ hmom_pt z hz]
        refine (integral_sub (hi1.neg.sub hi2) hi3).trans ?_
        congr 1; exact (integral_sub hi1.neg hi2).trans (by congr 1; exact integral_neg _)
      linarith [hset, hskew_u1]
    set Dtot := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2
    set D01 := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ((fderiv ℝ w (pt2 x₁ x₂) e₁) 0) ^ 2
    have hD01_le_Dtot : D01 ≤ Dtot := by
      have hcD01 : ContinuousOn (fun z ↦ ((fderiv ℝ w z e₁) 0) ^ 2) closedChannelStrip :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          ((hw_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
            continuousOn_const)).pow 2).mono hstrip
      have hiD01 := integrableOn_periodicCell_of_continuousOn L hcD01
      have hiDtot := integrableOn_periodicCell_of_continuousOn L (continuousOn_sum_fderiv_sq hstrip
        (hw_cd.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)) 1)
      have hP : 0 ≤ 2 * Real.pi * L := by positivity
      have hDtot_eq : ∫ z in (periodicCell L : Set E2), 1 * ∑ i : Fin 2, ∑ j : Fin 2,
            ((fderiv ℝ w z (EuclideanSpace.single j 1)) i) ^ 2 = Dtot := by
        rw [(setIntegral_channelSlice_eq_iterated hP hiDtot).1]; simp [Dtot]
      dsimp [D01]
      rw [← (setIntegral_channelSlice_eq_iterated hP hiD01).1, ← hDtot_eq]
      refine setIntegral_mono_ae_restrict hiD01 hiDtot
        ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2
          (Filter.Eventually.of_forall fun z _ ↦ ?_))
      simp only [one_mul, Fin.sum_univ_two]
      linarith [sq_nonneg ((fderiv ℝ w z e₀) 0), sq_nonneg ((fderiv ℝ w z e₀) 1),
        sq_nonneg ((fderiv ℝ w z e₁) 1)]
    set Btop := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ 1) 0) ^ 2
    set Bbot := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ (-1)) 0) ^ 2
    have hBtop_nn : 0 ≤ Btop :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
    have hBbot_nn : 0 ≤ Bbot :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
    have hbd_slip : Ξ.2 * Btop + Ξ.1 * Bbot ≤ B * (Btop + Bbot) := by
      have h1 : Ξ.2 ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
      have h2 : Ξ.1 ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))
      nlinarith [hBtop_nn, hBbot_nn]
    have hM2_t := hM2 t ⟨ht.1.le, ht.2.le⟩
    have hM2_sq : ((periodicSupConst L + 1) * cellH2Norm L u2t) ^ 2 ≤ M₂ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (by linarith [periodicSupConst_nonneg L]) (cellH2Norm_nonneg L u2t))
        hM2_nn).2 hM2_t
    have hEt_nn : 0 ≤ E t := cellL2NormSq_nonneg hL.le _
    have hconv_le : |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪directionalConvection w u2t (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ| ≤
        (μ / 2) * Dtot + (M₂ ^ 2 / (2 * μ)) * E t :=
      hconv1.trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hM2_sq (by positivity)) hEt_nn) _)
    have hB_abs : B * (Btop + Bbot) ≤ (μ / 2) * Dtot + B * (1 + 4 / εb) * E t := by
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      have hε_prod : B * εb ≤ μ / 2 := by
        dsimp [εb]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have := le_max_left B 1
        nlinarith [hμ.le, hB_nn]
      nlinarith [htrace, hD01_le_Dtot, hB_nn, show 0 ≤ D01 from
        intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _]
    have hconv_neg : -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪directionalConvection w u2t (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) ≤
        (μ / 2) * Dtot + (M₂ ^ 2 / (2 * μ)) * E t :=
      (neg_le_abs _).trans hconv_le
    have hsum_bd : -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪∇ r (pt2 x₁ x₂) - μ • Δ w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) ≤
        -μ * Dtot + B * (Btop + Bbot) := by linarith [hibp, hbd_slip]
    rw [hsplit_dt]
    have hK_eq : K_gron * E t = 2 * ((M₂ ^ 2 / (2 * μ)) * E t + B * (1 + 4 / εb) * E t) := by
      dsimp [K_gron]; field_simp [hμ.ne']
    have hsum_bd' : -∫ (x₁ : ℝ) in (0 : ℝ)..(2 * Real.pi * L), ∫ (x₂ : ℝ) in (-1 : ℝ)..1,
          ⟪∇ r (pt2 x₁ x₂) - μ • Δ w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ ≤
        -(μ / 2) * Dtot + B * (1 + 4 / εb) * E t := by linarith [hsum_bd, hB_abs]
    linarith [hK_eq, hsum_bd', hconv_neg]
  have hEt_zero : E T = 0 := by
    by_contra hne
    have hE_pos : 0 < E T := lt_of_le_of_ne (cellL2NormSq_nonneg hL.le _) (Ne.symm hne)
    let Cexp := Real.exp (K_gron * T)
    have hCexp : 0 < Cexp := Real.exp_pos _
    have hlim : Tendsto (fun t₀ : ℝ ↦ E t₀ * Cexp) (𝓝[>] 0) (𝓝 (E 0 * Cexp)) := by
      have hcw : ContinuousWithinAt E (Set.Icc 0 T) 0 := hE_cont 0 ⟨le_rfl, hT_pos.le⟩
      have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[Set.Icc 0 T] 0 :=
        nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hT_pos) fun _ h ↦ ⟨h.1.le, h.2.le⟩)
      exact (hcw.tendsto.mono_left hmono).mul_const Cexp
    rw [hE0, zero_mul] at hlim
    obtain ⟨t₀, ht₀_small, ht₀_mem⟩ :=
      ((hlim.eventually (gt_mem_nhds hE_pos)).and (Ioo_mem_nhdsGT hT_pos)).exists
    have hgron := le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := fun t ↦ K_gron * E t)
      (δ := E t₀) (K := K_gron) (ε := 0) (a := t₀) (b := T)
      (hE_cont.mono (Set.Icc_subset_Icc ht₀_mem.1.le le_rfl))
      (fun t ht r hr ↦ by
        obtain ⟨Ep, hEp, hEp_le⟩ := hderiv_ineq t ⟨ht₀_mem.1.trans_le ht.1, ht.2⟩
        have hsl : ∃ᶠ z in 𝓝[>] t, slope E t z < r :=
          hEp.hasDerivWithinAt.liminf_right_slope_le (hEp_le.trans_lt hr)
        exact hsl.mono fun z hz ↦ by
          simpa only [slope_def_field, div_eq_inv_mul] using hz)
      le_rfl (fun _ _ ↦ by simp) T ⟨ht₀_mem.2.le, le_rfl⟩
    rw [gronwallBound_ε0] at hgron
    have hexp : Real.exp (K_gron * (T - t₀)) ≤ Cexp :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht₀_mem.1]) hK_nn)
    have hle := hgron.trans (mul_le_mul_of_nonneg_left hexp (cellL2NormSq_nonneg hL.le _))
    linarith
  have hw_cont : ContinuousOn (fun z ↦ u₁ (T, z) - u₂ (T, z)) closedChannelStrip :=
    ((hu1U.sub hu2U).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hz ↦ ⟨hT_pos, hstrip hz⟩)
  have hper_w : IsHorizPeriodic L (fun y ↦ u₁ (T, y) - u₂ (T, y)) :=
    isHorizPeriodic_iff.2 fun a b ↦ by
      simp only [isHorizPeriodic_iff.1 (isNavierSlipVelocity_iff.1 (hbc1 T hT)).1 a b,
        isHorizPeriodic_iff.1 (isNavierSlipVelocity_iff.1 (hbc2 T hT)).1 a b]
  exact sub_eq_zero.1 (eq_zero_on_closedChannelStrip_of_cellL2NormSq_eq_zero hL hw_cont hper_w
    hEt_zero hx)

private noncomputable def reflX : E2 ≃ₗᵢ[ℝ] E2 where
  toFun x := pt2 (-x 0) (x 1)
  invFun x := pt2 (-x 0) (x 1)
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

private theorem reflX_apply (x : E2) : reflX x = pt2 (-x 0) (x 1) := rfl

private theorem isInLocalWkp_comp_reflX {f : E2 → ℝ} (hf : IsInLocalWkp 2 f) :
    IsInLocalWkp 2 (fun x ↦ f (reflX x)) := by
  rw [isInLocalWkp_def]; intro a b hab
  have hmaps : Set.MapsTo (reflX : E2 → E2) (channelSlice a b : Set E2)
      (channelSlice (-b) (-a) : Set E2) := fun x hx ↦ by
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hx ⊢
    exact ⟨by simp [reflX_apply]; linarith, by simp [reflX_apply]; linarith,
      by simp [reflX_apply, hx.2.2.1], by simp [reflX_apply, hx.2.2.2]⟩
  have hcov := Wkp.IsChangeOfVariables.continuousLinearEquiv (k := 2)
    reflX.toContinuousLinearEquiv hmaps
  refine ⟨Wkp.compL hcov (sliceWkp hf (-b) (-a)), ?_⟩
  filter_upwards [Wkp.value_compL_ae hcov (sliceWkp hf (-b) (-a)),
    hcov.ae_comp (value_sliceWkp_ae hf (-b) (-a))] with x hx1 hx2
  exact hx1.trans hx2

private theorem laplacian_reflX_conj {g : E2 → E2} {x : E2} (hg : ContDiffAt ℝ 2 g (reflX x)) :
    Δ (fun y ↦ reflX (g (reflX y))) x = reflX (Δ g (reflX x)) := by
  let L : E2 →L[ℝ] E2 := (reflX.toContinuousLinearEquiv : E2 →L[ℝ] E2)
  have he : ContDiff ℝ 2 L := L.contDiff
  have hcomp_cd : ContDiffAt ℝ 2 (g ∘ reflX) x := hg.comp x he.contDiffAt
  have h1 : Δ (L ∘ (g ∘ reflX)) x = L (Δ (g ∘ reflX) x) := by
    have hdf : DifferentiableAt ℝ (fderiv ℝ (g ∘ reflX)) x :=
      (hcomp_cd.fderiv_right (by norm_num : ((1 : ℕ∞ω) + 1) ≤ 2)).differentiableAt one_ne_zero
    obtain ⟨V, hVx, hV_cd⟩ := hcomp_cd.contDiffOn (m := 1) one_le_two (by simp)
    obtain ⟨W, hWV, hW_open, hxW⟩ := mem_nhds_iff.1 hVx
    have hfd_eq : fderiv ℝ (L ∘ (g ∘ reflX)) =ᶠ[𝓝 x] fun y ↦ L.comp (fderiv ℝ (g ∘ reflX) y) := by
      filter_upwards [hW_open.mem_nhds hxW] with y hy
      have hy_dif : DifferentiableAt ℝ (g ∘ reflX) y :=
        ((hV_cd.mono hWV).differentiableOn one_ne_zero).differentiableAt (hW_open.mem_nhds hy)
      exact (L.hasFDerivAt.comp y hy_dif.hasFDerivAt).fderiv
    have hpost := ((ContinuousLinearMap.compL ℝ E2 E2 E2 L).hasFDerivAt.comp x
      hdf.hasFDerivAt).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (L ∘ (g ∘ reflX))) x =
        (ContinuousLinearMap.compL ℝ E2 E2 E2 L).comp (fderiv ℝ (fderiv ℝ (g ∘ reflX)) x) := by
      rw [hfd_eq.fderiv_eq]; exact hpost
    rw [laplacian_eq_traceL, laplacian_eq_traceL, hfd2, ContinuousLinearMap.traceL_apply,
      ContinuousLinearMap.traceL_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ContinuousLinearMap.comp_apply]
  rw [show (fun y ↦ reflX (g (reflX y))) = L ∘ (g ∘ reflX) by rfl, h1,
    laplacian_comp_linearIsometryEquiv_right reflX g]
  rfl

private theorem isGlobalPeriodicNavierSlipSolution_reflX {L μ : ℝ} {Ξ : ℝ × ℝ}
    {u₀ : E2 → E2} {u : ℝ × E2 → E2} {q : ℝ × E2 → ℝ} (hsym0 : IsOddEvenSymmetric u₀)
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q) :
    IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ (fun p ↦ reflX (u (p.1, reflX p.2)))
      (fun p ↦ q (p.1, reflX p.2)) := by
  obtain ⟨hu0, hns, hbc, hperq, ⟨U, hU, hstrip, hu_cd, hq_cd⟩, ⟨hH2, hcont⟩⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  let R : E2 →L[ℝ] E2 := (reflX.toContinuousLinearEquiv : E2 →L[ℝ] E2)
  have hR_cd : ContDiff ℝ 2 R := R.contDiff
  rw [isGlobalPeriodicNavierSlipSolution_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : reflX x ∈ closedChannelStrip := by
      rw [mem_closedChannelStrip_iff] at hx ⊢; simpa [reflX_apply] using hx
    rw [hu0 _ hx', reflX_apply, reflX_apply]
    have hs := isOddEvenSymmetric_iff.1 hsym0 (x 0) (x 1) (mem_closedChannelStrip_iff.1 hx)
    ext i; fin_cases i
    · simp [hs.1]
    · simp [hs.2]
  · rw [isClassicalNavierStokesOn_iff]; intro t ht
    obtain ⟨hucd, hdiv, hqd, hmom⟩ := (isClassicalNavierStokesOn_iff.1 hns) t ht
    have hsub : Set.MapsTo reflX (channelStrip : Set E2) (channelStrip : Set E2) := fun x hx ↦ by
      rw [SetLike.mem_coe, mem_channelStrip_iff] at hx ⊢; simpa [reflX_apply] using hx
    have hfd_u : ∀ x ∈ (channelStrip : Set E2), fderiv ℝ (fun y ↦ reflX (u (t, reflX y))) x =
        R.comp ((fderiv ℝ (fun y ↦ u (t, y)) (reflX x)).comp R) := fun x hx ↦ by
      have hdu := (hucd.differentiableOn (by norm_num)).differentiableAt
        (channelStrip.isOpen.mem_nhds (hsub hx))
      exact ((R.hasFDerivAt.comp (reflX x) hdu.hasFDerivAt).comp x R.hasFDerivAt).fderiv
    refine ⟨hR_cd.comp_contDiffOn (hucd.comp hR_cd.contDiffOn hsub),
      isClassicalDivergenceFreeOn_iff.2 ⟨(hR_cd.differentiable (by norm_num)).differentiableOn.comp
        ((hucd.of_le one_le_two).differentiableOn one_ne_zero |>.comp
          R.differentiable.differentiableOn hsub) (Set.mapsTo_univ _ _), fun x hx ↦ ?_⟩,
      hqd.comp R.differentiable.differentiableOn hsub, fun x hx ↦ ?_⟩
    · rw [pointwiseDiv_eq_coord_sum, hfd_u x hx]
      have h0 : reflX e₀ = -e₀ := by ext i; fin_cases i <;> simp [reflX_apply]
      have h1 : reflX e₁ = e₁ := by ext i; fin_cases i <;> simp [reflX_apply]
      have hd := hdiv.pointwiseDiv_eq_zero (hsub hx); rw [pointwiseDiv_eq_coord_sum] at hd
      change reflX ((fderiv ℝ (fun y ↦ u (t, y)) (reflX x)) (reflX e₀)) 0 +
        reflX ((fderiv ℝ (fun y ↦ u (t, y)) (reflX x)) (reflX e₁)) 1 = 0
      rw [h0, h1, map_neg]; simp only [reflX_apply, pt2_apply_zero, pt2_apply_one, PiLp.neg_apply,
        neg_neg]; exact hd
    · obtain ⟨hdt, hm⟩ := hmom (reflX x) (hsub hx)
      refine ⟨R.differentiableAt.comp _ hdt, ?_⟩
      have hdt_eq : deriv (fun s ↦ reflX (u (s, reflX x))) t =
          reflX (deriv (fun s ↦ u (s, reflX x)) t) :=
        (R.hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt).deriv
      have hconv_eq : directionalConvection (fun y ↦ reflX (u (t, reflX y)))
            (fun y ↦ reflX (u (t, reflX y))) x =
          reflX (directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) (reflX x)) := by
        rw [directionalConvection_apply, directionalConvection_apply, hfd_u x hx]
        change R ((fderiv ℝ (fun y ↦ u (t, y)) (reflX x)) (R (R (u (t, reflX x))))) = _
        rw [show R (R (u (t, reflX x))) = u (t, reflX x) from reflX.left_inv _]; rfl
      have hlap_eq : Δ (fun y ↦ reflX (u (t, reflX y))) x =
          reflX (Δ (fun y ↦ u (t, y)) (reflX x)) :=
        laplacian_reflX_conj (g := fun y ↦ u (t, y))
          (hucd.contDiffAt (channelStrip.isOpen.mem_nhds (hsub hx)))
      have hgrad_eq : ∇ (fun y ↦ q (t, reflX y)) x = reflX (∇ (fun y ↦ q (t, y)) (reflX x)) :=
        (gradient_comp_linearIsometryEquiv_right reflX (fun y ↦ q (t, y)) x).trans
          (by ext i; fin_cases i <;> rfl)
      dsimp only
      rw [hdt_eq, hconv_eq, hlap_eq, hgrad_eq, ← reflX.map_smul, ← reflX.map_add, ← reflX.map_sub,
        ← reflX.map_add, hm]; simp only [Pi.zero_apply, map_zero]
  · intro t ht
    refine isNavierSlipVelocity_iff.2 ⟨isHorizPeriodic_iff.2 fun x₁ x₂ ↦ ?_, fun x₁ ↦ ?_⟩
    · have hp := isHorizPeriodic_iff.1 (isNavierSlipVelocity_iff.1 (hbc t ht)).1
        (-x₁ - 2 * Real.pi * L) x₂
      rw [show -x₁ - 2 * Real.pi * L + 2 * Real.pi * L = -x₁ by ring] at hp
      simp only [reflX_apply, pt2_apply_zero, pt2_apply_one, neg_add_rev]
      rw [add_comm (-(2 * Real.pi * L)) (-x₁), ← sub_eq_add_neg, ← hp]
    · obtain ⟨ha, hb, hd1, hd2, hs1, hs2⟩ := (isNavierSlipVelocity_iff.1 (hbc t ht)).2 (-x₁)
      have hf0 : (fun y ↦ reflX (u (t, reflX (pt2 x₁ y))) 0) = -(fun y ↦ u (t, pt2 (-x₁) y) 0) :=
        funext fun y ↦ by simp [reflX_apply]
      refine ⟨by simp [reflX_apply, ha], by simp [reflX_apply, hb], hf0 ▸ hd1.neg, hf0 ▸ hd2.neg,
        ?_, ?_⟩
      · rw [hf0, hd1.hasDerivAt.neg.deriv]; simp only [reflX_apply, pt2_apply_zero, pt2_apply_one]
        linarith [hs1]
      · rw [hf0, hd2.hasDerivAt.neg.deriv]; simp only [reflX_apply, pt2_apply_zero, pt2_apply_one]
        linarith [hs2]
  · intro t ht; refine isHorizPeriodic_iff.2 fun x₁ x₂ ↦ ?_
    have hp := isHorizPeriodic_iff.1 (hperq t ht) (-x₁ - 2 * Real.pi * L) x₂
    rw [show -x₁ - 2 * Real.pi * L + 2 * Real.pi * L = -x₁ by ring] at hp
    simp only [reflX_apply, pt2_apply_zero, pt2_apply_one, neg_add_rev]
    rw [add_comm (-(2 * Real.pi * L)) (-x₁), ← sub_eq_add_neg]; exact hp.symm
  · let U' : Set E2 := reflX ⁻¹' U
    have hmap_refl : ContDiffOn ℝ 2 (fun p : ℝ × E2 ↦ (p.1, R p.2)) (Set.Ioi (0 : ℝ) ×ˢ U') :=
      contDiffOn_fst.prodMk (hR_cd.contDiffOn.comp contDiffOn_snd
        (fun p (_ : p ∈ Set.Ioi (0 : ℝ) ×ˢ U') ↦ Set.mem_univ _))
    refine ⟨U', hU.preimage reflX.continuous, fun x hx ↦
      hstrip (by rw [mem_closedChannelStrip_iff] at hx ⊢; simpa [reflX_apply] using hx),
      hR_cd.comp_contDiffOn (hu_cd.comp hmap_refl fun _ hp ↦ ⟨hp.1, hp.2⟩),
      (hq_cd.of_le le_rfl).comp (hmap_refl.of_le one_le_two) fun _ hp ↦ ⟨hp.1, hp.2⟩⟩
  · have hH2' : ∀ t : Set.Ici (0 : ℝ), IsInChannelH2 (fun x ↦ reflX (u (t.val, reflX x))) := fun t ↦
      isInChannelH2_iff.2 fun i ↦ by
        have hcomp := isInLocalWkp_comp_reflX (isInChannelH2_iff.1 (hH2 t) i)
        fin_cases i
        · dsimp
          rw [show (fun x ↦ reflX (u (t.val, reflX x)) (0 : Fin 2)) =
            (-1 : ℝ) • fun x ↦ u (t.val, reflX x) 0 from funext fun x ↦ by simp [reflX_apply]]
          exact hcomp.smul (-1)
        · dsimp; simpa [reflX_apply] using hcomp
    refine ⟨hH2', ?_⟩
    set P := 2 * Real.pi * L
    have hmaps_refl : Set.MapsTo (reflX : E2 → E2) (periodicCell L : Set E2)
        (channelSlice (-P) 0 : Set E2) := fun x hx ↦ by
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hx ⊢
      exact ⟨by simp [reflX_apply]; linarith, by simp [reflX_apply]; linarith,
        by simp [reflX_apply, hx.2.2.1], by simp [reflX_apply, hx.2.2.2]⟩
    have hcov := Wkp.IsChangeOfVariables.continuousLinearEquiv (k := 2)
      reflX.toContinuousLinearEquiv hmaps_refl
    have hmaps_tr : Set.MapsTo (fun y : E2 ↦ y + horizShift P)
        (channelSlice (-P) 0 : Set E2) (periodicCell L : Set E2) := fun y hy ↦ by
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hy ⊢
      exact ⟨by simp [horizShift_apply_zero]; linarith, by simp [horizShift_apply_zero]; linarith,
        by simp [horizShift_apply_one, hy.2.2.1], by simp [horizShift_apply_one, hy.2.2.2]⟩
    have hcov_tr := Wkp.IsChangeOfVariables.add_const (k := 2) (horizShift P) hmaps_tr
    let Ψ : Wkp volume (periodicCell L) 2 2 →L[ℝ] Wkp volume (periodicCell L) 2 2 :=
      (Wkp.compL hcov).comp (Wkp.compL hcov_tr)
    have hΨ_eq : ∀ t : Set.Ici (0 : ℝ), ∀ i : Fin 2, cellH2Vec L (hH2' t) i =
        (if i = 0 then (-1 : ℝ) else 1) • Ψ (cellH2Vec L (hH2 t) i) := fun t i ↦ by
      rw [cellH2Vec_apply]; refine sliceWkp_eq_of_value_ae_eq _ ?_
      have hcomp_ae := Wkp.value_compL_ae hcov
        (Wkp.compL hcov_tr (cellH2Vec L (hH2 t) i))
      have htr_ae := hcov.ae_comp
        (Wkp.value_compL_ae hcov_tr (cellH2Vec L (hH2 t) i))
      have hval_ae := hcov.ae_comp (hcov_tr.ae_comp
        (value_sliceWkp_ae (isInChannelH2_iff.1 (hH2 t) i) 0 P))
      have hper_eq : ∀ y : E2, u (t.val, reflX y + horizShift P) i = u (t.val, reflX y) i :=
        fun y ↦ by
        have hpu := isHorizPeriodic_iff.1 (isNavierSlipVelocity_iff.1 (hbc t.val t.property)).1
          (-(y 0)) (y 1)
        have hpt : reflX y + horizShift P = pt2 (-(y 0) + P) (y 1) := by
          ext k; fin_cases k <;> simp [reflX_apply, horizShift_apply_zero, horizShift_apply_one]
        rw [hpt, show reflX y = pt2 (-(y 0)) (y 1) from reflX_apply y]
        exact congrArg (fun v : E2 ↦ v i) hpu
      fin_cases i
      · dsimp
        rw [neg_one_smul, ← Wkp.valueL_apply 2, map_neg, Wkp.valueL_apply]
        filter_upwards [Lp.coeFn_neg (Wkp.value 2 (Ψ (cellH2Vec L (hH2 t) 0))), hcomp_ae,
          htr_ae, hval_ae] with x h1 h2 h3 h4
        dsimp only [Fin.zero_eta, Fin.isValue] at h2 h3 h4 hper_eq
        rw [h1, Pi.neg_apply]; dsimp only [Ψ, ContinuousLinearMap.comp_apply]
        rw [h2, h3, cellH2Vec_apply, h4]; simpa [reflX_apply] using congrArg Neg.neg (hper_eq x)
      · dsimp
        rw [one_smul]
        filter_upwards [hcomp_ae, htr_ae, hval_ae] with x h2 h3 h4
        dsimp only [Fin.mk_one, Fin.isValue] at h2 h3 h4 hper_eq
        dsimp only [Ψ, ContinuousLinearMap.comp_apply]
        rw [h2, h3, cellH2Vec_apply, h4]; simpa [reflX_apply] using hper_eq x
    refine continuous_pi fun i ↦ ?_
    rw [show (fun t : Set.Ici (0 : ℝ) ↦ cellH2Vec L (hH2' t) i) =
      fun t ↦ (if i = 0 then (-1 : ℝ) else 1) • Ψ (cellH2Vec L (hH2 t) i) from
      funext fun t ↦ hΨ_eq t i]
    have hc_i : Continuous (fun t : Set.Ici (0 : ℝ) ↦ Ψ (cellH2Vec L (hH2 t) i)) :=
      Ψ.continuous.comp ((continuous_apply i).comp hcont)
    exact (continuous_const : Continuous fun _ : Set.Ici (0 : ℝ) ↦
      (if i = 0 then (-1 : ℝ) else 1)).smul hc_i

/-- **Odd-Even Symmetry Preservation.** Under `0 < L` and `0 < μ`, if the initial velocity `u₀`
satisfies `IsOddEvenSymmetric u₀`, then any global solution
`IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q` satisfies `IsOddEvenSymmetric (fun x ↦ u (t, x))`
for all `t ≥ 0`. -/
theorem isOddEvenSymmetric_of_isGlobalPeriodicNavierSlipSolution {L μ : ℝ} (hL : 0 < L)
    (hμ : 0 < μ) {Ξ : ℝ × ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsym0 : IsOddEvenSymmetric u₀) (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q) :
    ∀ t ∈ Set.Ici (0 : ℝ), IsOddEvenSymmetric (fun x ↦ u (t, x)) := by
  intro t ht
  refine isOddEvenSymmetric_iff.2 fun x₁ x₂ hx₂ ↦ ?_
  have heq := unique_isGlobalPeriodicNavierSlipSolution hL hμ
    (isGlobalPeriodicNavierSlipSolution_reflX hsym0 hsol) hsol t ht (pt2 x₁ x₂)
    (mem_closedChannelStrip_iff.2 (by simpa [pt2_apply_one] using hx₂))
  have h0 := congrFun (congrArg WithLp.ofLp heq) 0
  have h1 := congrFun (congrArg WithLp.ofLp heq) 1
  simp only [reflX_apply, pt2_apply_zero, pt2_apply_one] at h0 h1
  exact ⟨by linarith, h1⟩

/-- **Zero Horizontal Mean Preservation.** Under `0 < L`, `0 < μ`, and `IsOddEvenSymmetric u₀`,
any global periodic Navier-slip solution satisfies `HasZeroHorizMean L (fun x ↦ u (t, x))` for
all `t ≥ 0`. -/
theorem hasZeroHorizMean_of_isGlobalPeriodicNavierSlipSolution {L μ : ℝ} (hL : 0 < L)
    (hμ : 0 < μ) {Ξ : ℝ × ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsym0 : IsOddEvenSymmetric u₀) (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q) :
    ∀ t ∈ Set.Ici (0 : ℝ), HasZeroHorizMean L (fun x ↦ u (t, x)) :=
  fun t ht ↦ hasZeroHorizMean_of_isOddEvenSymmetric_of_isHorizPeriodic
    (isNavierSlipVelocity_iff.1 ((isGlobalPeriodicNavierSlipSolution_iff.1 hsol).2.2.1 t ht)).1
    (isOddEvenSymmetric_of_isGlobalPeriodicNavierSlipSolution hL hμ hsym0 hsol t ht)

end NavierSlip
