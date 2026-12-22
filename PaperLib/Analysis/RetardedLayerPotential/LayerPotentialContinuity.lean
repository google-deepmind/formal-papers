module

public import PaperLib.Analysis.RetardedLayerPotential.Defs

import PaperLib.Analysis.RetardedLayerPotential.Basic
import PaperLib.Analysis.RetardedLayerPotential.OutgoingWaves
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic

/-!
# Global Continuity and Uniqueness-to-Representation Reduction for Helmholtz Potentials

Standard Lean axioms surface integrability, global continuity across the boundary, and
uniqueness-to-representation reduction for three-dimensional outgoing Helmholtz single-layer
potentials on nonempty bounded Lipschitz domains in `ℝ³`.

## Main declarations

* `RetardedLayerPotential.integrableOn_frontier_of_continuousOn`: every function continuous on the
  boundary of a nonempty bounded Lipschitz domain `D ⊂ ℝ³` is `μHE[2]`-integrable on
  `frontier D`.
* `RetardedLayerPotential.continuous_helmholtzSingleLayerPotential`: for any continuous boundary
  density `φ` on `frontier D`, the outgoing Helmholtz single-layer potential
  `TauCeti.helmholtzSingleLayerPotential D c ξ φ` is globally continuous on `ℝ³`, including
  across `frontier D`.
* `RetardedLayerPotential.eq_helmholtzSingleLayerPotential_of_uniqueness`: any exterior classical
  outgoing Helmholtz solution agreeing with `TauCeti.helmholtzSingleLayerPotential D c ξ φ` on
  `frontier D` coincides with it throughout `(interior D)ᶜ`, given exterior Dirichlet uniqueness.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace RetardedLayerPotential

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Every function continuous on the frontier of a nonempty bounded Lipschitz domain `D ⊂ ℝ³` into
a normed additive group `E` is `μHE[2]`-integrable on `frontier D`. -/
theorem integrableOn_frontier_of_continuousOn
    {E : Type*} [NormedAddCommGroup E]
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    {φ : EuclideanSpace ℝ (Fin 3) → E} (hφ : ContinuousOn φ (frontier D)) :
    IntegrableOn φ (frontier D) μHE[2] := by
  have hK : IsCompact (frontier D) :=
    (TauCeti.isCompact_and_nonempty_frontier_of_nonempty_isBounded hD_ne hD_lip.isOpen hD_bdd).1
  have hfin : (μHE[2] : Measure E3) (frontier D) < ⊤ :=
    (TauCeti.euclideanHausdorffMeasure_frontier_pos_and_lt_top hD_ne hD_bdd hD_lip).2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ
  refine (integrableOn_const (C := C) hfin.ne).mono'
    (hφ.aestronglyMeasurable isClosed_frontier.measurableSet) ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  exact hC y hy

private lemma measurable_outgoingHelmholtzKernel (c : ℝ) (x : E3) (ξ : ℝ) :
    Measurable fun y : E3 ↦ TauCeti.outgoingHelmholtzKernel c x y ξ := by
  have heq : (fun y : E3 ↦ TauCeti.outgoingHelmholtzKernel c x y ξ) = fun y : E3 ↦
      Complex.exp (-Complex.I * ((ξ / c : ℝ) : ℂ) * (‖x - y‖ : ℂ)) /
        ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ) := by
    ext y
    exact TauCeti.outgoingHelmholtzKernel_def c x y ξ
  rw [heq]
  have hnorm : Continuous fun y : E3 ↦ ‖x - y‖ :=
    continuous_norm.comp (continuous_const.sub continuous_id)
  have hnum : Continuous fun y : E3 ↦
      Complex.exp (-Complex.I * ((ξ / c : ℝ) : ℂ) * (‖x - y‖ : ℂ)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hnorm))
  have hden : Continuous fun y : E3 ↦ ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul hnorm)
  exact hnum.measurable.div hden.measurable

private lemma integrableOn_outgoingHelmholtzKernel_mul
    {D : Set E3} (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain E2) (c ξ : ℝ)
    {φ : E3 → ℂ} (hφ : ContinuousOn φ (frontier D))
    {M : ℝ} (hM : ∀ y ∈ frontier D, ‖φ y‖ ≤ M) (x : E3) :
    IntegrableOn (fun y ↦ TauCeti.outgoingHelmholtzKernel c x y ξ * φ y)
      (frontier D) μHE[2] := by
  have hmeas : AEStronglyMeasurable
      (fun y ↦ TauCeti.outgoingHelmholtzKernel c x y ξ * φ y)
      ((μHE[2] : Measure E3).restrict (frontier D)) :=
    (measurable_outgoingHelmholtzKernel c x ξ).aestronglyMeasurable.mul
      (hφ.aestronglyMeasurable isClosed_frontier.measurableSet)
  have hint_ker := TauCeti.integrableOn_newtonianKernel_frontier hD_ne hD_bdd hD_lip x
  refine (hint_ker.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
  rw [norm_mul, TauCeti.norm_outgoingHelmholtzKernel, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM y hy) (by positivity)

private lemma continuousAt_setIntegral_outgoingHelmholtzKernel_of_sep
    {D S : Set E3} (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain E2) (hS_meas : MeasurableSet S) (hS_sub : S ⊆ frontier D)
    (c ξ : ℝ) {φ : E3 → ℂ} (hφ : ContinuousOn φ (frontier D))
    {M : ℝ} (hM : ∀ y ∈ frontier D, ‖φ y‖ ≤ M)
    {x₀ : E3} {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ y ∈ S, δ ≤ ‖x₀ - y‖) :
    ContinuousAt
      (fun x ↦ ∫ y in S, TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) x₀ := by
  have hfin : (μHE[2] : Measure E3) (frontier D) < ⊤ :=
    (TauCeti.euclideanHausdorffMeasure_frontier_pos_and_lt_top hD_ne hD_bdd hD_lip).2
  have hS_fin : (μHE[2] : Measure E3) S ≠ ⊤ :=
    ((measure_mono hS_sub).trans_lt hfin).ne
  have hφ_S : AEStronglyMeasurable φ ((μHE[2] : Measure E3).restrict S) :=
    (hφ.aestronglyMeasurable isClosed_frontier.measurableSet).mono_measure
      (Measure.restrict_mono hS_sub le_rfl)
  refine continuousAt_of_dominated
    (bound := fun _ ↦ (4 * Real.pi * (δ / 2))⁻¹ * M) ?_ ?_
    (integrableOn_const hS_fin) ?_
  · refine Eventually.of_forall fun x ↦ ?_
    exact (measurable_outgoingHelmholtzKernel c x ξ).aestronglyMeasurable.mul hφ_S
  · filter_upwards [ball_mem_nhds x₀ (half_pos hδ)] with x hx
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    have hxy_ge : δ / 2 ≤ ‖x - y‖ := by
      have h1 : δ ≤ ‖x₀ - y‖ := hsep y hy
      have h2 : ‖x₀ - x‖ < δ / 2 := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hx
      have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
      linarith
    rw [norm_mul, TauCeti.norm_outgoingHelmholtzKernel]
    exact mul_le_mul
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hxy_ge (by positivity)))
      (hM y (hS_sub hy)) (norm_nonneg _) (by positivity)
  · filter_upwards [ae_restrict_mem hS_meas] with y hy
    have hxy : x₀ ≠ y := by
      intro hEq
      have h1 : δ ≤ ‖x₀ - y‖ := hsep y hy
      rw [hEq, sub_self, norm_zero] at h1
      linarith
    have hcont_ker : ContinuousAt (fun x ↦ TauCeti.outgoingHelmholtzKernel c x y ξ) x₀ :=
      (TauCeti.contDiffOn_outgoingHelmholtzKernel c y ξ).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hxy)
    exact hcont_ker.mul continuousAt_const

private lemma norm_snd_sub_le_norm {e : E3 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E2)} (x y : E3) :
    ‖(e x).snd - (e y).snd‖ ≤ ‖x - y‖ := by
  have he : ‖e x - e y‖ = ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, e.isometry.dist_eq]
  have hsq : ‖(e x).snd - (e y).snd‖ ^ 2 ≤ ‖e x - e y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change |(e x - e y).fst| ^ 2 + ‖(e x - e y).snd‖ ^ 2 ≥ ‖(e x).snd - (e y).snd‖ ^ 2
    have hsnd : (e x - e y).snd = (e x).snd - (e y).snd := rfl
    rw [hsnd]
    nlinarith [sq_nonneg (e x - e y).fst]
  rw [← he]
  nlinarith [norm_nonneg ((e x).snd - (e y).snd), norm_nonneg (e x - e y)]

private lemma lintegral_inv_norm_sub_closedBall_fin_two (z₀ : E2) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ z in closedBall z₀ r, ENNReal.ofReal ‖z₀ - z‖⁻¹ ∂volume ≤
      ENNReal.ofReal (2 * Real.pi * r) := by
  have hshift :
      (∫⁻ z in closedBall z₀ r, ENNReal.ofReal ‖z₀ - z‖⁻¹ ∂volume) =
        ∫⁻ w in closedBall (0 : E2) r, ENNReal.ofReal ‖w‖⁻¹ ∂volume := by
    rw [← lintegral_indicator isClosed_closedBall.measurableSet,
      ← lintegral_indicator isClosed_closedBall.measurableSet]
    have hind : (fun z : E2 ↦
          (closedBall z₀ r).indicator (fun u ↦ ENNReal.ofReal ‖z₀ - u‖⁻¹) z) =
        fun z : E2 ↦
          (closedBall (0 : E2) r).indicator (fun w ↦ ENNReal.ofReal ‖w‖⁻¹) (z₀ - z) := by
      ext z
      have hmem : z ∈ closedBall z₀ r ↔ z₀ - z ∈ closedBall (0 : E2) r := by
        simp only [mem_closedBall, dist_eq_norm, sub_zero, norm_sub_rev]
      by_cases hz : z ∈ closedBall z₀ r
      · rw [indicator_of_mem hz, indicator_of_mem (hmem.mp hz)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.mpr hz)]
    rw [hind]
    exact lintegral_sub_left_eq_self
      (fun w : E2 ↦ (closedBall (0 : E2) r).indicator (fun u ↦ ENNReal.ofReal ‖u‖⁻¹) w) z₀
  rw [hshift, ← ofReal_integral_eq_lintegral_ofReal
    (TauCeti.integrableOn_inv_norm_closedBall_fin_two r)
    (Eventually.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal (TauCeti.integral_inv_norm_closedBall_fin_two_le hr)

private lemma setIntegral_norm_ball_helmholtz_le
    {D : Set E3} (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain E2) (c ξ : ℝ)
    {φ : E3 → ℂ} (hφ : ContinuousOn φ (frontier D))
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ y ∈ frontier D, ‖φ y‖ ≤ M)
    {L : ℝ≥0} {e : E3 ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E2)} {ψ : E2 → ℝ} {a b : ℝ}
    (hchart : D.IsLipschitzChartWith L e ψ a b)
    {x₀ : E3} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_sub : ball x₀ ρ ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    {x : E3} (hx : x ∈ ball x₀ ρ) :
    ∫ y in frontier D ∩ ball x₀ ρ,
      ‖TauCeti.outgoingHelmholtzKernel c x y ξ * φ y‖ ∂μHE[2] ≤
        ((L + 1 : ℝ) ^ 2) * M * ρ := by
  let U : Set E3 := e ⁻¹' TauCeti.normalCylinder a b
  have hint_all :=
    integrableOn_outgoingHelmholtzKernel_mul hD_ne hD_bdd hD_lip c ξ hφ hM x
  have hint_ball : IntegrableOn
      (fun y ↦ ‖TauCeti.outgoingHelmholtzKernel c x y ξ * φ y‖)
      (frontier D ∩ ball x₀ ρ) μHE[2] :=
    (hint_all.mono_set inter_subset_left).norm
  have hmap_le : (((μHE[2] : Measure E3).restrict (frontier D ∩ U)).map fun y ↦ (e y).snd) ≤
      ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 • (volume : Measure E2) := by
    have h1 := hchart.map_snd_euclideanHausdorffMeasure_frontier_inter_le
    rwa [finrank_euclideanSpace_fin] at h1
  have hae_ne : ∀ᵐ y ∂((μHE[2] : Measure E3).restrict (frontier D ∩ U)),
      (e y).snd ≠ (e x).snd := by
    rw [ae_iff]
    simp only [not_ne_iff]
    let N : Set E3 := {y | (e y).snd = (e x).snd}
    change ((μHE[2] : Measure E3).restrict (frontier D ∩ U)) N = 0
    have hN_eq : N = (fun y ↦ (e y).snd) ⁻¹' {(e x).snd} := rfl
    rw [hN_eq, ← Measure.map_apply e.measurable_snd_apply (measurableSet_singleton _)]
    have hzero : (((μHE[2] : Measure E3).restrict (frontier D ∩ U)).map
        fun y ↦ (e y).snd) {(e x).snd} ≤ 0 := by
      calc (((μHE[2] : Measure E3).restrict (frontier D ∩ U)).map
            fun y ↦ (e y).snd) {(e x).snd}
          ≤ (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 • (volume : Measure E2)) {(e x).snd} := hmap_le _
        _ = 0 := by simp [measure_singleton]
    exact le_antisymm hzero bot_le
  have hae_ball : ∀ᵐ y ∂((μHE[2] : Measure E3).restrict (frontier D ∩ ball x₀ ρ)),
      y ∈ frontier D ∩ ball x₀ ρ ∧ (e y).snd ≠ (e x).snd := by
    have hsub_inter : frontier D ∩ ball x₀ ρ ⊆ frontier D ∩ U :=
      inter_subset_inter_right _ hρ_sub
    have h1 : ∀ᵐ y ∂((μHE[2] : Measure E3).restrict (frontier D ∩ ball x₀ ρ)),
        (e y).snd ≠ (e x).snd :=
      ae_mono (Measure.restrict_mono hsub_inter le_rfl) hae_ne
    exact (ae_restrict_mem (isClosed_frontier.measurableSet.inter isOpen_ball.measurableSet)).and h1
  let g : E2 → ℝ≥0∞ := (closedBall (e x).snd (2 * ρ)).indicator
    fun z ↦ ENNReal.ofReal (M * (4 * Real.pi)⁻¹ * ‖(e x).snd - z‖⁻¹)
  have hg_meas : Measurable g := by
    refine Measurable.indicator ?_ isClosed_closedBall.measurableSet
    exact (((continuous_const.sub continuous_id).norm.measurable.inv).const_mul _).ennreal_ofReal
  have hpt : ∀ᵐ y ∂((μHE[2] : Measure E3).restrict (frontier D ∩ ball x₀ ρ)),
      ENNReal.ofReal ‖TauCeti.outgoingHelmholtzKernel c x y ξ * φ y‖ ≤ g (e y).snd := by
    filter_upwards [hae_ball] with y ⟨⟨hyF, hy_ball⟩, hne⟩
    have hdist_xy : ‖x - y‖ < 2 * ρ := by
      have h1 : dist x x₀ < ρ := mem_ball.mp hx
      have h2 : dist y x₀ < ρ := mem_ball.mp hy_ball
      calc ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
        _ ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
        _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ < ρ + ρ := add_lt_add h1 h2
        _ = 2 * ρ := by ring
    have hsnd_le : ‖(e x).snd - (e y).snd‖ ≤ ‖x - y‖ := norm_snd_sub_le_norm x y
    have hsnd_mem : (e y).snd ∈ closedBall (e x).snd (2 * ρ) := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hsnd_le.trans hdist_xy.le
    rw [show g (e y).snd = ENNReal.ofReal (M * (4 * Real.pi)⁻¹ * ‖(e x).snd - (e y).snd‖⁻¹) from
      indicator_of_mem hsnd_mem _]
    have hsnd_pos : 0 < ‖(e x).snd - (e y).snd‖ :=
      norm_sub_pos_iff.mpr (Ne.symm hne)
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, TauCeti.norm_outgoingHelmholtzKernel]
    calc (4 * Real.pi * ‖x - y‖)⁻¹ * ‖φ y‖
        ≤ (4 * Real.pi * ‖(e x).snd - (e y).snd‖)⁻¹ * M := by
          refine mul_le_mul ?_ (hM y hyF) (norm_nonneg _) (by positivity)
          exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsnd_le (by positivity))
      _ = M * (4 * Real.pi)⁻¹ * ‖(e x).snd - (e y).snd‖⁻¹ := by
          rw [mul_inv]; ring
  have hofReal :
      ENNReal.ofReal (∫ y in frontier D ∩ ball x₀ ρ,
          ‖TauCeti.outgoingHelmholtzKernel c x y ξ * φ y‖ ∂μHE[2]) ≤
        ENNReal.ofReal (((L + 1 : ℝ) ^ 2) * M * ρ) := by
    calc ENNReal.ofReal (∫ y in frontier D ∩ ball x₀ ρ,
            ‖TauCeti.outgoingHelmholtzKernel c x y ξ * φ y‖ ∂μHE[2])
        = ∫⁻ y in frontier D ∩ ball x₀ ρ,
            ENNReal.ofReal ‖TauCeti.outgoingHelmholtzKernel c x y ξ * φ y‖ ∂μHE[2] :=
          ofReal_integral_eq_lintegral_ofReal hint_ball (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ ∫⁻ y in frontier D ∩ ball x₀ ρ, g (e y).snd ∂μHE[2] := lintegral_mono_ae hpt
      _ ≤ ∫⁻ y in frontier D ∩ U, g (e y).snd ∂μHE[2] :=
          lintegral_mono' (Measure.restrict_mono (inter_subset_inter_right _ hρ_sub) le_rfl) le_rfl
      _ = ∫⁻ z, g z ∂(((μHE[2] : Measure E3).restrict (frontier D ∩ U)).map fun y ↦ (e y).snd) :=
          (lintegral_map hg_meas e.measurable_snd_apply).symm
      _ ≤ ∫⁻ z, g z ∂(((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 • (volume : Measure E2)) :=
          lintegral_mono' hmap_le le_rfl
      _ = ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 *
            ∫⁻ z in closedBall (e x).snd (2 * ρ),
              ENNReal.ofReal (M * (4 * Real.pi)⁻¹ * ‖(e x).snd - z‖⁻¹) ∂volume := by
          rw [lintegral_smul_measure, smul_eq_mul,
            lintegral_indicator isClosed_closedBall.measurableSet]
      _ = ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (M * (4 * Real.pi)⁻¹) *
            ∫⁻ z in closedBall (e x).snd (2 * ρ), ENNReal.ofReal ‖(e x).snd - z‖⁻¹ ∂volume) := by
          congr 1
          have hfac : ∀ z : E2,
              ENNReal.ofReal (M * (4 * Real.pi)⁻¹ * ‖(e x).snd - z‖⁻¹) =
                ENNReal.ofReal (M * (4 * Real.pi)⁻¹) * ENNReal.ofReal ‖(e x).snd - z‖⁻¹ :=
            fun z ↦ ENNReal.ofReal_mul (by positivity)
          simp_rw [hfac]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (M * (4 * Real.pi)⁻¹) *
            ENNReal.ofReal (2 * Real.pi * (2 * ρ))) := by
          gcongr
          exact lintegral_inv_norm_sub_closedBall_fin_two (e x).snd (by positivity)
      _ = ENNReal.ofReal (((L + 1 : ℝ) ^ 2) * M * ρ) := by
          have hL_coe : ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((L + 1 : ℝ) ^ 2) := by
            rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_add, NNReal.coe_one,
              ← ENNReal.ofReal_pow (by positivity)]
          rw [hL_coe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [Real.pi_ne_zero]
          ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal

/-- For any continuous boundary density `φ` on the frontier of a nonempty bounded Lipschitz domain
`D ⊂ ℝ³`, the outgoing Helmholtz single-layer potential
`TauCeti.helmholtzSingleLayerPotential D c ξ φ` is globally continuous on `ℝ³` (including across
`frontier D`). -/
theorem continuous_helmholtzSingleLayerPotential
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (c ξ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hφ : ContinuousOn φ (frontier D)) :
    Continuous (TauCeti.helmholtzSingleLayerPotential D c ξ φ) := by
  have hEq : TauCeti.helmholtzSingleLayerPotential D c ξ φ =
      fun x ↦ ∫ y in frontier D, TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2] := by
    ext x
    exact TauCeti.helmholtzSingleLayerPotential_def D c ξ φ x
  rw [hEq, continuous_iff_continuousAt]
  intro x₀
  obtain ⟨hK, hne⟩ :=
    TauCeti.isCompact_and_nonempty_frontier_of_nonempty_isBounded hD_ne hD_lip.isOpen hD_bdd
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hφ
  let M : ℝ := max 1 C₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  have hM : ∀ y ∈ frontier D, ‖φ y‖ ≤ M := fun y hy ↦ (hC₀ y hy).trans (le_max_right 1 C₀)
  by_cases hx₀ : x₀ ∈ frontier D
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨L, hAt⟩ :=
      Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mp hD_lip x₀ hx₀
    obtain ⟨e, ψ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff D L x₀).mp hAt
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ :=
      Metric.mem_nhds_iff.mp (hchart.toIsLipschitzChart.preimage_normalCylinder_mem_nhds hex)
    have hdenom_pos : 0 < 4 * (((L + 1 : ℝ) ^ 2) * M) := by positivity
    let ρ : ℝ := min ρ₀ (ε / (4 * (((L + 1 : ℝ) ^ 2) * M)))
    have hρ_pos : 0 < ρ := lt_min hρ₀_pos (div_pos hε hdenom_pos)
    have hρ_sub : ball x₀ ρ ⊆ e ⁻¹' TauCeti.normalCylinder a b :=
      (ball_subset_ball (min_le_left _ _)).trans hρ₀_sub
    have hρ_bound : ((L + 1 : ℝ) ^ 2) * M * ρ < ε / 3 := by
      have h1 : ρ ≤ ε / (4 * (((L + 1 : ℝ) ^ 2) * M)) := min_le_right _ _
      have h2 : ((L + 1 : ℝ) ^ 2) * M * ρ ≤ ε / 4 := by
        calc ((L + 1 : ℝ) ^ 2) * M * ρ
            ≤ ((L + 1 : ℝ) ^ 2) * M * (ε / (4 * (((L + 1 : ℝ) ^ 2) * M))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ε / 4 := by
              have hne0 : ((L + 1 : ℝ) ^ 2) * M ≠ 0 := by positivity
              field_simp [hne0]
      linarith
    have hsep : ∀ y ∈ frontier D \ ball x₀ ρ, ρ ≤ ‖x₀ - y‖ := fun y hy ↦ by
      simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hy.2
    have hcont_out : ContinuousAt
        (fun x ↦ ∫ y in frontier D \ ball x₀ ρ,
          TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) x₀ :=
      continuousAt_setIntegral_outgoingHelmholtzKernel_of_sep hD_ne hD_bdd hD_lip
        (isClosed_frontier.measurableSet.diff isOpen_ball.measurableSet) sdiff_subset
        c ξ hφ hM hρ_pos hsep
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_out (ε / 3) (by positivity)
    refine ⟨min ρ δ₁, lt_min hρ_pos hδ₁_pos, fun {x} hx ↦ ?_⟩
    have hx_ball : x ∈ ball x₀ ρ := mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hx) (min_le_left _ _))
    have hx_δ₁ : dist x x₀ < δ₁ := lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _)
    have hx₀_ball : x₀ ∈ ball x₀ ρ := mem_ball_self hρ_pos
    have hsplit_x :
        (∫ y in frontier D, TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) =
          (∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) +
            (∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) :=
      (integral_inter_add_sdiff isOpen_ball.measurableSet
        (integrableOn_outgoingHelmholtzKernel_mul hD_ne hD_bdd hD_lip c ξ hφ hM x)).symm
    have hsplit_x₀ :
        (∫ y in frontier D, TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2]) =
          (∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2]) +
            (∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2]) :=
      (integral_inter_add_sdiff isOpen_ball.measurableSet
        (integrableOn_outgoingHelmholtzKernel_mul hD_ne hD_bdd hD_lip c ξ hφ hM x₀)).symm
    have h_in_x :
        ‖∫ y in frontier D ∩ ball x₀ ρ,
            TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]‖ < ε / 3 := by
      calc ‖∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]‖
          ≤ ∫ y in frontier D ∩ ball x₀ ρ,
              ‖TauCeti.outgoingHelmholtzKernel c x y ξ * φ y‖ ∂μHE[2] :=
            norm_integral_le_integral_norm _
        _ ≤ ((L + 1 : ℝ) ^ 2) * M * ρ :=
            setIntegral_norm_ball_helmholtz_le hD_ne hD_bdd hD_lip c ξ hφ hM_pos hM
              hchart hρ_pos hρ_sub hx_ball
        _ < ε / 3 := hρ_bound
    have h_in_x₀ :
        ‖∫ y in frontier D ∩ ball x₀ ρ,
            TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2]‖ < ε / 3 := by
      calc ‖∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2]‖
          ≤ ∫ y in frontier D ∩ ball x₀ ρ,
              ‖TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y‖ ∂μHE[2] :=
            norm_integral_le_integral_norm _
        _ ≤ ((L + 1 : ℝ) ^ 2) * M * ρ :=
            setIntegral_norm_ball_helmholtz_le hD_ne hD_bdd hD_lip c ξ hφ hM_pos hM
              hchart hρ_pos hρ_sub hx₀_ball
        _ < ε / 3 := hρ_bound
    have h_out :
        ‖(∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) -
            (∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2])‖ < ε / 3 := by
      simpa [dist_eq_norm] using hδ₁ hx_δ₁
    rw [dist_eq_norm, hsplit_x, hsplit_x₀]
    have hrew :
        (∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) +
            (∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) -
          ((∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2]) +
            (∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2])) =
          ((∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) -
            (∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2])) +
          ((∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) -
            (∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2])) := by
      abel
    rw [hrew]
    calc ‖_‖
        ≤ ‖(∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) -
            (∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2])‖ +
          ‖(∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) -
            (∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2])‖ := norm_add_le _ _
      _ ≤ (‖∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]‖ +
            ‖∫ y in frontier D ∩ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2]‖) +
          ‖(∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]) -
            (∫ y in frontier D \ ball x₀ ρ,
              TauCeti.outgoingHelmholtzKernel c x₀ y ξ * φ y ∂μHE[2])‖ := by
          gcongr; exact norm_sub_le _ _
      _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
      _ = ε := by ring
  · have hd_pos : 0 < infDist x₀ (frontier D) := TauCeti.infDist_frontier_pos_of_notMem hne hx₀
    have hsep : ∀ y ∈ frontier D, infDist x₀ (frontier D) ≤ ‖x₀ - y‖ := fun y hy ↦ by
      simpa only [dist_eq_norm] using infDist_le_dist_of_mem hy
    exact continuousAt_setIntegral_outgoingHelmholtzKernel_of_sep hD_ne hD_bdd hD_lip
      isClosed_frontier.measurableSet Subset.rfl c ξ hφ hM hd_pos hsep

/-- Reduction of exterior outgoing Helmholtz single-layer representation to exterior Dirichlet
uniqueness: any exterior classical outgoing Helmholtz solution `v` whose boundary trace on
`frontier D` equals `TauCeti.helmholtzSingleLayerPotential D c ξ φ` agrees with it throughout
`(interior D)ᶜ`. -/
theorem eq_helmholtzSingleLayerPotential_of_uniqueness
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    {c ξ : ℝ} (hc : 0 < c)
    (huniq : ∀ w : EuclideanSpace ℝ (Fin 3) → ℂ,
      ContinuousOn w (interior D)ᶜ →
      ContDiffOn ℝ 2 w (closure D)ᶜ →
      (∀ x ∈ (closure D)ᶜ, Δ w x + (((ξ / c : ℝ) : ℂ) ^ 2) * w x = 0) →
      (∀ x ∈ frontier D, w x = 0) →
      TauCeti.SatisfiesOutgoingSommerfeld c ξ w →
      ∀ x ∈ (interior D)ᶜ, w x = 0)
    {v φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hv_cont : ContinuousOn v (interior D)ᶜ)
    (hv_diff : ContDiffOn ℝ 2 v (closure D)ᶜ)
    (hv_pde : ∀ x ∈ (closure D)ᶜ, Δ v x + (((ξ / c : ℝ) : ℂ) ^ 2) * v x = 0)
    (hv_rad : TauCeti.SatisfiesOutgoingSommerfeld c ξ v)
    (hφ_cont : ContinuousOn φ (frontier D))
    (hφ_bdry : ∀ x ∈ frontier D, TauCeti.helmholtzSingleLayerPotential D c ξ φ x = v x)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (interior D)ᶜ) :
    v x = TauCeti.helmholtzSingleLayerPotential D c ξ φ x := by
  let S : E3 → ℂ := TauCeti.helmholtzSingleLayerPotential D c ξ φ
  have hS_eq : S = TauCeti.helmholtzSingleLayerOn (frontier D) c ξ φ := by
    ext z
    dsimp only [S]
    rw [TauCeti.helmholtzSingleLayerPotential_def, TauCeti.helmholtzSingleLayerOn_def]
  have hF_bdd : Bornology.IsBounded (frontier D) :=
    hD_bdd.closure.subset frontier_subset_closure
  have hφ_int : IntegrableOn φ (frontier D) μHE[2] :=
    integrableOn_frontier_of_continuousOn hD_ne hD_bdd hD_lip hφ_cont
  have hsub : (closure D)ᶜ ⊆ (closure (frontier D))ᶜ :=
    compl_subset_compl.mpr (closure_minimal frontier_subset_closure isClosed_closure)
  have hS_cont : Continuous S :=
    continuous_helmholtzSingleLayerPotential hD_ne hD_bdd hD_lip c ξ hφ_cont
  have hS_diff : ContDiffOn ℝ 2 S (closure D)ᶜ := by
    rw [hS_eq]
    exact ((TauCeti.contDiffOn_helmholtzSingleLayerOn hF_bdd c ξ hφ_int).mono hsub).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hS_pde : ∀ z ∈ (closure D)ᶜ, Δ S z + (((ξ / c : ℝ) : ℂ) ^ 2) * S z = 0 := fun z hz ↦ by
    rw [hS_eq]
    exact TauCeti.laplacian_helmholtzSingleLayerOn hF_bdd hc ξ hφ_int (hsub hz)
  have hS_rad : TauCeti.SatisfiesOutgoingSommerfeld c ξ S := by
    rw [hS_eq]
    exact TauCeti.satisfiesOutgoingSommerfeld_helmholtzSingleLayerOn hF_bdd hc ξ hφ_int
  let w : E3 → ℂ := fun z ↦ v z - S z
  have hw_cont : ContinuousOn w (interior D)ᶜ := hv_cont.sub hS_cont.continuousOn
  have hw_diff : ContDiffOn ℝ 2 w (closure D)ᶜ := hv_diff.sub hS_diff
  have hw_pde : ∀ z ∈ (closure D)ᶜ, Δ w z + (((ξ / c : ℝ) : ℂ) ^ 2) * w z = 0 := fun z hz ↦ by
    have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
    have hv_cd : ContDiffAt ℝ 2 v z := hv_diff.contDiffAt (hopen.mem_nhds hz)
    have hS_cd : ContDiffAt ℝ 2 S z := hS_diff.contDiffAt (hopen.mem_nhds hz)
    change Δ (v - S) z + (((ξ / c : ℝ) : ℂ) ^ 2) * (v z - S z) = 0
    rw [hv_cd.laplacian_sub hS_cd]
    linear_combination hv_pde z hz - hS_pde z hz
  have hw_bdry : ∀ z ∈ frontier D, w z = 0 := fun z hz ↦ by
    dsimp only [w, S]
    rw [hφ_bdry z hz, sub_self]
  have hw_rad : TauCeti.SatisfiesOutgoingSommerfeld c ξ w := by
    rw [TauCeti.satisfiesOutgoingSommerfeld_iff] at hv_rad hS_rad ⊢
    refine ⟨(hv_rad.1.and hS_rad.1).mono fun z ⟨hdv, hdS⟩ ↦ hdv.sub hdS, ?_⟩
    have htend0 : Tendsto (fun z : E3 ↦
          (‖z‖ * ‖fderiv ℝ v z (‖z‖⁻¹ • z) + Complex.I * ((ξ / c : ℝ) : ℂ) * v z‖) +
            (‖z‖ * ‖fderiv ℝ S z (‖z‖⁻¹ • z) + Complex.I * ((ξ / c : ℝ) : ℂ) * S z‖))
        (cocompact E3) (𝓝 0) := by
      simpa only [add_zero] using hv_rad.2.add hS_rad.2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ htend0
    filter_upwards [hv_rad.1, hS_rad.1] with z hdv hdS
    have hfd : fderiv ℝ w z = fderiv ℝ v z - fderiv ℝ S z :=
      (hdv.hasFDerivAt.sub hdS.hasFDerivAt).fderiv
    rw [hfd, sub_apply]
    have hrew : (fderiv ℝ v z (‖z‖⁻¹ • z) - fderiv ℝ S z (‖z‖⁻¹ • z)) +
          Complex.I * ((ξ / c : ℝ) : ℂ) * w z =
        (fderiv ℝ v z (‖z‖⁻¹ • z) + Complex.I * ((ξ / c : ℝ) : ℂ) * v z) -
          (fderiv ℝ S z (‖z‖⁻¹ • z) + Complex.I * ((ξ / c : ℝ) : ℂ) * S z) := by
      dsimp only [w]
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg z)).trans_eq (mul_add _ _ _)
  have hwx : w x = 0 := huniq w hw_cont hw_diff hw_pde hw_bdry hw_rad x hx
  exact sub_eq_zero.mp hwx

end RetardedLayerPotential

end
