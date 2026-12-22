module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MEstimator
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Equivalence Trilogy and Composite Wald Limits

This module establishes the asymptotic equivalence of the Wald, Rao score, and Wilks
likelihood-ratio tests under both null and Pitman local alternatives, together with smooth
composite constraint Wald tests:

1. **Wald equivalence and full pairwise trilogy**:
   `tendsto_measureReal_abs_waldStat_sub_mahalanobisForm_ge`,
   `tendsto_measureReal_abs_waldStat_sub_raoScoreStat_ge`, and
   `tendsto_measureReal_abs_waldStat_sub_wilksLRStat_ge`.
2. **Pitman noncentral and null central chi-squared limits**:
   `tendstoInDistribution_waldStat_noncentralChiSquared`,
   `tendstoInDistribution_raoScoreStat_noncentralChiSquared`,
   `tendstoInDistribution_wilksLRStat_noncentralChiSquared`, their central chi-squared
   specializations at `h = 0`, and the composite constraint Wald limits
   `tendstoInDistribution_compositeWaldStat_noncentralChiSquared` and
   `tendstoInDistribution_compositeWaldStat_chiSquared`.

## Main declarations

* `ProbabilityTheory.tendsto_measureReal_abs_waldStat_sub_mahalanobisForm_ge`,
  `ProbabilityTheory.tendsto_measureReal_abs_waldStat_sub_raoScoreStat_ge`,
  `ProbabilityTheory.tendsto_measureReal_abs_waldStat_sub_wilksLRStat_ge`.
* `ProbabilityTheory.tendstoInDistribution_waldStat_noncentralChiSquared`,
  `ProbabilityTheory.tendstoInDistribution_raoScoreStat_noncentralChiSquared`,
  `ProbabilityTheory.tendstoInDistribution_wilksLRStat_noncentralChiSquared`,
  `ProbabilityTheory.tendstoInDistribution_waldStat_chiSquared`,
  `ProbabilityTheory.tendstoInDistribution_raoScoreStat_chiSquared`,
  `ProbabilityTheory.tendstoInDistribution_wilksLRStat_chiSquared`.
* `ProbabilityTheory.tendstoInDistribution_compositeWaldStat_noncentralChiSquared`,
  `ProbabilityTheory.tendstoInDistribution_compositeWaldStat_chiSquared`.

## References

* Richard Clare, *A universal robust bound for the intrinsic Bayes factor*, arXiv:2402.06112
  (2024) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section MeasurabilityHelpers

private lemma aemeasurable_inner_toEuclideanLin {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → EuclideanSpace ℝ I₀}
    {M : Ω → Matrix I₀ I₀ ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hM : ∀ j k, AEMeasurable (fun ω ↦ M ω j k) P) :
    AEMeasurable (fun ω ↦ ⟪X ω, (M ω).toEuclideanLin (Y ω)⟫) P := by
  have heq (ω : Ω) : ⟪X ω, (M ω).toEuclideanLin (Y ω)⟫ =
      ∑ j : I₀, ∑ k : I₀, X ω j * Y ω k * M ω j k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [heq]
  refine Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_
  exact (((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp_aemeasurable hX).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp_aemeasurable hY)).mul (hM j k)

private lemma aemeasurable_inv_matrix_entry {I₀ Ω : Type*} [Fintype I₀] [DecidableEq I₀]
    [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Matrix I₀ I₀ ℝ}
    (hM : ∀ j k, AEMeasurable (fun ω ↦ M ω j k) P) (j k : I₀) :
    AEMeasurable (fun ω ↦ (M ω)⁻¹ j k) P := by
  have hM_pi : AEMeasurable M P := aemeasurable_pi_iff.mpr fun a ↦ aemeasurable_pi_iff.mpr (hM a)
  have hadj : Continuous (fun A : Matrix I₀ I₀ ℝ ↦ A.adjugate j k) :=
    (continuous_apply k).comp ((continuous_apply j).comp continuous_id.matrix_adjugate)
  have hmeas : Measurable (fun A : Matrix I₀ I₀ ℝ ↦ A⁻¹ j k) := by
    have heq : (fun A : Matrix I₀ I₀ ℝ ↦ A⁻¹ j k) = fun A ↦ (A.det)⁻¹ * A.adjugate j k := by
      ext A; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    exact heq ▸ continuous_id.matrix_det.measurable.inv.mul hadj.measurable
  exact hmeas.comp_aemeasurable hM_pi

end MeasurabilityHelpers

section TrilogyEquivalence

variable {ι I₀ Ω' : Type*} [Fintype I₀] [DecidableEq I₀]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter ι} [l.IsCountablyGenerated]

private lemma tendstoInDistribution_scaled_estimator_of_bahadur
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ h : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {Z : Ω' → EuclideanSpace ℝ I₀}
    (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P')
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l
      (fun ω' ↦ I₀_mat⁻¹.toEuclideanLin (Z ω')) P P' ∧
      HasLaw (fun ω' ↦ I₀_mat⁻¹.toEuclideanLin (Z ω')) (multivariateGaussian h I₀_mat⁻¹) P' := by
  let L_inv : EuclideanSpace ℝ I₀ →L[ℝ] EuclideanSpace ℝ I₀ :=
    LinearMap.toContinuousLinearMap I₀_mat⁻¹.toEuclideanLin
  have hU : TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l
      (fun ω' ↦ I₀_mat⁻¹.toEuclideanLin (Z ω')) P P' :=
    tendstoInDistribution_of_tendsto_measure_dist_ge
      (hΔ.continuous_comp (g := fun x ↦ L_inv x) L_inv.continuous)
      (fun i ↦ (measurable_const_smul (r i)).comp_aemeasurable ((hθ_meas i).sub_const θ₀))
      fun ε hε ↦ by
        simpa only [L_inv, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
          dist_eq_norm] using hbahadur ε hε
  have hu : IsUnit I₀_mat.det := isUnit_iff_ne_zero.mpr hI₀.det_pos.ne'
  have hm : I₀_mat⁻¹.toEuclideanLin (I₀_mat.toEuclideanLin h) + 0 = h := by
    simp only [add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hcov : I₀_mat⁻¹ * I₀_mat * (I₀_mat⁻¹).transpose = I₀_mat⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hI₀.inv.isHermitian.eq]
  have hmap : (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat).map
      (fun z ↦ I₀_mat⁻¹.toEuclideanLin z) = multivariateGaussian h I₀_mat⁻¹ := by
    simpa only [add_zero, hm, hcov] using
      map_affine_multivariateGaussian (I₀_mat.toEuclideanLin h) hI₀.posSemidef I₀_mat⁻¹ 0
  exact ⟨hU, (HasLaw.mk L_inv.measurable.aemeasurable hmap).fun_comp hZ⟩

/-- **Asymptotic equivalence of the Wald statistic and the oracle score quadratic form**: under
score convergence `Δ i → Z`, efficient Bahadur expansion `r i • (θ_hat i - θ₀) - I₀_mat⁻¹ Δ i → 0`
in `P i`-probability, and information consistency `I_hat i → I₀_mat` entrywise in `P i`-probability,
`waldStat (r i) θ₀ (θ_hat i) (I_hat i) - mahalanobisForm I₀_mat ∘ Δ i → 0` in `P i`-probability
along `l`. -/
public theorem tendsto_measureReal_abs_waldStat_sub_mahalanobisForm_ge
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ h : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {I_hat : (i : ι) → Ω i → Matrix I₀ I₀ ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P')
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hI_hat : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω j k - I₀_mat j k|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |waldStat (r i) θ₀ (θ_hat i) (I_hat i) ω - mahalanobisForm I₀_mat (Δ i ω)|})
      l (𝓝 0) := by
  obtain ⟨hU, _⟩ := tendstoInDistribution_scaled_estimator_of_bahadur hI₀ hΔ hZ hθ_meas hbahadur
  have h1 : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ (P i).real
      {ω | δ ≤ |waldStat (r i) θ₀ (θ_hat i) (I_hat i) ω -
        ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫|}) l (𝓝 0) :=
    fun δ hδ ↦ by
      simpa only [waldStat_apply] using tendsto_measureReal_abs_inner_matrix_diff_ge hU hI_hat hδ
  have h2 : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ (P i).real
      {ω | δ ≤ |⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ -
        mahalanobisForm I₀_mat (Δ i ω)|}) l (𝓝 0) := by
    intro δ hδ; rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨R_U, hRU1, hevU⟩ :=
      hU.exists_eventually_measureReal_norm_ge_lt (by positivity : 0 < η / 3)
    obtain ⟨R_D, hRD1, hevD⟩ :=
      hΔ.exists_eventually_measureReal_norm_ge_lt (by positivity : 0 < η / 3)
    let L₀ := LinearMap.toContinuousLinearMap I₀_mat.toEuclideanLin
    let C_I : ℝ := ‖L₀‖ + 1
    have hCI_pos : 0 < C_I := by positivity
    let R_tot : ℝ := R_U + R_D + 1
    have hRtot_pos : 0 < R_tot := by linarith
    let α : ℝ := δ / (2 * C_I * R_tot)
    have hα_pos : 0 < α := by positivity
    filter_upwards [hevU, hevD,
      (hbahadur α hα_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 3))]
      with i hiU hiD hiE
    have hsub : {ω : Ω i | δ ≤ |⟪r i • (θ_hat i ω - θ₀),
        I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ - mahalanobisForm I₀_mat (Δ i ω)|} ⊆
        {ω : Ω i | R_U ≤ ‖r i • (θ_hat i ω - θ₀)‖} ∪
          ({ω : Ω i | R_D ≤ ‖Δ i ω‖} ∪
            {ω : Ω i | α ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hnot; rcases hnot with ⟨hU_lt, hD_lt, hE_lt⟩
      let u := r i • (θ_hat i ω - θ₀)
      let v := I₀_mat⁻¹.toEuclideanLin (Δ i ω)
      let e := u - v
      have hu_det : IsUnit I₀_mat.det := isUnit_iff_ne_zero.mpr hI₀.det_pos.ne'
      have hIv : I₀_mat.toEuclideanLin v = Δ i ω := by
        simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hu_det, Matrix.one_mulVec, WithLp.toLp_ofLp]
      have hsym_inner (x y : EuclideanSpace ℝ I₀) :
          ⟪x, I₀_mat.toEuclideanLin y⟫ = ⟪I₀_mat.toEuclideanLin x, y⟫ := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          hI₀.isHermitian.eq]
      have hid : ⟪u, I₀_mat.toEuclideanLin u⟫ - mahalanobisForm I₀_mat (Δ i ω) =
          ⟪e, L₀ u⟫ + ⟪Δ i ω, e⟫ := by
        have huv : u = v + e := (add_sub_cancel v u).symm
        calc
          ⟪u, I₀_mat.toEuclideanLin u⟫ - mahalanobisForm I₀_mat (Δ i ω)
              = ⟪v + e, I₀_mat.toEuclideanLin u⟫ - ⟪Δ i ω, v⟫ := by rw [← huv, mahalanobisForm_def]
          _ = ⟪e, I₀_mat.toEuclideanLin u⟫ + (⟪v, I₀_mat.toEuclideanLin (v + e)⟫ - ⟪Δ i ω, v⟫) :=
            by rw [inner_add_left, ← huv]; ring
          _ = ⟪e, L₀ u⟫ + ⟪Δ i ω, e⟫ := by
            rw [map_add, inner_add_right, hsym_inner v v, hsym_inner v e, hIv]
            simp only [L₀, LinearMap.coe_toContinuousLinearMap']; ring
      have hcs1 : |⟪e, L₀ u⟫| ≤ ‖e‖ * (C_I * ‖u‖) :=
        (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
          ((L₀.le_opNorm u).trans
            (mul_le_mul_of_nonneg_right (by dsimp [C_I]; linarith) (norm_nonneg u)))
          (norm_nonneg e)
      have hcs2 : |⟪Δ i ω, e⟫| ≤ ‖e‖ * (C_I * ‖Δ i ω‖) := by
        have hc : |⟪Δ i ω, e⟫| ≤ ‖e‖ * ‖Δ i ω‖ := by
          simpa only [mul_comm] using abs_real_inner_le_norm (Δ i ω) e
        have h1le : 1 ≤ C_I := by dsimp [C_I]; linarith [norm_nonneg L₀]
        exact hc.trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (norm_nonneg (Δ i ω)) h1le) (norm_nonneg e))
      have h_abs : |⟪u, I₀_mat.toEuclideanLin u⟫ - mahalanobisForm I₀_mat (Δ i ω)| < δ := by
        rw [hid]
        calc
          |⟪e, L₀ u⟫ + ⟪Δ i ω, e⟫| ≤ ‖e‖ * (C_I * (‖u‖ + ‖Δ i ω‖)) := by
            linarith [abs_add_le ⟪e, L₀ u⟫ ⟪Δ i ω, e⟫]
          _ ≤ α * (C_I * R_tot) := mul_le_mul hE_lt.le
              (mul_le_mul_of_nonneg_left (by dsimp [R_tot]; linarith) hCI_pos.le)
              (by positivity) hα_pos.le
          _ = δ / 2 := by dsimp [α]; field_simp [hCI_pos.ne', hRtot_pos.ne']
          _ < δ := half_lt_self hδ
      exact not_le_of_gt h_abs hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hm1 := measureReal_mono (μ := P i) hsub
    have hm2 := measureReal_union_le (μ := P i) {ω : Ω i | R_U ≤ ‖r i • (θ_hat i ω - θ₀)‖}
      ({ω : Ω i | R_D ≤ ‖Δ i ω‖} ∪
        {ω : Ω i | α ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖})
    have hm3 := measureReal_union_le (μ := P i) {ω : Ω i | R_D ≤ ‖Δ i ω‖}
      {ω : Ω i | α ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}
    linarith
  have hsum (i : ι) (ω : Ω i) :
      waldStat (r i) θ₀ (θ_hat i) (I_hat i) ω - mahalanobisForm I₀_mat (Δ i ω) =
        (waldStat (r i) θ₀ (θ_hat i) (I_hat i) ω -
          ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫) +
        (⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ -
          mahalanobisForm I₀_mat (Δ i ω)) := by ring
  simp_rw [hsum]
  exact tendsto_measureReal_abs_add_ge h1 h2 hε

/-- **Pairwise asymptotic equivalence between the Wald and Rao score statistics**:
`waldStat - raoScoreStat → 0` in `P i`-probability along `l`. -/
public theorem tendsto_measureReal_abs_waldStat_sub_raoScoreStat_ge
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ h : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {I_hat : (i : ι) → Ω i → Matrix I₀ I₀ ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P')
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hI_hat : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω j k - I₀_mat j k|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |waldStat (r i) θ₀ (θ_hat i) (I_hat i) ω - raoScoreStat (Δ i) (I_hat i) ω|})
      l (𝓝 0) :=
  tendsto_measureReal_abs_sub_ge_trans
    (fun _ hδ ↦ tendsto_measureReal_abs_waldStat_sub_mahalanobisForm_ge hI₀ hΔ hZ hθ_meas
      hbahadur hI_hat hδ)
    (fun _ hδ ↦ tendsto_measureReal_abs_raoScoreStat_sub_mahalanobisForm_ge hI₀ hΔ hI_hat hδ) hε

/-- **Pairwise asymptotic equivalence between the Wald and Wilks likelihood-ratio statistics**:
`waldStat - wilksLRStat → 0` in `P i`-probability along `l`. -/
public theorem tendsto_measureReal_abs_waldStat_sub_wilksLRStat_ge
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ h : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {I_hat : (i : ι) → Ω i → Matrix I₀ I₀ ℝ}
    {ℓ : (i : ι) → Ω i → EuclideanSpace ℝ I₀ → ℝ} {ρ : (i : ι) → Ω i → ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P')
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hI_hat : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω j k - I₀_mat j k|}) l (𝓝 0))
    (hℓ : ∀ i ω, ℓ i ω (θ_hat i ω) - ℓ i ω θ₀ =
      ⟪r i • (θ_hat i ω - θ₀), Δ i ω⟫ -
        (1 / 2) * ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ +
        ρ i ω)
    (hρ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ i ω|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ |waldStat (r i) θ₀ (θ_hat i) (I_hat i) ω - wilksLRStat (ℓ i) θ₀ (θ_hat i) ω|})
      l (𝓝 0) :=
  tendsto_measureReal_abs_sub_ge_trans
    (fun _ hδ ↦ tendsto_measureReal_abs_waldStat_sub_mahalanobisForm_ge hI₀ hΔ hZ hθ_meas
      hbahadur hI_hat hδ)
    (fun _ hδ ↦ tendsto_measureReal_abs_wilksLRStat_sub_mahalanobisForm_ge hI₀ hbahadur hℓ hρ hδ) hε

private lemma hasLaw_noncentral_zero_of_chiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} {W : Ω'' → ℝ}
    {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosDef)
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card I₀)) P'') :
    HasLaw W (noncentralChiSquaredMeasure (Fintype.card I₀)
      (NNReal.mk ⟪(0 : EuclideanSpace ℝ I₀), I₀_mat.toEuclideanLin 0⟫
        (inner_toEuclideanLin_nonneg_of_posSemidef hI₀.posSemidef 0))) P'' := by
  have h0 : NNReal.mk ⟪(0 : EuclideanSpace ℝ I₀), I₀_mat.toEuclideanLin 0⟫
      (inner_toEuclideanLin_nonneg_of_posSemidef hI₀.posSemidef 0) = 0 := NNReal.eq (by simp)
  rwa [h0, noncentralChiSquaredMeasure_zero_noncentrality]

/-- **Pitman local-alternative noncentral chi-squared limit of the Wald statistic**: under score
convergence `Δ i → N(I₀_mat h, I₀_mat)`, efficient Bahadur expansion, and entrywise information
consistency `I_hat i → I₀_mat` in `(P i).real`-probability, `waldStat (r i) θ₀ (θ_hat i) (I_hat i)`
converges in distribution along `l` to
`noncentralChiSquaredMeasure (Fintype.card I₀) ⟨⟪h, I₀_mat h⟫, _⟩`. -/
public theorem tendstoInDistribution_waldStat_noncentralChiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ h : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {I_hat : (i : ι) → Ω i → Matrix I₀ I₀ ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → ℝ} (hI₀ : I₀_mat.PosDef)
    (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P')
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hI_meas : ∀ i j k, AEMeasurable (fun ω ↦ I_hat i ω j k) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hI_hat : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω j k - I₀_mat j k|}) l (𝓝 0))
    (hW : HasLaw W (noncentralChiSquaredMeasure (Fintype.card I₀)
      (NNReal.mk ⟪h, I₀_mat.toEuclideanLin h⟫
        (inner_toEuclideanLin_nonneg_of_posSemidef hI₀.posSemidef h))) P'') :
    TendstoInDistribution (fun i ↦ waldStat (r i) θ₀ (θ_hat i) (I_hat i)) l W P P'' := by
  have hQ := tendstoInDistribution_mahalanobisForm_score_noncentralChiSquared hI₀ hΔ hZ hW
  have hmeas (i : ι) : AEMeasurable (waldStat (r i) θ₀ (θ_hat i) (I_hat i)) (P i) := by
    rw [waldStat_def]
    have hU := (measurable_const_smul (r i)).comp_aemeasurable ((hθ_meas i).sub_const θ₀)
    exact aemeasurable_inner_toEuclideanLin hU hU (hI_meas i)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ hmeas fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using
    tendsto_measureReal_abs_waldStat_sub_mahalanobisForm_ge hI₀ hΔ hZ hθ_meas hbahadur hI_hat hε

/-- **Pitman local-alternative noncentral chi-squared limit of the Rao score statistic**: under
score convergence `Δ i → N(I₀_mat h, I₀_mat)` and entrywise information consistency `I_hat i →
I₀_mat` in `(P i).real`-probability, `raoScoreStat (Δ i) (I_hat i)` converges in distribution along
`l` to `noncentralChiSquaredMeasure (Fintype.card I₀) ⟨⟪h, I₀_mat h⟫, _⟩`. -/
public theorem tendstoInDistribution_raoScoreStat_noncentralChiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {I₀_mat : Matrix I₀ I₀ ℝ} {h : EuclideanSpace ℝ I₀}
    {Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {I_hat : (i : ι) → Ω i → Matrix I₀ I₀ ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → ℝ} (hI₀ : I₀_mat.PosDef)
    (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P')
    (hI_meas : ∀ i j k, AEMeasurable (fun ω ↦ I_hat i ω j k) (P i))
    (hI_hat : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω j k - I₀_mat j k|}) l (𝓝 0))
    (hW : HasLaw W (noncentralChiSquaredMeasure (Fintype.card I₀)
      (NNReal.mk ⟪h, I₀_mat.toEuclideanLin h⟫
        (inner_toEuclideanLin_nonneg_of_posSemidef hI₀.posSemidef h))) P'') :
    TendstoInDistribution (fun i ↦ raoScoreStat (Δ i) (I_hat i)) l W P P'' := by
  have hQ := tendstoInDistribution_mahalanobisForm_score_noncentralChiSquared hI₀ hΔ hZ hW
  have hmeas (i : ι) : AEMeasurable (raoScoreStat (Δ i) (I_hat i)) (P i) := by
    rw [raoScoreStat_def]
    exact aemeasurable_inner_toEuclideanLin (hΔ.forall_aemeasurable i) (hΔ.forall_aemeasurable i)
      fun j k ↦ aemeasurable_inv_matrix_entry (hI_meas i) j k
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ hmeas fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using
    tendsto_measureReal_abs_raoScoreStat_sub_mahalanobisForm_ge hI₀ hΔ hI_hat hε

/-- **Pitman local-alternative noncentral chi-squared limit of the Wilks likelihood-ratio
statistic**: under score convergence `Δ i → N(I₀_mat h, I₀_mat)`, efficient Bahadur expansion, and
quadratic log-likelihood expansion, `wilksLRStat (ℓ i) θ₀ (θ_hat i)` converges in distribution
along `l` to `noncentralChiSquaredMeasure (Fintype.card I₀) ⟨⟪h, I₀_mat h⟫, _⟩`. -/
public theorem tendstoInDistribution_wilksLRStat_noncentralChiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ h : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
    {ℓ : (i : ι) → Ω i → EuclideanSpace ℝ I₀ → ℝ} {ρ : (i : ι) → Ω i → ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → ℝ} (hI₀ : I₀_mat.PosDef)
    (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P')
    (hLR_meas : ∀ i, AEMeasurable (fun ω ↦ ℓ i ω (θ_hat i ω) - ℓ i ω θ₀) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hℓ : ∀ i ω, ℓ i ω (θ_hat i ω) - ℓ i ω θ₀ =
      ⟪r i • (θ_hat i ω - θ₀), Δ i ω⟫ -
        (1 / 2) * ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ +
        ρ i ω)
    (hρ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ i ω|}) l (𝓝 0))
    (hW : HasLaw W (noncentralChiSquaredMeasure (Fintype.card I₀)
      (NNReal.mk ⟪h, I₀_mat.toEuclideanLin h⟫
        (inner_toEuclideanLin_nonneg_of_posSemidef hI₀.posSemidef h))) P'') :
    TendstoInDistribution (fun i ↦ wilksLRStat (ℓ i) θ₀ (θ_hat i)) l W P P'' := by
  have hQ := tendstoInDistribution_mahalanobisForm_score_noncentralChiSquared hI₀ hΔ hZ hW
  have hmeas (i : ι) : AEMeasurable (wilksLRStat (ℓ i) θ₀ (θ_hat i)) (P i) := by
    rw [wilksLRStat_def]; exact (hLR_meas i).const_mul 2
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ hmeas fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using
    tendsto_measureReal_abs_wilksLRStat_sub_mahalanobisForm_ge hI₀ hbahadur hℓ hρ hε

/-- **Null central chi-squared limit of the Wald statistic** (`h = 0`): under `Δ i → N(0, I₀_mat)`,
efficient Bahadur expansion, and entrywise information consistency `I_hat i → I₀_mat` in
`(P i).real`-probability, `waldStat (r i) θ₀ (θ_hat i) (I_hat i)` converges in distribution along
`l` to `chiSquaredMeasure (Fintype.card I₀)`. -/
public theorem tendstoInDistribution_waldStat_chiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {I_hat : (i : ι) → Ω i → Matrix I₀ I₀ ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → ℝ} (hI₀ : I₀_mat.PosDef)
    (hΔ : TendstoInDistribution Δ l Z P P') (hZ : HasLaw Z (multivariateGaussian 0 I₀_mat) P')
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hI_meas : ∀ i j k, AEMeasurable (fun ω ↦ I_hat i ω j k) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hI_hat : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω j k - I₀_mat j k|}) l (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card I₀)) P'') :
    TendstoInDistribution (fun i ↦ waldStat (r i) θ₀ (θ_hat i) (I_hat i)) l W P P'' :=
  tendstoInDistribution_waldStat_noncentralChiSquared hI₀ hΔ (by simpa only [map_zero] using hZ)
    hθ_meas hI_meas hbahadur hI_hat (hasLaw_noncentral_zero_of_chiSquared hI₀ hW)

/-- **Null central chi-squared limit of the Rao score statistic** (`h = 0`): under
`Δ i → N(0, I₀_mat)` and entrywise information consistency `I_hat i → I₀_mat` in
`(P i).real`-probability, `raoScoreStat (Δ i) (I_hat i)` converges in distribution along `l` to
`chiSquaredMeasure (Fintype.card I₀)`. -/
public theorem tendstoInDistribution_raoScoreStat_chiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {I₀_mat : Matrix I₀ I₀ ℝ} {Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
    {I_hat : (i : ι) → Ω i → Matrix I₀ I₀ ℝ} {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → ℝ}
    (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 I₀_mat) P')
    (hI_meas : ∀ i j k, AEMeasurable (fun ω ↦ I_hat i ω j k) (P i))
    (hI_hat : ∀ j k : I₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |I_hat i ω j k - I₀_mat j k|}) l (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card I₀)) P'') :
    TendstoInDistribution (fun i ↦ raoScoreStat (Δ i) (I_hat i)) l W P P'' :=
  tendstoInDistribution_raoScoreStat_noncentralChiSquared hI₀ hΔ
    (by simpa only [map_zero] using hZ) hI_meas hI_hat (hasLaw_noncentral_zero_of_chiSquared hI₀ hW)

/-- **Null central chi-squared limit of the Wilks likelihood-ratio statistic** (`h = 0`): under
`Δ i → N(0, I₀_mat)`, efficient Bahadur expansion, and quadratic log-likelihood expansion,
`wilksLRStat (ℓ i) θ₀ (θ_hat i)` converges in distribution along `l` to
`chiSquaredMeasure (Fintype.card I₀)`. -/
public theorem tendstoInDistribution_wilksLRStat_chiSquared
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {I₀_mat : Matrix I₀ I₀ ℝ} {r : ι → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
    {ℓ : (i : ι) → Ω i → EuclideanSpace ℝ I₀ → ℝ} {ρ : (i : ι) → Ω i → ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → ℝ} (hI₀ : I₀_mat.PosDef)
    (hΔ : TendstoInDistribution Δ l Z P P') (hZ : HasLaw Z (multivariateGaussian 0 I₀_mat) P')
    (hLR_meas : ∀ i, AEMeasurable (fun ω ↦ ℓ i ω (θ_hat i ω) - ℓ i ω θ₀) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hℓ : ∀ i ω, ℓ i ω (θ_hat i ω) - ℓ i ω θ₀ =
      ⟪r i • (θ_hat i ω - θ₀), Δ i ω⟫ -
        (1 / 2) * ⟪r i • (θ_hat i ω - θ₀), I₀_mat.toEuclideanLin (r i • (θ_hat i ω - θ₀))⟫ +
        ρ i ω)
    (hρ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ |ρ i ω|}) l (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card I₀)) P'') :
    TendstoInDistribution (fun i ↦ wilksLRStat (ℓ i) θ₀ (θ_hat i)) l W P P'' :=
  tendstoInDistribution_wilksLRStat_noncentralChiSquared hI₀ hΔ
    (by simpa only [map_zero] using hZ) hLR_meas hbahadur hℓ hρ
    (hasLaw_noncentral_zero_of_chiSquared hI₀ hW)

/-- **Composite constraint Wald noncentral chi-squared limit**: if `ψ : EuclideanSpace ℝ I₀ →
EuclideanSpace ℝ K₀` has Fréchet derivative `LinearMap.toContinuousLinearMap J.toEuclideanLin` at
`θ₀` such that `V_ψ := J * I₀_mat⁻¹ * J.transpose` is positive definite, `r i → +∞` along `l`, and
`V_hat i → V_ψ` entrywise in `P i`-probability, then `compositeWaldStat` converges in distribution
along `l` to `noncentralChiSquaredMeasure (Fintype.card K₀) ⟨mahalanobisForm V_ψ (J h), _⟩`. -/
public theorem tendstoInDistribution_compositeWaldStat_noncentralChiSquared
    {K₀ Ω'' : Type*} [Fintype K₀] [DecidableEq K₀]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {I₀_mat : Matrix I₀ I₀ ℝ} {J : Matrix K₀ I₀ ℝ} {r : ι → ℝ} {θ₀ h : EuclideanSpace ℝ I₀}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {V_hat : (i : ι) → Ω i → Matrix K₀ K₀ ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → ℝ}
    (hI₀ : I₀_mat.PosDef) (hV : (J * I₀_mat⁻¹ * J.transpose).PosDef) (hr : Tendsto r l atTop)
    (hΔ : TendstoInDistribution Δ l Z P P')
    (hZ : HasLaw Z (multivariateGaussian (I₀_mat.toEuclideanLin h) I₀_mat) P')
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hψ_meas : ∀ i, AEMeasurable (fun ω ↦ ψ (θ_hat i ω)) (P i))
    (hV_meas : ∀ i j k, AEMeasurable (fun ω ↦ V_hat i ω j k) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hψ : HasFDerivAt ψ (LinearMap.toContinuousLinearMap J.toEuclideanLin) θ₀)
    (hV_hat : ∀ j k : K₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real
        {ω | ε ≤ |V_hat i ω j k - (J * I₀_mat⁻¹ * J.transpose) j k|}) l (𝓝 0))
    (hW : HasLaw W (noncentralChiSquaredMeasure (Fintype.card K₀)
      (NNReal.mk (mahalanobisForm (J * I₀_mat⁻¹ * J.transpose) (J.toEuclideanLin h))
        (mahalanobisForm_nonneg hV (J.toEuclideanLin h)))) P'') :
    TendstoInDistribution (fun i ↦ compositeWaldStat (r i) ψ θ₀ (θ_hat i) (V_hat i)) l W P P'' := by
  let V_ψ : Matrix K₀ K₀ ℝ := J * I₀_mat⁻¹ * J.transpose
  obtain ⟨hU, hU_law⟩ :=
    tendstoInDistribution_scaled_estimator_of_bahadur hI₀ hΔ hZ hθ_meas hbahadur
  let L_J : EuclideanSpace ℝ I₀ →L[ℝ] EuclideanSpace ℝ K₀ :=
    LinearMap.toContinuousLinearMap J.toEuclideanLin
  have hZψ := hU.smul_sub_of_hasFDerivAt hr hψ_meas hψ
  have hmap_J : (multivariateGaussian h I₀_mat⁻¹).map (fun x ↦ L_J x) =
      multivariateGaussian (J.toEuclideanLin h) V_ψ := by
    simpa only [L_J, V_ψ, LinearMap.coe_toContinuousLinearMap', add_zero] using
      map_affine_multivariateGaussian h hI₀.inv.posSemidef J 0
  have hZψ_law := (HasLaw.mk L_J.measurable.aemeasurable hmap_J).fun_comp hU_law
  have hcont_V : Continuous (mahalanobisForm V_ψ) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hV)]; fun_prop
  have htarget_law := hasLaw_mahalanobisForm_multivariateGaussian hV hZψ_law
  have hQψ_W := (tendstoInDistribution_congr_target_law htarget_law.aemeasurable hW.aemeasurable
    (htarget_law.map_eq.trans hW.map_eq.symm)).mp
      (hZψ.continuous_comp (g := mahalanobisForm V_ψ) hcont_V)
  have hmeas (i : ι) : AEMeasurable (compositeWaldStat (r i) ψ θ₀ (θ_hat i) (V_hat i)) (P i) := by
    rw [compositeWaldStat_def]
    have hD := (measurable_const_smul (r i)).comp_aemeasurable ((hψ_meas i).sub_const (ψ θ₀))
    exact aemeasurable_inner_toEuclideanLin hD hD
      fun j k ↦ aemeasurable_inv_matrix_entry (hV_meas i) j k
  have hinv_cont : ContinuousAt Inv.inv V_ψ := by
    apply continuousAt_matrix_inv V_ψ
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hV.det_pos.ne'
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQψ_W hmeas fun ε hε ↦ ?_
  simpa only [Function.comp_apply, V_ψ, Real.dist_eq, compositeWaldStat_apply,
    mahalanobisForm_def] using
    tendsto_measureReal_abs_inner_matrix_diff_ge hZψ
      (fun j k _ hδ ↦ tendsto_measureReal_abs_sub_ge_of_continuousAt hinv_cont hV_hat j k hδ) hε

/-- **Null central chi-squared limit of the composite constraint Wald statistic** (`h = 0`): under
`Δ i → N(0, I₀_mat)`, `compositeWaldStat` converges in distribution along `l` to
`chiSquaredMeasure (Fintype.card K₀)`. -/
public theorem tendstoInDistribution_compositeWaldStat_chiSquared
    {K₀ Ω'' : Type*} [Fintype K₀] [DecidableEq K₀]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {I₀_mat : Matrix I₀ I₀ ℝ} {J : Matrix K₀ I₀ ℝ} {r : ι → ℝ} {θ₀ : EuclideanSpace ℝ I₀}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀}
    {Δ θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {V_hat : (i : ι) → Ω i → Matrix K₀ K₀ ℝ}
    {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → ℝ}
    (hI₀ : I₀_mat.PosDef) (hV : (J * I₀_mat⁻¹ * J.transpose).PosDef) (hr : Tendsto r l atTop)
    (hΔ : TendstoInDistribution Δ l Z P P') (hZ : HasLaw Z (multivariateGaussian 0 I₀_mat) P')
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hψ_meas : ∀ i, AEMeasurable (fun ω ↦ ψ (θ_hat i ω)) (P i))
    (hV_meas : ∀ i j k, AEMeasurable (fun ω ↦ V_hat i ω j k) (P i))
    (hbahadur : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) - I₀_mat⁻¹.toEuclideanLin (Δ i ω)‖}) l (𝓝 0))
    (hψ : HasFDerivAt ψ (LinearMap.toContinuousLinearMap J.toEuclideanLin) θ₀)
    (hV_hat : ∀ j k : K₀, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real
        {ω | ε ≤ |V_hat i ω j k - (J * I₀_mat⁻¹ * J.transpose) j k|}) l (𝓝 0))
    (hW : HasLaw W (chiSquaredMeasure (Fintype.card K₀)) P'') :
    TendstoInDistribution (fun i ↦ compositeWaldStat (r i) ψ θ₀ (θ_hat i) (V_hat i)) l W P P'' := by
  have hW0 : HasLaw W (noncentralChiSquaredMeasure (Fintype.card K₀)
      (NNReal.mk (mahalanobisForm (J * I₀_mat⁻¹ * J.transpose) (J.toEuclideanLin 0))
        (mahalanobisForm_nonneg hV (J.toEuclideanLin 0)))) P'' := by
    have h0 : NNReal.mk (mahalanobisForm (J * I₀_mat⁻¹ * J.transpose) (J.toEuclideanLin 0))
        (mahalanobisForm_nonneg hV (J.toEuclideanLin 0)) = 0 := NNReal.eq (by simp)
    rwa [h0, noncentralChiSquaredMeasure_zero_noncentrality]
  exact tendstoInDistribution_compositeWaldStat_noncentralChiSquared hI₀ hV hr hΔ
    (by simpa only [map_zero] using hZ) hθ_meas hψ_meas hV_meas hbahadur hψ hV_hat hW0

end TrilogyEquivalence

end ProbabilityTheory

end
