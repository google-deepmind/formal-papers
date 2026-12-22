module

public import PaperLib.Statistics.Asymptotic.HajekConvolution.Basic
public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The Hájek–Le Cam Convolution Theorem

Within a sequential locally asymptotically normal (LAN) experiment with positive definite Fisher
information matrix `I₀_mat`, every locally regular estimator sequence `T` for a directionally or
Fréchet differentiable target `ψ` splits asymptotically into the optimal inverse-information score
component `optimalInfluenceScore J I₀_mat Δ` plus an asymptotically independent residual sequence
`hajekResidualSeq r ψ θ₀ T J I₀_mat Δ` with a unique limiting Borel probability law `ν` satisfying
`M = (multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).conv ν`.

## Main declarations

* `ProbabilityTheory.existsUnique_hajek_convolution`: the Hájek–Le Cam convolution theorem under
  directional differentiability of `ψ` along the local rate `r`.
* `ProbabilityTheory.existsUnique_hajek_convolution_of_hasFDerivAt`: Fréchet-differentiable
  specialization of `ProbabilityTheory.existsUnique_hajek_convolution`.

## References

* Frederic J. N. Jorgensen, Steven G. Johnson, *Fundamental Bounds and Efficient Estimation for
  Dead-Time-Constrained Event Detection, with Application to Single-Photon Lidar*,
  arXiv:2605.23210 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section ConvolutionHelpers

private lemma tendsto_directional_of_hasFDerivAt {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {r : ι → ℝ} {ψ : E → F} {θ₀ : E} {L : E →L[ℝ] F}
    (hr : Tendsto r l atTop) (hψ : HasFDerivAt ψ L θ₀) (h : E) :
    Tendsto (fun i ↦ r i • (ψ (θ₀ + (r i)⁻¹ • h) - ψ θ₀)) l (𝓝 (L h)) := by
  by_cases hh : h = 0
  · subst hh; simpa using tendsto_const_nhds
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hc_pos : 0 < ε / (2 * ‖h‖) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hψ.isLittleO.bound hc_pos)
  filter_upwards [hr.eventually (eventually_gt_atTop (max 1 (‖h‖ / δ)))] with i hri
  have hri_pos : 0 < r i := zero_lt_one.trans_le ((le_max_left 1 _).trans hri.le)
  have hri_δ : ‖h‖ / δ < r i := (le_max_right 1 _).trans_lt hri
  have hstep_lt : ‖(r i)⁻¹ • h‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hri_pos.le), inv_mul_lt_iff₀ hri_pos]
    exact (div_lt_iff₀ hδ_pos).mp hri_δ
  have hf := hδ (by simpa [dist_eq_norm] using hstep_lt : dist (θ₀ + (r i)⁻¹ • h) θ₀ < δ)
  simp only [add_sub_cancel_left, map_smul] at hf
  have hident : r i • (ψ (θ₀ + (r i)⁻¹ • h) - ψ θ₀) - L h =
      r i • (ψ (θ₀ + (r i)⁻¹ • h) - ψ θ₀ - (r i)⁻¹ • L h) := by
    rw [smul_sub (r i) (_ - _) _, smul_inv_smul₀ hri_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hident, norm_smul,
    Real.norm_of_nonneg hri_pos.le]
  calc r i * ‖ψ (θ₀ + (r i)⁻¹ • h) - ψ θ₀ - (r i)⁻¹ • L h‖
    _ ≤ r i * (ε / (2 * ‖h‖) * ‖(r i)⁻¹ • h‖) := mul_le_mul_of_nonneg_left hf hri_pos.le
    _ = ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hri_pos.le)]
      field_simp [hri_pos.ne', hh_pos.ne']
    _ < ε := half_lt_self hε

private lemma subseq_tilted_limit_eq_M
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype K₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀} {J : Matrix K₀ I₀ ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀} {M : Measure (EuclideanSpace ℝ K₀)}
    [IsProbabilityMeasure M]
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat)
    (hψ_dir : ∀ h : EuclideanSpace ℝ I₀,
      Tendsto (fun n ↦ r n • (ψ (θ₀ + (r n)⁻¹ • h) - ψ θ₀)) atTop (𝓝 (J.toEuclideanLin h)))
    (hReg : IsLocallyRegularEstimator atTop P θ₀ r ψ T M)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {μ_pm : ProbabilityMeasure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)}
    (hμ_lim : Tendsto (fun k ↦ ((P (φ k) θ₀).map
      (fun ω ↦ (r (φ k) • (T (φ k) ω - ψ θ₀), Δ (φ k) ω))).toProbabilityMeasure)
      atTop (𝓝 μ_pm)) :
    ((μ_pm : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)).map Prod.snd =
      multivariateGaussian 0 I₀_mat) ∧
    ∀ h : EuclideanSpace ℝ I₀,
      ((μ_pm : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)).withDensity
        (fun p ↦ ENNReal.ofReal
          (Real.exp (⟪h, p.2⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2)))).map
            (fun p ↦ p.1 - J.toEuclideanLin h) = M := by
  let μ_joint : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀) := μ_pm
  let W_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀ := fun n ω ↦ r n • (T n ω - ψ θ₀)
  have hW_meas_loc (h : EuclideanSpace ℝ I₀) (n : ℕ) :
      AEMeasurable (W_seq n) (P n (θ₀ + (r n)⁻¹ • h)) := by
    have hreg_meas := (hReg h).forall_aemeasurable n
    have heq : W_seq n = fun ω ↦ r n • (T n ω - ψ (θ₀ + (r n)⁻¹ • h)) +
        r n • (ψ (θ₀ + (r n)⁻¹ • h) - ψ θ₀) := by
      funext ω; dsimp only [W_seq]; rw [← smul_add, sub_add_sub_cancel]
    rw [heq]; exact hreg_meas.add_const _
  have hW_meas_base (n : ℕ) : AEMeasurable (W_seq n) (P n θ₀) := by
    simpa using hW_meas_loc 0 n
  have hJoint_sub : TendstoInDistribution (fun k ω ↦ (W_seq (φ k) ω, Δ (φ k) ω)) atTop
      (id : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)
      (fun k ↦ P (φ k) θ₀) μ_joint := by
    refine ⟨fun k ↦ (hW_meas_base (φ k)).prodMk (hLAN.aemeasurable_score_base (φ k)),
      aemeasurable_id, ?_⟩
    have hid : (μ_joint.map id).toProbabilityMeasure = μ_pm :=
      ProbabilityMeasure.toMeasure_injective (by simp [μ_joint])
    rw [hid]; exact hμ_lim
  have hΔ_marg : μ_joint.map Prod.snd = multivariateGaussian 0 I₀_mat := by
    have hsnd1 := hJoint_sub.continuous_comp (g := Prod.snd) continuous_snd
    have hsnd2 := hLAN.tendstoInDistribution_id.comp_tendsto hφ.tendsto_atTop
    have huniq := tendstoInDistribution_unique (fun k ω ↦ Δ (φ k) ω) hsnd1 hsnd2
    simpa [Measure.map_id] using huniq
  refine ⟨hΔ_marg, fun h ↦ ?_⟩
  let lin_h : EuclideanSpace ℝ I₀ → ℝ := fun z ↦ ⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2
  have htriple0 : TendstoInDistribution
      (fun k ω ↦ (W_seq (φ k) ω, lin_h (Δ (φ k) ω))) atTop
      (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ (p.1, lin_h p.2))
      (fun k ↦ P (φ k) θ₀) μ_joint :=
    hJoint_sub.continuous_comp
      (continuous_fst.prodMk ((continuous_const.inner continuous_snd).sub continuous_const))
  have htriple : TendstoInDistribution
      (fun k ω ↦ (W_seq (φ k) ω, Λ (φ k) h ω)) atTop
      (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ (p.1, lin_h p.2))
      (fun k ↦ P (φ k) θ₀) μ_joint := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge htriple0
      (fun k ↦ (hW_meas_base (φ k)).prodMk (hLAN.aemeasurable_llr h (φ k))) fun ε hε ↦ ?_
    have hrem_sub := (hLAN.tendsto_remainder h hε).comp hφ.tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem_sub
      (fun _ ↦ measureReal_nonneg) fun k ↦ measureReal_mono fun ω hω ↦ ?_
    have hdist : dist (W_seq (φ k) ω, Λ (φ k) h ω) (W_seq (φ k) ω, lin_h (Δ (φ k) ω)) =
        |Λ (φ k) h ω - (⟪h, Δ (φ k) ω⟫ - (1 / 2) * ⟪h, I₀_mat.toEuclideanLin h⟫)| := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      dsimp [lin_h]; congr 1; ring
    rwa [mem_ofPred_eq, hdist] at hω
  let σ_sq : ℝ≥0 := ⟨⟪h, I₀_mat.toEuclideanLin h⟫, hLAN.inner_toEuclideanLin_nonneg h⟩
  have hlin_law : HasLaw (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ lin_h p.2)
      (gaussianReal (-(σ_sq : ℝ) / 2) σ_sq) μ_joint := by
    have hproj := hasLaw_inner_right_multivariateGaussian hLAN.posSemidef
      (⟨measurable_snd.aemeasurable, hΔ_marg⟩ : HasLaw Prod.snd _ μ_joint) h
    have hv : (⟨h.ofLp ⬝ᵥ I₀_mat.mulVec h.ofLp,
        hLAN.posSemidef.dotProduct_mulVec_nonneg h.ofLp⟩ : ℝ≥0) = σ_sq := by
      ext
      exact (Matrix.inner_toEuclideanCLM I₀_mat h h).symm.trans
        (congrArg (⟪h, ·⟫) (Matrix.toEuclideanCLM_apply I₀_mat h))
    have hproj' : HasLaw (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ ⟪p.2, h⟫)
        (gaussianReal 0 σ_sq) μ_joint := by simpa [inner_zero_left, hv] using hproj
    have hshift := gaussianReal_add_const hproj' (-(σ_sq : ℝ) / 2)
    have hcoe : (σ_sq : ℝ) = ⟪h, I₀_mat.toEuclideanLin h⟫ := rfl
    have hfun : (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ ⟪p.2, h⟫ + -(σ_sq : ℝ) / 2) =
        fun p ↦ lin_h p.2 := by
      ext p; dsimp only [lin_h]; rw [hcoe, real_inner_comm]; ring
    simpa [hfun] using hshift
  have hexp_int : Integrable (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦
      Real.exp (lin_h p.2)) μ_joint := by
    simpa [one_mul] using
      hlin_law.integrable_fun_comp (integrable_exp_mul_gaussianReal (μ := -(σ_sq : ℝ) / 2) 1)
  have hexp_eq1 : ∫ p, Real.exp (lin_h p.2) ∂μ_joint = 1 := by
    rw [← Function.comp_def,
      hlin_law.integral_comp Real.continuous_exp.measurable.aestronglyMeasurable]
    exact integral_exp_gaussianReal_neg_half_var σ_sq
  let Q_h := μ_joint.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (lin_h p.2)))
  let _ : IsProbabilityMeasure Q_h := isProbabilityMeasure_withDensity_of_integral_eq_one
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hexp_int hexp_eq1
  have hac_sub : ∀ᶠ k in atTop, P (φ k) (θ₀ + (r (φ k))⁻¹ • h) ≪ P (φ k) θ₀ :=
    hφ.tendsto_atTop.eventually (hLAN.eventually_ac h)
  have hrn_sub : ∀ᶠ k in atTop,
      (fun ω ↦ ((P (φ k) (θ₀ + (r (φ k))⁻¹ • h)).rnDeriv (P (φ k) θ₀) ω).toReal)
        =ᵐ[P (φ k) θ₀] fun ω ↦ Real.exp (Λ (φ k) h ω) :=
    hφ.tendsto_atTop.eventually (hLAN.eventually_rnDeriv h)
  have hW_Qh : TendstoInDistribution (fun k ω ↦ W_seq (φ k) ω) atTop Prod.fst
      (fun k ↦ P (φ k) (θ₀ + (r (φ k))⁻¹ • h)) Q_h := by
    classical
    let Λ_mod : (k : ℕ) → Ω (φ k) → ℝ := fun k ↦
      if (P (φ k) (θ₀ + (r (φ k))⁻¹ • h) ≪ P (φ k) θ₀) ∧
          ((fun ω ↦ ((P (φ k) (θ₀ + (r (φ k))⁻¹ • h)).rnDeriv (P (φ k) θ₀) ω).toReal)
            =ᵐ[P (φ k) θ₀] fun ω ↦ Real.exp (Λ (φ k) h ω))
      then Λ (φ k) h else fun _ ↦ 0
    have hJoint_exp : TendstoInDistribution
        (fun k ω ↦ (W_seq (φ k) ω, Real.exp (Λ_mod k ω))) atTop
        (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ (p.1, Real.exp (lin_h p.2)))
        (fun k ↦ P (φ k) θ₀) μ_joint := by
      have hraw := htriple.continuous_comp
        (g := fun q : EuclideanSpace ℝ K₀ × ℝ ↦ (q.1, Real.exp q.2))
        (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd))
      refine ⟨fun k ↦ ?_, hraw.aemeasurable_limit, hraw.tendsto.congr' ?_⟩
      · dsimp only [Λ_mod]; split_ifs
        · exact hraw.forall_aemeasurable k
        · exact (hW_meas_base (φ k)).prodMk aemeasurable_const
      · filter_upwards [hac_sub, hrn_sub] with k h1 h2
        have hmod : Λ_mod k = Λ (φ k) h := by simp [Λ_mod, h1, h2]
        exact Subtype.ext (congrArg (Measure.map · (P (φ k) θ₀))
          (by funext ω; dsimp only [Function.comp_def]; rw [hmod]))
    refine tendstoInDistribution_withDensity_of_approx_density hJoint_exp
      (fun k ↦ hW_meas_loc h (φ k)) (fun _ _ ↦ Real.exp_nonneg _)
      (fun k ↦ by
        dsimp only [Λ_mod]; split_ifs with hk
        · exact (Measure.integrable_toReal_rnDeriv).congr hk.2
        · simp only [Real.exp_zero]; exact integrable_const 1)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hexp_int hexp_eq1
      (b := fun _ ↦ 0) tendsto_const_nhds ?_
    filter_upwards [hac_sub, hrn_sub] with k h1 h2 A hA
    have hmod : Λ_mod k = Λ (φ k) h := by simp [Λ_mod, h1, h2]
    have hint : ∫ ω in A, Real.exp (Λ (φ k) h ω) ∂(P (φ k) θ₀) =
        (P (φ k) (θ₀ + (r (φ k))⁻¹ • h)).real A := by
      rw [← Measure.setIntegral_toReal_rnDeriv h1 A]
      exact setIntegral_congr_ae hA (by filter_upwards [h2] with ω hω _ using hω.symm)
    simp [hmod, hint]
  have hshift_Qh : TendstoInDistribution
      (fun k ω ↦ W_seq (φ k) ω - J.toEuclideanLin h) atTop
      (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ p.1 - J.toEuclideanLin h)
      (fun k ↦ P (φ k) (θ₀ + (r (φ k))⁻¹ • h)) Q_h :=
    hW_Qh.continuous_comp (g := fun y : EuclideanSpace ℝ K₀ ↦ y - J.toEuclideanLin h)
      (continuous_id.sub continuous_const)
  have hReg_sub : TendstoInDistribution
      (fun k ω ↦ r (φ k) • (T (φ k) ω - ψ (θ₀ + (r (φ k))⁻¹ • h))) atTop
      (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀)
      (fun k ↦ P (φ k) (θ₀ + (r (φ k))⁻¹ • h)) M :=
    (hReg h).comp_tendsto hφ.tendsto_atTop
  have hReg_lin : TendstoInDistribution
      (fun k ω ↦ W_seq (φ k) ω - J.toEuclideanLin h) atTop
      (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀)
      (fun k ↦ P (φ k) (θ₀ + (r (φ k))⁻¹ • h)) M := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hReg_sub
      (fun k ↦ (hW_meas_loc h (φ k)).sub_const _) fun ε hε ↦ ?_
    have hdir_sub := (hψ_dir h).comp hφ.tendsto_atTop
    have hev := (Metric.tendsto_nhds.mp hdir_sub (ε / 2) (half_pos hε))
    refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
    dsimp only
    have hempty : {ω : Ω (φ k) | ε ≤ dist (W_seq (φ k) ω - J.toEuclideanLin h)
        (r (φ k) • (T (φ k) ω - ψ (θ₀ + (r (φ k))⁻¹ • h)))} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      simp only [mem_ofPred_eq] at hω
      have hd : dist (W_seq (φ k) ω - J.toEuclideanLin h)
          (r (φ k) • (T (φ k) ω - ψ (θ₀ + (r (φ k))⁻¹ • h))) =
          dist (r (φ k) • (ψ (θ₀ + (r (φ k))⁻¹ • h) - ψ θ₀)) (J.toEuclideanLin h) := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1; dsimp [W_seq]
        rw [smul_sub, smul_sub, smul_sub]
        abel
      rw [hd] at hω
      linarith [show dist (r (φ k) • (ψ (θ₀ + (r (φ k))⁻¹ • h) - ψ θ₀)) (J.toEuclideanLin h) <
        ε / 2 from hk]
    rw [hempty, measureReal_empty]
  have huniq := tendstoInDistribution_unique
    (fun k ω ↦ W_seq (φ k) ω - J.toEuclideanLin h) hshift_Qh hReg_lin
  simpa [Q_h, lin_h, Measure.map_id] using huniq

end ConvolutionHelpers

section HajekMain

variable {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype K₀] [DecidableEq K₀]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
  {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
  {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
  {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀} {J : Matrix K₀ I₀ ℝ}
  {T : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀} {M : Measure (EuclideanSpace ℝ K₀)}
  [IsProbabilityMeasure M]

/-- **Hájek–Le Cam Convolution Theorem, Part (1)** (directional-derivative form): in a sequential
LAN experiment with strictly positive definite Fisher information matrix `I₀_mat`, if `ψ` admits
directional expansion `r n • (ψ (θ₀ + (r n)⁻¹ • h) - ψ θ₀) → J h` for every `h` and `T` is
locally regular for `ψ` at `θ₀` with limiting law `M`, then there exists a unique Borel measure
`ν` on `EuclideanSpace ℝ K₀` (which is a probability measure) such that:
1. `M = (multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).conv ν`, and
2. `(optimalInfluenceScore J I₀_mat Δ n ω, hajekResidualSeq r ψ θ₀ T J I₀_mat Δ n ω)` converges
   jointly in distribution under `P n θ₀` along `atTop` to the independent product measure
   `(multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).prod ν`. -/
theorem existsUnique_hajek_convolution
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hψ_dir : ∀ h : EuclideanSpace ℝ I₀,
      Tendsto (fun n ↦ r n • (ψ (θ₀ + (r n)⁻¹ • h) - ψ θ₀)) atTop (𝓝 (J.toEuclideanLin h)))
    (hReg : IsLocallyRegularEstimator atTop P θ₀ r ψ T M) :
    ∃! ν : Measure (EuclideanSpace ℝ K₀),
      ∃ hν_prob : IsProbabilityMeasure ν,
        M = (multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).conv ν ∧
        (let _ := hν_prob
        TendstoInDistribution
          (fun n ω ↦ (optimalInfluenceScore J I₀_mat Δ n ω,
            hajekResidualSeq r ψ θ₀ T J I₀_mat Δ n ω))
          atTop (id : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ →
            EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀)
          (fun n ↦ P n θ₀)
          ((multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).prod ν)) := by
  let S_eff : Matrix K₀ K₀ ℝ := J * I₀_mat⁻¹ * J.transpose
  have hSeff_psd : S_eff.PosSemidef := posSemidef_mul_mul_transpose hI₀.inv.posSemidef J
  let W_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ K₀ := fun n ω ↦ r n • (T n ω - ψ θ₀)
  have hW_base : TendstoInDistribution W_seq atTop
      (id : EuclideanSpace ℝ K₀ → EuclideanSpace ℝ K₀) (fun n ↦ P n θ₀) M := by
    simpa [W_seq] using hReg 0
  have hTight : IsTightMeasureSet
      (Set.range fun n ↦ (P n θ₀).map (fun ω ↦ (W_seq n ω, Δ n ω))) :=
    isTightMeasureSet_range_prodMk_of_tendstoInDistribution hW_base hLAN.tendstoInDistribution_id
  have hWΔ_prob (n : ℕ) :
      IsProbabilityMeasure ((P n θ₀).map (fun ω ↦ (W_seq n ω, Δ n ω))) :=
    (Measure.isProbabilityMeasure_map_iff
      ((hW_base.forall_aemeasurable n).prodMk (hLAN.aemeasurable_score_base n))).mpr inferInstance
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀) := fun n ↦
    ⟨(P n θ₀).map (fun ω ↦ (W_seq n ω, Δ n ω)), hWΔ_prob n⟩
  have hcomp : IsCompact (closure (Set.range μs)) := by
    refine isCompact_closure_of_isTightMeasureSet (hTight.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
  obtain ⟨μ₀, -, φ₀, hφ₀, hμ₀_lim⟩ :=
    hcomp.isSeqCompact fun n ↦ subset_closure (mem_range_self n)
  let U_map : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀ :=
    fun p ↦ p.1 - (J * I₀_mat⁻¹).toEuclideanLin p.2
  have hU_cont : Continuous U_map :=
    continuous_fst.sub ((J * I₀_mat⁻¹).toEuclideanLin.toContinuousLinearMap.continuous.comp
      continuous_snd)
  let ν : Measure (EuclideanSpace ℝ K₀) :=
    (μ₀ : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)).map U_map
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hU_cont.measurable.aemeasurable).mpr inferInstance
  have hU_cf_any : ∀ (φ : ℕ → ℕ)
      (μ_sub : ProbabilityMeasure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)),
      StrictMono φ → Tendsto (μs ∘ φ) atTop (𝓝 μ_sub) →
      (∀ t s, ∫ p, cexp ((⟪U_map p, t⟫ : ℂ) * I + (⟪p.2, s⟫ : ℂ) * I)
        ∂(μ_sub : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)) =
        (charFun M t * cexp ((⟪t, S_eff.toEuclideanLin t⟫ : ℂ) / 2)) *
          cexp (-((⟪s, I₀_mat.toEuclideanLin s⟫ : ℂ) / 2))) ∧
      ∀ t : EuclideanSpace ℝ K₀,
        charFun ((μ_sub : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)).map U_map) t =
          charFun M t * cexp ((⟪t, S_eff.toEuclideanLin t⟫ : ℂ) / 2) := by
    intro φ μ_sub hφ hlim
    let μ_raw : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀) := μ_sub
    obtain ⟨hΔ_sub, htilt_sub⟩ := subseq_tilted_limit_eq_M hLAN hψ_dir hReg hφ hlim
    have hcf := hajek_joint_charFun_of_tilted_invariance
      μ_raw hI₀ J M hΔ_sub htilt_sub
    refine ⟨hcf, fun t ↦ ?_⟩
    have h0 := hcf t 0
    simp only [inner_zero_right, map_zero, ofReal_zero, zero_mul, add_zero, neg_zero, zero_div,
      Complex.exp_zero, mul_one] at h0
    rw [charFun_apply, integral_map hU_cont.measurable.aemeasurable (by fun_prop)]
    exact h0
  have hν_cf : ∀ t : EuclideanSpace ℝ K₀,
      charFun ν t = charFun M t * cexp ((⟪t, S_eff.toEuclideanLin t⟫ : ℂ) / 2) :=
    (hU_cf_any φ₀ μ₀ hφ₀ hμ₀_lim).2
  have hM_conv : M = (multivariateGaussian 0 S_eff).conv ν := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_conv, charFun_multivariateGaussian hSeff_psd t, hν_cf t,
      inner_zero_right, ofReal_zero, zero_mul, zero_sub,
      ← Matrix.inner_toEuclideanCLM S_eff t t, Matrix.toEuclideanCLM_apply,
      mul_comm (cexp _) (charFun M t * _), mul_assoc, ← Complex.exp_add]
    simp
  let Φ_inv : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ →
      EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ :=
    fun q ↦ (q.1 + (J * I₀_mat⁻¹).toEuclideanLin q.2, q.2)
  have hΦ_inv_cont : Continuous Φ_inv :=
    (continuous_fst.add
      ((J * I₀_mat⁻¹).toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd)).prodMk
      continuous_snd
  let μ_target : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀) :=
    (ν.prod (multivariateGaussian 0 I₀_mat)).map Φ_inv
  have hμ_target_prob : IsProbabilityMeasure μ_target :=
    (Measure.isProbabilityMeasure_map_iff hΦ_inv_cont.measurable.aemeasurable).mpr inferInstance
  have hsub_eq : ∀ (φ : ℕ → ℕ)
      (μ_sub : ProbabilityMeasure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)),
      StrictMono φ → Tendsto (μs ∘ φ) atTop (𝓝 μ_sub) →
      (μ_sub : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)) = μ_target := by
    intro φ μ_sub hφ hlim
    let μ_raw : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀) := μ_sub
    have hcf := (hU_cf_any φ μ_sub hφ hlim).1
    let Φ_fwd : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ →
        EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ := fun p ↦ (U_map p, p.2)
    have hΦ_fwd_cont : Continuous Φ_fwd := hU_cont.prodMk continuous_snd
    have hprod_eq : μ_raw.map Φ_fwd = ν.prod (multivariateGaussian 0 I₀_mat) := by
      have _ : IsFiniteMeasure (μ_raw.map Φ_fwd) :=
        (Measure.isFiniteMeasure_map_iff hΦ_fwd_cont.measurable.aemeasurable).mpr inferInstance
      refine charFun_eq_prod_iff.mp fun q ↦ ?_
      rw [← MeasurableEquiv.coe_toLp,
        AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.toLp 2 _).measurable.aemeasurable
        hΦ_fwd_cont.measurable.aemeasurable, charFun_apply,
        integral_map (by fun_prop) (by fun_prop)]
      have hlhs : ∫ x, cexp ((⟪((MeasurableEquiv.toLp 2 _) ∘ Φ_fwd) x, q⟫ : ℂ) * I) ∂μ_raw =
          ∫ p, cexp ((⟪U_map p, q.ofLp.1⟫ : ℂ) * I + (⟪p.2, q.ofLp.2⟫ : ℂ) * I) ∂μ_raw :=
        integral_congr_ae (ae_of_all _ fun p ↦ by
          dsimp only [Function.comp_def, MeasurableEquiv.coe_toLp, Φ_fwd]
          congr 1; simp [prod_inner_apply, add_mul])
      rw [hlhs, hcf q.ofLp.1 q.ofLp.2, ← hν_cf q.ofLp.1,
        charFun_multivariateGaussian hI₀.posSemidef q.ofLp.2,
        inner_zero_right, ofReal_zero, zero_mul, zero_sub,
        ← Matrix.inner_toEuclideanCLM I₀_mat q.ofLp.2 q.ofLp.2, Matrix.toEuclideanCLM_apply]
    calc μ_raw
      _ = μ_raw.map id := Measure.map_id.symm
      _ = μ_raw.map (Φ_inv ∘ Φ_fwd) := by
        congr 1; ext p <;> simp [Φ_inv, Φ_fwd, U_map]
      _ = (μ_raw.map Φ_fwd).map Φ_inv :=
        (AEMeasurable.map_map_of_aemeasurable hΦ_inv_cont.measurable.aemeasurable
          hΦ_fwd_cont.measurable.aemeasurable).symm
      _ = μ_target := by rw [hprod_eq]
  have hJoint_WΔ : TendstoInDistribution (fun n ω ↦ (W_seq n ω, Δ n ω)) atTop
      (id : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀)
      (fun n ↦ P n θ₀) μ_target := by
    refine tendstoInDistribution_of_isTightMeasureSet_of_subseq
      (fun n ↦ (hW_base.forall_aemeasurable n).prodMk (hLAN.aemeasurable_score_base n))
      aemeasurable_id hTight fun φ μ_sub hφ hlim ↦ ?_
    rw [Measure.map_id]
    exact hsub_eq φ μ_sub hφ hlim
  let L_opt : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀ := (J * I₀_mat⁻¹).toEuclideanLin
  have hL_cont : Continuous L_opt :=
    (J * I₀_mat⁻¹).toEuclideanLin.toContinuousLinearMap.continuous
  let Ψ_pair : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ →
      EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ :=
    fun p ↦ (L_opt p.2, U_map p)
  have hΨ_cont : Continuous Ψ_pair := (hL_cont.comp continuous_snd).prodMk hU_cont
  have hΨ_dist := hJoint_WΔ.continuous_comp hΨ_cont
  have htarget_map : μ_target.map Ψ_pair = (multivariateGaussian 0 S_eff).prod ν := by
    dsimp only [μ_target]
    rw [AEMeasurable.map_map_of_aemeasurable hΨ_cont.measurable.aemeasurable
      hΦ_inv_cont.measurable.aemeasurable]
    have hcomp_eq : Ψ_pair ∘ Φ_inv = fun q : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦
        (L_opt q.2, q.1) := by
      ext q <;> simp [Ψ_pair, Φ_inv, U_map, L_opt]
    rw [hcomp_eq]
    have hswap_eq : (fun q : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ (L_opt q.2, q.1)) =
        Prod.swap ∘ (Prod.map id L_opt) := by ext q <;> rfl
    rw [hswap_eq, ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
      (measurable_id.prodMap hL_cont.measurable).aemeasurable,
      ← Measure.map_prod_map _ _ measurable_id hL_cont.measurable,
      Measure.map_id, Measure.prod_swap]
    have hL_gauss : (multivariateGaussian 0 I₀_mat).map L_opt = multivariateGaussian 0 S_eff := by
      have h1 := TauCeti.Probability.map_affine_multivariateGaussian
        0 hI₀.posSemidef (J * I₀_mat⁻¹) 0
      have hcov : (J * I₀_mat⁻¹) * I₀_mat * (J * I₀_mat⁻¹).transpose = S_eff := by
        have hIinv_symm : I₀_mat⁻¹.transpose = I₀_mat⁻¹ := by
          simpa [Matrix.isHermitian_iff_isSymm] using hI₀.inv.isHermitian.eq
        have hinv_mul : I₀_mat⁻¹ * I₀_mat = 1 :=
          nonsing_inv_mul I₀_mat (isUnit_iff_ne_zero.mpr hI₀.det_pos.ne')
        calc (J * I₀_mat⁻¹) * I₀_mat * (J * I₀_mat⁻¹).transpose
          _ = J * (I₀_mat⁻¹ * I₀_mat) * (I₀_mat⁻¹ * J.transpose) := by
            rw [Matrix.mul_assoc J I₀_mat⁻¹ I₀_mat, Matrix.transpose_mul, hIinv_symm]
          _ = S_eff := by rw [hinv_mul, Matrix.mul_one, ← Matrix.mul_assoc]
      have hfun : (fun x ↦ (J * I₀_mat⁻¹).toEuclideanLin x + 0) = L_opt := by
        funext x; exact add_zero _
      rw [hfun, map_zero, add_zero, hcov] at h1
      exact h1
    rw [hL_gauss]
  have hSU_dist : TendstoInDistribution
      (fun n ω ↦ (optimalInfluenceScore J I₀_mat Δ n ω,
        hajekResidualSeq r ψ θ₀ T J I₀_mat Δ n ω))
      atTop (id : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ →
        EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀)
      (fun n ↦ P n θ₀) ((multivariateGaussian 0 S_eff).prod ν) := by
    have hpm : (μ_target.map (Ψ_pair ∘ id)).toProbabilityMeasure =
        (((multivariateGaussian 0 S_eff).prod ν).map id).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective
        (by simpa [Function.comp_id, Measure.map_id] using htarget_map)
    exact ⟨hΨ_dist.forall_aemeasurable, aemeasurable_id, hpm ▸ hΨ_dist.tendsto⟩
  refine ⟨ν, ⟨hν_prob, hM_conv, hSU_dist⟩, ?_⟩
  rintro ν' ⟨hν'_prob, hM_conv', -⟩
  exact conv_multivariateGaussian_injective S_eff (hM_conv'.symm.trans hM_conv)

/-- Fréchet-derivative corollary of `ProbabilityTheory.existsUnique_hajek_convolution` when
`HasFDerivAt ψ (LinearMap.toContinuousLinearMap J.toEuclideanLin) θ₀`. -/
theorem existsUnique_hajek_convolution_of_hasFDerivAt
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hψ : HasFDerivAt ψ (LinearMap.toContinuousLinearMap J.toEuclideanLin) θ₀)
    (hReg : IsLocallyRegularEstimator atTop P θ₀ r ψ T M) :
    ∃! ν : Measure (EuclideanSpace ℝ K₀),
      ∃ hν_prob : IsProbabilityMeasure ν,
        M = (multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).conv ν ∧
        (let _ := hν_prob
        TendstoInDistribution
          (fun n ω ↦ (optimalInfluenceScore J I₀_mat Δ n ω,
            hajekResidualSeq r ψ θ₀ T J I₀_mat Δ n ω))
          atTop (id : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀ →
            EuclideanSpace ℝ K₀ × EuclideanSpace ℝ K₀)
          (fun n ↦ P n θ₀)
          ((multivariateGaussian 0 (J * I₀_mat⁻¹ * J.transpose)).prod ν)) :=
  existsUnique_hajek_convolution hLAN hI₀
    (tendsto_directional_of_hasFDerivAt hLAN.tendsto_rate hψ) hReg

end HajekMain

end ProbabilityTheory

end
