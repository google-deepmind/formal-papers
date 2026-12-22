module

public import PaperLib.Statistics.Asymptotic.HajekConvolution.BowlShaped
public import PaperLib.Statistics.Asymptotic.HajekConvolution.MinimaxApproximation
public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The Le Cam–Hájek Local Asymptotic Minimax Theorem

This module proves the Le Cam–Hájek local asymptotic minimax lower bound for bowl-shaped loss
functions (`ProbabilityTheory.localAsymptoticMinimax_min_bowlShaped`,
`ProbabilityTheory.localAsymptoticMinimax_bowlShaped`) and their quadratic-loss trace
specializations (`ProbabilityTheory.localAsymptoticMinimax_sq_trace`), together with a
Gaussian-shift attainment witness (`ProbabilityTheory.exists_localAsymptoticMinimax_witness`) and
an asymmetric loss sharpness counterexample
(`ProbabilityTheory.not_isBowlShaped_unsymmetric_witness`).

## Main declarations

* `ProbabilityTheory.localAsymptoticMinimax_min_bowlShaped`,
  `ProbabilityTheory.localAsymptoticMinimax_min_bowlShaped_tendsto`: truncated Le Cam–Hájek local
  asymptotic minimax lower bounds for bowl-shaped loss functions.
* `ProbabilityTheory.localAsymptoticMinimax_bowlShaped`,
  `ProbabilityTheory.localAsymptoticMinimax_bowlShaped_tendsto`: untruncated `ℝ≥0∞` Le Cam–Hájek
  local asymptotic minimax lower bounds.
* `ProbabilityTheory.localAsymptoticMinimax_min_sq_trace`,
  `ProbabilityTheory.localAsymptoticMinimax_sq_trace`,
  `ProbabilityTheory.localAsymptoticMinimax_sq_trace_liminf`,
  `ProbabilityTheory.localAsymptoticMinimax_sq_trace_real`: quadratic-loss trace lower bounds.
* `ProbabilityTheory.exists_localAsymptoticMinimax_witness`,
  `ProbabilityTheory.not_isBowlShaped_unsymmetric_witness`: `[Nontrivial]` Gaussian-shift
  attainment witness and asymmetric loss sharpness counterexample.

## References

* Frederic J. N. Jorgensen, Steven G. Johnson, *Fundamental Bounds and Efficient Estimation for
  Dead-Time-Constrained Event Detection, with Application to Single-Photon Lidar*,
  arXiv:2605.23210 (2026) (source licensed under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

open TauCeti.Probability (multivariateGaussianPDF multivariateGaussianPDFReal
  multivariateGaussian_eq_withDensity multivariateGaussianPDF_def multivariateGaussianPDFReal_def
  multivariateGaussianPDFReal_pos multivariateGaussianPDFReal_nonneg
  measurable_multivariateGaussianPDF)

section LocalMinimaxMain

private lemma integrable_min_bowlShaped_shift {I₀ Ω : Type*} [Finite I₀]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → EuclideanSpace ℝ I₀} (hT : AEMeasurable T μ)
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    (r : ℝ) (θ : EuclideanSpace ℝ I₀) :
    Integrable (fun ω ↦ min b (W (r • (T ω - θ)))) μ := by
  let _ := Fintype.ofFinite I₀
  exact Integrable.of_bound
    ((measurable_const.min hW.measurable).comp_aemeasurable
      ((hT.sub_const θ).const_smul r)).aestronglyMeasurable
    b (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min hb (hW.nonneg _))]
      exact min_le_left _ _)

private lemma integral_min_bowlShaped_shift_le {I₀ Ω : Type*} [Finite I₀]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → EuclideanSpace ℝ I₀} (hT : AEMeasurable T μ)
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    (r : ℝ) (θ : EuclideanSpace ℝ I₀) :
    ∫ ω, min b (W (r • (T ω - θ))) ∂μ ≤ b :=
  calc ∫ ω, min b (W (r • (T ω - θ))) ∂μ
      ≤ ∫ _, b ∂μ :=
        integral_mono (integrable_min_bowlShaped_shift μ hT hW hb r θ)
          (integrable_const b) fun _ ↦ min_le_left _ _
    _ = b := by simp

private lemma bddAbove_closedBall_min_bowlShaped {I₀ Ω : Type*} [Fintype I₀]
    [MeasurableSpace Ω] {P : EuclideanSpace ℝ I₀ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → EuclideanSpace ℝ I₀} (hT : ∀ θ, AEMeasurable T (P θ))
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    (r : ℝ) (θ₀ : EuclideanSpace ℝ I₀) (c : ℝ) :
    BddAbove ((fun h ↦ ∫ ω, min b (W (r • (T ω - (θ₀ + r⁻¹ • h))))
      ∂(P (θ₀ + r⁻¹ • h))) '' Metric.closedBall 0 c) :=
  ⟨b, by
    rintro _ ⟨h', _, rfl⟩
    exact integral_min_bowlShaped_shift_le (P _) (hT _) hW hb r _⟩

private lemma sSup_closedBall_min_bowlShaped_le {I₀ Ω : Type*} [Fintype I₀]
    [MeasurableSpace Ω] {P : EuclideanSpace ℝ I₀ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → EuclideanSpace ℝ I₀} (hT : ∀ θ, AEMeasurable T (P θ))
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    (r : ℝ) (θ₀ : EuclideanSpace ℝ I₀) (c : ℝ) :
    sSup ((fun h ↦ ∫ ω, min b (W (r • (T ω - (θ₀ + r⁻¹ • h))))
      ∂(P (θ₀ + r⁻¹ • h))) '' Metric.closedBall 0 c) ≤ b := by
  by_cases hc : 0 ≤ c
  · exact csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self hc, rfl⟩⟩ (by
      rintro _ ⟨h', _, rfl⟩
      exact integral_min_bowlShaped_shift_le (P _) (hT _) hW hb r _)
  · simpa [Metric.closedBall_eq_empty.mpr (not_le.mp hc)] using hb

private lemma sSup_closedBall_min_bowlShaped_nonneg {I₀ Ω : Type*} [Fintype I₀]
    [MeasurableSpace Ω] {P : EuclideanSpace ℝ I₀ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → EuclideanSpace ℝ I₀} (hT : ∀ θ, AEMeasurable T (P θ))
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    (r : ℝ) (θ₀ : EuclideanSpace ℝ I₀) (c : ℝ) :
    0 ≤ sSup ((fun h ↦ ∫ ω, min b (W (r • (T ω - (θ₀ + r⁻¹ • h))))
      ∂(P (θ₀ + r⁻¹ • h))) '' Metric.closedBall 0 c) := by
  by_cases hc : 0 ≤ c
  · exact le_csSup_of_le (bddAbove_closedBall_min_bowlShaped hT hW hb r θ₀ c)
      ⟨0, Metric.mem_closedBall_self hc, rfl⟩ (integral_nonneg fun _ ↦ le_min hb (hW.nonneg _))
  · simp [Metric.closedBall_eq_empty.mpr (not_le.mp hc)]

private lemma liminf_sSup_closedBall_min_bowlShaped_le {I₀ : Type*} [Fintype I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀} (hT : ∀ n θ, AEMeasurable (T n) (P n θ))
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    (r : ℕ → ℝ) (θ₀ : EuclideanSpace ℝ I₀) (c : ℝ) :
    Filter.liminf (fun n ↦ sSup ((fun h ↦ ∫ ω, min b (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
      ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop ≤ b := by
  refine Filter.liminf_le_of_le
    (Filter.isBoundedUnder_of ⟨0, fun n ↦
      sSup_closedBall_min_bowlShaped_nonneg (hT n) hW hb (r n) θ₀ c⟩) fun a₀ ha₀ ↦ ?_
  obtain ⟨n, hn⟩ := (ha₀.and (Eventually.of_forall fun n ↦
    sSup_closedBall_min_bowlShaped_le (hT n) hW hb (r n) θ₀ c)).exists
  exact hn.1.trans hn.2

private noncomputable def lamE {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (I₀_mat : Matrix I₀ I₀ ℝ) (h z : EuclideanSpace ℝ I₀) : ℝ :=
  Real.exp (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2)

private lemma lam_g_cap_exists {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {I₀_mat : Matrix I₀ I₀ ℝ} (hI₀ : I₀_mat.PosDef) (hI₀_ne : Nonempty I₀)
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b ε : ℝ}
    (hb_pos : 0 < b) (hε : 0 < ε) :
    ∃ (c M_cap : ℝ) (N : ℕ)
      (h_pt : (I₀ → Fin N) → EuclideanSpace ℝ I₀) (w : (I₀ → Fin N) → ℝ)
      (Φ : EuclideanSpace ℝ I₀ → ℝ) (g_cap : EuclideanSpace ℝ I₀ →ᵇ ℝ),
      0 < c ∧ 0 < M_cap ∧
      (∀ j, h_pt j ∈ Metric.closedBall (0 : EuclideanSpace ℝ I₀) c) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j ≤ 1) ∧
      (∀ u, 0 ≤ Φ u) ∧ (∀ u, Φ u ≤ min b (W u)) ∧ Continuous Φ ∧
      (∀ z, 0 ≤ g_cap z) ∧ (∀ z, g_cap z ≤ M_cap) ∧
      (∀ u z, g_cap z ≤ min M_cap
        (∑ j, w j * Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z)) ∧
      ∫ z, min b (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) - 5 * (ε / 7) ≤
        ∫ z, g_cap z ∂(multivariateGaussian 0 I₀_mat) := by
  have hd_pos : 0 < (Fintype.card I₀ : ℝ) := by exact_mod_cast Fintype.card_pos
  let γ := multivariateGaussian 0 I₀_mat
  let L_opt := ∫ z, min b (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹)
  obtain ⟨τ, hτ, hτ_le⟩ := exists_tau_bowl_min_le hI₀ hW hb_pos (ε / 7) (by positivity)
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  obtain ⟨_, hV, hQ⟩ := lamTilt_posDef hI₀ hτ_pos
  let prior_τ := multivariateGaussian 0 (lamPriorCov I₀ τ)
  let γ_V := multivariateGaussian 0 (lamPostCov I₀_mat τ)
  let γ_Q := multivariateGaussian 0 (lamMargCov I₀_mat τ)
  let M : ℕ := Nat.floor (7 * b / ε) + 1
  have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_eta : b / (M : ℝ) < ε / 7 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hlt : 7 * b / ε < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hε] at hlt; linarith
  obtain ⟨δ, hδ, hδ_le⟩ := exists_delta_bowlStepApprox_integral γ_V hW hb_pos hM hM_eta
  let Φ := bowlStepApprox W b M δ
  have hΦ_nn (u) : 0 ≤ Φ u := bowlStepApprox_nonneg hb_pos.le hδ u
  have hΦ_min (u) : Φ u ≤ min b (W u) := bowlStepApprox_le_min hW.nonneg hb_pos hM hδ u
  have hΦ_le_b (u) : Φ u ≤ b := (hΦ_min u).trans (min_le_left _ _)
  have hΦ_cont : Continuous Φ := bowlStepApprox_continuous W hb_pos.le hM hδ
  have hMz_lim : Tendsto (fun k : ℕ ↦ γ_Q.real (Metric.closedBall (0 : EuclideanSpace ℝ I₀)
      ((k : ℝ) + 1))ᶜ) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := γ_Q)
      (s := fun k : ℕ ↦ (Metric.closedBall (0 : EuclideanSpace ℝ I₀) ((k : ℝ) + 1))ᶜ)
      (fun k ↦ measurableSet_closedBall.compl.nullMeasurableSet)
      (fun k₁ k₂ hk _ hm1 hm2 ↦ hm1 (Metric.closedBall_subset_closedBall (by gcongr) hm2))
      ⟨0, measure_ne_top _ _⟩
    have hempty : ⋂ k : ℕ, (Metric.closedBall (0 : EuclideanSpace ℝ I₀) ((k : ℝ) + 1))ᶜ = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
      exact mem_iInter.mp hz k (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
    rw [hempty, measure_empty] at hlim
    refine ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim).congr
      fun k ↦ (measureReal_def _ _).symm
  obtain ⟨k_z, hk_z⟩ := (Metric.tendsto_nhds.mp hMz_lim (ε / (7 * b)) (by positivity)).exists
  let M_z : ℝ := (k_z : ℝ) + 1
  have hMz_tail : γ_Q.real (Metric.closedBall 0 M_z)ᶜ ≤ ε / (7 * b) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk_z; exact hk_z.le
  obtain ⟨k_R, hk_R⟩ := (Metric.tendsto_nhds.mp (tendsto_measureReal_lamCube_compl prior_τ)
    (ε / (7 * b)) (by positivity)).exists
  let R : ℝ := (k_R : ℝ) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_tail : prior_τ.real (lamCube I₀ R)ᶜ ≤ ε / (7 * b) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk_R; exact hk_R.le
  let c : ℝ := √(Fintype.card I₀ : ℝ) * R
  have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr hd_pos) hR_pos
  let C_I : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat‖
  let K_grid : ℝ := ((b / δ) * Real.exp (c * M_z) +
    b * Real.exp (c * M_z) * (M_z + C_I * c)) * (√(Fintype.card I₀ : ℝ) * (2 * R))
  obtain ⟨N0, hN0⟩ := exists_nat_gt (7 * K_grid / ε)
  let N : ℕ := max 1 N0
  have hN : 1 ≤ N := le_max_left 1 N0
  have hgrid_err : K_grid / (N : ℝ) ≤ ε / 7 := by
    rcases le_or_gt K_grid 0 with hK | hK
    · exact (div_nonpos_of_nonpos_of_nonneg hK (Nat.cast_nonneg _)).trans (by positivity)
    · have hlt : 7 * K_grid / ε < (N : ℝ) := hN0.trans_le (by exact_mod_cast le_max_right 1 N0)
      rw [div_lt_iff₀ hε] at hlt
      rw [div_le_div_iff₀ (by exact_mod_cast hN) (by norm_num)]; linarith
  obtain ⟨hQ_meas, hQ_disj, hQ_union, hQ_ctr, hQ_diam⟩ := lamSubCube_partition (I₀ := I₀) hR_pos hN
  let J := I₀ → Fin N
  let h_pt : J → EuclideanSpace ℝ I₀ := lamSubCubeCenter R N
  let w : J → ℝ := fun j ↦ prior_τ.real (lamSubCube R N j)
  have hw_nn (j : J) : 0 ≤ w j := measureReal_nonneg
  have hw_sum : ∑ j : J, w j = prior_τ.real (lamCube I₀ R) := by
    have h_eq : (⋃ j : J, lamSubCube R N j) =
        ⋃ j ∈ (Finset.univ : Finset J), lamSubCube R N j := by simp
    rw [← hQ_union, h_eq]
    simpa [w] using (measureReal_biUnion_finset (μ := prior_τ) (s := Finset.univ)
      (fun j₁ _ j₂ _ h ↦ hQ_disj h) (fun j _ ↦ hQ_meas j)).symm
  have hw_sum_le : ∑ j : J, w j ≤ 1 := by rw [hw_sum]; exact measureReal_le_one
  have hh_cube (j : J) : h_pt j ∈ lamCube I₀ R := by
    rw [← hQ_union]; exact mem_iUnion.mpr ⟨j, hQ_ctr j⟩
  have hh_ball (j : J) : h_pt j ∈ Metric.closedBall 0 c :=
    lamCube_subset_closedBall hR_pos.le (hh_cube j)
  have hh_norm (j : J) : ‖h_pt j‖ ≤ c := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hh_ball j
  let M_cap : ℝ := b * Real.exp (c * M_z) + 1
  have hM_cap_pos : 0 < M_cap := by dsimp [M_cap]; positivity
  have hI_nn (x : EuclideanSpace ℝ I₀) : 0 ≤ ⟪x, I₀_mat.toEuclideanLin x⟫ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
    exact hI₀.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hI_symm : I₀_mat.transpose = I₀_mat := by
    simpa [Matrix.isHermitian_iff_isSymm] using hI₀.isHermitian.eq
  let g_raw : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀ → ℝ := fun u z ↦
    min M_cap (∑ j : J, w j * Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z)
  let g_cap_fn : EuclideanSpace ℝ I₀ → ℝ := fun z ↦ sInf ((fun u ↦ g_raw u z) '' Set.univ)
  have hg_raw_nn (u z) : 0 ≤ g_raw u z := le_min hM_cap_pos.le
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hw_nn j) (hΦ_nn _)) (Real.exp_pos _).le)
  have hg_cap_nn (z) : 0 ≤ g_cap_fn z :=
    le_csInf ⟨_, 0, mem_univ _, rfl⟩ fun _ ⟨u, _, hy⟩ ↦ hy ▸ hg_raw_nn u z
  have hg_cap_le (z) : g_cap_fn z ≤ M_cap :=
    have hle : g_cap_fn z ≤ g_raw 0 z :=
      csInf_le ⟨0, fun _ ⟨u, _, hy⟩ ↦ hy ▸ hg_raw_nn u z⟩ ⟨0, mem_univ _, rfl⟩
    hle.trans (min_le_left _ _)
  have hg_cap_cont : Continuous g_cap_fn := by
    refine continuous_iff_continuousAt.mpr fun z₀ ↦ Metric.continuousAt_iff.mpr fun η hη ↦ ?_
    let S_diff : EuclideanSpace ℝ I₀ → ℝ :=
      fun z ↦ ∑ j : J, w j * b * |lamE I₀_mat (h_pt j) z - lamE I₀_mat (h_pt j) z₀|
    have hS_cont : Continuous S_diff := by dsimp only [S_diff, lamE]; fun_prop
    obtain ⟨δz, hδz, hδz_lt⟩ := Metric.continuousAt_iff.mp hS_cont.continuousAt η hη
    refine ⟨δz, hδz, fun {z} hz ↦ ?_⟩
    have hS_lt : S_diff z < η := by
      simpa [S_diff, Real.dist_eq, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hw_nn j) hb_pos.le) (abs_nonneg _))] using hδz_lt hz
    have hraw_diff (u : EuclideanSpace ℝ I₀) : |g_raw u z - g_raw u z₀| ≤ S_diff z := by
      have hmin (x y : ℝ) : |min M_cap x - min M_cap y| ≤ |x - y| := by
        rcases le_total M_cap x with hx | hx <;> rcases le_total M_cap y with hy | hy
        · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
        · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hy)]
          exact (sub_le_sub_right hx y).trans (le_abs_self _)
        · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
          linarith [neg_le_abs (x - y)]
        · rw [min_eq_right hx, min_eq_right hy]
      refine (hmin _ _).trans ?_; rw [← Finset.sum_sub_distrib]
      calc |∑ j : J, (w j * Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z -
            w j * Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z₀)|
        _ = |∑ j : J, w j * Φ (u - h_pt j) *
            (lamE I₀_mat (h_pt j) z - lamE I₀_mat (h_pt j) z₀)| := by
          simp_rw [← mul_sub]
        _ ≤ ∑ j : J, |w j * Φ (u - h_pt j) *
            (lamE I₀_mat (h_pt j) z - lamE I₀_mat (h_pt j) z₀)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ S_diff z := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hw_nn j) (hΦ_nn _))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hΦ_le_b _) (hw_nn j)) (abs_nonneg _)
    have hbd (a : EuclideanSpace ℝ I₀) : BddBelow ((fun u ↦ g_raw u a) '' Set.univ) :=
      ⟨0, fun _ ⟨u, _, hy⟩ ↦ hy ▸ hg_raw_nn u a⟩
    have h1 : g_cap_fn z - S_diff z ≤ g_cap_fn z₀ := by
      refine le_csInf ⟨_, 0, mem_univ _, rfl⟩ fun _ ⟨u, _, hy⟩ ↦ ?_
      rw [← hy]
      have hinf : g_cap_fn z ≤ g_raw u z := csInf_le (hbd z) ⟨u, mem_univ _, rfl⟩
      have hhi := (abs_le.mp (hraw_diff u)).2
      change g_cap_fn z - S_diff z ≤ g_raw u z₀
      linarith only [hinf, hhi]
    have h2 : g_cap_fn z₀ - S_diff z ≤ g_cap_fn z := by
      refine le_csInf ⟨_, 0, mem_univ _, rfl⟩ fun _ ⟨u, _, hy⟩ ↦ ?_
      rw [← hy]
      have hinf : g_cap_fn z₀ ≤ g_raw u z₀ := csInf_le (hbd z₀) ⟨u, mem_univ _, rfl⟩
      have hlow := (abs_le.mp (hraw_diff u)).1
      change g_cap_fn z₀ - S_diff z ≤ g_raw u z
      linarith only [hinf, hlow]
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩).trans_lt hS_lt
  let g_cap : EuclideanSpace ℝ I₀ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g_cap_fn hg_cap_cont M_cap fun z ↦ by
      rw [Real.norm_of_nonneg (hg_cap_nn z)]; exact hg_cap_le z
  have hg_le_min (u z : EuclideanSpace ℝ I₀) : g_cap z ≤ g_raw u z :=
    csInf_le ⟨0, fun _ ⟨u', _, hy⟩ ↦ hy ▸ hg_raw_nn u' z⟩ ⟨u, mem_univ _, rfl⟩
  have hgrid_pt (u z : EuclideanSpace ℝ I₀) (hz : z ∈ Metric.closedBall 0 M_z) :
      (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
          multivariateGaussianPDFReal 0 I₀_mat z) * (∫ h, Φ h ∂γ_V) -
        b * (∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h z ∂prior_τ) - ε / 7 ≤ g_raw u z := by
    have hz_norm : ‖z‖ ≤ M_z := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hE_le {h : EuclideanSpace ℝ I₀} (hh : h ∈ lamCube I₀ R) :
        lamE I₀_mat h z ≤ Real.exp (c * M_z) := by
      refine Real.exp_le_exp.mpr ?_
      have hh_n : ‖h‖ ≤ c := by
        simpa [Metric.mem_closedBall, dist_zero_right] using lamCube_subset_closedBall hR_pos.le hh
      calc ⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2 ≤ ‖h‖ * ‖z‖ := by
            linarith [real_inner_le_norm h z, hI_nn h]
        _ ≤ c * M_z := mul_le_mul hh_n hz_norm (norm_nonneg z) hc_pos.le
    have hsum_le_cap : ∑ j : J, w j * Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z ≤ M_cap := by
      calc ∑ j : J, w j * Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z
        _ ≤ ∑ j : J, w j * (b * Real.exp (c * M_z)) := Finset.sum_le_sum fun j _ ↦ by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hΦ_le_b _) (hE_le (hh_cube j)) (Real.exp_pos _).le hb_pos.le) (hw_nn j)
        _ = (∑ j : J, w j) * (b * Real.exp (c * M_z)) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (b * Real.exp (c * M_z)) := mul_le_mul_of_nonneg_right hw_sum_le (by positivity)
        _ ≤ M_cap := by dsimp [M_cap]; linarith
    dsimp only [g_raw]; rw [min_eq_right hsum_le_cap]
    have hint_E : Integrable (fun h ↦ Φ (u - h) * lamE I₀_mat h z) prior_τ :=
      (anderson_tilted_gaussian_le hI₀ hW hb_pos hM hδ hτ u z).1
    have hcell (j : J) :
        ∫ h in lamSubCube R N j, Φ (u - h) * lamE I₀_mat h z ∂prior_τ -
          w j * (K_grid / (N : ℝ)) ≤ w j * Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z := by
      have hdiff_le : ∀ h ∈ lamSubCube R N j,
          Φ (u - h) * lamE I₀_mat h z - Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z ≤
            K_grid / (N : ℝ) := by
        intro h hh
        have hh_cube' : h ∈ lamCube I₀ R := by rw [← hQ_union]; exact mem_iUnion.mpr ⟨j, hh⟩
        have hh_n : ‖h‖ ≤ c := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            lamCube_subset_closedBall hR_pos.le hh_cube'
        have hΦ_diff : |Φ (u - h) - Φ (u - h_pt j)| ≤ (b / δ) * ‖h - h_pt j‖ := by
          simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using
            bowlStepApprox_lipschitz W hb_pos.le hM hδ (u - h) (u - h_pt j)
        have hpow_max (h' : EuclideanSpace ℝ I₀) (hh' : h' ∈ lamCube I₀ R) :
            ⟪h', z⟫ - ⟪h', I₀_mat.toEuclideanLin h'⟫ / 2 ≤ c * M_z := by
          have hh'_n : ‖h'‖ ≤ c := by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              lamCube_subset_closedBall hR_pos.le hh'
          linarith [real_inner_le_norm h' z, hI_nn h',
            mul_le_mul hh'_n hz_norm (norm_nonneg z) hc_pos.le]
        have hlin_diff : |(⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2) -
            (⟪h_pt j, z⟫ - ⟪h_pt j, I₀_mat.toEuclideanLin (h_pt j)⟫ / 2)| ≤
            (M_z + C_I * c) * ‖h - h_pt j‖ := by
          have hsymm : ⟪h_pt j, I₀_mat.toEuclideanLin h⟫ =
              ⟪h, I₀_mat.toEuclideanLin (h_pt j)⟫ := by
            rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
              ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
              Matrix.conjTranspose_eq_transpose_of_trivial, hI_symm, real_inner_comm]
          rw [show (⟪h, z⟫ - ⟪h, I₀_mat.toEuclideanLin h⟫ / 2) -
              (⟪h_pt j, z⟫ - ⟪h_pt j, I₀_mat.toEuclideanLin (h_pt j)⟫ / 2) =
              ⟪h - h_pt j, z⟫ - (1 / 2) * (⟪h - h_pt j, I₀_mat.toEuclideanLin h⟫ +
                ⟪h_pt j, I₀_mat.toEuclideanLin (h - h_pt j)⟫) from by
            simp only [map_sub, inner_sub_left, inner_sub_right, hsymm]; ring]
          have b1 : |⟪h - h_pt j, z⟫| ≤ ‖h - h_pt j‖ * M_z :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _))
          have hI_h : ‖I₀_mat.toEuclideanLin h‖ ≤ C_I * c := by
            have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat).le_opNorm h
            rw [Matrix.toEuclideanCLM_apply] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hh_n (norm_nonneg _))
          have b2 : |⟪h - h_pt j, I₀_mat.toEuclideanLin h⟫| ≤ ‖h - h_pt j‖ * (C_I * c) :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hI_h (norm_nonneg _))
          have hI_pt : ‖I₀_mat.toEuclideanLin (h_pt j)‖ ≤ C_I * c := by
            have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) I₀_mat).le_opNorm (h_pt j)
            rw [Matrix.toEuclideanCLM_apply] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (hh_norm j) (norm_nonneg _))
          have b3 : |⟪h_pt j, I₀_mat.toEuclideanLin (h - h_pt j)⟫| ≤ (C_I * c) * ‖h - h_pt j‖ := by
            have hsymm2 : ⟪h_pt j, I₀_mat.toEuclideanLin (h - h_pt j)⟫ =
                ⟪I₀_mat.toEuclideanLin (h_pt j), h - h_pt j⟫ := by
              rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
                ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
                Matrix.conjTranspose_eq_transpose_of_trivial, hI_symm]
            rw [hsymm2]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right hI_pt (norm_nonneg _))
          calc |⟪h - h_pt j, z⟫ - (1 / 2) * (⟪h - h_pt j, I₀_mat.toEuclideanLin h⟫ +
                ⟪h_pt j, I₀_mat.toEuclideanLin (h - h_pt j)⟫)|
            _ ≤ |⟪h - h_pt j, z⟫| + (1 / 2) * (|⟪h - h_pt j, I₀_mat.toEuclideanLin h⟫| +
                |⟪h_pt j, I₀_mat.toEuclideanLin (h - h_pt j)⟫|) := by
              have htri := abs_sub (⟪h - h_pt j, z⟫) ((1 / 2) *
                (⟪h - h_pt j, I₀_mat.toEuclideanLin h⟫ +
                  ⟪h_pt j, I₀_mat.toEuclideanLin (h - h_pt j)⟫))
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
              linarith [abs_add_le (⟪h - h_pt j, I₀_mat.toEuclideanLin h⟫)
                (⟪h_pt j, I₀_mat.toEuclideanLin (h - h_pt j)⟫)]
            _ ≤ _ := by linarith
        have hE_diff : |lamE I₀_mat h z - lamE I₀_mat (h_pt j) z| ≤
            Real.exp (c * M_z) * ((M_z + C_I * c) * ‖h - h_pt j‖) :=
          (Real.abs_exp_sub_exp_le (hpow_max h hh_cube') (hpow_max (h_pt j) (hh_cube j))).trans
            (mul_le_mul_of_nonneg_left hlin_diff (Real.exp_pos _).le)
        calc Φ (u - h) * lamE I₀_mat h z - Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z
          _ = (Φ (u - h) - Φ (u - h_pt j)) * lamE I₀_mat h z +
              Φ (u - h_pt j) * (lamE I₀_mat h z - lamE I₀_mat (h_pt j) z) := by ring
          _ ≤ |Φ (u - h) - Φ (u - h_pt j)| * lamE I₀_mat h z +
              Φ (u - h_pt j) * |lamE I₀_mat h z - lamE I₀_mat (h_pt j) z| :=
            add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_left (le_abs_self _) (hΦ_nn _))
          _ ≤ ((b / δ) * ‖h - h_pt j‖) * Real.exp (c * M_z) +
              b * (Real.exp (c * M_z) * ((M_z + C_I * c) * ‖h - h_pt j‖)) :=
            add_le_add (mul_le_mul hΦ_diff (hE_le hh_cube') (Real.exp_pos _).le (by positivity))
              (mul_le_mul (hΦ_le_b _) hE_diff (abs_nonneg _) hb_pos.le)
          _ ≤ ((b / δ) * Real.exp (c * M_z) + b * Real.exp (c * M_z) * (M_z + C_I * c)) *
              (√(Fintype.card I₀ : ℝ) * (2 * R / N)) := by
            linarith [mul_le_mul_of_nonneg_left (hQ_diam j h hh)
              (by positivity : 0 ≤ (b / δ) * Real.exp (c * M_z) +
                b * Real.exp (c * M_z) * (M_z + C_I * c))]
          _ = K_grid / (N : ℝ) := by dsimp [K_grid]; ring
      have hmono := setIntegral_mono_on hint_E.integrableOn
        (integrableOn_const : IntegrableOn (fun _ ↦ Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z +
          K_grid / (N : ℝ)) (lamSubCube R N j) prior_τ)
        (hQ_meas j) fun h hh ↦ by linarith [hdiff_le h hh]
      rw [setIntegral_const, smul_eq_mul] at hmono
      change _ ≤ w j * (Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z + K_grid / (N : ℝ)) at hmono
      linarith
    have hsum_cells : ∫ h in lamCube I₀ R, Φ (u - h) * lamE I₀_mat h z ∂prior_τ - ε / 7 ≤
        ∑ j : J, w j * Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z := by
      have hsum_mono := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcell j
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← integral_iUnion_fintype hQ_meas hQ_disj (fun _ ↦ hint_E.integrableOn),
        hQ_union] at hsum_mono
      have herr_le : (∑ j : J, w j) * (K_grid / (N : ℝ)) ≤ ε / 7 := by
        rcases le_or_gt (K_grid / (N : ℝ)) 0 with hkn | hkp
        · exact (mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun j _ ↦ hw_nn j) hkn).trans
            (by positivity)
        · exact ((mul_le_mul_of_nonneg_right hw_sum_le hkp.le).trans_eq
            (one_mul _)).trans hgrid_err
      linarith
    have hfull_eq : ∫ h in lamCube I₀ R, Φ (u - h) * lamE I₀_mat h z ∂prior_τ =
        ∫ h, Φ (u - h) * lamE I₀_mat h z ∂prior_τ -
          ∫ h in (lamCube I₀ R)ᶜ, Φ (u - h) * lamE I₀_mat h z ∂prior_τ := by
      linarith only [integral_add_compl (lamCube_measurableSet R) hint_E]
    have htail_le : ∫ h in (lamCube I₀ R)ᶜ, Φ (u - h) * lamE I₀_mat h z ∂prior_τ ≤
        b * ∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h z ∂prior_τ := by
      have hint_E_only : IntegrableOn (fun h ↦ lamE I₀_mat h z) (lamCube I₀ R)ᶜ prior_τ :=
        (integrable_exp_lin_gaussian hI₀.posSemidef
          (lamTilt_posDef hI₀ hτ_pos).1.posSemidef z).integrableOn
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_E.integrableOn (hint_E_only.const_mul b)
        (lamCube_measurableSet R).compl fun h _ ↦
        mul_le_mul_of_nonneg_right (hΦ_le_b _) (Real.exp_pos _).le
    have hand : (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
          multivariateGaussianPDFReal 0 I₀_mat z) * (∫ h, Φ h ∂γ_V) ≤
        ∫ h, Φ (u - h) * lamE I₀_mat h z ∂prior_τ :=
      (anderson_tilted_gaussian_le hI₀ hW hb_pos hM hδ hτ u z).2
    linarith only [hfull_eq, htail_le, hand, hsum_cells]
  have hg_cap_z (z : EuclideanSpace ℝ I₀) (hz : z ∈ Metric.closedBall 0 M_z) :
      (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
          multivariateGaussianPDFReal 0 I₀_mat z) * (∫ h, Φ h ∂γ_V) -
        b * (∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h z ∂prior_τ) - ε / 7 ≤ g_cap z :=
    le_csInf ⟨_, 0, mem_univ _, rfl⟩ fun _ ⟨u, _, hy⟩ ↦ hy ▸ hgrid_pt u z hz
  have hQ_ball_int : ∫ z in Metric.closedBall 0 M_z,
      (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
        multivariateGaussianPDFReal 0 I₀_mat z) * (∫ h, Φ h ∂γ_V) ∂γ =
      (∫ h, Φ h ∂γ_V) * γ_Q.real (Metric.closedBall 0 M_z) := by
    rw [integral_mul_const]
    have hl : ∫ z in Metric.closedBall 0 M_z,
        multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
          multivariateGaussianPDFReal 0 I₀_mat z ∂γ = γ_Q.real (Metric.closedBall 0 M_z) := by
      have hQ_eq : γ_Q.real (Metric.closedBall 0 M_z) =
          ∫ z, (Metric.closedBall 0 M_z).indicator (fun _ ↦ (1 : ℝ)) z ∂γ_Q := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
      rw [← integral_indicator measurableSet_closedBall,
        (integrable_and_integral_multivariateGaussian_iff 0 hI₀ _).2,
        hQ_eq, (integrable_and_integral_multivariateGaussian_iff 0 hQ _).2]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hzm : z ∈ Metric.closedBall 0 M_z
      · simp only [indicator_of_mem hzm, mul_one]
        have hpos := multivariateGaussianPDFReal_pos hI₀.det_pos 0 z; field_simp [hpos.ne']
      · simp [indicator_of_notMem hzm]
    rw [hl, mul_comm]
  have hgam_g_cap : L_opt - 5 * (ε / 7) ≤ ∫ z, g_cap z ∂γ := by
    obtain ⟨htail_int, hton⟩ := tail_exp_integrableOn_and_tonelli hI₀.posSemidef hτ_pos R M_z
    have hΦ_int_le_b : ∫ h, Φ h ∂γ_V ≤ b := by
      calc ∫ h, Φ h ∂γ_V ≤ ∫ _, b ∂γ_V :=
            integral_mono (Integrable.of_bound hΦ_cont.measurable.aestronglyMeasurable b
              (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (hΦ_nn u)]; exact hΦ_le_b u))
              (integrable_const b) hΦ_le_b
        _ = b := by simp
    have hΦ_int_nn : 0 ≤ ∫ h, Φ h ∂γ_V := integral_nonneg hΦ_nn
    have hg_cap_int : Integrable (fun z ↦ g_cap z) γ :=
      Integrable.of_bound g_cap.continuous.measurable.aestronglyMeasurable ‖g_cap‖
        (ae_of_all _ fun z ↦ g_cap.norm_coe_le_norm z)
    have hstep_set : ∫ z in Metric.closedBall 0 M_z, g_cap z ∂γ ≤ ∫ z, g_cap z ∂γ :=
      setIntegral_le_integral hg_cap_int (ae_of_all _ fun z ↦ hg_cap_nn z)
    have h1_int : IntegrableOn (fun z ↦ (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
          multivariateGaussianPDFReal 0 I₀_mat z) * (∫ h, Φ h ∂γ_V))
        (Metric.closedBall 0 M_z) γ := by
      refine Integrable.integrableOn (Integrable.mul_const ?_ _)
      refine (integrable_and_integral_multivariateGaussian_iff 0 hI₀ _).1.mpr ?_
      have hq1 := (integrable_and_integral_multivariateGaussian_iff 0 hQ _).1.mp
        (integrable_const 1)
      refine hq1.congr (ae_of_all _ fun z ↦ ?_)
      have hpos := multivariateGaussianPDFReal_pos hI₀.det_pos 0 z; field_simp [hpos.ne']
    have htail_int' : IntegrableOn
        (fun z ↦ b * ∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h z ∂prior_τ)
        (Metric.closedBall 0 M_z) γ := htail_int.const_mul b
    have h12 : IntegrableOn (fun z ↦
        (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
          multivariateGaussianPDFReal 0 I₀_mat z) * (∫ h, Φ h ∂γ_V) -
        b * (∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h z ∂prior_τ) - ε / 7)
        (Metric.closedBall 0 M_z) γ := by
      change IntegrableOn (fun z ↦ (fun w ↦
        (multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) w /
          multivariateGaussianPDFReal 0 I₀_mat w) * (∫ h, Φ h ∂γ_V) -
        b * (∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h w ∂prior_τ)) z - ε / 7)
        (Metric.closedBall 0 M_z) γ
      exact (h1_int.sub htail_int').sub integrableOn_const
    have hlow := setIntegral_mono_on h12 hg_cap_int.integrableOn measurableSet_closedBall hg_cap_z
    have hlow_eq : ∫ z in Metric.closedBall 0 M_z,
        ((multivariateGaussianPDFReal 0 (lamMargCov I₀_mat τ) z /
          multivariateGaussianPDFReal 0 I₀_mat z) * (∫ h, Φ h ∂γ_V) -
        b * (∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h z ∂prior_τ) - ε / 7) ∂γ =
        (∫ h, Φ h ∂γ_V) * γ_Q.real (Metric.closedBall 0 M_z) -
        b * (∫ z in Metric.closedBall 0 M_z,
          (∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h z ∂prior_τ) ∂γ) -
        γ.real (Metric.closedBall 0 M_z) * (ε / 7) := by
      have hs1 := integral_sub (h1_int.sub htail_int')
        (integrableOn_const (s := Metric.closedBall 0 M_z) (μ := γ) (C := ε / 7))
      have hs2 := integral_sub h1_int htail_int'
      simp only [Pi.sub_apply] at hs1 hs2
      rw [hs1, hs2, setIntegral_const, smul_eq_mul, hQ_ball_int, integral_const_mul]
    rw [hlow_eq] at hlow
    have hball_eq :
        γ_Q.real (Metric.closedBall 0 M_z) = 1 - γ_Q.real (Metric.closedBall 0 M_z)ᶜ := by
      have hc' := measureReal_compl (μ := γ_Q) (s := Metric.closedBall 0 M_z)
        measurableSet_closedBall
      rw [probReal_univ] at hc'; linarith
    have h1_bound : (∫ h, Φ h ∂γ_V) * γ_Q.real (Metric.closedBall 0 M_z) ≥
        ∫ h, Φ h ∂γ_V - ε / 7 := by
      have hm1 : (∫ h, Φ h ∂γ_V) * γ_Q.real (Metric.closedBall 0 M_z)ᶜ ≤
          b * γ_Q.real (Metric.closedBall 0 M_z)ᶜ :=
        mul_le_mul_of_nonneg_right hΦ_int_le_b measureReal_nonneg
      have hm2 : b * γ_Q.real (Metric.closedBall 0 M_z)ᶜ ≤ b * (ε / (7 * b)) :=
        mul_le_mul_of_nonneg_left hMz_tail hb_pos.le
      have hm3 : b * (ε / (7 * b)) = ε / 7 := by field_simp
      rw [hball_eq]; linarith only [hm1, hm2, hm3]
    have h2_bound : b * ∫ z in Metric.closedBall 0 M_z,
        (∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h z ∂prior_τ) ∂γ ≤ ε / 7 := by
      calc b * ∫ z in Metric.closedBall 0 M_z,
            (∫ h in (lamCube I₀ R)ᶜ, lamE I₀_mat h z ∂prior_τ) ∂γ
        _ ≤ b * prior_τ.real (lamCube I₀ R)ᶜ := mul_le_mul_of_nonneg_left hton hb_pos.le
        _ ≤ b * (ε / (7 * b)) := mul_le_mul_of_nonneg_left hR_tail hb_pos.le
        _ = ε / 7 := by field_simp
    have h3_bound : γ.real (Metric.closedBall 0 M_z) * (ε / 7) ≤ ε / 7 := by
      nlinarith [measureReal_le_one (μ := γ) (s := Metric.closedBall 0 M_z)]
    linarith only [hτ_le, hδ_le, hstep_set, hlow, h1_bound, h2_bound, h3_bound]
  exact ⟨c, M_cap, N, h_pt, w, Φ, g_cap, hc_pos, hM_cap_pos, hh_ball, hw_nn, hw_sum_le,
    hΦ_nn, hΦ_min, hΦ_cont, hg_cap_nn, hg_cap_le, hg_le_min, hgam_g_cap⟩

private lemma lam_n_step_lower_bound
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ωn : Type*} [MeasurableSpace Ωn]
    {Pn : EuclideanSpace ℝ I₀ → Measure Ωn} [∀ θ, IsProbabilityMeasure (Pn θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {rn : ℝ} {Δn : Ωn → EuclideanSpace ℝ I₀}
    {Λn : EuclideanSpace ℝ I₀ → Ωn → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hΔ_meas : AEMeasurable Δn (Pn θ₀)) (hΛ_meas : ∀ h, AEMeasurable (Λn h) (Pn θ₀))
    {Tn : Ωn → EuclideanSpace ℝ I₀} (hT_meas : ∀ θ, AEMeasurable Tn (Pn θ))
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b ε c M_cap : ℝ}
    (hb_pos : 0 < b) (hε : 0 < ε) (_hc_pos : 0 < c) (hM_cap_pos : 0 < M_cap)
    {J : Type*} [Fintype J]
    (h_pt : J → EuclideanSpace ℝ I₀) (hh_ball : ∀ j, h_pt j ∈ Metric.closedBall 0 c)
    (w : J → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hw_sum_le : ∑ j, w j ≤ 1)
    (Φ : EuclideanSpace ℝ I₀ → ℝ) (hΦ_nn : ∀ u, 0 ≤ Φ u)
    (hΦ_min : ∀ u, Φ u ≤ min b (W u)) (hΦ_cont : Continuous Φ)
    (g_cap : EuclideanSpace ℝ I₀ →ᵇ ℝ)
    (hg_cap_nn : ∀ z, 0 ≤ g_cap z) (hg_cap_le : ∀ z, g_cap z ≤ M_cap)
    (hg_le_min : ∀ u z, g_cap z ≤ min M_cap
      (∑ j, w j * Φ (u - h_pt j) * lamE I₀_mat (h_pt j) z))
    (L_opt : ℝ) (hr_pos : 0 < rn)
    (hac : ∀ j : J, Pn (θ₀ + rn⁻¹ • h_pt j) ≪ Pn θ₀)
    (hrn : ∀ j : J, (fun ω ↦ ((Pn (θ₀ + rn⁻¹ • h_pt j)).rnDeriv (Pn θ₀) ω).toReal) =ᵐ[Pn θ₀]
      fun ω ↦ Real.exp (Λn (h_pt j) ω))
    (hg_n : L_opt - 5 * (ε / 7) - ε / 14 ≤ ∫ ω, g_cap (Δn ω) ∂(Pn θ₀))
    (hbad_n : M_cap * (Pn θ₀).real (⋃ j : J, {ω | ε / (7 * M_cap) ≤ |Λn (h_pt j) ω -
      (⟪h_pt j, Δn ω⟫ - (1 / 2) * ⟪h_pt j, I₀_mat.toEuclideanLin (h_pt j)⟫)|}) ≤ ε / 14) :
    L_opt - ε ≤ sSup ((fun h ↦ ∫ ω, min b (W (rn • (Tn ω - (θ₀ + rn⁻¹ • h))))
      ∂(Pn (θ₀ + rn⁻¹ • h))) '' Metric.closedBall 0 c) := by
  have hΦ_le_b (u) : Φ u ≤ b := (hΦ_min u).trans (min_le_left _ _)
  let ε_Λ : ℝ := ε / (7 * M_cap)
  let G_bad : Set Ωn := ⋃ j : J, {ω | ε_Λ ≤ |Λn (h_pt j) ω -
    (⟪h_pt j, Δn ω⟫ - (1 / 2) * ⟪h_pt j, I₀_mat.toEuclideanLin (h_pt j)⟫)|}
  let sup_val := sSup ((fun h ↦ ∫ ω, min b (W (rn • (Tn ω - (θ₀ + rn⁻¹ • h))))
    ∂(Pn (θ₀ + rn⁻¹ • h))) '' Metric.closedBall 0 c)
  have hsup_bdd := bddAbove_closedBall_min_bowlShaped hT_meas hW hb_pos.le rn θ₀ c
  have hsup_nn : 0 ≤ sup_val :=
    sSup_closedBall_min_bowlShaped_nonneg hT_meas hW hb_pos.le rn θ₀ c
  have havg_le : ∑ j : J, w j * ∫ ω, min b (W (rn • (Tn ω - (θ₀ + rn⁻¹ • h_pt j))))
      ∂(Pn (θ₀ + rn⁻¹ • h_pt j)) ≤ sup_val := by
    calc ∑ j : J, w j * ∫ ω, min b (W (rn • (Tn ω - (θ₀ + rn⁻¹ • h_pt j))))
          ∂(Pn (θ₀ + rn⁻¹ • h_pt j))
      _ ≤ ∑ j : J, w j * sup_val := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (le_csSup hsup_bdd ⟨h_pt j, hh_ball j, rfl⟩) (hw_nn j)
      _ = (∑ j : J, w j) * sup_val := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * sup_val := mul_le_mul_of_nonneg_right hw_sum_le hsup_nn
      _ = sup_val := one_mul _
  let u_n : Ωn → EuclideanSpace ℝ I₀ := fun ω ↦ rn • (Tn ω - θ₀)
  have hshift (j : J) (ω : Ωn) :
      rn • (Tn ω - (θ₀ + rn⁻¹ • h_pt j)) = u_n ω - h_pt j := by
    dsimp only [u_n]
    rw [show Tn ω - (θ₀ + rn⁻¹ • h_pt j) = (Tn ω - θ₀) - rn⁻¹ • h_pt j by abel,
      smul_sub, smul_inv_smul₀ hr_pos.ne']
  have hint_Φ_rn (j : J) :
      Integrable (fun ω ↦ Φ (u_n ω - h_pt j) * Real.exp (Λn (h_pt j) ω)) (Pn θ₀) := by
    have hTu : AEMeasurable (fun ω ↦ u_n ω - h_pt j) (Pn (θ₀ + rn⁻¹ • h_pt j)) :=
      (((hT_meas _).sub_const θ₀).const_smul rn).sub_const (h_pt j)
    have hint_Φ : Integrable (fun ω ↦ Φ (u_n ω - h_pt j)) (Pn (θ₀ + rn⁻¹ • h_pt j)) :=
      Integrable.of_bound (hΦ_cont.measurable.comp_aemeasurable hTu).aestronglyMeasurable b
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hΦ_nn _)]; exact hΦ_le_b _)
    refine ((integrable_toReal_rnDeriv_mul_iff (hac j)).mpr hint_Φ).congr ?_
    filter_upwards [hrn j] with ω hω; rw [mul_comm, hω, mul_comm]
  have hΦ_ge_sum : ∑ j : J, w j * ∫ ω, Φ (u_n ω - h_pt j) * Real.exp (Λn (h_pt j) ω) ∂(Pn θ₀) ≤
      ∑ j : J, w j * ∫ ω, min b (W (rn • (Tn ω - (θ₀ + rn⁻¹ • h_pt j))))
        ∂(Pn (θ₀ + rn⁻¹ • h_pt j)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hTu : AEMeasurable (fun ω ↦ u_n ω - h_pt j) (Pn (θ₀ + rn⁻¹ • h_pt j)) :=
      (((hT_meas _).sub_const θ₀).const_smul rn).sub_const (h_pt j)
    have hint_min : Integrable (fun ω ↦ min b (W (u_n ω - h_pt j)))
        (Pn (θ₀ + rn⁻¹ • h_pt j)) :=
      Integrable.of_bound ((measurable_const.min hW.measurable).comp_aemeasurable
        hTu).aestronglyMeasurable b (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min hb_pos.le (hW.nonneg _))]; exact min_le_left _ _)
    have hrn_min : Integrable (fun ω ↦ min b (W (u_n ω - h_pt j)) * Real.exp (Λn (h_pt j) ω))
        (Pn θ₀) := ((integrable_toReal_rnDeriv_mul_iff (hac j)).mpr hint_min).congr
      (by filter_upwards [hrn j] with ω hω; rw [mul_comm, hω, mul_comm])
    have heq_min : ∫ ω, min b (W (u_n ω - h_pt j)) ∂(Pn (θ₀ + rn⁻¹ • h_pt j)) =
        ∫ ω, min b (W (u_n ω - h_pt j)) * Real.exp (Λn (h_pt j) ω) ∂(Pn θ₀) := by
      rw [← integral_toReal_rnDeriv_mul (hac j)]
      refine integral_congr_ae ?_
      filter_upwards [hrn j] with ω hω
      rw [hω, mul_comm]
    simp_rw [hshift j, heq_min]
    exact mul_le_mul_of_nonneg_left (integral_mono (hint_Φ_rn j) hrn_min fun ω ↦
      mul_le_mul_of_nonneg_right (hΦ_min _) (Real.exp_pos _).le) (hw_nn j)
  let K_n : Ωn → ℝ := fun ω ↦ ∑ j : J, w j * Φ (u_n ω - h_pt j) * Real.exp (Λn (h_pt j) ω)
  have hint_j (j : J) :
      Integrable (fun ω ↦ w j * Φ (u_n ω - h_pt j) * Real.exp (Λn (h_pt j) ω)) (Pn θ₀) :=
    ((hint_Φ_rn j).const_mul (w j)).congr (ae_of_all _ fun ω ↦ by ring)
  have hint_K : Integrable K_n (Pn θ₀) := integrable_finsetSum _ fun j _ ↦ hint_j j
  have hint_min_K : Integrable (fun ω ↦ min M_cap (K_n ω)) (Pn θ₀) :=
    Integrable.of_bound (measurable_const.min measurable_id |>.comp_aemeasurable
      hint_K.aemeasurable).aestronglyMeasurable M_cap (ae_of_all _ fun ω ↦ by
        have hK0 : 0 ≤ K_n ω := Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (hw_nn j) (hΦ_nn _)) (Real.exp_pos _).le
        rw [Real.norm_of_nonneg (le_min hM_cap_pos.le hK0)]; exact min_le_left _ _)
  have hsum_eq : ∑ j : J, w j * ∫ ω, Φ (u_n ω - h_pt j) * Real.exp (Λn (h_pt j) ω) ∂(Pn θ₀) =
      ∫ ω, K_n ω ∂(Pn θ₀) := by
    have heq (j : J) : w j * ∫ ω, Φ (u_n ω - h_pt j) * Real.exp (Λn (h_pt j) ω) ∂(Pn θ₀) =
        ∫ ω, w j * Φ (u_n ω - h_pt j) * Real.exp (Λn (h_pt j) ω) ∂(Pn θ₀) := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    simp_rw [heq]; exact (integral_finsetSum _ fun j _ ↦ hint_j j).symm
  have hmin_cap_le : ∫ ω, min M_cap (K_n ω) ∂(Pn θ₀) ≤ ∫ ω, K_n ω ∂(Pn θ₀) :=
    integral_mono hint_min_K hint_K fun ω ↦ min_le_right _ _
  have hG_null : NullMeasurableSet G_bad (Pn θ₀) := by
    refine .iUnion fun j ↦ nullMeasurableSet_le aemeasurable_const ?_
    have hm1 : AEMeasurable (fun ω ↦ Λn (h_pt j) ω -
        (⟪h_pt j, Δn ω⟫ - 1 / 2 * ⟪h_pt j, I₀_mat.toEuclideanLin (h_pt j)⟫)) (Pn θ₀) :=
      (hΛ_meas (h_pt j)).sub
        ((((continuous_const.inner continuous_id).measurable.comp_aemeasurable hΔ_meas)).sub_const
          _)
    exact continuous_abs.measurable.comp_aemeasurable hm1
  have hint_g_comp : Integrable (fun ω ↦ g_cap (Δn ω)) (Pn θ₀) :=
    Integrable.of_bound (g_cap.continuous.measurable.comp_aemeasurable
      hΔ_meas).aestronglyMeasurable M_cap
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg_cap_nn _)]; exact hg_cap_le _)
  have hbad_int : ∫ ω in G_bad, g_cap (Δn ω) ∂(Pn θ₀) ≤ M_cap * (Pn θ₀).real G_bad := by
    have h1 := setIntegral_mono hint_g_comp.integrableOn integrableOn_const
      fun ω ↦ hg_cap_le (Δn ω)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1; exact h1
  have hgood_pt : ∀ ω ∈ G_badᶜ, g_cap (Δn ω) - ε / 7 ≤ min M_cap (K_n ω) := by
    intro ω hω
    simp only [G_bad, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hω
    have hΛ_ge (j : J) :
        Real.exp (-ε_Λ) * lamE I₀_mat (h_pt j) (Δn ω) ≤ Real.exp (Λn (h_pt j) ω) := by
      dsimp only [lamE]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      linarith only [(abs_lt.mp (hω j)).1]
    have hK_ge : Real.exp (-ε_Λ) *
        ∑ j : J, w j * Φ (u_n ω - h_pt j) * lamE I₀_mat (h_pt j) (Δn ω) ≤ K_n ω := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_left_comm (Real.exp (-ε_Λ))]
      exact mul_le_mul_of_nonneg_left (hΛ_ge j) (mul_nonneg (hw_nn j) (hΦ_nn _))
    have hexp_le1 : Real.exp (-ε_Λ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp [ε_Λ]; positivity))
    have hmin_ge : Real.exp (-ε_Λ) *
        min M_cap (∑ j : J, w j * Φ (u_n ω - h_pt j) * lamE I₀_mat (h_pt j) (Δn ω)) ≤
        min M_cap (K_n ω) := by
      have h1 : Real.exp (-ε_Λ) *
          min M_cap (∑ j : J, w j * Φ (u_n ω - h_pt j) * lamE I₀_mat (h_pt j) (Δn ω)) =
          min (Real.exp (-ε_Λ) * M_cap) (Real.exp (-ε_Λ) *
            ∑ j : J, w j * Φ (u_n ω - h_pt j) * lamE I₀_mat (h_pt j) (Δn ω)) :=
        mul_min_of_nonneg _ _ (Real.exp_pos _).le
      rw [h1]
      exact min_le_min (mul_le_of_le_one_left hM_cap_pos.le hexp_le1) hK_ge
    have hg_sub : g_cap (Δn ω) - ε / 7 ≤ Real.exp (-ε_Λ) * g_cap (Δn ω) := by
      have hexp_low : 1 - ε_Λ ≤ Real.exp (-ε_Λ) := by linarith [Real.add_one_le_exp (-ε_Λ)]
      have h1 : (1 - ε_Λ) * g_cap (Δn ω) ≤ Real.exp (-ε_Λ) * g_cap (Δn ω) :=
        mul_le_mul_of_nonneg_right hexp_low (hg_cap_nn _)
      nlinarith [hg_cap_le (Δn ω), show ε_Λ * M_cap = ε / 7 by dsimp [ε_Λ]; field_simp]
    exact hg_sub.trans
      ((mul_le_mul_of_nonneg_left (hg_le_min (u_n ω) (Δn ω)) (Real.exp_pos _).le).trans hmin_ge)
  have hgood_int : ∫ ω in G_badᶜ, g_cap (Δn ω) ∂(Pn θ₀) - ε / 7 ≤
      ∫ ω in G_badᶜ, min M_cap (K_n ω) ∂(Pn θ₀) := by
    have hint_g_sub : IntegrableOn (fun ω ↦ g_cap (Δn ω) - ε / 7) G_badᶜ (Pn θ₀) := by
      change IntegrableOn ((fun ω ↦ g_cap (Δn ω)) - fun _ ↦ ε / 7) G_badᶜ (Pn θ₀)
      exact (hint_g_comp.sub (integrable_const _)).integrableOn
    have h1 := setIntegral_mono_on₀ hint_g_sub hint_min_K.integrableOn hG_null.compl hgood_pt
    have h1_eq : ∫ ω in G_badᶜ, (g_cap (Δn ω) - ε / 7) ∂(Pn θ₀) =
        ∫ ω in G_badᶜ, g_cap (Δn ω) ∂(Pn θ₀) - (Pn θ₀).real G_badᶜ * (ε / 7) := by
      rw [integral_sub hint_g_comp.integrableOn integrableOn_const, setIntegral_const, smul_eq_mul]
    rw [h1_eq] at h1
    have h2 : (Pn θ₀).real G_badᶜ * (ε / 7) ≤ ε / 7 := by
      nlinarith [measureReal_le_one (μ := Pn θ₀) (s := G_badᶜ)]
    linarith only [h1, h2]
  have hmin_nn : 0 ≤ ∫ ω in G_bad, min M_cap (K_n ω) ∂(Pn θ₀) :=
    setIntegral_nonneg_of_ae (ae_of_all _ fun ω ↦ le_min hM_cap_pos.le (Finset.sum_nonneg
      fun j _ ↦ mul_nonneg (mul_nonneg (hw_nn j) (hΦ_nn _)) (Real.exp_pos _).le))
  have hfull_split : ∫ ω, g_cap (Δn ω) ∂(Pn θ₀) - ε / 7 - M_cap * (Pn θ₀).real G_bad ≤
      ∫ ω, min M_cap (K_n ω) ∂(Pn θ₀) := by
    linarith only [integral_add_compl₀ hG_null hint_min_K,
      integral_add_compl₀ hG_null hint_g_comp, hgood_int, hmin_nn, hbad_int]
  linarith only [havg_le, hΦ_ge_sum, hsum_eq, hmin_cap_le, hfull_split, hg_n, hbad_n]

/-- **Le Cam–Hájek Local Asymptotic Minimax Theorem (bounded bowl-shaped loss)**: in a sequential
LAN experiment with strictly positive definite Fisher information `I₀_mat`, for any measurable
estimator sequence `T`, bowl-shaped loss `W`, truncation level `b ≥ 0`, and `ε > 0`, there exists a
local ball radius `c > 0` such that the asymptotic minimax risk over `Metric.closedBall 0 c` is at
least `∫ z, min b (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) - ε`. -/
theorem localAsymptoticMinimax_min_bowlShaped
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    (hT_meas : ∀ n θ, AEMeasurable (T n) (P n θ))
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0,
      ∫ z, min b (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) - ε ≤
        Filter.liminf (fun n ↦ sSup ((fun h ↦
          ∫ ω, min b (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
            ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · refine ⟨1, one_pos, ?_⟩
    have h0 (u : EuclideanSpace ℝ I₀) : min 0 (W u) = 0 := min_eq_left (hW.nonneg u)
    simp_rw [h0, integral_zero]
    have hsup (n : ℕ) : sSup ((fun _ : EuclideanSpace ℝ I₀ ↦ (0 : ℝ)) '' Metric.closedBall 0 1) =
        0 := by
      have hne : ((fun _ : EuclideanSpace ℝ I₀ ↦ (0 : ℝ)) '' Metric.closedBall 0 1).Nonempty :=
        ⟨0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
      exact le_antisymm (csSup_le hne fun _ ⟨_, _, hy⟩ ↦ hy.symm.le)
        (le_csSup ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy.symm.le⟩
          ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
    rw [show (fun n : ℕ ↦ sSup ((fun _ : EuclideanSpace ℝ I₀ ↦ (0 : ℝ)) ''
        Metric.closedBall 0 1)) = fun _ ↦ 0 from funext hsup, liminf_const]
    linarith
  rcases isEmpty_or_nonempty I₀ with hI₀_empty | hI₀_ne
  · refine ⟨1, one_pos, ?_⟩
    let _ : Subsingleton (EuclideanSpace ℝ I₀) :=
      Equiv.subsingleton (WithLp.equiv 2 (I₀ → ℝ))
    have h0 : ∫ z, min b (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) = min b (W 0) := by
      rw [show (fun z : EuclideanSpace ℝ I₀ ↦ min b (W z)) = fun _ ↦ min b (W 0) from
        funext fun z ↦ by rw [Subsingleton.elim z 0], integral_const]; simp
    have hsup (n : ℕ) : sSup ((fun h ↦ ∫ ω, min b (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 1) = min b (W 0) := by
      have hval (h : EuclideanSpace ℝ I₀) :
          ∫ ω, min b (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h)))) ∂(P n (θ₀ + (r n)⁻¹ • h)) =
            min b (W 0) := by
        simp_rw [Subsingleton.elim (r n • (T n _ - (θ₀ + (r n)⁻¹ • _))) 0, integral_const]; simp
      simp_rw [hval]
      refine le_antisymm (csSup_le ⟨_, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
        fun _ ⟨_, _, hy⟩ ↦ hy.symm.le) (le_csSup ⟨min b (W 0), fun _ ⟨_, _, hy⟩ ↦ hy.symm.le⟩
        ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
    rw [h0]; simp_rw [hsup]; rw [liminf_const]; linarith
  obtain ⟨c, M_cap, N, h_pt, w, Φ, g_cap, hc_pos, hM_cap_pos, hh_ball, hw_nn, hw_sum_le,
    hΦ_nn, hΦ_min, hΦ_cont, hg_cap_nn, hg_cap_le, hg_le_min, hgam_g_cap⟩ :=
    lam_g_cap_exists hI₀ hI₀_ne hW hb_pos hε
  let J := I₀ → Fin N
  let ε_Λ : ℝ := ε / (7 * M_cap)
  have hε_Λ : 0 < ε_Λ := by positivity
  let G_bad : (n : ℕ) → Set (Ω n) := fun n ↦
    ⋃ j : J, {ω | ε_Λ ≤ |Λ n (h_pt j) ω -
      (⟪h_pt j, Δ n ω⟫ - (1 / 2) * ⟪h_pt j, I₀_mat.toEuclideanLin (h_pt j)⟫)|}
  have hG_bad_lim : Tendsto (fun n ↦ M_cap * (P n θ₀).real (G_bad n)) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n ↦ M_cap * ∑ j : J, (P n θ₀).real
        {ω | ε_Λ ≤ |Λ n (h_pt j) ω -
          (⟪h_pt j, Δ n ω⟫ - (1 / 2) * ⟪h_pt j, I₀_mat.toEuclideanLin (h_pt j)⟫)|})
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_finsetSum Finset.univ fun j _ ↦ hLAN.tendsto_remainder (h_pt j) hε_Λ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun n ↦ mul_nonneg hM_cap_pos.le measureReal_nonneg) fun n ↦
      mul_le_mul_of_nonneg_left ?_ hM_cap_pos.le
    dsimp only [G_bad]
    rw [show (⋃ j : J, {ω | ε_Λ ≤ |Λ n (h_pt j) ω -
        (⟪h_pt j, Δ n ω⟫ - (1 / 2) * ⟪h_pt j, I₀_mat.toEuclideanLin (h_pt j)⟫)|}) =
      ⋃ j ∈ (Finset.univ : Finset J), {ω | ε_Λ ≤ |Λ n (h_pt j) ω -
        (⟪h_pt j, Δ n ω⟫ - (1 / 2) * ⟪h_pt j, I₀_mat.toEuclideanLin (h_pt j)⟫)|} from by simp]
    exact measureReal_biUnion_finset_le _ _
  have hg_lim : Tendsto (fun n ↦ ∫ ω, g_cap (Δ n ω) ∂(P n θ₀))
      atTop (𝓝 (∫ z, g_cap z ∂(multivariateGaussian 0 I₀_mat))) := by
    have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hLAN.aemeasurable_score_base aemeasurable_id).mp hLAN.tendstoInDistribution_id g_cap
    simpa only [id_eq] using h1
  let L_opt := ∫ z, min b (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹)
  have hev_all : ∀ᶠ n in atTop, L_opt - ε ≤ sSup ((fun h ↦
      ∫ ω, min b (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c) := by
    have hev_ac : ∀ᶠ n in atTop, ∀ j : J, P n (θ₀ + (r n)⁻¹ • h_pt j) ≪ P n θ₀ :=
      eventually_all.mpr fun j ↦ hLAN.eventually_ac (h_pt j)
    have hev_rn : ∀ᶠ n in atTop, ∀ j : J,
        (fun ω ↦ ((P n (θ₀ + (r n)⁻¹ • h_pt j)).rnDeriv (P n θ₀) ω).toReal) =ᵐ[P n θ₀]
          fun ω ↦ Real.exp (Λ n (h_pt j) ω) :=
      eventually_all.mpr fun j ↦ hLAN.eventually_rnDeriv (h_pt j)
    filter_upwards [hLAN.eventually_pos, hev_ac, hev_rn,
      Metric.tendsto_nhds.mp hg_lim (ε / 14) (by positivity),
      Metric.tendsto_nhds.mp hG_bad_lim (ε / 14) (by positivity)]
      with n hr_pos hac hrn hg_n hbad_n
    have hg_n' : L_opt - 5 * (ε / 7) - ε / 14 ≤ ∫ ω, g_cap (Δ n ω) ∂(P n θ₀) := by
      rw [Real.dist_eq] at hg_n; linarith only [(abs_lt.mp hg_n).1, hgam_g_cap]
    have hbad_n' : M_cap * (P n θ₀).real (G_bad n) ≤ ε / 14 := by
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hM_cap_pos.le measureReal_nonneg)] at hbad_n
      exact hbad_n.le
    exact lam_n_step_lower_bound (hLAN.aemeasurable_score_base n)
      (fun h ↦ hLAN.aemeasurable_llr h n) (hT_meas n) hW hb_pos hε hc_pos hM_cap_pos
      h_pt hh_ball w hw_nn hw_sum_le Φ hΦ_nn hΦ_min hΦ_cont g_cap hg_cap_nn hg_cap_le
      hg_le_min L_opt hr_pos hac hrn hg_n' hbad_n'
  exact ⟨c, hc_pos, le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le atTop fun n ↦
      sSup_closedBall_min_bowlShaped_le (hT_meas n) hW hb_pos.le (r n) θ₀ c) hev_all⟩

/-- Limit form (`c → ∞`) of `ProbabilityTheory.localAsymptoticMinimax_min_bowlShaped`. -/
theorem localAsymptoticMinimax_min_bowlShaped_tendsto
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    (hT_meas : ∀ n θ, AEMeasurable (T n) (P n θ))
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) {b : ℝ} (hb : 0 ≤ b) :
    let g : ℝ → ℝ := fun c ↦ Filter.liminf (fun n ↦ sSup ((fun h ↦
      ∫ ω, min b (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop
    Tendsto g atTop (𝓝 (sSup (g '' Set.Ici (0 : ℝ)))) ∧
      ∫ z, min b (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) ≤ sSup (g '' Set.Ici (0 : ℝ)) := by
  intro g
  let f : ℝ → ℕ → ℝ := fun c n ↦ sSup ((fun h ↦
    ∫ ω, min b (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
      ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)
  have hf_bdd (c : ℝ) (n : ℕ) :=
    bddAbove_closedBall_min_bowlShaped (hT_meas n) hW hb (r n) θ₀ c
  have hf_nn (c : ℝ) (n : ℕ) : 0 ≤ f c n :=
    sSup_closedBall_min_bowlShaped_nonneg (hT_meas n) hW hb (r n) θ₀ c
  have hf_le_b (c : ℝ) (n : ℕ) : f c n ≤ b :=
    sSup_closedBall_min_bowlShaped_le (hT_meas n) hW hb (r n) θ₀ c
  have hg_mono : Monotone g := by
    intro c₁ c₂ hc
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      (Filter.isBoundedUnder_of ⟨0, fun n ↦ hf_nn c₁ n⟩)
      (Filter.isCoboundedUnder_ge_of_le atTop (hf_le_b c₂))
    rcases lt_or_ge c₁ 0 with hc1 | hc1
    · have hempty : Metric.closedBall (0 : EuclideanSpace ℝ I₀) c₁ = ∅ :=
        Metric.closedBall_eq_empty.mpr hc1
      simpa [f, hempty] using hf_nn c₂ n
    · exact csSup_le_csSup (hf_bdd c₂ n) ⟨_, 0, Metric.mem_closedBall_self hc1, rfl⟩
        (image_mono (Metric.closedBall_subset_closedBall hc))
  have hg_bdd : BddAbove (Set.range g) := ⟨b, by
    rintro _ ⟨c, rfl⟩
    exact liminf_sSup_closedBall_min_bowlShaped_le hT_meas hW hb r θ₀ c⟩
  have hsup_eq : sSup (g '' Set.Ici (0 : ℝ)) = ⨆ c : ℝ, g c := by
    refine le_antisymm (csSup_le ⟨g 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩ (by
      rintro _ ⟨c, _, rfl⟩; exact le_ciSup hg_bdd c)) (ciSup_le fun c ↦ ?_)
    exact (hg_mono (le_max_left c 0)).trans
      (le_csSup (hg_bdd.mono (image_subset_range _ _))
        ⟨max c 0, Set.mem_Ici.mpr (le_max_right c 0), rfl⟩)
  refine ⟨hsup_eq.symm ▸ tendsto_atTop_ciSup hg_mono hg_bdd, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c, hc_pos, hle⟩ := localAsymptoticMinimax_min_bowlShaped hLAN hI₀ hT_meas hW hb hε
  have hgc : g c ≤ sSup (g '' Set.Ici (0 : ℝ)) :=
    le_csSup (hg_bdd.mono (image_subset_range _ _)) ⟨c, hc_pos.le, rfl⟩
  linarith

/-- **Le Cam–Hájek Local Asymptotic Minimax Theorem (`ℝ≥0∞` untruncated bowl-shaped loss)**:
for any measurable estimator sequence `T` and any bowl-shaped loss `W`,
`∫⁻ z, ENNReal.ofReal (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹)` is bounded above by the asymptotic
local minimax risk over `Metric.closedBall 0 c` as `c → ∞`. -/
theorem localAsymptoticMinimax_bowlShaped
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    (hT_meas : ∀ n θ, AEMeasurable (T n) (P n θ))
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) :
    ∫⁻ z, ENNReal.ofReal (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) ≤
      sSup ((fun c : ℝ ↦ Filter.liminf (fun n ↦ sSup ((fun h ↦
        ∫⁻ ω, ENNReal.ofReal (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
          ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop) '' Set.Ici (0 : ℝ)) := by
  let g_enn : ℝ → ℝ≥0∞ := fun c ↦ Filter.liminf (fun n ↦ sSup ((fun h ↦
    ∫⁻ ω, ENNReal.ofReal (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
      ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop
  have hsup_eq : ∫⁻ z, ENNReal.ofReal (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) =
      ⨆ k : ℕ, ∫⁻ z, ENNReal.ofReal (min (k : ℝ) (W z)) ∂(multivariateGaussian 0 I₀_mat⁻¹) := by
    rw [← lintegral_iSup (fun k ↦ (measurable_const.min hW.measurable).ennreal_ofReal)
      (fun k₁ k₂ hk z ↦ ENNReal.ofReal_le_ofReal (min_le_min (by exact_mod_cast hk) le_rfl))]
    refine lintegral_congr fun z ↦ le_antisymm ?_ (iSup_le fun k ↦
      ENNReal.ofReal_le_ofReal (min_le_right _ _))
    obtain ⟨k, hk⟩ := exists_nat_ge (W z)
    exact le_iSup_of_le k (by rw [min_eq_right hk])
  rw [hsup_eq]; refine iSup_le fun k ↦ ?_
  have hint_k : Integrable (fun z ↦ min (k : ℝ) (W z)) (multivariateGaussian 0 I₀_mat⁻¹) :=
    Integrable.of_bound (measurable_const.min hW.measurable).aestronglyMeasurable (k : ℝ)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (hW.nonneg z))]; exact min_le_left _ _)
  let L_k := ∫ z, min (k : ℝ) (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_k
    (ae_of_all _ fun z ↦ le_min (Nat.cast_nonneg _) (hW.nonneg z))]
  by_cases htop : sSup (g_enn '' Set.Ici (0 : ℝ)) = ⊤
  · rw [htop]; exact le_top
  refine (ENNReal.ofReal_le_iff_le_toReal htop).mpr ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c, hc_pos, hle⟩ :=
    localAsymptoticMinimax_min_bowlShaped hLAN hI₀ hT_meas hW (Nat.cast_nonneg k) (half_pos hε)
  have hf_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ sSup ((fun h ↦
      ∫ ω, min (k : ℝ) (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) :=
    Filter.isBoundedUnder_of ⟨0, fun n ↦
      sSup_closedBall_min_bowlShaped_nonneg (hT_meas n) hW (Nat.cast_nonneg k) (r n) θ₀ c⟩
  have hev : ∀ᶠ n in atTop, L_k - ε < sSup ((fun h ↦
      ∫ ω, min (k : ℝ) (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c) :=
    Filter.eventually_lt_of_lt_liminf (by linarith) hf_bdd
  have hev_enn : ∀ᶠ n in atTop, ENNReal.ofReal (L_k - ε) ≤ sSup ((fun h ↦
      ∫⁻ ω, ENNReal.ofReal (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c) := by
    refine hev.mono fun n hn ↦ ?_
    have hne_s : ((fun h ↦ ∫ ω, min (k : ℝ) (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c).Nonempty :=
      ⟨_, ⟨0, Metric.mem_closedBall_self hc_pos.le, rfl⟩⟩
    obtain ⟨_, ⟨h', hh', rfl⟩, hh'_lt⟩ := exists_lt_of_lt_csSup hne_s hn
    refine le_sSup_of_le (⟨h', hh', rfl⟩) ?_
    have hint_k' : Integrable (fun ω ↦ min (k : ℝ) (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h')))))
        (P n (θ₀ + (r n)⁻¹ • h')) :=
      integrable_min_bowlShaped_shift (P n _) (hT_meas n _) hW (Nat.cast_nonneg k) (r n) _
    calc ENNReal.ofReal (L_k - ε)
        ≤ ENNReal.ofReal (∫ ω, min (k : ℝ) (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h'))))
            ∂(P n (θ₀ + (r n)⁻¹ • h'))) := ENNReal.ofReal_le_ofReal hh'_lt.le
      _ = ∫⁻ ω, ENNReal.ofReal (min (k : ℝ) (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h')))))
            ∂(P n (θ₀ + (r n)⁻¹ • h')) :=
          ofReal_integral_eq_lintegral_ofReal hint_k'
            (ae_of_all _ fun _ ↦ le_min (Nat.cast_nonneg _) (hW.nonneg _))
      _ ≤ ∫⁻ ω, ENNReal.ofReal (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h'))))
            ∂(P n (θ₀ + (r n)⁻¹ • h')) := lintegral_mono fun _ ↦
          ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hgc : ENNReal.ofReal (L_k - ε) ≤ g_enn c :=
    Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top) hev_enn
  have hg_le : g_enn c ≤ sSup (g_enn '' Set.Ici (0 : ℝ)) :=
    le_sSup ⟨c, Set.mem_Ici.mpr hc_pos.le, rfl⟩
  have h_le_real : L_k - ε ≤ (sSup (g_enn '' Set.Ici (0 : ℝ))).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal htop).mp (hgc.trans hg_le)
  linarith

/-- Limit form (`c → ∞`) of `ProbabilityTheory.localAsymptoticMinimax_bowlShaped`. -/
theorem localAsymptoticMinimax_bowlShaped_tendsto
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    (hT_meas : ∀ n θ, AEMeasurable (T n) (P n θ))
    {W : EuclideanSpace ℝ I₀ → ℝ} (hW : IsBowlShaped W) :
    let g_enn : ℝ → ℝ≥0∞ := fun c ↦ Filter.liminf (fun n ↦ sSup ((fun h ↦
      ∫⁻ ω, ENNReal.ofReal (W (r n • (T n ω - (θ₀ + (r n)⁻¹ • h))))
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop
    Tendsto g_enn atTop (𝓝 (sSup (g_enn '' Set.Ici (0 : ℝ)))) ∧
      ∫⁻ z, ENNReal.ofReal (W z) ∂(multivariateGaussian 0 I₀_mat⁻¹) ≤
        sSup (g_enn '' Set.Ici (0 : ℝ)) := by
  intro g_enn
  have hg_mono : Monotone g_enn := fun c₁ c₂ hc ↦
    Filter.liminf_le_liminf (Eventually.of_forall fun n ↦
      sSup_le_sSup (image_mono (Metric.closedBall_subset_closedBall hc)))
  have hsup_eq : sSup (g_enn '' Set.Ici (0 : ℝ)) = ⨆ c : ℝ, g_enn c := by
    refine le_antisymm (sSup_le fun _ ⟨c, _, hy⟩ ↦ hy ▸ le_iSup g_enn c) (iSup_le fun c ↦ ?_)
    exact (hg_mono (le_max_left c 0)).trans
      (le_sSup ⟨max c 0, Set.mem_Ici.mpr (le_max_right c 0), rfl⟩)
  exact ⟨hsup_eq.symm ▸ tendsto_atTop_iSup hg_mono,
    localAsymptoticMinimax_bowlShaped hLAN hI₀ hT_meas hW⟩

/-- Truncated quadratic-loss specialization of
`ProbabilityTheory.localAsymptoticMinimax_min_bowlShaped`. -/
theorem localAsymptoticMinimax_min_sq_trace
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    (hT_meas : ∀ n θ, AEMeasurable (T n) (P n θ))
    {b : ℝ} (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0,
      ∫ z, min b (‖z‖ ^ 2) ∂(multivariateGaussian 0 I₀_mat⁻¹) - ε ≤
        Filter.liminf (fun n ↦ sSup ((fun h ↦
          ∫ ω, min b (‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2)
            ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop :=
  localAsymptoticMinimax_min_bowlShaped hLAN hI₀ hT_meas isBowlShaped_sq_norm hb hε

/-- **Quadratic-loss local asymptotic minimax trace lower bound (`ℝ≥0∞` form)**: for any
measurable estimator sequence `T`, the asymptotic local minimax squared error is at least
`ENNReal.ofReal (Matrix.trace I₀_mat⁻¹)`. -/
theorem localAsymptoticMinimax_sq_trace
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    (hT_meas : ∀ n θ, AEMeasurable (T n) (P n θ)) :
    ENNReal.ofReal (Matrix.trace I₀_mat⁻¹) ≤
      sSup ((fun c : ℝ ↦ Filter.liminf (fun n ↦ sSup ((fun h ↦
        ∫⁻ ω, ENNReal.ofReal (‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2)
          ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop) '' Set.Ici (0 : ℝ)) := by
  have htr : ENNReal.ofReal (Matrix.trace I₀_mat⁻¹) =
      ∫⁻ z : EuclideanSpace ℝ I₀, ENNReal.ofReal (‖z‖ ^ 2) ∂(multivariateGaussian 0 I₀_mat⁻¹) := by
    simpa using (TauCeti.Probability.lintegral_ofReal_norm_sub_sq_multivariateGaussian
      hI₀.inv.posSemidef 0).symm
  rw [htr]
  exact localAsymptoticMinimax_bowlShaped hLAN hI₀ hT_meas isBowlShaped_sq_norm

/-- **Truncated quadratic-loss local asymptotic minimax trace lower bound (`ℝ` `⨆ b` / `atTop`
form)**: either the truncated minimax risk grows without bound (`Tendsto ... atTop atTop`) or its
supremum over `b` is at least `Matrix.trace I₀_mat⁻¹`. -/
theorem localAsymptoticMinimax_sq_trace_liminf
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    (hT_meas : ∀ n θ, AEMeasurable (T n) (P n θ)) :
    let g_trunc : ℝ → ℝ → ℝ := fun b c ↦ Filter.liminf (fun n ↦ sSup ((fun h ↦
      ∫ ω, min b (‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2)
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop
    Tendsto (fun b : ℝ ↦ sSup (g_trunc b '' Set.Ici (0 : ℝ))) atTop atTop ∨
      Matrix.trace I₀_mat⁻¹ ≤ ⨆ b : ℝ, sSup (g_trunc b '' Set.Ici (0 : ℝ)) := by
  intro g_trunc
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ I₀ ↦ ‖z‖ ^ 2)
      (multivariateGaussian 0 I₀_mat⁻¹) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      (IsGaussian.memLp_id _ 2 (by simp))
  have htr_real : ∫ z : EuclideanSpace ℝ I₀, ‖z‖ ^ 2 ∂(multivariateGaussian 0 I₀_mat⁻¹) =
      Matrix.trace I₀_mat⁻¹ := by
    simpa using TauCeti.Probability.integral_norm_sub_sq_multivariateGaussian hI₀.inv.posSemidef 0
  have hlim_b : Tendsto (fun k : ℕ ↦
      ∫ z, min (k : ℝ) (‖z‖ ^ 2) ∂(multivariateGaussian 0 I₀_mat⁻¹))
      atTop (𝓝 (Matrix.trace I₀_mat⁻¹)) := by
    rw [← htr_real]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖z‖ ^ 2)
      (fun k ↦ (measurable_const.min (isBowlShaped_sq_norm.measurable)).aestronglyMeasurable)
      hint_sq (fun k ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (sq_nonneg _))]
        exact min_le_right _ _)
      (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_ge (‖z‖ ^ 2)
        exact (eventually_ge_atTop N).mono fun k hk ↦
          (min_eq_right (hN.trans (by exact_mod_cast hk))).symm))
  have hle_b (k : ℕ) : ∫ z, min (k : ℝ) (‖z‖ ^ 2) ∂(multivariateGaussian 0 I₀_mat⁻¹) ≤
      sSup (g_trunc (k : ℝ) '' Set.Ici (0 : ℝ)) :=
    (localAsymptoticMinimax_min_bowlShaped_tendsto hLAN hI₀ hT_meas
      isBowlShaped_sq_norm (Nat.cast_nonneg k)).2
  by_cases hbdd : BddAbove (Set.range fun b : ℝ ↦ sSup (g_trunc b '' Set.Ici (0 : ℝ)))
  · right
    refine le_of_tendsto hlim_b (Eventually.of_forall fun k ↦
      (hle_b k).trans (le_ciSup hbdd (k : ℝ)))
  · left
    have hval (b : ℝ) (hb : b < 0) (c : ℝ) (hc : 0 ≤ c) : g_trunc b c = b := by
      have hn (n : ℕ) : sSup ((fun h ↦ ∫ ω, min b (‖r n • (T n ω -
          (θ₀ + (r n)⁻¹ • h))‖ ^ 2) ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c) =
          b := by
        have hpt (h' : EuclideanSpace ℝ I₀) :
            ∫ ω, min b (‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h'))‖ ^ 2)
              ∂(P n (θ₀ + (r n)⁻¹ • h')) = b := by
          have heq : (fun ω ↦ min b (‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h'))‖ ^ 2)) =
              fun _ ↦ b := funext fun _ ↦ min_eq_left (hb.le.trans (sq_nonneg _))
          simp [heq]
        simp_rw [hpt]
        exact le_antisymm
          (csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self hc, rfl⟩⟩ (by rintro _ ⟨_, _, rfl⟩; rfl))
          (le_csSup ⟨b, by rintro _ ⟨_, _, rfl⟩; rfl⟩
            ⟨0, Metric.mem_closedBall_self hc, rfl⟩)
      dsimp only [g_trunc]
      rw [show (fun n ↦ sSup ((fun h ↦ ∫ ω, min b (‖r n • (T n ω -
          (θ₀ + (r n)⁻¹ • h))‖ ^ 2) ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) =
        fun _ ↦ b from funext hn, liminf_const]
    have hs_neg (b : ℝ) (hb : b < 0) : sSup (g_trunc b '' Set.Ici (0 : ℝ)) = b :=
      le_antisymm (csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ (by
        rintro _ ⟨c, hc, rfl⟩; exact (hval b hb c hc).le))
        (le_csSup ⟨b, by rintro _ ⟨c, hc, rfl⟩; exact (hval b hb c hc).le⟩
          ⟨0, Set.mem_Ici.mpr le_rfl, hval b hb 0 le_rfl⟩)
    have hmono : Monotone fun b : ℝ ↦ sSup (g_trunc b '' Set.Ici (0 : ℝ)) := by
      intro b₁ b₂ hb_le
      rcases le_or_gt 0 b₁ with hb1 | hb1
      · have hb2 : 0 ≤ b₂ := hb1.trans hb_le
        refine csSup_le ⟨g_trunc b₁ 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
        rintro _ ⟨c, hc, rfl⟩
        refine (Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          (Filter.isBoundedUnder_of ⟨0, fun n ↦ sSup_closedBall_min_bowlShaped_nonneg
            (hT_meas n) isBowlShaped_sq_norm hb1 (r n) θ₀ c⟩)
          (Filter.isCoboundedUnder_ge_of_le atTop fun n ↦ sSup_closedBall_min_bowlShaped_le
            (hT_meas n) isBowlShaped_sq_norm hb2 (r n) θ₀ c)).trans
          (le_csSup ⟨b₂, by
            rintro _ ⟨c', _, rfl⟩
            exact liminf_sSup_closedBall_min_bowlShaped_le
              hT_meas isBowlShaped_sq_norm hb2 r θ₀ c'⟩ ⟨c, hc, rfl⟩)
        by_cases hc0 : 0 ≤ c
        · refine csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self hc0, rfl⟩⟩ ?_
          rintro _ ⟨h', hh', rfl⟩
          refine (integral_mono
            (integrable_min_bowlShaped_shift (P n _) (hT_meas n _)
              isBowlShaped_sq_norm hb1 _ _)
            (integrable_min_bowlShaped_shift (P n _) (hT_meas n _)
              isBowlShaped_sq_norm hb2 _ _)
            fun _ ↦ min_le_min hb_le le_rfl).trans
            (le_csSup (bddAbove_closedBall_min_bowlShaped (hT_meas n)
              isBowlShaped_sq_norm hb2 (r n) θ₀ c) ⟨h', hh', rfl⟩)
        · simp [Metric.closedBall_eq_empty.mpr (not_le.mp hc0)]
      · by_cases hb2 : 0 ≤ b₂
        · refine (hs_neg b₁ hb1).le.trans (hb1.le.trans ?_)
          exact (Filter.le_liminf_of_le
            (Filter.isCoboundedUnder_ge_of_le atTop fun n ↦ sSup_closedBall_min_bowlShaped_le
              (hT_meas n) isBowlShaped_sq_norm hb2 (r n) θ₀ 0)
            (Eventually.of_forall fun n ↦ sSup_closedBall_min_bowlShaped_nonneg
              (hT_meas n) isBowlShaped_sq_norm hb2 (r n) θ₀ 0)).trans
            (le_csSup ⟨b₂, by
              rintro _ ⟨c, _, rfl⟩
              exact liminf_sSup_closedBall_min_bowlShaped_le
                hT_meas isBowlShaped_sq_norm hb2 r θ₀ c⟩
              ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩)
        · dsimp only
          rw [hs_neg b₁ hb1, hs_neg b₂ (not_le.mp hb2)]
          exact hb_le
    rw [tendsto_atTop_atTop]
    intro M
    have hnot : ¬ ∀ b : ℝ, sSup (g_trunc b '' Set.Ici (0 : ℝ)) ≤ M := by
      intro hall; exact hbdd ⟨M, Set.forall_mem_range.mpr hall⟩
    push Not at hnot
    obtain ⟨b₀, hb₀⟩ := hnot
    exact ⟨b₀, fun b hb ↦ hb₀.le.trans (hmono hb)⟩

/-- **Explicitly guarded `ℝ`-valued quadratic-loss local asymptotic minimax trace bound**: when the
untruncated minimax risk is finite (each `P n θ` admits integrable squared error and the outer
`liminf` is bounded above uniformly in `c ≥ 0`), the real minimax risk is at least
`Matrix.trace I₀_mat⁻¹`. -/
theorem localAsymptoticMinimax_sq_trace_real
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    {Λ : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω n → ℝ} {I₀_mat : Matrix I₀ I₀ ℝ}
    (hLAN : HasLAN atTop P θ₀ r Δ Λ I₀_mat) (hI₀ : I₀_mat.PosDef)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I₀}
    (hT_meas : ∀ n θ, AEMeasurable (T n) (P n θ))
    {R_max : ℝ}
    (hRisk_bdd : ∀ c ≥ 0, ∀ n, ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ I₀) c,
      ∫ ω, ‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2 ∂(P n (θ₀ + (r n)⁻¹ • h)) ≤ R_max)
    (hRisk_int : ∀ n θ,
      Integrable (fun ω ↦ ‖r n • (T n ω - θ)‖ ^ 2) (P n θ)) :
    Matrix.trace I₀_mat⁻¹ ≤
      sSup ((fun c : ℝ ↦ Filter.liminf (fun n ↦ sSup ((fun h ↦
        ∫ ω, ‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2
          ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop) '' Set.Ici (0 : ℝ)) := by
  let g_real : ℝ → ℝ := fun c ↦ Filter.liminf (fun n ↦ sSup ((fun h ↦
    ∫ ω, ‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2
      ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop
  let g_enn : ℝ → ℝ≥0∞ := fun c ↦ Filter.liminf (fun n ↦ sSup ((fun h ↦
    ∫⁻ ω, ENNReal.ofReal (‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2)
      ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) atTop
  have hb_real (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
      sSup ((fun h ↦ ∫ ω, ‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c) ≤ R_max :=
    csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self hc, rfl⟩⟩ (by
      rintro _ ⟨h'', hh'', rfl⟩; exact hRisk_bdd c hc n h'' hh'')
  have hnn_real (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
      0 ≤ sSup ((fun h ↦ ∫ ω, ‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2
        ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c) :=
    le_csSup_of_le ⟨R_max, by rintro _ ⟨h'', hh'', rfl⟩; exact hRisk_bdd c hc n h'' hh''⟩
      ⟨0, Metric.mem_closedBall_self hc, rfl⟩ (integral_nonneg fun _ ↦ sq_nonneg _)
  have hg_le (c : ℝ) (hc : 0 ≤ c) : g_enn c ≤ ENNReal.ofReal (g_real c) := by
    have hs_le (n : ℕ) : sSup ((fun h ↦
        ∫⁻ ω, ENNReal.ofReal (‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2)
          ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c) ≤
        ENNReal.ofReal (sSup ((fun h ↦
          ∫ ω, ‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2
            ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) := by
      refine sSup_le ?_; rintro _ ⟨h', hh', rfl⟩
      refine (ofReal_integral_eq_lintegral_ofReal (hRisk_int n (θ₀ + (r n)⁻¹ • h'))
        (ae_of_all _ fun _ ↦ sq_nonneg _)).symm.trans_le ?_
      exact ENNReal.ofReal_le_ofReal (le_csSup ⟨R_max, by
        rintro _ ⟨h'', hh'', rfl⟩; exact hRisk_bdd c hc n h'' hh''⟩ ⟨h', hh', rfl⟩)
    have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ sSup ((fun h ↦
        ∫ ω, ‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2
          ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c)) :=
      Filter.isCoboundedUnder_ge_of_le atTop (hb_real c hc)
    have hgr_nn : 0 ≤ g_real c :=
      Filter.le_liminf_of_le hcob (Eventually.of_forall (hnn_real c hc))
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlim_lt : g_real c < g_real c + (ε : ℝ) := lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)
    have hfreq := Filter.frequently_lt_of_liminf_lt hcob hlim_lt
    have hfreq_enn : ∃ᶠ n in atTop, sSup ((fun h ↦
        ∫⁻ ω, ENNReal.ofReal (‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2)
          ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c) ≤
        ENNReal.ofReal (g_real c) + (ε : ℝ≥0∞) := by
      refine hfreq.mono fun n hn ↦ (hs_le n).trans ?_
      calc ENNReal.ofReal (sSup ((fun h ↦ ∫ ω, ‖r n • (T n ω - (θ₀ + (r n)⁻¹ • h))‖ ^ 2
            ∂(P n (θ₀ + (r n)⁻¹ • h))) '' Metric.closedBall 0 c))
        _ ≤ ENNReal.ofReal (g_real c + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hn.le
        _ = ENNReal.ofReal (g_real c) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hgr_nn (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
    exact Filter.liminf_le_of_frequently_le' hfreq_enn
  have hg_real_bdd : BddAbove (g_real '' Set.Ici (0 : ℝ)) := by
    refine ⟨R_max, ?_⟩; rintro _ ⟨c, hc, rfl⟩
    refine Filter.liminf_le_of_le
      (Filter.isBoundedUnder_of ⟨0, hnn_real c hc⟩) fun a₀ ha₀ ↦ ?_
    obtain ⟨n, hn⟩ := (ha₀.and (Eventually.of_forall (hb_real c hc))).exists
    exact hn.1.trans hn.2
  have henn_le : sSup (g_enn '' Set.Ici (0 : ℝ)) ≤
      ENNReal.ofReal (sSup (g_real '' Set.Ici (0 : ℝ))) := by
    refine sSup_le ?_; rintro _ ⟨c, hc, rfl⟩
    exact (hg_le c hc).trans (ENNReal.ofReal_le_ofReal (le_csSup hg_real_bdd ⟨c, hc, rfl⟩))
  have htr_enn := (localAsymptoticMinimax_sq_trace hLAN hI₀ hT_meas).trans henn_le
  have hsup_nn : 0 ≤ sSup (g_real '' Set.Ici (0 : ℝ)) :=
    (Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop (hb_real 0 le_rfl))
      (Eventually.of_forall (hnn_real 0 le_rfl))).trans
      (le_csSup hg_real_bdd ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩)
  exact (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp htr_enn

/-- **Gaussian-shift non-vacuity and minimax attainment witness**: in the 1-dimensional Gaussian
location model `X_n ~ N(θ, (n + 1)⁻¹)`, the identity estimator `T_n = X_n` satisfies `HasLAN` with
Fisher information `I₀_mat = 1` and achieves exact equality
`∫ ‖√(n+1)(X_n - θ_n)‖^2 = Tr(I₀⁻¹) = 1` at every `n` and every local perturbation `h`. -/
theorem exists_localAsymptoticMinimax_witness :
    ∃ (P : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)))
      (_ : ∀ n θ, IsProbabilityMeasure (P n θ))
      (r : ℕ → ℝ) (Δ : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Λ : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (I₀_mat : Matrix (Fin 1) (Fin 1) ℝ)
      (T : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      I₀_mat.PosDef ∧
      HasLAN atTop P 0 r Δ Λ I₀_mat ∧
      (∀ n θ, AEMeasurable (T n) (P n θ)) ∧
      (∀ c ≥ 0, ∀ n, sSup ((fun h ↦ ∫ ω, ‖r n • (T n ω - (0 + (r n)⁻¹ • h))‖ ^ 2
        ∂(P n (0 + (r n)⁻¹ • h))) '' Metric.closedBall 0 c) = Matrix.trace I₀_mat⁻¹) := by
  let I₀_mat : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hI₀ : I₀_mat.PosDef := Matrix.PosDef.one
  let P : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)) :=
    fun n θ ↦ multivariateGaussian θ (((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let hP_prob : ∀ n θ, IsProbabilityMeasure (P n θ) := fun n θ ↦ inferInstance
  let r : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) + 1)
  let Δ : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun n ω ↦ r n • ω
  let Λ : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun n h ω ↦ ⟪h, r n • ω⟫ - ⟪h, h⟫ / 2
  let T : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ω ↦ ω
  have hr_pos (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (by positivity)
  have hS_pos (n : ℕ) : (((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hLAN : HasLAN atTop P 0 r Δ Λ I₀_mat := by
    have hscore : TendstoInDistribution Δ atTop
        (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (fun n ↦ P n 0)
        (multivariateGaussian 0 I₀_mat) := by
      have hlaw (n : ℕ) : (P n 0).map (Δ n) = multivariateGaussian 0 I₀_mat := by
        have h1 := TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin 1)) (hS_pos n).posSemidef
          ((r n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
        have hlin : (fun x : EuclideanSpace ℝ (Fin 1) ↦
            ((r n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x + 0) = Δ n := by
          ext x i; simp [Δ]
        have hcov : ((r n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            (((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            ((r n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).transpose = I₀_mat := by
          rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_one, smul_smul, smul_smul,
            ← sq, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity), one_smul]
        rw [hlin, map_zero, add_zero, hcov] at h1
        exact h1
      refine ⟨fun n ↦ (continuous_const_smul (r n)).measurable.aemeasurable, aemeasurable_id, ?_⟩
      have hpm (n : ℕ) : ((P n 0).map (Δ n)).toProbabilityMeasure =
          ((multivariateGaussian 0 I₀_mat).map id).toProbabilityMeasure :=
        (Measure.toProbabilityMeasure_inj _ _).mpr ((hlaw n).trans Measure.map_id.symm)
      simp_rw [hpm]; exact tendsto_const_nhds
    refine HasLAN.of_tendstoInDistribution hI₀.posSemidef (Eventually.of_forall hr_pos)
      (Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      hscore HasLaw.id (fun _ n ↦ (continuous_const_smul (r n)).measurable.aemeasurable)
      (fun h n ↦ ((continuous_const.inner (continuous_const_smul (r n))).sub
        continuous_const).measurable.aemeasurable) ?_ ?_ ?_
    · intro h; refine Eventually.of_forall fun n ↦ ?_
      dsimp only [P]
      rw [multivariateGaussian_eq_withDensity (hS_pos n),
        multivariateGaussian_eq_withDensity (hS_pos n)]
      exact (withDensity_absolutelyContinuous volume _).trans
        (withDensity_absolutelyContinuous' (measurable_multivariateGaussianPDF _ _).aemeasurable
          (ae_of_all _ fun x ↦ (TauCeti.Probability.multivariateGaussianPDF_pos
            (hS_pos n).det_pos 0 x).ne'))
    · intro h; refine Eventually.of_forall fun n ↦ ?_
      let μ₀ := P n 0
      let θh := 0 + (r n)⁻¹ • h
      have hpdf_eq (x : EuclideanSpace ℝ (Fin 1)) :
          multivariateGaussianPDFReal θh (((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x =
            multivariateGaussianPDFReal 0 (((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x *
              Real.exp (Λ n h x) := by
        simp only [multivariateGaussianPDFReal_def, sub_zero]
        have hSinv : (((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
            ((n : ℝ) + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          refine Matrix.inv_eq_right_inv ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
            inv_mul_cancel₀ (by positivity), one_smul]
        have hlin (y : EuclideanSpace ℝ (Fin 1)) :
            ⟪y, (((n : ℝ) + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin y⟫ =
              ((n : ℝ) + 1) * ⟪y, y⟫ := by
          simp only [Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, PiLp.inner_apply,
            Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hθh : ((n : ℝ) + 1) * ⟪θh, x⟫ = ⟪h, r n • x⟫ ∧
            ((n : ℝ) + 1) * ⟪θh, θh⟫ = ⟪h, h⟫ := by
          dsimp only [θh]; rw [zero_add, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right]
          have hsq : r n ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
          constructor <;> [rw [← hsq]; rw [← hsq]] <;> field_simp [(hr_pos n).ne']
        have hexp :
            -⟪x - θh, ((((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹).toEuclideanLin
                (x - θh)⟫ / 2 =
              -⟪x, ((((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹).toEuclideanLin x⟫ / 2 +
                Λ n h x := by
          have hθh' : ((n : ℝ) + 1) * ⟪x, θh⟫ = ⟪h, r n • x⟫ := by
            rw [real_inner_comm]; exact hθh.1
          rw [hSinv, hlin (x - θh), hlin x, inner_sub_left, inner_sub_right, inner_sub_right]
          dsimp only [Λ]
          linarith only [hθh.1, hθh', hθh.2]
        rw [hexp, Real.exp_add]; ring
      have hm_exp : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (Real.exp (Λ n h x)) :=
        (Real.continuous_exp.comp ((continuous_const.inner
          (continuous_const_smul (r n))).sub continuous_const)).measurable.ennreal_ofReal
      have hwith : P n θh = μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (Λ n h x))) := by
        dsimp only [P, μ₀]
        rw [multivariateGaussian_eq_withDensity (hS_pos n),
          multivariateGaussian_eq_withDensity (hS_pos n),
          ← withDensity_mul (volume : Measure (EuclideanSpace ℝ (Fin 1)))
            (measurable_multivariateGaussianPDF _ _) hm_exp]
        refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Pi.mul_apply, multivariateGaussianPDF_def, hpdf_eq,
          ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
      have hrn_eq := Measure.rnDeriv_withDensity μ₀ hm_exp
      filter_upwards [hrn_eq] with x hx
      change ((P n θh).rnDeriv μ₀ x).toReal = Real.exp (Λ n h x)
      rw [hwith, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    · intro h ε hε
      exact tendsto_const_nhds.congr fun n ↦ by
        have hempty : {x : EuclideanSpace ℝ (Fin 1) |
            ε ≤ |Λ n h x - (⟪h, Δ n x⟫ - 1 / 2 * ⟪h, I₀_mat.toEuclideanLin h⟫)|} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          simpa [Λ, Δ, I₀_mat, Matrix.toLpLin_one, div_eq_inv_mul, sub_self, abs_zero] using hε
        rw [hempty, measureReal_empty]
  refine ⟨P, hP_prob, r, Δ, Λ, I₀_mat, T, hI₀, hLAN, fun _ _ ↦ aemeasurable_id, fun c hc n ↦ ?_⟩
  have hval (h : EuclideanSpace ℝ (Fin 1)) :
      ∫ ω, ‖r n • (T n ω - (0 + (r n)⁻¹ • h))‖ ^ 2 ∂(P n (0 + (r n)⁻¹ • h)) =
        Matrix.trace I₀_mat⁻¹ := by
    have hlaw : (P n (0 + (r n)⁻¹ • h)).map (fun ω ↦ r n • (T n ω - (0 + (r n)⁻¹ • h))) =
        multivariateGaussian 0 I₀_mat⁻¹ := by
      have h1 := TauCeti.Probability.map_affine_multivariateGaussian (0 + (r n)⁻¹ • h)
        (hS_pos n).posSemidef ((r n) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (-(r n • (0 + (r n)⁻¹ • h)))
      have hlin : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          ((r n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin x +
            -(r n • (0 + (r n)⁻¹ • h))) =
          fun ω ↦ r n • (T n ω - (0 + (r n)⁻¹ • h)) := by
        ext x i; simp [T, sub_eq_add_neg]
      have hmean : ((r n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (0 + (r n)⁻¹ • h) +
          -(r n • (0 + (r n)⁻¹ • h)) = 0 := by
        ext i; simp [(hr_pos n).ne']
      have hcov : ((r n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          (((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
          ((r n) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).transpose = I₀_mat⁻¹ := by
        rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_one, smul_smul, smul_smul,
          ← sq, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity), one_smul]
        simp [I₀_mat]
      rw [hlin, hmean, hcov] at h1
      exact h1
    have hmap_int : ∫ ω, ‖r n • (T n ω - (0 + (r n)⁻¹ • h))‖ ^ 2 ∂(P n (0 + (r n)⁻¹ • h)) =
        ∫ x, ‖x‖ ^ 2 ∂((P n (0 + (r n)⁻¹ • h)).map
          (fun ω ↦ r n • (T n ω - (0 + (r n)⁻¹ • h)))) :=
      (integral_map ((continuous_const_smul (r n)).comp
        (continuous_id.sub continuous_const)).measurable.aemeasurable
        (continuous_norm.pow 2).aestronglyMeasurable).symm
    rw [hmap_int, hlaw]
    simpa using TauCeti.Probability.integral_norm_sub_sq_multivariateGaussian hI₀.inv.posSemidef 0
  simp_rw [hval]
  exact le_antisymm
    (csSup_le ⟨_, ⟨0, Metric.mem_closedBall_self hc, rfl⟩⟩ (by rintro _ ⟨_, _, rfl⟩; rfl))
    (le_csSup ⟨Matrix.trace I₀_mat⁻¹, by rintro _ ⟨_, _, rfl⟩; rfl⟩
      ⟨0, Metric.mem_closedBall_self hc, rfl⟩)

/-- **Sharpness counterexample (`IsBowlShaped` symmetry requirement)**: the nonnegative
lower-semicontinuous quasiconvex function `u ↦ if 0 ≤ u 0 then (u 0) ^ 2 else 0` on
`EuclideanSpace ℝ (Fin 1)` has closed convex sublevel sets but is not bowl-shaped because it fails
origin symmetry (`W (-e₀) = 0 ≠ 1 = W e₀`). -/
theorem not_isBowlShaped_unsymmetric_witness :
    let W : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ if 0 ≤ u 0 then (u 0) ^ 2 else 0
    (∀ u, 0 ≤ W u) ∧
    (∀ a : ℝ, 0 ≤ a → IsClosed {u | W u ≤ a} ∧ Convex ℝ {u | W u ≤ a}) ∧
    ¬ IsBowlShaped W := by
  intro W
  refine ⟨fun u ↦ by dsimp [W]; split_ifs <;> positivity, fun a ha ↦ ?_, fun hW ↦ ?_⟩
  · have heq : {u : EuclideanSpace ℝ (Fin 1) | W u ≤ a} =
        {u | u 0 ≤ √a} := by
      ext u; simp only [mem_ofPred_eq]; dsimp only [W]; split_ifs with hu
      · exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h,
          fun h ↦ by simpa [Real.sq_sqrt ha] using pow_le_pow_left₀ hu h 2⟩
      · exact ⟨fun _ ↦ (not_le.mp hu).le.trans (Real.sqrt_nonneg _), fun _ ↦ ha⟩
    rw [heq]
    refine ⟨isClosed_Iic.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0),
      fun u hu v hv t₁ t₂ ht₁ ht₂ _ ↦ ?_⟩
    rw [mem_ofPred_eq] at hu hv ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [Real.sqrt_nonneg a]
  · have h1 := hW.symm_sublevel 0 (show W (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) ≤ 0 by
      simp [W]; norm_num)
    have h2 : (1 : ℝ) ≤ 0 := by simpa [W] using h1
    norm_num at h2

end LocalMinimaxMain

end ProbabilityTheory
