module

public import PaperLib.Probability.SpikedSampleCovariance.StageZeroBias

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Bulk Stieltjes Convergence, Weak ESD Convergence, and Lower Bulk Edge

This module establishes the almost-sure bulk spectral convergence and the lower bulk-edge bound
for the generalized BBP phase transition proof:

1. `ProbabilityTheory.ae_tendsto_resolventTransform_companionSampleCovariance_stdTrunc`:
   pointwise almost-sure convergence of the companion empirical Stieltjes transform for any fixed
   `z ∈ ℂ⁺` to `generalizedCompanionMPStieltjes c H z`.
2. `ProbabilityTheory.ae_tendsto_spectralMeasure_anisotropicSampleCovariance_stdTrunc`:
   almost-sure weak convergence of the bulk anisotropic empirical spectral distribution to
   `generalizedMarchenkoPasturMeasure c H`.
3. `ProbabilityTheory.ae_eventually_nthEigenvalue_bulk_lower`:
   almost-sure lower bulk-edge bound (`hlower` in `bbp_phaseTransition_of_deterministic_limits`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- If `f k ≤ ENNReal.ofReal (g k)` eventually for a summable nonnegative real sequence `g` and
each `f k ≠ ∞`, then `∑' k, f k ≠ ∞`. -/
theorem tsum_ennreal_ne_top_of_eventually_le_ofReal {f : ℕ → ℝ≥0∞} {g : ℕ → ℝ}
    (hfin : ∀ k, f k ≠ ∞) (hg_nn : ∀ k, 0 ≤ g k) (hg_sum : Summable g)
    (hle : ∀ᶠ k in atTop, f k ≤ ENNReal.ofReal (g k)) :
    ∑' k, f k ≠ ∞ := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hle
  have hshift : Summable (fun k ↦ g (k + k₀)) := (summable_nat_add_iff k₀).mpr hg_sum
  have htail : ∑' k, f (k + k₀) ≠ ∞ := by
    have hbd_ne : ∑' k, ENNReal.ofReal (g (k + k₀)) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hg_nn (k + k₀)) hshift]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top hbd_ne ?_
    exact ENNReal.tsum_le_of_sum_range_le fun N ↦
      (Finset.sum_le_sum fun k _ ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k)).trans (sum_le_tsum _)
  have hsplit : ∑' k, f k ≤ (∑ i ∈ Finset.range k₀, f i) + ∑' k, f (k + k₀) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    calc ∑ i ∈ Finset.range N, f i
        ≤ ∑ i ∈ Finset.range (k₀ + N), f i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N k₀))
      _ = (∑ i ∈ Finset.range k₀, f i) + ∑ j ∈ Finset.range N, f (k₀ + j) :=
          Finset.sum_range_add f k₀ N
      _ = (∑ i ∈ Finset.range k₀, f i) + ∑ j ∈ Finset.range N, f (j + k₀) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
      _ ≤ (∑ i ∈ Finset.range k₀, f i) + ∑' k, f (k + k₀) :=
          add_le_add le_rfl (sum_le_tsum _)
  refine ne_top_of_le_ne_top ?_ hsplit
  exact ENNReal.add_ne_top.mpr
    ⟨(ENNReal.sum_lt_top.mpr fun i _ ↦ (hfin i).lt_top).ne, htail⟩

/-- Pointwise lower bound on `Im(m_n(z))` in terms of `‖S‖` and `z`. -/
private lemma im_resolventTransform_spectralMeasure_ge {n : ℕ} [Nonempty (Fin n)]
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {z : ℂ} (hz : 0 < z.im)
    {K : ℝ} (hSK : ‖S‖ ≤ K) :
    z.im / ((K + |z.re|) ^ 2 + z.im ^ 2) ≤
      (resolventTransform (S.spectralMeasure hS.isHermitian : Measure ℝ) z).im := by
  have hμ := isCompactNonnegProbMeasure_spectralMeasure_posSemidef hS
  have _ := hμ.isProbabilityMeasure
  rw [resolventTransform_apply]
  have hint := integrable_resolvent_of_im_ne_zero
    (μ := (S.spectralMeasure hS.isHermitian : Measure ℝ)) hz.ne'
  rw [show (∫ s : ℝ, resolvent (R := ℝ) z s
        ∂(S.spectralMeasure hS.isHermitian : Measure ℝ)).im =
      ∫ s : ℝ, (resolvent (R := ℝ) z s).im
        ∂(S.spectralMeasure hS.isHermitian : Measure ℝ) by
      simpa using (Complex.imCLM.integral_comp_comm hint).symm]
  have hle : ∫ _ : ℝ, z.im / ((K + |z.re|) ^ 2 + z.im ^ 2)
        ∂(S.spectralMeasure hS.isHermitian : Measure ℝ) ≤
      ∫ s : ℝ, (resolvent (R := ℝ) z s).im
        ∂(S.spectralMeasure hS.isHermitian : Measure ℝ) := by
    refine integral_mono_ae (integrable_const _) hint.im
      (hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs ↦ ?_)
    dsimp only
    have him : (resolvent (R := ℝ) z s).im = z.im / ((s - z.re) ^ 2 + z.im ^ 2) := by
      rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_im]
      simp [Complex.normSq_apply, ← sq]
    rw [him]
    have hsu : |s - z.re| ≤ K + |z.re| := by
      have hs_le : s ≤ K :=
        hs.2.trans ((upperSupportEdge_spectralMeasure_posSemidef hS).trans_le hSK)
      calc |s - z.re| ≤ |s| + |z.re| := abs_sub s z.re
        _ = s + |z.re| := by rw [abs_of_nonneg hs.1]
        _ ≤ K + |z.re| := by linarith
    have hsq : (s - z.re) ^ 2 ≤ (K + |z.re|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsu 2
    exact div_le_div_of_nonneg_left hz.le (by positivity) (by linarith)
  simpa [probReal_univ] using hle

/-- **Almost-sure bulk Stieltjes convergence** for
`companionSampleCovariance (B k) (stdTruncMatrix)`: for every fixed `z ∈ ℂ⁺`, the companion
empirical Stieltjes transform converges almost surely to `generalizedCompanionMPStieltjes c H z`. -/
theorem ae_tendsto_resolventTransform_companionSampleCovariance_stdTrunc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] [∀ k, Nonempty (Fin (n k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {U : ℝ} (hU : 0 ≤ U) (hB_norm : ∀ᶠ k in atTop, ‖B k‖ ≤ U)
    (hB_spec : Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦
      resolventTransform
        ((Matrix.companionSampleCovariance (B k)
          (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
            (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
              (stdTruncMatrix X P (p k) (n k) ω)) : Measure ℝ) z)
      atTop (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
  set K_c : ℕ := Nat.ceil c + 1
  set M4' : ℝ := 32 * M₄ + 32
  have hM4'_ge1 : 1 ≤ M4' := by dsimp [M4']; linarith
  let m_fn (k : ℕ) (ω : Ω) : ℂ := resolventTransform
    ((Matrix.companionSampleCovariance (B k)
      (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
        (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
          (stdTruncMatrix X P (p k) (n k) ω)) : Measure ℝ) z
  let mbar (k : ℕ) : ℂ := ∫ ω, m_fn k ω ∂P
  -- Step 1: deterministic equivalent `mk k → generalizedCompanionMPStieltjes c H z`
  let c_seq (k : ℕ) : ℝ := (p k : ℝ) / (n k : ℝ)
  let H_seq (k : ℕ) : Measure ℝ := ((B k).spectralMeasure (hB_psd k).isHermitian : Measure ℝ)
  have hH_seq (k : ℕ) : IsCompactNonnegProbMeasure (H_seq k) :=
    isCompactNonnegProbMeasure_spectralMeasure_posSemidef (hB_psd k)
  let mk (k : ℕ) : ℂ := generalizedCompanionMPStieltjes (c_seq k) (H_seq k) z
  have hmk_lim : Tendsto mk atTop (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hB_norm
    have hB_all : ∃ U_all : ℝ, ∀ k, upperSupportEdge (H_seq k) ≤ U_all := by
      refine ⟨max U ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        fun k ↦ ‖B k‖), fun k ↦ ?_⟩
      refine (upperSupportEdge_spectralMeasure_posSemidef (hB_psd k)).trans_le ?_
      by_cases hk : N₀ ≤ k
      · exact (hN₀ k hk).trans (le_max_left _ _)
      · exact (Finset.le_sup' (f := fun j ↦ ‖B j‖)
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    obtain ⟨U_all, hU_all⟩ := hB_all
    exact tendsto_generalizedCompanionMPStieltjes_of_tendsto (fun k ↦ by positivity)
      hS.aspectRatio_pos.le hS.tendsto_aspectRatio hH_seq hH hU_all hB_spec hz
  -- Step 2: `mbar k - mk k → 0` using `silverstein_stage0_residual_bound` + `SilversteinStability`
  have hmbar_lim : Tendsto mbar atTop (𝓝 (generalizedCompanionMPStieltjes c H z)) := by
    have hev_var : ∀ᶠ k in atTop, 1 / 2 ≤ truncVar X P (n k) :=
      (tendsto_truncVar_one hX hS.sampleSize_pos hS.tendsto_sampleSize_atTop).eventually
        (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hev_mean : ∀ᶠ k in atTop, |truncMean X P (n k)| ≤ 1 := by
      filter_upwards [(tendsto_truncMean_zero hX hS.sampleSize_pos
        hS.tendsto_sampleSize_atTop).eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
      simpa [Real.dist_eq] using hk.le
    have hev_p : ∀ᶠ k in atTop, c_seq k ≤ (K_c : ℝ) := by
      have hlt : c < (K_c : ℝ) := by
        have := Nat.le_ceil c; dsimp [K_c]; push_cast; linarith
      filter_upwards [hS.tendsto_aspectRatio.eventually (Iio_mem_nhds hlt)] with k hk
      exact hk.le
    have hev_op := eventually_measure_l2_opNorm_stdTruncMatrix_gt_le hS hX 1
    set K_0 : ℝ := U * (32 * (K_c : ℝ))
    set c_im : ℝ := (1 / 2 : ℝ) * (z.im / ((K_0 + |z.re|) ^ 2 + z.im ^ 2))
    have hc_im_pos : 0 < c_im := by positivity
    have hev_mbar_lb : ∀ᶠ k in atTop, c_im ≤ ‖mbar k‖ := by
      have hev_small : ∀ᶠ k in atTop, 2 * (K_c : ℝ) * ((n k : ℝ) ^ 1)⁻¹ ≤ 1 / 2 := by
        have ht : Tendsto (fun k ↦ 2 * (K_c : ℝ) * ((n k : ℝ) ^ 1)⁻¹) atTop (𝓝 0) := by
          simpa [pow_one, div_eq_mul_inv] using
            (tendsto_const_nhds (x := 2 * (K_c : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
        exact ht.eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [hev_var, hev_mean, hB_norm, hev_op, hev_small] with k hvar hmean hBk hop hsm
      have hstd := isStandardizedFourthMomentMatrix_stdTruncMatrix hX (p := p k)
        (hS.sampleSize_pos k) hvar hmean
      have hm_int := integrable_resolventTransform_companionSampleCovariance (hB_psd k)
        hstd.aemeasurable_entry hz.ne'
      let f_norm (ω : Ω) : ℝ := ‖((n k : ℝ)⁻¹) •
        (stdTruncMatrix X P (p k) (n k) ω * (stdTruncMatrix X P (p k) (n k) ω)ᵀ)‖
      have hnorm_am : AEMeasurable f_norm P := by
        have hcols : AEMeasurable (fun ω j i ↦ stdTruncMatrix X P (p k) (n k) ω i j) P :=
          aemeasurable_pi_iff.2 (aemeasurable_cols_of_entries hstd.aemeasurable_entry)
        have hmeas_fn : Measurable (fun Y : Fin (n k) → Fin (p k) → ℝ ↦
            ‖((n k : ℝ)⁻¹) • (matrixOfCols Y * (matrixOfCols Y)ᵀ)‖) := by
          refine continuous_norm.measurable.comp (Measurable.of_eval_matrix _ fun a b ↦ ?_)
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
            matrixOfCols_apply, smul_eq_mul]
          exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
            ((measurable_pi_apply a).comp
              (measurable_pi_apply l : Measurable (fun Y : Fin (n k) → Fin (p k) → ℝ ↦ Y l))).mul
              ((measurable_pi_apply b).comp
                (measurable_pi_apply l : Measurable (fun Y : Fin (n k) → Fin (p k) → ℝ ↦ Y l))))
        exact hmeas_fn.comp_aemeasurable hcols
      set E_bad : Set Ω := {ω | (32 * (K_c : ℝ)) < f_norm ω}
      set E_m : Set Ω := {ω | (32 * (K_c : ℝ)) < hnorm_am.mk f_norm ω}
      have hmE : MeasurableSet E_m := measurableSet_lt measurable_const hnorm_am.measurable_mk
      have hE_ae : (E_m : Set Ω) =ᵐ[P] E_bad :=
        hnorm_am.ae_eq_mk.mono fun ω hω ↦ by simp [E_m, E_bad, hω]
      have hP_bad : P.real E_m ≤ 1 / 2 := by
        rw [Measure.real, measure_congr hE_ae]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hop).trans
          ((ENNReal.toReal_ofReal (by positivity)).le.trans hsm)
      have hP_good : 1 / 2 ≤ P.real E_mᶜ := by
        have h1 := measureReal_add_measureReal_compl (μ := P) hmE
        rw [probReal_univ] at h1
        linarith
      have hgood_im (ω : Ω) (hω : ω ∈ E_badᶜ) :
          z.im / ((K_0 + |z.re|) ^ 2 + z.im ^ 2) ≤ (m_fn k ω).im := by
        have hnot : f_norm ω ≤ 32 * (K_c : ℝ) := not_lt.mp hω
        have hS_norm : ‖Matrix.companionSampleCovariance (B k)
            (stdTruncMatrix X P (p k) (n k) ω)‖ ≤ K_0 := by
          set Zk := stdTruncMatrix X P (p k) (n k) ω
          set Yk : Matrix (Fin (p k)) (Fin (n k)) ℝ := (Real.sqrt (n k : ℝ))⁻¹ • Zk
          have hcomp : Matrix.companionSampleCovariance (B k) Zk = Ykᵀ * B k * Yk := by
            rw [Matrix.companionSampleCovariance_def, Matrix.transpose_smul, Matrix.smul_mul,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
              Real.mul_self_sqrt (Nat.cast_nonneg _)]
          have hYY : Yk * Ykᵀ = ((n k : ℝ)⁻¹) • (Zk * Zkᵀ) := by
            simp only [Yk, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          have hT : ‖Ykᵀ‖ = ‖Yk‖ := by
            simp
          have hY_sq : ‖Yk‖ * ‖Yk‖ ≤ 32 * (K_c : ℝ) := by
            have h1 := Matrix.l2_opNorm_conjTranspose_mul_self Ykᵀ
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
              hT, hYY] at h1
            exact h1.symm.trans_le hnot
          calc ‖Matrix.companionSampleCovariance (B k) Zk‖
              = ‖Ykᵀ * B k * Yk‖ := by rw [hcomp]
            _ ≤ ‖Ykᵀ * B k‖ * ‖Yk‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ (‖Ykᵀ‖ * ‖B k‖) * ‖Yk‖ :=
                mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
            _ = ‖B k‖ * (‖Yk‖ * ‖Yk‖) := by rw [hT]; ring
            _ ≤ U * (32 * (K_c : ℝ)) := mul_le_mul hBk hY_sq (by positivity) hU
        exact im_resolventTransform_spectralMeasure_ge
          (Matrix.posSemidef_companionSampleCovariance (hB_psd k) _) hz hS_norm
      have hmbar_im : c_im ≤ (mbar k).im := by
        have hswap : (mbar k).im = ∫ ω, (m_fn k ω).im ∂P := by
          simpa [mbar] using (Complex.imCLM.integral_comp_comm hm_int).symm
        rw [hswap]
        have hle_ind :
            ∫ ω, E_mᶜ.indicator (fun _ ↦ z.im / ((K_0 + |z.re|) ^ 2 + z.im ^ 2)) ω ∂P ≤
              ∫ ω, (m_fn k ω).im ∂P := by
          refine integral_mono_ae ((integrable_const _).indicator hmE.compl)
            (by simpa using Complex.imCLM.integrable_comp hm_int)
            (hnorm_am.ae_eq_mk.mono fun ω hω ↦ ?_)
          by_cases hmem : ω ∈ E_mᶜ
          · rw [Set.indicator_of_mem hmem]
            have hbad : ω ∈ E_badᶜ := by
              change ¬ ((32 * (K_c : ℝ)) < f_norm ω)
              change ¬ ((32 * (K_c : ℝ)) < hnorm_am.mk f_norm ω) at hmem
              rwa [hω]
            exact hgood_im ω hbad
          · rw [Set.indicator_of_notMem hmem]
            exact (MeasureTheory.im_resolventTransform_pos
              (IsProbabilityMeasure.ne_zero _) hz).le
        rw [integral_indicator_const _ hmE.compl, smul_eq_mul] at hle_ind
        exact (mul_le_mul_of_nonneg_right hP_good (by positivity)).trans hle_ind
      exact hmbar_im.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    let res_ub (k : ℕ) : ℝ :=
      (‖z‖ ^ 2 / z.im ^ 2) * U *
        (Real.sqrt (4 * quadMomentConst 0 * M4' * (K_c : ℝ)) /
            (Real.sqrt (n k : ℝ) * z.im) +
          (1 + 32 * burkholderEvenConst 1) / ((n k : ℝ) * z.im))
    have hres_lim : Tendsto res_ub atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ Real.sqrt (4 * quadMomentConst 0 * M4' * (K_c : ℝ)) /
          (Real.sqrt (n k : ℝ) * z.im)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)).atTop_mul_const hz)
      have h2 : Tendsto (fun k ↦ (1 + 32 * burkholderEvenConst 1) /
          ((n k : ℝ) * z.im)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop).atTop_mul_const hz)
      simpa [res_ub] using (h1.add h2).const_mul ((‖z‖ ^ 2 / z.im ^ 2) * U)
    have hdiff_lim : Tendsto (fun k ↦ ‖mbar k - mk k‖) atTop (𝓝 0) := by
      set lb_stab : ℝ := z.im ^ 2 / (z.im ^ 2 + (K_c : ℝ) * U ^ 2)
      have hlb_pos : 0 < lb_stab := by positivity
      set C_stab : ℝ := 2 * z.im⁻¹ / lb_stab
      have hC_stab_nn : 0 ≤ C_stab := by positivity
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using hres_lim.const_mul C_stab)
      have hev_small_res : ∀ᶠ k in atTop, res_ub k ≤ (z.im / 2) * c_im :=
        hres_lim.eventually (Iic_mem_nhds (by positivity))
      filter_upwards [hev_var, hev_mean, hB_norm, hev_p, hev_mbar_lb,
        hev_small_res] with k hvar hmean hBk hck hmbar_lb hres_sm
      have hstd := isStandardizedFourthMomentMatrix_stdTruncMatrix hX (p := p k)
        (hS.sampleSize_pos k) hvar hmean
      have hB_ent_ge1 : 1 ≤ 4 * truncLevel (n k) := by
        linarith [truncLevel_ge_one (hS.sampleSize_pos k)]
      have hZ_bdd (ω : Ω) (i : Fin (p k)) (j : Fin (n k)) :
          |stdTruncMatrix X P (p k) (n k) ω i j| ≤ 4 * truncLevel (n k) := by
        rw [stdTruncMatrix_apply]
        exact abs_stdTruncEntry_le (hS.sampleSize_pos k) hvar
          (hmean.trans (truncLevel_ge_one (hS.sampleSize_pos k))) _
      have hres := silverstein_stage0_residual_bound (hB_psd k) hstd hZ_bdd hB_ent_ge1 hM4'_ge1 hz
      have hres_le_ub :
          ‖1 + z * mbar k - (c_seq k : ℂ) * mbar k *
              ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar k) ∂(H_seq k)‖ ≤ res_ub k := by
        refine hres.trans ?_
        dsimp only [res_ub, c_seq]
        gcongr
        · exact add_nonneg (by positivity)
            (div_nonneg (add_nonneg zero_le_one
              (mul_nonneg (by positivity) (burkholderEvenConst_pos 1).le)) (by positivity))
        · exact mul_nonneg (mul_nonneg (by positivity) (quadMomentConst_pos 0).le) (by linarith)
      have hΔ_le :
          ‖1 + z * mbar k - (c_seq k : ℂ) * mbar k *
              ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * mbar k) ∂(H_seq k)‖ ≤
            (z.im / 2) * ‖mbar k‖ :=
        hres_le_ub.trans (hres_sm.trans (mul_le_mul_of_nonneg_left hmbar_lb (by positivity)))
      have hmbar_im :=
        (mean_companionStieltjes_props (hB_psd k) hstd.aemeasurable_entry hz).2.1
      have hstab := norm_sub_generalizedCompanionMPStieltjes_le_of_mul_eq (c := c_seq k)
        (by positivity) (hH_seq k) hz hmbar_im rfl hΔ_le
      have hmk_norm : ‖mk k‖ ≤ z.im⁻¹ := by
        dsimp only [mk]
        rw [← resolventTransform_generalizedCompanionMPMeasure (by positivity) (hH_seq k) hz]
        have _ := (isCompactNonnegProbMeasure_generalizedCompanionMPMeasure (c := c_seq k)
          (by positivity) (hH_seq k)).isProbabilityMeasure
        simpa [abs_of_pos hz] using norm_resolventTransform_le
          (μ := generalizedCompanionMPMeasure (c_seq k) (H_seq k)) hz.ne'
      have h1sub_ge : lb_stab ≤ 1 - silversteinStabFactor (c_seq k) (H_seq k) (-(mk k)⁻¹) := by
        have hge :=
          (one_sub_silversteinStabFactor_ge (c := c_seq k) (by positivity) (hH_seq k) hz).1
        have hedge : upperSupportEdge (H_seq k) ≤ U :=
          (upperSupportEdge_spectralMeasure_posSemidef (hB_psd k)).trans_le hBk
        have hedge_nn : 0 ≤ upperSupportEdge (H_seq k) := (hH_seq k).upperSupportEdge_nonneg
        have hden_le : z.im ^ 2 + c_seq k * upperSupportEdge (H_seq k) ^ 2 ≤
            z.im ^ 2 + (K_c : ℝ) * U ^ 2 := by
          have hmul : c_seq k * upperSupportEdge (H_seq k) ^ 2 ≤ (K_c : ℝ) * U ^ 2 :=
            mul_le_mul hck (pow_le_pow_left₀ hedge_nn hedge 2) (sq_nonneg _) (by positivity)
          linarith
        exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le).trans hge
      refine hstab.trans ?_
      have hcoef :
          2 * ‖mk k‖ / (1 - silversteinStabFactor (c_seq k) (H_seq k) (-(mk k)⁻¹)) ≤ C_stab :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmk_norm zero_le_two)
          hlb_pos h1sub_ge
      exact mul_le_mul hcoef hres_le_ub (norm_nonneg _) hC_stab_nn
    have hsub_zero : Tendsto (fun k ↦ mbar k - mk k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_lim
    simpa using hsub_zero.add hmk_lim
  -- Step 3: Borel–Cantelli on McDiarmid exponential tail for `m_fn k ω - mbar k`
  have hae_conc : ∀ᵐ ω ∂P, Tendsto (fun k ↦ m_fn k ω - mbar k) atTop (𝓝 0) := by
    have hball : ∀ q : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
        ‖m_fn k ω - mbar k‖ < ((q + 1 : ℕ) : ℝ)⁻¹ := fun q ↦ by
      set ε : ℝ := ((q + 1 : ℕ) : ℝ)⁻¹
      have hε : 0 < ε := by positivity
      let E (k : ℕ) : Set Ω := {ω | ε ≤ ‖m_fn k ω - mbar k‖}
      have hev_var : ∀ᶠ k in atTop, 1 / 2 ≤ truncVar X P (n k) :=
        (tendsto_truncVar_one hX hS.sampleSize_pos hS.tendsto_sampleSize_atTop).eventually
          (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      have hev_mean : ∀ᶠ k in atTop, |truncMean X P (n k)| ≤ 1 := by
        filter_upwards [(tendsto_truncMean_zero hX hS.sampleSize_pos
          hS.tendsto_sampleSize_atTop).eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
        simpa [Real.dist_eq] using hk.le
      have htail_ev : ∀ᶠ k in atTop,
          P (E k) ≤ ENNReal.ofReal (4 * Real.exp (-(n k : ℝ) * z.im ^ 2 * ε ^ 2 / 4)) := by
        filter_upwards [hev_var, hev_mean] with k hvar hmean
        have hstd := isStandardizedFourthMomentMatrix_stdTruncMatrix hX (p := p k)
          (hS.sampleSize_pos k) hvar hmean
        have hmc := measureReal_norm_resolventTransform_companionSampleCovariance_sub_mean_ge_le
          (hB_psd k) hstd.aemeasurable_entry hstd.iIndepFun hz.ne' hε.le
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k))]
        exact ENNReal.ofReal_le_ofReal hmc
      have hsum_ne_top : ∑' k, P (E k) ≠ ∞ := by
        set α : ℝ := z.im ^ 2 * ε ^ 2 / 4
        have hα : 0 < α := by positivity
        have hexp_le (x : ℝ) (hx : 0 < x) : Real.exp (-α * x) ≤ 2 / (α ^ 2 * x ^ 2) := by
          have hpos : 0 < α * x := mul_pos hα hx
          have h1 : (α * x) ^ 2 / 2 ≤ Real.exp (α * x) := by
            have h2 := Real.sum_le_exp_of_nonneg hpos.le 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
              Nat.factorial_two, Nat.cast_ofNat] at h2
            linarith
          rw [show -α * x = -(α * x) by ring, Real.exp_neg,
            inv_le_comm₀ (Real.exp_pos _) (by positivity)]
          calc (2 / (α ^ 2 * x ^ 2))⁻¹ = (α * x) ^ 2 / 2 := by field_simp [hpos.ne']
            _ ≤ Real.exp (α * x) := h1
        have hsum_real :
            Summable (fun k ↦ 4 * Real.exp (-(n k : ℝ) * z.im ^ 2 * ε ^ 2 / 4)) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
            ((summable_inv_sq_of_strictMono hS.sampleSize_pos hn_mono).mul_left (8 / α ^ 2))
          have heq : -(n k : ℝ) * z.im ^ 2 * ε ^ 2 / 4 = -α * (n k : ℝ) := by dsimp [α]; ring
          rw [heq]
          calc 4 * Real.exp (-α * (n k : ℝ))
              ≤ 4 * (2 / (α ^ 2 * (n k : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (hexp_le _ (Nat.cast_pos.mpr (hS.sampleSize_pos k))) (by positivity)
            _ = (8 / α ^ 2) * ((n k : ℝ) ^ 2)⁻¹ := by ring
        exact tsum_ennreal_ne_top_of_eventually_le_ofReal (fun k ↦ measure_ne_top P (E k))
          (fun _ ↦ by positivity) hsum_real htail_ev
      have hbc := ae_eventually_notMem hsum_ne_top
      filter_upwards [hbc] with ω hω
      filter_upwards [hω] with k hk
      exact not_le.mp hk
    filter_upwards [ae_all_iff.mpr hball] with ω hω
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω q)
    exact ⟨N, fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact (hN k hk).trans (by simpa [one_div] using hq)⟩
  filter_upwards [hae_conc] with ω hω
  simpa using hω.add hmbar_lim

/-- **Almost-sure weak ESD convergence of the bulk anisotropic sample covariance**
`anisotropicSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)` to
`generalizedMarchenkoPasturMeasure c H`. -/
theorem ae_tendsto_spectralMeasure_anisotropicSampleCovariance_stdTrunc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {U : ℝ} (hU : 0 ≤ U) (hB_norm : ∀ᶠ k in atTop, ‖B k‖ ≤ U)
    (hB_spec : Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.anisotropicSampleCovariance (B k)
          (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance (B k)
          (stdTruncMatrix X P (p k) (n k) ω)))
      atTop
      (𝓝 ⟨generalizedMarchenkoPasturMeasure c H,
        (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure
          hS.aspectRatio_pos hH).isProbabilityMeasure⟩) := by
  have _ : ∀ k, Nonempty (Fin (n k)) := fun k ↦ ⟨⟨0, hS.sampleSize_pos k⟩⟩
  refine ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform fun z hz ↦ ?_
  have hcomp := ae_tendsto_resolventTransform_companionSampleCovariance_stdTrunc
    hS hn_mono hM₄ hB_psd hH hU hB_norm hB_spec hX hz
  filter_upwards [hcomp] with ω hω
  have hc_pos := hS.aspectRatio_pos
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hz0 : z ≠ 0 := fun h ↦ hz.ne' (by simp [h])
  have hrat : Tendsto (fun k ↦ ((p k : ℂ) / (n k : ℂ))) atTop (𝓝 (c : ℂ)) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hS.tendsto_aspectRatio
    simpa [Function.comp_def] using h1
  have hlim_num :
      Tendsto (fun k ↦
          resolventTransform ((Matrix.companionSampleCovariance (B k)
            (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
              (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
                (stdTruncMatrix X P (p k) (n k) ω)) : Measure ℝ) z -
            (((p k : ℂ) / (n k : ℂ) - 1) / z))
        atTop (𝓝 (generalizedCompanionMPStieltjes c H z - ((c : ℂ) - 1) / z)) :=
    hω.sub ((hrat.sub tendsto_const_nhds).div_const z)
  have hlim_div :
      Tendsto (fun k ↦
          ((p k : ℂ) / (n k : ℂ))⁻¹ *
            (resolventTransform ((Matrix.companionSampleCovariance (B k)
              (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
                (Matrix.isHermitian_companionSampleCovariance (hB_psd k)
                  (stdTruncMatrix X P (p k) (n k) ω)) : Measure ℝ) z -
              (((p k : ℂ) / (n k : ℂ) - 1) / z)))
        atTop (𝓝 ((c : ℂ)⁻¹ * (generalizedCompanionMPStieltjes c H z - ((c : ℂ) - 1) / z))) :=
    ((continuousAt_inv₀ hc_ne).tendsto.comp hrat).mul hlim_num
  have htarget :
      (c : ℂ)⁻¹ * (generalizedCompanionMPStieltjes c H z - ((c : ℂ) - 1) / z) =
        resolventTransform (generalizedMarchenkoPasturMeasure c H) z := by
    rw [← resolventTransform_generalizedCompanionMPMeasure hc_pos.le hH hz,
      resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc_pos hH hz]
    field_simp [hc_ne, hz0]; ring
  rw [htarget] at hlim_div
  refine hlim_div.congr fun k ↦ ?_
  have hp0 : (p k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne'
  have hn0 : (n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.sampleSize_pos k).ne'
  have hid := Matrix.resolventTransform_spectralMeasure_companionSampleCovariance_eq (hB_psd k)
    (stdTruncMatrix X P (p k) (n k) ω) hz.ne'
  rw [hid]
  field_simp [hp0, hn0, hz0]; ring

/-- **Almost-sure lower bulk-edge bound (`hlower`)**: almost surely, for every `ε > 0`, eventually
the `r`-th sample eigenvalue `λ_r(anisotropicSampleCovariance (A k) (nestedMatrixSlice ...))`
exceeds `generalizedMPBulkEdge c H - ε`. -/
theorem ae_eventually_nthEigenvalue_bulk_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hA_psd : ∀ k, (A k).PosSemidef)
    {r : ℕ} {α : Fin r → ℝ} (hα_pos : ∀ i : Fin r, 0 < α i)
    {U₁ : ∀ k, Matrix (Fin (p k)) (Fin r) ℝ}
    {B : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} (hB_psd : ∀ k, (B k).PosSemidef)
    (hdecomp : ∀ᶠ k in atTop, A k = U₁ k * Matrix.diagonal α * (U₁ k)ᵀ + B k)
    {H : Measure ℝ} (hH : IsCompactNonnegProbMeasure H)
    {U : ℝ} (hU : 0 ≤ U) (hB_norm : ∀ᶠ k in atTop, ‖B k‖ ≤ U)
    (hB_spec : Tendsto (fun k ↦ (B k).spectralMeasure (hB_psd k).isHermitian)
      atTop (𝓝 (⟨H, hH.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ)))
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      generalizedMPBulkEdge c H - ε <
        (Matrix.isHermitian_anisotropicSampleCovariance (A k)
          (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue r := by
  have hweak := ae_tendsto_spectralMeasure_anisotropicSampleCovariance_stdTrunc
    hS hn_mono hM₄ hB_psd hH hU hB_norm hB_spec hX
  have htrunc := ae_tendsto_l2_opNorm_nestedMatrixSlice_sub_stdTruncMatrix hS hn_mono hM₄ hX
  have hop := ae_eventually_l2_opNorm_stdTruncMatrix_le hS hn_mono hX
  set b := generalizedMPBulkEdge c H
  set μ := generalizedMarchenkoPasturMeasure c H
  have hμ_cnp := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hS.aspectRatio_pos hH
  have _ : IsProbabilityMeasure μ := hμ_cnp.isProbabilityMeasure
  have hb_eq : upperSupportEdge μ = b :=
    upperSupportEdge_generalizedMarchenkoPasturMeasure_eq_generalizedMPBulkEdge hH
      hS.aspectRatio_pos
  have hb_mem : b ∈ μ.support := hb_eq ▸ hμ_cnp.mem_support_upperSupportEdge
  filter_upwards [hweak, htrunc, hop] with ω hω_weak hω_trunc hω_op
  intro ε hε
  let φ : ℝ → ℝ := fun x ↦ max 0 (min 1 ((x - (b - ε / 2)) / (ε / 4)))
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const (ε / 4)))
  have hφ_nn (x : ℝ) : 0 ≤ φ x := le_max_left 0 _
  have hφ_le1 (x : ℝ) : φ x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  have hφ_bdd (x : ℝ) : ‖φ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn x)]; exact hφ_le1 x
  let bcf := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ_cont 1 hφ_bdd
  have hδ_pos : 0 < ∫ x, bcf x ∂μ := by
    have _ : IsFiniteMeasure μ := inferInstance
    have hpos_open : 0 < μ (Ioi (b - ε / 4)) :=
      (Measure.mem_support_iff_forall b).mp hb_mem (Ioi (b - ε / 4))
        (isOpen_Ioi.mem_nhds (show b - ε / 4 < b by linarith))
    have hreal_pos : 0 < μ.real (Ioi (b - ε / 4)) :=
      ENNReal.toReal_pos hpos_open.ne' (measure_ne_top μ _)
    have hle : ∫ x, (Ioi (b - ε / 4)).indicator (fun _ ↦ (1 : ℝ)) x ∂μ ≤ ∫ x, bcf x ∂μ := by
      refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
        (bcf.integrable (μ := μ)) fun x ↦ ?_
      by_cases hx : x ∈ Ioi (b - ε / 4)
      · rw [Set.indicator_of_mem hx]
        have hge : 1 ≤ (x - (b - ε / 2)) / (ε / 4) := by
          rw [one_le_div (by positivity)]; linarith [Set.mem_Ioi.mp hx]
        simp [bcf, φ, min_eq_left hge]
      · rw [Set.indicator_of_notMem hx]; exact hφ_nn x
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one] at hle
    exact hreal_pos.trans_le hle
  have hint_lim : Tendsto (fun k ↦ ∫ x, bcf x ∂((Matrix.anisotropicSampleCovariance (B k)
        (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
      (Matrix.isHermitian_anisotropicSampleCovariance (B k)
        (stdTruncMatrix X P (p k) (n k) ω)) : Measure ℝ)) atTop (𝓝 (∫ x, bcf x ∂μ)) := by
    simpa using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω_weak) bcf
  have hev_mass : ∀ᶠ k in atTop, (∫ x, bcf x ∂μ) / 2 <
      ∫ x, bcf x ∂((Matrix.anisotropicSampleCovariance (B k)
        (stdTruncMatrix X P (p k) (n k) ω)).spectralMeasure
      (Matrix.isHermitian_anisotropicSampleCovariance (B k)
        (stdTruncMatrix X P (p k) (n k) ω)) : Measure ℝ) :=
    hint_lim.eventually (Ioi_mem_nhds (by linarith))
  have hev_p_big : ∀ᶠ k in atTop,
      ((r + 1 : ℕ) : ℝ) ≤ ((∫ x, bcf x ∂μ) / 2) * (p k : ℝ) := by
    have ht := (tendsto_natCast_atTop_atTop.comp hS.tendsto_featureDim_atTop).const_mul_atTop
      (by positivity : 0 < (∫ x, bcf x ∂μ) / 2)
    exact ht.eventually (eventually_ge_atTop _)
  have hev_pert : ∀ᶠ k in atTop,
      ‖Matrix.anisotropicSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω) -
        Matrix.anisotropicSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)‖ < ε / 2 := by
    have hnorm_diff : Tendsto (fun k ↦
        U * ‖(Real.sqrt (n k : ℝ))⁻¹ • (nestedMatrixSlice X (p k) (n k) ω -
            stdTruncMatrix X P (p k) (n k) ω)‖ *
          (2 * Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ)) + 1)) atTop (𝓝 0) := by
      simpa using (hω_trunc.const_mul U).mul_const
        (2 * Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ)) + 1)
    filter_upwards [hB_norm, hω_op, hω_trunc.eventually (Iio_mem_nhds zero_lt_one),
      hnorm_diff.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))] with k hBk hop_k htr1 hnd
    have hraw_le :
        ‖(Real.sqrt (n k : ℝ))⁻¹ • nestedMatrixSlice X (p k) (n k) ω‖ ≤
          Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ)) + 1 := by
      have hsplit : (Real.sqrt (n k : ℝ))⁻¹ • nestedMatrixSlice X (p k) (n k) ω =
          (Real.sqrt (n k : ℝ))⁻¹ • (nestedMatrixSlice X (p k) (n k) ω -
            stdTruncMatrix X P (p k) (n k) ω) +
          (Real.sqrt (n k : ℝ))⁻¹ • stdTruncMatrix X P (p k) (n k) ω := by
        rw [smul_sub, sub_add_cancel]
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    have hpert := Matrix.l2_opNorm_anisotropicSampleCovariance_sub_le (hB_psd k)
      (nestedMatrixSlice X (p k) (n k) ω) (stdTruncMatrix X P (p k) (n k) ω)
    calc ‖Matrix.anisotropicSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω) -
            Matrix.anisotropicSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)‖
        ≤ ‖B k‖ * ‖(Real.sqrt (n k : ℝ))⁻¹ • (nestedMatrixSlice X (p k) (n k) ω -
              stdTruncMatrix X P (p k) (n k) ω)‖ *
            (‖(Real.sqrt (n k : ℝ))⁻¹ • nestedMatrixSlice X (p k) (n k) ω‖ +
              ‖(Real.sqrt (n k : ℝ))⁻¹ • stdTruncMatrix X P (p k) (n k) ω‖) := hpert
      _ ≤ U * ‖(Real.sqrt (n k : ℝ))⁻¹ • (nestedMatrixSlice X (p k) (n k) ω -
              stdTruncMatrix X P (p k) (n k) ω)‖ *
            (2 * Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ)) + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hBk (norm_nonneg _))
            (by linarith) (by positivity) (by positivity)
      _ < ε / 2 := hnd
  filter_upwards [hev_mass, hev_p_big, hev_pert, hdecomp,
    hS.tendsto_featureDim_atTop.eventually_gt_atTop r,
    hS.tendsto_sampleSize_atTop.eventually_gt_atTop r] with k hmass hp_big hpert hdk hpr hnr
  -- Step A: `b - ε/2 < λ_r(anisotropicSampleCovariance (B k) (stdTruncMatrix ...))`
  set S_Bt := Matrix.anisotropicSampleCovariance (B k) (stdTruncMatrix X P (p k) (n k) ω)
  have hS_Bt_H := Matrix.isHermitian_anisotropicSampleCovariance (B k)
    (stdTruncMatrix X P (p k) (n k) ω)
  have hlam_Bt : b - ε / 2 < hS_Bt_H.nthEigenvalue r := by
    rw [Matrix.integral_spectralMeasure S_Bt hS_Bt_H, Fintype.card_fin, smul_eq_mul] at hmass
    have hcard_gt :
        r < (Finset.univ.filter fun i : Fin (p k) ↦ b - ε / 2 < hS_Bt_H.eigenvalues i).card := by
      have hsum_le :
          ∑ i : Fin (p k), bcf (hS_Bt_H.eigenvalues i) ≤
            ((Finset.univ.filter fun i : Fin (p k) ↦
              b - ε / 2 < hS_Bt_H.eigenvalues i).card : ℝ) := by
        calc ∑ i : Fin (p k), bcf (hS_Bt_H.eigenvalues i)
            ≤ ∑ i : Fin (p k), if b - ε / 2 < hS_Bt_H.eigenvalues i then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs with hi
              · exact hφ_le1 _
              · have hle : (hS_Bt_H.eigenvalues i - (b - ε / 2)) / (ε / 4) ≤ 0 :=
                  div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
                have hmin : min 1 ((hS_Bt_H.eigenvalues i - (b - ε / 2)) / (ε / 4)) ≤ 0 :=
                  (min_le_right _ _).trans hle
                simp [bcf, φ, max_eq_left hmin]
          _ = ((Finset.univ.filter fun i : Fin (p k) ↦
                b - ε / 2 < hS_Bt_H.eigenvalues i).card : ℝ) := by simp
      have hp_pos : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr (hS.featureDim_pos k)
      have h1 : ((∫ x, bcf x ∂μ) / 2) * (p k : ℝ) <
          ((Finset.univ.filter fun i : Fin (p k) ↦
            b - ε / 2 < hS_Bt_H.eigenvalues i).card : ℝ) := by
        have h2 := (lt_inv_mul_iff₀ hp_pos).mp hmass
        linarith
      have h3 : ((r + 1 : ℕ) : ℝ) <
          ((Finset.univ.filter fun i : Fin (p k) ↦
            b - ε / 2 < hS_Bt_H.eigenvalues i).card : ℝ) :=
        hp_big.trans_lt h1
      have h4 : r + 1 < (Finset.univ.filter fun i : Fin (p k) ↦
          b - ε / 2 < hS_Bt_H.eigenvalues i).card := by exact_mod_cast h3
      omega
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (p k))))
    have hcard₀ :
        r < (Finset.univ.filter fun i : Fin (Fintype.card (Fin (p k))) ↦
          b - ε / 2 < hS_Bt_H.eigenvalues₀ i).card := by
      have hbij :
          (Finset.univ.filter fun i : Fin (p k) ↦ b - ε / 2 < hS_Bt_H.eigenvalues i).card =
          (Finset.univ.filter fun i : Fin (Fintype.card (Fin (p k))) ↦
            b - ε / 2 < hS_Bt_H.eigenvalues₀ i).card := by
        refine Finset.card_bij (fun i _ ↦ e.symm i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have heq : hS_Bt_H.eigenvalues i = hS_Bt_H.eigenvalues₀ (e.symm i) := by
            simpa [e] using hS_Bt_H.eigenvalues_apply_equivOfCardEq (e.symm i)
          rwa [← heq]
        · intro a _ b _ h; exact e.symm.injective h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨e j, ?_, e.symm_apply_apply j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : hS_Bt_H.eigenvalues (e j) = hS_Bt_H.eigenvalues₀ j :=
            hS_Bt_H.eigenvalues_apply_equivOfCardEq j
          rwa [heq]
      omega
    have hr_lt : r < Fintype.card (Fin (p k)) := by simpa using hpr
    rw [hS_Bt_H.nthEigenvalue_of_lt hr_lt]
    by_contra! hle
    have hsub : (Finset.univ.filter fun i : Fin (Fintype.card (Fin (p k))) ↦
        b - ε / 2 < hS_Bt_H.eigenvalues₀ i) ⊆
        Finset.univ.filter fun i : Fin (Fintype.card (Fin (p k))) ↦ i.val < r := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra! hge
      have := hS_Bt_H.eigenvalues₀_antitone
        (show (⟨r, hr_lt⟩ : Fin (Fintype.card (Fin (p k)))) ≤ i from hge)
      linarith
    have hcard_r :
        (Finset.univ.filter fun i : Fin (Fintype.card (Fin (p k))) ↦ i.val < r).card ≤ r := by
      have hinj :
          (Finset.univ.filter fun i : Fin (Fintype.card (Fin (p k))) ↦ i.val < r).card =
            (Finset.range r).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm
          have hmr := Finset.mem_range.mp hm
          exact ⟨⟨m, hmr.trans hr_lt⟩, by simp [hmr], rfl⟩
      rw [hinj, Finset.card_range]
    have := (Finset.card_le_card hsub).trans hcard_r
    omega
  -- Step B: Weyl transfer `Z̃ → Z` for `B k`: `b - ε < λ_r(anisotropicSampleCovariance (B k) Zk)`
  set S_B := Matrix.anisotropicSampleCovariance (B k) (nestedMatrixSlice X (p k) (n k) ω)
  have hS_B_H := Matrix.isHermitian_anisotropicSampleCovariance (B k)
    (nestedMatrixSlice X (p k) (n k) ω)
  have hlam_B : b - ε < hS_B_H.nthEigenvalue r := by
    have hr_lt : r < Fintype.card (Fin (p k)) := by simpa using hpr
    have hweyl := hS_B_H.abs_eigenvalues₀_sub_le_norm hS_Bt_H ⟨r, hr_lt⟩
    rw [hS_B_H.nthEigenvalue_of_lt hr_lt]
    rw [hS_Bt_H.nthEigenvalue_of_lt hr_lt] at hlam_Bt
    linarith [(abs_lt.mp (hweyl.trans_lt hpert)).1]
  -- Step C: PSD monotonicity `λ_r(anisotropic B) ≤ λ_r(anisotropic A)` via companion matrices
  have hcomp_mono :
      hS_B_H.nthEigenvalue r ≤
        (Matrix.isHermitian_anisotropicSampleCovariance (A k)
          (nestedMatrixSlice X (p k) (n k) ω)).nthEigenvalue r := by
    rw [Matrix.nthEigenvalue_anisotropicSampleCovariance_eq_companion (hB_psd k) _ r,
      Matrix.nthEigenvalue_anisotropicSampleCovariance_eq_companion (hA_psd k) _ r]
    set Zk := nestedMatrixSlice X (p k) (n k) ω
    set Wk : Matrix (Fin (n k)) (Fin r) ℝ := (Real.sqrt (n k : ℝ))⁻¹ • (Zkᵀ * U₁ k)
    set Pmat : Matrix (Fin (n k)) (Fin (n k)) ℝ := Wk * Matrix.diagonal α * Wkᵀ
    have hsplit : Matrix.companionSampleCovariance (A k) Zk =
        Matrix.companionSampleCovariance (B k) Zk + Pmat := by
      rw [Matrix.companionSampleCovariance_def, hdk, Matrix.mul_add, Matrix.add_mul, smul_add,
        add_comm, Matrix.companionSampleCovariance_def]
      congr 1
      dsimp only [Pmat, Wk]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), Matrix.transpose_mul,
        Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hP_psd : Pmat.PosSemidef := by
      simpa [Pmat, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ (hα_pos i).le).mul_mul_conjTranspose_same Wk
    have hnegP_H : (-Pmat).IsHermitian := hP_psd.isHermitian.neg
    have hr_n : r < Fintype.card (Fin (n k)) := by simpa using hnr
    have h0_n : 0 < Fintype.card (Fin (n k)) := Nat.zero_lt_of_lt hr_n
    have hSB_eq : Matrix.companionSampleCovariance (B k) Zk =
        Matrix.companionSampleCovariance (A k) Zk + (-Pmat) := by
      rw [hsplit]; abel
    have hA_H := Matrix.isHermitian_companionSampleCovariance (hA_psd k) Zk
    have hB_H := Matrix.isHermitian_companionSampleCovariance (hB_psd k) Zk
    have hweyl_add := hA_H.eigenvalues₀_add_le hnegP_H
      (i := ⟨r, hr_n⟩) (j := ⟨0, h0_n⟩) (k := ⟨r, hr_n⟩) (by simp)
    have hneg_nonpos : hnegP_H.eigenvalues₀ ⟨0, h0_n⟩ ≤ 0 := by
      let idx := Fintype.equivOfCardEq
        (Fintype.card_fin (Fintype.card (Fin (n k)))) ⟨0, h0_n⟩
      have heig_eq : hnegP_H.eigenvalues idx = hnegP_H.eigenvalues₀ ⟨0, h0_n⟩ :=
        hnegP_H.eigenvalues_apply_equivOfCardEq ⟨0, h0_n⟩
      set v : Fin (n k) → ℝ := (hnegP_H.eigenvectorBasis idx).ofLp
      have hray : star v ⬝ᵥ ((-Pmat) *ᵥ v) = hnegP_H.eigenvalues₀ ⟨0, h0_n⟩ := by
        have hmul : (-Pmat) *ᵥ v = hnegP_H.eigenvalues₀ ⟨0, h0_n⟩ • v := by
          rw [← heig_eq]
          exact hnegP_H.mulVec_eigenvectorBasis idx
        rw [hmul, dotProduct_smul, smul_eq_mul]
        have hnorm1 : star v ⬝ᵥ v = 1 := by
          have h1 := hnegP_H.eigenvectorBasis.orthonormal.1 idx
          have hinner : @inner ℝ _ _ (hnegP_H.eigenvectorBasis idx)
              (hnegP_H.eigenvectorBasis idx) = 1 := by
            rw [real_inner_self_eq_norm_sq, h1, one_pow]
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
          exact hinner
        rw [hnorm1, mul_one]
      have hpos : 0 ≤ star v ⬝ᵥ (Pmat *ᵥ v) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP_psd).2 v
      rw [Matrix.neg_mulVec, dotProduct_neg] at hray
      linarith
    have heq_B : hB_H.eigenvalues₀ ⟨r, hr_n⟩ = (hA_H.add hnegP_H).eigenvalues₀ ⟨r, hr_n⟩ :=
      congrFun (Matrix.IsHermitian.eigenvalues₀_congr hSB_eq hB_H (hA_H.add hnegP_H)) ⟨r, hr_n⟩
    rw [hB_H.nthEigenvalue_of_lt hr_n, hA_H.nthEigenvalue_of_lt hr_n, heq_B]
    linarith
  exact hlam_B.trans_le hcomp_mono

end ProbabilityTheory
