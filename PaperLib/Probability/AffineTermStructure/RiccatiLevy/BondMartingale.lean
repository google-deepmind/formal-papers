module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.BondGenerator

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Duhamel Undiscounting and Exponential-Test Martingale Problem

This module formalizes, proving via a
pathwise Duhamel formula and Fubini–Tonelli theorem the undiscounted exponential-test martingale
problem `martingale_expNegTest_bondGen` for `(bondGenF R P, bondGenR R P - 1)`.

## Main declarations

* `ProbabilityTheory.martingale_expNegTest_bondGen`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma integral_eq_bondPhi_bondPsi
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 ≤ lam) {u : ℝ} (hu : 0 ≤ u) :
    bondPhi R P u.toNNReal lam =
      (∫ r in (0 : ℝ)..u, bondGenF R P (bondPsi R P r.toNNReal lam)) ∧
    bondPsi R P u.toNNReal lam - lam =
      ∫ r in (0 : ℝ)..u, bondGenR R P (bondPsi R P r.toNNReal lam) := by
  have hc_phi : Continuous (fun r : ℝ ↦ bondPhi R P r.toNNReal lam) :=
    (continuous_bondPhi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam).comp
      continuous_real_toNNReal
  have hc_psi : Continuous (fun r : ℝ ↦ bondPsi R P r.toNNReal lam) :=
    (continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam).comp
      continuous_real_toNNReal
  have hc_dF : Continuous (fun r : ℝ ↦ bondGenF R P (bondPsi R P r.toNNReal lam)) :=
    (continuousOn_bondGenF hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart).comp_continuous
      hc_psi fun r ↦ bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart r.toNNReal hlam
  have hc_dR : Continuous (fun r : ℝ ↦ bondGenR R P (bondPsi R P r.toNNReal lam)) :=
    (continuousOn_bondGenR hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart).comp_continuous
      hc_psi fun r ↦ bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart r.toNNReal hlam
  have hdr_phi : ∀ r ∈ Ioo (0 : ℝ) u,
      HasDerivWithinAt (fun s : ℝ ↦ bondPhi R P s.toNNReal lam)
        (bondGenF R P (bondPsi R P r.toNNReal lam)) (Ioi r) r := fun r hr ↦ by
    have hψ_nn := bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart r.toNNReal hlam
    have hd0 := hasDerivWithinAt_bondPhi_zero hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      hψ_nn
    have hsl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hd0.mono Ioi_subset_Ici_self)
    have ht0 : Tendsto (fun s : ℝ ↦ s - r) (𝓝[>] r) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ s - r) := continuous_id.sub continuous_const
      have h1 := (hc.tendsto r).mono_left (nhdsWithin_le_nhds (s := Ioi r))
      rwa [sub_self] at h1
    have hsub : Tendsto (fun s : ℝ ↦ s - r) (𝓝[>] r) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
        (eventually_nhdsWithin_of_forall fun s (hs : r < s) ↦ sub_pos.mpr hs)
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    refine (hsl.comp hsub).congr' (eventually_nhdsWithin_of_forall fun s (hs : r < s) ↦ ?_)
    have hadd_nn : s.toNNReal = r.toNNReal + (s - r).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal s (hr.1.trans hs).le,
        Real.coe_toNNReal r hr.1.le, Real.coe_toNNReal (s - r) (sub_pos.mpr hs).le]
      ring
    have hsemi := bondPhi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      r.toNNReal (s - r).toNNReal hlam
    dsimp only [Function.comp_apply]
    rw [slope_def_module, slope_def_module, sub_zero, Real.toNNReal_zero,
      bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hψ_nn, sub_zero, hadd_nn, hsemi,
      add_sub_cancel_left]
  have hdr_psi : ∀ r ∈ Ioo (0 : ℝ) u,
      HasDerivWithinAt (fun s : ℝ ↦ bondPsi R P s.toNNReal lam)
        (bondGenR R P (bondPsi R P r.toNNReal lam)) (Ioi r) r := fun r hr ↦ by
    have hψ_nn := bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart r.toNNReal hlam
    have hd0 := hasDerivWithinAt_bondPsi_zero hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      hψ_nn
    have hsl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hd0.mono Ioi_subset_Ici_self)
    have ht0 : Tendsto (fun s : ℝ ↦ s - r) (𝓝[>] r) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ s - r) := continuous_id.sub continuous_const
      have h1 := (hc.tendsto r).mono_left (nhdsWithin_le_nhds (s := Ioi r))
      rwa [sub_self] at h1
    have hsub : Tendsto (fun s : ℝ ↦ s - r) (𝓝[>] r) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
        (eventually_nhdsWithin_of_forall fun s (hs : r < s) ↦ sub_pos.mpr hs)
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    refine (hsl.comp hsub).congr' (eventually_nhdsWithin_of_forall fun s (hs : r < s) ↦ ?_)
    have hadd_nn : s.toNNReal = r.toNNReal + (s - r).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal s (hr.1.trans hs).le,
        Real.coe_toNNReal r hr.1.le, Real.coe_toNNReal (s - r) (sub_pos.mpr hs).le]
      ring
    have hsemi := bondPsi_add hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      r.toNNReal (s - r).toNNReal hlam
    dsimp only [Function.comp_apply]
    rw [slope_def_module, slope_def_module, sub_zero, Real.toNNReal_zero,
      bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hψ_nn, hadd_nn, hsemi]
  have hftc_phi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu
    hc_phi.continuousOn hdr_phi (hc_dF.intervalIntegrable 0 u)
  have hftc_psi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu
    hc_psi.continuousOn hdr_psi (hc_dR.intervalIntegrable 0 u)
  rw [Real.toNNReal_zero, bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam, sub_zero] at hftc_phi
  rw [Real.toNNReal_zero, bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam] at hftc_psi
  exact ⟨hftc_phi.symm, hftc_psi.symm⟩

private lemma undiscounted_duhamel_identity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, Real.exp (-lam * R t ω) ∂(P x) -
        Real.exp (-bondPhi R P t lam - bondPsi R P t lam * x) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        ∫ ω, R s.toNNReal ω * Real.exp (-bondPhi R P (t - s.toNNReal) lam -
          bondPsi R P (t - s.toNNReal) lam * R s.toNNReal ω) ∂(P x) := by
  let _ := hM.isProbabilityMeasure hx
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · rw [NNReal.coe_zero, intervalIntegral.integral_same,
      bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le,
      bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le, neg_zero]
    have hae : (fun ω ↦ Real.exp (-lam * R 0 ω)) =ᵐ[P x] fun _ ↦ Real.exp (-lam * x) :=
      (hM.ae_init hx).mono fun ω hω ↦ by
        dsimp only
        rw [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    exact sub_eq_zero.mpr (congrArg Real.exp (by ring))
  · have hc_psi : ContinuousOn (fun s : ℝ ↦ bondPsi R P (t - s.toNNReal) lam) (Icc 0 (t : ℝ)) :=
      ((continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam.le).comp
        (continuous_const.sub continuous_real_toNNReal : Continuous fun s : ℝ ↦ t - s.toNNReal))
        |>.continuousOn
    obtain ⟨s_min, _, hmin_le⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr t.coe_nonneg) hc_psi
    let m_t : ℝ := bondPsi R P (t - s_min.toNNReal) lam
    have hm_pos : 0 < m_t := bondPsi_pos hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart _ hlam
    let R_pos : ℝ≥0 → Ω → ℝ := fun u ω ↦ max 0 (R u ω)
    have hprog_R : IsStronglyProgressive ℱ R_pos :=
      MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
        (fun u ↦ (continuous_const.max continuous_id).comp_stronglyMeasurable
          (hM.stronglyAdapted u))
        (fun ω u ↦ (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
          ((hM.isCadlag ω).isRightContinuous u))
    let I_pos : ℝ≥0 → Ω → ℝ := fun u ω ↦ ∫ r in (0 : ℝ)..(u : ℝ), R_pos r.toNNReal ω
    have hprog_I : IsStronglyProgressive ℱ I_pos :=
      MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
        hprog_R.stronglyAdapted_timeIntegral
        (fun ω u ↦ by
          let yPath : SkorokhodSpace ℝ := ⟨fun r ↦ R_pos r ω,
            ⟨fun r ↦ (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
              ((hM.isCadlag ω).isRightContinuous r),
              fun r ↦ by
                obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT r
                exact ⟨_, (continuous_const.max continuous_id).continuousAt.tendsto.comp hl⟩⟩⟩
          have hc : Continuous (fun r : ℝ ↦ ∫ q in (0 : ℝ)..r, R_pos q.toNNReal ω) :=
            intervalIntegral.continuous_primitive (fun a b ↦ yPath.intervalIntegrable a b) 0
          exact (hc.comp NNReal.continuous_coe).continuousWithinAt)
    let G_prod (p : ℝ × Ω) : ℝ :=
      R_pos (min p.1.toNNReal t) p.2 *
        Real.exp (-(I_pos t p.2 - I_pos (min p.1.toNNReal t) p.2) - lam * R_pos t p.2)
    have hG_sm : StronglyMeasurable G_prod := by
      have hm1 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
          (fun p : ℝ × Ω ↦ R_pos (min p.1.toNNReal t) p.2) :=
        (hprog_R t).comp_measurable
          (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
            (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd)
      have hm2 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
          (fun p : ℝ × Ω ↦ I_pos (min p.1.toNNReal t) p.2) :=
        (hprog_I t).comp_measurable
          (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
            (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd)
      have hm1' := hm1.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le t))
      have hm2' := hm2.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le t))
      have hmIt : StronglyMeasurable (fun p : ℝ × Ω ↦ I_pos t p.2) :=
        ((hprog_R.stronglyAdapted_timeIntegral t).mono (ℱ.le t)).comp_measurable measurable_snd
      have hmRt : StronglyMeasurable (fun p : ℝ × Ω ↦ R_pos t p.2) :=
        (((continuous_const.max continuous_id).comp_stronglyMeasurable
          (hM.stronglyAdapted t)).mono (ℱ.le t)).comp_measurable measurable_snd
      exact hm1'.mul (Real.continuous_exp.comp_stronglyMeasurable
        (((hmIt.sub hm2').neg).sub (hmRt.const_mul lam)))
    have hslice : ∀ s ∈ Ioc (0 : ℝ) (t : ℝ),
        Integrable (fun ω ↦ G_prod (s, ω)) (P x) ∧
        (∫ ω, G_prod (s, ω) ∂(P x)) =
          (∫ ω, R s.toNNReal ω * Real.exp (-bondPhi R P (t - s.toNNReal) lam -
            bondPsi R P (t - s.toNNReal) lam * R s.toNNReal ω) ∂(P x)) ∧
        (∫ ω, ‖G_prod (s, ω)‖ ∂(P x)) ≤ 1 / m_t := fun s hs ↦ by
      have hst : s.toNNReal ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
        exact hs.2
      have hψ_ge : m_t ≤ bondPsi R P (t - s.toNNReal) lam :=
        hmin_le ⟨hs.1.le, hs.2⟩
      let Y_s (ω : Ω) : ℝ :=
        Real.exp (-(∫ r in (s.toNNReal : ℝ)..(t : ℝ), R r.toNNReal ω) - lam * R t ω)
      have hY_sm : StronglyMeasurable Y_s := by
        have hadp_I :=
          (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
            hM.stronglyAdapted
            (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
        have hdiff : ∀ ω, (∫ r in (s.toNNReal : ℝ)..(t : ℝ), R r.toNNReal ω) =
            (∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) -
              ∫ r in (0 : ℝ)..(s.toNNReal : ℝ), R r.toNNReal ω := fun ω ↦ by
          let xPath : SkorokhodSpace ℝ := ⟨fun r ↦ R r ω, hM.isCadlag ω⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (xPath.intervalIntegrable 0 (s.toNNReal : ℝ))
            (xPath.intervalIntegrable (s.toNNReal : ℝ) (t : ℝ))
          dsimp only [xPath, SkorokhodSpace.coe_mk] at hadj
          linarith
        have heq : Y_s = fun ω ↦ Real.exp (-((∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) -
            ∫ r in (0 : ℝ)..(s.toNNReal : ℝ), R r.toNNReal ω) - lam * R t ω) := by
          funext ω
          dsimp only [Y_s]
          rw [hdiff ω]
        rw [heq]
        exact Real.continuous_exp.comp_stronglyMeasurable
          ((((hadp_I t).mono (ℱ.le t)).sub ((hadp_I s.toNNReal).mono (ℱ.le _))).neg.sub
            (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul lam))
      have hY_int : Integrable Y_s (P x) :=
        Integrable.of_bound hY_sm.aestronglyMeasurable 1 ((hM.ae_nonneg hx).mono fun ω hω ↦ by
          dsimp only [Y_s]
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          have hI := intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr hst)
            fun r _ ↦ hω r.toNNReal
          linarith [mul_nonneg hlam.le (hω t)])
      have hce := condExp_exp_disc_eq_bond hM hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
        hx hst hlam.le
      let W_n (n : ℕ) (ω : Ω) : ℝ := min (n : ℝ) (R_pos s.toNNReal ω)
      have hWn_sm : ∀ n, StronglyMeasurable[ℱ s.toNNReal] (W_n n) := fun n ↦
        (continuous_const.min (continuous_const.max continuous_id)).comp_stronglyMeasurable
          (hM.stronglyAdapted s.toNNReal)
      have hWnY_int : ∀ n, Integrable (W_n n * Y_s) (P x) := fun n ↦
        Integrable.of_bound (((hWn_sm n).mono (ℱ.le _)).mul hY_sm).aestronglyMeasurable n
          ((hM.ae_nonneg hx).mono fun ω hω ↦ by
            dsimp only [Pi.mul_apply, W_n, R_pos, Y_s]
            have hw_nn : 0 ≤ min (n : ℝ) (max 0 (R s.toNNReal ω)) :=
              le_min (Nat.cast_nonneg n) (le_max_left 0 _)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, abs_of_pos (Real.exp_pos _)]
            have he1 : Real.exp (-(∫ r in (s.toNNReal : ℝ)..(t : ℝ), R r.toNNReal ω) -
                lam * R t ω) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have hI := intervalIntegral.integral_nonneg (μ := volume)
                (NNReal.coe_le_coe.mpr hst) fun r _ ↦ hω r.toNNReal
              linarith [mul_nonneg hlam.le (hω t)]
            exact (mul_le_mul (min_le_left (n : ℝ) _) he1 (Real.exp_pos _).le
              (Nat.cast_nonneg n)).trans_eq (mul_one _))
      let Z_rhs (ω : Ω) : ℝ :=
        R_pos s.toNNReal ω * Real.exp (-bondPhi R P (t - s.toNNReal) lam -
          bondPsi R P (t - s.toNNReal) lam * R_pos s.toNNReal ω)
      have hZ_sm : StronglyMeasurable Z_rhs :=
        (((continuous_const.max continuous_id).comp_stronglyMeasurable
          ((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _)))).mul
          (Real.continuous_exp.comp_stronglyMeasurable
            (stronglyMeasurable_const.sub
              (((continuous_const.max continuous_id).comp_stronglyMeasurable
                ((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _))).const_mul _)))
      have hZ_bd : ∀ ω, 0 ≤ Z_rhs ω ∧ Z_rhs ω ≤ 1 / m_t := fun ω ↦ by
        dsimp only [Z_rhs]
        have hr_nn : 0 ≤ R_pos s.toNNReal ω := le_max_left 0 _
        have hphi_nn := bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart (t - s.toNNReal) hlam.le
        have he : Real.exp (-bondPhi R P (t - s.toNNReal) lam -
            bondPsi R P (t - s.toNNReal) lam * R_pos s.toNNReal ω) ≤
            Real.exp (-m_t * R_pos s.toNNReal ω) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact ⟨mul_nonneg hr_nn (Real.exp_pos _).le,
          (mul_le_mul_of_nonneg_left he hr_nn).trans (mul_exp_neg_le_inv_pos hm_pos hr_nn)⟩
      have hZ_int : Integrable Z_rhs (P x) :=
        Integrable.of_bound hZ_sm.aestronglyMeasurable (1 / m_t)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hZ_bd ω).1]
            exact (hZ_bd ω).2)
      have htrunc_eq : ∀ n, ∫ ω, (W_n n * Y_s) ω ∂(P x) =
          ∫ ω, W_n n ω * Real.exp (-bondPhi R P (t - s.toNNReal) lam -
            bondPsi R P (t - s.toNNReal) lam * R_pos s.toNNReal ω) ∂(P x) := fun n ↦ by
        have hpull := condExp_mul_of_stronglyMeasurable_left (hWn_sm n) (hWnY_int n) hY_int
        rw [← integral_condExp (ℱ.le s.toNNReal), integral_congr_ae hpull]
        refine integral_congr_ae ((hce.and (hM.ae_nonneg hx)).mono fun ω ⟨hc, hnn⟩ ↦ ?_)
        dsimp only [Pi.mul_apply, R_pos]
        rw [hc, max_eq_right (hnn s.toNNReal)]
      have hG_ae : (fun ω ↦ G_prod (s, ω)) =ᵐ[P x] fun ω ↦ R_pos s.toNNReal ω * Y_s ω :=
        (hM.ae_nonneg hx).mono fun ω hω ↦ by
          dsimp only [G_prod, I_pos, R_pos, Y_s]
          rw [min_eq_left hst, max_eq_right (hω t)]
          let yPath : SkorokhodSpace ℝ := ⟨fun r ↦ R_pos r ω,
            ⟨fun r ↦ (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
              ((hM.isCadlag ω).isRightContinuous r),
              fun r ↦ by
                obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT r
                exact ⟨_, (continuous_const.max continuous_id).continuousAt.tendsto.comp hl⟩⟩⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (yPath.intervalIntegrable 0 (s.toNNReal : ℝ))
            (yPath.intervalIntegrable (s.toNNReal : ℝ) (t : ℝ))
          have hIs : (∫ r in (s.toNNReal : ℝ)..(t : ℝ), R_pos r.toNNReal ω) =
              ∫ r in (s.toNNReal : ℝ)..(t : ℝ), R r.toNNReal ω :=
            intervalIntegral.integral_congr fun r _ ↦ max_eq_right (hω r.toNNReal)
          dsimp only [yPath, SkorokhodSpace.coe_mk] at hadj
          exact congrArg (fun z ↦ max 0 (R s.toNNReal ω) * Real.exp z) (by linarith)
      have hl_eq : ∫⁻ ω, ENNReal.ofReal (G_prod (s, ω)) ∂(P x) =
          ∫⁻ ω, ENNReal.ofReal (Z_rhs ω) ∂(P x) := by
        have hsup1 : (fun ω ↦ ENNReal.ofReal (R_pos s.toNNReal ω * Y_s ω)) =
            fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal ((W_n n * Y_s) ω) := by
          funext ω
          apply le_antisymm
          · obtain ⟨N, hN⟩ := exists_nat_ge (R_pos s.toNNReal ω)
            refine le_trans ?_ (le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((W_n n * Y_s) ω)) N)
            dsimp only [Pi.mul_apply, W_n]
            rw [min_eq_right hN]
          · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
        have hsup2 : (fun ω ↦ ENNReal.ofReal (Z_rhs ω)) =
            fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (W_n n ω *
              Real.exp (-bondPhi R P (t - s.toNNReal) lam -
                bondPsi R P (t - s.toNNReal) lam * R_pos s.toNNReal ω)) := by
          funext ω
          apply le_antisymm
          · obtain ⟨N, hN⟩ := exists_nat_ge (R_pos s.toNNReal ω)
            refine le_trans ?_ (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (W_n n ω *
              Real.exp (-bondPhi R P (t - s.toNNReal) lam -
                bondPsi R P (t - s.toNNReal) lam * R_pos s.toNNReal ω))) N)
            dsimp only [W_n, Z_rhs]
            rw [min_eq_right hN]
          · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
        have hsm2 : ∀ n : ℕ, StronglyMeasurable (fun ω ↦ W_n n ω *
            Real.exp (-bondPhi R P (t - s.toNNReal) lam -
              bondPsi R P (t - s.toNNReal) lam * R_pos s.toNNReal ω)) := fun n ↦
          ((hWn_sm n).mono (ℱ.le _)).mul
            (Real.continuous_exp.comp_stronglyMeasurable
              (stronglyMeasurable_const.sub
                (((continuous_const.max continuous_id).comp_stronglyMeasurable
                  ((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _))).const_mul _)))
        have hl_congr : ∫⁻ ω, ENNReal.ofReal (G_prod (s, ω)) ∂(P x) =
            ∫⁻ ω, ENNReal.ofReal (R_pos s.toNNReal ω * Y_s ω) ∂(P x) :=
          lintegral_congr_ae (hG_ae.mono fun ω hω ↦ by
            dsimp only at hω ⊢
            rw [hω])
        rw [hl_congr, hsup1, hsup2,
          lintegral_iSup
            (fun n ↦ (((hWn_sm n).mono (ℱ.le _)).mul hY_sm).measurable.ennreal_ofReal)
            (fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right
                (min_le_min_right _ (by exact_mod_cast hmn)) (Real.exp_pos _).le)),
          lintegral_iSup
            (fun n ↦ (hsm2 n).measurable.ennreal_ofReal)
            (fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right
                (min_le_min_right _ (by exact_mod_cast hmn)) (Real.exp_pos _).le))]
        refine iSup_congr fun n ↦ ?_
        have h1_nn : ∀ᵐ ω ∂(P x), 0 ≤ (W_n n * Y_s) ω :=
          Eventually.of_forall fun ω ↦
            mul_nonneg (le_min (Nat.cast_nonneg n) (le_max_left 0 _)) (Real.exp_pos _).le
        have h2_int : Integrable (fun ω ↦ W_n n ω *
            Real.exp (-bondPhi R P (t - s.toNNReal) lam -
              bondPsi R P (t - s.toNNReal) lam * R_pos s.toNNReal ω)) (P x) :=
          Integrable.of_bound (hsm2 n).aestronglyMeasurable (1 / m_t)
            (Eventually.of_forall fun ω ↦ by
              have hnn : 0 ≤ W_n n ω * Real.exp (-bondPhi R P (t - s.toNNReal) lam -
                  bondPsi R P (t - s.toNNReal) lam * R_pos s.toNNReal ω) :=
                mul_nonneg (le_min (Nat.cast_nonneg n) (le_max_left 0 _)) (Real.exp_pos _).le
              rw [Real.norm_of_nonneg hnn]
              exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans
                (hZ_bd ω).2)
        have h2_nn : ∀ᵐ ω ∂(P x), 0 ≤ W_n n ω *
            Real.exp (-bondPhi R P (t - s.toNNReal) lam -
              bondPsi R P (t - s.toNNReal) lam * R_pos s.toNNReal ω) :=
          Eventually.of_forall fun ω ↦
            mul_nonneg (le_min (Nat.cast_nonneg n) (le_max_left 0 _)) (Real.exp_pos _).le
        rw [← ofReal_integral_eq_lintegral_ofReal (hWnY_int n) h1_nn,
          ← ofReal_integral_eq_lintegral_ofReal h2_int h2_nn, htrunc_eq n]
      have hG_nn : ∀ ω, 0 ≤ G_prod (s, ω) := fun ω ↦
        mul_nonneg (le_max_left 0 _) (Real.exp_pos _).le
      have hG_int : Integrable (fun ω ↦ G_prod (s, ω)) (P x) := by
        refine ⟨(hG_sm.comp_measurable
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_def]
        have hcongr : (fun ω ↦ ‖G_prod (s, ω)‖ₑ) = fun ω ↦ ENNReal.ofReal (G_prod (s, ω)) := by
          funext ω
          rw [← ofReal_norm, Real.norm_of_nonneg (hG_nn ω)]
        rw [hcongr, hl_eq, ← ofReal_integral_eq_lintegral_ofReal hZ_int
          (Eventually.of_forall fun ω ↦ (hZ_bd ω).1)]
        exact ENNReal.ofReal_lt_top
      have hint_eq : ∫ ω, G_prod (s, ω) ∂(P x) = ∫ ω, Z_rhs ω ∂(P x) := by
        have h1 := ofReal_integral_eq_lintegral_ofReal hG_int (Eventually.of_forall hG_nn)
        have h2 := ofReal_integral_eq_lintegral_ofReal hZ_int
          (Eventually.of_forall fun ω ↦ (hZ_bd ω).1)
        rw [hl_eq, ← h2] at h1
        exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hG_nn)
          (integral_nonneg fun ω ↦ (hZ_bd ω).1)).mp h1
      have hZ_ae : Z_rhs =ᵐ[P x] fun ω ↦ R s.toNNReal ω *
          Real.exp (-bondPhi R P (t - s.toNNReal) lam -
            bondPsi R P (t - s.toNNReal) lam * R s.toNNReal ω) :=
        (hM.ae_nonneg hx).mono fun ω hω ↦ by
          dsimp only [Z_rhs, R_pos]
          rw [max_eq_right (hω s.toNNReal)]
      have hnorm_le : ∫ ω, ‖G_prod (s, ω)‖ ∂(P x) ≤ 1 / m_t := by
        have hc_n : (fun ω ↦ ‖G_prod (s, ω)‖) = fun ω ↦ G_prod (s, ω) :=
          funext fun ω ↦ Real.norm_of_nonneg (hG_nn ω)
        rw [hc_n, hint_eq]
        exact (integral_mono hZ_int (integrable_const (1 / m_t)) fun ω ↦ (hZ_bd ω).2).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      exact ⟨hG_int, hint_eq.trans (integral_congr_ae hZ_ae), hnorm_le⟩
    let ν_t : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
    have _ : IsFiniteMeasure ν_t := ⟨by simp [ν_t]⟩
    have hprod_int : Integrable G_prod (ν_t.prod (P x)) := by
      rw [MeasureTheory.integrable_prod_iff hG_sm.aestronglyMeasurable]
      refine ⟨ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ (hslice s hs).1, ?_⟩
      refine Integrable.of_bound
        (hG_sm.norm.integral_prod_right'.aestronglyMeasurable) (1 / m_t)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
      have hnn : 0 ≤ ∫ ω, ‖G_prod (s, ω)‖ ∂(P x) := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      exact (hslice s hs).2.2
    have hpath : ∀ᵐ ω ∂(P x),
        Real.exp (-lam * R t ω) -
          Real.exp (-(∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) - lam * R t ω) =
          ∫ s in Ioc (0 : ℝ) (t : ℝ), G_prod (s, ω) :=
      (hM.ae_nonneg hx).mono fun ω hω ↦ by
        let xPath : SkorokhodSpace ℝ := ⟨fun r ↦ R r ω, hM.isCadlag ω⟩
        have hsm_cad : StronglyMeasurable (fun r : ℝ≥0 ↦ R r ω) :=
          stronglyMeasurable_of_isRightContinuous (hM.isCadlag ω).isRightContinuous
        have hg_sm : StronglyMeasurable (fun r : ℝ ↦ R r.toNNReal ω) :=
          hsm_cad.comp_measurable continuous_real_toNNReal.measurable
        have hprim_c : Continuous (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, R r.toNNReal ω) :=
          intervalIntegral.continuous_primitive (fun a b ↦ xPath.intervalIntegrable a b) 0
        let H_ω (s : ℝ) : ℝ :=
          Real.exp (-((∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) -
            ∫ r in (0 : ℝ)..s, R r.toNNReal ω) - lam * R t ω)
        have hH_cont : Continuous H_ω :=
          Real.continuous_exp.comp
            (((continuous_const.sub hprim_c).neg).sub continuous_const)
        have hH_d : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ),
            HasDerivWithinAt H_ω (R s.toNNReal ω * H_ω s) (Ioi s) s := fun s hs ↦ by
          have hg_cwa : ContinuousWithinAt (fun r : ℝ ↦ R r.toNNReal ω) (Ioi s) s :=
            ((hM.isCadlag ω).isRightContinuous s.toNNReal).comp
              continuous_real_toNNReal.continuousAt.continuousWithinAt
              fun u (hu : s < u) ↦ (Real.toNNReal_lt_toNNReal_iff_of_nonneg hs.1.le).mpr hu
          have hI_d : HasDerivWithinAt (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, R r.toNNReal ω)
              (R s.toNNReal ω) (Ici s) s :=
            intervalIntegral.integral_hasDerivWithinAt_right (xPath.intervalIntegrable 0 s)
              hg_sm.stronglyMeasurableAtFilter hg_cwa
          have hexp_d := ((((hI_d.mono Ioi_subset_Ici_self).const_sub
            (∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω)).neg).sub_const (lam * R t ω)).exp
          exact (hexp_d.congr (fun _ _ ↦ rfl) rfl).congr_deriv (by
            dsimp only [H_ω, Pi.neg_apply]
            ring)
        have hH_int : IntervalIntegrable (fun s : ℝ ↦ R s.toNNReal ω * H_ω s) volume 0 (t : ℝ) :=
          (xPath.intervalIntegrable 0 (t : ℝ)).mul_continuousOn hH_cont.continuousOn
        have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.coe_nonneg
          hH_cont.continuousOn hH_d hH_int
        have hHt : H_ω (t : ℝ) = Real.exp (-lam * R t ω) := by
          dsimp only [H_ω]
          exact congrArg Real.exp (by ring)
        have hH0 : H_ω 0 =
            Real.exp (-(∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) - lam * R t ω) := by
          dsimp only [H_ω]
          rw [intervalIntegral.integral_same, sub_zero]
        rw [hHt, hH0, intervalIntegral.integral_of_le t.coe_nonneg] at hftc
        rw [← hftc]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hst : s.toNNReal ≤ t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
          exact hs.2
        dsimp only [G_prod, I_pos, R_pos, H_ω]
        rw [min_eq_left hst, max_eq_right (hω s.toNNReal), max_eq_right (hω t)]
        have hIt : (∫ r in (0 : ℝ)..(t : ℝ), max 0 (R r.toNNReal ω)) =
            ∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω :=
          intervalIntegral.integral_congr fun r _ ↦ max_eq_right (hω r.toNNReal)
        have hIs : (∫ r in (0 : ℝ)..(s.toNNReal : ℝ), max 0 (R r.toNNReal ω)) =
            ∫ r in (0 : ℝ)..s, R r.toNNReal ω := by
          rw [Real.coe_toNNReal s hs.1.le]
          exact intervalIntegral.integral_congr fun r _ ↦ max_eq_right (hω r.toNNReal)
        rw [hIt, hIs]
    have hint1 : Integrable (fun ω ↦ Real.exp (-lam * R t ω)) (P x) :=
      Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul (-lam))).aestronglyMeasurable 1
        ((hM.ae_nonneg hx).mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          nlinarith [hω t])
    have hadp_I :=
      (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
        hM.stronglyAdapted
        (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
    have hint2 : Integrable
        (fun ω ↦ Real.exp (-(∫ r in (0 : ℝ)..(t : ℝ), R r.toNNReal ω) - lam * R t ω)) (P x) :=
      Integrable.of_bound
        (Real.continuous_exp.comp_stronglyMeasurable
          (((hadp_I t).mono (ℱ.le t)).neg.sub
            (((hM.stronglyAdapted t).mono (ℱ.le t)).const_mul lam))).aestronglyMeasurable 1
        ((hM.ae_nonneg hx).mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          have hI := intervalIntegral.integral_nonneg (μ := volume) t.coe_nonneg
            fun r _ ↦ hω r.toNNReal
          linarith [mul_nonneg hlam.le (hω t)])
    rw [← integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t hlam.le,
      ← integral_sub hint1 hint2, integral_congr_ae hpath]
    change (∫ ω, (∫ s, G_prod (s, ω) ∂ν_t) ∂(P x)) = _
    rw [(MeasureTheory.integral_integral_swap hprod_int).symm,
      intervalIntegral.integral_of_le t.coe_nonneg]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hslice s hs).2.1

private lemma aestronglyMeasurable_duhamel_slice
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {y : ℝ} (hy : 0 ≤ y) {h : ℝ} (hh : 0 < h) {lam : ℝ} (hlam : 0 ≤ lam) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ ∫ ω, R s.toNNReal ω * Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
        bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω) ∂(P y))
      (volume.restrict (Set.uIoc 0 h)) := by
  let _ := hM.isProbabilityMeasure hy
  let R_pos : ℝ≥0 → Ω → ℝ := fun u ω ↦ max 0 (R u ω)
  have hprog_R : IsStronglyProgressive ℱ R_pos :=
    MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      (fun u ↦ (continuous_const.max continuous_id).comp_stronglyMeasurable
        (hM.stronglyAdapted u))
      (fun ω u ↦ (continuous_const.max continuous_id).continuousAt.comp_continuousWithinAt
        ((hM.isCadlag ω).isRightContinuous u))
  have hm1 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ h.toNNReal)]
      (fun p : ℝ × Ω ↦ R_pos (min p.1.toNNReal h.toNNReal) p.2) :=
    (hprog_R h.toNNReal).comp_measurable
      (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
        (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd)
  have hm1' := hm1.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le _))
  have hm_p : StronglyMeasurable
      (fun p : ℝ × Ω ↦ bondPhi R P (h.toNNReal - p.1.toNNReal) lam) :=
    (((continuous_bondPhi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam).comp
      (continuous_const.sub continuous_real_toNNReal)).stronglyMeasurable).comp_measurable
      measurable_fst
  have hm_q : StronglyMeasurable
      (fun p : ℝ × Ω ↦ bondPsi R P (h.toNNReal - p.1.toNNReal) lam) :=
    (((continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam).comp
      (continuous_const.sub continuous_real_toNNReal)).stronglyMeasurable).comp_measurable
      measurable_fst
  let F_k (p : ℝ × Ω) : ℝ :=
    R_pos (min p.1.toNNReal h.toNNReal) p.2 *
      Real.exp (-bondPhi R P (h.toNNReal - p.1.toNNReal) lam -
        bondPsi R P (h.toNNReal - p.1.toNNReal) lam * R_pos (min p.1.toNNReal h.toNNReal) p.2)
  have hFk_sm : StronglyMeasurable F_k :=
    hm1'.mul (Real.continuous_exp.comp_stronglyMeasurable ((hm_p.neg).sub (hm_q.mul hm1')))
  have hcongr : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 h),
      (∫ ω, F_k (s, ω) ∂(P y)) =
        ∫ ω, R s.toNNReal ω * Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
          bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω) ∂(P y) := by
    rw [Set.uIoc_of_le hh.le]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      integral_congr_ae ((hM.ae_nonneg hy).mono fun ω hω ↦ by
        have hle : s.toNNReal ≤ h.toNNReal := Real.toNNReal_mono hs.2
        dsimp only [F_k, R_pos]
        rw [min_eq_left hle, max_eq_right (hω s.toNNReal)])
  exact (hFk_sm.integral_prod_right'.aestronglyMeasurable).congr hcongr

private lemma undiscounted_generator_bound_and_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ δ_w > 0, ∃ C_w ≥ 0,
      (∀ ⦃y : ℝ⦄, 0 ≤ y → ∀ h ∈ Ioo (0 : ℝ) δ_w,
        |(∫ ω, Real.exp (-lam * R h.toNNReal ω) ∂(P y) - Real.exp (-lam * y)) / h| ≤ C_w) ∧
      (∀ ⦃y : ℝ⦄, 0 ≤ y →
        Tendsto (fun h : ℝ ↦
          (∫ ω, Real.exp (-lam * R h.toNNReal ω) ∂(P y) - Real.exp (-lam * y)) / h)
          (𝓝[>] 0)
          (𝓝 (-(bondGenF R P lam + y * (bondGenR R P lam - 1)) * Real.exp (-lam * y)))) := by
  have hc_phi : Continuous (fun u : ℝ ↦ bondPhi R P u.toNNReal lam) :=
    (continuous_bondPhi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam.le).comp
      continuous_real_toNNReal
  have hc_psi : Continuous (fun u : ℝ ↦ bondPsi R P u.toNNReal lam) :=
    (continuous_bondPsi_time hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam.le).comp
      continuous_real_toNNReal
  have hpsi0 : bondPsi R P (0 : ℝ).toNNReal lam = lam := by
    rw [Real.toNNReal_zero, bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp hc_psi.continuousAt (lam / 2) (half_pos hlam)
  let δ_w : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ_w := half_pos hδ₁_pos
  have hψ_ge : ∀ u ∈ Icc (0 : ℝ) δ_w, lam / 2 ≤ bondPsi R P u.toNNReal lam := fun u hu ↦ by
    have hd := hδ₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt (half_lt_self hδ₁_pos))
    rw [hpsi0, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hc_dF : Continuous (fun u : ℝ ↦ bondGenF R P (bondPsi R P u.toNNReal lam)) :=
    (continuousOn_bondGenF hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart).comp_continuous
      hc_psi fun u ↦ bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart u.toNNReal hlam.le
  have hc_dR : Continuous (fun u : ℝ ↦ bondGenR R P (bondPsi R P u.toNNReal lam)) :=
    (continuousOn_bondGenR hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart).comp_continuous
      hc_psi fun u ↦ bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart u.toNNReal hlam.le
  obtain ⟨M_F, hMF_pos, hMF⟩ :=
    (isCompact_Icc.image_of_continuousOn
      (hc_dF.continuousOn : ContinuousOn _ (Icc 0 δ_w))).isBounded.exists_pos_norm_le
  obtain ⟨M_R, _hMR_pos, hMR⟩ :=
    (isCompact_Icc.image_of_continuousOn
      (hc_dR.continuousOn : ContinuousOn _ (Icc 0 δ_w))).isBounded.exists_pos_norm_le
  let C_w : ℝ := M_F + (2 / lam) * M_R + 2 / lam
  refine ⟨δ_w, hδ_pos, C_w, by positivity, ?_, ?_⟩
  · intro y hy h hh
    let _ := hM.isProbabilityMeasure hy
    have hduh := undiscounted_duhamel_identity hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      hy h.toNNReal hlam
    rw [Real.coe_toNNReal h hh.1.le] at hduh
    let E_y (u : ℝ) : ℝ :=
      Real.exp (-bondPhi R P u.toNNReal lam - bondPsi R P u.toNNReal lam * y)
    have hEy_eq : ∀ u ≥ (0 : ℝ), E_y u =
        Real.exp (-(∫ r in (0 : ℝ)..u, bondGenF R P (bondPsi R P r.toNNReal lam)) -
          (lam + ∫ r in (0 : ℝ)..u, bondGenR R P (bondPsi R P r.toNNReal lam)) * y) :=
      fun u hu ↦ by
        obtain ⟨hi_φ, hi_ψ⟩ := integral_eq_bondPhi_bondPsi hM hstoch hfeller_decay
          hA_c1 hB_c1 hA0 hB0 hmart hlam.le hu
        dsimp only [E_y]
        rw [hi_φ, eq_add_of_sub_eq hi_ψ]
        exact congrArg Real.exp (by ring)
    have hEy_d : ∀ u ∈ Ioo (0 : ℝ) h,
        HasDerivAt E_y
          (-(bondGenF R P (bondPsi R P u.toNNReal lam) +
              bondGenR R P (bondPsi R P u.toNNReal lam) * y) * E_y u) u := fun u hu ↦ by
      have hd1 : HasDerivAt (fun z : ℝ ↦ ∫ r in (0 : ℝ)..z,
          bondGenF R P (bondPsi R P r.toNNReal lam))
          (bondGenF R P (bondPsi R P u.toNNReal lam)) u :=
        intervalIntegral.integral_hasDerivAt_right (hc_dF.intervalIntegrable 0 u)
          hc_dF.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter
          hc_dF.continuousAt
      have hd2 : HasDerivAt (fun z : ℝ ↦ ∫ r in (0 : ℝ)..z,
          bondGenR R P (bondPsi R P r.toNNReal lam))
          (bondGenR R P (bondPsi R P u.toNNReal lam)) u :=
        intervalIntegral.integral_hasDerivAt_right (hc_dR.intervalIntegrable 0 u)
          hc_dR.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter
          hc_dR.continuousAt
      have hlin : HasDerivAt (fun z : ℝ ↦
          -(∫ r in (0 : ℝ)..z, bondGenF R P (bondPsi R P r.toNNReal lam)) -
            (lam + ∫ r in (0 : ℝ)..z, bondGenR R P (bondPsi R P r.toNNReal lam)) * y)
          (-bondGenF R P (bondPsi R P u.toNNReal lam) -
            bondGenR R P (bondPsi R P u.toNNReal lam) * y) u :=
        (hd1.neg.sub ((hd2.const_add lam).mul_const y)).congr_deriv (by ring)
      have hd_exp : HasDerivAt (fun z : ℝ ↦
          Real.exp (-(∫ r in (0 : ℝ)..z, bondGenF R P (bondPsi R P r.toNNReal lam)) -
            (lam + ∫ r in (0 : ℝ)..z, bondGenR R P (bondPsi R P r.toNNReal lam)) * y))
          (-(bondGenF R P (bondPsi R P u.toNNReal lam) +
              bondGenR R P (bondPsi R P u.toNNReal lam) * y) * E_y u) u :=
        hlin.exp.congr_deriv (by
          rw [← hEy_eq u hu.1.le]
          ring)
      exact hd_exp.congr_of_eventuallyEq
        ((eventually_gt_nhds hu.1).mono fun z hz ↦ hEy_eq z hz.le)
    have hc_Ey : Continuous E_y :=
      Real.continuous_exp.comp (hc_phi.neg.sub (hc_psi.mul continuous_const))
    have hftc_Ey := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.1.le
      hc_Ey.continuousOn hEy_d
      (((hc_dF.add (hc_dR.mul continuous_const)).neg.mul hc_Ey).intervalIntegrable 0 h)
    have hEy0 : E_y 0 = Real.exp (-lam * y) := by
      dsimp only [E_y]
      rw [Real.toNNReal_zero, bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le,
        bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le]
      exact congrArg Real.exp (by ring)
    rw [hEy0] at hftc_Ey
    have hterm1_bd : |E_y h - Real.exp (-lam * y)| ≤ (M_F + (2 / lam) * M_R) * h := by
      rw [← hftc_Ey]
      refine (intervalIntegral.abs_integral_le_integral_abs hh.1.le).trans ?_
      refine (intervalIntegral.integral_mono_on hh.1.le
        (((hc_dF.add (hc_dR.mul continuous_const)).neg.mul hc_Ey).abs.intervalIntegrable 0 h)
        (intervalIntegrable_const (c := M_F + (2 / lam) * M_R)) fun u hu ↦ ?_).trans_eq ?_
      · have hu_δ : u ∈ Icc (0 : ℝ) δ_w := ⟨hu.1, hu.2.trans hh.2.le⟩
        have hF_u : |bondGenF R P (bondPsi R P u.toNNReal lam)| ≤ M_F := by
          have hn := hMF _ ⟨u, hu_δ, rfl⟩
          rwa [Real.norm_eq_abs] at hn
        have hR_u : |bondGenR R P (bondPsi R P u.toNNReal lam)| ≤ M_R := by
          have hn := hMR _ ⟨u, hu_δ, rfl⟩
          rwa [Real.norm_eq_abs] at hn
        have hphi_nn := bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart u.toNNReal hlam.le
        have he_le1 : E_y u ≤ 1 := by
          dsimp only [E_y]
          exact Real.exp_le_one_iff.mpr
            (by nlinarith [bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart u.toNNReal hlam.le])
        have hy_eu : y * E_y u ≤ 2 / lam := by
          dsimp only [E_y]
          have he : Real.exp (-bondPhi R P u.toNNReal lam - bondPsi R P u.toNNReal lam * y) ≤
              Real.exp (-(lam / 2) * y) :=
            Real.exp_le_exp.mpr (by nlinarith [hψ_ge u hu_δ])
          exact (mul_le_mul_of_nonneg_left he hy).trans
            ((mul_exp_neg_le_inv_pos (half_pos hlam) hy).trans_eq (by field_simp [hlam.ne']))
        have he_pos : 0 < E_y u := Real.exp_pos _
        dsimp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply]
        rw [abs_mul, abs_neg, abs_of_pos he_pos]
        have htri := norm_add_le (bondGenF R P (bondPsi R P u.toNNReal lam))
          (bondGenR R P (bondPsi R P u.toNNReal lam) * y)
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy] at htri
        have hmul1 := mul_le_mul_of_nonneg_right htri he_pos.le
        rw [add_mul, mul_assoc] at hmul1
        refine hmul1.trans (add_le_add ?_ ?_)
        · exact (mul_le_mul hF_u he_le1 he_pos.le hMF_pos.le).trans_eq (mul_one M_F)
        · rw [mul_comm]
          exact mul_le_mul hy_eu hR_u (abs_nonneg _) (by positivity)
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    let k_fn (s : ℝ) : ℝ :=
      ∫ ω, R s.toNNReal ω * Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
        bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω) ∂(P y)
    have hk_bd : ∀ s ∈ Icc (0 : ℝ) h, 0 ≤ k_fn s ∧ k_fn s ≤ 2 / lam := fun s hs ↦ by
      have hsub_eq : ((h.toNNReal - s.toNNReal : ℝ≥0) : ℝ) = h - s := by
        have hle : s.toNNReal ≤ h.toNNReal := Real.toNNReal_mono hs.2
        rw [NNReal.coe_sub hle, Real.coe_toNNReal h hh.1.le, Real.coe_toNNReal s hs.1]
      have hψ_s : lam / 2 ≤ bondPsi R P (h.toNNReal - s.toNNReal) lam := by
        have h1 := hψ_ge (h - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hh.2]⟩
        have hnn_eq : (h - s).toNNReal = h.toNNReal - s.toNNReal := by
          apply NNReal.eq
          rw [Real.coe_toNNReal (h - s) (sub_nonneg.mpr hs.2), hsub_eq]
        rwa [hnn_eq] at h1
      have hphi_nn := bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart (h.toNNReal - s.toNNReal) hlam.le
      have hnn_ae : ∀ᵐ ω ∂(P y), 0 ≤ R s.toNNReal ω *
          Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
            bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω) :=
        (hM.ae_nonneg hy).mono fun ω hω ↦ mul_nonneg (hω s.toNNReal) (Real.exp_pos _).le
      have hle_ae : ∀ᵐ ω ∂(P y), R s.toNNReal ω *
          Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
            bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω) ≤ 2 / lam :=
        (hM.ae_nonneg hy).mono fun ω hω ↦ by
          have he : Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
              bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω) ≤
              Real.exp (-(lam / 2) * R s.toNNReal ω) :=
            Real.exp_le_exp.mpr (by nlinarith [hω s.toNNReal])
          exact (mul_le_mul_of_nonneg_left he (hω s.toNNReal)).trans
            ((mul_exp_neg_le_inv_pos (half_pos hlam) (hω s.toNNReal)).trans_eq
              (by field_simp [hlam.ne']))
      have hs_sm : StronglyMeasurable
          (fun ω ↦ R s.toNNReal ω *
            Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
              bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω)) :=
        ((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _)).mul
          (Real.continuous_exp.comp_stronglyMeasurable
            (stronglyMeasurable_const.sub
              (((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _)).const_mul _)))
      have hint_s : Integrable (fun ω ↦ R s.toNNReal ω *
          Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
            bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω)) (P y) :=
        Integrable.of_bound hs_sm.aestronglyMeasurable (2 / lam)
          ((hnn_ae.and hle_ae).mono fun ω ⟨h1, h2⟩ ↦ by
            rw [Real.norm_of_nonneg h1]
            exact h2)
      exact ⟨integral_nonneg_of_ae hnn_ae,
        (integral_mono_ae hint_s (integrable_const (2 / lam)) hle_ae).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])⟩
    have hk_meas := aestronglyMeasurable_duhamel_slice hM hstoch hfeller_decay
      hA_c1 hB_c1 hA0 hB0 hmart hy hh.1 hlam.le
    have hk_int : IntervalIntegrable k_fn volume 0 h := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.1.le]
      rw [Set.uIoc_of_le hh.1.le] at hk_meas
      exact IntegrableOn.of_bound measure_Ioc_lt_top hk_meas (2 / lam)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_of_nonneg (hk_bd s ⟨hs.1.le, hs.2⟩).1]
          exact (hk_bd s ⟨hs.1.le, hs.2⟩).2)
    have hterm2_bd : |∫ s in (0 : ℝ)..h, k_fn s| ≤ (2 / lam) * h := by
      have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..h, k_fn s :=
        intervalIntegral.integral_nonneg (μ := volume) hh.1.le fun s hs ↦ (hk_bd s hs).1
      rw [abs_of_nonneg hnn_int]
      refine (intervalIntegral.integral_mono_on hh.1.le hk_int intervalIntegrable_const
        fun s hs ↦ (hk_bd s hs).2).trans_eq ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    have hsplit : (∫ ω, Real.exp (-lam * R h.toNNReal ω) ∂(P y) - Real.exp (-lam * y)) =
        (E_y h - Real.exp (-lam * y)) + ∫ s in (0 : ℝ)..h, k_fn s := by
      dsimp only [E_y, k_fn] at hduh ⊢
      linarith
    rw [hsplit, abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
    have htri := norm_add_le (E_y h - Real.exp (-lam * y)) (∫ s in (0 : ℝ)..h, k_fn s)
    simp only [Real.norm_eq_abs] at htri
    dsimp only [C_w]
    linarith
  · intro y hy
    let _ := hM.isProbabilityMeasure hy
    have hd_phi := hasDerivWithinAt_bondPhi_zero hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      hlam.le
    have hd_psi := hasDerivWithinAt_bondPsi_zero hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      hlam.le
    have hd_Ey : HasDerivWithinAt
        (fun h : ℝ ↦ Real.exp (-bondPhi R P h.toNNReal lam - bondPsi R P h.toNNReal lam * y))
        ((-bondGenF R P lam - bondGenR R P lam * y) * Real.exp (-lam * y)) (Ici 0) 0 := by
      have hlin : HasDerivWithinAt
          (fun h : ℝ ↦ -bondPhi R P h.toNNReal lam - bondPsi R P h.toNNReal lam * y)
          (-bondGenF R P lam - bondGenR R P lam * y) (Ici 0) 0 :=
        hd_phi.neg.sub (hd_psi.mul_const y)
      have hexp := hlin.exp
      rw [Real.toNNReal_zero, bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le,
        bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le, neg_zero, zero_sub, ← neg_mul] at hexp
      exact hexp.congr_deriv (by ring)
    have hlim1 : Tendsto (fun h : ℝ ↦
        (Real.exp (-bondPhi R P h.toNNReal lam - bondPsi R P h.toNNReal lam * y) -
          Real.exp (-lam * y)) / h)
        (𝓝[>] 0) (𝓝 ((-bondGenF R P lam - bondGenR R P lam * y) * Real.exp (-lam * y))) := by
      have hsl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hd_Ey.mono Ioi_subset_Ici_self)
      refine hsl.congr' (eventually_nhdsWithin_of_forall fun h (_hh : 0 < h) ↦ ?_)
      rw [slope_def_module, sub_zero, Real.toNNReal_zero,
        bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le,
        bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le, neg_zero, zero_sub, neg_mul,
        smul_eq_mul, inv_mul_eq_div]
    have hlim2 : Tendsto (fun h : ℝ ↦
        (∫ s in (0 : ℝ)..h,
          ∫ ω, R s.toNNReal ω * Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
            bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω) ∂(P y)) / h)
        (𝓝[>] 0) (𝓝 (y * Real.exp (-lam * y))) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      let ε : ℝ := η / 4
      have hε_pos : 0 < ε := div_pos hη (by norm_num)
      have hp_lim : Tendsto (fun u : ℝ≥0 ↦ (P y).real {ω : Ω | ε < |R u ω - y|})
          (𝓝 0) (𝓝 0) := by
        have hp_gt : Tendsto (fun u : ℝ≥0 ↦ (P y).real {ω : Ω | ε < |R u ω - y|})
            (𝓝[>] 0) (𝓝 0) := by
          have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
            (hstoch hy hε_pos)
          rw [ENNReal.toReal_zero] at hcomp
          exact hcomp.congr fun _ ↦ rfl
        have hp0 : (P y).real {ω : Ω | ε < |R 0 ω - y|} = 0 := by
          rw [Measure.real_def]
          have hsub : {ω : Ω | ε < |R 0 ω - y|} ⊆ {ω : Ω | R 0 ω ≠ y} := fun ω hω heq ↦ by
            rw [mem_ofPred_eq, heq, sub_self, abs_zero] at hω
            exact not_lt_of_ge hε_pos.le hω
          have hm0 : (P y) {ω : Ω | R 0 ω ≠ y} = 0 := ae_iff.mp (hM.ae_init hy)
          rw [measure_mono_null hsub hm0, ENNReal.toReal_zero]
        rw [← hp0]
        exact tendsto_nhds_zero_nnreal_of_nhdsGT (f := fun u : ℝ≥0 ↦
          (P y).real {ω : Ω | ε < |R u ω - y|}) (hp0.symm ▸ hp_gt)
      have htnn : Tendsto Real.toNNReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
        simpa [Real.toNNReal_zero] using continuous_real_toNNReal.tendsto 0
      obtain ⟨δ_p, hδp_pos, hδp⟩ := Metric.eventually_nhds_iff.mp
        (Metric.tendsto_nhds.mp (hp_lim.comp htnn) (η * lam / 16) (by positivity))
      let k_y (u : ℝ) : ℝ :=
        y * Real.exp (-bondPhi R P u.toNNReal lam - bondPsi R P u.toNNReal lam * y)
      have hk_y_cont : Continuous k_y :=
        continuous_const.mul (Real.continuous_exp.comp
          (hc_phi.neg.sub (hc_psi.mul continuous_const)))
      have hk_y0 : k_y 0 = y * Real.exp (-lam * y) := by
        dsimp only [k_y]
        rw [Real.toNNReal_zero, bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le,
          bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le, neg_zero, zero_sub, neg_mul]
      obtain ⟨δ_k, hδk_pos, hδk⟩ :=
        Metric.continuousAt_iff.mp hk_y_cont.continuousAt (η / 4) (div_pos hη (by norm_num))
      let δ_all : ℝ := min δ_w (min δ_p δ_k)
      have hδall_pos : 0 < δ_all := lt_min hδ_pos (lt_min hδp_pos hδk_pos)
      filter_upwards [Ioo_mem_nhdsGT hδall_pos] with h hh
      have hh_w : h < δ_w := hh.2.trans_le (min_le_left _ _)
      have hh_p : h < δ_p := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hh_k : h < δ_k := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      let k_fn (s : ℝ) : ℝ :=
        ∫ ω, R s.toNNReal ω * Real.exp (-bondPhi R P (h.toNNReal - s.toNNReal) lam -
          bondPsi R P (h.toNNReal - s.toNNReal) lam * R s.toNNReal ω) ∂(P y)
      have hk_meas := aestronglyMeasurable_duhamel_slice hM hstoch hfeller_decay
        hA_c1 hB_c1 hA0 hB0 hmart hy hh.1 hlam.le
      have hk_diff_bd : ∀ s ∈ Icc (0 : ℝ) h,
          |k_fn s - y * Real.exp (-lam * y)| ≤ 3 * η / 4 := fun s hs ↦ by
        let u_nn : ℝ≥0 := h.toNNReal - s.toNNReal
        have hu_eq : u_nn = (h - s).toNNReal := by
          apply NNReal.eq
          rw [NNReal.coe_sub (Real.toNNReal_mono hs.2), Real.coe_toNNReal h hh.1.le,
            Real.coe_toNNReal s hs.1, Real.coe_toNNReal (h - s) (sub_nonneg.mpr hs.2)]
        have hψ_u : lam / 2 ≤ bondPsi R P u_nn lam := by
          rw [hu_eq]
          exact hψ_ge (h - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hh_w]⟩
        have hphi_nn := bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart u_nn hlam.le
        have hpsi_nn := bondPsi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart u_nn hlam.le
        let g_u (z : ℝ) : ℝ :=
          max 0 z * Real.exp (-bondPhi R P u_nn lam - bondPsi R P u_nn lam * max 0 z)
        have hgu_bd : ∀ z, 0 ≤ g_u z ∧ g_u z ≤ 2 / lam := fun z ↦ by
          dsimp only [g_u]
          have hz := le_max_left 0 z
          have he : Real.exp (-bondPhi R P u_nn lam - bondPsi R P u_nn lam * max 0 z) ≤
              Real.exp (-(lam / 2) * max 0 z) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact ⟨mul_nonneg hz (Real.exp_pos _).le,
            (mul_le_mul_of_nonneg_left he hz).trans
              ((mul_exp_neg_le_inv_pos (half_pos hlam) hz).trans_eq
                (by field_simp [hlam.ne']))⟩
        have hgu_lip : ∀ z₁ z₂, |g_u z₁ - g_u z₂| ≤ |z₁ - z₂| :=
          fun z₁ z₂ ↦ abs_mul_exp_neg_max_sub_le hphi_nn hpsi_nn
        let E_s : Set Ω := {ω : Ω | ε < |R s.toNNReal ω - y|}
        have hR_m : Measurable (R s.toNNReal) :=
          ((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _)).measurable
        have hEs_m : MeasurableSet E_s :=
          measurableSet_lt measurable_const
            (continuous_abs.measurable.comp (hR_m.sub measurable_const))
        have hgu_cont : Continuous g_u :=
          (continuous_const.max continuous_id).mul
            (Real.continuous_exp.comp
              (continuous_const.sub (continuous_const.mul (continuous_const.max continuous_id))))
        have hk_eq : k_fn s - g_u y = ∫ ω, (g_u (R s.toNNReal ω) - g_u y) ∂(P y) := by
          have hint_g : Integrable (fun ω ↦ g_u (R s.toNNReal ω)) (P y) :=
            Integrable.of_bound
              (hgu_cont.comp_stronglyMeasurable
                ((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _))).aestronglyMeasurable (2 / lam)
              (Eventually.of_forall fun ω ↦ by
                rw [Real.norm_of_nonneg (hgu_bd _).1]
                exact (hgu_bd _).2)
          have hae_g : (fun ω ↦ R s.toNNReal ω *
              Real.exp (-bondPhi R P u_nn lam - bondPsi R P u_nn lam * R s.toNNReal ω))
              =ᵐ[P y] fun ω ↦ g_u (R s.toNNReal ω) :=
            (hM.ae_nonneg hy).mono fun ω hω ↦ by
              dsimp only [g_u]
              rw [max_eq_right (hω s.toNNReal)]
          dsimp only [k_fn, u_nn] at hae_g ⊢
          rw [integral_congr_ae hae_g, integral_sub hint_g (integrable_const (g_u y)),
            integral_const, probReal_univ, one_smul]
        have hdiff1 : |k_fn s - g_u y| ≤ ε + (4 / lam) * (P y).real E_s := by
          rw [hk_eq]
          refine abs_integral_le_integral_abs.trans ?_
          have h24 : 2 / lam + 2 / lam = 4 / lam := by ring
          have hint_abs : Integrable (fun ω ↦ |g_u (R s.toNNReal ω) - g_u y|) (P y) :=
            Integrable.of_bound
              ((continuous_abs.comp_stronglyMeasurable
                ((hgu_cont.comp_stronglyMeasurable
                  ((hM.stronglyAdapted s.toNNReal).mono (ℱ.le _))).sub
                  stronglyMeasurable_const)).aestronglyMeasurable) (4 / lam)
              (Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_abs]
                have htri := norm_sub_le (g_u (R s.toNNReal ω)) (g_u y)
                simp only [Real.norm_eq_abs, abs_of_nonneg (hgu_bd _).1] at htri
                linarith [(hgu_bd (R s.toNNReal ω)).2, (hgu_bd y).2, h24])
          have hint_ind : Integrable (fun ω ↦ (4 / lam) * E_s.indicator 1 ω) (P y) :=
            (((integrable_const (1 : ℝ)).indicator hEs_m).const_mul (4 / lam))
          have hint_rhs : Integrable (fun ω ↦ ε + (4 / lam) * E_s.indicator 1 ω) (P y) :=
            (integrable_const ε).add hint_ind
          refine (integral_mono hint_abs hint_rhs fun ω ↦ ?_).trans_eq ?_
          · by_cases hmem : ω ∈ E_s
            · rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
              have htri := norm_sub_le (g_u (R s.toNNReal ω)) (g_u y)
              simp only [Real.norm_eq_abs, abs_of_nonneg (hgu_bd _).1] at htri
              linarith [(hgu_bd (R s.toNNReal ω)).2, (hgu_bd y).2, h24]
            · rw [indicator_of_notMem hmem, mul_zero, add_zero]
              exact (hgu_lip _ _).trans (not_lt.mp hmem)
          · rw [integral_add (integrable_const ε) hint_ind,
              integral_const, probReal_univ, one_smul, integral_const_mul,
              integral_indicator_one hEs_m]
        have hp_le : (4 / lam) * (P y).real E_s ≤ η / 4 := by
          have hd_s := hδp (y := s) (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
            exact hs.2.trans_lt hh_p)
          dsimp only [Function.comp_apply] at hd_s
          rw [Real.dist_eq, sub_zero] at hd_s
          have h1 := (le_abs_self _).trans hd_s.le
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / lam)
          have hc : (4 / lam) * (η * lam / 16) = η / 4 := by
            field_simp [hlam.ne']
            ring
          rwa [hc] at h2
        have hguy_eq : g_u y = k_y (h - s) := by
          dsimp only [g_u, k_y]
          rw [max_eq_right hy, hu_eq]
        have hk_le : |g_u y - y * Real.exp (-lam * y)| ≤ η / 4 := by
          rw [hguy_eq, ← hk_y0]
          have hd_k := hδk (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hs.2)]
            linarith [hs.1, hh_k])
          rw [Real.dist_eq] at hd_k
          exact hd_k.le
        have htri := norm_add_le (k_fn s - g_u y) (g_u y - y * Real.exp (-lam * y))
        simp only [Real.norm_eq_abs, sub_add_sub_cancel] at htri
        dsimp only [ε] at hdiff1
        linarith
      have hk_sub_int : IntervalIntegrable (fun s ↦ k_fn s - y * Real.exp (-lam * y))
          volume 0 h := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.1.le]
        rw [Set.uIoc_of_le hh.1.le] at hk_meas
        exact IntegrableOn.of_bound measure_Ioc_lt_top
          (hk_meas.sub aestronglyMeasurable_const) (3 * η / 4)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
            rw [Real.norm_eq_abs]
            exact hk_diff_bd s ⟨hs.1.le, hs.2⟩)
      have hk_int : IntervalIntegrable k_fn volume 0 h := by
        simpa using hk_sub_int.add (intervalIntegrable_const (c := y * Real.exp (-lam * y)))
      have havg_eq : (∫ s in (0 : ℝ)..h, k_fn s) / h - y * Real.exp (-lam * y) =
          (∫ s in (0 : ℝ)..h, (k_fn s - y * Real.exp (-lam * y))) / h := by
        rw [intervalIntegral.integral_sub hk_int intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hh.1.ne']
      rw [Real.dist_eq, havg_eq, abs_div, abs_of_pos hh.1, div_lt_iff₀ hh.1]
      have habs_int : |∫ s in (0 : ℝ)..h, (k_fn s - y * Real.exp (-lam * y))| ≤
          (3 * η / 4) * h := by
        refine (intervalIntegral.abs_integral_le_integral_abs hh.1.le).trans ?_
        refine (intervalIntegral.integral_mono_on hh.1.le hk_sub_int.abs intervalIntegrable_const
          fun s hs ↦ hk_diff_bd s hs).trans_eq ?_
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      nlinarith [hh.1, hη]
    have hsum := hlim1.add hlim2
    have htarget : (-bondGenF R P lam - bondGenR R P lam * y) * Real.exp (-lam * y) +
        y * Real.exp (-lam * y) =
        -(bondGenF R P lam + y * (bondGenR R P lam - 1)) * Real.exp (-lam * y) := by ring
    rw [htarget] at hsum
    refine hsum.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
    have hduh := undiscounted_duhamel_identity hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
      hy h.toNNReal hlam
    rw [Real.coe_toNNReal h hh.le] at hduh
    dsimp only
    rw [← add_div]
    exact congrArg (fun z ↦ z / h) (by linarith)

/-- Undiscounted exponential-test martingale problem for `(bondGenF R P, bondGenR R P - 1)`: for
every `x ≥ 0` and `lam > 0`, `expNegTest lam (R t) - expNegTest lam (R 0) + ∫_0^t (bondGenF lam +
R_u (bondGenR lam - 1)) expNegTest lam (R_u) du` is a true `(ℱ_t)`-martingale under `P x`. -/
theorem martingale_expNegTest_bondGen
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {x : ℝ} (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam) :
    Martingale (fun t ω ↦ expNegTest lam (R t ω) - expNegTest lam (R 0 ω) +
      ∫ u in (0 : ℝ)..(t : ℝ),
        (bondGenF R P lam + R u.toNNReal ω * (bondGenR R P lam - 1)) *
          expNegTest lam (R u.toNNReal ω)) ℱ (P x) := by
  let _ := hM.isProbabilityMeasure hx
  obtain ⟨δ_w, hδ_pos, C_w, _hCw_nn, hquot_bd, hquot_lim⟩ :=
    undiscounted_generator_bound_and_limit hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hlam
  let d_fn (y : ℝ) : ℝ :=
    (bondGenF R P lam + y * (bondGenR R P lam - 1)) * expNegTest lam y
  have hd_cont : Continuous d_fn := by
    dsimp only [d_fn, expNegTest_def]
    fun_prop
  let C_d : ℝ := |bondGenF R P lam| + |bondGenR R P lam - 1| / lam
  have hd_bd : ∀ ⦃y : ℝ⦄, 0 ≤ y → |d_fn y| ≤ C_d := fun y hy ↦ by
    dsimp only [d_fn, C_d]
    have he_pos : 0 < Real.exp (-lam * y) := Real.exp_pos _
    rw [expNegTest_apply, abs_mul, abs_of_pos he_pos]
    have htri := norm_add_le (bondGenF R P lam) (y * (bondGenR R P lam - 1))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy] at htri
    have hm := mul_le_mul_of_nonneg_right htri he_pos.le
    rw [add_mul] at hm
    refine hm.trans (add_le_add ?_ ?_)
    · have he : Real.exp (-lam * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (mul_one _)
    · rw [mul_right_comm]
      have hy_e := mul_exp_neg_le_inv_pos hlam hy
      exact (mul_le_mul_of_nonneg_right hy_e (abs_nonneg _)).trans_eq (by ring)
  let M_proc (t : ℝ≥0) (ω : Ω) : ℝ :=
    expNegTest lam (R t ω) - expNegTest lam (R 0 ω) +
      ∫ u in (0 : ℝ)..(t : ℝ), d_fn (R u.toNNReal ω)
  have hadp_d : StronglyAdapted ℱ (fun u ω ↦ d_fn (R u ω)) :=
    fun u ↦ hd_cont.comp_stronglyMeasurable (hM.stronglyAdapted u)
  have hrc_d : ∀ ω, IsRightContinuous (fun u : ℝ≥0 ↦ d_fn (R u ω)) :=
    fun ω u ↦ hd_cont.continuousAt.comp_continuousWithinAt ((hM.isCadlag ω).isRightContinuous u)
  have hprog_d := MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
    hadp_d hrc_d
  have hadp_M : StronglyAdapted ℱ M_proc := fun t ↦
    ((((contDiff_expNegTest lam (n := 1)).continuous.comp_stronglyMeasurable
      (hM.stronglyAdapted t)).sub
      (((contDiff_expNegTest lam (n := 1)).continuous.comp_stronglyMeasurable
        (hM.stronglyAdapted 0)).mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t)))).add
      (hprog_d.stronglyAdapted_timeIntegral t))
  have hM_int : ∀ t : ℝ≥0, Integrable (M_proc t) (P x) := fun t ↦ by
    refine Integrable.of_bound ((hadp_M t).mono (ℱ.le t)).aestronglyMeasurable
      (2 + (t : ℝ) * C_d) ((hM.ae_nonneg hx).mono fun ω hω ↦ ?_)
    dsimp only [M_proc]
    rw [Real.norm_eq_abs]
    have he_t : |expNegTest lam (R t ω)| ≤ 1 := by
      rw [expNegTest_apply, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hω t])
    have he_0 : |expNegTest lam (R 0 ω)| ≤ 1 := by
      rw [expNegTest_apply, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hω 0])
    let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ d_fn (R u ω),
      ⟨hrc_d ω, fun u ↦ by
        obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT u
        exact ⟨_, hd_cont.continuousAt.tendsto.comp hl⟩⟩⟩
    have hI_le : |∫ u in (0 : ℝ)..(t : ℝ), d_fn (R u.toNNReal ω)| ≤ (t : ℝ) * C_d := by
      refine (intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans ?_
      refine (intervalIntegral.integral_mono_on t.coe_nonneg
        (yPath.intervalIntegrable 0 (t : ℝ)).abs intervalIntegrable_const
        fun u _ ↦ hd_bd (hω u.toNNReal)).trans_eq ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have ht1 := norm_add_le (expNegTest lam (R t ω) - expNegTest lam (R 0 ω))
      (∫ u in (0 : ℝ)..(t : ℝ), d_fn (R u.toNNReal ω))
    have ht2 := norm_sub_le (expNegTest lam (R t ω)) (expNegTest lam (R 0 ω))
    simp only [Real.norm_eq_abs] at ht1 ht2
    linarith
  refine ⟨hadp_M, fun {s t} hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hM_int t)
    (fun _ _ _ ↦ (hM_int s).integrableOn) (fun S hS _ ↦ ?_)
    (hadp_M s).aestronglyMeasurable).symm
  have hS_m : MeasurableSet S := (ℱ.le s) S hS
  let e_bcf : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : ℝ ↦ expNegTest lam (max 0 y))
      ((contDiff_expNegTest lam (n := 1)).continuous.comp (continuous_const.max continuous_id))
      1 (fun y ↦ by
        rw [Real.norm_eq_abs, expNegTest_apply, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_left (0 : ℝ) y]))
  let g_bcf : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : ℝ ↦ d_fn (max 0 y))
      (hd_cont.comp (continuous_const.max continuous_id))
      C_d (fun y ↦ by
        rw [Real.norm_eq_abs]
        exact hd_bd (le_max_left 0 y))
  suffices hzero : ∫ ω in S, (M_proc t ω - M_proc s ω) ∂(P x) = 0 by
    rw [integral_sub (hM_int t).integrableOn (hM_int s).integrableOn] at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hdiff_ae : ∀ᵐ ω ∂(P x).restrict S,
      M_proc t ω - M_proc s ω =
        (e_bcf (R t ω) - e_bcf (R s ω)) +
          ∫ u in Ioc (s : ℝ) (t : ℝ), g_bcf (R u.toNNReal ω) := by
    filter_upwards [ae_restrict_of_ae (hM.ae_nonneg hx)] with ω hω
    dsimp only [M_proc]
    let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ d_fn (R u ω),
      ⟨hrc_d ω, fun u ↦ by
        obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT u
        exact ⟨_, hd_cont.continuousAt.tendsto.comp hl⟩⟩⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (yPath.intervalIntegrable 0 (s : ℝ)) (yPath.intervalIntegrable (s : ℝ) (t : ℝ))
    dsimp only [yPath, SkorokhodSpace.coe_mk] at hadj
    have het : e_bcf (R t ω) = expNegTest lam (R t ω) := by
      change expNegTest lam (max 0 (R t ω)) = expNegTest lam (R t ω)
      rw [max_eq_right (hω t)]
    have hes : e_bcf (R s ω) = expNegTest lam (R s ω) := by
      change expNegTest lam (max 0 (R s ω)) = expNegTest lam (R s ω)
      rw [max_eq_right (hω s)]
    have hgi : ∫ u in (s : ℝ)..(t : ℝ), d_fn (R u.toNNReal ω) =
        ∫ u in Ioc (s : ℝ) (t : ℝ), g_bcf (R u.toNNReal ω) := by
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      change d_fn (R u.toNNReal ω) = d_fn (max 0 (R u.toNNReal ω))
      rw [max_eq_right (hω u.toNNReal)]
    linarith
  rw [integral_congr_ae hdiff_ae]
  let φ_S (u : ℝ) : ℝ := ∫ ω in S, e_bcf (R u.toNNReal ω) ∂(P x)
  have hstep_S : ∀ {u₁ u₂ : ℝ}, (s : ℝ) ≤ u₁ → u₁ < u₂ → u₂ - u₁ < δ_w →
      φ_S u₂ - φ_S u₁ =
        ∫ ω in S, (∫ ω', Real.exp (-lam * R (u₂ - u₁).toNNReal ω') ∂(P (R u₁.toNNReal ω)) -
          Real.exp (-lam * R u₁.toNNReal ω)) ∂(P x) ∧
      |φ_S u₂ - φ_S u₁| ≤ C_w * (u₂ - u₁) := fun {u₁ u₂} hu₁ hlt hsmall ↦ by
    have hsu₁ : s ≤ u₁.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u₁ (s.coe_nonneg.trans hu₁)]
      exact hu₁
    have hadd_u : u₂.toNNReal = u₁.toNNReal + (u₂ - u₁).toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal u₂ (s.coe_nonneg.trans (hu₁.trans hlt.le)),
        Real.coe_toNNReal u₁ (s.coe_nonneg.trans hu₁),
        Real.coe_toNNReal (u₂ - u₁) (sub_pos.mpr hlt).le]
      ring
    have hce := hM.markov_condExp hx u₁.toNNReal (u₂ - u₁).toNNReal e_bcf
    have he2_int : Integrable (fun ω ↦ e_bcf (R (u₁.toNNReal + (u₂ - u₁).toNNReal) ω)) (P x) :=
      Integrable.of_bound
        (e_bcf.continuous.comp_stronglyMeasurable
          ((hM.stronglyAdapted _).mono (ℱ.le _))).aestronglyMeasurable ‖e_bcf‖
        (Eventually.of_forall fun _ ↦ e_bcf.norm_coe_le_norm _)
    have he1_int : Integrable (fun ω ↦ e_bcf (R u₁.toNNReal ω)) (P x) :=
      Integrable.of_bound
        (e_bcf.continuous.comp_stronglyMeasurable
          ((hM.stronglyAdapted _).mono (ℱ.le _))).aestronglyMeasurable ‖e_bcf‖
        (Eventually.of_forall fun _ ↦ e_bcf.norm_coe_le_norm _)
    have hS_u₁ : MeasurableSet[ℱ u₁.toNNReal] S := (ℱ.mono hsu₁) S hS
    have hset_ce : ∫ ω in S, e_bcf (R u₂.toNNReal ω) ∂(P x) =
        ∫ ω in S, (∫ ω', e_bcf (R (u₂ - u₁).toNNReal ω') ∂(P (R u₁.toNNReal ω))) ∂(P x) := by
      rw [hadd_u, ← setIntegral_condExp (ℱ.le u₁.toNNReal) he2_int hS_u₁]
      exact setIntegral_congr_ae hS_m (hce.mono fun ω hω _ ↦ hω)
    have hke_int : Integrable
        (fun ω ↦ ∫ ω', e_bcf (R (u₂ - u₁).toNNReal ω') ∂(P (R u₁.toNNReal ω))) (P x) := by
      have hm_semi : Measurable (fun y : ℝ≥0 ↦ ∫ ω', e_bcf (R (u₂ - u₁).toNNReal ω') ∂(P y)) :=
        hM.measurable_semigroup (u₂ - u₁).toNNReal e_bcf
      have hae_eq : (fun ω ↦ ∫ ω', e_bcf (R (u₂ - u₁).toNNReal ω') ∂(P (R u₁.toNNReal ω)))
          =ᵐ[P x] fun ω ↦ ∫ ω', e_bcf (R (u₂ - u₁).toNNReal ω')
            ∂(P ((R u₁.toNNReal ω).toNNReal : ℝ)) :=
        (hM.ae_nonneg hx).mono fun ω hω ↦ by
          dsimp only
          rw [Real.coe_toNNReal _ (hω u₁.toNNReal)]
      have hm_comp : Measurable (fun ω ↦ ∫ ω', e_bcf (R (u₂ - u₁).toNNReal ω')
          ∂(P ((R u₁.toNNReal ω).toNNReal : ℝ))) :=
        hm_semi.comp (measurable_real_toNNReal.comp
          (((hM.stronglyAdapted u₁.toNNReal).mono (ℱ.le _)).measurable))
      refine (Integrable.of_bound hm_comp.aestronglyMeasurable
        ‖e_bcf‖ (Eventually.of_forall fun ω ↦ ?_)).congr hae_eq.symm
      let _ := hM.isProbabilityMeasure ((R u₁.toNNReal ω).toNNReal.coe_nonneg)
      exact (norm_integral_le_of_norm_le_const (C := ‖e_bcf‖)
        (Eventually.of_forall fun _ ↦ e_bcf.norm_coe_le_norm _)).trans_eq
          (by rw [probReal_univ, mul_one])
    have hdiff_eq : φ_S u₂ - φ_S u₁ =
        ∫ ω in S, (∫ ω', Real.exp (-lam * R (u₂ - u₁).toNNReal ω') ∂(P (R u₁.toNNReal ω)) -
          Real.exp (-lam * R u₁.toNNReal ω)) ∂(P x) := by
      dsimp only [φ_S]
      rw [hset_ce, ← integral_sub hke_int.integrableOn he1_int.integrableOn]
      refine setIntegral_congr_ae hS_m ((hM.ae_nonneg hx).mono fun ω hω _ ↦ ?_)
      have h1 : ∫ ω', e_bcf (R (u₂ - u₁).toNNReal ω') ∂(P (R u₁.toNNReal ω)) =
          ∫ ω', Real.exp (-lam * R (u₂ - u₁).toNNReal ω') ∂(P (R u₁.toNNReal ω)) :=
        integral_congr_ae ((hM.ae_nonneg (hω u₁.toNNReal)).mono fun ω' hω' ↦ by
          change expNegTest lam (max 0 (R _ ω')) = _
          rw [max_eq_right (hω' _), expNegTest_apply])
      have h2 : e_bcf (R u₁.toNNReal ω) = Real.exp (-lam * R u₁.toNNReal ω) := by
        change expNegTest lam (max 0 (R _ ω)) = _
        rw [max_eq_right (hω _), expNegTest_apply]
      rw [h1, h2]
    refine ⟨hdiff_eq, ?_⟩
    rw [hdiff_eq, ← Real.norm_eq_abs]
    have _ : IsFiniteMeasure ((P x).restrict S) :=
      ⟨(Measure.restrict_apply_univ S).trans_lt (measure_lt_top _ _)⟩
    refine (norm_integral_le_of_norm_le_const (C := C_w * (u₂ - u₁))
      (ae_restrict_of_ae ((hM.ae_nonneg hx).mono fun ω hω ↦ ?_))).trans ?_
    · rw [Real.norm_eq_abs]
      have hq := hquot_bd (hω u₁.toNNReal) (u₂ - u₁) ⟨sub_pos.mpr hlt, hsmall⟩
      rw [abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hq
      exact hq
    · have hle1 : ((P x).restrict S).real univ ≤ 1 := by
        rw [Measure.real_def, Measure.restrict_apply_univ]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      exact mul_le_of_le_one_right (mul_nonneg _hCw_nn (sub_pos.mpr hlt).le) hle1
  have hφ_cont : ContinuousOn φ_S (Icc (s : ℝ) (t : ℝ)) := by
    intro u₀ hu₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let η : ℝ := min (δ_w / 2) (ε / (C_w + 1))
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (div_pos hε (by positivity))
    refine ⟨η, hη_pos, fun u hu hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases lt_trichotomy u u₀ with hlt | rfl | hgt
    · have hsmall : u₀ - u < δ_w :=
        (le_abs_self _).trans_lt ((abs_sub_comm u u₀ ▸ hdist).trans_le
          ((min_le_left _ _).trans (half_lt_self hδ_pos).le))
      have hb := (hstep_S hu.1 hlt hsmall).2
      rw [abs_sub_comm]
      have hlt_ε : (C_w + 1) * (u₀ - u) < ε := by
        have h1 : u₀ - u < ε / (C_w + 1) := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdist
          exact hdist.trans_le (min_le_right _ _)
        exact (lt_div_iff₀' (by positivity)).mp h1
      nlinarith [sub_pos.mpr hlt]
    · simp [hε]
    · have hsmall : u - u₀ < δ_w := by
        rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
        exact hdist.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
      have hb := (hstep_S hu₀.1 hgt hsmall).2
      have hlt_ε : (C_w + 1) * (u - u₀) < ε := by
        rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
        exact (lt_div_iff₀' (by positivity)).mp (hdist.trans_le (min_le_right _ _))
      nlinarith [sub_pos.mpr hgt]
  have hφ_d : ∀ u ∈ Ioo (s : ℝ) (t : ℝ),
      HasDerivWithinAt φ_S (-∫ ω in S, g_bcf (R u.toNNReal ω) ∂(P x)) (Ioi u) u := fun u hu ↦ by
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    have _ : IsFiniteMeasure ((P x).restrict S) :=
      ⟨(Measure.restrict_apply_univ S).trans_lt (measure_lt_top _ _)⟩
    have hm_semi : ∀ h : ℝ, Measurable
        (fun ω : Ω ↦ ∫ ω', e_bcf (R h.toNNReal ω') ∂(P ((R u.toNNReal ω).toNNReal : ℝ))) :=
      fun h ↦ (hM.measurable_semigroup h.toNNReal e_bcf).comp
        (measurable_real_toNNReal.comp
          (((hM.stronglyAdapted u.toNNReal).mono (ℱ.le _)).measurable))
    have hdct : Tendsto (fun v : ℝ ↦
        ∫ ω in S, ((∫ ω', e_bcf (R (v - u).toNNReal ω') ∂(P ((R u.toNNReal ω).toNNReal : ℝ)) -
          e_bcf (R u.toNNReal ω)) / (v - u)) ∂(P x))
        (𝓝[>] u) (𝓝 (∫ ω in S, -g_bcf (R u.toNNReal ω) ∂(P x))) := by
      have hq_meas : ∀ v : ℝ, Measurable (fun ω : Ω ↦
          (∫ ω', e_bcf (R (v - u).toNNReal ω') ∂(P ((R u.toNNReal ω).toNNReal : ℝ)) -
            e_bcf (R u.toNNReal ω)) / (v - u)) := fun v ↦
        ((hm_semi (v - u)).sub (e_bcf.continuous.measurable.comp
          (((hM.stronglyAdapted u.toNNReal).mono (ℱ.le _)).measurable))).div_const (v - u)
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_w)
        (eventually_nhdsWithin_of_forall fun v _ ↦ (hq_meas v).aestronglyMeasurable)
        ((Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right u hδ_pos))) fun v hv ↦
          ae_restrict_of_ae ((hM.ae_nonneg hx).mono fun ω hω ↦ by
            have hh_pos : 0 < v - u := sub_pos.mpr hv.1
            have hh_lt : v - u < δ_w := by linarith [hv.2]
            rw [Real.coe_toNNReal _ (hω u.toNNReal)]
            have h1 : ∫ ω', e_bcf (R (v - u).toNNReal ω') ∂(P (R u.toNNReal ω)) =
                ∫ ω', Real.exp (-lam * R (v - u).toNNReal ω') ∂(P (R u.toNNReal ω)) :=
              integral_congr_ae ((hM.ae_nonneg (hω u.toNNReal)).mono fun ω' hω' ↦ by
                change expNegTest lam (max 0 (R _ ω')) = _
                rw [max_eq_right (hω' _), expNegTest_apply])
            have h2 : e_bcf (R u.toNNReal ω) = Real.exp (-lam * R u.toNNReal ω) := by
              change expNegTest lam (max 0 (R _ ω)) = _
              rw [max_eq_right (hω _), expNegTest_apply]
            rw [h1, h2, Real.norm_eq_abs]
            exact hquot_bd (hω u.toNNReal) (v - u) ⟨hh_pos, hh_lt⟩))
        (integrable_const C_w)
        (ae_restrict_of_ae ((hM.ae_nonneg hx).mono fun ω hω ↦ ?_))
      have ht0 : Tendsto (fun v : ℝ ↦ v - u) (𝓝[>] u) (𝓝 0) := by
        have hc : Continuous (fun v : ℝ ↦ v - u) := continuous_id.sub continuous_const
        have h1 := (hc.tendsto u).mono_left (nhdsWithin_le_nhds (s := Ioi u))
        rwa [sub_self] at h1
      have hsub_gt : Tendsto (fun v : ℝ ↦ v - u) (𝓝[>] u) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
          (eventually_nhdsWithin_of_forall fun v (hv : u < v) ↦ sub_pos.mpr hv)
      have hlim_u := (hquot_lim (hω u.toNNReal)).comp hsub_gt
      have hg_eq : -(bondGenF R P lam + R u.toNNReal ω * (bondGenR R P lam - 1)) *
          Real.exp (-lam * R u.toNNReal ω) = -g_bcf (R u.toNNReal ω) := by
        change _ = -d_fn (max 0 (R u.toNNReal ω))
        rw [max_eq_right (hω u.toNNReal)]
        dsimp only [d_fn, expNegTest_apply]
        ring
      rw [← hg_eq]
      refine hlim_u.congr' (eventually_nhdsWithin_of_forall fun v (_hv : u < v) ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.coe_toNNReal _ (hω u.toNNReal)]
      have h1 : ∫ ω', e_bcf (R (v - u).toNNReal ω') ∂(P (R u.toNNReal ω)) =
          ∫ ω', Real.exp (-lam * R (v - u).toNNReal ω') ∂(P (R u.toNNReal ω)) :=
        integral_congr_ae ((hM.ae_nonneg (hω u.toNNReal)).mono fun ω' hω' ↦ by
          change expNegTest lam (max 0 (R _ ω')) = _
          rw [max_eq_right (hω' _), expNegTest_apply])
      have h2 : e_bcf (R u.toNNReal ω) = Real.exp (-lam * R u.toNNReal ω) := by
        change expNegTest lam (max 0 (R _ ω)) = _
        rw [max_eq_right (hω _), expNegTest_apply]
      rw [h1, h2]
    rw [integral_neg] at hdct
    refine hdct.congr'
      ((Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right u hδ_pos))) fun v hv ↦ ?_)
    have hh_lt : v - u < δ_w := by linarith [hv.2]
    have hst_eq := (hstep_S hu.1.le hv.1 hh_lt).1
    rw [slope_def_module, smul_eq_mul, inv_mul_eq_div, hst_eq, ← integral_div]
    refine setIntegral_congr_ae hS_m ((hM.ae_nonneg hx).mono fun ω hω _ ↦ ?_)
    rw [Real.coe_toNNReal _ (hω u.toNNReal)]
    have h1 : ∫ ω', e_bcf (R (v - u).toNNReal ω') ∂(P (R u.toNNReal ω)) =
        ∫ ω', Real.exp (-lam * R (v - u).toNNReal ω') ∂(P (R u.toNNReal ω)) :=
      integral_congr_ae ((hM.ae_nonneg (hω u.toNNReal)).mono fun ω' hω' ↦ by
        change expNegTest lam (max 0 (R _ ω')) = _
        rw [max_eq_right (hω' _), expNegTest_apply])
    have h2 : e_bcf (R u.toNNReal ω) = Real.exp (-lam * R u.toNNReal ω) := by
      change expNegTest lam (max 0 (R _ ω)) = _
      rw [max_eq_right (hω _), expNegTest_apply]
    rw [h1, h2]
  have hprog_R : IsStronglyProgressive ℱ R :=
    MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
      hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)
  have hprod_sm : StronglyMeasurable
      (Function.uncurry fun u : ℝ ↦ fun ω : Ω ↦ g_bcf (R (min u.toNNReal t) ω)) := by
    have hm1 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
        (fun p : ℝ × Ω ↦ R (min p.1.toNNReal t) p.2) :=
      (hprog_R t).comp_measurable
        (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
          (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd)
    exact g_bcf.continuous.comp_stronglyMeasurable
      (hm1.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le t)))
  let ν_st : Measure ℝ := volume.restrict (Ioc (s : ℝ) (t : ℝ))
  let μ_S : Measure Ω := (P x).restrict S
  have _ : IsFiniteMeasure ν_st := ⟨by simp [ν_st]⟩
  have _ : IsFiniteMeasure μ_S :=
    ⟨(Measure.restrict_apply_univ S).trans_lt (measure_lt_top _ _)⟩
  have hprod_int : Integrable
      (Function.uncurry fun u : ℝ ↦ fun ω : Ω ↦ g_bcf (R (min u.toNNReal t) ω))
      (ν_st.prod μ_S) :=
    Integrable.of_bound hprod_sm.aestronglyMeasurable ‖g_bcf‖
      (Eventually.of_forall fun _ ↦ g_bcf.norm_coe_le_norm _)
  have hut_of_mem : ∀ u ∈ Ioc (s : ℝ) (t : ℝ), u.toNNReal ≤ t := fun u hu ↦ by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal u (s.coe_nonneg.trans hu.1.le)]
    exact hu.2
  have hfub : ∫ ω in S, (∫ u in Ioc (s : ℝ) (t : ℝ), g_bcf (R u.toNNReal ω)) ∂(P x) =
      ∫ u in Ioc (s : ℝ) (t : ℝ), (∫ ω in S, g_bcf (R u.toNNReal ω) ∂(P x)) := by
    have hmin_eq : ∀ ω : Ω, (∫ u in Ioc (s : ℝ) (t : ℝ), g_bcf (R u.toNNReal ω)) =
        ∫ u, g_bcf (R (min u.toNNReal t) ω) ∂ν_st := fun ω ↦
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [min_eq_left (hut_of_mem u hu)]
    simp_rw [hmin_eq]
    change (∫ ω, (∫ u, g_bcf (R (min u.toNNReal t) ω) ∂ν_st) ∂μ_S) = _
    rw [(MeasureTheory.integral_integral_swap hprod_int).symm]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp_rw [min_eq_left (hut_of_mem u hu)]
    rfl
  have hd_S_int : IntervalIntegrable
      (fun u : ℝ ↦ -∫ ω in S, g_bcf (R u.toNNReal ω) ∂(P x)) volume (s : ℝ) (t : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr hst)]
    refine hprod_int.integral_prod_left.neg.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    dsimp only [Pi.neg_apply, Function.uncurry]
    simp_rw [min_eq_left (hut_of_mem u hu)]
    rfl
  have hftc_S := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (NNReal.coe_le_coe.mpr hst) hφ_cont hφ_d hd_S_int
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst),
    ← hfub] at hftc_S
  have he_int : ∀ r : ℝ≥0, Integrable (fun ω ↦ e_bcf (R r ω)) (P x) := fun r ↦
    Integrable.of_bound (e_bcf.continuous.comp_stronglyMeasurable
      ((hM.stronglyAdapted r).mono (ℱ.le r))).aestronglyMeasurable ‖e_bcf‖
      (Eventually.of_forall fun _ ↦ e_bcf.norm_coe_le_norm _)
  have he_diff_int : Integrable (fun ω ↦ e_bcf (R t ω) - e_bcf (R s ω)) μ_S :=
    ((he_int t).sub (he_int s)).integrableOn
  have hg_I_int : Integrable
      (fun ω ↦ ∫ u in Ioc (s : ℝ) (t : ℝ), g_bcf (R u.toNNReal ω)) μ_S := by
    refine hprod_int.integral_prod_right.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_)
    dsimp only [Function.uncurry]
    rw [min_eq_left (hut_of_mem u hu)]
  have hφ_ts : ∫ ω in S, (e_bcf (R t ω) - e_bcf (R s ω)) ∂(P x) = φ_S (t : ℝ) - φ_S (s : ℝ) := by
    have ht_nn : (t : ℝ).toNNReal = t := NNReal.eq (Real.coe_toNNReal _ t.coe_nonneg)
    have hs_nn : (s : ℝ).toNNReal = s := NNReal.eq (Real.coe_toNNReal _ s.coe_nonneg)
    dsimp only [φ_S]
    rw [ht_nn, hs_nn, ← integral_sub (he_int t).integrableOn (he_int s).integrableOn]
  change ∫ ω, ((e_bcf (R t ω) - e_bcf (R s ω)) +
      ∫ u in Ioc (s : ℝ) (t : ℝ), g_bcf (R u.toNNReal ω)) ∂μ_S = 0
  rw [integral_add he_diff_int hg_I_int]
  change (∫ ω in S, (e_bcf (R t ω) - e_bcf (R s ω)) ∂(P x)) +
      (∫ ω in S, (∫ u in Ioc (s : ℝ) (t : ℝ), g_bcf (R u.toNNReal ω)) ∂(P x)) = 0
  linarith [hφ_ts, hftc_S]

end ProbabilityTheory

end
