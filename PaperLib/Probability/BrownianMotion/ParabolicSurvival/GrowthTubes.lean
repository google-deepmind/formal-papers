module

public import PaperLib.Probability.BrownianMotion.ParabolicDrift
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.FoldedNormal.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Subquadratic Growth, Small-Ball Tubes, and Linear-Drift Hitting for Brownian Motion

This module develops pathwise growth, uniform small-ball/tube positivity, and linear-drift hitting
bounds for arbitrary `IsBrownianReal` processes, building on
`PaperLib.Probability.BrownianMotion.ParabolicDrift`:

* Almost-sure subquadratic growth `B_s / s² → 0` as `s → ∞` (`ae_tendsto_div_sq_atTop_zero`).
* Reflection excursion tail bound `P(∃ s ≤ h, a ≤ |B_s|) ≤ 4 exp (-a² / (2 h))`
  (`measureReal_exists_abs_ge_le_exp`).
* Strict positivity of the Brownian small ball `P(∀ s ≤ R, |B_s| < η) > 0`
  (`measure_sup_abs_lt_pos`) and of positive-width tubes around any `C¹` deterministic path starting
  at `0` (`measure_tube_drift_pos`).
* Exact defective hitting probability `P.real(∃ s ≥ 0, B_s + μ s ≤ -h) = exp (-2 μ h)` and upper
  bound `≤ exp (-2 μ h)` for `μ, h > 0` (`measureReal_exists_linearDrift_le_eq`,
  `measureReal_exists_linearDrift_le_le_exp`).

## Main declarations

* `ProbabilityTheory.IsBrownianReal.ae_tendsto_div_sq_atTop_zero`
* `ProbabilityTheory.IsBrownianReal.measureReal_exists_abs_ge_le_exp`
* `ProbabilityTheory.IsBrownianReal.measure_sup_abs_lt_pos`
* `ProbabilityTheory.IsBrownianReal.measure_tube_drift_pos`
* `ProbabilityTheory.IsBrownianReal.measureReal_exists_linearDrift_le_eq`
* `ProbabilityTheory.IsBrownianReal.measureReal_exists_linearDrift_le_le_exp`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section GrowthTubesLinear

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Transfer of an a.e. property defined on rational-indexed paths from `gluedWienerProcess` to any
`IsBrownianReal` via `map_ratPath_eq`. -/
private lemma ae_of_gluedWiener_ratPath (hB : IsBrownianReal B P)
    {E : Set (ℚ≥0 → ℝ)} (hE : MeasurableSet E)
    (hG : ∀ᵐ ω ∂stdWienerInfinitePi, (fun q : ℚ≥0 ↦ gluedWienerProcess (q : ℝ≥0) ω) ∈ E) :
    ∀ᵐ ω ∂P, (fun q : ℚ≥0 ↦ B (q : ℝ≥0) ω) ∈ E := by
  have hB_ae : AEMeasurable (fun ω (q : ℚ≥0) ↦ B (q : ℝ≥0) ω) P :=
    AEMeasurable.of_eval fun q ↦ hB.aemeasurable (q : ℝ≥0)
  have hG_ae : AEMeasurable (fun ω (q : ℚ≥0) ↦ gluedWienerProcess (q : ℝ≥0) ω)
      stdWienerInfinitePi :=
    AEMeasurable.of_eval fun q ↦ (measurable_gluedWienerProcess (q : ℝ≥0)).aemeasurable
  rw [ae_iff]
  have hG0 : stdWienerInfinitePi
      ((fun ω (q : ℚ≥0) ↦ gluedWienerProcess (q : ℝ≥0) ω) ⁻¹' Eᶜ) = 0 := by
    rw [ae_iff] at hG
    exact hG
  change P ((fun ω (q : ℚ≥0) ↦ B (q : ℝ≥0) ω) ⁻¹' Eᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hB_ae hE.compl,
    hB.toIsPreBrownianReal.map_ratPath_eq isPreBrownianReal_gluedWienerProcess,
    Measure.map_apply_of_aemeasurable hG_ae hE.compl, hG0]

/-- Equality of measure for any measurable event on rational-indexed paths between an arbitrary
`IsPreBrownianReal` and `gluedWienerProcess`. -/
private lemma measure_ratPath_eq_gluedWiener (hB : IsPreBrownianReal B P)
    {E : Set (ℚ≥0 → ℝ)} (hE : MeasurableSet E) :
    P ((fun ω (q : ℚ≥0) ↦ B (q : ℝ≥0) ω) ⁻¹' E) =
      stdWienerInfinitePi ((fun ω (q : ℚ≥0) ↦ gluedWienerProcess (q : ℝ≥0) ω) ⁻¹' E) := by
  have hB_ae : AEMeasurable (fun ω (q : ℚ≥0) ↦ B (q : ℝ≥0) ω) P :=
    AEMeasurable.of_eval fun q ↦ hB.aemeasurable (q : ℝ≥0)
  have hG_ae : AEMeasurable (fun ω (q : ℚ≥0) ↦ gluedWienerProcess (q : ℝ≥0) ω)
      stdWienerInfinitePi :=
    AEMeasurable.of_eval fun q ↦ (measurable_gluedWienerProcess (q : ℝ≥0)).aemeasurable
  rw [← Measure.map_apply_of_aemeasurable hB_ae hE,
    hB.map_ratPath_eq isPreBrownianReal_gluedWienerProcess,
    Measure.map_apply_of_aemeasurable hG_ae hE]

/-- **Almost-sure strong law `B_s / s → 0` for any `IsBrownianReal`** (without assuming
`StronglyMeasurable (B t)`). -/
private lemma IsBrownianReal.ae_tendsto_div_atTop_zero_of_isBrownianReal
    (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun s : ℝ≥0 ↦ B s ω / (s : ℝ)) atTop (𝓝 0) := by
  let E : Set (ℚ≥0 → ℝ) :=
    ⋂ n : ℕ, ⋃ N : ℕ, ⋂ (q : ℚ≥0) (_ : (N : ℚ≥0) ≤ q),
      {f : ℚ≥0 → ℝ | |f q| ≤ (1 / ((n : ℝ) + 1)) * (q : ℝ)}
  have hE_meas : MeasurableSet E := by
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply q)) measurable_const
  have hG_slln : ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun s : ℝ≥0 ↦ gluedWienerProcess s ω / (s : ℝ)) atTop (𝓝 0) :=
    isBrownianReal_gluedWienerProcess.ae_tendsto_div_atTop_zero fun t ↦
      (measurable_gluedWienerProcess t).stronglyMeasurable
  have hG_in_E : ∀ᵐ ω ∂stdWienerInfinitePi,
      (fun q : ℚ≥0 ↦ gluedWienerProcess (q : ℝ≥0) ω) ∈ E := by
    filter_upwards [hG_slln] with ω hω
    simp only [E, mem_iInter, mem_iUnion, mem_ofPred_eq]
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hω) (1 / ((n : ℝ) + 1)) hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max (M : ℝ) 1)
    refine ⟨N, fun q hq ↦ ?_⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have h1 : (1 : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt hN
      have h2 : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hMq : M ≤ (q : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      have h1 : (M : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN
      have h2 : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      exact h1.le.trans h2
    have hlt := hM (q : ℝ≥0) hMq
    have hq_cast : ((q : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    rw [Real.dist_eq, sub_zero, abs_div, hq_cast, abs_of_pos hq_pos, div_lt_iff₀ hq_pos] at hlt
    exact hlt.le
  filter_upwards [hB.cont, ae_of_gluedWiener_ratPath hB hE_meas hG_in_E] with ω hcont hωE
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  simp only [E, mem_iInter, mem_iUnion, mem_ofPred_eq] at hωE
  obtain ⟨N, hN⟩ := hωE n
  refine ⟨max (N : ℝ≥0) 1, fun s hs ↦ ?_⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : (1 : ℝ≥0) ≤ s := (le_max_right _ _).trans hs
    exact_mod_cast (zero_lt_one.trans_le this)
  have hNs : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast (le_max_left _ _).trans hs
  have hle : |B s ω| ≤ (1 / ((n : ℝ) + 1)) * (s : ℝ) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hcont_at : ContinuousAt (fun u : ℝ≥0 ↦ |B u ω| - (1 / ((n : ℝ) + 1)) * (u : ℝ)) s :=
      (hcont.abs.sub (continuous_const.mul NNReal.continuous_coe)).continuousAt
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont_at δ hδ
    obtain ⟨q_r, hsq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right (s : ℝ) hρ_pos)
    have hq_nn : (0 : ℚ) ≤ q_r := by exact_mod_cast (hs_pos.le.trans hsq.le)
    let q : ℚ≥0 := ⟨q_r, hq_nn⟩
    have hNq : (N : ℚ≥0) ≤ q := by
      rw [← NNRat.cast_le (K := ℝ)]; simp only [NNRat.cast_natCast]
      exact hNs.trans hsq.le
    have hdist : dist (q : ℝ≥0) s < ρ := by
      have hqc : ((q : ℝ≥0) : ℝ) = (q_r : ℝ) := rfl
      rw [NNReal.dist_eq, hqc]
      have hsub_pos : 0 < (q_r : ℝ) - (s : ℝ) := sub_pos.mpr hsq
      rw [abs_of_pos hsub_pos]
      linarith
    have hclose := hρ hdist
    rw [Real.dist_eq] at hclose
    have hq_bound := hN q hNq
    have hq_cast : ((q : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    rw [hq_cast] at hclose
    linarith [abs_lt.mp hclose]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs_pos, div_lt_iff₀ hs_pos]
  exact hle.trans_lt (mul_lt_mul_of_pos_right hn hs_pos)

/-- **Almost-sure subquadratic growth of Brownian motion**: for any Brownian motion `B` under `P`,
`B_s / s² → 0` as `s → ∞` almost surely. -/
theorem IsBrownianReal.ae_tendsto_div_sq_atTop_zero (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Tendsto (fun s : ℝ≥0 ↦ B s ω / (s : ℝ) ^ 2) atTop (𝓝 0) := by
  filter_upwards [hB.ae_tendsto_div_atTop_zero_of_isBrownianReal] with ω hω
  have hinv : Tendsto (fun s : ℝ≥0 ↦ ((s : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hmul : Tendsto (fun s : ℝ≥0 ↦ (B s ω / (s : ℝ)) * ((s : ℝ))⁻¹) atTop (𝓝 (0 * 0)) :=
    hω.mul hinv
  rw [mul_zero] at hmul
  exact hmul.congr fun s ↦ by rw [sq, ← div_div, div_eq_mul_inv (B s ω / (s : ℝ))]

/-- Gaussian upper tail bound `P(N(0, v) ≥ a) ≤ exp (-a² / (2 v))` for `v > 0` and `a ≥ 0`. -/
private lemma measure_Ici_gaussianReal_le_exp {v : ℝ≥0} (hv : 0 < v) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 v).real (Ici a) ≤ exp (-(a ^ 2 / (2 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  let t : ℝ := a / (v : ℝ)
  have ht : 0 ≤ t := div_nonneg ha hv_pos.le
  have hlaw_id : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) := HasLaw.id
  have hint : Integrable (fun x : ℝ ↦ exp (t * x)) (gaussianReal 0 v) :=
    mgf_pos_iff.mp (mgf_gaussianReal hlaw_id t ▸ exp_pos _)
  have hchern := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (t := t) a ht hint
  rw [mgf_gaussianReal hlaw_id t] at hchern
  change (gaussianReal 0 v).real (Ici a) ≤ _ at hchern
  refine hchern.trans_eq ?_
  rw [← exp_add]
  congr 1
  dsimp [t]
  field_simp [hv_pos.ne']
  ring

/-- **Reflection-based excursion tail bound for Brownian motion**: for `h > 0` and `a ≥ 0`,
`P.real {ω | ∃ s ∈ Icc 0 h, a ≤ |B s ω|} ≤ 4 * exp (-a² / (2 h))`. -/
theorem IsBrownianReal.measureReal_exists_abs_ge_le_exp (hB : IsBrownianReal B P)
    {h : ℝ≥0} (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | ∃ s ∈ Icc 0 h, a ≤ |B s ω|} ≤ 4 * exp (-(a ^ 2 / (2 * (h : ℝ)))) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hpos_bound (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
      P.real {ω | ∃ s ∈ Icc 0 h, a ≤ W s ω} ≤ 2 * exp (-(a ^ 2 / (2 * (h : ℝ)))) := by
    have hM_law := hW.hasLaw_processRunningMax_foldedNormalMeasure hh
    have hset : {ω | ∃ s ∈ Icc 0 h, a ≤ W s ω} =ᵐ[P]
        processRunningMax W h ⁻¹' Ici a :=
      hW.cont.mono fun ω hω ↦ ⟨fun ⟨s, hs, hsa⟩ ↦
          hsa.trans (le_processRunningMax_of_mem_Icc hω hs),
        fun hM ↦ by
          obtain ⟨s, hs, hs_eq⟩ := exists_mem_Icc_eq_processRunningMax hω h
          exact ⟨s, hs, hs_eq.symm ▸ hM⟩⟩
    rw [measureReal_congr hset, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hM_law.aemeasurable measurableSet_Ici, hM_law.map_eq,
      TauCeti.Probability.foldedNormalMeasure_of_scale_pos
        (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hh)),
      show (√(h : ℝ) ^ 2).toNNReal = h by
        ext; rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sq_sqrt (NNReal.coe_nonneg h)],
      Measure.map_apply continuous_abs.measurable measurableSet_Ici]
    have hsub : (|·| : ℝ → ℝ) ⁻¹' Ici a ⊆ Ici a ∪ Iic (-a) := fun y hy ↦ by
      rcases le_total 0 y with h0 | h0
      · left; rwa [mem_preimage, mem_Ici, abs_of_nonneg h0] at hy
      · right; rw [mem_preimage, mem_Ici, abs_of_nonpos h0] at hy; exact mem_Iic.mpr (by linarith)
    have hneg_eq : (gaussianReal 0 h).real (Iic (-a)) = (gaussianReal 0 h).real (Ici a) := by
      have hsym : (gaussianReal 0 h).map Neg.neg = gaussianReal 0 h := by
        simpa using gaussianReal_map_neg (μ := 0) (v := h)
      rw [← hsym, map_measureReal_apply measurable_neg measurableSet_Iic, hsym]
      have hpre : Neg.neg ⁻¹' Iic (-a) = Ici a := Set.ext fun y ↦ neg_le_neg_iff
      rw [hpre]
    calc ((gaussianReal 0 h) ((|·| : ℝ → ℝ) ⁻¹' Ici a)).toReal
        ≤ (gaussianReal 0 h).real (Ici a ∪ Iic (-a)) := measureReal_mono hsub
      _ ≤ (gaussianReal 0 h).real (Ici a) + (gaussianReal 0 h).real (Iic (-a)) :=
          measureReal_union_le _ _
      _ = 2 * (gaussianReal 0 h).real (Ici a) := by rw [hneg_eq, two_mul]
      _ ≤ 2 * exp (-(a ^ 2 / (2 * (h : ℝ)))) :=
          mul_le_mul_of_nonneg_left (measure_Ici_gaussianReal_le_exp hh ha) (by norm_num)
  have hsub : {ω | ∃ s ∈ Icc 0 h, a ≤ |B s ω|} ⊆
      {ω | ∃ s ∈ Icc 0 h, a ≤ B s ω} ∪ {ω | ∃ s ∈ Icc 0 h, a ≤ (-B) s ω} := by
    rintro ω ⟨s, hs, hsa⟩
    rcases le_total 0 (B s ω) with h0 | h0
    · left; exact ⟨s, hs, by rwa [abs_of_nonneg h0] at hsa⟩
    · right; exact ⟨s, hs, by rw [abs_of_nonpos h0] at hsa; exact hsa⟩
  calc P.real {ω | ∃ s ∈ Icc 0 h, a ≤ |B s ω|}
      ≤ P.real ({ω | ∃ s ∈ Icc 0 h, a ≤ B s ω} ∪ {ω | ∃ s ∈ Icc 0 h, a ≤ (-B) s ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | ∃ s ∈ Icc 0 h, a ≤ B s ω} + P.real {ω | ∃ s ∈ Icc 0 h, a ≤ (-B) s ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * exp (-(a ^ 2 / (2 * (h : ℝ)))) + 2 * exp (-(a ^ 2 / (2 * (h : ℝ)))) :=
        add_le_add (hpos_bound B hB) (hpos_bound (-B) hB.neg)
    _ = 4 * exp (-(a ^ 2 / (2 * (h : ℝ)))) := by ring

private lemma isOpen_pathBall (r : ℝ) :
    IsOpen {γ : C(unitInterval, ℝ) | ∀ u : unitInterval, |γ u| < r} := by
  rw [Metric.isOpen_iff]
  intro γ hγ
  have hcont : Continuous (fun u : unitInterval ↦ |γ u|) := continuous_abs.comp γ.continuous
  obtain ⟨u₀, _, hu₀⟩ := (isCompact_univ.image hcont).sSup_mem (Set.univ_nonempty.image _)
  set M := sSup ((fun u : unitInterval ↦ |γ u|) '' univ)
  have hM_lt : M < r := by rw [← hu₀]; exact hγ u₀
  refine ⟨r - M, sub_pos.mpr hM_lt, fun γ' hγ' u ↦ ?_⟩
  have hd : |γ' u - γ u| < r - M := (ContinuousMap.dist_apply_le_dist u).trans_lt hγ'
  have hγu : |γ u| ≤ M := le_csSup (isCompact_univ.image hcont).bddAbove ⟨u, trivial, rfl⟩
  linarith [abs_sub_abs_le_abs_sub (γ' u) (γ u)]

private lemma measure_ball_eq_preimage_pathOnIcc {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P')
    {R : ℝ≥0} (hR : 0 < R) (η : ℝ) :
    P' {ω | ∀ s ∈ Icc 0 R, |W s ω| < η} =
      P' (pathOnIcc R W ⁻¹' {γ : C(unitInterval, ℝ) | ∀ u : unitInterval, |γ u| < η}) := by
  refine measure_congr (hW.cont.mono fun ω hω ↦ ⟨fun h u ↦ ?_, fun h s hs ↦ ?_⟩)
  · rw [pathOnIcc_apply_of_continuous hω]
    have hu1 : (u : ℝ).toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.property.1]; exact u.property.2
    exact h _ ⟨bot_le, by simpa using mul_le_mul_of_nonneg_left hu1 R.val_nonneg⟩
  · let u : unitInterval := ⟨(s : ℝ) / R, div_nonneg s.val_nonneg R.val_nonneg,
      (div_le_one (NNReal.coe_pos.mpr hR)).mpr (NNReal.coe_le_coe.mpr hs.2)⟩
    have hu := h u
    rw [pathOnIcc_apply_of_continuous hω] at hu
    have harg : R * (u : ℝ).toNNReal = s := by
      ext; simp [u, Real.coe_toNNReal _ u.property.1, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hR).ne']
    rwa [harg] at hu

/-- **Positive probability of the Brownian small ball**: for any `IsBrownianReal B P`, `R > 0`,
and `η > 0`, the uniform ball `{ω | ∀ s ∈ Icc 0 R, |B s ω| < η}` has strictly positive measure. -/
theorem IsBrownianReal.measure_sup_abs_lt_pos (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    0 < P {ω | ∀ s ∈ Icc 0 R, |B s ω| < η} := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let A_ball : Set C(unitInterval, ℝ) := {γ | ∀ u : unitInterval, |γ u| < η}
  have hA_meas : MeasurableSet A_ball := (isOpen_pathBall η).measurableSet
  rw [measure_ball_eq_preimage_pathOnIcc hB hR η,
    ← Measure.map_apply_of_aemeasurable (hB.hasLaw_pathOnIcc hR).aemeasurable hA_meas,
    hB.map_pathOnIcc_eq isBrownianReal_gluedWienerProcess hR,
    Measure.map_apply_of_aemeasurable
      (isBrownianReal_gluedWienerProcess.hasLaw_pathOnIcc hR).aemeasurable hA_meas,
    ← measure_ball_eq_preimage_pathOnIcc isBrownianReal_gluedWienerProcess hR η]
  have hRR : (0 : ℝ) < (R : ℝ) := NNReal.coe_pos.mpr hR
  obtain ⟨M, hM_pos, hM_lt⟩ : ∃ M : ℕ, 0 < M ∧
      4 * exp (-((η / 2) ^ 2 / (2 * ((R : ℝ) / (M : ℝ))))) <
        (gaussianReal 0 (R / (M : ℝ≥0))).real
          (Ioo (-(η / (4 * (M : ℝ)))) (η / (4 * (M : ℝ)))) := by
    have hgauss_lb (m : ℕ) (hm : 0 < m) :
        2 * (η / (4 * (m : ℝ))) *
          gaussianPDFReal 0 (R / (m : ℝ≥0)) (η / (4 * (m : ℝ))) ≤
        (gaussianReal 0 (R / (m : ℝ≥0))).real
          (Ioo (-(η / (4 * (m : ℝ)))) (η / (4 * (m : ℝ)))) := by
      set v : ℝ≥0 := R / (m : ℝ≥0)
      have hv : v ≠ 0 := (div_pos hR (Nat.cast_pos.mpr hm)).ne'
      set a : ℝ := η / (4 * (m : ℝ))
      have ha_pos : 0 < a := by positivity
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
          gaussianPDFReal_nonneg _ _ _)]
      have hmono : ∀ t ∈ Ioo (-a) a, gaussianPDFReal 0 v a ≤ gaussianPDFReal 0 v t := by
        intro t ht
        simp only [gaussianPDFReal_def, sub_zero]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        have htsq : t ^ 2 ≤ a ^ 2 := by
          rw [← sq_abs t, ← sq_abs a]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_lt.mpr ht).le.trans (le_abs_self a)) 2
        have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hv)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right htsq (by positivity)
      calc 2 * a * gaussianPDFReal 0 v a
          = (volume.real (Ioo (-a) a)) * gaussianPDFReal 0 v a := by
            rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
        _ = ∫ _ in Ioo (-a) a, gaussianPDFReal 0 v a := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ t in Ioo (-a) a, gaussianPDFReal 0 v t :=
            setIntegral_mono_on (integrableOn_const (by simp))
              (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Ioo hmono
    set α : ℝ := η ^ 2 / (8 * (R : ℝ))
    have hα_pos : 0 < α := by positivity
    have hlim_zero : Tendsto (fun m : ℕ ↦
        4 * exp (-(α * (m : ℝ))) * (m : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x * exp (-x)) atTop (𝓝 0) := by
        simpa [exp_neg, div_eq_mul_inv] using
          tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun m : ℕ ↦ (α * (m : ℝ)) * exp (-(α * (m : ℝ)))) atTop (𝓝 0) :=
        h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα_pos)
      have h3 := h2.const_mul (4 / α)
      rw [mul_zero] at h3
      refine h3.congr fun m ↦ ?_
      field_simp [hα_pos.ne']
    set c₀ : ℝ := (η / (2 * √(2 * π * (R : ℝ)))) * exp (-(η ^ 2 / (32 * (R : ℝ))))
    have hc₀_pos : 0 < c₀ := by positivity
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_zero).2 c₀ hc₀_pos)
    refine ⟨max K 1, by omega, ?_⟩
    set m : ℕ := max K 1
    have hm_pos : 0 < m := by omega
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right K 1)
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by linarith
    have h1 : 4 * exp (-((η / 2) ^ 2 / (2 * ((R : ℝ) / (m : ℝ))))) < c₀ / (m : ℝ) := by
      have hexp_eq : -((η / 2) ^ 2 / (2 * ((R : ℝ) / (m : ℝ)))) = -(α * (m : ℝ)) := by
        dsimp [α]; field_simp [hRR.ne', hm_pos_r.ne']; ring
      rw [hexp_eq, lt_div_iff₀ hm_pos_r]
      exact hK m (le_max_left K 1)
    have h2 : c₀ / (m : ℝ) ≤ 2 * (η / (4 * (m : ℝ))) *
        gaussianPDFReal 0 (R / (m : ℝ≥0)) (η / (4 * (m : ℝ))) := by
      have hcoe : ((R / (m : ℝ≥0) : ℝ≥0) : ℝ) = (R : ℝ) / (m : ℝ) := by simp
      rw [gaussianPDFReal_def]
      dsimp only
      rw [sub_zero, hcoe]
      have hsqrt_le : √(2 * π * ((R : ℝ) / (m : ℝ))) ≤ √(2 * π * (R : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (div_le_self hRR.le hm_real) (by positivity))
      have hinv_le : (√(2 * π * (R : ℝ)))⁻¹ ≤ (√(2 * π * ((R : ℝ) / (m : ℝ))))⁻¹ :=
        (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_pos.mpr (by positivity))).mpr hsqrt_le
      have hexp_le : exp (-(η ^ 2 / (32 * (R : ℝ)))) ≤
          exp (-((η / (4 * (m : ℝ))) ^ 2) / (2 * ((R : ℝ) / (m : ℝ)))) := by
        refine exp_le_exp.mpr ?_
        have heq : -((η / (4 * (m : ℝ))) ^ 2) / (2 * ((R : ℝ) / (m : ℝ))) =
            -((η ^ 2 / (32 * (R : ℝ))) / (m : ℝ)) := by
          field_simp [hRR.ne', hm_pos_r.ne']; ring
        rw [heq, neg_le_neg_iff]
        exact div_le_self (by positivity) hm_real
      have hfac : c₀ / (m : ℝ) =
          2 * (η / (4 * (m : ℝ))) * ((√(2 * π * (R : ℝ)))⁻¹ * exp (-(η ^ 2 / (32 * (R : ℝ))))) := by
        dsimp [c₀]; field_simp [hm_pos_r.ne', (Real.sqrt_pos.mpr (by positivity)).ne']; ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hinv_le hexp_le (exp_pos _).le (by positivity)) (by positivity)
    exact h1.trans_le (h2.trans (hgauss_lb m hm_pos))
  let c : ℝ≥0 := R / (M : ℝ≥0)
  have hc_pos : 0 < c := div_pos hR (Nat.cast_pos.mpr hM_pos)
  let W : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t ω ↦ √(c : ℝ) * gluedWienerProcess (t / c) ω
  have hW_bm : IsBrownianReal W stdWienerInfinitePi := by
    have hsmul := isBrownianReal_gluedWienerProcess.smul (c := c⁻¹) (inv_ne_zero hc_pos.ne')
    refine ⟨hsmul.toIsPreBrownianReal.congr (fun t ↦ Eventually.of_forall fun ω ↦ ?_),
      hsmul.cont.mono fun ω hω ↦ ?_⟩
    · simp only [W, NNReal.coe_inv, Real.sqrt_inv, inv_inv, div_eq_inv_mul]
    · exact hω.congr fun t ↦ by
        simp only [W, NNReal.coe_inv, Real.sqrt_inv, inv_inv, div_eq_inv_mul]
  rw [measure_ball_eq_preimage_pathOnIcc isBrownianReal_gluedWienerProcess hR η,
    ← Measure.map_apply_of_aemeasurable
      (isBrownianReal_gluedWienerProcess.hasLaw_pathOnIcc hR).aemeasurable hA_meas,
    isBrownianReal_gluedWienerProcess.map_pathOnIcc_eq hW_bm hR,
    Measure.map_apply_of_aemeasurable (hW_bm.hasLaw_pathOnIcc hR).aemeasurable hA_meas,
    ← measure_ball_eq_preimage_pathOnIcc hW_bm hR η]
  let E0 : Set C(unitInterval, ℝ) := {γ | γ 0 = 0}
  let E1 : Set C(unitInterval, ℝ) := {γ | |√(c : ℝ) * γ 1| < η / (4 * (M : ℝ))}
  let E2 : Set C(unitInterval, ℝ) := {γ | ∃ u : unitInterval, η / 2 ≤ |√(c : ℝ) * γ u|}
  let S : Set C(unitInterval, ℝ) := E0 ∩ (E1 \ E2)
  have hE0_meas : MeasurableSet E0 :=
    (isClosed_singleton.preimage (continuous_eval_const (0 : unitInterval))).measurableSet
  have hE1_meas : MeasurableSet E1 :=
    measurableSet_lt
      (continuous_abs.comp (continuous_const.mul (continuous_eval_const (1 : unitInterval)))
        ).measurable measurable_const
  have hE2_meas : MeasurableSet E2 := by
    have heq : E2 = ((fun γ : C(unitInterval, ℝ) ↦ (√(c : ℝ)) • γ) ⁻¹'
        {γ : C(unitInterval, ℝ) | ∀ u : unitInterval, |γ u| < η / 2})ᶜ := by
      ext γ
      simp only [E2, mem_compl_iff, mem_preimage, mem_ofPred_eq, smul_apply,
        smul_eq_mul, not_forall, not_lt]
    rw [heq]
    exact ((isOpen_pathBall (η / 2)).preimage
      (continuous_const_smul (√(c : ℝ)))).isClosed_compl.measurableSet
  have hS_meas : MeasurableSet S := hE0_meas.inter (hE1_meas.diff hE2_meas)
  have hS_pos : 0 < (stdWienerMeasure : Measure C(unitInterval, ℝ)) S := by
    have hE1_val : (stdWienerMeasure : Measure C(unitInterval, ℝ)).real E1 =
        (gaussianReal 0 c).real (Ioo (-(η / (4 * (M : ℝ)))) (η / (4 * (M : ℝ)))) := by
      have hlaw1 : HasLaw (fun γ : C(unitInterval, ℝ) ↦ γ 1) (gaussianReal 0 1)
          (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
        convert hasLaw_eval_wienerMeasure (v := 1) (1 : unitInterval) using 2
        exact (one_mul (1 : ℝ≥0)).symm
      have hsc_law : HasLaw (fun γ : C(unitInterval, ℝ) ↦ √(c : ℝ) * γ 1) (gaussianReal 0 c)
          (stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
        refine ⟨(measurable_const.mul (continuous_eval_const (1 : unitInterval)).measurable
          ).aemeasurable, ?_⟩
        change Measure.map ((fun x : ℝ ↦ √(c : ℝ) * x) ∘ fun γ : C(unitInterval, ℝ) ↦ γ 1)
          (stdWienerMeasure : Measure C(unitInterval, ℝ)) = gaussianReal 0 c
        rw [← Measure.map_map (measurable_const_mul _)
            (continuous_eval_const (1 : unitInterval)).measurable,
          hlaw1.map_eq, gaussianReal_map_const_mul]
        congr 1
        · exact mul_zero _
        · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg c)]
      have hpre : E1 = (fun γ : C(unitInterval, ℝ) ↦ √(c : ℝ) * γ 1) ⁻¹'
          Ioo (-(η / (4 * (M : ℝ)))) (η / (4 * (M : ℝ))) := by
        ext γ
        simp only [E1, mem_ofPred_eq, mem_preimage, mem_Ioo, abs_lt]
      have hm_eval : Measurable (fun γ : C(unitInterval, ℝ) ↦ √(c : ℝ) * γ 1) :=
        measurable_const.mul (continuous_eval_const (1 : unitInterval)).measurable
      rw [hpre, ← map_measureReal_apply hm_eval measurableSet_Ioo, hsc_law.map_eq]
    have hE2_le : (stdWienerMeasure : Measure C(unitInterval, ℝ)).real E2 ≤
        4 * exp (-((η / 2) ^ 2 / (2 * (c : ℝ)))) := by
      let E2' : Set C(unitInterval, ℝ) := {γ | ∃ u : unitInterval, η / 2 ≤ |γ u|}
      have hE2'_meas : MeasurableSet E2' := by
        have heq : E2' = {γ : C(unitInterval, ℝ) | ∀ u : unitInterval, |γ u| < η / 2}ᶜ := by
          ext γ
          simp only [E2', mem_compl_iff, mem_ofPred_eq, not_forall, not_lt]
        rw [heq]
        exact (isOpen_pathBall (η / 2)).isClosed_compl.measurableSet
      have hpre2 : E2 = (fun γ : C(unitInterval, ℝ) ↦ (√(c : ℝ)) • γ) ⁻¹' E2' := by
        ext γ; simp [E2, E2', smul_eq_mul]
      rw [hpre2, ← map_measureReal_apply (continuous_const_smul (√(c : ℝ))).measurable hE2'_meas,
        ← (isBrownianReal_gluedWienerProcess.hasLaw_pathOnIcc hc_pos).map_eq,
        measureReal_def, Measure.map_apply_of_aemeasurable
          (isBrownianReal_gluedWienerProcess.hasLaw_pathOnIcc hc_pos).aemeasurable hE2'_meas,
        ← measureReal_def]
      have hset_eq : pathOnIcc c gluedWienerProcess ⁻¹' E2' =
          {ω | ∃ s ∈ Icc 0 c, η / 2 ≤ |gluedWienerProcess s ω|} := by
        ext ω
        simp only [mem_preimage, E2', mem_ofPred_eq]
        constructor
        · rintro ⟨u, hu⟩
          rw [pathOnIcc_apply_of_continuous (continuous_gluedWienerProcess ω)] at hu
          have hu1 : (u : ℝ).toNNReal ≤ 1 := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.property.1]; exact u.property.2
          exact ⟨c * (u : ℝ).toNNReal,
            ⟨bot_le, by simpa using mul_le_mul_of_nonneg_left hu1 c.val_nonneg⟩, hu⟩
        · rintro ⟨s, ⟨_, hsc⟩, hs⟩
          let u : unitInterval := ⟨(s : ℝ) / c, div_nonneg s.val_nonneg c.val_nonneg,
            (div_le_one (NNReal.coe_pos.mpr hc_pos)).mpr (NNReal.coe_le_coe.mpr hsc)⟩
          refine ⟨u, ?_⟩
          rw [pathOnIcc_apply_of_continuous (continuous_gluedWienerProcess ω)]
          have harg : c * (u : ℝ).toNNReal = s := by
            ext
            simp [u, Real.coe_toNNReal _ u.property.1,
              mul_div_cancel₀ _ (NNReal.coe_pos.mpr hc_pos).ne']
          rwa [harg]
      rw [hset_eq]
      exact isBrownianReal_gluedWienerProcess.measureReal_exists_abs_ge_le_exp
        hc_pos (by positivity)
    have hE0_ae : ∀ᵐ γ ∂(stdWienerMeasure : Measure C(unitInterval, ℝ)), γ ∈ E0 :=
      ae_eval_zero_wienerMeasure 1
    have hS_ae : S =ᵐ[(stdWienerMeasure : Measure C(unitInterval, ℝ))] (E1 \ E2) :=
      hE0_ae.mono fun γ hγ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hγ, h⟩⟩
    have hS_real_pos : 0 < (stdWienerMeasure : Measure C(unitInterval, ℝ)).real S := by
      rw [measureReal_congr hS_ae]
      have hdiff : (stdWienerMeasure : Measure C(unitInterval, ℝ)).real E1 -
          (stdWienerMeasure : Measure C(unitInterval, ℝ)).real E2 ≤
          (stdWienerMeasure : Measure C(unitInterval, ℝ)).real (E1 \ E2) := by
        have hsub : E1 ⊆ (E1 \ E2) ∪ E2 := fun x hx ↦ by
          by_cases hx2 : x ∈ E2
          · exact Or.inr hx2
          · exact Or.inl ⟨hx, hx2⟩
        have hm1 : (stdWienerMeasure : Measure C(unitInterval, ℝ)).real E1 ≤
            (stdWienerMeasure : Measure C(unitInterval, ℝ)).real ((E1 \ E2) ∪ E2) :=
          measureReal_mono hsub
        have hm2 := measureReal_union_le
          (μ := (stdWienerMeasure : Measure C(unitInterval, ℝ))) (E1 \ E2) E2
        linarith
      have hc_coe : (c : ℝ) = (R : ℝ) / (M : ℝ) := by simp [c]
      rw [hc_coe] at hE2_le
      linarith [hE1_val, hE2_le, hM_lt]
    exact ENNReal.toReal_pos_iff.mp hS_real_pos |>.1
  let Cyl : Set (ℕ → C(unitInterval, ℝ)) := Set.pi (↑(Finset.range M)) (fun _ ↦ S)
  have hCyl_sub : Cyl ⊆ {ω | ∀ s ∈ Icc 0 R, |W s ω| < η} := by
    intro ω hω s hs
    have hM_c : (M : ℝ≥0) * c = R := by
      dsimp [c]; exact mul_div_cancel₀ R (Nat.cast_ne_zero.mpr hM_pos.ne')
    have hs_div_le : s / c ≤ (M : ℝ≥0) := by
      rw [div_le_iff₀ hc_pos, hM_c]; exact hs.2
    rcases hs_div_le.eq_or_lt with heq | hlt
    · dsimp [W]
      rw [heq, gluedWienerProcess_natCast, Finset.mul_sum]
      calc |∑ k ∈ Finset.range M, √(c : ℝ) * (ω k 1 - ω k 0)|
          ≤ ∑ k ∈ Finset.range M, |√(c : ℝ) * (ω k 1 - ω k 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range M, (η / (4 * (M : ℝ))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkS := hω k (Finset.mem_coe.mpr hk)
            rw [hkS.1, sub_zero]
            exact hkS.2.1.le
        _ = η / 4 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [(Nat.cast_pos.mpr hM_pos).ne']
        _ < η := by linarith
    · set t : ℝ≥0 := s / c
      set K : ℕ := ⌊(t : ℝ)⌋₊
      have hKM : K < M := by
        have ht_lt : (t : ℝ) < (M : ℝ) := by exact_mod_cast hlt
        exact Nat.floor_lt' (by omega) |>.mpr ht_lt
      have ht_mem : s / c ∈ Icc (K : ℝ≥0) ((K : ℝ≥0) + 1) := by
        refine ⟨?_, ?_⟩
        · rw [← NNReal.coe_le_coe]; exact Nat.floor_le t.val_nonneg
        · rw [← NNReal.coe_le_coe]; push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le
      dsimp [W]
      rw [gluedWienerProcess_eq_on_Icc K ht_mem ω, mul_add, Finset.mul_sum]
      have hK_S := hω K (Finset.mem_coe.mpr (Finset.mem_range.mpr hKM))
      have hpart1 : |∑ k ∈ Finset.range K, √(c : ℝ) * (ω k 1 - ω k 0)| ≤ η / 4 := by
        calc |∑ k ∈ Finset.range K, √(c : ℝ) * (ω k 1 - ω k 0)|
            ≤ ∑ k ∈ Finset.range K, |√(c : ℝ) * (ω k 1 - ω k 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range K, (η / (4 * (M : ℝ))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkM : k < M := (Finset.mem_range.mp hk).trans hKM
              have hkS := hω k (Finset.mem_coe.mpr (Finset.mem_range.mpr hkM))
              rw [hkS.1, sub_zero]
              exact hkS.2.1.le
          _ = (K : ℝ) * (η / (4 * (M : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (M : ℝ) * (η / (4 * (M : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hKM.le) (by positivity)
          _ = η / 4 := by field_simp [(Nat.cast_pos.mpr hM_pos).ne']
      have hpart2 : |√(c : ℝ) * (ω K ⟨(t : ℝ) - K, by
            refine ⟨sub_nonneg.mpr (by exact_mod_cast ht_mem.1), ?_⟩
            have h2 : (t : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast ht_mem.2
            linarith⟩ - ω K 0)| < η / 2 := by
        rw [hK_S.1, sub_zero]
        exact not_le.mp fun hle ↦ hK_S.2.2 ⟨_, hle⟩
      calc |∑ k ∈ Finset.range K, √(c : ℝ) * (ω k 1 - ω k 0) +
              √(c : ℝ) * (ω K ⟨(t : ℝ) - K, _⟩ - ω K 0)|
          ≤ |∑ k ∈ Finset.range K, √(c : ℝ) * (ω k 1 - ω k 0)| +
              |√(c : ℝ) * (ω K ⟨(t : ℝ) - K, _⟩ - ω K 0)| := abs_add_le _ _
        _ < η / 4 + η / 2 := add_lt_add_of_le_of_lt hpart1 hpart2
        _ < η := by linarith
  have hCyl_pos : 0 < stdWienerInfinitePi Cyl := by
    rw [stdWienerInfinitePi_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ hS_meas), Finset.prod_const, Finset.card_range]
    exact ENNReal.pow_pos hS_pos M
  exact hCyl_pos.trans_le (measure_mono hCyl_sub)

/-- **Positive probability of a Brownian tube around any `C¹` deterministic path starting at `0`**:
for any `IsBrownianReal B P`, `R > 0`, `η > 0`, and `g : ℝ → ℝ` with `ContDiff ℝ 1 g` and
`g 0 = 0`, the tube `{ω | ∀ s ∈ Icc 0 R, |B s ω - g (s : ℝ)| < η}` has strictly positive measure. -/
theorem IsBrownianReal.measure_tube_drift_pos (hB : IsBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) {η : ℝ} (hη : 0 < η)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) :
    0 < P {ω | ∀ s ∈ Icc 0 R, |B s ω - g (s : ℝ)| < η} := by
  have hf_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hg_int (t : ℝ≥0) : ∫ s in (0 : ℝ)..(t : ℝ), deriv g s = g (t : ℝ) := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (t : ℝ), HasDerivAt g (deriv g x) x := fun x _ ↦
      (hg.differentiable one_ne_zero x).hasDerivAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable _ _),
      hg0, sub_zero]
  let A : Set C(unitInterval, ℝ) := {γ | ∀ u : unitInterval, |γ u| < η}
  have hA_meas : MeasurableSet A := (isOpen_pathBall η).measurableSet
  have hB_pos : P {ω | pathOnIcc R B ω ∈ A} ≠ 0 := by
    rw [show {ω | pathOnIcc R B ω ∈ A} = pathOnIcc R B ⁻¹' A from rfl,
      ← measure_ball_eq_preimage_pathOnIcc hB hR η]
    exact (hB.measure_sup_abs_lt_pos hR hη).ne'
  have hshift_ne : P {ω | pathOnIcc R
      (fun t ω' ↦ B t ω' + ∫ s in (0 : ℝ)..(t : ℝ), (-deriv g s)) ω ∈ A} ≠ 0 :=
    mt (hB.cameronMartin_null_iff hf_cont.neg hR hA_meas).mp hB_pos
  have hset_eq : {ω | pathOnIcc R
      (fun t ω' ↦ B t ω' + ∫ s in (0 : ℝ)..(t : ℝ), (-deriv g s)) ω ∈ A} =ᵐ[P]
      {ω | ∀ s ∈ Icc 0 R, |B s ω - g (s : ℝ)| < η} := by
    filter_upwards [hB.cont] with ω hω
    have hcont_shift :
        Continuous (fun t : ℝ≥0 ↦ B t ω + ∫ s in (0 : ℝ)..(t : ℝ), (-deriv g s)) :=
      hω.add ((intervalIntegral.continuous_primitive
        (fun a b ↦ hf_cont.neg.intervalIntegrable a b) 0).comp NNReal.continuous_coe)
    refine ⟨fun h s hs ↦ ?_, fun h u ↦ ?_⟩
    · let u : unitInterval := ⟨(s : ℝ) / R, div_nonneg s.val_nonneg R.val_nonneg,
        (div_le_one (NNReal.coe_pos.mpr hR)).mpr (NNReal.coe_le_coe.mpr hs.2)⟩
      have hu := h u
      rw [pathOnIcc_apply_of_continuous (B := fun t ω' ↦ B t ω' +
        ∫ r in (0 : ℝ)..(t : ℝ), (-deriv g r)) hcont_shift] at hu
      have harg : R * (u : ℝ).toNNReal = s := by
        ext; simp [u, Real.coe_toNNReal _ u.property.1, mul_div_cancel₀ _
            (NNReal.coe_pos.mpr hR).ne']
      rw [harg, intervalIntegral.integral_neg, hg_int s, ← sub_eq_add_neg] at hu
      exact hu
    · rw [pathOnIcc_apply_of_continuous (B := fun t ω' ↦ B t ω' +
        ∫ r in (0 : ℝ)..(t : ℝ), (-deriv g r)) hcont_shift,
        intervalIntegral.integral_neg, hg_int, ← sub_eq_add_neg]
      have hu1 : (u : ℝ).toNNReal ≤ 1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.property.1]; exact u.property.2
      exact h _ ⟨bot_le, by simpa using mul_le_mul_of_nonneg_left hu1 R.val_nonneg⟩
  rw [measure_congr hset_eq] at hshift_ne
  exact pos_iff_ne_zero.mpr hshift_ne

/-- **Exact linear-drift lower hitting probability for any Brownian motion**: for any
`IsBrownianReal B P` and `μ, h > 0`,
`P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -h} = exp (-2 * μ * h)`. -/
theorem IsBrownianReal.measureReal_exists_linearDrift_le_eq (hB : IsBrownianReal B P)
    {μ h : ℝ} (hμ : 0 < μ) (hh : 0 < h) :
    P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -h} = exp (-2 * μ * h) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hglued_eq (a : ℝ) (ha : 0 < a) :
      stdWienerInfinitePi.real
          {ω | ∃ s : ℝ≥0, gluedWienerProcess s ω + μ * (s : ℝ) ≤ -a} = exp (-2 * μ * a) := by
    let W : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ -gluedWienerProcess t ω
    have hW_pre : IsPreBrownianReal W stdWienerInfinitePi :=
      isPreBrownianReal_gluedWienerProcess.neg
    have hW_filt := hW_pre.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).neg.stronglyMeasurable
    have hW_cont : ∀ ω, Continuous (W · ω) := fun ω ↦ (continuous_gluedWienerProcess ω).neg
    have hW_zero : ∀ ω, W 0 ω = 0 := fun ω ↦ by simp [W, gluedWienerProcess_zero]
    have hset : {ω | ∃ s : ℝ≥0, gluedWienerProcess s ω + μ * (s : ℝ) ≤ -a} =
        {ω | levelPassageTime (driftedBrownian (-μ) 1 W) a ω < ⊤} := by
      ext ω
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨s, hs⟩
        have hle : levelPassageTime (driftedBrownian (-μ) 1 W) a ω ≤ s := by
          rw [levelPassageTime_def]
          exact Function.hittingAfter_le_of_mem (f := (driftedBrownian (-μ) 1 W · ω))
            (bot_le : (0 : ℝ≥0) ≤ s)
            (by simp only [mem_Ici, driftedBrownian_apply, W]; linarith)
        exact lt_of_le_of_lt hle (WithTop.coe_lt_top s)
      · intro hlt
        have hspec := levelPassageTime_spec_of_lt_top
          (continuous_driftedBrownian (-μ) 1 (hW_cont ω))
          (by simp [driftedBrownian_apply, hW_zero, ha.le]) hlt
        refine ⟨(levelPassageTime (driftedBrownian (-μ) 1 W) a ω).untopD 0, ?_⟩
        have heq := hspec.1
        simp only [driftedBrownian_apply, W] at heq
        linarith
    rw [hset, hW_filt.probReal_levelPassageTime_driftedBrownian_lt_top_of_neg hW_cont hW_zero
      (neg_lt_zero.mpr hμ) ha]
    congr 1; ring
  have hrat_open (a : ℝ) :
      P.real {ω | ∃ q : ℚ≥0, B (q : ℝ≥0) ω + μ * (q : ℝ) < -a} =
        stdWienerInfinitePi.real
          {ω | ∃ q : ℚ≥0, gluedWienerProcess (q : ℝ≥0) ω + μ * (q : ℝ) < -a} := by
    let E : Set (ℚ≥0 → ℝ) := ⋃ q : ℚ≥0, {f : ℚ≥0 → ℝ | f q + μ * (q : ℝ) < -a}
    have hE_meas : MeasurableSet E := MeasurableSet.iUnion fun q ↦
      measurableSet_lt ((measurable_pi_apply q).add measurable_const) measurable_const
    have hpreB : {ω | ∃ q : ℚ≥0, B (q : ℝ≥0) ω + μ * (q : ℝ) < -a} =
        (fun ω (q : ℚ≥0) ↦ B (q : ℝ≥0) ω) ⁻¹' E := by ext ω; simp [E]
    have hpreG : {ω | ∃ q : ℚ≥0, gluedWienerProcess (q : ℝ≥0) ω + μ * (q : ℝ) < -a} =
        (fun ω (q : ℚ≥0) ↦ gluedWienerProcess (q : ℝ≥0) ω) ⁻¹' E := by ext ω; simp [E]
    rw [hpreB, hpreG, measureReal_def, measureReal_def,
      measure_ratPath_eq_gluedWiener hB.toIsPreBrownianReal hE_meas]
  have hcont_exp_fn : Continuous (fun x : ℝ ↦ exp (-2 * μ * x)) := by fun_prop
  have hrat_le (a : ℝ) (ha : 0 < a) :
      P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -a} ≤ exp (-2 * μ * a) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp (hcont_exp_fn.continuousAt (x := a)) δ hδ
    set ε : ℝ := min (ρ / 2) (a / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hρ_pos) (half_pos ha)
    have haε_pos : 0 < a - ε := by
      have : ε ≤ a / 2 := min_le_right _ _
      linarith
    have hsub : {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -a} ≤ᵐ[P]
        {ω | ∃ q : ℚ≥0, B (q : ℝ≥0) ω + μ * (q : ℝ) < -(a - ε)} := by
      filter_upwards [hB.cont] with ω hω
      rintro ⟨s, hs⟩
      have hcont_f : ContinuousAt (fun u : ℝ≥0 ↦ B u ω + μ * (u : ℝ)) s :=
        (hω.add (continuous_const.mul NNReal.continuous_coe)).continuousAt
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont_f ε hε_pos
      obtain ⟨q_r, hsq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right (s : ℝ) hr_pos)
      have hq_nn : (0 : ℚ) ≤ q_r := by exact_mod_cast (s.val_nonneg.trans hsq.le)
      let q : ℚ≥0 := ⟨q_r, hq_nn⟩
      have hdist : dist (q : ℝ≥0) s < r := by
        have hqc : ((q : ℝ≥0) : ℝ) = (q_r : ℝ) := rfl
        rw [NNReal.dist_eq, hqc, abs_of_pos (sub_pos.mpr hsq)]
        linarith
      have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hr hdist)
      refine ⟨q, ?_⟩
      change B (q : ℝ≥0) ω + μ * ((q : ℝ≥0) : ℝ) < -(a - ε)
      linarith
    have hsub_G : {ω | ∃ q : ℚ≥0, gluedWienerProcess (q : ℝ≥0) ω + μ * (q : ℝ) < -(a - ε)} ⊆
        {ω | ∃ s : ℝ≥0, gluedWienerProcess s ω + μ * (s : ℝ) ≤ -(a - ε)} :=
      fun _ ⟨q, hq⟩ ↦ ⟨(q : ℝ≥0), hq.le⟩
    have hdist_a : dist (a - ε) a < ρ := by
      rw [Real.dist_eq, show a - ε - a = -ε by ring, abs_neg, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
    have hclose_exp : |exp (-2 * μ * (a - ε)) - exp (-2 * μ * a)| < δ := by
      simpa [Real.dist_eq] using hρ hdist_a
    have hmono_P : P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -a} ≤
        P.real {ω | ∃ q : ℚ≥0, B (q : ℝ≥0) ω + μ * (q : ℝ) < -(a - ε)} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    calc P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -a}
        ≤ P.real {ω | ∃ q : ℚ≥0, B (q : ℝ≥0) ω + μ * (q : ℝ) < -(a - ε)} := hmono_P
      _ = stdWienerInfinitePi.real
            {ω | ∃ q : ℚ≥0, gluedWienerProcess (q : ℝ≥0) ω + μ * (q : ℝ) < -(a - ε)} :=
          hrat_open (a - ε)
      _ ≤ stdWienerInfinitePi.real
            {ω | ∃ s : ℝ≥0, gluedWienerProcess s ω + μ * (s : ℝ) ≤ -(a - ε)} :=
          measureReal_mono hsub_G
      _ = exp (-2 * μ * (a - ε)) := hglued_eq (a - ε) haε_pos
      _ ≤ exp (-2 * μ * a) + δ := by linarith [(abs_lt.mp hclose_exp).2]
  have hrat_ge (a : ℝ) (ha : 0 < a) :
      exp (-2 * μ * a) ≤ P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -a} := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp (hcont_exp_fn.continuousAt (x := a)) δ hδ
    set ε : ℝ := ρ / 2
    have hε_pos : 0 < ε := half_pos hρ_pos
    have hsub_B : {ω | ∃ q : ℚ≥0, B (q : ℝ≥0) ω + μ * (q : ℝ) < -a} ⊆
        {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -a} :=
      fun _ ⟨q, hq⟩ ↦ ⟨(q : ℝ≥0), hq.le⟩
    have hsub_G : {ω | ∃ s : ℝ≥0, gluedWienerProcess s ω + μ * (s : ℝ) ≤ -(a + ε)} ⊆
        {ω | ∃ q : ℚ≥0, gluedWienerProcess (q : ℝ≥0) ω + μ * (q : ℝ) < -a} := by
      rintro ω ⟨s, hs⟩
      have hcont_f : ContinuousAt (fun u : ℝ≥0 ↦ gluedWienerProcess u ω + μ * (u : ℝ)) s :=
        ((continuous_gluedWienerProcess ω).add
          (continuous_const.mul NNReal.continuous_coe)).continuousAt
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont_f ε hε_pos
      obtain ⟨q_r, hsq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right (s : ℝ) hr_pos)
      have hq_nn : (0 : ℚ) ≤ q_r := by exact_mod_cast (s.val_nonneg.trans hsq.le)
      let q : ℚ≥0 := ⟨q_r, hq_nn⟩
      have hdist : dist (q : ℝ≥0) s < r := by
        have hqc : ((q : ℝ≥0) : ℝ) = (q_r : ℝ) := rfl
        rw [NNReal.dist_eq, hqc, abs_of_pos (sub_pos.mpr hsq)]
        linarith
      have hclose := abs_lt.mp (by simpa [Real.dist_eq] using hr hdist)
      refine ⟨q, ?_⟩
      change gluedWienerProcess (q : ℝ≥0) ω + μ * ((q : ℝ≥0) : ℝ) < -a
      linarith
    have hdist_a : dist (a + ε) a < ρ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
      exact half_lt_self hρ_pos
    have hclose_exp : |exp (-2 * μ * (a + ε)) - exp (-2 * μ * a)| < δ := by
      simpa [Real.dist_eq] using hρ hdist_a
    have hmG : stdWienerInfinitePi.real
        {ω | ∃ s : ℝ≥0, gluedWienerProcess s ω + μ * (s : ℝ) ≤ -(a + ε)} ≤
        stdWienerInfinitePi.real
        {ω | ∃ q : ℚ≥0, gluedWienerProcess (q : ℝ≥0) ω + μ * (q : ℝ) < -a} :=
      measureReal_mono hsub_G
    have hmB : P.real {ω | ∃ q : ℚ≥0, B (q : ℝ≥0) ω + μ * (q : ℝ) < -a} ≤
        P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -a} :=
      measureReal_mono hsub_B
    calc exp (-2 * μ * a)
        ≤ exp (-2 * μ * (a + ε)) + δ := by linarith [(abs_lt.mp hclose_exp).1]
      _ = stdWienerInfinitePi.real
            {ω | ∃ s : ℝ≥0, gluedWienerProcess s ω + μ * (s : ℝ) ≤ -(a + ε)} + δ := by
          rw [hglued_eq (a + ε) (by linarith)]
      _ ≤ stdWienerInfinitePi.real
            {ω | ∃ q : ℚ≥0, gluedWienerProcess (q : ℝ≥0) ω + μ * (q : ℝ) < -a} + δ :=
          add_le_add_left hmG δ
      _ = P.real {ω | ∃ q : ℚ≥0, B (q : ℝ≥0) ω + μ * (q : ℝ) < -a} + δ := by
          rw [hrat_open a]
      _ ≤ P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -a} + δ :=
          add_le_add_left hmB δ
  exact le_antisymm (hrat_le h hh) (hrat_ge h hh)

/-- **Exponential upper bound for linear-drift lower hitting probability**: for any
`IsBrownianReal B P` and `μ, h > 0`,
`P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -h} ≤ exp (-2 * μ * h)`. -/
theorem IsBrownianReal.measureReal_exists_linearDrift_le_le_exp (hB : IsBrownianReal B P)
    {μ h : ℝ} (hμ : 0 < μ) (hh : 0 < h) :
    P.real {ω | ∃ s : ℝ≥0, B s ω + μ * (s : ℝ) ≤ -h} ≤ exp (-2 * μ * h) :=
  (hB.measureReal_exists_linearDrift_le_eq hμ hh).le

end GrowthTubesLinear

end ProbabilityTheory
