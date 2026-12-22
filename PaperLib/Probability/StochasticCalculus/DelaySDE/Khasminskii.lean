module

public import PaperLib.Probability.StochasticCalculus.DelaySDE.Basic
public import PaperLib.Probability.StochasticCalculus.DelaySDE.KhasminskiiBound
public import PaperLib.Probability.StochasticCalculus.DelaySDE.LocalLipschitz

import PaperLib.Probability.StochasticCalculus.DelaySDE.PathwiseUniqueness
import PaperLib.Probability.StochasticCalculus.DelaySDE.PicardExistence
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.Progressive

/-!
# Global Existence and Finite-Horizon `L²` Bounds for Khasminskii Delay SDEs

This module establishes global strong existence and finite-horizon `L²(P)` moment bounds for
multidimensional stochastic differential delay equations (SDDEs) in `EuclideanSpace ℝ d` whose
coefficients `(b, σ)` satisfy `IsLocallyLipschitzDelaySDECoeff` and `HasKhasminskiiDelayGrowth`,
via radial truncation, Picard solutions,
`stopped_isMultiBrownianDelaySDESolution_integral_sq_le_of_khasminskii`,
Borel–Cantelli non-explosion, and Fatou's lemma.

## Main declarations

* `ProbabilityTheory.isMultiBrownianDelaySDESolution_memLp_and_integral_sq_le_of_khasminskii`
* `ProbabilityTheory.exists_isMultiBrownianDelaySDESolution_of_khasminskii`

## References

* Guangqiang Lan, Qi Liu, *Mean square exponential stability of numerical methods for stochastic
  differential delay equations*, arXiv:2306.12116 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section KhasminskiiPublic

variable {d κ Ω : Type*} [Fintype d] [Fintype κ]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : κ → ℝ≥0 → Ω → ℝ}

/-- **Finite-horizon `L²(P)` moment bound for Khasminskii delay SDE solutions**: every strong
solution `X` under `IsLocallyLipschitzDelaySDECoeff b σ`, `HasKhasminskiiDelayGrowth K b σ`, and
`MemLp ξ 2 P` satisfies `MemLp (X T) 2 P` and the explicit Grönwall bound at every `T : ℝ≥0`. -/
theorem isMultiBrownianDelaySDESolution_memLp_and_integral_sq_le_of_khasminskii
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d)}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hloc : IsLocallyLipschitzDelaySDECoeff b σ)
    {K : ℝ} (hkh : HasKhasminskiiDelayGrowth K b σ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hX : IsMultiBrownianDelaySDESolution hB τf ξ b σ X) :
    ∀ T : ℝ≥0, MemLp (X T) 2 P ∧
      ∫ ω, ‖X T ω‖ ^ 2 ∂P ≤
        (∫ ω, ‖ξ ω‖ ^ 2 ∂P + K * (T : ℝ) * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P)) *
          Real.exp (2 * K * (T : ℝ)) := by
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hle : ℱ ≤ 𝒢 := ClosureOperator.le_closure (Filtration.ambientNullAugmentation P) ℱ
  have hξ_meas' : StronglyMeasurable[𝒢 0] ξ := hξ_meas.mono (hle 0)
  obtain ⟨X', hX'_ad, hX'_cont, hX'_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hX.adapted hX.ae_continuous
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hξ_lp.aestronglyMeasurable).mp hξ_lp
  have hkh1 : 0 ≤ K := (hasKhasminskiiDelayGrowth_iff.mp hkh).1
  intro T
  let C_T : ℝ := (∫ ω, ‖ξ ω‖ ^ 2 ∂P + K * (T : ℝ) * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P)) *
    Real.exp (2 * K * (T : ℝ))
  have hC_nn : 0 ≤ C_T := by
    have hξ_nn : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    exact mul_nonneg (add_nonneg hξ_nn (mul_nonneg (mul_nonneg hkh1 T.coe_nonneg)
      (by linarith))) (Real.exp_pos _).le
  let U_R (R : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ d :=
    MeasureTheory.stoppedProcess X' (gatedBallExitTime ξ X' ((R : ℝ) + 1))
  have hUR_bd (R : ℕ) : ∫ ω, ‖U_R R T ω‖ ^ 2 ∂P ≤ C_T :=
    stopped_isMultiBrownianDelaySDESolution_integral_sq_le_of_khasminskii hcB hτf_meas
      hτf_nonneg hξ_meas hξ_lp hloc hkh (R := (R : ℝ) + 1) (by positivity) (fun _ _ _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) hX hX'_ad hX'_cont hX'_ind (gatedBallExitTime ξ X' ((R : ℝ) + 1))
      (isStoppingTime_gatedBallExitTime hξ_meas' hX'_ad hX'_cont ((R : ℝ) + 1))
      (fun ω hpos ↦ gatedBallExitTime_pos_props hpos)
      (fun ω s hs_pos hs_le ↦ norm_le_of_le_gatedBallExitTime hX'_cont hs_pos hs_le) T
  have hUR_int (R : ℕ) : Integrable (fun ω ↦ ‖U_R R T ω‖ ^ 2) P := by
    let τR := gatedBallExitTime ξ X' ((R : ℝ) + 1)
    have hU_ad : Adapted 𝒢 (U_R R) :=
      ((stronglyAdapted_iff_adapted.mpr hX'_ad).isStronglyProgressive_of_isRightContinuous
        (fun ω t ↦ (hX'_cont ω).continuousAt.continuousWithinAt)).stronglyAdapted_stoppedProcess
          (isStoppingTime_gatedBallExitTime hξ_meas' hX'_ad hX'_cont ((R : ℝ) + 1)) |>.adapted
    have hsm : StronglyMeasurable (fun ω ↦ ‖U_R R T ω‖ ^ 2) :=
      ((hU_ad T).mono (𝒢.le T) le_rfl).stronglyMeasurable.norm.pow 2
    refine (hξ_sq_int.add (integrable_const (((R : ℝ) + 1) ^ 2))).mono hsm.aestronglyMeasurable ?_
    filter_upwards [hX'_ind, hX.zero_ae_eq] with ω hX'ω hX0
    have hbd := norm_stoppedProcess_gatedBallExitTime_le hX'_cont ((hX'ω 0).trans hX0) T
      (r := (R : ℝ) + 1)
    have hmax_sq : (max ‖ξ ω‖ ((R : ℝ) + 1)) ^ 2 ≤ ‖ξ ω‖ ^ 2 + ((R : ℝ) + 1) ^ 2 := by
      rcases le_total ‖ξ ω‖ ((R : ℝ) + 1) with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖ξ ω‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ((R : ℝ) + 1)]
    rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans hmax_sq
  have hfatou : ∫⁻ ω, ENNReal.ofReal (‖X' T ω‖ ^ 2) ∂P ≤ ENNReal.ofReal C_T := by
    have hae_lim : ∀ᵐ ω ∂P, Filter.liminf
        (fun R : ℕ ↦ ENNReal.ofReal (‖U_R R T ω‖ ^ 2)) atTop =
        ENNReal.ofReal (‖X' T ω‖ ^ 2) := by
      filter_upwards [hX'_ind, hX.zero_ae_eq] with ω hX'ω hX0
      refine Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_lt_gatedBallExitTime hX'_cont ((hX'ω 0).trans hX0) T] with R hR
      dsimp only [U_R]
      rw [stoppedProcess_eq_of_le hR.le]
    have hmeas (R : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (‖U_R R T ω‖ ^ 2)) P :=
      (hUR_int R).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal (‖X' T ω‖ ^ 2) ∂P
        = ∫⁻ ω, Filter.liminf (fun R : ℕ ↦ ENNReal.ofReal (‖U_R R T ω‖ ^ 2)) atTop ∂P :=
          lintegral_congr_ae (hae_lim.mono fun _ h ↦ h.symm)
      _ ≤ Filter.liminf (fun R : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (‖U_R R T ω‖ ^ 2) ∂P) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ ENNReal.ofReal C_T := by
          refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun R ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hUR_int R) (.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hUR_bd R)
  have hX'T_sm : StronglyMeasurable (X' T) :=
    ((hX'_ad T).mono (𝒢.le T) le_rfl).stronglyMeasurable
  have hX'T_sq_int : Integrable (fun ω ↦ ‖X' T ω‖ ^ 2) P := by
    refine ⟨(hX'T_sm.norm.pow 2).aestronglyMeasurable, ?_⟩
    have heq : (fun ω ↦ ‖‖X' T ω‖ ^ 2‖ₑ) = fun ω ↦ ENNReal.ofReal (‖X' T ω‖ ^ 2) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    change ∫⁻ ω, ‖‖X' T ω‖ ^ 2‖ₑ ∂P < ⊤
    rw [heq]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hX'T_lp : MemLp (X' T) 2 P :=
    (memLp_two_iff_integrable_sq_norm hX'T_sm.aestronglyMeasurable).mpr hX'T_sq_int
  have hXT_lp : MemLp (X T) 2 P := hX'T_lp.ae_eq (hX'_ind.mono fun ω hω ↦ hω T)
  refine ⟨hXT_lp, ?_⟩
  have heq_int : ∫ ω, ‖X T ω‖ ^ 2 ∂P = ∫ ω, ‖X' T ω‖ ^ 2 ∂P :=
    integral_congr_ae (hX'_ind.mono fun ω hω ↦ by dsimp only; rw [hω T])
  rw [heq_int, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (hX'T_sm.norm.pow 2).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou).trans_eq (ENNReal.toReal_ofReal hC_nn)

/-- **Global strong existence for Khasminskii delay SDEs**: under
`IsLocallyLipschitzDelaySDECoeff b σ`, `HasKhasminskiiDelayGrowth K b σ`, measurable nonnegative
delay `τf`, and `ℱ 0`-strongly measurable `L²(P)` initial history `ξ`, there exists a strongly
`ℱ`-predictable global strong solution `X` of the multi-Brownian delay SDE. -/
theorem exists_isMultiBrownianDelaySDESolution_of_khasminskii
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf_meas : Measurable τf) (hτf_nonneg : ∀ s, 0 ≤ τf s)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_lp : MemLp ξ 2 P)
    {b : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d}
    {σ : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d}
    (hloc : IsLocallyLipschitzDelaySDECoeff b σ)
    {K : ℝ} (hkh : HasKhasminskiiDelayGrowth K b σ) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ d,
      IsStronglyPredictable ℱ X ∧
        IsMultiBrownianDelaySDESolution hB τf ξ b σ X := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  have hle : ℱ ≤ 𝒢 := ClosureOperator.le_closure (Filtration.ambientNullAugmentation P) ℱ
  let hB' : IsFilteredIndepPreBrownian 𝒢 B P := hB.ambientNullAugmentation
  have hξ_meas' : StronglyMeasurable[𝒢 0] ξ := hξ_meas.mono (hle 0)
  let r (n : ℕ) : ℝ := (n : ℝ) + 1
  have hr_pos (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  let b_n (n : ℕ) : EuclideanSpace ℝ d → EuclideanSpace ℝ d → EuclideanSpace ℝ d :=
    fun x y ↦ b (radialBallProj (r n) x) (radialBallProj (r n) y)
  let σ_n (n : ℕ) : EuclideanSpace ℝ d → EuclideanSpace ℝ d → κ → EuclideanSpace ℝ d :=
    fun x y k ↦ σ (radialBallProj (r n) x) (radialBallProj (r n) y) k
  have htrunc (n : ℕ) := isMultiLipschitzBoundDelaySDECoeff_radialBallProj hloc (hr_pos n)
  choose L_n M_n hcoeff_n using htrunc
  have hsol_n (n : ℕ) := exists_isMultiBrownianDelaySDESolution_of_lipschitzBound hB hcB
    hτf_meas hτf_nonneg ξ hξ_meas (hcoeff_n n)
  choose X_n hXn_pred hXn_sol using hsol_n
  have hXn_aug (n : ℕ) := (hXn_sol n).ambientNullAugmentation hcB hτf_meas hτf_nonneg hξ_meas
    ((hcoeff_n n).isMultiLipschitzDelaySDECoeff.continuous_drift)
    ((hcoeff_n n).isMultiLipschitzDelaySDECoeff.continuous_diffusion)
  choose X'_n hX'n_ad hX'n_cont hX'n_ind hX'n_sol using hXn_aug
  let τ_n (n : ℕ) : Ω → WithTop ℝ≥0 := gatedBallExitTime ξ (X'_n n) (r n)
  have hτn_st (n : ℕ) : IsStoppingTime 𝒢 (τ_n n) :=
    isStoppingTime_gatedBallExitTime hξ_meas' (hX'n_ad n) (hX'n_cont n) (r n)
  have hcompat (n m : ℕ) (hnm : n ≤ m) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ_n n ω → X_n m t ω = X_n n t ω := by
    have hr_le : r n ≤ r m := by
      dsimp only [r]
      exact add_le_add (Nat.cast_le.mpr hnm) le_rfl
    have heq_b : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) (r n),
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) (r n),
        b_n n x y = b_n m x y := fun x hx y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      dsimp only [b_n]
      rw [radialBallProj_eq_self hx, radialBallProj_eq_self hy,
        radialBallProj_eq_self (hx.trans hr_le), radialBallProj_eq_self (hy.trans hr_le)]
    have heq_σ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) (r n),
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ d) (r n),
        σ_n n x y = σ_n m x y := fun x hx y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      ext k j; dsimp only [σ_n]
      rw [radialBallProj_eq_self hx, radialBallProj_eq_self hy,
        radialBallProj_eq_self (hx.trans hr_le), radialBallProj_eq_self (hy.trans hr_le)]
    have hstop := isMultiBrownianDelaySDESolution_stopped_indist_of_eqOn hcB hτf_meas hτf_nonneg
      hξ_meas' (hcoeff_n m).isMultiLipschitzDelaySDECoeff (hX'n_sol n) (hX'n_sol m) heq_b heq_σ
      (hτn_st n)
      (.of_forall fun ω hpos s ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((ξ ω).norm_coe_le_norm s).trans (gatedBallExitTime_pos_props hpos).1.le)
      (.of_forall fun ω t hpos htle ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
        · rw [(gatedBallExitTime_pos_props hpos).2]
          exact ((ξ ω).norm_coe_le_norm _).trans (gatedBallExitTime_pos_props hpos).1.le
        · exact norm_le_of_le_gatedBallExitTime (hX'n_cont n) (WithTop.coe_lt_coe.mpr ht0) htle)
    filter_upwards [hstop, hX'n_ind n, hX'n_ind m] with ω hst h1 h2 t ht
    have et := hst t
    rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht, h1 t, h2 t] at et
    exact et.symm
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hξ_lp.aestronglyMeasurable).mp hξ_lp
  have hτ_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ_n n ω) atTop (𝓝 ⊤) := by
    have hT_ev (T : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ((T : ℝ≥0) : WithTop ℝ≥0) < τ_n n ω := by
      let C_T : ℝ := (∫ ω, ‖ξ ω‖ ^ 2 ∂P + K * ((T : ℝ≥0) : ℝ) * (1 + ∫ ω, ‖ξ ω‖ ^ 2 ∂P)) *
        Real.exp (2 * K * ((T : ℝ≥0) : ℝ))
      have hξ_nn : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hC_nn : 0 ≤ C_T := mul_nonneg (add_nonneg hξ_nn (mul_nonneg
        (mul_nonneg (hasKhasminskiiDelayGrowth_iff.mp hkh).1 (NNReal.coe_nonneg (T : ℝ≥0)))
        (by linarith))) (Real.exp_pos _).le
      let s (n : ℕ) : Set Ω := {ω | τ_n n ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0)}
      have hbd_n (n : ℕ) : P (s n) ≤
          ENNReal.ofReal ((∫ ω, ‖ξ ω‖ ^ 2 ∂P + C_T) / r n ^ 2) := by
        let U_n : ℝ≥0 → Ω → EuclideanSpace ℝ d := MeasureTheory.stoppedProcess (X'_n n) (τ_n n)
        have hUn_sq_bd : ∫ ω, ‖U_n (T : ℝ≥0) ω‖ ^ 2 ∂P ≤ C_T :=
          stopped_isMultiBrownianDelaySDESolution_integral_sq_le_of_khasminskii hcB hτf_meas
            hτf_nonneg hξ_meas hξ_lp hloc hkh (bW := b_n n) (σW := σ_n n) (hr_pos n)
            (fun x y hx hy ↦ by dsimp only [b_n]; rw [radialBallProj_eq_self hx,
              radialBallProj_eq_self hy])
            (fun x y hx hy ↦ by ext k j; dsimp only [σ_n]; rw [radialBallProj_eq_self hx,
              radialBallProj_eq_self hy])
            (hXn_sol n) (hX'n_ad n) (hX'n_cont n) (hX'n_ind n) (τ_n n) (hτn_st n)
            (fun ω hpos ↦ gatedBallExitTime_pos_props hpos)
            (fun ω s hs_pos hs_le ↦ norm_le_of_le_gatedBallExitTime (hX'n_cont n) hs_pos hs_le)
            (T : ℝ≥0)
        have hUn_int : Integrable (fun ω ↦ ‖U_n (T : ℝ≥0) ω‖ ^ 2) P := by
          have hU_ad : Adapted 𝒢 U_n :=
            ((stronglyAdapted_iff_adapted.mpr
              (hX'n_ad n)).isStronglyProgressive_of_isRightContinuous
              (fun ω t ↦
                (hX'n_cont n ω).continuousAt.continuousWithinAt)).stronglyAdapted_stoppedProcess
                (hτn_st n) |>.adapted
          have hsm : StronglyMeasurable (fun ω ↦ ‖U_n (T : ℝ≥0) ω‖ ^ 2) :=
            ((hU_ad (T : ℝ≥0)).mono (𝒢.le _) le_rfl).stronglyMeasurable.norm.pow 2
          refine (hξ_sq_int.add (integrable_const (r n ^ 2))).mono hsm.aestronglyMeasurable ?_
          filter_upwards [hX'n_ind n, (hXn_sol n).zero_ae_eq] with ω hX'ω hX0
          have hbd := norm_stoppedProcess_gatedBallExitTime_le (hX'n_cont n) ((hX'ω 0).trans hX0)
            (T : ℝ≥0) (r := r n)
          have hmax_sq : (max ‖ξ ω‖ (r n)) ^ 2 ≤ ‖ξ ω‖ ^ 2 + r n ^ 2 := by
            rcases le_total ‖ξ ω‖ (r n) with h | h
            · rw [max_eq_right h]; linarith [sq_nonneg ‖ξ ω‖]
            · rw [max_eq_left h]; linarith [sq_nonneg (r n)]
          rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _),
            Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans hmax_sq
        let A₀ : Set Ω := {ω | X'_n n 0 ω ≠ ξ ω (clampDelayTime τ 0)}
        let A₁ : Set Ω := {ω | r n ^ 2 ≤ ‖ξ ω‖ ^ 2}
        let A₂ : Set Ω := {ω | r n ^ 2 ≤ ‖U_n (T : ℝ≥0) ω‖ ^ 2}
        have hA₀_null : P A₀ = 0 := by
          refine ae_iff.mp ?_
          filter_upwards [hX'n_ind n, (hXn_sol n).zero_ae_eq] with ω h1 h2
          exact (h1 0).trans h2
        have hsub : s n ⊆ A₀ ∪ (A₁ ∪ A₂) := by
          intro ω hω
          by_cases h0 : X'_n n 0 ω = ξ ω (clampDelayTime τ 0)
          · by_cases hτ0 : (0 : WithTop ℝ≥0) < τ_n n ω
            · right; right
              exact pow_le_pow_left₀ (hr_pos n).le
                (norm_stoppedProcess_gatedBallExitTime_ge (hX'n_cont n) hτ0 hω) 2
            · right; left
              have hτ_eq0 : τ_n n ω = 0 := le_antisymm (not_lt.mp hτ0) zero_le
              have hge : r n ≤ ‖ξ ω‖ :=
                le_norm_of_gatedBallExitTime_eq_zero (hX'n_cont n ω) h0 hτ_eq0
              exact pow_le_pow_left₀ (hr_pos n).le hge 2
          · left; exact h0
        have hr2_pos : 0 < r n ^ 2 := sq_pos_of_pos (hr_pos n)
        have hmk1 : P A₁ ≤ ENNReal.ofReal ((∫ ω, ‖ξ ω‖ ^ 2 ∂P) / r n ^ 2) := by
          have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            hξ_sq_int (r n ^ 2)
          have hreal : P.real A₁ ≤ (∫ ω, ‖ξ ω‖ ^ 2 ∂P) / r n ^ 2 := (le_div_iff₀ hr2_pos).mpr (by
            rw [mul_comm]; exact hm)
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal hreal
        have hmk2 : P A₂ ≤ ENNReal.ofReal (C_T / r n ^ 2) := by
          have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            hUn_int (r n ^ 2)
          have hreal : P.real A₂ ≤ C_T / r n ^ 2 := (le_div_iff₀ hr2_pos).mpr (by
            rw [mul_comm]; exact hm.trans hUn_sq_bd)
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal hreal
        calc P (s n) ≤ P (A₀ ∪ (A₁ ∪ A₂)) := measure_mono hsub
          _ ≤ P A₀ + (P A₁ + P A₂) := (measure_union_le _ _).trans
              (add_le_add le_rfl (measure_union_le A₁ A₂))
          _ ≤ ENNReal.ofReal ((∫ ω, ‖ξ ω‖ ^ 2 ∂P) / r n ^ 2) + ENNReal.ofReal (C_T / r n ^ 2) := by
              rw [hA₀_null, zero_add]; exact add_le_add hmk1 hmk2
          _ = ENNReal.ofReal ((∫ ω, ‖ξ ω‖ ^ 2 ∂P + C_T) / r n ^ 2) := by
              rw [← ENNReal.ofReal_add (div_nonneg hξ_nn hr2_pos.le)
                (div_nonneg hC_nn hr2_pos.le), add_div]
      have hsum : Summable (fun n : ℕ ↦ (∫ ω, ‖ξ ω‖ ^ 2 ∂P + C_T) / r n ^ 2) := by
        have h1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
          Real.summable_one_div_nat_pow.mpr one_lt_two
        have hshift : Summable (fun n : ℕ ↦ (r n ^ 2)⁻¹) := by
          have := (summable_nat_add_iff 1).mpr h1
          simpa only [one_div, r, Nat.cast_add, Nat.cast_one] using this
        simpa only [div_eq_mul_inv] using hshift.mul_left (∫ ω, ‖ξ ω‖ ^ 2 ∂P + C_T)
      have htsum_ne : (∑' n : ℕ, P (s n)) ≠ ⊤ := by
        refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top ?_
        exact tsum_le_tsum hbd_n
      refine (ae_eventually_notMem htsum_ne).mono fun ω hω ↦ hω.mono fun n hn ↦ ?_
      exact lt_of_not_ge hn
    filter_upwards [ae_all_iff.mpr hT_ev] with ω hω
    rw [WithTop.tendsto_nhds_top_iff]
    intro t
    obtain ⟨T, hT⟩ := exists_nat_ge t
    exact (hω T).mono fun n hn ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr hT) hn
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ d := fun t ω ↦ limUnder atTop (fun n ↦ X_n n t ω)
  have hX_pred : IsStronglyPredictable ℱ X := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun n ↦ hXn_pred n
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hgood : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ_n n ω) atTop (𝓝 ⊤) ∧
      (∀ n, Continuous (fun t ↦ X_n n t ω)) ∧
      (∀ n m, n ≤ m → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ_n n ω → X_n m t ω = X_n n t ω) ∧
      (∀ n, X_n n 0 ω = ξ ω (clampDelayTime τ 0)) ∧
      (∀ n t, X'_n n t ω = X_n n t ω) := by
    have hc : ∀ᵐ ω ∂P, ∀ n m, n ≤ m →
        ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ_n n ω → X_n m t ω = X_n n t ω :=
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun hnm ↦ hcompat n m hnm
    filter_upwards [hτ_tend, ae_all_iff.mpr fun n ↦ (hXn_sol n).ae_continuous, hc,
      ae_all_iff.mpr fun n ↦ (hXn_sol n).zero_ae_eq, ae_all_iff.mpr hX'n_ind]
      with ω hτω hcw hmw h0w h'w
    exact ⟨hτω, hcw, hmw, h0w, h'w⟩
  have hagree : ∀ᵐ ω ∂P, ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ_n n ω → X t ω = X_n n t ω := by
    filter_upwards [hgood] with ω hω n t ht
    exact (tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨n, fun m hm ↦ (hω.2.2.1 n m hm t ht).symm⟩)).limUnder_eq
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hgood, hagree] with ω hω ha
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n, hn⟩ := (hω.1.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
    have hneigh : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s : WithTop ℝ≥0) < τ_n n ω :=
      (WithTop.continuous_coe.tendsto t).eventually_lt_const hn
    refine (hω.2.1 n).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hneigh] with s hs
    exact ha n s hs.le
  have hX_zero : ∀ᵐ ω ∂P, X 0 ω = ξ ω (clampDelayTime τ 0) := by
    filter_upwards [hgood, hagree] with ω hω ha
    obtain ⟨n, hn⟩ := (hω.1.eventually (eventually_gt_nhds (WithTop.coe_lt_top (0 : ℝ≥0)))).exists
    exact (ha n 0 hn.le).trans (hω.2.2.2.1 n)
  have hX_lbi (k : κ) (j : d) : LocallyBrownianIntegrable ℱ P (fun s ω ↦
      (σ (predictableLeftSample X s ω) (delayPredictableSample τf ξ X s ω) k).ofLp j) :=
    locallyBrownianIntegrable_delay_comp (F := fun x y ↦ (σ x y k).ofLp j) hτf_meas hτf_nonneg
      hξ_meas hX_ad hX_cont
      ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp (hloc.continuous_diffusion k))
  have hb_int (j : d) (T : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j)
      (Set.Iic T) nnvolume :=
    hX_cont.mono fun ω hcX ↦ integrableOn_delay_comp (F := fun x y ↦ (b x y).ofLp j)
      hτf_meas hτf_nonneg (ξ ω) hcX
      ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hloc.continuous_drift) T
  have heq_all (j : d) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (X t ω).ofLp j = (ξ ω (clampDelayTime τ 0)).ofLp j +
        multiLocalItoIntegral hB (fun k s ω' ↦
          (σ (predictableLeftSample X s ω') (delayPredictableSample τf ξ X s ω') k).ofLp j) t ω +
        ∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume := by
    let σX : κ → ℝ≥0 → Ω → ℝ := fun k s ω' ↦
      (σ (predictableLeftSample X s ω') (delayPredictableSample τf ξ X s ω') k).ofLp j
    let σXn (n : ℕ) (k : κ) (s : ℝ≥0) (ω' : Ω) : ℝ :=
      (σ_n n (predictableLeftSample (X_n n) s ω')
        (delayPredictableSample τf ξ (X_n n) s ω') k).ofLp j
    have hLHS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (X t ω).ofLp j) :=
      hX_cont.mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hc
    have hRHS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ (ξ ω (clampDelayTime τ 0)).ofLp j +
        multiLocalItoIntegral hB σX t ω + ∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume) := by
      filter_upwards [hX_cont, hB.ae_continuous_multiLocalItoIntegral hcB
        fun k ↦ hX_lbi k j] with ω hcX hcM
      have hint_all (T : ℝ≥0) : IntegrableOn (fun s ↦
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j)
          (Set.Ioc 0 T) nnvolume :=
        (integrableOn_delay_comp (F := fun x y ↦ (b x y).ofLp j) hτf_meas hτf_nonneg (ξ ω) hcX
          ((PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hloc.continuous_drift) T).mono_set
          Set.Ioc_subset_Iic_self
      have hcI : Continuous (fun t ↦ ∫ s in Set.Iic t,
          (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
            ∂nnvolume) := by
        have heq (t : ℝ≥0) : ∫ s in Set.Iic t,
            (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
              ∂nnvolume =
            ∫ s in Set.Ioc 0 t,
            (b (X s ω) (extendedDelayPath (ξ ω) (fun r ↦ X r ω) ((s : ℝ) - τf s))).ofLp j
              ∂nnvolume := by
          rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
        simp_rw [heq]
        exact continuous_integral_Ioc_of_forall_integrable hint_all
      exact (continuous_const.add hcM).add hcI
    refine (indist_iff_forall_ae_eq hLHS_cont hRHS_cont).mpr fun t ↦ ?_
    have hsub_zero (n : ℕ) (k : κ) : ∀ᵐ ω ∂P, (∀ s ∈ Set.Ioc 0 t, (σX k - σXn n k) s ω = 0) →
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (σX k) t ω =
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (σXn n k) t ω := by
      have hdiff := (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_sub_indist
        (hcB k) (hX_lbi k j) ((hXn_sol n).locallyBrownianIntegrable k j)
      have hz := (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_zero_on_event_ae
        (hcB k) ((hX_lbi k j).sub ((hXn_sol n).locallyBrownianIntegrable k j)) t
      filter_upwards [hdiff.ae_eq_eval t, hz] with ω hd h0 hcond
      have h0' := h0 hcond
      dsimp only [Pi.sub_apply] at hd; linarith
    filter_upwards [hgood, hagree, hX_cont, ae_all_iff.mpr fun n ↦ (hXn_sol n).ae_eq_decomp j,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ hsub_zero n k]
      with ω hω ha hcX hdecn hzω
    obtain ⟨n, hn⟩ := (hω.1.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
    have ht_le : (t : WithTop ℝ≥0) ≤ τ_n n ω := hn.le
    have hτn_pos : (0 : WithTop ℝ≥0) < τ_n n ω := (WithTop.coe_le_coe.mpr zero_le).trans_lt hn
    have hξ_lt : ‖ξ ω‖ < r n := (gatedBallExitTime_pos_props hτn_pos).1
    have hX_bd_le (s : ℝ≥0) (hs : s ≤ t) :
        X s ω = X_n n s ω ∧ ‖X s ω‖ ≤ r n ∧
          extendedDelayPath (ξ ω) (fun u ↦ X u ω) ((s : ℝ) - τf s) =
            extendedDelayPath (ξ ω) (fun u ↦ X_n n u ω) ((s : ℝ) - τf s) ∧
          ‖extendedDelayPath (ξ ω) (fun u ↦ X u ω) ((s : ℝ) - τf s)‖ ≤ r n := by
      have hsτ : (s : WithTop ℝ≥0) ≤ τ_n n ω := (WithTop.coe_le_coe.mpr hs).trans ht_le
      have hXs : X s ω = X_n n s ω := ha n s hsτ
      have hX_bd : ∀ u ≤ s, ‖X u ω‖ ≤ r n := fun u hu ↦ by
        have huτ : (u : WithTop ℝ≥0) ≤ τ_n n ω := (WithTop.coe_le_coe.mpr hu).trans hsτ
        rw [ha n u huτ, ← hω.2.2.2.2 n u]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu0
        · rw [(gatedBallExitTime_pos_props hτn_pos).2]
          exact ((ξ ω).norm_coe_le_norm _).trans hξ_lt.le
        · exact norm_le_of_le_gatedBallExitTime (hX'n_cont n) (WithTop.coe_lt_coe.mpr hu0) huτ
      have hD_eq : extendedDelayPath (ξ ω) (fun u ↦ X u ω) ((s : ℝ) - τf s) =
          extendedDelayPath (ξ ω) (fun u ↦ X_n n u ω) ((s : ℝ) - τf s) := by
        by_cases hs0 : (s : ℝ) - τf s ≤ 0
        · rw [extendedDelayPath_of_nonpos _ _ hs0, extendedDelayPath_of_nonpos _ _ hs0]
        · rw [extendedDelayPath_of_pos _ _ (lt_of_not_ge hs0),
            extendedDelayPath_of_pos _ _ (lt_of_not_ge hs0)]
          have hr_le : ((s : ℝ) - τf s).toNNReal ≤ s :=
            Real.toNNReal_le_iff_le_coe.mpr (by linarith [hτf_nonneg s])
          exact ha n _ ((WithTop.coe_le_coe.mpr hr_le).trans hsτ)
      exact ⟨hXs, hX_bd s le_rfl, hD_eq,
        norm_extendedDelayPath_le hξ_lt.le hX_bd (sub_le_self _ (hτf_nonneg s))⟩
    have hito_eq : multiLocalItoIntegral hB σX t ω = multiLocalItoIntegral hB (σXn n) t ω := by
      simp only [multiLocalItoIntegral_apply]
      refine Finset.sum_congr rfl fun k _ ↦ hzω n k fun s hs ↦ ?_
      obtain ⟨hXs, hXs_bd, hD_eq, hD_bd⟩ := hX_bd_le s hs.2
      have hcXn := hω.2.1 n
      have hp_eq : predictableLeftSample X s ω = predictableLeftSample (X_n n) s ω := by
        rw [predictableLeftSample_eq_of_continuous hcX,
          predictableLeftSample_eq_of_continuous hcXn, hXs]
      have hd_eq : delayPredictableSample τf ξ X s ω =
          delayPredictableSample τf ξ (X_n n) s ω := by
        rw [delayPredictableSample_eq_of_continuous hcX,
          delayPredictableSample_eq_of_continuous hcXn, hD_eq]
      dsimp only [Pi.sub_apply, σX, σXn]
      rw [← hp_eq, ← hd_eq]
      have hpx_bd : ‖predictableLeftSample X s ω‖ ≤ r n := by
        rwa [predictableLeftSample_eq_of_continuous hcX]
      have hdx_bd : ‖delayPredictableSample τf ξ X s ω‖ ≤ r n := by
        rwa [delayPredictableSample_eq_of_continuous hcX]
      dsimp only [σ_n]
      rw [radialBallProj_eq_self hpx_bd, radialBallProj_eq_self hdx_bd, sub_self]
    have hdrift_eq : ∫ s in Set.Iic t,
        (b (X s ω) (extendedDelayPath (ξ ω) (fun u ↦ X u ω) ((s : ℝ) - τf s))).ofLp j ∂nnvolume =
        ∫ s in Set.Iic t, (b_n n (X_n n s ω)
          (extendedDelayPath (ξ ω) (fun u ↦ X_n n u ω) ((s : ℝ) - τf s))).ofLp j ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
      obtain ⟨hXs, hXs_bd, hD_eq, hD_bd⟩ := hX_bd_le s hs
      dsimp only [b_n]
      rw [← hXs, ← hD_eq, radialBallProj_eq_self hXs_bd, radialBallProj_eq_self hD_bd]
    rw [ha n t ht_le, hdecn n t, hito_eq, hdrift_eq]
  exact ⟨X, hX_pred, isMultiBrownianDelaySDESolution_iff.mpr ⟨hX_ad, hX_cont, hX_zero,
    hX_lbi, hb_int, heq_all⟩⟩


end KhasminskiiPublic

end ProbabilityTheory

end
end
