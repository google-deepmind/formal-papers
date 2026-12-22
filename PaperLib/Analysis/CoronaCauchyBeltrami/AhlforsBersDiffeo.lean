module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersNeumann
public import TauCeti.Analysis.Complex.Wirtinger.Weak

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Homotopy.Covering

/-!
# Smooth Diffeomorphism for Principal Beltrami Maps

This module builds Step 4 of the Ahlfors–Bers continuity proof on top of
`PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersNeumann`:

1. Liouville vanishing theorems for entire functions decaying at `∞` or belonging to `L^p(ℂ)`.
2. Explicit inversion of Wirtinger differentials `wirtingerCLE` when `a ≠ 0` and `‖μ‖ < 1`.
3. The `e^s` trick for smooth compactly supported `k`-Beltrami coefficients `μ ∈ C_c^∞(ℂ)`:
   `F^μ` is `C¹` with invertible Wirtinger differential `wirtingerCLM (exp s) (μ * exp s)`,
   hence a proper covering map of `ℂ` and therefore a global `C¹` diffeomorphism `ℂ ≃ₜ ℂ`.
-/

@[expose] public section

namespace Complex.AhlforsBers

open MeasureTheory Metric Set Filter Topology Function ContinuousLinearMap Bornology
  TopologicalSpace
open scoped ENNReal NNReal Real ComplexConjugate Convolution ContDiff Distributions

/-! ### Section 1: Liouville theorems and `L^p` integrability of `exp (T σ) - 1` -/

/-- An entire function tending to `0` at `∞` vanishes identically. -/
theorem differentiable_eq_zero_of_tendsto_cobounded {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hlim : Tendsto E (cobounded ℂ) (𝓝 0)) : ∀ z, E z = 0 := by
  have h1 : ∀ᶠ z in cobounded ℂ, ‖E z‖ ≤ 1 := by
    filter_upwards [hlim.eventually (closedBall_mem_nhds (0 : ℂ) zero_lt_one)] with z hz
    simpa [mem_closedBall, dist_zero_right] using hz
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hE.continuous.continuousOn
  have hbdd : IsBounded (range E) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max M 1, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · exact (hM z hz).trans (le_max_left _ _)
    · exact (hR hz).trans (le_max_right _ _)
  obtain ⟨c, hc⟩ := hE.exists_eq_const_of_bounded hbdd
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℂ)) atTop (cobounded ℂ) := by
    rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_right_iff]
    intro R _
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, Complex.norm_natCast, not_le]
    exact hN.trans_le (by exact_mod_cast hn)
  have hc0 : c = 0 := by
    have h1' : Tendsto (fun n : ℕ ↦ E (n : ℂ)) atTop (𝓝 0) := hlim.comp hnat
    have h2' : Tendsto (fun n : ℕ ↦ E (n : ℂ)) atTop (𝓝 c) := by simp [hc]
    exact tendsto_nhds_unique h2' h1'
  intro z
  rw [hc, Function.const_apply, hc0]

/-- An entire function belonging to `L^p(ℂ)` (`1 ≤ p < ∞`) vanishes identically. -/
theorem differentiable_eq_zero_of_memLp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {E : ℂ → ℂ} (hE : Differentiable ℂ E) (hLp : MemLp E p volume) : ∀ z, E z = 0 := by
  intro z₀
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let vol1 : ℝ := (volume (ball (0 : ℂ) 1)).toReal
  have hvol1_pos : 0 < vol1 :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℂ) zero_lt_one).ne' measure_ball_lt_top.ne
  have hbound : ∀ r : ℝ, 0 < r →
      ‖E z₀‖ ≤ (eLpNorm E p volume).toReal * (vol1 * r ^ 2) ^ (-(1 / p.toReal)) := by
    intro r hr
    have hmv := TauCeti.HolomorphicFunctions.norm_le_ball_integral (U := ⊤) (x := z₀)
      hE.differentiableOn hr (subset_univ _)
    have hvol : volume (ball (0 : ℂ) r) = ENNReal.ofReal (r ^ 2) * volume (ball (0 : ℂ) 1) := by
      have h := Measure.addHaar_ball (μ := (volume : Measure ℂ)) (x := (0 : ℂ)) hr.le
      simpa [Complex.finrank_real_complex] using h
    have hvol_real : volume.real (ball (0 : ℂ) r) = vol1 * r ^ 2 := by
      rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r), mul_comm]
    have hvr_pos : 0 < vol1 * r ^ 2 := by positivity
    have hhol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p)
      (μ := volume.restrict (ball z₀ r)) hp1 hLp.aestronglyMeasurable.restrict
    have hm_univ : (volume.restrict (ball z₀ r)) univ = volume (ball (0 : ℂ) r) := by
      rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
    rw [hm_univ, ENNReal.toReal_one, div_one] at hhol
    have hEp_le : eLpNorm E p (volume.restrict (ball z₀ r)) ≤ eLpNorm E p volume :=
      eLpNorm_mono_measure E Measure.restrict_le_self
    have h1_le : eLpNorm E 1 (volume.restrict (ball z₀ r)) ≤
        eLpNorm E p volume * volume (ball (0 : ℂ) r) ^ (1 - 1 / p.toReal) :=
      hhol.trans (by gcongr)
    have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
      have hp1r : (1 : ℝ) ≤ p.toReal := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
      have : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1r hp_pos.le
      linarith
    have hfin : eLpNorm E p volume * volume (ball (0 : ℂ) r) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top hLp.eLpNorm_lt_top.ne
        (ENNReal.rpow_ne_top_of_nonneg hexp_nn measure_ball_lt_top.ne)
    have hint : ∫ y in ball z₀ r, ‖E y‖ = (eLpNorm E 1 (volume.restrict (ball z₀ r))).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hLp.aestronglyMeasurable.restrict]
      exact integral_norm_eq_lintegral_eNorm hLp.aestronglyMeasurable.restrict
    have hint_le : ∫ y in ball z₀ r, ‖E y‖ ≤
        (eLpNorm E p volume).toReal * (vol1 * r ^ 2) ^ (1 - 1 / p.toReal) := by
      rw [hint]
      have h := ENNReal.toReal_mono hfin h1_le
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Measure.real, hvol_real] at h
    calc ‖E z₀‖ ≤ (vol1 * r ^ 2)⁻¹ * ∫ y in ball z₀ r, ‖E y‖ := by
            rwa [hvol_real] at hmv
      _ ≤ (vol1 * r ^ 2)⁻¹ *
            ((eLpNorm E p volume).toReal * (vol1 * r ^ 2) ^ (1 - 1 / p.toReal)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hvr_pos.le)
      _ = (eLpNorm E p volume).toReal *
            ((vol1 * r ^ 2) ^ (-1 : ℝ) * (vol1 * r ^ 2) ^ (1 - 1 / p.toReal)) := by
          rw [Real.rpow_neg_one]; ring
      _ = (eLpNorm E p volume).toReal * (vol1 * r ^ 2) ^ (-(1 / p.toReal)) := by
          rw [← Real.rpow_add hvr_pos]; congr 2; ring
  have htend : Tendsto (fun n : ℕ ↦ (eLpNorm E p volume).toReal *
      (vol1 * ((n : ℝ) + 1) ^ 2) ^ (-(1 / p.toReal))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ vol1 * ((n : ℝ) + 1) ^ 2) atTop atTop := by
      refine Tendsto.const_mul_atTop hvol1_pos ?_
      have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hn
    have hrpow : Tendsto (fun n : ℕ ↦ (vol1 * ((n : ℝ) + 1) ^ 2) ^ (-(1 / p.toReal)))
        atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (div_pos one_pos hp_pos)).comp hbase
    simpa using tendsto_const_nhds.mul hrpow
  have hle0 : ‖E z₀‖ ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun n ↦ hbound ((n : ℝ) + 1) (by positivity))
  exact norm_le_zero_iff.1 hle0

/-- For compactly supported `σ ∈ L^p(ℂ)` (`2 < p < ∞`), `z ↦ exp (T σ z) - 1` lies in `L^p(ℂ)`. -/
theorem memLp_exp_cauchyTransform_sub_one {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    {σ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R) (hσ : MemLp σ (p : ℝ≥0∞) volume)
    (hsupp : support σ ⊆ closedBall 0 R) :
    MemLp (fun z ↦ Complex.exp (TauCeti.cauchyTransform σ z) - 1) (p : ℝ≥0∞) volume := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hs_cont : Continuous (TauCeti.cauchyTransform σ) :=
    continuous_cauchyTransform_of_memLp hp2 hR hσ hsupp
  have hs_lim : Tendsto (TauCeti.cauchyTransform σ) (cobounded ℂ) (𝓝 0) :=
    tendsto_cauchyTransform_cobounded_of_memLp hp1.le hσ hsupp
  have hσ_int : Integrable σ volume := integrable_of_memLp_of_support_subset hp1.le hσ hsupp
  have hsmall : ∀ᶠ z in cobounded ℂ, ‖TauCeti.cauchyTransform σ z‖ ≤ 1 := by
    filter_upwards [hs_lim.eventually (closedBall_mem_nhds (0 : ℂ) zero_lt_one)] with z hz
    simpa [mem_closedBall, dist_zero_right] using hz
  obtain ⟨R₀, -, hR₀⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hsmall
  let R₁ : ℝ := max (max R₀ (2 * R)) 1
  have hR₁_pos : 0 < R₁ := by positivity
  let f : ℂ → ℂ := fun z ↦ Complex.exp (TauCeti.cauchyTransform σ z) - 1
  have hf_cont : Continuous f := (Complex.continuous_exp.comp hs_cont).sub continuous_const
  let Iσ : ℝ := ∫ w, ‖σ w‖
  have hdecay : ∀ z ∈ (closedBall (0 : ℂ) R₁)ᶜ, ‖f z‖ ≤ (4 * Real.pi⁻¹ * Iσ) * ‖z‖ ^ (-1 : ℝ) := by
    intro z hz
    have hz_gt : R₁ < ‖z‖ := by
      simpa [mem_closedBall, dist_zero_right, not_le] using hz
    have hz_pos : 0 < ‖z‖ := hR₁_pos.trans hz_gt
    have hz_R₀ : R₀ < ‖z‖ := (le_max_left R₀ (2 * R)).trans_lt ((le_max_left _ 1).trans_lt hz_gt)
    have hz_2R : 2 * R ≤ ‖z‖ := (le_max_right R₀ (2 * R)).trans ((le_max_left _ 1).trans hz_gt.le)
    have hs_le1 : ‖TauCeti.cauchyTransform σ z‖ ≤ 1 :=
      hR₀ (by simpa [mem_closedBall, dist_zero_right, not_le] using hz_R₀)
    have hTs_le : ‖TauCeti.cauchyTransform σ z‖ ≤ (2 * Real.pi⁻¹ * Iσ) * ‖z‖⁻¹ := by
      rw [TauCeti.cauchyTransform_apply, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hint_le : ‖∫ w, (z - w)⁻¹ • σ w‖ ≤ (2 * ‖z‖⁻¹) * Iσ := by
        calc ‖∫ w, (z - w)⁻¹ • σ w‖ ≤ ∫ w, ‖(z - w)⁻¹ • σ w‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ w, (2 * ‖z‖⁻¹) * ‖σ w‖ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (hσ_int.norm.const_mul _) (Eventually.of_forall fun w ↦ ?_)
              dsimp only
              by_cases hw : w ∈ closedBall (0 : ℂ) R
              · have hwR : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
                have hzw : ‖z‖ / 2 ≤ ‖z - w‖ := by
                  have htri := norm_sub_norm_le z w
                  linarith
                have hinv : ‖(z - w)⁻¹‖ ≤ 2 * ‖z‖⁻¹ := by
                  rw [norm_inv]
                  have := inv_anti₀ (by positivity : 0 < ‖z‖ / 2) hzw
                  rwa [inv_div, div_eq_mul_inv] at this
                rw [norm_smul]
                exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
              · have hσ0 : σ w = 0 := notMem_support.1 fun h ↦ hw (hsupp h)
                simp [hσ0]
          _ = (2 * ‖z‖⁻¹) * Iσ := integral_const_mul _ _
      calc Real.pi⁻¹ * ‖∫ w, (z - w)⁻¹ • σ w‖ ≤ Real.pi⁻¹ * ((2 * ‖z‖⁻¹) * Iσ) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 Real.pi_pos.le)
        _ = (2 * Real.pi⁻¹ * Iσ) * ‖z‖⁻¹ := by ring
    calc ‖f z‖ ≤ 2 * ‖TauCeti.cauchyTransform σ z‖ := Complex.norm_exp_sub_one_le hs_le1
      _ ≤ 2 * ((2 * Real.pi⁻¹ * Iσ) * ‖z‖⁻¹) := mul_le_mul_of_nonneg_left hTs_le zero_le_two
      _ = (4 * Real.pi⁻¹ * Iσ) * ‖z‖ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; ring
  have h1 : MemLp ((closedBall (0 : ℂ) R₁).indicator f) (p : ℝ≥0∞) volume := by
    have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
    obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
      hf_cont.continuousOn
    rw [memLp_iff_eLpNorm_of_ne_zero hp_ne0,
      eLpNorm_indicator_eq_eLpNorm_restrict isClosed_closedBall.measurableSet.nullMeasurableSet]
    have hle : eLpNorm f (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) R₁)) ≤
        eLpNorm (fun _ : ℂ ↦ max Mf 0) (p : ℝ≥0∞) (volume.restrict (closedBall (0 : ℂ) R₁)) := by
      refine eLpNorm_mono_ae_real hf_cont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
      exact (hMf z hz).trans (le_max_left _ _)
    refine hle.trans_lt ?_
    rw [eLpNorm_const' _ hp_ne0 ENNReal.coe_ne_top, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top eNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne)
  have h2 : MemLp ((closedBall (0 : ℂ) R₁)ᶜ.indicator f) (p : ℝ≥0∞) volume := by
    have hm : NullMeasurableSet (closedBall (0 : ℂ) R₁)ᶜ volume :=
      (isClosed_closedBall (x := (0 : ℂ)) (ε := R₁)).measurableSet.compl.nullMeasurableSet
    rw [memLp_indicator_iff_restrict hm]
    have hpow_int : IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-(p : ℝ))) (closedBall (0 : ℂ) R₁)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := ℂ) (mu := volume) hR₁_pos).2
        (by rw [Complex.finrank_real_complex]; push_cast; linarith)
    have hg_mem : MemLp (fun z : ℂ ↦ (4 * Real.pi⁻¹ * Iσ) * ‖z‖ ^ (-1 : ℝ)) (p : ℝ≥0∞)
        (volume.restrict (closedBall (0 : ℂ) R₁)ᶜ) := by
      have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1).ne'
      have hgm : AEStronglyMeasurable (fun z : ℂ ↦ (4 * Real.pi⁻¹ * Iσ) * ‖z‖ ^ (-1 : ℝ))
          (volume.restrict (closedBall (0 : ℂ) R₁)ᶜ) := by
        refine ContinuousOn.aestronglyMeasurable
          (continuousOn_const.mul (continuous_norm.continuousOn.rpow_const fun z hz ↦ .inl ?_))
          isClosed_closedBall.measurableSet.compl
        exact (hR₁_pos.trans (by simpa [mem_closedBall, dist_zero_right, not_le] using hz)).ne'
      rw [← integrable_norm_rpow_iff hgm hp_ne0 ENNReal.coe_ne_top]
      have hC_nn : 0 ≤ 4 * Real.pi⁻¹ * Iσ := by
        have : 0 ≤ Iσ := integral_nonneg fun _ ↦ norm_nonneg _
        positivity
      refine (hpow_int.const_mul ((4 * Real.pi⁻¹ * Iσ) ^ (p : ℝ))).congr ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
      have hz_pos : 0 < ‖z‖ := hR₁_pos.trans (by simpa [mem_closedBall, dist_zero_right, not_le]
        using hz)
      have h1_nn : 0 ≤ ‖z‖ ^ (-1 : ℝ) := Real.rpow_nonneg hz_pos.le _
      rw [ENNReal.coe_toReal, Real.norm_of_nonneg (mul_nonneg hC_nn h1_nn),
        Real.mul_rpow hC_nn h1_nn, ← Real.rpow_mul hz_pos.le]
      ring_nf
    exact hg_mem.mono' hf_cont.aestronglyMeasurable.restrict
      (by filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
          exact hdecay z hz)
  have hsplit : (fun z ↦ Complex.exp (TauCeti.cauchyTransform σ z) - 1) =
      (closedBall (0 : ℂ) R₁).indicator f + (closedBall (0 : ℂ) R₁)ᶜ.indicator f := by
    funext z
    by_cases hz : z ∈ closedBall (0 : ℂ) R₁ <;> simp [hz, f]
  rw [hsplit]
  exact h1.add h2

/-! ### Section 2: Wirtinger algebra, `wirtingerCLE`, and weak-`\bar∂` bridge -/

/-- Composition formula for two Wirtinger continuous `ℝ`-linear maps. -/
theorem wirtingerCLM_comp (a₁ b₁ a₂ b₂ : ℂ) :
    (wirtingerCLM a₁ b₁).comp (wirtingerCLM a₂ b₂) =
      wirtingerCLM (a₁ * a₂ + b₁ * conj b₂) (a₁ * b₂ + b₁ * conj a₂) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, wirtingerCLM_apply, map_add, map_mul,
    Complex.conj_conj]
  ring

/-- `wirtingerCLM 1 0` is the identity continuous `ℝ`-linear map on `ℂ`. -/
@[simp]
theorem wirtingerCLM_one_zero : wirtingerCLM 1 0 = ContinuousLinearMap.id ℝ ℂ := by
  ext v
  simp [wirtingerCLM_apply]

/-- Invertible Wirtinger differential `v ↦ a * v + (μ * a) * conj v` as a continuous `ℝ`-linear
equivalence whenever `a ≠ 0` and `‖μ‖ < 1`. -/
noncomputable def wirtingerCLE (a μ : ℂ) (ha : a ≠ 0) (hμ : ‖μ‖ < 1) : ℂ ≃L[ℝ] ℂ :=
  let denom : ℂ := (((1 - ‖μ‖ ^ 2) * ‖a‖ ^ 2 : ℝ) : ℂ)
  let fwd : ℂ →L[ℝ] ℂ := wirtingerCLM a (μ * a)
  let inv : ℂ →L[ℝ] ℂ := wirtingerCLM (conj a / denom) (-(μ * a) / denom)
  have hdenom_pos : 0 < (1 - ‖μ‖ ^ 2) * ‖a‖ ^ 2 := by
    have h1 : 0 < 1 - ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
    have h2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 ha)
    exact mul_pos h1 h2
  have hdenom_ne : denom ≠ 0 := by dsimp [denom]; exact_mod_cast hdenom_pos.ne'
  have hmul_conj : ∀ w : ℂ, w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj_mul : ∀ w : ℂ, conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
    rw [mul_comm, hmul_conj]
  have hleft : inv.comp fwd = ContinuousLinearMap.id ℝ ℂ := by
    rw [wirtingerCLM_comp, ← wirtingerCLM_one_zero]
    congr 1
    · field_simp [hdenom_ne]
      have h1 : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := hconj_mul a
      have h2 : μ * conj μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := hmul_conj μ
      have h3 : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := hmul_conj a
      simp only [denom, map_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination h1 - ((‖μ‖ ^ 2 : ℝ) : ℂ) * h3 - (a * conj a) * h2
    · field_simp [hdenom_ne]
      ring
  have hright : fwd.comp inv = ContinuousLinearMap.id ℝ ℂ := by
    rw [wirtingerCLM_comp, ← wirtingerCLM_one_zero]
    congr 1
    · have hconj_d : conj denom = denom := Complex.conj_ofReal _
      simp only [map_div₀, map_neg, map_mul, hconj_d]
      field_simp [hdenom_ne]
      have h1 : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := hmul_conj a
      have h2 : μ * conj μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := hmul_conj μ
      simp only [denom, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination h1 - ((‖μ‖ ^ 2 : ℝ) : ℂ) * h1 - (a * conj a) * h2
    · have hconj_d : conj denom = denom := Complex.conj_ofReal _
      simp only [map_div₀, Complex.conj_conj, hconj_d]
      field_simp [hdenom_ne]
      ring
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd.toLinearMap inv.toLinearMap
      (by ext v; exact congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v) hright)
      (by ext v; exact congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v) hleft)
    continuous_toFun := fwd.continuous
    continuous_invFun := inv.continuous }

/-- Forward map of `wirtingerCLE a μ`. -/
@[simp]
theorem wirtingerCLE_toContinuousLinearMap (a μ : ℂ) (ha : a ≠ 0) (hμ : ‖μ‖ < 1) :
    (wirtingerCLE a μ ha hμ : ℂ →L[ℝ] ℂ) = wirtingerCLM a (μ * a) := by
  ext v; rfl

/-- Inverse map of `wirtingerCLE a μ`. -/
@[simp]
theorem wirtingerCLE_symm_toContinuousLinearMap (a μ : ℂ) (ha : a ≠ 0) (hμ : ‖μ‖ < 1) :
    ((wirtingerCLE a μ ha hμ).symm : ℂ →L[ℝ] ℂ) =
      wirtingerCLM
        (conj a / (((1 - ‖μ‖ ^ 2) * ‖a‖ ^ 2 : ℝ) : ℂ))
        (-(μ * a) / (((1 - ‖μ‖ ^ 2) * ‖a‖ ^ 2 : ℝ) : ℂ)) := by
  ext v; rfl

/-- Extracting `planarWirtingerDeriv` from a `HasFDerivAt` given by `wirtingerCLM`. -/
theorem planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM {f : ℂ → ℂ} {a b z : ℂ}
    (hf : HasFDerivAt f (wirtingerCLM a b) z) : planarWirtingerDeriv f z = a := by
  rw [planarWirtingerDeriv_eq_fderiv, hf.fderiv]
  simp only [wirtingerCLM_apply, map_one, Complex.conj_I, mul_one, mul_neg]
  have hI : I * (a * I + -(b * I)) = -a + b := by
    calc I * (a * I + -(b * I)) = a * (I * I) - b * (I * I) := by ring
      _ = -a + b := by rw [Complex.I_mul_I]; ring
  rw [hI]
  ring

/-- Extracting `planarWirtingerDerivBar` from a `HasFDerivAt` given by `wirtingerCLM`. -/
theorem planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM {f : ℂ → ℂ} {a b z : ℂ}
    (hf : HasFDerivAt f (wirtingerCLM a b) z) : planarWirtingerDerivBar f z = b := by
  rw [planarWirtingerDerivBar_eq_fderiv, hf.fderiv]
  simp only [wirtingerCLM_apply, map_one, Complex.conj_I, mul_one, mul_neg]
  have hI : I * (a * I + -(b * I)) = -a + b := by
    calc I * (a * I + -(b * I)) = a * (I * I) - b * (I * I) := by ring
      _ = -a + b := by rw [Complex.I_mul_I]; ring
  rw [hI]
  ring

/-- Every map `f : ℂ → ℂ` has real Fréchet derivative equal to
`wirtingerCLM (∂ f z) (\bar∂ f z)`. -/
theorem fderiv_eq_wirtingerCLM {f : ℂ → ℂ} {z : ℂ} :
    fderiv ℝ f z = wirtingerCLM (planarWirtingerDeriv f z) (planarWirtingerDerivBar f z) := by
  ext v
  set x : ℝ := v.re
  set y : ℝ := v.im
  have hv : v = x • (1 : ℂ) + y • Complex.I := by
    apply Complex.ext <;> simp [x, y]
  have hv1 : v = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im v).symm
  have hv2 : conj v = (x : ℂ) - (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [x, y]
  conv_lhs => rw [hv, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [wirtingerCLM_apply, planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    hv2, hv1]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (y : ℂ) * fderiv ℝ f z Complex.I * hI2

/-- Product rule for `planarWirtingerDeriv`. -/
theorem planarWirtingerDeriv_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ f w * g w) z =
      planarWirtingerDeriv f z * g z + f z * planarWirtingerDeriv g z := by
  have hfg : HasFDerivAt (fun w ↦ f w * g w)
      (f z • fderiv ℝ g z + g z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_fderiv, hfg.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Chain rule for `planarWirtingerDeriv` of `Complex.exp ∘ s`. -/
theorem planarWirtingerDeriv_exp_comp {s : ℂ → ℂ} {z : ℂ} (hs : DifferentiableAt ℝ s z) :
    planarWirtingerDeriv (fun w ↦ Complex.exp (s w)) z =
      Complex.exp (s z) * planarWirtingerDeriv s z := by
  have hexp : HasFDerivAt Complex.exp (Complex.exp (s z) • ContinuousLinearMap.id ℝ ℂ) (s z) := by
    have h := (Complex.hasDerivAt_exp (s z)).hasFDerivAt.restrictScalars ℝ
    convert h using 1
    ext v; simp [mul_comm]
  have hcomp : HasFDerivAt (fun w ↦ Complex.exp (s w))
      ((Complex.exp (s z) • ContinuousLinearMap.id ℝ ℂ).comp (fderiv ℝ s z)) z :=
    hexp.comp z hs.hasFDerivAt
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- Chain rule for `planarWirtingerDerivBar` of `Complex.exp ∘ s`. -/
theorem planarWirtingerDerivBar_exp_comp {s : ℂ → ℂ} {z : ℂ} (hs : DifferentiableAt ℝ s z) :
    planarWirtingerDerivBar (fun w ↦ Complex.exp (s w)) z =
      Complex.exp (s z) * planarWirtingerDerivBar s z := by
  have hexp : HasFDerivAt Complex.exp (Complex.exp (s z) • ContinuousLinearMap.id ℝ ℂ) (s z) := by
    have h := (Complex.hasDerivAt_exp (s z)).hasFDerivAt.restrictScalars ℝ
    convert h using 1
    ext v; simp [mul_comm]
  have hcomp : HasFDerivAt (fun w ↦ Complex.exp (s w))
      ((Complex.exp (s z) • ContinuousLinearMap.id ℝ ℂ).comp (fderiv ℝ s z)) z :=
    hexp.comp z hs.hasFDerivAt
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- Distributional `\bar∂ w = 0` on an open set `Ω` follows from orthogonality to
`planarWirtingerDerivBar` of every real smooth test function `φ : 𝓓(Ω, ℝ)`. -/
theorem hasWeakConjWirtingerDerivOn_zero_of_integral_eq_zero {Ω : Opens ℂ} {w : ℂ → ℂ}
    (hw : LocallyIntegrableOn w Ω volume)
    (hpair : ∀ φ : 𝓓(Ω, ℝ),
      ∫ z, planarWirtingerDerivBar (fun x ↦ (φ x : ℂ)) z * w z = 0) :
    TauCeti.HasWeakConjWirtingerDerivOn volume Ω w 0 := by
  rw [TauCeti.hasWeakConjWirtingerDerivOn_iff]
  refine ⟨inferInstance, hw, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
  simp only [Pi.zero_apply, smul_zero, integral_zero]
  have h1 : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • w z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hw φ 1
  have hI : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • w z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hw φ I
  have hpoint : ∀ z, planarWirtingerDerivBar (fun x ↦ (φ x : ℂ)) z * w z =
      (2 : ℂ)⁻¹ * (lineDeriv ℝ (φ : ℂ → ℝ) z 1 • w z +
        I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • w z)) := fun z ↦ by
    have hψ : ∀ v : ℂ, fderiv ℝ (fun x ↦ (φ x : ℂ)) z v =
        ((lineDeriv ℝ (φ : ℂ → ℝ) z v : ℝ) : ℂ) := fun v ↦ by
      have hd : HasFDerivAt (fun x ↦ (φ x : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ (φ : ℂ → ℝ) z)) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z (φ.contDiff.differentiable (by simp) z).hasFDerivAt
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]
    rw [planarWirtingerDerivBar_eq_fderiv, hψ 1, hψ I]
    simp only [Complex.real_smul, smul_eq_mul]
    ring
  have hzero := hpair φ
  simp_rw [hpoint] at hzero
  have hI' : Integrable (fun z ↦ I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • w z)) volume := hI.smul I
  rw [integral_const_mul, integral_add h1 hI', integral_smul] at hzero
  exact (mul_eq_zero.1 hzero).resolve_left (inv_ne_zero two_ne_zero)

/-- Almost-everywhere congruence of `principalBeltramiMap` when two compactly supported
`k`-Beltrami coefficients agree almost everywhere (possibly with different support radii). -/
theorem principalBeltramiMap_congr_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ₁ μ₂ : ℂ → ℂ} {R₁ R₂ : ℝ}
    (hμ₁ : IsGlobalBeltramiCoeff k μ₁) (hμ₂ : IsGlobalBeltramiCoeff k μ₂)
    (hsupp₁ : support μ₁ ⊆ closedBall 0 R₁) (hsupp₂ : support μ₂ ⊆ closedBall 0 R₂)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1)
    (hae : μ₁ =ᵐ[volume] μ₂) (z : ℂ) :
    principalBeltramiMap hp1 hp_top hμ₁ hsupp₁ hcontr z =
      principalBeltramiMap hp1 hp_top hμ₂ hsupp₂ hcontr z := by
  have hM : mulBeltramiCLM (p := p) hμ₁ = mulBeltramiCLM (p := p) hμ₂ := by
    ext u : 1
    refine Lp.ext ?_
    filter_upwards [coeFn_mulBeltramiCLM hμ₁ u, coeFn_mulBeltramiCLM hμ₂ u, hae] with w h1 h2 h3
    rw [h1, h2, h3]
  have hinv : beltramiNeumannInv hp1 hp_top hμ₁ hcontr =
      beltramiNeumannInv hp1 hp_top hμ₂ hcontr := by
    ext u : 1
    have h1 := one_sub_comp_beltramiNeumannInv hp1 hp_top hμ₁ hcontr u
    rw [hM] at h1
    have h2 := congrArg (beltramiNeumannInv hp1 hp_top hμ₂ hcontr) h1
    rwa [beltramiNeumannInv_comp_one_sub] at h2
  have htoLp : (memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ₁ hsupp₁).toLp μ₁ =
      (memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ₂ hsupp₂).toLp μ₂ :=
    Lp.ext ((memLp_of_isGlobalBeltramiCoeff_support hμ₁ hsupp₁).coeFn_toLp.trans
      (hae.trans (memLp_of_isGlobalBeltramiCoeff_support hμ₂ hsupp₂).coeFn_toLp.symm))
  have hd_ae : beltramiDensity hp1 hp_top hμ₁ hsupp₁ hcontr =ᵐ[volume]
      beltramiDensity hp1 hp_top hμ₂ hsupp₂ hcontr := by
    refine (beltramiDensity_ae_eq hp1 hp_top hμ₁ hsupp₁ hcontr).trans ?_
    rw [hinv, htoLp]
    exact (beltramiDensity_ae_eq hp1 hp_top hμ₂ hsupp₂ hcontr).symm
  rw [principalBeltramiMap_apply, principalBeltramiMap_apply]
  congr 1
  rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hd_ae] with w hw
  rw [hw]

/-! ### Section 3: Smooth `e^s` trick and global `C¹` diffeomorphism -/

/-- **Smooth `e^s` representation theorem**: if `μ ∈ C_c^∞(closedBall 0 R)` is a `k`-Beltrami
coefficient and `k * ‖B_p‖ < 1` (`2 < p < ∞`), then there is a continuous function `s : ℂ → ℂ`
tending to `0` at `∞` such that `F^μ` is `C¹` on `ℂ` with Fréchet derivative
`wirtingerCLM (exp (s z)) (μ z * exp (s z))` everywhere. -/
theorem smooth_principalBeltramiMap_exists_deriv {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hμ : IsGlobalBeltramiCoeff k μ) (hμ_sm : ContDiff ℝ ∞ μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ s : ℂ → ℂ, Continuous s ∧ Tendsto s (cobounded ℂ) (𝓝 0) ∧
      ContDiff ℝ 1 (principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        hμ hsupp hcontr) ∧
      (∀ z : ℂ, HasFDerivAt
        (principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top hμ hsupp hcontr)
        (wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z))) z) ∧
      beltramiDensity (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top hμ hsupp hcontr =ᵐ[volume]
        (fun z ↦ μ z * Complex.exp (s z)) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  let B := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1 ENNReal.coe_ne_top
  -- Step 1: Solve `σ - μ * B_p σ = ∂ μ` with `supp σ ⊆ closedBall 0 R`.
  let dμ : ℂ → ℂ := planarWirtingerDeriv μ
  have hdμ_cont : Continuous dμ := by
    have : dμ = fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ μ z 1 - I * fderiv ℝ μ z I) :=
      funext (planarWirtingerDeriv_eq_fderiv μ)
    rw [this]
    have hfd : Continuous (fderiv ℝ μ) := hμ_sm.continuous_fderiv (by simp)
    fun_prop
  have hdμ_supp : support dμ ⊆ closedBall 0 R := by
    intro z hz
    by_contra hnot
    apply hz
    have hev : μ =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
      exact notMem_support.1 fun h ↦ hw (hsupp h)
    have hfd0 : fderiv ℝ μ z = 0 := by
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (0 : ℂ)
    simp [dμ, planarWirtingerDeriv_eq_fderiv, hfd0]
  have hdμ_cpt : HasCompactSupport dμ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) hdμ_supp
  have hdμ_mem : MemLp dμ (p : ℝ≥0∞) volume := hdμ_cont.memLp_of_hasCompactSupport hdμ_cpt
  set σLp := beltramiNeumannInv hp1 ENNReal.coe_ne_top hμ hcontr (hdμ_mem.toLp dμ)
  let σ : ℂ → ℂ := (closedBall (0 : ℂ) R).indicator (σLp : ℂ → ℂ)
  have hσ_supp : support σ ⊆ closedBall 0 R := fun _ hz ↦ by
    by_contra hnot; exact hz (indicator_of_notMem hnot _)
  have hσ_ae : σ =ᵐ[volume] (σLp : ℂ → ℂ) := by
    have heq := one_sub_comp_beltramiNeumannInv hp1 ENNReal.coe_ne_top hμ hcontr (hdμ_mem.toLp dμ)
    have h1 : (((σLp - mulBeltramiCLM hμ (B σLp)) : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ)
        =ᵐ[volume] dμ := by
      rw [show σLp - mulBeltramiCLM hμ (B σLp) = hdμ_mem.toLp dμ from heq]
      exact hdμ_mem.coeFn_toLp
    filter_upwards [h1, Lp.coeFn_sub σLp (mulBeltramiCLM hμ (B σLp)),
      coeFn_mulBeltramiCLM hμ (B σLp)] with z hz1 hz2 hz3
    dsimp only [σ]
    by_cases hmem : z ∈ closedBall (0 : ℂ) R
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]
      have hsub : (σLp : ℂ → ℂ) z - μ z * (B σLp : ℂ → ℂ) z = dμ z := by
        rw [← hz3, ← Pi.sub_apply, ← hz2, hz1]
      have hμ0 : μ z = 0 := notMem_support.1 fun h ↦ hmem (hsupp h)
      have hd0 : dμ z = 0 := notMem_support.1 fun h ↦ hmem (hdμ_supp h)
      rw [hμ0, hd0, zero_mul, sub_zero] at hsub
      exact hsub.symm
  have hσ_mem : MemLp σ (p : ℝ≥0∞) volume := (Lp.memLp σLp).ae_eq hσ_ae.symm
  have hσ_toLp : hσ_mem.toLp σ = σLp := Lp.ext (hσ_mem.coeFn_toLp.trans hσ_ae)
  have hσ_eq : σ =ᵐ[volume] fun z ↦ μ z * (B (hσ_mem.toLp σ) : ℂ → ℂ) z + dμ z := by
    have heq := one_sub_comp_beltramiNeumannInv hp1 ENNReal.coe_ne_top hμ hcontr (hdμ_mem.toLp dμ)
    have h1 : (((σLp - mulBeltramiCLM hμ (B σLp)) : Lp ℂ (p : ℝ≥0∞) volume) : ℂ → ℂ)
        =ᵐ[volume] dμ := by
      rw [show σLp - mulBeltramiCLM hμ (B σLp) = hdμ_mem.toLp dμ from heq]
      exact hdμ_mem.coeFn_toLp
    filter_upwards [hσ_ae, h1, Lp.coeFn_sub σLp (mulBeltramiCLM hμ (B σLp)),
      coeFn_mulBeltramiCLM hμ (B σLp)] with z hz0 hz1 hz2 hz3
    rw [hz0, hσ_toLp]
    have hsub : (σLp : ℂ → ℂ) z - μ z * (B σLp : ℂ → ℂ) z = dμ z := by
      rw [← hz3, ← Pi.sub_apply, ← hz2, hz1]
    linear_combination hsub
  -- Step 2: Define `s = T σ` and `h_exp = μ * exp s`.
  let s : ℂ → ℂ := TauCeti.cauchyTransform σ
  have hs_cont : Continuous s := continuous_cauchyTransform_of_memLp hp2 hR hσ_mem hσ_supp
  have hs_lim : Tendsto s (cobounded ℂ) (𝓝 0) :=
    tendsto_cauchyTransform_cobounded_of_memLp hp1.le hσ_mem hσ_supp
  have hexp_sub_mem : MemLp (fun z ↦ Complex.exp (s z) - 1) (p : ℝ≥0∞) volume :=
    memLp_exp_cauchyTransform_sub_one hp2 hR hσ_mem hσ_supp
  let h_exp : ℂ → ℂ := fun z ↦ μ z * Complex.exp (s z)
  have h_exp_supp : support h_exp ⊆ closedBall 0 R := fun z hz ↦
    hsupp fun h0 ↦ hz (by simp [h_exp, h0])
  have h_exp_cont : Continuous h_exp := hμ_sm.continuous.mul (Complex.continuous_exp.comp hs_cont)
  have h_exp_mem : MemLp h_exp (p : ℝ≥0∞) volume :=
    h_exp_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) h_exp_supp)
  -- Step 3: Show `B (toLp h_exp) =ᵐ exp ∘ s - 1` via mollifying `σ`, Weyl, and `L^p` Liouville.
  have hB_exp : (B (h_exp_mem.toLp h_exp) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ Complex.exp (s z) - 1 := by
    let w : ℂ → ℂ := fun z ↦ (B (h_exp_mem.toLp h_exp) : ℂ → ℂ) z - (Complex.exp (s z) - 1)
    have hw_mem : MemLp w (p : ℝ≥0∞) volume := (Lp.memLp _).sub hexp_sub_mem
    -- Mollify `σ` to `σ_n ∈ C_c^∞(closedBall 0 (R + 1))` converging to `σ` in `L^p`.
    let ρ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking one_pos
    let σn : ℕ → ℂ → ℂ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] σ
    have hσn_sm : ∀ n, ContDiff ℝ ∞ (σn n) := fun n ↦
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (ρ n).contDiff_normed
        (hσ_mem.locallyIntegrable hp1.le)
    have hσn_supp : ∀ n, support (σn n) ⊆ closedBall 0 (R + 1) := fun n z hz ↦ by
      have hts := (ρ n).tsupport_normed_convolution_subset (μ := volume) (g := σ)
        (subset_closure hz)
      rcases hts with ⟨a, ha, b, hb, rfl⟩
      have ha_le : ‖a‖ ≤ 1 := by
        rw [mem_closedBall, dist_zero_right] at ha
        have hr : (ρ n).rOut ≤ 1 := by
          simp only [ρ, ContDiffBump.rOut_shrinking]
          exact div_le_self zero_le_one (by linarith)
        exact ha.trans hr
      have hb_le : ‖b‖ ≤ R := by
        have hsub : tsupport σ ⊆ closedBall 0 R := closure_minimal hσ_supp isClosed_closedBall
        simpa [mem_closedBall, dist_zero_right] using hsub hb
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le a b).trans (by linarith)
    have hσn_cpt : ∀ n, HasCompactSupport (σn n) := fun n ↦
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R + 1))
        (hσn_supp n)
    have hσn_mem : ∀ n, MemLp (σn n) (p : ℝ≥0∞) volume := fun n ↦
      (hσn_sm n).continuous.memLp_of_hasCompactSupport (hσn_cpt n)
    have hσn_lim : Tendsto (fun n ↦ eLpNorm (σn n - σ) (p : ℝ≥0∞) volume) atTop (𝓝 0) :=
      TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.coe_ne_top
        (ContDiffBump.tendsto_rOut_shrinking one_pos) hσ_mem
    have hσn_Lp : Tendsto (fun n ↦ (hσn_mem n).toLp (σn n)) atTop (𝓝 (hσ_mem.toLp σ)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hσn_lim.congr fun n ↦ eLpNorm_congr_ae ?_
      filter_upwards [(hσn_mem n).coeFn_toLp, hσ_mem.coeFn_toLp] with z h1 h2
      rw [Pi.sub_apply, Pi.sub_apply, h1, h2]
    let sn : ℕ → ℂ → ℂ := fun n ↦ TauCeti.cauchyTransform (σn n)
    have hsn_sm : ∀ n, ContDiff ℝ ∞ (sn n) := fun n ↦
      (hσn_cpt n).contDiff_cauchyTransform (hσn_sm n)
    have hsn_unif : TendstoUniformly sn s atTop := by
      obtain ⟨M, _, hsup⟩ := exists_sup_bound_cauchyTransform hp2 (by linarith : 0 ≤ R + 1)
      have : (p : ℝ≥0∞).HolderConjugate (ENNReal.conjExponent (p : ℝ≥0∞)) :=
        ENNReal.HolderConjugate.conjExponent hp1.le
      have hq2 : ENNReal.conjExponent (p : ℝ≥0∞) < 2 := conjExponent_lt_two_of_two_lt hp2
      have hlim_real : Tendsto (fun n ↦ M * (eLpNorm (σn n - σ) (p : ℝ≥0∞) volume).toReal)
          atTop (𝓝 0) := by
        have ht : Tendsto (fun n ↦ (eLpNorm (σn n - σ) (p : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.toReal_zero] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hσn_lim
        simpa using tendsto_const_nhds.mul ht
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [hlim_real.eventually (gt_mem_nhds hε)] with n hn z
      rw [dist_eq_norm, norm_sub_rev]
      have hdiff : sn n z - s z = TauCeti.cauchyTransform (σn n - σ) z := by
        have hi1 := TauCeti.integrable_sub_inv_smul_of_memLp hq2 (hσn_mem n) (hσn_supp n) z
        have hi2 := TauCeti.integrable_sub_inv_smul_of_memLp hq2 hσ_mem hσ_supp z
        dsimp only [sn, s]
        rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply,
          TauCeti.cauchyTransform_apply, ← smul_sub, ← integral_sub hi1 hi2]
        congr 1; congr 1 with x; simp only [smul_eq_mul, Pi.sub_apply]; ring
      rw [hdiff]
      have hsupp_d : support (σn n - σ) ⊆ closedBall 0 (R + 1) := by
        intro x hx; by_contra hnot; apply hx
        simp only [Pi.sub_apply, sub_eq_zero]
        rw [notMem_support.1 fun h ↦ hnot (hσn_supp n h),
          notMem_support.1 fun h ↦ hnot (closedBall_subset_closedBall (by linarith) (hσ_supp h))]
      exact (hsup (σn n - σ) ((hσn_mem n).sub hσ_mem) hsupp_d z).trans_lt hn
    have hsn_exp_unif : TendstoUniformly (fun n z ↦ Complex.exp (sn n z))
        (fun z ↦ Complex.exp (s z)) atTop := by
      obtain ⟨Ms, _, hMs⟩ := exists_sup_bound_cauchyTransform hp2 hR
      let C_s : ℝ := Ms * (eLpNorm σ (p : ℝ≥0∞) volume).toReal + 1
      have hC_s : ∀ z, ‖s z‖ ≤ C_s - 1 := fun z ↦ by
        simpa [C_s, s] using hMs σ hσ_mem hσ_supp z
      have huc : UniformContinuousOn Complex.exp (closedBall 0 C_s) :=
        (isCompact_closedBall (0 : ℂ) C_s).uniformContinuousOn_of_continuous
          Complex.continuous_exp.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      rw [Metric.tendstoUniformly_iff] at hsn_unif ⊢
      intro ε hε
      obtain ⟨δ, hδ, huc_δ⟩ := huc ε hε
      filter_upwards [hsn_unif (min δ 1) (lt_min hδ one_pos)] with n hn z
      have hz1 : s z ∈ closedBall (0 : ℂ) C_s := by
        rw [mem_closedBall, dist_zero_right]; linarith [hC_s z]
      have hz2 : sn n z ∈ closedBall (0 : ℂ) C_s := by
        rw [mem_closedBall, dist_zero_right]
        have hdist : ‖sn n z - s z‖ < 1 := by
          simpa [dist_eq_norm, norm_sub_rev] using (hn z).trans_le (min_le_right _ _)
        have := norm_sub_norm_le (sn n z) (s z)
        linarith [hC_s z]
      exact huc_δ (s z) hz1 (sn n z) hz2 ((hn z).trans_le (min_le_left _ _))
    -- Show `HasWeakConjWirtingerDerivOn volume ⊤ w 0`.
    have hweak : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ w 0 := by
      refine hasWeakConjWirtingerDerivOn_zero_of_integral_eq_zero
        ((hw_mem.locallyIntegrable hp1.le).locallyIntegrableOn _) fun φ ↦ ?_
      let ψ : ℂ → ℂ := fun x ↦ (φ x : ℂ)
      have hψ_sm : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp φ.contDiff
      have hψ_cpt : HasCompactSupport ψ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
      have hq_inst : (ENNReal.conjExponent (p : ℝ≥0∞)).HolderConjugate (p : ℝ≥0∞) :=
        (ENNReal.HolderConjugate.conjExponent hp1.le).symm
      have hψ_q : MemLp ψ (ENNReal.conjExponent (p : ℝ≥0∞)) volume :=
        hψ_sm.continuous.memLp_of_hasCompactSupport hψ_cpt
      have hdψ_q : MemLp (planarWirtingerDeriv ψ) (ENNReal.conjExponent (p : ℝ≥0∞)) volume := by
        have hcd : Continuous (planarWirtingerDeriv ψ) := by
          rw [show planarWirtingerDeriv ψ = fun z ↦ (2 : ℂ)⁻¹ *
            (fderiv ℝ ψ z 1 - I * fderiv ℝ ψ z I) from funext (planarWirtingerDeriv_eq_fderiv ψ)]
          have hfd := hψ_sm.continuous_fderiv (by simp)
          fun_prop
        have hcpt : HasCompactSupport (planarWirtingerDeriv ψ) := by
          refine HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact fun z hz ↦ ?_
          by_contra hnot
          apply hz
          have hev : ψ =ᶠ[𝓝 z] 0 := by
            filter_upwards [hψ_cpt.isClosed.isOpen_compl.mem_nhds hnot] with x hx
            exact notMem_support.1 fun h ↦ hx (subset_closure h)
          have hfd0 : fderiv ℝ ψ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
          simp [planarWirtingerDeriv_eq_fderiv, hfd0]
        exact hcd.memLp_of_hasCompactSupport hcpt
      have hdψb_q : MemLp (planarWirtingerDerivBar ψ) (ENNReal.conjExponent (p : ℝ≥0∞)) volume := by
        have hcd : Continuous (planarWirtingerDerivBar ψ) := by
          rw [show planarWirtingerDerivBar ψ = fun z ↦ (2 : ℂ)⁻¹ *
            (fderiv ℝ ψ z 1 + I * fderiv ℝ ψ z I) from funext (planarWirtingerDerivBar_eq_fderiv ψ)]
          have hfd := hψ_sm.continuous_fderiv (by simp)
          fun_prop
        have hcpt : HasCompactSupport (planarWirtingerDerivBar ψ) := by
          refine HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact fun z hz ↦ ?_
          by_contra hnot
          apply hz
          have hev : ψ =ᶠ[𝓝 z] 0 := by
            filter_upwards [hψ_cpt.isClosed.isOpen_compl.mem_nhds hnot] with x hx
            exact notMem_support.1 fun h ↦ hx (subset_closure h)
          have hfd0 : fderiv ℝ ψ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
          simp [planarWirtingerDerivBar_eq_fderiv, hfd0]
        exact hcd.memLp_of_hasCompactSupport hcpt
      -- Split the integral of `(\bar∂ ψ) * w`.
      have hint1 : Integrable (fun z ↦ planarWirtingerDerivBar ψ z *
          (B (h_exp_mem.toLp h_exp) : ℂ → ℂ) z) volume :=
        hdψb_q.integrable_mul (Lp.memLp _)
      have hint2 : Integrable (fun z ↦ planarWirtingerDerivBar ψ z *
          (Complex.exp (s z) - 1)) volume :=
        hdψb_q.integrable_mul hexp_sub_mem
      have hsplit : ∫ z, planarWirtingerDerivBar ψ z * w z =
          (∫ z, planarWirtingerDerivBar ψ z * (B (h_exp_mem.toLp h_exp) : ℂ → ℂ) z) -
            ∫ z, planarWirtingerDerivBar ψ z * (Complex.exp (s z) - 1) := by
        rw [← integral_sub hint1 hint2]
        congr 1 with z; dsimp only [w]; ring
      rw [hsplit, sub_eq_zero]
      -- LHS = ∫ (∂ ψ) * (μ * exp s) by the Beurling adjoint identity.
      have hlhs : ∫ z, planarWirtingerDerivBar ψ z * (B (h_exp_mem.toLp h_exp) : ℂ → ℂ) z =
          ∫ z, planarWirtingerDeriv ψ z * h_exp z := by
        rw [integral_planarWirtingerDerivBar_mul_beurlingLp hp1 ENNReal.coe_ne_top hψ_cpt hψ_sm]
        refine integral_congr_ae ?_
        filter_upwards [h_exp_mem.coeFn_toLp] with z hz
        rw [hz]
      -- Compute both integrals via mollification `sn n → s`, showing both equal
      -- `-∫ z, ψ z * Complex.exp (s z) * σ z`.
      -- Better: pass `Continuous (fn n)` directly in a tiny local helper!
      have hlim_unif : ∀ (g : ℂ → ℂ) (_ : HasCompactSupport g) (_ : Continuous g)
          (fn : ℕ → ℂ → ℂ) (_ : ∀ n, Continuous (fn n)) (f : ℂ → ℂ) (_ : Continuous f),
          TendstoUniformly fn f atTop →
          Tendsto (fun n ↦ ∫ z, g z * fn n z) atTop (𝓝 (∫ z, g z * f z)) := by
        intro g hg_cpt hg_cont fn hfn_cont f hf_cont hunif
        obtain ⟨Mg, hMg⟩ := hg_cpt.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
        rw [Metric.tendstoUniformly_iff] at hunif
        rw [Metric.tendsto_nhds]
        intro ε hε
        let Cg : ℝ := (max Mg 0 + 1) * (volume (tsupport g)).toReal + 1
        have hCg_pos : 0 < Cg := by positivity
        filter_upwards [hunif (ε / Cg) (div_pos hε hCg_pos)] with n hn
        have hi1 : Integrable (fun z ↦ g z * fn n z) volume :=
          (hg_cont.mul (hfn_cont n)).integrable_of_hasCompactSupport hg_cpt.mul_right
        have hi2 : Integrable (fun z ↦ g z * f z) volume :=
          (hg_cont.mul hf_cont).integrable_of_hasCompactSupport hg_cpt.mul_right
        rw [dist_eq_norm, ← integral_sub hi1 hi2]
        have hle : ‖∫ z, (g z * fn n z - g z * f z)‖ ≤
            (max Mg 0 + 1) * (ε / Cg) * (volume (tsupport g)).toReal := by
          calc ‖∫ z, (g z * fn n z - g z * f z)‖
              ≤ ∫ z, ‖g z * fn n z - g z * f z‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ z, (tsupport g).indicator (fun _ ↦ (max Mg 0 + 1) * (ε / Cg)) z := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  ((integrableOn_const (hs := hg_cpt.isCompact.measure_lt_top.ne))
                    |>.integrable_indicator hg_cpt.isCompact.measurableSet)
                  (Eventually.of_forall fun z ↦ ?_)
                dsimp only
                by_cases hz : z ∈ tsupport g
                · rw [indicator_of_mem hz, ← mul_sub, norm_mul]
                  have hg_le : ‖g z‖ ≤ max Mg 0 + 1 := by
                    have := hMg z hz; linarith [le_max_left Mg 0]
                  have hd_le : ‖fn n z - f z‖ ≤ ε / Cg := by
                    simpa [dist_eq_norm, norm_sub_rev] using (hn z).le
                  exact mul_le_mul hg_le hd_le (norm_nonneg _) (by positivity)
                · have hg0 : g z = 0 := notMem_support.1 fun h ↦ hz (subset_closure h)
                  rw [indicator_of_notMem hz, hg0, zero_mul, zero_mul, sub_self, norm_zero]
            _ = (max Mg 0 + 1) * (ε / Cg) * (volume (tsupport g)).toReal := by
                rw [integral_indicator_const _ hg_cpt.isCompact.measurableSet, smul_eq_mul,
                  Measure.real, mul_comm]
        refine hle.trans_lt ?_
        have hlt : (max Mg 0 + 1) * (volume (tsupport g)).toReal < Cg := by dsimp [Cg]; linarith
        calc (max Mg 0 + 1) * (ε / Cg) * (volume (tsupport g)).toReal
            = (ε / Cg) * ((max Mg 0 + 1) * (volume (tsupport g)).toReal) := by ring
          _ < (ε / Cg) * Cg := mul_lt_mul_of_pos_left hlt (div_pos hε hCg_pos)
          _ = ε := div_mul_cancel₀ ε hCg_pos.ne'
      have hlim_Lp : ∀ (g : ℂ → ℂ) (_ : HasCompactSupport g) (_ : Continuous g)
          (fn : ℕ → ℂ → ℂ) (_ : ∀ n, Continuous (fn n)) (f : ℂ → ℂ) (_ : Continuous f),
          TendstoUniformly fn f atTop →
          ∀ (un : ℕ → ℂ → ℂ) (u : ℂ → ℂ), (∀ n, MemLp (un n) (p : ℝ≥0∞) volume) →
          MemLp u (p : ℝ≥0∞) volume →
          Tendsto (fun n ↦ eLpNorm (un n - u) (p : ℝ≥0∞) volume) atTop (𝓝 0) →
          Tendsto (fun n ↦ ∫ z, g z * fn n z * un n z) atTop (𝓝 (∫ z, g z * f z * u z)) := by
        intro g hg_cpt hg_cont fn hfn_cont f hf_cont hunif un u hun_mem hu_mem hun_lim
        have hgf_q : MemLp (fun z ↦ g z * f z) (ENNReal.conjExponent (p : ℝ≥0∞)) volume :=
          (hg_cont.mul hf_cont).memLp_of_hasCompactSupport hg_cpt.mul_right
        have hgf_n_q : ∀ n, MemLp (fun z ↦ g z * fn n z) (ENNReal.conjExponent (p : ℝ≥0∞)) volume :=
          fun n ↦ (hg_cont.mul (hfn_cont n)).memLp_of_hasCompactSupport hg_cpt.mul_right
        -- Bound `‖∫ g fn un - ∫ g f u‖ ≤ ‖g (fn - f)‖_q ‖un‖_p + ‖g f‖_q ‖un - u‖_p → 0`.
        have hdiff_q : Tendsto (fun n ↦ (eLpNorm (fun z ↦ g z * (fn n z - f z))
            (ENNReal.conjExponent (p : ℝ≥0∞)) volume).toReal) atTop (𝓝 0) := by
          have hq_ne0 : ENNReal.conjExponent (p : ℝ≥0∞) ≠ 0 :=
            (ENNReal.HolderConjugate.conjExponent hp1.le).symm.pos.ne'
          have hq_ne_top : ENNReal.conjExponent (p : ℝ≥0∞) ≠ ⊤ :=
            ((conjExponent_lt_two_of_two_lt hp2).trans (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
          obtain ⟨Mg, hMg⟩ := hg_cpt.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
          let Vq : ℝ := (volume (tsupport g) ^ (ENNReal.conjExponent (p : ℝ≥0∞))⁻¹.toReal).toReal
          rw [Metric.tendstoUniformly_iff] at hunif
          rw [Metric.tendsto_nhds]
          intro ε hε
          let Cq : ℝ := (max Mg 0 + 1) * Vq + 1
          have hCq_pos : 0 < Cq := by positivity
          filter_upwards [hunif (ε / Cq) (div_pos hε hCq_pos)] with n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
          have hle : eLpNorm (fun z ↦ g z * (fn n z - f z))
              (ENNReal.conjExponent (p : ℝ≥0∞)) volume ≤
              ENNReal.ofReal ((max Mg 0 + 1) * (ε / Cq)) *
                volume (tsupport g) ^ (ENNReal.conjExponent (p : ℝ≥0∞))⁻¹.toReal := by
            have hind : (tsupport g).indicator (fun z ↦ g z * (fn n z - f z)) =
                fun z ↦ g z * (fn n z - f z) :=
              indicator_eq_self.2 fun z hz ↦ subset_closure fun hg0 ↦ hz (by simp [hg0])
            rw [← hind, eLpNorm_indicator_eq_eLpNorm_restrict
              hg_cpt.isCompact.measurableSet.nullMeasurableSet]
            calc eLpNorm (fun z ↦ g z * (fn n z - f z)) (ENNReal.conjExponent (p : ℝ≥0∞))
                    (volume.restrict (tsupport g))
                ≤ eLpNorm (fun _ : ℂ ↦ (max Mg 0 + 1) * (ε / Cq))
                    (ENNReal.conjExponent (p : ℝ≥0∞)) (volume.restrict (tsupport g)) := by
                  refine eLpNorm_mono_ae_real
                    ((hg_cont.mul ((hfn_cont n).sub hf_cont)).aestronglyMeasurable.restrict) ?_
                  filter_upwards [ae_restrict_mem hg_cpt.isCompact.measurableSet] with z hz
                  rw [norm_mul]
                  have hg_le : ‖g z‖ ≤ max Mg 0 + 1 := by
                    have := hMg z hz; linarith [le_max_left Mg 0]
                  have hd_le : ‖fn n z - f z‖ ≤ ε / Cq := by
                    simpa [dist_eq_norm, norm_sub_rev] using (hn z).le
                  exact mul_le_mul hg_le hd_le (norm_nonneg _) (by positivity)
              _ = ENNReal.ofReal ((max Mg 0 + 1) * (ε / Cq)) *
                    volume (tsupport g) ^ (ENNReal.conjExponent (p : ℝ≥0∞))⁻¹.toReal := by
                  rw [eLpNorm_const' _ hq_ne0 hq_ne_top, Measure.restrict_apply_univ,
                    Real.eNorm_eq_ofReal (by positivity), one_div, ENNReal.toReal_inv]
          have hfin : ENNReal.ofReal ((max Mg 0 + 1) * (ε / Cq)) *
              volume (tsupport g) ^ (ENNReal.conjExponent (p : ℝ≥0∞))⁻¹.toReal ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
                hg_cpt.isCompact.measure_lt_top.ne)
          have hr := ENNReal.toReal_mono hfin hle
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr
          refine hr.trans_lt ?_
          have hlt : (max Mg 0 + 1) * Vq < Cq := by dsimp [Cq]; linarith
          calc (max Mg 0 + 1) * (ε / Cq) * Vq = (ε / Cq) * ((max Mg 0 + 1) * Vq) := by ring
            _ < (ε / Cq) * Cq := mul_lt_mul_of_pos_left hlt (div_pos hε hCq_pos)
            _ = ε := div_mul_cancel₀ ε hCq_pos.ne'
        have hun_real : Tendsto (fun n ↦ (eLpNorm (un n - u) (p : ℝ≥0∞) volume).toReal)
            atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.toReal_zero] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hun_lim
        have hun_bdd : ∀ᶠ n in atTop,
            (eLpNorm (un n) (p : ℝ≥0∞) volume).toReal ≤
              (eLpNorm u (p : ℝ≥0∞) volume).toReal + 1 := by
          filter_upwards [hun_real.eventually (gt_mem_nhds one_pos)] with n hn
          have htri : eLpNorm (un n) (p : ℝ≥0∞) volume ≤
              eLpNorm (un n - u) (p : ℝ≥0∞) volume + eLpNorm u (p : ℝ≥0∞) volume := by
            have : un n = (un n - u) + u := by funext z; simp
            conv_lhs => rw [this]
            exact eLpNorm_add_le hp1.le
          have hfin : eLpNorm (un n - u) (p : ℝ≥0∞) volume + eLpNorm u (p : ℝ≥0∞) volume ≠ ⊤ :=
            ENNReal.add_ne_top.2 ⟨((hun_mem n).sub hu_mem).eLpNorm_lt_top.ne,
              hu_mem.eLpNorm_lt_top.ne⟩
          have hr := ENNReal.toReal_mono hfin htri
          rw [ENNReal.toReal_add ((hun_mem n).sub hu_mem).eLpNorm_lt_top.ne
            hu_mem.eLpNorm_lt_top.ne] at hr
          linarith
        have hzero : Tendsto (fun n ↦
            (eLpNorm (fun z ↦ g z * (fn n z - f z))
                (ENNReal.conjExponent (p : ℝ≥0∞)) volume).toReal *
              ((eLpNorm u (p : ℝ≥0∞) volume).toReal + 1) +
            (eLpNorm (fun z ↦ g z * f z) (ENNReal.conjExponent (p : ℝ≥0∞)) volume).toReal *
              (eLpNorm (un n - u) (p : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
          simpa using (hdiff_q.mul_const _).add (tendsto_const_nhds.mul hun_real)
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hun_bdd, hzero.eventually (gt_mem_nhds hε)] with n hbdd hlt
        rw [dist_eq_norm]
        have hgf_diff_q : MemLp (fun z ↦ g z * (fn n z - f z))
            (ENNReal.conjExponent (p : ℝ≥0∞)) volume :=
          ((hgf_n_q n).sub hgf_q).ae_eq (Eventually.of_forall fun z ↦ by
            simp only [Pi.sub_apply]; ring)
        have hi1 : Integrable (fun z ↦ g z * fn n z * un n z) volume :=
          (hgf_n_q n).integrable_mul (hun_mem n)
        have hi2 : Integrable (fun z ↦ g z * f z * u z) volume :=
          hgf_q.integrable_mul hu_mem
        have hi_a : Integrable (fun z ↦ (g z * (fn n z - f z)) * un n z) volume :=
          hgf_diff_q.integrable_mul (hun_mem n)
        have hi_b : Integrable (fun z ↦ (g z * f z) * (un n z - u z)) volume :=
          hgf_q.integrable_mul ((hun_mem n).sub hu_mem)
        have heq_sub : (∫ z, g z * fn n z * un n z) - ∫ z, g z * f z * u z =
            (∫ z, (g z * (fn n z - f z)) * un n z) + ∫ z, (g z * f z) * (un n z - u z) := by
          rw [← integral_sub hi1 hi2, ← integral_add hi_a hi_b]
          congr 1 with z; ring
        rw [heq_sub]
        have hb1 := norm_integral_mul_le_eLpNorm_mul_eLpNorm hgf_diff_q (hun_mem n)
        have hb2 := norm_integral_mul_le_eLpNorm_mul_eLpNorm hgf_q ((hun_mem n).sub hu_mem)
        have hb1' : ‖∫ z, (g z * (fn n z - f z)) * un n z‖ ≤
            (eLpNorm (fun z ↦ g z * (fn n z - f z))
              (ENNReal.conjExponent (p : ℝ≥0∞)) volume).toReal *
              ((eLpNorm u (p : ℝ≥0∞) volume).toReal + 1) :=
          hb1.trans (mul_le_mul_of_nonneg_left hbdd ENNReal.toReal_nonneg)
        exact ((norm_add_le _ _).trans (add_le_add hb1' hb2)).trans_lt hlt
      -- Now evaluate RHS = ∫ (\bar∂ ψ) * (exp s - 1) = -∫ ψ * exp s * σ.
      have hrhs : ∫ z, planarWirtingerDerivBar ψ z * (Complex.exp (s z) - 1) =
          -∫ z, ψ z * Complex.exp (s z) * σ z := by
        have hconst0 : ∫ z, planarWirtingerDerivBar ψ z * (1 : ℂ) = 0 := by
          have h := integral_planarWirtingerDerivBar_mul_eq_neg hψ_cpt (hψ_sm.of_le (by simp))
            (contDiff_const (c := (1 : ℂ)))
          have hd0 : planarWirtingerDerivBar (fun _ : ℂ ↦ (1 : ℂ)) = 0 := by
            funext z; simp [planarWirtingerDerivBar_eq_fderiv, fderiv_const_apply]
          simpa [hd0] using h
        have hdψb_cont : Continuous (planarWirtingerDerivBar ψ) := by
          rw [show planarWirtingerDerivBar ψ = fun z ↦ (2 : ℂ)⁻¹ *
            (fderiv ℝ ψ z 1 + I * fderiv ℝ ψ z I) from
            funext (planarWirtingerDerivBar_eq_fderiv ψ)]
          have hfd := hψ_sm.continuous_fderiv (by simp)
          fun_prop
        have hdψb_cpt : HasCompactSupport (planarWirtingerDerivBar ψ) := by
          refine HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact fun z hz ↦ ?_
          by_contra hnot; apply hz
          have hev : ψ =ᶠ[𝓝 z] 0 := by
            filter_upwards [hψ_cpt.isClosed.isOpen_compl.mem_nhds hnot] with x hx
            exact notMem_support.1 fun h ↦ hx (subset_closure h)
          have hfd0 : fderiv ℝ ψ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
          simp [planarWirtingerDerivBar_eq_fderiv, hfd0]
        have hsub1 : ∫ z, planarWirtingerDerivBar ψ z * (Complex.exp (s z) - 1) =
            ∫ z, planarWirtingerDerivBar ψ z * Complex.exp (s z) := by
          have hi_a : Integrable (fun z ↦ planarWirtingerDerivBar ψ z * Complex.exp (s z)) volume :=
            (hdψb_cont.mul (Complex.continuous_exp.comp hs_cont)).integrable_of_hasCompactSupport
              hdψb_cpt.mul_right
          have hi_b : Integrable (fun z ↦ planarWirtingerDerivBar ψ z * (1 : ℂ)) volume :=
            (hdψb_cont.mul continuous_const).integrable_of_hasCompactSupport hdψb_cpt.mul_right
          calc ∫ z, planarWirtingerDerivBar ψ z * (Complex.exp (s z) - 1)
              = ∫ z, (planarWirtingerDerivBar ψ z * Complex.exp (s z) -
                  planarWirtingerDerivBar ψ z * 1) := by congr 1 with z; ring
            _ = (∫ z, planarWirtingerDerivBar ψ z * Complex.exp (s z)) -
                  ∫ z, planarWirtingerDerivBar ψ z * 1 := integral_sub hi_a hi_b
            _ = ∫ z, planarWirtingerDerivBar ψ z * Complex.exp (s z) := by rw [hconst0, sub_zero]
        rw [hsub1]
        have ht1 := hlim_unif (planarWirtingerDerivBar ψ) hdψb_cpt hdψb_cont
          (fun n z ↦ Complex.exp (sn n z))
          (fun n ↦ Complex.continuous_exp.comp (hsn_sm n).continuous)
          (fun z ↦ Complex.exp (s z)) (Complex.continuous_exp.comp hs_cont) hsn_exp_unif
        have ht2 : Tendsto (fun n ↦ -∫ z, ψ z * Complex.exp (sn n z) * σn n z) atTop
            (𝓝 (-∫ z, ψ z * Complex.exp (s z) * σ z)) :=
          (hlim_Lp ψ hψ_cpt hψ_sm.continuous (fun n z ↦ Complex.exp (sn n z))
            (fun n ↦ Complex.continuous_exp.comp (hsn_sm n).continuous)
            (fun z ↦ Complex.exp (s z)) (Complex.continuous_exp.comp hs_cont)
            hsn_exp_unif σn σ hσn_mem hσ_mem hσn_lim).neg
        have heq_n : ∀ n, ∫ z, planarWirtingerDerivBar ψ z * Complex.exp (sn n z) =
            -∫ z, ψ z * Complex.exp (sn n z) * σn n z := by
          intro n
          have hexp_cd : ContDiff ℝ 1 (fun z ↦ Complex.exp (sn n z)) :=
            ((Complex.contDiff_exp : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).comp
              ((hsn_sm n).of_le (by simp))
          have hsn_dbar : planarWirtingerDerivBar (sn n) = σn n :=
            funext ((hσn_cpt n).conjWirtingerDeriv_cauchyTransform ((hσn_sm n).of_le (by simp)))
          rw [integral_planarWirtingerDerivBar_mul_eq_neg hψ_cpt (hψ_sm.of_le (by simp)) hexp_cd]
          congr 1; congr 1 with z
          rw [planarWirtingerDerivBar_exp_comp ((hsn_sm n).differentiable (by simp) z),
            congrFun hsn_dbar z]
          ring
        exact tendsto_nhds_unique ht1 (ht2.congr fun n ↦ (heq_n n).symm)
      -- Evaluate LHS = ∫ (∂ ψ) * (μ * exp s) = -∫ ψ * exp s * σ.
      have hlhs2 : ∫ z, planarWirtingerDeriv ψ z * h_exp z =
          -∫ z, ψ z * Complex.exp (s z) * σ z := by
        have hdψ_cont : Continuous (planarWirtingerDeriv ψ) := by
          rw [show planarWirtingerDeriv ψ = fun z ↦ (2 : ℂ)⁻¹ *
            (fderiv ℝ ψ z 1 - I * fderiv ℝ ψ z I) from
            funext (planarWirtingerDeriv_eq_fderiv ψ)]
          have hfd := hψ_sm.continuous_fderiv (by simp)
          fun_prop
        have hdψ_cpt : HasCompactSupport (planarWirtingerDeriv ψ) := by
          refine HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact fun z hz ↦ ?_
          by_contra hnot; apply hz
          have hev : ψ =ᶠ[𝓝 z] 0 := by
            filter_upwards [hψ_cpt.isClosed.isOpen_compl.mem_nhds hnot] with x hx
            exact notMem_support.1 fun h ↦ hx (subset_closure h)
          have hfd0 : fderiv ℝ ψ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
          simp [planarWirtingerDeriv_eq_fderiv, hfd0]
        have ht1 : Tendsto (fun n ↦ ∫ z, (planarWirtingerDeriv ψ z * μ z) *
            Complex.exp (sn n z)) atTop
            (𝓝 (∫ z, (planarWirtingerDeriv ψ z * μ z) * Complex.exp (s z))) :=
          hlim_unif (fun z ↦ planarWirtingerDeriv ψ z * μ z) hdψ_cpt.mul_right
            (hdψ_cont.mul hμ_sm.continuous) (fun n z ↦ Complex.exp (sn n z))
            (fun n ↦ Complex.continuous_exp.comp (hsn_sm n).continuous)
            (fun z ↦ Complex.exp (s z)) (Complex.continuous_exp.comp hs_cont) hsn_exp_unif
        have hdu_sn : ∀ n, (fun z ↦ planarWirtingerDeriv (sn n) z) =ᵐ[volume]
            (B ((hσn_mem n).toLp (σn n)) : ℂ → ℂ) := fun n ↦
          (hσn_cpt n).wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp (hσn_sm n)
            hp1 ENNReal.coe_ne_top
        have hdu_sn_mem : ∀ n, MemLp (planarWirtingerDeriv (sn n)) (p : ℝ≥0∞) volume := fun n ↦
          (Lp.memLp _).ae_eq (hdu_sn n).symm
        have hBsn_lim : Tendsto (fun n ↦ eLpNorm
            (fun z ↦ planarWirtingerDeriv (sn n) z - (B (hσ_mem.toLp σ) : ℂ → ℂ) z)
            (p : ℝ≥0∞) volume) atTop (𝓝 0) := by
          have hBLp : Tendsto (fun n ↦ B ((hσn_mem n).toLp (σn n))) atTop
              (𝓝 (B (hσ_mem.toLp σ))) := (B.continuous.tendsto _).comp hσn_Lp
          rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hBLp
          refine hBLp.congr fun n ↦ eLpNorm_congr_ae ?_
          filter_upwards [hdu_sn n] with z hz
          rw [Pi.sub_apply, hz]
        have ht2a : Tendsto (fun n ↦ ∫ z, (ψ z * dμ z) * Complex.exp (sn n z)) atTop
            (𝓝 (∫ z, (ψ z * dμ z) * Complex.exp (s z))) :=
          hlim_unif (fun z ↦ ψ z * dμ z) hψ_cpt.mul_right (hψ_sm.continuous.mul hdμ_cont)
            (fun n z ↦ Complex.exp (sn n z))
            (fun n ↦ Complex.continuous_exp.comp (hsn_sm n).continuous)
            (fun z ↦ Complex.exp (s z)) (Complex.continuous_exp.comp hs_cont) hsn_exp_unif
        have ht2b : Tendsto (fun n ↦ ∫ z, (ψ z * μ z) * Complex.exp (sn n z) *
              planarWirtingerDeriv (sn n) z) atTop
            (𝓝 (∫ z, (ψ z * μ z) * Complex.exp (s z) * (B (hσ_mem.toLp σ) : ℂ → ℂ) z)) :=
          hlim_Lp (fun z ↦ ψ z * μ z) hψ_cpt.mul_right (hψ_sm.continuous.mul hμ_sm.continuous)
            (fun n z ↦ Complex.exp (sn n z))
            (fun n ↦ Complex.continuous_exp.comp (hsn_sm n).continuous)
            (fun z ↦ Complex.exp (s z)) (Complex.continuous_exp.comp hs_cont) hsn_exp_unif
            (fun n ↦ planarWirtingerDeriv (sn n)) (B (hσ_mem.toLp σ) : ℂ → ℂ)
            hdu_sn_mem (Lp.memLp _) hBsn_lim
        have heq_n : ∀ n, ∫ z, (planarWirtingerDeriv ψ z * μ z) * Complex.exp (sn n z) =
            -((∫ z, (ψ z * dμ z) * Complex.exp (sn n z)) +
              ∫ z, (ψ z * μ z) * Complex.exp (sn n z) * planarWirtingerDeriv (sn n) z) := by
          intro n
          have hμe_cd : ContDiff ℝ 1 (fun z ↦ μ z * Complex.exp (sn n z)) :=
            (hμ_sm.of_le (by simp)).mul
              (((Complex.contDiff_exp : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).comp
                ((hsn_sm n).of_le (by simp)))
          have hibp := integral_planarWirtingerDeriv_mul_eq_neg hψ_cpt (hψ_sm.of_le (by simp))
            hμe_cd
          have hl : ∫ z, (planarWirtingerDeriv ψ z * μ z) * Complex.exp (sn n z) =
              ∫ z, planarWirtingerDeriv ψ z * (μ z * Complex.exp (sn n z)) := by
            congr 1 with z; ring
          rw [hl, hibp]
          congr 1
          have hi1 : Integrable (fun z ↦ (ψ z * dμ z) * Complex.exp (sn n z)) volume :=
            ((hψ_sm.continuous.mul hdμ_cont).mul
              (Complex.continuous_exp.comp (hsn_sm n).continuous)).integrable_of_hasCompactSupport
              hψ_cpt.mul_right.mul_right
          have hdu_cont : Continuous (planarWirtingerDeriv (sn n)) := by
            rw [show planarWirtingerDeriv (sn n) = fun z ↦ (2 : ℂ)⁻¹ *
              (fderiv ℝ (sn n) z 1 - I * fderiv ℝ (sn n) z I) from
              funext (planarWirtingerDeriv_eq_fderiv (sn n))]
            have hfd := (hsn_sm n).continuous_fderiv (by simp)
            fun_prop
          have hi2 : Integrable (fun z ↦ (ψ z * μ z) * Complex.exp (sn n z) *
              planarWirtingerDeriv (sn n) z) volume :=
            (((hψ_sm.continuous.mul hμ_sm.continuous).mul
              (Complex.continuous_exp.comp (hsn_sm n).continuous)).mul
                hdu_cont).integrable_of_hasCompactSupport
              hψ_cpt.mul_right.mul_right.mul_right
          rw [← integral_add hi1 hi2]
          congr 1 with z
          have hde : DifferentiableAt ℝ (fun w ↦ Complex.exp (sn n w)) z :=
            ((Complex.differentiable_exp : Differentiable ℂ Complex.exp) (sn n z)).restrictScalars
              ℝ |>.comp z ((hsn_sm n).differentiable (by simp) z)
          rw [planarWirtingerDeriv_mul (hμ_sm.differentiable (by simp) z) hde,
            planarWirtingerDeriv_exp_comp ((hsn_sm n).differentiable (by simp) z)]
          dsimp only [dμ]
          ring
        have hcomb : -((∫ z, (ψ z * dμ z) * Complex.exp (s z)) +
            ∫ z, (ψ z * μ z) * Complex.exp (s z) * (B (hσ_mem.toLp σ) : ℂ → ℂ) z) =
            -∫ z, ψ z * Complex.exp (s z) * σ z := by
          congr 1
          have hi1 : Integrable (fun z ↦ (ψ z * dμ z) * Complex.exp (s z)) volume :=
            ((hψ_sm.continuous.mul hdμ_cont).mul
              (Complex.continuous_exp.comp hs_cont)).integrable_of_hasCompactSupport
              hψ_cpt.mul_right.mul_right
          have hi2 : Integrable (fun z ↦ (ψ z * μ z) * Complex.exp (s z) *
              (B (hσ_mem.toLp σ) : ℂ → ℂ) z) volume :=
            (((hψ_sm.continuous.mul hμ_sm.continuous).mul
              (Complex.continuous_exp.comp hs_cont)).memLp_of_hasCompactSupport
              (p := ENNReal.conjExponent (p : ℝ≥0∞))
              hψ_cpt.mul_right.mul_right).integrable_mul (Lp.memLp _)
          rw [← integral_add hi1 hi2]
          refine integral_congr_ae ?_
          filter_upwards [hσ_eq] with z hz
          rw [hz]; ring
        have hlim_eq := tendsto_nhds_unique ht1
          (((ht2a.add ht2b).neg).congr fun n ↦ (heq_n n).symm)
        calc ∫ z, planarWirtingerDeriv ψ z * h_exp z
            = ∫ z, (planarWirtingerDeriv ψ z * μ z) * Complex.exp (s z) := by
              congr 1 with z; dsimp [h_exp]; ring
          _ = -∫ z, ψ z * Complex.exp (s z) * σ z := hlim_eq.trans hcomb
      rw [hlhs, hlhs2, hrhs]
    obtain ⟨E, hE_diff, hwE⟩ := hweak.exists_differentiableOn_ae_eq
    have hE_entire : Differentiable ℂ E := differentiableOn_univ.1 hE_diff
    have hwE' : w =ᵐ[volume] E := by simpa using hwE
    have hE_Lp : MemLp E (p : ℝ≥0∞) volume := hw_mem.ae_eq hwE'
    have hE0 := differentiable_eq_zero_of_memLp hp1.le ENNReal.coe_ne_top hE_entire hE_Lp
    filter_upwards [hwE'] with z hz
    have : w z = 0 := hz.trans (hE0 z)
    exact sub_eq_zero.1 this
  -- Step 4: Identify `beltramiDensity μ =ᵐ μ * exp s` via Neumann uniqueness.
  have hd_eq : beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr =ᵐ[volume] h_exp := by
    have hres : h_exp_mem.toLp h_exp - mulBeltramiCLM hμ (B (h_exp_mem.toLp h_exp)) =
        (memLp_of_isGlobalBeltramiCoeff_support (p := (p : ℝ≥0∞)) hμ hsupp).toLp μ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (h_exp_mem.toLp h_exp)
          (mulBeltramiCLM hμ (B (h_exp_mem.toLp h_exp))),
        h_exp_mem.coeFn_toLp, coeFn_mulBeltramiCLM hμ (B (h_exp_mem.toLp h_exp)),
        hB_exp, (memLp_of_isGlobalBeltramiCoeff_support (p := (p : ℝ≥0∞)) hμ hsupp).coeFn_toLp]
        with z h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, h5]
      dsimp only [h_exp]
      ring
    have hinv_eq : h_exp_mem.toLp h_exp = beltramiNeumannInv hp1 ENNReal.coe_ne_top hμ hcontr
        ((memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).toLp μ) := by
      rw [← hres, beltramiNeumannInv_comp_one_sub]
    refine (beltramiDensity_ae_eq hp1 ENNReal.coe_ne_top hμ hsupp hcontr).trans ?_
    rw [← hinv_eq]
    exact h_exp_mem.coeFn_toLp
  -- Step 5: Upgrade weak Fréchet derivative of `F^μ` to classical `C¹`.
  let F := principalBeltramiMap hp1 ENNReal.coe_ne_top hμ hsupp hcontr
  have hF_cont : Continuous F :=
    continuous_id.add (continuous_cauchyTransform_of_memLp hp2 hR
      (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
      (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr))
  have hD_cont : Continuous (fun z ↦ wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z))) :=
    continuous_wirtingerCLM (Complex.continuous_exp.comp hs_cont)
      (hμ_sm.continuous.mul (Complex.continuous_exp.comp hs_cont))
  have hF_weak : TauCeti.HasWeakFDerivOn volume ⊤ F
      (fun z ↦ wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z))) := by
    have hT_weak := hasWeakFDerivOn_cauchyTransform_of_memLp hp2 hR
      (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
      (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
    have hid_weak : TauCeti.HasWeakFDerivOn volume ⊤ (fun z : ℂ ↦ z)
        (fun _ ↦ ContinuousLinearMap.id ℝ ℂ) := by
      have h := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤)
        (u := fun z : ℂ ↦ z)
        (by
          have hf : fderiv ℝ (fun z : ℂ ↦ z) = fun _ ↦ ContinuousLinearMap.id ℝ ℂ := by
            funext z; exact fderiv_fun_id
          rw [hf]
          exact continuous_const.locallyIntegrable.locallyIntegrableOn _)
        (fun _ _ ↦ differentiableAt_id)
      refine h.congr_ae_deriv (Eventually.of_forall fun _ ↦ fderiv_fun_id)
    have hsum := hid_weak.add hT_weak
    have htoLp_eq : (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr).toLp
        (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr) = h_exp_mem.toLp h_exp :=
      Lp.ext ((memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr).coeFn_toLp.trans
        (hd_eq.trans h_exp_mem.coeFn_toLp.symm))
    refine hsum.congr_ae_deriv ?_
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hd_eq, hB_exp] with z hdz hBz
    rw [Pi.add_apply, htoLp_eq, hdz, hBz]
    ext v
    simp only [add_apply, ContinuousLinearMap.id_apply, wirtingerCLM_apply, h_exp]
    ring
  have hF_cd : ContDiff ℝ 1 F := by
    have h := hF_weak.contDiffOn_succ hF_cont.continuousOn (n := 0)
      (contDiffOn_zero.2 hD_cont.continuousOn)
    simpa using contDiffOn_univ.1 h
  refine ⟨s, hs_cont, hs_lim, hF_cd, fun z ↦ ?_, hd_eq⟩
  exact hF_weak.hasFDerivAt_of_continuousOn hF_cont.continuousOn hD_cont.continuousOn (mem_univ z)

/-- A continuous function whose norm is bounded by `k` almost everywhere satisfies `‖μ z‖ ≤ k`
at every point. -/
theorem norm_le_of_continuous_of_ae_norm_le {k : ℝ} {μ : ℂ → ℂ} (hcont : Continuous μ)
    (hae : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (z : ℂ) : ‖μ z‖ ≤ k := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {w : ℂ | k < ‖μ w‖} := isOpen_lt continuous_const hcont.norm
  have hpos : 0 < volume {w : ℂ | k < ‖μ w‖} := hopen.measure_pos volume ⟨z, hlt⟩
  have hzero : volume {w : ℂ | k < ‖μ w‖} = 0 := by
    have hset : {w : ℂ | k < ‖μ w‖} = {w : ℂ | ¬‖μ w‖ ≤ k} := by ext w; simp [not_le]
    rw [hset]
    exact ae_iff.1 hae
  exact hpos.ne' hzero

/-- **Global `C¹` diffeomorphism for smooth compactly supported `μ`**: the principal Beltrami map
`F^μ` is a global homeomorphism `ℂ ≃ₜ ℂ` with `C¹` inverse `g = (F^μ)⁻¹` and explicit Wirtinger
derivatives. -/
theorem smooth_principalBeltramiMap_exists_homeomorph {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hμ : IsGlobalBeltramiCoeff k μ) (hμ_sm : ContDiff ℝ ∞ μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ (e : ℂ ≃ₜ ℂ) (s : ℂ → ℂ),
      (∀ z, e z = principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        hμ hsupp hcontr z) ∧
      Continuous s ∧ Tendsto s (cobounded ℂ) (𝓝 0) ∧
      ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      (∀ z, HasFDerivAt e (wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z))) z) ∧
      (∀ w, HasFDerivAt e.symm
        (wirtingerCLM
          (conj (Complex.exp (s (e.symm w))) /
            (((1 - ‖μ (e.symm w)‖ ^ 2) * ‖Complex.exp (s (e.symm w))‖ ^ 2 : ℝ) : ℂ))
          (-(μ (e.symm w) * Complex.exp (s (e.symm w))) /
            (((1 - ‖μ (e.symm w)‖ ^ 2) * ‖Complex.exp (s (e.symm w))‖ ^ 2 : ℝ) : ℂ))) w) := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  obtain ⟨s, hs_cont, hs_lim, hF_cd, hF_deriv, _⟩ :=
    smooth_principalBeltramiMap_exists_deriv hp2 hR hμ hμ_sm hsupp hcontr
  let F := principalBeltramiMap hp1 ENNReal.coe_ne_top hμ hsupp hcontr
  have hμ_lt1 : ∀ z, ‖μ z‖ < 1 := fun z ↦
    (norm_le_of_continuous_of_ae_norm_le hμ_sm.continuous hμ.ae_norm_le z).trans_lt
      hμ.isBeltramiCoeff.lt_one
  let L : ℂ → (ℂ ≃L[ℝ] ℂ) := fun z ↦ wirtingerCLE (Complex.exp (s z)) (μ z)
    (Complex.exp_ne_zero _) (hμ_lt1 z)
  have hF_derivL : ∀ z, HasFDerivAt F (L z : ℂ →L[ℝ] ℂ) z := fun z ↦ by
    simpa [L, F] using hF_deriv z
  have hloc : IsLocalHomeomorphOn F (F ⁻¹' univ) := by
    intro z _
    let φ := hF_cd.contDiffAt.toOpenPartialHomeomorph F (hF_derivL z) one_ne_zero
    exact ⟨φ, hF_cd.contDiffAt.mem_toOpenPartialHomeomorph_source (hF_derivL z) one_ne_zero, rfl⟩
  -- Properness from `‖F z - z‖ ≤ M`.
  obtain ⟨M, _, hM⟩ := exists_sup_bound_cauchyTransform hp2 hR
  let M₀ : ℝ := M * (eLpNorm (beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
    (p : ℝ≥0∞) volume).toReal
  have hF_sub : ∀ z, ‖F z - z‖ ≤ M₀ := fun z ↦ by
    have h := hM _ (memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
      (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z
    simpa [F, principalBeltramiMap_apply] using h
  have hproper : ∀ K ⊆ (univ : Set ℂ), IsCompact K → IsCompact (F ⁻¹' K) := by
    intro K _ hK
    obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine (isCompact_closedBall (0 : ℂ) (RK + M₀)).of_isClosed_subset
      (hK.isClosed.preimage hF_cd.continuous) fun z hz ↦ ?_
    rw [mem_closedBall, dist_zero_right]
    have hFz : ‖F z‖ ≤ RK := by simpa [mem_closedBall, dist_zero_right] using hRK hz
    have htri : ‖z‖ ≤ ‖F z‖ + ‖F z - z‖ := by
      have := norm_sub_le (F z) (F z - z)
      simpa using this
    linarith [hF_sub z]
  have hcov : IsCoveringMap F :=
    isCoveringMap_iff_isCoveringMapOn_univ.2
      (IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ hloc hproper)
  have hbij : Function.Bijective F :=
    ⟨@IsCoveringMap.injective _ _ _ _ _ _ (SimplyConnectedSpace.ofContractible ℂ) hcov,
      hcov.surjective⟩
  let e : ℂ ≃ₜ ℂ :=
    { toEquiv := Equiv.ofBijective F hbij
      continuous_toFun := hF_cd.continuous
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        have hpre : (Equiv.ofBijective F hbij).symm ⁻¹' U = F '' U := by
          ext w
          constructor
          · intro hw
            exact ⟨(Equiv.ofBijective F hbij).symm w, hw,
              (Equiv.ofBijective F hbij).apply_symm_apply w⟩
          · rintro ⟨z, hz, rfl⟩
            change (Equiv.ofBijective F hbij).symm (Equiv.ofBijective F hbij z) ∈ U
            rwa [Equiv.symm_apply_apply]
        change IsOpen ((Equiv.ofBijective F hbij).symm ⁻¹' U)
        rw [hpre]
        exact hcov.isOpenMap U hU }
  have he_apply : ∀ z, e z = F z := fun _ ↦ rfl
  have hsymm_cd : ContDiff ℝ 1 e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro w
    set z := e.symm w
    have hstrict := hF_cd.contDiffAt.hasStrictFDerivAt (hF_derivL z) one_ne_zero
    have hev : ∀ᶠ y in 𝓝 (F z), e.symm y = hstrict.localInverse F (L z) z y :=
      hstrict.localInverse_unique (Eventually.of_forall fun x ↦ e.symm_apply_apply x)
    have hcd_loc : ContDiffAt ℝ 1 (hstrict.localInverse F (L z) z) (F z) :=
      hF_cd.contDiffAt.to_localInverse (hF_derivL z) one_ne_zero
    have hFz : F z = w := e.apply_symm_apply w
    rw [← hFz]
    exact hcd_loc.congr_of_eventuallyEq hev
  have hsymm_deriv : ∀ w, HasFDerivAt e.symm ((L (e.symm w)).symm : ℂ →L[ℝ] ℂ) w := by
    intro w
    set z := e.symm w
    have hstrict := hF_cd.contDiffAt.hasStrictFDerivAt (hF_derivL z) one_ne_zero
    have hd := (hstrict.to_local_left_inverse
      (Eventually.of_forall fun x ↦ e.symm_apply_apply x)).hasFDerivAt
    have hFz : principalBeltramiMap hp1 ENNReal.coe_ne_top hμ hsupp hcontr z = w :=
      e.apply_symm_apply w
    rwa [hFz] at hd
  exact ⟨e, s, he_apply, hs_cont, hs_lim, hF_cd, hsymm_cd, hF_deriv,
    fun w ↦ by simpa [L] using hsymm_deriv w⟩


end Complex.AhlforsBers
