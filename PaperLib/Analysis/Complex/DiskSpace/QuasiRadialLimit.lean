/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.QuasiHardy
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Radial Boundary Limits and Boundary Quasi-Norm on $H^p(\mathbb{D})$ ($0 < p < \infty$)

This module constructs Fatou radial boundary limits and the boundary $L^p(\mathbb{T})$ quasi-norm
representation for `Complex.DiskHardySpace p` across the full quasi-normed range $0 < p < \infty$,
under standard Lean axioms:

1. **Interior point bounds and Riesz square-root factorization ($0 < p < \infty$)**:
   `Complex.DiskHardySpace.norm_apply_le_pos`,
   `Complex.DiskHardySpace.norm_apply_le_two_div_pos`, and
   `Complex.DiskHardySpace.exists_riesz_sqrt_factorization_pos`, factoring any
   `f : DiskHardySpace p` as `f z = u₁ z * u₂ z` on `Metric.ball (0 : ℂ) 1` with
   `u₁, u₂ : DiskHardySpace (2 * p)` and `‖uᵢ‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)`.
2. **Canonical radial boundary limit `radialLimit`**:
   `Complex.DiskHardySpace.radialLimit`, Fatou almost-everywhere radial convergence
   `Complex.DiskHardySpace.ae_tendsto_radialLimit` (and real-angle form
   `Complex.DiskHardySpace.ae_tendsto_radialLimit_real`), $L^p(\mathbb{T})$ membership
   `Complex.DiskHardySpace.memLp_radialLimit`, and radial-slice $L^p$ convergence
   `Complex.DiskHardySpace.tendsto_integral_radialLimit_sub_rpow` and
   `Complex.DiskHardySpace.tendsto_eLpNorm_radialLimit_sub` via dyadic $2^k p \ge 1$ induction.
3. **Boundary integral quasi-norm representations ($0 < p < \infty$)**:
   `Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit`,
   `Complex.DiskHardySpace.norm_eq_integral_radialLimit_rpow`, and interval-integral formulas on
   `0..2 * Real.pi` and `(-Real.pi)..Real.pi`
   (`Complex.DiskHardySpace.norm_rpow_eq_intervalIntegral_radialLimit`,
   `Complex.DiskHardySpace.norm_eq_intervalIntegral_radialLimit_rpow`,
   `Complex.DiskHardySpace.norm_rpow_eq_intervalIntegral_neg_pi_pi_radialLimit`), together with
   compatibility with `boundaryLp` ($1 \le p$), `compUnitCircle`, and `powerSubOneOfPos`.

## Main declarations

* `Complex.DiskHardySpace.norm_apply_le_pos`,
  `Complex.DiskHardySpace.norm_apply_le_two_div_pos`,
  `Complex.DiskHardySpace.exists_riesz_sqrt_factorization_pos`
* `Complex.DiskHardySpace.radialLimit`, `Complex.DiskHardySpace.radialLimit_def`,
  `Complex.DiskHardySpace.radialLimit_apply`,
  `Complex.DiskHardySpace.radialLimit_ofPolydisc_zero`,
  `Complex.DiskHardySpace.radialLimit_zero`,
  `Complex.DiskHardySpace.radialLimit_eq_of_tendsto`
* `Complex.DiskHardySpace.ae_tendsto_radialLimit`,
  `Complex.DiskHardySpace.memLp_radialLimit`,
  `Complex.DiskHardySpace.integrable_norm_radialLimit_rpow`,
  `Complex.DiskHardySpace.tendsto_integral_radialLimit_sub_rpow`,
  `Complex.DiskHardySpace.tendsto_eLpNorm_radialLimit_sub`,
  `Complex.DiskHardySpace.radialLimit_ae_eq_boundaryLp`
* `Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit`,
  `Complex.DiskHardySpace.norm_eq_integral_radialLimit_rpow`,
  `Complex.DiskHardySpace.radialLimit_div_two_pi`,
  `Complex.DiskHardySpace.ae_tendsto_radialLimit_real`,
  `Complex.DiskHardySpace.intervalIntegrable_norm_radialLimit_rpow`,
  `Complex.DiskHardySpace.norm_rpow_eq_intervalIntegral_radialLimit`,
  `Complex.DiskHardySpace.norm_eq_intervalIntegral_radialLimit_rpow`,
  `Complex.DiskHardySpace.norm_rpow_eq_intervalIntegral_neg_pi_pi_radialLimit`,
  `Complex.DiskHardySpace.radialLimit_compUnitCircle_circleChar`,
  `Complex.DiskHardySpace.radialLimit_powerSubOneOfPos_of_ne_zero`

## References

* Iván Jiménez, Dragan Vukotić, *Non-normable spaces of analytic functions*, arXiv:2407.21212
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real

namespace Complex.DiskHardySpace

/-! ### Section 1: Interior Point Bounds and Riesz Square-Root Factorization ($0 < p < \infty$) -/

section RieszSqrtFactorizationPos

/-- Interior point evaluation bound on `DiskHardySpace p` for every `0 < p`:
`‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_pos {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f‖ := by
  have h := PolydiscHardy.norm_apply_le f.toPolydisc (mem_unitPolydisc_one_iff.mpr hz)
  simpa only [Fin.prod_univ_one, ← apply_eq_toPolydisc, ← norm_eq_toPolydisc] using h

/-- Simplified interior growth bound on `DiskHardySpace p` for every `0 < p`:
`‖f z‖ ≤ (2 / (1 - ‖z‖)) ^ (1 / p) * ‖f‖` for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_two_div_pos {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (2 / (1 - ‖z‖)) ^ (1 / p) * ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine (norm_apply_le_pos f hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  refine Real.rpow_le_rpow (div_nonneg (by positivity) (sub_pos.mpr hz1).le) ?_ (by positivity)
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hz1).le

private lemma volume_eq_unitCircleMeasure :
    (volume : Measure (AddCircle (1 : ℝ))) = unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [unitCircleMeasure_def]
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma circleChar_eq_toCircle (t : AddCircle (1 : ℝ)) :
    circleChar t = (AddCircle.toCircle t : ℂ) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [circleChar_def, AddCircle.fourier_apply, one_zsmul]

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]
  exact hr1

private lemma mul_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1

private lemma continuous_radialSlice {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * circleChar θ)) :=
  hg.comp_continuous (continuous_const.mul continuous_circleChar) (mul_circleChar_mem_ball hr0 hr1)

private lemma memLp_radialSlice {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) (q : ℝ≥0∞) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    MemLp (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * circleChar θ)) q unitCircleMeasure := by
  have hc := continuous_radialSlice hg hr0 hr1
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable M (Eventually.of_forall fun θ ↦ hM θ (mem_univ θ))

private lemma integrable_radialSlice_norm_rpow {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {q r : ℝ} (hq : 0 ≤ q) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Integrable (fun θ ↦ ‖g ((r : ℂ) * circleChar θ)‖ ^ q) unitCircleMeasure :=
  ((continuous_radialSlice hg hr0 hr1).norm.rpow_const fun _ ↦
    Or.inr hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_norm_rpow_of_memLp {q : ℝ} (hq : 0 < q) {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MemLp g (ENNReal.ofReal q) unitCircleMeasure) :
    Integrable (fun θ ↦ ‖g θ‖ ^ q) unitCircleMeasure := by
  have h := hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hq.le] at h

private lemma lintegral_enorm_rpow_eq_ofReal_integral {q : ℝ} (hq : 0 ≤ q)
    {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Integrable (fun θ ↦ ‖g θ‖ ^ q) unitCircleMeasure) :
    ∫⁻ θ, ‖g θ‖ₑ ^ q ∂unitCircleMeasure =
      ENNReal.ofReal (∫ θ, ‖g θ‖ ^ q ∂unitCircleMeasure) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]
  exact lintegral_congr fun θ ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hq]

private lemma eLpNorm_rpow_eq_integral_norm_rpow {q : ℝ} (hq : 0 < q)
    {g : AddCircle (1 : ℝ) → ℂ} (hg : MemLp g (ENNReal.ofReal q) unitCircleMeasure) :
    (eLpNorm g (ENNReal.ofReal q) unitCircleMeasure).toReal ^ q =
      ∫ θ, ‖g θ‖ ^ q ∂unitCircleMeasure := by
  have hi := integrable_norm_rpow_of_memLp hq hg
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable,
    eLpNorm', ENNReal.toReal_ofReal hq.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hq.ne', Real.rpow_one,
    lintegral_enorm_rpow_eq_ofReal_integral hq.le hi,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)]

private lemma tendsto_one_sub_div_add_two {a : ℝ} (ha : a < 1) :
    (∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1) ∧
    Tendsto (fun k : ℕ ↦ 1 - (1 - a) / ((k : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) := by
  have hmem : ∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1 := fun k ↦ by
    have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by
      linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    exact ⟨by linarith [div_lt_self (sub_pos.mpr ha) hgt1],
      by linarith [div_pos (sub_pos.mpr ha) (zero_lt_one.trans hgt1)]⟩
  refine ⟨hmem, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hmem k).2⟩⟩
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (1 - a))

/-- **Riesz square-root factorization for all $0 < p < \infty$**: every `f : DiskHardySpace p`
factors on `Metric.ball (0 : ℂ) 1` as `f z = u₁ z * u₂ z` for some
`u₁, u₂ : DiskHardySpace (2 * p)` satisfying `‖u₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)` and
`‖u₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)`. -/
theorem exists_riesz_sqrt_factorization_pos {p : ℝ} (hp : 0 < p) (f : DiskHardySpace p) :
    ∃ u₁ u₂ : DiskHardySpace (2 * p),
      ‖u₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧ ‖u₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = u₁ z * u₂ z := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : Fact (0 < p) := ⟨hp⟩
  let _ : Fact (0 < 2 * p) := ⟨by positivity⟩
  by_cases hzero : ∀ z ∈ ball (0 : ℂ) 1, f z = 0
  · refine ⟨ofPolydisc 0, ofPolydisc 0, ?_, ?_, fun z hz ↦ ?_⟩
    · rw [norm_ofPolydisc, PolydiscHardy.norm_zero]
      exact Real.rpow_nonneg (norm_nonneg f) _
    · rw [norm_ofPolydisc, PolydiscHardy.norm_zero]
      exact Real.rpow_nonneg (norm_nonneg f) _
    · rw [hzero z hz, ofPolydisc_apply, PolydiscHardy.zero_apply, zero_mul]
  · push Not at hzero
    obtain ⟨z₀, hz₀, hfz₀⟩ := hzero
    set μ := unitCircleMeasure
    obtain ⟨hρ_mem, hρ_tend1⟩ := tendsto_one_sub_div_add_two (mem_ball_zero_iff.mp hz₀)
    set ρ : ℕ → ℝ := fun n ↦ 1 - (1 - ‖z₀‖) / ((n : ℝ) + 2)
    have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ lt_of_le_of_lt (_root_.norm_nonneg z₀) (hρ_mem n).1
    have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
      have : ContractibleSpace (ball (0 : ℂ) 1) :=
        Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
      exact SimplyConnectedSpace.ofContractible _
    have hstep : ∀ n : ℕ, ∃ h₁ h₂ : DiskHardySpace (2 * p),
        ‖h₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧ ‖h₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧
        ∀ z ∈ ball (0 : ℂ) 1, f ((ρ n : ℂ) * z) = h₁ z * h₂ z := fun n ↦ by
      have hFn_bh :
          IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z : ℂ ↦ f ((ρ n : ℂ) * z)) :=
        isBoundedHolomorphicOn_iff.mpr ⟨f.differentiableOn.comp
          ((differentiable_const _).mul differentiable_id).differentiableOn
          (fun z hz ↦ mul_mem_ball (hρ_pos n).le (hρ_mem n).2 hz),
          (2 / (1 - ρ n)) ^ (1 / p) * ‖f‖,
          mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr (hρ_mem n).2).le) _)
            (norm_nonneg f), fun z hz ↦ by
          have hrz : ‖(ρ n : ℂ) * z‖ ≤ ρ n := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
            exact mul_le_of_le_one_right (hρ_pos n).le (mem_ball_zero_iff.mp hz).le
          have hmem := mul_mem_ball (hρ_pos n).le (hρ_mem n).2 hz
          exact (norm_apply_le_two_div_pos f hmem).trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (div_nonneg zero_le_two (sub_pos.mpr (mem_ball_zero_iff.mp hmem)).le)
              (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr (hρ_mem n).2) (by linarith))
              (by positivity)) (norm_nonneg f))⟩
      let Fn : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hFn_bh
      have hFn_ne : Fn ≠ 0 := fun h0 ↦ by
        have hw : z₀ / (ρ n : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
          exact (div_lt_one (hρ_pos n)).mpr (hρ_mem n).1
        have hev : Fn.val ⟨z₀ / (ρ n : ℂ), hw⟩ = 0 := by rw [h0]; rfl
        rw [coe_toHInftyBanachAlg_apply,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hρ_pos n).ne')] at hev
        exact hfz₀ hev
      obtain ⟨Bn, Gn, hBn_bl, hFn_eq, hGn_nz, _, -⟩ := exists_blaschke_mul_nonvanishing hFn_ne
      have hBn_diff := (isBoundedHolomorphicOn_bcfZeroExtend Bn).1
      have hGn_diff := (isBoundedHolomorphicOn_bcfZeroExtend Gn).1
      have hGn_mean : ∀ r ∈ Ico (0 : ℝ) 1,
          radialMean p (bcfZeroExtend Gn.val) r ≤ ‖f‖ ^ p := fun r hr ↦ by
        have hae_B := hBn_bl.isInnerElement.ae_tendsto_norm_radial_one
        have hae_G := fatouRadialLimitProperty Gn
        rw [volume_eq_unitCircleMeasure] at hae_B hae_G
        obtain ⟨hs_mem, hs_tend⟩ := tendsto_one_sub_div_add_two hr.2
        set sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - r) / ((k : ℝ) + 2)
        have hae_lim : ∀ᵐ t ∂μ, Tendsto (fun k ↦
            ‖bcfZeroExtend Gn.val ((sSeq k : ℂ) * circleChar t)‖ ^ p) atTop
            (𝓝 (‖f ((ρ n : ℂ) * circleChar t)‖ ^ p)) := by
          filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
          have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
          have hprod_lim := (htB.comp hs_tend).mul htG'
          rw [one_mul] at hprod_lim
          have hFn_cont : ContinuousAt (fun z : ℂ ↦ f ((ρ n : ℂ) * z))
              (AddCircle.toCircle t : ℂ) :=
            (f.continuousOn.continuousAt (isOpen_ball.mem_nhds (circleChar_eq_toCircle t ▸
              mul_circleChar_mem_ball (hρ_pos n).le (hρ_mem n).2 t))).comp
              (continuous_const.mul continuous_id).continuousAt
          have htF := (continuous_norm.tendsto _).comp
            ((hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt hFn_bh hFn_cont).comp
              hs_tend)
          have hprod' : Tendsto (fun k ↦
              ‖bcfZeroExtend Fn.val ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
              atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
            have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 :=
              circleChar_eq_toCircle t ▸
                mul_circleChar_mem_ball (hr.1.trans (hs_mem k).1.le) (hs_mem k).2 t
            dsimp only [Function.comp_def]
            rw [← norm_mul, bcfZeroExtend_of_mem Bn.val hm, bcfZeroExtend_of_mem Gn.val hm,
              bcfZeroExtend_of_mem Fn.val hm, hFn_eq]
            rfl
          have hLG_eq : ‖LG‖ = ‖f ((ρ n : ℂ) * circleChar t)‖ := by
            rw [circleChar_eq_toCircle]; exact tendsto_nhds_unique hprod' htF
          simpa [Function.comp_def, ← circleChar_eq_toCircle, hLG_eq] using
            ((Real.continuous_rpow_const hp.le).tendsto ‖LG‖).comp htG'
        have hdct : Tendsto (fun k ↦ radialMean p (bcfZeroExtend Gn.val) (sSeq k)) atTop
            (𝓝 (radialMean p f (ρ n))) := by
          simp only [radialMean_def]
          exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Gn‖ ^ p)
            (fun k ↦ (integrable_radialSlice_norm_rpow hGn_diff.continuousOn hp.le
              (hr.1.trans (hs_mem k).1.le) (hs_mem k).2).aestronglyMeasurable) (integrable_const _)
            (fun k ↦ Eventually.of_forall fun t ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
              exact Real.rpow_le_rpow (_root_.norm_nonneg _)
                (norm_bcfZeroExtend_le_norm Gn _) hp.le) hae_lim
        exact (ge_of_tendsto hdct (Eventually.of_forall fun k ↦
          radialMean_mono hp hGn_diff hr.1 (hs_mem k).1.le (hs_mem k).2)).trans
          (radialMean_le_norm_rpow_pos f ⟨(hρ_pos n).le, (hρ_mem n).2⟩)
      obtain ⟨g_sq, hg_sq_diff, hg_sq_eq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc
        isOpen_ball hGn_diff (by
          rintro ⟨z, hz, hz0⟩; rw [bcfZeroExtend_of_mem Gn.val hz] at hz0
          exact hGn_nz ⟨z, hz⟩ hz0) (two_ne_zero : (2 : ℕ) ≠ 0)
      have h_mean_sq : ∀ r ∈ Ico (0 : ℝ) 1,
          radialMean (2 * p) g_sq r ≤ ‖f‖ ^ p := fun r hr ↦ by
        have heq_mean : radialMean (2 * p) g_sq r = radialMean p (bcfZeroExtend Gn.val) r := by
          simp only [radialMean_def]; congr 1; funext θ
          rw [← hg_sq_eq (mul_circleChar_mem_ball hr.1 hr.2 θ), norm_pow, ← Real.rpow_natCast,
            ← Real.rpow_mul (_root_.norm_nonneg _), Nat.cast_ofNat]
        rw [heq_mean]; exact hGn_mean r hr
      have h_mean_Bsq : ∀ r ∈ Ico (0 : ℝ) 1,
          radialMean (2 * p) (fun z ↦ bcfZeroExtend Bn.val z * g_sq z) r ≤ ‖f‖ ^ p :=
        fun r hr ↦ by
          refine (integral_mono (integrable_radialSlice_norm_rpow
            (hBn_diff.mul hg_sq_diff).continuousOn (by positivity) hr.1 hr.2)
            (integrable_radialSlice_norm_rpow hg_sq_diff.continuousOn (by positivity) hr.1 hr.2)
            fun θ ↦ ?_).trans (h_mean_sq r hr)
          change ‖bcfZeroExtend Bn.val _ * g_sq _‖ ^ (2 * p) ≤ _; rw [norm_mul]
          exact Real.rpow_le_rpow (mul_nonneg (_root_.norm_nonneg _) (_root_.norm_nonneg _))
            (mul_le_of_le_one_left (_root_.norm_nonneg _)
              ((norm_bcfZeroExtend_le_norm Bn _).trans hBn_bl.isInnerElement.norm_le_one))
            (by positivity)
      have hmk_h : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
          (∀ r ∈ Ico (0 : ℝ) 1, radialMean (2 * p) g r ≤ ‖f‖ ^ p) →
          ∃ h : DiskHardySpace (2 * p),
            (∀ z ∈ ball (0 : ℂ) 1, h z = g z) ∧ ‖h‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) :=
        fun g hg hb ↦ by
          let h : DiskHardySpace (2 * p) := mkOfDifferentiableOn g hg ⟨‖f‖ ^ p, hb⟩
          have hv : ∀ z ∈ ball (0 : ℂ) 1, h z = g z :=
            fun z hz ↦ mkOfDifferentiableOn_apply_of_mem _ _ hz
          refine ⟨h, hv, norm_le_of_forall_radialMean_le_pos h
            (Real.rpow_nonneg (norm_nonneg f) _) fun r hr ↦ ?_⟩
          rw [← Real.rpow_mul (norm_nonneg f), show (1 / 2 : ℝ) * (2 * p) = p by ring]
          exact (by simp only [radialMean_def]; congr 1; funext θ
                    rw [hv _ (mul_circleChar_mem_ball hr.1 hr.2 θ)] :
            radialMean (2 * p) h r = radialMean (2 * p) g r) ▸ hb r hr
      obtain ⟨h₁, hh₁_val, hh₁_norm⟩ :=
        hmk_h (fun z ↦ bcfZeroExtend Bn.val z * g_sq z) (hBn_diff.mul hg_sq_diff) h_mean_Bsq
      obtain ⟨h₂, hh₂_val, hh₂_norm⟩ := hmk_h g_sq hg_sq_diff h_mean_sq
      refine ⟨h₁, h₂, hh₁_norm, hh₂_norm, fun z hz ↦ ?_⟩
      rw [hh₁_val z hz, hh₂_val z hz, mul_assoc, ← sq]
      change f ((ρ n : ℂ) * z) = bcfZeroExtend Bn.val z * (fun w ↦ g_sq w ^ 2) z
      rw [hg_sq_eq hz, bcfZeroExtend_of_mem Bn.val hz, bcfZeroExtend_of_mem Gn.val hz]
      have hmul : (Fn.val ⟨z, hz⟩ : ℂ) = Bn.val ⟨z, hz⟩ * Gn.val ⟨z, hz⟩ := by rw [hFn_eq]; rfl
      rw [← hmul, coe_toHInftyBanachAlg_apply]
    choose h₁ h₂ hh₁_norm hh₂_norm hh_prod using hstep
    have hlb : ∀ H : ℕ → DiskHardySpace (2 * p),
        (∀ n, ‖H n‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)) →
        TauCeti.IsLocallyBoundedOn (fun n z ↦ H n z) (ball (0 : ℂ) 1) := fun H hH ↦ by
      rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKc
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, fun _ _ h ↦ h.elim⟩
      · obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
        have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK hw₀)
        refine ⟨(2 / (1 - ‖w₀‖)) ^ (1 / (2 * p)) * ‖f‖ ^ (1 / 2 : ℝ), fun n z hz ↦ ?_⟩
        have hzw : ‖z‖ ≤ ‖w₀‖ := hmax hz
        exact (norm_apply_le_two_div_pos (H n) (hK hz)).trans (mul_le_mul (Real.rpow_le_rpow
          (div_nonneg zero_le_two (sub_pos.mpr (mem_ball_zero_iff.mp (hK hz))).le)
          (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr hw₀_lt) (by linarith))
          (by positivity)) (hH n) (norm_nonneg _)
          (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hw₀_lt).le) _))
    obtain ⟨φ₁, g₁, hφ₁, hg₁_diff, hg₁_lim⟩ :=
      TauCeti.montel isOpen_ball (fun n ↦ (h₁ n).differentiableOn) (hlb h₁ hh₁_norm)
    obtain ⟨φ₂, g₂, hφ₂, hg₂_diff, hg₂_lim⟩ := TauCeti.montel isOpen_ball
      (fun n ↦ (h₂ (φ₁ n)).differentiableOn) ((hlb h₂ hh₂_norm).comp φ₁)
    have hg₁_lim' : TendstoLocallyUniformlyOn (fun n ↦ ⇑(h₁ (φ₁ (φ₂ n)))) g₁ atTop
        (ball (0 : ℂ) 1) := fun u hu x hx ↦
      let ⟨t, ht, hev⟩ := hg₁_lim u hu x hx; ⟨t, ht, hφ₂.tendsto_atTop.eventually hev⟩
    have hmk_lim : ∀ (H : ℕ → DiskHardySpace (2 * p)) (g : ℂ → ℂ),
        (∀ n, ‖H n‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)) →
        DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
        TendstoLocallyUniformlyOn (fun n ↦ ⇑(H n)) g atTop (ball (0 : ℂ) 1) →
        ∃ u : DiskHardySpace (2 * p),
          (∀ z ∈ ball (0 : ℂ) 1, u z = g z) ∧ ‖u‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) :=
      fun H g hH hg_diff hg_lim ↦ by
        have hmean_le : ∀ r ∈ Ico (0 : ℝ) 1, radialMean (2 * p) g r ≤ ‖f‖ ^ p := fun r hr ↦ by
          set B : ℝ := ((2 / (1 - r)) ^ (1 / (2 * p)) * ‖f‖ ^ (1 / 2 : ℝ)) ^ (2 * p)
          have hdct : Tendsto (fun n ↦ radialMean (2 * p) (H n) r) atTop
              (𝓝 (radialMean (2 * p) g r)) := by
            simp only [radialMean_def]
            exact tendsto_integral_of_dominated_convergence (fun _ ↦ B)
              (fun n ↦ (integrable_radialSlice_norm_rpow (H n).continuousOn (by positivity)
                hr.1 hr.2).aestronglyMeasurable) (integrable_const B)
              (fun n ↦ Eventually.of_forall fun θ ↦ by
                rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
                have h1 := norm_apply_le_two_div_pos (H n) (mul_circleChar_mem_ball hr.1 hr.2 θ)
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar,
                  mul_one] at h1
                exact Real.rpow_le_rpow (_root_.norm_nonneg _) (h1.trans
                  (mul_le_mul_of_nonneg_left (hH n) (Real.rpow_nonneg
                    (div_nonneg zero_le_two (sub_pos.mpr hr.2).le) _))) (by positivity))
              (Eventually.of_forall fun θ ↦
                ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 2 * p)).tendsto _).comp
                  (hg_lim.tendsto_at (mul_circleChar_mem_ball hr.1 hr.2 θ)).norm)
          exact le_of_tendsto hdct (Eventually.of_forall fun n ↦
            (radialMean_le_norm_rpow_pos (H n) hr).trans <|
              (Real.rpow_le_rpow (norm_nonneg _) (hH n) (by positivity)).trans_eq <| by
                rw [← Real.rpow_mul (norm_nonneg f), show (1 / 2 : ℝ) * (2 * p) = p by ring])
        let u : DiskHardySpace (2 * p) := mkOfDifferentiableOn g hg_diff ⟨‖f‖ ^ p, hmean_le⟩
        have huv : ∀ z ∈ ball (0 : ℂ) 1, u z = g z :=
          fun z hz ↦ mkOfDifferentiableOn_apply_of_mem _ _ hz
        refine ⟨u, huv, norm_le_of_forall_radialMean_le_pos u
          (Real.rpow_nonneg (norm_nonneg f) _) fun r hr ↦ ?_⟩
        rw [← Real.rpow_mul (norm_nonneg f), show (1 / 2 : ℝ) * (2 * p) = p by ring]
        exact (by simp only [radialMean_def]; congr 1; funext θ
                  rw [huv _ (mul_circleChar_mem_ball hr.1 hr.2 θ)] :
          radialMean (2 * p) u r = radialMean (2 * p) g r) ▸ hmean_le r hr
    obtain ⟨u₁, hu₁_val, hu₁_norm⟩ :=
      hmk_lim (fun n ↦ h₁ (φ₁ (φ₂ n))) g₁ (fun _ ↦ hh₁_norm _) hg₁_diff hg₁_lim'
    obtain ⟨u₂, hu₂_val, hu₂_norm⟩ :=
      hmk_lim (fun n ↦ h₂ (φ₁ (φ₂ n))) g₂ (fun _ ↦ hh₂_norm _) hg₂_diff hg₂_lim
    refine ⟨u₁, u₂, hu₁_norm, hu₂_norm, fun z hz ↦ ?_⟩
    rw [hu₁_val z hz, hu₂_val z hz]
    have hc : ContinuousAt (fun t : ℝ ↦ f ((t : ℂ) * z)) 1 :=
      (f.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).comp_of_eq
        (Continuous.continuousAt (by fun_prop)) (one_mul z)
    have hlim_lhs : Tendsto (fun n ↦ f ((ρ (φ₁ (φ₂ n)) : ℂ) * z)) atTop (𝓝 (f z)) := by
      simpa [Function.comp_def] using hc.tendsto.comp ((hρ_tend1.mono_right nhdsWithin_le_nhds).comp
        (hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop))
    exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hh_prod _ z hz)
      ((hg₁_lim'.tendsto_at hz).mul (hg₂_lim.tendsto_at hz))

end RieszSqrtFactorizationPos

/-! ### Section 2: Fatou's Theorem for Poisson Convolutions and Dyadic Induction -/

section RadialLimitConstruction

/-- The canonical radial boundary limit of `f : DiskHardySpace p` on `AddCircle (1 : ℝ)`,
defined at `θ` as `lim_{r → 1⁻} f (r * circleChar θ)`. -/
noncomputable def radialLimit {p : ℝ} (f : DiskHardySpace p) (θ : AddCircle (1 : ℝ)) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ))

/-- Function-level expansion of `DiskHardySpace.radialLimit`. -/
theorem radialLimit_def {p : ℝ} (f : DiskHardySpace p) :
    radialLimit f =
      fun θ : AddCircle (1 : ℝ) ↦
        limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) := by
  rfl

/-- Pointwise expansion of `DiskHardySpace.radialLimit`. -/
theorem radialLimit_apply {p : ℝ} (f : DiskHardySpace p) (θ : AddCircle (1 : ℝ)) :
    radialLimit f θ = limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) := by
  rfl

/-- The radial limit of `ofPolydisc 0` vanishes everywhere on `AddCircle (1 : ℝ)`. -/
@[simp]
theorem radialLimit_ofPolydisc_zero {p : ℝ} [Fact (0 < p)] (θ : AddCircle (1 : ℝ)) :
    radialLimit (ofPolydisc (0 : PolydiscHardy p 1)) θ = 0 := by
  rw [radialLimit_apply]
  exact (tendsto_const_nhds (x := (0 : ℂ))).limUnder_eq

/-- The radial limit of `0 : DiskHardySpace p` vanishes everywhere on `AddCircle (1 : ℝ)`. -/
@[simp]
theorem radialLimit_zero {p : ℝ} [Fact (1 ≤ p)] (θ : AddCircle (1 : ℝ)) :
    radialLimit (0 : DiskHardySpace p) θ = 0 := by
  rw [radialLimit_apply]
  exact (tendsto_const_nhds (x := (0 : ℂ))).limUnder_eq

/-- Whenever `r ↦ f (r * circleChar θ)` converges to `L` as `r → 1⁻`, `radialLimit f θ = L`. -/
theorem radialLimit_eq_of_tendsto {p : ℝ} {f : DiskHardySpace p} {θ : AddCircle (1 : ℝ)}
    {L : ℂ}
    (h : Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 L)) :
    radialLimit f θ = L :=
  h.limUnder_eq

private lemma poissonKernel_core_le {r : ℝ} (hr_half : 1 / 2 ≤ r) (hr1 : r < 1)
    (ψ : AddCircle (1 : ℝ)) :
    PolydiscHardyCore.poissonKernel r ψ ≤ 2 * (1 - r) / ((1 - r) ^ 2 + ‖ψ‖ ^ 2) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr1
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective ψ
  set v : ℝ := u - round u
  have hv_coe : (v : AddCircle (1 : ℝ)) = ψ := by
    rw [← hu]
    change ((u - (round u : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : AddCircle (1 : ℝ)) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = ‖ψ‖ := by rw [← hu, AddCircle.norm_eq]; simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_ge : h ^ 2 + ‖ψ‖ ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * circleChar ψ‖ ^ 2 := by
    conv_rhs => rw [← hv_coe]
    rw [circleChar_coe_real, show 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) =
      ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
      add_zero, zero_sub]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    have hsq : 4 * ‖ψ‖ ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
      rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]
      nlinarith [hsin_ge, abs_nonneg v]
    calc h ^ 2 + ‖ψ‖ ^ 2
        ≤ (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
          dsimp [h]; nlinarith [hsq, sq_nonneg ‖ψ‖]
      _ = (1 - r) ^ 2 + 2 * r * (1 - Real.cos (2 * Real.pi * v)) := by
          rw [h2]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * v)]
      _ = (1 - r * Real.cos (2 * Real.pi * v)) * (1 - r * Real.cos (2 * Real.pi * v)) +
            (-(r * Real.sin (2 * Real.pi * v))) * (-(r * Real.sin (2 * Real.pi * v))) := by
          have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * v)
          linear_combination -r ^ 2 * hcs
  rw [PolydiscHardyCore.poissonKernel_def]
  exact div_le_div₀ (by positivity) (by dsimp [h]; nlinarith) (by positivity) hden_ge

private lemma setIntegral_closedBall_dyadic_decomp {φ : AddCircle (1 : ℝ) → ℝ}
    (hφ : Integrable φ unitCircleMeasure) (t : AddCircle (1 : ℝ)) {h : ℝ} (hh : 0 ≤ h)
    (N : ℕ) :
    ∫ s in closedBall t ((2 : ℝ) ^ (N + 1) * h), φ s ∂unitCircleMeasure =
      (∫ s in closedBall t h, φ s ∂unitCircleMeasure) +
        ∑ k ∈ Finset.range (N + 1),
          ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h),
            φ s ∂unitCircleMeasure := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, pow_one, ← setIntegral_union
      disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall)
      hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by linarith))]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← setIntegral_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff measurableSet_closedBall) hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by
        rw [pow_succ (2 : ℝ) (n + 1)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]))]

private lemma measurePreserving_sub_left_unitCircle (φ : AddCircle (1 : ℝ)) :
    MeasurePreserving (fun ψ : AddCircle (1 : ℝ) ↦ φ - ψ)
      unitCircleMeasure unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [show (fun ψ : AddCircle (1 : ℝ) ↦ φ - ψ) = (· + φ) ∘ Neg.neg from
    funext fun ψ ↦ sub_eq_neg_add φ ψ, unitCircleMeasure_def]
  exact (measurePreserving_add_right _ φ).comp (Measure.measurePreserving_neg _)

private lemma ae_tendsto_poissonKernel_conv {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Integrable g unitCircleMeasure) :
    ∀ᵐ φ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦
        ∫ ψ, PolydiscHardyCore.poissonKernel r ψ • g (φ - ψ) ∂unitCircleMeasure)
        (𝓝[<] (1 : ℝ)) (𝓝 (g φ)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hg_vol : Integrable g (volume : Measure (AddCircle (1 : ℝ))) :=
    volume_eq_unitCircleMeasure.symm ▸ hg
  have hleb_ae : ∀ᵐ φ ∂unitCircleMeasure,
      Tendsto (fun r ↦
        ⨍ y in closedBall φ r, ‖g y - g φ‖ ∂(volume : Measure (AddCircle (1 : ℝ))))
        (𝓝[>] 0) (𝓝 0) := by
    rw [← volume_eq_unitCircleMeasure]
    exact IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub
      (μ := (volume : Measure (AddCircle (1 : ℝ)))) hg_vol.locallyIntegrable
  filter_upwards [hleb_ae] with φ hleb
  let d : AddCircle (1 : ℝ) → ℝ := fun ψ ↦ ‖g (φ - ψ) - g φ‖
  have hmp := measurePreserving_sub_left_unitCircle φ
  have hd_int : Integrable d unitCircleMeasure :=
    (hmp.integrable_comp_of_integrable (hg.sub (integrable_const (g φ)))).norm
  have hd_nn : ∀ ψ, 0 ≤ d ψ := fun _ ↦ _root_.norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  set ε : ℝ := ε₀ / 22
  have hε : 0 < ε := by positivity
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp (hleb.eventually (gt_mem_nhds hε))
  set η : ℝ := min (1 / 4) (η₀ / 3)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hball_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 2 * η →
      ∫ ψ in closedBall (0 : AddCircle (1 : ℝ)) δ, d ψ ∂unitCircleMeasure ≤ 2 * δ * ε := by
    intro δ hδ_pos hδ_le
    have hpre : (Homeomorph.subLeft φ) ⁻¹' closedBall φ δ =
        closedBall (0 : AddCircle (1 : ℝ)) δ := by
      ext ψ
      simp only [Set.mem_preimage, Homeomorph.subLeft_apply, mem_closedBall, dist_eq_norm,
        sub_zero]
      rw [show φ - ψ - φ = -ψ by abel, norm_neg]
    have hint_eq : ∫ ψ in closedBall (0 : AddCircle (1 : ℝ)) δ, d ψ ∂unitCircleMeasure =
        ∫ s in closedBall φ δ, ‖g s - g φ‖ ∂(volume : Measure (AddCircle (1 : ℝ))) := by
      rw [volume_eq_unitCircleMeasure, ← hpre, ← hmp.setIntegral_preimage_emb
        (Homeomorph.subLeft φ).measurableEmbedding (fun s ↦ ‖g s - g φ‖) _]
      rfl
    have havg : ⨍ s in closedBall φ δ, ‖g s - g φ‖ ∂(volume : Measure (AddCircle (1 : ℝ))) < ε :=
      Set.mem_ofPred.mp (hη₀ ⟨by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hδ_pos]
        linarith [min_le_right (1 / 4 : ℝ) (η₀ / 3)], hδ_pos⟩)
    rw [setAverage_eq, smul_eq_mul, Measure.real, AddCircle.volume_closedBall,
      min_eq_right (by linarith [min_le_left (1 / 4 : ℝ) (η₀ / 3)] : 2 * δ ≤ 1),
      ENNReal.toReal_ofReal (by positivity), inv_mul_lt_iff₀ (by positivity)] at havg
    rw [hint_eq]
    linarith
  set Id : ℝ := ∫ ψ, d ψ ∂unitCircleMeasure
  have hId_nn : 0 ≤ Id := integral_nonneg hd_nn
  set h_max : ℝ := min (1 / 2) (min η (ε * η ^ 2 / (2 * (Id + 1))))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1
    (lt_min (by norm_num) (lt_min hη_pos (by positivity)) : 0 < h_max))] with r ⟨hr_lo, hr_hi⟩
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr_hi
  have hh_lt : h < h_max := by dsimp [h]; linarith
  have hr_half : 1 / 2 ≤ r := by linarith [hh_lt.trans_le (min_le_left _ _)]
  have hr0 : 0 ≤ r := by linarith
  have hh_lt_η : h < η := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_tail : 2 * h / η ^ 2 * Id ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Id + 1))).mp
      (hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hη_pos)]
    nlinarith
  obtain ⟨N, hN_lo, hN_hi⟩ := exists_nat_pow_near
    ((one_le_div hh_pos).mpr hh_lt_η.le) one_lt_two
  have h2N1_gt : η < (2 : ℝ) ^ (N + 1) * h := (div_lt_iff₀ hh_pos).mp hN_hi
  have h2N1_le : (2 : ℝ) ^ (N + 1) * h ≤ 2 * η := by
    rw [pow_succ, mul_comm ((2 : ℝ) ^ N) 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hh_pos).mp hN_lo) zero_le_two
  let K : AddCircle (1 : ℝ) → ℝ := PolydiscHardyCore.poissonKernel r
  have hK_nn : ∀ ψ, 0 ≤ K ψ := PolydiscHardyCore.poissonKernel_nonneg hr0 hr_hi
  have hK_cont : Continuous K := PolydiscHardyCore.continuous_poissonKernel hr0 hr_hi
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hKd_int : Integrable (fun ψ ↦ K ψ * d ψ) unitCircleMeasure :=
    Integrable.mono' (hd_int.const_mul MK)
      (hK_cont.aestronglyMeasurable.mul hd_int.aestronglyMeasurable)
      (Eventually.of_forall fun ψ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hK_nn ψ) (hd_nn ψ))]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_of_nonneg (hK_nn ψ)] using hMK ψ (mem_univ ψ)) (hd_nn ψ))
  have hKg_int : Integrable (fun ψ ↦ K ψ • g (φ - ψ)) unitCircleMeasure :=
    Integrable.mono' ((hmp.integrable_comp_of_integrable hg).norm.const_mul MK)
      (hK_cont.aestronglyMeasurable.smul
        (hmp.integrable_comp_of_integrable hg).aestronglyMeasurable)
      (Eventually.of_forall fun ψ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hK_nn ψ)]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_of_nonneg (hK_nn ψ)] using hMK ψ (mem_univ ψ))
          (_root_.norm_nonneg _))
  have hK_int : Integrable K unitCircleMeasure :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdist_le : dist (∫ ψ, K ψ • g (φ - ψ) ∂unitCircleMeasure) (g φ) ≤
      ∫ ψ, K ψ * d ψ ∂unitCircleMeasure := by
    rw [dist_eq_norm]
    have hgφ_eq : g φ = ∫ ψ, K ψ • g φ ∂unitCircleMeasure := by
      rw [integral_smul_const, PolydiscHardyCore.integral_poissonKernel hr0 hr_hi, one_smul]
    conv_lhs => rw [hgφ_eq, ← integral_sub hKg_int (hK_int.smul_const (g φ))]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Eventually.of_forall fun ψ ↦ ?_))
    dsimp only [d]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hK_nn ψ)]
  have hpart_le : ∀ (S : Set (AddCircle (1 : ℝ))) (B : ℝ), MeasurableSet S → 0 ≤ B →
      (∀ ψ ∈ S, K ψ ≤ B) →
      ∫ ψ in S, K ψ * d ψ ∂unitCircleMeasure ≤ B * ∫ ψ in S, d ψ ∂unitCircleMeasure :=
    fun S B hS _ hB ↦ by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hKd_int.integrableOn (hd_int.integrableOn.const_mul B) hS
        fun ψ hψ ↦ mul_le_mul_of_nonneg_right (hB ψ hψ) (hd_nn ψ)
  have hB0 : ∫ ψ in closedBall 0 h, K ψ * d ψ ∂unitCircleMeasure ≤ 4 * ε := by
    have h1 := hpart_le (closedBall 0 h) (2 / h) measurableSet_closedBall (by positivity)
      fun ψ _ ↦ (poissonKernel_core_le hr_half hr_hi ψ).trans <| by
        have hle : 2 * h / (h ^ 2 + ‖ψ‖ ^ 2) ≤ 2 * h / h ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh_pos)
            (le_add_of_nonneg_right (sq_nonneg _))
        exact hle.trans_eq (by field_simp [hh_pos.ne'])
    exact h1.trans <| (mul_le_mul_of_nonneg_left
      (hball_le hh_pos (hh_lt_η.le.trans (by linarith))) (by positivity)).trans_eq
      (by field_simp [hh_pos.ne']; ring)
  have hann : ∀ k ∈ Finset.range (N + 1),
      ∫ ψ in closedBall 0 ((2 : ℝ) ^ (k + 1) * h) \ closedBall 0 ((2 : ℝ) ^ k * h),
        K ψ * d ψ ∂unitCircleMeasure ≤ 8 * ε * (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set rk : ℝ := (2 : ℝ) ^ k * h
    have hrk_pos : 0 < rk := by dsimp [rk]; positivity
    have h2rk_le : 2 * rk ≤ 2 * η := by
      have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) :=
        pow_le_pow_right₀ one_le_two (Nat.add_le_add_right hk_le 1)
      have : 2 * rk = (2 : ℝ) ^ (k + 1) * h := by dsimp [rk]; ring
      linarith [mul_le_mul_of_nonneg_right hpow_le hh_pos.le]
    have h1 := hpart_le (closedBall 0 ((2 : ℝ) ^ (k + 1) * h) \ closedBall 0 rk) (2 * h / rk ^ 2)
      (measurableSet_closedBall.diff measurableSet_closedBall)
      (by positivity) fun ψ hψ ↦ (poissonKernel_core_le hr_half hr_hi ψ).trans <| by
        have hgt : rk < ‖ψ‖ :=
          not_le.mp fun hle ↦ hψ.2 (by rwa [mem_closedBall, dist_zero_right])
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hrk_pos)
          (by nlinarith [sq_nonneg h])
    have hsub_int : ∫ ψ in closedBall 0 ((2 : ℝ) ^ (k + 1) * h) \ closedBall 0 rk,
        d ψ ∂unitCircleMeasure ≤ 4 * rk * ε := by
      have hle_ball : ∫ ψ in closedBall 0 ((2 : ℝ) ^ (k + 1) * h) \ closedBall 0 rk,
          d ψ ∂unitCircleMeasure ≤ ∫ ψ in closedBall 0 (2 * rk), d ψ ∂unitCircleMeasure := by
        rw [show (2 : ℝ) ^ (k + 1) * h = 2 * rk by dsimp [rk]; ring]
        exact setIntegral_mono_set hd_int.integrableOn (Eventually.of_forall hd_nn)
          sdiff_subset.eventuallySubset
      exact hle_ball.trans ((hball_le (by positivity) h2rk_le).trans_eq (by ring))
    refine (h1.trans (mul_le_mul_of_nonneg_left hsub_int (by positivity))).trans_eq ?_
    dsimp [rk]
    have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
    rw [one_div_pow]
    field_simp [hh_pos.ne', h2k_ne]
    ring
  have hsum_le : ∑ k ∈ Finset.range (N + 1),
      ∫ ψ in closedBall 0 ((2 : ℝ) ^ (k + 1) * h) \ closedBall 0 ((2 : ℝ) ^ k * h),
        K ψ * d ψ ∂unitCircleMeasure ≤ 16 * ε := by
    calc ∑ k ∈ Finset.range (N + 1),
          ∫ ψ in closedBall 0 ((2 : ℝ) ^ (k + 1) * h) \ closedBall 0 ((2 : ℝ) ^ k * h),
            K ψ * d ψ ∂unitCircleMeasure
        ≤ ∑ k ∈ Finset.range (N + 1), 8 * ε * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hann
      _ = 8 * ε * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * ε * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
            show ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
              2 * (1 - (1 / 2 : ℝ) ^ (N + 1)) by ring]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]
      _ = 16 * ε := by ring
  have hTail : ∫ ψ in (closedBall 0 ((2 : ℝ) ^ (N + 1) * h))ᶜ,
      K ψ * d ψ ∂unitCircleMeasure ≤ ε := by
    have h1 := hpart_le (closedBall 0 ((2 : ℝ) ^ (N + 1) * h))ᶜ (2 * h / η ^ 2)
      measurableSet_closedBall.compl (by positivity)
      fun ψ hψ ↦ (poissonKernel_core_le hr_half hr_hi ψ).trans <| by
        have hgt : η < ‖ψ‖ :=
          h2N1_gt.trans (not_le.mp fun hle ↦ hψ (by rwa [mem_closedBall, dist_zero_right]))
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hη_pos)
          (by nlinarith [sq_nonneg h])
    exact h1.trans <|
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hd_int (Eventually.of_forall hd_nn))
        (by positivity)).trans hh_tail
  refine lt_of_le_of_lt hdist_le ?_
  rw [← integral_add_compl measurableSet_closedBall hKd_int,
    setIntegral_closedBall_dyadic_decomp hKd_int 0 hh_pos.le N]
  dsimp [ε] at hB0 hsum_le hTail
  linarith

private lemma apply_eq_poissonConv_boundaryLp {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (φ : AddCircle (1 : ℝ)) :
    f ((r : ℂ) * circleChar φ) =
      ∫ ψ, PolydiscHardyCore.poissonKernel r ψ •
        (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (φ - ψ) ∂unitCircleMeasure := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp1 : 1 ≤ p := Fact.out
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  set μ := unitCircleMeasure
  set q : ℝ≥0∞ := ENNReal.ofReal p
  let bv : Lp ℂ q μ := boundaryLp p f
  have hK_cont := PolydiscHardyCore.continuous_poissonKernel hr0 hr1
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hMK_nn : 0 ≤ MK := (_root_.norm_nonneg _).trans (hMK 0 (mem_univ 0))
  have hmp := measurePreserving_sub_left_unitCircle φ
  have hlim_L : Tendsto (fun ρ : ℝ ↦ f ((ρ : ℂ) * ((r : ℂ) * circleChar φ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (f ((r : ℂ) * circleChar φ))) := by
    have hc : ContinuousAt (fun ρ : ℝ ↦ f ((ρ : ℂ) * ((r : ℂ) * circleChar φ))) 1 :=
      (f.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mul_circleChar_mem_ball hr0 hr1 φ))).comp_of_eq
        (Continuous.continuousAt (by fun_prop)) (one_mul _)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  let uFn : ℝ → Lp ℂ q μ := fun ρ ↦
    if hρ : ρ ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p ρ hρ.1 hρ.2 f else 0
  have hlim_R : Tendsto (fun ρ : ℝ ↦ ∫ ψ, PolydiscHardyCore.poissonKernel r ψ •
        (uFn ρ : AddCircle (1 : ℝ) → ℂ) (φ - ψ) ∂μ)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ ψ, PolydiscHardyCore.poissonKernel r ψ •
        (bv : AddCircle (1 : ℝ) → ℂ) (φ - ψ) ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ _root_.norm_nonneg _)
      (Eventually.of_forall fun ρ ↦ ?_)
      (by simpa using
        (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_radialSliceLp_boundaryLp p f)).const_mul MK)
    have hint_k : ∀ v : Lp ℂ q μ, Integrable (fun ψ ↦ PolydiscHardyCore.poissonKernel r ψ •
        (v : AddCircle (1 : ℝ) → ℂ) (φ - ψ)) μ := fun v ↦
      Integrable.mono'
        ((hmp.integrable_comp_of_integrable ((Lp.memLp v).integrable hq1)).norm.const_mul MK)
        (hK_cont.aestronglyMeasurable.smul
          (hmp.integrable_comp_of_integrable ((Lp.memLp v).integrable hq1)).aestronglyMeasurable)
        (Eventually.of_forall fun ψ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 ψ)]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 ψ)]
              using hMK ψ (mem_univ ψ)) (_root_.norm_nonneg _))
    rw [← integral_sub (hint_k (uFn ρ)) (hint_k bv)]
    have hd_sub := hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub (uFn ρ) bv)
    have hd_int : Integrable (fun t ↦ ‖((uFn ρ - bv : Lp ℂ q μ) : AddCircle (1 : ℝ) → ℂ) t‖) μ :=
      ((Lp.memLp (uFn ρ - bv)).integrable hq1).norm
    calc ‖∫ ψ, (PolydiscHardyCore.poissonKernel r ψ • (uFn ρ : AddCircle (1 : ℝ) → ℂ) (φ - ψ) -
            PolydiscHardyCore.poissonKernel r ψ • (bv : AddCircle (1 : ℝ) → ℂ) (φ - ψ)) ∂μ‖
        ≤ ∫ ψ, MK * ‖((uFn ρ - bv : Lp ℂ q μ) : AddCircle (1 : ℝ) → ℂ) (φ - ψ)‖ ∂μ := by
          refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
            ((hint_k (uFn ρ)).sub (hint_k bv)).norm
            ((hmp.integrable_comp_of_integrable hd_int).const_mul MK) ?_)
          filter_upwards [hd_sub] with ψ hψ
          dsimp only [Function.comp_def, Pi.sub_apply] at hψ ⊢
          rw [← smul_sub, ← hψ, norm_smul,
            Real.norm_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 ψ)]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_of_nonneg (PolydiscHardyCore.poissonKernel_nonneg hr0 hr1 ψ)]
              using hMK ψ (mem_univ ψ)) (_root_.norm_nonneg _)
      _ = MK * ∫ t, ‖((uFn ρ - bv : Lp ℂ q μ) : AddCircle (1 : ℝ) → ℂ) t‖ ∂μ := by
          rw [integral_const_mul]
          congr 1
          exact hmp.integral_comp (Homeomorph.subLeft φ).measurableEmbedding
            (fun t ↦ ‖((uFn ρ - bv : Lp ℂ q μ) : AddCircle (1 : ℝ) → ℂ) t‖)
      _ = MK * (eLpNorm (uFn ρ - bv : Lp ℂ q μ) 1 μ).toReal := by
          congr 1
          rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
            ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp _).integrable hq1),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ _root_.norm_nonneg _)]
      _ ≤ MK * ‖uFn ρ - bv‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hMK_nn
          rw [Lp.norm_def]
          exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
            (eLpNorm_le_eLpNorm_of_exponent_le hq1)
  refine tendsto_nhds_unique hlim_L (hlim_R.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
  dsimp only [uFn]
  rw [dite_eq_left ⟨hρ0.le, hρ1⟩]
  have hae_ρ := hmp.quasiMeasurePreserving.ae_eq_comp (radialSliceLp_ae_eq ρ hρ0.le hρ1 f)
  have hcongr_ρ : ∫ ψ, PolydiscHardyCore.poissonKernel r ψ •
        (radialSliceLp p ρ hρ0.le hρ1 f : AddCircle (1 : ℝ) → ℂ) (φ - ψ) ∂μ =
      ∫ ψ, PolydiscHardyCore.poissonKernel r ψ •
        f ((ρ : ℂ) * circleChar (φ - ψ)) ∂μ :=
    integral_congr_ae (hae_ρ.mono fun ψ hψ ↦ by dsimp only [Function.comp_def] at hψ ⊢; rw [hψ])
  rw [hcongr_ρ]
  have hF_diff : DifferentiableOn ℂ (fun z : ℂ ↦ f ((ρ : ℂ) * z)) (ball (0 : ℂ) ρ⁻¹) :=
    f.differentiableOn.comp ((differentiable_const _).mul differentiable_id).differentiableOn
      fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hρ0).trans_eq
          (mul_inv_cancel₀ hρ0.ne')
  have hsub := hmp.integral_comp (Homeomorph.subLeft φ).measurableEmbedding
    (fun ψ ↦ PolydiscHardyCore.poissonKernel r (φ - ψ) • f ((ρ : ℂ) * circleChar ψ))
  have hsub_eq : (fun ψ ↦ PolydiscHardyCore.poissonKernel r (φ - (φ - ψ)) •
      f ((ρ : ℂ) * circleChar (φ - ψ))) =
      fun ψ ↦ PolydiscHardyCore.poissonKernel r ψ • f ((ρ : ℂ) * circleChar (φ - ψ)) :=
    funext fun ψ ↦ by rw [sub_sub_cancel]
  change (∫ ψ, PolydiscHardyCore.poissonKernel r (φ - (φ - ψ)) •
    f ((ρ : ℂ) * circleChar (φ - ψ)) ∂μ) = _ at hsub
  rw [← hsub_eq]
  exact hsub.trans (PolydiscHardyCore.poissonIntegral_of_differentiableOn
    ((one_lt_inv₀ hρ0).mpr hρ1) hF_diff hr0 hr1 φ)

private lemma norm_add_rpow_le_two_rpow_mul {p : ℝ} (hp : 0 < p) (x y : ℂ) :
    ‖x + y‖ ^ p ≤ (2 : ℝ) ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
  have h1 : ‖x + y‖ ≤ 2 * max ‖x‖ ‖y‖ :=
    (norm_add_le x y).trans (by linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖])
  calc ‖x + y‖ ^ p ≤ (2 * max ‖x‖ ‖y‖) ^ p :=
        Real.rpow_le_rpow (_root_.norm_nonneg _) h1 hp.le
    _ = (2 : ℝ) ^ p * (max ‖x‖ ‖y‖) ^ p :=
        Real.mul_rpow zero_le_two (le_trans (_root_.norm_nonneg x) (le_max_left _ _))
    _ ≤ (2 : ℝ) ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖x‖ ‖y‖ with hxy | hyx
        · rw [max_eq_right hxy]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (_root_.norm_nonneg x) p)
        · rw [max_eq_left hyx]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (_root_.norm_nonneg y) p)

private lemma lintegral_mul_enorm_rpow_le {p : ℝ} (hp : 0 < p)
    {g₁ g₂ : AddCircle (1 : ℝ) → ℂ}
    (hg₁ : AEStronglyMeasurable g₁ unitCircleMeasure)
    (hg₂ : AEStronglyMeasurable g₂ unitCircleMeasure) :
    ∫⁻ θ, ‖g₁ θ * g₂ θ‖ₑ ^ p ∂unitCircleMeasure ≤
      (∫⁻ θ, ‖g₁ θ‖ₑ ^ (2 * p) ∂unitCircleMeasure) ^ (1 / 2 : ℝ) *
        (∫⁻ θ, ‖g₂ θ‖ₑ ^ (2 * p) ∂unitCircleMeasure) ^ (1 / 2 : ℝ) := by
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq unitCircleMeasure h22
    (hg₁.eNorm.pow_const p) (hg₂.eNorm.pow_const p)
  have hL : ∫⁻ θ, ‖g₁ θ * g₂ θ‖ₑ ^ p ∂unitCircleMeasure =
      ∫⁻ θ, ((fun θ ↦ ‖g₁ θ‖ₑ ^ p) * (fun θ ↦ ‖g₂ θ‖ₑ ^ p)) θ ∂unitCircleMeasure :=
    lintegral_congr fun θ ↦ by
      rw [Pi.mul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hR : ∀ g : AddCircle (1 : ℝ) → ℂ,
      ∫⁻ θ, (‖g θ‖ₑ ^ p) ^ (2 : ℝ) ∂unitCircleMeasure =
        ∫⁻ θ, ‖g θ‖ₑ ^ (2 * p) ∂unitCircleMeasure := fun g ↦
    lintegral_congr fun θ ↦ by rw [← ENNReal.rpow_mul, mul_comm p 2]
  rwa [← hL, hR g₁, hR g₂] at hcs

private lemma integral_mul_norm_rpow_le {p : ℝ} (hp : 0 < p)
    {g₁ g₂ : AddCircle (1 : ℝ) → ℂ}
    (hg₁ : MemLp g₁ (ENNReal.ofReal (2 * p)) unitCircleMeasure)
    (hg₂ : MemLp g₂ (ENNReal.ofReal (2 * p)) unitCircleMeasure) :
    Integrable (fun θ ↦ ‖g₁ θ * g₂ θ‖ ^ p) unitCircleMeasure ∧
      ∫ θ, ‖g₁ θ * g₂ θ‖ ^ p ∂unitCircleMeasure ≤
        (∫ θ, ‖g₁ θ‖ ^ (2 * p) ∂unitCircleMeasure) ^ (1 / 2 : ℝ) *
          (∫ θ, ‖g₂ θ‖ ^ (2 * p) ∂unitCircleMeasure) ^ (1 / 2 : ℝ) := by
  have h2p : 0 < 2 * p := by positivity
  have hi₁ := integrable_norm_rpow_of_memLp h2p hg₁
  have hi₂ := integrable_norm_rpow_of_memLp h2p hg₂
  have hcs := lintegral_mul_enorm_rpow_le hp hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable
  have hnn : ∀ g : AddCircle (1 : ℝ) → ℂ,
      0 ≤ ∫ θ, ‖g θ‖ ^ (2 * p) ∂unitCircleMeasure :=
    fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _
  rw [lintegral_enorm_rpow_eq_ofReal_integral h2p.le hi₁,
    lintegral_enorm_rpow_eq_ofReal_integral h2p.le hi₂,
    ENNReal.ofReal_rpow_of_nonneg (hnn g₁) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (hnn g₂) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn g₁) _)] at hcs
  have haesm : AEStronglyMeasurable (fun θ ↦ ‖g₁ θ * g₂ θ‖ ^ p) unitCircleMeasure := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ p) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hp.le
    exact hcont.comp_aestronglyMeasurable
      (hg₁.aestronglyMeasurable.mul hg₂.aestronglyMeasurable).norm
  have hint : Integrable (fun θ ↦ ‖g₁ θ * g₂ θ‖ ^ p) unitCircleMeasure := by
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (lintegral_congr fun θ ↦ ?_).trans_lt (lt_of_le_of_lt hcs ENNReal.ofReal_lt_top)
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _),
      ← ofReal_norm (g₁ θ * g₂ θ), ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
  refine ⟨hint, ?_⟩
  rw [lintegral_enorm_rpow_eq_ofReal_integral hp.le hint] at hcs
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg (hnn g₁) _) (Real.rpow_nonneg (hnn g₂) _))).mp hcs

private lemma exists_boundary_limit_of_one_le {p : ℝ} (hp1 : 1 ≤ p)
    (f : DiskHardySpace p) :
    ∃ bv : AddCircle (1 : ℝ) → ℂ,
      MemLp bv (ENNReal.ofReal p) unitCircleMeasure ∧
      (∀ᵐ θ ∂unitCircleMeasure,
        Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 (bv θ))) ∧
      Tendsto (fun r : ℝ ↦
        ∫ θ, ‖f ((r : ℂ) * circleChar θ) - bv θ‖ ^ p ∂unitCircleMeasure)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set μ := unitCircleMeasure
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : (1 : ℝ≥0∞) ≤ q := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1
  let bvLp : Lp ℂ q μ := boundaryLp p f
  let bv : AddCircle (1 : ℝ) → ℂ := bvLp
  have hbv_mem : MemLp bv q μ := Lp.memLp bvLp
  have hae : ∀ᵐ φ ∂μ,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar φ)) (𝓝[<] (1 : ℝ)) (𝓝 (bv φ)) := by
    filter_upwards [ae_tendsto_poissonKernel_conv (hbv_mem.integrable hq1)] with φ hφ
    refine hφ.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact (apply_eq_poissonConv_boundaryLp f hr.1 hr.2 φ).symm
  have hLp_lim : Tendsto
      (fun r : ℝ ↦ ∫ θ, ‖f ((r : ℂ) * circleChar θ) - bv θ‖ ^ p ∂μ)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hnorm_lim : Tendsto (fun r : ℝ ↦
        ‖(if hr : r ∈ Set.Ico (0 : ℝ) 1 then radialSliceLp p r hr.1 hr.2 f else 0) -
          bvLp‖ ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow hp.ne'] using
        (tendsto_iff_norm_sub_tendsto_zero.mp
          (tendsto_radialSliceLp_boundaryLp p f)).rpow_const (Or.inr hp.le)
    refine hnorm_lim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [dite_eq_left hr]
    set dLp : Lp ℂ q μ := radialSliceLp p r hr.1 hr.2 f - bvLp
    have hd_ae : (dLp : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ]
        fun θ ↦ f ((r : ℂ) * circleChar θ) - bv θ := by
      filter_upwards [Lp.coeFn_sub (radialSliceLp p r hr.1 hr.2 f) bvLp,
        radialSliceLp_ae_eq r hr.1 hr.2 f] with θ hsub hrad
      rw [hsub, Pi.sub_apply, hrad]
    have hd_mem : MemLp (fun θ ↦ f ((r : ℂ) * circleChar θ) - bv θ) q μ :=
      (memLp_radialSlice f.continuousOn q hr.1 hr.2).sub hbv_mem
    rw [Lp.norm_def, eLpNorm_congr_ae hd_ae]
    exact eLpNorm_rpow_eq_integral_norm_rpow hp hd_mem
  exact ⟨bv, hbv_mem, hae, hLp_lim⟩

private lemma exists_boundary_limit_step {p : ℝ} (hp : 0 < p)
    (h2p_lim : ∀ g : DiskHardySpace (2 * p),
      ∃ bv : AddCircle (1 : ℝ) → ℂ,
        MemLp bv (ENNReal.ofReal (2 * p)) unitCircleMeasure ∧
        (∀ᵐ θ ∂unitCircleMeasure,
          Tendsto (fun r : ℝ ↦ g ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 (bv θ))) ∧
        Tendsto (fun r : ℝ ↦
          ∫ θ, ‖g ((r : ℂ) * circleChar θ) - bv θ‖ ^ (2 * p) ∂unitCircleMeasure)
          (𝓝[<] (1 : ℝ)) (𝓝 0))
    (f : DiskHardySpace p) :
    ∃ bv : AddCircle (1 : ℝ) → ℂ,
      MemLp bv (ENNReal.ofReal p) unitCircleMeasure ∧
      (∀ᵐ θ ∂unitCircleMeasure,
        Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 (bv θ))) ∧
      Tendsto (fun r : ℝ ↦
        ∫ θ, ‖f ((r : ℂ) * circleChar θ) - bv θ‖ ^ p ∂unitCircleMeasure)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨u₁, u₂, _, _, hprod⟩ := exists_riesz_sqrt_factorization_pos hp f
  have h2p : 0 < 2 * p := by positivity
  let _ : Fact (0 < 2 * p) := ⟨h2p⟩
  obtain ⟨bv₁, hbv₁_mem, hae₁, hlim₁⟩ := h2p_lim u₁
  obtain ⟨bv₂, hbv₂_mem, hae₂, hlim₂⟩ := h2p_lim u₂
  let bv : AddCircle (1 : ℝ) → ℂ := fun θ ↦ bv₁ θ * bv₂ θ
  have hbv_mem : MemLp bv (ENNReal.ofReal p) unitCircleMeasure := by
    rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp)]
    dsimp only [bv]
    have haesm : AEStronglyMeasurable (fun θ ↦ bv₁ θ * bv₂ θ) unitCircleMeasure :=
      hbv₁_mem.aestronglyMeasurable.mul hbv₂_mem.aestronglyMeasurable
    have hint := (integral_mul_norm_rpow_le hp hbv₁_mem hbv₂_mem).1
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top haesm,
      eLpNorm', ENNReal.toReal_ofReal hp.le,
      lintegral_enorm_rpow_eq_ofReal_integral hp.le hint]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hae : ∀ᵐ θ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 (bv θ)) := by
    filter_upwards [hae₁, hae₂] with θ hθ₁ hθ₂
    refine (hθ₁.mul hθ₂).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact (hprod _ (mul_circleChar_mem_ball hr.1 hr.2 θ)).symm
  set C₁ : ℝ := (∫ θ, ‖bv₁ θ‖ ^ (2 * p) ∂unitCircleMeasure) ^ (1 / 2 : ℝ)
  have hlim_zero : Tendsto (fun r : ℝ ↦
      (2 : ℝ) ^ p *
        ((∫ θ, ‖u₁ ((r : ℂ) * circleChar θ) - bv₁ θ‖ ^ (2 * p)
            ∂unitCircleMeasure) ^ (1 / 2 : ℝ) * ‖u₂‖ ^ p +
         C₁ * (∫ θ, ‖u₂ ((r : ℂ) * circleChar θ) - bv₂ θ‖ ^ (2 * p)
            ∂unitCircleMeasure) ^ (1 / 2 : ℝ)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h0_half : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have ht₁ : Tendsto (fun r : ℝ ↦
        (∫ θ, ‖u₁ ((r : ℂ) * circleChar θ) - bv₁ θ‖ ^ (2 * p)
          ∂unitCircleMeasure) ^ (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      rw [← h0_half]; exact hlim₁.rpow_const (Or.inr (by norm_num))
    have ht₂ : Tendsto (fun r : ℝ ↦
        (∫ θ, ‖u₂ ((r : ℂ) * circleChar θ) - bv₂ θ‖ ^ (2 * p)
          ∂unitCircleMeasure) ^ (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      rw [← h0_half]; exact hlim₂.rpow_const (Or.inr (by norm_num))
    simpa using ((ht₁.mul_const (‖u₂‖ ^ p)).add (ht₂.const_mul C₁)).const_mul ((2 : ℝ) ^ p)
  have hLp_lim : Tendsto
      (fun r : ℝ ↦ ∫ θ, ‖f ((r : ℂ) * circleChar θ) - bv θ‖ ^ p ∂unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlim_zero
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r _
      exact integral_nonneg fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      have hu₁r_mem := memLp_radialSlice u₁.continuousOn (ENNReal.ofReal (2 * p)) hr.1 hr.2
      have hu₂r_mem := memLp_radialSlice u₂.continuousOn (ENNReal.ofReal (2 * p)) hr.1 hr.2
      have hd₁_mem : MemLp (fun θ ↦ u₁ ((r : ℂ) * circleChar θ) - bv₁ θ)
          (ENNReal.ofReal (2 * p)) unitCircleMeasure := hu₁r_mem.sub hbv₁_mem
      have hd₂_mem : MemLp (fun θ ↦ u₂ ((r : ℂ) * circleChar θ) - bv₂ θ)
          (ENNReal.ofReal (2 * p)) unitCircleMeasure := hu₂r_mem.sub hbv₂_mem
      obtain ⟨hintA, hleA⟩ := integral_mul_norm_rpow_le hp hd₁_mem hu₂r_mem
      obtain ⟨hintB, hleB⟩ := integral_mul_norm_rpow_le hp hbv₁_mem hd₂_mem
      have hintF : Integrable (fun θ ↦ ‖f ((r : ℂ) * circleChar θ) - bv θ‖ ^ p)
          unitCircleMeasure :=
        integrable_norm_rpow_of_memLp hp
          ((memLp_radialSlice f.continuousOn (ENNReal.ofReal p) hr.1 hr.2).sub hbv_mem)
      have hpt : ∀ θ, ‖f ((r : ℂ) * circleChar θ) - bv θ‖ ^ p ≤
          (2 : ℝ) ^ p * (‖(u₁ ((r : ℂ) * circleChar θ) - bv₁ θ) *
              u₂ ((r : ℂ) * circleChar θ)‖ ^ p +
            ‖bv₁ θ * (u₂ ((r : ℂ) * circleChar θ) - bv₂ θ)‖ ^ p) := fun θ ↦ by
        have hsplit : f ((r : ℂ) * circleChar θ) - bv θ =
            (u₁ ((r : ℂ) * circleChar θ) - bv₁ θ) * u₂ ((r : ℂ) * circleChar θ) +
              bv₁ θ * (u₂ ((r : ℂ) * circleChar θ) - bv₂ θ) := by
          rw [hprod _ (mul_circleChar_mem_ball hr.1 hr.2 θ)]
          dsimp [bv]; ring
        rw [hsplit]
        exact norm_add_rpow_le_two_rpow_mul hp _ _
      have hu₂_bound : (∫ θ, ‖u₂ ((r : ℂ) * circleChar θ)‖ ^ (2 * p)
          ∂unitCircleMeasure) ^ (1 / 2 : ℝ) ≤ ‖u₂‖ ^ p := by
        have hrm : radialMean (2 * p) u₂ r ≤ ‖u₂‖ ^ (2 * p) :=
          radialMean_le_norm_rpow_pos u₂ hr
        rw [← radialMean_def]
        exact (Real.rpow_le_rpow (radialMean_nonneg _ _ _) hrm (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul (norm_nonneg u₂), show (2 * p) * (1 / 2 : ℝ) = p by ring])
      calc ∫ θ, ‖f ((r : ℂ) * circleChar θ) - bv θ‖ ^ p ∂unitCircleMeasure
          ≤ ∫ θ, (2 : ℝ) ^ p * (‖(u₁ ((r : ℂ) * circleChar θ) - bv₁ θ) *
              u₂ ((r : ℂ) * circleChar θ)‖ ^ p +
            ‖bv₁ θ * (u₂ ((r : ℂ) * circleChar θ) - bv₂ θ)‖ ^ p) ∂unitCircleMeasure :=
            integral_mono hintF ((hintA.add hintB).const_mul _) hpt
        _ = (2 : ℝ) ^ p * ((∫ θ, ‖(u₁ ((r : ℂ) * circleChar θ) - bv₁ θ) *
              u₂ ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure) +
            ∫ θ, ‖bv₁ θ * (u₂ ((r : ℂ) * circleChar θ) - bv₂ θ)‖ ^ p
              ∂unitCircleMeasure) := by
            rw [integral_const_mul, integral_add hintA hintB]
        _ ≤ (2 : ℝ) ^ p *
            ((∫ θ, ‖u₁ ((r : ℂ) * circleChar θ) - bv₁ θ‖ ^ (2 * p)
                ∂unitCircleMeasure) ^ (1 / 2 : ℝ) * ‖u₂‖ ^ p +
             C₁ * (∫ θ, ‖u₂ ((r : ℂ) * circleChar θ) - bv₂ θ‖ ^ (2 * p)
                ∂unitCircleMeasure) ^ (1 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ hleB) (by positivity)
            exact hleA.trans (mul_le_mul_of_nonneg_left hu₂_bound
              (Real.rpow_nonneg (integral_nonneg fun _ ↦
                Real.rpow_nonneg (_root_.norm_nonneg _) _) _))
  exact ⟨bv, hbv_mem, hae, hLp_lim⟩

private lemma exists_boundary_limit_of_two_pow_mul_ge_one (k : ℕ) :
    ∀ {p : ℝ}, 1 ≤ (2 : ℝ) ^ k * p →
      ∀ f : DiskHardySpace p,
        ∃ bv : AddCircle (1 : ℝ) → ℂ,
          MemLp bv (ENNReal.ofReal p) unitCircleMeasure ∧
          (∀ᵐ θ ∂unitCircleMeasure,
            Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 (bv θ))) ∧
          Tendsto (fun r : ℝ ↦
            ∫ θ, ‖f ((r : ℂ) * circleChar θ) - bv θ‖ ^ p ∂unitCircleMeasure)
            (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  induction k with
  | zero =>
    intro p hkp f
    exact exists_boundary_limit_of_one_le (by simpa using hkp) f
  | succ k ih =>
    intro p hkp f
    have hp : 0 < p := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hkp) (by positivity)
    have hk2p : 1 ≤ (2 : ℝ) ^ k * (2 * p) := by
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * p := hkp
        _ = (2 : ℝ) ^ k * (2 * p) := by rw [pow_succ]; ring
    exact exists_boundary_limit_step hp (ih hk2p) f

private lemma exists_boundary_limit_pos {p : ℝ} (hp : 0 < p) (f : DiskHardySpace p) :
    ∃ bv : AddCircle (1 : ℝ) → ℂ,
      MemLp bv (ENNReal.ofReal p) unitCircleMeasure ∧
      (∀ᵐ θ ∂unitCircleMeasure,
        Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ)) (𝓝 (bv θ))) ∧
      Tendsto (fun r : ℝ ↦
        ∫ θ, ‖f ((r : ℂ) * circleChar θ) - bv θ‖ ^ p ∂unitCircleMeasure)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / p) one_lt_two
  have hkp : 1 ≤ (2 : ℝ) ^ k * p := by
    have hmul := (mul_lt_mul_iff_of_pos_right hp).mpr hk
    rw [one_div_mul_cancel hp.ne'] at hmul
    exact hmul.le
  exact exists_boundary_limit_of_two_pow_mul_ge_one k hkp f

end RadialLimitConstruction

/-! ### Section 3: Public Radial Boundary Limit and Norm Representation API ($0 < p < \infty$) -/

section PublicRadialLimitAPI

/-- **Fatou's radial limit theorem for $H^p(\mathbb{D})$ ($0 < p < \infty$)**: for every
`f : DiskHardySpace p`, `f (r * circleChar θ) → radialLimit f θ` as `r → 1⁻` at
`unitCircleMeasure`-almost every `θ : AddCircle (1 : ℝ)`. -/
theorem ae_tendsto_radialLimit {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    ∀ᵐ θ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (radialLimit f θ)) := by
  obtain ⟨bv, _, hae, _⟩ := exists_boundary_limit_pos (Fact.out : 0 < p) f
  filter_upwards [hae] with θ hθ
  rwa [radialLimit_eq_of_tendsto hθ]

/-- The radial boundary limit `radialLimit f` belongs to
`L^p(AddCircle (1 : ℝ), unitCircleMeasure)` for every `0 < p < ∞`. -/
theorem memLp_radialLimit {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    MemLp (radialLimit f) (ENNReal.ofReal p) unitCircleMeasure := by
  obtain ⟨bv, hbv_mem, hae, _⟩ := exists_boundary_limit_pos (Fact.out : 0 < p) f
  exact hbv_mem.ae_eq (hae.mono fun θ hθ ↦ (radialLimit_eq_of_tendsto hθ).symm)

/-- Integrability of `θ ↦ ‖radialLimit f θ‖ ^ p` against `unitCircleMeasure` for `0 < p < ∞`. -/
theorem integrable_norm_radialLimit_rpow {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    Integrable (fun θ ↦ ‖radialLimit f θ‖ ^ p) unitCircleMeasure :=
  integrable_norm_rpow_of_memLp (Fact.out : 0 < p) (memLp_radialLimit f)

/-- **Riesz radial-slice $L^p$ convergence ($0 < p < \infty$)**: as `r → 1⁻`,
`∫ θ, ‖f (r * circleChar θ) - radialLimit f θ‖ ^ p ∂unitCircleMeasure → 0`. -/
theorem tendsto_integral_radialLimit_sub_rpow {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦
      ∫ θ, ‖f ((r : ℂ) * circleChar θ) - radialLimit f θ‖ ^ p ∂unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨bv, _, hae, hlim⟩ := exists_boundary_limit_pos (Fact.out : 0 < p) f
  refine hlim.congr (fun r ↦ integral_congr_ae (hae.mono fun θ hθ ↦ ?_))
  dsimp only
  rw [radialLimit_eq_of_tendsto hθ]

/-- `eLpNorm` formulation of Riesz radial-slice convergence on `DiskHardySpace p`
($0 < p < \infty$): `eLpNorm (fun θ ↦ f (r * circleChar θ) - radialLimit f θ)` converges to `0`
as `r → 1⁻`. -/
theorem tendsto_eLpNorm_radialLimit_sub {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    Tendsto (fun r : ℝ ↦
      eLpNorm (fun θ ↦ f ((r : ℂ) * circleChar θ) - radialLimit f θ)
        (ENNReal.ofReal p) unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hp : 0 < p := Fact.out
  have hofReal : Tendsto (fun r : ℝ ↦
      (ENNReal.ofReal (∫ θ, ‖f ((r : ℂ) * circleChar θ) - radialLimit f θ‖ ^ p
        ∂unitCircleMeasure)) ^ (1 / p)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = (ENNReal.ofReal 0) ^ (1 / p) := by
      rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]
    rw [h0]
    exact ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_integral_radialLimit_sub_rpow f))
  refine hofReal.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have hd_mem : MemLp (fun θ ↦ f ((r : ℂ) * circleChar θ) - radialLimit f θ)
      (ENNReal.ofReal p) unitCircleMeasure :=
    (memLp_radialSlice f.continuousOn (ENNReal.ofReal p) hr.1 hr.2).sub (memLp_radialLimit f)
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hd_mem.aestronglyMeasurable,
    eLpNorm', ENNReal.toReal_ofReal hp.le,
    lintegral_enorm_rpow_eq_ofReal_integral hp.le (integrable_norm_rpow_of_memLp hp hd_mem)]

/-- Compatibility with `boundaryLp` in the Banach range `1 ≤ p < ∞`: `radialLimit f` agrees
`unitCircleMeasure`-almost everywhere with `boundaryLp p f`. -/
theorem radialLimit_ae_eq_boundaryLp (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    radialLimit f =ᵐ[unitCircleMeasure] (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  have hp1 : 1 ≤ p := Fact.out
  filter_upwards [ae_tendsto_radialLimit f,
    ae_tendsto_poissonKernel_conv ((Lp.memLp (boundaryLp p f)).integrable
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1))] with φ hφ₁ hφ₂
  refine tendsto_nhds_unique hφ₁ (hφ₂.congr' ?_)
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  exact (apply_eq_poissonConv_boundaryLp f hr.1 hr.2 φ).symm

/-- **Boundary integral representation of the $H^p(\mathbb{D})$ quasi-norm ($0 < p < \infty$)**:
`‖f‖ ^ p = ∫ θ, ‖radialLimit f θ‖ ^ p ∂unitCircleMeasure`. -/
theorem norm_rpow_eq_integral_radialLimit {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    ‖f‖ ^ p = ∫ θ, ‖radialLimit f θ‖ ^ p ∂unitCircleMeasure := by
  have hp : 0 < p := Fact.out
  rcases le_or_gt p 1 with hp1 | hp1
  · have hmean_lim : Tendsto (fun r : ℝ ↦ radialMean p f r) (𝓝[<] (1 : ℝ))
        (𝓝 (∫ θ, ‖radialLimit f θ‖ ^ p ∂unitCircleMeasure)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ _root_.norm_nonneg _) ?_
        (tendsto_integral_radialLimit_sub_rpow f)
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      rw [radialMean_def, Real.norm_eq_abs]
      have hint_r := integrable_radialSlice_norm_rpow f.continuousOn hp.le hr.1 hr.2
      have hint_b := integrable_norm_radialLimit_rpow f
      have hint_d : Integrable (fun θ ↦ ‖f ((r : ℂ) * circleChar θ) - radialLimit f θ‖ ^ p)
          unitCircleMeasure :=
        integrable_norm_rpow_of_memLp hp
          ((memLp_radialSlice f.continuousOn (ENNReal.ofReal p) hr.1 hr.2).sub
            (memLp_radialLimit f))
      rw [← integral_sub hint_r hint_b]
      refine abs_integral_le_integral_abs.trans (integral_mono ((hint_r.sub hint_b).abs)
        hint_d fun θ ↦ ?_)
      dsimp only
      have hle1 : ‖f ((r : ℂ) * circleChar θ)‖ ^ p ≤
          ‖f ((r : ℂ) * circleChar θ) - radialLimit f θ‖ ^ p + ‖radialLimit f θ‖ ^ p := by
        have htri : ‖f ((r : ℂ) * circleChar θ)‖ ≤
            ‖f ((r : ℂ) * circleChar θ) - radialLimit f θ‖ + ‖radialLimit f θ‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (f ((r : ℂ) * circleChar θ) - radialLimit f θ) (radialLimit f θ)
        exact (Real.rpow_le_rpow (_root_.norm_nonneg _) htri hp.le).trans
          (Real.rpow_add_le_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _) hp.le hp1)
      have hle2 : ‖radialLimit f θ‖ ^ p ≤
          ‖f ((r : ℂ) * circleChar θ) - radialLimit f θ‖ ^ p +
            ‖f ((r : ℂ) * circleChar θ)‖ ^ p := by
        have htri : ‖radialLimit f θ‖ ≤
            ‖f ((r : ℂ) * circleChar θ) - radialLimit f θ‖ +
              ‖f ((r : ℂ) * circleChar θ)‖ := by
          rw [norm_sub_rev]
          simpa only [sub_add_cancel] using
            norm_add_le (radialLimit f θ - f ((r : ℂ) * circleChar θ))
              (f ((r : ℂ) * circleChar θ))
        exact (Real.rpow_le_rpow (_root_.norm_nonneg _) htri hp.le).trans
          (Real.rpow_add_le_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _) hp.le hp1)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact tendsto_nhds_unique (tendsto_radialMean_pos f) hmean_lim
  · let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
    rw [← (boundaryLp p).norm_map f, Lp.norm_def,
      eLpNorm_congr_ae (radialLimit_ae_eq_boundaryLp p f).symm]
    exact eLpNorm_rpow_eq_integral_norm_rpow hp (memLp_radialLimit f)

/-- Boundary integral formula for `‖f‖` on `DiskHardySpace p` for every `0 < p < ∞`:
`‖f‖ = (∫ θ, ‖radialLimit f θ‖ ^ p ∂unitCircleMeasure) ^ (1 / p)`. -/
theorem norm_eq_integral_radialLimit_rpow {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    ‖f‖ = (∫ θ, ‖radialLimit f θ‖ ^ p ∂unitCircleMeasure) ^ (1 / p) := by
  have hp : 0 < p := Fact.out
  rw [← norm_rpow_eq_integral_radialLimit f, ← Real.rpow_mul (norm_nonneg f),
    mul_one_div_cancel hp.ne', Real.rpow_one]

end PublicRadialLimitAPI

/-! ### Section 4: Real-Angle Boundary Limits, Interval Integrals, and Operator Compatibility -/

section RealAngleAndCompatibility

private lemma circleChar_div_two_pi (θ : ℝ) :
    circleChar ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [circleChar_coe_real]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Pointwise identification between `radialLimit f` at `(θ / (2π) : AddCircle 1)` and the
real-angle radial boundary limit `lim_{r → 1⁻} f (r * exp (I * θ))`. -/
theorem radialLimit_div_two_pi {p : ℝ} (f : DiskHardySpace p) (θ : ℝ) :
    radialLimit f ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
      limUnder (𝓝[<] (1 : ℝ))
        (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
  rw [radialLimit_apply, circleChar_div_two_pi]

private lemma ae_volume_real_of_ae_unitCircleMeasure {P : AddCircle (1 : ℝ) → Prop}
    (hP : ∀ᵐ φ ∂unitCircleMeasure, P φ) :
    ∀ᵐ θ : ℝ ∂volume, P ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← volume_eq_unitCircleMeasure, ae_iff] at hP
  have hmk : volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {φ | ¬ P φ}) = 0 :=
    AddCircle.volume_preimage_coe_eq_zero_iff.mpr hP
  rw [ae_iff]
  have hpre : {θ : ℝ | ¬ P ((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))} =
      (· * (2 * Real.pi)⁻¹) ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {φ | ¬ P φ}) := by
    ext θ; simp [div_eq_mul_inv]
  rw [hpre, Real.volume_preimage_mul_right (inv_ne_zero Real.two_pi_pos.ne'), hmk, mul_zero]

/-- **Real-angle Fatou radial limit theorem ($0 < p < \infty$)**: for Lebesgue-almost every
`θ : ℝ`, `f (r * exp (I * θ))` converges as `r → 1⁻` to its radial limit. -/
theorem ae_tendsto_radialLimit_real {p : ℝ} [Fact (0 < p)] (f : DiskHardySpace p) :
    ∀ᵐ θ : ℝ ∂volume,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (𝓝[<] (1 : ℝ))
        (𝓝 (limUnder (𝓝[<] (1 : ℝ))
          (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) := by
  filter_upwards [ae_volume_real_of_ae_unitCircleMeasure (ae_tendsto_radialLimit f)] with θ hθ
  simpa only [circleChar_div_two_pi, radialLimit_div_two_pi] using hθ

private lemma periodic_norm_radialLimit_rpow {p : ℝ} (f : DiskHardySpace p) :
    Function.Periodic
      (fun θ : ℝ ↦
        ‖limUnder (𝓝[<] (1 : ℝ))
          (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p)
      (2 * Real.pi) := fun θ ↦ by
  have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [hexp]

/-- Interval integrability of the $p$-th power of the real-angle radial boundary limit over
`[0, 2π]` for `0 < p < ∞`. -/
theorem intervalIntegrable_norm_radialLimit_rpow {p : ℝ} [Fact (0 < p)]
    (f : DiskHardySpace p) :
    IntervalIntegrable
      (fun θ : ℝ ↦
        ‖limUnder (𝓝[<] (1 : ℝ))
           (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p)
      volume 0 (2 * Real.pi) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let g : AddCircle (1 : ℝ) → ℝ := fun φ ↦ ‖radialLimit f φ‖ ^ p
  have hg_vol : Integrable g (volume : Measure (AddCircle (1 : ℝ))) :=
    volume_eq_unitCircleMeasure.symm ▸ integrable_norm_radialLimit_rpow f
  have hg_ioc : Integrable (fun t : ℝ ↦ g (t : AddCircle (1 : ℝ)))
      (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) :=
    (AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0).integrable_comp_of_integrable hg_vol
  rw [zero_add] at hg_ioc
  have hg_int01 : IntervalIntegrable (fun t : ℝ ↦ g (t : AddCircle (1 : ℝ))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg_ioc
  have hscale := hg_int01.comp_mul_left (c := (2 * Real.pi)⁻¹)
  rw [zero_div, div_inv_eq_mul, one_mul] at hscale
  refine hscale.congr fun θ _ ↦ ?_
  dsimp only [g]
  rw [show (2 * Real.pi)⁻¹ * θ = θ / (2 * Real.pi) by ring, radialLimit_div_two_pi]

/-- Interval-integral boundary representation on `[0, 2π]` of `‖f‖ ^ p` for `0 < p < ∞`. -/
theorem norm_rpow_eq_intervalIntegral_radialLimit {p : ℝ} [Fact (0 < p)]
    (f : DiskHardySpace p) :
    ‖f‖ ^ p =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖limUnder (𝓝[<] (1 : ℝ))
            (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [norm_rpow_eq_integral_radialLimit f, unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
  simp only [inv_one, one_smul]
  have hcomp : ∀ t : ℝ,
      ‖radialLimit f (t : AddCircle (1 : ℝ))‖ ^ p =
        ‖limUnder (𝓝[<] (1 : ℝ))
          (fun r : ℝ ↦
            f ((r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))))‖ ^ p :=
    fun t ↦ by
      have ht : (t : AddCircle (1 : ℝ)) =
          (((2 * Real.pi * t) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
        rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      rw [ht, radialLimit_div_two_pi]
  simp_rw [hcomp]
  simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦
      ‖limUnder (𝓝[<] (1 : ℝ))
        (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) Real.two_pi_pos.ne'

/-- Interval-integral boundary representation on `[0, 2π]` of the quasi-norm `‖f‖` on
`DiskHardySpace p` for every `0 < p < ∞`. -/
theorem norm_eq_intervalIntegral_radialLimit_rpow {p : ℝ} [Fact (0 < p)]
    (f : DiskHardySpace p) :
    ‖f‖ =
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖limUnder (𝓝[<] (1 : ℝ))
            (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p) ^ (1 / p) := by
  have hp : 0 < p := Fact.out
  rw [← norm_rpow_eq_intervalIntegral_radialLimit f, ← Real.rpow_mul (norm_nonneg f),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Centered interval-integral boundary representation on `[-π, π]` of `‖f‖ ^ p` for
`0 < p < ∞`. -/
theorem norm_rpow_eq_intervalIntegral_neg_pi_pi_radialLimit {p : ℝ} [Fact (0 < p)]
    (f : DiskHardySpace p) :
    ‖f‖ ^ p =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          ‖limUnder (𝓝[<] (1 : ℝ))
            (fun r : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖ ^ p := by
  rw [norm_rpow_eq_intervalIntegral_radialLimit f]
  congr 1
  have h := (periodic_norm_radialLimit_rpow f).intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  exact h.symm

/-- Rotation covariance of `radialLimit` on `DiskHardySpace p` for `0 < p < ∞`: rotating by
`circleChar φ` shifts the boundary function by `φ` everywhere on `AddCircle (1 : ℝ)`. -/
theorem radialLimit_compUnitCircle_circleChar (p : ℝ) [Fact (0 < p)]
    (φ : AddCircle (1 : ℝ)) (f : DiskHardySpace p) (θ : AddCircle (1 : ℝ)) :
    radialLimit (compUnitCircle p (circleChar φ) (norm_circleChar φ) f) θ =
      radialLimit f (φ + θ) := by
  rw [radialLimit_apply, radialLimit_apply]
  congr 1
  funext r
  rw [compUnitCircle_apply, circleChar_add, mul_left_comm]

/-- Explicit radial boundary value of `powerSubOneOfPos p hp s hs` (`z ↦ (1 - z) ^ (-s)`) at
every nonzero point `θ ≠ 0` of `AddCircle (1 : ℝ)` across all `0 < p < ∞`. -/
theorem radialLimit_powerSubOneOfPos_of_ne_zero (p : ℝ) (hp : 0 < p) (s : ℂ)
    (hs : s.re < 1 / p) {θ : AddCircle (1 : ℝ)} (hθ : θ ≠ 0) :
    radialLimit (powerSubOneOfPos p hp s hs) θ = (1 - circleChar θ) ^ (-s) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  apply radialLimit_eq_of_tendsto
  have hc_ne1 : circleChar θ ≠ 1 := by
    intro h1
    apply hθ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [circleChar_coe_real, show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      (x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hxn : (x : ℂ) = ((n : ℝ) : ℂ) := by
      rw [Complex.ofReal_intCast]
      exact mul_right_cancel₀ h2pi_ne hn
    have hx : x = (n : ℝ) := Complex.ofReal_injective hxn
    rw [hx, show (n : ℝ) = n • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
      AddCircle.coe_period, smul_zero]
  have hslit : 1 - circleChar θ ∈ Complex.slitPlane := by
    left
    simp only [Complex.sub_re, Complex.one_re, sub_pos]
    by_contra! hge
    have hnorm : ‖circleChar θ‖ = 1 := norm_circleChar θ
    have hre1 : (circleChar θ).re = 1 :=
      le_antisymm (hnorm ▸ Complex.re_le_norm (circleChar θ)) hge
    have him0 : (circleChar θ).im = 0 := by
      have hsq := Complex.normSq_eq_norm_sq (circleChar θ)
      rw [Complex.normSq_apply, hnorm] at hsq
      nlinarith
    exact hc_ne1 (Complex.ext hre1 him0)
  have hcont : ContinuousAt (fun z : ℂ ↦ (1 - z) ^ (-s)) (circleChar θ) :=
    (continuousAt_const.sub continuousAt_id).cpow continuousAt_const hslit
  have hlim : Tendsto (fun r : ℝ ↦ (1 - (r : ℂ) * circleChar θ) ^ (-s)) (𝓝[<] (1 : ℝ))
      (𝓝 ((1 - circleChar θ) ^ (-s))) := by
    have harg : Tendsto (fun r : ℝ ↦ (r : ℂ) * circleChar θ) (𝓝[<] (1 : ℝ))
        (𝓝 (circleChar θ)) := by
      simpa [one_mul] using
        ((Complex.continuous_ofReal.tendsto 1).mul_const (circleChar θ)).mono_left
          nhdsWithin_le_nhds
    exact (hcont.tendsto.comp harg).congr fun _ ↦ rfl
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  exact (powerSubOneOfPos_apply_of_mem p hp s hs (mul_circleChar_mem_ball hr.1 hr.2 θ)).symm

end RealAngleAndCompatibility

end Complex.DiskHardySpace
