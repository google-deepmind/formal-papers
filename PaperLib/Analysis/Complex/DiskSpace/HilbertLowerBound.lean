/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HilbertMatrix

import PaperLib.Analysis.Complex.AnalyticBesov.Duality
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Karapetrović Lower Bound for the Hilbert Matrix Operator on $A_\alpha^p(\mathbb{D})$

Proves the sharp lower bound $\pi / \sin((\alpha + 2)\pi / p) \le \|\mathcal{H}\|_{A_\alpha^p}$
for the Hilbert matrix operator $\mathcal{H}$ on `Complex.DiskWeightedBergmanSpace p α` when
$1 < \alpha + 2 < p$ (with $\alpha > -1$ and $1 \le p$).

## Main declarations

* `Complex.DiskWeightedBergmanSpace.powerSubOneFun`,
  `Complex.DiskWeightedBergmanSpace.differentiableOn_powerSubOneFun`,
  `Complex.DiskWeightedBergmanSpace.memLp_powerSubOneFun_of_re_lt`,
  `Complex.DiskWeightedBergmanSpace.powerSubOne`:
  the holomorphic power family $f_s(z) = (1 - z)^{-s}$ in $A_\alpha^p(\mathbb{D})$ for
  $\mathrm{Re}(s) < (\alpha + 2) / p$.
* `Complex.DiskWeightedBergmanSpace.norm_rpow_powerSubOne_ge`,
  `Complex.DiskWeightedBergmanSpace.tendsto_norm_powerSubOne_atTop`:
  explicit pole lower bound and divergence of $\|f_\gamma\|_{A_\alpha^p}$ as
  $\gamma \uparrow (\alpha + 2) / p$.
* `Complex.DiskWeightedBergmanSpace.hilbertMatrixCLM_powerSubOne_eq`,
  `Complex.DiskWeightedBergmanSpace.norm_hilbertMatrixCLM_ge_pi_div_sin`:
  holomorphic Euler integral representation of $\mathcal{H} f_\gamma$ on $\mathbb{D}$ and the
  Karapetrović operator-norm lower bound $\pi / \sin((\alpha + 2)\pi / p) \le \|\mathcal{H}\|$.

## References

* Guanlong Bao, Liu Tian, Hasi Wulan, *The norm of the Hilbert matrix operator on Bergman
  spaces*, arXiv:2601.13672 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex.DiskWeightedBergmanSpace

/-! ### 1. Power Functions $(1 - z)^{-s}$ in $A_\alpha^p(\mathbb{D})$ -/

section PowerFunctions

/-- The power function $z \mapsto (1 - z)^{-s}$ on `ℂ`. -/
def powerSubOneFun (s : ℂ) (z : ℂ) : ℂ := (1 - z) ^ (-s)

/-- Definitional expansion of `DiskWeightedBergmanSpace.powerSubOneFun`. -/
theorem powerSubOneFun_def (s : ℂ) : powerSubOneFun s = fun z ↦ (1 - z) ^ (-s) := by
  rfl

/-- Pointwise evaluation of `DiskWeightedBergmanSpace.powerSubOneFun`. -/
@[simp, grind =]
theorem powerSubOneFun_apply (s z : ℂ) : powerSubOneFun s z = (1 - z) ^ (-s) := by
  rfl

private lemma one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ slitPlane := by
  refine Or.inl ?_
  have := Complex.re_le_norm z
  have := mem_ball_zero_iff.mp hz
  simp only [sub_re, one_re]; linarith

/-- For every `s : ℂ`, `z ↦ (1 - z) ^ (-s)` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_powerSubOneFun (s : ℂ) :
    DifferentiableOn ℂ (powerSubOneFun s) (ball (0 : ℂ) 1) := fun _ hz ↦
  (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const
    (one_sub_mem_slitPlane hz)).differentiableWithinAt

private lemma norm_powerSubOneFun_le (s : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖powerSubOneFun s z‖ ≤ Real.exp (|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re) := by
  have hre : 0 < (1 - z).re := by
    have := Complex.re_le_norm z; have := mem_ball_zero_iff.mp hz; simp only [sub_re, one_re]
    linarith
  have harg : |Complex.arg (1 - z)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [powerSubOneFun_apply, Complex.norm_cpow_of_ne_zero (slitPlane_ne_zero (Or.inl hre)),
    neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg, mul_neg, neg_neg,
    mul_comm (‖1 - z‖ ^ (-s.re))]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp ?_).2)
    (Real.rpow_nonneg (norm_nonneg _) _)
  rw [abs_mul, mul_comm |Complex.arg (1 - z)|]
  exact mul_le_mul_of_nonneg_left harg.le (abs_nonneg _)

private lemma integrable_one_sub_norm_rpow_weighted {α q : ℝ}
    (hq1 : 1 < q) (hq2 : q < α + 2) :
    Integrable (fun z : ℂ ↦ ‖1 - z‖ ^ (-q)) (weightedDiskAreaMeasure α) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖1 - z‖ ^ (-q)) (ball (0 : ℂ) 1) :=
    ((continuous_const.sub continuous_id).continuousOn.norm).rpow_const fun z hz ↦
      Or.inl (norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane hz))).ne'
  refine ⟨aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hcont, ?_⟩
  rw [hasFiniteIntegral_def]
  let Φ : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖1 - z‖ ^ (-q) * (1 - ‖z‖ ^ 2) ^ α)
  have hρ_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  have hΦ_meas : Measurable Φ :=
    (((continuous_const.sub continuous_id).norm.measurable.pow_const (-q)).mul
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α)).ennreal_ofReal
  have h_eq : ∫⁻ z, ‖‖1 - z‖ ^ (-q)‖ₑ ∂weightedDiskAreaMeasure α = ∫⁻ z, Φ z ∂diskAreaMeasure := by
    rw [weightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable
      diskAreaMeasure hρ_meas (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    dsimp only [Pi.mul_apply, Φ]
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h1z2 _), mul_comm]
  obtain ⟨C_FR, hC_FR, hFR⟩ := forelliRudin_circle_integral_le hq1
  have hr_bd : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, Φ (circleMap 0 r θ) ≤
        ENNReal.ofReal (C_FR * max 1 ((2 : ℝ) ^ α)) *
          ENNReal.ofReal ((1 - r) ^ (α + 1 - q)) := fun r hr ↦ by
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    let gθ : ℝ → ℝ := fun θ ↦ ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-q)
    have hcont_θ : Continuous gθ :=
      ((continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).norm).rpow_const fun θ ↦ by
        refine Or.inl (ne_of_gt ?_)
        have h := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        rw [norm_one, norm_mul, Complex.norm_of_nonneg hr.1.le, mul_comm Complex.I (θ : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one] at h
        change 0 < ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖
        rw [mul_comm Complex.I (θ : ℂ)]; linarith [hr.2]
    have hθ_int : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (gθ θ) ≤
        ENNReal.ofReal (C_FR * (1 - r) ^ (1 - q)) := by
      have hper : Function.Periodic gθ (2 * Real.pi) := fun θ ↦ by
        dsimp only [gθ]
        rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * θ + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [← ofReal_integral_eq_lintegral_ofReal
          ((hcont_θ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        show ∫ θ in (-Real.pi)..Real.pi, gθ θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), gθ θ by
          simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
            hper.intervalIntegral_add_eq (-Real.pi) 0]
      exact ENNReal.ofReal_le_ofReal (hFR r ⟨hr.1.le, hr.2⟩)
    have hθ_eq : ∫⁻ θ in Ioo (-Real.pi) Real.pi, Φ (circleMap 0 r θ) =
        ENNReal.ofReal ((1 - r ^ 2) ^ α) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (gθ θ) := by
      rw [← lintegral_const_mul _ hcont_θ.measurable.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hnc : ‖circleMap 0 r θ‖ = r := by
        rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr.1.le,
          norm_exp_ofReal_mul_I, mul_one]
      dsimp only [Φ, gθ]
      rw [hnc, circleMap_zero, mul_comm (θ : ℂ) Complex.I,
        mul_comm (‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-q)),
        ENNReal.ofReal_mul (Real.rpow_nonneg h1r2.le _)]
    have h1r2_le : (1 - r ^ 2) ^ α ≤ max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α := by
      rcases le_or_gt 0 α with hα0 | hα0
      · exact ((Real.rpow_le_rpow h1r2.le (by nlinarith [hr.1, hr.2]) hα0).trans_eq
          (Real.mul_rpow zero_le_two h1r.le)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1r.le _))
      · exact (Real.rpow_le_rpow_of_nonpos h1r (by nlinarith [hr.1]) hα0.le).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg h1r.le _) (le_max_left _ _))
    refine (mul_le_mul (ENNReal.ofReal_le_one.mpr hr.2.le)
      (hθ_eq ▸ mul_le_mul_of_nonneg_left hθ_int bot_le) bot_le bot_le).trans ?_
    rw [one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1r2.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h1r2_le (by positivity)).trans_eq
      (by rw [show C_FR * max 1 ((2 : ℝ) ^ α) * (1 - r) ^ (α + 1 - q) =
        max 1 ((2 : ℝ) ^ α) * C_FR * ((1 - r) ^ α * (1 - r) ^ (1 - q)) by
        rw [← Real.rpow_add h1r]; ring_nf]; ring))
  have hrad_int : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α + 1 - q)) (Ioo (0 : ℝ) 1) volume :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := (1 : ℝ)) (b := α + 2 - q)).mpr
      ⟨zero_lt_one, by linarith⟩).congr_fun (fun _ _ ↦ by
        simp [show α + 2 - q - 1 = α + 1 - q by ring]) measurableSet_Ioo
  have hrad_fin : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ (α + 1 - q)) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hrad_int ((ae_restrict_mem measurableSet_Ioo).mono
      fun r hr ↦ Real.rpow_nonneg (sub_pos.mpr hr.2).le _)]
    exact ENNReal.ofReal_lt_top
  rw [h_eq, lintegral_diskAreaMeasure_eq_polar Φ hΦ_meas]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  calc ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi, Φ (circleMap 0 r θ)
      ≤ ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (C_FR * max 1 ((2 : ℝ) ^ α)) * ENNReal.ofReal ((1 - r) ^ (α + 1 - q)) :=
        setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hr_bd)
    _ = ENNReal.ofReal (C_FR * max 1 ((2 : ℝ) ^ α)) *
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ (α + 1 - q)) :=
        lintegral_const_mul _
          ((continuous_const.sub continuous_id).measurable.pow_const _).ennreal_ofReal
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrad_fin

/-- **Membership of power functions**: for `s.re < (α + 2) / p`, `z ↦ (1 - z) ^ (-s)` belongs to
`MemLp _ (ENNReal.ofReal p) (weightedDiskAreaMeasure α)`. -/
theorem memLp_powerSubOneFun_of_re_lt {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] {s : ℂ}
    (hs : s.re < (α + 2) / p) :
    MemLp (powerSubOneFun s) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hα : -1 < α := Fact.out
  have hsm : AEStronglyMeasurable (powerSubOneFun s) (weightedDiskAreaMeasure α) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (differentiableOn_powerSubOneFun s).continuousOn
  rw [← integrable_norm_rpow_iff hsm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  let q₁ : ℝ := max (s.re * p) ((1 + (α + 2)) / 2)
  let C : ℝ := Real.exp (|s.im| * (Real.pi / 2)) ^ p * (2 : ℝ) ^ (q₁ - s.re * p)
  refine ((integrable_one_sub_norm_rpow_weighted (α := α) (q := q₁)
      (lt_max_of_lt_right (by linarith))
      (max_lt ((lt_div_iff₀ hp0).mp hs) (by linarith))).const_mul C).mono'
    (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      ((differentiableOn_powerSubOneFun s).continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
    ?_
  filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane hz))
  have h1z_lt2 : ‖1 - z‖ < 2 := by
    have := mem_ball_zero_iff.mp hz; linarith [norm_sub_le (1 : ℂ) z, (norm_one : ‖(1 : ℂ)‖ = 1)]
  have hpow_le : ‖1 - z‖ ^ (-s.re * p) ≤ (2 : ℝ) ^ (q₁ - s.re * p) * ‖1 - z‖ ^ (-q₁) := by
    rw [show ‖1 - z‖ ^ (-s.re * p) = ‖1 - z‖ ^ (q₁ - s.re * p) * ‖1 - z‖ ^ (-q₁) by
      rw [← Real.rpow_add h1z_pos]; ring_nf]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h1z_pos.le h1z_lt2.le
      (sub_nonneg.mpr (le_max_left _ _))) (Real.rpow_nonneg h1z_pos.le _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖powerSubOneFun s z‖ ^ p
      ≤ (Real.exp (|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_powerSubOneFun_le s hz) hp0.le
    _ = Real.exp (|s.im| * (Real.pi / 2)) ^ p * ‖1 - z‖ ^ (-s.re * p) := by
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg h1z_pos.le _),
          ← Real.rpow_mul h1z_pos.le]
    _ ≤ C * ‖1 - z‖ ^ (-q₁) := by
        dsimp [C]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_pos_of_pos (Real.exp_pos _) _).le

/-- The weighted Bergman space element `z ↦ (1 - z) ^ (-s)` for `s.re < (α + 2) / p`. -/
def powerSubOne (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] (s : ℂ) (hs : s.re < (α + 2) / p) :
    DiskWeightedBergmanSpace p α :=
  mkOfDifferentiableOn p α (powerSubOneFun s) (differentiableOn_powerSubOneFun s)
    (memLp_powerSubOneFun_of_re_lt hs)

/-- Definitional expansion of `DiskWeightedBergmanSpace.powerSubOne`. -/
theorem powerSubOne_def {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] (s : ℂ)
    (hs : s.re < (α + 2) / p) (z : ℂ) :
    powerSubOne p α s hs z = (ball (0 : ℂ) 1).indicator (powerSubOneFun s) z := by
  rfl

/-- Evaluation of `DiskWeightedBergmanSpace.powerSubOne` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem powerSubOne_apply_of_mem {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] (s : ℂ)
    (hs : s.re < (α + 2) / p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    powerSubOne p α s hs z = (1 - z) ^ (-s) := by
  rw [powerSubOne_def, indicator_of_mem hz, powerSubOneFun_apply]

/-- Outside `Metric.ball (0 : ℂ) 1`, `DiskWeightedBergmanSpace.powerSubOne` vanishes. -/
@[grind =]
theorem powerSubOne_apply_of_notMem {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] (s : ℂ)
    (hs : s.re < (α + 2) / p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    powerSubOne p α s hs z = 0 := by
  rw [powerSubOne_def, indicator_of_notMem hz]

end PowerFunctions

/-! ### 2. Lower Bound and Blow-Up of $f_\gamma$ in $A_\alpha^p(\mathbb{D})$ -/

section PowerNormLowerBound

/-- Explicit pole lower bound on `‖powerSubOne p α (γ : ℂ) hγ‖ ^ p` for
`0 ≤ γ < (α + 2) / p`, valid for all `α > -1` and `1 ≤ p`. -/
theorem norm_rpow_powerSubOne_ge {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : (γ : ℂ).re < (α + 2) / p) :
    ((2 / 3 : ℝ) * min ((1 / 2 : ℝ) ^ α) ((2 : ℝ) ^ α) * (1 / 2 : ℝ) ^ (α + 2)) /
        (α + 2 - p * γ) ≤
      ‖powerSubOne p α (γ : ℂ) hγ‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hα : -1 < α := Fact.out
  have hdenom_pos : 0 < α + 2 - p * γ := by
    have : p * γ < α + 2 := by rw [mul_comm]; exact (lt_div_iff₀ hp0).mp (by simpa using hγ)
    linarith
  let f : DiskWeightedBergmanSpace p α := powerSubOne p α (γ : ℂ) hγ
  let cα : ℝ := min ((1 / 2 : ℝ) ^ α) ((2 : ℝ) ^ α)
  have hcα_pos : 0 < cα := lt_min (Real.rpow_pos_of_pos (by norm_num) α)
    (Real.rpow_pos_of_pos two_pos α)
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (-(Real.pi / 3)) (Real.pi / 3)
  have hS_sub : S ⊆ polarCoord.target := Set.prod_mono Ioo_subset_Ioi_self
    (Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hsector : ∀ q ∈ S, (1 - Complex.polarCoord.symm q ∈ ball (0 : ℂ) 1) ∧
      ((1 / 2 : ℝ) * q.1 < 1 - ‖1 - Complex.polarCoord.symm q‖ ^ 2 ∧
        1 - ‖1 - Complex.polarCoord.symm q‖ ^ 2 < 2 * q.1) := fun q ⟨⟨hr0, hr1⟩, hθ⟩ ↦ by
    have hcos : 1 / 2 < Real.cos q.2 := by
      have habs : |q.2| < Real.pi / 3 := abs_lt.mpr hθ
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, (habs.trans (by linarith [Real.pi_pos])).le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
    have hcos_le : Real.cos q.2 ≤ 1 := Real.cos_le_one q.2
    have hnormSq : ‖1 - Complex.polarCoord.symm q‖ ^ 2 =
        1 - (2 * q.1 * Real.cos q.2 - q.1 ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.polarCoord_symm_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, mul_re, mul_im, ofReal_re, ofReal_im,
        add_re, add_im, I_re, I_im]
      nlinarith [Real.sin_sq_add_cos_sq q.2]
    have hpos_lin : 0 < 2 * Real.cos q.2 - q.1 - 1 / 2 := by linarith
    have hball : 1 - Complex.polarCoord.symm q ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnormSq]
      linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hr0, mul_pos hr0 hpos_lin]
    refine ⟨hball, by rw [hnormSq]; nlinarith [mul_pos hr0 hpos_lin],
      by rw [hnormSq]; nlinarith [mul_pos hr0 hpos_lin]⟩
  have hshift : ∫⁻ w in ball (1 : ℂ) 1,
        ENNReal.ofReal (‖f (1 - w)‖ ^ p * (1 - ‖1 - w‖ ^ 2) ^ α) =
      ENNReal.ofReal (Real.pi * ‖f‖ ^ p) := by
    have hint : IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) (ball (0 : ℂ) 1)
        volume := integrable_diskAreaMeasure_iff.mp ((integrable_weightedDiskAreaMeasure_iff.mp
      f.integrable_norm_rpow).congr (ae_mem_ball_diskAreaMeasure.mono fun _ _ ↦ by
        simp [smul_eq_mul, mul_comm]))
    have hball_eq : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) =
        ENNReal.ofReal (Real.pi * ‖f‖ ^ p) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz ↦ mul_nonneg (by positivity)
            (Real.rpow_nonneg (by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]) _)),
        f.norm_rpow_eq_setIntegral_ball, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul]
    have hpre (w : ℂ) : w ∈ ball (1 : ℂ) 1 ↔ 1 - w ∈ ball (0 : ℂ) 1 := by
      simp [mem_ball, dist_eq_norm, norm_sub_rev]
    rw [← lintegral_indicator isOpen_ball.measurableSet, ← hball_eq,
      ← lintegral_indicator isOpen_ball.measurableSet,
      ← (Measure.measurePreserving_sub_left (volume : Measure ℂ) 1).lintegral_comp_emb
        (Homeomorph.subLeft (1 : ℂ)).measurableEmbedding (fun z : ℂ ↦ (ball (0 : ℂ) 1).indicator
          (fun u ↦ ENNReal.ofReal (‖f u‖ ^ p * (1 - ‖u‖ ^ 2) ^ α)) z)]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ ball (1 : ℂ) 1
    · rw [indicator_of_mem hw, indicator_of_mem ((hpre w).mp hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (mt (hpre w).mpr hw)]
  have hpolar_le : ∫⁻ q in S, ENNReal.ofReal (cα * q.1 ^ (α + 1 - p * γ)) ≤
      ENNReal.ofReal (Real.pi * ‖f‖ ^ p) := by
    rw [← hshift, ← lintegral_indicator isOpen_ball.measurableSet,
      ← Complex.lintegral_comp_polarCoord_symm]
    calc ∫⁻ q in S, ENNReal.ofReal (cα * q.1 ^ (α + 1 - p * γ))
        = ∫⁻ q in polarCoord.target,
            S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal (cα * q.1 ^ (α + 1 - p * γ))) q := by
          rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
            inter_eq_left.mpr hS_sub]
      _ ≤ ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • (ball (1 : ℂ) 1).indicator
            (fun w : ℂ ↦ ENNReal.ofReal (‖f (1 - w)‖ ^ p * (1 - ‖1 - w‖ ^ 2) ^ α))
            (Complex.polarCoord.symm q) := by
          refine setLIntegral_mono' polarCoord.open_target.measurableSet fun q _ ↦ ?_
          by_cases hqS : q ∈ S
          · obtain ⟨hball, hgap1, hgap2⟩ := hsector q hqS
            have hw1 : Complex.polarCoord.symm q ∈ ball (1 : ℂ) 1 := by
              simpa [mem_ball, dist_eq_norm, norm_sub_rev, sub_zero] using hball
            have hr0 : 0 < q.1 := hqS.1.1
            have hwn : ‖Complex.polarCoord.symm q‖ = q.1 := by
              rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
            have hf_norm : ‖f (1 - Complex.polarCoord.symm q)‖ ^ p = q.1 ^ (-p * γ) := by
              dsimp only [f]
              rw [powerSubOne_apply_of_mem _ _ hball, sub_sub_cancel,
                Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp (by rw [hwn]; exact hr0)),
                neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, mul_zero, Real.exp_zero, div_one,
                hwn, ← Real.rpow_mul hr0.le, mul_comm (-γ) p, mul_neg, ← neg_mul]
            have hwt_le : cα * q.1 ^ α ≤ (1 - ‖1 - Complex.polarCoord.symm q‖ ^ 2) ^ α := by
              rcases le_or_gt 0 α with hα0 | hα0
              · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _)
                  (Real.rpow_nonneg hr0.le _)).trans_eq (Real.mul_rpow (by norm_num) hr0.le).symm
                  ).trans (Real.rpow_le_rpow (by positivity) hgap1.le hα0)
              · exact ((mul_le_mul_of_nonneg_right (min_le_right _ _)
                  (Real.rpow_nonneg hr0.le _)).trans_eq (Real.mul_rpow zero_le_two hr0.le).symm
                  ).trans (Real.rpow_le_rpow_of_nonpos (by linarith) hgap2.le hα0.le)
            have hrpow_id :
                q.1 ^ (α + 1 - p * γ) = q.1 * (q.1 ^ (-p * γ) * q.1 ^ α) := by
              calc q.1 ^ (α + 1 - p * γ)
                  = q.1 ^ (1 + (-p * γ + α)) := by congr 1; ring
                _ = q.1 ^ (1 : ℝ) * q.1 ^ (-p * γ + α) := Real.rpow_add hr0 1 (-p * γ + α)
                _ = q.1 * (q.1 ^ (-p * γ) * q.1 ^ α) := by
                    rw [Real.rpow_one, Real.rpow_add hr0 (-p * γ) α]
            rw [indicator_of_mem hqS, indicator_of_mem hw1, smul_eq_mul,
              ← ENNReal.ofReal_mul hr0.le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hrpow_id, show cα * (q.1 * (q.1 ^ (-p * γ) * q.1 ^ α)) =
              q.1 * (q.1 ^ (-p * γ) * (cα * q.1 ^ α)) by ring, hf_norm]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwt_le
              (Real.rpow_nonneg hr0.le _)) hr0.le
          · rw [indicator_of_notMem hqS]; exact bot_le
  have hS_eval : ∫⁻ q in S, ENNReal.ofReal (cα * q.1 ^ (α + 1 - p * γ)) =
      ENNReal.ofReal (cα * (2 * Real.pi / 3) *
        ((1 / 2 : ℝ) ^ (α + 2 - p * γ) / (α + 2 - p * γ))) := by
    have hm : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (cα * q.1 ^ (α + 1 - p * γ))) :=
      (measurable_const.mul (measurable_fst.pow_const _)).ennreal_ofReal
    have hrad_int : IntegrableOn (fun r : ℝ ↦ cα * r ^ (α + 1 - p * γ)) (Ioo (0 : ℝ) (1 / 2))
        volume := ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by linarith)).const_mul cα
    have hr_eval : ∫ r in Ioo (0 : ℝ) (1 / 2), cα * r ^ (α + 1 - p * γ) =
        cα * ((1 / 2 : ℝ) ^ (α + 2 - p * γ) / (α + 2 - p * γ)) := by
      rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
        show α + 1 - p * γ + 1 = α + 2 - p * γ by ring]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
      show Real.pi / 3 + Real.pi / 3 = 2 * Real.pi / 3 by ring]
    rw [lintegral_mul_const _ ((measurable_id'.pow_const _).const_mul cα).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hrad_int ((ae_restrict_mem measurableSet_Ioo).mono
        fun r hr ↦ mul_nonneg hcα_pos.le (Real.rpow_nonneg hr.1.le _)),
      hr_eval, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hS_eval] at hpolar_le
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Real.pi_pos.le
    (Real.rpow_nonneg (norm_nonneg _) _))).mp hpolar_le
  have hhalf_le : (1 / 2 : ℝ) ^ (α + 2) ≤ (1 / 2 : ℝ) ^ (α + 2 - p * γ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by linarith [mul_nonneg hp0.le hγ0])
  have hdiv := div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hhalf_le hdenom_pos.le)
    (by positivity : 0 ≤ cα * (2 * Real.pi / 3))).trans hreal_le) Real.pi_pos.le
  rw [mul_div_cancel_left₀ _ Real.pi_pos.ne'] at hdiv
  exact le_trans (le_of_eq (by dsimp [cα]; field_simp [Real.pi_pos.ne'])) hdiv

/-- Divergence of `‖powerSubOne p α (γ : ℂ) hγ‖` to `+∞` as `γ ↑ (α + 2) / p`. -/
theorem tendsto_norm_powerSubOne_atTop {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] :
    Tendsto (fun γ : ℝ ↦
        if hγ : (γ : ℂ).re < (α + 2) / p then ‖powerSubOne p α (γ : ℂ) hγ‖ else 0)
      (𝓝[<] ((α + 2) / p)) atTop := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hα : -1 < α := Fact.out
  let C : ℝ := (2 / 3 : ℝ) * min ((1 / 2 : ℝ) ^ α) ((2 : ℝ) ^ α) * (1 / 2 : ℝ) ^ (α + 2)
  have hC_pos : 0 < C := by
    have hm : 0 < min ((1 / 2 : ℝ) ^ α) ((2 : ℝ) ^ α) :=
      lt_min (Real.rpow_pos_of_pos (by norm_num) α) (Real.rpow_pos_of_pos two_pos α)
    dsimp [C]; positivity
  have hden_lim : Tendsto (fun γ : ℝ ↦ α + 2 - p * γ) (𝓝[<] ((α + 2) / p)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : α + 2 - p * ((α + 2) / p) = 0 := by field_simp [hp0.ne']; ring
      exact h0 ▸ ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ < (α + 2) / p)
      have : p * γ < α + 2 := by rw [mul_comm]; exact (lt_div_iff₀ hp0).mp hγ
      exact mem_Ioi.mpr (by linarith)
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (by positivity : 0 < 1 / p)).comp
    (Filter.Tendsto.const_mul_atTop hC_pos (tendsto_inv_nhdsGT_zero.comp hden_lim)))
  filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds (div_pos (by linarith) hp0)),
    self_mem_nhdsWithin] with γ hγ0 (hγlt : γ < (α + 2) / p)
  have hγc : (γ : ℂ).re < (α + 2) / p := by simpa using hγlt
  simp only [hγc, ↓reduceDIte]
  have hmul : p * γ < α + 2 := by rw [mul_comm]; exact (lt_div_iff₀ hp0).mp hγlt
  have hpow := Real.rpow_le_rpow (div_nonneg hC_pos.le (by linarith))
    (norm_rpow_powerSubOne_ge hγ0 hγc) (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow

end PowerNormLowerBound

/-! ### 3. Holomorphic Integral Representation of $\mathcal{H} f_\gamma$ -/

section HolomorphicIntegralRep

private def eulerKernelIntegral (γ : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioo (0 : ℝ) 1, ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ)

private lemma norm_cpow_ofReal {w : ℂ} (hw : w ≠ 0) (r : ℝ) : ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [Complex.norm_cpow_of_ne_zero hw, ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]

private lemma integral_Ioo_ofReal_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) :
    ∫ u in Ioo (0 : ℝ) 1, (f u : ℂ) = ((∫ u in Ioo (0 : ℝ) 1, f u : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

private lemma one_sub_mul_re_ge {R u : ℝ} (hR0 : 0 ≤ R) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : 1 - R ≤ (1 - (u : ℂ) * z).re := by
  have hre : z.re ≤ R := (Complex.re_le_norm z).trans (mem_ball_zero_iff.mp hz).le
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; nlinarith

private lemma norm_one_sub_mul_cpow_le {c R u : ℝ} (hc : c ≤ 0) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    ‖(1 - (u : ℂ) * z) ^ (c : ℂ)‖ ≤ (1 - R) ^ c := by
  have hre := one_sub_mul_re_ge hR0 hu0 hu1 hz
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  rw [norm_cpow_ofReal (slitPlane_ne_zero (Or.inl (h1R.trans_le hre)))]
  exact Real.rpow_le_rpow_of_nonpos h1R (hre.trans (Complex.re_le_norm _)) hc

private lemma integrableOn_Ioo_rpow_neg {γ : ℝ} (hγ1 : γ < 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-γ)) (Ioo (0 : ℝ) 1) volume :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)

private lemma integrableOn_eulerKernel {γ : ℝ} (hγ1 : γ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    IntegrableOn (fun u : ℝ ↦
      ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) volume := by
  let R : ℝ := (1 + ‖z‖) / 2
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hcont : ContinuousOn (fun u : ℝ ↦
      ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const fun u
      (hu : u ∈ Ioo 0 1) ↦ Or.inl hu.1.ne')).mul
      ((continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.mul
        continuousOn_const)).cpow_const fun u (hu : u ∈ Ioo 0 1) ↦ Or.inl
          ((sub_pos.mpr hR1).trans_le (one_sub_mul_re_ge hR0 hu.1.le hu.2.le hzR)))
  refine ((integrableOn_Ioo_rpow_neg hγ1).const_mul ((1 - R) ^ (γ - 1))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_one_sub_mul_cpow_le (by linarith) hR0 hR1 hu.1.le hu.2.le hzR)
    (Real.rpow_nonneg hu.1.le _)

private lemma differentiableOn_eulerKernelIntegral {γ : ℝ} (hγ1 : γ < 1) :
    DifferentiableOn ℂ (eulerKernelIntegral γ) (ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  let R : ℝ := (1 + ‖z₀‖) / 2
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz₀]
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  let δ : ℝ := R - ‖z₀‖
  have hδ : 0 < δ := by dsimp [δ, R]; linarith [mem_ball_zero_iff.mp hz₀]
  have hball_sub : ball z₀ δ ⊆ ball (0 : ℂ) R := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
    have h := norm_add_le (z - z₀) z₀; rw [sub_add_cancel] at h; dsimp [δ] at hz; linarith
  let F : ℂ → ℝ → ℂ := fun z u ↦
    ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z u ↦
    ((u ^ (-γ) : ℝ) : ℂ) * (-((γ - 1 : ℝ) : ℂ) * (u : ℂ) * (1 - (u : ℂ) * z) ^ ((γ - 2 : ℝ) : ℂ))
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.rpow_const fun u
      (hu : u ∈ Ioo 0 1) ↦ Or.inl hu.1.ne')).mul ((continuousOn_const.mul
        Complex.continuous_ofReal.continuousOn).mul ((continuousOn_const.sub
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).cpow_const fun u
            (hu : u ∈ Ioo 0 1) ↦ Or.inl (h1R.trans_le
              (one_sub_mul_re_ge hR0 hu.1.le hu.2.le (hball_sub (mem_ball_self hδ))))))
      ).aestronglyMeasurable measurableSet_Ioo
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (ball_mem_nhds z₀ hδ) (eventually_nhds_iff.mpr ⟨ball z₀ δ, fun z hz ↦
      (integrableOn_eulerKernel hγ1 (ball_subset_ball hR1.le
        (hball_sub hz))).aestronglyMeasurable, isOpen_ball, mem_ball_self hδ⟩)
    (integrableOn_eulerKernel hγ1 hz₀) hF'_meas
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu z hz ↦ by
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_mul, norm_neg,
        Complex.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_of_nonneg hu.1.le]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hu.2.le
        (abs_nonneg _)) (norm_one_sub_mul_cpow_le (by linarith) hR0 hR1 hu.1.le hu.2.le
        (hball_sub hz)) (norm_nonneg _) (by positivity)) (Real.rpow_nonneg hu.1.le _)).trans_eq
        (by ring))
    ((integrableOn_Ioo_rpow_neg hγ1).const_mul (|γ - 1| * (1 - R) ^ (γ - 2)))
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu z hz ↦ by
      have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - (u : ℂ) * w) (-(u : ℂ)) z := by
        simpa using ((hasDerivAt_id z).const_mul (u : ℂ)).const_sub 1
      refine ((hd1.cpow_const (c := ((γ - 1 : ℝ) : ℂ)) (Or.inl (h1R.trans_le
        (one_sub_mul_re_ge hR0 hu.1.le hu.2.le (hball_sub hz))))).const_mul
        ((u ^ (-γ) : ℝ) : ℂ)).congr_deriv ?_
      rw [show ((γ - 1 : ℝ) : ℂ) - 1 = ((γ - 2 : ℝ) : ℂ) by push_cast; ring]
      dsimp only [F']; ring)).2
  exact ((show (fun z ↦ ∫ u in Ioo (0 : ℝ) 1, F z u) = eulerKernelIntegral γ from rfl) ▸
    hres).differentiableAt.differentiableWithinAt

private lemma tendsto_setIntegral_Ioo_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} (hF : IntegrableOn F (Ioo (0 : ℝ) 1) volume)
    {a b : ℕ → ℝ} (hsub : ∀ n, Ioo (a n) (b n) ⊆ Ioo (0 : ℝ) 1)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ x in Ioo (a n) (b n), F x) atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, F x)) := by
  have hind (n : ℕ) : ∫ x in Ioo (a n) (b n), F x =
      ∫ x in Ioo (0 : ℝ) 1, (Ioo (a n) (b n)).indicator F x := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (hsub n)]
  simp_rw [hind]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖)
    (fun n ↦ hF.aestronglyMeasurable.indicator measurableSet_Ioo) hF.norm
    (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun _ _ ↦ norm_indicator_le_norm_self _ _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ tendsto_const_nhds.congr'
      ((((tendsto_order.mp ha).2 x hx.1).and ((tendsto_order.mp hb).1 x hx.2)).mono
        fun n hn ↦ (indicator_of_mem hn F).symm))

private lemma integrableOn_realHilbertKernel {γ x : ℝ} (hγ1 : γ < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-γ) / (1 - t * x)) (Ioo (0 : ℝ) 1) volume := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1 : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-γ)) (Ioo (0 : ℝ) 1) volume :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := 1 - γ)).mpr
      ⟨zero_lt_one, by linarith⟩).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  refine (h1.div_const (1 - x)).mono' ((((continuousOn_const.sub continuousOn_id).rpow_const
    fun t (ht : t ∈ Ioo 0 1) ↦ Or.inl (sub_pos.mpr ht.2).ne').div (continuousOn_const.sub
    (continuousOn_id.mul continuousOn_const)) fun t (ht : t ∈ Ioo 0 1) ↦
    (by nlinarith [ht.1, ht.2, hx0, hx1] : 0 < 1 - t * x).ne').aestronglyMeasurable
    measurableSet_Ioo) ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
  have hden : 1 - x ≤ 1 - t * x := by nlinarith [ht.1, ht.2, hx0]
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    (h1x.trans_le hden).le)]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) h1x hden

private lemma integrableOn_realEulerProd {γ x : ℝ} (hγ1 : γ < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-γ) * (1 - u * x) ^ (γ - 1)) (Ioo (0 : ℝ) 1) volume := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  refine ((integrableOn_Ioo_rpow_neg hγ1).const_mul ((1 - x) ^ (γ - 1))).mono'
    (((continuousOn_id.rpow_const fun u (hu : u ∈ Ioo 0 1) ↦ Or.inl hu.1.ne').mul
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
        fun u (hu : u ∈ Ioo 0 1) ↦ Or.inl (by nlinarith [hu.1, hu.2, hx0, hx1] :
          0 < 1 - u * x).ne')).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
  have hden : 1 - x ≤ 1 - u * x := by nlinarith [hu.1, hu.2, hx0]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
    (Real.rpow_nonneg (h1x.trans_le hden).le _)), mul_comm ((1 - x) ^ (γ - 1))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1x hden (by linarith))
    (Real.rpow_nonneg hu.1.le _)

private lemma eulerKernelIntegral_real_eq {γ x : ℝ} (hγ1 : γ < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (-γ) / (1 - t * x) =
      (1 - x) ^ (-γ) * ∫ u in Ioo (0 : ℝ) 1, u ^ (-γ) * (1 - u * x) ^ (γ - 1) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  let φ : ℝ → ℝ := fun u ↦ (1 - u) / (1 - u * x)
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (-γ) / (1 - t * x)
  have hsub_ε : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ∫ t in Ioo (φ (1 - ε)) (φ ε), g t =
        (1 - x) ^ (-γ) * ∫ u in Ioo ε (1 - ε), u ^ (-γ) * (1 - u * x) ^ (γ - 1) := by
    intro ε hε0 hε1
    have hε_lt : ε < 1 - ε := by linarith
    have hu_den : ∀ u ∈ Icc ε (1 - ε), 0 < 1 - u * x := fun u hu ↦ by nlinarith [hu.1, hu.2]
    have hφ_maps : φ '' uIcc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := by
      rintro _ ⟨u, hu, rfl⟩
      rw [uIcc_of_le hε_lt.le] at hu
      have hd := hu_den u hu
      have h1φ : 1 - φ u = u * (1 - x) / (1 - u * x) := by dsimp [φ]; field_simp [hd.ne']; ring
      exact ⟨div_pos (by linarith [hu.2]) hd,
        sub_pos.mp (h1φ ▸ div_pos (mul_pos (by linarith [hu.1]) h1x) hd)⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (g := g)
      (f' := fun u ↦ -(1 - x) / (1 - u * x) ^ 2) (fun u hu ↦ by
        rw [uIcc_of_le hε_lt.le] at hu
        refine (((hasDerivAt_id u).const_sub 1).div (((hasDerivAt_id u).mul_const x).const_sub 1)
          (hu_den u hu).ne').congr_deriv ?_
        dsimp only [id_eq]; field_simp [(hu_den u hu).ne']; ring)
      (by rw [uIcc_of_le hε_lt.le]
          exact continuousOn_const.div ((continuousOn_const.sub
            (continuousOn_id.mul continuousOn_const)).pow 2) fun u hu ↦
            pow_ne_zero 2 (hu_den u hu).ne')
      ((((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 1) ↦
          Or.inl (sub_pos.mpr ht.2).ne').div (continuousOn_const.sub
          (continuousOn_id.mul continuousOn_const)) fun t (ht : t ∈ Ioo 0 1) ↦
          (by nlinarith [ht.1, ht.2] : 0 < 1 - t * x).ne').mono hφ_maps)
    have hφ_lt : φ (1 - ε) < φ ε := by
      have hd1 : 0 < 1 - ε * x := by nlinarith
      have hd2 : 0 < 1 - (1 - ε) * x := by nlinarith
      dsimp [φ]; rw [div_lt_div_iff₀ hd2 hd1]; nlinarith
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hφ_lt.le,
      intervalIntegral.integral_symm, ← hcomp,
      ← intervalIntegral.integral_neg (f := fun u ↦ (g ∘ φ) u * (-(1 - x) / (1 - u * x) ^ 2)),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε_lt.le,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hε_lt.le] at hu
    have hu0 : 0 < u := hε0.trans_le hu.1
    have hd := hu_den u hu
    have h1φ : 1 - φ u = u * (1 - x) / (1 - u * x) := by dsimp [φ]; field_simp [hd.ne']; ring
    have h1φx : 1 - φ u * x = (1 - x) / (1 - u * x) := by dsimp [φ]; field_simp [hd.ne']; ring
    have hpow_hd : ((1 - u * x) ^ (-γ))⁻¹ * (1 - u * x)⁻¹ = (1 - u * x) ^ (γ - 1) := by
      rw [← Real.rpow_neg hd.le, neg_neg, ← Real.rpow_neg_one, ← Real.rpow_add hd]; ring_nf
    dsimp only [Function.comp_def, g]
    rw [h1φ, h1φx, Real.div_rpow (mul_nonneg hu0.le h1x.le) hd.le, Real.mul_rpow hu0.le h1x.le,
      ← hpow_hd]
    field_simp [h1x.ne', hd.ne', (Real.rpow_pos_of_pos hd (-γ)).ne']
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε_half (n : ℕ) : ε n < 1 / 2 := by
    dsimp [ε]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hφ_lim0 : Tendsto (fun n ↦ φ (1 - ε n)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 (1 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hε_lim
      rwa [sub_zero] at h
    have hnum : Tendsto (fun n ↦ 1 - (1 - ε n)) atTop (𝓝 (0 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      rwa [sub_self] at h
    have hden : Tendsto (fun n ↦ 1 - (1 - ε n) * x) atTop (𝓝 (1 - 1 * x)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.mul tendsto_const_nhds)
    have hdiv := hnum.div hden (by rw [one_mul]; exact h1x.ne')
    rw [zero_div] at hdiv
    exact hdiv
  have hφ_lim1 : Tendsto (fun n ↦ φ (ε n)) atTop (𝓝 (1 : ℝ)) := by
    have hnum : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 (1 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hε_lim
      rwa [sub_zero] at h
    have hden : Tendsto (fun n ↦ 1 - ε n * x) atTop (𝓝 (1 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hε_lim.mul (tendsto_const_nhds (x := x)))
      rwa [zero_mul, sub_zero] at h
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hLHS_lim := tendsto_setIntegral_Ioo_of_tendsto
    (integrableOn_realHilbertKernel hγ1 hx0 hx1) (a := fun n ↦ φ (1 - ε n))
    (b := fun n ↦ φ (ε n)) (fun n t ht ↦ by
      have hd1 : 0 < 1 - ε n * x := by nlinarith [hε_pos n, hε_half n]
      have hd2 : 0 < 1 - (1 - ε n) * x := by nlinarith [hε_pos n, hε_half n]
      have h0 : 0 < φ (1 - ε n) := div_pos (by linarith [hε_pos n]) hd2
      have h1 : φ (ε n) < 1 := by dsimp [φ]; rw [div_lt_one hd1]; nlinarith [hε_pos n]
      exact ⟨h0.trans ht.1, ht.2.trans h1⟩) hφ_lim0 hφ_lim1
  have hb_lim : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 (1 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hε_lim
    rwa [sub_zero] at h
  have hRHS_lim := (tendsto_const_nhds (x := (1 - x) ^ (-γ))).mul
    (tendsto_setIntegral_Ioo_of_tendsto (integrableOn_realEulerProd hγ1 hx0 hx1)
      (a := ε) (b := fun n ↦ 1 - ε n) (fun n u hu ↦
        ⟨(hε_pos n).trans hu.1, hu.2.trans (by linarith [hε_pos n])⟩)
      hε_lim hb_lim)
  exact tendsto_nhds_unique hLHS_lim
    (hRHS_lim.congr fun n ↦ (hsub_ε (hε_pos n) (hε_half n)).symm)

/-- **Holomorphic integral representation**: for `1 < α + 2 < p`, `0 < γ < (α + 2) / p`, and
`z ∈ Metric.ball (0 : ℂ) 1`,
`hilbertMatrixCLM p α hα2 hpα (powerSubOne p α (γ : ℂ) hγ) z =
  (1 - z) ^ (-(γ : ℂ)) * ∫ u in Ioo 0 1, ((u ^ (-γ) : ℝ) : ℂ) * (1 - u * z) ^ (γ - 1)`. -/
theorem hilbertMatrixCLM_powerSubOne_eq {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : (γ : ℂ).re < (α + 2) / p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hilbertMatrixCLM p α hα2 hpα (powerSubOne p α (γ : ℂ) hγ) z =
      (1 - z) ^ (-(γ : ℂ)) *
        ∫ u in Ioo (0 : ℝ) 1, ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hγ1 : γ < 1 := (by simpa using hγ : γ < (α + 2) / p).trans ((div_lt_one hp0).mpr hpα)
  let f : DiskWeightedBergmanSpace p α := powerSubOne p α (γ : ℂ) hγ
  let F₁ : ℂ → ℂ := hilbertMatrixFun f
  let F₂ : ℂ → ℂ := fun w ↦ powerSubOneFun (γ : ℂ) w * eulerKernelIntegral γ w
  have hA₁ : AnalyticOnNhd ℂ F₁ (ball (0 : ℂ) 1) :=
    (differentiableOn_hilbertMatrixFun hpα f).analyticOnNhd isOpen_ball
  have hA₂ : AnalyticOnNhd ℂ F₂ (ball (0 : ℂ) 1) :=
    ((differentiableOn_powerSubOneFun (γ : ℂ)).mul
      (differentiableOn_eulerKernelIntegral hγ1)).analyticOnNhd isOpen_ball
  have h_real : ∀ x ∈ Ioo (0 : ℝ) 1, F₁ (x : ℂ) = F₂ (x : ℂ) := fun x hx ↦ by
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hLHS : F₁ (x : ℂ) = ((∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (-γ) / (1 - t * x) : ℝ) : ℂ) := by
      dsimp only [F₁]
      rw [hilbertMatrixFun_apply, ← integral_Ioo_ofReal_eq
        (integrableOn_realHilbertKernel hγ1 hx.1 hx.2)]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]
        exact ht.2
      rw [powerSubOne_apply_of_mem _ _ ht_mem, Complex.ofReal_div, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (sub_pos.mpr ht.2).le,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    have hRHS : F₂ (x : ℂ) =
        (((1 - x) ^ (-γ) * ∫ u in Ioo (0 : ℝ) 1, u ^ (-γ) * (1 - u * x) ^ (γ - 1) : ℝ) : ℂ) := by
      dsimp only [F₂, eulerKernelIntegral]
      rw [powerSubOneFun_apply, Complex.ofReal_mul,
        ← integral_Ioo_ofReal_eq (integrableOn_realEulerProd hγ1 hx.1 hx.2)]
      congr 1
      · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow h1x.le]
      · refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
          ← Complex.ofReal_cpow (by nlinarith [hu.1, hu.2, hx.1, hx.2] : 0 ≤ 1 - u * x)]
    rw [hLHS, hRHS, eulerKernelIntegral_real_eq hγ1 hx.1 hx.2]
  let rseq : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / ((n : ℝ) + 4)
  have hseq_lim : Tendsto (fun n ↦ (rseq n : ℂ)) atTop (𝓝[≠] (1 / 2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h ↦ ?_⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      have h1 : Tendsto rseq atTop (𝓝 (1 / 2 : ℝ)) := by
        have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0
        rw [add_zero] at h
        exact h
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] using hc
    · have h' := congrArg Complex.re h
      simp only [rseq, ofReal_re, one_div, Complex.inv_re, Complex.re_ofNat, normSq_ofNat,
        div_self_mul_self'] at h'
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 4)]
  have hev : ∀ᶠ n in atTop, F₁ (rseq n : ℂ) = F₂ (rseq n : ℂ) :=
    Eventually.of_forall fun n ↦ h_real (rseq n) ⟨by dsimp [rseq]; positivity, by
      dsimp [rseq]
      linarith [div_lt_div_of_pos_left zero_lt_one zero_lt_two
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) < (n : ℝ) + 4)]⟩
  rw [hilbertMatrixCLM_apply_of_mem hα2 hpα f hz]
  exact hA₁.eqOn_of_preconnected_of_frequently_eq hA₂ (convex_ball (0 : ℂ) 1).isPreconnected
    (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1)
    (hseq_lim.frequently hev.frequently) hz

end HolomorphicIntegralRep

/-! ### 4. Karapetrović Operator-Norm Lower Bound -/

section KarapetrovicLowerBound

private def eulerRemFun (γ : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ((u ^ (-γ) : ℝ) : ℂ) *
    ((1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ) - (1 - (u : ℂ)) ^ ((γ - 1 : ℝ) : ℂ))

private def eulerRemainder (γ : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioo (0 : ℝ) 1, eulerRemFun γ z u

private lemma integrableOn_eulerConst {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IntegrableOn (fun u : ℝ ↦ ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ)) ^ ((γ - 1 : ℝ) : ℂ))
      (Ioo (0 : ℝ) 1) volume := by
  refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp
    (integrableOn_Ioo_rpow_sub_one_mul_one_sub_neg (s := 1 - γ)
      (sub_pos.mpr hγ1) (by linarith))) (fun u hu ↦ ?_) measurableSet_Ioo
  change ((u ^ (1 - γ - 1) * (1 - u) ^ (-(1 - γ)) : ℝ) : ℂ) =
    ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ)) ^ ((γ - 1 : ℝ) : ℂ)
  rw [show (1 - γ) - 1 = -γ by ring, show -(1 - γ) = γ - 1 by ring, Complex.ofReal_mul,
    Complex.ofReal_cpow (sub_pos.mpr hu.2).le, Complex.ofReal_sub, Complex.ofReal_one]

private lemma integrableOn_eulerRemFun {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IntegrableOn (eulerRemFun γ z) (Ioo (0 : ℝ) 1) volume :=
  ((integrableOn_eulerKernel hγ1 hz).sub (integrableOn_eulerConst hγ0 hγ1)).congr_fun
    (fun _ _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioo

private lemma eulerKernelIntegral_eq_add_remainder {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    eulerKernelIntegral γ z =
      ((Real.pi / Real.sin (Real.pi * γ) : ℝ) : ℂ) + eulerRemainder γ z := by
  have h_eval : ∫ u in Ioo (0 : ℝ) 1,
      ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ)) ^ ((γ - 1 : ℝ) : ℂ) =
      ((Real.pi / Real.sin (Real.pi * γ) : ℝ) : ℂ) := by
    rw [show Real.sin (Real.pi * γ) = Real.sin (Real.pi * (1 - γ)) by
        rw [mul_sub, mul_one, Real.sin_pi_sub],
      ← integral_Ioo_rpow_sub_one_mul_one_sub_neg (s := 1 - γ) (sub_pos.mpr hγ1) (by linarith),
      ← integral_Ioo_ofReal_eq (integrableOn_Ioo_rpow_sub_one_mul_one_sub_neg (s := 1 - γ)
        (sub_pos.mpr hγ1) (by linarith))]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_cpow (sub_pos.mpr hu.2).le, show (1 - γ) - 1 = -γ by ring,
      show -(1 - γ) = γ - 1 by ring]
  have hrem_eq : eulerRemainder γ z =
      (∫ u in Ioo (0 : ℝ) 1, ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ)) -
        ∫ u in Ioo (0 : ℝ) 1, ((u ^ (-γ) : ℝ) : ℂ) * (1 - (u : ℂ)) ^ ((γ - 1 : ℝ) : ℂ) := by
    rw [← integral_sub (integrableOn_eulerKernel hγ1 hz) (integrableOn_eulerConst hγ0 hγ1)]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_sub _ _ _
  rw [eulerKernelIntegral, hrem_eq, h_eval]; ring

private lemma norm_eulerRemFun_le {γ u : ℝ} (hγ1 : γ < 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖eulerRemFun γ z u‖ ≤ 2 * (u ^ (-γ) * (1 - u) ^ (γ - 1)) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hz1 : z.re ≤ 1 := (Complex.re_le_norm z).trans (mem_ball_zero_iff.mp hz).le
  have hre : 1 - u ≤ (1 - (u : ℂ) * z).re := by
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; nlinarith [hu.1]
  have h1 : ‖(1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ)‖ ≤ (1 - u) ^ (γ - 1) := by
    rw [norm_cpow_ofReal (slitPlane_ne_zero (Or.inl (h1u.trans_le hre)))]
    exact Real.rpow_le_rpow_of_nonpos h1u (hre.trans (Complex.re_le_norm _)) (by linarith)
  have h2 : ‖(1 - (u : ℂ)) ^ ((γ - 1 : ℝ) : ℂ)‖ = (1 - u) ^ (γ - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow h1u.le,
      Complex.norm_of_nonneg (Real.rpow_nonneg h1u.le _)]
  have hdiff : ‖(1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ) - (1 - (u : ℂ)) ^ ((γ - 1 : ℝ) : ℂ)‖ ≤
      2 * (1 - u) ^ (γ - 1) := by
    have htri := norm_sub_le ((1 - (u : ℂ) * z) ^ ((γ - 1 : ℝ) : ℂ))
      ((1 - (u : ℂ)) ^ ((γ - 1 : ℝ) : ℂ))
    linarith
  dsimp only [eulerRemFun]; rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
  exact (mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hu.1.le _)).trans_eq (by ring)

private lemma norm_eulerRemainder_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖eulerRemainder γ z‖ ≤ 2 * (Real.pi / Real.sin (Real.pi * γ)) := by
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ1
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (integrableOn_eulerRemFun hγ0 hγ1 hz).norm
    ((integrableOn_Ioo_rpow_sub_one_mul_one_sub_neg (s := 1 - γ) h1γ0 (by linarith)).const_mul 2)
    measurableSet_Ioo fun u hu ↦ by
      simpa [show (1 - γ) - 1 = -γ by ring, show -(1 - γ) = γ - 1 by ring] using
        norm_eulerRemFun_le hγ1 hu hz).trans_eq ?_)
  rw [integral_const_mul,
    integral_Ioo_rpow_sub_one_mul_one_sub_neg (s := 1 - γ) h1γ0 (by linarith),
    show Real.pi * (1 - γ) = Real.pi - Real.pi * γ by ring, Real.sin_pi_sub]

private lemma exists_delta_norm_eulerRemainder_le {s₁ s₀ ε : ℝ} (hs₁ : 0 < s₁) (hs₁₀ : s₁ < s₀)
    (hs₀ : s₀ < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ γ ∈ Icc s₁ s₀, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball (1 : ℂ) δ,
      ‖eulerRemainder γ z‖ ≤ ε := by
  let w : ℝ → ℝ := fun u ↦ u ^ (-s₀) * (1 - u) ^ (s₁ - 1)
  have hw_int : IntegrableOn (fun u : ℝ ↦ 2 * w u) (Ioo (0 : ℝ) 1) volume :=
    (((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - s₀) (b := s₁)).mpr
      ⟨sub_pos.mpr hs₀, hs₁⟩).congr_fun (fun u _ ↦ by dsimp [w]; ring_nf)
      measurableSet_Ioo).const_mul 2
  let ηseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hη_half (n : ℕ) : ηseq n < 1 / 2 := by
    dsimp [ηseq]; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hη_lim : Tendsto ηseq atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have htail_lim : Tendsto (fun n : ℕ ↦ ∫ u in Ioo (1 - ηseq n) 1, 2 * w u) atTop (𝓝 0) := by
    have hind (n : ℕ) : ∫ u in Ioo (1 - ηseq n) 1, 2 * w u =
        ∫ u in Ioo (0 : ℝ) 1, (Ioo (1 - ηseq n) 1).indicator (fun u ↦ 2 * w u) u := by
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_left (by linarith [hη_half n]))]
    simp_rw [hind]
    have hlim := tendsto_integral_of_dominated_convergence (fun u ↦ ‖2 * w u‖)
      (fun _ ↦ hw_int.aestronglyMeasurable.indicator measurableSet_Ioo) hw_int.norm
      (fun _ ↦ (ae_restrict_mem measurableSet_Ioo).mono fun _ _ ↦ norm_indicator_le_norm_self _ _)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ tendsto_const_nhds.congr'
        (((tendsto_order.mp hη_lim).2 (1 - u) (sub_pos.mpr hu.2)).mono
          fun n hn ↦ (indicator_of_notMem (s := Ioo (1 - ηseq n) 1)
            (fun (h : u ∈ Ioo (1 - ηseq n) 1) ↦ by linarith [h.1]) (fun u ↦ 2 * w u)).symm))
    simpa only [integral_zero] using hlim
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htail_lim).2 (ε / 2) (by linarith)).exists
  let η : ℝ := ηseq N
  have hη0 : 0 < η := by dsimp [η, ηseq]; positivity
  have hη1 : η < 1 / 2 := hη_half N
  let δ : ℝ := min 1 ((ε / 2) / ((1 - s₀)⁻¹ * η ^ (-2 : ℝ) + 1))
  have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  refine ⟨δ, hδ0, fun γ hγ z ⟨hzB, hzδ⟩ ↦ ?_⟩
  have hγ0 : 0 < γ := hs₁.trans_le hγ.1
  have hγ1 : γ < 1 := hγ.2.trans_lt hs₀
  have hRem_int := integrableOn_eulerRemFun hγ0 hγ1 hzB
  have hsplit : eulerRemainder γ z = (∫ u in Ioo (0 : ℝ) (1 - η), eulerRemFun γ z u) +
      ∫ u in Ioo (1 - η) 1, eulerRemFun γ z u := by
    have hIoc := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hRem_int
    dsimp only [eulerRemainder]; simp only [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ 1 - η) (by linarith : 1 - η ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hIoc.mono_set (Ioc_subset_Ioc_right (by linarith)))
        (hIoc.mono_set (Ioc_subset_Ioc_left (by linarith)))]
  have htail_bd : ‖∫ u in Ioo (1 - η) 1, eulerRemFun γ z u‖ ≤ ε / 2 := by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (hRem_int.mono_set (Ioo_subset_Ioo_left (by linarith))).norm
      (hw_int.mono_set (Ioo_subset_Ioo_left (by linarith))) measurableSet_Ioo fun u hu ↦ ?_).trans
      hN.le)
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
    have h1u : 0 < 1 - u := sub_pos.mpr hu01.2
    exact (norm_eulerRemFun_le hγ1 hu01 hzB).trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_ge hu01.1 hu01.2.le (by linarith [hγ.2]))
      (Real.rpow_le_rpow_of_exponent_ge h1u (sub_le_self 1 hu01.1.le) (by linarith [hγ.1]))
      (Real.rpow_nonneg h1u.le _) (Real.rpow_nonneg hu01.1.le _)) zero_le_two)
  have hhead_bd : ‖∫ u in Ioo (0 : ℝ) (1 - η), eulerRemFun γ z u‖ ≤ ε / 2 := by
    have h1z_lt : ‖1 - z‖ < δ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hzδ
    have hz_re : z.re ≤ 1 := (Complex.re_le_norm z).trans (mem_ball_zero_iff.mp hzB).le
    have hpt_head : ∀ u ∈ Ioo (0 : ℝ) (1 - η),
        ‖eulerRemFun γ z u‖ ≤ (η ^ (-2 : ℝ) * δ) * u ^ (-s₀) := fun u hu ↦ by
      have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (by linarith)⟩
      let ψ : ℝ → ℂ := fun s ↦ ((1 - u : ℝ) : ℂ) + (s : ℂ) * ((u : ℂ) * (1 - z))
      let ψ' : ℝ → ℂ := fun s ↦
        ((u : ℂ) * (1 - z)) * (((γ - 1 : ℝ) : ℂ) * (ψ s) ^ ((γ - 2 : ℝ) : ℂ))
      have hψ_re : ∀ s ∈ Icc (0 : ℝ) 1, η ≤ (ψ s).re := fun s hs ↦ by
        have := mul_nonneg hs.1 (mul_nonneg hu.1.le (sub_nonneg.mpr hz_re))
        simp only [ψ, add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, sub_re, one_re]
        linarith [hu.2]
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (f := fun s : ℝ ↦ (ψ s) ^ ((γ - 1 : ℝ) : ℂ)) (f' := ψ') (C := η ^ (-2 : ℝ) * δ)
        (fun s hs ↦ by
          have hd_cpow : HasDerivAt (fun w : ℂ ↦ w ^ ((γ - 1 : ℝ) : ℂ))
              (((γ - 1 : ℝ) : ℂ) * (ψ s) ^ (((γ - 1 : ℝ) : ℂ) - 1)) (ψ s) := by
            simpa using (hasDerivAt_id (ψ s)).cpow_const (Or.inl (hη0.trans_le (hψ_re s hs)))
          have hd_ψ := (((hasDerivAt_id s).ofReal_comp.mul_const ((u : ℂ) * (1 - z))).const_add
            ((1 - u : ℝ) : ℂ)).congr_deriv (one_mul _)
          refine ((hd_cpow.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
            s hd_ψ).hasDerivWithinAt.congr_deriv ?_
          simp only [ψ', ContinuousLinearMap.coe_restrictScalars',
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          rw [show ((γ - 1 : ℝ) : ℂ) - 1 = ((γ - 2 : ℝ) : ℂ) by push_cast; ring, mul_comm])
        (fun s hs ↦ by
          have hslit : ψ s ∈ slitPlane := Or.inl (hη0.trans_le (hψ_re s (Ico_subset_Icc_self hs)))
          dsimp only [ψ']; rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hu.1.le,
            Complex.norm_real, Real.norm_eq_abs, norm_cpow_ofReal (slitPlane_ne_zero hslit)]
          exact (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hu01.2.le).trans h1z_lt.le)
            (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
              ((Real.rpow_le_rpow_of_nonpos hη0 ((hψ_re s (Ico_subset_Icc_self hs)).trans
                (Complex.re_le_norm _)) (by linarith)).trans
                (Real.rpow_le_rpow_of_exponent_ge hη0 (hη1.le.trans (by norm_num))
                  (by linarith : (-2 : ℝ) ≤ γ - 2)))
              (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one) (by positivity) hδ0.le).trans_eq
            (by ring))
      rw [show ψ 0 = 1 - (u : ℂ) by simp [ψ],
        show ψ 1 = 1 - (u : ℂ) * z by simp [ψ]; ring] at hmvt
      dsimp only [eulerRemFun]; rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hu01.1 hu01.2.le (by linarith [hγ.2]))
        hmvt (norm_nonneg _) (Real.rpow_nonneg hu.1.le _)).trans_eq (mul_comm _ _)
    have h_int_s₀ : ∫ u in Ioo (0 : ℝ) 1, u ^ (-s₀) = (1 - s₀)⁻¹ := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero, Real.one_rpow, one_div]; congr 1; ring
    have hmono := setIntegral_mono_on (hRem_int.mono_set (Ioo_subset_Ioo_right (by linarith))).norm
      ((integrableOn_Ioo_rpow_neg hs₀).mono_set (Ioo_subset_Ioo_right (by linarith)) |>.const_mul
        (η ^ (-2 : ℝ) * δ)) measurableSet_Ioo hpt_head
    have hsub_tot : ∫ u in Ioo (0 : ℝ) (1 - η), u ^ (-s₀) ≤ ∫ u in Ioo (0 : ℝ) 1, u ^ (-s₀) :=
      setIntegral_mono_set (integrableOn_Ioo_rpow_neg hs₀) ((ae_restrict_mem measurableSet_Ioo).mono
        fun u hu ↦ Real.rpow_nonneg hu.1.le _)
        (Eventually.of_forall (Ioo_subset_Ioo_right (by linarith)))
    have hden_pos : 0 < (1 - s₀)⁻¹ * η ^ (-2 : ℝ) + 1 := by positivity
    have hδ_le : δ ≤ (ε / 2) / ((1 - s₀)⁻¹ * η ^ (-2 : ℝ) + 1) := min_le_right _ _
    have hδ_mul : (η ^ (-2 : ℝ) * δ) * (1 - s₀)⁻¹ ≤ ε / 2 := calc
      (η ^ (-2 : ℝ) * δ) * (1 - s₀)⁻¹
          = ((1 - s₀)⁻¹ * η ^ (-2 : ℝ)) * δ := by ring
      _ ≤ ((1 - s₀)⁻¹ * η ^ (-2 : ℝ)) * ((ε / 2) / ((1 - s₀)⁻¹ * η ^ (-2 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = (ε / 2) * (((1 - s₀)⁻¹ * η ^ (-2 : ℝ)) / ((1 - s₀)⁻¹ * η ^ (-2 : ℝ) + 1)) := by ring
      _ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr (by linarith)) (by positivity)
      _ = ε / 2 := mul_one _
    rw [integral_const_mul] at hmono
    exact (norm_integral_le_integral_norm _).trans (hmono.trans
      ((mul_le_mul_of_nonneg_left (hsub_tot.trans_eq h_int_s₀) (by positivity)).trans hδ_mul))
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)

/-- **Karapetrović lower bound**: for $1 < \alpha + 2 < p$ (with $\alpha > -1$ and $1 \le p$),
`Real.pi / Real.sin ((α + 2) * Real.pi / p) ≤ ‖hilbertMatrixCLM p α hα2 hpα‖`. -/
theorem norm_hilbertMatrixCLM_ge_pi_div_sin {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα2 : 1 < α + 2) (hpα : α + 2 < p) :
    Real.pi / Real.sin ((α + 2) * Real.pi / p) ≤ ‖hilbertMatrixCLM p α hα2 hpα‖ := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  let s₀ : ℝ := (α + 2) / p
  have hs₀_pos : 0 < s₀ := div_pos (by linarith) hp0
  have hs₀_lt1 : s₀ < 1 := (div_lt_one hp0).mpr hpα
  let s₁ : ℝ := s₀ / 2
  have hs₁_pos : 0 < s₁ := by dsimp [s₁]; linarith
  rw [show (α + 2) * Real.pi / p = Real.pi * s₀ by dsimp [s₀]; ring]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ0, hR_small⟩ := exists_delta_norm_eulerRemainder_le hs₁_pos
    (by dsimp [s₁]; linarith) hs₀_lt1 (show 0 < ε / 4 by positivity)
  let mSin : ℝ := min (Real.sin (Real.pi * s₁)) (Real.sin (Real.pi * s₀))
  have hmSin : 0 < mSin := lt_min
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs₁_pos)
      (by dsimp [s₁]; nlinarith [Real.pi_pos]))
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs₀_pos) (by nlinarith [Real.pi_pos]))
  let M_bd : ℝ := max 1 δ⁻¹ * (2 * (Real.pi / mSin))
  let C_δ : ℝ := M_bd ^ p * (α + 1)⁻¹
  have hsin_cont : ContinuousAt (fun γ : ℝ ↦ Real.pi / Real.sin (Real.pi * γ)) s₀ :=
    continuousAt_const.div (Real.continuous_sin.continuousAt.comp
      (continuousAt_const.mul continuousAt_id)) (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos hs₀_pos) (by nlinarith [Real.pi_pos])).ne'
  obtain ⟨γ, ⟨hγ_s₁, hγ_sin, hγ_norm⟩, hγ_lt⟩ := (Filter.Eventually.and
    (Filter.Eventually.and (nhdsWithin_le_nhds (Ici_mem_nhds (by dsimp [s₁]; linarith : s₁ < s₀)))
      (Filter.Eventually.and ((hsin_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (by linarith : Real.pi / Real.sin (Real.pi * s₀) - ε / 4 <
          Real.pi / Real.sin (Real.pi * s₀))))
        ((tendsto_norm_powerSubOne_atTop (p := p) (α := α)).eventually_gt_atTop
          ((C_δ + 1) ^ (1 / p) / (ε / 4)))))
    self_mem_nhdsWithin).exists
  have hγ_lt' : γ < s₀ := hγ_lt
  have hγc : (γ : ℂ).re < (α + 2) / p := by simpa [s₀] using hγ_lt'
  have hγ0 : 0 < γ := hs₁_pos.trans_le hγ_s₁
  have hγ1 : γ < 1 := hγ_lt'.trans hs₀_lt1
  simp only [hγc, ↓reduceDIte] at hγ_norm
  let f : DiskWeightedBergmanSpace p α := powerSubOne p α (γ : ℂ) hγc
  have hCδ : 0 ≤ C_δ := by dsimp [C_δ, M_bd]; positivity
  have hf_pos : 0 < ‖f‖ :=
    lt_of_le_of_lt (div_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)) hγ_norm
  have hC_lt : C_δ < (ε / 4) ^ p * ‖f‖ ^ p := by
    rw [div_lt_iff₀ (by positivity), mul_comm] at hγ_norm
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hγ_norm hp0
    rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (norm_nonneg _)] at hpow
    linarith
  let κ : ℝ := Real.pi / Real.sin (Real.pi * γ)
  let err : DiskWeightedBergmanSpace p α := hilbertMatrixCLM p α hα2 hpα f - (κ : ℂ) • f
  have herr_rpow : ‖err‖ ^ p ≤ (ε / 4) ^ p * ‖f‖ ^ p + C_δ := by
    rw [err.norm_rpow_eq_integral, f.norm_rpow_eq_integral]
    have hconst_int : Integrable (fun _ : ℂ ↦ M_bd ^ p) (weightedDiskAreaMeasure α) :=
      integrable_const _
    refine (integral_mono_ae err.integrable_norm_rpow
      ((f.integrable_norm_rpow.const_mul ((ε / 4) ^ p)).add hconst_int) ?_).trans_eq ?_
    · filter_upwards [ae_mem_ball_weightedDiskAreaMeasure α] with z hz
      have herr_z : err z = f z * eulerRemainder γ z := by
        dsimp only [err, f]
        rw [sub_apply, smul_apply, hilbertMatrixCLM_powerSubOne_eq hα2 hpα hγ0 hγc hz]
        change (1 - z) ^ (-(γ : ℂ)) * eulerKernelIntegral γ z -
          (κ : ℂ) * powerSubOne p α (γ : ℂ) hγc z =
          powerSubOne p α (γ : ℂ) hγc z * eulerRemainder γ z
        rw [eulerKernelIntegral_eq_add_remainder hγ0 hγ1 hz, powerSubOne_apply_of_mem _ _ hz]
        dsimp only [κ]; ring
      rw [herr_z, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Pi.add_apply]
      by_cases hzδ : z ∈ ball (1 : ℂ) δ
      · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hR_small γ
          ⟨hγ_s₁, hγ_lt'.le⟩ z ⟨hz, hzδ⟩) hp0.le) (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
        rw [mul_comm (‖f z‖ ^ p)]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (by dsimp [M_bd]; positivity) p)
      · have hz_ge : δ ≤ ‖1 - z‖ := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hzδ
        have hf_bd : ‖f z‖ ≤ max 1 δ⁻¹ := by
          dsimp only [f]
          rw [powerSubOne_apply_of_mem _ _ hz, ← Complex.ofReal_neg,
            norm_cpow_ofReal (slitPlane_ne_zero (one_sub_mem_slitPlane hz))]
          refine (Real.rpow_le_rpow_of_nonpos hδ0 hz_ge (by linarith)).trans ?_
          rcases le_or_gt 1 δ with hδ1 | hδ1
          · exact (Real.rpow_le_one_of_one_le_of_nonpos hδ1 (by linarith)).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (by linarith : (-1 : ℝ) ≤ -γ)).trans
              (by rw [Real.rpow_neg_one]; exact le_max_right _ _)
        have hsin_ge : mSin ≤ Real.sin (Real.pi * γ) := by
          rcases le_total (Real.pi * γ) (Real.pi / 2) with hpi2 | hpi2
          · exact (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos, mul_pos Real.pi_pos hs₁_pos]) hpi2
              (mul_le_mul_of_nonneg_left hγ_s₁ Real.pi_pos.le))
          · refine (min_le_right _ _).trans ?_
            rw [← Real.sin_pi_sub (Real.pi * s₀), ← Real.sin_pi_sub (Real.pi * γ)]
            have hlt_pi : Real.pi * s₀ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hs₀_lt1
            have hle_γ : Real.pi * γ ≤ Real.pi * s₀ :=
              mul_le_mul_of_nonneg_left hγ_lt'.le Real.pi_pos.le
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos]) (by linarith) (by linarith)
        rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact (Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hf_bd ((norm_eulerRemainder_le hγ0 hγ1 hz).trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left Real.pi_pos.le hmSin hsin_ge) zero_le_two))
            (norm_nonneg _) (by positivity)) hp0.le).trans (le_add_of_nonneg_left (by positivity))
    · simp_rw [Pi.add_apply]
      rw [integral_add (f.integrable_norm_rpow.const_mul _) hconst_int, integral_const_mul,
        integral_const, weightedDiskAreaMeasure_real_univ, one_div, smul_eq_mul]
      dsimp only [C_δ]; ring
  have herr_le : ‖err‖ ≤ (ε / 2) * ‖f‖ := by
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hp
    have hpow : ‖err‖ ^ p ≤ ((ε / 2) * ‖f‖) ^ p := calc
      ‖err‖ ^ p ≤ (ε / 4) ^ p * ‖f‖ ^ p + C_δ := herr_rpow
      _ ≤ (ε / 4) ^ p * ‖f‖ ^ p + (ε / 4) ^ p * ‖f‖ ^ p := add_le_add le_rfl hC_lt.le
      _ = 2 * ((ε / 4) * ‖f‖) ^ p := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _), two_mul]
      _ ≤ (2 : ℝ) ^ p * ((ε / 4) * ‖f‖) ^ p := mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = ((ε / 2) * ‖f‖) ^ p := by rw [← Real.mul_rpow zero_le_two (by positivity)]; ring_nf
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp0).mp hpow
  have hκ_pos : 0 ≤ κ := div_nonneg Real.pi_pos.le (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hγ0) (by nlinarith [Real.pi_pos, hγ1])).le
  have htri : κ * ‖f‖ ≤ ‖hilbertMatrixCLM p α hα2 hpα‖ * ‖f‖ + (ε / 2) * ‖f‖ := by
    have h1 : ‖(κ : ℂ) • f‖ ≤ ‖hilbertMatrixCLM p α hα2 hpα f‖ + ‖err‖ := by
      rw [show (κ : ℂ) • f = hilbertMatrixCLM p α hα2 hpα f - err by dsimp [err]; abel]
      exact norm_sub_le _ _
    rw [norm_smul, Complex.norm_of_nonneg hκ_pos] at h1
    exact h1.trans (add_le_add ((hilbertMatrixCLM p α hα2 hpα).le_opNorm f) herr_le)
  have hdiv : κ ≤ ‖hilbertMatrixCLM p α hα2 hpα‖ + ε / 2 := by nlinarith [hf_pos]
  linarith

end KarapetrovicLowerBound

end Complex.DiskWeightedBergmanSpace
