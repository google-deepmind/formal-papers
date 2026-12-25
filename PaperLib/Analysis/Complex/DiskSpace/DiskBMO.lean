/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.Complex.DiskSpace.Bloch

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# Disk BMO Spaces and the Coifman–Rochberg–Weiss Bloch–BMO Equivalence

Defines open axis-aligned Euclidean squares `Complex.diskSquare`, mean oscillation
`Complex.diskMeanOsc` with respect to `Complex.diskAreaMeasure`, the square-based and ball-based
disc BMO seminorms `Complex.diskBMOSeminorm` and `Complex.diskBallBMOSeminorm`, and the
`ℝ≥0∞`-valued and real-valued Bloch seminorms `Complex.eBlochSeminorm` and
`Complex.blochSeminorm`. Proves the Coifman–Rochberg–Weiss equivalence between the Bloch seminorm
and both disc BMO seminorms for holomorphic functions on `Metric.ball (0 : ℂ) 1`, together with
concrete non-degenerate witnesses.

## Main declarations

* `Complex.diskSquare`, `Complex.volume_diskSquare`, `Complex.diskAreaMeasure_diskSquare`,
  `Complex.diskAreaMeasure_ball_of_subset`, `Complex.diskMeanOsc`,
  `Complex.diskMeanOsc_le_two_mul_setLAverage_sub`, `Complex.diskMeanOsc_le_of_subset`,
  `Complex.diskBMOSeminorm`, `Complex.diskBallBMOSeminorm`.
* `Complex.eBlochSeminorm`, `Complex.eBlochSeminorm_lt_top_iff_satisfiesBlochBound`,
  `Complex.blochSeminorm`, `Complex.blochSeminorm_eq_toReal_eBlochSeminorm`,
  `Complex.blochSeminorm_nonneg`, `Complex.blochSeminorm_def`,
  `Complex.eBlochSeminorm_eq_ofReal_blochSeminorm`, `Complex.blochSeminorm_diskBlochSpace`,
  `Complex.eBlochSeminorm_diskBlochSpace`, `Complex.satisfiesBlochBound_id`,
  `Complex.eBlochSeminorm_id`, `Complex.blochSeminorm_id`.
* `Complex.eBlochSeminorm_le_six_mul_diskBallBMOSeminorm`,
  `Complex.eBlochSeminorm_le_mul_diskBMOSeminorm`,
  `Complex.diskBallBMOSeminorm_le_four_mul_eBlochSeminorm`,
  `Complex.diskBMOSeminorm_le_mul_eBlochSeminorm`,
  `Complex.diskBMOSeminorm_lt_top_iff_satisfiesBlochBound`,
  `Complex.diskBallBMOSeminorm_lt_top_iff_satisfiesBlochBound`,
  `Complex.diskBMOSeminorm_le_mul_diskBallBMOSeminorm_of_differentiableOn`,
  `Complex.diskBallBMOSeminorm_le_mul_diskBMOSeminorm_of_differentiableOn`,
  `Complex.bloch_diskBMO_equiv_diskBlochSpace`, `Complex.exists_bloch_diskBMO_equiv`.
* `Complex.diskBMOSeminorm_id_pos`, `Complex.diskBMOSeminorm_id_lt_top`,
  `Complex.diskBMOSeminorm_negLogOneSub_lt_top`, `Complex.diskBMOSeminorm_inv_one_sub_eq_top`.

## References

* Yuerang Li, Zipeng Wang, Kenan Zhang, *$L^p$--$L^q$ estimates for Shimorin-type integral
  operators*, arXiv:2601.16493 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Open Euclidean Squares, Mean Oscillation, and Disk BMO Seminorms -/

section DiskSquaresAndBMO

/-- Open axis-aligned Euclidean square in `ℂ` centered at `c` with half-side length `r`:
`{z : ℂ | |z.re - c.re| < r ∧ |z.im - c.im| < r}`. -/
@[expose] def diskSquare (c : ℂ) (r : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - c.re| < r ∧ |z.im - c.im| < r}

/-- Membership characterization for `Complex.diskSquare`. -/
@[simp, grind =]
theorem mem_diskSquare_iff {c z : ℂ} {r : ℝ} :
    z ∈ diskSquare c r ↔ |z.re - c.re| < r ∧ |z.im - c.im| < r :=
  Iff.rfl

/-- Coordinate-interval characterization of `Complex.diskSquare`. -/
theorem diskSquare_eq_preimage_prod (c : ℂ) (r : ℝ) :
    diskSquare c r =
      Complex.measurableEquivRealProd ⁻¹'
        (Ioo (c.re - r) (c.re + r) ×ˢ Ioo (c.im - r) (c.im + r)) := by
  ext z
  simp only [mem_diskSquare_iff, mem_preimage, mem_prod, mem_Ioo,
    Complex.measurableEquivRealProd_apply, abs_lt]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Every open square `Complex.diskSquare c r` is open in `ℂ`. -/
theorem isOpen_diskSquare (c : ℂ) (r : ℝ) : IsOpen (diskSquare c r) :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)

/-- Every open square `Complex.diskSquare c r` is measurable in `ℂ`. -/
theorem measurableSet_diskSquare (c : ℂ) (r : ℝ) : MeasurableSet (diskSquare c r) :=
  (isOpen_diskSquare c r).measurableSet

/-- The center `c` lies in `Complex.diskSquare c r` whenever `0 < r`. -/
theorem center_mem_diskSquare (c : ℂ) {r : ℝ} (hr : 0 < r) : c ∈ diskSquare c r := by
  simp [mem_diskSquare_iff, hr]

/-- Every open square `Complex.diskSquare c r` is convex over `ℝ`. -/
theorem convex_diskSquare (c : ℂ) (r : ℝ) : Convex ℝ (diskSquare c r) := by
  have h1D : ∀ {u v c₀ a b : ℝ}, |u - c₀| < r → |v - c₀| < r → 0 ≤ a → 0 ≤ b → a + b = 1 →
      |a * u + b * v - c₀| < r := fun {u v c₀ a b} hu hv ha hb hab ↦ by
    calc
      |a * u + b * v - c₀| = |a * (u - c₀) + b * (v - c₀)| := by
        congr 1; linear_combination c₀ * hab
      _ ≤ |a * (u - c₀)| + |b * (v - c₀)| := abs_add_le _ _
      _ = a * |u - c₀| + b * |v - c₀| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | _
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hv
        · nlinarith
      _ = r := by linear_combination r * hab
  intro x hx y hy a b ha hb hab
  simp only [mem_diskSquare_iff, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
    add_zero] at hx hy ⊢
  exact ⟨h1D hx.1 hy.1 ha hb hab, h1D hx.2 hy.2 ha hb hab⟩

/-- The inscribed Euclidean ball `Metric.ball c r` is contained in `Complex.diskSquare c r`. -/
theorem ball_subset_diskSquare (c : ℂ) (r : ℝ) : ball c r ⊆ diskSquare c r := fun z hz ↦ by
  have hnorm : ‖z - c‖ < r := by simpa [dist_eq_norm] using hz
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - c)) hnorm
  · exact lt_of_le_of_lt (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - c)) hnorm

/-- Every open square `Complex.diskSquare c r` (`0 < r`) is contained in the circumscribed ball
`Metric.ball c (Real.sqrt 2 * r)`. -/
theorem diskSquare_subset_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    diskSquare c r ⊆ ball c (Real.sqrt 2 * r) := fun z hz ↦ by
  rw [mem_ball, dist_eq_norm]
  have hsq : ‖z - c‖ ^ 2 < (Real.sqrt 2 * r) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, mul_pow,
      Real.sq_sqrt zero_le_two]
    have hre : (z.re - c.re) ^ 2 < r ^ 2 := by
      rw [← sq_abs (z.re - c.re)]; exact sq_lt_sq' (by linarith [abs_nonneg (z.re - c.re)]) hz.1
    have him : (z.im - c.im) ^ 2 < r ^ 2 := by
      rw [← sq_abs (z.im - c.im)]; exact sq_lt_sq' (by linarith [abs_nonneg (z.im - c.im)]) hz.2
    nlinarith
  nlinarith [norm_nonneg (z - c), mul_nonneg (Real.sqrt_nonneg 2) hr.le]

/-- Lebesgue measure of an open Euclidean square `Complex.diskSquare c r` (`0 < r`) is
`ENNReal.ofReal (4 * r ^ 2)`. -/
theorem volume_diskSquare (c : ℂ) {r : ℝ} (hr : 0 < r) :
    volume (diskSquare c r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [diskSquare_eq_preimage_prod,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

private lemma volume_ball_eq_ofReal (c : ℂ) {r : ℝ} (hr : 0 < r) :
    volume (ball c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-- Normalized disc area measure of an open square `Complex.diskSquare c r ⊆ Metric.ball (0 : ℂ) 1`
(`0 < r`) is `ENNReal.ofReal (4 * r ^ 2 / Real.pi)`. -/
theorem diskAreaMeasure_diskSquare {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : diskSquare c r ⊆ ball (0 : ℂ) 1) :
    diskAreaMeasure (diskSquare c r) = ENNReal.ofReal (4 * r ^ 2 / Real.pi) := by
  rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_diskSquare c r), inter_eq_left.mpr hsub,
    volume_diskSquare c hr, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  congr 1; ring

/-- Normalized disc area measure of a ball `Metric.ball c r ⊆ Metric.ball (0 : ℂ) 1` (`0 < r`) is
`ENNReal.ofReal (r ^ 2)`. -/
theorem diskAreaMeasure_ball_of_subset {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball (0 : ℂ) 1) :
    diskAreaMeasure (ball c r) = ENNReal.ofReal (r ^ 2) := by
  rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hsub,
    volume_ball_eq_ofReal c hr, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  congr 1; field_simp [Real.pi_pos.ne']

private lemma norm_add_radius_le_one_of_ball_subset {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball (0 : ℂ) 1) : ‖c‖ + r ≤ 1 := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let t : ℝ := max (r - ε / 2) (r / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hr) (le_max_right _ _)
  have ht_lt : t < r := max_lt (by linarith) (half_lt_self hr)
  have ht_ge : r - ε / 2 ≤ t := le_max_left _ _
  by_cases hc0 : c = 0
  · subst hc0
    have hmem : ‖(t : ℂ)‖ < 1 := mem_ball_zero_iff.mp (hsub (by
      rw [mem_ball, dist_zero_right, Complex.norm_of_nonneg ht_pos.le]; exact ht_lt))
    rw [Complex.norm_of_nonneg ht_pos.le] at hmem; simp only [norm_zero, zero_add]; linarith
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    let w : ℂ := ((1 + t / ‖c‖ : ℝ) : ℂ) * c
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hsub (by
      have hsub_eq : w - c = ((t / ‖c‖ : ℝ) : ℂ) * c := by dsimp only [w]; push_cast; ring
      rw [mem_ball, dist_eq_norm, hsub_eq, norm_mul,
        Complex.norm_of_nonneg (div_nonneg ht_pos.le hc_pos.le), div_mul_cancel₀ _ hc_pos.ne']
      exact ht_lt))
    have hwnorm : ‖w‖ = ‖c‖ + t := by
      dsimp only [w]; rw [norm_mul, Complex.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ hc_pos.ne']
    linarith

private lemma setLAverage_diskAreaMeasure_eq_volume {S : Set ℂ} (hSm : MeasurableSet S)
    (hsub : S ⊆ ball (0 : ℂ) 1) (g : ℂ → ℝ≥0∞) :
    ⨍⁻ w in S, g w ∂diskAreaMeasure = ⨍⁻ w in S, g w ∂volume := by
  have hpi0 : ENNReal.ofReal Real.pi⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  rw [diskAreaMeasure_def, TauCeti.setLAverage_smul_measure hpi0 ENNReal.ofReal_ne_top,
    setLAverage_eq', setLAverage_eq', Measure.restrict_restrict_of_subset hsub,
    Measure.restrict_apply hSm, inter_eq_left.mpr hsub]

/-- Mean oscillation of `f : ℂ → ℂ` on a set `S ⊆ ℂ` with respect to `Complex.diskAreaMeasure`:
`⨍⁻ z in S, ‖f z - ⨍ w in S, f w ∂diskAreaMeasure‖ₑ ∂diskAreaMeasure`. -/
@[expose] def diskMeanOsc (f : ℂ → ℂ) (S : Set ℂ) : ℝ≥0∞ :=
  ⨍⁻ z in S, ‖f z - ⨍ w in S, f w ∂diskAreaMeasure‖ₑ ∂diskAreaMeasure

/-- Definitional unfolding of `Complex.diskMeanOsc`. -/
theorem diskMeanOsc_def (f : ℂ → ℂ) (S : Set ℂ) :
    diskMeanOsc f S = ⨍⁻ z in S, ‖f z - ⨍ w in S, f w ∂diskAreaMeasure‖ₑ ∂diskAreaMeasure :=
  rfl

@[simp, grind =]
theorem diskMeanOsc_zero (S : Set ℂ) : diskMeanOsc 0 S = 0 := by simp [diskMeanOsc_def]

/-- The mean oscillation of a constant function on any set of positive `diskAreaMeasure` is `0`. -/
theorem diskMeanOsc_const {S : Set ℂ} (hS0 : diskAreaMeasure S ≠ 0) (a : ℂ) :
    diskMeanOsc (fun _ ↦ a) S = 0 := by
  rw [diskMeanOsc_def, setAverage_const hS0 (measure_ne_top _ _) a]; simp

/-- **Quasi-optimality of the mean**: for every `AEStronglyMeasurable f diskAreaMeasure`, every
measurable `S` with positive `diskAreaMeasure`, and every constant `a : ℂ`,
`diskMeanOsc f S ≤ 2 * ⨍⁻ z in S, ‖f z - a‖ₑ ∂diskAreaMeasure`. -/
theorem diskMeanOsc_le_two_mul_setLAverage_sub {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f diskAreaMeasure) {S : Set ℂ} (hS0 : diskAreaMeasure S ≠ 0)
    (a : ℂ) :
    diskMeanOsc f S ≤ 2 * ⨍⁻ z in S, ‖f z - a‖ₑ ∂diskAreaMeasure := by
  have hS_neTop : diskAreaMeasure S ≠ ∞ := measure_ne_top _ _
  by_cases htop : ⨍⁻ z in S, ‖f z - a‖ₑ ∂diskAreaMeasure = ∞
  · rw [htop, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]; exact le_top
  · have hsub_lt : ∫⁻ z in S, ‖f z - a‖ₑ ∂diskAreaMeasure < ∞ := by
      rw [setLAverage_eq] at htop
      refine lt_top_iff_ne_top.mpr fun hinf ↦
        htop (by rw [hinf, ENNReal.top_div_of_ne_top hS_neTop])
    have hsub_int : IntegrableOn (fun z ↦ f z - a) S diskAreaMeasure :=
      ⟨(hf.sub aestronglyMeasurable_const).restrict, hsub_lt⟩
    have hf_int : IntegrableOn f S diskAreaMeasure :=
      (hsub_int.add (integrableOn_const : IntegrableOn (fun _ : ℂ ↦ a) S diskAreaMeasure)).congr
        (Eventually.of_forall fun z ↦ by simp)
    have havg_sub : (⨍ w in S, f w ∂diskAreaMeasure) - a =
        ⨍ w in S, (f w - a) ∂diskAreaMeasure := by
      rw [show (fun w ↦ f w - a) = f - fun _ ↦ a from rfl,
        setAverage_sub hf_int integrableOn_const, setAverage_const hS0 hS_neTop a]
    have havg_enorm : ‖(⨍ w in S, f w ∂diskAreaMeasure) - a‖ₑ ≤
        ⨍⁻ w in S, ‖f w - a‖ₑ ∂diskAreaMeasure := by
      rw [havg_sub, setAverage_eq, setLAverage_eq, ← ofReal_norm, norm_smul,
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      have hreal_pos : 0 < diskAreaMeasure.real S := ENNReal.toReal_pos hS0 hS_neTop
      have hinv : ‖(diskAreaMeasure.real S)⁻¹‖ₑ = (diskAreaMeasure S)⁻¹ := by
        rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hreal_pos.le),
          ENNReal.ofReal_inv_of_pos hreal_pos, Measure.real_def, ENNReal.ofReal_toReal hS_neTop]
      rw [hinv, div_eq_mul_inv, mul_comm _ (diskAreaMeasure S)⁻¹]
      gcongr; exact eNorm_integral_le_lintegral_eNorm _
    rw [diskMeanOsc_def]
    calc ⨍⁻ z in S, ‖f z - ⨍ w in S, f w ∂diskAreaMeasure‖ₑ ∂diskAreaMeasure
          ≤ ⨍⁻ z in S, (‖f z - a‖ₑ + ⨍⁻ w in S, ‖f w - a‖ₑ ∂diskAreaMeasure) ∂diskAreaMeasure := by
            refine setLAverage_mono_ae S (Eventually.of_forall fun z ↦ ?_)
            calc ‖f z - ⨍ w in S, f w ∂diskAreaMeasure‖ₑ
                  = ‖(f z - a) - ((⨍ w in S, f w ∂diskAreaMeasure) - a)‖ₑ := by congr 1; ring
              _ ≤ ‖f z - a‖ₑ + ‖(⨍ w in S, f w ∂diskAreaMeasure) - a‖ₑ := eNorm_sub_le
              _ ≤ ‖f z - a‖ₑ + ⨍⁻ w in S, ‖f w - a‖ₑ ∂diskAreaMeasure :=
                    add_le_add_right havg_enorm _
      _ = (⨍⁻ z in S, ‖f z - a‖ₑ ∂diskAreaMeasure) +
            (⨍⁻ z in S, (⨍⁻ w in S, ‖f w - a‖ₑ ∂diskAreaMeasure) ∂diskAreaMeasure) := by
            rw [setLAverage_eq, lintegral_add_right _ measurable_const,
              ENNReal.add_div, ← setLAverage_eq, ← setLAverage_eq]
      _ = 2 * ⨍⁻ z in S, ‖f z - a‖ₑ ∂diskAreaMeasure := by
            rw [setLAverage_const hS0 hS_neTop, two_mul]

/-- Comparison of mean oscillations on nested sets `S ⊆ T`:
`diskMeanOsc f S ≤ 2 * (diskAreaMeasure T / diskAreaMeasure S) * diskMeanOsc f T`. -/
theorem diskMeanOsc_le_of_subset {f : ℂ → ℂ} (hf : AEStronglyMeasurable f diskAreaMeasure)
    {S T : Set ℂ} (hS0 : diskAreaMeasure S ≠ 0) (hST : S ⊆ T) :
    diskMeanOsc f S ≤ 2 * (diskAreaMeasure T / diskAreaMeasure S) * diskMeanOsc f T := by
  refine (diskMeanOsc_le_two_mul_setLAverage_sub hf hS0 (⨍ w in T, f w ∂diskAreaMeasure)).trans ?_
  rw [mul_assoc]; gcongr
  rw [setLAverage_eq, diskMeanOsc_def, setLAverage_eq]
  have hT_neTop : diskAreaMeasure T ≠ ∞ := measure_ne_top _ _
  have hT0 : diskAreaMeasure T ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hS0) (measure_mono hST))
  calc (∫⁻ z in S, ‖f z - ⨍ w in T, f w ∂diskAreaMeasure‖ₑ ∂diskAreaMeasure) / diskAreaMeasure S
        ≤ (∫⁻ z in T, ‖f z - ⨍ w in T, f w ∂diskAreaMeasure‖ₑ ∂diskAreaMeasure) /
            diskAreaMeasure S := ENNReal.div_le_div_right (lintegral_mono_set hST) _
    _ = (diskAreaMeasure T / diskAreaMeasure S) *
          ((∫⁻ z in T, ‖f z - ⨍ w in T, f w ∂diskAreaMeasure‖ₑ ∂diskAreaMeasure) /
            diskAreaMeasure T) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_comm (diskAreaMeasure T),
            mul_assoc, mul_left_comm (diskAreaMeasure T),
            ENNReal.mul_inv_cancel hT0 hT_neTop, mul_one, mul_comm]

/-- The BMO seminorm on the unit disc taken over all open axis-aligned Euclidean squares
`Complex.diskSquare c r ⊆ Metric.ball (0 : ℂ) 1` (`0 < r`). -/
@[expose] def diskBMOSeminorm (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (c : ℂ) (r : ℝ) (_ : 0 < r) (_ : diskSquare c r ⊆ ball (0 : ℂ) 1),
    diskMeanOsc f (diskSquare c r)

/-- Definitional unfolding of `Complex.diskBMOSeminorm`. -/
theorem diskBMOSeminorm_def (f : ℂ → ℂ) :
    diskBMOSeminorm f =
      ⨆ (c : ℂ) (r : ℝ) (_ : 0 < r) (_ : diskSquare c r ⊆ ball (0 : ℂ) 1),
        diskMeanOsc f (diskSquare c r) :=
  rfl

/-- The BMO seminorm on the unit disc taken over all open Euclidean balls
`Metric.ball c r ⊆ Metric.ball (0 : ℂ) 1` (`0 < r`). -/
@[expose] def diskBallBMOSeminorm (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (c : ℂ) (r : ℝ) (_ : 0 < r) (_ : ball c r ⊆ ball (0 : ℂ) 1),
    diskMeanOsc f (ball c r)

/-- Definitional unfolding of `Complex.diskBallBMOSeminorm`. -/
theorem diskBallBMOSeminorm_def (f : ℂ → ℂ) :
    diskBallBMOSeminorm f =
      ⨆ (c : ℂ) (r : ℝ) (_ : 0 < r) (_ : ball c r ⊆ ball (0 : ℂ) 1),
        diskMeanOsc f (ball c r) :=
  rfl

@[simp, grind =]
theorem diskBMOSeminorm_zero : diskBMOSeminorm 0 = 0 := by
  simp [diskBMOSeminorm_def]

@[simp, grind =]
theorem diskBallBMOSeminorm_zero : diskBallBMOSeminorm 0 = 0 := by
  simp [diskBallBMOSeminorm_def]

/-- Every open square `Complex.diskSquare c r ⊆ Metric.ball (0 : ℂ) 1` (`0 < r`) has mean
oscillation bounded by `Complex.diskBMOSeminorm f`. -/
theorem diskMeanOsc_diskSquare_le_diskBMOSeminorm {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : diskSquare c r ⊆ ball (0 : ℂ) 1) (f : ℂ → ℂ) :
    diskMeanOsc f (diskSquare c r) ≤ diskBMOSeminorm f := by
  rw [diskBMOSeminorm_def]
  exact le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hsub le_rfl)))

/-- Every open ball `Metric.ball c r ⊆ Metric.ball (0 : ℂ) 1` (`0 < r`) has mean oscillation
bounded by `Complex.diskBallBMOSeminorm f`. -/
theorem diskMeanOsc_ball_le_diskBallBMOSeminorm {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ball c r ⊆ ball (0 : ℂ) 1) (f : ℂ → ℂ) :
    diskMeanOsc f (ball c r) ≤ diskBallBMOSeminorm f := by
  rw [diskBallBMOSeminorm_def]
  exact le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hsub le_rfl)))

end DiskSquaresAndBMO

/-! ### Extended-Real Bloch Seminorm and Bloch–BMO Equivalence -/

section ExtendedBlochSeminorm

/-- The extended-real Bloch seminorm
`⨆ z : Metric.ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖)`, which equals `∞`
precisely when `¬ SatisfiesBlochBound f`. -/
@[expose] def eBlochSeminorm (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖)

/-- Definitional unfolding of `Complex.eBlochSeminorm`. -/
theorem eBlochSeminorm_def (f : ℂ → ℂ) :
    eBlochSeminorm f =
      ⨆ z : ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f z‖) :=
  rfl

/-- `Complex.eBlochSeminorm f < ∞` holds if and only if `Complex.SatisfiesBlochBound f`. -/
theorem eBlochSeminorm_lt_top_iff_satisfiesBlochBound (f : ℂ → ℂ) :
    eBlochSeminorm f < ∞ ↔ SatisfiesBlochBound f := by
  constructor
  · intro hlt
    refine ⟨(eBlochSeminorm f).toReal, fun z hz ↦ ?_⟩
    have hle : ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) ≤ eBlochSeminorm f :=
      le_iSup (fun w : ball (0 : ℂ) 1 ↦ ENNReal.ofReal ((1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖))
        ⟨z, hz⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle
  · rintro ⟨C, hC⟩
    have hle : eBlochSeminorm f ≤ ENNReal.ofReal C :=
      iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (hC z.val z.property)
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- The real-valued analytic Bloch seminorm
`β(f) = (eBlochSeminorm f).toReal` on `Metric.ball (0 : ℂ) 1` (agreeing with
`sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv f z‖) '' ball (0 : ℂ) 1)` and returning `0` when
`¬ SatisfiesBlochBound f`). -/
@[expose] def blochSeminorm (f : ℂ → ℂ) : ℝ :=
  (eBlochSeminorm f).toReal

/-- Definitional unfolding of `Complex.blochSeminorm` in terms of `Complex.eBlochSeminorm`. -/
theorem blochSeminorm_eq_toReal_eBlochSeminorm (f : ℂ → ℂ) :
    blochSeminorm f = (eBlochSeminorm f).toReal :=
  rfl

/-- Nonnegativity of `Complex.blochSeminorm`. -/
theorem blochSeminorm_nonneg (f : ℂ → ℂ) : 0 ≤ blochSeminorm f :=
  ENNReal.toReal_nonneg

/-- When `Complex.SatisfiesBlochBound f`, `Complex.eBlochSeminorm f` equals
`ENNReal.ofReal (Complex.blochSeminorm f)`. -/
theorem eBlochSeminorm_eq_ofReal_blochSeminorm {f : ℂ → ℂ} (hf : SatisfiesBlochBound f) :
    eBlochSeminorm f = ENNReal.ofReal (blochSeminorm f) := by
  have hlt : eBlochSeminorm f < ∞ := (eBlochSeminorm_lt_top_iff_satisfiesBlochBound f).mpr hf
  exact (ENNReal.ofReal_toReal hlt.ne).symm

/-- Supremum characterization of `Complex.blochSeminorm`. -/
theorem blochSeminorm_def (h : ℂ → ℂ) :
    blochSeminorm h = sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv h z‖) '' ball (0 : ℂ) 1) := by
  let S : Set ℝ := (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv h z‖) '' ball (0 : ℂ) 1
  by_cases hh : SatisfiesBlochBound h
  · have hlt : eBlochSeminorm h < ∞ := (eBlochSeminorm_lt_top_iff_satisfiesBlochBound h).mpr hh
    have hne : S.Nonempty := ⟨(1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv h 0‖, 0, mem_ball_self one_pos, rfl⟩
    have hle : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv h z‖ ≤ blochSeminorm h := by
      intro z hz
      have hsub : ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv h z‖) ≤ eBlochSeminorm h :=
        le_iSup (fun w : ball (0 : ℂ) 1 ↦ ENNReal.ofReal ((1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv h w‖))
          ⟨z, hz⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hsub
    have hbdd : BddAbove S := ⟨blochSeminorm h, by rintro _ ⟨z, hz, rfl⟩; exact hle z hz⟩
    apply le_antisymm
    · have h0 : 0 ≤ sSup S := by
        have h0_mem : (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv h 0‖ ∈ S := ⟨0, mem_ball_self one_pos, rfl⟩
        have h0_nonneg : 0 ≤ (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv h 0‖ := by simp
        exact h0_nonneg.trans (le_csSup hbdd h0_mem)
      have he : eBlochSeminorm h ≤ ENNReal.ofReal (sSup S) :=
        iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨z.val, z.property, rfl⟩)
      rw [blochSeminorm_eq_toReal_eBlochSeminorm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal h0)
    · refine csSup_le hne ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hle z hz
  · have htop : eBlochSeminorm h = ∞ := by
      by_contra hne_top
      exact hh ((eBlochSeminorm_lt_top_iff_satisfiesBlochBound h).mp
        (lt_top_iff_ne_top.mpr hne_top))
    have hnb : ¬ BddAbove S := by
      rintro ⟨C, hC⟩
      exact hh ⟨C, fun z hz ↦ hC ⟨z, hz, rfl⟩⟩
    rw [blochSeminorm_eq_toReal_eBlochSeminorm, htop, ENNReal.toReal_top,
      Real.sSup_of_not_bddAbove hnb]

/-- For `f : Complex.DiskBlochSpace`, `Complex.blochSeminorm f` agrees with `f.seminorm`. -/
theorem blochSeminorm_diskBlochSpace (f : DiskBlochSpace) :
    blochSeminorm f = f.seminorm := by
  rw [blochSeminorm_def, DiskBlochSpace.seminorm_def, ← sSup_range]
  congr 1; ext y; simp

/-- For `f : Complex.DiskBlochSpace`, `Complex.eBlochSeminorm f` agrees with
`ENNReal.ofReal f.seminorm`. -/
theorem eBlochSeminorm_diskBlochSpace (f : DiskBlochSpace) :
    eBlochSeminorm f = ENNReal.ofReal f.seminorm := by
  rw [eBlochSeminorm_eq_ofReal_blochSeminorm f.satisfiesBlochBound,
    blochSeminorm_diskBlochSpace f]

/-- The identity map satisfies `Complex.SatisfiesBlochBound`. -/
theorem satisfiesBlochBound_id : SatisfiesBlochBound id :=
  ⟨1, fun z _ ↦ by
    rw [deriv_id, norm_one, mul_one]
    nlinarith [norm_nonneg z]⟩

/-- Exact value: `Complex.eBlochSeminorm id = 1`. -/
theorem eBlochSeminorm_id : eBlochSeminorm id = 1 := by
  apply le_antisymm
  · rw [eBlochSeminorm_def]
    refine iSup_le fun z ↦ ?_
    rw [deriv_id, norm_one, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (z : ℂ)])
  · have hle : ENNReal.ofReal ((1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv (id : ℂ → ℂ) (0 : ℂ)‖) ≤
        eBlochSeminorm id :=
      le_iSup (fun z : ball (0 : ℂ) 1 ↦
        ENNReal.ofReal ((1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv (id : ℂ → ℂ) (z : ℂ)‖))
        ⟨0, mem_ball_self one_pos⟩
    simpa using hle

/-- Exact value: the analytic Bloch seminorm of the identity map equals `1`. -/
theorem blochSeminorm_id : blochSeminorm id = 1 := by
  rw [blochSeminorm_eq_toReal_eBlochSeminorm, eBlochSeminorm_id, ENNReal.toReal_one]

end ExtendedBlochSeminorm

/-! ### Coifman–Rochberg–Weiss Lower Bound (Bloch ≤ C · Disk BMO) -/

section CauchyLowerBound

private lemma polarCoord_symm_mem_ball_iff {r : ℝ} {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    Complex.polarCoord.symm p ∈ ball (0 : ℂ) r ↔ p ∈ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := by
  simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp
  rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
  exact ⟨fun h ↦ ⟨⟨hp.1, h⟩, hp.2⟩, fun h ↦ h.1.2⟩

private lemma measurable_indicator_of_continuousOn {s : Set ℂ} (hs : IsOpen s) {g : ℂ → ℂ}
    (hg : ContinuousOn g s) : Measurable (s.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have heq : s.indicator g ⁻¹' U = (s ∩ g ⁻¹' U) ∪ (if (0 : ℂ) ∈ U then sᶜ else ∅) := by
    ext x; by_cases hx : x ∈ s <;> simp [indicator, hx]
  have hopen : IsOpen (s ∩ g ⁻¹' U) := isOpen_iff_mem_nhds.mpr fun x ⟨hxs, hgx⟩ ↦
    Filter.inter_mem (hs.mem_nhds hxs)
      ((hg.continuousAt (hs.mem_nhds hxs)).preimage_mem_nhds (hU.mem_nhds hgx))
  rw [heq]
  exact hopen.measurableSet.union (by split_ifs <;> simp [hs.measurableSet])

private lemma setLIntegral_ball_eq_polar (c : ℂ) (r : ℝ) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in ball c r, g w ∂volume =
      ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal ρ *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap c ρ θ) := by
  have hshift : ∫⁻ w in ball c r, g w ∂volume = ∫⁻ u in ball (0 : ℂ) r, g (u + c) ∂volume := by
    have hmp := (measurePreserving_add_right (volume : Measure ℂ) c).restrict_preimage
      (s := ball c r) isOpen_ball.measurableSet
    rw [show (fun u : ℂ ↦ u + c) ⁻¹' ball c r = ball (0 : ℂ) r by
      ext u; simp [mem_ball, dist_eq_norm]] at hmp
    exact (hmp.lintegral_comp_emb (MeasurableEquiv.addRight c).measurableEmbedding g).symm
  rw [hshift, ← lintegral_indicator isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hcm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p + c = circleMap c p.1 p.2 := fun p ↦ by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, add_comm]
  have hset : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (ball (0 : ℂ) r).indicator (fun u ↦ g (u + c))
          (Complex.polarCoord.symm p) =
        (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (circleMap c p.1 p.2)) p := fun p hp ↦ by
    by_cases hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hmem, indicator_of_mem ((polarCoord_symm_mem_ball_iff hp).mp hmem),
        smul_eq_mul, hcm]
    · rw [indicator_of_notMem hmem,
        indicator_of_notMem (mt (polarCoord_symm_mem_ball_iff hp).mpr hmem), smul_eq_mul, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hset,
    setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), polarCoord_target,
    inter_eq_left.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hcm_cont : Continuous (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2) := by unfold circleMap; fun_prop
  rw [lintegral_prod (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (circleMap c p.1 p.2))
    ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hg.comp hcm_cont.measurable)).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
  exact lintegral_const_mul (ENNReal.ofReal ρ) (hg.comp (continuous_circleMap c ρ).measurable)

private lemma deriv_circle_lintegral_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} {r ρ : ℝ} (hr : 0 < r) (hsub : ball z r ⊆ ball (0 : ℂ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) r)
    (a : ℂ) :
    ENNReal.ofReal (2 * Real.pi * ρ ^ 2 * ‖deriv f z‖) ≤
      ENNReal.ofReal ρ *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ‖(ball z r).indicator (fun u ↦ f u - a) (circleMap z ρ θ)‖ₑ := by
  have hg_diff : DiffContOnCl ℂ (fun u ↦ f u - a) (ball z ρ) := by
    have hdiff_cb : DifferentiableOn ℂ (fun u ↦ f u - a) (closedBall z ρ) :=
      (hf.mono ((closedBall_subset_ball hρ.2).trans hsub)).sub (differentiableOn_const a)
    exact ⟨hdiff_cb.mono ball_subset_closedBall,
      hdiff_cb.continuousOn.mono closure_ball_subset_closedBall⟩
  have hcauchy := hg_diff.deriv_eq_smul_circleIntegral hρ.1
  have hderiv_eq : deriv (fun u ↦ f u - a) z = deriv f z := by
    simp [((hf.differentiableAt (isOpen_ball.mem_nhds (hsub (mem_ball_self hr)))).hasDerivAt
      |>.sub_const a).deriv]
  rw [hderiv_eq] at hcauchy
  have hnorm_lhs : 2 * Real.pi * ‖deriv f z‖ =
      ‖∮ w in C(z, ρ), (1 / (w - z) ^ 2) • (f w - a)‖ := by
    rw [hcauchy, norm_smul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_of_nonneg Real.pi_pos.le]
  have hcont_sub : Continuous (fun θ : ℝ ↦ f (circleMap z ρ θ) - a) :=
    (hg_diff.continuousOn.mono (by rw [closure_ball _ hρ.1.ne'])).comp_continuous
      (continuous_circleMap z ρ) fun θ ↦ by
        rw [mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
          abs_of_pos hρ.1]
  have hle_int : 2 * Real.pi * ‖deriv f z‖ ≤
      ρ⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z ρ θ) - a‖ := by
    rw [hnorm_lhs, circleIntegral, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_
        ((hcont_sub.norm.const_mul ρ⁻¹).intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ ?_)
    · have h1 : Continuous (fun θ : ℝ ↦ deriv (circleMap z ρ) θ) := by
        simp_rw [deriv_circleMap]; exact (continuous_circleMap 0 ρ).mul continuous_const
      have h2 : Continuous (fun θ : ℝ ↦ (1 : ℂ) / (circleMap z ρ θ - z) ^ 2) :=
        continuous_const.div (((continuous_circleMap z ρ).sub continuous_const).pow 2) fun θ ↦ by
          rw [circleMap_sub_center]; exact pow_ne_zero 2 (circleMap_ne_center hρ.1.ne')
      exact (h1.smul (h2.smul hcont_sub)).norm.intervalIntegrable 0 (2 * Real.pi)
    · rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hρ.1, norm_div, norm_one,
        norm_pow, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ.1]
      exact (show ρ * (1 / ρ ^ 2 * ‖f (circleMap z ρ θ) - a‖) =
        ρ⁻¹ * ‖f (circleMap z ρ θ) - a‖ by field_simp [hρ.1.ne']).le
  have hper : Function.Periodic (fun θ : ℝ ↦ ‖f (circleMap z ρ θ) - a‖) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [periodic_circleMap]
  have hshift_θ : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z ρ θ) - a‖ =
      ∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap z ρ θ) - a‖ := by
    have hs := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hs
    rw [← hs, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hshift_θ] at hle_int
  have hmul_ρ2 : 2 * Real.pi * ρ ^ 2 * ‖deriv f z‖ ≤
      ρ * ∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap z ρ θ) - a‖ := by
    have h1 := mul_le_mul_of_nonneg_left hle_int (sq_nonneg ρ)
    have h2 : ρ ^ 2 * (ρ⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap z ρ θ) - a‖) =
        ρ * ∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap z ρ θ) - a‖ := by field_simp [hρ.1.ne']
    linarith
  have hint_θ : IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap z ρ θ) - a‖)
      (Ioo (-Real.pi) Real.pi) volume :=
    (hcont_sub.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hl_eq : ENNReal.ofReal (∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap z ρ θ) - a‖) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ‖(ball z r).indicator (fun u ↦ f u - a) (circleMap z ρ θ)‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_θ (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    have hmem : circleMap z ρ θ ∈ ball z r := by
      rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ.1]
      exact hρ.2
    rw [indicator_of_mem hmem, ofReal_norm]
  calc ENNReal.ofReal (2 * Real.pi * ρ ^ 2 * ‖deriv f z‖)
        ≤ ENNReal.ofReal (ρ * ∫ θ in Ioo (-Real.pi) Real.pi, ‖f (circleMap z ρ θ) - a‖) :=
          ENNReal.ofReal_le_ofReal hmul_ρ2
    _ = ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ‖(ball z r).indicator (fun u ↦ f u - a) (circleMap z ρ θ)‖ₑ := by
          rw [ENNReal.ofReal_mul hρ.1.le, hl_eq]

private lemma deriv_enorm_bound_on_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball z r ⊆ ball (0 : ℂ) 1) (a : ℂ) :
    ENNReal.ofReal ((2 / 3 : ℝ) * r * ‖deriv f z‖) ≤
      ⨍⁻ w in ball z r, ‖f w - a‖ₑ ∂diskAreaMeasure := by
  have hmeas_sub : Measurable (fun w : ℂ ↦ ‖(ball z r).indicator (fun u ↦ f u - a) w‖ₑ) :=
    (measurable_indicator_of_continuousOn isOpen_ball
      ((hf.continuousOn.mono hsub).sub continuousOn_const)).eNorm
  have hlhs_eval : ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal (2 * Real.pi * ρ ^ 2 * ‖deriv f z‖) =
      ENNReal.ofReal (2 * Real.pi * (r ^ 3 / 3) * ‖deriv f z‖) := by
    have hint : IntegrableOn (fun ρ : ℝ ↦ 2 * Real.pi * ρ ^ 2 * ‖deriv f z‖)
        (Ioo (0 : ℝ) r) volume :=
      ((by fun_prop : Continuous fun ρ : ℝ ↦ 2 * Real.pi * ρ ^ 2 * ‖deriv f z‖).continuousOn
        |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
    congr 1
    have hfact : ∫ ρ in (0 : ℝ)..r, 2 * Real.pi * ρ ^ 2 * ‖deriv f z‖ =
        (2 * Real.pi * ‖deriv f z‖) * ∫ ρ in (0 : ℝ)..r, ρ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun ρ _ ↦ by ring
    rw [hfact, integral_pow]; simp; ring
  have hint_mono : ENNReal.ofReal (2 * Real.pi * (r ^ 3 / 3) * ‖deriv f z‖) ≤
      ∫⁻ w in ball z r, ‖f w - a‖ₑ ∂volume := by
    have hpol := setLIntegral_ball_eq_polar z r
      (fun w ↦ ‖(ball z r).indicator (fun u ↦ f u - a) w‖ₑ) hmeas_sub
    have hind_eq : ∫⁻ w in ball z r, ‖(ball z r).indicator (fun u ↦ f u - a) w‖ₑ ∂volume =
        ∫⁻ w in ball z r, ‖f w - a‖ₑ ∂volume :=
      setLIntegral_congr_fun isOpen_ball.measurableSet fun w hw ↦ by rw [indicator_of_mem hw]
    rw [← hind_eq, hpol, ← hlhs_eval]
    exact setLIntegral_mono' measurableSet_Ioo fun _ hρ ↦ deriv_circle_lintegral_le hf hr hsub hρ a
  rw [setLAverage_diskAreaMeasure_eq_volume isOpen_ball.measurableSet hsub, setLAverage_eq,
    volume_ball_eq_ofReal z hr]
  calc ENNReal.ofReal ((2 / 3 : ℝ) * r * ‖deriv f z‖)
        = ENNReal.ofReal (2 * Real.pi * (r ^ 3 / 3) * ‖deriv f z‖) /
            ENNReal.ofReal (Real.pi * r ^ 2) := by
          rw [← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1; field_simp [Real.pi_pos.ne', hr.ne']
    _ ≤ (∫⁻ w in ball z r, ‖f w - a‖ₑ ∂volume) / ENNReal.ofReal (Real.pi * r ^ 2) :=
          ENNReal.div_le_div_right hint_mono _

/-- **Coifman–Rochberg–Weiss lower bound (ball BMO)**: for every holomorphic `f` on
`Metric.ball (0 : ℂ) 1`,
`eBlochSeminorm f ≤ ENNReal.ofReal 6 * diskBallBMOSeminorm f`. -/
theorem eBlochSeminorm_le_six_mul_diskBallBMOSeminorm {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eBlochSeminorm f ≤ ENNReal.ofReal 6 * diskBallBMOSeminorm f := by
  refine iSup_le fun ⟨z, hz⟩ ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (1 - ‖z‖) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hz1)
  have hsub : ball z r ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have hdist : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
    have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
    dsimp only [r] at hdist; linarith
  have hbound := deriv_enorm_bound_on_ball hf hr hsub (⨍ w in ball z r, f w ∂diskAreaMeasure)
  have hcoef : (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ 6 * ((2 / 3 : ℝ) * r * ‖deriv f z‖) := by
    have h1 : 1 - ‖z‖ ^ 2 ≤ 4 * r := by dsimp only [r]; nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg (deriv f z)]
  calc ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖)
        ≤ ENNReal.ofReal 6 * ENNReal.ofReal ((2 / 3 : ℝ) * r * ‖deriv f z‖) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal hcoef
    _ ≤ ENNReal.ofReal 6 * diskMeanOsc f (ball z r) := by gcongr; exact hbound
    _ ≤ ENNReal.ofReal 6 * diskBallBMOSeminorm f := by
          gcongr; exact diskMeanOsc_ball_le_diskBallBMOSeminorm hr hsub f

/-- **Coifman–Rochberg–Weiss lower bound (square BMO)**: for every holomorphic `f` on
`Metric.ball (0 : ℂ) 1`,
`eBlochSeminorm f ≤ ENNReal.ofReal (24 / Real.pi) * diskBMOSeminorm f`. -/
theorem eBlochSeminorm_le_mul_diskBMOSeminorm {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    eBlochSeminorm f ≤ ENNReal.ofReal (24 / Real.pi) * diskBMOSeminorm f := by
  refine iSup_le fun ⟨z, hz⟩ ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let s : ℝ := (1 - ‖z‖) / 2
  have hs : 0 < s := half_pos (sub_pos.mpr hz1)
  have hsq_sub : diskSquare z s ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    have hw_ball : ‖w - z‖ < Real.sqrt 2 * s := by
      simpa [mem_ball, dist_eq_norm] using diskSquare_subset_ball z hs hw
    have hsqrt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have htri : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
    rw [mem_ball_zero_iff]; dsimp only [s] at hw_ball; nlinarith
  have hball_sub : ball z s ⊆ ball (0 : ℂ) 1 := (ball_subset_diskSquare z s).trans hsq_sub
  have hbound := deriv_enorm_bound_on_ball hf hs hball_sub
    (⨍ w in diskSquare z s, f w ∂diskAreaMeasure)
  have havg_le : ⨍⁻ w in ball z s, ‖f w - ⨍ u in diskSquare z s, f u ∂diskAreaMeasure‖ₑ
        ∂diskAreaMeasure ≤ ENNReal.ofReal (4 / Real.pi) * diskMeanOsc f (diskSquare z s) := by
    rw [setLAverage_eq, diskMeanOsc_def, setLAverage_eq,
      diskAreaMeasure_ball_of_subset hs hball_sub, diskAreaMeasure_diskSquare hs hsq_sub]
    calc (∫⁻ w in ball z s, ‖f w - ⨍ u in diskSquare z s, f u ∂diskAreaMeasure‖ₑ ∂diskAreaMeasure) /
          ENNReal.ofReal (s ^ 2)
          ≤ (∫⁻ w in diskSquare z s, ‖f w - ⨍ u in diskSquare z s, f u ∂diskAreaMeasure‖ₑ
              ∂diskAreaMeasure) / ENNReal.ofReal (s ^ 2) :=
            ENNReal.div_le_div_right (lintegral_mono_set (ball_subset_diskSquare z s)) _
      _ = ENNReal.ofReal (4 / Real.pi) *
            ((∫⁻ w in diskSquare z s, ‖f w - ⨍ u in diskSquare z s, f u ∂diskAreaMeasure‖ₑ
              ∂diskAreaMeasure) / ENNReal.ofReal (4 * s ^ 2 / Real.pi)) := by
            have hfac : ENNReal.ofReal (4 * s ^ 2 / Real.pi) =
                ENNReal.ofReal (4 / Real.pi) * ENNReal.ofReal (s ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            rw [hfac, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
                (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, ← mul_assoc,
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                ENNReal.ofReal_ne_top, one_mul]
  have hcoef : (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ 6 * ((2 / 3 : ℝ) * s * ‖deriv f z‖) := by
    have h1 : 1 - ‖z‖ ^ 2 ≤ 4 * s := by dsimp only [s]; nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg (deriv f z)]
  calc ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖)
        ≤ ENNReal.ofReal 6 * ENNReal.ofReal ((2 / 3 : ℝ) * s * ‖deriv f z‖) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal hcoef
    _ ≤ ENNReal.ofReal 6 * (ENNReal.ofReal (4 / Real.pi) * diskMeanOsc f (diskSquare z s)) := by
          gcongr; exact hbound.trans havg_le
    _ = ENNReal.ofReal (24 / Real.pi) * diskMeanOsc f (diskSquare z s) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
    _ ≤ ENNReal.ofReal (24 / Real.pi) * diskBMOSeminorm f := by
          gcongr; exact diskMeanOsc_diskSquare_le_diskBMOSeminorm hs hsq_sub f

end CauchyLowerBound

/-! ### Coifman–Rochberg–Weiss Upper Bound (Disk BMO ≤ C · Bloch) -/

section BlochUpperBound

private lemma norm_sub_le_integral_segment {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {c w : ℂ} (hc : c ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖f w - f c‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv f (c + (t : ℂ) * (w - c))‖ * ‖w - c‖ := by
  let γ : ℝ → ℂ := fun t ↦ c + (t : ℂ) * (w - c)
  have hγ_mem : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hconv := (convex_ball (0 : ℂ) 1) hc hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have heq : (1 - t) • c + t • w = γ t := by
      simp only [γ, Complex.real_smul]; push_cast; ring
    rwa [heq] at hconv
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (γ s)) (deriv f (γ t) * (w - c)) t := fun t ht ↦ by
    have hda : HasDerivAt f (deriv f (γ t)) (γ t) :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (hγ_mem t ht))).hasDerivAt
    have hγd : HasDerivAt γ (w - c) t :=
      (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w - c)).const_add c).congr_deriv
        (by simp)
    exact ((hda.hasFDerivAt.restrictScalars ℝ).comp t hγd.hasFDerivAt).hasDerivAt.congr_deriv
      (by simp [mul_comm])
  have hcont_d : ContinuousOn (fun t : ℝ ↦ deriv f (γ t) * (w - c)) (uIcc 0 1) :=
    (((hf.analyticOnNhd isOpen_ball).deriv.continuousOn).comp
      (by fun_prop : Continuous γ).continuousOn fun t ht ↦ hγ_mem t ht).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d.intervalIntegrable
  rw [show γ 1 = w by simp [γ], show γ 0 = c by simp [γ]] at hftc
  rw [← hftc]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq
    (intervalIntegral.integral_congr fun _ _ ↦ norm_mul _ _)

private lemma continuousOn_deriv_segment {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {c w : ℂ} (hc : c ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ContinuousOn (fun t : ℝ ↦ ‖deriv f (c + (t : ℂ) * (w - c))‖ * ‖w - c‖) (Icc 0 1) := by
  have hγ_maps :
      MapsTo (fun t : ℝ ↦ c + (t : ℂ) * (w - c)) (Icc 0 1) (ball (0 : ℂ) 1) := fun t ht ↦ by
    have hconv := (convex_ball (0 : ℂ) 1) hc hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have heq : (1 - t) • c + t • w = c + (t : ℂ) * (w - c) := by
      simp only [Complex.real_smul]; push_cast; ring
    rwa [heq] at hconv
  exact ((((hf.analyticOnNhd isOpen_ball).deriv.continuousOn).comp
    (by fun_prop : Continuous fun t : ℝ ↦ c + (t : ℂ) * (w - c)).continuousOn hγ_maps).norm).mul
      continuousOn_const

private lemma norm_sub_le_bloch_log_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {M : ℝ} (hbloch : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ M)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball (0 : ℂ) 1)
    {w : ℂ} (hw : w ∈ ball c r) :
    ‖f w - f c‖ ≤ M * Real.log (r / (r - ‖w - c‖)) := by
  have hc : c ∈ ball (0 : ℂ) 1 := hsub (mem_ball_self hr)
  have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
  have hcr : ‖c‖ + r ≤ 1 := norm_add_radius_le_one_of_ball_subset hr hsub
  have hwc_lt : ‖w - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
  refine (norm_sub_le_integral_segment hf hc hw1).trans ?_
  have hcont_frac : ContinuousOn (fun t : ℝ ↦ ‖w - c‖ / (r - t * ‖w - c‖)) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun t ht ↦ by
      linarith [mul_le_of_le_one_left (norm_nonneg (w - c)) ht.2]
  have hmono : ∫ t in (0 : ℝ)..1, ‖deriv f (c + (t : ℂ) * (w - c))‖ * ‖w - c‖ ≤
      ∫ t in (0 : ℝ)..1, M * (‖w - c‖ / (r - t * ‖w - c‖)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_deriv_segment hf hc hw1).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul hcont_frac).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
    set z := c + (t : ℂ) * (w - c)
    have htw : t * ‖w - c‖ ≤ ‖w - c‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hz_norm : ‖z‖ ≤ ‖c‖ + t * ‖w - c‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_mul, Complex.norm_of_nonneg ht.1])
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have hden_pos : 0 < r - t * ‖w - c‖ := by linarith
    have h1z2_ge : r - t * ‖w - c‖ ≤ 1 - ‖z‖ ^ 2 := by
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz_ball]
    have hd_le : ‖deriv f z‖ ≤ M / (r - t * ‖w - c‖) := by
      rw [le_div_iff₀ hden_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right h1z2_ge (norm_nonneg _)).trans (hbloch z hz_ball)
    calc ‖deriv f z‖ * ‖w - c‖ ≤ (M / (r - t * ‖w - c‖)) * ‖w - c‖ :=
          mul_le_mul_of_nonneg_right hd_le (norm_nonneg _)
      _ = M * (‖w - c‖ / (r - t * ‖w - c‖)) := by ring
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul]; congr 1
  have hftc : ∫ t in (0 : ℝ)..1, ‖w - c‖ / (r - t * ‖w - c‖) =
      (-Real.log (r - 1 * ‖w - c‖)) - (-Real.log (r - 0 * ‖w - c‖)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -Real.log (r - t * ‖w - c‖)) (fun t ht ↦ ?_)
      (hcont_frac.intervalIntegrable_of_Icc zero_le_one)
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < r - t * ‖w - c‖ := by
      linarith [mul_le_of_le_one_left (norm_nonneg (w - c)) ht.2]
    have hlin : HasDerivAt (fun s : ℝ ↦ r - s * ‖w - c‖) (-‖w - c‖) t := by
      simpa using ((hasDerivAt_id t).mul_const ‖w - c‖).const_sub r
    exact (hlin.log hpos.ne').neg.congr_deriv (by ring)
  rw [hftc, one_mul, zero_mul, sub_zero, Real.log_div hr.ne' (sub_pos.mpr hwc_lt).ne']; ring

private lemma integrableOn_Ioo_log_div_sub {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ρ : ℝ ↦ Real.log (r / (r - ρ))) (Ioo (0 : ℝ) r) volume := by
  have h0 : IntervalIntegrable (fun ρ : ℝ ↦ Real.log (r - ρ)) volume 0 r := by
    simpa [sub_self, sub_zero] using
      ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := r)).comp_sub_left r).symm
  have h1 : IntegrableOn (fun ρ : ℝ ↦ Real.log r - Real.log (r - ρ)) (Ioo (0 : ℝ) r) volume :=
    (intervalIntegrable_const.sub h0).1.mono_set Ioo_subset_Ioc_self
  exact h1.congr_fun (fun ρ hρ ↦ (Real.log_div hr.ne' (sub_pos.mpr hρ.2).ne').symm)
    measurableSet_Ioo

private lemma integral_Ioo_log_div_sub {r : ℝ} (hr : 0 < r) :
    ∫ ρ in Ioo (0 : ℝ) r, Real.log (r / (r - ρ)) = r := by
  have hcomp : ∫ ρ in (0 : ℝ)..r, Real.log (r - ρ) = r * Real.log r - r := by
    rw [intervalIntegral.integral_comp_sub_left Real.log r, sub_self, sub_zero,
      integral_log_from_zero]
  have hint_log : IntervalIntegrable (fun ρ : ℝ ↦ Real.log (r - ρ)) volume 0 r := by
    simpa [sub_self, sub_zero] using
      ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := r)).comp_sub_left r).symm
  have heq : ∫ ρ in Ioo (0 : ℝ) r, Real.log (r / (r - ρ)) =
      ∫ ρ in (0 : ℝ)..r, (Real.log r - Real.log (r - ρ)) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ ρ ∂volume, ρ ≠ r by simp [ae_iff]] with ρ hρ hmem
    rw [uIoc_of_le hr.le] at hmem
    exact Real.log_div hr.ne' (sub_pos.mpr (lt_of_le_of_ne hmem.2 hρ)).ne'
  rw [heq, intervalIntegral.integral_sub intervalIntegrable_const hint_log,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, hcomp]; ring

/-- **Coifman–Rochberg–Weiss upper bound (ball BMO)**: for every holomorphic `f` on
`Metric.ball (0 : ℂ) 1`,
`diskBallBMOSeminorm f ≤ ENNReal.ofReal 4 * eBlochSeminorm f`. -/
theorem diskBallBMOSeminorm_le_four_mul_eBlochSeminorm {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    diskBallBMOSeminorm f ≤ ENNReal.ofReal 4 * eBlochSeminorm f := by
  by_cases htop : eBlochSeminorm f = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']; exact le_top
  · set M : ℝ := (eBlochSeminorm f).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hbloch : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ M := fun z hz ↦
      (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (le_iSup (fun w : ball (0 : ℂ) 1 ↦ ENNReal.ofReal ((1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖))
          ⟨z, hz⟩)
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by norm_num)]
    refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun hsub ↦ ?_
    have hmeas_f : AEStronglyMeasurable f diskAreaMeasure :=
      aestronglyMeasurable_diskAreaMeasure_of_continuousOn hf.continuousOn
    have hball_ne0 : diskAreaMeasure (ball c r) ≠ 0 := by
      rw [diskAreaMeasure_ball_of_subset hr hsub]
      exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
    refine (diskMeanOsc_le_two_mul_setLAverage_sub hmeas_f hball_ne0 (f c)).trans ?_
    rw [setLAverage_diskAreaMeasure_eq_volume isOpen_ball.measurableSet hsub, setLAverage_eq,
      volume_ball_eq_ofReal c hr]
    have hpt : ∫⁻ w in ball c r, ‖f w - f c‖ₑ ∂volume ≤
        ENNReal.ofReal M * ∫⁻ w in ball c r, ENNReal.ofReal (Real.log (r / (r - ‖w - c‖)))
          ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' isOpen_ball.measurableSet fun w hw ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hM_nn]
      exact ENNReal.ofReal_le_ofReal (norm_sub_le_bloch_log_ball hf hbloch hr hsub hw)
    have hlog_meas : Measurable (fun w : ℂ ↦ ENNReal.ofReal (Real.log (r / (r - ‖w - c‖)))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_log.comp (measurable_const.div
          (measurable_const.sub (continuous_id.sub continuous_const).norm.measurable)))
    have hpol : ∫⁻ w in ball c r, ENNReal.ofReal (Real.log (r / (r - ‖w - c‖))) ∂volume ≤
        ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
      rw [setLIntegral_ball_eq_polar c r _ hlog_meas]
      have hinner : ∀ ρ ∈ Ioo (0 : ℝ) r,
          ENNReal.ofReal ρ *
              ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal (Real.log (r / (r - ‖circleMap c ρ θ - c‖))) ≤
            ENNReal.ofReal (2 * Real.pi * r) * ENNReal.ofReal (Real.log (r / (r - ρ))) := by
        intro ρ hρ
        have hcm : ∀ θ : ℝ, ‖circleMap c ρ θ - c‖ = ρ := fun θ ↦ by
          rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ.1]
        simp_rw [hcm]
        rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
          mul_comm (ENNReal.ofReal (Real.log _)), ← mul_assoc, ← ENNReal.ofReal_mul hρ.1.le,
          mul_comm ρ (2 * Real.pi)]
        gcongr; exact hρ.2.le
      refine (setLIntegral_mono' measurableSet_Ioo hinner).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hnn : ∀ ρ ∈ Ioo (0 : ℝ) r, 0 ≤ Real.log (r / (r - ρ)) := fun ρ hρ ↦
        Real.log_nonneg ((one_le_div (sub_pos.mpr hρ.2)).mpr (by linarith [hρ.1]))
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioo_log_div_sub hr)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn)),
        integral_Ioo_log_div_sub hr, ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (by congr 1; ring)
    calc
      2 * ((∫⁻ w in ball c r, ‖f w - f c‖ₑ ∂volume) / ENNReal.ofReal (Real.pi * r ^ 2))
          ≤ 2 * ((ENNReal.ofReal M * ENNReal.ofReal (2 * Real.pi * r ^ 2)) /
              ENNReal.ofReal (Real.pi * r ^ 2)) := by gcongr; exact hpt.trans (by gcongr)
      _ = ENNReal.ofReal (4 * M) := by
            rw [← ENNReal.ofReal_mul hM_nn, ← ENNReal.ofReal_div_of_pos (by positivity),
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; field_simp [Real.pi_pos.ne', hr.ne']; ring

private lemma integral_segment_inv_le {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    R * ∫ t in (0 : ℝ)..1, ((1 - t) * R + t * u)⁻¹ ≤ 2 + 2 * Real.log (max (R / u) 1) := by
  have hden_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - t) * R + t * u := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | _
    · simpa using hR
    · nlinarith [ht.2]
  have hcont : ContinuousOn (fun t : ℝ ↦ ((1 - t) * R + t * u)⁻¹) (Icc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (hden_pos t ht).ne'
  by_cases hcase : R / 2 ≤ u
  · have hint : ∫ t in (0 : ℝ)..1, ((1 - t) * R + t * u)⁻¹ ≤ ∫ _ in (0 : ℝ)..1, (R / 2)⁻¹ :=
      intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable_of_Icc zero_le_one)
        intervalIntegrable_const fun t ht ↦ inv_anti₀ (half_pos hR) (by nlinarith [ht.1, ht.2])
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint
    have hmul : R * ∫ t in (0 : ℝ)..1, ((1 - t) * R + t * u)⁻¹ ≤ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hint hR.le
      rwa [show R * (R / 2)⁻¹ = 2 by field_simp [hR.ne']] at h1
    linarith [Real.log_nonneg (le_max_right (R / u) 1)]
  · push Not at hcase
    have hRu_pos : 0 < R - u := by linarith
    have hftc : ∫ t in (0 : ℝ)..1, ((1 - t) * R + t * u)⁻¹ = (R - u)⁻¹ * Real.log (R / u) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -(R - u)⁻¹ * Real.log ((1 - s) * R + s * u))
            (((1 - t) * R + t * u)⁻¹) t := fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * R + s * u) (u - R) t :=
          ((((hasDerivAt_id t).const_sub 1).mul_const R).add
            ((hasDerivAt_id t).mul_const u)).congr_deriv (by ring)
        exact ((hlin.log (hden_pos t ht).ne').const_mul (-(R - u)⁻¹)).congr_deriv
          (by field_simp [hRu_pos.ne', (hden_pos t ht).ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.intervalIntegrable_of_Icc zero_le_one)]
      simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero]
      rw [Real.log_div hR.ne' hu.ne']; ring
    rw [hftc, ← mul_assoc]
    have hfrac_le : R * (R - u)⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hRu_pos]; linarith
    have hlog_nn : 0 ≤ Real.log (R / u) := Real.log_nonneg ((one_le_div hu).mpr (by linarith))
    rw [max_eq_left ((one_le_div hu).mpr (by linarith))]; nlinarith

private lemma setLIntegral_diskSquare_log_re_le (c : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ w in diskSquare c s,
        ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |w.re - c.re|))) ∂volume ≤
      ENNReal.ofReal (4 * s ^ 2 * (Real.log (2 * Real.sqrt 2) + 1)) := by
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |x - c.re|)))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (Real.measurable_log.comp (measurable_const.div
      (measurable_const.sub (continuous_id.sub continuous_const).abs.measurable)))
  have hcomp : ∫⁻ w in diskSquare c s, g w.re ∂volume =
      ∫⁻ p in Ioo (c.re - s) (c.re + s) ×ˢ Ioo (c.im - s) (c.im + s), g p.1 ∂volume := by
    have hmp := Complex.volume_preserving_equiv_real_prod.restrict_preimage
      (s := Ioo (c.re - s) (c.re + s) ×ˢ Ioo (c.im - s) (c.im + s))
      (measurableSet_Ioo.prod measurableSet_Ioo)
    rw [← diskSquare_eq_preimage_prod] at hmp
    exact hmp.lintegral_comp_emb Complex.measurableEquivRealProd.measurableEmbedding (fun p ↦ g p.1)
  rw [show (fun w : ℂ ↦ ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |w.re - c.re|)))) =
      fun w ↦ g w.re from rfl, hcomp, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (f := fun p : ℝ × ℝ ↦ g p.1) (hg_meas.comp measurable_fst).aemeasurable]
  simp_rw [setLIntegral_const, Real.volume_Ioo, show c.im + s - (c.im - s) = 2 * s by ring,
    lintegral_mul_const _ hg_meas]
  have hshift : ∫⁻ x in Ioo (c.re - s) (c.re + s), g x ∂volume =
      ∫⁻ t in Ioo (-s) s, ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |t|))) ∂volume := by
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) c.re).restrict_preimage
      (s := Ioo (c.re - s) (c.re + s)) measurableSet_Ioo
    rw [show (fun t : ℝ ↦ t + c.re) ⁻¹' Ioo (c.re - s) (c.re + s) = Ioo (-s) s by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
        linarith] at hmp
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.addRight c.re).measurableEmbedding g]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [g]
  rw [hshift, (Ioo_union_Ico_eq_Ioo (neg_lt_zero.mpr hs) hs.le).symm,
    lintegral_union (A := Ioo (-s) 0) (B := Ico 0 s) measurableSet_Ico
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2)]
  have hneg : ∫⁻ t in Ioo (-s) 0,
        ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |t|))) ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) s, ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - t))) ∂volume := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Ioo (-s) 0) measurableSet_Ioo
    rw [show (fun t : ℝ ↦ -t) ⁻¹' Ioo (-s) 0 = Ioo (0 : ℝ) s by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
        linarith] at hmp
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |t|))))]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [abs_neg, abs_of_pos ht.1]
  have hpos : ∫⁻ t in Ico (0 : ℝ) s,
        ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |t|))) ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) s, ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - t))) ∂volume := by
    rw [setLIntegral_congr Ioo_ae_eq_Ico.symm]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_pos ht.1]
  rw [hneg, hpos, ← two_mul]
  have hlog2_nn : 0 ≤ Real.log (2 * Real.sqrt 2) :=
    Real.log_nonneg (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two])
  have heval_pos : ∫⁻ t in Ioo (0 : ℝ) s,
        ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - t))) ∂volume =
      ENNReal.ofReal (s * (Real.log (2 * Real.sqrt 2) + 1)) := by
    have hpt : ∀ t ∈ Ioo (0 : ℝ) s, Real.log (2 * Real.sqrt 2 * s / (s - t)) =
        Real.log (2 * Real.sqrt 2) + Real.log (s / (s - t)) := fun t ht ↦ by
      rw [show 2 * Real.sqrt 2 * s / (s - t) = (2 * Real.sqrt 2) * (s / (s - t)) by ring,
        Real.log_mul (by positivity) (div_pos hs (sub_pos.mpr ht.2)).ne']
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.log (2 * Real.sqrt 2))
        (Ioo (0 : ℝ) s) volume := integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hint_sum : IntegrableOn (fun t : ℝ ↦ Real.log (2 * Real.sqrt 2 * s / (s - t)))
        (Ioo (0 : ℝ) s) volume :=
      (hconst_int.add (integrableOn_Ioo_log_div_sub hs)).congr_fun
        (fun t ht ↦ (hpt t ht).symm) measurableSet_Ioo
    have hnn : ∀ t ∈ Ioo (0 : ℝ) s, 0 ≤ Real.log (2 * Real.sqrt 2 * s / (s - t)) := fun t ht ↦ by
      have hdiv : 1 ≤ s / (s - t) := (one_le_div (sub_pos.mpr ht.2)).mpr (by linarith [ht.1])
      rw [hpt t ht]; linarith [Real.log_nonneg hdiv]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sum
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn))]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioo hpt,
      integral_add hconst_int (integrableOn_Ioo_log_div_sub hs), setIntegral_const,
      Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hs.le, smul_eq_mul,
      integral_Ioo_log_div_sub hs]; ring
  rw [heval_pos, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1; ring)

private lemma setLIntegral_diskSquare_log_im_le (c : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ w in diskSquare c s,
        ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |w.im - c.im|))) ∂volume ≤
      ENNReal.ofReal (4 * s ^ 2 * (Real.log (2 * Real.sqrt 2) + 1)) := by
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv :=
        { toFun := fun w ↦ -Complex.I * w
          map_add' := fun x y ↦ mul_add _ x y
          map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring
          invFun := fun w ↦ Complex.I * w
          left_inv := fun w ↦ by simp [← mul_assoc]
          right_inv := fun w ↦ by simp [← mul_assoc] }
      norm_map' := fun w ↦ by simp }
  have hpre : (rot : ℂ → ℂ) ⁻¹' diskSquare (-Complex.I * c) s = diskSquare c s := by
    ext w
    suffices |w.im - c.im| < s ∧ |-w.re + c.re| < s ↔ |w.re - c.re| < s ∧ |w.im - c.im| < s by
      simpa [rot, mem_diskSquare_iff] using this
    rw [show -w.re + c.re = -(w.re - c.re) by ring, abs_neg, and_comm]
  have hmp := rot.measurePreserving.restrict_preimage
    (s := diskSquare (-Complex.I * c) s) (measurableSet_diskSquare _ _)
  rw [hpre] at hmp
  have hemb : MeasurableEmbedding (rot : ℂ → ℂ) :=
    (Homeomorph.mulLeft₀ (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)).measurableEmbedding
  have heq := hmp.lintegral_comp_emb hemb fun u : ℂ ↦
    ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |u.re - (-Complex.I * c).re|)))
  have hfun : ∀ w : ℂ, (rot w).re - (-Complex.I * c).re = w.im - c.im := fun w ↦ by simp [rot]
  simp_rw [hfun] at heq
  rw [heq]; exact setLIntegral_diskSquare_log_re_le (-Complex.I * c) hs

private lemma norm_sub_le_bloch_small_square {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hbloch : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ M)
    {c : ℂ} {s : ℝ} (hs : 0 < s) (hsub : diskSquare c s ⊆ ball (0 : ℂ) 1)
    (hsmall : Real.sqrt 2 * s ≤ (1 - ‖c‖) / 2) {w : ℂ} (hw : w ∈ diskSquare c s) :
    ‖f w - f c‖ ≤ M := by
  have hc : c ∈ ball (0 : ℂ) 1 := hsub (center_mem_diskSquare c hs)
  have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
  have hR_pos : 0 < 1 - ‖c‖ := sub_pos.mpr (mem_ball_zero_iff.mp hc)
  have hwc : ‖w - c‖ < Real.sqrt 2 * s := by
    simpa [mem_ball, dist_eq_norm] using diskSquare_subset_ball c hs hw
  refine (norm_sub_le_integral_segment hf hc hw1).trans ?_
  have hmono : ∫ t in (0 : ℝ)..1, ‖deriv f (c + (t : ℂ) * (w - c))‖ * ‖w - c‖ ≤
      ∫ _ in (0 : ℝ)..1, M := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_deriv_segment hf hc hw1).intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const fun t ht ↦ ?_
    set z := c + (t : ℂ) * (w - c)
    have hz_norm : ‖z‖ ≤ ‖c‖ + ‖w - c‖ := by
      calc
        ‖z‖ ≤ ‖c‖ + ‖(t : ℂ) * (w - c)‖ := norm_add_le _ _
        _ = ‖c‖ + t * ‖w - c‖ := by rw [norm_mul, Complex.norm_of_nonneg ht.1]
        _ ≤ ‖c‖ + ‖w - c‖ := by linarith [mul_le_of_le_one_left (norm_nonneg (w - c)) ht.2]
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have h1z2 : (1 - ‖c‖) / 2 ≤ 1 - ‖z‖ ^ 2 := by
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz_ball]
    have hd_le : ‖deriv f z‖ ≤ M / ((1 - ‖c‖) / 2) := by
      rw [le_div_iff₀ (half_pos hR_pos), mul_comm]
      exact (mul_le_mul_of_nonneg_right h1z2 (norm_nonneg _)).trans (hbloch z hz_ball)
    calc
      ‖deriv f z‖ * ‖w - c‖ ≤ (M / ((1 - ‖c‖) / 2)) * ((1 - ‖c‖) / 2) :=
        mul_le_mul hd_le (by linarith) (norm_nonneg _) (div_nonneg hM (half_pos hR_pos).le)
      _ = M := div_mul_cancel₀ M (half_pos hR_pos).ne'
  simpa using hmono

private lemma norm_sub_le_bloch_large_square {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {M : ℝ} (hM : 0 ≤ M) (hbloch : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ M)
    {c : ℂ} {s : ℝ} (hs : 0 < s) (hsub : diskSquare c s ⊆ ball (0 : ℂ) 1)
    (hlarge : (1 - ‖c‖) / 2 < Real.sqrt 2 * s) {w : ℂ} (hw : w ∈ diskSquare c s) :
    ‖f w - f c‖ ≤
      Real.sqrt 2 * M *
        (2 + 2 * Real.log (2 * Real.sqrt 2 * s / (s - |w.re - c.re|)) +
          2 * Real.log (2 * Real.sqrt 2 * s / (s - |w.im - c.im|))) := by
  have hc : c ∈ ball (0 : ℂ) 1 := hsub (center_mem_diskSquare c hs)
  have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
  set R : ℝ := 1 - ‖c‖
  set u : ℝ := 1 - ‖w‖
  have hR_pos : 0 < R := sub_pos.mpr (mem_ball_zero_iff.mp hc)
  have hu_pos : 0 < u := sub_pos.mpr (mem_ball_zero_iff.mp hw1)
  have hs_le_R : s ≤ R := by
    have h1 := norm_add_radius_le_one_of_ball_subset hs ((ball_subset_diskSquare c s).trans hsub)
    dsimp only [R]; linarith
  have hwc : ‖w - c‖ ≤ Real.sqrt 2 * R := by
    have h1 : ‖w - c‖ < Real.sqrt 2 * s := by
      simpa [mem_ball, dist_eq_norm] using diskSquare_subset_ball c hs hw
    exact h1.le.trans (mul_le_mul_of_nonneg_left hs_le_R (Real.sqrt_nonneg 2))
  refine (norm_sub_le_integral_segment hf hc hw1).trans ?_
  have hden_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - t) * R + t * u := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | _
    · simpa using hR_pos
    · nlinarith [ht.2]
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ (Real.sqrt 2 * M * R) * ((1 - t) * R + t * u)⁻¹)
      (Icc 0 1) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (hden_pos t ht).ne')
  have hmono : ∫ t in (0 : ℝ)..1, ‖deriv f (c + (t : ℂ) * (w - c))‖ * ‖w - c‖ ≤
      ∫ t in (0 : ℝ)..1, (Real.sqrt 2 * M * R) * ((1 - t) * R + t * u)⁻¹ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_deriv_segment hf hc hw1).intervalIntegrable_of_Icc zero_le_one)
      (hcont_rhs.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
    set z := c + (t : ℂ) * (w - c)
    have hz_eq : z = (1 - t) • c + t • w := by simp only [z, Complex.real_smul]; push_cast; ring
    have hz_norm : ‖z‖ ≤ (1 - t) * ‖c‖ + t * ‖w‖ := by
      rw [hz_eq]
      calc
        ‖(1 - t) • c + t • w‖ ≤ ‖(1 - t) • c‖ + ‖t • w‖ := norm_add_le _ _
        _ = (1 - t) * ‖c‖ + t * ‖w‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                Real.norm_of_nonneg ht.1]
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [hz_eq]; exact (convex_ball (0 : ℂ) 1) hc hw1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have h1z2 : (1 - t) * R + t * u ≤ 1 - ‖z‖ ^ 2 := by
      have h1z : (1 - t) * R + t * u ≤ 1 - ‖z‖ := by dsimp only [R, u]; linarith
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz_ball]
    have hd_le : ‖deriv f z‖ ≤ M * ((1 - t) * R + t * u)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (hden_pos t ht), mul_comm]
      exact (mul_le_mul_of_nonneg_right h1z2 (norm_nonneg _)).trans (hbloch z hz_ball)
    calc
      ‖deriv f z‖ * ‖w - c‖ ≤ (M * ((1 - t) * R + t * u)⁻¹) * (Real.sqrt 2 * R) :=
        mul_le_mul hd_le hwc (norm_nonneg _) (mul_nonneg hM (inv_nonneg.mpr (hden_pos t ht).le))
      _ = (Real.sqrt 2 * M * R) * ((1 - t) * R + t * u)⁻¹ := by ring
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul, mul_assoc (Real.sqrt 2 * M)]
  refine mul_le_mul_of_nonneg_left ((integral_segment_inv_le hR_pos hu_pos).trans ?_)
    (mul_nonneg (Real.sqrt_nonneg 2) hM)
  let d : ℝ := min (s - |w.re - c.re|) (s - |w.im - c.im|)
  have hd_pos : 0 < d := lt_min (sub_pos.mpr hw.1) (sub_pos.mpr hw.2)
  have hd_ball : ball w d ⊆ diskSquare c s := fun v hv ↦ by
    have hvw : ‖v - w‖ < d := by simpa [mem_ball, dist_eq_norm] using hv
    refine ⟨?_, ?_⟩
    · have hre : |v.re - w.re| ≤ ‖v - w‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (v - w)
      have h1 : |v.re - c.re| ≤ |v.re - w.re| + |w.re - c.re| := by
        simpa [sub_add_sub_cancel] using abs_add_le (v.re - w.re) (w.re - c.re)
      linarith [min_le_left (s - |w.re - c.re|) (s - |w.im - c.im|)]
    · have him : |v.im - w.im| ≤ ‖v - w‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (v - w)
      have h1 : |v.im - c.im| ≤ |v.im - w.im| + |w.im - c.im| := by
        simpa [sub_add_sub_cancel] using abs_add_le (v.im - w.im) (w.im - c.im)
      linarith [min_le_right (s - |w.re - c.re|) (s - |w.im - c.im|)]
  have hd_le_u : d ≤ u := by
    have h1 := norm_add_radius_le_one_of_ball_subset hd_pos (hd_ball.trans hsub)
    dsimp only [u]; linarith
  have hratio : max (R / u) 1 ≤ 2 * Real.sqrt 2 * s / d := by
    refine max_le ((div_le_div_of_nonneg_left hR_pos.le hd_pos hd_le_u).trans
      (div_le_div_of_nonneg_right (by dsimp only [R]; linarith) hd_pos.le)) ?_
    rw [one_le_div hd_pos]
    have hd_le_s : d ≤ s := (min_le_left _ _).trans (by linarith [abs_nonneg (w.re - c.re)])
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  have hlog_le : Real.log (max (R / u) 1) ≤ Real.log (2 * Real.sqrt 2 * s / d) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hratio
  have hlog_re_nn : 0 ≤ Real.log (2 * Real.sqrt 2 * s / (s - |w.re - c.re|)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hw.1)).mpr (by
      nlinarith [abs_nonneg (w.re - c.re), Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]))
  have hlog_im_nn : 0 ≤ Real.log (2 * Real.sqrt 2 * s / (s - |w.im - c.im|)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hw.2)).mpr (by
      nlinarith [abs_nonneg (w.im - c.im), Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]))
  have hlog_min : Real.log (2 * Real.sqrt 2 * s / d) ≤
      Real.log (2 * Real.sqrt 2 * s / (s - |w.re - c.re|)) +
        Real.log (2 * Real.sqrt 2 * s / (s - |w.im - c.im|)) := by
    rcases le_total (s - |w.re - c.re|) (s - |w.im - c.im|) with hle | hle
    · rw [show d = s - |w.re - c.re| from min_eq_left hle]; linarith
    · rw [show d = s - |w.im - c.im| from min_eq_right hle]; linarith
  linarith

private lemma setLIntegral_diskSquare_large_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {M : ℝ} (hM : 0 ≤ M)
    (hbloch : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ M)
    {c : ℂ} {s : ℝ} (hs : 0 < s) (hsub : diskSquare c s ⊆ ball (0 : ℂ) 1)
    (hlarge : (1 - ‖c‖) / 2 < Real.sqrt 2 * s) :
    2 * ((∫⁻ w in diskSquare c s, ‖f w - f c‖ₑ ∂volume) / ENNReal.ofReal (4 * s ^ 2)) ≤
      ENNReal.ofReal (40 * M) := by
  let C₁ : ℝ := Real.sqrt 2 * M
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (Real.sqrt_nonneg 2) hM
  let Lre : ℂ → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |w.re - c.re|)))
  let Lim : ℂ → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal (Real.log (2 * Real.sqrt 2 * s / (s - |w.im - c.im|)))
  have hLre_meas : Measurable Lre := ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
    (measurable_const.div
      (measurable_const.sub (Complex.continuous_re.sub continuous_const).abs.measurable)))
  have hLim_meas : Measurable Lim := ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
    (measurable_const.div
      (measurable_const.sub (Complex.continuous_im.sub continuous_const).abs.measurable)))
  have hlog2_nn : 0 ≤ Real.log (2 * Real.sqrt 2) :=
    Real.log_nonneg (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two])
  have hint_le : ∫⁻ w in diskSquare c s, ‖f w - f c‖ₑ ∂volume ≤ ENNReal.ofReal C₁ *
      (ENNReal.ofReal (2 * (4 * s ^ 2)) +
        ENNReal.ofReal (2 * (4 * s ^ 2 * (Real.log (2 * Real.sqrt 2) + 1))) +
        ENNReal.ofReal (2 * (4 * s ^ 2 * (Real.log (2 * Real.sqrt 2) + 1)))) := by
    have hstep1 : ∫⁻ w in diskSquare c s, ‖f w - f c‖ₑ ∂volume ≤
        ∫⁻ w in diskSquare c s, ENNReal.ofReal C₁ * (2 + 2 * Lre w + 2 * Lim w) ∂volume := by
      refine setLIntegral_mono' (measurableSet_diskSquare c s) fun w hw ↦ ?_
      rw [← ofReal_norm]
      have hlog_re_nn : 0 ≤ Real.log (2 * Real.sqrt 2 * s / (s - |w.re - c.re|)) :=
        Real.log_nonneg ((one_le_div (sub_pos.mpr hw.1)).mpr (by
          nlinarith [abs_nonneg (w.re - c.re), Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]))
      have hlog_im_nn : 0 ≤ Real.log (2 * Real.sqrt 2 * s / (s - |w.im - c.im|)) :=
        Real.log_nonneg ((one_le_div (sub_pos.mpr hw.2)).mpr (by
          nlinarith [abs_nonneg (w.im - c.im), Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]))
      refine (ENNReal.ofReal_le_ofReal
        (norm_sub_le_bloch_large_square hf hM hbloch hs hsub hlarge hw)).trans_eq ?_
      dsimp only [C₁, Lre, Lim]
      rw [ENNReal.ofReal_mul hC₁_nn, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by norm_num) (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]; norm_num
    refine hstep1.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
    rw [lintegral_add_right _ (hLim_meas.const_mul 2),
      lintegral_add_right _ (hLre_meas.const_mul 2), setLIntegral_const, volume_diskSquare c hs,
      lintegral_const_mul 2 hLre_meas, lintegral_const_mul 2 hLim_meas]
    have h2m : ∀ x : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := fun _ ↦ by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    rw [h2m (4 * s ^ 2), ← h2m (4 * s ^ 2 * (Real.log (2 * Real.sqrt 2) + 1))]
    gcongr; exacts [setLIntegral_diskSquare_log_re_le c hs, setLIntegral_diskSquare_log_im_le c hs]
  have hconst_le : 2 * Real.sqrt 2 * (6 + 4 * Real.log (2 * Real.sqrt 2)) ≤ 40 := by
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
    have hlog_le : Real.log (2 * Real.sqrt 2) ≤ 2 * Real.sqrt 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    nlinarith [Real.sqrt_nonneg 2, Real.mul_self_sqrt zero_le_two]
  calc 2 * ((∫⁻ w in diskSquare c s, ‖f w - f c‖ₑ ∂volume) / ENNReal.ofReal (4 * s ^ 2))
        ≤ 2 * ((ENNReal.ofReal C₁ * (ENNReal.ofReal (2 * (4 * s ^ 2)) +
            ENNReal.ofReal (2 * (4 * s ^ 2 * (Real.log (2 * Real.sqrt 2) + 1))) +
            ENNReal.ofReal (2 * (4 * s ^ 2 * (Real.log (2 * Real.sqrt 2) + 1))))) /
            ENNReal.ofReal (4 * s ^ 2)) := by gcongr
    _ = ENNReal.ofReal (2 * Real.sqrt 2 * (6 + 4 * Real.log (2 * Real.sqrt 2)) * M) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC₁_nn,
            ← ENNReal.ofReal_div_of_pos (by positivity : 0 < 4 * s ^ 2),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; dsimp only [C₁]; field_simp [hs.ne']; ring
    _ ≤ ENNReal.ofReal (40 * M) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst_le hM)

/-- **Coifman–Rochberg–Weiss upper bound (square BMO)**: for every holomorphic `f` on
`Metric.ball (0 : ℂ) 1`,
`diskBMOSeminorm f ≤ ENNReal.ofReal 40 * eBlochSeminorm f`. -/
theorem diskBMOSeminorm_le_mul_eBlochSeminorm {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    diskBMOSeminorm f ≤ ENNReal.ofReal 40 * eBlochSeminorm f := by
  by_cases htop : eBlochSeminorm f = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']; exact le_top
  · set M : ℝ := (eBlochSeminorm f).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hbloch : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ M := fun z hz ↦
      (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (le_iSup (fun w : ball (0 : ℂ) 1 ↦ ENNReal.ofReal ((1 - ‖(w : ℂ)‖ ^ 2) * ‖deriv f w‖))
          ⟨z, hz⟩)
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by norm_num)]
    refine iSup_le fun c ↦ iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun hsub ↦ ?_
    have hsq_ne0 : diskAreaMeasure (diskSquare c s) ≠ 0 := by
      rw [diskAreaMeasure_diskSquare hs hsub]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    refine (diskMeanOsc_le_two_mul_setLAverage_sub
      (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hf.continuousOn) hsq_ne0 (f c)).trans ?_
    rw [setLAverage_diskAreaMeasure_eq_volume (measurableSet_diskSquare c s) hsub, setLAverage_eq,
      volume_diskSquare c hs]
    by_cases hsmall : Real.sqrt 2 * s ≤ (1 - ‖c‖) / 2
    · have hint_le : ∫⁻ w in diskSquare c s, ‖f w - f c‖ₑ ∂volume ≤
          ENNReal.ofReal M * ENNReal.ofReal (4 * s ^ 2) := by
        refine (setLIntegral_mono' (measurableSet_diskSquare c s) fun w hw ↦ ?_).trans_eq
          (by rw [setLIntegral_const, volume_diskSquare c hs])
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (norm_sub_le_bloch_small_square hf hM_nn hbloch hs hsub hsmall hw)
      calc 2 * ((∫⁻ w in diskSquare c s, ‖f w - f c‖ₑ ∂volume) / ENNReal.ofReal (4 * s ^ 2))
            ≤ 2 * ((ENNReal.ofReal M * ENNReal.ofReal (4 * s ^ 2)) /
                ENNReal.ofReal (4 * s ^ 2)) := by gcongr
        _ = ENNReal.ofReal (2 * M) := by
              rw [ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                ENNReal.ofReal_ne_top, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ENNReal.ofReal (40 * M) := ENNReal.ofReal_le_ofReal (by linarith)
    · exact setLIntegral_diskSquare_large_le hf hM_nn hbloch hs hsub (not_le.mp hsmall)

end BlochUpperBound

/-! ### Full Coifman–Rochberg–Weiss Equivalences and Concrete Witnesses -/

section EquivalencesAndWitnesses

/-- A holomorphic function on `Metric.ball (0 : ℂ) 1` has finite square-BMO seminorm if and only if
it satisfies the Bloch bound. -/
theorem diskBMOSeminorm_lt_top_iff_satisfiesBlochBound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    diskBMOSeminorm f < ∞ ↔ SatisfiesBlochBound f := by
  rw [← eBlochSeminorm_lt_top_iff_satisfiesBlochBound]
  exact ⟨fun h ↦ (eBlochSeminorm_le_mul_diskBMOSeminorm hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),
    fun h ↦ (diskBMOSeminorm_le_mul_eBlochSeminorm hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

/-- A holomorphic function on `Metric.ball (0 : ℂ) 1` has finite ball-BMO seminorm if and only if
it satisfies the Bloch bound. -/
theorem diskBallBMOSeminorm_lt_top_iff_satisfiesBlochBound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    diskBallBMOSeminorm f < ∞ ↔ SatisfiesBlochBound f := by
  rw [← eBlochSeminorm_lt_top_iff_satisfiesBlochBound]
  exact ⟨fun h ↦ (eBlochSeminorm_le_six_mul_diskBallBMOSeminorm hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),
    fun h ↦ (diskBallBMOSeminorm_le_four_mul_eBlochSeminorm hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

/-- Square-BMO is bounded by a constant multiple of ball-BMO for every holomorphic function on
`Metric.ball (0 : ℂ) 1`. -/
theorem diskBMOSeminorm_le_mul_diskBallBMOSeminorm_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    diskBMOSeminorm f ≤ ENNReal.ofReal 240 * diskBallBMOSeminorm f := by
  calc diskBMOSeminorm f ≤ ENNReal.ofReal 40 * eBlochSeminorm f :=
        diskBMOSeminorm_le_mul_eBlochSeminorm hf
    _ ≤ ENNReal.ofReal 40 * (ENNReal.ofReal 6 * diskBallBMOSeminorm f) := by
        gcongr; exact eBlochSeminorm_le_six_mul_diskBallBMOSeminorm hf
    _ = ENNReal.ofReal 240 * diskBallBMOSeminorm f := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- Ball-BMO is bounded by a constant multiple of square-BMO for every holomorphic function on
`Metric.ball (0 : ℂ) 1`. -/
theorem diskBallBMOSeminorm_le_mul_diskBMOSeminorm_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    diskBallBMOSeminorm f ≤ ENNReal.ofReal (96 / Real.pi) * diskBMOSeminorm f := by
  calc diskBallBMOSeminorm f ≤ ENNReal.ofReal 4 * eBlochSeminorm f :=
        diskBallBMOSeminorm_le_four_mul_eBlochSeminorm hf
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (24 / Real.pi) * diskBMOSeminorm f) := by
        gcongr; exact eBlochSeminorm_le_mul_diskBMOSeminorm hf
    _ = ENNReal.ofReal (96 / Real.pi) * diskBMOSeminorm f := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring

private lemma pi_div_24_mul_eBlochSeminorm_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ENNReal.ofReal (Real.pi / 24) * eBlochSeminorm f ≤ diskBMOSeminorm f := by
  calc ENNReal.ofReal (Real.pi / 24) * eBlochSeminorm f
        ≤ ENNReal.ofReal (Real.pi / 24) * (ENNReal.ofReal (24 / Real.pi) * diskBMOSeminorm f) := by
          gcongr; exact eBlochSeminorm_le_mul_diskBMOSeminorm hf
    _ = diskBMOSeminorm f := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show (Real.pi / 24) * (24 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
            ENNReal.ofReal_one, one_mul]

/-- **Coifman–Rochberg–Weiss Bloch–BMO equivalence on `Complex.DiskBlochSpace`**: for every
`f : DiskBlochSpace`,
`ENNReal.ofReal (Real.pi / 24) * ENNReal.ofReal f.seminorm ≤ diskBMOSeminorm f` and
`diskBMOSeminorm f ≤ ENNReal.ofReal 40 * ENNReal.ofReal f.seminorm`. -/
theorem bloch_diskBMO_equiv_diskBlochSpace (f : DiskBlochSpace) :
    ENNReal.ofReal (Real.pi / 24) * ENNReal.ofReal f.seminorm ≤ diskBMOSeminorm f ∧
      diskBMOSeminorm f ≤ ENNReal.ofReal 40 * ENNReal.ofReal f.seminorm := by
  rw [← eBlochSeminorm_diskBlochSpace f]
  exact ⟨pi_div_24_mul_eBlochSeminorm_le f.differentiableOn,
    diskBMOSeminorm_le_mul_eBlochSeminorm f.differentiableOn⟩

/-- **Coifman–Rochberg–Weiss Bloch–BMO equivalence**: there exist positive constants `C₁, C₂` such
that every holomorphic function `f` on `Metric.ball (0 : ℂ) 1` satisfies `SatisfiesBlochBound f` if
and only if `diskBMOSeminorm f < ∞`, and when it does,
`ENNReal.ofReal C₁ * ENNReal.ofReal (blochSeminorm f) ≤ diskBMOSeminorm f ≤
  ENNReal.ofReal C₂ * ENNReal.ofReal (blochSeminorm f)`. -/
theorem exists_bloch_diskBMO_equiv :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (SatisfiesBlochBound f ↔ diskBMOSeminorm f < ∞) ∧
      (SatisfiesBlochBound f →
        ENNReal.ofReal C₁ * ENNReal.ofReal (blochSeminorm f) ≤ diskBMOSeminorm f ∧
          diskBMOSeminorm f ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (blochSeminorm f)) := by
  refine ⟨Real.pi / 24, by positivity, 40, by norm_num, fun f hf ↦ ?_⟩
  refine ⟨(diskBMOSeminorm_lt_top_iff_satisfiesBlochBound hf).symm, fun hbl ↦ ?_⟩
  rw [← eBlochSeminorm_eq_ofReal_blochSeminorm hbl]
  exact ⟨pi_div_24_mul_eBlochSeminorm_le hf, diskBMOSeminorm_le_mul_eBlochSeminorm hf⟩

/-- Non-degenerate witness: the identity function has strictly positive disc BMO seminorm. -/
theorem diskBMOSeminorm_id_pos : 0 < diskBMOSeminorm id := by
  have h := pi_div_24_mul_eBlochSeminorm_le differentiableOn_id
  rw [eBlochSeminorm_eq_ofReal_blochSeminorm satisfiesBlochBound_id, blochSeminorm_id,
    ENNReal.ofReal_one, mul_one] at h
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) h

/-- Non-degenerate witness: the identity function has finite disc BMO seminorm. -/
theorem diskBMOSeminorm_id_lt_top : diskBMOSeminorm id < ∞ :=
  (diskBMOSeminorm_lt_top_iff_satisfiesBlochBound differentiableOn_id).mpr satisfiesBlochBound_id

/-- Non-degenerate unbounded Bloch witness: `Complex.DiskBlochSpace.negLogOneSub` has finite
disc BMO seminorm. -/
theorem diskBMOSeminorm_negLogOneSub_lt_top :
    diskBMOSeminorm DiskBlochSpace.negLogOneSub < ∞ :=
  (diskBMOSeminorm_lt_top_iff_satisfiesBlochBound
    DiskBlochSpace.negLogOneSub.differentiableOn).mpr
    DiskBlochSpace.negLogOneSub.satisfiesBlochBound

/-- Negative witness: the non-Bloch holomorphic function `z ↦ (1 - z)⁻¹` has infinite disc BMO
seminorm. -/
theorem diskBMOSeminorm_inv_one_sub_eq_top :
    diskBMOSeminorm (fun z : ℂ ↦ (1 - z)⁻¹) = ∞ := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z)⁻¹) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).sub differentiableOn_id).inv fun z hz h0 ↦ by
      rw [← sub_eq_zero.mp h0, mem_ball_zero_iff, norm_one] at hz; exact lt_irrefl 1 hz
  by_contra hne
  rcases (diskBMOSeminorm_lt_top_iff_satisfiesBlochBound hdiff).mp
    (lt_top_iff_ne_top.mpr hne) with ⟨C, hC⟩
  let K : ℝ := max C 0 + 1
  have hK : 0 < K := by dsimp only [K]; linarith [le_max_right C 0]
  let r : ℝ := 1 - (K + 1)⁻¹
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ K + 1)]
  have hr1 : r < 1 := sub_lt_self 1 (inv_pos.mpr (by linarith))
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  have h1mr : (1 : ℂ) - (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith
  have hderiv : deriv (fun w : ℂ ↦ (1 - w)⁻¹) (r : ℂ) = ((1 - (r : ℂ)) ^ 2)⁻¹ := by
    simpa [neg_div, neg_neg, one_div] using
      (((hasDerivAt_id (r : ℂ)).const_sub 1).fun_inv h1mr).deriv
  have hle := hC (r : ℂ) hz
  rw [hderiv, norm_inv, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hr1.le), Complex.norm_of_nonneg hr0,
    show (1 - r ^ 2) * ((1 - r) ^ 2)⁻¹ = (1 + r) / (1 - r) by
      field_simp [(sub_pos.mpr hr1).ne']; ring,
    show 1 - r = (K + 1)⁻¹ by dsimp only [r]; ring, div_inv_eq_mul] at hle
  nlinarith [le_max_left C 0]

end EquivalencesAndWitnesses

end Complex
