module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.PoissonJensen

import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zheng–Korhonen Difference Lemma for Subnormal Meromorphic Functions

This module proves the unconditional difference lemma on the logarithmic derivative for
transcendental subnormal meromorphic functions on `ℂ` (Zheng–Korhonen) and its main
consequences for shifted proximity, counting, and characteristic functions:

1. **Sharp Poisson kernel difference circle-average bound**
   (`circleAverage_abs_poissonKernel_sub_le`) and its Tonelli consequence for planar Poisson
   integrals (`circleAverage_abs_planarPoissonIntegral_sub_le`,
   `circleAverage_abs_planarPoissonIntegral_log_norm_sub_le`), with the factor `R` cancelling
   completely via weighted AM–GM and `circleAverage_inv_norm_sub_sq`.
2. **Quantitative difference proximity bound** (`proximity_shift_div_le`), combining the full
   Poisson–Jensen formula with the Blaschke circle-average estimates.
3. **Zheng–Korhonen Difference Lemma** (`proximity_shift_div_isSmallError`): for every
   transcendental subnormal meromorphic function `f : ℂ → ℂ` and every complex shift `c : ℂ`,
   `proximity (fun z ↦ f (z + c) / f z) ⊤` is a small error term `IsSmallError f`.
4. **Shift invariance corollaries** (`proximity_div_shift_isSmallError`,
   `proximity_shift_sub_isSmallError_complex`, `logCounting_top_shift_sub_isSmallError_complex`,
   `characteristic_shift_sub_isSmallError_complex`): for every transcendental subnormal meromorphic
   function `f` and shift `c : ℂ`, the proximity, pole counting, and Nevanlinna characteristic
   functions of `z ↦ f (z + c)` agree with those of `f` up to `IsSmallError f`.

## Main declarations

* `ValueDistribution.circleAverage_abs_poissonKernel_sub_le`
* `ValueDistribution.circleAverage_abs_planarPoissonIntegral_sub_le`
* `ValueDistribution.circleAverage_abs_planarPoissonIntegral_log_norm_sub_le`
* `ValueDistribution.proximity_shift_div_le`
* `ValueDistribution.proximity_shift_div_isSmallError`
* `ValueDistribution.proximity_div_shift_isSmallError`
* `ValueDistribution.proximity_shift_sub_isSmallError_complex`
* `ValueDistribution.logCounting_top_shift_sub_isSmallError_complex`
* `ValueDistribution.characteristic_shift_sub_isSmallError_complex`

## References

* Rui-Chun Chen, Zhi-Tao Wen, *Difference "abc" theorem for entire functions and Difference
  analogue of truncated version of Nevanlinna second main theorem*, arXiv:2405.06317 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory MeromorphicOn Metric Real Set Topology

namespace ValueDistribution

/-! ### Section 1: Poisson Kernel Difference and Planar Poisson Integral Estimates -/

section PoissonDifference

private lemma abs_poissonKernel_sub_le {w₁ w₂ ζ : ℂ} (h₁ : ζ ≠ w₁) (h₂ : ζ ≠ w₂) :
    |poissonKernel 0 w₁ ζ - poissonKernel 0 w₂ ζ| ≤
      2 * ‖ζ‖ * ‖w₁ - w₂‖ / (‖ζ - w₁‖ * ‖ζ - w₂‖) := by
  have hsub₁ : ζ - w₁ ≠ 0 := sub_ne_zero.mpr h₁
  have hsub₂ : ζ - w₂ ≠ 0 := sub_ne_zero.mpr h₂
  have hdiff : poissonKernel 0 w₁ ζ - poissonKernel 0 w₂ ζ =
      (2 * ζ * (w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))).re := by
    have hk₁ : poissonKernel 0 w₁ ζ = ((ζ + w₁) / (ζ - w₁)).re := by
      simpa [herglotzRieszKernel_def] using
        congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w₁)) ζ
    have hk₂ : poissonKernel 0 w₂ ζ = ((ζ + w₂) / (ζ - w₂)).re := by
      simpa [herglotzRieszKernel_def] using
        congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w₂)) ζ
    rw [hk₁, hk₂, ← Complex.sub_re]
    congr 1; field_simp [hsub₁, hsub₂]; ring
  rw [hdiff]
  calc |(2 * ζ * (w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))).re|
      ≤ ‖2 * ζ * (w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))‖ := Complex.abs_re_le_norm _
    _ = 2 * ‖ζ‖ * ‖w₁ - w₂‖ / (‖ζ - w₁‖ * ‖ζ - w₂‖) := by simp

private lemma circleIntegrable_inv_norm_sub_sq {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : r < ‖a‖) :
    CircleIntegrable (fun z ↦ ‖a - z‖⁻¹ ^ 2) 0 r := by
  refine ContinuousOn.circleIntegrable' ?_
  refine (((continuousOn_const.sub continuousOn_id).norm).inv₀ fun z hz ↦ ?_).pow 2
  have hz_norm : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using hz
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    change a = z at h; rw [h, hz_norm] at ha; exact lt_irrefl _ ha)

private lemma continuous_poissonKernel_circleMap {r R : ℝ} {w₀ : ℂ}
    (hr : 0 < r) (hwR : r + ‖w₀‖ < R) :
    Continuous (fun p : ℝ × ℝ ↦
      poissonKernel 0 (circleMap 0 r p.1 + w₀) (circleMap 0 R p.2)) := by
  have hR : 0 < R := by linarith [norm_nonneg w₀]
  have heq : (fun p : ℝ × ℝ ↦ poissonKernel 0 (circleMap 0 r p.1 + w₀) (circleMap 0 R p.2)) =
      fun p ↦ (‖circleMap 0 R p.2‖ ^ 2 - ‖circleMap 0 r p.1 + w₀‖ ^ 2) /
        ‖circleMap 0 R p.2 - (circleMap 0 r p.1 + w₀)‖ ^ 2 := by
    ext p; simp [poissonKernel_def]
  rw [heq]
  refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
  intro h0
  have h1 : ‖circleMap 0 R p.2‖ = R := by simp [abs_of_pos hR]
  have h2 : ‖circleMap 0 r p.1‖ = r := by simp [abs_of_pos hr]
  have h3 : ‖circleMap 0 R p.2‖ ≤ ‖circleMap 0 r p.1‖ + ‖w₀‖ := by
    rw [sub_eq_zero.mp h0]; exact norm_add_le _ _
  linarith

/-- Sharp circle-average bound for the shifted Poisson kernel difference: for `0 < r`,
`r + ‖c‖ < R`, and `‖ζ‖ = R`, the circle average of `|K(z + c, ζ) - K(z, ζ)|` over `sphere 0 r`
is bounded by `2 * ‖c‖ / (R - r - ‖c‖)`, completely independent of `R`. -/
theorem circleAverage_abs_poissonKernel_sub_le {r R : ℝ} {c ζ : ℂ}
    (hr : 0 < r) (hcR : r + ‖c‖ < R) (hζ : ‖ζ‖ = R) :
    circleAverage (fun z ↦ |poissonKernel 0 (z + c) ζ - poissonKernel 0 z ζ|) 0 r ≤
      2 * ‖c‖ / (R - r - ‖c‖) := by
  set d := R - r - ‖c‖
  have hd : 0 < d := by dsimp [d]; linarith
  have hR : 0 < R := by linarith [norm_nonneg c]
  have hζc_ge : R - ‖c‖ ≤ ‖ζ - c‖ := by linarith [norm_sub_norm_le ζ c]
  have hζc_gt : r < ‖ζ - c‖ := by linarith
  have hA_pos : 0 < (R - ‖c‖) ^ 2 - r ^ 2 := by nlinarith [norm_nonneg c]
  have hB_pos : 0 < R ^ 2 - r ^ 2 := by nlinarith [norm_nonneg c]
  have hζc_sq_le : (R - ‖c‖) ^ 2 - r ^ 2 ≤ ‖ζ - c‖ ^ 2 - r ^ 2 := by
    nlinarith [norm_nonneg (ζ - c)]
  have hprod_ge : (R * d) ^ 2 ≤ (R ^ 2 - r ^ 2) * ((R - ‖c‖) ^ 2 - r ^ 2) := by
    have h1 : R ^ 2 - r ^ 2 = (R + r) * (d + ‖c‖) := by dsimp [d]; ring
    have h2 : (R - ‖c‖) ^ 2 - r ^ 2 = (d + 2 * r) * d := by dsimp [d]; ring
    have h3 : R * d ≤ (d + ‖c‖) * (d + 2 * r) := by
      have hid : (d + ‖c‖) * (d + 2 * r) - R * d = r * (d + 2 * ‖c‖) := by dsimp [d]; ring
      nlinarith [norm_nonneg c]
    rw [h1, h2]
    calc (R * d) ^ 2 = R * (R * d) * d := by ring
      _ ≤ (R + r) * ((d + ‖c‖) * (d + 2 * r)) * d := by gcongr; linarith
      _ = (R + r) * (d + ‖c‖) * ((d + 2 * r) * d) := by ring
  set t := ((R - ‖c‖) ^ 2 - r ^ 2) / (R * d)
  have ht_pos : 0 < t := div_pos hA_pos (mul_pos hR hd)
  have hpoint : ∀ z ∈ sphere (0 : ℂ) |r|,
      |poissonKernel 0 (z + c) ζ - poissonKernel 0 z ζ| ≤
        R * ‖c‖ * (t * ‖(ζ - c) - z‖⁻¹ ^ 2 + t⁻¹ * ‖ζ - z‖⁻¹ ^ 2) := by
    intro z hz
    have hz_norm : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using hz
    have hzc_ne : ζ ≠ z + c := fun h ↦ by
      have : ‖ζ‖ ≤ ‖z‖ + ‖c‖ := by rw [h]; exact norm_add_le z c
      linarith
    have hz_ne : ζ ≠ z := fun h ↦ by rw [h, hz_norm] at hζ; linarith [norm_nonneg c]
    have h1 := abs_poissonKernel_sub_le hzc_ne hz_ne
    rw [hζ, add_sub_cancel_left, show ζ - (z + c) = (ζ - c) - z by ring] at h1
    set a := ‖(ζ - c) - z‖⁻¹
    set b := ‖ζ - z‖⁻¹
    have hamgm : 2 * (a * b) ≤ t * a ^ 2 + t⁻¹ * b ^ 2 := by
      have hdiv : 0 ≤ (t * a - b) ^ 2 / t := div_nonneg (sq_nonneg _) ht_pos.le
      have hid : (t * a - b) ^ 2 / t = t * a ^ 2 + t⁻¹ * b ^ 2 - 2 * (a * b) := by
        field_simp [ht_pos.ne']; ring
      linarith
    have h1' : |poissonKernel 0 (z + c) ζ - poissonKernel 0 z ζ| ≤ R * ‖c‖ * (2 * (a * b)) := by
      refine h1.trans_eq ?_; dsimp [a, b]; rw [div_eq_mul_inv, mul_inv]; ring
    exact h1'.trans (mul_le_mul_of_nonneg_left hamgm (mul_nonneg hR.le (norm_nonneg c)))
  have hint_lhs : CircleIntegrable
      (fun z ↦ |poissonKernel 0 (z + c) ζ - poissonKernel 0 z ζ|) 0 r := by
    have hζ_eq : ζ = circleMap 0 R ζ.arg := by
      rw [circleMap, zero_add, ← hζ]; exact (Complex.norm_mul_exp_arg_mul_I ζ).symm
    have hc1 := (continuous_poissonKernel_circleMap hr hcR).comp
      (continuous_id.prodMk (continuous_const (y := ζ.arg)))
    have hc2 := (continuous_poissonKernel_circleMap (w₀ := 0) hr
      (by simpa using (by linarith [norm_nonneg c] : r < R))).comp
      (continuous_id.prodMk (continuous_const (y := ζ.arg)))
    have hcont : Continuous (fun θ : ℝ ↦
        |poissonKernel 0 (circleMap 0 r θ + c) ζ - poissonKernel 0 (circleMap 0 r θ) ζ|) := by
      rw [hζ_eq]; simpa using (hc1.sub hc2).abs
    exact hcont.intervalIntegrable 0 (2 * π)
  have hint_ta : CircleIntegrable (fun z ↦ t * ‖(ζ - c) - z‖⁻¹ ^ 2) 0 r :=
    (circleIntegrable_inv_norm_sub_sq hr hζc_gt).const_smul (a := t)
  have hint_tb : CircleIntegrable (fun z ↦ t⁻¹ * ‖ζ - z‖⁻¹ ^ 2) 0 r :=
    (circleIntegrable_inv_norm_sub_sq hr (by rw [hζ]; linarith [norm_nonneg c])).const_smul
      (a := t⁻¹)
  have hint_rhs : CircleIntegrable
      (fun z ↦ R * ‖c‖ * (t * ‖(ζ - c) - z‖⁻¹ ^ 2 + t⁻¹ * ‖ζ - z‖⁻¹ ^ 2)) 0 r :=
    (hint_ta.add hint_tb).const_smul (a := R * ‖c‖)
  calc circleAverage (fun z ↦ |poissonKernel 0 (z + c) ζ - poissonKernel 0 z ζ|) 0 r
      ≤ circleAverage (fun z ↦ R * ‖c‖ * (t * ‖(ζ - c) - z‖⁻¹ ^ 2 + t⁻¹ * ‖ζ - z‖⁻¹ ^ 2)) 0 r :=
        circleAverage_mono hint_lhs hint_rhs hpoint
    _ = R * ‖c‖ * (t * circleAverage (fun z ↦ ‖(ζ - c) - z‖⁻¹ ^ 2) 0 r +
          t⁻¹ * circleAverage (fun z ↦ ‖ζ - z‖⁻¹ ^ 2) 0 r) := by
        rw [show (fun z ↦ R * ‖c‖ * (t * ‖(ζ - c) - z‖⁻¹ ^ 2 + t⁻¹ * ‖ζ - z‖⁻¹ ^ 2)) =
            fun z ↦ (R * ‖c‖) • (t * ‖(ζ - c) - z‖⁻¹ ^ 2 + t⁻¹ * ‖ζ - z‖⁻¹ ^ 2) from rfl,
          circleAverage_fun_smul, smul_eq_mul, circleAverage_fun_add hint_ta hint_tb]
        congr 1; simp only [← smul_eq_mul, circleAverage_fun_smul]
    _ = R * ‖c‖ * (t * (‖ζ - c‖ ^ 2 - r ^ 2)⁻¹ + t⁻¹ * (R ^ 2 - r ^ 2)⁻¹) := by
        rw [circleAverage_inv_norm_sub_sq hr hζc_gt,
          circleAverage_inv_norm_sub_sq hr (by rw [hζ]; linarith [norm_nonneg c]), hζ]
    _ ≤ R * ‖c‖ * (t * ((R - ‖c‖) ^ 2 - r ^ 2)⁻¹ + t⁻¹ * (R ^ 2 - r ^ 2)⁻¹) := by gcongr
    _ = R * ‖c‖ * ((R * d)⁻¹ + (R * d) / ((R ^ 2 - r ^ 2) * ((R - ‖c‖) ^ 2 - r ^ 2))) := by
        congr 1; dsimp [t]; field_simp [hA_pos.ne', hB_pos.ne', hR.ne', hd.ne']
    _ ≤ R * ‖c‖ * ((R * d)⁻¹ + (R * d) / (R * d) ^ 2) := by gcongr
    _ = 2 * ‖c‖ / (R - r - ‖c‖) := by dsimp [d]; field_simp [hR.ne', hd.ne']; ring

private lemma continuous_abs_planarPoissonIntegral_sub_circleMap {g : ℂ → ℝ} {r R : ℝ} {c : ℂ}
    (hr : 0 < r) (hcR : r + ‖c‖ < R) (hg : CircleIntegrable g 0 R) :
    Continuous (fun θ : ℝ ↦ |TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ + c) -
      TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ)|) := by
  have hR : 0 < R := by linarith [norm_nonneg c]
  have hharm := TauCeti.harmonicOnNhd_planarPoissonIntegral hg
  have hcont_p : ContinuousOn (TauCeti.planarPoissonIntegral g 0 R) (ball (0 : ℂ) R) :=
    fun w hw ↦ (hharm w (by
      rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_of_pos hR]
      exact (mem_ball_zero_iff.mp hw).ne)).1.continuousAt.continuousWithinAt
  exact ((hcont_p.comp_continuous ((continuous_circleMap 0 r).add continuous_const) fun θ ↦ by
      rw [mem_ball_zero_iff]
      exact (norm_add_le _ _).trans_lt (by simpa [abs_of_pos hr] using hcR)).sub
    (hcont_p.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
      rw [mem_ball_zero_iff]; have : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr]
      linarith [norm_nonneg c])).abs

/-- Circle-average bound for the shift difference of a planar Poisson integral: for `0 < r`,
`r + ‖c‖ < R`, and circle-integrable boundary data `g : ℂ → ℝ` on `sphere 0 R`,
`circleAverage (fun z ↦ |planarPoissonIntegral g 0 R (z + c) - planarPoissonIntegral g 0 R z|) 0 r`
is bounded by `(2 * ‖c‖ / (R - r - ‖c‖)) * circleAverage (fun ζ ↦ |g ζ|) 0 R`. -/
theorem circleAverage_abs_planarPoissonIntegral_sub_le {g : ℂ → ℝ} {r R : ℝ} {c : ℂ}
    (hr : 0 < r) (hcR : r + ‖c‖ < R) (hg : CircleIntegrable g 0 R) :
    circleAverage (fun z ↦ |TauCeti.planarPoissonIntegral g 0 R (z + c) -
        TauCeti.planarPoissonIntegral g 0 R z|) 0 r ≤
      (2 * ‖c‖ / (R - r - ‖c‖)) * circleAverage (fun ζ ↦ |g ζ|) 0 R := by
  have hR : 0 < R := by linarith [norm_nonneg c]
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  let K : ℝ → ℝ → ℝ := fun θ φ ↦
    |poissonKernel 0 (circleMap 0 r θ + c) (circleMap 0 R φ) -
      poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ)|
  have hK_cont : Continuous (Function.uncurry K) :=
    ((continuous_poissonKernel_circleMap hr hcR).sub (by
      simpa using continuous_poissonKernel_circleMap (w₀ := 0) hr
        (by simpa using (by linarith [norm_nonneg c] : r < R)))).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (0 : ℝ) (2 * π)) hK_cont.continuousOn
  have hK_bd : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * π), ∀ φ ∈ Set.Ioc (0 : ℝ) (2 * π), K θ φ ≤ M := by
    intro θ hθ φ hφ
    have hbd := hM (θ, φ) ⟨⟨hθ.1.le, hθ.2⟩, ⟨hφ.1.le, hφ.2⟩⟩
    change ‖K θ φ‖ ≤ M at hbd
    rwa [Real.norm_of_nonneg (abs_nonneg _)] at hbd
  have hg_abs_int : Integrable (fun φ : ℝ ↦ |g (circleMap 0 R φ)|) μ := hg.abs.1
  let F : ℝ → ℝ → ℝ := fun θ φ ↦ K θ φ * |g (circleMap 0 R φ)|
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    hK_cont.aestronglyMeasurable.mul
      (hg_abs_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    have hslice : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * π), Integrable (F θ) μ := fun θ hθ ↦
      (hg_abs_int.const_mul M).mono'
        ((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          hg_abs_int.aestronglyMeasurable) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hK_bd θ hθ φ hφ) (abs_nonneg _))
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ; exact hslice θ hθ, ?_⟩
    refine (integrable_const (M * ∫ φ, |g (circleMap 0 R φ)| ∂μ)).mono'
      hF_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← integral_const_mul]
    refine integral_mono_ae (hslice θ hθ).norm (hg_abs_int.const_mul M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
    change ‖K θ φ * |g (circleMap 0 R φ)|‖ ≤ M * |g (circleMap 0 R φ)|
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hK_bd θ hθ φ hφ) (abs_nonneg _)
  have hpoint_theta : ∀ θ : ℝ,
      |TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ + c) -
        TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ)| ≤
        (2 * π)⁻¹ * ∫ φ, F θ φ ∂μ := by
    intro θ
    set z := circleMap 0 r θ
    have hz_norm : ‖z‖ = r := by simp [z, abs_of_pos hr]
    have hzc_not : z + c ∉ sphere (0 : ℂ) |R| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR]; intro h; linarith [norm_add_le z c]
    have hz_not : z ∉ sphere (0 : ℂ) |R| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR, hz_norm]; linarith [norm_nonneg c]
    have hi₁ := hg.continuousOn_smul (TauCeti.continuousOn_poissonKernel (c := 0) hzc_not)
    have hi₂ := hg.continuousOn_smul (TauCeti.continuousOn_poissonKernel (c := 0) hz_not)
    rw [TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def,
      ← circleAverage_sub hi₁ hi₂]
    calc |circleAverage (poissonKernel 0 (z + c) • g - poissonKernel 0 z • g) 0 R|
        ≤ circleAverage (fun ζ ↦ |(poissonKernel 0 (z + c) • g - poissonKernel 0 z • g) ζ|) 0 R :=
          abs_circleAverage_le_circleAverage_abs
      _ = (2 * π)⁻¹ * ∫ φ, F θ φ ∂μ := by
          rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2pi.le]
          congr 1; refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
          change |poissonKernel 0 (z + c) (circleMap 0 R φ) * g (circleMap 0 R φ) -
            poissonKernel 0 z (circleMap 0 R φ) * g (circleMap 0 R φ)| = F θ φ
          rw [← sub_mul, abs_mul]
  have hlhs_int : Integrable
      (fun θ : ℝ ↦ |TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ + c) -
        TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ)|) μ :=
    ((continuous_abs_planarPoissonIntegral_sub_circleMap hr hcR hg).continuousOn.integrableOn_Icc
      ).mono_set Set.Ioc_subset_Icc_self
  have hstep1 : ∫ θ, |TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ + c) -
      TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ)| ∂μ ≤
      (2 * π)⁻¹ * ∫ φ, (∫ θ, F θ φ ∂μ) ∂μ :=
    calc ∫ θ, |TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ + c) -
          TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ)| ∂μ
        ≤ ∫ θ, (2 * π)⁻¹ * ∫ φ, F θ φ ∂μ ∂μ :=
          integral_mono hlhs_int (hF_int.integral_prod_left.const_mul (2 * π)⁻¹) hpoint_theta
      _ = (2 * π)⁻¹ * ∫ θ, (∫ φ, F θ φ ∂μ) ∂μ := integral_const_mul _ _
      _ = (2 * π)⁻¹ * ∫ φ, (∫ θ, F θ φ ∂μ) ∂μ := by rw [integral_integral_swap hF_int]
  have hstep2 : ∫ φ, (∫ θ, F θ φ ∂μ) ∂μ ≤
      (2 * π) * (2 * ‖c‖ / (R - r - ‖c‖)) * ∫ φ, |g (circleMap 0 R φ)| ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hF_int.integral_prod_right (hg_abs_int.const_mul _) fun φ ↦ ?_
    rw [show ∫ θ, F θ φ ∂μ = (∫ θ, K θ φ ∂μ) * |g (circleMap 0 R φ)| from integral_mul_const _ _]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have havg := circleAverage_abs_poissonKernel_sub_le hr hcR
      (show ‖circleMap 0 R φ‖ = R by simp [abs_of_pos hR])
    rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2pi.le] at havg
    have hmul := mul_le_mul_of_nonneg_left havg h2pi.le
    rwa [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul] at hmul
  rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul,
    intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_of_le h2pi.le]
  calc (2 * π)⁻¹ * ∫ θ, |TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ + c) -
        TauCeti.planarPoissonIntegral g 0 R (circleMap 0 r θ)| ∂μ
      ≤ (2 * π)⁻¹ * ((2 * π)⁻¹ * ∫ φ, (∫ θ, F θ φ ∂μ) ∂μ) := by gcongr
    _ ≤ (2 * π)⁻¹ * ((2 * π)⁻¹ * ((2 * π) * (2 * ‖c‖ / (R - r - ‖c‖)) *
          ∫ φ, |g (circleMap 0 R φ)| ∂μ)) := by gcongr
    _ = (2 * ‖c‖ / (R - r - ‖c‖)) * ((2 * π)⁻¹ * ∫ φ, |g (circleMap 0 R φ)| ∂μ) := by
        field_simp [h2pi.ne']

/-- Specialization of `circleAverage_abs_planarPoissonIntegral_sub_le` to `ζ ↦ Real.log ‖f ζ‖`
for a meromorphic function `f : ℂ → ℂ`, expressing the boundary average in terms of
`proximity f ⊤ R + proximity f 0 R`. -/
theorem circleAverage_abs_planarPoissonIntegral_log_norm_sub_le {f : ℂ → ℂ} {r R : ℝ} {c : ℂ}
    (hf : Meromorphic f) (hr : 0 < r) (hcR : r + ‖c‖ < R) :
    circleAverage (fun z ↦ |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z|) 0 r ≤
      (2 * ‖c‖ / (R - r - ‖c‖)) * (proximity f ⊤ R + proximity f 0 R) := by
  rw [← circleAverage_abs_log_norm_eq hf]
  exact circleAverage_abs_planarPoissonIntegral_sub_le hr hcR
    hf.meromorphicOn.circleIntegrable_log_norm

end PoissonDifference

/-! ### Section 2: Quantitative Difference Proximity Bound -/

section QuantitativeDifference

private lemma circleAverage_mono_codiscreteWithin {f₁ f₂ : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf₁ : CircleIntegrable f₁ 0 r) (hf₂ : CircleIntegrable f₂ 0 r)
    (h : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), f₁ z ≤ f₂ z) :
    circleAverage f₁ 0 r ≤ circleAverage f₂ 0 r := by
  have hcongr : f₁ =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] fun z ↦ min (f₁ z) (f₂ z) :=
    h.mono fun _ hz ↦ (min_eq_left hz).symm
  have hmin_int : CircleIntegrable (fun z ↦ min (f₁ z) (f₂ z)) 0 r := by
    have hinf : (fun z ↦ min (f₁ z) (f₂ z)) =
        fun z ↦ (2 : ℝ)⁻¹ • (f₁ z + f₂ z - |f₁ z - f₂ z|) := by
      ext z; rw [smul_eq_mul]
      rcases le_total (f₁ z) (f₂ z) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    rw [hinf]
    exact ((hf₁.add hf₂).sub (hf₁.sub hf₂).abs).const_smul (a := (2 : ℝ)⁻¹)
  rw [circleAverage_congr_codiscreteWithin hcongr hr]
  exact circleAverage_mono hmin_int hf₂ fun _ _ ↦ min_le_right _ _

private lemma eventually_codiscrete_comp_add {P : ℂ → Prop} (c : ℂ)
    (h : ∀ᶠ w in codiscrete ℂ, P w) : ∀ᶠ z in codiscrete ℂ, P (z + c) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ w in 𝓝[≠] (z + c), P w := h (z + c)
  change ∀ᶠ w in 𝓝[≠] z, P (w + c)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  have hcont : ContinuousAt (fun w : ℂ ↦ w + c) z := continuousAt_id.add continuousAt_const
  filter_upwards [hcont.preimage_mem_nhds hmem] with w hw hne
  exact hw (by simpa using hne)

private lemma circleIntegrable_neg_log_norm_blaschkeFactor_shift {r R : ℝ} {c a : ℂ}
    (hr : 0 < r) (hcR : r + ‖c‖ < R) (ha : ‖a‖ < R) :
    CircleIntegrable (fun z ↦ -Real.log ‖blaschkeFactor R a (z + c)‖) 0 r := by
  have hR : 0 < R := by linarith [norm_nonneg c]
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ blaschkeFactor R a (z + c)) (sphere (0 : ℂ) |r|) := by
    intro z hz
    have hz_norm : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using hz
    have hzc : ‖z + c‖ ≤ R := (norm_add_le z c).trans (by linarith)
    exact AnalyticAt.fun_comp (analyticAt_blaschkeFactor hR ha hzc)
      (analyticAt_id.add analyticAt_const)
  exact han.meromorphicOn.circleIntegrable_log_norm.neg

private lemma pointwise_posLog_shift_div_le {f : ℂ → ℂ} {R : ℝ} {c z : ℂ}
    {S : Finset ℂ} (hR : 0 < R) (hf : Meromorphic f)
    (hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤)
    (hsph_cb : ∀ ζ ∈ sphere (0 : ℂ) R, MeromorphicOn.divisor f (closedBall (0 : ℂ) R) ζ = 0)
    (hS_iff : ∀ a, a ∈ S ↔ a ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) R)).support)
    (hS_ball : ∀ a ∈ S, ‖a‖ < R)
    (hz_ball : z ∈ ball (0 : ℂ) R) (hzc_ball : z + c ∈ ball (0 : ℂ) R)
    (hfz_an : AnalyticAt ℂ f z) (hfz0 : f z ≠ 0)
    (hfzc_an : AnalyticAt ℂ f (z + c)) (hfzc0 : f (z + c) ≠ 0) :
    log⁺ ‖f (z + c) / f z‖ ≤
      |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z| +
      ∑ a ∈ S, ((zeroMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a z‖) +
        (poleMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a (z + c)‖)) := by
  let D := MeromorphicOn.divisor f (closedBall (0 : ℂ) R)
  have hD_eq : ∀ u ∈ closedBall (0 : ℂ) R, D u = MeromorphicOn.divisor f Set.univ u := fun u hu ↦
    by rw [divisor_apply hf.meromorphicOn hu, divisor_apply hf.meromorphicOn (mem_univ u)]
  have hpj_z := poisson_jensen_formula hR hf.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
    hz_ball hfz_an hfz0
  have hpj_zc := poisson_jensen_formula hR hf.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
    hzc_ball hfzc_an hfzc0
  have hfinsum_eq : ∀ w : ℂ,
      (∑ᶠ a ∈ ball (0 : ℂ) R, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖) =
        ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖ := fun w ↦ by
    refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
      (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
    simp only [mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
    exact (hS_iff a).mpr ha.2.1
  rw [hfinsum_eq z] at hpj_z; rw [hfinsum_eq (z + c)] at hpj_zc
  have hlog_div : Real.log ‖f (z + c) / f z‖ = Real.log ‖f (z + c)‖ - Real.log ‖f z‖ := by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hfzc0) (norm_ne_zero_iff.mpr hfz0)]
  have hdiff : Real.log ‖f (z + c)‖ - Real.log ‖f z‖ =
      (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z) +
      ∑ a ∈ S, (D a : ℝ) *
        (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) := by
    have hsum : ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a (z + c)‖ -
        ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a z‖ =
        ∑ a ∈ S, (D a : ℝ) *
          (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  have hsum_le : ∑ a ∈ S, (D a : ℝ) *
        (Real.log ‖blaschkeFactor R a (z + c)‖ - Real.log ‖blaschkeFactor R a z‖) ≤
      ∑ a ∈ S, ((zeroMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a z‖) +
        (poleMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a (z + c)‖)) := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have haR := hS_ball a ha
    have hlog_z : Real.log ‖blaschkeFactor R a z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _)
      (norm_blaschkeFactor_le_one_of_mem_closedBall hR haR (mem_ball_zero_iff.mp hz_ball).le)
    have hlog_zc : Real.log ‖blaschkeFactor R a (z + c)‖ ≤ 0 := Real.log_nonpos (norm_nonneg _)
      (norm_blaschkeFactor_le_one_of_mem_closedBall hR haR (mem_ball_zero_iff.mp hzc_ball).le)
    rw [zeroMultiplicity_def, poleMultiplicity_def, ← hD_eq a (mem_closedBall_zero_iff.mpr haR.le)]
    rcases le_or_gt 0 (D a) with hnn | hneg
    · have hz_eq : ((D a).toNat : ℝ) = (D a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
      have hDa_nn : (0 : ℝ) ≤ (D a : ℝ) := Int.cast_nonneg hnn
      rw [hz_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) (-(D a)).toNat]
    · have hp_eq : ((-(D a)).toNat : ℝ) = -(D a : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -(D a))
      have hDa_neg : (0 : ℝ) ≤ -(D a : ℝ) := by exact_mod_cast (by omega : 0 ≤ -(D a))
      rw [hp_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) (D a).toNat]
  have hG_nn : 0 ≤ |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + c) -
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z| +
      ∑ a ∈ S, ((zeroMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a z‖) +
        (poleMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a (z + c)‖)) := by
    refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun a ha ↦ ?_)
    have haR := hS_ball a ha
    have h1 : 0 ≤ -Real.log ‖blaschkeFactor R a z‖ := neg_nonneg.mpr (Real.log_nonpos
      (norm_nonneg _) (norm_blaschkeFactor_le_one_of_mem_closedBall hR haR
        (mem_ball_zero_iff.mp hz_ball).le))
    have h2 : 0 ≤ -Real.log ‖blaschkeFactor R a (z + c)‖ := neg_nonneg.mpr (Real.log_nonpos
      (norm_nonneg _) (norm_blaschkeFactor_le_one_of_mem_closedBall hR haR
        (mem_ball_zero_iff.mp hzc_ball).le))
    positivity
  have hP_le := le_abs_self (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + c) -
    TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z)
  rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply, hlog_div, hdiff]
  exact sup_le hG_nn (by linarith)

/-- **Quantitative difference proximity bound**: for a meromorphic function `f : ℂ → ℂ`,
`0 < r`, `c : ℂ`, and `R > r + ‖c‖` whose circle `sphere 0 R` avoids the zeros and poles of `f`,
`proximity (fun z ↦ f (z + c) / f z) ⊤ r` is bounded explicitly by the shifted Poisson term plus
the Blaschke counting contribution `((R - r + ‖c‖) / r) * (n(R, f) + n(R, f⁻¹))`. -/
theorem proximity_shift_div_le {f : ℂ → ℂ} {r R : ℝ} {c : ℂ}
    (hf : Meromorphic f) (hr : 0 < r) (hcR : r + ‖c‖ < R)
    (hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, MeromorphicOn.divisor f Set.univ ζ = 0) :
    proximity (fun z ↦ f (z + c) / f z) ⊤ r ≤
      (2 * ‖c‖ / (R - r - ‖c‖)) * (proximity f ⊤ R + proximity f 0 R) +
        ((R - r + ‖c‖) / r) * (unintegratedCounting f R + unintegratedCounting f⁻¹ R) := by
  classical
  have hR : 0 < R := by linarith [norm_nonneg c]
  have hd : 0 < R - r - ‖c‖ := by linarith
  by_cases hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤
  · let D := MeromorphicOn.divisor f (closedBall (0 : ℂ) R)
    have hD_eq : ∀ u ∈ closedBall (0 : ℂ) R, D u = MeromorphicOn.divisor f Set.univ u := fun u hu ↦
      by rw [divisor_apply hf.meromorphicOn hu, divisor_apply hf.meromorphicOn (mem_univ u)]
    have hsph_cb : ∀ ζ ∈ sphere (0 : ℂ) R, D ζ = 0 := fun ζ hζ ↦ by
      rw [hD_eq ζ (sphere_subset_closedBall hζ), hsph ζ hζ]
    have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 R)
    set S : Finset ℂ := hD_fin.toFinset
    have hS_iff : ∀ a, a ∈ S ↔ a ∈ D.support := fun a ↦ hD_fin.mem_toFinset
    have hS_ball : ∀ a ∈ S, ‖a‖ < R := by
      intro a ha
      have ha_supp : a ∈ D.support := (hS_iff a).mp ha
      have ha_le : ‖a‖ ≤ R := by
        simpa [mem_closedBall, dist_zero_right] using D.supportWithinDomain ha_supp
      refine lt_of_le_of_ne ha_le fun heq ↦ ha_supp (hsph_cb a ?_)
      simpa [mem_sphere, dist_zero_right] using heq
    have hcod_an : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w :=
      hf.meromorphicOn.analyticAt_mem_codiscreteWithin
    have hcod_f : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w ∧ f w ≠ 0 :=
      hcod_an.and (hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u)
    have hcod_sph : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|),
        z ∈ sphere (0 : ℂ) |r| ∧ (AnalyticAt ℂ f z ∧ f z ≠ 0) ∧
          (AnalyticAt ℂ f (z + c) ∧ f (z + c) ≠ 0) :=
      Filter.Eventually.and (self_mem_codiscreteWithin _)
        ((hcod_f.and (eventually_codiscrete_comp_add c hcod_f)).filter_mono
          (codiscreteWithin_mono (subset_univ _)))
    let P : ℂ → ℝ := TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R
    let B : ℂ → ℂ → ℝ := fun a z ↦
      (zeroMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a z‖) +
        (poleMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a (z + c)‖)
    have hpoint : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|),
        log⁺ ‖f (z + c) / f z‖ ≤ |P (z + c) - P z| + ∑ a ∈ S, B a z := by
      filter_upwards [hcod_sph] with z ⟨hz_sph, ⟨hfz_an, hfz0⟩, ⟨hfzc_an, hfzc0⟩⟩
      have hz_norm : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using hz_sph
      exact pointwise_posLog_shift_div_le hR hf hntop hsph_cb hS_iff hS_ball
        (by rw [mem_ball_zero_iff, hz_norm]; linarith [norm_nonneg c])
        (by rw [mem_ball_zero_iff]; exact (norm_add_le z c).trans_lt (by linarith))
        hfz_an hfz0 hfzc_an hfzc0
    have hint_lhs : CircleIntegrable (fun z ↦ log⁺ ‖f (z + c) / f z‖) 0 r :=
      ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf).div
        hf).meromorphicOn.circleIntegrable_posLog_norm
    have hint_P : CircleIntegrable (fun z ↦ |P (z + c) - P z|) 0 r :=
      (continuous_abs_planarPoissonIntegral_sub_circleMap hr hcR
        hf.meromorphicOn.circleIntegrable_log_norm).intervalIntegrable 0 (2 * π)
    have hbf_int0 : ∀ a ∈ S, CircleIntegrable (fun z ↦ -Real.log ‖blaschkeFactor R a z‖) 0 r :=
      fun a ha ↦ by
        simpa using circleIntegrable_neg_log_norm_blaschkeFactor_shift (c := 0) hr
          (by simpa using (by linarith [norm_nonneg c] : r < R)) (hS_ball a ha)
    have hbf_intc : ∀ a ∈ S,
        CircleIntegrable (fun z ↦ -Real.log ‖blaschkeFactor R a (z + c)‖) 0 r :=
      fun a ha ↦ circleIntegrable_neg_log_norm_blaschkeFactor_shift hr hcR (hS_ball a ha)
    have hint_B : ∀ a ∈ S, CircleIntegrable (B a) 0 r := fun a ha ↦
      ((hbf_int0 a ha).const_smul (a := (zeroMultiplicity f a : ℝ))).add
        ((hbf_intc a ha).const_smul (a := (poleMultiplicity f a : ℝ)))
    have hint_sum : CircleIntegrable (fun z ↦ ∑ a ∈ S, B a z) 0 r := by
      have heq : (fun z ↦ ∑ a ∈ S, B a z) = ∑ a ∈ S, B a := by ext z; simp [Finset.sum_apply]
      rw [heq]; exact CircleIntegrable.sum S hint_B
    have havg_B : ∀ a ∈ S, circleAverage (B a) 0 r ≤
        ((R - r + ‖c‖) / r) * ((poleMultiplicity f a : ℝ) + (zeroMultiplicity f a : ℝ)) := by
      intro a ha
      have heqB : circleAverage (B a) 0 r =
          (zeroMultiplicity f a : ℝ) *
            circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a z‖) 0 r +
          (poleMultiplicity f a : ℝ) *
            circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a (z + c)‖) 0 r := by
        have h1' : CircleIntegrable
            ((zeroMultiplicity f a : ℝ) • fun z ↦ -Real.log ‖blaschkeFactor R a z‖) 0 r :=
          (hbf_int0 a ha).const_smul
        have h2' : CircleIntegrable
            ((poleMultiplicity f a : ℝ) • fun z ↦ -Real.log ‖blaschkeFactor R a (z + c)‖) 0 r :=
          (hbf_intc a ha).const_smul
        rw [show B a = ((zeroMultiplicity f a : ℝ) • fun z ↦ -Real.log ‖blaschkeFactor R a z‖) +
            ((poleMultiplicity f a : ℝ) • fun z ↦ -Real.log ‖blaschkeFactor R a (z + c)‖) by
              ext z; simp [B],
          circleAverage_add h1' h2', circleAverage_smul, circleAverage_smul,
          smul_eq_mul, smul_eq_mul]
      rw [heqB]
      have hb1 : circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a z‖) 0 r ≤
          (R - r + ‖c‖) / r := by
        have h0 := circleAverage_neg_log_norm_blaschkeFactor_shift_le (c := 0) hr
          (by simpa using (by linarith [norm_nonneg c] : r < R)) (hS_ball a ha)
        simp only [add_zero, norm_zero] at h0
        exact h0.trans (div_le_div_of_nonneg_right (by linarith [norm_nonneg c]) hr.le)
      have hb2 := circleAverage_neg_log_norm_blaschkeFactor_shift_le hr hcR (hS_ball a ha)
      nlinarith [Nat.cast_nonneg (α := ℝ) (zeroMultiplicity f a),
        Nat.cast_nonneg (α := ℝ) (poleMultiplicity f a)]
    have hsum_poles : ∑ a ∈ S, (poleMultiplicity f a : ℝ) = unintegratedCounting f R := by
      rw [unintegratedCounting_def]; symm
      refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
        (fun a ha ↦ mem_closedBall_zero_iff.mpr (hS_ball a ha).le)
      simp only [mem_inter_iff, Function.mem_support, Nat.cast_ne_zero] at ha
      rw [Finset.mem_coe, hS_iff, Function.mem_support, hD_eq a ha.1]
      exact fun h0 ↦ ha.2 (by simp [poleMultiplicity_def, h0])
    have hsum_zeros : ∑ a ∈ S, (zeroMultiplicity f a : ℝ) = unintegratedCounting f⁻¹ R := by
      rw [unintegratedCounting_def]; simp_rw [poleMultiplicity_inv_eq_zeroMultiplicity]; symm
      refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
        (fun a ha ↦ mem_closedBall_zero_iff.mpr (hS_ball a ha).le)
      simp only [mem_inter_iff, Function.mem_support, Nat.cast_ne_zero] at ha
      rw [Finset.mem_coe, hS_iff, Function.mem_support, hD_eq a ha.1]
      exact fun h0 ↦ ha.2 (by simp [zeroMultiplicity_def, h0])
    rw [proximity_top]
    calc circleAverage (fun z ↦ log⁺ ‖f (z + c) / f z‖) 0 r
        ≤ circleAverage (fun z ↦ |P (z + c) - P z| + ∑ a ∈ S, B a z) 0 r :=
          circleAverage_mono_codiscreteWithin hr.ne' hint_lhs (hint_P.add hint_sum) hpoint
      _ = circleAverage (fun z ↦ |P (z + c) - P z|) 0 r +
            ∑ a ∈ S, circleAverage (B a) 0 r := by
          rw [circleAverage_fun_add hint_P hint_sum, circleAverage_fun_sum hint_B]
      _ ≤ (2 * ‖c‖ / (R - r - ‖c‖)) * (proximity f ⊤ R + proximity f 0 R) +
            ∑ a ∈ S, ((R - r + ‖c‖) / r) *
              ((poleMultiplicity f a : ℝ) + (zeroMultiplicity f a : ℝ)) :=
          add_le_add (circleAverage_abs_planarPoissonIntegral_log_norm_sub_le hf hr hcR)
            (Finset.sum_le_sum havg_B)
      _ = (2 * ‖c‖ / (R - r - ‖c‖)) * (proximity f ⊤ R + proximity f 0 R) +
            ((R - r + ‖c‖) / r) * (unintegratedCounting f R + unintegratedCounting f⁻¹ R) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_poles, hsum_zeros]
  · push Not at hntop
    have hzero := (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp hntop
    have hdiv_zero : (fun z ↦ f (z + c) / f z) =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hzero] with z hz; simp [hz]
    rw [proximity_congr_codiscrete hdiv_zero hr.ne', proximity_const, norm_zero, posLog_zero]
    have hp1 : 0 ≤ proximity f ⊤ R := proximity_nonneg (f := f) (a := ⊤) R
    have hp2 : 0 ≤ proximity f 0 R := proximity_nonneg (f := f) (a := 0) R
    have hn1 : 0 ≤ unintegratedCounting f R := unintegratedCounting_nonneg f R
    have hn2 : 0 ≤ unintegratedCounting f⁻¹ R := unintegratedCounting_nonneg f⁻¹ R
    have hnum : 0 ≤ R - r + ‖c‖ := by linarith [norm_nonneg c]
    positivity

end QuantitativeDifference

/-! ### Section 3: Zheng–Korhonen Difference Lemma for Subnormal Functions -/

section DifferenceLemma

private lemma isSmallError_of_forall_add {f : ℂ → ℂ} {h : ℝ → ℝ}
    (hT_nn : ∀ᶠ r : ℝ in atTop, 0 ≤ characteristic f ⊤ r)
    (hall : ∀ k : ℕ, ∃ S : ℝ → ℝ, IsSmallError f S ∧
      ∀ᶠ r : ℝ in atTop, |h r| ≤ (1 / (2 * ((k : ℝ) + 1))) * characteristic f ⊤ r + S r) :
    IsSmallError f h := by
  choose S hS hle using hall
  choose E hE_dens hE_bd using hS
  obtain ⟨E', hE'_dens, hE'_diag⟩ := exists_hasZeroUpperDensity_diagonal E hE_dens
  refine ⟨E', hE'_dens, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hinv_le : 1 / ((k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ hk_pos]; nlinarith [(div_lt_iff₀ hε).mp hk]
  obtain ⟨R₀, hR₀⟩ := hE'_diag k
  filter_upwards [hT_nn, hle k, hE_bd k (1 / (2 * ((k : ℝ) + 1))) (by positivity),
    eventually_ge_atTop R₀] with r hT hr_le hr_S hr_R₀ hrE'
  have hSk := hr_S fun hmem ↦ hrE' (hR₀ r hr_R₀ hmem)
  have hhalf : (1 / (2 * ((k : ℝ) + 1))) * characteristic f ⊤ r +
      (1 / (2 * ((k : ℝ) + 1))) * characteristic f ⊤ r =
      (1 / ((k : ℝ) + 1)) * characteristic f ⊤ r := by field_simp [hk_pos.ne']; ring
  have h1 : |h r| ≤ (1 / ((k : ℝ) + 1)) * characteristic f ⊤ r := by
    linarith [le_abs_self (S k r)]
  exact h1.trans (mul_le_mul_of_nonneg_right hinv_le hT)

private lemma proximity_shift_div_le_of_step {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ)
    {L r : ℝ} (hL : ‖c‖ < L) (hr : max 1 (2 * L + 1) ≤ r) :
    proximity (fun z ↦ f (z + c) / f z) ⊤ r ≤
      (2 * ‖c‖ / (L - ‖c‖)) *
        (2 * characteristic f ⊤ r +
          2 * (characteristic f ⊤ (r + L + 1) - characteristic f ⊤ r) +
          max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) +
      (2 * (L + 1 + ‖c‖) / L) *
        ((logCounting f ⊤ (r + 2 * L + 1) - logCounting f ⊤ (r + L)) +
          (logCounting f 0 (r + 2 * L + 1) - logCounting f 0 (r + L))) := by
  have hL_pos : 0 < L := (norm_nonneg c).trans_lt hL
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_2L : 2 * L + 1 ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨R, hR_Ioo, hR_sph⟩ := exists_radius_no_divisor_on_sphere hf
    (by linarith : 0 < r + L) (by linarith : r + L < r + L + 1)
  have hR_gt : r + L < R := hR_Ioo.1
  have hR_lt : R < r + L + 1 := hR_Ioo.2
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hbase := proximity_shift_div_le hf hr_pos (by linarith) hR_sph
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hprox_top : proximity f ⊤ R ≤ characteristic f ⊤ R := by
    have hN : 0 ≤ logCounting f ⊤ R := logCounting_nonneg hR1
    change proximity f ⊤ R ≤ proximity f ⊤ R + logCounting f ⊤ R; linarith
  have hprox_zero : proximity f 0 R ≤ characteristic f ⊤ R + K := by
    have hN : 0 ≤ logCounting f⁻¹ ⊤ R := logCounting_nonneg hR1
    have hinv : characteristic f⁻¹ ⊤ R ≤ characteristic f ⊤ R + K := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := R))).1]
    rw [← proximity_inv]
    have : proximity f⁻¹ ⊤ R ≤ proximity f⁻¹ ⊤ R + logCounting f⁻¹ ⊤ R := by linarith
    exact this.trans hinv
  have hT_mono : characteristic f ⊤ R ≤ characteristic f ⊤ (r + L + 1) :=
    characteristic_monotoneOn hf (mem_Ioi.mpr hR_pos) (mem_Ioi.mpr (by linarith)) hR_lt.le
  have hterm1 : (2 * ‖c‖ / (R - r - ‖c‖)) * (proximity f ⊤ R + proximity f 0 R) ≤
      (2 * ‖c‖ / (L - ‖c‖)) *
        (2 * characteristic f ⊤ r +
          2 * (characteristic f ⊤ (r + L + 1) - characteristic f ⊤ r) + K) :=
    mul_le_mul
      (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)) (by linarith)
      (add_nonneg (proximity_nonneg (f := f) (a := ⊤) R) (proximity_nonneg (f := f) (a := 0) R))
      (div_nonneg (by positivity) (by linarith))
  have hn_top : unintegratedCounting f R ≤
      ((R + L) / L) * (logCounting f ⊤ (r + 2 * L + 1) - logCounting f ⊤ (r + L)) := by
    have h1 := unintegratedCounting_le_mul_logCounting_sub f hR_pos (by linarith : R < R + L)
    rw [add_sub_cancel_left] at h1
    have hmono1 : logCounting f ⊤ (R + L) ≤ logCounting f ⊤ (r + 2 * L + 1) :=
      logCounting_monotoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith)
    have hmono2 : logCounting f ⊤ (r + L) ≤ logCounting f ⊤ R :=
      logCounting_monotoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hR_pos) hR_gt.le
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hn_zero : unintegratedCounting f⁻¹ R ≤
      ((R + L) / L) * (logCounting f 0 (r + 2 * L + 1) - logCounting f 0 (r + L)) := by
    have h1 := unintegratedCounting_le_mul_logCounting_sub f⁻¹ hR_pos (by linarith : R < R + L)
    rw [add_sub_cancel_left, logCounting_inv] at h1
    have hmono1 : logCounting f 0 (R + L) ≤ logCounting f 0 (r + 2 * L + 1) :=
      logCounting_monotoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith)
    have hmono2 : logCounting f 0 (r + L) ≤ logCounting f 0 R :=
      logCounting_monotoneOn (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr hR_pos) hR_gt.le
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hcoeff2 : ((R - r + ‖c‖) / r) * ((R + L) / L) ≤ 2 * (L + 1 + ‖c‖) / L := by
    have hfrac1 : (R + L) / r ≤ 2 := by rw [div_le_iff₀ hr_pos]; linarith
    have heq : ((R - r + ‖c‖) / r) * ((R + L) / L) =
        ((R + L) / r) * ((R - r + ‖c‖) / L) := by field_simp [hr_pos.ne', hL_pos.ne']
    rw [heq]
    calc ((R + L) / r) * ((R - r + ‖c‖) / L)
        ≤ 2 * ((L + 1 + ‖c‖) / L) :=
          mul_le_mul hfrac1 (div_le_div_of_nonneg_right (by linarith) hL_pos.le)
            (div_nonneg (by linarith [norm_nonneg c]) hL_pos.le) zero_le_two
      _ = 2 * (L + 1 + ‖c‖) / L := by ring
  have hdiff_nn : 0 ≤ (logCounting f ⊤ (r + 2 * L + 1) - logCounting f ⊤ (r + L)) +
      (logCounting f 0 (r + 2 * L + 1) - logCounting f 0 (r + L)) :=
    add_nonneg
      (sub_nonneg.mpr (logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
        (mem_Ioi.mpr (by linarith)) (by linarith)))
      (sub_nonneg.mpr (logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
        (mem_Ioi.mpr (by linarith)) (by linarith)))
  have hterm2 : ((R - r + ‖c‖) / r) * (unintegratedCounting f R + unintegratedCounting f⁻¹ R) ≤
      (2 * (L + 1 + ‖c‖) / L) *
        ((logCounting f ⊤ (r + 2 * L + 1) - logCounting f ⊤ (r + L)) +
          (logCounting f 0 (r + 2 * L + 1) - logCounting f 0 (r + L))) := by
    calc ((R - r + ‖c‖) / r) * (unintegratedCounting f R + unintegratedCounting f⁻¹ R)
        ≤ ((R - r + ‖c‖) / r) * (((R + L) / L) *
            ((logCounting f ⊤ (r + 2 * L + 1) - logCounting f ⊤ (r + L)) +
              (logCounting f 0 (r + 2 * L + 1) - logCounting f 0 (r + L)))) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (by linarith [norm_nonneg c]) hr_pos.le)
      _ = (((R - r + ‖c‖) / r) * ((R + L) / L)) *
            ((logCounting f ⊤ (r + 2 * L + 1) - logCounting f ⊤ (r + L)) +
              (logCounting f 0 (r + 2 * L + 1) - logCounting f 0 (r + L))) := by ring
      _ ≤ (2 * (L + 1 + ‖c‖) / L) *
            ((logCounting f ⊤ (r + 2 * L + 1) - logCounting f ⊤ (r + L)) +
              (logCounting f 0 (r + 2 * L + 1) - logCounting f 0 (r + L))) :=
          mul_le_mul_of_nonneg_right hcoeff2 hdiff_nn
  linarith

/-- **Zheng–Korhonen Difference Lemma for Subnormal Meromorphic Functions**: for every
transcendental subnormal meromorphic function `f : ℂ → ℂ` and every shift `c : ℂ`,
`proximity (fun z ↦ f (z + c) / f z) ⊤` is a small error term `IsSmallError f`. -/
theorem proximity_shift_div_isSmallError {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_sub : IsSubnormal f) (c : ℂ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ f (z + c) / f z) ⊤ r) := by
  refine isSmallError_of_forall_add
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ characteristic_nonneg hr) fun k ↦ ?_
  set L : ℝ := ‖c‖ + 8 * ((k : ℝ) + 1) * (‖c‖ + 1)
  have hL_gt : ‖c‖ < L := by
    have hpos : (0 : ℝ) < 8 * ((k : ℝ) + 1) * (‖c‖ + 1) := by positivity
    dsimp [L]; linarith
  have hL_pos : 0 < L := (norm_nonneg c).trans_lt hL_gt
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  let S : ℝ → ℝ := fun r ↦
    (2 * ‖c‖ / (L - ‖c‖)) *
      (2 * (characteristic f ⊤ (r + (L + 1)) - characteristic f ⊤ r) + K) +
    (2 * (L + 1 + ‖c‖) / L) *
      ((logCounting f ⊤ (r + (2 * L + 1)) - logCounting f ⊤ (r + L)) +
        (logCounting f 0 (r + (2 * L + 1)) - logCounting f 0 (r + L)))
  refine ⟨S, ?_, ?_⟩
  · have h1 := (characteristic_shift_sub_isSmallError hf_tr hf_sub (s := L + 1)
      (by linarith)).const_mul 2
    have h2 := IsSmallError.of_const hf_tr K
    have h3 := logCounting_top_shift_sub_isSmallError hf_tr hf_sub (s₁ := L) (s₂ := 2 * L + 1)
      hL_pos.le (by linarith)
    have h4 := logCounting_zero_shift_sub_isSmallError hf_tr hf_sub (s₁ := L) (s₂ := 2 * L + 1)
      hL_pos.le (by linarith)
    exact ((h1.add h2).const_mul _).add ((h3.add h4).const_mul _)
  · filter_upwards [eventually_ge_atTop (max 1 (2 * L + 1))] with r hr
    have hT_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg ((le_max_left _ _).trans hr)
    rw [abs_of_nonneg (proximity_nonneg (f := fun z ↦ f (z + c) / f z) (a := ⊤) r)]
    have hstep := proximity_shift_div_le_of_step hf_tr.meromorphic c hL_gt hr
    have hcoeff_le : (2 * ‖c‖ / (L - ‖c‖)) * 2 ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      rw [show L - ‖c‖ = 8 * ((k : ℝ) + 1) * (‖c‖ + 1) by dsimp [L]; ring,
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg c]
    rw [show r + L + 1 = r + (L + 1) by ring, show r + 2 * L + 1 = r + (2 * L + 1) by ring] at hstep
    have hmul := mul_le_mul_of_nonneg_right hcoeff_le hT_nn
    dsimp [S]; linarith

end DifferenceLemma

/-! ### Section 4: Corollaries for Shifted Proximity, Counting, and Characteristic Functions -/

section ShiftCorollaries

private lemma isTranscendental_inv {f : ℂ → ℂ} (hf_tr : IsTranscendental f) :
    IsTranscendental f⁻¹ := by
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hfmt : ∀ r : ℝ, characteristic f ⊤ r - K ≤ characteristic f⁻¹ ⊤ r := fun r ↦ by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf_tr.meromorphic (R := r))).2]
  have hhalf : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r / 2 ≤ characteristic f⁻¹ ⊤ r := by
    filter_upwards [hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * K + 2)] with
      r hr
    linarith [hfmt r]
  refine ⟨hf_tr.meromorphic.inv, by filter_upwards [hf_tr.2.1, hhalf] with r hT hle; linarith, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hf_tr.2.2.const_mul 2)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ), hf_tr.2.1, hhalf] with r hr1 hT hle
        exact div_nonneg (Real.log_nonneg hr1) (by linarith)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hf_tr.2.1, hhalf] with r hr1 hT hle
  calc Real.log r / characteristic f⁻¹ ⊤ r
      ≤ Real.log r / (characteristic f ⊤ r / 2) :=
        div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hle
    _ = 2 * (Real.log r / characteristic f ⊤ r) := by field_simp [hT.ne']

private lemma isSubnormal_inv {f : ℂ → ℂ} (hf_tr : IsTranscendental f) (hf_sub : IsSubnormal f) :
    IsSubnormal f⁻¹ := by
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have htop : Tendsto (fun r : ℝ ↦
      posLog (characteristic f ⊤ r) / r + (posLog K + Real.log 2) / r) atTop (𝓝 0) := by
    simpa using hf_sub.add (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦ div_nonneg posLog_nonneg hr.le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hfmt : characteristic f⁻¹ ⊤ r ≤ characteristic f ⊤ r + K := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf_tr.meromorphic (R := r))).1]
  have hpl : posLog (characteristic f⁻¹ ⊤ r) ≤
      posLog (characteristic f ⊤ r) + posLog K + Real.log 2 := by
    calc posLog (characteristic f⁻¹ ⊤ r)
        ≤ posLog (characteristic f ⊤ r + K) :=
          posLog_le_posLog (by linarith [characteristic_nonneg (f := f⁻¹) (a := ⊤) hr1]) hfmt
      _ ≤ posLog (characteristic f ⊤ r) + posLog K + Real.log 2 := by
          linarith [posLog_add (x := characteristic f ⊤ r) (y := K)]
  rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hr.le

private lemma isSmallError_of_inv {f : ℂ → ℂ} {S : ℝ → ℝ}
    (hf_tr : IsTranscendental f) (hS : IsSmallError f⁻¹ S) : IsSmallError f S := by
  set K := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  obtain ⟨E, hE, hbd⟩ := hS
  refine ⟨E, hE, fun ε hε ↦ ?_⟩
  filter_upwards [hbd (ε / 2) (half_pos hε),
    hf_tr.tendsto_characteristic_top_atTop.eventually_ge_atTop (max K 1)] with r hr hT hrE
  have hfmt : characteristic f⁻¹ ⊤ r ≤ characteristic f ⊤ r + K := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf_tr.meromorphic (R := r))).1]
  have h2 : characteristic f⁻¹ ⊤ r ≤ 2 * characteristic f ⊤ r := by linarith [le_max_left K 1]
  have := hr hrE; nlinarith

/-- For every transcendental subnormal meromorphic function `f : ℂ → ℂ` and shift `c : ℂ`,
`proximity (fun z ↦ f z / f (z + c)) ⊤` is a small error term `IsSmallError f`. -/
theorem proximity_div_shift_isSmallError {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_sub : IsSubnormal f) (c : ℂ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ f z / f (z + c)) ⊤ r) := by
  have heq : (fun z ↦ f⁻¹ (z + c) / f⁻¹ z) = fun z ↦ f z / f (z + c) := by
    ext z; simp [div_eq_mul_inv, mul_comm]
  have h := proximity_shift_div_isSmallError (isTranscendental_inv hf_tr)
    (isSubnormal_inv hf_tr hf_sub) c
  rw [heq] at h
  exact isSmallError_of_inv hf_tr h

/-- For every transcendental subnormal meromorphic function `f : ℂ → ℂ` and shift `c : ℂ`,
`proximity (fun z ↦ f (z + c)) ⊤ r - proximity f ⊤ r` is a small error term `IsSmallError f`. -/
theorem proximity_shift_sub_isSmallError_complex {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_sub : IsSubnormal f) (c : ℂ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ f (z + c)) ⊤ r - proximity f ⊤ r) := by
  have hf := hf_tr.meromorphic
  have hfc : Meromorphic (fun z ↦ f (z + c)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u hu ↦
    hf_tr.not_eventuallyEq_codiscrete_const
      ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨u, hu⟩⟩
  have hf_ne : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u
  have hfc_ne : ∀ᶠ z in codiscrete ℂ, f (z + c) ≠ 0 := eventually_codiscrete_comp_add c hf_ne
  refine IsSmallError.of_abs_le ?_ ((proximity_shift_div_isSmallError hf_tr hf_sub c).add
    (proximity_div_shift_isSmallError hf_tr hf_sub c))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hup : proximity (fun z ↦ f (z + c)) ⊤ r ≤
      proximity (fun z ↦ f (z + c) / f z) ⊤ r + proximity f ⊤ r := by
    have hcod : (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] (fun z ↦ f (z + c) / f z) * f := by
      filter_upwards [hf_ne] with z hz; simp [div_mul_cancel₀ _ hz]
    rw [proximity_congr_codiscrete hcod hr.ne']
    exact proximity_mul_top_le (hfc.div hf) hf r
  have hlo : proximity f ⊤ r ≤
      proximity (fun z ↦ f z / f (z + c)) ⊤ r + proximity (fun z ↦ f (z + c)) ⊤ r := by
    have hcod : f =ᶠ[codiscrete ℂ] (fun z ↦ f z / f (z + c)) * (fun z ↦ f (z + c)) := by
      filter_upwards [hfc_ne] with z hz; simp [div_mul_cancel₀ _ hz]
    rw [proximity_congr_codiscrete hcod hr.ne']
    exact proximity_mul_top_le (hf.div hfc) hfc r
  have h1 : 0 ≤ proximity (fun z ↦ f (z + c) / f z) ⊤ r :=
    proximity_nonneg (f := fun z ↦ f (z + c) / f z) (a := ⊤) r
  have h2 : 0 ≤ proximity (fun z ↦ f z / f (z + c)) ⊤ r :=
    proximity_nonneg (f := fun z ↦ f z / f (z + c)) (a := ⊤) r
  rw [abs_of_nonneg (add_nonneg h1 h2), abs_le]
  constructor <;> linarith

private lemma logCounting_top_shift_le_of_eps (g : ℂ → ℂ) (c : ℂ) {ε r : ℝ}
    (hε : 0 < ε) (hr : max 1 (‖c‖ / ε) ≤ r) :
    logCounting (fun w ↦ g (w + c)) ⊤ r ≤
      (1 + ε) * logCounting g ⊤ (r + ‖c‖) +
        logCounting (fun w ↦ g (w + c)) ⊤ (max 1 (‖c‖ / ε)) := by
  set s := ‖c‖
  set R₀ := max 1 (s / ε)
  have hr' : R₀ ≤ r := hr
  have hR₀_one : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_one
  have hs_le : s / R₀ ≤ ε := by
    rw [div_le_iff₀ hR₀_pos]; linarith [(div_le_iff₀ hε).mp (le_max_right 1 (s / ε))]
  have h1 := integral_unintegratedCounting_div_eq_logCounting_sub (fun w ↦ g (w + c)) hR₀_pos hr'
  have h2 := integral_unintegratedCounting_div_eq_logCounting_sub g
    (by linarith [norm_nonneg c] : 0 < R₀ + s) (by linarith : R₀ + s ≤ r + s)
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting (fun w ↦ g (w + c)) t / t)
      volume R₀ r := by
    simpa [div_eq_mul_inv] using ((unintegratedCounting_mono _).monotoneOn
      (uIcc R₀ r)).intervalIntegrable.mul_continuousOn fun t ht ↦
        (continuousAt_inv₀ (by
          rw [uIcc_of_le hr'] at ht; exact (hR₀_pos.trans_le ht.1).ne')).continuousWithinAt
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting g (t + s) / (t + s))
      volume R₀ r := by
    have hcomp : IntervalIntegrable (fun u : ℝ ↦ unintegratedCounting g u / u)
        volume (R₀ + s) (r + s) := by
      simpa [div_eq_mul_inv] using ((unintegratedCounting_mono g).monotoneOn
        (uIcc (R₀ + s) (r + s))).intervalIntegrable.mul_continuousOn fun u hu ↦
          (continuousAt_inv₀ (by
            rw [uIcc_of_le (by linarith)] at hu
            exact (by linarith [norm_nonneg c, hu.1] : (0 : ℝ) < u).ne')).continuousWithinAt
    simpa [add_sub_cancel_right] using hcomp.comp_add_right s
  have hmono : ∫ t in R₀..r, unintegratedCounting (fun w ↦ g (w + c)) t / t ≤
      ∫ t in R₀..r, (1 + ε) * (unintegratedCounting g (t + s) / (t + s)) := by
    refine intervalIntegral.integral_mono_on hr' hint_g (hint_f.const_mul (1 + ε)) fun t ht ↦ ?_
    have ht_pos : 0 < t := hR₀_pos.trans_le ht.1
    have hts_pos : 0 < t + s := by linarith [norm_nonneg c]
    have hfrac : (t + s) / t ≤ 1 + ε := by
      rw [add_div, div_self ht_pos.ne']
      linarith [div_le_div_of_nonneg_left (norm_nonneg c) hR₀_pos ht.1]
    calc unintegratedCounting (fun w ↦ g (w + c)) t / t
        ≤ unintegratedCounting g (t + s) / t :=
          div_le_div_of_nonneg_right (unintegratedCounting_shift_le g c t) ht_pos.le
      _ = ((t + s) / t) * (unintegratedCounting g (t + s) / (t + s)) := by
          field_simp [ht_pos.ne', hts_pos.ne']
      _ ≤ (1 + ε) * (unintegratedCounting g (t + s) / (t + s)) :=
          mul_le_mul_of_nonneg_right hfrac
            (div_nonneg (unintegratedCounting_nonneg g (t + s)) hts_pos.le)
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ unintegratedCounting g u / u) s,
    h2] at hmono
  have hN_nn : 0 ≤ logCounting g ⊤ (R₀ + s) := logCounting_nonneg (by linarith [norm_nonneg c])
  nlinarith

/-- For every transcendental subnormal meromorphic function `f : ℂ → ℂ` and shift `c : ℂ`,
`logCounting (fun z ↦ f (z + c)) ⊤ r - logCounting f ⊤ r` is a small error term
`IsSmallError f`. -/
theorem logCounting_top_shift_sub_isSmallError_complex {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_sub : IsSubnormal f) (c : ℂ) :
    IsSmallError f (fun r ↦ logCounting (fun z ↦ f (z + c)) ⊤ r - logCounting f ⊤ r) := by
  set s := ‖c‖
  have hs : 0 ≤ s := norm_nonneg c
  refine isSmallError_of_forall_add
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ characteristic_nonneg hr) fun k ↦ ?_
  set ε : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  set R₀ := max 1 (s / ε)
  have hR₀_one : 1 ≤ R₀ := le_max_left _ _
  let g : ℂ → ℂ := fun z ↦ f (z + c)
  set C₁ := logCounting g ⊤ R₀
  set C₂ := logCounting f ⊤ R₀
  let S₁ : ℝ → ℝ := fun r ↦
    (1 + ε) * (logCounting f ⊤ (r + s) - logCounting f ⊤ r) + C₁
  let S₂ : ℝ → ℝ := fun r ↦
    C₂ + (2 * ((1 + ε) * s)) * (logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + (2 * s)))
  refine ⟨fun r ↦ |S₁ r| + |S₂ r|, ?_, ?_⟩
  · have hS₁ : IsSmallError f S₁ := by
      have ha := (logCounting_top_shift_sub_isSmallError hf_tr hf_sub (s₁ := 0) (s₂ := s)
        le_rfl hs).const_mul (1 + ε)
      have ha' : IsSmallError f fun r ↦
          (1 + ε) * (logCounting f ⊤ (r + s) - logCounting f ⊤ r) := by simpa using ha
      exact ha'.add (IsSmallError.of_const hf_tr C₁)
    have hS₂ : IsSmallError f S₂ :=
      (IsSmallError.of_const hf_tr C₂).add
        ((logCounting_top_shift_sub_isSmallError hf_tr hf_sub (s₁ := 2 * s) (s₂ := 2 * s + 1)
          (by linarith) (by linarith)).const_mul (2 * ((1 + ε) * s)))
    exact (IsSmallError.of_abs_le (Eventually.of_forall fun _ ↦ by rw [abs_abs]) hS₁).add
      (IsSmallError.of_abs_le (Eventually.of_forall fun _ ↦ by rw [abs_abs]) hS₂)
  · filter_upwards [eventually_ge_atTop (max R₀ (2 * s + 1))] with r hr
    have hr_R₀ : R₀ ≤ r := (le_max_left _ _).trans hr
    have hr_2s : 2 * s + 1 ≤ r := (le_max_right _ _).trans hr
    have hr1 : 1 ≤ r := hR₀_one.trans hr_R₀
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hN_le_T : logCounting f ⊤ r ≤ characteristic f ⊤ r := by
      have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
      change logCounting f ⊤ r ≤ proximity f ⊤ r + logCounting f ⊤ r; linarith
    have hN_nn : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr1
    have hup : logCounting g ⊤ r - logCounting f ⊤ r ≤ ε * characteristic f ⊤ r + S₁ r := by
      have hmain := logCounting_top_shift_le_of_eps f c hε hr_R₀
      dsimp [g, S₁, C₁] at hmain ⊢; nlinarith
    have hlo : logCounting f ⊤ r - logCounting g ⊤ r ≤ ε * characteristic f ⊤ r + S₂ r := by
      have hhr : max 1 (‖-c‖ / ε) ≤ r := by rwa [norm_neg]
      have hmain := logCounting_top_shift_le_of_eps g (-c) hε hhr
      have hg_back : (fun w ↦ g (w + -c)) = f := by ext w; simp [g]
      rw [hg_back, norm_neg] at hmain
      have hshift_n : unintegratedCounting g (r + s) ≤ unintegratedCounting f (r + 2 * s) := by
        simpa [g, s, show r + s + s = r + 2 * s by ring] using
          unintegratedCounting_shift_le f c (r + s)
      have hN_inc : logCounting g ⊤ (r + s) - logCounting g ⊤ r ≤
          (s / r) * unintegratedCounting f (r + 2 * s) := by
        have h1 := logCounting_sub_le_unintegratedCounting_mul_log_div g hr_pos
          (by linarith : r ≤ r + s)
        have hlog : Real.log ((r + s) / r) ≤ s / r :=
          (Real.log_le_sub_one_of_pos (div_pos (by linarith) hr_pos)).trans_eq
            (by field_simp [hr_pos.ne']; ring)
        calc logCounting g ⊤ (r + s) - logCounting g ⊤ r
            ≤ unintegratedCounting g (r + s) * Real.log ((r + s) / r) := h1
          _ ≤ unintegratedCounting f (r + 2 * s) * (s / r) :=
              mul_le_mul hshift_n hlog (Real.log_nonneg ((one_le_div hr_pos).mpr (by linarith)))
                (unintegratedCounting_nonneg f (r + 2 * s))
          _ = (s / r) * unintegratedCounting f (r + 2 * s) := mul_comm _ _
      have hn_bd : (s / r) * unintegratedCounting f (r + 2 * s) ≤
          (2 * s) * (logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + (2 * s))) := by
        have h1 := unintegratedCounting_le_mul_logCounting_sub f
          (by linarith : 0 < r + 2 * s) (by linarith : r + 2 * s < r + 2 * s + 1)
        rw [add_sub_cancel_left, div_one, show r + 2 * s + 1 = r + (2 * s + 1) by ring] at h1
        have hdiff_nn : 0 ≤ logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + (2 * s)) :=
          sub_nonneg.mpr (logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
            (mem_Ioi.mpr (by linarith)) (by linarith))
        have hfrac : (s / r) * (r + (2 * s + 1)) ≤ 2 * s := by
          have : (r + (2 * s + 1)) / r ≤ 2 := by rw [div_le_iff₀ hr_pos]; linarith
          calc (s / r) * (r + (2 * s + 1)) = s * ((r + (2 * s + 1)) / r) := by ring
            _ ≤ s * 2 := by gcongr
            _ = 2 * s := by ring
        calc (s / r) * unintegratedCounting f (r + 2 * s)
            ≤ (s / r) * ((r + (2 * s + 1)) *
                (logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + (2 * s)))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((s / r) * (r + (2 * s + 1))) *
                (logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + (2 * s))) := by ring
          _ ≤ (2 * s) * (logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + (2 * s))) :=
              mul_le_mul_of_nonneg_right hfrac hdiff_nn
      have hcomb : logCounting f ⊤ r ≤ (1 + ε) * logCounting g ⊤ r + S₂ r := by
        dsimp [S₂, C₂] at hmain ⊢; nlinarith
      have hS₂_nn : 0 ≤ S₂ r := by
        have h1 : 0 ≤ C₂ := logCounting_nonneg hR₀_one
        have h2 : 0 ≤ logCounting f ⊤ (r + (2 * s + 1)) - logCounting f ⊤ (r + (2 * s)) :=
          sub_nonneg.mpr (logCounting_monotoneOn (mem_Ioi.mpr (by linarith))
            (mem_Ioi.mpr (by linarith)) (by linarith))
        dsimp [S₂]; positivity
      have hstep : logCounting f ⊤ r - logCounting g ⊤ r ≤ ε * logCounting f ⊤ r + S₂ r := by
        rcases le_or_gt (logCounting f ⊤ r) (logCounting g ⊤ r) with hle | hgt <;> nlinarith
      nlinarith
    rw [abs_le]
    exact ⟨by linarith [le_abs_self (S₂ r), abs_nonneg (S₁ r)],
      by linarith [le_abs_self (S₁ r), abs_nonneg (S₂ r)]⟩

/-- For every transcendental subnormal meromorphic function `f : ℂ → ℂ` and shift `c : ℂ`,
`characteristic (fun z ↦ f (z + c)) ⊤ r - characteristic f ⊤ r` is a small error term
`IsSmallError f`. -/
theorem characteristic_shift_sub_isSmallError_complex {f : ℂ → ℂ}
    (hf_tr : IsTranscendental f) (hf_sub : IsSubnormal f) (c : ℂ) :
    IsSmallError f (fun r ↦ characteristic (fun z ↦ f (z + c)) ⊤ r - characteristic f ⊤ r) := by
  have heq : (fun r ↦ characteristic (fun z ↦ f (z + c)) ⊤ r - characteristic f ⊤ r) =
      fun r ↦ (proximity (fun z ↦ f (z + c)) ⊤ r - proximity f ⊤ r) +
        (logCounting (fun z ↦ f (z + c)) ⊤ r - logCounting f ⊤ r) := by
    ext r
    change (proximity (fun z ↦ f (z + c)) ⊤ r + logCounting (fun z ↦ f (z + c)) ⊤ r) -
      (proximity f ⊤ r + logCounting f ⊤ r) = _
    ring
  rw [heq]
  exact (proximity_shift_sub_isSmallError_complex hf_tr hf_sub c).add
    (logCounting_top_shift_sub_isSmallError_complex hf_tr hf_sub c)

end ShiftCorollaries

end ValueDistribution
