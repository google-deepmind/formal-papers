module

public import PaperLib.Analysis.Complex.ThreeCircles
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Disk Integral Means, Maximum Modulus, and Hardy Spaces on the Unit Disc

This module defines the circular $L^s$-integral means (`Complex.diskIntegralMeanPow`,
`Complex.diskIntegralMean`), the radial maximum modulus (`Complex.diskMaxModulus`), and the disc
Hardy functional and space $H^p(\mathbb{D})$ (`Complex.hardyNormPow`, `Complex.InHardySpace`,
$0 < p < \infty$) for arbitrary complex-valued functions on the open unit disc
`Metric.ball (0 : ℂ) 1`.

## Main declarations

* `Complex.diskIntegralMeanPow`, `Complex.diskIntegralMean`: circular $L^s$-integral means
  $M_s(r, f)^s$ and $M_s(r, f)$, with definitional, congruence, constant, Bochner-integral, and
  maximum-modulus comparison lemmas.
* `Complex.diskMaxModulus`: radial maximum modulus $M_\infty(r, f) = \sup_{|z| = r} |f(z)|$,
  bridging `Complex.circleMaxNorm` on concentric circles centered at `0`, with Koebe growth bound
  (`Complex.diskMaxModulus_le_of_isSchlicht`) and the radial-derivative arc-length bound
  (`Complex.diskMaxModulus_le_two_pi_mul_diskIntegralMean_deriv`).
* `Complex.hardyNormPow`, `Complex.InHardySpace`: the disc Hardy $H^p$ functional
  $\|f\|_{H^p}^p = \sup_{0 < r < 1} \int_0^{2\pi} |f(r e^{i\theta})|^p \, d\theta$ and membership
  predicate, with uniform-bound characterization (`Complex.inHardySpace_iff_exists_bound`),
  boundedness/domination/algebraic/power-scaling/monotonicity closure, positive and negative
  witnesses (`Complex.inHardySpace_id`, `Complex.exists_inHardySpace`,
  `Complex.exists_not_inHardySpace`), and Koebe non-membership for `p ≥ 1 / 2`
  (`Complex.not_inHardySpace_half_koebeFun`, `Complex.not_inHardySpace_koebeFun_of_ge_half`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Circular integral means and radial maximum modulus -/

/-- The $s$-th power of the circular integral mean
$\frac{1}{2\pi} \int_0^{2\pi} |f(r e^{i\theta})|^s \, d\theta$ as an extended nonnegative real. -/
noncomputable def diskIntegralMeanPow (f : ℂ → ℂ) (s r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ *
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ s

/-- Definitional formula for `Complex.diskIntegralMeanPow`. -/
theorem diskIntegralMeanPow_def (f : ℂ → ℂ) (s r : ℝ) :
    diskIntegralMeanPow f s r = ENNReal.ofReal (2 * Real.pi)⁻¹ *
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ s := by rfl

/-- `Complex.diskIntegralMeanPow` is nonnegative. -/
theorem diskIntegralMeanPow_nonneg (f : ℂ → ℂ) (s r : ℝ) :
    0 ≤ diskIntegralMeanPow f s r := bot_le

/-- `Complex.diskIntegralMeanPow` depends only on the values of `f` on `Metric.sphere 0 r` when
`0 ≤ r`. -/
theorem diskIntegralMeanPow_congr {f g : ℂ → ℂ} {s r : ℝ} (hr : 0 ≤ r)
    (h : Set.EqOn f g (Metric.sphere 0 r)) :
    diskIntegralMeanPow f s r = diskIntegralMeanPow g s r := by
  rw [diskIntegralMeanPow_def, diskIntegralMeanPow_def]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  have hmem : circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := by
    simp [norm_circleMap_zero, abs_of_nonneg hr]
  rw [h hmem]

/-- The circular $L^s$-mean power of a constant map equals `‖c‖ₑ ^ s`. -/
@[simp]
theorem diskIntegralMeanPow_const (c : ℂ) (s r : ℝ) :
    diskIntegralMeanPow (fun _ ↦ c) s r = ‖c‖ₑ ^ s := by
  rw [diskIntegralMeanPow_def, setLIntegral_const, Real.volume_Ioc, sub_zero,
    mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, mul_one]

/-- Bochner-integral identity for `Complex.diskIntegralMeanPow`: for `0 ≤ r`, `0 < s`, and `f`
continuous on `Metric.sphere 0 r`, `diskIntegralMeanPow f s r` equals `ENNReal.ofReal` of the
normalized interval integral `(2π)⁻¹ * ∫ θ in 0..2π, ‖f (circleMap 0 r θ)‖ ^ s`. -/
theorem diskIntegralMeanPow_eq_ofReal_integral {f : ℂ → ℂ} {s r : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hf : ContinuousOn f (Metric.sphere 0 r)) :
    diskIntegralMeanPow f s r =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖ ^ s) := by
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_nonneg hr]
  have hcont : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ s) :=
    (hf.comp_continuous (continuous_circleMap 0 r) hmem).norm.rpow_const fun _ ↦ Or.inr hs.le
  have hint : IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ s)
      (Set.Ioc 0 (2 * Real.pi)) volume :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [diskIntegralMeanPow_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (norm_nonneg _) s)]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le]

/-- The real circular $L^s$-integral mean
$M_s(r, f) = \left(\frac{1}{2\pi} \int_0^{2\pi} |f(r e^{i\theta})|^s \, d\theta\right)^{1/s}$. -/
noncomputable def diskIntegralMean (f : ℂ → ℂ) (s r : ℝ) : ℝ :=
  ((diskIntegralMeanPow f s r).toReal) ^ (1 / s)

/-- Definitional formula for `Complex.diskIntegralMean`. -/
theorem diskIntegralMean_def (f : ℂ → ℂ) (s r : ℝ) :
    diskIntegralMean f s r = ((diskIntegralMeanPow f s r).toReal) ^ (1 / s) := by rfl

/-- `Complex.diskIntegralMean` is nonnegative. -/
theorem diskIntegralMean_nonneg (f : ℂ → ℂ) (s r : ℝ) :
    0 ≤ diskIntegralMean f s r :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- For `s = 1`, `0 ≤ r`, and `f` continuous on `Metric.sphere 0 r`, `diskIntegralMean f 1 r`
equals the normalized integral `(2π)⁻¹ * ∫ θ in 0..2π, ‖f (circleMap 0 r θ)‖`. -/
theorem diskIntegralMean_one {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ContinuousOn f (Metric.sphere 0 r)) :
    diskIntegralMean f 1 r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖ := by
  rw [diskIntegralMean_def, div_one, Real.rpow_one,
    diskIntegralMeanPow_eq_ofReal_integral hr zero_lt_one hf]
  have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖ :=
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ norm_nonneg _)
  simpa [Real.rpow_one] using ENNReal.toReal_ofReal hnonneg

/-- Radial maximum modulus $M_\infty(r, f) = \sup_{|z| = r} |f(z)|$ on the circle of radius `r`
centered at `0`. -/
noncomputable def diskMaxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  circleMaxNorm f 0 r

/-- Definitional formula for `Complex.diskMaxModulus`. -/
theorem diskMaxModulus_def (f : ℂ → ℂ) (r : ℝ) :
    diskMaxModulus f r = circleMaxNorm f 0 r := by rfl

/-- `Complex.diskMaxModulus` is nonnegative for `0 ≤ r` and `f` continuous on `Metric.sphere 0 r`.
-/
theorem diskMaxModulus_nonneg {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Metric.sphere 0 r)) : 0 ≤ diskMaxModulus f r :=
  circleMaxNorm_nonneg hr hf

/-- Pointwise bound `‖f z‖ ≤ diskMaxModulus f r` for `z ∈ Metric.sphere 0 r`. -/
theorem norm_le_diskMaxModulus {f : ℂ → ℂ} {r : ℝ} {z : ℂ}
    (hf : ContinuousOn f (Metric.sphere 0 r)) (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    ‖f z‖ ≤ diskMaxModulus f r :=
  norm_le_circleMaxNorm hf hz

/-- Upper bound on `Complex.diskIntegralMeanPow` in terms of `Complex.diskMaxModulus`. -/
theorem diskIntegralMeanPow_le_diskMaxModulus {f : ℂ → ℂ} {s r : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hf : ContinuousOn f (Metric.sphere 0 r)) :
    diskIntegralMeanPow f s r ≤ ENNReal.ofReal (diskMaxModulus f r ^ s) := by
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_nonneg hr]
  have hle : ∀ θ : ℝ,
      ‖f (circleMap 0 r θ)‖ₑ ^ s ≤ ENNReal.ofReal (diskMaxModulus f r ^ s) := by
    intro θ
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) (norm_le_diskMaxModulus hf (hmem θ)) hs)
  calc
    diskIntegralMeanPow f s r
      ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (diskMaxModulus f r ^ s) := by
        rw [diskIntegralMeanPow_def]
        exact mul_le_mul_right (lintegral_mono hle) _
    _ = ENNReal.ofReal (diskMaxModulus f r ^ s) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_left_comm,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
          inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, mul_one]

/-- Koebe growth upper bound on the radial maximum modulus of a normalized schlicht function:
`diskMaxModulus f r ≤ r / (1 - r) ^ 2` for `r ∈ Set.Ioo 0 1`. -/
theorem diskMaxModulus_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    diskMaxModulus f r ≤ r / (1 - r) ^ 2 := by
  have hsphere : ContinuousOn f (Metric.sphere 0 r) :=
    hf.differentiableOn.continuousOn.mono fun z hz ↦ by
      rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; exact hz.symm ▸ hr.2
  rw [diskMaxModulus_def, circleMaxNorm_le_iff hr.1.le hsphere]
  intro z hz
  have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz
  have hball : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; exact hr.2
  simpa [hzn] using (norm_bounds_of_isSchlicht hf hball).2

/-- Arc-length maximum-modulus bound on circles: if `f` is holomorphic on `Metric.ball 0 1` with
`f 0 = 0`, then for every `r ∈ Set.Ioo 0 1`,
`diskMaxModulus f r ≤ 2 * Real.pi * diskIntegralMean (deriv f) 1 r`. -/
theorem diskMaxModulus_le_two_pi_mul_diskIntegralMean_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    diskMaxModulus f r ≤ 2 * Real.pi * diskIntegralMean (deriv f) 1 r := by
  have hball_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr.2
  have hdf : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf.deriv isOpen_ball
  have hsphere_sub : Metric.sphere (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.sphere_subset_closedBall.trans hball_sub
  have hf_sphere : ContinuousOn f (Metric.sphere 0 r) :=
    hf.continuousOn.mono hsphere_sub
  have hdf_sphere : ContinuousOn (deriv f) (Metric.sphere 0 r) :=
    hdf.continuousOn.mono hsphere_sub
  have hcm_mem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2
  have hcm_sphere : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr.1]
  rw [diskIntegralMean_one hr.1.le hdf_sphere, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [diskMaxModulus_def, circleMaxNorm_le_iff hr.1.le hf_sphere]
  intro z hz
  obtain ⟨φ, -, rfl⟩ : z ∈ circleMap 0 r '' Set.Ioc 0 (2 * Real.pi) := by
    rw [image_circleMap_Ioc, abs_of_pos hr.1]; exact hz
  have hdiffcl : DiffContOnCl ℂ f (Metric.ball 0 |r|) := by
    rw [abs_of_pos hr.1]
    exact ⟨hf.mono (Metric.ball_subset_ball hr.2.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans hball_sub)⟩
  have hmean :
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) = 0 := by
    have h := hdiffcl.circleAverage
    rwa [hf0, Real.circleAverage_def] at h
  have hmean_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 r θ) = 0 := by
    have := congrArg ((2 * Real.pi) • ·) hmean
    rwa [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul, smul_zero] at this
  have hf_cont : Continuous (fun θ : ℝ ↦ f (circleMap 0 r θ)) :=
    hf_sphere.comp_continuous (continuous_circleMap 0 r) hcm_sphere
  have hdf_cont : Continuous (fun θ : ℝ ↦ circleMap 0 r θ * I * deriv f (circleMap 0 r θ)) :=
    ((continuous_circleMap 0 r).mul continuous_const).mul
      (hdf_sphere.comp_continuous (continuous_circleMap 0 r) hcm_sphere)
  have hsub_le : ∀ θ ∈ Set.Icc φ (φ + 2 * Real.pi),
      ‖f (circleMap 0 r φ) - f (circleMap 0 r θ)‖ ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv f (circleMap 0 r t)‖ := by
    intro θ hθ
    have hderiv : ∀ t ∈ uIcc φ θ,
        HasDerivAt (fun s : ℝ ↦ f (circleMap 0 r s))
          (circleMap 0 r t * I * deriv f (circleMap 0 r t)) t := fun t _ ↦ by
      have hd := (hf.differentiableAt (isOpen_ball.mem_nhds (hcm_mem t))).hasDerivAt
      exact (hd.scomp t (hasDerivAt_circleMap 0 r t)).congr_deriv (smul_eq_mul _ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hdf_cont.intervalIntegrable φ θ)
    have hnorm_sub : ‖f (circleMap 0 r φ) - f (circleMap 0 r θ)‖ ≤
        ∫ t in φ..θ, ‖circleMap 0 r t * I * deriv f (circleMap 0 r t)‖ := by
      rw [← norm_neg, neg_sub, ← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hθ.1
    have hnorm_eq : ∀ t : ℝ, ‖circleMap 0 r t * I * deriv f (circleMap 0 r t)‖ =
        r * ‖deriv f (circleMap 0 r t)‖ := fun t ↦ by
      rw [norm_mul, norm_mul, norm_circleMap_zero, abs_of_pos hr.1, norm_I, mul_one]
    have hcont_norm : Continuous (fun t : ℝ ↦ ‖deriv f (circleMap 0 r t)‖) :=
      (hdf_sphere.comp_continuous (continuous_circleMap 0 r) hcm_sphere).norm
    have hper : Function.Periodic (fun t : ℝ ↦ ‖deriv f (circleMap 0 r t)‖) (2 * Real.pi) :=
      fun t ↦ by dsimp only; rw [periodic_circleMap 0 r t]
    have hshift : ∫ t in φ..(φ + 2 * Real.pi), ‖deriv f (circleMap 0 r t)‖ =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv f (circleMap 0 r t)‖ := by
      simpa using hper.intervalIntegral_add_eq φ 0
    have hmono : ∫ t in φ..θ, ‖deriv f (circleMap 0 r t)‖ ≤
        ∫ t in φ..(φ + 2 * Real.pi), ‖deriv f (circleMap 0 r t)‖ := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ ‖deriv f (circleMap 0 r t)‖) volume φ θ :=
        hcont_norm.intervalIntegrable φ θ
      have h2 : IntervalIntegrable (fun t : ℝ ↦ ‖deriv f (circleMap 0 r t)‖) volume θ
          (φ + 2 * Real.pi) :=
        hcont_norm.intervalIntegrable θ (φ + 2 * Real.pi)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hnn : 0 ≤ ∫ t in θ..(φ + 2 * Real.pi), ‖deriv f (circleMap 0 r t)‖ :=
        intervalIntegral.integral_nonneg hθ.2 fun _ _ ↦ norm_nonneg _
      linarith
    calc
      ‖f (circleMap 0 r φ) - f (circleMap 0 r θ)‖
        ≤ ∫ t in φ..θ, r * ‖deriv f (circleMap 0 r t)‖ := by
          simpa only [hnorm_eq] using hnorm_sub
      _ = r * ∫ t in φ..θ, ‖deriv f (circleMap 0 r t)‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 1 * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv f (circleMap 0 r t)‖ := by
          rw [← hshift]
          exact mul_le_mul hr.2.le hmono
            (intervalIntegral.integral_nonneg hθ.1 fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv f (circleMap 0 r t)‖ := one_mul _
  have hper_f : Function.Periodic (fun θ : ℝ ↦ f (circleMap 0 r θ)) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [periodic_circleMap 0 r θ]
  have hshift_f : ∫ θ in φ..(φ + 2 * Real.pi), f (circleMap 0 r θ) = 0 := by
    have h := hper_f.intervalIntegral_add_eq φ 0
    simpa [hmean_zero] using h
  have hrepr : f (circleMap 0 r φ) =
      (2 * Real.pi)⁻¹ • ∫ θ in φ..(φ + 2 * Real.pi),
        (f (circleMap 0 r φ) - f (circleMap 0 r θ)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hf_cont.intervalIntegrable φ (φ + 2 * Real.pi)),
      hshift_f, sub_zero, intervalIntegral.integral_const, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  rw [hrepr, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  have hle_int :
      ‖∫ θ in φ..(φ + 2 * Real.pi), (f (circleMap 0 r φ) - f (circleMap 0 r θ))‖ ≤
        (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv f (circleMap 0 r t)‖) *
          |(φ + 2 * Real.pi) - φ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
    rw [uIoc_of_le (by linarith [Real.two_pi_pos])] at hθ
    exact hsub_le θ (Ioc_subset_Icc_self hθ)
  rw [add_sub_cancel_left, abs_of_pos Real.two_pi_pos] at hle_int
  calc
    (2 * Real.pi)⁻¹ *
        ‖∫ θ in φ..(φ + 2 * Real.pi), (f (circleMap 0 r φ) - f (circleMap 0 r θ))‖
      ≤ (2 * Real.pi)⁻¹ *
          ((∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv f (circleMap 0 r t)‖) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv f (circleMap 0 r t)‖ := by
        rw [mul_comm _ (2 * Real.pi), ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-! ### Disc Hardy functional and `InHardySpace` -/

/-- The unnormalized Hardy $H^p$ functional
$\|f\|_{H^p}^p = \sup_{0 < r < 1} \int_0^{2\pi} |f(r e^{i\theta})|^p \, d\theta \in [0, \infty]$
on the unit disc `Metric.ball (0 : ℂ) 1`. -/
noncomputable def hardyNormPow (p : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r : Set.Ioo (0 : ℝ) 1,
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p

/-- Definitional formula for `Complex.hardyNormPow`. -/
theorem hardyNormPow_def (p : ℝ) (f : ℂ → ℂ) :
    hardyNormPow p f = ⨆ r : Set.Ioo (0 : ℝ) 1,
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p := by rfl

/-- Membership of an arbitrary function `f : ℂ → ℂ` in the disc Hardy space $H^p(\mathbb{D})$:
$0 < p$ and $\sup_{0 < r < 1} \int_0^{2\pi} |f(r e^{i\theta})|^p \, d\theta < \infty$. -/
def InHardySpace (p : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < p ∧ hardyNormPow p f < ⊤

/-- Definitional characterization of `Complex.InHardySpace`. -/
@[simp, grind =]
theorem inHardySpace_iff {p : ℝ} {f : ℂ → ℂ} :
    InHardySpace p f ↔ 0 < p ∧ hardyNormPow p f < ⊤ := by rfl

/-- Every `InHardySpace p f` hypothesis yields `0 < p`. -/
theorem InHardySpace.pos {p : ℝ} {f : ℂ → ℂ} (hf : InHardySpace p f) : 0 < p := hf.1

/-- Every `InHardySpace p f` hypothesis yields `hardyNormPow p f < ⊤`. -/
theorem InHardySpace.hardyNormPow_lt_top {p : ℝ} {f : ℂ → ℂ} (hf : InHardySpace p f) :
    hardyNormPow p f < ⊤ := hf.2

/-- Uniform-bound characterization of `Complex.InHardySpace` for `0 < p`. -/
theorem inHardySpace_iff_exists_bound {p : ℝ} {f : ℂ → ℂ} (hp : 0 < p) :
    InHardySpace p f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ p) ≤
        ENNReal.ofReal C := by
  rw [inHardySpace_iff, and_iff_right hp, hardyNormPow_def]
  constructor
  · intro hlt
    refine ⟨(⨆ r : Set.Ioo (0 : ℝ) 1,
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p).toReal,
      ENNReal.toReal_nonneg, fun r hr ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hlt.ne]
    exact le_iSup (f := fun r : Set.Ioo (0 : ℝ) 1 ↦
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p) ⟨r, hr⟩
  · rintro ⟨C, _, hC⟩
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
    exact iSup_le fun r ↦ hC r.val r.property

/-- Any function bounded in norm on `Metric.ball (0 : ℂ) 1` belongs to `InHardySpace p` for all
`0 < p`. -/
theorem inHardySpace_of_bounded {p C : ℝ} {f : ℂ → ℂ} (hp : 0 < p)
    (hC : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ C) : InHardySpace p f := by
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right C 0
  refine (inHardySpace_iff_exists_bound hp).mpr
    ⟨2 * Real.pi * B ^ p, mul_nonneg Real.two_pi_pos.le (Real.rpow_nonneg hB p),
      fun r hr ↦ ?_⟩
  have hle : ∀ θ : ℝ,
      ‖f (circleMap 0 r θ)‖ₑ ^ p ≤ ENNReal.ofReal (B ^ p) := fun θ ↦ by
    have hmem : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]; exact hr.2
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) ((hC _ hmem).trans (le_max_left C 0)) hp.le)
  calc
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ p
      ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (B ^ p) := lintegral_mono hle
    _ = ENNReal.ofReal (2 * Real.pi * B ^ p) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
          ← ENNReal.ofReal_mul Real.two_pi_pos.le]

/-- Every constant function belongs to `InHardySpace p` for all `0 < p`. -/
theorem inHardySpace_const {p : ℝ} (hp : 0 < p) (c : ℂ) : InHardySpace p (fun _ ↦ c) :=
  inHardySpace_of_bounded (C := ‖c‖) hp fun _ _ ↦ le_rfl

/-- Pointwise norm domination on `Metric.ball (0 : ℂ) 1` preserves `InHardySpace p`. -/
theorem inHardySpace_of_norm_le {p : ℝ} {f g : ℂ → ℂ} (hg : InHardySpace p g)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ ‖g z‖) : InHardySpace p f := by
  refine ⟨hg.pos, ?_⟩
  have hle : hardyNormPow p f ≤ hardyNormPow p g := by
    rw [hardyNormPow_def, hardyNormPow_def]
    refine iSup_mono fun r ↦ setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_
    have hmem : circleMap 0 r.val θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos r.property.1]; exact r.property.2
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h _ hmem)) hg.pos.le
  exact hle.trans_lt hg.hardyNormPow_lt_top

/-- `InHardySpace p` depends only on the pointwise norm `‖f z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem inHardySpace_iff_of_norm_eq {p : ℝ} {f g : ℂ → ℂ}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ = ‖g z‖) :
    InHardySpace p f ↔ InHardySpace p g :=
  ⟨fun hf ↦ inHardySpace_of_norm_le hf fun z hz ↦ (h z hz).ge,
    fun hg ↦ inHardySpace_of_norm_le hg fun z hz ↦ (h z hz).le⟩

/-- Radial power scaling equivalence for `InHardySpace`: if `0 < α` and
`‖f z‖ = ‖g z‖ ^ α` on `Metric.ball (0 : ℂ) 1`, then
`InHardySpace p f ↔ InHardySpace (p * α) g`. -/
theorem inHardySpace_iff_of_norm_eq_rpow {p α : ℝ} {f g : ℂ → ℂ} (hα : 0 < α)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ = ‖g z‖ ^ α) :
    InHardySpace p f ↔ InHardySpace (p * α) g := by
  have hp_iff : 0 < p ↔ 0 < p * α :=
    ⟨fun hp ↦ mul_pos hp hα, fun hpa ↦ pos_of_mul_pos_left hpa hα.le⟩
  rw [inHardySpace_iff, inHardySpace_iff]
  constructor <;> rintro ⟨hp', hlt⟩
  · have hpa : 0 < p * α := hp_iff.mp hp'
    have heq : hardyNormPow (p * α) g = hardyNormPow p f := by
      rw [hardyNormPow_def, hardyNormPow_def]
      refine iSup_congr fun r ↦ setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      have hmem : circleMap 0 r.val θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos r.property.1]; exact r.property.2
      rw [← ofReal_norm, ← ofReal_norm, h _ hmem,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpa.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hp'.le,
        ← Real.rpow_mul (norm_nonneg _), mul_comm α p]
    exact ⟨hpa, heq.symm ▸ hlt⟩
  · have hp : 0 < p := hp_iff.mpr hp'
    have heq : hardyNormPow p f = hardyNormPow (p * α) g := by
      rw [hardyNormPow_def, hardyNormPow_def]
      refine iSup_congr fun r ↦ setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      have hmem : circleMap 0 r.val θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos r.property.1]; exact r.property.2
      rw [← ofReal_norm, ← ofReal_norm, h _ hmem,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hp.le,
        ← Real.rpow_mul (norm_nonneg _), mul_comm α p]
    exact ⟨hp, heq.symm ▸ hlt⟩

private lemma enorm_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℂ) :
    ‖a + b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have h1 : ‖a + b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ :=
    (eNorm_add_le a b).trans (by
      rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  calc
    ‖a + b‖ₑ ^ p ≤ (2 * max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 hp
    _ = (2 : ℝ≥0∞) ^ p * (max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
        refine mul_le_mul_right ?_ _
        rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

/-- Closure of `InHardySpace p` under pointwise addition when `f` is continuous on
`Metric.ball (0 : ℂ) 1` (for all `0 < p`, including `0 < p < 1`). -/
theorem InHardySpace.add {p : ℝ} {f g : ℂ → ℂ} (hf : InHardySpace p f)
    (hg : InHardySpace p g) (hfc : ContinuousOn f (Metric.ball 0 1)) :
    InHardySpace p (fun z ↦ f z + g z) := by
  refine ⟨hf.pos, ?_⟩
  rw [hardyNormPow_def]
  have hbound : ∀ r : Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖f (circleMap 0 r.val θ) + g (circleMap 0 r.val θ)‖ₑ ^ p) ≤
        (2 : ℝ≥0∞) ^ p * (hardyNormPow p f + hardyNormPow p g) := fun r ↦ by
    have hf_meas : Measurable (fun θ : ℝ ↦ ‖f (circleMap 0 r.val θ)‖ₑ ^ p) := by
      have hc : Continuous (fun θ : ℝ ↦ f (circleMap 0 r.val θ)) :=
        hfc.comp_continuous (continuous_circleMap 0 r.val) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos r.property.1]; exact r.property.2
      exact hc.eNorm.measurable.pow_const p
    calc
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖f (circleMap 0 r.val θ) + g (circleMap 0 r.val θ)‖ₑ ^ p
        ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (2 : ℝ≥0∞) ^ p *
              (‖f (circleMap 0 r.val θ)‖ₑ ^ p + ‖g (circleMap 0 r.val θ)‖ₑ ^ p) :=
          lintegral_mono fun θ ↦ enorm_add_rpow_le hf.pos.le _ _
      _ = (2 : ℝ≥0∞) ^ p * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (‖f (circleMap 0 r.val θ)‖ₑ ^ p + ‖g (circleMap 0 r.val θ)‖ₑ ^ p) :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hf.pos.le (by simp))
      _ = (2 : ℝ≥0∞) ^ p *
            ((∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p) +
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ‖g (circleMap 0 r.val θ)‖ₑ ^ p) := by
          rw [lintegral_add_left hf_meas]
      _ ≤ (2 : ℝ≥0∞) ^ p * (hardyNormPow p f + hardyNormPow p g) :=
          mul_le_mul_right (add_le_add
            (le_iSup (f := fun r : Set.Ioo (0 : ℝ) 1 ↦
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p) r)
            (le_iSup (f := fun r : Set.Ioo (0 : ℝ) 1 ↦
              ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
                ‖g (circleMap 0 r.val θ)‖ₑ ^ p) r)) _
  exact (iSup_le hbound).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hf.pos.le (by simp))
      (ENNReal.add_lt_top.mpr ⟨hf.hardyNormPow_lt_top, hg.hardyNormPow_lt_top⟩))

/-- Closure of `InHardySpace p` under pointwise negation. -/
theorem InHardySpace.neg {p : ℝ} {f : ℂ → ℂ} (hf : InHardySpace p f) :
    InHardySpace p (fun z ↦ -f z) := by
  simpa [InHardySpace, hardyNormPow] using hf

/-- Closure of `InHardySpace p` under pointwise subtraction when `f` is continuous on
`Metric.ball (0 : ℂ) 1`. -/
theorem InHardySpace.sub {p : ℝ} {f g : ℂ → ℂ} (hf : InHardySpace p f)
    (hg : InHardySpace p g) (hfc : ContinuousOn f (Metric.ball 0 1)) :
    InHardySpace p (fun z ↦ f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hfc

/-- Closure of `InHardySpace p` under scalar multiplication. -/
theorem InHardySpace.const_mul {p : ℝ} {f : ℂ → ℂ} (hf : InHardySpace p f) (c : ℂ) :
    InHardySpace p (fun z ↦ c * f z) := by
  refine ⟨hf.pos, ?_⟩
  rw [hardyNormPow_def]
  have hbound : ∀ r : Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖c * f (circleMap 0 r.val θ)‖ₑ ^ p) ≤
        ‖c‖ₑ ^ p * hardyNormPow p f := fun r ↦ by
    calc
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖c * f (circleMap 0 r.val θ)‖ₑ ^ p
        = ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖c‖ₑ ^ p * ‖f (circleMap 0 r.val θ)‖ₑ ^ p := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
          rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hf.pos.le]
      _ = ‖c‖ₑ ^ p *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hf.pos.le ENNReal.coe_ne_top)
      _ ≤ ‖c‖ₑ ^ p * hardyNormPow p f :=
          mul_le_mul_right (le_iSup (f := fun r : Set.Ioo (0 : ℝ) 1 ↦
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p) r) _
  exact (iSup_le hbound).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hf.pos.le ENNReal.coe_ne_top)
      hf.hardyNormPow_lt_top)

/-- Adding a constant preserves `InHardySpace p` unconditionally for any function `f`. -/
theorem InHardySpace.add_const {p : ℝ} {f : ℂ → ℂ} (hf : InHardySpace p f) (c : ℂ) :
    InHardySpace p (fun z ↦ f z + c) := by
  simpa only [add_comm] using (inHardySpace_const hf.pos c).add hf continuousOn_const

/-- Subtracting a constant preserves `InHardySpace p` unconditionally for any function `f`. -/
theorem InHardySpace.sub_const {p : ℝ} {f : ℂ → ℂ} (hf : InHardySpace p f) (c : ℂ) :
    InHardySpace p (fun z ↦ f z - c) := by
  simpa only [sub_eq_add_neg] using hf.add_const (-c)

/-- Shifting by a constant does not affect `InHardySpace p`. -/
theorem inHardySpace_add_const_iff {p : ℝ} {f : ℂ → ℂ} (c : ℂ) :
    InHardySpace p (fun z ↦ f z + c) ↔ InHardySpace p f :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_right] using h.sub_const c, fun h ↦ h.add_const c⟩

/-- Subtracting a constant does not affect `InHardySpace p`. -/
theorem inHardySpace_sub_const_iff {p : ℝ} {f : ℂ → ℂ} (c : ℂ) :
    InHardySpace p (fun z ↦ f z - c) ↔ InHardySpace p f :=
  ⟨fun h ↦ by simpa only [sub_add_cancel] using h.add_const c, fun h ↦ h.sub_const c⟩

/-- Exponent antitone property of `InHardySpace`: if `0 < p ≤ q` and `InHardySpace q f`, then
`InHardySpace p f`. -/
theorem InHardySpace.anti {p q : ℝ} {f : ℂ → ℂ} (hf : InHardySpace q f)
    (hp : 0 < p) (hpq : p ≤ q) : InHardySpace p f := by
  refine ⟨hp, ?_⟩
  rw [hardyNormPow_def]
  have hpoint : ∀ x : ℝ≥0∞, x ^ p ≤ 1 + x ^ q := fun x ↦ by
    rcases le_total x 1 with hx | hx
    · exact (ENNReal.rpow_le_rpow hx hp.le).trans (by rw [ENNReal.one_rpow]; exact le_self_add)
    · exact (ENNReal.rpow_le_rpow_of_exponent_le hx hpq).trans le_add_self
  have hbound : ∀ r : Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p) ≤
        ENNReal.ofReal (2 * Real.pi) + hardyNormPow q f := fun r ↦ by
    calc
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ p
        ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            (1 + ‖f (circleMap 0 r.val θ)‖ₑ ^ q) :=
          lintegral_mono fun θ ↦ hpoint _
      _ = (∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), (1 : ℝ≥0∞)) +
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ q :=
          lintegral_add_left measurable_const _
      _ ≤ ENNReal.ofReal (2 * Real.pi) + hardyNormPow q f := by
          rw [setLIntegral_one, Real.volume_Ioc, sub_zero]
          exact add_le_add_right (le_iSup (f := fun r : Set.Ioo (0 : ℝ) 1 ↦
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r.val θ)‖ₑ ^ q) r) _
  exact (iSup_le hbound).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hf.hardyNormPow_lt_top⟩)

/-- The identity map belongs to `InHardySpace p` for every `0 < p`. -/
theorem inHardySpace_id {p : ℝ} (hp : 0 < p) : InHardySpace p id :=
  inHardySpace_of_bounded (C := 1) hp fun _ hz ↦ (mem_ball_zero_iff.mp hz).le

/-- Positive non-vacuity witness for `Complex.InHardySpace`. -/
theorem exists_inHardySpace {p : ℝ} (hp : 0 < p) : ∃ f : ℂ → ℂ, InHardySpace p f :=
  ⟨id, inHardySpace_id hp⟩

/-- Negative non-tautology witness for `Complex.InHardySpace` at every exponent `0 < p`. -/
theorem exists_not_inHardySpace {p : ℝ} (hp : 0 < p) :
    ∃ f : ℂ → ℂ, ¬ InHardySpace p f := by
  let f : ℂ → ℂ := fun z ↦ (((1 - ‖z‖) ^ (-(1 / p)) : ℝ) : ℂ)
  refine ⟨f, fun hf ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := (inHardySpace_iff_exists_bound hp).mp hf
  let δ : ℝ := (2 * Real.pi) / (2 * Real.pi + C + 1)
  have hden_pos : 0 < 2 * Real.pi + C + 1 := by linarith [Real.two_pi_pos]
  have hδ_pos : 0 < δ := div_pos Real.two_pi_pos hden_pos
  have hδ_lt : δ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hr : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hval :
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 (1 - δ) θ)‖ₑ ^ p =
        ENNReal.ofReal (2 * Real.pi * δ⁻¹) := by
    have hconst : ∀ θ : ℝ,
        ‖f (circleMap 0 (1 - δ) θ)‖ₑ ^ p = ENNReal.ofReal δ⁻¹ := fun θ ↦ by
      have hnorm : ‖f (circleMap 0 (1 - δ) θ)‖ = δ ^ (-(1 / p)) := by
        simp only [f, Complex.norm_real, norm_circleMap_zero, abs_of_pos hr.1, sub_sub_cancel]
        exact Real.norm_of_nonneg (Real.rpow_nonneg hδ_pos.le _)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, hnorm,
        ← Real.rpow_mul hδ_pos.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
    simp_rw [hconst]
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
      ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  have hle := hC (1 - δ) hr
  rw [hval, ENNReal.ofReal_le_ofReal_iff hC0] at hle
  have hgt : C < 2 * Real.pi * δ⁻¹ := by
    dsimp [δ]
    rw [inv_div, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    linarith [Real.two_pi_pos]
  linarith

/-- Multiplying `diskIntegralMeanPow f p r` by `2 * π` recovers the circle Lebesgue integral. -/
theorem two_pi_mul_diskIntegralMeanPow (f : ℂ → ℂ) (p r : ℝ) :
    ENNReal.ofReal (2 * Real.pi) * diskIntegralMeanPow f p r =
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ p := by
  rw [diskIntegralMeanPow_def, ← mul_assoc, ← ENNReal.ofReal_mul Real.two_pi_pos.le,
    mul_inv_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]

/-- Sharpness of Prawitz's theorem: the Koebe function $k(z) = z / (1 - z)^2$ does not belong to
$H^{1/2}(\mathbb{D})$. -/
theorem not_inHardySpace_half_koebeFun : ¬ InHardySpace (1 / 2) koebeFun := by
  intro hk
  obtain ⟨C, hC0, hC⟩ :=
    (inHardySpace_iff_exists_bound (by norm_num : (0 : ℝ) < 1 / 2)).mp hk
  let δ : ℝ := (1 / 2 : ℝ) * Real.exp (-(2 * C + 2))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_half : δ < 1 / 2 := by
    have : Real.exp (-(2 * C + 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [δ]; linarith
  let r : ℝ := 1 - δ
  have hr_half : 1 / 2 < r := by dsimp [r]; linarith
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by dsimp [r]; linarith⟩
  have hpoint : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((1 / 2 : ℝ) * (δ + θ)⁻¹) ≤
        ‖koebeFun (circleMap 0 r θ)‖ₑ ^ ((1 : ℝ) / 2) := fun θ hθ ↦ by
    have hθ0 : 0 < θ := hθ.1
    have h1mr_ne : 1 - circleMap 0 r θ ≠ 0 := fun h0 ↦ by
      have hnorm : ‖circleMap 0 r θ‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      rw [norm_circleMap_zero, abs_of_pos hr_mem.1] at hnorm; linarith [hr_mem.2]
    have hnorm_sub : ‖1 - circleMap 0 r θ‖ ≤ δ + θ := by
      have hdecomp :
          1 - circleMap 0 r θ = (δ : ℂ) + (r : ℂ) * (1 - Complex.exp (θ * I)) := by
        simp only [circleMap, zero_add, r, ofReal_sub, ofReal_one]; ring
      have hexp_le : ‖1 - Complex.exp (θ * I)‖ ≤ θ := by
        have hsq : ‖1 - Complex.exp (θ * I)‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [sub_re, one_re, Complex.exp_ofReal_mul_I_re, sub_im, one_im,
            Complex.exp_ofReal_mul_I_im, zero_sub]
          have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
            have h := Real.cos_two_mul' (θ / 2)
            rw [mul_div_cancel₀ _ two_ne_zero] at h
            nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
          nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
        have habs : |2 * Real.sin (θ / 2)| ≤ θ := by
          rw [abs_mul, abs_of_pos zero_lt_two]
          have hs := Real.abs_sin_le_abs (x := θ / 2)
          rw [abs_of_pos (half_pos hθ0)] at hs; linarith
        have hsq_le : ‖1 - Complex.exp (θ * I)‖ ^ 2 ≤ θ ^ 2 := by
          rw [hsq, ← sq_abs (2 * Real.sin (θ / 2))]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        nlinarith [norm_nonneg (1 - Complex.exp (θ * I)), hθ0]
      calc
        ‖1 - circleMap 0 r θ‖
          ≤ ‖(δ : ℂ)‖ + ‖(r : ℂ) * (1 - Complex.exp (θ * I))‖ :=
            hdecomp ▸ norm_add_le _ _
        _ = δ + r * ‖1 - Complex.exp (θ * I)‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hδ_pos.le, Real.norm_of_nonneg hr_mem.1.le]
        _ ≤ δ + θ := by
            nlinarith [hr_mem.2, hexp_le, norm_nonneg (1 - Complex.exp (θ * I))]
    have hreal :
        (1 / 2 : ℝ) * (δ + θ)⁻¹ ≤ ‖koebeFun (circleMap 0 r θ)‖ ^ ((1 : ℝ) / 2) := by
      rw [koebeFun_apply, norm_div, norm_pow, norm_circleMap_zero, abs_of_pos hr_mem.1,
        Real.div_rpow hr_mem.1.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_one_div_cancel two_ne_zero,
        Real.rpow_one, div_eq_mul_inv]
      have hsqrt : (1 : ℝ) / 2 ≤ r ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by norm_num) hr_mem.1.le).mpr (by nlinarith)
      exact mul_le_mul hsqrt (inv_anti₀ (norm_pos_iff.mpr h1mr_ne) hnorm_sub)
        (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg hr_mem.1.le _)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hc : ContinuousOn (fun θ : ℝ ↦ (1 / 2 : ℝ) * (δ + θ)⁻¹) (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀
      fun θ hθ ↦ (by linarith [hθ.1] : 0 < δ + θ).ne')
  have hint_log : ∫ θ in (0 : ℝ)..1, (1 / 2 : ℝ) * (δ + θ)⁻¹ =
      (1 / 2 : ℝ) * (Real.log (δ + 1) - Real.log δ) := by
    have hd : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (δ + t))
          ((1 / 2 : ℝ) * (δ + θ)⁻¹) θ := fun θ hθ ↦ by
      rw [uIcc_of_le zero_le_one] at hθ
      have hpos : 0 < δ + θ := by linarith [hθ.1]
      exact ((((hasDerivAt_id θ).const_add δ).log hpos.ne').const_mul
        (1 / 2 : ℝ)).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (hc.integrableOn_compact isCompact_Icc)), add_zero, ← mul_sub]
  have hlog_gt : C < (1 / 2 : ℝ) * (Real.log (δ + 1) - Real.log δ) := by
    have hlog1 : 0 < Real.log (δ + 1) := Real.log_pos (by linarith)
    have hlogδ : Real.log δ < -(2 * C + 2) := by
      have hlt : δ < Real.exp (-(2 * C + 2)) := by
        dsimp [δ]; linarith [Real.exp_pos (-(2 * C + 2))]
      simpa [Real.log_exp] using Real.log_lt_log hδ_pos hlt
    linarith
  have hlower : ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log (δ + 1) - Real.log δ)) ≤
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖koebeFun (circleMap 0 r θ)‖ₑ ^ ((1 : ℝ) / 2) :=
    calc
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log (δ + 1) - Real.log δ))
        = ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * (δ + θ)⁻¹) := by
          have hnn : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ (1 / 2 : ℝ) * (δ + θ)⁻¹ := by
            intro θ hθ; have hpos : 0 < δ + θ := by linarith [hθ.1]
            positivity
          rw [← hint_log, intervalIntegral.integral_of_le zero_le_one,
            ofReal_integral_eq_lintegral_ofReal
              ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
              ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnn))]
      _ ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) 1,
            ‖koebeFun (circleMap 0 r θ)‖ₑ ^ ((1 : ℝ) / 2) :=
          setLIntegral_mono' measurableSet_Ioc hpoint
      _ ≤ ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖koebeFun (circleMap 0 r θ)‖ₑ ^ ((1 : ℝ) / 2) :=
          lintegral_mono_set (Ioc_subset_Ioc_right (by linarith [Real.two_le_pi]))
  have hle := hlower.trans (hC r hr_mem)
  rw [ENNReal.ofReal_le_ofReal_iff hC0] at hle
  linarith

/-- Sharpness of Prawitz's theorem across all exponents `p ≥ 1 / 2`: `koebeFun` does not belong to
$H^p(\mathbb{D})$. -/
theorem not_inHardySpace_koebeFun_of_ge_half {p : ℝ} (hp : 1 / 2 ≤ p) :
    ¬ InHardySpace p koebeFun := fun hk ↦
  not_inHardySpace_half_koebeFun (hk.anti (by norm_num) hp)

/-- Lebesgue integral of $t^{p-1}$ on $(0, M)$ equals $M^p / p$ for $M > 0$ and $p > 0$. -/
theorem lintegral_Ioo_rpow_sub_one {M p : ℝ} (hM : 0 < M) (hp : 0 < p) :
    ∫⁻ t in Set.Ioo (0 : ℝ) M, ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (M ^ p / p) := by
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Set.Ioo 0 M) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hM.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦ Real.rpow_nonneg ht.1.le _)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le,
    integral_rpow (Or.inl (by linarith)), show p - 1 + 1 = p by ring,
    Real.zero_rpow hp.ne', sub_zero]

/-- Polar-coordinate Tonelli formula written with `circleMap 0 ρ θ` on `ℂ`. -/
theorem lintegral_comp_polarCoord_circleMap {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ * F (circleMap 0 ρ θ) := by
  rw [← Complex.lintegral_comp_polarCoord_symm F]
  have hprod : (volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    rw [Complex.polarCoord_target, Measure.volume_eq_prod, Measure.prod_restrict]
  have hmeas : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal q.1 * F (Complex.polarCoord.symm q)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hF.comp (Complex.measurableEquivRealProd.symm.measurable.comp
        continuous_polarCoord_symm.measurable))
  change ∫⁻ q in Complex.polarCoord.target,
      ENNReal.ofReal q.1 * F (Complex.polarCoord.symm q) = _
  rw [hprod, lintegral_prod _ hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦
    setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [show Complex.polarCoord.symm (ρ, θ) = circleMap 0 ρ θ by
    rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]; simp]

/-- Integral of $|w|^{p-2}$ over the complex disc `Metric.ball (0 : ℂ) M` for $M, p > 0$. -/
theorem lintegral_ball_norm_rpow_sub_two {M p : ℝ} (hM : 0 < M) (hp : 0 < p) :
    ∫⁻ w in Metric.ball (0 : ℂ) M,
      (if w = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (‖w‖ ^ (p - 2))) =
      ENNReal.ofReal (2 * Real.pi * (M ^ p / p)) := by
  let g : ℂ → ℝ≥0∞ := fun w ↦ if w = 0 then 0 else ENNReal.ofReal (‖w‖ ^ (p - 2))
  have hg : Measurable g :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (continuous_norm.measurable.pow_const _).ennreal_ofReal
  rw [← lintegral_indicator measurableSet_ball,
    lintegral_comp_polarCoord_circleMap (hg.indicator measurableSet_ball)]
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal t * (Metric.ball (0 : ℂ) M).indicator g (circleMap 0 t θ)) =
      (Set.Ioo 0 M).indicator
        (fun t : ℝ ↦ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (t ^ (p - 1))) t := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases htM : t < M
    · have hmem : t ∈ Set.Ioo 0 M := ⟨ht0, htM⟩
      rw [Set.indicator_of_mem hmem]
      have hcongr : ∀ θ : ℝ,
          ENNReal.ofReal t * (Metric.ball (0 : ℂ) M).indicator g (circleMap 0 t θ) =
            ENNReal.ofReal (t ^ (p - 1)) := fun θ ↦ by
        have hn : ‖circleMap 0 t θ‖ = t := by rw [norm_circleMap_zero, abs_of_pos ht0]
        have hball : circleMap 0 t θ ∈ Metric.ball (0 : ℂ) M := by
          rw [mem_ball_zero_iff, hn]; exact htM
        rw [Set.indicator_of_mem hball,
          show g (circleMap 0 t θ) = ENNReal.ofReal (t ^ (p - 2)) by
            dsimp only [g]
            rw [ite_eq_right (fun h ↦ absurd h (circleMap_ne_center ht0.ne')), hn],
          ← ENNReal.ofReal_mul ht0.le,
          show t * t ^ (p - 2) = t ^ (p - 1) by
            rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add ht0, Real.rpow_one]]
      simp_rw [hcongr]
      rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]
    · have hnot : t ∉ Set.Ioo 0 M := fun h ↦ htM h.2
      rw [Set.indicator_of_notMem hnot]
      have hzero : ∀ θ : ℝ,
          ENNReal.ofReal t * (Metric.ball (0 : ℂ) M).indicator g (circleMap 0 t θ) = 0 :=
        fun θ ↦ by
          have hnb : circleMap 0 t θ ∉ Metric.ball (0 : ℂ) M := by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos ht0]; exact htM
          rw [Set.indicator_of_notMem hnb, mul_zero]
      simp_rw [hzero, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow_sub_one hM hp,
    ← ENNReal.ofReal_mul Real.two_pi_pos.le]

/-- Strict maximum-modulus inclusion for an analytic univalent map on `Metric.ball 0 1`:
the image of `Metric.ball (0 : ℂ) r` lies inside `Metric.ball (0 : ℂ) (diskMaxModulus f r)`
for every `r ∈ Set.Ioo 0 1`. -/
theorem image_ball_subset_ball_diskMaxModulus {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    f '' Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) (diskMaxModulus f r) := by
  rintro _ ⟨z, hz, rfl⟩
  have hdiff_r : DifferentiableOn ℂ f (Metric.ball 0 r) :=
    hf.mono (Metric.ball_subset_ball hr.2.le)
  have hle_M : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖f w‖ ≤ diskMaxModulus f r := fun w hw ↦
    (norm_le_circleMaxNorm_of_mem_closedBall
      (hf.continuousOn.mono (Metric.closedBall_subset_ball hr.2)) hdiff_r
      (Metric.ball_subset_closedBall hw)).trans_eq (diskMaxModulus_def f r).symm
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (hle_M z hz) fun heq ↦ ?_
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) r).isPreconnected isOpen_ball hdiff_r hz
    fun w hw ↦ (hle_M w hw).trans_eq heq.symm
  have hr2_mem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hr.1).le]
    exact half_lt_self hr.1
  have hzero : ((r / 2 : ℝ) : ℂ) = 0 := hinj (Metric.ball_subset_ball hr.2.le hr2_mem)
    (mem_ball_self one_pos) ((hconst hr2_mem).trans (hconst (mem_ball_self hr.1)).symm)
  exact (half_pos hr.1).ne' (by exact_mod_cast hzero)

end Complex

