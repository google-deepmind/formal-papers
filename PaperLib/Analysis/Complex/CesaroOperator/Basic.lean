/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Cesàro-Like Integral Operators on the Open Unit Disc

This module develops the foundational analytic theory of generalized Cesàro-like integral
operators acting on holomorphic functions on the open unit disc `Metric.ball (0 : ℂ) 1`:
$$
  (\mathcal{C}_\mu f)(z) = \int_{[0, 1)} \frac{f(tz)}{1 - tz} \, d\mu(t),
$$
where $\mu$ is a finite Borel measure on $\mathbb{R}$, together with the power moments
$\mu_n = \int_{[0, 1)} t^n \, d\mu(t)$ and Minkowski's integral inequality for circular radial
$L^s$ means.

## Main declarations

1. **Power moments on $[0, 1)$ (`MeasureTheory`)**:
   - `MeasureTheory.measureMoment`, `MeasureTheory.measureMoment_def`,
     `MeasureTheory.measureMoment_zero`, `MeasureTheory.measureMoment_nonneg`,
     `MeasureTheory.measureMoment_antitone`, `MeasureTheory.measureMoment_le_measure_real`,
     `MeasureTheory.measureMoment_volume_Ico`.
2. **Cesàro-like kernel and integral operator (`Complex`)**:
   - `Complex.cesaroLikeKernel`, `Complex.cesaroLikeKernel_def`, `Complex.cesaroLikeOp`,
     `Complex.cesaroLikeOp_def`, `Complex.cesaroLikeOp_apply_of_mem`,
     `Complex.cesaroLikeOp_apply_of_notMem`, `Complex.cesaroLikeOp_zero_apply`,
     `Complex.cesaroLikeOp_add`, `Complex.cesaroLikeOp_smul`.
3. **Holomorphicity under the integral sign (`Complex`)**:
   - `Complex.hasDerivAt_cesaroLikeOp`, `Complex.differentiableOn_cesaroLikeOp`,
     `Complex.deriv_cesaroLikeOp_eq_integral`.
4. **Taylor power-series representation (`Complex`)**:
   - `Complex.hasSum_cesaroLikeOp_taylor`.
5. **Minkowski integral inequality for circle radial means (`Complex`)**:
   - `Complex.radialMean_integral_le_integral_radialMean`.

## References

* Fangmei Sun, Fangqin Ye, Liuchang Zhou, *A Cesàro-like operator from Besov spaces to some
  spaces of analytic functions*, arXiv:2305.02717 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Section 1: Power Moments of Borel Measures on $[0, 1)$ -/

namespace MeasureTheory

/-- The $n$-th power moment $\int_{[0, 1)} t^n \, d\mu(t)$ of a measure $\mu$ on $\mathbb{R}$. -/
noncomputable def measureMoment (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ t in Set.Ico (0 : ℝ) 1, t ^ n ∂μ

/-- Definitional formula for `MeasureTheory.measureMoment`. -/
theorem measureMoment_def (μ : Measure ℝ) (n : ℕ) :
    measureMoment μ n = ∫ t in Set.Ico (0 : ℝ) 1, t ^ n ∂μ := rfl

/-- The zeroth power moment equals `μ.real (Set.Ico 0 1)`. -/
@[simp]
theorem measureMoment_zero (μ : Measure ℝ) :
    measureMoment μ 0 = μ.real (Set.Ico 0 1) := by
  simp [measureMoment_def]

/-- Nonnegativity of `MeasureTheory.measureMoment`. -/
theorem measureMoment_nonneg (μ : Measure ℝ) (n : ℕ) : 0 ≤ measureMoment μ n := by
  rw [measureMoment_def]
  exact setIntegral_nonneg measurableSet_Ico fun t ht ↦ pow_nonneg ht.1 n

/-- Monotonicity of `MeasureTheory.measureMoment`: `m ≤ n` implies `μ_n ≤ μ_m` for any finite
measure `μ`. -/
theorem measureMoment_antitone (μ : Measure ℝ) [IsFiniteMeasure μ] {m n : ℕ} (hmn : m ≤ n) :
    measureMoment μ n ≤ measureMoment μ m := by
  rw [measureMoment_def, measureMoment_def]
  have hint : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ k) (Set.Ico (0 : ℝ) 1) μ := fun k ↦
    ((continuous_pow k).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ico_subset_Icc_self
  exact setIntegral_mono_on (hint n) (hint m) measurableSet_Ico fun t ht ↦
    pow_le_pow_of_le_one ht.1 ht.2.le hmn

/-- Every power moment of a finite measure `μ` is bounded above by `μ.real (Set.Ico 0 1)`. -/
theorem measureMoment_le_measure_real (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    measureMoment μ n ≤ μ.real (Set.Ico 0 1) := by
  simpa using measureMoment_antitone μ (Nat.zero_le n)

/-- The $n$-th moment of Lebesgue measure restricted to `[0, 1)` equals `1 / (n + 1)`. -/
theorem measureMoment_volume_Ico (n : ℕ) :
    measureMoment (volume.restrict (Set.Ico (0 : ℝ) 1)) n = 1 / ((n : ℝ) + 1) := by
  rw [measureMoment_def, Measure.restrict_restrict measurableSet_Ico, Set.inter_self,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

end MeasureTheory

/-! ### Section 2: Generalized Cesàro-Like Integral Operators -/

namespace Complex

/-- The Cesàro-like integral kernel $t \mapsto f(tz)/(1 - tz)$. -/
noncomputable def cesaroLikeKernel (f : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  f ((t : ℂ) * z) / (1 - (t : ℂ) * z)

/-- Definitional formula for `Complex.cesaroLikeKernel`. -/
theorem cesaroLikeKernel_def (f : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    cesaroLikeKernel f t z = f ((t : ℂ) * z) / (1 - (t : ℂ) * z) := rfl

/-- The generalized Cesàro-like integral operator
$(\mathcal{C}_\mu f)(z) = \int_{[0, 1)} \frac{f(tz)}{1 - tz} \, d\mu(t)$ on `Metric.ball (0 : ℂ) 1`,
extended by `0` outside the open unit disc. -/
noncomputable def cesaroLikeOp (μ : MeasureTheory.Measure ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ Metric.ball (0 : ℂ) 1 then
    ∫ t in Set.Ico (0 : ℝ) 1, cesaroLikeKernel f t z ∂μ
  else 0

/-- Definitional formula for `Complex.cesaroLikeOp`. -/
theorem cesaroLikeOp_def (μ : MeasureTheory.Measure ℝ) (f : ℂ → ℂ) (z : ℂ) :
    cesaroLikeOp μ f z =
      (Metric.ball (0 : ℂ) 1).indicator
        (fun w ↦ ∫ t in Set.Ico (0 : ℝ) 1, cesaroLikeKernel f t w ∂μ) z := by
  classical
  unfold cesaroLikeOp
  simp [Set.indicator]

/-- Evaluation of `Complex.cesaroLikeOp` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem cesaroLikeOp_apply_of_mem (μ : MeasureTheory.Measure ℝ) (f : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cesaroLikeOp μ f z = ∫ t in Set.Ico (0 : ℝ) 1, cesaroLikeKernel f t z ∂μ := by
  simp [cesaroLikeOp_def, hz]

/-- Evaluation of `Complex.cesaroLikeOp` outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem cesaroLikeOp_apply_of_notMem (μ : MeasureTheory.Measure ℝ) (f : ℂ → ℂ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    cesaroLikeOp μ f z = 0 := by
  simp [cesaroLikeOp_def, hz]

/-- Evaluation of `Complex.cesaroLikeOp` at the origin `z = 0`. -/
theorem cesaroLikeOp_zero_apply (μ : MeasureTheory.Measure ℝ) (f : ℂ → ℂ) :
    cesaroLikeOp μ f 0 = (MeasureTheory.measureMoment μ 0 : ℂ) * f 0 := by
  rw [cesaroLikeOp_apply_of_mem μ f (mem_ball_self zero_lt_one)]
  have hker : ∀ t : ℝ, cesaroLikeKernel f t 0 = f 0 := fun t ↦ by
    simp [cesaroLikeKernel_def]
  simp_rw [hker]
  rw [setIntegral_const, MeasureTheory.measureMoment_zero, Complex.real_smul]

private lemma integrableOn_cesaroLikeKernel {μ : MeasureTheory.Measure ℝ} [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    IntegrableOn (fun t : ℝ ↦ cesaroLikeKernel f t z) (Set.Ico (0 : ℝ) 1) μ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hmap : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := hz1
  have hcont : ContinuousOn (fun t : ℝ ↦ cesaroLikeKernel f t z) (Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.div
      (hf.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap)
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
    intro t ht hsub
    have hw : ‖(t : ℂ) * z‖ < 1 := mem_ball_zero_iff.mp (hmap t ht)
    have hnorm : ‖(1 : ℂ)‖ = ‖(t : ℂ) * z‖ := congrArg norm (sub_eq_zero.mp hsub)
    rw [norm_one] at hnorm
    linarith
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self

/-- Additivity of `Complex.cesaroLikeOp` on functions holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem cesaroLikeOp_add (μ : MeasureTheory.Measure ℝ) [IsFiniteMeasure μ]
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (z : ℂ) :
    cesaroLikeOp μ (f + g) z = cesaroLikeOp μ f z + cesaroLikeOp μ g z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · simp only [cesaroLikeOp_apply_of_mem _ _ hz]
    have hker : ∀ t : ℝ,
        cesaroLikeKernel (f + g) t z = cesaroLikeKernel f t z + cesaroLikeKernel g t z := fun t ↦ by
      simp [cesaroLikeKernel_def, add_div]
    simp_rw [hker]
    exact integral_add (integrableOn_cesaroLikeKernel hf hz) (integrableOn_cesaroLikeKernel hg hz)
  · simp [cesaroLikeOp_apply_of_notMem _ _ hz]

/-- Complex scalar homogeneity of `Complex.cesaroLikeOp`. -/
theorem cesaroLikeOp_smul (μ : MeasureTheory.Measure ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    cesaroLikeOp μ (c • f) z = c * cesaroLikeOp μ f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · simp only [cesaroLikeOp_apply_of_mem _ _ hz]
    have hker : ∀ t : ℝ, cesaroLikeKernel (c • f) t z = c * cesaroLikeKernel f t z := fun t ↦ by
      simp [cesaroLikeKernel_def, mul_div_assoc]
    simp_rw [hker]
    exact integral_const_mul c _
  · simp [cesaroLikeOp_apply_of_notMem _ _ hz]

/-! ### Section 3: Holomorphicity and Differentiation Under the Integral Sign -/

private lemma cesaroLikeKernel_hasDerivAt {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun u : ℂ ↦ cesaroLikeKernel f t u)
      (((t : ℂ) * deriv f ((t : ℂ) * w)) / (1 - (t : ℂ) * w) +
        ((t : ℂ) * f ((t : ℂ) * w)) / (1 - (t : ℂ) * w) ^ 2) w := by
  have htw_mem : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
      _ = ‖w‖ := one_mul _
      _ < 1 := mem_ball_zero_iff.mp hw
  have h1 : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u) (t : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (t : ℂ)
  have hf_at : HasDerivAt f (deriv f ((t : ℂ) * w)) ((t : ℂ) * w) :=
    (hf.differentiableAt (Metric.isOpen_ball.mem_nhds htw_mem)).hasDerivAt
  have hnum : HasDerivAt (fun u : ℂ ↦ f ((t : ℂ) * u))
      (deriv f ((t : ℂ) * w) * (t : ℂ)) w := hf_at.comp w h1
  have hden : HasDerivAt (fun u : ℂ ↦ 1 - (t : ℂ) * u) (-(t : ℂ)) w := by
    simpa using h1.const_sub (1 : ℂ)
  have hden_ne : 1 - (t : ℂ) * w ≠ 0 := by
    intro hzero
    have hnorm : ‖(1 : ℂ)‖ = ‖(t : ℂ) * w‖ := congrArg norm (sub_eq_zero.mp hzero)
    rw [norm_one] at hnorm
    linarith [mem_ball_zero_iff.mp htw_mem]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  field_simp [hden_ne]
  ring

/-- Complex derivative of `Complex.cesaroLikeOp μ f` at `z ∈ Metric.ball (0 : ℂ) 1` obtained by
differentiating under the integral sign. -/
theorem hasDerivAt_cesaroLikeOp {μ : MeasureTheory.Measure ℝ} [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (cesaroLikeOp μ f)
      ((∫ t in Set.Ico (0 : ℝ) 1,
          ((t : ℂ) * deriv f ((t : ℂ) * z)) / (1 - (t : ℂ) * z) ∂μ) +
        (∫ t in Set.Ico (0 : ℝ) 1,
          ((t : ℂ) * f ((t : ℂ) * z)) / (1 - (t : ℂ) * z) ^ 2 ∂μ)) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set r₀ : ℝ := (‖z‖ + 1) / 2
  have hzr₀ : ‖z‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀1 : r₀ < 1 := by dsimp [r₀]; linarith
  set δ : ℝ := r₀ - ‖z‖
  have hδ : 0 < δ := sub_pos.mpr hzr₀
  have hball_sub : Metric.ball z δ ⊆ Metric.closedBall (0 : ℂ) r₀ := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ δ + ‖z‖ := by linarith [mem_ball_iff_norm.mp hw]
      _ = r₀ := sub_add_cancel r₀ ‖z‖
  have hclosed_sub : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr₀1
  have hderiv_diff : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) 1) :=
    hf.deriv Metric.isOpen_ball
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) r₀).bddAbove_image
    (hf.continuousOn.mono hclosed_sub).norm
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) r₀).bddAbove_image
    (hderiv_diff.continuousOn.mono hclosed_sub).norm
  set C₀ : ℝ := max M₀ 0
  set C₁ : ℝ := max M₁ 0
  set B : ℝ := C₁ / (1 - r₀) + C₀ / (1 - r₀) ^ 2
  let ν : MeasureTheory.Measure ℝ := μ.restrict (Set.Ico (0 : ℝ) 1)
  let F : ℂ → ℝ → ℂ := fun w t ↦ cesaroLikeKernel f t w
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    ((t : ℂ) * deriv f ((t : ℂ) * w)) / (1 - (t : ℂ) * w) +
      ((t : ℂ) * f ((t : ℂ) * w)) / (1 - (t : ℂ) * w) ^ 2
  have hF_meas : ∀ w ∈ Metric.ball z δ, AEStronglyMeasurable (F w) ν := fun w hw ↦
    (integrableOn_cesaroLikeKernel hf (hclosed_sub (hball_sub hw))).aestronglyMeasurable
  have htw_closed : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Metric.ball z δ,
      (t : ℂ) * w ∈ Metric.closedBall (0 : ℂ) r₀ := fun t ht w hw ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖w‖ ≤ 1 * r₀ :=
          mul_le_mul ht.2 (mem_closedBall_zero_iff.mp (hball_sub hw)) (norm_nonneg w) zero_le_one
      _ = r₀ := one_mul r₀
  have hden_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Metric.ball z δ,
      1 - r₀ ≤ ‖1 - (t : ℂ) * w‖ := fun t ht w hw ↦ by
    calc 1 - r₀ ≤ ‖(1 : ℂ)‖ - ‖(t : ℂ) * w‖ := by
          rw [norm_one]
          exact sub_le_sub_left (mem_closedBall_zero_iff.mp (htw_closed t ht w hw)) 1
      _ ≤ ‖1 - (t : ℂ) * w‖ := norm_sub_norm_le _ _
  have hF'_cont : ContinuousOn (F' z) (Set.Icc (0 : ℝ) 1) := by
    have hmap : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
      fun t ht ↦ hclosed_sub (htw_closed t ht z (mem_ball_self hδ))
    have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - (t : ℂ) * z ≠ 0 := fun t ht hzero ↦ by
      have hpos : 0 < 1 - r₀ := sub_pos.mpr hr₀1
      have hle := hden_ge t ht z (mem_ball_self hδ)
      rw [hzero, _root_.norm_zero] at hle
      linarith
    refine ContinuousOn.add
      (ContinuousOn.div
        ((Complex.continuous_ofReal.continuousOn).mul
          (hderiv_diff.continuousOn.comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap))
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        hden_ne)
      (ContinuousOn.div
        ((Complex.continuous_ofReal.continuousOn).mul
          (hf.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap))
        ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 (hden_ne t ht))
  have hF'_meas : AEStronglyMeasurable (F' z) ν :=
    (hF'_cont.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico
  have h_bound : ∀ᵐ t ∂ν, ∀ w ∈ Metric.ball z δ, ‖F' w t‖ ≤ B := by
    dsimp only [ν]
    rw [ae_restrict_iff' measurableSet_Ico]
    refine Filter.Eventually.of_forall fun t ht w hw ↦ ?_
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have htw := htw_closed t ht_icc w hw
    have hd1 : 0 < 1 - r₀ := sub_pos.mpr hr₀1
    have hd_le := hden_ge t ht_icc w hw
    have hnorm_t : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2.le
    have hterm1 : ‖((t : ℂ) * deriv f ((t : ℂ) * w)) / (1 - (t : ℂ) * w)‖ ≤ C₁ / (1 - r₀) := by
      rw [norm_div, norm_mul]
      calc ‖(t : ℂ)‖ * ‖deriv f ((t : ℂ) * w)‖ / ‖1 - (t : ℂ) * w‖
          ≤ (1 * C₁) / (1 - r₀) := div_le_div₀ (by positivity)
            (mul_le_mul hnorm_t ((hM₁ ⟨_, htw, rfl⟩).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one) hd1 hd_le
        _ = C₁ / (1 - r₀) := by rw [one_mul]
    have hterm2 : ‖((t : ℂ) * f ((t : ℂ) * w)) / (1 - (t : ℂ) * w) ^ 2‖ ≤ C₀ / (1 - r₀) ^ 2 := by
      rw [norm_div, norm_mul, norm_pow]
      calc ‖(t : ℂ)‖ * ‖f ((t : ℂ) * w)‖ / ‖1 - (t : ℂ) * w‖ ^ 2
          ≤ (1 * C₀) / (1 - r₀) ^ 2 := div_le_div₀ (by positivity)
            (mul_le_mul hnorm_t ((hM₀ ⟨_, htw, rfl⟩).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one) (sq_pos_of_pos hd1)
            (pow_le_pow_left₀ hd1.le hd_le 2)
        _ = C₀ / (1 - r₀) ^ 2 := by rw [one_mul]
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have h_diff : ∀ᵐ t ∂ν, ∀ w ∈ Metric.ball z δ, HasDerivAt (F · t) (F' w t) w := by
    dsimp only [ν]
    rw [ae_restrict_iff' measurableSet_Ico]
    exact Filter.Eventually.of_forall fun t ht w hw ↦
      cesaroLikeKernel_hasDerivAt hf (Set.Ico_subset_Icc_self ht) (hclosed_sub (hball_sub hw))
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ) hF_meas)
    (integrableOn_cesaroLikeKernel hf hz)
    hF'_meas
    h_bound
    (integrable_const B)
    h_diff
  have hev_eq : cesaroLikeOp μ f =ᶠ[𝓝 z] fun w : ℂ ↦ ∫ t, F w t ∂ν := by
    filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
    exact cesaroLikeOp_apply_of_mem μ f (hclosed_sub (hball_sub hw))
  have hint_split : ∫ t, F' z t ∂ν =
      (∫ t in Set.Ico (0 : ℝ) 1,
        ((t : ℂ) * deriv f ((t : ℂ) * z)) / (1 - (t : ℂ) * z) ∂μ) +
      (∫ t in Set.Ico (0 : ℝ) 1,
        ((t : ℂ) * f ((t : ℂ) * z)) / (1 - (t : ℂ) * z) ^ 2 ∂μ) := by
    have hcont1 : ContinuousOn (fun t : ℝ ↦
        ((t : ℂ) * deriv f ((t : ℂ) * z)) / (1 - (t : ℂ) * z)) (Set.Icc (0 : ℝ) 1) := by
      have hmap : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
        fun t ht ↦ hclosed_sub (htw_closed t ht z (mem_ball_self hδ))
      refine ContinuousOn.div
        ((Complex.continuous_ofReal.continuousOn).mul
          (hderiv_diff.continuousOn.comp
            (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap))
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
      intro t ht hzero
      have hpos : 0 < 1 - r₀ := sub_pos.mpr hr₀1
      have hle := hden_ge t ht z (mem_ball_self hδ)
      rw [hzero, _root_.norm_zero] at hle
      linarith
    have hcont2 : ContinuousOn (fun t : ℝ ↦
        ((t : ℂ) * f ((t : ℂ) * z)) / (1 - (t : ℂ) * z) ^ 2) (Set.Icc (0 : ℝ) 1) := by
      have hmap : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
        fun t ht ↦ hclosed_sub (htw_closed t ht z (mem_ball_self hδ))
      refine ContinuousOn.div
        ((Complex.continuous_ofReal.continuousOn).mul
          (hf.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap))
        ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow 2).continuousOn
        ?_
      intro t ht hzero
      have hpos : 0 < 1 - r₀ := sub_pos.mpr hr₀1
      have hle := hden_ge t ht z (mem_ball_self hδ)
      rw [pow_eq_zero_iff two_ne_zero] at hzero
      rw [hzero, _root_.norm_zero] at hle
      linarith
    exact integral_add
      ((hcont1.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
      ((hcont2.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
  rw [← hint_split]
  exact hderiv.congr_of_eventuallyEq hev_eq

/-- For any finite measure `μ` on `ℝ` and any holomorphic `f` on `Metric.ball (0 : ℂ) 1`,
`Complex.cesaroLikeOp μ f` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_cesaroLikeOp {μ : MeasureTheory.Measure ℝ} [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (cesaroLikeOp μ f) (Metric.ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_cesaroLikeOp hf hz).differentiableAt.differentiableWithinAt

/-- Derivative formula for `Complex.cesaroLikeOp μ f` at `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem deriv_cesaroLikeOp_eq_integral {μ : MeasureTheory.Measure ℝ} [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (cesaroLikeOp μ f) z =
      (∫ t in Set.Ico (0 : ℝ) 1,
        ((t : ℂ) * deriv f ((t : ℂ) * z)) / (1 - (t : ℂ) * z) ∂μ) +
      (∫ t in Set.Ico (0 : ℝ) 1,
        ((t : ℂ) * f ((t : ℂ) * z)) / (1 - (t : ℂ) * z) ^ 2 ∂μ) :=
  (hasDerivAt_cesaroLikeOp hf hz).deriv

/-! ### Section 4: Taylor Power-Series Expansion -/

private lemma summable_taylorCoeff_norm_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * ‖z‖ ^ k) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set r : ℝ := (‖z‖ + 1) / 2
  have hzr : ‖z‖ ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) (by dsimp [r]; linarith)
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr1
  have hsum_r : Summable (fun k : ℕ ↦
      (iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * (r : ℂ) ^ k) :=
    (Complex.hasSum_taylorSeries_on_ball hf hr_mem).summable.congr fun k ↦ by
      rw [sub_zero, smul_eq_mul, div_eq_mul_inv]; ring
  have hnorm_r : Summable (fun k : ℕ ↦
      ‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * r ^ k) := by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hsum_r.norm
  exact hnorm_r.of_nonneg_of_le
    (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) k))
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr k) (norm_nonneg _))

private lemma hasSum_cesaroLikeKernel_taylor {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      ((∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * z ^ n) *
        (t : ℂ) ^ n) (cesaroLikeKernel f t z) := by
  let w : ℂ := (t : ℂ) * z
  have hw_lt : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := mem_ball_zero_iff.mp hz
  have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_lt
  have hsum1 : HasSum (fun k : ℕ ↦ (iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * w ^ k) (f w) :=
    (Complex.hasSum_taylorSeries_on_ball hf hw_mem).congr_fun fun k ↦ by
      rw [sub_zero, smul_eq_mul, div_eq_mul_inv]; ring
  have hsum2 : HasSum (fun m : ℕ ↦ w ^ m) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw_lt
  have hnorm1 : Summable (fun k : ℕ ↦ ‖(iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * w ^ k‖) := by
    have hle : ∀ k : ℕ, ‖(iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * w ^ k‖ ≤
        ‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * ‖z‖ ^ k := fun k ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg w) (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)
            _ = ‖z‖ := one_mul _) k) (norm_nonneg _)
    exact (summable_taylorCoeff_norm_mul_pow hf hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hnorm2 : Summable (fun m : ℕ ↦ ‖w ^ m‖) := by
    simp_rw [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg w) hw_lt
  have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
  rw [hsum1.tsum_eq, hsum2.tsum_eq, ← div_eq_mul_inv] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * w ^ k) * w ^ (n - k) =
        (iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * (z ^ n * (t : ℂ) ^ n) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc ((iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * w ^ k) * w ^ (n - k)
        = (iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * (w ^ k * w ^ (n - k)) := by ring
      _ = (iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * w ^ (k + (n - k)) := by rw [← pow_add]
      _ = (iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * w ^ n := by rw [Nat.add_sub_of_le hkn]
      _ = (iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) * (z ^ n * (t : ℂ) ^ n) := by
          dsimp [w]; rw [mul_pow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  ring

/-- **Power-series expansion of `Complex.cesaroLikeOp`**: for any finite measure `μ` on `ℝ`, any
holomorphic `f` on `Metric.ball (0 : ℂ) 1`, and any `z ∈ Metric.ball (0 : ℂ) 1`,
`cesaroLikeOp μ f z` is the sum of `μ_n * (∑_{k=0}^n f^{(k)}(0)/k!) * z^n`. -/
theorem hasSum_cesaroLikeOp_taylor {μ : MeasureTheory.Measure ℝ} [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      ((MeasureTheory.measureMoment μ n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (iteratedDeriv k f 0 / (Nat.factorial k : ℂ))) * z ^ n)
      (cesaroLikeOp μ f z) := by
  let b : ℕ → ℂ := fun n ↦
    ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 / (Nat.factorial k : ℂ)
  let ν : MeasureTheory.Measure ℝ := μ.restrict (Set.Ico (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun n t ↦ (b n * z ^ n) * (t : ℂ) ^ n
  have hF_int : ∀ n : ℕ, Integrable (F n) ν := fun n ↦
    (((continuous_const.mul ((Complex.continuous_ofReal).pow n)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
  have hsum_coeff : Summable (fun n : ℕ ↦ ‖b n‖ * ‖z‖ ^ n) := by
    have h1 : Summable (fun k : ℕ ↦ ‖‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * ‖z‖ ^ k‖) := by
      simpa [Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) _))] using
        summable_taylorCoeff_norm_mul_pow hf hz
    have h2 : Summable (fun m : ℕ ↦ ‖‖z‖ ^ m‖) := by
      simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)] using
        summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)
    have hcauchy := (summable_norm_sum_mul_range_of_summable_norm h1 h2).of_norm
    have hcauchy' : Summable (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), ‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖) * ‖z‖ ^ n) := by
      refine hcauchy.congr fun n ↦ ?_
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * ‖z‖ ^ k) * ‖z‖ ^ (n - k) =
            ‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * ‖z‖ ^ n := fun k hk ↦ by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc (‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * ‖z‖ ^ k) * ‖z‖ ^ (n - k)
            = ‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * (‖z‖ ^ k * ‖z‖ ^ (n - k)) := by ring
          _ = ‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * ‖z‖ ^ (k + (n - k)) := by
              rw [← pow_add]
          _ = ‖iteratedDeriv k f 0 / (Nat.factorial k : ℂ)‖ * ‖z‖ ^ n := by
              rw [Nat.add_sub_of_le hkn]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    exact hcauchy'.of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) n))
      (fun n ↦ mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (norm_nonneg z) n))
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂ν) := by
    refine (hsum_coeff.mul_left (ν.real Set.univ)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hle : ∀ᵐ t ∂ν, ‖F n t‖ ≤ ‖b n‖ * ‖z‖ ^ n := by
      dsimp only [ν]
      rw [ae_restrict_iff' measurableSet_Ico]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      dsimp [F]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc ‖b n‖ * ‖z‖ ^ n * t ^ n ≤ (‖b n‖ * ‖z‖ ^ n) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1 ht.2.le)
              (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) n))
        _ = ‖b n‖ * ‖z‖ ^ n := mul_one _
    calc ∫ t, ‖F n t‖ ∂ν ≤ ∫ _ : ℝ, (‖b n‖ * ‖z‖ ^ n) ∂ν :=
          integral_mono_ae (hF_int n).norm (integrable_const _) hle
      _ = ν.real Set.univ * (‖b n‖ * ‖z‖ ^ n) := by simp [smul_eq_mul]
  have hdom := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq : (∫ t, ∑' n : ℕ, F n t ∂ν) = cesaroLikeOp μ f z := by
    rw [cesaroLikeOp_apply_of_mem μ f hz]
    refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
    exact (hasSum_cesaroLikeKernel_taylor hf hz ht).tsum_eq
  rw [htsum_eq] at hdom
  refine hdom.congr_fun fun n ↦ ?_
  have hint_n : ∫ t, F n t ∂ν =
      ((MeasureTheory.measureMoment μ n : ℂ) * b n) * z ^ n := by
    dsimp [F, ν]
    rw [integral_const_mul]
    have hmom : ∫ t in Set.Ico (0 : ℝ) 1, ((t : ℂ) ^ n) ∂μ =
        (MeasureTheory.measureMoment μ n : ℂ) := by
      simpa [MeasureTheory.measureMoment_def, Complex.ofReal_pow] using
        (integral_ofReal (𝕜 := ℂ) (μ := μ.restrict (Set.Ico (0 : ℝ) 1)) (f := fun t : ℝ ↦ t ^ n))
    rw [hmom]
    ring
  exact hint_n.symm

/-! ### Section 5: Minkowski Integral Inequality for Circle Radial Means -/

private lemma radialSlice_continuousOn {r : ℝ} (hr0 : 0 ≤ r) {K : ℝ × ℂ → ℂ}
    (hK : ContinuousOn K (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) r)) :
    ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦
        K (p.1, (r : ℂ) * PolydiscHardyCore.circleChar p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  refine hK.comp (continuous_fst.prodMk (continuous_const.mul
      (PolydiscHardyCore.continuous_circleChar.comp continuous_snd))).continuousOn ?_
  rintro ⟨t, θ⟩ ⟨ht, _⟩
  refine ⟨ht, ?_⟩
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]

private lemma integrable_radialSlice_prod {μ : MeasureTheory.Measure ℝ} [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) {K : ℝ × ℂ → ℂ}
    (hK : ContinuousOn K (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) r)) :
    Integrable (fun p : ℝ × AddCircle (1 : ℝ) ↦
        ‖K (p.1, (r : ℂ) * PolydiscHardyCore.circleChar p.2)‖)
      ((μ.restrict (Set.Ico (0 : ℝ) 1)).prod PolydiscHardyCore.unitCircleMeasure) := by
  let σ : MeasureTheory.Measure (AddCircle (1 : ℝ)) := PolydiscHardyCore.unitCircleMeasure
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image (radialSlice_continuousOn hr0 hK).norm
  have hset : MeasurableSet (Set.Ico (0 : ℝ) 1 ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
    measurableSet_Ico.prod MeasurableSet.univ
  have hmeas : AEStronglyMeasurable (fun p : ℝ × AddCircle (1 : ℝ) ↦
      ‖K (p.1, (r : ℂ) * PolydiscHardyCore.circleChar p.2)‖)
      ((μ.restrict (Set.Ico (0 : ℝ) 1)).prod σ) := by
    have h1 := ((radialSlice_continuousOn hr0 hK).norm.mono
      (Set.prod_mono_left Set.Ico_subset_Icc_self)).aestronglyMeasurable (μ := μ.prod σ) hset
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
  refine Integrable.mono' (integrable_const (max M 0)) hmeas ?_
  have hae : ∀ᵐ p ∂((μ.prod σ).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ)),
      ‖‖K (p.1, (r : ℂ) * PolydiscHardyCore.circleChar p.2)‖‖ ≤ max M 0 := by
    rw [ae_restrict_iff' hset]
    refine Filter.Eventually.of_forall fun p hp ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hM ⟨p, ⟨Set.Ico_subset_Icc_self hp.1, hp.2⟩, rfl⟩).trans (le_max_left _ _)
  dsimp only [σ] at hae
  rwa [← Measure.prod_restrict, Measure.restrict_univ] at hae

/-- **Minkowski integral inequality for circle radial means**: for `1 ≤ s`, any finite measure
`μ` on `ℝ`, `0 ≤ r < 1`, and any jointly continuous kernel `K` on `[0, 1] × closedBall 0 r`,
the radial $L^s$ mean of $z \mapsto \int_{[0, 1)} K(t, z) \, d\mu(t)$ is bounded by the
$\mu$-integral over $[0, 1)$ of the radial $L^s$ means of $z \mapsto K(t, z)$. -/
theorem radialMean_integral_le_integral_radialMean {s : ℝ} (hs : 1 ≤ s)
    {μ : MeasureTheory.Measure ℝ} [IsFiniteMeasure μ] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {K : ℝ × ℂ → ℂ}
    (hK : ContinuousOn K (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) r)) :
    (DiskHardySpace.radialMean s
        (fun z ↦ ∫ t in Set.Ico (0 : ℝ) 1, K (t, z) ∂μ) r) ^ (1 / s) ≤
      ∫ t in Set.Ico (0 : ℝ) 1,
        (DiskHardySpace.radialMean s (fun z ↦ K (t, z)) r) ^ (1 / s) ∂μ := by
  have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr0, hr1⟩
  let σ : MeasureTheory.Measure (AddCircle (1 : ℝ)) := PolydiscHardyCore.unitCircleMeasure
  let ν : MeasureTheory.Measure ℝ := μ.restrict (Set.Ico (0 : ℝ) 1)
  let g : ℝ → AddCircle (1 : ℝ) → ℂ := fun t θ ↦
    K (t, (r : ℂ) * PolydiscHardyCore.circleChar θ)
  let H : AddCircle (1 : ℝ) → ℂ := fun θ ↦ ∫ t, g t θ ∂ν
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image (radialSlice_continuousOn hr_mem.1 hK).norm
  let C : ℝ := max M 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hg_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : AddCircle (1 : ℝ), ‖g t θ‖ ≤ C :=
    fun t ht θ ↦ (hM ⟨(t, θ), ⟨ht, Set.mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  have hg_int_t : ∀ θ : AddCircle (1 : ℝ), Integrable (fun t : ℝ ↦ g t θ) ν := fun θ ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ g t θ) (Set.Icc (0 : ℝ) 1) :=
      (radialSlice_continuousOn hr0 hK).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, Set.mem_univ _⟩
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ico_subset_Icc_self
  have hH_cont : Continuous H := by
    refine continuous_of_dominated (fun θ ↦ (hg_int_t θ).aestronglyMeasurable) ?_
      (integrable_const C) ?_
    · intro θ
      dsimp only [ν]
      rw [ae_restrict_iff' measurableSet_Ico]
      exact Filter.Eventually.of_forall fun t ht ↦ hg_bound t (Set.Ico_subset_Icc_self ht) θ
    · dsimp only [ν]
      rw [ae_restrict_iff' measurableSet_Ico]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      exact (radialSlice_continuousOn hr0 hK).comp_continuous
        (continuous_const.prodMk continuous_id)
        fun θ ↦ ⟨Set.Ico_subset_Icc_self ht, Set.mem_univ _⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  set I : ℝ := DiskHardySpace.radialMean s (fun z ↦ ∫ t in Set.Ico (0 : ℝ) 1, K (t, z) ∂μ) r
  have hI_eq : I = ∫ θ, ‖H θ‖ ^ s ∂σ := by
    dsimp only [I]
    rw [DiskHardySpace.radialMean_def]
  have hI_nonneg : 0 ≤ I := DiskHardySpace.radialMean_nonneg s _ r
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hI_pos
  · rw [← hI0, Real.zero_rpow (by positivity)]
    exact setIntegral_nonneg measurableSet_Ico fun t _ ↦
      Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg s _ r) _
  · rcases eq_or_lt_of_le hs with rfl | hs1
    · simp only [div_self one_ne_zero, Real.rpow_one] at hI_eq ⊢
      rw [hI_eq]
      have h1 : ∫ θ, ‖H θ‖ ∂σ ≤ ∫ θ, (∫ t, ‖g t θ‖ ∂ν) ∂σ := by
        refine integral_mono
          (hH_cont.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
          fun θ ↦ norm_integral_le_integral_norm _
        exact (integrable_radialSlice_prod hr0 hK).integral_prod_right
      have h2 : ∫ θ, (∫ t, ‖g t θ‖ ∂ν) ∂σ = ∫ t, (∫ θ, ‖g t θ‖ ∂σ) ∂ν :=
        (integral_integral_swap (integrable_radialSlice_prod hr0 hK)).symm
      calc ∫ θ, ‖H θ‖ ∂σ ≤ ∫ θ, (∫ t, ‖g t θ‖ ∂ν) ∂σ := h1
        _ = ∫ t, (∫ θ, ‖g t θ‖ ∂σ) ∂ν := h2
        _ = ∫ t in Set.Ico (0 : ℝ) 1, DiskHardySpace.radialMean 1 (fun z ↦ K (t, z)) r ∂μ := by
          refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
          rw [DiskHardySpace.radialMean_def]
          simp [Real.rpow_one, g, σ]
    · set q : ℝ := s / (s - 1)
      have hsm1 : 0 < s - 1 := sub_pos.mpr hs1
      have hconj : s.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hs1, ?_⟩
        dsimp [q]
        field_simp [hs_pos.ne', hsm1.ne']
        ring
      let φ : AddCircle (1 : ℝ) → ℝ := fun θ ↦ ‖H θ‖ ^ (s - 1)
      have hφ_cont : Continuous φ := (hH_cont.norm).rpow_const fun _ ↦ Or.inr hsm1.le
      have hφ_nonneg : ∀ θ : AddCircle (1 : ℝ), 0 ≤ φ θ :=
        fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hI_split : I = ∫ θ, ‖H θ‖ * φ θ ∂σ := by
        rw [hI_eq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
        dsimp [φ]
        rw [← Real.rpow_one_add' (norm_nonneg _) (by linarith), add_sub_cancel]
      have hprod_int : Integrable (fun p : ℝ × AddCircle (1 : ℝ) ↦ ‖g p.1 p.2‖ * φ p.2)
          (ν.prod σ) := by
        obtain ⟨Mφ, hMφ⟩ := isCompact_univ.bddAbove_image hφ_cont.continuousOn
        let Cφ : ℝ := max Mφ 0
        have hmeas : AEStronglyMeasurable
            (fun p : ℝ × AddCircle (1 : ℝ) ↦ ‖g p.1 p.2‖ * φ p.2) (ν.prod σ) :=
          (integrable_radialSlice_prod hr0 hK).aestronglyMeasurable.mul
            (hφ_cont.comp continuous_snd).aestronglyMeasurable
        refine Integrable.mono' (integrable_const (C * Cφ)) hmeas ?_
        have hset : MeasurableSet (Set.Ico (0 : ℝ) 1 ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
          measurableSet_Ico.prod MeasurableSet.univ
        have hae : ∀ᵐ p ∂((μ.prod σ).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ)),
            ‖‖g p.1 p.2‖ * φ p.2‖ ≤ C * Cφ := by
          rw [ae_restrict_iff' hset]
          refine Filter.Eventually.of_forall fun p hp ↦ ?_
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hφ_nonneg p.2))]
          exact mul_le_mul (hg_bound p.1 (Set.Ico_subset_Icc_self hp.1) p.2)
            ((hMφ ⟨p.2, Set.mem_univ _, rfl⟩).trans (le_max_left _ _))
            (hφ_nonneg p.2) hC_nonneg
        dsimp only [ν]
        rwa [← Measure.prod_restrict, Measure.restrict_univ] at hae
      have hstep1 : I ≤ ∫ t, (∫ θ, ‖g t θ‖ * φ θ ∂σ) ∂ν := by
        rw [hI_split]
        have hle_θ : ∫ θ, ‖H θ‖ * φ θ ∂σ ≤ ∫ θ, (∫ t, ‖g t θ‖ * φ θ ∂ν) ∂σ := by
          refine integral_mono
            ((hH_cont.norm.mul hφ_cont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            hprod_int.integral_prod_right fun θ ↦ ?_
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (hφ_nonneg θ)
        exact hle_θ.trans (integral_integral_swap hprod_int).symm.le
      have hholder_t : ∀ t ∈ Set.Ico (0 : ℝ) 1,
          ∫ θ, ‖g t θ‖ * φ θ ∂σ ≤
            (DiskHardySpace.radialMean s (fun z ↦ K (t, z)) r) ^ (1 / s) * I ^ (1 / q) := by
        intro t ht
        have hg_t_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ g t θ) :=
          (radialSlice_continuousOn hr0 hK).comp_continuous (continuous_const.prodMk continuous_id)
            fun θ ↦ ⟨Set.Ico_subset_Icc_self ht, Set.mem_univ _⟩
        have h1_int : Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖g t θ‖ * φ θ) σ :=
          (hg_t_cont.norm.mul hφ_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h2_int : Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖g t θ‖ ^ s) σ :=
          (hg_t_cont.norm.rpow_const fun _ ↦ Or.inr hs_pos.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hH_s_int : Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖H θ‖ ^ s) σ :=
          (hH_cont.norm.rpow_const fun _ ↦ Or.inr hs_pos.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hlin := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hconj
          (ENNReal.continuous_ofReal.comp hg_t_cont.norm).aemeasurable
          (ENNReal.continuous_ofReal.comp hφ_cont).aemeasurable
        dsimp only [Pi.mul_apply, Function.comp_apply] at hlin
        have hL : ∫⁻ θ, ENNReal.ofReal (‖g t θ‖ * φ θ) ∂σ =
            ENNReal.ofReal (∫ θ, ‖g t θ‖ * φ θ ∂σ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal h1_int
            (Filter.Eventually.of_forall fun θ ↦ mul_nonneg (norm_nonneg _) (hφ_nonneg θ))]
        have hR1 : (∫⁻ θ, ENNReal.ofReal ‖g t θ‖ ^ s ∂σ) ^ (1 / s) =
            ENNReal.ofReal ((DiskHardySpace.radialMean s (fun z ↦ K (t, z)) r) ^ (1 / s)) := by
          have hrpow : ∀ θ : AddCircle (1 : ℝ),
              ENNReal.ofReal ‖g t θ‖ ^ s = ENNReal.ofReal (‖g t θ‖ ^ s) :=
            fun θ ↦ ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs_pos.le
          simp_rw [hrpow]
          rw [← ofReal_integral_eq_lintegral_ofReal h2_int
              (Filter.Eventually.of_forall fun θ ↦ Real.rpow_nonneg (norm_nonneg _) s),
            ENNReal.ofReal_rpow_of_nonneg
              (integral_nonneg fun θ ↦ Real.rpow_nonneg (norm_nonneg _) s) (by positivity)]
          rfl
        have hR2 : (∫⁻ θ, ENNReal.ofReal (φ θ) ^ q ∂σ) ^ (1 / q) =
            ENNReal.ofReal (I ^ (1 / q)) := by
          have hrpow : ∀ θ : AddCircle (1 : ℝ),
              ENNReal.ofReal (φ θ) ^ q = ENNReal.ofReal (‖H θ‖ ^ s) := fun θ ↦ by
            rw [ENNReal.ofReal_rpow_of_nonneg (hφ_nonneg θ) hconj.symm.pos.le]
            congr 1
            dsimp [φ, q]
            rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hsm1.ne']
          simp_rw [hrpow]
          rw [← ofReal_integral_eq_lintegral_ofReal hH_s_int
              (Filter.Eventually.of_forall fun θ ↦ Real.rpow_nonneg (norm_nonneg _) s),
            ← hI_eq, ENNReal.ofReal_rpow_of_nonneg hI_nonneg (by positivity)]
        have hprod_ofReal : (fun θ ↦ ENNReal.ofReal ‖g t θ‖ * ENNReal.ofReal (φ θ)) =
            fun θ ↦ ENNReal.ofReal (‖g t θ‖ * φ θ) :=
          funext fun θ ↦ (ENNReal.ofReal_mul (norm_nonneg _)).symm
        rw [hprod_ofReal, hL, hR1, hR2, ← ENNReal.ofReal_mul
          (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg s _ r) _)] at hlin
        exact (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg (Real.rpow_nonneg (DiskHardySpace.radialMean_nonneg s _ r) _)
            (Real.rpow_nonneg hI_nonneg _))).mp hlin
      have hrhs_cont : ContinuousOn (fun t : ℝ ↦
          (DiskHardySpace.radialMean s (fun z ↦ K (t, z)) r) ^ (1 / s)) (Set.Icc (0 : ℝ) 1) := by
        have hmean_cont : ContinuousOn (fun t : ℝ ↦
            DiskHardySpace.radialMean s (fun z ↦ K (t, z)) r) (Set.Icc (0 : ℝ) 1) := by
          refine continuousOn_iff_continuous_domRestrict.mpr ?_
          refine continuous_of_dominated
            (fun t : Set.Icc (0 : ℝ) 1 ↦ ?_)
            (fun t : Set.Icc (0 : ℝ) 1 ↦ Filter.Eventually.of_forall fun θ ↦ ?_)
            (integrable_const (C ^ s))
            (Filter.Eventually.of_forall fun θ ↦ ?_)
          · have hg_t_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ g t.val θ) :=
              (radialSlice_continuousOn hr0 hK).comp_continuous
                (continuous_const.prodMk continuous_id)
                fun θ ↦ ⟨t.property, Set.mem_univ _⟩
            exact (hg_t_cont.norm.rpow_const fun _ ↦ Or.inr hs_pos.le).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hg_bound t.val t.property θ) hs_pos.le
          · have hslice_θ : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ ‖g t.val θ‖) :=
              ((radialSlice_continuousOn hr0 hK).comp_continuous
                (continuous_subtypeVal.prodMk continuous_const)
                fun x ↦ ⟨x.property, Set.mem_univ _⟩).norm
            exact hslice_θ.rpow_const fun _ ↦ Or.inr hs_pos.le
        exact hmean_cont.rpow_const fun _ _ ↦ Or.inr (by positivity)
      have hstep2 : ∫ t, (∫ θ, ‖g t θ‖ * φ θ ∂σ) ∂ν ≤
          (∫ t in Set.Ico (0 : ℝ) 1,
            (DiskHardySpace.radialMean s (fun z ↦ K (t, z)) r) ^ (1 / s) ∂μ) * I ^ (1 / q) := by
        rw [← integral_mul_const]
        refine integral_mono_ae hprod_int.integral_prod_left
          (((hrhs_cont.mul continuousOn_const).integrableOn_compact
            isCompact_Icc).mono_set Set.Ico_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ico hholder_t)
      have htotal : I ≤ (∫ t in Set.Ico (0 : ℝ) 1,
          (DiskHardySpace.radialMean s (fun z ↦ K (t, z)) r) ^ (1 / s) ∂μ) * I ^ (1 / q) :=
        hstep1.trans hstep2
      have hI_pow : I = I ^ (1 / s) * I ^ (1 / q) := by
        rw [← Real.rpow_add hI_pos, one_div, one_div, hconj.inv_add_inv_eq_one, Real.rpow_one]
      conv_lhs at htotal => rw [hI_pow]
      exact le_of_mul_le_mul_right htotal (Real.rpow_pos_of_pos hI_pos _)

end Complex
