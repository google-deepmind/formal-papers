/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Strongly Log-Concave Probability Measures: Gaussian Envelope, Moments, and BV Density

This module develops foundational theory for strongly log-concave probability measures
$d\rho = f\,dx = Z^{-1} e^{-V(x)}\,dx$ on a finite-dimensional real inner product space $E$,
where the potential $V : E \to \mathbb{R}$ is $\kappa$-strongly convex
(`StrongConvexOn Set.univ κ V`) for some $\kappa > 0$.

## Main declarations

* `MeasureTheory.logConcavePartition`, `MeasureTheory.logConcaveDensity`,
  `MeasureTheory.logConcaveMeasure`: partition function $Z = \int_E e^{-V(x)}\,dx$, normalized
  density $f(x) = Z^{-1} e^{-V(x)}$, and probability measure $\rho = f\,dx$, with `_def` and
  `@[simp]` API lemmas.
* `strongConvexOn_univ_iff_convexOn_sub_norm_sq`: equivalence between `StrongConvexOn Set.univ κ V`
  and global convexity of $x \mapsto V(x) - \frac{\kappa}{2}\|x\|^2$.
* `StrongConvexOn.continuous_of_univ`, `StrongConvexOn.existsUnique_isMinOn_univ`,
  `StrongConvexOn.le_of_isMinOn_univ`: continuity, unique global minimizer $x_*$, and sharp
  quadratic growth $V(x_*) + \frac{\kappa}{2}\|x - x_*\|^2 \le V(x)$.
* `StrongConvexOn.integrable_exp_neg`, `StrongConvexOn.logConcavePartition_pos`,
  `StrongConvexOn.logConcaveDensity_pos`, `StrongConvexOn.logConcaveDensity_le_gaussian`,
  `StrongConvexOn.exists_gaussian_envelope_logConcaveDensity`,
  `StrongConvexOn.isProbabilityMeasure_logConcaveMeasure`,
  `StrongConvexOn.support_logConcaveMeasure`,
  `StrongConvexOn.logConcaveMeasure_absolutelyContinuous_volume`,
  `StrongConvexOn.volume_absolutelyContinuous_logConcaveMeasure`,
  `StrongConvexOn.hasFiniteMoment_logConcaveMeasure`,
  `StrongConvexOn.memLp_id_two_logConcaveMeasure`: Gaussian envelope, full support, mutual absolute
  continuity with volume, finite $p$-moments for all $p \ne \infty$, and $L^2$ identity membership.
* `StrongConvexOn.totalVariationOn_logConcaveDensity_le`,
  `StrongConvexOn.memBV_logConcaveDensity`: global bounded variation membership
  `TauCeti.MemBV volume ⊤ (logConcaveDensity V)` with explicit total-variation bound
  $2 d C (2\pi / \kappa)^{(d - 1)/2}$ where $C = Z^{-1} e^{-V(x_*)}$ and $d = \dim_{\mathbb{R}} E$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section StrongConvexityBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, `κ`-strong convexity of `V : E → ℝ` on `Set.univ` is equivalent
to global convexity of `x ↦ V x - (κ / 2) * ‖x‖ ^ 2`. -/
theorem strongConvexOn_univ_iff_convexOn_sub_norm_sq {κ : ℝ} {V : E → ℝ} :
    StrongConvexOn Set.univ κ V ↔ ConvexOn ℝ Set.univ (fun x ↦ V x - (κ / 2) * ‖x‖ ^ 2) :=
  strongConvexOn_iff_convex

/-- Midpoint strong-convexity inequality: for `StrongConvexOn Set.univ κ V`,
`V ((2 : ℝ)⁻¹ • (x + z)) ≤ (V x + V z) / 2 - (κ / 8) * ‖x - z‖ ^ 2`. -/
theorem StrongConvexOn.midpoint_le {κ : ℝ} {V : E → ℝ} (hV : StrongConvexOn Set.univ κ V)
    (x z : E) :
    V ((2 : ℝ)⁻¹ • (x + z)) ≤ (V x + V z) / 2 - (κ / 8) * ‖x - z‖ ^ 2 := by
  have h := hV.2 (mem_univ x) (mem_univ z)
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
  simp only [smul_eq_mul, ← smul_add] at h
  linarith

/-- Quadratic lower bound from a global minimizer: if `V : E → ℝ` is `κ`-strongly convex on
`Set.univ` and `x₀` globally minimizes `V`, then `V x₀ + (κ / 2) * ‖x - x₀‖ ^ 2 ≤ V x` for all
`x : E`. -/
theorem StrongConvexOn.le_of_isMinOn_univ {κ : ℝ} {V : E → ℝ}
    (hV : StrongConvexOn Set.univ κ V) {x₀ : E} (hx₀ : IsMinOn V Set.univ x₀) (x : E) :
    V x₀ + (κ / 2) * ‖x - x₀‖ ^ 2 ≤ V x := by
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * (κ / 2) * ‖x - x₀‖ ^ 2 ≤ V x - V x₀ := by
    intro t ht0 ht1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hconv := hV.2 (mem_univ x₀) (mem_univ x) h1t ht0.le (by ring)
    have hmin : V x₀ ≤ V ((1 - t) • x₀ + t • x) := hx₀ (mem_univ _)
    simp only [smul_eq_mul] at hconv
    have hnorm : ‖x₀ - x‖ = ‖x - x₀‖ := norm_sub_rev x₀ x
    rw [hnorm] at hconv
    have hmul : t * ((1 - t) * (κ / 2) * ‖x - x₀‖ ^ 2) ≤ t * (V x - V x₀) := by linarith
    exact le_of_mul_le_mul_left hmul ht0
  have htend : Tendsto (fun t : ℝ ↦ (1 - t) * (κ / 2) * ‖x - x₀‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (κ / 2) * ‖x - x₀‖ ^ 2)) :=
    (((continuous_const.sub continuous_id).mul continuous_const).mul
      continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : (1 - 0) * (κ / 2) * ‖x - x₀‖ ^ 2 ≤ V x - V x₀ :=
    le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hstep t ht.1 ht.2)
  linarith

variable [FiniteDimensional ℝ E]

/-- Every strongly convex function on a finite-dimensional real inner product space is
continuous. -/
theorem StrongConvexOn.continuous_of_univ {κ : ℝ} {V : E → ℝ}
    (hV : StrongConvexOn Set.univ κ V) : Continuous V := by
  have hφ : ConvexOn ℝ Set.univ (fun x ↦ V x - (κ / 2) * ‖x‖ ^ 2) :=
    strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hV
  have hcont : Continuous (fun x ↦ V x - (κ / 2) * ‖x‖ ^ 2) :=
    continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  have heq : V = fun x ↦ (V x - (κ / 2) * ‖x‖ ^ 2) + (κ / 2) * ‖x‖ ^ 2 := by
    ext x; ring
  rw [heq]
  exact hcont.add (continuous_const.mul (continuous_norm.pow 2))

/-- Every `κ`-strongly convex function (`0 < κ`) on a finite-dimensional real inner product space
attains a unique global minimum. -/
theorem StrongConvexOn.existsUnique_isMinOn_univ {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    ∃! x₀ : E, IsMinOn V Set.univ x₀ := by
  let φ : E → ℝ := fun x ↦ V x - (κ / 2) * ‖x‖ ^ 2
  have hφ : ConvexOn ℝ Set.univ φ := strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hV
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image
    (continuous_abs.comp hφ_cont).continuousOn
  have hB0 : 0 ≤ B := (abs_nonneg (φ 0)).trans
    (hB (mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)))
  let a : ℝ := B + |φ 0|
  have ha0 : 0 ≤ a := by positivity
  have hlin : ∀ x : E, φ 0 - a * (‖x‖ + 1) ≤ φ x := fun x ↦ by
    by_cases hx : ‖x‖ ≤ 1
    · have hxb : |φ x| ≤ B := hB (mem_image_of_mem _ (by simpa [dist_zero_right] using hx))
      linarith [mul_nonneg ha0 (norm_nonneg x), (abs_le.mp hxb).1, le_abs_self (φ 0)]
    · push Not at hx
      have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx
      let t : ℝ := ‖x‖⁻¹
      have huK : t • x ∈ Metric.closedBall (0 : E) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ t), t, inv_mul_cancel₀ hxpos.ne', le_refl]
      have hconv := hφ.2 (mem_univ (0 : E)) (mem_univ x)
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le)) (by positivity : 0 ≤ t) (by ring)
      rw [smul_zero, zero_add] at hconv
      change φ (t • x) ≤ (1 - t) * φ 0 + t * φ x at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hxpos.le
      have hrhs : ‖x‖ * ((1 - t) * φ 0 + t * φ x) = (‖x‖ - 1) * φ 0 + φ x := by
        dsimp [t]; field_simp
      rw [hrhs] at hmul
      have hub : |φ (t • x)| ≤ B := hB (mem_image_of_mem _ huK)
      have h1 : -(B * ‖x‖) ≤ ‖x‖ * φ (t • x) := by nlinarith [(abs_le.mp hub).1]
      have h2 : ‖x‖ * φ 0 ≤ |φ 0| * ‖x‖ := by nlinarith [le_abs_self (φ 0)]
      linarith
  let K0 : ℝ := max (V 0 - φ 0 + a + a ^ 2 / κ) 0
  let R : ℝ := 1 + K0 / (κ / 4)
  have hsub : {x : E | V x ≤ V 0} ⊆ Metric.closedBall (0 : E) R := fun x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcomp : a * ‖x‖ ≤ κ / 4 * ‖x‖ ^ 2 + a ^ 2 / κ := by
      have hnn : 0 ≤ κ / 4 * (‖x‖ - 2 * a / κ) ^ 2 := by positivity
      have hsq : κ / 4 * (‖x‖ - 2 * a / κ) ^ 2 = κ / 4 * ‖x‖ ^ 2 - a * ‖x‖ + a ^ 2 / κ := by
        field_simp; ring
      linarith
    have hV_eq : V x = φ x + (κ / 2) * ‖x‖ ^ 2 := by simp [φ]
    have hq : κ / 4 * ‖x‖ ^ 2 ≤ K0 :=
      (by linarith [hlin x] : κ / 4 * ‖x‖ ^ 2 ≤ V 0 - φ 0 + a + a ^ 2 / κ).trans (le_max_left _ _)
    have hnorm_sq : ‖x‖ ^ 2 ≤ K0 / (κ / 4) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hnorm_le : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
      rcases le_or_gt ‖x‖ 1 with h1 | h1 <;> [linarith [sq_nonneg ‖x‖]; nlinarith]
    dsimp only [R]; linarith
  have hcomp : IsCompact {x : E | V x ≤ V 0} :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset
      (isClosed_le hV.continuous_of_univ continuous_const) hsub
  obtain ⟨x₀, _, hx₀_min⟩ := hcomp.exists_isMinOn
    (show {x : E | V x ≤ V 0}.Nonempty from ⟨0, show V 0 ≤ V 0 from le_rfl⟩)
    hV.continuous_of_univ.continuousOn
  have hmin : IsMinOn V Set.univ x₀ := fun y _ ↦ by
    by_cases hy : y ∈ {x : E | V x ≤ V 0}
    · exact hx₀_min hy
    · exact (hx₀_min (show (0 : E) ∈ {x : E | V x ≤ V 0} from show V 0 ≤ V 0 from le_rfl)).trans
        (lt_of_not_ge hy).le
  refine ⟨x₀, hmin, fun y hymin ↦ ?_⟩
  by_contra hne
  have hstrict := (hV.strictConvexOn hκ).2 (mem_univ x₀) (mem_univ y) (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : V x₀ ≤ V ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y) := hmin (mem_univ _)
  have heq : V x₀ = V y := le_antisymm (hmin (mem_univ y)) (hymin (mem_univ x₀))
  simp only [smul_eq_mul] at hstrict
  linarith

end StrongConvexityBasic

namespace MeasureTheory

section Definitions

variable {E : Type*} [MeasureSpace E]

/-- The normalizing partition function `Z = ∫ x, exp (-V x) ∂volume` of a log-concave potential
`V : E → ℝ`. -/
def logConcavePartition (V : E → ℝ) : ℝ :=
  ∫ x : E, Real.exp (-V x) ∂volume

/-- The defining integral of `MeasureTheory.logConcavePartition`. -/
theorem logConcavePartition_def (V : E → ℝ) :
    logConcavePartition V = ∫ x : E, Real.exp (-V x) ∂volume :=
  (rfl)

/-- The normalized log-concave density `f(x) = (logConcavePartition V)⁻¹ * exp (-V x)` associated
with a potential `V : E → ℝ`. -/
def logConcaveDensity (V : E → ℝ) (x : E) : ℝ :=
  (logConcavePartition V)⁻¹ * Real.exp (-V x)

/-- The defining formula of `MeasureTheory.logConcaveDensity`. -/
theorem logConcaveDensity_def (V : E → ℝ) :
    logConcaveDensity V = fun x ↦ (logConcavePartition V)⁻¹ * Real.exp (-V x) :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.logConcaveDensity`. -/
@[simp, grind =]
theorem logConcaveDensity_apply (V : E → ℝ) (x : E) :
    logConcaveDensity V x = (logConcavePartition V)⁻¹ * Real.exp (-V x) :=
  (rfl)

/-- The probability measure `volume.withDensity (fun x ↦ ENNReal.ofReal (logConcaveDensity V x))`
associated with a potential `V : E → ℝ`. -/
def logConcaveMeasure (V : E → ℝ) : Measure E :=
  volume.withDensity fun x ↦ ENNReal.ofReal (logConcaveDensity V x)

/-- The defining `withDensity` presentation of `MeasureTheory.logConcaveMeasure`. -/
theorem logConcaveMeasure_def (V : E → ℝ) :
    logConcaveMeasure V = volume.withDensity fun x ↦ ENNReal.ofReal (logConcaveDensity V x) :=
  (rfl)

/-- Bridge lemma: if `∫ x, exp (-V x) ∂volume = Z`, then `logConcaveDensity V x` equals
`Z⁻¹ * exp (-V x)`. -/
theorem logConcaveDensity_eq_inv_mul_exp_of_integral_eq {V : E → ℝ} {Z : ℝ}
    (hZ : ∫ x : E, Real.exp (-V x) ∂volume = Z) (x : E) :
    logConcaveDensity V x = Z⁻¹ * Real.exp (-V x) := by
  rw [logConcaveDensity_apply, logConcavePartition_def, hZ]

/-- Bridge lemma: if `∫ x, exp (-V x) ∂volume = Z`, then `logConcaveMeasure V` is `volume` with
density `x ↦ ENNReal.ofReal (Z⁻¹ * exp (-V x))`. -/
theorem logConcaveMeasure_eq_withDensity_of_integral_eq {V : E → ℝ} {Z : ℝ}
    (hZ : ∫ x : E, Real.exp (-V x) ∂volume = Z) :
    logConcaveMeasure V = volume.withDensity fun x ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (-V x)) := by
  rw [logConcaveMeasure_def]
  congr 1 with x
  rw [logConcaveDensity_eq_inv_mul_exp_of_integral_eq hZ x]

/-- The log-concave density is everywhere nonnegative whenever the partition function is
nonnegative. -/
theorem logConcaveDensity_nonneg_of_partition_nonneg {V : E → ℝ}
    (hZ : 0 ≤ logConcavePartition V) (x : E) : 0 ≤ logConcaveDensity V x :=
  mul_nonneg (inv_nonneg.mpr hZ) (Real.exp_pos _).le

/-- The log-concave measure is always absolutely continuous with respect to `volume`. -/
theorem logConcaveMeasure_absolutelyContinuous_volume (V : E → ℝ) :
    logConcaveMeasure V ≪ volume :=
  withDensity_absolutelyContinuous volume _

end Definitions

end MeasureTheory

section EnvelopeAndMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_rexp_neg_mul_norm_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc : Integrable
      (fun x : E ↦ Complex.exp (-(b : ℂ) * ‖x‖ ^ 2 + 0 * (⟪(0 : E), x⟫ : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb) 0 0
  have hnorm : ∀ x : E,
      ‖Complex.exp (-(b : ℂ) * ‖x‖ ^ 2 + 0 * (⟪(0 : E), x⟫ : ℂ))‖ =
        Real.exp (-b * ‖x‖ ^ 2) := by
    intro x
    rw [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  exact hc.norm.congr (ae_of_all _ fun x ↦ hnorm x)

private lemma integrable_norm_rpow_mul_exp_neg_mul_sq {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    Integrable (fun x : E ↦ ‖x‖ ^ r * Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hb2 : 0 < b / 2 := half_pos hb
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ^ r * Real.exp (-(b / 2) * t ^ 2) ≤ C := by
    have htend : Tendsto (fun t : ℝ ↦ t ^ r * Real.exp (-(b / 2) * t ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ (r / 2) * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          isLittleO_rpow_exp_atTop (r / 2) |>.tendsto_div_nhds_zero
      have h2 : Tendsto (fun t : ℝ ↦ (b / 2) * t ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hb2
      have hcomp := (h1.comp h2).const_mul ((b / 2) ^ (-(r / 2)))
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply]
      rw [Real.mul_rpow hb2.le (sq_nonneg t), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      have hexp : (2 : ℕ) * (r / 2) = r := by push_cast; ring
      rw [hexp, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hb2, neg_add_cancel, Real.rpow_zero,
        one_mul, neg_mul]
    obtain ⟨M, hM⟩ := (htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
    have hcont_Icc : ContinuousOn (fun t : ℝ ↦ t ^ r * Real.exp (-(b / 2) * t ^ 2))
        (Icc 0 (max M 0)) := by
      refine ContinuousOn.mul ?_ (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).continuousOn
      exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max M 0)).bddAbove_image hcont_Icc
    refine ⟨max B 1, fun t ht ↦ ?_⟩
    by_cases htm : t ≤ max M 0
    · exact (hB (mem_image_of_mem _ ⟨ht, htm⟩)).trans (le_max_left _ _)
    · have hge : M ≤ t := (le_max_left M 0).trans (not_le.mp htm).le
      have hball := hM t hge
      rw [Real.dist_eq, sub_zero] at hball
      exact ((le_abs_self _).trans hball.le).trans (le_max_right _ _)
  have hint_g : Integrable (fun x : E ↦ C * Real.exp (-(b / 2) * ‖x‖ ^ 2)) volume :=
    (integrable_rexp_neg_mul_norm_sq hb2).const_mul C
  have hcont : Continuous (fun x : E ↦ ‖x‖ ^ r * Real.exp (-b * ‖x‖ ^ 2)) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hr).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  refine hint_g.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ ‖x‖ ^ r * Real.exp (-b * ‖x‖ ^ 2) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg x) r) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have hsplit : Real.exp (-b * ‖x‖ ^ 2) =
      Real.exp (-(b / 2) * ‖x‖ ^ 2) * Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC ‖x‖ (norm_nonneg x)) (Real.exp_pos _).le

/-- The unnormalized density `x ↦ exp (-V x)` of a `κ`-strongly convex potential (`0 < κ`) is
integrable with respect to Lebesgue measure. -/
theorem StrongConvexOn.integrable_exp_neg {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    Integrable (fun x : E ↦ Real.exp (-V x)) volume := by
  obtain ⟨x₀, hx₀, _⟩ := hV.existsUnique_isMinOn_univ hκ
  have hgauss : Integrable (fun x : E ↦
      Real.exp (-V x₀) * Real.exp (-(κ / 2) * ‖x - x₀‖ ^ 2)) volume := by
    have h1 := (integrable_rexp_neg_mul_norm_sq (E := E) (half_pos hκ)).comp_sub_right x₀
    exact h1.const_mul (Real.exp (-V x₀))
  have hcont : Continuous (fun x : E ↦ Real.exp (-V x)) :=
    Real.continuous_exp.comp hV.continuous_of_univ.neg
  refine hgauss.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hV.le_of_isMinOn_univ hx₀ x])

/-- The normalizing partition function `logConcavePartition V` is strictly positive for any
`κ`-strongly convex potential (`0 < κ`). -/
theorem StrongConvexOn.logConcavePartition_pos {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    0 < logConcavePartition V := by
  rw [logConcavePartition_def]
  have hcont : Continuous (fun x : E ↦ Real.exp (-V x)) :=
    Real.continuous_exp.comp hV.continuous_of_univ.neg
  exact integral_pos_of_integrable_nonneg_ne_zero hcont (hV.integrable_exp_neg hκ)
    (fun x ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'

/-- The normalized log-concave density `logConcaveDensity V` is continuous. -/
theorem StrongConvexOn.continuous_logConcaveDensity {κ : ℝ} {V : E → ℝ}
    (hV : StrongConvexOn Set.univ κ V) :
    Continuous (logConcaveDensity V) :=
  continuous_const.mul (Real.continuous_exp.comp hV.continuous_of_univ.neg)

/-- The normalized log-concave density `logConcaveDensity V` is strictly positive everywhere. -/
theorem StrongConvexOn.logConcaveDensity_pos {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) (x : E) :
    0 < logConcaveDensity V x :=
  mul_pos (inv_pos.mpr (hV.logConcavePartition_pos hκ)) (Real.exp_pos _)

/-- The normalized log-concave density `logConcaveDensity V` is integrable with integral `1`. -/
theorem StrongConvexOn.integrable_logConcaveDensity {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    Integrable (logConcaveDensity V) volume :=
  (hV.integrable_exp_neg hκ).const_mul _

/-- The normalized log-concave density `logConcaveDensity V` integrates to `1`. -/
theorem StrongConvexOn.integral_logConcaveDensity {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    ∫ x : E, logConcaveDensity V x ∂volume = 1 := by
  simp only [logConcaveDensity_apply, integral_const_mul]
  rw [← logConcavePartition_def, inv_mul_cancel₀ (hV.logConcavePartition_pos hκ).ne']

/-- **Sharp centered Gaussian envelope** for a strongly log-concave density: if `x₀` minimizes `V`,
then `logConcaveDensity V x` is at most
`(logConcavePartition V)⁻¹ * exp (-V x₀) * exp (-(κ / 2) * ‖x - x₀‖ ^ 2)` for every `x : E`. -/
theorem StrongConvexOn.logConcaveDensity_le_gaussian {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) {x₀ : E} (hx₀ : IsMinOn V Set.univ x₀)
    (x : E) :
    logConcaveDensity V x ≤
      (logConcavePartition V)⁻¹ * Real.exp (-V x₀) * Real.exp (-(κ / 2) * ‖x - x₀‖ ^ 2) := by
  rw [logConcaveDensity_apply, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (inv_nonneg.mpr (hV.logConcavePartition_pos hκ).le)
  linarith [hV.le_of_isMinOn_univ hx₀ x]

/-- Origin-centered Gaussian envelope: there exist `C > 0` and `α > 0` such that
`logConcaveDensity V x ≤ C * exp (-α * ‖x‖ ^ 2)` for all `x : E`. -/
theorem StrongConvexOn.exists_gaussian_envelope_logConcaveDensity {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ x : E, logConcaveDensity V x ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
  obtain ⟨x₀, hx₀, _⟩ := hV.existsUnique_isMinOn_univ hκ
  refine ⟨(logConcavePartition V)⁻¹ * Real.exp (-V x₀) * Real.exp ((κ / 2) * ‖x₀‖ ^ 2), κ / 4,
    by positivity [hV.logConcavePartition_pos hκ], by positivity, fun x ↦ ?_⟩
  have hquad : ‖x‖ ^ 2 / 2 - ‖x₀‖ ^ 2 ≤ ‖x - x₀‖ ^ 2 := by
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
    have hsq : ‖x‖ ^ 2 ≤ (‖x - x₀‖ + ‖x₀‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr htri
    nlinarith [sq_nonneg (‖x - x₀‖ - ‖x₀‖)]
  calc logConcaveDensity V x
      ≤ (logConcavePartition V)⁻¹ * Real.exp (-V x₀) * Real.exp (-(κ / 2) * ‖x - x₀‖ ^ 2) :=
        hV.logConcaveDensity_le_gaussian hκ hx₀ x
    _ ≤ (logConcavePartition V)⁻¹ * Real.exp (-V x₀) *
          Real.exp ((κ / 2) * ‖x₀‖ ^ 2 + -(κ / 4) * ‖x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (mul_nonneg (inv_nonneg.mpr (hV.logConcavePartition_pos hκ).le) (Real.exp_pos _).le)
        nlinarith
    _ = (logConcavePartition V)⁻¹ * Real.exp (-V x₀) * Real.exp ((κ / 2) * ‖x₀‖ ^ 2) *
          Real.exp (-(κ / 4) * ‖x‖ ^ 2) := by
        rw [Real.exp_add]; ring

/-- `logConcaveMeasure V` is a probability measure for every `κ`-strongly convex potential
(`0 < κ`). -/
theorem StrongConvexOn.isProbabilityMeasure_logConcaveMeasure {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    IsProbabilityMeasure (logConcaveMeasure V) := by
  constructor
  rw [logConcaveMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hV.integrable_logConcaveDensity hκ)
      (ae_of_all _ fun x ↦ (hV.logConcaveDensity_pos hκ x).le),
    hV.integral_logConcaveDensity hκ, ENNReal.ofReal_one]

/-- Lebesgue measure is absolutely continuous with respect to `logConcaveMeasure V`. -/
theorem StrongConvexOn.volume_absolutelyContinuous_logConcaveMeasure {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    volume ≪ logConcaveMeasure V := by
  rw [logConcaveMeasure_def]
  exact withDensity_absolutelyContinuous'
    (hV.continuous_logConcaveDensity.measurable.ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (hV.logConcaveDensity_pos hκ x)).ne')

/-- `logConcaveMeasure V` is strictly positive on every nonempty open set. -/
theorem StrongConvexOn.isOpenPosMeasure_logConcaveMeasure {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    (logConcaveMeasure V).IsOpenPosMeasure :=
  (hV.volume_absolutelyContinuous_logConcaveMeasure hκ).isOpenPosMeasure

/-- `logConcaveMeasure V` has full topological support `Set.univ`. -/
theorem StrongConvexOn.support_logConcaveMeasure {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    (logConcaveMeasure V).support = Set.univ := by
  have : (logConcaveMeasure V).IsOpenPosMeasure := hV.isOpenPosMeasure_logConcaveMeasure hκ
  exact Measure.support_eq_univ

/-- A strongly log-concave probability measure has finite `p`-moment for every finite exponent
`p ≠ ∞`. -/
theorem StrongConvexOn.hasFiniteMoment_logConcaveMeasure {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    TauCeti.HasFiniteMoment p (logConcaveMeasure V) := by
  have : IsProbabilityMeasure (logConcaveMeasure V) :=
    hV.isProbabilityMeasure_logConcaveMeasure hκ
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    exact memLp_zero_iff.mpr
      ⟨(continuous_const.edist continuous_id).measurable.aestronglyMeasurable, measure_lt_top _ _⟩
  · obtain ⟨C, α, hC, hα, hbound⟩ := hV.exists_gaussian_envelope_logConcaveDensity hκ
    have hmeas : AEStronglyMeasurable (fun y : E ↦ edist (0 : E) y) (logConcaveMeasure V) :=
      (continuous_const.edist continuous_id').measurable.aestronglyMeasurable
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_eq_eLpNorm' hp0 hp hmeas,
      eLpNorm'_eq_lintegral_eNorm]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    rw [logConcaveMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      hV.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (((continuous_const.edist continuous_id').measurable.eNorm).pow_const p.toReal)]
    have hdom : ∀ x : E,
        ENNReal.ofReal (logConcaveDensity V x) * ‖edist (0 : E) x‖ₑ ^ p.toReal ≤
          ENNReal.ofReal (C * (‖x‖ ^ p.toReal * Real.exp (-α * ‖x‖ ^ 2))) := by
      intro x
      have hed : ‖edist (0 : E) x‖ₑ = ENNReal.ofReal ‖x‖ := by
        rw [eNorm_eq_self, edist_zero_left, ← eNorm_eq_nnNorm, ofReal_norm]
      rw [hed, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (hV.logConcaveDensity_pos hκ x).le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc logConcaveDensity V x * ‖x‖ ^ p.toReal
          ≤ C * Real.exp (-α * ‖x‖ ^ 2) * ‖x‖ ^ p.toReal :=
            mul_le_mul_of_nonneg_right (hbound x) (Real.rpow_nonneg (norm_nonneg x) _)
        _ = C * (‖x‖ ^ p.toReal * Real.exp (-α * ‖x‖ ^ 2)) := by ring
    refine (lintegral_mono hdom).trans_lt ?_
    have hint : Integrable (fun x : E ↦ C * (‖x‖ ^ p.toReal * Real.exp (-α * ‖x‖ ^ 2))) volume :=
      (integrable_norm_rpow_mul_exp_neg_mul_sq hα ENNReal.toReal_nonneg).const_mul C
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ by positivity)]
    exact ENNReal.ofReal_lt_top

/-- The identity map belongs to `L²(logConcaveMeasure V)` for every `κ`-strongly convex potential
(`0 < κ`). -/
theorem StrongConvexOn.memLp_id_two_logConcaveMeasure {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    MemLp (id : E → E) 2 (logConcaveMeasure V) := by
  have : IsProbabilityMeasure (logConcaveMeasure V) :=
    hV.isProbabilityMeasure_logConcaveMeasure hκ
  exact (hV.hasFiniteMoment_logConcaveMeasure hκ ENNReal.ofNat_ne_top).memLp_id

end EnvelopeAndMoments

section GlobalBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma locallyLipschitz_logConcaveDensity {κ : ℝ} {V : E → ℝ}
    (hV : StrongConvexOn Set.univ κ V) :
    LocallyLipschitz (logConcaveDensity V) := by
  have hφ : ConvexOn ℝ Set.univ (fun x ↦ V x - (κ / 2) * ‖x‖ ^ 2) :=
    strongConvexOn_univ_iff_convexOn_sub_norm_sq.mp hV
  have hV_loc : LocallyLipschitz V := by
    have hq : LocallyLipschitz (fun x : E ↦ (κ / 2) * ‖x‖ ^ 2) :=
      (contDiff_const.mul (contDiff_norm_sq ℝ)).locallyLipschitz
    have heq : V = fun x ↦ (V x - (κ / 2) * ‖x‖ ^ 2) + (κ / 2) * ‖x‖ ^ 2 := by ext x; ring
    rw [heq]
    exact hφ.locallyLipschitz.add hq
  have hexp : LocallyLipschitz (fun t : ℝ ↦ (logConcavePartition V)⁻¹ * Real.exp (-t)) :=
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).locallyLipschitz
  exact hexp.comp hV_loc

private lemma lintegral_enorm_deriv_line_le {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) {x₀ : E} (hx₀ : IsMinOn V Set.univ x₀)
    (e : E) (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) :
    ∫⁻ t : ℝ, ‖deriv (fun s : ℝ ↦ logConcaveDensity V (x₀ + (y : E) + s • e)) t‖ₑ ≤
      ENNReal.ofReal (2 * ((logConcavePartition V)⁻¹ * Real.exp (-V x₀) *
        Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2))) := by
  set W : ℝ → ℝ := fun s ↦ V (x₀ + (y : E) + s • e)
  set g : ℝ → ℝ := fun s ↦ logConcaveDensity V (x₀ + (y : E) + s • e)
  have hW_sc : StrongConvexOn Set.univ κ W := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    have haff : x₀ + (y : E) + (a • s + b • t) • e =
        a • (x₀ + (y : E) + s • e) + b • (x₀ + (y : E) + t • e) := by
      simp only [smul_eq_mul, add_smul, smul_add, smul_smul]
      have h1 : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
      have h2 : a • (y : E) + b • (y : E) = (y : E) := by rw [← add_smul, hab, one_smul]
      calc x₀ + (y : E) + ((a * s) • e + (b * t) • e)
          = (a • x₀ + b • x₀) + (a • (y : E) + b • (y : E)) +
              ((a * s) • e + (b * t) • e) := by rw [h1, h2]
        _ = a • x₀ + a • (y : E) + (a * s) • e + (b • x₀ + b • (y : E) + (b * t) • e) := by
            abel
    have hdist : ‖(x₀ + (y : E) + s • e) - (x₀ + (y : E) + t • e)‖ = ‖s - t‖ := by
      have hsub : (x₀ + (y : E) + s • e) - (x₀ + (y : E) + t • e) = (s - t) • e := by
        rw [sub_smul]; abel
      rw [hsub, norm_smul, he, mul_one]
    have hconv := hV.2 (mem_univ (x₀ + (y : E) + s • e)) (mem_univ (x₀ + (y : E) + t • e)) ha hb hab
    simpa only [W, haff, hdist] using hconv
  have hW_conv : ConvexOn ℝ Set.univ W := strongConvexOn_zero.mp (hW_sc.mono hκ.le)
  obtain ⟨t₀, ht₀, _⟩ := hW_sc.existsUnique_isMinOn_univ hκ
  have hW_anti : AntitoneOn W (Iic t₀) := by
    intro s₁ hs₁ s₂ hs₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · by_cases h2t : s₂ = t₀
      · subst h2t; exact ht₀ (mem_univ s₁)
      · have hs₂t : s₂ < t₀ := lt_of_le_of_ne hs₂ h2t
        have hden : 0 < t₀ - s₁ := by linarith
        let θ : ℝ := (s₂ - s₁) / (t₀ - s₁)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
        have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hs₂eq : s₂ = (1 - θ) • s₁ + θ • t₀ := by
          simp only [smul_eq_mul, θ]; field_simp; ring
        have hcv := hW_conv.2 (mem_univ s₁) (mem_univ t₀) (sub_nonneg.mpr hθ1) hθ0 (by ring)
        rw [← hs₂eq] at hcv
        simp only [smul_eq_mul] at hcv
        have hmin : W t₀ ≤ W s₁ := ht₀ (mem_univ s₁)
        nlinarith
  have hW_mono : MonotoneOn W (Ici t₀) := by
    intro s₁ hs₁ s₂ hs₂ h12
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · by_cases h1t : s₁ = t₀
      · subst h1t; exact ht₀ (mem_univ s₂)
      · have hs₁t : t₀ < s₁ := lt_of_le_of_ne hs₁ (Ne.symm h1t)
        have hden : 0 < s₂ - t₀ := by linarith
        let θ : ℝ := (s₁ - t₀) / (s₂ - t₀)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
        have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hs₁eq : s₁ = (1 - θ) • t₀ + θ • s₂ := by
          simp only [smul_eq_mul, θ]; field_simp; ring
        have hcv := hW_conv.2 (mem_univ t₀) (mem_univ s₂) (sub_nonneg.mpr hθ1) hθ0 (by ring)
        rw [← hs₁eq] at hcv
        simp only [smul_eq_mul] at hcv
        have hmin : W t₀ ≤ W s₂ := ht₀ (mem_univ s₂)
        nlinarith
  have hg_mono : MonotoneOn g (Iic t₀) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    simp only [g, logConcaveDensity_apply]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hW_anti hs₁ hs₂ h12)))
      (inv_nonneg.mpr (hV.logConcavePartition_pos hκ).le)
  have hg_anti : AntitoneOn g (Ici t₀) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    simp only [g, logConcaveDensity_apply]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hW_mono hs₁ hs₂ h12)))
      (inv_nonneg.mpr (hV.logConcavePartition_pos hκ).le)
  have hgt₀_le : g t₀ ≤ (logConcavePartition V)⁻¹ * Real.exp (-V x₀) *
      Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2) := by
    have hnorm_sq : ‖(x₀ + (y : E) + t₀ • e) - x₀‖ ^ 2 = ‖(y : E)‖ ^ 2 + t₀ ^ 2 := by
      have hsub : (x₀ + (y : E) + t₀ • e) - x₀ = (y : E) + t₀ • e := by abel
      rw [hsub, TauCeti.norm_add_smul_sq e he]
      rfl
    calc g t₀ ≤ (logConcavePartition V)⁻¹ * Real.exp (-V x₀) *
            Real.exp (-(κ / 2) * ‖(x₀ + (y : E) + t₀ • e) - x₀‖ ^ 2) :=
          hV.logConcaveDensity_le_gaussian hκ hx₀ _
      _ = (logConcavePartition V)⁻¹ * Real.exp (-V x₀) *
            Real.exp (-(κ / 2) * (‖(y : E)‖ ^ 2 + t₀ ^ 2)) := by rw [hnorm_sq]
      _ ≤ (logConcavePartition V)⁻¹ * Real.exp (-V x₀) *
            Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (mul_nonneg (inv_nonneg.mpr (hV.logConcavePartition_pos hκ).le) (Real.exp_pos _).le)
          nlinarith [sq_nonneg t₀]
  have hleft : ∫⁻ t in Iic t₀, ‖deriv g t‖ₑ ≤ ENNReal.ofReal (g t₀) := by
    have hIic : Iic t₀ = ⋃ n : ℕ, Icc (t₀ - n) t₀ := by
      ext s; simp only [mem_Iic, mem_iUnion, mem_Icc]
      refine ⟨fun hs ↦ ?_, fun ⟨_, _, h⟩ ↦ h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (t₀ - s)
      exact ⟨n, by linarith, hs⟩
    have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Icc (t₀ - (n : ℝ)) t₀) :=
      (monotone_nat_of_le_succ fun n s hs ↦ ⟨by push_cast; linarith [hs.1], hs.2⟩).directed_le
    rw [hIic, setLIntegral_iUnion_of_directed (fun t ↦ ‖deriv g t‖ₑ) hdir]
    refine iSup_le fun n ↦ ?_
    have hle : t₀ - (n : ℝ) ≤ t₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmonIcc : MonotoneOn g (Icc (t₀ - n) t₀) := hg_mono.mono fun s hs ↦ hs.2
    have hmon : MonotoneOn g (uIcc (t₀ - n) t₀) := by rwa [uIcc_of_le hle]
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
      hmon.intervalIntegrable_deriv
    have hnonneg : ∀ t ∈ Ioo (t₀ - n) t₀, 0 ≤ deriv g t := fun t ht ↦ by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hmonIcc.derivWithin_nonneg
    have hmem := hmon.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.mpr (hg_mono hle le_rfl hle))] at hmem
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hcongr : ∫⁻ t in Ioo (t₀ - n) t₀, ‖deriv g t‖ₑ =
        ENNReal.ofReal (∫ t in Ioo (t₀ - n) t₀, deriv g t) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (hint.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnonneg))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [Real.eNorm_eq_ofReal (hnonneg t ht)]
    rw [hcongr, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hle]
    have hgpos : 0 < g (t₀ - n) := hV.logConcaveDensity_pos hκ _
    exact ENNReal.ofReal_le_ofReal (by linarith [hmem.2])
  have hright : ∫⁻ t in Ici t₀, ‖deriv g t‖ₑ ≤ ENNReal.ofReal (g t₀) := by
    have hIci : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + n) := by
      ext s; simp only [mem_Ici, mem_iUnion, mem_Icc]
      refine ⟨fun hs ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (s - t₀)
      exact ⟨n, hs, by linarith⟩
    have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Icc t₀ (t₀ + (n : ℝ))) :=
      (monotone_nat_of_le_succ fun n s hs ↦ ⟨hs.1, by push_cast; linarith [hs.2]⟩).directed_le
    rw [hIci, setLIntegral_iUnion_of_directed (fun t ↦ ‖deriv g t‖ₑ) hdir]
    refine iSup_le fun n ↦ ?_
    have hle : t₀ ≤ t₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hantiIcc : AntitoneOn g (Icc t₀ (t₀ + n)) := hg_anti.mono fun s hs ↦ hs.1
    have hmonIcc : MonotoneOn (-g) (Icc t₀ (t₀ + n)) := hantiIcc.neg
    have hmon : MonotoneOn (-g) (uIcc t₀ (t₀ + n)) := by rwa [uIcc_of_le hle]
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
      hmon.intervalIntegrable_deriv
    have hnonneg : ∀ t ∈ Ioo t₀ (t₀ + n), 0 ≤ deriv (-g) t := fun t ht ↦ by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hmonIcc.derivWithin_nonneg
    have hmem := hmon.intervalIntegral_deriv_mem_uIcc
    have hdiff_nn : 0 ≤ (-g) (t₀ + n) - (-g) t₀ :=
      sub_nonneg.mpr (hmonIcc ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle)
    rw [uIcc_of_le hdiff_nn] at hmem
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hcongr : ∫⁻ t in Ioo t₀ (t₀ + n), ‖deriv g t‖ₑ =
        ENNReal.ofReal (∫ t in Ioo t₀ (t₀ + n), deriv (-g) t) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (hint.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnonneg))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hd : deriv (-g) t = -deriv g t := deriv.neg
      rw [← Real.eNorm_eq_ofReal (hnonneg t ht), hd, eNorm_neg]
    rw [hcongr, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hle]
    have hpos : 0 < g (t₀ + n) := hV.logConcaveDensity_pos hκ _
    have hbound : (-g) (t₀ + n) - (-g) t₀ ≤ g t₀ := by
      simp only [Pi.neg_apply]; linarith
    exact ENNReal.ofReal_le_ofReal (hmem.2.trans hbound)
  calc ∫⁻ t : ℝ, ‖deriv g t‖ₑ
      = ∫⁻ t in Iic t₀ ∪ Ici t₀, ‖deriv g t‖ₑ := by
        rw [Iic_union_Ici, Measure.restrict_univ]
    _ ≤ (∫⁻ t in Iic t₀, ‖deriv g t‖ₑ) + ∫⁻ t in Ici t₀, ‖deriv g t‖ₑ :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (g t₀) + ENNReal.ofReal (g t₀) := add_le_add hleft hright
    _ = ENNReal.ofReal (2 * g t₀) := by
        rw [← ENNReal.ofReal_add (hV.logConcaveDensity_pos hκ _).le
          (hV.logConcaveDensity_pos hκ _).le, two_mul]
    _ ≤ ENNReal.ofReal (2 * ((logConcavePartition V)⁻¹ * Real.exp (-V x₀) *
          Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2))) :=
        ENNReal.ofReal_le_ofReal (by linarith)

/-- **Explicit global total-variation bound** for a strongly log-concave density: if `V : E → ℝ` is
`κ`-strongly convex (`0 < κ`) with minimizer `x₀`, and `d = Module.finrank ℝ E`, then
`TauCeti.totalVariationOn volume ⊤ (logConcaveDensity V)` is bounded by
`ENNReal.ofReal (2 * d * ((logConcavePartition V)⁻¹ * exp (-V x₀)) * (2π / κ)^((d - 1)/2))`. -/
theorem StrongConvexOn.totalVariationOn_logConcaveDensity_le {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) {x₀ : E} (hx₀ : IsMinOn V Set.univ x₀) :
    TauCeti.totalVariationOn volume ⊤ (logConcaveDensity V) ≤
      ENNReal.ofReal (2 * (Module.finrank ℝ E : ℝ) *
        ((logConcavePartition V)⁻¹ * Real.exp (-V x₀)) *
        (2 * Real.pi / κ) ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2)) := by
  set f := logConcaveDensity V
  set C := (logConcavePartition V)⁻¹ * Real.exp (-V x₀)
  have hC : 0 < C := mul_pos (inv_pos.mpr (hV.logConcavePartition_pos hκ)) (Real.exp_pos _)
  have hloc : LocallyLipschitz f := locallyLipschitz_logConcaveDensity hV
  rw [hloc.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv]
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  set d := Module.finrank ℝ E
  set b := stdOrthonormalBasis ℝ E
  have hnorm_le : ∀ x : E, ‖fderiv ℝ f x‖ₑ ≤ ∑ j : Fin d, ‖fderiv ℝ f x (b j)‖ₑ := by
    intro x
    have hreal : ‖fderiv ℝ f x‖ ≤ ∑ j : Fin d, ‖fderiv ℝ f x (b j)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        fun v ↦ ?_
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]
      calc ‖∑ j : Fin d, fderiv ℝ f x (⟪b j, v⟫ • b j)‖
          ≤ ∑ j : Fin d, ‖fderiv ℝ f x (⟪b j, v⟫ • b j)‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, |⟪b j, v⟫| * ‖fderiv ℝ f x (b j)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin d, ‖v‖ * ‖fderiv ℝ f x (b j)‖ := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            calc |⟪b j, v⟫| ≤ ‖b j‖ * ‖v‖ := abs_real_inner_le_norm _ _
              _ = ‖v‖ := by rw [b.orthonormal.1 j, one_mul]
        _ = (∑ j : Fin d, ‖fderiv ℝ f x (b j)‖) * ‖v‖ := by
            rw [← Finset.mul_sum, mul_comm]
    calc ‖fderiv ℝ f x‖ₑ = ENNReal.ofReal ‖fderiv ℝ f x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∑ j : Fin d, ‖fderiv ℝ f x (b j)‖) := ENNReal.ofReal_le_ofReal hreal
      _ = ∑ j : Fin d, ‖fderiv ℝ f x (b j)‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
          exact Finset.sum_congr rfl fun _ _ ↦ ofReal_norm _
  have hmeas_j : ∀ j : Fin d, AEMeasurable (fun x : E ↦ ‖fderiv ℝ f x (b j)‖ₑ) volume := fun j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.measurable.comp
      (measurable_fderiv ℝ f)).eNorm.aemeasurable
  have hcoord : ∀ j : Fin d,
      ∫⁻ x : E, ‖fderiv ℝ f x (b j)‖ₑ ≤
        ENNReal.ofReal (2 * C * (2 * Real.pi / κ) ^ (((d - 1 : ℕ) : ℝ) / 2)) := by
    intro j
    have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
    have hshift : ∫⁻ x : E, ‖fderiv ℝ f x (b j)‖ₑ =
        ∫⁻ z : E, ‖fderiv ℝ f (x₀ + z) (b j)‖ₑ :=
      (lintegral_add_left_eq_self (fun x ↦ ‖fderiv ℝ f x (b j)‖ₑ) x₀).symm
    have hmeas_shift : AEMeasurable (fun z : E ↦ ‖fderiv ℝ f (x₀ + z) (b j)‖ₑ) volume :=
      (hmeas_j j).comp_quasiMeasurePreserving
        (measurePreserving_add_left volume x₀).quasiMeasurePreserving
    rw [hshift, TauCeti.lintegral_eq_lintegral_lintegral_line (b j) hbj hmeas_shift]
    have hdiff_ae : ∀ᵐ x : E, DifferentiableAt ℝ f x := by
      filter_upwards [hloc.locallyLipschitzOn.ae_differentiableAt_of_mem isOpen_univ] with x hx
      exact hx (mem_univ x)
    have hdiff_line : ∀ᵐ y : (ℝ ∙ b j)ᗮ, ∀ᵐ t : ℝ,
        DifferentiableAt ℝ f (x₀ + (y : E) + t • b j) := by
      have h1 : ∀ᵐ z : E, DifferentiableAt ℝ f (x₀ + z) :=
        (measurePreserving_add_left volume x₀).quasiMeasurePreserving.ae hdiff_ae
      have h2 := (TauCeti.measurePreserving_orthogonalLineEquiv (b j) hbj).quasiMeasurePreserving.ae
        h1
      filter_upwards [Measure.ae_ae_of_ae_prod h2] with y hy
      filter_upwards [hy] with t ht
      simpa only [TauCeti.orthogonalLineEquiv_apply, add_assoc] using ht
    have hline_eq : (fun y : (ℝ ∙ b j)ᗮ ↦ ∫⁻ t : ℝ, ‖fderiv ℝ f (x₀ + ((y : E) + t • b j)) (b j)‖ₑ)
        =ᵐ[volume]
        fun y : (ℝ ∙ b j)ᗮ ↦ ∫⁻ t : ℝ, ‖deriv (fun s : ℝ ↦ f (x₀ + (y : E) + s • b j)) t‖ₑ := by
      filter_upwards [hdiff_line] with y hy
      refine lintegral_congr_ae ?_
      filter_upwards [hy] with t ht
      have hcomp : HasDerivAt (fun s : ℝ ↦ f (x₀ + (y : E) + s • b j))
          (fderiv ℝ f (x₀ + (y : E) + t • b j) (b j)) t := by
        have hline : HasDerivAt (fun s : ℝ ↦ x₀ + (y : E) + s • b j) (b j) t := by
          simpa using ((hasDerivAt_id t).smul_const (b j)).const_add (x₀ + (y : E))
        exact ht.hasFDerivAt.comp_hasDerivAt t hline
      rw [hcomp.deriv, add_assoc]
    rw [lintegral_congr_ae hline_eq]
    calc ∫⁻ y : (ℝ ∙ b j)ᗮ, ∫⁻ t : ℝ, ‖deriv (fun s : ℝ ↦ f (x₀ + (y : E) + s • b j)) t‖ₑ
        ≤ ∫⁻ y : (ℝ ∙ b j)ᗮ,
            ENNReal.ofReal (2 * C * Real.exp (-(κ / 2) * ‖(y : E)‖ ^ 2)) := by
          refine lintegral_mono fun y ↦ ?_
          simpa only [f, C, mul_assoc] using
            lintegral_enorm_deriv_line_le hκ hV hx₀ (b j) hbj y
      _ = ENNReal.ofReal (∫ y : (ℝ ∙ b j)ᗮ,
            2 * C * Real.exp (-(κ / 2) * ‖y‖ ^ 2)) := by
          have hint : Integrable (fun y : (ℝ ∙ b j)ᗮ ↦
              2 * C * Real.exp (-(κ / 2) * ‖y‖ ^ 2)) volume :=
            (integrable_rexp_neg_mul_norm_sq (half_pos hκ)).const_mul (2 * C)
          exact (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun y ↦ by positivity)).symm
      _ = ENNReal.ofReal (2 * C * (2 * Real.pi / κ) ^ (((d - 1 : ℕ) : ℝ) / 2)) := by
          rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hκ)]
          have hfin : Module.finrank ℝ (ℝ ∙ b j)ᗮ = d - 1 := by
            have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b j)
            have hspan : Module.finrank ℝ (ℝ ∙ b j) = 1 :=
              finrank_span_singleton (by intro h0; rw [h0, norm_zero] at hbj; norm_num at hbj)
            omega
          rw [hfin, div_div_eq_mul_div, mul_comm Real.pi 2]
  calc ∫⁻ x : E, ‖fderiv ℝ f x‖ₑ
      ≤ ∫⁻ x : E, ∑ j : Fin d, ‖fderiv ℝ f x (b j)‖ₑ := lintegral_mono hnorm_le
    _ = ∑ j : Fin d, ∫⁻ x : E, ‖fderiv ℝ f x (b j)‖ₑ :=
        lintegral_finsetSum' _ fun j _ ↦ hmeas_j j
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal (2 * C * (2 * Real.pi / κ) ^ (((d - 1 : ℕ) : ℝ) / 2)) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = ENNReal.ofReal (2 * (d : ℝ) * C * (2 * Real.pi / κ) ^ (((d - 1 : ℕ) : ℝ) / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        congr 1; ring

/-- Every strongly log-concave density `logConcaveDensity V` (`0 < κ`) belongs to the global
bounded-variation space `TauCeti.MemBV volume ⊤`. -/
theorem StrongConvexOn.memBV_logConcaveDensity {κ : ℝ} {V : E → ℝ}
    (hκ : 0 < κ) (hV : StrongConvexOn Set.univ κ V) :
    TauCeti.MemBV volume ⊤ (logConcaveDensity V) := by
  obtain ⟨x₀, hx₀, _⟩ := hV.existsUnique_isMinOn_univ hκ
  refine TauCeti.memBV_iff.mpr ⟨?_, ?_⟩
  · simpa only [TopologicalSpace.Opens.coe_top, integrableOn_univ] using
      hV.integrable_logConcaveDensity hκ
  · exact (hV.totalVariationOn_logConcaveDensity_le hκ hx₀).trans_lt ENNReal.ofReal_lt_top

end GlobalBV

end
