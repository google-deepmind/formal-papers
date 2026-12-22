/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Point-Distance Distributions on Planar Euclidean Disks

This module establishes exact probability laws, densities, and expectation formulas for Euclidean
point distances under uniform sampling on an open disk `Metric.ball c R` in
`EuclideanSpace ℝ (Fin 2)`:

1. **Uniform disk measure**: conditioned planar Lebesgue measure `uniformDiskMeasure c R`, its
   bridge to `TauCeti.Probability.uniformBallMeasure`, probability normalization, and pushforward
   invariance under translations, nonzero dilations, and linear isometries.
2. **Radial law and normalized squared-radius law**: uniform `(0, 1)` law of
   `x ↦ ‖x - c‖ ^ 2 / R ^ 2` and radial expectation formula against
   `diskRadialDensity R r = 2 * r / R ^ 2` on `(0, R)`.
3. **Radial order-statistic law**: `betaMeasure (k + 1) (K - k)` law for the `k`-th order
   statistic of normalized squared radii and radial expectation formula against
   `diskOrderStatDensity K k R r`.
4. **Exterior-point distance law**: law-of-cosines argument `diskExteriorCosArg R r₁ r` and
   polar-coordinate expectation formula for `‖x - p‖` when `R < ‖p - c‖` against
   `diskExteriorDistDensity R (‖p - c‖ - R) r`.
5. **Pairwise point-distance law**: Hammersley–Crofton chord-length density
   `diskPairwiseDistDensity R r` for the distance `‖q.1 - q.2‖` between two independent uniform
   points in `Metric.ball c R`.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.uniformDiskMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_uniformDiskMeasure`
- `ProbabilityTheory.map_add_left_uniformDiskMeasure`,
  `ProbabilityTheory.map_sub_right_uniformDiskMeasure`,
  `ProbabilityTheory.map_smul_uniformDiskMeasure`,
  `ProbabilityTheory.map_linearIsometryEquiv_uniformDiskMeasure`
- `ProbabilityTheory.diskRadialDensity`,
  `ProbabilityTheory.map_norm_sub_sq_div_sq_uniformDiskMeasure`,
  `ProbabilityTheory.hasLaw_norm_sub_sq_div_sq_uniformDiskMeasure`,
  `ProbabilityTheory.integral_radial_uniformDiskMeasure`,
  `ProbabilityTheory.integral_diskRadialDensity_eq_one`
- `ProbabilityTheory.diskOrderStatDensity`,
  `ProbabilityTheory.map_orderStatistic_norm_sub_sq_div_sq_uniformDiskMeasure`,
  `ProbabilityTheory.integral_orderStatistic_radial_uniformDiskMeasure`,
  `ProbabilityTheory.integral_diskOrderStatDensity_eq_one`
- `ProbabilityTheory.diskExteriorCosArg`, `ProbabilityTheory.diskExteriorDistDensity`,
  `ProbabilityTheory.diskExteriorCosArg_eq_law_of_cosines`,
  `ProbabilityTheory.diskExteriorCosArg_mem_Ioo`,
  `ProbabilityTheory.diskExteriorCosArg_gt_one_of_lt`,
  `ProbabilityTheory.integral_dist_exterior_uniformDiskMeasure`,
  `ProbabilityTheory.integral_diskExteriorDistDensity_eq_one`
- `ProbabilityTheory.diskPairwiseDistDensity`,
  `ProbabilityTheory.integral_dist_pairwise_uniformDiskMeasure`,
  `ProbabilityTheory.integral_diskPairwiseDistDensity_eq_one`

## References

- M. Penrose, *Random Geometric Graphs*, Oxford University Press, 2003,
  DOI `10.1093/acprof:oso/9780198506263.001.0001`.
- S. N. Chiu, D. Stoyan, W. S. Kendall, and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, DOI `10.1002/9781118658222`.
- R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008,
  DOI `10.1007/978-3-540-78859-1`.
* Abdelhamid Salem, Kai-Kit Wong, Chan-Byoung Chae, Yangyang Zhang, *User Clustering for
  STAR-RIS Assisted Full-Duplex NOMA Communication Systems*, arXiv:2401.00447 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Uniform Disk Measure and Isometric Invariance -/

section UniformDiskMeasure

/-- The uniform probability measure on the open planar disk `Metric.ball c R` in
`EuclideanSpace ℝ (Fin 2)`, defined as planar Lebesgue measure conditioned on `Metric.ball c R`. -/
noncomputable def uniformDiskMeasure (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2)))[|Metric.ball c R]

theorem uniformDiskMeasure_def (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    uniformDiskMeasure c R =
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))[|Metric.ball c R] := by rfl

/-- For nonzero radius `R ≠ 0`, `uniformDiskMeasure c R` coincides with
`TauCeti.Probability.uniformBallMeasure c R`. -/
theorem uniformDiskMeasure_eq_uniformBallMeasure (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : R ≠ 0) : uniformDiskMeasure c R = TauCeti.Probability.uniformBallMeasure c R :=
  (TauCeti.Probability.uniformBallMeasure_of_ne_zero hR).symm

/-- For nonpositive radius `R ≤ 0`, `uniformDiskMeasure c R` is the zero measure because
`Metric.ball c R` is empty. -/
theorem uniformDiskMeasure_of_nonpos (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : R ≤ 0) :
    uniformDiskMeasure c R = 0 := by
  rw [uniformDiskMeasure_def, Metric.ball_eq_empty.mpr hR, cond_empty]

/-- For `0 < R`, `uniformDiskMeasure c R` is a Borel probability measure on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isProbabilityMeasure_uniformDiskMeasure (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) : IsProbabilityMeasure (uniformDiskMeasure c R) := by
  rw [uniformDiskMeasure_def]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.ball c R) =
      ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi :=
    EuclideanSpace.volume_ball_fin_two c R
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [hvol]
    exact mul_ne_zero (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hR).ne')
      (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  · rw [hvol]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- Under `uniformDiskMeasure c R` with `0 < R`, points lie in `Metric.ball c R` almost surely. -/
theorem ae_mem_ball_uniformDiskMeasure (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂uniformDiskMeasure c R, x ∈ Metric.ball c R := by
  rw [uniformDiskMeasure_eq_uniformBallMeasure c hR.ne']
  exact TauCeti.Probability.ae_mem_ball_uniformBallMeasure hR

/-- Left translation `x ↦ a + x` pushes `uniformDiskMeasure c R` forward to
`uniformDiskMeasure (a + c) R`. -/
theorem map_add_left_uniformDiskMeasure (a c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (uniformDiskMeasure c R).map (a + ·) = uniformDiskMeasure (a + c) R := by
  rcases le_or_gt R 0 with hR | hR
  · simp [uniformDiskMeasure_of_nonpos _ hR]
  · rw [uniformDiskMeasure_eq_uniformBallMeasure c hR.ne',
      uniformDiskMeasure_eq_uniformBallMeasure (a + c) hR.ne']
    exact TauCeti.Probability.map_const_add_uniformBallMeasure a c R

/-- Centering `x ↦ x - c` pushes `uniformDiskMeasure c R` forward to `uniformDiskMeasure 0 R`. -/
theorem map_sub_right_uniformDiskMeasure (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (uniformDiskMeasure c R).map (· - c) = uniformDiskMeasure 0 R := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - c) = (-c + ·) := by
    funext x; exact sub_eq_neg_add x c
  rw [hfun, map_add_left_uniformDiskMeasure, neg_add_cancel]

/-- Scaling by a nonzero scalar `s ≠ 0` pushes `uniformDiskMeasure c R` forward to
`uniformDiskMeasure (s • c) (|s| * R)`. -/
theorem map_smul_uniformDiskMeasure {s : ℝ} (hs : s ≠ 0) (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (uniformDiskMeasure c R).map (s • ·) = uniformDiskMeasure (s • c) (|s| * R) := by
  rcases le_or_gt R 0 with hR | hR
  · have hsR : |s| * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg s) hR
    simp [uniformDiskMeasure_of_nonpos _ hR, uniformDiskMeasure_of_nonpos _ hsR]
  · have hsR : |s| * R ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hs) hR.ne'
    rw [uniformDiskMeasure_eq_uniformBallMeasure c hR.ne',
      uniformDiskMeasure_eq_uniformBallMeasure (s • c) hsR]
    exact TauCeti.Probability.map_const_smul_uniformBallMeasure hs c R

/-- Every linear isometric equivalence `e` on `EuclideanSpace ℝ (Fin 2)` pushes
`uniformDiskMeasure c R` forward to `uniformDiskMeasure (e c) R`. -/
theorem map_linearIsometryEquiv_uniformDiskMeasure
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (uniformDiskMeasure c R).map e = uniformDiskMeasure (e c) R := by
  rcases le_or_gt R 0 with hR | hR
  · simp [uniformDiskMeasure_of_nonpos _ hR]
  · rw [uniformDiskMeasure_eq_uniformBallMeasure c hR.ne',
      uniformDiskMeasure_eq_uniformBallMeasure (e c) hR.ne']
    exact e.map_uniformBallMeasure c R

end UniformDiskMeasure

/-! ### 2. Radial Law and Normalized Squared-Radius Law -/

section RadialLaw

/-- Radial probability density `2 * r / R ^ 2` on `(0, R)` of the distance `‖x - c‖` for a point
`x` sampled uniformly from `Metric.ball c R`. -/
noncomputable def diskRadialDensity (R r : ℝ) : ℝ :=
  if r ∈ Set.Ioo 0 R then 2 * r / R ^ 2 else 0

theorem diskRadialDensity_def (R r : ℝ) :
    diskRadialDensity R r = if r ∈ Set.Ioo 0 R then 2 * r / R ^ 2 else 0 := by rfl

@[simp, grind =] theorem diskRadialDensity_of_mem_Ioo {R r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    diskRadialDensity R r = 2 * r / R ^ 2 := by
  rw [diskRadialDensity_def, ite_eq_left hr]

@[simp, grind =] theorem diskRadialDensity_of_notMem_Ioo {R r : ℝ} (hr : r ∉ Set.Ioo 0 R) :
    diskRadialDensity R r = 0 := by
  rw [diskRadialDensity_def, ite_eq_right hr]

/-- `diskRadialDensity R r` is nonnegative for all `R, r : ℝ`. -/
theorem diskRadialDensity_nonneg (R r : ℝ) : 0 ≤ diskRadialDensity R r := by
  rw [diskRadialDensity_def]
  split_ifs with hr
  · have hR : 0 < R := hr.1.trans hr.2
    have hr₀ : 0 < r := hr.1
    positivity
  · exact le_rfl

/-- `diskRadialDensity R r` is strictly positive for `r ∈ Set.Ioo 0 R`. -/
theorem diskRadialDensity_pos {R r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    0 < diskRadialDensity R r := by
  rw [diskRadialDensity_of_mem_Ioo hr]
  have hR : 0 < R := hr.1.trans hr.2
  have hr₀ : 0 < r := hr.1
  positivity

/-- Under `uniformDiskMeasure c R` (`0 < R`), the normalized squared radius
`x ↦ ‖x - c‖ ^ 2 / R ^ 2` has pushforward law `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem map_norm_sub_sq_div_sq_uniformDiskMeasure (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) :
    (uniformDiskMeasure c R).map (fun x ↦ ‖x - c‖ ^ 2 / R ^ 2) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  rw [uniformDiskMeasure_eq_uniformBallMeasure c hR.ne']
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - c‖ ^ 2 / R ^ 2) =
      fun x ↦ (‖x - c‖ / R) ^ 2 := by
    funext x; exact (div_pow ‖x - c‖ R 2).symm
  rw [hfun, TauCeti.Probability.map_sq_norm_sub_div_uniformBallMeasure c hR]
  have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [hdim, TauCeti.Probability.betaMeasure_one_one]

/-- Random-variable form of `map_norm_sub_sq_div_sq_uniformDiskMeasure`: under
`uniformDiskMeasure c R` (`0 < R`), `x ↦ ‖x - c‖ ^ 2 / R ^ 2` has law
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem hasLaw_norm_sub_sq_div_sq_uniformDiskMeasure (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) :
    HasLaw (fun x ↦ ‖x - c‖ ^ 2 / R ^ 2) (TauCeti.Probability.uniformMeasure 0 1)
      (uniformDiskMeasure c R) where
  aemeasurable := by fun_prop
  map_eq := map_norm_sub_sq_div_sq_uniformDiskMeasure c hR

private lemma continuous_clamped_radial {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 R)) :
    Continuous fun u : ℝ ↦ g (R * Real.sqrt (max 0 (min u 1))) := by
  refine hg.comp_continuous (by fun_prop) fun u ↦ ⟨by positivity, ?_⟩
  have hle : max 0 (min u 1) ≤ 1 := max_le zero_le_one (min_le_right u 1)
  calc R * Real.sqrt (max 0 (min u 1)) ≤ R * Real.sqrt 1 :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hR
    _ = R := by simp

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f₁ x = f₂ x) :
    ∫ x in a..b, f₁ x = ∫ x in a..b, f₂ x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- Radial expectation formula on a planar disk: for `0 < R` and `g` continuous on `[0, R]`,
integrating `g ‖x - c‖` against `uniformDiskMeasure c R` equals the interval integral against
`diskRadialDensity R`. -/
theorem integral_radial_uniformDiskMeasure (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 R)) :
    ∫ x, g ‖x - c‖ ∂uniformDiskMeasure c R =
      ∫ r in (0 : ℝ)..R, g r * diskRadialDensity R r := by
  let h : ℝ → ℝ := fun u ↦ g (R * Real.sqrt (max 0 (min u 1)))
  have hh : Continuous h := continuous_clamped_radial hR.le hg
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ g ‖x - c‖) =ᵐ[uniformDiskMeasure c R]
      fun x ↦ h (‖x - c‖ ^ 2 / R ^ 2) := by
    filter_upwards [ae_mem_ball_uniformDiskMeasure c hR] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hu0 : 0 ≤ ‖x - c‖ ^ 2 / R ^ 2 := by positivity
    have hu1 : ‖x - c‖ ^ 2 / R ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hR)]
      exact sq_le_sq' (by linarith [norm_nonneg (x - c)]) hx.le
    dsimp only [h]
    rw [min_eq_left hu1, max_eq_right hu0, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR.le, mul_div_cancel₀ _ hR.ne']
  rw [integral_congr_ae hae]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - c‖ ^ 2 / R ^ 2) := by fun_prop
  rw [← integral_map hmeas.aemeasurable hh.aestronglyMeasurable,
    map_norm_sub_sq_div_sq_uniformDiskMeasure c hR,
    TauCeti.Probability.integral_uniformMeasure zero_le_one h, sub_zero, inv_one, one_smul]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R)
    (f := fun r ↦ r ^ 2 / R ^ 2) (f' := fun r ↦ 2 * r / R ^ 2)
    (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).div_const (R ^ 2))
    (by fun_prop) hh
  simp only [zero_pow two_ne_zero, zero_div, div_self (sq_pos_of_pos hR).ne', Function.comp_apply]
    at hsub
  rw [← hsub]
  refine intervalIntegral_congr_Ioo hR.le fun r hr ↦ ?_
  have hu0 : 0 ≤ r ^ 2 / R ^ 2 := by positivity
  have hu1 : r ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hR)]
    exact sq_le_sq' (by linarith [hr.1]) hr.2.le
  dsimp only [h]
  rw [min_eq_left hu1, max_eq_right hu0, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.1.le,
    Real.sqrt_sq hR.le, mul_div_cancel₀ _ hR.ne', diskRadialDensity_of_mem_Ioo hr]

/-- The radial density `diskRadialDensity R` integrates to `1` over `0..R` for `0 < R`. -/
theorem integral_diskRadialDensity_eq_one {R : ℝ} (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, diskRadialDensity R r = 1 := by
  have := isProbabilityMeasure_uniformDiskMeasure 0 hR
  have h := integral_radial_uniformDiskMeasure 0 hR (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  simpa using h.symm

end RadialLaw

/-! ### 3. Radial Order-Statistic Law -/

section RadialOrderStatistics

/-- Probability density on `(0, R)` of the `k`-th order statistic (`0`-indexed among `K` points) of
the distances `‖x i - c‖` for `K` independent uniform points on `Metric.ball c R`. -/
noncomputable def diskOrderStatDensity (K : ℕ) (k : Fin K) (R r : ℝ) : ℝ :=
  if r ∈ Set.Ioo 0 R then
    (K.factorial : ℝ) / ((k.val.factorial : ℝ) * ((K - 1 - k.val).factorial : ℝ)) *
      (2 * r / R ^ 2) * (r ^ 2 / R ^ 2) ^ k.val * (1 - r ^ 2 / R ^ 2) ^ (K - 1 - k.val)
  else 0

theorem diskOrderStatDensity_def (K : ℕ) (k : Fin K) (R r : ℝ) :
    diskOrderStatDensity K k R r =
      if r ∈ Set.Ioo 0 R then
        (K.factorial : ℝ) / ((k.val.factorial : ℝ) * ((K - 1 - k.val).factorial : ℝ)) *
          (2 * r / R ^ 2) * (r ^ 2 / R ^ 2) ^ k.val * (1 - r ^ 2 / R ^ 2) ^ (K - 1 - k.val)
      else 0 := by rfl

@[simp, grind =] theorem diskOrderStatDensity_of_mem_Ioo {K : ℕ} {k : Fin K} {R r : ℝ}
    (hr : r ∈ Set.Ioo 0 R) :
    diskOrderStatDensity K k R r =
      (K.factorial : ℝ) / ((k.val.factorial : ℝ) * ((K - 1 - k.val).factorial : ℝ)) *
        (2 * r / R ^ 2) * (r ^ 2 / R ^ 2) ^ k.val * (1 - r ^ 2 / R ^ 2) ^ (K - 1 - k.val) := by
  rw [diskOrderStatDensity_def, ite_eq_left hr]

@[simp, grind =] theorem diskOrderStatDensity_of_notMem_Ioo {K : ℕ} {k : Fin K} {R r : ℝ}
    (hr : r ∉ Set.Ioo 0 R) : diskOrderStatDensity K k R r = 0 := by
  rw [diskOrderStatDensity_def, ite_eq_right hr]

/-- `diskOrderStatDensity K k R r` is nonnegative for all `K`, `k`, `R`, `r`. -/
theorem diskOrderStatDensity_nonneg (K : ℕ) (k : Fin K) (R r : ℝ) :
    0 ≤ diskOrderStatDensity K k R r := by
  rw [diskOrderStatDensity_def]
  split_ifs with hr
  · have hR : 0 < R := hr.1.trans hr.2
    have hr₀ : 0 < r := hr.1
    have hsub : 0 ≤ 1 - r ^ 2 / R ^ 2 :=
      sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hR)).mpr (sq_le_sq' (by linarith) hr.2.le))
    positivity
  · exact le_rfl

/-- `diskOrderStatDensity K k R r` is strictly positive for `r ∈ Set.Ioo 0 R`. -/
theorem diskOrderStatDensity_pos {K : ℕ} (k : Fin K) {R r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    0 < diskOrderStatDensity K k R r := by
  rw [diskOrderStatDensity_of_mem_Ioo hr]
  have hR : 0 < R := hr.1.trans hr.2
  have hr₀ : 0 < r := hr.1
  have hsub : 0 < 1 - r ^ 2 / R ^ 2 :=
    sub_pos.mpr ((div_lt_one (sq_pos_of_pos hR)).mpr (sq_lt_sq' (by linarith) hr.2))
  have hk0 : (0 : ℝ) < k.val.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk1 : (0 : ℝ) < (K - 1 - k.val).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hK : (0 : ℝ) < K.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Under the `K`-fold product of `uniformDiskMeasure c R` (`0 < R`), the `k`-th order statistic of
`i ↦ ‖x i - c‖ ^ 2 / R ^ 2` has law `betaMeasure ((k : ℝ) + 1) ((K : ℝ) - k)`. -/
theorem map_orderStatistic_norm_sub_sq_div_sq_uniformDiskMeasure
    (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) {K : ℕ} (k : Fin K) :
    (Measure.pi fun _ : Fin K ↦ uniformDiskMeasure c R).map
        (fun x ↦ TauCeti.orderStatistic k (fun i ↦ ‖x i - c‖ ^ 2 / R ^ 2)) =
      betaMeasure ((k : ℝ) + 1) ((K : ℝ) - k) := by
  have := isProbabilityMeasure_uniformDiskMeasure c hR
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y - c‖ ^ 2 / R ^ 2
  have hφ : Measurable φ := by fun_prop
  have hcomp : (fun x : Fin K → EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.orderStatistic k (fun i ↦ φ (x i))) =
      TauCeti.orderStatistic k ∘ fun x i ↦ φ (x i) := rfl
  have hmeas_pi : Measurable (fun (x : Fin K → EuclideanSpace ℝ (Fin 2)) i ↦ φ (x i)) :=
    measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map (TauCeti.measurable_orderStatistic k) hmeas_pi,
    Measure.pi_map_pi fun _ ↦ hφ.aemeasurable,
    show (fun _ : Fin K ↦ (uniformDiskMeasure c R).map φ) =
      fun _ ↦ TauCeti.Probability.uniformMeasure 0 1 by
      funext _; exact map_norm_sub_sq_div_sq_uniformDiskMeasure c hR]
  exact TauCeti.Probability.map_orderStatistic_pi_uniformMeasure k

private lemma one_div_beta_orderStat {K : ℕ} (k : Fin K) :
    1 / beta ((k : ℝ) + 1) ((K : ℝ) - k) =
      (K.factorial : ℝ) / ((k.val.factorial : ℝ) * ((K - 1 - k.val).factorial : ℝ)) := by
  have hsub : ((K : ℝ) - k) = ((K - 1 - k.val : ℕ) : ℝ) + 1 := by
    have hk1 : k.val ≤ K - 1 := Nat.le_sub_one_of_lt k.isLt
    have hK1 : 1 ≤ K := Nat.one_le_of_lt k.isLt
    rw [Nat.cast_sub hk1, Nat.cast_sub hK1]; ring
  have hsum : ((k : ℝ) + 1) + ((K : ℝ) - k) = (K : ℝ) + 1 := by ring
  rw [ProbabilityTheory.beta, hsum, hsub, Real.Gamma_nat_eq_factorial k.val,
    Real.Gamma_nat_eq_factorial (K - 1 - k.val), Real.Gamma_nat_eq_factorial K, one_div_div]

/-- Radial order-statistic expectation formula: for `0 < R` and `g` continuous on `[0, R]`, the
expectation of `g` at the `k`-th order statistic of `(‖x i - c‖)_{i : Fin K}` under the `K`-fold
product of `uniformDiskMeasure c R` equals the interval integral against
`diskOrderStatDensity K k R`. -/
theorem integral_orderStatistic_radial_uniformDiskMeasure
    (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) {K : ℕ} (k : Fin K) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 R)) :
    ∫ x, g (TauCeti.orderStatistic k (fun i ↦ ‖x i - c‖))
        ∂(Measure.pi fun _ : Fin K ↦ uniformDiskMeasure c R) =
      ∫ r in (0 : ℝ)..R, g r * diskOrderStatDensity K k R r := by
  have := isProbabilityMeasure_uniformDiskMeasure c hR
  let μ := Measure.pi fun _ : Fin K ↦ uniformDiskMeasure c R
  let U : (Fin K → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun x ↦ TauCeti.orderStatistic k (fun i ↦ ‖x i - c‖ ^ 2 / R ^ 2)
  have hU_meas : Measurable U := (TauCeti.measurable_orderStatistic k).comp
    (measurable_pi_iff.mpr fun i ↦ by fun_prop)
  let h : ℝ → ℝ := fun u ↦ g (R * Real.sqrt (max 0 (min u 1)))
  have hh : Continuous h := continuous_clamped_radial hR.le hg
  have hmono : Monotone (fun u : ℝ ↦ R * Real.sqrt u) :=
    fun a b hab ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) hR.le
  have hae_ball : ∀ᵐ x ∂μ, ∀ i : Fin K, x i ∈ Metric.ball c R :=
    ae_all_iff.mpr fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ uniformDiskMeasure c R)
        i).quasiMeasurePreserving.ae (ae_mem_ball_uniformDiskMeasure c hR)
  have hae : (fun x ↦ g (TauCeti.orderStatistic k (fun i ↦ ‖x i - c‖))) =ᵐ[μ]
      fun x ↦ h (U x) := by
    filter_upwards [hae_ball] with x hx
    have hcomp : (fun i : Fin K ↦ ‖x i - c‖) =
        (fun u ↦ R * Real.sqrt u) ∘ (fun i ↦ ‖x i - c‖ ^ 2 / R ^ 2) := by
      funext i
      simp only [Function.comp_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq hR.le, mul_div_cancel₀ _ hR.ne']
    rw [hcomp, TauCeti.orderStatistic_comp_of_monotone _ hmono k]
    set j := Tuple.sort (fun i : Fin K ↦ ‖x i - c‖ ^ 2 / R ^ 2) k
    have hxj : ‖x j - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx j
    have hu0 : 0 ≤ U x := by rw [show U x = _ from TauCeti.orderStatistic_def k _]; positivity
    have hu1 : U x ≤ 1 := by
      rw [show U x = ‖x j - c‖ ^ 2 / R ^ 2 from TauCeti.orderStatistic_def k _,
        div_le_one (sq_pos_of_pos hR)]
      exact sq_le_sq' (by linarith [norm_nonneg (x j - c)]) hxj.le
    dsimp only [h]
    rw [min_eq_left hu1, max_eq_right hu0]
  rw [integral_congr_ae hae, ← integral_map hU_meas.aemeasurable hh.aestronglyMeasurable,
    map_orderStatistic_norm_sub_sq_div_sq_uniformDiskMeasure c hR k]
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (K : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr k.isLt)
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha hb h, smul_eq_mul,
    one_div_beta_orderStat k]
  have hb_sub : ((K : ℝ) - k) - 1 = ((K - 1 - k.val : ℕ) : ℝ) := by
    have hk1 : k.val ≤ K - 1 := Nat.le_sub_one_of_lt k.isLt
    have hK1 : 1 ≤ K := Nat.one_le_of_lt k.isLt
    rw [Nat.cast_sub hk1, Nat.cast_sub hK1]; ring
  have hIoo : ∫ u in Set.Ioo (0 : ℝ) 1, (u ^ (((k : ℝ) + 1) - 1) *
        (1 - u) ^ (((K : ℝ) - k) - 1)) • h u =
      ∫ u in (0 : ℝ)..1, u ^ k.val * (1 - u) ^ (K - 1 - k.val) * h u := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [add_sub_cancel_right, hb_sub, Real.rpow_natCast, Real.rpow_natCast, smul_eq_mul]
  rw [hIoo]
  let F : ℝ → ℝ := fun u ↦ u ^ k.val * (1 - u) ^ (K - 1 - k.val) * h u
  have hF : Continuous F := by fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := R)
    (f := fun r ↦ r ^ 2 / R ^ 2) (f' := fun r ↦ 2 * r / R ^ 2)
    (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).div_const (R ^ 2))
    (by fun_prop) hF
  simp only [zero_pow two_ne_zero, zero_div, div_self (sq_pos_of_pos hR).ne', Function.comp_apply]
    at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo hR.le fun r hr ↦ ?_
  have hu0 : 0 ≤ r ^ 2 / R ^ 2 := by positivity
  have hu1 : r ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hR)]
    exact sq_le_sq' (by linarith [hr.1]) hr.2.le
  dsimp only [F, h]
  rw [min_eq_left hu1, max_eq_right hu0, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.1.le,
    Real.sqrt_sq hR.le, mul_div_cancel₀ _ hR.ne', diskOrderStatDensity_of_mem_Ioo hr]
  ring

/-- The radial order-statistic density `diskOrderStatDensity K k R` integrates to `1` over `0..R`
for `0 < R`. -/
theorem integral_diskOrderStatDensity_eq_one {K : ℕ} (k : Fin K) {R : ℝ} (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, diskOrderStatDensity K k R r = 1 := by
  have := isProbabilityMeasure_uniformDiskMeasure 0 hR
  have h := integral_orderStatistic_radial_uniformDiskMeasure 0 hR k
    (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  simpa using h.symm

end RadialOrderStatistics

/-! ### 4. Exterior-Point Distance Law -/

section ExteriorPointDistance

/-- Cosine argument `(r₁ + (r ^ 2 - r₁ ^ 2) / (2 * (R + r₁))) / r` governing the angular arc of
`Metric.ball c R` at distance `r` from an exterior point at boundary gap `r₁ = ‖p - c‖ - R`. -/
noncomputable def diskExteriorCosArg (R r₁ r : ℝ) : ℝ :=
  (r₁ + (r ^ 2 - r₁ ^ 2) / (2 * (R + r₁))) / r

theorem diskExteriorCosArg_def (R r₁ r : ℝ) :
    diskExteriorCosArg R r₁ r = (r₁ + (r ^ 2 - r₁ ^ 2) / (2 * (R + r₁))) / r := by rfl

/-- Law-of-cosines algebraic form of `diskExteriorCosArg R r₁ r` with center distance
`d = R + r₁ > 0`. -/
theorem diskExteriorCosArg_eq_law_of_cosines {R r₁ r : ℝ} (hd : 0 < R + r₁) (hr : r ≠ 0) :
    diskExteriorCosArg R r₁ r = (r ^ 2 + (R + r₁) ^ 2 - R ^ 2) / (2 * (R + r₁) * r) := by
  rw [diskExteriorCosArg_def]
  have hd2 : 2 * (R + r₁) ≠ 0 := by positivity
  field_simp [hd2, hr]
  ring

/-- For `0 < R`, `0 < r₁`, and `r ∈ Set.Ioo r₁ (r₁ + 2 * R)`, the cosine argument
`diskExteriorCosArg R r₁ r` lies strictly in `(-1, 1)`. -/
theorem diskExteriorCosArg_mem_Ioo {R r₁ r : ℝ} (hR : 0 < R) (hr₁ : 0 < r₁)
    (hr : r ∈ Set.Ioo r₁ (r₁ + 2 * R)) :
    diskExteriorCosArg R r₁ r ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hd : 0 < R + r₁ := add_pos hR hr₁
  have hr₀ : 0 < r := hr₁.trans hr.1
  have hden : 0 < 2 * (R + r₁) * r := by positivity
  rw [diskExteriorCosArg_eq_law_of_cosines hd hr₀.ne', Set.mem_Ioo, lt_div_iff₀ hden,
    div_lt_iff₀ hden]
  exact ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩

/-- For `0 < R` and `0 < r < r₁`, `diskExteriorCosArg R r₁ r` strictly exceeds `1`. -/
theorem diskExteriorCosArg_gt_one_of_lt {R r₁ r : ℝ} (hR : 0 < R) (hr₀ : 0 < r) (hr : r < r₁) :
    1 < diskExteriorCosArg R r₁ r := by
  have hd : 0 < R + r₁ := by linarith
  have hden : 0 < 2 * (R + r₁) * r := by positivity
  rw [diskExteriorCosArg_eq_law_of_cosines hd hr₀.ne', one_lt_div hden]
  nlinarith

/-- Probability density on `(r₁, r₁ + 2 * R)` of the Euclidean distance `‖x - p‖` from a uniform
point `x` in `Metric.ball c R` to an exterior point `p` at boundary distance `r₁ = ‖p - c‖ - R`. -/
noncomputable def diskExteriorDistDensity (R r₁ r : ℝ) : ℝ :=
  if r ∈ Set.Ioo r₁ (r₁ + 2 * R) then
    (2 * r / (Real.pi * R ^ 2)) * Real.arccos (diskExteriorCosArg R r₁ r)
  else 0

theorem diskExteriorDistDensity_def (R r₁ r : ℝ) :
    diskExteriorDistDensity R r₁ r =
      if r ∈ Set.Ioo r₁ (r₁ + 2 * R) then
        (2 * r / (Real.pi * R ^ 2)) * Real.arccos (diskExteriorCosArg R r₁ r)
      else 0 := by rfl

@[simp, grind =] theorem diskExteriorDistDensity_of_mem_Ioo {R r₁ r : ℝ}
    (hr : r ∈ Set.Ioo r₁ (r₁ + 2 * R)) :
    diskExteriorDistDensity R r₁ r =
      (2 * r / (Real.pi * R ^ 2)) * Real.arccos (diskExteriorCosArg R r₁ r) := by
  rw [diskExteriorDistDensity_def, ite_eq_left hr]

@[simp, grind =] theorem diskExteriorDistDensity_of_notMem_Ioo {R r₁ r : ℝ}
    (hr : r ∉ Set.Ioo r₁ (r₁ + 2 * R)) : diskExteriorDistDensity R r₁ r = 0 := by
  rw [diskExteriorDistDensity_def, ite_eq_right hr]

/-- For `0 ≤ r₁`, `diskExteriorDistDensity R r₁ r` is nonnegative for all `R, r : ℝ`. -/
theorem diskExteriorDistDensity_nonneg {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (R r : ℝ) :
    0 ≤ diskExteriorDistDensity R r₁ r := by
  rw [diskExteriorDistDensity_def]
  split_ifs with hr
  · have hr₀ : 0 < r := lt_of_le_of_lt hr₁ hr.1
    have hR : 0 < R := by linarith [hr.1, hr.2]
    have hpi : 0 < Real.pi := Real.pi_pos
    have harc : 0 ≤ Real.arccos (diskExteriorCosArg R r₁ r) := Real.arccos_nonneg _
    positivity
  · exact le_rfl

/-- For `0 < R`, `0 < r₁`, and `r ∈ Set.Ioo r₁ (r₁ + 2 * R)`, `diskExteriorDistDensity R r₁ r` is
strictly positive. -/
theorem diskExteriorDistDensity_pos {R r₁ r : ℝ} (hR : 0 < R) (hr₁ : 0 < r₁)
    (hr : r ∈ Set.Ioo r₁ (r₁ + 2 * R)) :
    0 < diskExteriorDistDensity R r₁ r := by
  rw [diskExteriorDistDensity_of_mem_Ioo hr]
  have hr₀ : 0 < r := hr₁.trans hr.1
  have harc : 0 < Real.arccos (diskExteriorCosArg R r₁ r) :=
    Real.arccos_pos.mpr (diskExteriorCosArg_mem_Ioo hR hr₁ hr).2
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma norm_sq_eq_coords (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_coords, vec2_zero, vec2_one]

private noncomputable def rotToFirstAxis (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let c₀ := v 0 / ‖v‖
  let s₀ := v 1 / ‖v‖
  have hcs : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    dsimp only [c₀, s₀]
    rw [div_pow, div_pow, ← add_div, ← norm_sq_eq_coords, div_self (pow_ne_zero 2 hv)]
  { toFun := fun y ↦ vec2 (c₀ * y 0 + s₀ * y 1) (-s₀ * y 0 + c₀ * y 1)
    map_add' := fun x y ↦ by
      ext i; revert i
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [vec2] <;> ring
    map_smul' := fun a y ↦ by
      ext i; revert i
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [vec2] <;> ring
    invFun := fun z ↦ vec2 (c₀ * z 0 - s₀ * z 1) (s₀ * z 0 + c₀ * z 1)
    left_inv := fun y ↦ by
      have hsq := norm_sq_eq_coords v
      ext i; revert i
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp [vec2, c₀, s₀]; field_simp [hv]; linear_combination y.ofLp 0 * hsq.symm
      · simp [vec2, c₀, s₀]; field_simp [hv]; linear_combination y.ofLp 1 * hsq.symm
    right_inv := fun z ↦ by
      have hsq := norm_sq_eq_coords v
      ext i; revert i
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp [vec2, c₀, s₀]; field_simp [hv]; linear_combination z.ofLp 0 * hsq.symm
      · simp [vec2, c₀, s₀]; field_simp [hv]; linear_combination z.ofLp 1 * hsq.symm
    norm_map' := fun y ↦ by
      change ‖vec2 (c₀ * y 0 + s₀ * y 1) (-s₀ * y 0 + c₀ * y 1)‖ = ‖y‖
      rw [norm_vec2, ← Real.sqrt_sq (norm_nonneg y), norm_sq_eq_coords]
      congr 1
      linear_combination (y 0 ^ 2 + y 1 ^ 2) * hcs }

private lemma rotToFirstAxis_self (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≠ 0) :
    rotToFirstAxis v hv v = vec2 ‖v‖ 0 := by
  have hsq := norm_sq_eq_coords v
  ext i; revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp [rotToFirstAxis, vec2]; field_simp [hv]; linear_combination hsq.symm
  · simp [rotToFirstAxis, vec2]; ring

private lemma integral_euclidean_eq_prod (f : ℝ × ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f (x 0, x 1) = ∫ q : ℝ × ℝ, f q := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  simpa [e] using (hmp.integral_comp e.measurableEmbedding f)

private lemma set_cos_gt_eq_Ioo_arccos {α : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1) :
    {θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ α < Real.cos θ} =
      Set.Ioo (-Real.arccos α) (Real.arccos α) := by
  have harc_pos : 0 < Real.arccos α := Real.arccos_pos.mpr hα.2
  have harc_lt_pi : Real.arccos α < Real.pi := Real.arccos_lt_pi.mpr hα.1
  have hcos_arc : Real.cos (Real.arccos α) = α := Real.cos_arccos hα.1.le hα.2.le
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hθ1, hθ2⟩, hcos⟩
    have habs_mem : |θ| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg θ, (abs_lt.mpr ⟨hθ1, hθ2⟩).le⟩
    have harc_mem : Real.arccos α ∈ Set.Icc 0 Real.pi := ⟨harc_pos.le, harc_lt_pi.le⟩
    rw [← Real.cos_abs θ, ← hcos_arc] at hcos
    have hlt : |θ| < Real.arccos α :=
      (Real.strictAntiOn_cos.lt_iff_gt harc_mem habs_mem).mp hcos
    exact abs_lt.mp hlt
  · rintro ⟨h1, h2⟩
    have hθ_pi : θ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith, by linarith⟩
    refine ⟨hθ_pi, ?_⟩
    have habs_lt : |θ| < Real.arccos α := abs_lt.mpr ⟨h1, h2⟩
    have habs_mem : |θ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg θ, (habs_lt.trans harc_lt_pi).le⟩
    have harc_mem : Real.arccos α ∈ Set.Icc 0 Real.pi := ⟨harc_pos.le, harc_lt_pi.le⟩
    rw [← Real.cos_abs θ, ← hcos_arc]
    exact Real.strictAntiOn_cos habs_mem harc_mem habs_lt

/-- Exterior-point distance expectation formula: for `0 < R`, an exterior point `p` with
`R < ‖p - c‖`, and `g` continuous on `[‖p - c‖ - R, ‖p - c‖ + R]`, integrating `g ‖x - p‖` against
`uniformDiskMeasure c R` equals the interval integral against
`diskExteriorDistDensity R (‖p - c‖ - R)`. -/
theorem integral_dist_exterior_uniformDiskMeasure (c p : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) (hp : R < ‖p - c‖) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (‖p - c‖ - R) (‖p - c‖ + R))) :
    ∫ x, g ‖x - p‖ ∂uniformDiskMeasure c R =
      ∫ r in (‖p - c‖ - R)..(‖p - c‖ - R + 2 * R),
        g r * diskExteriorDistDensity R (‖p - c‖ - R) r := by
  set d : ℝ := ‖p - c‖
  set r₁ : ℝ := d - R
  have hr₁ : 0 < r₁ := sub_pos.mpr hp
  have hd : 0 < d := hR.trans hp
  have hd_eq : R + r₁ = d := by ring
  have hright : r₁ + 2 * R = d + R := by ring
  let h : ℝ → ℝ := fun t ↦ g (max r₁ (min t (d + R)))
  have hh : Continuous h := by
    refine hg.comp_continuous (by fun_prop) fun t ↦ ⟨le_max_left _ _, ?_⟩
    exact max_le (by linarith) (min_le_right _ _)
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ g ‖x - p‖) =ᵐ[uniformDiskMeasure c R]
      fun x ↦ h ‖x - p‖ := by
    filter_upwards [ae_mem_ball_uniformDiskMeasure c hR] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hlow : r₁ ≤ ‖x - p‖ := by
      have htri := norm_sub_norm_le (c - p) (c - x)
      rw [norm_sub_rev c p, norm_sub_rev c x, sub_sub_sub_cancel_left] at htri
      linarith
    have hhigh : ‖x - p‖ ≤ d + R := by
      have htri := norm_add_le (x - c) (c - p)
      rw [sub_add_sub_cancel, norm_sub_rev c p] at htri
      linarith
    dsimp only [h]
    rw [min_eq_left hhigh, max_eq_right hlow]
  rw [integral_congr_ae hae]
  have hshift : (uniformDiskMeasure c R).map (fun x ↦ x - p) = uniformDiskMeasure (c - p) R := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - p) = (-p + ·) := by
      funext x; exact sub_eq_neg_add x p
    rw [hfun, map_add_left_uniformDiskMeasure, neg_add_eq_sub]
  rw [← show ∫ y, h ‖y‖ ∂((uniformDiskMeasure c R).map (fun x ↦ x - p)) =
      ∫ x, h ‖x - p‖ ∂uniformDiskMeasure c R from
    integral_map (by fun_prop) (f := fun y ↦ h ‖y‖) (by fun_prop), hshift]
  have hcp_norm : ‖c - p‖ = d := norm_sub_rev c p
  have hcp_ne : ‖c - p‖ ≠ 0 := by rw [hcp_norm]; exact hd.ne'
  let rot := rotToFirstAxis (c - p) hcp_ne
  have hrot_map := map_linearIsometryEquiv_uniformDiskMeasure rot (c - p) R
  rw [rotToFirstAxis_self, hcp_norm] at hrot_map
  rw [← show ∫ z, h ‖z‖ ∂((uniformDiskMeasure (c - p) R).map rot) =
      ∫ y, h ‖y‖ ∂uniformDiskMeasure (c - p) R by
    rw [integral_map rot.continuous.measurable.aemeasurable (f := fun z ↦ h ‖z‖) (by fun_prop)]
    simp_rw [rot.norm_map], hrot_map]
  rw [uniformDiskMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
    EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR.le,
    ← ENNReal.ofReal_mul (sq_nonneg R), ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), mul_comm (R ^ 2) Real.pi, smul_eq_mul,
    ← integral_indicator measurableSet_ball]
  let F : ℝ × ℝ → ℝ := fun q ↦
    if (q.1 - d) ^ 2 + q.2 ^ 2 < R ^ 2 then h (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) else 0
  have hind_eq : ∫ z : EuclideanSpace ℝ (Fin 2),
      (Metric.ball (vec2 d 0) R).indicator (fun z ↦ h ‖z‖) z = ∫ q : ℝ × ℝ, F q := by
    rw [← integral_euclidean_eq_prod F]
    congr 1; funext z
    have hmem : z ∈ Metric.ball (vec2 d 0) R ↔ (z 0 - d) ^ 2 + z 1 ^ 2 < R ^ 2 := by
      rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hR.le, norm_sq_eq_coords]
      simp [vec2]
    have hnorm : ‖z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg z), norm_sq_eq_coords]
    by_cases hz : z ∈ Metric.ball (vec2 d 0) R
    · rw [Set.indicator_of_mem hz, hnorm]; dsimp only [F]
      exact (ite_eq_left (hmem.mp hz)).symm
    · rw [Set.indicator_of_notMem hz]; dsimp only [F]
      exact (ite_eq_right (mt hmem.mpr hz)).symm
  rw [hind_eq, ← integral_comp_polarCoord_symm F]
  let G : ℝ × ℝ → ℝ := fun p ↦
    if p.1 ^ 2 - 2 * d * p.1 * Real.cos p.2 + d ^ 2 < R ^ 2 then p.1 * h p.1 else 0
  have hpolar_congr : ∫ p in polarCoord.target, p.1 • F (polarCoord.symm p) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, G p := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (isOpen_Ioi.prod isOpen_Ioo).measurableSet fun p hp ↦ ?_
    have hr0 : 0 < p.1 := hp.1
    have hrad : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hdist : (p.1 * Real.cos p.2 - d) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
        p.1 ^ 2 - 2 * d * p.1 * Real.cos p.2 + d ^ 2 := by
      linear_combination hrad
    dsimp only [F, G]
    simp only [polarCoord_symm_apply, smul_eq_mul, hdist, hrad, Real.sqrt_sq hr0.le, mul_ite,
      mul_zero]
  rw [hpolar_congr]
  have hG_meas : Measurable G := by
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_lt (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * d * p.1 * Real.cos p.2 + d ^ 2)
      (by fun_prop) measurable_const
  let box : Set (ℝ × ℝ) := Set.Ioo r₁ (d + R) ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hbox_sub : box ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    Set.prod_mono (fun r hr ↦ hr₁.trans hr.1) Subset.rfl
  have hG_zero_off : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p ∉ box → G p = 0 := by
    intro p hp hnot
    dsimp only [G]
    refine ite_eq_right fun hlt ↦ hnot ⟨?_, hp.2⟩
    have hr0 : 0 < p.1 := hp.1
    have hcos_le : Real.cos p.2 ≤ 1 := Real.cos_le_one p.2
    have hprod_le : 2 * d * p.1 * Real.cos p.2 ≤ 2 * d * p.1 * 1 :=
      mul_le_mul_of_nonneg_left hcos_le (by positivity)
    have hsq : (p.1 - d) ^ 2 < R ^ 2 := by nlinarith
    have habs : |p.1 - d| < R := abs_lt_of_sq_lt_sq hsq hR.le
    rw [abs_lt] at habs
    exact ⟨by linarith, by linarith⟩
  have hbox_eq : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, G p = ∫ p in box, G p := by
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    congr 1; funext p
    by_cases hp_in : p ∈ box
    · rw [Set.indicator_of_mem hp_in, Set.indicator_of_mem (hbox_sub hp_in)]
    · rw [Set.indicator_of_notMem hp_in]
      by_cases hp_big : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hp_big, hG_zero_off p hp_big hp_in]
      · rw [Set.indicator_of_notMem hp_big]
  have hG_int_box : IntegrableOn G box ((volume : Measure ℝ).prod volume) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := r₁) (b := d + R)).exists_bound_of_continuousOn
      (continuous_id.mul hh).continuousOn
    have hvol_box : ((volume : Measure ℝ).prod volume) box < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    have : IsFiniteMeasure (((volume : Measure ℝ).prod volume).restrict box) :=
      isFiniteMeasure_restrict.mpr hvol_box.ne
    refine Integrable.of_bound hG_meas.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    dsimp only [G]
    split_ifs
    · exact hM p.1 ⟨hp.1.1.le, hp.1.2.le⟩
    · simpa using (norm_nonneg (r₁ * h r₁)).trans (hM r₁ ⟨le_rfl, by linarith⟩)
  rw [hbox_eq]
  change (Real.pi * R ^ 2)⁻¹ * ∫ p in box, G p ∂(volume : Measure ℝ).prod volume = _
  rw [setIntegral_prod G hG_int_box, ← hright,
    intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [show (Real.pi * R ^ 2)⁻¹ * ∫ r in Set.Ioo r₁ (r₁ + 2 * R),
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, G (r, θ) =
      ∫ r in Set.Ioo r₁ (r₁ + 2 * R),
        (Real.pi * R ^ 2)⁻¹ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, G (r, θ) from
    (integral_const_mul _ _).symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr0 : 0 < r := hr₁.trans hr.1
  have hden : 0 < 2 * d * r := by positivity
  have hα_mem : diskExteriorCosArg R r₁ r ∈ Set.Ioo (-1 : ℝ) 1 :=
    diskExteriorCosArg_mem_Ioo hR hr₁ hr
  have hcos_iff : ∀ θ : ℝ, r ^ 2 - 2 * d * r * Real.cos θ + d ^ 2 < R ^ 2 ↔
      diskExteriorCosArg R r₁ r < Real.cos θ := fun θ ↦ by
    rw [diskExteriorCosArg_eq_law_of_cosines (hd_eq.symm ▸ hd) hr0.ne', hd_eq, div_lt_iff₀ hden]
    constructor <;> intro h1 <;> linarith
  have hslice : ∫ θ in Set.Ioo (-Real.pi) Real.pi, G (r, θ) =
      2 * Real.arccos (diskExteriorCosArg R r₁ r) * (r * h r) := by
    rw [← integral_indicator measurableSet_Ioo]
    let arcSet := Set.Ioo (-Real.arccos (diskExteriorCosArg R r₁ r))
      (Real.arccos (diskExteriorCosArg R r₁ r))
    have hind : Set.indicator (Set.Ioo (-Real.pi) Real.pi) (fun θ ↦ G (r, θ)) =
        Set.indicator arcSet (fun _ ↦ r * h r) := by
      have harc_eq : {θ : ℝ | θ ∈ Set.Ioo (-Real.pi) Real.pi ∧
          diskExteriorCosArg R r₁ r < Real.cos θ} = arcSet := set_cos_gt_eq_Ioo_arccos hα_mem
      funext θ
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · simp only [Set.indicator_of_mem hθ, G, hcos_iff θ]
        by_cases hc : diskExteriorCosArg R r₁ r < Real.cos θ
        · have hm : θ ∈ arcSet := harc_eq ▸ ⟨hθ, hc⟩
          rw [ite_eq_left hc, Set.indicator_of_mem hm]
        · have hnm : θ ∉ arcSet := fun hm ↦ hc ((harc_eq ▸ hm).2)
          rw [ite_eq_right hc, Set.indicator_of_notMem hnm]
      · have hnm : θ ∉ arcSet := fun hm ↦ hθ ((harc_eq ▸ hm).1)
        rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hnm]
    rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo, sub_neg_eq_add, two_mul,
      max_eq_left (by linarith [Real.arccos_nonneg (diskExteriorCosArg R r₁ r)])]
  have hhr : h r = g r := by
    dsimp only [h]
    rw [min_eq_left (by linarith [hr.2]), max_eq_right hr.1.le]
  rw [hslice, hhr, diskExteriorDistDensity_of_mem_Ioo hr]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hpi, hR0]

/-- The exterior-point distance density `diskExteriorDistDensity R r₁` integrates to `1` over
`r₁..(r₁ + 2 * R)` for `0 < R` and `0 < r₁`. -/
theorem integral_diskExteriorDistDensity_eq_one {R r₁ : ℝ} (hR : 0 < R) (hr₁ : 0 < r₁) :
    ∫ r in r₁..(r₁ + 2 * R), diskExteriorDistDensity R r₁ r = 1 := by
  let p : EuclideanSpace ℝ (Fin 2) := vec2 (R + r₁) 0
  have hp_norm : ‖p - 0‖ = R + r₁ := by
    rw [sub_zero, norm_vec2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
  have hp : R < ‖p - 0‖ := by rw [hp_norm]; linarith
  have := isProbabilityMeasure_uniformDiskMeasure 0 hR
  have h := integral_dist_exterior_uniformDiskMeasure 0 p hR hp
    (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  rw [hp_norm, add_sub_cancel_left] at h
  simpa using h.symm

end ExteriorPointDistance

/-! ### 5. Pairwise Point-Distance Law (Hammersley–Crofton Formula) -/

section PairwisePointDistance

/-- Hammersley–Crofton probability density on `(0, 2 * R)` of the Euclidean distance `‖q.1 - q.2‖`
between two independent uniform points in `Metric.ball c R`. -/
noncomputable def diskPairwiseDistDensity (R r : ℝ) : ℝ :=
  if r ∈ Set.Ioo 0 (2 * R) then
    (4 * r / (Real.pi * R ^ 2)) *
      (Real.arccos (r / (2 * R)) - (r / (2 * R)) * Real.sqrt (1 - r ^ 2 / (4 * R ^ 2)))
  else 0

theorem diskPairwiseDistDensity_def (R r : ℝ) :
    diskPairwiseDistDensity R r =
      if r ∈ Set.Ioo 0 (2 * R) then
        (4 * r / (Real.pi * R ^ 2)) *
          (Real.arccos (r / (2 * R)) - (r / (2 * R)) * Real.sqrt (1 - r ^ 2 / (4 * R ^ 2)))
      else 0 := by rfl

@[simp, grind =] theorem diskPairwiseDistDensity_of_mem_Ioo {R r : ℝ}
    (hr : r ∈ Set.Ioo 0 (2 * R)) :
    diskPairwiseDistDensity R r =
      (4 * r / (Real.pi * R ^ 2)) *
        (Real.arccos (r / (2 * R)) - (r / (2 * R)) * Real.sqrt (1 - r ^ 2 / (4 * R ^ 2))) := by
  rw [diskPairwiseDistDensity_def, ite_eq_left hr]

@[simp, grind =] theorem diskPairwiseDistDensity_of_notMem_Ioo {R r : ℝ}
    (hr : r ∉ Set.Ioo 0 (2 * R)) : diskPairwiseDistDensity R r = 0 := by
  rw [diskPairwiseDistDensity_def, ite_eq_right hr]

private lemma hasDerivAt_chordPrim {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * (Real.arccos t - t * Real.sqrt (1 - t ^ 2)))
      (Real.sqrt (1 - u ^ 2)) u := by
  have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hsqrt_ne : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd_arc := Real.hasDerivAt_arccos hu.1.ne' hu.2.ne
  have hd_poly : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
    simpa [neg_mul] using (hasDerivAt_pow 2 u).const_sub 1
  have hd_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
      ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u := hd_poly.sqrt hpos.ne'
  have hd_mul := (hasDerivAt_id u).mul hd_sqrt
  have hd := (hd_arc.sub hd_mul).const_mul (-(1 / 2 : ℝ))
  refine hd.congr_deriv ?_
  dsimp only [id]
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt hpos.le]
  ring

private lemma integral_sqrt_one_sub_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ t in u..1, Real.sqrt (1 - t ^ 2) =
      (1 / 2 : ℝ) * (Real.arccos u - u * Real.sqrt (1 - u ^ 2)) := by
  let F : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * (Real.arccos t - t * Real.sqrt (1 - t ^ 2))
  have hcont : ContinuousOn F (Set.Icc u 1) := by fun_prop
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) volume u 1 :=
    (Continuous.intervalIntegrable (by fun_prop) u 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu1 hcont
    (fun t ht ↦ hasDerivAt_chordPrim ⟨by linarith [ht.1, hu0], ht.2⟩) hint]
  dsimp only [F]
  rw [Real.arccos_one, one_pow, sub_self, Real.sqrt_zero, mul_zero, sub_zero, mul_zero, zero_sub,
    neg_mul, neg_neg]

private lemma arccos_sub_mul_sqrt_pos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.arccos u - u * Real.sqrt (1 - u ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * (Real.arccos t - t * Real.sqrt (1 - t ^ 2))
  have hcont : ContinuousOn F (Set.Icc 0 1) := by fun_prop
  have hsm : StrictMonoOn F (Set.Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_chordPrim ⟨by linarith [ht.1], ht.2⟩).deriv]
      exact Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  have hlt : F u < F 1 := hsm ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu.2
  have hF1 : F 1 = 0 := by
    dsimp only [F]
    rw [Real.arccos_one, one_pow, sub_self, Real.sqrt_zero, mul_zero, sub_zero, mul_zero]
  rw [hF1] at hlt
  dsimp only [F] at hlt
  linarith

/-- `diskPairwiseDistDensity R r` is nonnegative for all `R, r : ℝ`. -/
theorem diskPairwiseDistDensity_nonneg (R r : ℝ) : 0 ≤ diskPairwiseDistDensity R r := by
  rw [diskPairwiseDistDensity_def]
  split_ifs with hr
  · have hR : 0 < R := by linarith [hr.1, hr.2]
    have hr₀ : 0 < r := hr.1
    have hu : r / (2 * R) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr hr.2⟩
    have hsq : (r / (2 * R)) ^ 2 = r ^ 2 / (4 * R ^ 2) := by ring
    have hchord : 0 < Real.arccos (r / (2 * R)) -
        (r / (2 * R)) * Real.sqrt (1 - r ^ 2 / (4 * R ^ 2)) := by
      rw [← hsq]; exact arccos_sub_mul_sqrt_pos hu
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · exact le_rfl

/-- `diskPairwiseDistDensity R r` is strictly positive for `r ∈ Set.Ioo 0 (2 * R)`. -/
theorem diskPairwiseDistDensity_pos {R r : ℝ} (hr : r ∈ Set.Ioo 0 (2 * R)) :
    0 < diskPairwiseDistDensity R r := by
  rw [diskPairwiseDistDensity_of_mem_Ioo hr]
  have hR : 0 < R := by linarith [hr.1, hr.2]
  have hr₀ : 0 < r := hr.1
  have hu : r / (2 * R) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr hr.2⟩
  have hsq : (r / (2 * R)) ^ 2 = r ^ 2 / (4 * R ^ 2) := by ring
  have hchord : 0 < Real.arccos (r / (2 * R)) -
      (r / (2 * R)) * Real.sqrt (1 - r ^ 2 / (4 * R ^ 2)) := by
    rw [← hsq]; exact arccos_sub_mul_sqrt_pos hu
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma volume_real_lens_of_lt {R : ℝ} (hR : 0 < R) (z : EuclideanSpace ℝ (Fin 2))
    (hz : ‖z‖ < 2 * R) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (Metric.ball (-z) R ∩ Metric.ball 0 R) =
      2 * R ^ 2 * (Real.arccos (‖z‖ / (2 * R)) -
        (‖z‖ / (2 * R)) * Real.sqrt (1 - ‖z‖ ^ 2 / (4 * R ^ 2))) := by
  set r := ‖z‖
  rcases eq_or_lt_of_le (norm_nonneg z) with hr0 | hr0
  · have hz0 : z = 0 := norm_eq_zero.mp hr0.symm
    subst hz0
    simp only [r, norm_zero, neg_zero, inter_self, zero_div, Real.arccos_zero, zero_mul, sub_zero]
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (sq_nonneg R), ENNReal.toReal_ofReal (by positivity)]
    ring
  · have hnz : ‖-z‖ ≠ 0 := by rw [norm_neg]; exact hr0.ne'
    let rot := rotToFirstAxis (-z) hnz
    have hpre : rot ⁻¹' (Metric.ball (vec2 r 0) R ∩ Metric.ball 0 R) =
        Metric.ball (-z) R ∩ Metric.ball 0 R := by
      have h1 : rot ⁻¹' Metric.ball (vec2 r 0) R = Metric.ball (-z) R := by
        have hv : rot (-z) = vec2 r 0 := by
          simpa [r, norm_neg] using rotToFirstAxis_self (-z) hnz
        rw [← hv, rot.preimage_ball, rot.symm_apply_apply]
      have h2 : rot ⁻¹' Metric.ball 0 R = Metric.ball 0 R := by
        rw [rot.preimage_ball, map_zero]
      rw [preimage_inter, h1, h2]
    have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (Metric.ball (-z) R ∩ Metric.ball 0 R) =
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (Metric.ball (vec2 r 0) R ∩ Metric.ball 0 R) := by
      rw [measureReal_def, measureReal_def, ← hpre,
        rot.measurePreserving.measure_preimage
          (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet]
    rw [hvol_eq]
    let S : Set (ℝ × ℝ) :=
      {q | (q.1 - r) ^ 2 + q.2 ^ 2 < R ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < R ^ 2}
    have hS_meas : MeasurableSet S :=
      (measurableSet_lt (f := fun q : ℝ × ℝ ↦ (q.1 - r) ^ 2 + q.2 ^ 2)
        (by fun_prop) measurable_const).inter
        (measurableSet_lt (f := fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
          (by fun_prop) measurable_const)
    have hint_lens : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (Metric.ball (vec2 r 0) R ∩ Metric.ball 0 R) =
        ∫ q : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ)) q := by
      have hconst := setIntegral_const (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
        (s := Metric.ball (vec2 r 0) R ∩ Metric.ball 0 R) (1 : ℝ)
      rw [smul_eq_mul, mul_one, ← integral_indicator (measurableSet_ball.inter measurableSet_ball)]
        at hconst
      rw [← hconst, ← integral_euclidean_eq_prod (S.indicator fun _ ↦ (1 : ℝ))]
      congr 1; funext x
      have hx_mem : x ∈ Metric.ball (vec2 r 0) R ∩ Metric.ball 0 R ↔ (x 0, x 1) ∈ S := by
        simp only [mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
          ← sq_lt_sq₀ (norm_nonneg _) hR.le, norm_sq_eq_coords, vec2_zero, vec2_one,
          PiLp.sub_apply, sub_zero, S, mem_ofPred_eq]
      by_cases hx : x ∈ Metric.ball (vec2 r 0) R ∩ Metric.ball 0 R
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hx_mem.mp hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hx_mem.mpr hx)]
    have hS_sub : S ⊆ Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R := fun q hq ↦ by
      have h1 : q.1 ^ 2 < R ^ 2 := by nlinarith [hq.2, sq_nonneg q.2]
      have h2 : q.2 ^ 2 < R ^ 2 := by nlinarith [hq.2, sq_nonneg q.1]
      exact ⟨abs_lt.mp (abs_lt_of_sq_lt_sq h1 hR.le), abs_lt.mp (abs_lt_of_sq_lt_sq h2 hR.le)⟩
    have hS_fin : (volume : Measure (ℝ × ℝ)) S < ⊤ := by
      refine lt_of_le_of_lt (measure_mono hS_sub) ?_
      change (volume : Measure ℝ).prod volume (Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R) < ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    have hS_int : Integrable (S.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ)) (volume.prod volume) :=
      (integrableOn_const hS_fin.ne).integrable_indicator hS_meas
    rw [hint_lens]
    change ∫ q : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ)) q ∂(volume : Measure ℝ).prod volume = _
    rw [integral_prod _ hS_int]
    let slice : ℝ → ℝ := fun x₀ ↦ ∫ x₁ : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (x₀, x₁)
    have hslice_symm : ∀ x₀ : ℝ, slice (r - x₀) = slice x₀ := fun x₀ ↦ by
      dsimp only [slice]
      congr 1; funext x₁
      have hiff : (r - x₀, x₁) ∈ S ↔ (x₀, x₁) ∈ S := by
        simp only [S, mem_ofPred_eq]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases h : (x₀, x₁) ∈ S
      · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
    have hslice_zero_ge : ∀ x₀ : ℝ, R ≤ x₀ → slice x₀ = 0 := fun x₀ hx₀ ↦ by
      dsimp only [slice]
      have hemp : ∀ x₁ : ℝ, S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (x₀, x₁) = 0 := fun x₁ ↦ by
        refine Set.indicator_of_notMem (fun h ↦ ?_) _
        simp only [S, mem_ofPred_eq] at h
        nlinarith [h.2, sq_nonneg x₁, hx₀]
      simp_rw [hemp, integral_zero]
    have hslice_right : ∀ x₀ ∈ Set.Ioo (r / 2) R, slice x₀ = 2 * Real.sqrt (R ^ 2 - x₀ ^ 2) := by
      intro x₀ hx₀
      dsimp only [slice]
      set w := Real.sqrt (R ^ 2 - x₀ ^ 2)
      have hw_pos : 0 < R ^ 2 - x₀ ^ 2 := by nlinarith [hx₀.1, hx₀.2, hr0]
      have hind : (fun x₁ : ℝ ↦ S.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (x₀, x₁)) =
          (Set.Ioo (-w) w).indicator (fun _ ↦ (1 : ℝ)) := by
        funext x₁
        have hiff : (x₀, x₁) ∈ S ↔ x₁ ∈ Set.Ioo (-w) w := by
          simp only [S, mem_ofPred_eq, Set.mem_Ioo]
          constructor
          · rintro ⟨_, h2⟩
            have hsq : x₁ ^ 2 < w ^ 2 := by rw [Real.sq_sqrt hw_pos.le]; linarith
            exact abs_lt.mp (abs_lt_of_sq_lt_sq hsq (Real.sqrt_nonneg _))
          · rintro ⟨h1, h2⟩
            have hx1 : x₁ ^ 2 < R ^ 2 - x₀ ^ 2 := by
              rw [← Real.sq_sqrt hw_pos.le]
              refine sq_lt_sq.mpr ?_
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]
              exact abs_lt.mpr ⟨h1, h2⟩
            exact ⟨by nlinarith [hx₀.1, hr0], by linarith⟩
        by_cases h : x₁ ∈ Set.Ioo (-w) w
        · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
      rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo, sub_neg_eq_add, two_mul, max_eq_left (by positivity)]
    have hslice_int : Integrable slice volume := hS_int.integral_prod_left
    have hcut : ∫ x₀ : ℝ, slice x₀ = ∫ x₀ in (r - R)..R, slice x₀ := by
      have hle : r - R ≤ R := by linarith
      rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hpt : ({r - R} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
        compl_mem_ae_iff.mpr (measure_singleton _)
      filter_upwards [hpt] with x₀ hx₀
      by_cases hmem : x₀ ∈ Set.Ioc (r - R) R
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        rcases lt_or_ge R x₀ with hgt | hleR
        · exact hslice_zero_ge x₀ hgt.le
        · have hlt : x₀ < r - R := lt_of_le_of_ne (not_lt.mp fun h ↦ hmem ⟨h, hleR⟩) hx₀
          rw [← hslice_symm x₀]
          exact hslice_zero_ge (r - x₀) (by linarith)
    rw [hcut, ← intervalIntegral.integral_add_adjacent_intervals
      (b := r / 2) hslice_int.intervalIntegrable hslice_int.intervalIntegrable]
    have hleft_eq : ∫ x₀ in (r - R)..(r / 2), slice x₀ = ∫ t in (r / 2)..R, slice t := by
      calc ∫ x₀ in (r - R)..(r / 2), slice x₀
          = ∫ x₀ in (r - R)..(r / 2), slice (r - x₀) :=
            intervalIntegral.integral_congr fun x₀ _ ↦ (hslice_symm x₀).symm
        _ = ∫ t in (r - (r / 2))..(r - (r - R)), slice t :=
            intervalIntegral.integral_comp_sub_left slice r
        _ = ∫ t in (r / 2)..R, slice t := by ring_nf
    rw [hleft_eq, ← two_mul,
      intervalIntegral_congr_Ioo (by linarith) (fun x₀ hx₀ ↦ hslice_right x₀ hx₀)]
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := r / (2 * R)) (b := 1)
      (f := fun u ↦ R * u) (f' := fun _ ↦ R)
      (fun u _ ↦ by simpa using (hasDerivAt_id u).const_mul R)
      continuousOn_const (by fun_prop : Continuous fun x₀ : ℝ ↦ 2 * Real.sqrt (R ^ 2 - x₀ ^ 2))
    have ha_eq : R * (r / (2 * R)) = r / 2 := by field_simp [hR.ne']
    rw [ha_eq, mul_one] at hsub
    simp only [Function.comp_apply] at hsub
    rw [← hsub]
    have hpull : ∫ x in (r / (2 * R))..1,
        (fun x₀ ↦ 2 * Real.sqrt (R ^ 2 - x₀ ^ 2)) (R * x) * R =
        2 * R ^ 2 * ∫ u in (r / (2 * R))..1, Real.sqrt (1 - u ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only
      have hsq : R ^ 2 - (R * u) ^ 2 = R ^ 2 * (1 - u ^ 2) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
      ring
    have hu0 : 0 ≤ r / (2 * R) := by positivity
    have hu1 : r / (2 * R) ≤ 1 := (div_le_one (by positivity)).mpr hz.le
    have hsq : (r / (2 * R)) ^ 2 = r ^ 2 / (4 * R ^ 2) := by ring
    rw [hpull, integral_sqrt_one_sub_sq hu0 hu1, hsq]
    ring

/-- Hammersley–Crofton pairwise distance expectation formula: for `0 < R` and `g` continuous on
`[0, 2 * R]`, integrating `g ‖q.1 - q.2‖` against the product measure
`(uniformDiskMeasure c R).prod (uniformDiskMeasure c R)` equals the interval integral against
`diskPairwiseDistDensity R`. -/
theorem integral_dist_pairwise_uniformDiskMeasure (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 (2 * R))) :
    ∫ q, g ‖q.1 - q.2‖ ∂((uniformDiskMeasure c R).prod (uniformDiskMeasure c R)) =
      ∫ r in (0 : ℝ)..(2 * R), g r * diskPairwiseDistDensity R r := by
  have := isProbabilityMeasure_uniformDiskMeasure c hR
  have := isProbabilityMeasure_uniformDiskMeasure 0 hR
  let h : ℝ → ℝ := fun t ↦ g (max 0 (min t (2 * R)))
  have hh : Continuous h := by
    refine hg.comp_continuous (by fun_prop) fun t ↦ ⟨le_max_left _ _, ?_⟩
    exact max_le (by positivity) (min_le_right _ _)
  have hae : (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ g ‖q.1 - q.2‖) =ᵐ[
      (uniformDiskMeasure c R).prod (uniformDiskMeasure c R)] fun q ↦ h ‖q.1 - q.2‖ := by
    have hae1 : ∀ᵐ q ∂(uniformDiskMeasure c R).prod (uniformDiskMeasure c R),
        q.1 ∈ Metric.ball c R :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_mem_ball_uniformDiskMeasure c hR)
    have hae2 : ∀ᵐ q ∂(uniformDiskMeasure c R).prod (uniformDiskMeasure c R),
        q.2 ∈ Metric.ball c R :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_mem_ball_uniformDiskMeasure c hR)
    filter_upwards [hae1, hae2] with q hq1 hq2
    rw [Metric.mem_ball, dist_eq_norm] at hq1 hq2
    have hle : ‖q.1 - q.2‖ ≤ 2 * R := by
      have htri := norm_sub_le (q.1 - c) (q.2 - c)
      rw [sub_sub_sub_cancel_right] at htri
      linarith
    dsimp only [h]
    rw [min_eq_left hle, max_eq_right (norm_nonneg _)]
  rw [integral_congr_ae hae]
  have hshift_prod : ((uniformDiskMeasure c R).prod (uniformDiskMeasure c R)).map
      (Prod.map (· - c) (· - c)) =
      (uniformDiskMeasure 0 R).prod (uniformDiskMeasure 0 R) := by
    rw [← Measure.map_prod_map _ _ (f := fun x ↦ x - c) (g := fun x ↦ x - c)
      (by fun_prop) (by fun_prop), map_sub_right_uniformDiskMeasure]
  rw [← show ∫ q, h ‖q.1 - q.2‖ ∂(((uniformDiskMeasure c R).prod (uniformDiskMeasure c R)).map
        (Prod.map (· - c) (· - c))) =
      ∫ q, h ‖q.1 - q.2‖ ∂((uniformDiskMeasure c R).prod (uniformDiskMeasure c R)) by
    rw [integral_map (by fun_prop)
      (f := fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ h ‖q.1 - q.2‖)
      (by fun_prop)]
    congr 1; funext q; simp [sub_sub_sub_cancel_right], hshift_prod]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have h_bound : ∀ t : ℝ, ‖h t‖ ≤ M := fun t ↦
    hM (max 0 (min t (2 * R))) ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
  have hint_prod0 : Integrable
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ h ‖q.1 - q.2‖)
      ((uniformDiskMeasure 0 R).prod (uniformDiskMeasure 0 R)) :=
    Integrable.of_bound (by fun_prop) M (ae_of_all _ fun q ↦ h_bound ‖q.1 - q.2‖)
  rw [integral_prod _ hint_prod0, integral_integral_swap hint_prod0]
  let B₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R
  let oneB : EuclideanSpace ℝ (Fin 2) → ℝ := B₀.indicator fun _ ↦ (1 : ℝ)
  have hvol_B₀ : ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R))⁻¹).toReal =
      (Real.pi * R ^ 2)⁻¹ := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (sq_nonneg R), ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hexpand : ∫ y, (∫ x, h ‖x - y‖ ∂uniformDiskMeasure 0 R) ∂uniformDiskMeasure 0 R =
      ((Real.pi * R ^ 2)⁻¹) ^ 2 *
        ∫ y : EuclideanSpace ℝ (Fin 2), ∫ x : EuclideanSpace ℝ (Fin 2),
          oneB x * oneB y * h ‖x - y‖ := by
    simp_rw [uniformDiskMeasure_def, ProbabilityTheory.cond, integral_smul_measure, hvol_B₀,
      smul_eq_mul, ← integral_indicator measurableSet_ball]
    rw [sq ((Real.pi * R ^ 2)⁻¹), mul_assoc ((Real.pi * R ^ 2)⁻¹)]
    congr 1
    rw [← integral_const_mul]
    congr 1; funext y
    rw [← integral_const_mul]
    by_cases hy : y ∈ B₀
    · have hy' : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := hy
      have hone_y : oneB y = 1 := Set.indicator_of_mem hy _
      rw [Set.indicator_of_mem hy', ← integral_const_mul]
      congr 1; funext x
      rw [hone_y]
      by_cases hx : x ∈ B₀
      · have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := hx
        have hone_x : oneB x = 1 := Set.indicator_of_mem hx _
        rw [Set.indicator_of_mem hx', hone_x]
        ring
      · have hx' : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := hx
        have hone_x : oneB x = 0 := Set.indicator_of_notMem hx _
        rw [Set.indicator_of_notMem hx', hone_x]
        ring
    · have hy' : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := hy
      have hone_y : oneB y = 0 := Set.indicator_of_notMem hy _
      rw [Set.indicator_of_notMem hy']
      have hz : ∀ x : EuclideanSpace ℝ (Fin 2),
          (Real.pi * R ^ 2)⁻¹ * (oneB x * oneB y * h ‖x - y‖) = 0 := fun x ↦ by
        rw [hone_y]; ring
      simp_rw [hz, integral_zero]
  rw [hexpand]
  have hinner_shift : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∫ x : EuclideanSpace ℝ (Fin 2), oneB x * oneB y * h ‖x - y‖ =
      ∫ z : EuclideanSpace ℝ (Fin 2), oneB (z + y) * oneB y * h ‖z‖ := by
    intro y
    have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2))) y
    have hemb : MeasurableEmbedding (fun z : EuclideanSpace ℝ (Fin 2) ↦ z + y) :=
      (Homeomorph.addRight y).measurableEmbedding
    rw [← hmp.integral_comp hemb (fun x ↦ oneB x * oneB y * h ‖x - y‖)]
    simp only [add_sub_cancel_right]
  simp_rw [hinner_shift]
  let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y z ↦ oneB (z + y) * oneB y * h ‖z‖
  have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
    let D : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      B₀ ×ˢ Metric.ball 0 (2 * R)
    have hD_meas : MeasurableSet D := measurableSet_ball.prod measurableSet_ball
    have hD_fin : (volume.prod volume) D < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
    have honeB_meas : Measurable oneB := measurable_const.indicator measurableSet_ball
    have hK_meas : Measurable (Function.uncurry K) := by
      refine (honeB_meas.comp (measurable_snd.add measurable_fst)).mul
        (honeB_meas.comp measurable_fst) |>.mul ?_
      exact hh.measurable.comp (continuous_norm.measurable.comp measurable_snd)
    have hK_supp : Function.uncurry K = D.indicator (Function.uncurry K) := by
      funext p
      by_cases hp : p ∈ D
      · exact (Set.indicator_of_mem hp _).symm
      · rw [Set.indicator_of_notMem hp]
        dsimp only [Function.uncurry, K]
        by_cases hy : p.1 ∈ B₀
        · have hz : p.2 + p.1 ∉ B₀ := fun hzy ↦ hp ⟨hy, by
            dsimp only [B₀] at hy hzy
            rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hy hzy ⊢
            have htri := norm_sub_le (p.2 + p.1) p.1
            rw [add_sub_cancel_right] at htri
            linarith⟩
          have hone_z : oneB (p.2 + p.1) = 0 := Set.indicator_of_notMem hz _
          rw [hone_z, zero_mul, zero_mul]
        · have hone_y : oneB p.1 = 0 := Set.indicator_of_notMem hy _
          rw [hone_y, mul_zero, zero_mul]
    rw [hK_supp]
    have : IsFiniteMeasure ((volume.prod volume).restrict D) :=
      isFiniteMeasure_restrict.mpr hD_fin.ne
    have hK_on : IntegrableOn (Function.uncurry K) D (volume.prod volume) := by
      refine Integrable.of_bound hK_meas.aestronglyMeasurable (max M 0) ?_
      refine ae_of_all _ fun p ↦ ?_
      dsimp only [Function.uncurry, K]
      by_cases h1 : p.2 + p.1 ∈ B₀ <;> by_cases h2 : p.1 ∈ B₀
      · have ho1 : oneB (p.2 + p.1) = 1 := Set.indicator_of_mem h1 _
        have ho2 : oneB p.1 = 1 := Set.indicator_of_mem h2 _
        rw [ho1, ho2, one_mul, one_mul]
        exact (h_bound ‖p.2‖).trans (le_max_left M 0)
      · have ho2 : oneB p.1 = 0 := Set.indicator_of_notMem h2 _
        rw [ho2, mul_zero, zero_mul, norm_zero]
        exact le_max_right M 0
      · have ho1 : oneB (p.2 + p.1) = 0 := Set.indicator_of_notMem h1 _
        rw [ho1, zero_mul, zero_mul, norm_zero]
        exact le_max_right M 0
      · have ho1 : oneB (p.2 + p.1) = 0 := Set.indicator_of_notMem h1 _
        rw [ho1, zero_mul, zero_mul, norm_zero]
        exact le_max_right M 0
    exact hK_on.integrable_indicator hD_meas
  rw [show (∫ y, ∫ z, oneB (z + y) * oneB y * h ‖z‖) =
      ∫ y, ∫ z, K y z from rfl, integral_integral_swap hK_int]
  have hK_z : ∀ z : EuclideanSpace ℝ (Fin 2),
      ∫ y : EuclideanSpace ℝ (Fin 2), K y z =
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (Metric.ball (-z) R ∩ B₀) * h ‖z‖ := by
    intro z
    dsimp only [K]
    rw [integral_mul_const]
    congr 1
    have hind : (fun y : EuclideanSpace ℝ (Fin 2) ↦ oneB (z + y) * oneB y) =
        (Metric.ball (-z) R ∩ B₀).indicator (fun _ ↦ (1 : ℝ)) := by
      funext y
      have hzy : z + y ∈ B₀ ↔ y ∈ Metric.ball (-z) R := by
        dsimp only [B₀]
        simp [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm]
      by_cases h : y ∈ Metric.ball (-z) R ∩ B₀
      · have ho1 : oneB (z + y) = 1 := Set.indicator_of_mem (hzy.mpr h.1) _
        have ho2 : oneB y = 1 := Set.indicator_of_mem h.2 _
        rw [ho1, ho2, one_mul, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]
        by_cases h2 : y ∈ B₀
        · have h1 : y ∉ Metric.ball (-z) R := fun h1 ↦ h ⟨h1, h2⟩
          have ho1 : oneB (z + y) = 0 := Set.indicator_of_notMem (mt hzy.mp h1) _
          rw [ho1, zero_mul]
        · have ho2 : oneB y = 0 := Set.indicator_of_notMem h2 _
          rw [ho2, mul_zero]
    rw [hind, integral_indicator (measurableSet_ball.inter measurableSet_ball), setIntegral_const,
      smul_eq_mul, mul_one]
  simp_rw [hK_z]
  let Φ : ℝ → ℝ := fun r ↦
    2 * R ^ 2 * (Real.arccos (r / (2 * R)) -
      (r / (2 * R)) * Real.sqrt (1 - r ^ 2 / (4 * R ^ 2))) * g r
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 (2 * R)) :=
    (ContinuousOn.mul (by fun_prop) hg)
  have h2R : 0 < 2 * R := by positivity
  have h_eq_ind : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball (-z) R ∩ B₀) * h ‖z‖) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)).indicator (fun z ↦ Φ ‖z‖) := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)
    · rw [Set.indicator_of_mem hz]
      have hlt : ‖z‖ < 2 * R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hhz : h ‖z‖ = g ‖z‖ := by
        dsimp only [h]; rw [min_eq_left hlt.le, max_eq_right (norm_nonneg z)]
      rw [hhz, volume_real_lens_of_lt hR z hlt]
    · rw [Set.indicator_of_notMem hz]
      have hge : 2 * R ≤ ‖z‖ := not_lt.mp fun hlt ↦ hz (by simpa using hlt)
      have hemp : Metric.ball (-z) R ∩ B₀ = ∅ := by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hy1 hy2
        dsimp only [B₀] at hy2
        rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hy1
        rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hy2
        have htri := norm_sub_le (y + z) y
        rw [add_sub_cancel_left] at htri
        linarith
      rw [hemp, measureReal_empty, zero_mul]
  rw [h_eq_ind, integral_indicator measurableSet_ball]
  have h_unif2R : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R), Φ ‖z‖ =
      4 * Real.pi * R ^ 2 * ∫ z, Φ ‖z - 0‖ ∂uniformDiskMeasure 0 (2 * R) := by
    rw [uniformDiskMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
      EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow h2R.le,
      ← ENNReal.ofReal_mul (sq_nonneg (2 * R)), ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc]
    have hmul : 4 * Real.pi * R ^ 2 * ((2 * R) ^ 2 * Real.pi)⁻¹ = 1 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hR0 : R ≠ 0 := hR.ne'
      field_simp [hpi, hR0]; ring
    rw [hmul, one_mul]
    simp_rw [sub_zero]
  rw [h_unif2R, integral_radial_uniformDiskMeasure 0 h2R hΦ_cont, ← mul_assoc,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo h2R.le fun r hr ↦ ?_
  rw [diskRadialDensity_of_mem_Ioo hr, diskPairwiseDistDensity_of_mem_Ioo hr]
  dsimp only [Φ]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hpi, hR0]

/-- The pairwise distance density `diskPairwiseDistDensity R` integrates to `1` over `0..(2 * R)`
for `0 < R`. -/
theorem integral_diskPairwiseDistDensity_eq_one {R : ℝ} (hR : 0 < R) :
    ∫ r in (0 : ℝ)..(2 * R), diskPairwiseDistDensity R r = 1 := by
  have := isProbabilityMeasure_uniformDiskMeasure 0 hR
  have h := integral_dist_pairwise_uniformDiskMeasure 0 hR
    (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  simpa using h.symm

end PairwisePointDistance

end ProbabilityTheory
