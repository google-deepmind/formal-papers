module

public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Smoothing and Stokes Gradient Identity

Zeroth-order spherical smoothing and one-point spherical gradient estimation on finite-dimensional
real inner product spaces, built on `TauCeti.Probability.{uniformSphereMeasure,uniformBallMeasure}`
and `NonsmoothOptimization.ballSmoothedFun`, establishing the polar Stokes identity relating
spherical boundary integrals of `f` to unit-ball volume averages of `gradient f`, together with
differentiability of `ballSmoothedFun` on local balls, Lipschitz gradient bias and second-moment
bounds, and two-dimensional quadratic unbiasedness and variance-blowup witnesses under standard Lean
axioms.

## Main declarations

* `Optimization.sphericalGradEst`: one-point spherical gradient estimator
  `(((Module.finrank ℝ E : ℝ) / δ) * f (x + δ • u)) • u` for `u` on `Metric.sphere (0 : E) 1`.
* `Optimization.integral_sphericalGradEst_eq_integral_gradient`,
  `Optimization.integral_sphericalGradEst_eq_integral_gradient_of_lipschitz`,
  `Optimization.hasFDerivAt_ballSmoothedFun`,
  `Optimization.gradient_ballSmoothedFun_eq_integral_sphericalGradEst`: Stokes polar
  spherical gradient identity and local-ball Fréchet gradient formula for
  `NonsmoothOptimization.ballSmoothedFun`.
* `Optimization.norm_integral_sphericalGradEst_sub_gradient_le`,
  `Optimization.integral_norm_sphericalGradEst_sq_le`: `L * δ` first-order smoothing bias bound
  under `L`-Lipschitz gradients and `(dim E * M / δ) ^ 2` spherical second-moment bound.
* `Optimization.exists_euclideanPlane_quadratic_sphericalGradEst_unbiased`,
  `Optimization.exists_euclideanPlane_sphericalGradEst_variance_blowup`: nontrivial witnesses on
  `EuclideanSpace ℝ (Fin 2)` verifying exact unbiasedness on `f(y) = 1 - (1 / 2) * ‖y‖ ^ 2` and
  sharp `1 / δ ^ 2` second-moment blowup as `δ → 0⁺` when `f(0) ≠ 0`.

## Formalization notes

None.

## References

* Wenting Liu, Jinlong Lei, Peng Yi, Yiguang Hong, *No-regret learning for repeated
  non-cooperative games with lossy bandits*, arXiv:2205.06968 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set Topology
open TauCeti.Probability (uniformSphereMeasure uniformSphereMeasure_def uniformBallMeasure
  uniformBallMeasure_of_ne_zero isProbabilityMeasure_uniformBallMeasure
  ae_mem_ball_uniformBallMeasure memLp_id_uniformBallMeasure integral_id_uniformBallMeasure)
open scoped ENNReal NNReal InnerProductSpace

namespace Optimization

/-! ### 1. One-Point Spherical Gradient Estimator -/

section Definitions

/-- One-point spherical gradient estimator `((dim E / δ) * f (x + δ • u)) • u` for `u` on the
unit sphere `Metric.sphere (0 : E) 1`. -/
def sphericalGradEst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (f : E → ℝ) (x : E) (u : Metric.sphere (0 : E) 1) : E :=
  (((Module.finrank ℝ E : ℝ) / δ) * f (x + δ • (u : E))) • (u : E)

/-- Unapplied definitional unfolding of `Optimization.sphericalGradEst`. -/
theorem sphericalGradEst_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (f : E → ℝ) (x : E) :
    sphericalGradEst E δ f x = fun u : Metric.sphere (0 : E) 1 ↦
      (((Module.finrank ℝ E : ℝ) / δ) * f (x + δ • (u : E))) • (u : E) := (rfl)

/-- Pointwise evaluation of `Optimization.sphericalGradEst`. -/
@[simp, grind =]
theorem sphericalGradEst_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (f : E → ℝ) (x : E) (u : Metric.sphere (0 : E) 1) :
    sphericalGradEst E δ f x u =
      (((Module.finrank ℝ E : ℝ) / δ) * f (x + δ • (u : E))) • (u : E) := (rfl)

end Definitions

/-! ### 3. Stokes / Polar Spherical Gradient Identity -/

section StokesGradientIdentity

private lemma ray_mem_shifted_ball_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) {r t : ℝ} (hr : 0 < r) (ht : |t| < r)
    (u : Metric.sphere (0 : E) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ • (u : E) ∈ Metric.ball (t • v) r ↔
      ρ < t * ⟪(u : E), v⟫_ℝ + Real.sqrt (r ^ 2 - t ^ 2 * (1 - ⟪(u : E), v⟫_ℝ ^ 2)) := by
  set s : ℝ := ⟪(u : E), v⟫_ℝ
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hs_abs : |s| ≤ 1 := by
    simpa [s, hu, hv] using abs_real_inner_le_norm (u : E) v
  have hs_sq : s ^ 2 ≤ 1 := by
    have h1 := sq_le_sq.mpr (by simpa using hs_abs : |s| ≤ |1|)
    simpa using h1
  have hs_sq_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have ht_sq : t ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr])
  have hdisc_pos : 0 < r ^ 2 - t ^ 2 * (1 - s ^ 2) := by
    have hle : t ^ 2 * (1 - s ^ 2) ≤ t ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    linarith
  have hnorm_sq : ‖ρ • (u : E) - t • v‖ ^ 2 = (ρ - t * s) ^ 2 + t ^ 2 * (1 - s ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
      Real.norm_of_nonneg hρ.le, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hball : ρ • (u : E) ∈ Metric.ball (t • v) r ↔ ‖ρ • (u : E) - t • v‖ ^ 2 < r ^ 2 := by
    rw [mem_ball, dist_eq_norm]
    exact ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]),
      fun h ↦ by
        have habs := sq_lt_sq.mp h
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr] at habs⟩
  rw [hball, hnorm_sq]
  set D : ℝ := Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2))
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hdisc_pos
  have hD_sq : D ^ 2 = r ^ 2 - t ^ 2 * (1 - s ^ 2) := Real.sq_sqrt hdisc_pos.le
  constructor
  · intro hlt
    have hsq : (ρ - t * s) ^ 2 < D ^ 2 := by linarith
    have habs : |ρ - t * s| < D := by
      have h0 := sq_lt_sq.mp hsq
      rwa [abs_of_pos hD_pos] at h0
    linarith [(abs_lt.mp habs).2]
  · intro hlt
    have hupper : ρ - t * s < D := by linarith
    have hlower : -D < ρ - t * s := by
      have hts_sq : (t * s) ^ 2 < D ^ 2 := by
        rw [hD_sq]
        nlinarith [sq_nonneg t]
      have hts_abs : |t * s| < D := by
        have h0 := sq_lt_sq.mp hts_sq
        rwa [abs_of_pos hD_pos] at h0
      have hts_lt : t * s < D := (abs_lt.mp hts_abs).2
      linarith
    have habs : |ρ - t * s| < D := abs_lt.mpr ⟨hlower, hupper⟩
    have hsq : (ρ - t * s) ^ 2 < D ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos hD_pos])
    linarith

private lemma polarRadius_pos_and_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) {r t : ℝ} (hr0 : 0 < r)
    (ht_half : |t| < r / 2) (ht_one : |t| < 1 - r) (u : Metric.sphere (0 : E) 1) :
    let s := ⟪(u : E), v⟫_ℝ
    let R := t * s + Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2))
    0 < R ∧ R < 1 := by
  intro s R
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hs_abs : |s| ≤ 1 := by simpa [s, hu, hv] using abs_real_inner_le_norm (u : E) v
  have hs_sq : s ^ 2 ≤ 1 := by
    have h1 := sq_le_sq.mpr (by simpa using hs_abs : |s| ≤ |1|)
    simpa using h1
  have hs_sq_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have ht_r : |t| < r := lt_trans ht_half (by linarith)
  have ht_sq : t ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr0])
  have hdisc_pos : 0 < r ^ 2 - t ^ 2 * (1 - s ^ 2) := by
    have hle : t ^ 2 * (1 - s ^ 2) ≤ t ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    linarith
  have hts_abs : |t * s| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) hs_abs
  have hsqrt_gt : |t * s| < Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2)) := by
    have hsq : (t * s) ^ 2 < r ^ 2 - t ^ 2 * (1 - s ^ 2) := by nlinarith [sq_nonneg t]
    have h0 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq_eq_abs] at h0
  have hR_pos : 0 < R := by
    have hgt : -Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2)) < t * s := (abs_lt.mp hsqrt_gt).1
    dsimp [R]
    linarith
  have hsqrt_le : Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2)) ≤ r := by
    have hle : r ^ 2 - t ^ 2 * (1 - s ^ 2) ≤ r ^ 2 := by
      have : 0 ≤ t ^ 2 * (1 - s ^ 2) := mul_nonneg (sq_nonneg t) (by linarith)
      linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hr0.le)
  have hR_lt_one : R < 1 := by
    have hts_le : t * s ≤ |t| := (le_abs_self _).trans hts_abs
    dsimp [R]
    linarith
  exact ⟨hR_pos, hR_lt_one⟩

private lemma hasDerivAt_polarRadius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) {r t : ℝ} (hr0 : 0 < r) (ht : |t| < r / 2)
    (u : Metric.sphere (0 : E) 1) :
    let s := ⟪(u : E), v⟫_ℝ
    HasDerivAt (fun τ : ℝ ↦ τ * s + Real.sqrt (r ^ 2 - τ ^ 2 * (1 - s ^ 2)))
      (s - t * (1 - s ^ 2) / Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2))) t ∧
      ‖s - t * (1 - s ^ 2) / Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2))‖ ≤ 3 := by
  intro s
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hs_abs : |s| ≤ 1 := by simpa [s, hu, hv] using abs_real_inner_le_norm (u : E) v
  have hs_sq : s ^ 2 ≤ 1 := by
    have h1 := sq_le_sq.mpr (by simpa using hs_abs : |s| ≤ |1|)
    simpa using h1
  have hs_sq_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have ht_sq : t ^ 2 < (r / 2) ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos (half_pos hr0)])
  have hdisc_lower : (3 / 4 : ℝ) * r ^ 2 ≤ r ^ 2 - t ^ 2 * (1 - s ^ 2) := by
    have hle : t ^ 2 * (1 - s ^ 2) ≤ t ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    nlinarith
  have hdisc_pos : 0 < r ^ 2 - t ^ 2 * (1 - s ^ 2) := by nlinarith [sq_pos_of_pos hr0]
  have hpoly : HasDerivAt (fun τ : ℝ ↦ r ^ 2 - τ ^ 2 * (1 - s ^ 2))
      (-(2 * t * (1 - s ^ 2))) t := by
    have hsq_deriv : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    have hmul : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 * (1 - s ^ 2))
        (2 * t * (1 - s ^ 2)) t := by
      simpa [mul_assoc] using hsq_deriv.mul_const (1 - s ^ 2)
    simpa using (hasDerivAt_const t (r ^ 2)).fun_sub hmul
  have hsqrt : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (r ^ 2 - τ ^ 2 * (1 - s ^ 2)))
      (-(t * (1 - s ^ 2)) / Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2))) t := by
    have h0 := hpoly.sqrt hdisc_pos.ne'
    refine h0.congr_deriv ?_
    have hne : Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hdisc_pos).ne'
    field_simp [hne]
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ * s) s t := by
    simpa using (hasDerivAt_id t).mul_const s
  have hderiv : HasDerivAt (fun τ : ℝ ↦ τ * s + Real.sqrt (r ^ 2 - τ ^ 2 * (1 - s ^ 2)))
      (s - t * (1 - s ^ 2) / Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2))) t := by
    simpa [sub_eq_add_neg, neg_div] using hlin.fun_add hsqrt
  refine ⟨hderiv, ?_⟩
  rw [Real.norm_eq_abs]
  have hsqrt_ge : r / 2 ≤ Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2)) := by
    have hquarter : (r / 2) ^ 2 ≤ r ^ 2 - t ^ 2 * (1 - s ^ 2) := by nlinarith
    exact (Real.sqrt_sq (half_pos hr0).le).symm.trans_le (Real.sqrt_le_sqrt hquarter)
  have hfrac_le : |t * (1 - s ^ 2) / Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2))| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hdisc_pos),
      abs_of_nonneg (by linarith : 0 ≤ 1 - s ^ 2),
      div_le_one (Real.sqrt_pos.mpr hdisc_pos)]
    have h1 : |t| * (1 - s ^ 2) ≤ |t| * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    linarith
  calc |s - t * (1 - s ^ 2) / Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2))|
      ≤ |s| + |t * (1 - s ^ 2) / Real.sqrt (r ^ 2 - t ^ 2 * (1 - s ^ 2))| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add hs_abs hfrac_le
    _ ≤ 3 := by norm_num

private lemma integral_inner_right_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : α → E} (hg : Integrable g μ) (v : E) :
    ∫ a, ⟪g a, v⟫_ℝ ∂μ = ⟪∫ a, g a ∂μ, v⟫_ℝ := by
  have h := ((InnerProductSpace.toDual ℝ E v : E →L[ℝ] ℝ)).integral_comp_comm hg
  simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h

private lemma stokes_interior_ball_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ} {x v : E} (hv : ‖v‖ = 1)
    (hf_cont : ContinuousOn f (Metric.closedBall x δ))
    (hf_diff : ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ f y)
    (hf_grad_cont : ContinuousOn (gradient f) (Metric.ball x δ))
    {M : ℝ} (hf_grad_bdd : ∀ y ∈ Metric.ball x δ, ‖gradient f y‖ ≤ M)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    δ * ∫ w in Metric.ball (0 : E) r, ⟪gradient f (x + δ • w), v⟫_ℝ =
      r ^ (Module.finrank ℝ E - 1) *
        ∫ u : Metric.sphere (0 : E) 1,
          f (x + δ • (r • (u : E))) * ⟪(u : E), v⟫_ℝ ∂(volume : Measure E).toSphere := by
  set φ : E → ℝ := fun y ↦ f (x + δ • y)
  have hshift_cont : Continuous (fun y : E ↦ x + δ • y) :=
    continuous_const.add (continuous_const.smul continuous_id)
  have hφ_cont : ContinuousOn φ (Metric.closedBall (0 : E) 1) := by
    refine hf_cont.comp hshift_cont.continuousOn fun y hy ↦ ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le (mem_closedBall_zero_iff.mp hy)
  obtain ⟨Cφ, hCφ_raw⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hφ_cont
  set C : ℝ := max Cφ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hφ_bdd : ∀ y ∈ Metric.closedBall (0 : E) 1, ‖φ y‖ ≤ C := fun y hy ↦
    (hCφ_raw y hy).trans (le_max_left _ _)
  set η : ℝ := min (r / 2) ((1 - r) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr0) (half_pos (sub_pos.mpr hr1))
  have hball_sub : ∀ t ∈ Metric.ball (0 : ℝ) η,
      Metric.ball (t • v) r ⊆ Metric.ball (0 : E) 1 := by
    intro t ht y hy
    have ht_lt : |t| < (1 - r) / 2 := (mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)
    rw [mem_ball_zero_iff]
    have hy_lt : ‖y - t • v‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - t • v) + t • v‖ := by abel_nf
      _ ≤ ‖y - t • v‖ + ‖t • v‖ := norm_add_le _ _
      _ = ‖y - t • v‖ + |t| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
      _ < r + (1 - r) / 2 := add_lt_add hy_lt ht_lt
      _ < 1 := by linarith
  set Φ : ℝ → ℝ := fun t ↦ ∫ y in Metric.ball (t • v) r, φ y
  -- First representation: translation y = t • v + w and differentiation under the integral sign.
  have hΦ_trans : ∀ t : ℝ, Φ t = ∫ w in Metric.ball (0 : E) r, φ (t • v + w) := fun t ↦ by
    have hpre : (fun w : E ↦ t • v + w) ⁻¹' Metric.ball (t • v) r = Metric.ball (0 : E) r := by
      ext w
      simp [mem_ball, dist_eq_norm]
    have h := integral_add_left_eq_self (μ := (volume : Measure E))
      (fun y : E ↦ (Metric.ball (t • v) r).indicator φ y) (t • v)
    rw [integral_indicator measurableSet_ball] at h
    have hind : (fun w : E ↦ (Metric.ball (t • v) r).indicator φ (t • v + w)) =
        (Metric.ball (0 : E) r).indicator (fun w ↦ φ (t • v + w)) := by
      ext w
      by_cases hw : w ∈ Metric.ball (0 : E) r
      · have hmem : t • v + w ∈ Metric.ball (t • v) r := by rwa [← mem_preimage, hpre]
        simp [hw, hmem]
      · have hmem : t • v + w ∉ Metric.ball (t • v) r := by rwa [← mem_preimage, hpre]
        simp [hw, hmem]
    simp_rw [hind, integral_indicator measurableSet_ball] at h
    exact h.symm
  set μr : Measure E := (volume : Measure E).restrict (Metric.ball (0 : E) r)
  have hμr_fin : IsFiniteMeasure μr :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hderiv1 : HasDerivAt Φ
      (∫ w in Metric.ball (0 : E) r, δ * ⟪gradient f (x + δ • w), v⟫_ℝ) 0 := by
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μr)
      (F := fun t w ↦ φ (t • v + w))
      (F' := fun t w ↦ δ * ⟪gradient f (x + δ • (t • v + w)), v⟫_ℝ)
      (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) η) (bound := fun _ ↦ δ * M)
      (Metric.ball_mem_nhds 0 hη_pos)
      (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη_pos] with t ht
        have hcont_t : ContinuousOn (fun w : E ↦ φ (t • v + w)) (Metric.ball (0 : E) r) := by
          refine hφ_cont.comp (continuous_const.add continuous_id).continuousOn fun w hw ↦ ?_
          refine ball_subset_closedBall (hball_sub t ht ?_)
          simpa [mem_ball, dist_eq_norm] using hw
        exact hcont_t.aestronglyMeasurable measurableSet_ball)
      (by
        refine Integrable.of_bound ?_ C ?_
        · have hcont_0 : ContinuousOn (fun w : E ↦ φ ((0 : ℝ) • v + w))
              (Metric.ball (0 : E) r) := by
            refine hφ_cont.comp (continuous_const.add continuous_id).continuousOn fun w hw ↦ ?_
            simp only [zero_smul, zero_add]
            exact ball_subset_closedBall (Metric.ball_subset_ball hr1.le hw)
          exact hcont_0.aestronglyMeasurable measurableSet_ball
        · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
          simp only [zero_smul, zero_add]
          exact hφ_bdd w (ball_subset_closedBall (Metric.ball_subset_ball hr1.le hw)))
      (by
        have hcont_g : ContinuousOn
            (fun w : E ↦ δ * ⟪gradient f (x + δ • ((0 : ℝ) • v + w)), v⟫_ℝ)
            (Metric.ball (0 : E) r) := by
          simp only [zero_smul, zero_add]
          refine continuousOn_const.mul ((hf_grad_cont.comp hshift_cont.continuousOn ?_).inner
            continuousOn_const)
          intro w hw
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
          exact mul_lt_of_lt_one_right hδ ((mem_ball_zero_iff.mp hw).trans hr1)
        exact hcont_g.aestronglyMeasurable measurableSet_ball)
      (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with w hw t ht
        have hy_mem : x + δ • (t • v + w) ∈ Metric.ball x δ := by
          have htw : t • v + w ∈ Metric.ball (0 : E) 1 := by
            refine hball_sub t ht ?_
            simpa [mem_ball, dist_eq_norm] using hw
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
          exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp htw)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
        calc δ * |⟪gradient f (x + δ • (t • v + w)), v⟫_ℝ|
            ≤ δ * (‖gradient f (x + δ • (t • v + w))‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hδ.le
          _ = δ * ‖gradient f (x + δ • (t • v + w))‖ := by rw [hv, mul_one]
          _ ≤ δ * M := mul_le_mul_of_nonneg_left (hf_grad_bdd _ hy_mem) hδ.le)
      (integrable_const (δ * M))
      (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with w hw t ht
        have hy_mem : x + δ • (t • v + w) ∈ Metric.ball x δ := by
          have htw : t • v + w ∈ Metric.ball (0 : E) 1 := by
            refine hball_sub t ht ?_
            simpa [mem_ball, dist_eq_norm] using hw
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
          exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp htw)
        have hg : HasGradientAt f (gradient f (x + δ • (t • v + w))) (x + δ • (t • v + w)) :=
          (hf_diff _ hy_mem).hasGradientAt
        have hline : HasDerivAt (fun τ : ℝ ↦ x + δ • (τ • v + w)) (δ • v) t := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ τ • v + w) v t := by
            simpa using ((hasDerivAt_id t).smul_const v).add_const w
          exact (h1.const_smul δ).const_add x
        have hcomp := hg.hasFDerivAt.comp_hasDerivAt t hline
        refine hcomp.congr_deriv ?_
        simp)).2
    have hfun : (fun t ↦ ∫ w, φ (t • v + w) ∂μr) = Φ := by
      ext t
      exact (hΦ_trans t).symm
    have h0 : (∫ w in Metric.ball (0 : E) r,
        δ * ⟪gradient f (x + δ • ((0 : ℝ) • v + w)), v⟫_ℝ) =
        ∫ w in Metric.ball (0 : E) r, δ * ⟪gradient f (x + δ • w), v⟫_ℝ := by
      simp
    rwa [hfun, h0] at hmain
  -- Second representation: polar coordinates around 0 and 1D FTC along each ray.
  set k : ℕ := Module.finrank ℝ E - 1
  set Rfun : ℝ → Metric.sphere (0 : E) 1 → ℝ := fun t u ↦
    t * ⟪(u : E), v⟫_ℝ + Real.sqrt (r ^ 2 - t ^ 2 * (1 - ⟪(u : E), v⟫_ℝ ^ 2))
  set clamp01 : ℝ → ℝ := fun ρ ↦ min (max ρ 0) 1
  have hclamp_cont : Continuous clamp01 :=
    (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem : ∀ ρ : ℝ, clamp01 ρ ∈ Icc (0 : ℝ) 1 := fun ρ ↦
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hclamp_eq : ∀ ρ ∈ Icc (0 : ℝ) 1, clamp01 ρ = ρ := fun ρ hρ ↦ by
    dsimp [clamp01]
    rw [max_eq_left hρ.1, min_eq_left hρ.2]
  set g_ray : Metric.sphere (0 : E) 1 → ℝ → ℝ := fun u ρ ↦
    (clamp01 ρ) ^ k * φ (clamp01 ρ • (u : E))
  have hg_ray_cont : ∀ u : Metric.sphere (0 : E) 1, Continuous (g_ray u) := fun u ↦ by
    refine (hclamp_cont.pow k).mul (hφ_cont.comp_continuous
      (hclamp_cont.smul continuous_const) fun ρ ↦ ?_)
    have h01 := hclamp_mem ρ
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg h01.1]
    exact h01.2
  have hg_ray_bdd : ∀ (u : Metric.sphere (0 : E) 1) (ρ : ℝ), ‖g_ray u ρ‖ ≤ C := fun u ρ ↦ by
    have h01 := hclamp_mem ρ
    rw [Real.norm_eq_abs]
    dsimp only [g_ray]
    rw [abs_mul, abs_of_nonneg (pow_nonneg h01.1 k)]
    have hpow : clamp01 ρ ^ k ≤ 1 := pow_le_one₀ h01.1 h01.2
    have hφ_le : |φ (clamp01 ρ • (u : E))| ≤ C := by
      rw [← Real.norm_eq_abs]
      refine hφ_bdd _ ?_
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg h01.1]
      exact h01.2
    calc clamp01 ρ ^ k * |φ (clamp01 ρ • (u : E))|
        ≤ 1 * C := mul_le_mul hpow hφ_le (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hΦ_polar : ∀ t ∈ Metric.ball (0 : ℝ) η,
      Φ t = ∫ u : Metric.sphere (0 : E) 1,
        (∫ ρ in (0 : ℝ)..Rfun t u, g_ray u ρ) ∂(volume : Measure E).toSphere := by
    intro t ht
    have ht_half : |t| < r / 2 := (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)
    have ht_one : |t| < 1 - r :=
      ((mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)).trans (by linarith)
    have ht_r : |t| < r := ht_half.trans (by linarith)
    have hfin_tv : IsFiniteMeasure ((volume : Measure E).restrict (Metric.ball (t • v) r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hint_ind : Integrable ((Metric.ball (t • v) r).indicator φ) (volume : Measure E) := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
      refine Integrable.of_bound
        ((hφ_cont.mono ((hball_sub t ht).trans ball_subset_closedBall)).aestronglyMeasurable
          measurableSet_ball) C ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hφ_bdd y (ball_subset_closedBall (hball_sub t ht hy))
    rw [show Φ t = ∫ y, (Metric.ball (t • v) r).indicator φ y by
      dsimp [Φ]; rw [integral_indicator measurableSet_ball]]
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_ind]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    obtain ⟨hR_pos, hR_lt1⟩ := polarRadius_pos_and_le hv hr0 ht_half ht_one u
    have hray_eq : ∀ ρ ∈ Ioi (0 : ℝ),
        ρ ^ (Module.finrank ℝ E - 1) • (Metric.ball (t • v) r).indicator φ (ρ • (u : E)) =
          (Ioo 0 (Rfun t u)).indicator (g_ray u) ρ := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := hρ
      have hiff := ray_mem_shifted_ball_iff hv hr0 ht_r u hρ_pos
      by_cases hlt : ρ < Rfun t u
      · have hmem : ρ • (u : E) ∈ Metric.ball (t • v) r := hiff.mpr hlt
        have hρ01 : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ_pos.le, (hlt.trans hR_lt1).le⟩
        simp [hmem, hρ_pos, hlt, g_ray, hclamp_eq ρ hρ01, k, smul_eq_mul]
      · have hnotmem : ρ • (u : E) ∉ Metric.ball (t • v) r := fun hm ↦ hlt (hiff.mp hm)
        simp [hnotmem, hlt]
    rw [setIntegral_congr_fun measurableSet_Ioi hray_eq,
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le]
  have hderiv2 : HasDerivAt Φ
      (r ^ k * ∫ u : Metric.sphere (0 : E) 1,
        φ (r • (u : E)) * ⟪(u : E), v⟫_ℝ ∂(volume : Measure E).toSphere) 0 := by
    set μS : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
    set Fp : ℝ → Metric.sphere (0 : E) 1 → ℝ := fun t u ↦ ∫ ρ in (0 : ℝ)..Rfun t u, g_ray u ρ
    set Fp' : ℝ → Metric.sphere (0 : E) 1 → ℝ := fun t u ↦
      g_ray u (Rfun t u) *
        (⟪(u : E), v⟫_ℝ -
          t * (1 - ⟪(u : E), v⟫_ℝ ^ 2) / Real.sqrt (r ^ 2 - t ^ 2 * (1 - ⟪(u : E), v⟫_ℝ ^ 2)))
    have hR_cont : ∀ t : ℝ, Continuous (fun u : Metric.sphere (0 : E) 1 ↦ Rfun t u) := fun t ↦ by
      dsimp [Rfun]
      fun_prop
    have hFp_cont : ∀ t ∈ Metric.ball (0 : ℝ) η, Continuous (Fp t) := by
      intro t ht
      have ht_half : |t| < r / 2 := (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)
      have ht_one : |t| < 1 - r :=
        ((mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)).trans (by linarith)
      rw [continuous_iff_continuousAt]
      intro u₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      have h01 : ∀ u : Metric.sphere (0 : E) 1, Rfun t u ∈ Icc (0 : ℝ) 1 := fun u ↦ by
        obtain ⟨hp, hl⟩ := polarRadius_pos_and_le hv hr0 ht_half ht_one u
        exact ⟨hp.le, hl.le⟩
      have huc : UniformContinuousOn
          (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ g_ray p.1 p.2)
          (Set.univ ×ˢ Icc (0 : ℝ) 1) := by
        refine (isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous ?_
        refine ((hclamp_cont.comp continuous_snd).pow k).continuousOn.mul (hφ_cont.comp
          ((hclamp_cont.comp continuous_snd).smul
            (continuous_subtypeVal.comp continuous_fst)).continuousOn ?_)
        rintro ⟨u, ρ⟩ -
        have hc := hclamp_mem ρ
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
          Real.norm_of_nonneg hc.1]
        exact hc.2
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ₁, hδ₁, huc_bd⟩ := huc (ε / 2) (half_pos hε)
      have hR_cont_u₀ := (hR_cont t).continuousAt (x := u₀)
      rw [Metric.continuousAt_iff] at hR_cont_u₀
      obtain ⟨δ₂, hδ₂, hR_bd⟩ := hR_cont_u₀ (ε / (2 * (C + 1)))
        (div_pos hε (mul_pos two_pos (by linarith)))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu ↦ ?_⟩
      have hu₁ : dist u u₀ < δ₁ := hu.trans_le (min_le_left _ _)
      have hu₂ : dist u u₀ < δ₂ := hu.trans_le (min_le_right _ _)
      have hint_u_u₀ : IntervalIntegrable (g_ray u) volume 0 (Rfun t u₀) :=
        (hg_ray_cont u).intervalIntegrable _ _
      have hint_u₀ : IntervalIntegrable (g_ray u₀) volume 0 (Rfun t u₀) :=
        (hg_ray_cont u₀).intervalIntegrable _ _
      have hint_rem : IntervalIntegrable (g_ray u) volume (Rfun t u₀) (Rfun t u) :=
        (hg_ray_cont u).intervalIntegrable _ _
      have hsplit : Fp t u - Fp t u₀ =
          (∫ ρ in (0 : ℝ)..Rfun t u₀, (g_ray u ρ - g_ray u₀ ρ)) +
            ∫ ρ in Rfun t u₀..Rfun t u, g_ray u ρ := by
        dsimp [Fp]
        rw [intervalIntegral.integral_sub hint_u_u₀ hint_u₀]
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint_u_u₀ hint_rem
        linarith
      rw [Real.dist_eq, hsplit]
      have h1_le : |∫ ρ in (0 : ℝ)..Rfun t u₀, (g_ray u ρ - g_ray u₀ ρ)| ≤ ε / 2 := by
        have hR0_nn : 0 ≤ Rfun t u₀ := (h01 u₀).1
        have hR0_le1 : Rfun t u₀ ≤ 1 := (h01 u₀).2
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := 0) (b := Rfun t u₀) (C := ε / 2)
          (f := fun ρ ↦ g_ray u ρ - g_ray u₀ ρ) fun ρ hρ ↦ by
            have hρ_mem : ρ ∈ Icc (0 : ℝ) 1 :=
              (uIoc_subset_uIcc hρ) |> uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ (h01 u₀)
            have hdist_p : dist (u, ρ) (u₀, ρ) < δ₁ := by
              simpa [Prod.dist_eq] using hu₁
            have hbd := huc_bd (u, ρ) ⟨trivial, hρ_mem⟩ (u₀, ρ) ⟨trivial, hρ_mem⟩ hdist_p
            simpa [Real.dist_eq] using hbd.le
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hR0_nn] at hnorm
        exact hnorm.trans (mul_le_of_le_one_right (half_pos hε).le hR0_le1)
      have h2_le : |∫ ρ in Rfun t u₀..Rfun t u, g_ray u ρ| < ε / 2 := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := Rfun t u₀) (b := Rfun t u) (C := C) (f := g_ray u) fun ρ _ ↦ hg_ray_bdd u ρ
        rw [Real.norm_eq_abs] at hnorm
        have hR_lt : |Rfun t u - Rfun t u₀| < ε / (2 * (C + 1)) := by
          simpa [Real.dist_eq] using hR_bd hu₂
        calc |∫ ρ in Rfun t u₀..Rfun t u, g_ray u ρ|
            ≤ C * |Rfun t u - Rfun t u₀| := hnorm
          _ ≤ (C + 1) * |Rfun t u - Rfun t u₀| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (C + 1) * (ε / (2 * (C + 1))) :=
              mul_lt_mul_of_pos_left hR_lt (by linarith)
          _ = ε / 2 := by
              have hne : C + 1 ≠ 0 := by linarith
              field_simp [hne]
      calc |(∫ ρ in (0 : ℝ)..Rfun t u₀, (g_ray u ρ - g_ray u₀ ρ)) +
              ∫ ρ in Rfun t u₀..Rfun t u, g_ray u ρ|
          ≤ |∫ ρ in (0 : ℝ)..Rfun t u₀, (g_ray u ρ - g_ray u₀ ρ)| +
              |∫ ρ in Rfun t u₀..Rfun t u, g_ray u ρ| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1_le h2_le
        _ = ε := add_halves ε
    have hR0_eq : ∀ u : Metric.sphere (0 : E) 1, Rfun 0 u = r := fun u ↦ by
      simp [Rfun, Real.sqrt_sq hr0.le]
    have hFp'0_eq : Fp' 0 = fun u : Metric.sphere (0 : E) 1 ↦
        r ^ k * φ (r • (u : E)) * ⟪(u : E), v⟫_ℝ := by
      ext u
      simp [Fp', hR0_eq u, g_ray, hclamp_eq r ⟨hr0.le, hr1.le⟩]
    have hFp'0_cont : Continuous (Fp' 0) := by
      rw [hFp'0_eq]
      refine (continuous_const.mul (hφ_cont.comp_continuous
        (f := fun u : Metric.sphere (0 : E) 1 ↦ r • (u : E))
        (continuous_const.smul continuous_subtypeVal) fun u ↦ ?_)).mul
        (continuous_subtypeVal.inner continuous_const)
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hr0.le]
      exact hr1.le
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μS)
      (F := Fp) (F' := Fp') (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) η)
      (bound := fun _ ↦ 3 * C)
      (Metric.ball_mem_nhds 0 hη_pos)
      (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη_pos] with t ht
        exact (hFp_cont t ht).aestronglyMeasurable)
      (by
        refine Integrable.of_bound (hFp_cont 0 (mem_ball_self hη_pos)).aestronglyMeasurable C ?_
        filter_upwards with u
        dsimp [Fp]
        rw [hR0_eq u]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := 0) (b := r) (C := C) (f := g_ray u) fun ρ _ ↦ hg_ray_bdd u ρ
        rw [sub_zero, abs_of_pos hr0] at hnorm
        exact hnorm.trans (mul_le_of_le_one_right hC_nn hr1.le))
      hFp'0_cont.aestronglyMeasurable
      (by
        filter_upwards with u t ht
        have ht_half : |t| < r / 2 := (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)
        obtain ⟨-, hR'_bd⟩ := hasDerivAt_polarRadius hv hr0 ht_half u
        change ‖g_ray u (Rfun t u) *
            (⟪(u : E), v⟫_ℝ - t * (1 - ⟪(u : E), v⟫_ℝ ^ 2) /
              Real.sqrt (r ^ 2 - t ^ 2 * (1 - ⟪(u : E), v⟫_ℝ ^ 2)))‖ ≤ 3 * C
        rw [norm_mul]
        calc ‖g_ray u (Rfun t u)‖ *
              ‖⟪(u : E), v⟫_ℝ - t * (1 - ⟪(u : E), v⟫_ℝ ^ 2) /
                Real.sqrt (r ^ 2 - t ^ 2 * (1 - ⟪(u : E), v⟫_ℝ ^ 2))‖
            ≤ C * 3 := mul_le_mul (hg_ray_bdd u (Rfun t u)) hR'_bd (norm_nonneg _) hC_nn
          _ = 3 * C := mul_comm C 3)
      (integrable_const (3 * C))
      (by
        filter_upwards with u t ht
        have ht_half : |t| < r / 2 := (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)
        obtain ⟨hR_deriv, -⟩ := hasDerivAt_polarRadius hv hr0 ht_half u
        have hftc := (hg_ray_cont u).integral_hasStrictDerivAt 0 (Rfun t u)
        simpa [Fp, Fp', Function.comp_def, smul_eq_mul, mul_comm] using
          hftc.hasDerivAt.comp t hR_deriv)).2
    have hcongr : (fun t ↦ ∫ u, Fp t u ∂μS) =ᶠ[𝓝 0] Φ := by
      filter_upwards [Metric.ball_mem_nhds 0 hη_pos] with t ht
      exact (hΦ_polar t ht).symm
    have hval : ∫ u, Fp' 0 u ∂μS =
        r ^ k * ∫ u : Metric.sphere (0 : E) 1,
          φ (r • (u : E)) * ⟪(u : E), v⟫_ℝ ∂(volume : Measure E).toSphere := by
      rw [hFp'0_eq]
      simp_rw [mul_assoc]
      rw [integral_const_mul]
    exact (hmain.congr_of_eventuallyEq hcongr.symm).congr_deriv hval
  have heq := hderiv1.unique hderiv2
  rw [integral_const_mul] at heq
  exact heq

/-- **Stokes / polar spherical gradient identity.** On any nontrivial finite-dimensional real inner
product space `E`, if `f` is continuous on `Metric.closedBall x δ` (`0 < δ`), differentiable on
`Metric.ball x δ`, and has continuous bounded gradient on `Metric.ball x δ`, then the uniform
spherical average of the one-point estimator `sphericalGradEst E δ f x` equals the uniform
unit-ball average of `w ↦ gradient f (x + δ • w)`. -/
theorem integral_sphericalGradEst_eq_integral_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ} {x : E}
    (hf_cont : ContinuousOn f (Metric.closedBall x δ))
    (hf_diff : ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ f y)
    (hf_grad_cont : ContinuousOn (gradient f) (Metric.ball x δ))
    (hf_grad_bdd : ∃ M, ∀ y ∈ Metric.ball x δ, ‖gradient f y‖ ≤ M) :
    ∫ u, sphericalGradEst E δ f x u ∂uniformSphereMeasure E =
      ∫ w, gradient f (x + δ • w) ∂uniformBallMeasure (0 : E) 1 := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  obtain ⟨M₀, hM₀⟩ := hf_grad_bdd
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bdd : ∀ y ∈ Metric.ball x δ, ‖gradient f y‖ ≤ M := fun y hy ↦
    (hM₀ y hy).trans (le_max_left _ _)
  have hshift_cont : Continuous (fun y : E ↦ x + δ • y) :=
    continuous_const.add (continuous_const.smul continuous_id)
  have hf_sp_cont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ f (x + δ • (u : E))) := by
    refine hf_cont.comp_continuous
      (f := fun u : Metric.sphere (0 : E) 1 ↦ x + δ • (u : E))
      (continuous_const.add (continuous_const.smul continuous_subtypeVal)) fun u ↦ ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere u,
      mul_one, Real.norm_of_nonneg hδ.le]
  obtain ⟨Cf, hCf_raw⟩ :=
    (isCompact_closedBall x δ).exists_bound_of_continuousOn hf_cont
  set C : ℝ := max Cf 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hf_bdd_closed : ∀ y ∈ Metric.closedBall x δ, ‖f y‖ ≤ C := fun y hy ↦
    (hCf_raw y hy).trans (le_max_left _ _)
  have hint_est : Integrable (sphericalGradEst E δ f x) (uniformSphereMeasure E) := by
    have hcont_est : Continuous (sphericalGradEst E δ f x) := by
      rw [sphericalGradEst_def]
      exact (continuous_const.mul hf_sp_cont).smul continuous_subtypeVal
    refine Integrable.of_bound hcont_est.aestronglyMeasurable
      (|(Module.finrank ℝ E : ℝ) / δ| * C) ?_
    filter_upwards with u
    rw [sphericalGradEst_apply, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs,
      abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    refine hf_bdd_closed _ ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere u,
      mul_one, Real.norm_of_nonneg hδ.le]
  have hint_grad_ball : Integrable (fun w : E ↦ gradient f (x + δ • w))
      (uniformBallMeasure (0 : E) 1) := by
    have hcont_on : ContinuousOn (fun w : E ↦ gradient f (x + δ • w)) (Metric.ball (0 : E) 1) := by
      refine hf_grad_cont.comp hshift_cont.continuousOn fun w hw ↦ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp hw)
    have hmeas_rest : AEStronglyMeasurable (fun w : E ↦ gradient f (x + δ • w))
        ((volume : Measure E).restrict (Metric.ball (0 : E) 1)) :=
      hcont_on.aestronglyMeasurable measurableSet_ball
    refine Integrable.of_bound ?_ M ?_
    · rw [uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond]
      exact hmeas_rest.smul_measure _
    · filter_upwards [ae_mem_ball_uniformBallMeasure (c := (0 : E)) zero_lt_one] with w hw
      refine hM_bdd _ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp hw)
  -- Reduce to inner product against arbitrary unit vectors.
  refine ext_inner_right ℝ fun v ↦ ?_
  by_cases hv0 : v = 0
  · subst hv0; simp
  set v₁ : E := ‖v‖⁻¹ • v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hv₁_norm : ‖v₁‖ = 1 := by
    dsimp [v₁]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  suffices hunit : ⟪∫ u, sphericalGradEst E δ f x u ∂uniformSphereMeasure E, v₁⟫_ℝ =
      ⟪∫ w, gradient f (x + δ • w) ∂uniformBallMeasure (0 : E) 1, v₁⟫_ℝ by
    dsimp only [v₁] at hunit
    rw [real_inner_smul_right, real_inner_smul_right] at hunit
    exact mul_left_cancel₀ (inv_ne_zero hv_pos.ne') hunit
  -- Pass r_n = 1 - 1 / (n + 2) → 1 in `stokes_interior_ball_eq`.
  set rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < rseq n := fun n ↦ by
    dsimp [rseq]
    have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hr_lt1 : ∀ n : ℕ, rseq n < 1 := fun n ↦ by
    dsimp [rseq]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hr_tendsto : Tendsto rseq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n ↦ ?_
      push_cast
      ring
    simpa [rseq] using tendsto_const_nhds.sub h0
  have hstep_n : ∀ n : ℕ,
      δ * ∫ w in Metric.ball (0 : E) (rseq n), ⟪gradient f (x + δ • w), v₁⟫_ℝ =
        (rseq n) ^ (Module.finrank ℝ E - 1) *
          ∫ u : Metric.sphere (0 : E) 1,
            f (x + δ • (rseq n • (u : E))) * ⟪(u : E), v₁⟫_ℝ ∂(volume : Measure E).toSphere :=
    fun n ↦ stokes_interior_ball_eq hδ hv₁_norm hf_cont hf_diff hf_grad_cont hM_bdd
      (hr_pos n) (hr_lt1 n)
  -- Limit of LHS as n → ∞ via dominated convergence on Metric.ball 0 1.
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ δ * ∫ w in Metric.ball (0 : E) (rseq n), ⟪gradient f (x + δ • w), v₁⟫_ℝ)
      atTop (𝓝 (δ * ∫ w in Metric.ball (0 : E) 1, ⟪gradient f (x + δ • w), v₁⟫_ℝ)) := by
    refine Tendsto.const_mul δ ?_
    set μB1 : Measure E := (volume : Measure E).restrict (Metric.ball (0 : E) 1)
    have hμB1_fin : IsFiniteMeasure μB1 :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hcont_g : ContinuousOn (fun w : E ↦ ⟪gradient f (x + δ • w), v₁⟫_ℝ)
        (Metric.ball (0 : E) 1) := by
      refine (hf_grad_cont.comp hshift_cont.continuousOn fun w hw ↦ ?_).inner continuousOn_const
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp hw)
    have heq_fn : ∀ n : ℕ,
        (∫ w in Metric.ball (0 : E) (rseq n), ⟪gradient f (x + δ • w), v₁⟫_ℝ) =
          ∫ w, (Metric.ball (0 : E) (rseq n)).indicator
            (fun w ↦ ⟪gradient f (x + δ • w), v₁⟫_ℝ) w ∂μB1 := fun n ↦ by
      rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
        inter_eq_self_of_subset_left (Metric.ball_subset_ball (hr_lt1 n).le)]
    simp_rw [heq_fn]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hcont_g.aestronglyMeasurable measurableSet_ball).indicator measurableSet_ball)
      (integrable_const M)
      (fun n ↦ ?_)
      ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      by_cases hwn : w ∈ Metric.ball (0 : E) (rseq n)
      · simp only [hwn, indicator_of_mem, Real.norm_eq_abs]
        calc |⟪gradient f (x + δ • w), v₁⟫_ℝ|
            ≤ ‖gradient f (x + δ • w)‖ * ‖v₁‖ := abs_real_inner_le_norm _ _
          _ = ‖gradient f (x + δ • w)‖ := by rw [hv₁_norm, mul_one]
          _ ≤ M := hM_bdd _ (by
              rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hδ.le]
              exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp hw))
      · simp [hwn, hM_nn]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      have hw_lt1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hev : (fun n : ℕ ↦ (Metric.ball (0 : E) (rseq n)).indicator
          (fun z ↦ ⟪gradient f (x + δ • z), v₁⟫_ℝ) w) =ᶠ[atTop]
          fun _ ↦ ⟪gradient f (x + δ • w), v₁⟫_ℝ := by
        filter_upwards [hr_tendsto.eventually (Ioi_mem_nhds hw_lt1)] with n hn
        have hw_mem : w ∈ Metric.ball (0 : E) (rseq n) := mem_ball_zero_iff.mpr hn
        simp [hw_mem]
      exact tendsto_const_nhds.congr' hev.symm
  -- Limit of RHS as n → ∞ via dominated convergence on sphere 0 1.
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ (rseq n) ^ (Module.finrank ℝ E - 1) *
        ∫ u : Metric.sphere (0 : E) 1,
          f (x + δ • (rseq n • (u : E))) * ⟪(u : E), v₁⟫_ℝ ∂(volume : Measure E).toSphere)
      atTop
      (𝓝 (∫ u : Metric.sphere (0 : E) 1,
        f (x + δ • (u : E)) * ⟪(u : E), v₁⟫_ℝ ∂(volume : Measure E).toSphere)) := by
    have hpow_lim : Tendsto (fun n : ℕ ↦ (rseq n) ^ (Module.finrank ℝ E - 1)) atTop (𝓝 1) := by
      simpa using hr_tendsto.pow (Module.finrank ℝ E - 1)
    have hint_lim : Tendsto
        (fun n : ℕ ↦ ∫ u : Metric.sphere (0 : E) 1,
          f (x + δ • (rseq n • (u : E))) * ⟪(u : E), v₁⟫_ℝ ∂(volume : Measure E).toSphere)
        atTop
        (𝓝 (∫ u : Metric.sphere (0 : E) 1,
          f (x + δ • (u : E)) * ⟪(u : E), v₁⟫_ℝ ∂(volume : Measure E).toSphere)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ ?_) (integrable_const C) (fun n ↦ ?_) ?_
      · refine ((hf_cont.comp_continuous
          (f := fun u : Metric.sphere (0 : E) 1 ↦ x + δ • (rseq n • (u : E)))
          (continuous_const.add (continuous_const.smul
            (continuous_const.smul continuous_subtypeVal))) fun u ↦ ?_).mul
          (continuous_subtypeVal.inner continuous_const)).aestronglyMeasurable
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
          norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hδ.le,
          Real.norm_of_nonneg (hr_pos n).le]
        exact mul_le_of_le_one_right hδ.le (hr_lt1 n).le
      · filter_upwards with u
        rw [Real.norm_eq_abs, abs_mul]
        have hf_le : |f (x + δ • (rseq n • (u : E)))| ≤ C := by
          rw [← Real.norm_eq_abs]
          refine hf_bdd_closed _ ?_
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
            norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hδ.le,
            Real.norm_of_nonneg (hr_pos n).le]
          exact mul_le_of_le_one_right hδ.le (hr_lt1 n).le
        have hin_le : |⟪(u : E), v₁⟫_ℝ| ≤ 1 := by
          simpa [norm_eq_of_mem_sphere u, hv₁_norm] using abs_real_inner_le_norm (u : E) v₁
        calc |f (x + δ • (rseq n • (u : E)))| * |⟪(u : E), v₁⟫_ℝ|
            ≤ C * 1 := mul_le_mul hf_le hin_le (abs_nonneg _) hC_nn
          _ = C := mul_one C
      · filter_upwards with u
        have hpt_lim : Tendsto (fun n : ℕ ↦ x + δ • (rseq n • (u : E))) atTop
            (𝓝 (x + δ • (u : E))) := by
          have h1 : Tendsto (fun n : ℕ ↦ rseq n • (u : E)) atTop (𝓝 ((1 : ℝ) • (u : E))) :=
            hr_tendsto.smul_const (u : E)
          rw [one_smul] at h1
          exact tendsto_const_nhds.add (h1.const_smul δ)
        have hpt_mem : ∀ n : ℕ, x + δ • (rseq n • (u : E)) ∈ Metric.closedBall x δ := fun n ↦ by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
            norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hδ.le,
            Real.norm_of_nonneg (hr_pos n).le]
          exact mul_le_of_le_one_right hδ.le (hr_lt1 n).le
        have hx_mem : x + δ • (u : E) ∈ Metric.closedBall x δ := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hδ.le]
        have hf_lim : Tendsto (fun n : ℕ ↦ f (x + δ • (rseq n • (u : E)))) atTop
            (𝓝 (f (x + δ • (u : E)))) :=
          (hf_cont (x + δ • (u : E)) hx_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_lim
              (Filter.Eventually.of_forall hpt_mem))
        exact hf_lim.mul_const ⟪(u : E), v₁⟫_ℝ
    simpa only [one_mul] using hpow_lim.mul hint_lim
  have hlim_eq : δ * ∫ w in Metric.ball (0 : E) 1, ⟪gradient f (x + δ • w), v₁⟫_ℝ =
      ∫ u : Metric.sphere (0 : E) 1,
        f (x + δ • (u : E)) * ⟪(u : E), v₁⟫_ℝ ∂(volume : Measure E).toSphere :=
    tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (hstep_n n).symm)
  -- Convert unnormalized volume / toSphere integrals to uniformBallMeasure / uniformSphereMeasure.
  set volB : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hvolB_pos : 0 < volB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hmass_sp : ((volume : Measure E).toSphere Set.univ).toReal =
      (Module.finrank ℝ E : ℝ) * volB := by
    rw [← measureReal_def, Measure.toSphere_real_apply_univ]
  have hlhs_norm : ⟪∫ u, sphericalGradEst E δ f x u ∂uniformSphereMeasure E, v₁⟫_ℝ =
      ((Module.finrank ℝ E : ℝ) / δ) * (((Module.finrank ℝ E : ℝ) * volB)⁻¹ *
        ∫ u : Metric.sphere (0 : E) 1,
          f (x + δ • (u : E)) * ⟪(u : E), v₁⟫_ℝ ∂(volume : Measure E).toSphere) := by
    rw [← integral_inner_right_eq hint_est v₁, uniformSphereMeasure_def, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_inv, hmass_sp]
    have hcongr : (fun u : Metric.sphere (0 : E) 1 ↦ ⟪sphericalGradEst E δ f x u, v₁⟫_ℝ) =
        fun u : Metric.sphere (0 : E) 1 ↦
          ((Module.finrank ℝ E : ℝ) / δ) * (f (x + δ • (u : E)) * ⟪(u : E), v₁⟫_ℝ) := by
      ext u
      rw [sphericalGradEst_apply, real_inner_smul_left, mul_assoc]
    rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hcongr)), integral_const_mul]
    ring
  have hrhs_norm : ⟪∫ w, gradient f (x + δ • w) ∂uniformBallMeasure (0 : E) 1, v₁⟫_ℝ =
      volB⁻¹ * ∫ w in Metric.ball (0 : E) 1, ⟪gradient f (x + δ • w), v₁⟫_ℝ := by
    rw [← integral_inner_right_eq hint_grad_ball v₁, uniformBallMeasure_of_ne_zero one_ne_zero,
      ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def]
  rw [hlhs_norm, hrhs_norm, ← hlim_eq]
  field_simp [hδ.ne', hd_pos.ne', hvolB_pos.ne']

/-- Convenience specialization of `Optimization.integral_sphericalGradEst_eq_integral_gradient`
when `gradient f` satisfies a Lipschitz bound relative to the center `x` on `Metric.ball x δ`
and is continuous on `Metric.ball x δ`. -/
theorem integral_sphericalGradEst_eq_integral_gradient_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {f : E → ℝ} {x : E}
    (hf_cont : ContinuousOn f (Metric.closedBall x δ))
    (hf_diff : ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ f y)
    (hf_grad_cont : ContinuousOn (gradient f) (Metric.ball x δ))
    (hf_lip : ∀ y ∈ Metric.ball x δ, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) :
    ∫ u, sphericalGradEst E δ f x u ∂uniformSphereMeasure E =
      ∫ w, gradient f (x + δ • w) ∂uniformBallMeasure (0 : E) 1 := by
  refine integral_sphericalGradEst_eq_integral_gradient hδ hf_cont hf_diff hf_grad_cont
    ⟨‖gradient f x‖ + L * δ, fun y hy ↦ ?_⟩
  have hy_lt : ‖y - x‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
  calc ‖gradient f y‖ = ‖gradient f x + (gradient f y - gradient f x)‖ := by abel_nf
    _ ≤ ‖gradient f x‖ + ‖gradient f y - gradient f x‖ := norm_add_le _ _
    _ ≤ ‖gradient f x‖ + L * ‖y - x‖ := add_le_add_right (hf_lip y hy) _
    _ ≤ ‖gradient f x‖ + L * δ := add_le_add_right (mul_le_mul_of_nonneg_left hy_lt.le hL) _

/-- **Fréchet differentiability of `NonsmoothOptimization.ballSmoothedFun` on local balls.** When
`f` is differentiable with continuous bounded gradient on `Metric.ball x (δ + ε)` (`0 < δ`,
`0 < ε`), `ballSmoothedFun δ f` is Fréchet differentiable at `x` with Riesz dual vector equal to
the uniform spherical expectation of `sphericalGradEst E δ f x`. -/
theorem hasFDerivAt_ballSmoothedFun
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {f : E → ℝ} {x : E}
    (hf_diff : ∀ y ∈ Metric.ball x (δ + ε), DifferentiableAt ℝ f y)
    (hf_grad_cont : ContinuousOn (gradient f) (Metric.ball x (δ + ε)))
    (hf_grad_bdd : ∃ M, ∀ y ∈ Metric.ball x (δ + ε), ‖gradient f y‖ ≤ M) :
    HasFDerivAt (ballSmoothedFun δ f)
      (InnerProductSpace.toDual ℝ E
        (∫ u, sphericalGradEst E δ f x u ∂uniformSphereMeasure E)) x := by
  obtain ⟨M₀, hM₀⟩ := hf_grad_bdd
  set M : ℝ := max M₀ 0
  have hM_bdd : ∀ y ∈ Metric.ball x (δ + ε), ‖gradient f y‖ ≤ M := fun y hy ↦
    (hM₀ y hy).trans (le_max_left _ _)
  have hf_cont_open : ContinuousOn f (Metric.ball x (δ + ε)) := fun y hy ↦
    (hf_diff y hy).continuousAt.continuousWithinAt
  have hclosed_sub : Metric.closedBall x δ ⊆ Metric.ball x (δ + ε) :=
    Metric.closedBall_subset_ball (by linarith)
  have hf_cont_closed : ContinuousOn f (Metric.closedBall x δ) :=
    hf_cont_open.mono hclosed_sub
  obtain ⟨Cf, hCf_raw⟩ :=
    (isCompact_closedBall x δ).exists_bound_of_continuousOn hf_cont_closed
  set C : ℝ := max Cf 0
  have hf_bdd_closed : ∀ y ∈ Metric.closedBall x δ, ‖f y‖ ≤ C := fun y hy ↦
    (hCf_raw y hy).trans (le_max_left _ _)
  have hshift_mem : ∀ z ∈ Metric.ball x ε, ∀ w ∈ Metric.ball (0 : E) 1,
      z + δ • w ∈ Metric.ball x (δ + ε) := by
    intro z hz w hw
    have hz_lt : ‖z - x‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [mem_ball, dist_eq_norm, show z + δ • w - x = (z - x) + δ • w by abel]
    calc ‖(z - x) + δ • w‖ ≤ ‖z - x‖ + ‖δ • w‖ := norm_add_le _ _
      _ = ‖z - x‖ + δ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
      _ < ε + δ * 1 := add_lt_add hz_lt (mul_lt_mul_of_pos_left hw_lt hδ)
      _ = δ + ε := by ring
  have hF_deriv : HasFDerivAt (ballSmoothedFun δ f)
      (∫ w, InnerProductSpace.toDual ℝ E (gradient f (x + δ • w))
        ∂uniformBallMeasure (0 : E) 1) x := by
    have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := uniformBallMeasure (0 : E) 1)
      (F := fun z w ↦ f (z + δ • w))
      (F' := fun z w ↦ InnerProductSpace.toDual ℝ E (gradient f (z + δ • w)))
      (x₀ := x) (s := Metric.ball x ε) (bound := fun _ ↦ M)
      (Metric.ball_mem_nhds x hε)
      (by
        filter_upwards [Metric.ball_mem_nhds x hε] with z hz
        have hcont_on : ContinuousOn (fun w : E ↦ f (z + δ • w)) (Metric.ball (0 : E) 1) :=
          hf_cont_open.comp
            (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
            fun w hw ↦ hshift_mem z hz w hw
        rw [uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond]
        exact (hcont_on.aestronglyMeasurable measurableSet_ball).smul_measure _)
      (by
        have hcont_x : ContinuousOn (fun w : E ↦ f (x + δ • w)) (Metric.ball (0 : E) 1) :=
          hf_cont_open.comp
            (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
            fun w hw ↦ hshift_mem x (mem_ball_self hε) w hw
        refine Integrable.of_bound ?_ C ?_
        · rw [uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond]
          exact (hcont_x.aestronglyMeasurable measurableSet_ball).smul_measure _
        · filter_upwards [ae_mem_ball_uniformBallMeasure (c := (0 : E)) zero_lt_one] with w hw
          refine hf_bdd_closed _ ?_
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hδ.le]
          exact mul_le_of_le_one_right hδ.le (mem_ball_zero_iff.mp hw).le)
      (by
        have hcont_g : ContinuousOn
            (fun w : E ↦ InnerProductSpace.toDual ℝ E (gradient f (x + δ • w)))
            (Metric.ball (0 : E) 1) :=
          (InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn
            (hf_grad_cont.comp
              (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
              fun w hw ↦ hshift_mem x (mem_ball_self hε) w hw)
        rw [uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond]
        exact (hcont_g.aestronglyMeasurable measurableSet_ball).smul_measure _)
      (by
        filter_upwards [ae_mem_ball_uniformBallMeasure (c := (0 : E)) zero_lt_one] with w hw z hz
        rw [LinearIsometryEquiv.norm_map]
        exact hM_bdd _ (hshift_mem z hz w hw))
      (integrable_const M)
      (by
        filter_upwards [ae_mem_ball_uniformBallMeasure (c := (0 : E)) zero_lt_one] with w hw z hz
        have hg := (hf_diff _ (hshift_mem z hz w hw)).hasGradientAt
        simpa [Function.comp_def] using
          hg.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (δ • w)))
    rwa [show (fun x ↦ ∫ a, f (x + δ • a) ∂uniformBallMeasure (0 : E) 1) = ballSmoothedFun δ f
      from funext fun x ↦ (ballSmoothedFun_def δ f x).symm] at hmain
  have hint_grad : Integrable (fun w : E ↦ gradient f (x + δ • w))
      (uniformBallMeasure (0 : E) 1) := by
    have hcont_g : ContinuousOn (fun w : E ↦ gradient f (x + δ • w)) (Metric.ball (0 : E) 1) :=
      hf_grad_cont.comp
        (continuous_const.add (continuous_const.smul continuous_id)).continuousOn
        fun w hw ↦ hshift_mem x (mem_ball_self hε) w hw
    refine Integrable.of_bound ?_ M ?_
    · rw [uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond]
      exact (hcont_g.aestronglyMeasurable measurableSet_ball).smul_measure _
    · filter_upwards [ae_mem_ball_uniformBallMeasure (c := (0 : E)) zero_lt_one] with w hw
      exact hM_bdd _ (hshift_mem x (mem_ball_self hε) w hw)
  have hstokes := integral_sphericalGradEst_eq_integral_gradient hδ hf_cont_closed
    (fun y hy ↦ hf_diff y (Metric.ball_subset_ball (by linarith) hy))
    (hf_grad_cont.mono (Metric.ball_subset_ball (by linarith)))
    ⟨M, fun y hy ↦ hM_bdd y (Metric.ball_subset_ball (by linarith) hy)⟩
  refine hF_deriv.congr_fderiv ?_
  rw [hstokes]
  exact ContinuousLinearMap.ext fun h ↦ by
    have hint_clm : Integrable
        (fun w : E ↦ (InnerProductSpace.toDual ℝ E (gradient f (x + δ • w)) : E →L[ℝ] ℝ))
        (uniformBallMeasure (0 : E) 1) :=
      (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
        hint_grad
    rw [ContinuousLinearMap.integral_apply hint_clm h, InnerProductSpace.toDual_apply_apply]
    simp_rw [InnerProductSpace.toDual_apply_apply]
    exact integral_inner_right_eq hint_grad h

/-- **Gradient formula for `NonsmoothOptimization.ballSmoothedFun` on local balls.** Under the
hypotheses of `Optimization.hasFDerivAt_ballSmoothedFun`, `gradient (ballSmoothedFun δ f) x`
equals the uniform spherical average of the one-point estimator `sphericalGradEst E δ f x`. -/
theorem gradient_ballSmoothedFun_eq_integral_sphericalGradEst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {f : E → ℝ} {x : E}
    (hf_diff : ∀ y ∈ Metric.ball x (δ + ε), DifferentiableAt ℝ f y)
    (hf_grad_cont : ContinuousOn (gradient f) (Metric.ball x (δ + ε)))
    (hf_grad_bdd : ∃ M, ∀ y ∈ Metric.ball x (δ + ε), ‖gradient f y‖ ≤ M) :
    gradient (ballSmoothedFun δ f) x =
      ∫ u, sphericalGradEst E δ f x u ∂uniformSphereMeasure E := by
  have hgrad : HasGradientAt (ballSmoothedFun δ f)
      (∫ u, sphericalGradEst E δ f x u ∂uniformSphereMeasure E) x :=
    hasGradientAt_iff_hasFDerivAt.mpr
      (hasFDerivAt_ballSmoothedFun hδ hε hf_diff hf_grad_cont hf_grad_bdd)
  exact hgrad.gradient

end StokesGradientIdentity

/-! ### 4. Lipschitz Gradient Bias and Second-Moment Bounds -/

section BiasAndVariance

/-- **First-order smoothing bias bound.** Under the hypotheses of the Stokes spherical gradient
identity, if `gradient f` satisfies `‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖` (`0 ≤ L`) on
`Metric.ball x δ`, then the expected one-point spherical gradient estimator deviates from
`gradient f x` by at most `L * δ` in norm. -/
theorem norm_integral_sphericalGradEst_sub_gradient_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {f : E → ℝ} {x : E}
    (hf_cont : ContinuousOn f (Metric.closedBall x δ))
    (hf_diff : ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ f y)
    (hf_grad_cont : ContinuousOn (gradient f) (Metric.ball x δ))
    (hf_lip : ∀ y ∈ Metric.ball x δ, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) :
    ‖∫ u, sphericalGradEst E δ f x u ∂uniformSphereMeasure E - gradient f x‖ ≤ L * δ := by
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  rw [integral_sphericalGradEst_eq_integral_gradient_of_lipschitz hδ hL hf_cont hf_diff
    hf_grad_cont hf_lip]
  have hint_grad : Integrable (fun w : E ↦ gradient f (x + δ • w))
      (uniformBallMeasure (0 : E) 1) := by
    have hcont_on : ContinuousOn (fun w : E ↦ gradient f (x + δ • w)) (Metric.ball (0 : E) 1) := by
      refine hf_grad_cont.comp
        (continuous_const.add (continuous_const.smul continuous_id)).continuousOn fun w hw ↦ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp hw)
    refine Integrable.of_bound ?_ (‖gradient f x‖ + L * δ) ?_
    · rw [uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond]
      exact (hcont_on.aestronglyMeasurable measurableSet_ball).smul_measure _
    · filter_upwards [ae_mem_ball_uniformBallMeasure (c := (0 : E)) zero_lt_one] with w hw
      have hy : x + δ • w ∈ Metric.ball x δ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
        exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp hw)
      have hy_lt : ‖(x + δ • w) - x‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
      calc ‖gradient f (x + δ • w)‖
          = ‖gradient f x + (gradient f (x + δ • w) - gradient f x)‖ := by abel_nf
        _ ≤ ‖gradient f x‖ + ‖gradient f (x + δ • w) - gradient f x‖ := norm_add_le _ _
        _ ≤ ‖gradient f x‖ + L * ‖(x + δ • w) - x‖ := add_le_add_right (hf_lip _ hy) _
        _ ≤ ‖gradient f x‖ + L * δ :=
            add_le_add_right (mul_le_mul_of_nonneg_left hy_lt.le hL) _
  have hconst_eq : gradient f x = ∫ _ : E, gradient f x ∂uniformBallMeasure (0 : E) 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have hsub_eq : (∫ w : E, gradient f (x + δ • w) ∂uniformBallMeasure (0 : E) 1) - gradient f x =
      ∫ w : E, (gradient f (x + δ • w) - gradient f x) ∂uniformBallMeasure (0 : E) 1 := by
    conv_lhs => rhs; rw [hconst_eq]
    exact (integral_sub hint_grad (integrable_const (gradient f x))).symm
  rw [hsub_eq]
  refine (norm_integral_le_of_norm_le (integrable_const (L * δ)) ?_).trans_eq (by simp)
  filter_upwards [ae_mem_ball_uniformBallMeasure (c := (0 : E)) zero_lt_one] with w hw
  have hy : x + δ • w ∈ Metric.ball x δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.mp hw)
  calc ‖gradient f (x + δ • w) - gradient f x‖
      ≤ L * ‖(x + δ • w) - x‖ := hf_lip _ hy
    _ = L * (δ * ‖w‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    _ ≤ L * (δ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le hδ.le) hL
    _ = L * δ := by ring

/-- **Second-moment bound for `sphericalGradEst`.** If `0 < δ`, `0 ≤ M`, and
`|f (x + δ • u)| ≤ M` for every `u` on the unit sphere, then the uniform spherical second moment
of `sphericalGradEst E δ f x` is at most `((Module.finrank ℝ E : ℝ) * M / δ) ^ 2`. -/
theorem integral_norm_sphericalGradEst_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) {f : E → ℝ} {x : E}
    (hf_bdd : ∀ u : Metric.sphere (0 : E) 1, |f (x + δ • (u : E))| ≤ M) :
    ∫ u, ‖sphericalGradEst E δ f x u‖ ^ 2 ∂uniformSphereMeasure E ≤
      ((Module.finrank ℝ E : ℝ) * M / δ) ^ 2 := by
  set B : ℝ := ((Module.finrank ℝ E : ℝ) * M / δ) ^ 2
  have hpt : ∀ u : Metric.sphere (0 : E) 1, ‖sphericalGradEst E δ f x u‖ ^ 2 ≤ B := fun u ↦ by
    rw [sphericalGradEst_apply, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs]
    have habs : |(Module.finrank ℝ E : ℝ) / δ * f (x + δ • (u : E))| ≤
        (Module.finrank ℝ E : ℝ) * M / δ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hδ.le), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hf_bdd u) (Nat.cast_nonneg _)) hδ.le
    have hnn : 0 ≤ (Module.finrank ℝ E : ℝ) * M / δ :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) hδ.le
    dsimp [B]
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hnn])
  by_cases hint : Integrable (fun u ↦ ‖sphericalGradEst E δ f x u‖ ^ 2) (uniformSphereMeasure E)
  · refine (integral_mono hint (integrable_const B) hpt).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  · rw [integral_undef hint]
    exact sq_nonneg _

end BiasAndVariance

/-! ### 5. Concrete Nontrivial Two-Dimensional Witnesses -/

section Witnesses

private abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

private lemma hasGradientAt_one_sub_half_norm_sq (y : EuclideanPlane) :
    HasGradientAt (fun z : EuclideanPlane ↦ 1 - (1 / 2 : ℝ) * ‖z‖ ^ 2) (-y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun z : EuclideanPlane ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ EuclideanPlane y) y := by
    refine (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  have hm : HasFDerivAt (fun z : EuclideanPlane ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 : ℝ) • InnerProductSpace.toDual ℝ EuclideanPlane y)) y :=
    hsq.const_mul (1 / 2 : ℝ)
  have hsub := (hasFDerivAt_const (1 : ℝ) y).fun_sub hm
  refine hsub.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Exact quadratic unbiasedness witness on `EuclideanSpace ℝ (Fin 2)`.** For the concave
quadratic objective `f(y) = 1 - (1 / 2) * ‖y‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`, every `δ > 0`,
and every query point `x`, `gradient f x = -x`, and both the expected one-point spherical gradient
estimator and `gradient (ballSmoothedFun δ f) x` equal the exact gradient `-x` with zero bias. -/
theorem exists_euclideanPlane_quadratic_sphericalGradEst_unbiased :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 - (1 / 2 : ℝ) * ‖y‖ ^ 2
    ∀ (x : EuclideanSpace ℝ (Fin 2)) {δ : ℝ}, 0 < δ →
      gradient f x = -x ∧
      ∫ u, sphericalGradEst (EuclideanSpace ℝ (Fin 2)) δ f x u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = -x ∧
      gradient (ballSmoothedFun δ f) x = -x := by
  intro f x δ hδ
  have : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanPlane) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hgrad_all : ∀ y : EuclideanPlane, gradient f y = -y := fun y ↦
    (hasGradientAt_one_sub_half_norm_sq y).gradient
  have hdiff_all : ∀ y : EuclideanPlane, DifferentiableAt ℝ f y := fun y ↦
    (hasGradientAt_one_sub_half_norm_sq y).differentiableAt
  have hgrad_cont : Continuous (gradient f) := by
    rw [funext hgrad_all]
    exact continuous_neg
  have hgrad_bdd : ∀ R : ℝ, ∃ M, ∀ y ∈ Metric.ball x R, ‖gradient f y‖ ≤ M := fun R ↦ by
    refine ⟨‖x‖ + |R|, fun y hy ↦ ?_⟩
    rw [hgrad_all y, norm_neg]
    have hy_lt : ‖y - x‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
    calc ‖y‖ = ‖x + (y - x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + |R| := add_le_add_right (hy_lt.le.trans (le_abs_self R)) _
  have hf_cont : Continuous f := by
    dsimp [f]
    fun_prop
  have hstokes := integral_sphericalGradEst_eq_integral_gradient hδ hf_cont.continuousOn
    (fun y _ ↦ hdiff_all y) hgrad_cont.continuousOn (hgrad_bdd δ)
  have hball_avg : ∫ w, gradient f (x + δ • w) ∂uniformBallMeasure (0 : EuclideanPlane) 1 = -x := by
    simp_rw [hgrad_all, neg_add_rev]
    have hint_w : Integrable (fun w : EuclideanPlane ↦ -(δ • w))
        (uniformBallMeasure (0 : EuclideanPlane) 1) :=
      (((memLp_id_uniformBallMeasure (0 : EuclideanPlane) 1 1).integrable le_rfl).smul δ).neg
    rw [integral_add hint_w (integrable_const (-x)), integral_neg, integral_smul,
      integral_id_uniformBallMeasure 0 zero_le_one, smul_zero, neg_zero, zero_add, integral_const,
      probReal_univ, one_smul]
  have hgrad_bs := gradient_ballSmoothedFun_eq_integral_sphericalGradEst hδ one_pos
    (fun y _ ↦ hdiff_all y) hgrad_cont.continuousOn (hgrad_bdd (δ + 1))
  exact ⟨hgrad_all x, hstokes.trans hball_avg, hgrad_bs.trans (hstokes.trans hball_avg)⟩

/-- **Sharp `1 / δ ^ 2` second-moment blowup witness on `EuclideanSpace ℝ (Fin 2)`.** For the
smooth objective `f(y) = 1 - (1 / 2) * ‖y‖ ^ 2` with nonzero baseline value `f 0 = 1` at the
stationary point `x = 0` (`gradient f 0 = 0`), the one-point spherical gradient estimator is
unbiased (`𝔼[ĝ_δ] = 0`) for every `δ > 0`, yet its second moment equals
`(2 * (1 - (1 / 2) * δ ^ 2) / δ) ^ 2`, which satisfies `1 / δ ^ 2 ≤ 𝔼[‖ĝ_δ‖ ^ 2]` for every
`δ ∈ (0, 1)` and diverges to `+∞` as `δ → 0⁺`. -/
theorem exists_euclideanPlane_sphericalGradEst_variance_blowup :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 - (1 / 2 : ℝ) * ‖y‖ ^ 2
    f 0 = 1 ∧
      (∀ {δ : ℝ}, 0 < δ →
        ∫ u, sphericalGradEst (EuclideanSpace ℝ (Fin 2)) δ f 0 u
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 0 ∧
        ∫ u, ‖sphericalGradEst (EuclideanSpace ℝ (Fin 2)) δ f 0 u‖ ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
          (2 * (1 - (1 / 2 : ℝ) * δ ^ 2) / δ) ^ 2) ∧
      (∀ {δ : ℝ}, 0 < δ → δ < 1 →
        1 / δ ^ 2 ≤
          ∫ u, ‖sphericalGradEst (EuclideanSpace ℝ (Fin 2)) δ f 0 u‖ ^ 2
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
  intro f
  have hf0 : f 0 = 1 := by simp [f]
  have hfinrank : Module.finrank ℝ EuclideanPlane = 2 := finrank_euclideanSpace_fin
  have hmom_eq : ∀ {δ : ℝ}, 0 < δ →
      ∫ u, ‖sphericalGradEst EuclideanPlane δ f 0 u‖ ^ 2
        ∂uniformSphereMeasure EuclideanPlane =
        (2 * (1 - (1 / 2 : ℝ) * δ ^ 2) / δ) ^ 2 := by
    intro δ hδ
    have hconst_norm : ∀ u : Metric.sphere (0 : EuclideanPlane) 1,
        ‖sphericalGradEst EuclideanPlane δ f 0 u‖ ^ 2 =
          (2 * (1 - (1 / 2 : ℝ) * δ ^ 2) / δ) ^ 2 := fun u ↦ by
      rw [sphericalGradEst_apply, hfinrank, Nat.cast_ofNat, zero_add, norm_smul,
        norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, sq_abs]
      have hfu : f (δ • (u : EuclideanPlane)) = 1 - (1 / 2 : ℝ) * δ ^ 2 := by
        dsimp [f]
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hδ.le]
      rw [hfu]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hconst_norm), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hf0, ?_, ?_⟩
  · intro δ hδ
    have hunb := (exists_euclideanPlane_quadratic_sphericalGradEst_unbiased (0 : EuclideanPlane)
      hδ).2.1
    rw [neg_zero] at hunb
    exact ⟨hunb, hmom_eq hδ⟩
  · intro δ hδ hδ1
    rw [hmom_eq hδ, div_pow]
    have hδ_sq : δ ^ 2 < 1 := by nlinarith
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg δ)

end Witnesses

end Optimization
