/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromovPolar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic

/-!
# Bishop–Gromov Volume Comparison Theorem

Proves the sharp Bishop–Gromov volume comparison theorem on complete boundaryless smooth
Riemannian manifolds `(M, g)` of dimension `n ≥ 2` with `Ric ≥ (n - 1) K g`:
constant-curvature model volumes and Riccati comparison, matrix Riccati–Jacobi monotonicity of
`𝒜_p(v, r) / s_K(r)^(n - 1)`, volume ratio monotonicity `R ↦ Vol(B(p, R)) / V_K(R)`,
Euclidean (`K = 0`) and sphere (`K > 0`) corollaries, and the doubling estimate.
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.Geometry.Riemannian

open TauCeti TauCeti.Manifold

/-! ### 1. Constant-curvature model spaces and Riccati comparison -/

section ModelVolume

/-- Generalized sine `s_K(r)` of the constant-curvature `K` model space. -/
def modelSine (K r : ℝ) : ℝ :=
  if 0 < K then Real.sin (Real.sqrt K * r) / Real.sqrt K
  else if K < 0 then Real.sinh (Real.sqrt (-K) * r) / Real.sqrt (-K)
  else r

/-- Generalized cosine `c_K(r) = s_K'(r)` of the constant-curvature `K` model space. -/
@[expose] def modelCosine (K r : ℝ) : ℝ :=
  if 0 < K then Real.cos (Real.sqrt K * r)
  else if K < 0 then Real.cosh (Real.sqrt (-K) * r)
  else 1

/-- Mean curvature `cot_K(r) = c_K(r) / s_K(r)` of geodesic spheres in the model space. -/
@[expose] def modelCotangent (K r : ℝ) : ℝ := modelCosine K r / modelSine K r

@[simp] theorem modelSine_zero (K : ℝ) : modelSine K 0 = 0 := by
  unfold modelSine; split_ifs <;> simp

@[simp] theorem modelSine_zero_left (r : ℝ) : modelSine 0 r = r := by simp [modelSine]

@[simp] theorem modelCosine_zero (K : ℝ) : modelCosine K 0 = 1 := by
  unfold modelCosine; split_ifs <;> simp

@[simp] theorem modelCosine_zero_left (r : ℝ) : modelCosine 0 r = 1 := by simp [modelCosine]

/-- For positive curvature `K > 0`, `modelSine K r = sin (√K · r) / √K`. -/
theorem modelSine_of_pos {K : ℝ} (hK : 0 < K) (r : ℝ) :
    modelSine K r = Real.sin (Real.sqrt K * r) / Real.sqrt K := by
  simp [modelSine, hK]

/-- For negative curvature `K < 0`, `modelSine K r = sinh (√(-K) · r) / √(-K)`. -/
theorem modelSine_of_neg {K : ℝ} (hK : K < 0) (r : ℝ) :
    modelSine K r = Real.sinh (Real.sqrt (-K) * r) / Real.sqrt (-K) := by
  simp [modelSine, hK, hK.not_gt]

theorem hasDerivAt_modelSine (K r : ℝ) : HasDerivAt (modelSine K) (modelCosine K r) r := by
  unfold modelSine modelCosine; split_ifs with hK hKn
  · have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    refine (((Real.hasDerivAt_sin (Real.sqrt K * r)).comp r
      ((hasDerivAt_id r).const_mul (Real.sqrt K))).div_const (Real.sqrt K)).congr_deriv ?_
    simp only [mul_one]; field_simp [hs]
  · have hs : Real.sqrt (-K) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hKn)).ne'
    refine (((Real.hasDerivAt_sinh (Real.sqrt (-K) * r)).comp r
      ((hasDerivAt_id r).const_mul (Real.sqrt (-K)))).div_const (Real.sqrt (-K))).congr_deriv ?_
    simp only [mul_one]; field_simp [hs]
  · exact hasDerivAt_id r

theorem hasDerivAt_modelCosine (K r : ℝ) : HasDerivAt (modelCosine K) (-K * modelSine K r) r := by
  unfold modelCosine modelSine; split_ifs with hK hKn
  · have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    refine ((Real.hasDerivAt_cos (Real.sqrt K * r)).comp r
      ((hasDerivAt_id r).const_mul (Real.sqrt K))).congr_deriv ?_
    simp only [mul_one]; field_simp [hs]; rw [Real.sq_sqrt hK.le]; ring
  · have hs : Real.sqrt (-K) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hKn)).ne'
    refine ((Real.hasDerivAt_cosh (Real.sqrt (-K) * r)).comp r
      ((hasDerivAt_id r).const_mul (Real.sqrt (-K)))).congr_deriv ?_
    simp only [mul_one]; field_simp [hs]; rw [Real.sq_sqrt (neg_pos.mpr hKn).le]; ring
  · have hK0 : K = 0 := le_antisymm (not_lt.mp hK) (not_lt.mp hKn)
    simpa [hK0] using hasDerivAt_const r (1 : ℝ)

theorem continuous_modelSine (K : ℝ) : Continuous (modelSine K) :=
  Differentiable.continuous fun r ↦ (hasDerivAt_modelSine K r).differentiableAt

theorem modelSine_pos {K r : ℝ} (hr : 0 < r) (hbound : 0 < K → r < Real.pi / Real.sqrt K) :
    0 < modelSine K r := by
  unfold modelSine; split_ifs with hK hKn
  · have hs : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hr) ((lt_div_iff₀' hs).mp (hbound hK)))
      hs
  · exact div_pos (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hKn)) hr))
      (Real.sqrt_pos.mpr (neg_pos.mpr hKn))
  · exact hr

theorem tendsto_modelSine_div_zero (K : ℝ) :
    Tendsto (fun r : ℝ ↦ modelSine K r / r) (𝓝[≠] 0) (𝓝 1) := by
  simpa [modelSine_zero, modelCosine_zero, div_eq_inv_mul] using
    hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_modelSine K 0)

theorem tendsto_mul_modelCotangent_zero (K : ℝ) :
    Tendsto (fun r : ℝ ↦ r * modelCotangent K r) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Tendsto (modelCosine K) (𝓝[≠] 0) (𝓝 1) := by
    simpa [modelCosine_zero] using
      (((hasDerivAt_modelCosine K 0).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have hd := hc.div (tendsto_modelSine_div_zero K) one_ne_zero
  rw [div_one] at hd
  exact hd.congr fun r ↦ by
    simp only [Pi.div_apply, modelCotangent, div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-- Volume `ω_{n-1} = n · vol(B¹(ℝⁿ))` of the unit sphere `S^{n-1} ⊂ ℝⁿ`. -/
@[expose] def unitSphereVolume (n : ℕ) : ℝ :=
  (n : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- Effective upper radius `min (max 0 R) (π / √K)` for `K > 0`, or `max 0 R` for `K ≤ 0`. -/
@[expose] def modelBallRadius (K R : ℝ) : ℝ :=
  if 0 < K then min (max 0 R) (Real.pi / Real.sqrt K) else max 0 R

/-- Volume `V_K(R)` of a geodesic ball of radius `R` in the `n`-dimensional model space of
constant sectional curvature `K`. -/
@[expose] def modelBallVolume (n : ℕ) (K R : ℝ) : ℝ :=
  unitSphereVolume n * ∫ r in (0 : ℝ)..(modelBallRadius K R), (modelSine K r) ^ (n - 1)

theorem unitSphereVolume_pos {n : ℕ} (hn : 1 ≤ n) : 0 < unitSphereVolume n :=
  mul_pos (by exact_mod_cast hn) (ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
    measure_ball_lt_top.ne)

/-- The unit sphere volume `ω_{n-1}` is nonnegative for every `n : ℕ`. -/
theorem unitSphereVolume_nonneg (n : ℕ) : 0 ≤ unitSphereVolume n :=
  mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg

/-- The `0`-dimensional unit sphere `S⁰ ⊂ ℝ¹` has volume `2`. -/
theorem unitSphereVolume_one : unitSphereVolume 1 = 2 := by
  unfold unitSphereVolume
  have hball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = ENNReal.ofReal 2 := by
    simpa [Nat.doubleFactorial] using
      InnerProductSpace.volume_ball_of_dim_odd (E := EuclideanSpace ℝ (Fin 1)) (k := 0)
        (by simp) 0 1
  simp [hball]

/-- Unfolding equation for `modelBallRadius`. -/
theorem modelBallRadius_def (K R : ℝ) :
    modelBallRadius K R = if 0 < K then min (max 0 R) (Real.pi / Real.sqrt K) else max 0 R :=
  rfl

/-- For nonpositive curvature `K ≤ 0` and nonnegative radius `0 ≤ R`, `modelBallRadius K R = R`. -/
theorem modelBallRadius_of_nonpos {K R : ℝ} (hK : K ≤ 0) (hR : 0 ≤ R) :
    modelBallRadius K R = R := by
  simp [modelBallRadius, hK.not_gt, max_eq_right hR]

/-- For positive curvature `K > 0` and nonnegative radius `0 ≤ R`,
`modelBallRadius K R = min R (π / √K)`. -/
theorem modelBallRadius_of_pos {K R : ℝ} (hK : 0 < K) (hR : 0 ≤ R) :
    modelBallRadius K R = min R (Real.pi / Real.sqrt K) := by
  simp [modelBallRadius, hK, max_eq_right hR]

theorem modelBallRadius_pos {K R : ℝ} (hR : 0 < R) : 0 < modelBallRadius K R := by
  unfold modelBallRadius; split_ifs with hK
  · exact lt_min (lt_max_of_lt_right hR) (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))
  · exact lt_max_of_lt_right hR

/-- Generalized sine `s_K(r)` is nonnegative for `0 ≤ r ≤ modelBallRadius K R`. -/
theorem modelSine_nonneg_of_le_modelBallRadius {K R r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ modelBallRadius K R) : 0 ≤ modelSine K r := by
  rcases hr0.eq_or_lt with rfl | hrpos; · simp
  by_cases hK : 0 < K
  · have hle : r ≤ Real.pi / Real.sqrt K :=
      hr.trans (by unfold modelBallRadius; rw [ite_eq_left hK]; exact min_le_right _ _)
    rcases hle.eq_or_lt with rfl | hlt
    · simp [modelSine, hK, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hK).ne']
    · exact (modelSine_pos hrpos (fun _ ↦ hlt)).le
  · exact (modelSine_pos hrpos (fun h ↦ absurd h hK)).le

/-- Unfolding equation for `modelBallVolume`. -/
theorem modelBallVolume_def (n : ℕ) (K R : ℝ) :
    modelBallVolume n K R =
      unitSphereVolume n * ∫ r in (0 : ℝ)..(modelBallRadius K R), (modelSine K r) ^ (n - 1) :=
  rfl

theorem modelBallVolume_pos {n : ℕ} (hn : 1 ≤ n) {K R : ℝ} (hR : 0 < R) :
    0 < modelBallVolume n K R := by
  have hrad := modelBallRadius_pos (K := K) hR
  refine mul_pos (unitSphereVolume_pos hn)
    (intervalIntegral.integral_pos hrad ((continuous_modelSine K).pow (n - 1)).continuousOn
      (fun r hr ↦ pow_nonneg (modelSine_nonneg_of_le_modelBallRadius hr.1.le hr.2) _)
      ⟨modelBallRadius K R / 2, ⟨(half_pos hrad).le, (half_lt_self hrad).le⟩,
        pow_pos (modelSine_pos (half_pos hrad) fun hK ↦ lt_of_lt_of_le (half_lt_self hrad)
          (by unfold modelBallRadius; rw [ite_eq_left hK]; exact min_le_right _ _)) _⟩)

/-- In dimension `1` with positive curvature `K > 0` and `R ≥ π / √K`, the model ball volume
saturates at `2 * (π / √K)`. -/
theorem modelBallVolume_one_of_pos {K R : ℝ} (hK : 0 < K) (hR : Real.pi / Real.sqrt K ≤ R) :
    modelBallVolume 1 K R = 2 * (Real.pi / Real.sqrt K) := by
  have hpi_nonneg : 0 ≤ Real.pi / Real.sqrt K := div_nonneg Real.pi_nonneg (Real.sqrt_nonneg K)
  rw [modelBallVolume_def, unitSphereVolume_one,
    modelBallRadius_of_pos hK (hpi_nonneg.trans hR), min_eq_right hR]
  simp

/-- In dimension `1` with nonpositive curvature `K ≤ 0` and `0 ≤ R`,
`modelBallVolume 1 K R = 2 * R`. -/
theorem modelBallVolume_one_of_nonpos {K R : ℝ} (hK : K ≤ 0) (hR : 0 ≤ R) :
    modelBallVolume 1 K R = 2 * R := by
  rw [modelBallVolume_def, unitSphereVolume_one, modelBallRadius_of_nonpos hK hR]
  simp

/-- For nonpositive curvature `K ≤ 0`, the model ball volume `R ↦ modelBallVolume n K R` is
continuous on `ℝ`. -/
theorem continuous_modelBallVolume_nonpos (n : ℕ) {K : ℝ} (hK : K ≤ 0) :
    Continuous (fun R ↦ modelBallVolume n K R) :=
  continuous_const.mul <|
    (intervalIntegral.continuous_primitive (fun a b ↦
      ((continuous_modelSine K).pow (n - 1)).intervalIntegrable a b) 0).comp <| by
        have hrad : modelBallRadius K = fun R : ℝ ↦ max 0 R :=
          funext fun R ↦ by simp [modelBallRadius, hK.not_gt]
        rw [hrad]
        exact continuous_const.max continuous_id

/-- The model ball volume `R ↦ modelBallVolume n K R` is monotone on `[0, ∞)`. -/
theorem modelBallVolume_mono_right {n : ℕ} {K r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    modelBallVolume n K r ≤ modelBallVolume n K R := by
  have hrad_nonneg : 0 ≤ modelBallRadius K r := by
    by_cases hK : 0 < K
    · rw [modelBallRadius_of_pos hK hr]
      exact le_min hr (div_nonneg Real.pi_nonneg (Real.sqrt_nonneg K))
    · rw [modelBallRadius_of_nonpos (not_lt.mp hK) hr]
      exact hr
  have hrad_le : modelBallRadius K r ≤ modelBallRadius K R := by
    by_cases hK : 0 < K
    · rw [modelBallRadius_of_pos hK hr, modelBallRadius_of_pos hK (hr.trans hrR)]
      exact min_le_min_right _ hrR
    · rw [modelBallRadius_of_nonpos (not_lt.mp hK) hr,
        modelBallRadius_of_nonpos (not_lt.mp hK) (hr.trans hrR)]
      exact hrR
  rw [modelBallVolume_def, modelBallVolume_def]
  refine mul_le_mul_of_nonneg_left ?_ (unitSphereVolume_nonneg n)
  have hint1 : IntervalIntegrable (fun t ↦ (modelSine K t) ^ (n - 1)) volume
      0 (modelBallRadius K r) :=
    ((continuous_modelSine K).pow (n - 1)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t ↦ (modelSine K t) ^ (n - 1)) volume
      (modelBallRadius K r) (modelBallRadius K R) :=
    ((continuous_modelSine K).pow (n - 1)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  exact le_add_of_nonneg_right <| intervalIntegral.integral_nonneg hrad_le fun t ht ↦
    pow_nonneg (modelSine_nonneg_of_le_modelBallRadius (hrad_nonneg.trans ht.1) ht.2) (n - 1)

theorem modelBallVolume_zero_curvature {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    modelBallVolume n 0 R = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [modelBallVolume, modelBallRadius, ite_eq_right (lt_irrefl (0 : ℝ)), max_eq_right hR,
    unitSphereVolume, Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin n)) hR]
  simp only [modelSine_zero_left, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR n), integral_pow, hn1,
    zero_pow (show n ≠ 0 by omega), sub_zero,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast hn1]
  field_simp [hn0]

/-- Gromov's integral ratio lemma: if `f / g` is nonincreasing on `(0, R]` with `f ≥ 0, g > 0`,
then `(∫₀ʳ f) * (∫₀ᴿ g) ≥ (∫₀ᴿ f) * (∫₀ʳ g)` for `0 ≤ r ≤ R`. -/
theorem integral_mul_le_of_mul_le {f g : ℝ → ℝ} {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R)
    (hmono : ∀ x ∈ Ioc 0 r, ∀ y ∈ Ioc r R, f y * g x ≤ f x * g y) :
    (∫ y in (0 : ℝ)..R, f y) * (∫ x in (0 : ℝ)..r, g x) ≤
      (∫ x in (0 : ℝ)..r, f x) * (∫ y in (0 : ℝ)..R, g y) := by
  have hf1 := hf.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hr0 hrR))
  have hf2 := hf.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hr0 hrR))
  have hg1 := hg.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hr0 hrR))
  have hg2 := hg.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hr0 hrR))
  rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2,
    ← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
  have hcross : (∫ y in r..R, f y) * (∫ x in (0 : ℝ)..r, g x) ≤
      (∫ x in (0 : ℝ)..r, f x) * (∫ y in r..R, g y) := by
    simp_rw [intervalIntegral.integral_of_le hrR, intervalIntegral.integral_of_le hr0]
    have h1 : (∫ y in Ioc r R, f y) * (∫ x in Ioc (0 : ℝ) r, g x) =
        ∫ y in Ioc r R, ∫ x in Ioc (0 : ℝ) r, f y * g x := by
      simp_rw [integral_const_mul, integral_mul_const]
    have h2 : (∫ x in Ioc (0 : ℝ) r, f x) * (∫ y in Ioc r R, g y) =
        ∫ y in Ioc r R, ∫ x in Ioc (0 : ℝ) r, f x * g y := by
      simp_rw [integral_mul_const, integral_const_mul]
    rw [h1, h2]
    exact setIntegral_mono_on
      (by simp_rw [integral_const_mul]; exact hf2.1.mul_const _)
      (by simp_rw [integral_mul_const]; exact hg2.1.const_mul _)
      measurableSet_Ioc fun y hy ↦ setIntegral_mono_on
        (hg1.1.const_mul (f y)) (hf1.1.mul_const (g y)) measurableSet_Ioc
        fun x hx ↦ hmono x hx y hy
  linarith

/-- **Riccati comparison inequality**: if `h'(r) ≤ -h(r)² - K` on `(0, T]` with
`s_K(r)² (h(r) - cot_K(r)) → 0` as `r → 0⁺`, then `h(r) ≤ cot_K(r)` on `(0, T]`. -/
theorem le_modelCotangent_of_riccati_le {K T : ℝ} {h : ℝ → ℝ}
    (hbound : 0 < K → T < Real.pi / Real.sqrt K)
    (hh_diff : ∀ r ∈ Ioc 0 T, HasDerivAt h (deriv h r) r)
    (hric : ∀ r ∈ Ioc 0 T, deriv h r ≤ -(h r) ^ 2 - K)
    (hlim : Tendsto (fun r ↦ (modelSine K r) ^ 2 * (h r - modelCotangent K r)) (𝓝[>] 0) (𝓝 0)) :
    ∀ r ∈ Ioc 0 T, h r ≤ modelCotangent K r := by
  let g : ℝ → ℝ := fun r ↦ (modelSine K r) ^ 2 * (h r - modelCotangent K r)
  have hs_pos : ∀ r ∈ Ioc 0 T, 0 < modelSine K r := fun r hr ↦
    modelSine_pos hr.1 fun hK ↦ hr.2.trans_lt (hbound hK)
  have hg_deriv : ∀ r ∈ Ioc 0 T, HasDerivAt g
      (2 * modelSine K r * modelCosine K r * (h r - modelCotangent K r) +
        (modelSine K r) ^ 2 * (deriv h r + (modelCosine K r / modelSine K r) ^ 2 + K)) r := by
    intro r hr; have hs : modelSine K r ≠ 0 := (hs_pos r hr).ne'
    have hcot : HasDerivAt (modelCotangent K) (-((modelCosine K r / modelSine K r) ^ 2 + K)) r := by
      refine ((hasDerivAt_modelCosine K r).div (hasDerivAt_modelSine K r) hs).congr_deriv ?_
      field_simp [hs]; ring
    exact (((hasDerivAt_modelSine K r).pow 2).mul ((hh_diff r hr).sub hcot)).congr_deriv
      (by dsimp only [Pi.pow_apply, Pi.sub_apply]; ring)
  have hg_anti : ∀ a b, 0 < a → a ≤ b → b ≤ T → g b ≤ g a := fun a b ha hab hb ↦
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun x hx ↦ (hg_deriv x ⟨ha.trans_le hx.1, hx.2.trans hb⟩).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hg_deriv x
          ⟨ha.trans hx.1, hx.2.le.trans hb⟩).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hxI : x ∈ Ioc 0 T := ⟨ha.trans hx.1, hx.2.le.trans hb⟩
        rw [(hg_deriv x hxI).deriv]
        have hs0 : modelSine K x ≠ 0 := (hs_pos x hxI).ne'
        have hricx := hric x hxI
        have halg : 2 * modelSine K x * modelCosine K x * (h x - modelCotangent K x) +
            (modelSine K x) ^ 2 * (-(h x) ^ 2 - K + (modelCosine K x / modelSine K x) ^ 2 + K) =
            -(modelSine K x * (h x - modelCotangent K x)) ^ 2 := by
          unfold modelCotangent; field_simp [hs0]; ring
        nlinarith [sq_nonneg (modelSine K x),
          sq_nonneg (modelSine K x * (h x - modelCotangent K x))])
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  intro r hr
  have hgr : g r ≤ 0 := ge_of_tendsto hlim <|
    Filter.mem_of_superset (Ioo_mem_nhdsGT hr.1) fun a ha ↦ hg_anti a r ha.1 ha.2.le hr.2
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hgr (sq_pos_of_pos (hs_pos r hr)))

end ModelVolume

/-! ### 2. Ricci curvature comparison for the radial area density -/

section RicciAreaComparison

open scoped Matrix.Norms.Operator

private def matTraceCLM {m : ℕ} : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin m) ℝ ℝ).toContinuousLinearMap

private def matTransposeCLM {m : ℕ} :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
     map_smul' := fun c M ↦ Matrix.transpose_smul c M } :
    Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ).toContinuousLinearMap

private theorem matrix_eq_sum_single {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.single, Matrix.sum_apply, ite_and]

private theorem hasDerivWithinAt_matrix {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {s : Set ℝ}
    {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (B t i j) s t) :
    HasDerivWithinAt A (B t) s t := by
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single _, matrix_eq_sum_single (B t)]
  exact HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ (h i j).smul_const _

private theorem hasDerivAt_matrix {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun r ↦ A r i j) (B t i j) t) : HasDerivAt A (B t) t := by
  rw [show A = fun r ↦ ∑ i, ∑ j, A r i j • Matrix.single i j (1 : ℝ) from
      funext fun r ↦ matrix_eq_sum_single _, matrix_eq_sum_single (B t)]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

private theorem continuousOn_matrix {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {s : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun r ↦ A r i j) s) : ContinuousOn A s :=
  (LinearMap.continuous_of_finiteDimensional (f := ({
    toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      (Fin m → Fin m → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ))).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j)

private theorem matrix_inv_eq_ringInverse {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M⁻¹ = Ring.inverse M := by
  by_cases h : IsUnit M.det
  · obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr h
    rw [Ring.inverse_unit]; exact Matrix.inv_eq_right_inv (by exact_mod_cast u.mul_inv)
  · rw [Ring.inverse_non_unit _ (mt (Matrix.isUnit_iff_isUnit_det M).mp h)]
    exact Matrix.nonsing_inv_apply_not_isUnit M h

private theorem trace_sq_ge_sq_trace_div {m : ℕ} (hm : 1 ≤ m) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ = U) : (U.trace) ^ 2 / (m : ℝ) ≤ (U * U).trace := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have htr : (U * U).trace = ∑ i : Fin m, ∑ j : Fin m, (U i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : U j i = U i j := congrFun (congrFun hU i) j
    rw [hji, sq]
  have hdiag : ∑ i : Fin m, (U i i) ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, (U i j) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ (U i j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hcs : (∑ i : Fin m, U i i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (U i i) ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin m)))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ U i i)
  rw [htr, div_le_iff₀ hm_pos, mul_comm]
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag hm_pos.le)

/-- **Matrix Riccati comparison**: for a matrix Jacobi solution `A'' + R A = 0` with `A(0) = 0`,
`A'(0) = I`, symmetric Wronskian `Aᵀ A' = (A')ᵀ A`, `det A ≠ 0`, and `tr R ≥ m K` on `(0, T]`,
we have `det A > 0` and `det A(t) / s_K(t)^m` is nonincreasing on `(0, T]`. -/
private theorem antitoneOn_det_div_modelSine_pow_of_matrix_jacobi {m : ℕ} (hm : 1 ≤ m) {K T : ℝ}
    (hT : 0 < T) (hbound : 0 < K → T < Real.pi / Real.sqrt K)
    {A B R : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hAd : ∀ t ∈ Icc 0 T, HasDerivWithinAt A (B t) (Icc 0 T) t)
    (hAd_o : ∀ t ∈ Ioc 0 T, HasDerivAt A (B t) t) (hBc : ContinuousOn B (Icc 0 T))
    (hBd : ∀ t ∈ Ioc 0 T, HasDerivAt B (-(R t * A t)) t)
    (hW : ∀ t ∈ Ioc 0 T, (A t)ᵀ * B t = (B t)ᵀ * A t)
    (hRtr : ∀ t ∈ Ioc 0 T, (m : ℝ) * K ≤ (R t).trace)
    (hA0 : A 0 = 0) (hB0 : B 0 = 1) (hdet : ∀ t ∈ Ioc 0 T, (A t).det ≠ 0) :
    AntitoneOn (fun t ↦ (A t).det / (modelSine K t) ^ m) (Ioc 0 T) ∧
      ∀ t ∈ Ioc 0 T, 0 < (A t).det := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hAc : ContinuousOn A (Icc 0 T) := fun t ht ↦ (hAd t ht).continuousWithinAt
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • A t) (𝓝[>] 0) (𝓝 (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp (hAd 0 (left_mem_Icc.mpr hT.le))).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) fun x hx ↦
        ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩))
    rw [hB0] at h1; exact h1.congr fun t ↦ by simp [slope_def_module, hA0]
  have hdet_pos : ∀ t ∈ Ioc 0 T, 0 < (A t).det := by
    have h1 : Tendsto (fun t : ℝ ↦ (t⁻¹ • A t).det) (𝓝[>] 0) (𝓝 1) := by
      rw [← Matrix.det_one (n := Fin m) (R := ℝ)]
      exact (Matrix.differentiable_det.continuous.tendsto 1).comp hslope
    obtain ⟨ε, hεpos, hεI⟩ := ((h1.eventually (Ioi_mem_nhds zero_lt_one)).and
      (Ioc_mem_nhdsGT hT)).exists
    have hAε : 0 < (A ε).det := by
      change 0 < (ε⁻¹ • A ε).det at hεpos; rw [Matrix.det_smul, Fintype.card_fin] at hεpos
      exact pos_of_mul_pos_right hεpos (pow_nonneg (inv_nonneg.mpr hεI.1.le) m)
    intro t ht; by_contra hle; push Not at hle
    have hu : uIcc t ε ⊆ Ioc 0 T := fun x hx ↦
      ⟨(lt_min ht.1 hεI.1).trans_le hx.1, hx.2.trans (max_le ht.2 hεI.2)⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc
      (Matrix.differentiable_det.continuous.comp_continuousOn
        (hAc.mono (hu.trans Ioc_subset_Icc_self)))
      (Icc_subset_uIcc ⟨(lt_of_le_of_ne hle (hdet t ht)).le, hAε.le⟩)
    exact hdet c (hu hc) hc0
  let U : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦ B t * (A t)⁻¹
  have hUsymm : ∀ t ∈ Ioc 0 T, (U t)ᵀ = U t := fun t ht ↦ by
    have hinv : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht))
    have h1 := congrArg (fun M ↦ ((A t)⁻¹)ᵀ * M * (A t)⁻¹) (hW t ht)
    rw [← Matrix.mul_assoc ((A t)⁻¹)ᵀ,
      show ((A t)⁻¹)ᵀ * (A t)ᵀ = 1 by rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one],
      Matrix.one_mul, Matrix.mul_assoc ((A t)⁻¹)ᵀ, Matrix.mul_assoc (B t)ᵀ, hinv,
      Matrix.mul_one] at h1
    rw [Matrix.transpose_mul]; exact h1.symm
  have hUd : ∀ t ∈ Ioc 0 T, HasDerivAt U (-R t - U t * U t) t := fun t ht ↦ by
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (A t)).mpr (isUnit_iff_ne_zero.mpr (hdet t ht))
    have hinv_d : HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * B t * (A t)⁻¹) t := by
      simp_rw [matrix_inv_eq_ringInverse]
      refine ((hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt t
        (hAd_o t ht)).congr_deriv ?_
      change -((↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ) * B t * (↑u⁻¹ : Matrix (Fin m) (Fin m) ℝ)) =
        -(Ring.inverse (A t)) * B t * Ring.inverse (A t)
      rw [← hu, Ring.inverse_unit, neg_mul, neg_mul]
    refine ((hBd t ht).mul hinv_d).congr_deriv ?_
    simp only [U, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet t ht)), Matrix.mul_one]; abel
  let h : ℝ → ℝ := fun t ↦ (U t).trace / (m : ℝ)
  have hh_d : ∀ r ∈ Ioc 0 T, HasDerivAt h (((-R r - U r * U r).trace) / (m : ℝ)) r := fun r hr ↦
    (matTraceCLM.hasFDerivAt.comp_hasDerivAt r (hUd r hr)).div_const (m : ℝ)
  have hle_cot : ∀ t ∈ Ioc 0 T, h t ≤ modelCotangent K t := fun t ht ↦
    le_modelCotangent_of_riccati_le hbound
      (fun r hr ↦ by rw [(hh_d r hr).deriv]; exact hh_d r hr)
      (fun r hr ↦ by
        rw [(hh_d r hr).deriv]
        have htr : (-R r - U r * U r).trace = -(R r).trace - (U r * U r).trace := by
          simp [Matrix.trace, Matrix.diag, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        have h1 := hRtr r hr; have h2 := trace_sq_ge_sq_trace_div hm (hUsymm r hr)
        change ((-R r - U r * U r).trace) / (m : ℝ) ≤ -((U r).trace / (m : ℝ)) ^ 2 - K
        rw [htr, div_pow, div_le_iff₀ hm_pos]; field_simp [hm_pos.ne'] at h2 ⊢; nlinarith)
      (by
        have htU : Tendsto (fun r : ℝ ↦ r • U r) (𝓝[>] 0) (𝓝 1) := by
          have hB_t : Tendsto B (𝓝[>] 0) (𝓝 1) := by
            simpa [hB0] using (hBc 0 (left_mem_Icc.mpr hT.le)).tendsto.mono_left
              (nhdsWithin_le_iff.mpr
                (Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self))
          have hinv1 : ContinuousAt (Inv.inv : Matrix (Fin m) (Fin m) ℝ → _) 1 := by
            simp_rw [show (Inv.inv : Matrix (Fin m) (Fin m) ℝ → _) = Ring.inverse from
              funext matrix_inv_eq_ringInverse]
            exact NormedRing.inverse_continuousAt (1 : (Matrix (Fin m) (Fin m) ℝ)ˣ)
          refine (by simpa [Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin m) (Fin m) ℝ))]
            using hB_t.mul (hinv1.tendsto.comp hslope) :
            Tendsto (fun r : ℝ ↦ B r * (r⁻¹ • A r)⁻¹) (𝓝[>] 0) (𝓝 1)).congr' ?_
          filter_upwards [Ioc_mem_nhdsGT hT] with r hr
          simp [U, Matrix.inv_eq_right_inv (show (r⁻¹ • A r) * (r • (A r)⁻¹) = 1 by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet r hr))])]
        have hth : Tendsto (fun r : ℝ ↦ r * h r) (𝓝[>] 0) (𝓝 1) := by
          have htr := ((matTraceCLM.continuous.tendsto 1).comp htU).div_const (m : ℝ)
          rw [show matTraceCLM (1 : Matrix (Fin m) (Fin m) ℝ) / (m : ℝ) = 1 by
            simp [matTraceCLM, Matrix.trace, Matrix.diag, div_self hm_pos.ne']] at htr
          exact htr.congr fun r ↦ by simp [h, matTraceCLM, Matrix.trace, Matrix.diag, mul_div_assoc]
        simpa using (((((tendsto_modelSine_div_zero K).mono_left
            (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).pow 2).mul
          (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds)).mul
          (hth.sub ((tendsto_mul_modelCotangent_zero K).mono_left
            (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)))).congr' (by
          filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
          change (modelSine K r / r) ^ 2 * r * (r * h r - r * modelCotangent K r) =
            (modelSine K r) ^ 2 * (h r - modelCotangent K r)
          field_simp [hr.ne'])) t ht
  have hs_pos : ∀ t ∈ Ioc 0 T, 0 < modelSine K t := fun t ht ↦
    modelSine_pos ht.1 fun hK ↦ ht.2.trans_lt (hbound hK)
  let ψ : ℝ → ℝ := fun t ↦ (A t).det / (modelSine K t) ^ m
  have hψ_d : ∀ t ∈ Ioc 0 T, HasDerivAt ψ (((A t).det * ((m : ℝ) * h t) * (modelSine K t) ^ m -
        (A t).det * ((m : ℝ) * (modelSine K t) ^ (m - 1) * modelCosine K t)) /
        ((modelSine K t) ^ m) ^ 2) t := fun t ht ↦
    (((Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr (hdet t ht))).comp_hasDerivAt t
      (hAd_o t ht)).congr_deriv (by
        change (A t).det * ((A t)⁻¹ * B t).trace = _
        rw [Matrix.trace_mul_comm (A t)⁻¹ (B t)]; dsimp only [h, U]
        rw [mul_div_cancel₀ _ hm_pos.ne'])).div
      ((hasDerivAt_modelSine K t).pow m) (pow_ne_zero m (hs_pos t ht).ne')
  refine ⟨antitoneOn_of_deriv_nonpos (convex_Ioc 0 T)
    (fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_, hdet_pos⟩
  have htI : t ∈ Ioc 0 T := interior_subset ht
  rw [(hψ_d t htI).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hsm : (modelSine K t) ^ m = (modelSine K t) ^ (m - 1) * modelSine K t := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hsub : h t * modelSine K t - modelCosine K t ≤ 0 := by
    have := mul_le_mul_of_nonneg_right (hle_cot t htI) (hs_pos t htI).le
    rw [modelCotangent, div_mul_cancel₀ _ (hs_pos t htI).ne'] at this; linarith
  have hfac : (A t).det * ((m : ℝ) * h t) * (modelSine K t) ^ m -
      (A t).det * ((m : ℝ) * (modelSine K t) ^ (m - 1) * modelCosine K t) =
      (A t).det * (m : ℝ) * (modelSine K t) ^ (m - 1) *
        (h t * modelSine K t - modelCosine K t) := by
    rw [hsm]; ring
  rw [hfac]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (hdet_pos t htI).le hm_pos.le) (pow_nonneg (hs_pos t htI).le _)) hsub

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private def expDerivLin (p : M) (w : TangentSpace I p) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p w) :=
  (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w).toLinearMap

private def tangentCastEquiv {q₁ q₂ : M} (hq : q₁ = q₂) :
    TangentSpace I q₁ ≃ₗᵢ[ℝ] TangentSpace I q₂ := by
  subst hq; exact LinearIsometryEquiv.refl ℝ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem tangentCastEquiv_eq {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁) :
    tangentCastEquiv (I := I) hq u = u := by subst hq; rfl

/-- Along a unit-speed geodesic `γ(r) = exp_p(r v)` in an adapted parallel orthonormal frame
`(E_none, E_some i)`, the radial area density equals `|det A(r)|`. -/
private theorem radialAreaDensity_eq_abs_det_frame {m : ℕ} (hm : m = Module.finrank ℝ E - 1)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r' r : ℝ} (hr0 : 0 < r) (hrr' : r ≤ r')
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Icc 0 r'))
    (bp : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I p)) (hbp_none : bp none = v)
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (J : Fin m → ∀ s, TangentSpace I (γ s))
    (hJ_def : ∀ j s, J j s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • bp (some j)))
    (hJ_orth : ∀ j, (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp none = 0) :
    radialAreaDensity I M p v r =
      |(Matrix.of fun i j : Fin m ↦
        (frameCoord hγ (hr0.le.trans hrr') bFull (J j) r).ofLp (some i)).det| := by
  subst hγ_def
  have hr'_nn : 0 ≤ r' := hr0.le.trans hrr'
  have hrI : r ∈ Icc 0 r' := ⟨hr0.le, hrr'⟩
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  let T : TangentSpace I p →ₗ[ℝ] TangentSpace I (riemannianExp I M p (r • v)) :=
    expDerivLin (I := I) p (r • v)
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j : Fin m ↦
    (frameCoord hγ hr'_nn bFull (J j) r).ofLp (some i)
  have hTJ : ∀ l : Fin m, T (bp (some l)) = r⁻¹ • J l r := fun l ↦ by
    rw [hJ_def l r]
    change T (bp (some l)) = r⁻¹ • T (r • bp (some l))
    rw [map_smul, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  have hrv : ⟪T (bp none), T (bp none)⟫_ℝ = 1 := by
    rw [hbp_none]
    exact inner_mfderiv_riemannianExp_unit_radial (by rw [hexp_univ]; exact mem_univ _) hv
  have hgauss : ∀ j : Fin m, ⟪T (bp none), T (bp (some j))⟫_ℝ = 0 := fun j ↦ by
    rw [hbp_none, hTJ j, real_inner_smul_right, hJ_def j r]
    have h0 : ⟪bp none, bp (some j)⟫_ℝ = 0 := bp.orthonormal.2 (Option.some_ne_none j).symm
    rw [hbp_none] at h0
    have ha : ⟪T v, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
        (r • bp (some j))⟫_ℝ = 0 :=
      inner_mfderiv_riemannianExp_radial_angular (by rw [hexp_univ]; exact mem_univ _) h0
    rw [ha, mul_zero]
  let G : Matrix (Option (Fin m)) (Option (Fin m)) ℝ :=
    Matrix.of fun k l ↦ match k, l with
      | none, none => (1 : ℝ)
      | none, some _ => 0
      | some _, none => 0
      | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j
  have hG : Matrix.gram ℝ (fun k ↦ T (bp k)) = G := by
    ext k l; simp only [Matrix.gram_apply, G, Matrix.of_apply]
    cases k with
    | none => cases l with
      | none => exact hrv
      | some j => exact hgauss j
    | some i => cases l with
      | none => rw [real_inner_comm]; exact hgauss i
      | some j =>
        rw [hTJ i, hTJ j, real_inner_smul_left, real_inner_smul_right,
          ← inner_frameCoord hγ hr'_nn bFull (J i) (J j) hrI,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
        simp only [hJ_orth i, hJ_orth j, star_trivial, mul_zero, zero_add, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hblock_det : G.det = (r⁻¹ ^ 2) ^ m * A.det ^ 2 := by
    let eOpt : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv m
    rw [← Matrix.det_reindex_self eOpt.symm G, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, eOpt,
      finSuccEquiv_zero, finSuccEquiv_succ, Fin.val_zero, pow_zero, one_mul, G,
      Matrix.of_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
    have hsub : ((Matrix.of fun k l ↦ match k, l with
        | none, none => (1 : ℝ) | none, some _ => 0 | some _, none => 0
        | some i, some j => (r⁻¹ • r⁻¹ • (Aᵀ * A)) i j).submatrix
        (finSuccEquiv m) (finSuccEquiv m)).submatrix Fin.succ Fin.succ =
        (r⁻¹ ^ 2) • (Aᵀ * A) := by
      ext i j; simp [sq, mul_assoc]
    rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsq_T : T.normDet ^ 2 = (Matrix.gram ℝ fun k ↦ T (bp k)).det := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using LinearMap.normDet_sq_eq_det_gram T bp
  have hsq : (radialAreaDensity I M p v r) ^ 2 = (|A.det|) ^ 2 := by
    rw [radialAreaDensity_def, ← hm, mul_pow]
    change (r ^ m) ^ 2 * T.normDet ^ 2 = |A.det| ^ 2
    rw [hsq_T, hG, hblock_det, sq_abs, ← mul_assoc, ← pow_mul, mul_comm m 2, pow_mul, ← mul_pow,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hr0.ne'), one_pow, one_mul]
  exact (sq_eq_sq₀ (radialAreaDensity_nonneg p v hr0.le) (abs_nonneg _)).mp hsq

private theorem curveVelocityWithin_riemannianExp_ray (p : M) (v : TangentSpace I p)
    {r' : ℝ} (hr' : 0 < r') {r : ℝ} (hr : r ∈ Icc 0 r') :
    curveVelocityWithin I (fun x : ℝ ↦ riemannianExp I M p (x • v)) (Icc 0 r') r =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) v := by
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) (fun x : ℝ ↦ x • v) r
      (ContinuousLinearMap.toSpanSingleton ℝ v) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr
      (((hasDerivAt_id r).smul_const v).congr_deriv (one_smul ℝ v)).hasFDerivAt
  have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) :=
    ((contMDiffOn_riemannianExp p).contMDiffAt
      (by rw [hexp_univ]; exact univ_mem)).mdifferentiableAt (by simp)
  have hcomp := hexp_d.hasMFDerivAt.comp r hray
  rw [curveVelocityWithin_apply]
  change (mfderivWithin 𝓘(ℝ, ℝ) I (riemannianExp I M p ∘ fun x : ℝ ↦ x • v) (Icc 0 r') r)
    (1 : TangentSpace 𝓘(ℝ, ℝ) r) = _
  rw [hcomp.hasMFDerivWithinAt.mfderivWithin (uniqueDiffOn_Icc hr' r hr).uniqueMDiffWithinAt]
  change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
    ((1 : ℝ) • (v : TangentSpace I p)) = _
  rw [one_smul]

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem ricci_trace_le_frameCurvMat_trace {m : ℕ} (hm : m = Module.finrank ℝ E - 1)
    (hdim : 2 ≤ Module.finrank ℝ E) {K r' r : ℝ} (hr' : 0 < r') (hr : r ∈ Icc 0 r')
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 r'))
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (hb_none : bFull none = curveVelocityWithin I γ (Icc 0 r') 0) :
    (m : ℝ) * K ≤
      (Matrix.of fun i j : Fin m ↦
        frameCurvMat hγ hr'.le bFull r (some i) (some j)).trace := by
  let b_r := bFull.map (geodesicParallelEquiv hγ hr'.le hr)
  have hbr_none : b_r none = curveVelocityWithin I γ (Icc 0 r') r := by
    simp only [b_r, OrthonormalBasis.map_apply, geodesicParallelEquiv_apply, hb_none]
    exact geodesicParallelSection_curveVelocityWithin hγ hr'.le hr
  have htr : (Matrix.of fun i j : Fin m ↦
      frameCurvMat hγ hr'.le bFull r (some i) (some j)).trace =
      (leviCivitaConnection I M).ricciTensor (γ r) (curveVelocityWithin I γ (Icc 0 r') r)
        (curveVelocityWithin I γ (Icc 0 r') r) := by
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner (γ r) b_r _ _, Fintype.sum_option,
      hbr_none, (leviCivitaConnection I M).curvatureTensor_self, LinearMap.zero_apply,
      inner_zero_right, zero_add, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag, Matrix.of_apply, frameCurvMat_apply, b_r, OrthonormalBasis.map_apply,
      geodesicParallelEquiv_apply]
    exact real_inner_comm _ _
  rw [htr]
  have hvel_norm : ‖curveVelocityWithin I γ (Icc 0 r') r‖ = 1 := by
    rw [← hbr_none]; exact b_r.orthonormal.1 none
  have hric_r := hRic (γ r) (curveVelocityWithin I γ (Icc 0 r') r)
  rw [hvel_norm, one_pow, mul_one,
    show ((Module.finrank ℝ E : ℝ) - 1) = (m : ℝ) by
      rw [hm, Nat.cast_sub (by omega), Nat.cast_one]] at hric_r
  exact hric_r

private theorem frame_jacobi_det_ne_zero {m : ℕ} {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1)
    {r' r : ℝ} (hr0 : 0 < r) (hrr' : r < r') (hmin : dist p (riemannianExp I M p (r' • v)) = r')
    {γ : ℝ → M} (hγ_def : γ = fun s ↦ riemannianExp I M p (s • v))
    (hγ : IsGeodesicCurveOn I γ (Icc 0 r'))
    (bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)))
    (w : Fin m → TangentSpace I p) (hw_linind : LinearIndependent ℝ w)
    (J : Fin m → ∀ s, TangentSpace I (γ s))
    (hJ_def : ∀ j s, J j s =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • w j))
    (hJ_orth : ∀ j, (frameCoord hγ (hr0.trans hrr').le bFull (J j) r).ofLp none = 0) :
    (Matrix.of fun i j : Fin m ↦
      (frameCoord hγ (hr0.trans hrr').le bFull (J j) r).ofLp (some i)).det ≠ 0 := by
  subst hγ_def; have hr'_pos : 0 < r' := hr0.trans hrr'; intro hdet0
  obtain ⟨c, hc_ne, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hsumJ : ∑ j : Fin m, c j • J j r = 0 := by
    have hcoord0 : ∀ k : Option (Fin m), (frameCoord hγ hr'_pos.le bFull
        (fun s ↦ ∑ j : Fin m, c j • J j s) r).ofLp k = 0 := fun k ↦ by
      simp only [frameCoord_apply, inner_sum, real_inner_smul_right]
      cases k with
      | none =>
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 := hJ_orth j; simp only [frameCoord_apply] at h0; rw [h0, mul_zero]
      | some i =>
        simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, frameCoord_apply, mul_comm] using
          congrFun hAc i
    rw [← sum_frameCoord hγ hr'_pos.le bFull (fun s ↦ ∑ j : Fin m, c j • J j s) ⟨hr0.le, hrr'.le⟩]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hcoord0 k, zero_smul]
  let w' : Fin m → TangentSpace 𝓘(ℝ, TangentSpace I p) (r • v) := w
  have hlin : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v)
      (∑ j : Fin m, (c j * r) • w' j) = 0 := by
    rw [map_sum]; convert hsumJ using 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hJ_def j r, mul_smul, map_smul]; rfl
  have hker := (injective_iff_map_eq_zero _).mp
    (injective_mfderiv_riemannianExp_of_lt_minimizing hv hr0 hrr' hmin) _ hlin
  exact hc_ne (funext fun j ↦ (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hw_linind
    (fun j ↦ c j * r) hker j)).resolve_right hr0.ne')

/-- **Bishop–Gromov radial area comparison (monotonicity)**: on a complete boundaryless smooth
Riemannian manifold of dimension `n ≥ 2` with `Ric ≥ (n - 1) K g`, the ratio
`r ↦ 𝒜_p(v, r) / s_K(r)^(n - 1)` is nonincreasing on `(0, c(p, v))`. -/
theorem antitoneOn_radialAreaDensity_div_modelSine_pow (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) :
    AntitoneOn (fun r ↦ radialAreaDensity I M p v r / (modelSine K r) ^ (Module.finrank ℝ E - 1))
      {r : ℝ | 0 < r ∧ ENNReal.ofReal r < cutTime I M p v} := by
  intro s hs t ht hst
  obtain ⟨r', htr', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime ht.1.le ht.2
  have hr'_pos : 0 < r' := ht.1.trans htr'
  have hbound : 0 < K → t < Real.pi / Real.sqrt K := fun hK ↦
    (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))).mp
      (ht.2.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p))
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hgeo_univ : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  let m : ℕ := Module.finrank ℝ E - 1; have hm : 1 ≤ m := by omega
  let γ : ℝ → M := fun r ↦ riemannianExp I M p (r • v)
  have hγ : IsGeodesicCurveOn I γ (Icc 0 r') :=
    ((isGeodesicCurveOnFrom_maximalGeodesic (I := I) (p := p) (v := v)).isGeodesicCurveOn.congr
      (fun r _ ↦ riemannianExp_smul p v r)).mono (uniqueDiffOn_Icc hr'_pos)
      (by rw [hgeo_univ]; exact subset_univ _)
  have hγ0 : γ 0 = p := by simp [γ]
  let e0 : TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I p := tangentCastEquiv hγ0
  let v₀ : TangentSpace I (γ 0) := curveVelocityWithin I γ (Icc 0 r') 0
  have hv₀_eq : e0 v₀ = v := by
    have hv0' : v₀ = mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) v :=
      curveVelocityWithin_riemannianExp_ray p v hr'_pos (left_mem_Icc.mpr hr'_pos.le)
    rw [tangentCastEquiv_eq hγ0 v₀, hv0', zero_smul]
    exact congrArg (fun T ↦ T v) (mfderiv_riemannianExp_zero (I := I) (M := M) (p := p))
  have hv₀_norm : ‖v₀‖ = 1 := by rw [← e0.norm_map, hv₀_eq, hv]
  have hfin_orth : Module.finrank ℝ (Submodule.span ℝ {v₀})ᗮ = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v₀})
    have h2 : Module.finrank ℝ (Submodule.span ℝ {v₀}) = 1 :=
      finrank_span_singleton (fun h ↦ by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm)
    have h3 := TauCeti.finrank_tangentSpace (I := I) (γ 0); omega
  let bOrth : OrthonormalBasis (Fin m) ℝ (Submodule.span ℝ {v₀})ᗮ :=
    (stdOrthonormalBasis ℝ (Submodule.span ℝ {v₀})ᗮ).reindex (finCongr hfin_orth)
  let e_vec : Option (Fin m) → TangentSpace I (γ 0) := Option.elim' v₀ (fun i ↦ (bOrth i).val)
  have horth_e : Orthonormal ℝ e_vec := ⟨fun k ↦ by
    cases k with | none => exact hv₀_norm | some i => exact bOrth.orthonormal.1 i,
    fun k l hkl ↦ by
      cases k with
      | none => cases l with
        | none => exact absurd rfl hkl
        | some j => exact (bOrth j).property v₀ (Submodule.mem_span_singleton_self v₀)
      | some i => cases l with
        | none =>
          rw [real_inner_comm]
          exact (bOrth i).property v₀ (Submodule.mem_span_singleton_self v₀)
        | some j => exact bOrth.orthonormal.2 (fun h ↦ hkl (congrArg some h))⟩
  let bFull_raw := basisOfLinearIndependentOfCardEqFinrank horth_e.linearIndependent (by
    rw [Fintype.card_option, Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) (γ 0)]; omega)
  let bFull : OrthonormalBasis (Option (Fin m)) ℝ (TangentSpace I (γ 0)) :=
    bFull_raw.toOrthonormalBasis
      (by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth_e)
  have hbFull_eq : ∀ k, bFull k = e_vec k := fun k ↦ by
    rw [show bFull k = bFull_raw k from congrFun (Basis.coe_toOrthonormalBasis _ _) k]
    simp [bFull_raw]
  let w : Fin m → TangentSpace I p := fun j ↦ e0 (bOrth j).val
  have hvw : ∀ j, ⟪v, w j⟫_ℝ = 0 := fun j ↦ by
    rw [← hv₀_eq, e0.inner_map_map]
    exact (bOrth j).property v₀ (Submodule.mem_span_singleton_self v₀)
  let J : Fin m → ∀ r, TangentSpace I (γ r) := fun j r ↦
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) (r • w j)
  have hJ_univ : ∀ j, IsJacobiFieldOn I γ (J j) univ := fun j ↦ by
    have h := isJacobiFieldOn_mfderiv_riemannianExp_bishop_gromov_polar (I := I) p v (w j)
    rwa [hgeo_univ] at h
  have hJ : ∀ j, IsJacobiFieldOn I γ (J j) (Icc 0 r') := fun j ↦
    (hJ_univ j).mono (uniqueDiffOn_Icc hr'_pos) (subset_univ _)
  have hJ_inf : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (J j r)) (Icc 0 r') := fun j ↦
    (((by rw [← contMDiffOn_univ, ← hexp_univ]; exact contMDiffOn_riemannianExp p :
      ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp (contMDiff_mk_smul_normed v (w j))).contMDiffOn
  have hJ_orth : ∀ j, ∀ r ∈ Icc 0 r', (frameCoord hγ hr'_pos.le bFull (J j) r).ofLp none = 0 :=
    fun j r hr ↦ by
      simp only [frameCoord_apply, hbFull_eq none, e_vec, Option.elim'_none]
      rw [geodesicParallelSection_curveVelocityWithin hγ hr'_pos.le hr,
        curveVelocityWithin_riemannianExp_ray p v hr'_pos hr]
      exact inner_mfderiv_riemannianExp_radial_angular (by rw [hexp_univ]; exact mem_univ _) (hvw j)
  have hJ0 : ∀ j, J j 0 = 0 := fun j ↦ by
    let T := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v)
    exact (map_smul T (0 : ℝ) (w j : TangentSpace 𝓘(ℝ, TangentSpace I p) ((0 : ℝ) • v))).trans
      (zero_smul ℝ _)
  let A : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
    Matrix.of fun i j ↦ (frameCoord hγ hr'_pos.le bFull (J j) r).ofLp (some i)
  let B : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦ Matrix.of fun i j ↦
    (frameCoord hγ hr'_pos.le bFull
      (alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r')) r).ofLp (some i)
  let R : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r ↦
    Matrix.of fun i j ↦ frameCurvMat hγ hr'_pos.le bFull r (some i) (some j)
  have hA0 : A 0 = 0 := by ext i j; simp [A, frameCoord_apply, hJ0 j]
  have hB0 : B 0 = 1 := by
    ext i j; simp only [B, Matrix.of_apply, frameCoord_apply, geodesicParallelSection_apply_left]
    have hDJ0 :
        alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r') 0 = (bOrth j).val := by
      have h1 : alongCurveWithin (leviCivitaConnection I M) γ (J j) (Icc 0 r') 0 = w j := by
        rw [(hJ_univ j).alongCurveWithin_subset
          (uniqueDiffOn_Icc hr'_pos 0 (left_mem_Icc.mpr hr'_pos.le)) (subset_univ _)
          (left_mem_Icc.mpr hr'_pos.le), ← hgeo_univ]
        exact alongCurveWithin_mfderiv_riemannianExp_zero_bishop_gromov_polar p v (w j)
      exact h1.trans (tangentCastEquiv_eq hγ0 (bOrth j).val)
    rw [hDJ0, hbFull_eq (some i)]; simp only [e_vec, Option.elim'_some]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq,
        show ‖(bOrth i : TangentSpace I (γ 0))‖ = 1 from bOrth.orthonormal.1 i, one_pow]
    · rw [Matrix.one_apply_ne hij]; exact bOrth.orthonormal.2 hij
  have hAd_all : ∀ r ∈ Icc 0 r', HasDerivWithinAt A (B r) (Icc 0 r') r := fun r hr ↦
    hasDerivWithinAt_matrix (A := A) (B := B) fun i j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (some i)).hasFDerivAt.comp_hasDerivWithinAt r
        (hasDerivWithinAt_frameCoord hr'_pos hγ bFull ((hJ_inf j).of_le (by simp)) hr)
  have hBd_all : ∀ r ∈ Ioo 0 r', HasDerivAt B (-(R r * A r)) r := fun r hr ↦
    hasDerivAt_matrix (A := B) (B := fun s ↦ -(R s * A s)) fun i j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (some i)).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_frameCoord_jacobi hr'_pos (hJ j) bFull hr)).congr_deriv (by
          change -(euclideanMatCLM (frameCurvMat hγ hr'_pos.le bFull r)
            (frameCoord hγ hr'_pos.le bFull (J j) r)).ofLp (some i) = _
          rw [euclideanMatCLM_apply, Fintype.sum_option, hJ_orth j r (Ioo_subset_Icc_self hr),
            mul_zero, zero_add]
          simp only [Matrix.neg_apply, Matrix.mul_apply, R, A, Matrix.of_apply])
  have hW : ∀ r ∈ Ioc 0 t, (A r)ᵀ * B r = (B r)ᵀ * A r := fun r hr ↦ by
    let W : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦ (A s)ᵀ * B s - (B s)ᵀ * A s
    have hdiff : ∀ x ∈ Ioo 0 r', HasDerivAt W 0 x := fun x hx ↦ by
      have hAx := (hAd_all x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      have hBx := hBd_all x hx
      refine (((matTransposeCLM.hasFDerivAt.comp_hasDerivAt x hAx).mul hBx).sub
        ((matTransposeCLM.hasFDerivAt.comp_hasDerivAt x hBx).mul hAx)).congr_deriv ?_
      have hRT : (R x)ᵀ = R x := by
        ext i j; simp only [Matrix.transpose_apply, R, Matrix.of_apply]
        exact congrFun (congrFun (frameCurvMat_transpose hγ hr'_pos.le bFull (t := x)) i) j
      change (B x)ᵀ * B x + (A x)ᵀ * (-(R x * A x)) -
        ((-(R x * A x))ᵀ * A x + (B x)ᵀ * B x) = 0
      rw [Matrix.transpose_neg, Matrix.transpose_mul, hRT, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc]; abel
    have hcont : ContinuousOn W (Icc 0 r') := by
      have hAc : ContinuousOn A (Icc 0 r') := fun x hx ↦ (hAd_all x hx).continuousWithinAt
      have hBc : ContinuousOn B (Icc 0 r') := continuousOn_matrix fun i j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (some i)).continuous.comp_continuousOn
          (continuousOn_frameCoord hγ hr'_pos.le bFull (hJ j).contMDiffOn_alongCurveWithin)
      exact ((matTransposeCLM.continuous.comp_continuousOn hAc).mul hBc).sub
        ((matTransposeCLM.continuous.comp_continuousOn hBc).mul hAc)
    have hW0 : W 0 = 0 := by simp [W, hA0]
    have hWeq : ∀ ε ∈ Ioo 0 r, W r = W ε := fun ε hε ↦
      constant_of_has_deriv_right_zero (hcont.mono (Icc_subset_Icc hε.1.le (hr.2.trans htr'.le)))
        (fun x hx ↦ (hdiff x
          ⟨hε.1.trans_le hx.1, lt_trans hx.2 (hr.2.trans_lt htr')⟩).hasDerivWithinAt)
        r (right_mem_Icc.mpr hε.2.le)
    have htend0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
      simpa [hW0] using (hcont 0 (left_mem_Icc.mpr hr'_pos.le)).tendsto.mono_left
        (nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hr'_pos) Ioo_subset_Icc_self))
    have htendr : Tendsto W (𝓝[>] 0) (𝓝 (W r)) :=
      (tendsto_const_nhds (x := W r)).congr' <|
        Filter.mem_of_superset (Ioo_mem_nhdsGT hr.1) fun ε hε ↦ hWeq ε hε
    exact sub_eq_zero.mp (tendsto_nhds_unique htendr htend0)
  have hBc_t : ContinuousOn B (Icc 0 t) := continuousOn_matrix fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (some i)).continuous.comp_continuousOn
      ((continuousOn_frameCoord hγ hr'_pos.le bFull (hJ j).contMDiffOn_alongCurveWithin).mono
        (Icc_subset_Icc le_rfl htr'.le))
  have hdet_ne : ∀ r ∈ Ioc 0 t, (A r).det ≠ 0 := fun r hr ↦
    frame_jacobi_det_ne_zero hv hr.1 (hr.2.trans_lt htr') hmin rfl hγ bFull w
      ((horth_e.linearIndependent.comp some (Option.some_injective (Fin m))).map' e0.toLinearMap
        (LinearMap.ker_eq_bot.mpr e0.injective)) J (fun _ _ ↦ rfl)
      (fun j ↦ hJ_orth j r ⟨hr.1.le, hr.2.trans htr'.le⟩)
  have hRtr : ∀ r ∈ Ioc 0 t, (m : ℝ) * K ≤ (R r).trace := fun r hr ↦
    ricci_trace_le_frameCurvMat_trace rfl hdim hr'_pos ⟨hr.1.le, hr.2.trans htr'.le⟩ hRic hγ bFull
      (hbFull_eq none)
  obtain ⟨hanti, hdet_pos⟩ := antitoneOn_det_div_modelSine_pow_of_matrix_jacobi hm ht.1 hbound
    (fun r hr ↦ (hAd_all r ⟨hr.1, hr.2.trans htr'.le⟩).mono (Icc_subset_Icc le_rfl htr'.le))
    (fun r hr ↦ (hAd_all r ⟨hr.1.le, hr.2.trans htr'.le⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_lt htr')))
    hBc_t (fun r hr ↦ hBd_all r ⟨hr.1, hr.2.trans_lt htr'⟩) hW hRtr hA0 hB0 hdet_ne
  have harea : ∀ r ∈ Ioc 0 t, radialAreaDensity I M p v r = |(A r).det| := fun r hr ↦
    radialAreaDensity_eq_abs_det_frame rfl hv hr.1 (hr.2.trans htr'.le) rfl hγ (bFull.map e0)
      (by simp [hbFull_eq none, e_vec, hv₀_eq]) bFull J
      (fun j s ↦ by simp [J, w, hbFull_eq (some j), e_vec])
      (fun j ↦ hJ_orth j r ⟨hr.1.le, hr.2.trans htr'.le⟩)
  have hst_t : s ∈ Ioc 0 t := ⟨hs.1, hst⟩; have htt_t : t ∈ Ioc 0 t := ⟨ht.1, le_rfl⟩
  dsimp only
  rw [harea s hst_t, harea t htt_t, abs_of_pos (hdet_pos s hst_t), abs_of_pos (hdet_pos t htt_t)]
  exact hanti hst_t htt_t hst

/-- **Bishop–Gromov radial area upper bound**:
`𝒜_p(v, r) ≤ s_K(r)^(n - 1)` for `0 < r < c(p, v)`. -/
theorem radialAreaDensity_le_modelSine_pow (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hcut : ENNReal.ofReal r < cutTime I M p v) :
    radialAreaDensity I M p v r ≤ (modelSine K r) ^ (Module.finrank ℝ E - 1) := by
  have hs_pos : 0 < modelSine K r := modelSine_pos hr fun hK ↦
    (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))).mp
      (hcut.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p))
  have hanti := antitoneOn_radialAreaDensity_div_modelSine_pow hdim hRic p hv
  have hq0 : riemannianExp I M p ((0 : ℝ) • v) = p := by simp
  have h0 : LinearMap.normDet (expDerivLin (I := I) p ((0 : ℝ) • v)) = 1 := by
    have h1 := mfderiv_riemannianExp_zero (I := I) (M := M) (p := p)
    have h2 : expDerivLin (I := I) p ((0 : ℝ) • v) =
        (tangentCastEquiv hq0.symm).toLinearIsometry.toLinearMap := by
      ext w
      have hw : expDerivLin (I := I) p ((0 : ℝ) • v) w = w := by
        change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) w = w
        rw [zero_smul]; exact congrArg (fun T ↦ T w) h1
      exact hw.trans (tangentCastEquiv_eq hq0.symm w).symm
    rw [h2]; exact LinearIsometry.normDet_eq_one _
  have hlim : Tendsto (fun t : ℝ ↦
      radialAreaDensity I M p v t / (modelSine K t) ^ (Module.finrank ℝ E - 1)) (𝓝[>] 0) (𝓝 1) := by
    let e := tangentEquivEuclidean (I := I) p
    have hdet_t : Tendsto (fun t : ℝ ↦ LinearMap.normDet (expDerivLin (I := I) p (t • v)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hcont : Continuous (fun t : ℝ ↦ LinearMap.normDet (expDerivLin (I := I) p (t • v))) := by
        have hc := (continuous_normDet_mfderiv_riemannianExp (I := I) p).comp
          (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • e.symm v)
        exact hc.congr fun t ↦ by
          change LinearMap.normDet (expDerivLin (I := I) p (e (t • e.symm v))) = _
          rw [map_smul, e.apply_symm_apply]
      simpa only [h0] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hsin_t : Tendsto (fun t : ℝ ↦ (modelSine K t / t) ^ (Module.finrank ℝ E - 1))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using ((tendsto_modelSine_div_zero K).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).pow (Module.finrank ℝ E - 1)
    have hdiv := hdet_t.div hsin_t one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    dsimp only [Pi.div_apply]
    rw [radialAreaDensity_def, div_pow, div_div_eq_mul_div, mul_comm]; rfl
  have hle1 : radialAreaDensity I M p v r / (modelSine K r) ^ (Module.finrank ℝ E - 1) ≤ 1 :=
    ge_of_tendsto hlim <| Filter.mem_of_superset (Ioo_mem_nhdsGT hr) fun t ht ↦
      hanti ⟨ht.1, ((ENNReal.ofReal_lt_ofReal_iff hr).mpr ht.2).trans hcut⟩ ⟨hr, hcut⟩ ht.2.le
  exact (div_le_one (pow_pos hs_pos _)).mp hle1

end RicciAreaComparison

/-! ### 3. Bishop–Gromov volume comparison and corollaries -/

section BishopGromovMain

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem toSphere_univ_toReal {n : ℕ} (hn : 1 ≤ n) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ).toReal = unitSphereVolume n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    finrank_euclideanSpace_fin, unitSphereVolume]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem integrableOn_cutRadialAreaDensity (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) (v : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun r : ℝ ↦
      if ENNReal.ofReal r < cutTime I M p (tangentEquivEuclidean (I := I) p v.val)
      then radialAreaDensity I M p (tangentEquivEuclidean (I := I) p v.val) r else 0)
      (Ioc 0 R) volume := by
  let e := tangentEquivEuclidean (I := I) p
  have hv : ‖e v.val‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp v.property]
  have hmeas_c : MeasurableSet {r : ℝ | ENNReal.ofReal r < cutTime I M p (e v.val)} :=
    isOpen_lt ENNReal.continuous_ofReal continuous_const |>.measurableSet
  have hcont_A : Continuous (fun r : ℝ ↦ radialAreaDensity I M p (e v.val) r) := by
    have heq : (fun r : ℝ ↦ radialAreaDensity I M p (e v.val) r) = fun r ↦
        r ^ (Module.finrank ℝ E - 1) * LinearMap.normDet
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
            (e (r • v.val))).toLinearMap :=
      funext fun r ↦ by rw [radialAreaDensity_def, map_smul]
    rw [heq]
    exact (continuous_pow _).mul ((continuous_normDet_mfderiv_riemannianExp (I := I) p).comp
      (continuous_id.smul continuous_const))
  refine Integrable.mono'
    ((((continuous_modelSine K).abs.pow
      (Module.finrank ℝ E - 1)).continuousOn.intervalIntegrable_of_Icc hR).1)
    (hcont_A.aestronglyMeasurable.indicator hmeas_c |>.congr (Eventually.of_forall fun r ↦ by
      simp [Set.indicator, e])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  split_ifs with hcut
  · rw [Real.norm_of_nonneg (radialAreaDensity_nonneg p (e v.val) hr.1.le)]
    exact (radialAreaDensity_le_modelSine_pow hdim hRic p hv hr.1 hcut).trans
      (pow_le_pow_left₀ (modelSine_pos hr.1 fun hK ↦
        (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))).mp
          (hcut.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p))).le (le_abs_self _) _)
  · rw [norm_zero]; exact pow_nonneg (abs_nonneg _) _

private theorem riemannianVolume_ball_le_ofReal_modelBallVolume (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ℝ} (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) (R : ℝ) :
    TauCeti.riemannianVolume I M (Metric.ball p R) ≤
      ENNReal.ofReal (modelBallVolume (Module.finrank ℝ E) K R) := by
  let e := tangentEquivEuclidean (I := I) p
  have hrad_nn : 0 ≤ modelBallRadius K R := by
    unfold modelBallRadius; split_ifs with hK
    · exact le_min (le_max_left _ _) (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg K))
    · exact le_max_left _ _
  rw [riemannianVolume_ball_eq_lintegral_radialAreaDensity (I := I) (by omega) p R]
  refine (lintegral_mono fun v ↦ ?_).trans (by
    rw [lintegral_const, modelBallVolume, ENNReal.ofReal_mul (unitSphereVolume_pos (by omega)).le,
      mul_comm, ← toSphere_univ_toReal (by omega), ENNReal.ofReal_toReal (measure_ne_top _ _)])
  have hv : ‖e v.val‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp v.property]
  have hs_int : IntegrableOn (fun r : ℝ ↦ (modelSine K r) ^ (Module.finrank ℝ E - 1))
      (Ioc 0 (modelBallRadius K R)) volume :=
    ((continuous_pow _ |>.comp (continuous_modelSine K)).continuousOn.intervalIntegrable_of_Icc
      hrad_nn).1
  rw [intervalIntegral.integral_of_le hrad_nn, ofReal_integral_eq_lintegral_ofReal hs_int
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
      pow_nonneg (modelSine_nonneg_of_le_modelBallRadius hr.1.le hr.2) _),
    ← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun r ↦ ?_
  by_cases hr0 : 0 < r
  · by_cases hrR : r < R
    · simp only [indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr0, hrR⟩)]
      split_ifs with hcut
      · have hrmod : r < modelBallRadius K R := by
          unfold modelBallRadius; split_ifs with hK
          · exact lt_min (lt_max_of_lt_right hrR)
              ((ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))).mp
                (hcut.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p)))
          · exact lt_max_of_lt_right hrR
        rw [indicator_of_mem (show r ∈ Ioo 0 (modelBallRadius K R) from ⟨hr0, hrmod⟩)]
        exact ENNReal.ofReal_le_ofReal (radialAreaDensity_le_modelSine_pow hdim hRic p hv hr0 hcut)
      · exact bot_le
    · rw [indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hrR h.2)]; exact bot_le
  · rw [indicator_of_notMem (fun h : r ∈ Ioo 0 R ↦ hr0 h.1)]; exact bot_le

/-- **Bishop–Gromov volume upper bound**: `Vol(B(p, R)) ≤ V_K(R)` for all `R ≥ 0`. -/
theorem riemannianVolume_ball_le_modelBallVolume (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {R : ℝ} (hR : 0 ≤ R) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p R) ≤
      modelBallVolume (Module.finrank ℝ E) K R := by
  have hmb_nn : 0 ≤ modelBallVolume (Module.finrank ℝ E) K R := by
    rcases hR.eq_or_lt with rfl | hRpos
    · have : modelBallRadius K 0 = 0 := by
        unfold modelBallRadius; split_ifs with hK
        · simp [min_eq_left (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg K))]
        · exact max_self 0
      simp [modelBallVolume, this]
    · exact (modelBallVolume_pos (by omega) hRpos).le
  exact ENNReal.toReal_le_of_le_ofReal hmb_nn
    (riemannianVolume_ball_le_ofReal_modelBallVolume hdim hRic p R)

/-- **Bishop–Gromov volume comparison theorem**: on a complete boundaryless smooth Riemannian
manifold `(M, g)` of dimension `n ≥ 2` with `Ric ≥ (n - 1) K g`, the volume ratio
`R ↦ Vol(B(p, R)) / V_K(R)` is nonincreasing on `(0, ∞)`. -/
theorem riemannianVolume_ball_div_modelBallVolume_antitoneOn (hdim : 2 ≤ Module.finrank ℝ E)
    {K : ℝ} (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w) (p : M) :
    AntitoneOn (fun R ↦ (TauCeti.riemannianVolume I M).real (Metric.ball p R) /
      modelBallVolume (Module.finrank ℝ E) K R) (Ioi 0) := by
  intro r hr R hR hrR
  have hVr : 0 < modelBallVolume (Module.finrank ℝ E) K r := modelBallVolume_pos (by omega) hr
  have hVR : 0 < modelBallVolume (Module.finrank ℝ E) K R := modelBallVolume_pos (by omega) hR
  rw [div_le_div_iff₀ hVR hVr]
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)); set e := tangentEquivEuclidean (I := I) p
  let A_v : sphere (0 : F) 1 → ℝ → ℝ := fun v x ↦
    if ENNReal.ofReal x < cutTime I M p (e v.val) then radialAreaDensity I M p (e v.val) x else 0
  let s_pow : ℝ → ℝ := fun x ↦ (modelSine K x) ^ (Module.finrank ℝ E - 1)
  have hrad_r : 0 < modelBallRadius K r := modelBallRadius_pos hr
  have hrad_R : 0 < modelBallRadius K R := modelBallRadius_pos hR
  have hrad_le : modelBallRadius K r ≤ modelBallRadius K R := by
    unfold modelBallRadius; split_ifs with hK
    · exact min_le_min_right _ (max_le_max_left 0 hrR)
    · exact max_le_max_left 0 hrR
  have hA_eq : ∀ (ρ : ℝ) (_ : 0 < ρ) (v : sphere (0 : F) 1),
      ∫⁻ x in Ioo (0 : ℝ) ρ, (if ENNReal.ofReal x < cutTime I M p (e v.val)
          then ENNReal.ofReal (radialAreaDensity I M p (e v.val) x) else 0) ∂volume =
        ENNReal.ofReal (∫ x in (0 : ℝ)..(modelBallRadius K ρ), A_v v x) := fun ρ hρ v ↦ by
    have hρ_rad := modelBallRadius_pos (K := K) hρ
    rw [intervalIntegral.integral_of_le hρ_rad.le, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_cutRadialAreaDensity hdim hRic p v hρ_rad.le)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        dsimp only [A_v]; split_ifs
        · exact radialAreaDensity_nonneg p (e v.val) hx.1.le
        · exact le_rfl),
      ← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x ↦ ?_
    change (Ioo 0 ρ).indicator (fun x ↦ if ENNReal.ofReal x < cutTime I M p (e v.val)
        then ENNReal.ofReal (radialAreaDensity I M p (e v.val) x) else 0) x =
      (Ioo 0 (modelBallRadius K ρ)).indicator (fun x ↦ ENNReal.ofReal (A_v v x)) x
    by_cases hx0 : 0 < x
    · by_cases hcut : ENNReal.ofReal x < cutTime I M p (e v.val)
      · have hx_lt_iff : x < ρ ↔ x < modelBallRadius K ρ := by
          unfold modelBallRadius; split_ifs with hK
          · have hpi := (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos
              (Real.sqrt_pos.mpr hK))).mp (hcut.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p))
            simp [max_eq_right hρ.le, hpi]
          · simp [max_eq_right hρ.le]
        by_cases hxρ : x < ρ
        · simp [A_v, indicator_of_mem (show x ∈ Ioo 0 ρ from ⟨hx0, hxρ⟩),
            indicator_of_mem (show x ∈ Ioo 0 (modelBallRadius K ρ) from ⟨hx0, hx_lt_iff.mp hxρ⟩),
            hcut]
        · simp [indicator_of_notMem (fun h : x ∈ Ioo 0 ρ ↦ hxρ h.2),
            indicator_of_notMem (fun h : x ∈ Ioo 0 (modelBallRadius K ρ) ↦ hxρ (hx_lt_iff.mpr h.2))]
      · simp only [A_v, Set.indicator_apply, hcut, ↓reduceIte, ENNReal.ofReal_zero]
        split_ifs <;> rfl
    · simp [indicator_of_notMem (fun h : x ∈ Ioo 0 ρ ↦ hx0 h.1),
        indicator_of_notMem (fun h : x ∈ Ioo 0 (modelBallRadius K ρ) ↦ hx0 h.1)]
  have hS_nn : ∀ ρ : ℝ, 0 < ρ → 0 ≤ ∫ x in (0 : ℝ)..(modelBallRadius K ρ), s_pow x := fun ρ hρ ↦
    intervalIntegral.integral_nonneg (modelBallRadius_pos hρ).le fun x hx ↦
      pow_nonneg (modelSine_nonneg_of_le_modelBallRadius hx.1 hx.2) _
  have hA_nn : ∀ (ρ : ℝ) (_ : 0 < ρ) (v : sphere (0 : F) 1),
      0 ≤ ∫ x in (0 : ℝ)..(modelBallRadius K ρ), A_v v x := fun ρ hρ v ↦
    intervalIntegral.integral_nonneg (modelBallRadius_pos hρ).le fun x hx ↦ by
      dsimp only [A_v]; split_ifs
      · exact radialAreaDensity_nonneg p (e v.val) hx.1
      · exact le_rfl
  have henn : TauCeti.riemannianVolume I M (Metric.ball p R) *
      ENNReal.ofReal (∫ x in (0 : ℝ)..(modelBallRadius K r), s_pow x) ≤
      TauCeti.riemannianVolume I M (Metric.ball p r) *
      ENNReal.ofReal (∫ y in (0 : ℝ)..(modelBallRadius K R), s_pow y) := by
    rw [riemannianVolume_ball_eq_lintegral_radialAreaDensity (I := I) (by omega) p R,
      riemannianVolume_ball_eq_lintegral_radialAreaDensity (I := I) (by omega) p r]
    change (∫⁻ v, ∫⁻ r in Ioo 0 R, (if ENNReal.ofReal r < cutTime I M p (e v.val) then
        ENNReal.ofReal (radialAreaDensity I M p (e v.val) r) else 0)
        ∂volume ∂volume.toSphere) * _ ≤
      (∫⁻ v, ∫⁻ x in Ioo 0 r, (if ENNReal.ofReal x < cutTime I M p (e v.val) then
        ENNReal.ofReal (radialAreaDensity I M p (e v.val) x) else 0) ∂volume ∂volume.toSphere) * _
    simp_rw [hA_eq R hR, hA_eq r hr, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun v ↦ ?_
    rw [← ENNReal.ofReal_mul (hA_nn R hR v), ← ENNReal.ofReal_mul (hA_nn r hr v)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv : ‖e v.val‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp v.property]
    refine integral_mul_le_of_mul_le hrad_r.le hrad_le
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrad_R.le |>.mpr
        (integrableOn_cutRadialAreaDensity hdim hRic p v hrad_R.le))
      (((continuous_modelSine K).pow _).continuousOn.intervalIntegrable_of_Icc hrad_R.le)
      fun x hx y hy ↦ ?_
    have hxy : x ≤ y := hx.2.trans hy.1.le
    dsimp only [A_v, s_pow]; split_ifs with hyc hxc
    · have hxs : 0 < modelSine K x := modelSine_pos hx.1 fun hK ↦
        (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))).mp
          (hxc.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p))
      have hys : 0 < modelSine K y := modelSine_pos (hx.1.trans_le hxy) fun hK ↦
        (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))).mp
          (hyc.trans_le (cutTime_le_pi_div_sqrt hdim hK hRic p))
      exact (div_le_div_iff₀ (pow_pos hys _) (pow_pos hxs _)).mp
        (antitoneOn_radialAreaDensity_div_modelSine_pow hdim hRic p hv ⟨hx.1, hxc⟩
          ⟨hx.1.trans_le hxy, hyc⟩ hxy)
    · exact absurd ((ENNReal.ofReal_le_ofReal hxy).trans_lt hyc) hxc
    · rw [zero_mul]
      exact mul_nonneg (radialAreaDensity_nonneg p (e v.val) hx.1.le)
        (pow_nonneg (modelSine_nonneg_of_le_modelBallRadius (hx.1.le.trans hxy) hy.2) _)
    · simp only [zero_mul, le_refl]
  have hfin_r : TauCeti.riemannianVolume I M (Metric.ball p r) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (riemannianVolume_ball_le_ofReal_modelBallVolume hdim hRic p r)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_r ENNReal.ofReal_ne_top) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hS_nn r hr),
    ENNReal.toReal_ofReal (hS_nn R hR)] at hreal
  have hmul := mul_le_mul_of_nonneg_left hreal (unitSphereVolume_pos (by omega) :
    0 < unitSphereVolume (Module.finrank ℝ E)).le
  dsimp only [Measure.real, modelBallVolume, s_pow] at hmul ⊢; linarith

/-- **Euclidean Bishop–Gromov corollary (`K = 0`)**: if `Ric ≥ 0`, then
`Vol(B(p, R)) ≤ ω_n Rⁿ = vol(B_R(ℝⁿ))`. -/
theorem riemannianVolume_ball_le_euclidean (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {R : ℝ} (hR : 0 ≤ R) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p R) ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R)).toReal := by
  rw [← modelBallVolume_zero_curvature (by omega) hR]
  exact riemannianVolume_ball_le_modelBallVolume hdim (K := 0) (fun x w ↦ by simpa using hRic x w)
    p hR

/-- **Positive-curvature Bishop–Gromov corollary**: if `Ric ≥ (n - 1) K g` (`K > 0`), then
`Vol(M) ≤ Vol(Sⁿ(1/√K))`. -/
theorem riemannianVolume_univ_le_sphere (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ} (hK : 0 < K)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) :
    (TauCeti.riemannianVolume I M).real univ ≤
      modelBallVolume (Module.finrank ℝ E) K (Real.pi / Real.sqrt K) := by
  have hrad : 0 < Real.pi / Real.sqrt K := div_pos Real.pi_pos (Real.sqrt_pos.mpr hK)
  have hsub : univ ⊆ Metric.ball p (Real.pi / Real.sqrt K + 1) := fun q _ ↦ by
    rw [mem_ball, dist_comm]
    exact (dist_le_pi_div_sqrt_of_ricci_ge hdim hK hRic p q).trans_lt (lt_add_one _)
  have hrad_eq : modelBallRadius K (Real.pi / Real.sqrt K + 1) =
      modelBallRadius K (Real.pi / Real.sqrt K) := by
    unfold modelBallRadius; rw [ite_eq_left hK, ite_eq_left hK, max_eq_right (by linarith),
      max_eq_right hrad.le, min_eq_right (by linarith), min_self]
  calc (TauCeti.riemannianVolume I M).real univ
      ≤ (TauCeti.riemannianVolume I M).real (Metric.ball p (Real.pi / Real.sqrt K + 1)) := by
        rw [eq_univ_of_univ_subset hsub]
    _ ≤ modelBallVolume (Module.finrank ℝ E) K (Real.pi / Real.sqrt K + 1) :=
        riemannianVolume_ball_le_modelBallVolume hdim hRic p (by linarith)
    _ = modelBallVolume (Module.finrank ℝ E) K (Real.pi / Real.sqrt K) := by
        simp only [modelBallVolume, hrad_eq]

/-- **Bishop–Gromov doubling inequality**: for `0 < r ≤ R`,
`Vol(B(p, R)) ≤ (V_K(R) / V_K(r)) · Vol(B(p, r))`. -/
theorem riemannianVolume_ball_doubling (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p R) ≤
      modelBallVolume (Module.finrank ℝ E) K R / modelBallVolume (Module.finrank ℝ E) K r *
        (TauCeti.riemannianVolume I M).real (Metric.ball p r) := by
  have hVR : 0 < modelBallVolume (Module.finrank ℝ E) K R :=
    modelBallVolume_pos (by omega) (hr.trans_le hrR)
  have h := riemannianVolume_ball_div_modelBallVolume_antitoneOn hdim hRic p hr
    (hr.trans_le hrR) hrR
  rw [div_le_iff₀ hVR] at h; exact h.trans_eq (by ring)

end BishopGromovMain

end PaperLib.Geometry.Riemannian
