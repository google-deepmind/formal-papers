module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.CapVolume
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.VoronoiComparison
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Borgwardt–Alzer Ball-Volume Ratio Bounds and Normalized Spherical Cap Angles

Consecutive Euclidean unit-ball volume ratios `ω_{n-1} / ω_n` and unit-sphere area ratios
`σ_{n-1} / σ_n`, their sharp Borgwardt and Alzer two-sided bounds and `n + 1 / 2` asymptotics, and
the normalized spherical cap area profile together with its smooth inverse colatitude angle:

1. **Consecutive ratios**: `Metric.unitBallVolumeRatio`, `Metric.unitSphereAreaRatio`,
   small-dimension values (`Metric.unitBallVolume_three`, etc.), the bridge
   `unitSphereAreaRatio n = ((n - 1) / n) * unitBallVolumeRatio n` (`1 ≤ n`), and the recurrence
   `unitBallVolumeRatio n * unitBallVolumeRatio (n + 1) = (n + 1) / (2 * π)` (`1 ≤ n`).
2. **Borgwardt and Alzer sharp bounds**: Borgwardt's bounds
   `√(n / (2π)) ≤ unitBallVolumeRatio n ≤ √((n + 1) / (2π))` (`1 ≤ n`), Alzer's strict lower bound
   `√((n + 1 / 2) / (2π)) < unitBallVolumeRatio n` (`1 ≤ n`), Alzer's upper bounds with constants
   `π / 2 - 1` (`1 ≤ n`, sharp at `n = 1`) and `8 / π - 2` (`2 ≤ n`, sharp at `n = 2`), the limit
   `2 * π * unitBallVolumeRatio n ^ 2 - n → 1 / 2`, and `n ≥ 4` sphere area ratio bounds.
3. **Normalized spherical cap area and inverse cap angle**: `Metric.sphericalCapSineIntegral`,
   `Metric.normalizedSphericalCapArea`, exact identification with
   `TauCeti.Probability.uniformSphereMeasure E` on open and closed spherical caps (`2 ≤ finrank`),
   and the inverse colatitude angle `Metric.sphericalCapAngle` on `[-1, 1]` with antipodal
   symmetry, strict monotonicity, continuity, interior derivative, and `n = 2, 3` closed forms.

## Main declarations

* `Metric.unitBallVolumeRatio`, `Metric.unitSphereAreaRatio`, `Metric.unitBallVolume_three`,
  `Metric.unitSphereAreaRatio_eq_mul_unitBallVolumeRatio`, `Metric.unitBallVolumeRatio_mul_succ`.
* `Metric.unitBallVolumeRatio_borgwardt_bounds`,
  `Metric.sqrt_add_half_div_two_pi_lt_unitBallVolumeRatio`,
  `Metric.unitBallVolumeRatio_alzer_bounds`,
  `Metric.unitBallVolumeRatio_le_sqrt_add_eight_div_pi_sub_two`,
  `Metric.tendsto_two_pi_mul_unitBallVolumeRatio_sq_sub`,
  `Metric.unitSphereAreaRatio_bounds_of_four_le`, `Metric.unitSphereAreaRatio_three_sharp`.
* `Metric.sphericalCapSineIntegral`, `Metric.normalizedSphericalCapArea`,
  `Metric.uniformSphereMeasure_openSphericalCap_toReal`,
  `Metric.uniformSphereMeasure_closedSphericalCap_toReal`,
  `Metric.hasDerivAt_normalizedSphericalCapArea`, `Metric.strictMonoOn_normalizedSphericalCapArea`.
* `Metric.existsUnique_sphericalCapAngle`, `Metric.sphericalCapAngle`,
  `Metric.sphericalCapAngle_neg`, `Metric.strictMonoOn_sphericalCapAngle`,
  `Metric.continuousOn_sphericalCapAngle`, `Metric.hasDerivAt_sphericalCapAngle`,
  `Metric.sphericalCapAngle_two`, `Metric.sin_sphericalCapAngle_two`,
  `Metric.cos_sphericalCapAngle_three`, `Metric.sin_sq_sphericalCapAngle_three`.

## References

* Adel Khalfallah, Bojana Purtić, Miodrag Mateljević, *Schwarz-Pick Lemma for Harmonic and
  Hyperbolic Harmonic Functions*, arXiv:2111.02618 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace Metric

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Consecutive Unit-Ball Volume and Unit-Sphere Surface-Area Ratios -/

/-- The consecutive Euclidean unit-ball volume ratio `ω_{n - 1} / ω_n` (with `0 - 1 = 0` on `ℕ`). -/
def unitBallVolumeRatio (n : ℕ) : ℝ := unitBallVolume (n - 1) / unitBallVolume n

/-- Definitional unfolding of `Metric.unitBallVolumeRatio`. -/
theorem unitBallVolumeRatio_def (n : ℕ) :
    unitBallVolumeRatio n = unitBallVolume (n - 1) / unitBallVolume n := by rfl

/-- The consecutive Euclidean unit-sphere surface-area ratio `σ_{n - 1} / σ_n` (`0` at `n = 0`). -/
def unitSphereAreaRatio (n : ℕ) : ℝ := unitSphereArea (n - 1) / unitSphereArea n

/-- Definitional unfolding of `Metric.unitSphereAreaRatio`. -/
theorem unitSphereAreaRatio_def (n : ℕ) :
    unitSphereAreaRatio n = unitSphereArea (n - 1) / unitSphereArea n := by rfl

/-- In dimension `3`, the Euclidean unit-ball volume equals `4 * π / 3`. -/
@[simp, grind =] theorem unitBallVolume_three : unitBallVolume 3 = 4 * Real.pi / 3 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hGamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [unitBallVolume_def, Nat.cast_ofNat, hpow, hGamma]; field_simp [hsqrt_ne]

/-- In dimension `1`, the Euclidean unit-sphere area (`S^0 ⊆ ℝ^1`) equals `2`. -/
@[simp, grind =] theorem unitSphereArea_one : unitSphereArea 1 = 2 := by simp [unitSphereArea_def]

/-- In dimension `2`, the Euclidean unit-sphere area (`S^1 ⊆ ℝ^2`) equals `2 * π`. -/
@[simp, grind =] theorem unitSphereArea_two : unitSphereArea 2 = 2 * Real.pi := by
  simp [unitSphereArea_def]

/-- In dimension `3`, the Euclidean unit-sphere area (`S^2 ⊆ ℝ^3`) equals `4 * π`. -/
@[simp, grind =] theorem unitSphereArea_three : unitSphereArea 3 = 4 * Real.pi := by
  rw [unitSphereArea_def, Nat.cast_ofNat, unitBallVolume_three]; ring

/-- For every `n : ℕ`, `Metric.unitBallVolumeRatio n` is strictly positive. -/
theorem unitBallVolumeRatio_pos (n : ℕ) : 0 < unitBallVolumeRatio n :=
  div_pos (unitBallVolume_pos (n - 1)) (unitBallVolume_pos n)

/-- For every `n : ℕ`, `Metric.unitBallVolumeRatio n` is nonzero. -/
theorem unitBallVolumeRatio_ne_zero (n : ℕ) : unitBallVolumeRatio n ≠ 0 :=
  (unitBallVolumeRatio_pos n).ne'

/-- Exact Gamma-quotient formula for `Metric.unitBallVolumeRatio n` when `1 ≤ n`. -/
theorem unitBallVolumeRatio_eq_Gamma {n : ℕ} (hn : 1 ≤ n) :
    unitBallVolumeRatio n =
      Real.Gamma ((n : ℝ) / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  rw [unitBallVolumeRatio_def, unitBallVolume_pred_div_unitBallVolume hn]

/-- For every `n : ℕ`, `Metric.unitSphereAreaRatio n` is nonnegative. -/
theorem unitSphereAreaRatio_nonneg (n : ℕ) : 0 ≤ unitSphereAreaRatio n :=
  div_nonneg (unitSphereArea_nonneg (n - 1)) (unitSphereArea_nonneg n)

/-- For every integer `n ≥ 2`, `Metric.unitSphereAreaRatio n` is strictly positive. -/
theorem unitSphereAreaRatio_pos {n : ℕ} (hn : 2 ≤ n) : 0 < unitSphereAreaRatio n :=
  div_pos (unitSphereArea_pos (by omega)) (unitSphereArea_pos (by omega))

/-- For every integer `n ≥ 2`, `Metric.unitSphereAreaRatio n` is nonzero. -/
theorem unitSphereAreaRatio_ne_zero {n : ℕ} (hn : 2 ≤ n) : unitSphereAreaRatio n ≠ 0 :=
  (unitSphereAreaRatio_pos hn).ne'

/-- For every integer `n ≥ 1`, `unitSphereAreaRatio n = ((n - 1) / n) * unitBallVolumeRatio n`. -/
theorem unitSphereAreaRatio_eq_mul_unitBallVolumeRatio {n : ℕ} (hn : 1 ≤ n) :
    unitSphereAreaRatio n = ((n : ℝ) - 1) / n * unitBallVolumeRatio n := by
  rw [unitSphereAreaRatio_def, unitSphereArea_def, unitSphereArea_def, Nat.cast_sub hn,
    Nat.cast_one, unitBallVolumeRatio_def, mul_div_mul_comm]

/-- At `n = 0`, `Metric.unitBallVolumeRatio 0 = 1`. -/
@[simp, grind =] theorem unitBallVolumeRatio_zero : unitBallVolumeRatio 0 = 1 := by
  simp [unitBallVolumeRatio_def]

/-- In dimension `1`, `Metric.unitBallVolumeRatio 1 = 1 / 2`. -/
@[simp, grind =] theorem unitBallVolumeRatio_one : unitBallVolumeRatio 1 = 1 / 2 := by
  simp [unitBallVolumeRatio_def]

/-- In dimension `2`, `Metric.unitBallVolumeRatio 2 = 2 / π`. -/
@[simp, grind =] theorem unitBallVolumeRatio_two : unitBallVolumeRatio 2 = 2 / Real.pi := by
  simp [unitBallVolumeRatio_def]

/-- In dimension `3`, `Metric.unitBallVolumeRatio 3 = 3 / 4`. -/
@[simp, grind =] theorem unitBallVolumeRatio_three : unitBallVolumeRatio 3 = 3 / 4 := by
  rw [unitBallVolumeRatio_def, show (3 : ℕ) - 1 = 2 by rfl, unitBallVolume_two,
    unitBallVolume_three]; field_simp [Real.pi_pos.ne']

/-- At `n = 0`, `Metric.unitSphereAreaRatio 0 = 0`. -/
@[simp, grind =] theorem unitSphereAreaRatio_zero : unitSphereAreaRatio 0 = 0 := by
  simp [unitSphereAreaRatio_def]

/-- In dimension `1`, `Metric.unitSphereAreaRatio 1 = 0`. -/
@[simp, grind =] theorem unitSphereAreaRatio_one : unitSphereAreaRatio 1 = 0 := by
  simp [unitSphereAreaRatio_def]

/-- In dimension `2`, `Metric.unitSphereAreaRatio 2 = 1 / π`. -/
@[simp, grind =] theorem unitSphereAreaRatio_two : unitSphereAreaRatio 2 = 1 / Real.pi := by
  rw [unitSphereAreaRatio_def, show (2 : ℕ) - 1 = 1 by rfl, unitSphereArea_one, unitSphereArea_two]
  field_simp [Real.pi_pos.ne']

/-- In dimension `3`, `Metric.unitSphereAreaRatio 3 = 1 / 2`. -/
@[simp, grind =] theorem unitSphereAreaRatio_three : unitSphereAreaRatio 3 = 1 / 2 := by
  rw [unitSphereAreaRatio_def, show (3 : ℕ) - 1 = 2 by rfl, unitSphereArea_two,
    unitSphereArea_three]; field_simp [Real.pi_pos.ne']; norm_num

/-- Exact product recurrence for consecutive unit-ball volume ratios: for every `n ≥ 1`,
`unitBallVolumeRatio n * unitBallVolumeRatio (n + 1) = (n + 1) / (2 * π)`. -/
theorem unitBallVolumeRatio_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    unitBallVolumeRatio n * unitBallVolumeRatio (n + 1) = ((n : ℝ) + 1) / (2 * Real.pi) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx_pos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hG_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hx_pos).ne'
  have hpow_ne : Real.pi ^ (((n : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpi_pos _).ne'
  have hpow_succ : Real.pi ^ (((n : ℝ) + 1) / 2) = Real.pi ^ (((n : ℝ) - 1) / 2) * Real.pi := by
    rw [show ((n : ℝ) + 1) / 2 = ((n : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add_one hpi_pos.ne']
  rw [unitBallVolumeRatio_def, unitBallVolumeRatio_def, Nat.add_sub_cancel,
    div_mul_div_cancel₀ (unitBallVolume_ne_zero n), unitBallVolume_def, unitBallVolume_def,
    Nat.cast_sub hn, Nat.cast_one, Nat.cast_add, Nat.cast_one,
    show ((n : ℝ) - 1) / 2 + 1 = ((n : ℝ) + 1) / 2 by ring, hpow_succ,
    Real.Gamma_add_one hx_pos.ne']
  field_simp [hG_ne, hpow_ne, hpi_pos.ne']

/-! ### Borgwardt and Alzer Sharp Bounds on Ball-Volume and Sphere-Area Ratios -/

/-- **Borgwardt bounds** on the consecutive unit-ball volume ratio: for every integer `n ≥ 1`,
`√(n / (2 * π)) ≤ unitBallVolumeRatio n ≤ √((n + 1) / (2 * π))`. -/
theorem unitBallVolumeRatio_borgwardt_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ unitBallVolumeRatio n ∧
      unitBallVolumeRatio n ≤ Real.sqrt (((n : ℝ) + 1) / (2 * Real.pi)) := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlow := sqrt_sub_half_le_Gamma_add_half_div_Gamma
    (by linarith : (1 / 2 : ℝ) < ((n : ℝ) + 1) / 2)
  have hhigh := Gamma_add_half_div_Gamma_le_sqrt (by linarith : (0 : ℝ) < ((n : ℝ) + 1) / 2)
  rw [show ((n : ℝ) + 1) / 2 + 1 / 2 = (n : ℝ) / 2 + 1 by ring,
    show ((n : ℝ) + 1) / 2 - 1 / 2 = (n : ℝ) / 2 by ring] at hlow
  rw [show ((n : ℝ) + 1) / 2 + 1 / 2 = (n : ℝ) / 2 + 1 by ring] at hhigh
  rw [unitBallVolumeRatio_eq_Gamma hn,
    show Real.Gamma ((n : ℝ) / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)) =
      (Real.Gamma ((n : ℝ) / 2 + 1) / Real.Gamma (((n : ℝ) + 1) / 2)) / Real.sqrt Real.pi by ring]
  refine ⟨?_, ?_⟩
  · rw [show (n : ℝ) / (2 * Real.pi) = ((n : ℝ) / 2) / Real.pi by ring,
      Real.sqrt_div (by positivity)]
    exact div_le_div_of_nonneg_right hlow hsqrt_pi_pos.le
  · rw [show ((n : ℝ) + 1) / (2 * Real.pi) = (((n : ℝ) + 1) / 2) / Real.pi by ring,
      Real.sqrt_div (by positivity)]
    exact div_le_div_of_nonneg_right hhigh hsqrt_pi_pos.le

private def alzerSeq (m : ℕ) : ℝ := 2 * Real.pi * unitBallVolumeRatio m ^ 2

private def alzerUpperAux (m : ℕ) : ℝ := (m : ℝ) + 1 / 2 + 1 / (8 * (m : ℝ) + 4)

private lemma alzerSeq_pos (m : ℕ) : 0 < alzerSeq m :=
  mul_pos (mul_pos two_pos Real.pi_pos) (pow_pos (unitBallVolumeRatio_pos m) 2)

private lemma alzerUpperAux_pos (m : ℕ) : 0 < alzerUpperAux m := by
  dsimp only [alzerUpperAux]; positivity

private lemma alzerSeq_borgwardt {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ≤ alzerSeq m ∧ alzerSeq m ≤ (m : ℝ) + 1 := by
  obtain ⟨hlow, hhigh⟩ := unitBallVolumeRatio_borgwardt_bounds hm
  have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hlow_sq : (m : ℝ) / (2 * Real.pi) ≤ unitBallVolumeRatio m ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlow 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hhigh_sq : unitBallVolumeRatio m ^ 2 ≤ ((m : ℝ) + 1) / (2 * Real.pi) := by
    have h1 := pow_le_pow_left₀ (unitBallVolumeRatio_pos m).le hhigh 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  dsimp only [alzerSeq]
  constructor
  · have h := mul_le_mul_of_nonneg_left hlow_sq hpi2.le; rwa [mul_div_cancel₀ _ hpi2.ne'] at h
  · have h := mul_le_mul_of_nonneg_left hhigh_sq hpi2.le; rwa [mul_div_cancel₀ _ hpi2.ne'] at h

private lemma alzerSeq_mul_succ {m : ℕ} (hm : 1 ≤ m) :
    alzerSeq m * alzerSeq (m + 1) = ((m : ℝ) + 1) ^ 2 := by
  have hpi2 : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hmul : 2 * Real.pi * (unitBallVolumeRatio m * unitBallVolumeRatio (m + 1)) =
      (m : ℝ) + 1 := by rw [unitBallVolumeRatio_mul_succ hm, mul_div_cancel₀ _ hpi2]
  calc alzerSeq m * alzerSeq (m + 1)
      = (2 * Real.pi * (unitBallVolumeRatio m * unitBallVolumeRatio (m + 1))) ^ 2 := by
        dsimp only [alzerSeq]; ring
    _ = ((m : ℝ) + 1) ^ 2 := by rw [hmul]

private lemma alzerSeq_add_two {m : ℕ} (hm : 1 ≤ m) :
    alzerSeq (m + 2) = (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ 2 * alzerSeq m := by
  have h1 := alzerSeq_mul_succ hm
  have h2 : alzerSeq (m + 1) * alzerSeq (m + 2) = ((m : ℝ) + 2) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] using
      alzerSeq_mul_succ (show 1 ≤ m + 1 by omega)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ (alzerSeq_pos (m + 1)).ne'
  calc alzerSeq (m + 1) * alzerSeq (m + 2) = ((m : ℝ) + 2) ^ 2 := h2
    _ = (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ 2 * ((m : ℝ) + 1) ^ 2 := by field_simp [hm1_ne]
    _ = (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ 2 * (alzerSeq m * alzerSeq (m + 1)) := by rw [h1]
    _ = alzerSeq (m + 1) * ((((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ 2 * alzerSeq m) := by ring

private lemma alzerUpperAux_step_identity (m : ℕ) :
    (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ 2 * alzerUpperAux m - alzerUpperAux (m + 2) =
      9 / (4 * ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 5)) := by
  dsimp only [alzerUpperAux]; rw [Nat.cast_add, Nat.cast_ofNat]
  field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : 8 * (m : ℝ) + 4 ≠ 0),
    (by positivity : 8 * ((m : ℝ) + 2) + 4 ≠ 0), (by positivity : 2 * (m : ℝ) + 1 ≠ 0),
    (by positivity : 2 * (m : ℝ) + 5 ≠ 0)]; ring

private lemma alzerSeq_div_alzerUpperAux_lt_add_two {m : ℕ} (hm : 1 ≤ m) :
    alzerSeq m / alzerUpperAux m < alzerSeq (m + 2) / alzerUpperAux (m + 2) := by
  have hlt : alzerUpperAux (m + 2) < (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ 2 * alzerUpperAux m :=
    sub_pos.mp (by rw [alzerUpperAux_step_identity m]; positivity)
  have hc_pos : (0 : ℝ) < (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ 2 := by positivity
  calc alzerSeq m / alzerUpperAux m
      = alzerSeq (m + 2) / ((((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ 2 * alzerUpperAux m) := by
        rw [alzerSeq_add_two hm, mul_div_mul_left _ _ hc_pos.ne']
    _ < alzerSeq (m + 2) / alzerUpperAux (m + 2) :=
        div_lt_div_of_pos_left (alzerSeq_pos (m + 2)) (alzerUpperAux_pos (m + 2)) hlt

private lemma alzerSeq_div_alzerUpperAux_mono_two_mul {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, alzerSeq (m + 2) / alzerUpperAux (m + 2) ≤
      alzerSeq (m + 2 * (k + 1)) / alzerUpperAux (m + 2 * (k + 1))
  | 0 => le_rfl
  | k + 1 =>
    (alzerSeq_div_alzerUpperAux_mono_two_mul hm k).trans <| by
      rw [show m + 2 * (k + 1 + 1) = (m + 2 * (k + 1)) + 2 by omega]
      exact (alzerSeq_div_alzerUpperAux_lt_add_two (by omega)).le

private lemma alzerSeq_lt_alzerUpperAux {m : ℕ} (hm : 1 ≤ m) :
    alzerSeq m < alzerUpperAux m := by
  by_contra hge; push Not at hge
  have h1 : 1 ≤ alzerSeq m / alzerUpperAux m :=
    (le_div_iff₀ (alzerUpperAux_pos m)).mpr (by linarith)
  set r : ℝ := alzerSeq (m + 2) / alzerUpperAux (m + 2)
  have hr_sub_pos : 0 < r - 1 :=
    sub_pos.mpr (h1.trans_lt (alzerSeq_div_alzerUpperAux_lt_add_two hm))
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - 1))
  set N : ℕ := m + 2 * (k + 1)
  have hr_le : r ≤ alzerSeq N / alzerUpperAux N := alzerSeq_div_alzerUpperAux_mono_two_mul hm k
  have hN_upper : alzerSeq N ≤ (N : ℝ) + 1 := (alzerSeq_borgwardt (by omega)).2
  have hU_lower : (N : ℝ) + 1 / 2 < alzerUpperAux N := by
    dsimp only [alzerUpperAux]; linarith [show (0 : ℝ) < 1 / (8 * (N : ℝ) + 4) by positivity]
  have hquot_lt : alzerSeq N / alzerUpperAux N < ((N : ℝ) + 1) / ((N : ℝ) + 1 / 2) :=
    (div_le_div_of_nonneg_right hN_upper (alzerUpperAux_pos N).le).trans_lt
      (div_lt_div_of_pos_left (by positivity) (by positivity) hU_lower)
  have hk_N : (k : ℝ) < (N : ℝ) + 1 / 2 := by
    have hle : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k ≤ N by omega)
    linarith
  have hsmall : ((N : ℝ) + 1) / ((N : ℝ) + 1 / 2) < r := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 := mul_lt_mul_of_pos_left (hk.trans hk_N) hr_sub_pos
    rw [mul_one_div_cancel hr_sub_pos.ne'] at h2; linarith
  exact lt_irrefl r ((hr_le.trans_lt hquot_lt).trans hsmall)

private lemma add_half_lt_alzerSeq {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) + 1 / 2 < alzerSeq n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · dsimp only [alzerSeq]; rw [unitBallVolumeRatio_one, Nat.cast_one]; linarith [Real.pi_gt_three]
  · have hm : 1 ≤ n - 1 := by omega
    have hprod : alzerSeq (n - 1) * alzerSeq n = (n : ℝ) ^ 2 := by
      have h := alzerSeq_mul_succ hm
      rwa [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] at h
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hpoly : ((n : ℝ) + 1 / 2) * alzerUpperAux (n - 1) < (n : ℝ) ^ 2 := by
      dsimp only [alzerUpperAux]; rw [Nat.cast_sub hn, Nat.cast_one]
      have hden_pos : (0 : ℝ) < 8 * ((n : ℝ) - 1) + 4 := by linarith
      refine lt_of_mul_lt_mul_right ?_ hden_pos.le
      rw [mul_assoc, add_mul (((n : ℝ) - 1) + 1 / 2), one_div_mul_cancel hden_pos.ne']; nlinarith
    have hprod_lt : ((n : ℝ) + 1 / 2) * alzerSeq (n - 1) < alzerSeq (n - 1) * alzerSeq n :=
      (mul_lt_mul_of_pos_left (alzerSeq_lt_alzerUpperAux hm) (by positivity)).trans
        (hpoly.trans_eq hprod.symm)
    nlinarith [alzerSeq_pos (n - 1)]

/-- **Alzer strict lower bound** on the consecutive unit-ball volume ratio: for every integer
`n ≥ 1`, `√((n + 1 / 2) / (2 * π)) < unitBallVolumeRatio n`. -/
theorem sqrt_add_half_div_two_pi_lt_unitBallVolumeRatio {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (((n : ℝ) + 1 / 2) / (2 * Real.pi)) < unitBallVolumeRatio n := by
  have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hlt := add_half_lt_alzerSeq hn; dsimp only [alzerSeq] at hlt
  exact (Real.sqrt_lt' (unitBallVolumeRatio_pos n)).mpr ((div_lt_iff₀ hpi2).mpr (by linarith))

/-- **Alzer sharp two-sided bounds** on the consecutive unit-ball volume ratio for all `n ≥ 1`:
`√((n + 1 / 2) / (2 * π)) ≤ unitBallVolumeRatio n ≤ √((n + (π / 2 - 1)) / (2 * π))`, with
equality on the upper bound at `n = 1`. -/
theorem unitBallVolumeRatio_alzer_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (((n : ℝ) + 1 / 2) / (2 * Real.pi)) ≤ unitBallVolumeRatio n ∧
      unitBallVolumeRatio n ≤ Real.sqrt (((n : ℝ) + (Real.pi / 2 - 1)) / (2 * Real.pi)) := by
  refine ⟨(sqrt_add_half_div_two_pi_lt_unitBallVolumeRatio hn).le, ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [unitBallVolumeRatio_one, Nat.cast_one,
      show ((1 : ℝ) + (Real.pi / 2 - 1)) / (2 * Real.pi) = (1 / 2 : ℝ) ^ 2 by
        field_simp [Real.pi_pos.ne']; ring, Real.sqrt_sq (by norm_num)]
  · have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hU : alzerUpperAux n ≤ (n : ℝ) + 11 / 20 := by
      dsimp only [alzerUpperAux]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20)
        (by linarith : (20 : ℝ) ≤ 8 * (n : ℝ) + 4)]
    have hlt : alzerSeq n < (n : ℝ) + (Real.pi / 2 - 1) :=
      (alzerSeq_lt_alzerUpperAux hn).trans (by linarith [Real.pi_gt_d2])
    have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hsq : unitBallVolumeRatio n ^ 2 ≤ ((n : ℝ) + (Real.pi / 2 - 1)) / (2 * Real.pi) :=
      (le_div_iff₀ hpi2).mpr (by dsimp only [alzerSeq] at hlt; linarith)
    exact (Real.le_sqrt (unitBallVolumeRatio_pos n).le ((sq_nonneg _).trans hsq)).mpr hsq

/-- **Refined Alzer upper bound** for dimensions `n ≥ 2`:
`unitBallVolumeRatio n ≤ √((n + (8 / π - 2)) / (2 * π))`, with equality at `n = 2`. -/
theorem unitBallVolumeRatio_le_sqrt_add_eight_div_pi_sub_two {n : ℕ} (hn : 2 ≤ n) :
    unitBallVolumeRatio n ≤ Real.sqrt (((n : ℝ) + (8 / Real.pi - 2)) / (2 * Real.pi)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [unitBallVolumeRatio_two, Nat.cast_ofNat,
      show ((2 : ℝ) + (8 / Real.pi - 2)) / (2 * Real.pi) = (2 / Real.pi) ^ 2 by
        field_simp [hpi_pos.ne']; ring, Real.sqrt_sq (by positivity)]
  · have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hU : alzerUpperAux n ≤ (n : ℝ) + 15 / 28 := by
      dsimp only [alzerUpperAux]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 28)
        (by linarith : (28 : ℝ) ≤ 8 * (n : ℝ) + 4)]
    have hpi : (71 / 28 : ℝ) < 8 / Real.pi :=
      (lt_div_iff₀ hpi_pos).mpr (by linarith [Real.pi_lt_d2])
    have hlt : alzerSeq n < (n : ℝ) + (8 / Real.pi - 2) :=
      (alzerSeq_lt_alzerUpperAux (by omega)).trans (by linarith)
    have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos hpi_pos
    have hsq : unitBallVolumeRatio n ^ 2 ≤ ((n : ℝ) + (8 / Real.pi - 2)) / (2 * Real.pi) :=
      (le_div_iff₀ hpi2).mpr (by dsimp only [alzerSeq] at hlt; linarith)
    exact (Real.le_sqrt (unitBallVolumeRatio_pos n).le ((sq_nonneg _).trans hsq)).mpr hsq

/-- Asymptotic optimality of the constant `1 / 2` in Alzer's lower bound:
`2 * π * unitBallVolumeRatio n ^ 2 - n → 1 / 2` as `n → ∞`. -/
theorem tendsto_two_pi_mul_unitBallVolumeRatio_sq_sub :
    Tendsto (fun n : ℕ ↦ 2 * Real.pi * unitBallVolumeRatio n ^ 2 - (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / (8 * (n : ℝ) + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).atTop_add
        tendsto_const_nhds)
  have hupper : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / (8 * (n : ℝ) + 4)) atTop (𝓝 (1 / 2)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlow := add_half_lt_alzerSeq hn; dsimp only [alzerSeq] at hlow; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hhigh := alzerSeq_lt_alzerUpperAux hn
    dsimp only [alzerSeq, alzerUpperAux] at hhigh; linarith

/-- Two-sided bounds on the consecutive unit-sphere area ratio in dimensions `n ≥ 4`:
`1 / 2 < √((n - 1) / 8) < unitSphereAreaRatio n < (n - 1) / 4`. -/
theorem unitSphereAreaRatio_bounds_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    1 / 2 < Real.sqrt (((n : ℝ) - 1) / 8) ∧
      Real.sqrt (((n : ℝ) - 1) / 8) < unitSphereAreaRatio n ∧
      unitSphereAreaRatio n < ((n : ℝ) - 1) / 4 := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith), ?_, ?_⟩
  · rw [unitSphereAreaRatio_eq_mul_unitBallVolumeRatio (by omega)]
    have hlow := sqrt_add_half_div_two_pi_lt_unitBallVolumeRatio (by omega : 1 ≤ n)
    refine lt_trans ?_ (mul_lt_mul_of_pos_left hlow (div_pos hn1_pos hn_pos))
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
    have hquad : Real.pi * (n : ℝ) ^ 2 < 4 * ((n : ℝ) - 1) * ((n : ℝ) + 1 / 2) := by
      nlinarith [Real.pi_lt_d2, sq_nonneg ((n : ℝ) - 4)]
    have hrhs : (((n : ℝ) - 1) / n) ^ 2 * (((n : ℝ) + 1 / 2) / (2 * Real.pi)) * 8 =
        4 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1 / 2) / (Real.pi * (n : ℝ) ^ 2) := by
      field_simp [hn_pos.ne', hpi_pos.ne']; ring
    rw [hrhs, lt_div_iff₀ (by positivity)]; nlinarith [hquad, hn1_pos]
  · rw [unitSphereAreaRatio_eq_mul_unitBallVolumeRatio (by omega)]
    have hborg := (unitBallVolumeRatio_borgwardt_bounds (by omega : 1 ≤ n)).2
    have hratio_lt : unitBallVolumeRatio n < (n : ℝ) / 4 := by
      refine lt_of_le_of_lt hborg ((Real.sqrt_lt' (by positivity)).mpr ?_)
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three, sq_nonneg ((n : ℝ) - 4)]
    calc ((n : ℝ) - 1) / n * unitBallVolumeRatio n
        < ((n : ℝ) - 1) / n * ((n : ℝ) / 4) :=
          mul_lt_mul_of_pos_left hratio_lt (div_pos hn1_pos hn_pos)
      _ = ((n : ℝ) - 1) / 4 := by field_simp [hn_pos.ne']

/-- Sharpness of `4 ≤ n` in `Metric.unitSphereAreaRatio_bounds_of_four_le`: at `n = 3`, all three
expressions `√((n - 1) / 8)`, `unitSphereAreaRatio n`, and `(n - 1) / 4` collapse to `1 / 2`. -/
theorem unitSphereAreaRatio_three_sharp :
    Real.sqrt (((3 : ℝ) - 1) / 8) = 1 / 2 ∧
      unitSphereAreaRatio 3 = 1 / 2 ∧ ((3 : ℝ) - 1) / 4 = 1 / 2 :=
  ⟨by rw [show ((3 : ℝ) - 1) / 8 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    unitSphereAreaRatio_three, by norm_num⟩

/-! ### Normalized Spherical Cap Area and Uniform Sphere Measure -/

/-- The colatitude sine-power integral `∫ θ in 0..γ, sin θ ^ (n - 2)` governing spherical caps. -/
def sphericalCapSineIntegral (n : ℕ) (γ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..γ, Real.sin θ ^ (n - 2)

/-- Definitional unfolding of `Metric.sphericalCapSineIntegral`. -/
theorem sphericalCapSineIntegral_def (n : ℕ) (γ : ℝ) :
    sphericalCapSineIntegral n γ = ∫ θ in (0 : ℝ)..γ, Real.sin θ ^ (n - 2) := by rfl

/-- The normalized spherical cap area `unitSphereAreaRatio n * ∫ θ in 0..γ, sin θ ^ (n - 2)` of a
cap of colatitude angle `γ` on the unit sphere in `ℝ^n`. -/
def normalizedSphericalCapArea (n : ℕ) (γ : ℝ) : ℝ :=
  unitSphereAreaRatio n * sphericalCapSineIntegral n γ

/-- Definitional unfolding of `Metric.normalizedSphericalCapArea`. -/
theorem normalizedSphericalCapArea_def (n : ℕ) (γ : ℝ) :
    normalizedSphericalCapArea n γ = unitSphereAreaRatio n * sphericalCapSineIntegral n γ := by rfl

section UniformSphereCapMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension `dim E ≥ 2`, every affine hyperplane slice `{x ∈ S(E) | ⟪x, v⟫ = t}` orthogonal to
a nonzero vector `v` has `TauCeti.Probability.uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_setOf_inner_eq (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0)
    (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure E {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ = t} = 0 := by
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫) := by fun_prop
  have hset : {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ = t} =
      (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫) ⁻¹' {t} := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, real_inner_comm]
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton t),
    TauCeti.Probability.map_inner_uniformSphereMeasure hd v,
    Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hpre : (fun y : ℝ ↦ ‖v‖ * (-1 + 2 * y)) ⁻¹' {t} = {(t / ‖v‖ + 1) / 2} := by
    ext y; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun hy ↦ by field_simp [hv_pos.ne']; linarith,
      fun hy ↦ by rw [hy]; field_simp [hv_pos.ne']; ring⟩
  rw [hpre, ProbabilityTheory.betaMeasure, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

/-- In dimension `dim E ≥ 2`, for every nonzero vector `v` and every height threshold `t`, the
closed and open spherical caps around `v` at threshold `t` have the same uniform sphere measure. -/
theorem uniformSphereMeasure_closedSphericalCap_eq_openSphericalCap
    (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap v t) =
      TauCeti.Probability.uniformSphereMeasure E (openSphericalCap v t) := by
  let Z : Set (sphere (0 : E) 1) := {x | ⟪(x : E), v⟫ = t}
  have hZ_meas : MeasurableSet Z :=
    (isClosed_eq (continuous_subtypeVal.inner continuous_const) continuous_const).measurableSet
  have hunion : closedSphericalCap v t = openSphericalCap v t ∪ Z := by
    ext x; simp only [mem_closedSphericalCap, mem_union, mem_openSphericalCap, Z, mem_ofPred_eq,
      le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint (openSphericalCap v t) Z :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (mem_openSphericalCap.mp hx₁).ne' hx₂
  rw [hunion, measure_union hdisj hZ_meas, uniformSphereMeasure_setOf_inner_eq hd hv t, add_zero]

private lemma toSphere_univ_toReal :
    ((volume : Measure E).toSphere univ).toReal = unitSphereArea (Module.finrank ℝ E) := by
  rw [Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← Measure.real_def, TauCeti.volume_real_unitBall, ← unitBallVolume_def, unitSphereArea_def]

/-- Exact uniform sphere measure of an open spherical cap in colatitude parametrization: for any
finite-dimensional real inner product space `E` with `2 ≤ Module.finrank ℝ E`, any unit vector `v`
(`‖v‖ = 1`), and any colatitude angle `γ ∈ [0, π]`,
`(uniformSphereMeasure E (openSphericalCap v (cos γ))).toReal = normalizedSphericalCapArea dim γ`.
-/
theorem uniformSphereMeasure_openSphericalCap_toReal (hd : 2 ≤ Module.finrank ℝ E) {v : E}
    (hv : ‖v‖ = 1) {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) :
    (TauCeti.Probability.uniformSphereMeasure E (openSphericalCap v (Real.cos γ))).toReal =
      normalizedSphericalCapArea (Module.finrank ℝ E) γ := by
  set n : ℕ := Module.finrank ℝ E
  let x₀ : sphere (0 : E) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  let W := (ℝ ∙ (x₀ : E))ᗮ
  have hW_dim : Module.finrank ℝ W = n - 1 := by
    have hv0 : (x₀ : E) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [show (x₀ : E) = v from rfl, hv]; exact one_ne_zero)
    have h := (ℝ ∙ (x₀ : E)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv0] at h; change 1 + Module.finrank ℝ W = n at h; omega
  let S : Set (sphere (0 : E) 1) := openSphericalCap v (Real.cos γ)
  have hS_meas : MeasurableSet S := (isOpen_openSphericalCap v (Real.cos γ)).measurableSet
  have hsin_cont : Continuous (fun t : ℝ ↦ Real.sin t ^ (n - 2)) := by fun_prop
  have hsin_nn_Ioo : ∀ t ∈ Ioo (0 : ℝ) γ, 0 ≤ Real.sin t ^ (n - 2) := fun t ht ↦
    pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans hγ.2)) _
  have hinner_slice : ∀ θ : sphere (0 : W) 1,
      (∫⁻ t in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin t ^ (n - 2)) *
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarSphere x₀ (θ, t))) =
        ENNReal.ofReal (sphericalCapSineIntegral n γ) := fun θ ↦ by
    have hcongr : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin t ^ (n - 2)) *
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarSphere x₀ (θ, t)) =
          (Iio γ).indicator (fun t ↦ ENNReal.ofReal (Real.sin t ^ (n - 2))) t := fun t ht ↦ by
      have hmem : polarSphere x₀ (θ, t) ∈ S ↔ t < γ := by
        simp only [S, mem_openSphericalCap]
        change Real.cos γ < ⟪(polarSphere x₀ (θ, t) : E), (x₀ : E)⟫ ↔ t < γ
        rw [inner_polarSphere_self x₀ θ t]
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ hγ hlt⟩
        by_contra hge
        exact not_le_of_gt hlt
          (Real.strictAntiOn_cos.antitoneOn hγ ⟨ht.1.le, ht.2.le⟩ (not_lt.mp hge))
      by_cases htγ : t < γ
      · rw [indicator_of_mem (hmem.mpr htγ), indicator_of_mem (mem_Iio.mpr htγ), mul_one]
      · rw [indicator_of_notMem (mt hmem.mp htγ), indicator_of_notMem htγ, mul_zero]
    have hinter : Iio γ ∩ Ioo (0 : ℝ) Real.pi = Ioo (0 : ℝ) γ := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, lt_of_lt_of_le h2 hγ.2⟩⟩
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hinter,
      ← ofReal_integral_eq_lintegral_ofReal
        (hsin_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hsin_nn_Ioo)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hγ.1,
      sphericalCapSineIntegral_def]
  have htoSphere_S : (volume : Measure E).toSphere S =
      ENNReal.ofReal (sphericalCapSineIntegral n γ) * (volume : Measure W).toSphere univ := by
    rw [← lintegral_indicator_one hS_meas,
      lintegral_toSphere_eq_lintegral_polar hd x₀ (measurable_one.indicator hS_meas)]
    change ∫⁻ θ : sphere (0 : W) 1,
        (∫⁻ t in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin t ^ (n - 2)) *
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarSphere x₀ (θ, t)))
        ∂(volume : Measure W).toSphere = _
    simp_rw [hinner_slice]; exact lintegral_const _
  have hsin_int_nn : 0 ≤ sphericalCapSineIntegral n γ := by
    rw [sphericalCapSineIntegral_def]
    exact intervalIntegral.integral_nonneg hγ.1 fun t ht ↦
      pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hγ.2)) _
  rw [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul, htoSphere_S,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hsin_int_nn,
    toSphere_univ_toReal (E := E), toSphere_univ_toReal (E := W), hW_dim,
    normalizedSphericalCapArea_def, unitSphereAreaRatio_def]
  ring

/-- Exact uniform sphere measure of a closed spherical cap in colatitude parametrization: for any
finite-dimensional real inner product space `E` with `2 ≤ Module.finrank ℝ E`, any unit vector `v`
(`‖v‖ = 1`), and any colatitude angle `γ ∈ [0, π]`,
`(uniformSphereMeasure E (closedSphericalCap v (cos γ))).toReal = normalizedSphericalCapArea dim γ`.
-/
theorem uniformSphereMeasure_closedSphericalCap_toReal (hd : 2 ≤ Module.finrank ℝ E) {v : E}
    (hv : ‖v‖ = 1) {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) :
    (TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap v (Real.cos γ))).toReal =
      normalizedSphericalCapArea (Module.finrank ℝ E) γ := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  rw [uniformSphereMeasure_closedSphericalCap_eq_openSphericalCap hd hv_ne (Real.cos γ),
    uniformSphereMeasure_openSphericalCap_toReal hd hv hγ]

end UniformSphereCapMeasure

/-- Euclidean specialization of `Metric.uniformSphereMeasure_openSphericalCap_toReal` (`2 ≤ n`). -/
theorem uniformSphereMeasure_openSphericalCap_euclideanSpace_toReal {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (openSphericalCap v (Real.cos γ))).toReal = normalizedSphericalCapArea n γ := by
  simpa only [finrank_euclideanSpace_fin] using
    uniformSphereMeasure_openSphericalCap_toReal
      (E := EuclideanSpace ℝ (Fin n)) (by simpa using hn) hv hγ

/-- Euclidean specialization of `Metric.uniformSphereMeasure_closedSphericalCap_toReal` (`2 ≤ n`).
-/
theorem uniformSphereMeasure_closedSphericalCap_euclideanSpace_toReal {n : ℕ} (hn : 2 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (closedSphericalCap v (Real.cos γ))).toReal = normalizedSphericalCapArea n γ := by
  simpa only [finrank_euclideanSpace_fin] using
    uniformSphereMeasure_closedSphericalCap_toReal
      (E := EuclideanSpace ℝ (Fin n)) (by simpa using hn) hv hγ

/-! ### Analytic Properties of `Metric.normalizedSphericalCapArea` -/

/-- At colatitude `0`, `Metric.sphericalCapSineIntegral n 0 = 0`. -/
@[simp, grind =] theorem sphericalCapSineIntegral_zero (n : ℕ) :
    sphericalCapSineIntegral n 0 = 0 := by simp [sphericalCapSineIntegral_def]

/-- At colatitude `0`, `Metric.normalizedSphericalCapArea n 0 = 0`. -/
@[simp, grind =] theorem normalizedSphericalCapArea_zero (n : ℕ) :
    normalizedSphericalCapArea n 0 = 0 := by simp [normalizedSphericalCapArea_def]

/-- In dimension `0`, `Metric.normalizedSphericalCapArea 0 γ = 0`. -/
@[simp, grind =] theorem normalizedSphericalCapArea_zero_dim (γ : ℝ) :
    normalizedSphericalCapArea 0 γ = 0 := by simp [normalizedSphericalCapArea_def]

/-- In dimension `1`, `Metric.normalizedSphericalCapArea 1 γ = 0`. -/
@[simp, grind =] theorem normalizedSphericalCapArea_one_dim (γ : ℝ) :
    normalizedSphericalCapArea 1 γ = 0 := by simp [normalizedSphericalCapArea_def]

/-- In dimension `2` (`S^1 ⊆ ℝ^2`), `normalizedSphericalCapArea 2 γ = γ / π` for all `γ : ℝ`. -/
theorem normalizedSphericalCapArea_two (γ : ℝ) :
    normalizedSphericalCapArea 2 γ = γ / Real.pi := by
  rw [normalizedSphericalCapArea_def, unitSphereAreaRatio_two, sphericalCapSineIntegral_def,
    Nat.sub_self]
  simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring

/-- In dimension `3` (`S^2 ⊆ ℝ^3`), `normalizedSphericalCapArea 3 γ = (1 - cos γ) / 2` for all
`γ : ℝ`. -/
theorem normalizedSphericalCapArea_three (γ : ℝ) :
    normalizedSphericalCapArea 3 γ = (1 - Real.cos γ) / 2 := by
  rw [normalizedSphericalCapArea_def, unitSphereAreaRatio_three, sphericalCapSineIntegral_def,
    show (3 : ℕ) - 2 = 1 by rfl]
  simp only [pow_one, integral_sin, Real.cos_zero]; ring

/-- At colatitude `π` in dimension `n ≥ 2`, the full unit sphere has normalized cap area `1`. -/
theorem normalizedSphericalCapArea_pi {n : ℕ} (hn : 2 ≤ n) :
    normalizedSphericalCapArea n Real.pi = 1 := by
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  let vs : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have h := uniformSphereMeasure_closedSphericalCap_euclideanSpace_toReal hn hv
    (γ := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
  have hcap : closedSphericalCap v (Real.cos Real.pi) = univ := by
    rw [Real.cos_pi]; exact closedSphericalCap_eq_univ_of_le_neg_one vs le_rfl
  rw [hcap, measure_univ, ENNReal.toReal_one] at h; exact h.symm

/-- Reflection symmetry of `Metric.normalizedSphericalCapArea`: for every `n ≥ 2` and `γ : ℝ`,
`normalizedSphericalCapArea n (π - γ) = 1 - normalizedSphericalCapArea n γ`. -/
theorem normalizedSphericalCapArea_pi_sub {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    normalizedSphericalCapArea n (Real.pi - γ) = 1 - normalizedSphericalCapArea n γ := by
  have hcont : Continuous (fun θ : ℝ ↦ Real.sin θ ^ (n - 2)) := by fun_prop
  have hsub : ∫ θ in (0 : ℝ)..(Real.pi - γ), Real.sin θ ^ (n - 2) =
      ∫ u in γ..Real.pi, Real.sin u ^ (n - 2) := by
    simpa only [Real.sin_pi_sub, sub_sub_cancel, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ Real.sin u ^ (n - 2))
        Real.pi (a := 0) (b := Real.pi - γ)
  have hadd_int : sphericalCapSineIntegral n γ + sphericalCapSineIntegral n (Real.pi - γ) =
      sphericalCapSineIntegral n Real.pi := by
    rw [sphericalCapSineIntegral_def, sphericalCapSineIntegral_def, hsub,
      intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 γ)
        (hcont.intervalIntegrable γ Real.pi), ← sphericalCapSineIntegral_def]
  have hsum : normalizedSphericalCapArea n γ + normalizedSphericalCapArea n (Real.pi - γ) = 1 := by
    rw [normalizedSphericalCapArea_def, normalizedSphericalCapArea_def, ← mul_add, hadd_int,
      ← normalizedSphericalCapArea_def, normalizedSphericalCapArea_pi hn]
  linarith

/-- At colatitude `π / 2` in dimension `n ≥ 2`, the hemisphere has normalized cap area `1 / 2`. -/
theorem normalizedSphericalCapArea_pi_div_two {n : ℕ} (hn : 2 ≤ n) :
    normalizedSphericalCapArea n (Real.pi / 2) = 1 / 2 := by
  have h := normalizedSphericalCapArea_pi_sub hn (Real.pi / 2)
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h; linarith

/-- Strict derivative of `Metric.sphericalCapSineIntegral n` at every `γ : ℝ`. -/
theorem hasStrictDerivAt_sphericalCapSineIntegral (n : ℕ) (γ : ℝ) :
    HasStrictDerivAt (sphericalCapSineIntegral n) (Real.sin γ ^ (n - 2)) γ :=
  (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (n - 2)).integral_hasStrictDerivAt 0 γ

/-- Strict derivative of `Metric.normalizedSphericalCapArea n` at every `γ : ℝ`:
`HasStrictDerivAt (normalizedSphericalCapArea n) (unitSphereAreaRatio n * sin γ ^ (n - 2)) γ`. -/
theorem hasStrictDerivAt_normalizedSphericalCapArea (n : ℕ) (γ : ℝ) :
    HasStrictDerivAt (normalizedSphericalCapArea n)
      (unitSphereAreaRatio n * Real.sin γ ^ (n - 2)) γ :=
  (hasStrictDerivAt_sphericalCapSineIntegral n γ).const_mul (unitSphereAreaRatio n)

/-- Derivative of `Metric.normalizedSphericalCapArea n` at every `γ : ℝ`:
`HasDerivAt (normalizedSphericalCapArea n) (unitSphereAreaRatio n * sin γ ^ (n - 2)) γ`. -/
theorem hasDerivAt_normalizedSphericalCapArea (n : ℕ) (γ : ℝ) :
    HasDerivAt (normalizedSphericalCapArea n)
      (unitSphereAreaRatio n * Real.sin γ ^ (n - 2)) γ :=
  (hasStrictDerivAt_normalizedSphericalCapArea n γ).hasDerivAt

/-- For every `n : ℕ`, `Metric.normalizedSphericalCapArea n` is globally continuous on `ℝ`. -/
theorem continuous_normalizedSphericalCapArea (n : ℕ) :
    Continuous (normalizedSphericalCapArea n) :=
  continuous_iff_continuousAt.mpr fun γ ↦ (hasDerivAt_normalizedSphericalCapArea n γ).continuousAt

/-- For every integer `n ≥ 2`, `Metric.normalizedSphericalCapArea n` is strictly increasing on
`[0, π]`. -/
theorem strictMonoOn_normalizedSphericalCapArea {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (normalizedSphericalCapArea n) (Icc 0 Real.pi) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hcont : Continuous (fun θ : ℝ ↦ Real.sin θ ^ (n - 2)) := by fun_prop
  have hdiff : normalizedSphericalCapArea n γ₂ - normalizedSphericalCapArea n γ₁ =
      unitSphereAreaRatio n * ∫ θ in γ₁..γ₂, Real.sin θ ^ (n - 2) := by
    rw [normalizedSphericalCapArea_def, normalizedSphericalCapArea_def, ← mul_sub,
      sphericalCapSineIntegral_def, sphericalCapSineIntegral_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 γ₁)
        (hcont.intervalIntegrable γ₁ γ₂)]; ring
  have hint_pos : 0 < ∫ θ in γ₁..γ₂, Real.sin θ ^ (n - 2) :=
    intervalIntegral.integral_pos hlt hcont.continuousOn
      (fun θ hθ ↦ pow_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (hγ₁.1.trans hθ.1.le) (hθ.2.trans hγ₂.2)) _)
      ⟨(γ₁ + γ₂) / 2, ⟨by linarith, by linarith⟩,
        pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hγ₁.1]) (by linarith [hγ₂.2])) _⟩
  linarith [mul_pos (unitSphereAreaRatio_pos hn) hint_pos]

/-- For every integer `n ≥ 2` and `γ ∈ [0, π]`, `Metric.normalizedSphericalCapArea n γ ∈ [0, 1]`. -/
theorem normalizedSphericalCapArea_mem_Icc {n : ℕ} (hn : 2 ≤ n) {γ : ℝ}
    (hγ : γ ∈ Icc 0 Real.pi) : normalizedSphericalCapArea n γ ∈ Icc 0 1 :=
  have hmono := (strictMonoOn_normalizedSphericalCapArea hn).monotoneOn
  ⟨normalizedSphericalCapArea_zero n ▸ hmono ⟨le_rfl, Real.pi_pos.le⟩ hγ hγ.1,
    normalizedSphericalCapArea_pi hn ▸ hmono hγ ⟨Real.pi_pos.le, le_rfl⟩ hγ.2⟩

/-! ### Inverse Spherical Cap Colatitude Angle `Metric.sphericalCapAngle` -/

private def signedCapProfile (n : ℕ) (γ : ℝ) : ℝ := 2 * normalizedSphericalCapArea n γ - 1

private lemma strictMonoOn_signedCapProfile {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (signedCapProfile n) (Icc 0 Real.pi) := fun _ h₁ _ h₂ hlt ↦ by
  dsimp only [signedCapProfile]; linarith [strictMonoOn_normalizedSphericalCapArea hn h₁ h₂ hlt]

private lemma image_signedCapProfile_Icc {n : ℕ} (hn : 2 ≤ n) :
    signedCapProfile n '' Icc 0 Real.pi = Icc (-1 : ℝ) 1 := by
  have hcont : Continuous (signedCapProfile n) :=
    (continuous_const.mul (continuous_normalizedSphericalCapArea n)).sub continuous_const
  have h0 : signedCapProfile n 0 = -1 := by simp [signedCapProfile]
  have hpi : signedCapProfile n Real.pi = 1 := by
    simp [signedCapProfile, normalizedSphericalCapArea_pi hn]; ring
  refine Subset.antisymm (fun _ ⟨γ, hγ, hEq⟩ ↦ ?_) (h0 ▸ hpi ▸
    intermediate_value_Icc Real.pi_pos.le hcont.continuousOn)
  obtain ⟨h1, h2⟩ := normalizedSphericalCapArea_mem_Icc hn hγ
  rw [← hEq]; dsimp only [signedCapProfile]; exact ⟨by linarith, by linarith⟩

private def sphericalCapAngleOrderIso {n : ℕ} (hn : 2 ≤ n) :
    Icc (0 : ℝ) Real.pi ≃o Icc (-1 : ℝ) 1 :=
  ((strictMonoOn_signedCapProfile hn).orderIso (signedCapProfile n) (Icc 0 Real.pi)).trans
    (Set.orderIsoOfEq _ _ (image_signedCapProfile_Icc hn))

/-- For every integer `n ≥ 2` and every `a ∈ [-1, 1]`, there exists a unique colatitude angle
`γ ∈ [0, π]` such that `normalizedSphericalCapArea n γ = (1 + a) / 2`. -/
theorem existsUnique_sphericalCapAngle {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    ∃! γ, γ ∈ Icc 0 Real.pi ∧ normalizedSphericalCapArea n γ = (1 + a) / 2 := by
  let γ₀ : Icc (0 : ℝ) Real.pi := (sphericalCapAngleOrderIso hn).symm ⟨a, ha⟩
  have hγ₀_eq : 2 * normalizedSphericalCapArea n γ₀.val - 1 = a :=
    congrArg Subtype.val ((sphericalCapAngleOrderIso hn).apply_symm_apply ⟨a, ha⟩)
  refine ⟨γ₀.val, ⟨γ₀.property, by linarith⟩, fun γ ⟨hγ_mem, hγ_area⟩ ↦ ?_⟩
  exact (strictMonoOn_signedCapProfile hn).injOn hγ_mem γ₀.property
    (by dsimp only [signedCapProfile]; linarith)

/-- The inverse spherical cap colatitude angle `γ_{n, a} ∈ [0, π]` solving
`normalizedSphericalCapArea n γ = (1 + a) / 2` for `n ≥ 2` and `a ∈ [-1, 1]`, extended by `0`
outside that domain. -/
def sphericalCapAngle (n : ℕ) (a : ℝ) : ℝ :=
  if h : 2 ≤ n ∧ a ∈ Icc (-1 : ℝ) 1 then (existsUnique_sphericalCapAngle h.1 h.2).choose else 0

/-- Definitional unfolding of `Metric.sphericalCapAngle`. -/
theorem sphericalCapAngle_def (n : ℕ) (a : ℝ) :
    sphericalCapAngle n a =
      if h : 2 ≤ n ∧ a ∈ Icc (-1 : ℝ) 1 then (existsUnique_sphericalCapAngle h.1 h.2).choose
      else 0 := by rfl

/-- For `n ≥ 2` and `a ∈ [-1, 1]`, `Metric.sphericalCapAngle n a` lies in `[0, π]`. -/
theorem sphericalCapAngle_mem_Icc {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    sphericalCapAngle n a ∈ Icc 0 Real.pi := by
  rw [sphericalCapAngle_def, dite_eq_left ⟨hn, ha⟩]
  exact (existsUnique_sphericalCapAngle hn ha).choose_spec.1.1

/-- Defining right-inverse identity: for `n ≥ 2` and `a ∈ [-1, 1]`,
`normalizedSphericalCapArea n (sphericalCapAngle n a) = (1 + a) / 2`. -/
theorem normalizedSphericalCapArea_sphericalCapAngle {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) :
    normalizedSphericalCapArea n (sphericalCapAngle n a) = (1 + a) / 2 := by
  rw [sphericalCapAngle_def, dite_eq_left ⟨hn, ha⟩]
  exact (existsUnique_sphericalCapAngle hn ha).choose_spec.1.2

/-- Uniqueness characterization of `Metric.sphericalCapAngle`: for `n ≥ 2` and `a ∈ [-1, 1]`,
`sphericalCapAngle n a = γ` if and only if `γ ∈ [0, π]` and
`normalizedSphericalCapArea n γ = (1 + a) / 2`. -/
theorem sphericalCapAngle_eq_iff {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) {γ : ℝ} :
    sphericalCapAngle n a = γ ↔
      γ ∈ Icc 0 Real.pi ∧ normalizedSphericalCapArea n γ = (1 + a) / 2 :=
  ⟨by rintro rfl; exact ⟨sphericalCapAngle_mem_Icc hn ha,
      normalizedSphericalCapArea_sphericalCapAngle hn ha⟩,
    fun hγ ↦ by
      rw [sphericalCapAngle_def, dite_eq_left ⟨hn, ha⟩]
      exact ((existsUnique_sphericalCapAngle hn ha).choose_spec.2 γ hγ).symm⟩

/-- Left-inverse identity on `[0, π]`: for `n ≥ 2` and `γ ∈ [0, π]`,
`sphericalCapAngle n (2 * normalizedSphericalCapArea n γ - 1) = γ`. -/
theorem sphericalCapAngle_normalizedSphericalCapArea {n : ℕ} (hn : 2 ≤ n) {γ : ℝ}
    (hγ : γ ∈ Icc 0 Real.pi) :
    sphericalCapAngle n (2 * normalizedSphericalCapArea n γ - 1) = γ := by
  obtain ⟨h0, h1⟩ := normalizedSphericalCapArea_mem_Icc hn hγ
  exact (sphericalCapAngle_eq_iff hn ⟨by linarith, by linarith⟩).mpr ⟨hγ, by ring⟩

private lemma sphericalCapAngle_eq_orderIso_symm {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) :
    sphericalCapAngle n a = ((sphericalCapAngleOrderIso hn).symm ⟨a, ha⟩ : ℝ) := by
  let γ₀ := (sphericalCapAngleOrderIso hn).symm ⟨a, ha⟩
  have hprof : 2 * normalizedSphericalCapArea n γ₀.val - 1 = a :=
    congrArg Subtype.val ((sphericalCapAngleOrderIso hn).apply_symm_apply ⟨a, ha⟩)
  exact (sphericalCapAngle_eq_iff hn ha).mpr ⟨γ₀.property, by linarith⟩

/-- At `a = -1` in dimension `n ≥ 2`, `sphericalCapAngle n (-1) = 0`. -/
@[simp, grind =] theorem sphericalCapAngle_neg_one {n : ℕ} (hn : 2 ≤ n) :
    sphericalCapAngle n (-1) = 0 :=
  (sphericalCapAngle_eq_iff hn ⟨le_rfl, by norm_num⟩).mpr ⟨⟨le_rfl, Real.pi_pos.le⟩, by simp⟩

/-- At `a = 0` in dimension `n ≥ 2`, `sphericalCapAngle n 0 = π / 2`. -/
@[simp, grind =] theorem sphericalCapAngle_zero {n : ℕ} (hn : 2 ≤ n) :
    sphericalCapAngle n 0 = Real.pi / 2 :=
  (sphericalCapAngle_eq_iff hn ⟨by norm_num, by norm_num⟩).mpr
    ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, by
      rw [normalizedSphericalCapArea_pi_div_two hn]; norm_num⟩

/-- At `a = 1` in dimension `n ≥ 2`, `sphericalCapAngle n 1 = π`. -/
@[simp, grind =] theorem sphericalCapAngle_one {n : ℕ} (hn : 2 ≤ n) :
    sphericalCapAngle n 1 = Real.pi :=
  (sphericalCapAngle_eq_iff hn ⟨by norm_num, le_rfl⟩).mpr
    ⟨⟨Real.pi_pos.le, le_rfl⟩, by rw [normalizedSphericalCapArea_pi hn]; norm_num⟩

/-- Antipodal reflection symmetry of `Metric.sphericalCapAngle`: for `n ≥ 2` and `a ∈ [-1, 1]`,
`sphericalCapAngle n (-a) = π - sphericalCapAngle n a`. -/
theorem sphericalCapAngle_neg {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    sphericalCapAngle n (-a) = Real.pi - sphericalCapAngle n a := by
  obtain ⟨h0, hpi⟩ := sphericalCapAngle_mem_Icc hn ha
  refine (sphericalCapAngle_eq_iff hn ⟨by linarith [ha.2], by linarith [ha.1]⟩).mpr
    ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [normalizedSphericalCapArea_pi_sub hn, normalizedSphericalCapArea_sphericalCapAngle hn ha]
  ring

/-- Even symmetry of `sin (sphericalCapAngle n a)` on `[-1, 1]` for `n ≥ 2`. -/
theorem sin_sphericalCapAngle_neg {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.sin (sphericalCapAngle n (-a)) = Real.sin (sphericalCapAngle n a) := by
  rw [sphericalCapAngle_neg hn ha, Real.sin_pi_sub]

/-- Odd symmetry of `cos (sphericalCapAngle n a)` on `[-1, 1]` for `n ≥ 2`. -/
theorem cos_sphericalCapAngle_neg {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.cos (sphericalCapAngle n (-a)) = -Real.cos (sphericalCapAngle n a) := by
  rw [sphericalCapAngle_neg hn ha, Real.cos_pi_sub]

/-- For every integer `n ≥ 2`, `Metric.sphericalCapAngle n` is strictly increasing on `[-1, 1]`. -/
theorem strictMonoOn_sphericalCapAngle {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (sphericalCapAngle n) (Icc (-1 : ℝ) 1) := fun _ ha₁ _ ha₂ hlt ↦ by
  rw [sphericalCapAngle_eq_orderIso_symm hn ha₁, sphericalCapAngle_eq_orderIso_symm hn ha₂]
  exact (sphericalCapAngleOrderIso hn).symm.strictMono hlt

/-- For every integer `n ≥ 2`, `Metric.sphericalCapAngle n` is continuous on `[-1, 1]`. -/
theorem continuousOn_sphericalCapAngle {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (sphericalCapAngle n) (Icc (-1 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Icc (-1 : ℝ) 1).domRestrict (sphericalCapAngle n) =
      fun x : Icc (-1 : ℝ) 1 ↦ ((sphericalCapAngleOrderIso hn).symm x : ℝ) := by
    ext x; exact sphericalCapAngle_eq_orderIso_symm hn x.property
  rw [heq]; exact continuous_subtypeVal.comp (sphericalCapAngleOrderIso hn).symm.continuous

/-- For `n ≥ 2` and `a ∈ (-1, 1)`, `Metric.sphericalCapAngle n a` lies strictly inside `(0, π)`. -/
theorem sphericalCapAngle_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    sphericalCapAngle n a ∈ Ioo 0 Real.pi :=
  have ha_icc : a ∈ Icc (-1 : ℝ) 1 := ⟨ha.1.le, ha.2.le⟩
  ⟨sphericalCapAngle_neg_one hn ▸
      strictMonoOn_sphericalCapAngle hn ⟨le_rfl, by norm_num⟩ ha_icc ha.1,
    sphericalCapAngle_one hn ▸
      strictMonoOn_sphericalCapAngle hn ha_icc ⟨by norm_num, le_rfl⟩ ha.2⟩

/-- For `n ≥ 2` and `a ∈ (-1, 1)`, `sin (sphericalCapAngle n a)` is strictly positive. -/
theorem sin_sphericalCapAngle_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.sin (sphericalCapAngle n a) :=
  Real.sin_pos_of_pos_of_lt_pi (sphericalCapAngle_mem_Ioo hn ha).1
    (sphericalCapAngle_mem_Ioo hn ha).2

/-- For `n ≥ 2` and `a ∈ [-1, 1]`, `sin (sphericalCapAngle n a)` is nonnegative. -/
theorem sin_sphericalCapAngle_nonneg {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    0 ≤ Real.sin (sphericalCapAngle n a) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (sphericalCapAngle_mem_Icc hn ha).1
    (sphericalCapAngle_mem_Icc hn ha).2

/-- For `n ≥ 2` and `a ∈ [0, 1]`, `Metric.sphericalCapAngle n a` lies in `[π / 2, π]`. -/
theorem sphericalCapAngle_mem_Icc_pi_div_two {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) : sphericalCapAngle n a ∈ Icc (Real.pi / 2) Real.pi :=
  have ha_icc : a ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  ⟨sphericalCapAngle_zero hn ▸
      (strictMonoOn_sphericalCapAngle hn).monotoneOn ⟨by norm_num, by norm_num⟩ ha_icc ha.1,
    (sphericalCapAngle_mem_Icc hn ha_icc).2⟩

/-- Interior derivative of `Metric.sphericalCapAngle n` at every `a ∈ (-1, 1)` for `n ≥ 2`:
`HasDerivAt (sphericalCapAngle n) (1 / (2 * unitSphereAreaRatio n * sin (γ_{n, a}) ^ (n - 2))) a`.
-/
theorem hasDerivAt_sphericalCapAngle {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (sphericalCapAngle n)
      (1 / (2 * unitSphereAreaRatio n * Real.sin (sphericalCapAngle n a) ^ (n - 2))) a := by
  have hmem_nhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 a := isOpen_Ioo.mem_nhds ha
  have hcont_at : ContinuousAt (sphericalCapAngle n) a :=
    ((continuousOn_sphericalCapAngle hn).mono Ioo_subset_Icc_self).continuousAt hmem_nhds
  have hf_strict : HasStrictDerivAt (signedCapProfile n)
      (2 * unitSphereAreaRatio n * Real.sin (sphericalCapAngle n a) ^ (n - 2))
      (sphericalCapAngle n a) := by
    have h1 : HasStrictDerivAt (fun γ ↦ 2 * normalizedSphericalCapArea n γ - 1)
        (2 * (unitSphereAreaRatio n * Real.sin (sphericalCapAngle n a) ^ (n - 2)))
        (sphericalCapAngle n a) :=
      ((hasStrictDerivAt_normalizedSphericalCapArea n
        (sphericalCapAngle n a)).const_mul 2).sub_const 1
    rw [← mul_assoc] at h1; exact h1
  have hf'_pos : 0 < 2 * unitSphereAreaRatio n * Real.sin (sphericalCapAngle n a) ^ (n - 2) :=
    mul_pos (mul_pos two_pos (unitSphereAreaRatio_pos hn))
      (pow_pos (sin_sphericalCapAngle_pos hn ha) _)
  have hfg : ∀ᶠ y in 𝓝 a, signedCapProfile n (sphericalCapAngle n y) = y := by
    filter_upwards [hmem_nhds] with y hy
    dsimp only [signedCapProfile]
    rw [normalizedSphericalCapArea_sphericalCapAngle hn ⟨hy.1.le, hy.2.le⟩]; ring
  simpa only [one_div] using
    (hf_strict.of_local_left_inverse hcont_at hf'_pos.ne' hfg).hasDerivAt

/-- Explicit formula in dimension `2`: for `a ∈ [-1, 1]`, `sphericalCapAngle 2 a = π * (1 + a) / 2`.
-/
theorem sphericalCapAngle_two {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    sphericalCapAngle 2 a = Real.pi * (1 + a) / 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine (sphericalCapAngle_eq_iff (by decide : 2 ≤ 2) ha).mpr
    ⟨⟨div_nonneg (mul_nonneg hpi_pos.le (by linarith [ha.1])) zero_le_two,
      by nlinarith [ha.2, hpi_pos]⟩, ?_⟩
  rw [normalizedSphericalCapArea_two]; field_simp [hpi_pos.ne']

/-- Explicit sine formula in dimension `2`: for `a ∈ [-1, 1]`,
`sin (sphericalCapAngle 2 a) = cos (π * a / 2)`. -/
theorem sin_sphericalCapAngle_two {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.sin (sphericalCapAngle 2 a) = Real.cos (Real.pi * a / 2) := by
  rw [sphericalCapAngle_two ha, show Real.pi * (1 + a) / 2 = Real.pi * a / 2 + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]

/-- Explicit cosine formula in dimension `3`: for `a ∈ [-1, 1]`, `cos (sphericalCapAngle 3 a) = -a`.
-/
theorem cos_sphericalCapAngle_three {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.cos (sphericalCapAngle 3 a) = -a := by
  have h := normalizedSphericalCapArea_sphericalCapAngle (by decide : 2 ≤ 3) ha
  rw [normalizedSphericalCapArea_three] at h; linarith

/-- Explicit arccosine formula in dimension `3`: for `a ∈ [-1, 1]`,
`sphericalCapAngle 3 a = arccos (-a)`. -/
theorem sphericalCapAngle_three {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    sphericalCapAngle 3 a = Real.arccos (-a) := by
  obtain ⟨h0, hpi⟩ := sphericalCapAngle_mem_Icc (by decide : 2 ≤ 3) ha
  rw [← cos_sphericalCapAngle_three ha, Real.arccos_cos h0 hpi]

/-- Explicit squared-sine formula in dimension `3`: for `a ∈ [-1, 1]`,
`sin (sphericalCapAngle 3 a) ^ 2 = 1 - a ^ 2`. -/
theorem sin_sq_sphericalCapAngle_three {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.sin (sphericalCapAngle 3 a) ^ 2 = 1 - a ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (sphericalCapAngle 3 a)
  rw [cos_sphericalCapAngle_three ha] at h; linarith

end Metric
