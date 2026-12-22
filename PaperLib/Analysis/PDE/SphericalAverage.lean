module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Averages, Polar Integration on Annuli, and the Radial Laplacian

This module develops normalized spherical averages around arbitrary centers in
`EuclideanSpace ℝ (Fin N)`, polar coordinate integration over open balls and open-closed annuli,
differentiation under the sphere integral, and the radial Laplacian ordinary differential equation
together with its integrated annular Green flux form:

1. **Unit sphere surface area** (`EuclideanSpace.sphereSurfaceArea`): surface measure of the unit
   sphere in `EuclideanSpace ℝ (Fin N)`, relation `N * volume.real (Metric.ball 0 1)`, values in
   dimensions `0`, `1`, and `2`, and Gamma formula `2 * π ^ (N / 2) / Γ(N / 2)`.
2. **Normalized spherical averages** (`EuclideanSpace.sphericalAverage`): normalized integral
   average of `θ ↦ u (x₀ + r • θ)` on `Metric.sphere 0 1`, translation reduction to `0`,
   linearity, monotonicity, radial-factor extraction, harmonic mean-value property, continuity on
   `(0, R₀)` for functions continuous on `Metric.ball x₀ R₀ \ {x₀}`, and polar integration over
   `Metric.ball x₀ R \ Metric.closedBall x₀ r` and `Metric.ball x₀ R`.
3. **Radial differentiation and the radial Laplacian ODE**: differentiation under the sphere
   integral for `u ∈ C¹(Metric.ball x₀ R₀ \ {x₀})`, continuity of `deriv (sphericalAverage u x₀)`,
   and for `u ∈ C²(Metric.ball x₀ R₀ \ {x₀})` the radial Laplacian identity
   `deriv (fun s ↦ s ^ (N - 1) * deriv (sphericalAverage u x₀) s) r =
   r ^ (N - 1) * sphericalAverage (Δ u) x₀ r` and annular Green flux identity, together with the
   dimension-zero case and quadratic radial examples.

## Main declarations

* `EuclideanSpace.sphereSurfaceArea`, `EuclideanSpace.sphereSurfaceArea_def`,
  `EuclideanSpace.sphereSurfaceArea_zero`, `EuclideanSpace.sphereSurfaceArea_nonneg`,
  `EuclideanSpace.sphereSurfaceArea_pos`,
  `EuclideanSpace.sphereSurfaceArea_eq_mul_volume_real_unitBall`,
  `EuclideanSpace.sphereSurfaceArea_one`, `EuclideanSpace.sphereSurfaceArea_two`,
  `EuclideanSpace.sphereSurfaceArea_eq_two_mul_pi_pow_div_gamma`
* `EuclideanSpace.sphericalAverage`, `EuclideanSpace.sphericalAverage_def`,
  `EuclideanSpace.sphericalAverage_eq_zero_center`, `EuclideanSpace.sphericalAverage_eq_integral`,
  `EuclideanSpace.sphereSurfaceArea_mul_sphericalAverage`,
  `EuclideanSpace.sphericalAverage_eq_zero_of_fin_zero`, `EuclideanSpace.sphericalAverage_zero`,
  `EuclideanSpace.sphericalAverage_radius_zero`, `EuclideanSpace.sphericalAverage_const`,
  `EuclideanSpace.sphericalAverage_const_fin_zero`, `EuclideanSpace.sphericalAverage_neg`,
  `EuclideanSpace.sphericalAverage_const_smul`, `EuclideanSpace.sphericalAverage_const_mul`,
  `EuclideanSpace.sphericalAverage_congr`, `EuclideanSpace.sphericalAverage_add`,
  `EuclideanSpace.sphericalAverage_sub`, `EuclideanSpace.sphericalAverage_radial_mul`,
  `EuclideanSpace.sphericalAverage_radial`, `EuclideanSpace.sphericalAverage_eq_of_harmonicOnNhd`,
  `EuclideanSpace.sphericalAverage_nonneg`, `EuclideanSpace.sphericalAverage_mono`,
  `EuclideanSpace.sphericalAverage_le`, `EuclideanSpace.le_sphericalAverage`,
  `EuclideanSpace.integrable_sphericalAverage_of_continuousOn`,
  `EuclideanSpace.continuousOn_sphericalAverage`
* `EuclideanSpace.setIntegral_ball_sdiff_closedBall_eq_setIntegral_Ioo_sphericalAverage`,
  `EuclideanSpace.setIntegral_ball_sdiff_closedBall_eq_intervalIntegral_sphericalAverage`,
  `EuclideanSpace.setIntegral_ball_eq_setIntegral_Ioo_sphericalAverage`
* `EuclideanSpace.hasDerivAt_sphericalAverage`, `EuclideanSpace.deriv_sphericalAverage`,
  `EuclideanSpace.continuousOn_deriv_sphericalAverage`,
  `EuclideanSpace.hasDerivAt_rpow_mul_deriv_sphericalAverage`,
  `EuclideanSpace.deriv_rpow_mul_deriv_sphericalAverage`,
  `EuclideanSpace.rpow_mul_deriv_sphericalAverage_sub_eq_intervalIntegral`,
  `EuclideanSpace.rpow_mul_deriv_sphericalAverage_sub_eq_setIntegral`,
  `EuclideanSpace.sphericalAverage_norm_sub_sq`,
  `EuclideanSpace.deriv_rpow_mul_deriv_sphericalAverage_norm_sub_sq`

## References

* Marius Ghergu, Zhe Yu, *Isolated singularities for elliptic equations with convolution terms
  in a punctured ball*, arXiv:2511.17149 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace EuclideanSpace

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions Interval RealInnerProductSpace

/-! ### Unit sphere surface area -/

section SurfaceArea

/-- The surface area of the unit sphere in `EuclideanSpace ℝ (Fin N)`, defined as the real
spherical surface measure `volume.toSphere.real Set.univ`. -/
def sphereSurfaceArea (N : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real
    (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1))

/-- Unfolding formula for `EuclideanSpace.sphereSurfaceArea`. -/
theorem sphereSurfaceArea_def (N : ℕ) :
    sphereSurfaceArea N =
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere.real
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) := by rfl

/-- The unit sphere surface area equals `N` times the volume of the Euclidean unit ball. -/
theorem sphereSurfaceArea_eq_mul_volume_real_unitBall (N : ℕ) :
    sphereSurfaceArea N =
      (N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [sphereSurfaceArea_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]

/-- In dimension `0`, the unit sphere is empty and has surface area `0`. -/
@[simp]
theorem sphereSurfaceArea_zero : sphereSurfaceArea 0 = 0 := by
  simp [sphereSurfaceArea_eq_mul_volume_real_unitBall]

/-- The unit sphere surface area is nonnegative in every dimension `N`. -/
theorem sphereSurfaceArea_nonneg (N : ℕ) : 0 ≤ sphereSurfaceArea N := by
  rw [sphereSurfaceArea_def]; exact measureReal_nonneg

/-- In positive dimension `0 < N`, the unit sphere surface area is strictly positive. -/
theorem sphereSurfaceArea_pos {N : ℕ} (hN : 0 < N) : 0 < sphereSurfaceArea N := by
  rw [sphereSurfaceArea_eq_mul_volume_real_unitBall, Measure.real_def]
  exact mul_pos (Nat.cast_pos.mpr hN)
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)

/-- In dimension `1 ≤ N`, the unit sphere surface area is `2 * π ^ (N / 2) / Γ(N / 2)`. -/
theorem sphereSurfaceArea_eq_two_mul_pi_pow_div_gamma {N : ℕ} (hN : 1 ≤ N) :
    sphereSurfaceArea N = 2 * Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [sphereSurfaceArea_eq_mul_volume_real_unitBall, Measure.real_def, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hGpos : 0 < Real.Gamma ((N : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGadd : Real.Gamma ((N : ℝ) / 2 + 1) = ((N : ℝ) / 2) * Real.Gamma ((N : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hpi : √Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]; ring_nf
  rw [hGadd, hpi, ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg Real.pi_nonneg _)
    (mul_nonneg (by positivity) hGpos.le))]
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- In dimension `1`, the zero-dimensional unit sphere `{-1, 1}` has counting measure `2`. -/
theorem sphereSurfaceArea_one : sphereSurfaceArea 1 = 2 := by
  rw [sphereSurfaceArea_eq_two_mul_pi_pow_div_gamma le_rfl,
    show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp

/-- In dimension `2`, the unit circle has circumference `2 * π`. -/
theorem sphereSurfaceArea_two : sphereSurfaceArea 2 = 2 * Real.pi := by
  rw [sphereSurfaceArea_eq_mul_volume_real_unitBall, Measure.real_def,
    EuclideanSpace.volume_ball_fin_two]
  norm_num [ENNReal.toReal_ofReal Real.pi_nonneg]

end SurfaceArea

/-! ### Normalized spherical averages -/

section SphericalAverage

/-- The normalized spherical average of `u : EuclideanSpace ℝ (Fin N) → ℝ` on the sphere of
radius `r` centered at `x₀`, defined as `⨍ θ : sphere 0 1, u (x₀ + r • θ) ∂volume.toSphere`. -/
def sphericalAverage {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ℝ :=
  ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
    u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere

/-- Unfolding formula for `EuclideanSpace.sphericalAverage`. -/
theorem sphericalAverage_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphericalAverage u x₀ r =
      ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by rfl

/-- Translation reduction: the spherical average of `u` around `x₀` equals the spherical average
of `y ↦ u (x₀ + y)` around `0`. -/
theorem sphericalAverage_eq_zero_center {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphericalAverage u x₀ r = sphericalAverage (fun y ↦ u (x₀ + y)) 0 r := by
  simp [sphericalAverage_def]

/-- Express the spherical average as `(sphereSurfaceArea N)⁻¹` times the sphere integral. -/
theorem sphericalAverage_eq_integral {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphericalAverage u x₀ r = (sphereSurfaceArea N)⁻¹ *
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  rw [sphericalAverage_def, average_eq, smul_eq_mul, sphereSurfaceArea_def]

/-- Multiplying the spherical average by `sphereSurfaceArea N` gives the sphere integral. -/
theorem sphereSurfaceArea_mul_sphericalAverage {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphereSurfaceArea N * sphericalAverage u x₀ r =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
  rw [sphericalAverage_def, sphereSurfaceArea_def]
  simpa only [smul_eq_mul] using
    (measure_smul_average (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N)))))

/-- In dimension `0`, the unit sphere is empty, so every spherical average vanishes. -/
theorem sphericalAverage_eq_zero_of_fin_zero (u : EuclideanSpace ℝ (Fin 0) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 0)) (r : ℝ) : sphericalAverage u x₀ r = 0 := by
  have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun θ ↦ by
      simpa [Subsingleton.elim (θ : EuclideanSpace ℝ (Fin 0)) 0] using norm_eq_of_mem_sphere θ⟩
  simp [sphericalAverage_eq_integral, integral_of_isEmpty]

/-- The spherical average of the zero function is `0`. -/
@[simp]
theorem sphericalAverage_zero (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphericalAverage (0 : EuclideanSpace ℝ (Fin N) → ℝ) x₀ r = 0 := by simp [sphericalAverage_def]

/-- In positive dimension `0 < N`, the spherical average at radius `0` evaluates `u` at `x₀`. -/
theorem sphericalAverage_radius_zero {N : ℕ} (hN : 0 < N) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) : sphericalAverage u x₀ 0 = u x₀ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hN)
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
    ⟨(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere_ne_zero⟩
  simp [sphericalAverage_def]

/-- In positive dimension `0 < N`, the spherical average of a constant function `c` is `c`. -/
theorem sphericalAverage_const {N : ℕ} (hN : 0 < N) (c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphericalAverage (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) x₀ r = c := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hN)
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
    ⟨(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere_ne_zero⟩
  simp [sphericalAverage_def]

/-- In `EuclideanSpace ℝ (Fin 0)`, the unit sphere is empty, so the constant function `1` has
spherical average `0 ≠ 1`. -/
theorem sphericalAverage_const_fin_zero (x₀ : EuclideanSpace ℝ (Fin 0)) (r : ℝ) :
    sphericalAverage (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ)) x₀ r = 0 ∧
      sphericalAverage (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℝ)) x₀ r ≠ 1 := by
  have h := sphericalAverage_eq_zero_of_fin_zero (fun _ ↦ (1 : ℝ)) x₀ r
  exact ⟨h, by simp [h]⟩

/-- The spherical average of `-u` is `-sphericalAverage u x₀ r`. -/
@[simp]
theorem sphericalAverage_neg {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphericalAverage (-u) x₀ r = -sphericalAverage u x₀ r := by simp [sphericalAverage_def]

/-- The spherical average of `c • u` is `c * sphericalAverage u x₀ r`. -/
@[simp]
theorem sphericalAverage_const_smul {N : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphericalAverage (c • u) x₀ r = c * sphericalAverage u x₀ r := by
  simp [sphericalAverage_def, average_const_mul]

/-- Scalar multiplication in pointwise form pulls out of `sphericalAverage`. -/
@[simp]
theorem sphericalAverage_const_mul {N : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphericalAverage (fun x ↦ c * u x) x₀ r = c * sphericalAverage u x₀ r :=
  sphericalAverage_const_smul c u x₀ r

/-- Congruence of `sphericalAverage` from equality along `x₀ + r • θ` for `θ ∈ sphere 0 1`. -/
theorem sphericalAverage_congr {N : ℕ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (h : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))) =
        v (x₀ + r • (θ : EuclideanSpace ℝ (Fin N)))) :
    sphericalAverage u x₀ r = sphericalAverage v x₀ r := by simp only [sphericalAverage_def, h]

/-- Linearity of the spherical average under addition of sphere-integrable functions. -/
theorem sphericalAverage_add {N : ℕ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hu : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
    (hv : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      v (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) :
    sphericalAverage (u + v) x₀ r = sphericalAverage u x₀ r + sphericalAverage v x₀ r := by
  simpa [sphericalAverage_def, Pi.add_apply] using average_fun_add hu hv

/-- Linearity of the spherical average under subtraction of sphere-integrable functions. -/
theorem sphericalAverage_sub {N : ℕ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hu : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
    (hv : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      v (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) :
    sphericalAverage (u - v) x₀ r = sphericalAverage u x₀ r - sphericalAverage v x₀ r := by
  simpa [sphericalAverage_def, Pi.sub_apply] using average_fun_sub hu hv

/-- A radial factor `x ↦ f ‖x - x₀‖` pulls out of the spherical average at radius `r ≥ 0`. -/
theorem sphericalAverage_radial_mul {N : ℕ} (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 ≤ r) :
    sphericalAverage (fun x ↦ f ‖x - x₀‖ * u x) x₀ r = f r * sphericalAverage u x₀ r := by
  rw [sphericalAverage_congr (v := fun x ↦ f r * u x) fun θ ↦ by
    rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr],
    sphericalAverage_const_mul]

/-- In positive dimension `0 < N`, the spherical average of `x ↦ f ‖x - x₀‖` at `r ≥ 0` is `f r`. -/
theorem sphericalAverage_radial {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 ≤ r) :
    sphericalAverage (fun x ↦ f ‖x - x₀‖) x₀ r = f r := by
  simpa [sphericalAverage_const hN 1 x₀ r] using sphericalAverage_radial_mul f (fun _ ↦ 1) x₀ hr

/-- Spherical mean-value theorem: if `0 < N`, `0 ≤ r`, and `u` is harmonic on a neighborhood of
`Metric.closedBall x₀ r`, then `sphericalAverage u x₀ r = u x₀`. -/
theorem sphericalAverage_eq_of_harmonicOnNhd {N : ℕ} (hN : 0 < N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hu : HarmonicOnNhd u (Metric.closedBall x₀ r)) (hr : 0 ≤ r) :
    sphericalAverage u x₀ r = u x₀ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hN)
  exact hu.average_toSphere_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) hr

/-- If `u (x₀ + r • θ) ≥ 0` on the unit sphere, then `sphericalAverage u x₀ r ≥ 0`. -/
theorem sphericalAverage_nonneg {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hu : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      0 ≤ u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N)))) :
    0 ≤ sphericalAverage u x₀ r := by rw [sphericalAverage_def]; exact average_nonneg hu

/-- Monotonicity of the spherical average for sphere-integrable functions. -/
theorem sphericalAverage_mono {N : ℕ} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hu : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
    (hv : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      v (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
    (huv : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))) ≤
        v (x₀ + r • (θ : EuclideanSpace ℝ (Fin N)))) :
    sphericalAverage u x₀ r ≤ sphericalAverage v x₀ r := by
  rw [sphericalAverage_eq_integral, sphericalAverage_eq_integral]
  exact mul_le_mul_of_nonneg_left (integral_mono hu hv huv) (inv_nonneg.mpr measureReal_nonneg)

/-- Upper bound on the spherical average from a pointwise upper bound on the sphere. -/
theorem sphericalAverage_le {N : ℕ} (hN : 0 < N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r C : ℝ}
    (hu : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
    (hC : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))) ≤ C) :
    sphericalAverage u x₀ r ≤ C := by
  simpa [sphericalAverage_const hN C x₀ r] using
    sphericalAverage_mono (u := u) (v := fun _ ↦ C) hu (integrable_const C) hC

/-- Lower bound on the spherical average from a pointwise lower bound on the sphere. -/
theorem le_sphericalAverage {N : ℕ} (hN : 0 < N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r C : ℝ}
    (hu : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
    (hC : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      C ≤ u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N)))) :
    C ≤ sphericalAverage u x₀ r := by
  simpa [sphericalAverage_const hN C x₀ r] using
    sphericalAverage_mono (u := fun _ ↦ C) (v := u) (integrable_const C) hu hC

private lemma add_smul_sphere_mem_ball_sdiff_center {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {r R₀ : ℝ} (hr : r ∈ Set.Ioo 0 R₀)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    x₀ + r • (θ : EuclideanSpace ℝ (Fin N)) ∈ Metric.ball x₀ R₀ \ {x₀} := by
  have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin N))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
  refine ⟨by simpa [Metric.mem_ball, dist_eq_norm, hnorm] using hr.2, fun h0 ↦ ?_⟩
  rw [Set.mem_singleton_iff, add_eq_left] at h0; rw [h0, norm_zero] at hnorm; linarith [hr.1]

private lemma add_mem_ball_sdiff_center {N : ℕ} {x₀ y : EuclideanSpace ℝ (Fin N)} {R₀ : ℝ}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀ \ {0}) :
    x₀ + y ∈ Metric.ball x₀ R₀ \ {x₀} :=
  ⟨by simpa [Metric.mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hy.1,
    fun h ↦ hy.2 (add_eq_left.mp (Set.mem_singleton_iff.mp h))⟩

/-- A function continuous on `Metric.ball x₀ R₀ \ {x₀}` is integrable over the unit sphere along
`θ ↦ u (x₀ + r • θ)` for every `r ∈ Set.Ioo 0 R₀`. -/
theorem integrable_sphericalAverage_of_continuousOn {N : ℕ} {R₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContinuousOn u (Metric.ball x₀ R₀ \ {x₀})) {r : ℝ} (hr : r ∈ Set.Ioo 0 R₀) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))))
      (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
  (hu.comp_continuous (by fun_prop)
    (add_smul_sphere_mem_ball_sdiff_center hr)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- If `u` is continuous on `Metric.ball x₀ R₀ \ {x₀}`, then `r ↦ sphericalAverage u x₀ r` is
continuous on `Set.Ioo 0 R₀`. -/
theorem continuousOn_sphericalAverage {N : ℕ} {R₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContinuousOn u (Metric.ball x₀ R₀ \ {x₀})) :
    ContinuousOn (sphericalAverage u x₀) (Set.Ioo 0 R₀) := by
  intro r₀ hr₀
  let W : Set (ℝ × EuclideanSpace ℝ (Fin N)) :=
    {p | x₀ + p.1 • p.2 ∈ Metric.ball x₀ R₀ \ {x₀}}
  have hW : IsOpen W :=
    (isOpen_ball.sdiff isClosed_singleton).preimage
      (continuous_const.add (continuous_fst.smul continuous_snd))
  have hF : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u (x₀ + p.1 • p.2)) W :=
    hu.comp (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn fun _ hp ↦ hp
  have hcat := continuousAt_integral_smul_of_continuousOn
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
    (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val)
    (integrable_const (1 : ℝ)) continuous_subtypeVal hW hF
    (fun θ ↦ add_smul_sphere_mem_ball_sdiff_center hr₀ θ)
  exact (((continuousAt_const (y := (sphereSurfaceArea N)⁻¹)).mul hcat).congr
    (Eventually.of_forall fun r ↦ by simp [sphericalAverage_eq_integral])).continuousWithinAt

end SphericalAverage

/-! ### Polar coordinate integration on annuli and balls -/

section PolarIntegration

/-- Polar integration over an open-closed annulus `Metric.ball x₀ R \ Metric.closedBall x₀ r`
for an integrable function `u` and `0 ≤ r`. -/
theorem setIntegral_ball_sdiff_closedBall_eq_setIntegral_Ioo_sphericalAverage {N : ℕ}
    {r R : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hr : 0 ≤ r) (hu : IntegrableOn u (Metric.ball x₀ R \ Metric.closedBall x₀ r) volume) :
    ∫ y in Metric.ball x₀ R \ Metric.closedBall x₀ r, u y =
      sphereSurfaceArea N * ∫ s in Set.Ioo r R, s ^ (N - 1) * sphericalAverage u x₀ s := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hss : Metric.ball x₀ R \ Metric.closedBall x₀ r = ∅ := by
      ext y; rw [Subsingleton.elim y x₀]; simp [hr]
    simp [hss]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hNpos)
  let A₁ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ R \ Metric.closedBall x₀ r
  let A₀ : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 R \ Metric.closedBall 0 r
  have hA₁ : MeasurableSet A₁ := measurableSet_ball.diff measurableSet_closedBall
  have hpre : (fun z : EuclideanSpace ℝ (Fin N) ↦ x₀ + z) ⁻¹' A₁ = A₀ := by
    ext z; simp [A₁, A₀, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm]
  have hind : (fun z : EuclideanSpace ℝ (Fin N) ↦ A₁.indicator u (x₀ + z)) =
      A₀.indicator (fun z ↦ u (x₀ + z)) := by
    funext z
    by_cases hz : z ∈ A₀
    · have hxz : x₀ + z ∈ A₁ := by rwa [← Set.mem_preimage, hpre]
      rw [indicator_of_mem hxz, indicator_of_mem hz]
    · have hxz : x₀ + z ∉ A₁ := by rwa [← Set.mem_preimage, hpre]
      rw [indicator_of_notMem hxz, indicator_of_notMem hz]
  have hint₀ : Integrable (A₀.indicator (fun z ↦ u (x₀ + z))) volume := by
    rw [← hind]; exact (hu.integrable_indicator hA₁).comp_add_left x₀
  rw [← integral_indicator hA₁, ← integral_add_left_eq_self (A₁.indicator u) x₀]
  simp_rw [hind]
  rw [integral_eq_integral_Ioi_integral_toSphere _ hint₀, finrank_euclideanSpace_fin]
  have hinner : ∀ s ∈ Set.Ioi (0 : ℝ), s ^ (N - 1) •
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        A₀.indicator (fun z ↦ u (x₀ + z)) (s • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere =
      (Set.Ioo r R).indicator (fun s ↦
        s ^ (N - 1) * (sphereSurfaceArea N * sphericalAverage u x₀ s)) s := by
    intro s hs
    have hs0 : 0 < s := hs
    have hmem : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        s • (θ : EuclideanSpace ℝ (Fin N)) ∈ A₀ ↔ s ∈ Set.Ioo r R := fun θ ↦ by
      have hnorm : ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ = s := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs0.le]
      simp [A₀, hnorm, Set.mem_Ioo, and_comm]
    rw [smul_eq_mul]
    by_cases hsA : s ∈ Set.Ioo r R
    · rw [indicator_of_mem hsA]
      simp_rw [indicator_of_mem ((hmem _).mpr hsA), ← sphereSurfaceArea_mul_sphericalAverage]
    · rw [indicator_of_notMem hsA]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hsA)]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Ioo,
    Set.Ioi_inter_Ioo, max_eq_right hr, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring

/-- Polar integration over `Metric.ball x₀ R \ Metric.closedBall x₀ r` in interval-integral form
for `0 < r ≤ R < R₀` and `u` continuous on `Metric.ball x₀ R₀ \ {x₀}`. -/
theorem setIntegral_ball_sdiff_closedBall_eq_intervalIntegral_sphericalAverage {N : ℕ}
    {r R R₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hRR₀ : R < R₀)
    (hu : ContinuousOn u (Metric.ball x₀ R₀ \ {x₀})) :
    ∫ y in Metric.ball x₀ R \ Metric.closedBall x₀ r, u y =
      sphereSurfaceArea N * ∫ s in r..R, s ^ (N - 1) * sphericalAverage u x₀ s := by
  let A : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ R \ Metric.closedBall x₀ r
  let K : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall x₀ R \ Metric.ball x₀ r
  have hAK : A ⊆ K := fun y hy ↦
    ⟨ball_subset_closedBall hy.1, fun h ↦ hy.2 (ball_subset_closedBall h)⟩
  have hKR₀ : K ⊆ Metric.ball x₀ R₀ \ {x₀} := by
    intro y hy
    have hrx : r ≤ dist y x₀ := not_lt.mp fun hlt ↦ hy.2 (Metric.mem_ball.mpr hlt)
    refine ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy.1).trans_lt hRR₀), fun h0 ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp h0, dist_self] at hrx; linarith
  have hintA : IntegrableOn u A volume :=
    ((hu.mono hKR₀).integrableOn_compact ((isCompact_closedBall x₀ R).diff isOpen_ball)).mono_set
      hAK
  rw [setIntegral_ball_sdiff_closedBall_eq_setIntegral_Ioo_sphericalAverage hr.le hintA,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrR]

/-- Polar integration over an open Euclidean ball `Metric.ball x₀ R` (`0 < N`) for an integrable
function `u`. -/
theorem setIntegral_ball_eq_setIntegral_Ioo_sphericalAverage {N : ℕ} (hN : 0 < N) {R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IntegrableOn u (Metric.ball x₀ R) volume) :
    ∫ y in Metric.ball x₀ R, u y =
      sphereSurfaceArea N * ∫ s in Set.Ioo 0 R, s ^ (N - 1) * sphericalAverage u x₀ s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hN)
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin N))) (Metric.closedBall x₀ 0) = 0 := by
    rw [Metric.closedBall_zero]; exact measure_singleton x₀
  have hae : (Metric.ball x₀ R \ Metric.closedBall x₀ 0 : Set _) =ᵐ[volume] Metric.ball x₀ R :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hnull)
  rw [← setIntegral_congr_set hae]
  exact setIntegral_ball_sdiff_closedBall_eq_setIntegral_Ioo_sphericalAverage le_rfl
    (hu.mono_set sdiff_subset)

end PolarIntegration

/-! ### Radial differentiation and the radial Laplacian ODE -/

section RadialODE

/-- If `u` is `C¹` on `Metric.ball x₀ R₀ \ {x₀}`, then `sphericalAverage u x₀` is differentiable
at every `r ∈ Set.Ioo 0 R₀` with derivative equal to the spherical average of
`θ ↦ fderiv ℝ u (x₀ + r • θ) θ`. -/
theorem hasDerivAt_sphericalAverage {N : ℕ} {R₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.ball x₀ R₀ \ {x₀})) {r : ℝ} (hr : r ∈ Set.Ioo 0 R₀) :
    HasDerivAt (sphericalAverage u x₀)
      (⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        fderiv ℝ u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) r := by
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere
  let a : ℝ := r / 2
  let b : ℝ := (r + R₀) / 2
  have ha0 : 0 < a := half_pos hr.1
  have har : a < r := half_lt_self hr.1
  have hrb : r < b := show r < (r + R₀) / 2 by linarith [hr.2]
  have hbR₀ : b < R₀ := show (r + R₀) / 2 < R₀ by linarith [hr.2]
  have hOpen : IsOpen (Metric.ball x₀ R₀ \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  have hu' : ContinuousOn (fderiv ℝ u) (Metric.ball x₀ R₀ \ {x₀}) :=
    hu.continuousOn_fderiv_of_isOpen hOpen le_rfl
  have hmem : ∀ s ∈ Set.Icc a b, ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      x₀ + s • (θ : EuclideanSpace ℝ (Fin N)) ∈ Metric.ball x₀ R₀ \ {x₀} := fun s hs θ ↦
    add_smul_sphere_mem_ball_sdiff_center ⟨ha0.trans_le hs.1, hs.2.trans_lt hbR₀⟩ θ
  let F : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ :=
    fun s θ ↦ u (x₀ + s • (θ : EuclideanSpace ℝ (Fin N)))
  let F' : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ := fun s θ ↦
    fderiv ℝ u (x₀ + s • (θ : EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N))
  have hFcont : ∀ s ∈ Set.Icc a b, Continuous (F s) := fun s hs ↦
    hu.continuousOn.comp_continuous (by fun_prop) (hmem s hs)
  have hF'joint : ContinuousOn (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      F' p.1 p.2) (Set.Icc a b ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        fderiv ℝ u (x₀ + p.1 • (p.2 : EuclideanSpace ℝ (Fin N)))) (Set.Icc a b ×ˢ Set.univ) :=
      hu'.comp (continuous_const.add
        (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))).continuousOn
        fun p hp ↦ hmem p.1 hp.1 p.2
    exact h1.clm_apply (continuous_subtypeVal.comp continuous_snd).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hF'joint
  have hrIoo : r ∈ Set.Ioo a b := ⟨har, hrb⟩
  have hderiv : HasDerivAt (fun s ↦ ∫ θ, F s θ ∂μ) (∫ θ, F' r θ ∂μ) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
      (bound := fun _ ↦ C) (isOpen_Ioo.mem_nhds hrIoo) ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
    · filter_upwards [isOpen_Ioo.mem_nhds hrIoo] with s hs
      exact (hFcont s (Set.Ioo_subset_Icc_self hs)).aestronglyMeasurable
    · exact (hFcont r (Set.Ioo_subset_Icc_self hrIoo)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (hF'joint.comp_continuous (continuous_const.prodMk continuous_id)
        fun θ ↦ ⟨Set.Ioo_subset_Icc_self hrIoo, mem_univ θ⟩).aestronglyMeasurable
    · exact Eventually.of_forall fun θ s hs ↦ hC (s, θ) ⟨Set.Ioo_subset_Icc_self hs, mem_univ θ⟩
    · refine Eventually.of_forall fun θ s hs ↦ ?_
      have hpt := hmem s (Set.Ioo_subset_Icc_self hs) θ
      have hdiff :=
        ((hu.differentiableOn one_ne_zero).differentiableAt (hOpen.mem_nhds hpt)).hasFDerivAt
      have hray : HasDerivAt (fun t : ℝ ↦ x₀ + t • (θ : EuclideanSpace ℝ (Fin N)))
          (θ : EuclideanSpace ℝ (Fin N)) s := by
        simpa using ((hasDerivAt_id s).smul_const (θ : EuclideanSpace ℝ (Fin N))).const_add x₀
      exact hdiff.comp_hasDerivAt s hray
  exact ((hderiv.const_mul (sphereSurfaceArea N)⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ sphericalAverage_eq_integral u x₀ s)).congr_deriv
    (by rw [average_eq, smul_eq_mul, sphereSurfaceArea_def])

/-- Under `ContDiffOn ℝ 1 u (Metric.ball x₀ R₀ \ {x₀})`, `deriv (sphericalAverage u x₀) r` equals
the spherical average of `θ ↦ fderiv ℝ u (x₀ + r • θ) θ` for `r ∈ Set.Ioo 0 R₀`. -/
theorem deriv_sphericalAverage {N : ℕ} {R₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.ball x₀ R₀ \ {x₀})) {r : ℝ} (hr : r ∈ Set.Ioo 0 R₀) :
    deriv (sphericalAverage u x₀) r =
      ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        fderiv ℝ u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere :=
  (hasDerivAt_sphericalAverage hu hr).deriv

/-- If `u` is `C¹` on `Metric.ball x₀ R₀ \ {x₀}`, then `deriv (sphericalAverage u x₀)` is
continuous on `Set.Ioo 0 R₀`. -/
theorem continuousOn_deriv_sphericalAverage {N : ℕ} {R₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 1 u (Metric.ball x₀ R₀ \ {x₀})) :
    ContinuousOn (deriv (sphericalAverage u x₀)) (Set.Ioo 0 R₀) := by
  have hOpen : IsOpen (Metric.ball x₀ R₀ \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  have hu' : ContinuousOn (fderiv ℝ u) (Metric.ball x₀ R₀ \ {x₀}) :=
    hu.continuousOn_fderiv_of_isOpen hOpen le_rfl
  let W : Set (ℝ × EuclideanSpace ℝ (Fin N)) :=
    {p | x₀ + p.1 • p.2 ∈ Metric.ball x₀ R₀ \ {x₀}}
  have hW : IsOpen W := hOpen.preimage (continuous_const.add (continuous_fst.smul continuous_snd))
  have hF : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ u (x₀ + p.1 • p.2) p.2) W :=
    (hu'.comp (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn
      fun _ hp ↦ hp).clm_apply continuous_snd.continuousOn
  intro r₀ hr₀
  have hcat := continuousAt_integral_smul_of_continuousOn
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere)
    (g := fun _ ↦ (1 : ℝ)) (ι := Subtype.val)
    (integrable_const (1 : ℝ)) continuous_subtypeVal hW hF
    (fun θ ↦ add_smul_sphere_mem_ball_sdiff_center hr₀ θ)
  have hcat' : ContinuousAt (fun r ↦
      ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        fderiv ℝ u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere) r₀ :=
    ((continuousAt_const (y := (sphereSurfaceArea N)⁻¹)).mul hcat).congr
      (Eventually.of_forall fun r ↦ by simp [average_eq, sphereSurfaceArea_def])
  have heq : deriv (sphericalAverage u x₀) =ᶠ[𝓝 r₀] fun r ↦
      ⨍ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        fderiv ℝ u (x₀ + r • (θ : EuclideanSpace ℝ (Fin N))) (θ : EuclideanSpace ℝ (Fin N))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere := by
    filter_upwards [isOpen_Ioo.mem_nhds hr₀] with r hr
    exact deriv_sphericalAverage hu hr
  exact (hcat'.congr heq.symm).continuousWithinAt

private lemma exists_Ioo_subset_of_tsupport_subset_Ioo {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφs : tsupport φ ⊆ Set.Ioo a b) :
    ∃ c d, a < c ∧ c < d ∧ d < b ∧ tsupport φ ⊆ Set.Ioo c d := by
  have hball : Set.Ioo a b = Metric.ball ((a + b) / 2) ((b - a) / 2) := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  obtain ⟨r, hr, hφr⟩ := exists_pos_lt_subset_ball (by linarith : 0 < (b - a) / 2)
    (isClosed_tsupport φ) (hball ▸ hφs)
  rw [Real.ball_eq_Ioo] at hφr
  exact ⟨(a + b) / 2 - r, (a + b) / 2 + r, by linarith [hr.2], by linarith [hr.1],
    by linarith [hr.2], hφr⟩

private lemma integral_deriv_mul_eq_neg_integral_mul_deriv_Ioo {a b : ℝ} (hab : a < b)
    {ψ G G' : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Set.Ioo a b)
    (hGc : ContinuousOn G (Set.Ioo a b)) (hG'c : ContinuousOn G' (Set.Ioo a b))
    (hGderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt G (G' s) s) :
    ∫ s : ℝ, deriv ψ s * G s = -∫ s : ℝ, ψ s * G' s := by
  obtain ⟨c, d, hac, hcd, hdb, hψcd⟩ := exists_Ioo_subset_of_tsupport_subset_Ioo hab hψs
  have hψ0 : ∀ s, s ∉ Set.Ioo c d → ψ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψcd h)
  have hψ'0 : ∀ s, s ∉ Set.Ioo c d → deriv ψ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψcd (tsupport_deriv_subset h))
  have hIcc_sub : Set.Icc c d ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hac hdb
  have h1 : ContinuousOn (fun s ↦ deriv ψ s * G s) (Set.Icc c d) :=
    (hψ.continuous_deriv (by simp)).continuousOn.mul (hGc.mono hIcc_sub)
  have h2 : ContinuousOn (fun s ↦ ψ s * G' s) (Set.Icc c d) :=
    hψ.continuous.continuousOn.mul (hG'c.mono hIcc_sub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ ψ s * G s)
    (fun s hs ↦ by
      rw [Set.uIcc_of_le hcd.le] at hs
      exact ((hψ.differentiable (by simp) s).hasDerivAt).mul (hGderiv s (hIcc_sub hs)))
    ((h1.add h2).intervalIntegrable_of_Icc hcd.le)
  simp only [Pi.add_apply] at hftc
  rw [intervalIntegral.integral_add (h1.intervalIntegrable_of_Icc hcd.le)
      (h2.intervalIntegrable_of_Icc hcd.le),
    hψ0 d (by simp), hψ0 c (by simp), zero_mul, zero_mul, sub_zero] at hftc
  have hL : ∫ s : ℝ, deriv ψ s * G s = ∫ s in c..d, deriv ψ s * G s := by
    rw [intervalIntegral.integral_of_le hcd.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun s hs ↦ by simp [hψ'0 s fun h ↦ hs ⟨h.1, h.2.le⟩]
  have hR : ∫ s : ℝ, ψ s * G' s = ∫ s in c..d, ψ s * G' s := by
    rw [intervalIntegral.integral_of_le hcd.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun s hs ↦ by simp [hψ0 s fun h ↦ hs ⟨h.1, h.2.le⟩]
  rw [hL, hR, eq_neg_of_add_eq_zero_left hftc]

private lemma integral_deriv_mul_rpow_mul_deriv_sphericalAverage_zero {N : ℕ} (hN : 0 < N)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀ \ {0}))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Set.Ioo r₀ R₀) :
    ∫ s : ℝ, deriv φ s * (s ^ (N - 1) * deriv (sphericalAverage u 0) s) =
      -∫ s : ℝ, φ s * (s ^ (N - 1) * sphericalAverage (Δ u) 0 s) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hN)
  obtain ⟨c, d, hr₀c, hcd, hdR₀, hφcd⟩ := exists_Ioo_subset_of_tsupport_subset_Ioo hr₀R₀ hφs
  have hc0 : 0 < c := hr₀.trans hr₀c
  have hφ0 : ∀ s, s ∉ Set.Ioo c d → φ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hφcd h)
  let Ω : Opens (EuclideanSpace ℝ (Fin N)) :=
    ⟨Metric.ball 0 R₀ \ Metric.closedBall 0 r₀, isOpen_ball.sdiff isClosed_closedBall⟩
  have hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.ball 0 R₀ \ {0} := fun x hx ↦
    ⟨hx.1, fun h0 ↦ hx.2 (by rw [h0]; exact mem_closedBall_self hr₀.le)⟩
  have huΩ : ContDiffOn ℝ 2 u Ω := hu.mono hΩsub
  let χfun : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ ‖x‖
  have hχcd : ContDiff ℝ ∞ χfun := by
    rw [contDiff_iff_contDiffAt]; intro x
    rcases eq_or_ne x 0 with rfl | hx
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin N)) hc0] with y hy
      exact hφ0 ‖y‖ fun h ↦ (mem_ball_zero_iff.mp hy).not_ge h.1.le
    · exact hφ.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have hχ_supp : tsupport χfun ⊆ Metric.closedBall 0 d \ Metric.ball 0 c := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_closedBall.sdiff isOpen_ball)
    by_contra hnot
    exact hx (hφ0 ‖x‖ fun hmem ↦ hnot ⟨mem_closedBall_zero_iff.mpr hmem.2.le,
      fun hball ↦ (mem_ball_zero_iff.mp hball).not_ge hmem.1.le⟩)
  have hχ_compact : HasCompactSupport χfun :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) d).diff isOpen_ball).of_isClosed_subset
      (isClosed_tsupport _) hχ_supp
  have hχΩ : tsupport χfun ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    hχ_supp.trans fun x hx ↦
      ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx.1).trans_lt hdR₀),
        fun hcl ↦ hx.2 (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hcl).trans_lt hr₀c))⟩
  let χ : 𝓓(Ω, ℝ) := ⟨χfun, hχcd, hχ_compact, hχΩ⟩
  have hχcoe : (χ : EuclideanSpace ℝ (Fin N) → ℝ) = χfun := rfl
  have hgreen := huΩ.integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) χ
  have hΔχ_int : Integrable (fun x ↦ Δ (χ : EuclideanSpace ℝ (Fin N) → ℝ) x • u x) volume :=
    (((χ.contDiff.of_le (by simp)).continuous_laplacian.continuousOn.smul
      huΩ.continuousOn).continuous_of_tsupport_subset Ω.isOpen
      ((tsupport_smul_subset_left _ _).trans
        ((tsupport_laplacian_subset _).trans χ.tsupport_subset))).integrable_of_hasCompactSupport
      χ.hasCompactSupport.laplacian.smul_right
  have hχΔ_int : Integrable (fun x ↦ (χ : EuclideanSpace ℝ (Fin N) → ℝ) x • Δ u x) volume :=
    ((χ.contDiff.continuous.continuousOn.smul
      (huΩ.continuousOn_laplacian Ω.isOpen)).continuous_of_tsupport_subset Ω.isOpen
      ((tsupport_smul_subset_left _ _).trans χ.tsupport_subset)).integrable_of_hasCompactSupport
      χ.hasCompactSupport.smul_right
  let η : ℝ → ℝ := fun s ↦ s ^ (N - 1) * deriv φ s
  have hη : ContDiff ℝ ∞ η := (contDiff_id.pow (N - 1)).mul (contDiff_infty_iff_deriv.mp hφ).2
  have hηs : tsupport η ⊆ Set.Ioo r₀ R₀ :=
    tsupport_mul_subset_right.trans (tsupport_deriv_subset.trans hφs)
  have hη'0 : ∀ s, s ∉ Set.Ioo c d → deriv η s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦
      hs (hφcd (tsupport_deriv_subset (tsupport_mul_subset_right (tsupport_deriv_subset h))))
  have hη_deriv : ∀ {s : ℝ}, 0 < s →
      deriv η s = s ^ (N - 1) * (deriv (deriv φ) s + ((N : ℝ) - 1) * deriv φ s / s) := by
    intro s hs
    have hdφ : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
      ((contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp) s).hasDerivAt
    have hpow := hasDerivAt_pow (N - 1) s
    rw [show deriv η s = ((N - 1 : ℕ) : ℝ) * s ^ (N - 1 - 1) * deriv φ s +
        s ^ (N - 1) * deriv (deriv φ) s from (hpow.mul hdφ).deriv]
    rcases Nat.eq_or_lt_of_le hN with rfl | hN2
    · norm_num
    · rw [show s ^ (N - 1) = s ^ (N - 1 - 1) * s by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hN2)],
        Nat.cast_sub hN, Nat.cast_one]
      field_simp [hs.ne']; ring
  have hnorm : ∀ {s : ℝ}, 0 < s →
      ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin N))‖ = s := fun hs θ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.le]
  have havg0 : ∀ (w : EuclideanSpace ℝ (Fin N) → ℝ) (s : ℝ),
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        w (s • (θ : EuclideanSpace ℝ (Fin N)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere =
        sphereSurfaceArea N * sphericalAverage w 0 s := fun w s ↦ by
    simpa [zero_add] using (sphereSurfaceArea_mul_sphericalAverage w 0 s).symm
  have hLpolar :
      ∫ x, Δ (χ : EuclideanSpace ℝ (Fin N) → ℝ) x • u x ∂volume =
        sphereSurfaceArea N * ∫ s : ℝ, deriv η s * sphericalAverage u 0 s := by
    rw [integral_eq_integral_Ioi_integral_toSphere _ hΔχ_int, finrank_euclideanSpace_fin,
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun s ↦ deriv η s * (sphereSurfaceArea N * sphericalAverage u 0 s))
        fun s hs ↦ by
          have hs0 : 0 < s := hs
          have hΔs : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
              Δ (χ : EuclideanSpace ℝ (Fin N) → ℝ) (s • (θ : EuclideanSpace ℝ (Fin N))) =
                deriv (deriv φ) s + ((N : ℝ) - 1) * deriv φ s / s := fun θ ↦ by
            have hne : s • (θ : EuclideanSpace ℝ (Fin N)) ≠ 0 := fun h0 ↦ by
              have := hnorm hs0 θ; rw [h0, norm_zero] at this; linarith
            rw [hχcoe, (hφ.contDiffAt.of_le (by simp)).laplacian_comp_norm hne, hnorm hs0,
              finrank_euclideanSpace_fin]
          simp_rw [smul_eq_mul, hΔs, MeasureTheory.integral_const_mul, havg0 u s,
            ← mul_assoc, ← hη_deriv hs0],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        simp [hη'0 s fun h ↦ hs (hc0.trans h.1)] ]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
  have hRpolar :
      ∫ x, (χ : EuclideanSpace ℝ (Fin N) → ℝ) x • Δ u x ∂volume =
        sphereSurfaceArea N * ∫ s : ℝ, φ s * (s ^ (N - 1) * sphericalAverage (Δ u) 0 s) := by
    rw [integral_eq_integral_Ioi_integral_toSphere _ hχΔ_int, finrank_euclideanSpace_fin,
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun s ↦ sphereSurfaceArea N * (φ s * (s ^ (N - 1) * sphericalAverage (Δ u) 0 s)))
        fun s hs ↦ by
          have hs0 : 0 < s := hs
          have hχ_app : ∀ y, (χ : EuclideanSpace ℝ (Fin N) → ℝ) y = φ ‖y‖ := fun _ ↦ rfl
          simp_rw [smul_eq_mul, hχ_app, hnorm hs0,
            MeasureTheory.integral_const_mul, havg0 (Δ u) s]; ring,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        simp [hφ0 s fun h ↦ hs (hc0.trans h.1)],
      MeasureTheory.integral_const_mul]
  rw [hLpolar, hRpolar] at hgreen
  have hgreen' := mul_left_cancel₀ (sphereSurfaceArea_pos hN).ne' hgreen
  have hu1 := hu.of_le one_le_two
  have hibp := integral_deriv_mul_eq_neg_integral_mul_deriv_Ioo hr₀R₀ hη hηs
    ((continuousOn_sphericalAverage hu.continuousOn).mono (Set.Ioo_subset_Ioo hr₀.le le_rfl))
    ((continuousOn_deriv_sphericalAverage hu1).mono (Set.Ioo_subset_Ioo hr₀.le le_rfl))
    fun s hs ↦ (hasDerivAt_sphericalAverage hu1 ⟨hr₀.trans hs.1, hs.2⟩).congr_deriv
      (deriv_sphericalAverage hu1 ⟨hr₀.trans hs.1, hs.2⟩).symm
  have hLHS : ∫ s : ℝ, deriv φ s * (s ^ (N - 1) * deriv (sphericalAverage u 0) s) =
      ∫ s : ℝ, η s * deriv (sphericalAverage u 0) s :=
    integral_congr_ae (ae_of_all _ fun s ↦ by simp [η]; ring)
  rw [hLHS, ← neg_eq_iff_eq_neg.mpr hibp, hgreen']

private lemma hasDerivAt_rpow_mul_deriv_sphericalAverage_zero {N : ℕ} {R₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀ \ {0}))
    {r : ℝ} (hr : r ∈ Set.Ioo 0 R₀) :
    HasDerivAt (fun s ↦ s ^ (N - 1) * deriv (sphericalAverage u 0) s)
      (r ^ (N - 1) * sphericalAverage (Δ u) 0 r) r := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hzero : (fun s ↦ s ^ (0 - 1) * deriv (sphericalAverage u 0) s) = fun _ ↦ 0 := by
      funext s; simp [funext (sphericalAverage_eq_zero_of_fin_zero u 0)]
    rw [hzero, sphericalAverage_eq_zero_of_fin_zero (Δ u) 0 r, mul_zero]
    exact hasDerivAt_const r 0
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr.1
  have hr₀r : r₀ < r := half_lt_self hr.1
  have hr₀R₀ : r₀ < R₀ := hr₀r.trans hr.2
  let G : ℝ → ℝ := fun s ↦ s ^ (N - 1) * deriv (sphericalAverage u 0) s
  let h : ℝ → ℝ := fun s ↦ s ^ (N - 1) * sphericalAverage (Δ u) 0 s
  have hOpen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R₀ \ {0}) :=
    isOpen_ball.sdiff isClosed_singleton
  have hGc : ContinuousOn G (Set.Ioo r₀ R₀) :=
    ((continuous_pow (N - 1)).continuousOn.mul
      (continuousOn_deriv_sphericalAverage (hu.of_le one_le_two))).mono
        (Set.Ioo_subset_Ioo hr₀.le le_rfl)
  have hhc : ContinuousOn h (Set.Ioo r₀ R₀) :=
    ((continuous_pow (N - 1)).continuousOn.mul
      (continuousOn_sphericalAverage (hu.continuousOn_laplacian hOpen))).mono
        (Set.Ioo_subset_Ioo hr₀.le le_rfl)
  let a : ℝ := (r₀ + R₀) / 2
  have ha_mem : a ∈ Set.Ioo r₀ R₀ :=
    show (r₀ + R₀) / 2 ∈ Set.Ioo r₀ R₀ from ⟨by linarith, by linarith⟩
  let H : ℝ → ℝ := fun s ↦ ∫ t in a..s, h t
  have hH_deriv : ∀ s ∈ Set.Ioo r₀ R₀, HasDerivAt H (h s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      (hhc.mono (Set.ordConnected_Ioo.uIcc_subset ha_mem hs)).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hhc s hs)
      ((hhc s hs).continuousAt (isOpen_Ioo.mem_nhds hs))
  have hHc : ContinuousOn H (Set.Ioo r₀ R₀) := fun s hs ↦
    (hH_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc⟩ :=
    (hGc.sub hHc).exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero fun φ hφ hφs ↦ by
      have hφ'c : HasCompactSupport (deriv φ) :=
        (isCompact_Icc (a := r₀) (b := R₀)).of_isClosed_subset (isClosed_tsupport _)
          (tsupport_deriv_subset.trans (hφs.trans Set.Ioo_subset_Icc_self))
      have hiG : Integrable (fun s ↦ deriv φ s * G s) :=
        (((hφ.continuous_deriv (by simp)).continuousOn.mul hGc).continuous_of_tsupport_subset
          isOpen_Ioo ((tsupport_mul_subset_left).trans
            (tsupport_deriv_subset.trans hφs))).integrable_of_hasCompactSupport hφ'c.mul_right
      have hiH : Integrable (fun s ↦ deriv φ s * H s) :=
        (((hφ.continuous_deriv (by simp)).continuousOn.mul hHc).continuous_of_tsupport_subset
          isOpen_Ioo ((tsupport_mul_subset_left).trans
            (tsupport_deriv_subset.trans hφs))).integrable_of_hasCompactSupport hφ'c.mul_right
      have hibpH := integral_deriv_mul_eq_neg_integral_mul_deriv_Ioo hr₀R₀ hφ hφs hHc hhc hH_deriv
      simp_rw [smul_eq_mul, Pi.sub_apply, mul_sub]
      rw [integral_sub hiG hiH,
        integral_deriv_mul_rpow_mul_deriv_sphericalAverage_zero hNpos hr₀ hr₀R₀ hu hφ hφs,
        hibpH, sub_self]
  have hrIoo : r ∈ Set.Ioo r₀ R₀ := ⟨hr₀r, hr.2⟩
  have heq : G =ᶠ[𝓝 r] fun s ↦ H s + c := by
    filter_upwards [isOpen_Ioo.mem_nhds hrIoo] with s hs
    exact sub_eq_iff_eq_add'.mp (hc hs)
  exact ((hH_deriv r hrIoo).add_const c).congr_of_eventuallyEq heq

/-- Radial Laplacian ODE (`HasDerivAt` form): for `u` of class `C²` on `Metric.ball x₀ R₀ \ {x₀}`
and `r ∈ Set.Ioo 0 R₀`, `s ↦ s ^ (N - 1) * deriv (sphericalAverage u x₀) s` has derivative
`r ^ (N - 1) * sphericalAverage (Δ u) x₀ r` at `r`. -/
theorem hasDerivAt_rpow_mul_deriv_sphericalAverage {N : ℕ} {R₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball x₀ R₀ \ {x₀})) {r : ℝ} (hr : r ∈ Set.Ioo 0 R₀) :
    HasDerivAt (fun s ↦ s ^ (N - 1) * deriv (sphericalAverage u x₀) s)
      (r ^ (N - 1) * sphericalAverage (Δ u) x₀ r) r := by
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u (x₀ + y)
  have hv : ContDiffOn ℝ 2 v (Metric.ball 0 R₀ \ {0}) :=
    hu.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hy ↦ add_mem_ball_sdiff_center hy
  have havg : sphericalAverage u x₀ = sphericalAverage v 0 :=
    funext (sphericalAverage_eq_zero_center u x₀)
  have hΔv : Δ v = fun y ↦ Δ u (x₀ + y) := by
    have hv' : v = fun y ↦ u (y + x₀) := funext fun y ↦ by simp [v, add_comm]
    rw [hv', TauCeti.laplacian_comp_add_right u x₀]
    funext y; rw [add_comm]
  rw [havg, sphericalAverage_eq_zero_center (Δ u) x₀ r, ← hΔv]
  exact hasDerivAt_rpow_mul_deriv_sphericalAverage_zero hv hr

/-- Radial Laplacian ODE (`deriv` form): for `u` of class `C²` on `Metric.ball x₀ R₀ \ {x₀}` and
`r ∈ Set.Ioo 0 R₀`, `deriv (fun s ↦ s ^ (N - 1) * deriv (sphericalAverage u x₀) s) r` equals
`r ^ (N - 1) * sphericalAverage (Δ u) x₀ r`. -/
theorem deriv_rpow_mul_deriv_sphericalAverage {N : ℕ} {R₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball x₀ R₀ \ {x₀})) {r : ℝ} (hr : r ∈ Set.Ioo 0 R₀) :
    deriv (fun s ↦ s ^ (N - 1) * deriv (sphericalAverage u x₀) s) r =
      r ^ (N - 1) * sphericalAverage (Δ u) x₀ r :=
  (hasDerivAt_rpow_mul_deriv_sphericalAverage hu hr).deriv

/-- Integrated radial Laplacian ODE on `[r₀, r] ⊆ (0, R₀)`:
`r ^ (N - 1) * deriv (sphericalAverage u x₀) r - r₀ ^ (N - 1) * deriv (sphericalAverage u x₀) r₀`
equals `∫ s in r₀..r, s ^ (N - 1) * sphericalAverage (Δ u) x₀ s`. -/
theorem rpow_mul_deriv_sphericalAverage_sub_eq_intervalIntegral {N : ℕ} {r₀ r R₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r) (hrR₀ : r < R₀)
    (hu : ContDiffOn ℝ 2 u (Metric.ball x₀ R₀ \ {x₀})) :
    r ^ (N - 1) * deriv (sphericalAverage u x₀) r -
        r₀ ^ (N - 1) * deriv (sphericalAverage u x₀) r₀ =
      ∫ s in r₀..r, s ^ (N - 1) * sphericalAverage (Δ u) x₀ s := by
  have hOpen : IsOpen (Metric.ball x₀ R₀ \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  have hcont : ContinuousOn (fun s ↦ s ^ (N - 1) * sphericalAverage (Δ u) x₀ s)
      (Set.uIcc r₀ r) := by
    rw [Set.uIcc_of_le hr₀r]
    exact ((continuous_pow (N - 1)).continuousOn.mul
      (continuousOn_sphericalAverage (hu.continuousOn_laplacian hOpen))).mono
        (Set.Icc_subset_Ioo hr₀ hrR₀)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ s ^ (N - 1) * deriv (sphericalAverage u x₀) s)
    (fun s hs ↦ ?_) hcont.intervalIntegrable).symm
  rw [Set.uIcc_of_le hr₀r] at hs
  exact hasDerivAt_rpow_mul_deriv_sphericalAverage hu ⟨hr₀.trans_le hs.1, hs.2.trans_lt hrR₀⟩

/-- Annular Green flux identity: for `u` of class `C²` on `Metric.ball x₀ R₀ \ {x₀}` and
`0 < r₀ ≤ r < R₀`,
`r ^ (N - 1) * deriv (sphericalAverage u x₀) r - r₀ ^ (N - 1) * deriv (sphericalAverage u x₀) r₀`
equals `(sphereSurfaceArea N)⁻¹ * ∫ y in Metric.ball x₀ r \ Metric.closedBall x₀ r₀, Δ u y`. -/
theorem rpow_mul_deriv_sphericalAverage_sub_eq_setIntegral {N : ℕ} {r₀ r R₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r) (hrR₀ : r < R₀)
    (hu : ContDiffOn ℝ 2 u (Metric.ball x₀ R₀ \ {x₀})) :
    r ^ (N - 1) * deriv (sphericalAverage u x₀) r -
        r₀ ^ (N - 1) * deriv (sphericalAverage u x₀) r₀ =
      (sphereSurfaceArea N)⁻¹ *
        ∫ y in Metric.ball x₀ r \ Metric.closedBall x₀ r₀, Δ u y := by
  have hOpen : IsOpen (Metric.ball x₀ R₀ \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  rw [rpow_mul_deriv_sphericalAverage_sub_eq_intervalIntegral hr₀ hr₀r hrR₀ hu,
    setIntegral_ball_sdiff_closedBall_eq_intervalIntegral_sphericalAverage hr₀ hr₀r hrR₀
      (hu.continuousOn_laplacian hOpen)]
  rcases eq_or_ne N 0 with rfl | hN
  · simp [sphericalAverage_eq_zero_of_fin_zero]
  · have hS : sphereSurfaceArea N ≠ 0 := (sphereSurfaceArea_pos (Nat.pos_of_ne_zero hN)).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hS, one_mul]

/-- Concrete radial benchmark: in positive dimension `0 < N`, the quadratic function
`x ↦ ‖x - x₀‖ ^ 2` has spherical average `r ^ 2` for every `r : ℝ`. -/
theorem sphericalAverage_norm_sub_sq {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    sphericalAverage (fun x ↦ ‖x - x₀‖ ^ 2) x₀ r = r ^ 2 := by
  rw [sphericalAverage_congr (v := fun _ ↦ r ^ 2) fun θ ↦ by
    rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs,
      sq_abs], sphericalAverage_const hN (r ^ 2) x₀ r]

/-- Concrete radial ODE benchmark: for `0 < N` and `0 < r`, the radial Laplacian operator applied
to `x ↦ ‖x - x₀‖ ^ 2` evaluates to `2 * N * r ^ (N - 1)`. -/
theorem deriv_rpow_mul_deriv_sphericalAverage_norm_sub_sq {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    deriv (fun s ↦ s ^ (N - 1) * deriv (sphericalAverage (fun x ↦ ‖x - x₀‖ ^ 2) x₀) s) r =
      2 * (N : ℝ) * r ^ (N - 1) := by
  have hcd : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2)
      (Metric.ball x₀ (r + 1) \ {x₀}) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffOn
  rw [deriv_rpow_mul_deriv_sphericalAverage hcd ⟨hr, by linarith⟩]
  have hΔ : Δ (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) = fun _ ↦ 2 * (N : ℝ) := by
    have hshift : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - x₀‖ ^ 2) =
        fun x ↦ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) (x + -x₀) :=
      funext fun x ↦ by simp [sub_eq_add_neg]
    rw [hshift, TauCeti.laplacian_comp_add_right (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) (-x₀)]
    funext x; rw [laplacian_norm_sq, finrank_euclideanSpace_fin]
  rw [hΔ, sphericalAverage_const hN (2 * (N : ℝ)) x₀ r]; ring

end RadialODE

end EuclideanSpace

end
