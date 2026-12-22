module

public import PaperLib.Geometry.Sphere.Slerp

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Total Differential Calculus of Spherical Linear Interpolation

Given moving unit-sphere endpoints `a, b : ℝ → Metric.sphere (0 : E) 1` and a time-varying
interpolation parameter `lam : ℝ → ℝ` in a real inner product space `E`, this module defines the
total SLERP derivative operator `Metric.slerpDeriv`, evaluates its diagonal, fixed-endpoint,
boundary (`lam = 0, 1`), and midpoint (`lam = 1 / 2`) specializations, proves tangency to the unit
sphere along `Metric.slerp`, and establishes the total chain rule `Metric.hasDerivAt_slerp` across
both the separated regime `a t₀ ≠ b t₀` and the coalescing regime `a t₀ = b t₀` (away from the
antipodal locus `a t₀ = -b t₀`). Concrete positive and hypothesis-sharpness benchmarks on
`EuclideanSpace ℝ (Fin 3)` conclude the module.

## Main declarations

* `Metric.slerpDeriv`: total derivative operator for `Metric.slerp` along ambient endpoint
  velocities `u, v : E` and parameter speed `mu : ℝ`, with `Metric.slerpDeriv_def`,
  `Metric.slerpDeriv_of_eq_neg`, `Metric.slerpDeriv_self`, and `Metric.slerpDeriv_of_ne_of_ne_neg`.
* `Metric.slerpDeriv_fixed_endpoints`, `Metric.slerpDeriv_zero_left`,
  `Metric.slerpDeriv_one_right`, `Metric.slerpDeriv_half`: explicit formulas for fixed endpoints,
  endpoint velocities via `Metric.sphereLog`, and the half-angle midpoint variation.
* `Metric.inner_slerp_slerpDeriv_eq_zero`, `Metric.slerpDeriv_mem_sphereTangentSpace`: tangency of
  `Metric.slerpDeriv` to `Metric.sphere (0 : E) 1` at `Metric.slerp a b lam` whenever `u` and `v`
  are tangent at `a` and `b`.
* `Metric.hasDerivAt_slerp`, `Metric.hasDerivAt_slerp_const`,
  `Metric.hasDerivAt_slerp_const_zero`, `Metric.hasDerivAt_slerp_const_one`: total chain rule for
  `(slerp (a t) (b t) (lam t) : E)` (covering both `a t₀ ≠ b t₀` and `a t₀ = b t₀`) and its
  fixed-endpoint specializations.
* `Metric.slerpDeriv_euclideanFinThree_oblique_mem_sphereTangentSpace`,
  `Metric.inner_slerp_slerpDeriv_euclideanFinThree_radial_ne_zero`: concrete `ℝ³` oblique
  moving-endpoint tangency witness and radial non-tangency sharpness counterexample.

## References

* Shingyu Leung, *Analytic First Derivatives of SIDER Interpolation*, arXiv:2606.13998 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Metric

/-! ### Total Derivative Operator (`slerpDeriv`) and Specializations -/

section SlerpDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Total derivative operator of `Metric.slerp` at `(a, b, lam)` along ambient endpoint velocities
`u, v : E` and parameter speed `mu : ℝ`. Returns `0` when `a = -b`, `(1 - lam) • u + lam • v` when
`a = b`, and the exact trigonometric sensitivity sum otherwise. -/
noncomputable def slerpDeriv (a b : sphere (0 : E) 1) (lam : ℝ) (u v : E) (mu : ℝ) : E :=
  @ite _ (a = -b) (Classical.propDecidable _) 0
    (@ite _ (a = b) (Classical.propDecidable _) ((1 - lam) • u + lam • v)
      (let θ := Real.arccos ⟪(a : E), (b : E)⟫
      let s := Real.sin θ
      let α := Real.sin ((1 - lam) * θ) / s
      let β := Real.sin (lam * θ) / s
      let αLam := -(θ * Real.cos ((1 - lam) * θ) / s)
      let βLam := θ * Real.cos (lam * θ) / s
      let αTheta :=
        ((1 - lam) * Real.cos ((1 - lam) * θ) * s - Real.sin ((1 - lam) * θ) * Real.cos θ) /
          s ^ 2
      let βTheta := (lam * Real.cos (lam * θ) * s - Real.sin (lam * θ) * Real.cos θ) / s ^ 2
      let θDot := -(⟪u, (b : E)⟫ + ⟪(a : E), v⟫) / s
      α • u + β • v + (αLam * mu + αTheta * θDot) • (a : E) +
        (βLam * mu + βTheta * θDot) • (b : E)))

/-- Definitional unfolding of `Metric.slerpDeriv`. -/
theorem slerpDeriv_def (a b : sphere (0 : E) 1) (lam : ℝ) (u v : E) (mu : ℝ) :
    slerpDeriv a b lam u v mu =
      @ite _ (a = -b) (Classical.propDecidable _) 0
        (@ite _ (a = b) (Classical.propDecidable _) ((1 - lam) • u + lam • v)
          (let θ := Real.arccos ⟪(a : E), (b : E)⟫
          let s := Real.sin θ
          let α := Real.sin ((1 - lam) * θ) / s
          let β := Real.sin (lam * θ) / s
          let αLam := -(θ * Real.cos ((1 - lam) * θ) / s)
          let βLam := θ * Real.cos (lam * θ) / s
          let αTheta :=
            ((1 - lam) * Real.cos ((1 - lam) * θ) * s - Real.sin ((1 - lam) * θ) * Real.cos θ) /
              s ^ 2
          let βTheta := (lam * Real.cos (lam * θ) * s - Real.sin (lam * θ) * Real.cos θ) / s ^ 2
          let θDot := -(⟪u, (b : E)⟫ + ⟪(a : E), v⟫) / s
          α • u + β • v + (αLam * mu + αTheta * θDot) • (a : E) +
            (βLam * mu + βTheta * θDot) • (b : E))) :=
  (rfl)

/-- At antipodal endpoints `a = -b`, `slerpDeriv` evaluates to `0`. -/
theorem slerpDeriv_of_eq_neg {a b : sphere (0 : E) 1} (hab : a = -b) (lam : ℝ) (u v : E)
    (mu : ℝ) :
    slerpDeriv a b lam u v mu = 0 := by
  rw [slerpDeriv_def, ite_eq_left hab]

/-- At coalescing endpoints `a = b`, `slerpDeriv a a lam u v mu` equals
`(1 - lam) • u + lam • v`. -/
@[simp, grind =]
theorem slerpDeriv_self (a : sphere (0 : E) 1) (lam : ℝ) (u v : E) (mu : ℝ) :
    slerpDeriv a a lam u v mu = (1 - lam) • u + lam • v := by
  rw [slerpDeriv_def, ite_eq_right (unitSphere_ne_neg_self a), ite_eq_left rfl]

/-- Explicit trigonometric unfolding of `slerpDeriv a b lam u v mu` when `a ≠ b` and `a ≠ -b`. -/
theorem slerpDeriv_of_ne_of_ne_neg {a b : sphere (0 : E) 1} (hne : a ≠ b) (hneg : a ≠ -b)
    (lam : ℝ) (u v : E) (mu : ℝ) :
    slerpDeriv a b lam u v mu =
      let θ := Real.arccos ⟪(a : E), (b : E)⟫
      let s := Real.sin θ
      let α := Real.sin ((1 - lam) * θ) / s
      let β := Real.sin (lam * θ) / s
      let αLam := -(θ * Real.cos ((1 - lam) * θ) / s)
      let βLam := θ * Real.cos (lam * θ) / s
      let αTheta :=
        ((1 - lam) * Real.cos ((1 - lam) * θ) * s - Real.sin ((1 - lam) * θ) * Real.cos θ) / s ^ 2
      let βTheta := (lam * Real.cos (lam * θ) * s - Real.sin (lam * θ) * Real.cos θ) / s ^ 2
      let θDot := -(⟪u, (b : E)⟫ + ⟪(a : E), v⟫) / s
      α • u + β • v + (αLam * mu + αTheta * θDot) • (a : E) +
        (βLam * mu + βTheta * θDot) • (b : E) := by
  rw [slerpDeriv_def, ite_eq_right hneg, ite_eq_right hne]

/-- Fixed-endpoint directional velocity (`u = 0`, `v = 0`, `mu = 1`) for `a ≠ -b`. -/
theorem slerpDeriv_fixed_endpoints {a b : sphere (0 : E) 1} (hneg : a ≠ -b) (lam : ℝ) :
    slerpDeriv a b lam 0 0 1 =
      -(Real.cos ((1 - lam) * Real.arccos ⟪(a : E), (b : E)⟫) /
          Real.sinc (Real.arccos ⟪(a : E), (b : E)⟫)) • (a : E) +
        (Real.cos (lam * Real.arccos ⟪(a : E), (b : E)⟫) /
          Real.sinc (Real.arccos ⟪(a : E), (b : E)⟫)) • (b : E) := by
  rcases eq_or_ne a b with rfl | hne
  · simp only [slerpDeriv_self, smul_zero, add_zero, (arccos_inner_eq_zero_iff a a).2 rfl,
      mul_zero, Real.cos_zero, Real.sinc_zero, div_one, neg_one_smul, one_smul, neg_add_cancel]
  · set θ := Real.arccos ⟪(a : E), (b : E)⟫
    have hθ : θ ≠ 0 := mt (arccos_inner_eq_zero_iff a b).1 hne
    have hs : Real.sin θ ≠ 0 := (sin_arccos_inner_pos_of_ne_of_ne_neg hne hneg).ne'
    rw [slerpDeriv_of_ne_of_ne_neg hne hneg]
    dsimp only
    simp only [smul_zero, add_zero, inner_zero_left, inner_zero_right, neg_zero, zero_div,
      mul_zero, mul_one, zero_add]
    change (-(θ * Real.cos ((1 - lam) * θ) / Real.sin θ)) • (a : E) +
        (θ * Real.cos (lam * θ) / Real.sin θ) • (b : E) =
      -(Real.cos ((1 - lam) * θ) / Real.sinc θ) • (a : E) +
        (Real.cos (lam * θ) / Real.sinc θ) • (b : E)
    congr 2
    · rw [Real.sinc_of_ne_zero hθ]
      field_simp [hθ, hs]
    · rw [Real.sinc_of_ne_zero hθ]
      field_simp [hθ, hs]

/-- At `lam = 0`, `slerpDeriv a b 0 u v mu` equals `u + mu • sphereLog a b` whenever `a ≠ -b`. -/
theorem slerpDeriv_zero_left {a b : sphere (0 : E) 1} (hneg : a ≠ -b) (u v : E) (mu : ℝ) :
    slerpDeriv a b 0 u v mu = u + mu • sphereLog a b := by
  rcases eq_or_ne a b with rfl | hne
  · simp only [slerpDeriv_self, sub_zero, one_smul, zero_smul, add_zero, sphereLog_self, smul_zero]
  · set θ := Real.arccos ⟪(a : E), (b : E)⟫
    have hs : Real.sin θ ≠ 0 := (sin_arccos_inner_pos_of_ne_of_ne_neg hne hneg).ne'
    have hcos : Real.cos θ = ⟪(a : E), (b : E)⟫ :=
      Real.cos_arccos (inner_unitSphere_mem_Icc a b).1 (inner_unitSphere_mem_Icc a b).2
    rw [slerpDeriv_of_ne_of_ne_neg hne hneg, sphereLog_of_ne_of_ne_neg hne hneg]
    dsimp only
    have hα : Real.sin ((1 - 0) * θ) / Real.sin θ = 1 := by simp [div_self hs]
    have hβ : Real.sin (0 * θ) / Real.sin θ = 0 := by simp
    have hαT : ((1 - 0) * Real.cos ((1 - 0) * θ) * Real.sin θ -
        Real.sin ((1 - 0) * θ) * Real.cos θ) / Real.sin θ ^ 2 = 0 := by
      simp only [sub_zero, one_mul]
      ring
    have hβT : (0 * Real.cos (0 * θ) * Real.sin θ - Real.sin (0 * θ) * Real.cos θ) /
        Real.sin θ ^ 2 = 0 := by simp
    rw [hα, hβ, hαT, hβT]
    simp only [one_smul, zero_smul, add_zero, zero_mul, sub_zero, one_mul, Real.cos_zero, mul_one]
    change u + (-(θ * Real.cos θ / Real.sin θ) * mu) • (a : E) +
        (θ / Real.sin θ * mu) • (b : E) =
      u + mu • ((θ / Real.sin θ) • ((b : E) - ⟪(a : E), (b : E)⟫ • (a : E)))
    rw [hcos]
    module

/-- At `lam = 1`, `slerpDeriv a b 1 u v mu` equals `v - mu • sphereLog b a` whenever `a ≠ -b`. -/
theorem slerpDeriv_one_right {a b : sphere (0 : E) 1} (hneg : a ≠ -b) (u v : E) (mu : ℝ) :
    slerpDeriv a b 1 u v mu = v - mu • sphereLog b a := by
  have hba_neg : b ≠ -a := fun h ↦ hneg (by rw [h, neg_neg])
  rcases eq_or_ne a b with rfl | hne
  · simp only [slerpDeriv_self, sub_self, zero_smul, one_smul, zero_add, sphereLog_self, smul_zero,
      sub_zero]
  · have hba_ne : b ≠ a := hne.symm
    set θ := Real.arccos ⟪(a : E), (b : E)⟫
    have hθ_symm : Real.arccos ⟪(b : E), (a : E)⟫ = θ := by
      simp only [θ, real_inner_comm (b : E) (a : E)]
    have hs : Real.sin θ ≠ 0 := (sin_arccos_inner_pos_of_ne_of_ne_neg hne hneg).ne'
    have hcos : Real.cos θ = ⟪(b : E), (a : E)⟫ := by
      rw [real_inner_comm]
      exact Real.cos_arccos (inner_unitSphere_mem_Icc a b).1 (inner_unitSphere_mem_Icc a b).2
    rw [slerpDeriv_of_ne_of_ne_neg hne hneg, sphereLog_of_ne_of_ne_neg hba_ne hba_neg, hθ_symm]
    dsimp only
    have hα : Real.sin ((1 - 1) * θ) / Real.sin θ = 0 := by simp
    have hβ : Real.sin (1 * θ) / Real.sin θ = 1 := by simp [div_self hs]
    have hαT : ((1 - 1) * Real.cos ((1 - 1) * θ) * Real.sin θ -
        Real.sin ((1 - 1) * θ) * Real.cos θ) / Real.sin θ ^ 2 = 0 := by simp
    have hβT : (1 * Real.cos (1 * θ) * Real.sin θ - Real.sin (1 * θ) * Real.cos θ) /
        Real.sin θ ^ 2 = 0 := by
      simp only [one_mul]
      ring
    rw [hα, hβ, hαT, hβT]
    simp only [zero_smul, one_smul, zero_add, sub_self, zero_mul, add_zero, Real.cos_zero, mul_one,
      ← hcos]
    module

/-- Midpoint variation formula at `lam = 1 / 2` and `mu = 1` for `a ≠ b` and `a ≠ -b`. -/
theorem slerpDeriv_half {a b : sphere (0 : E) 1} (hne : a ≠ b) (hneg : a ≠ -b) (u v : E) :
    slerpDeriv a b (1 / 2) u v 1 =
      let φ := Real.arccos ⟪(a : E), (b : E)⟫
      let φ' := -(⟪u, (b : E)⟫ + ⟪(a : E), v⟫) / Real.sin φ
      (1 / (2 * Real.cos (φ / 2))) • (u + v) +
        (Real.tan (φ / 2) / (4 * Real.cos (φ / 2)) * φ') • ((a : E) + (b : E)) +
        (φ / (2 * Real.sin (φ / 2))) • ((b : E) - (a : E)) := by
  set φ := Real.arccos ⟪(a : E), (b : E)⟫
  have hφ_Ico := arccos_inner_mem_Ico_of_ne_neg hneg
  have hφ_pos : 0 < φ := hφ_Ico.1.lt_of_ne' (mt (arccos_inner_eq_zero_iff a b).1 hne)
  have hs_half : Real.sin (φ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ_Ico.2, Real.pi_pos])).ne'
  have hc_half : Real.cos (φ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hφ_Ico.2]⟩).ne'
  have hsin_two : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    have h := Real.sin_two_mul (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h
    exact h
  have hcos_two : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h
    exact h
  rw [slerpDeriv_of_ne_of_ne_neg hne hneg]
  dsimp only
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, show (1 / 2 : ℝ) * φ = φ / 2 by ring]
  set φ' := -(⟪u, (b : E)⟫ + ⟪(a : E), v⟫) / Real.sin φ
  have hα : Real.sin (φ / 2) / Real.sin φ = 1 / (2 * Real.cos (φ / 2)) := by
    rw [hsin_two]
    field_simp [hs_half, hc_half]
  have hβL : φ * Real.cos (φ / 2) / Real.sin φ = φ / (2 * Real.sin (φ / 2)) := by
    rw [hsin_two]
    field_simp [hs_half, hc_half]
  have hβT : (1 / 2 * Real.cos (φ / 2) * Real.sin φ - Real.sin (φ / 2) * Real.cos φ) /
      Real.sin φ ^ 2 = Real.tan (φ / 2) / (4 * Real.cos (φ / 2)) := by
    rw [hsin_two, hcos_two, Real.tan_eq_sin_div_cos]
    field_simp [hs_half, hc_half]
    ring
  rw [hα, hβL, hβT]
  module

/-! ### Tangency of `slerpDeriv` to the Unit Sphere -/

/-- When `a ≠ -b`, `⟪(a : E), u⟫ = 0`, and `⟪(b : E), v⟫ = 0`, the total SLERP derivative
`slerpDeriv a b lam u v mu` is orthogonal to `slerp a b lam`. -/
theorem inner_slerp_slerpDeriv_eq_zero {a b : sphere (0 : E) 1} (hneg : a ≠ -b) {u v : E}
    (hu : ⟪(a : E), u⟫ = 0) (hv : ⟪(b : E), v⟫ = 0) (lam mu : ℝ) :
    ⟪(slerp a b lam : E), slerpDeriv a b lam u v mu⟫ = 0 := by
  rcases eq_or_ne a b with rfl | hne
  · rw [slerp_self, slerpDeriv_self, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hu, hv, mul_zero, mul_zero, add_zero]
  · set θ := Real.arccos ⟪(a : E), (b : E)⟫
    set s := Real.sin θ
    have hs : s ≠ 0 := (sin_arccos_inner_pos_of_ne_of_ne_neg hne hneg).ne'
    have hbu : ⟪(b : E), u⟫ = ⟪u, (b : E)⟫ := real_inner_comm _ _
    have hvel : ⟪(slerp a b lam : E),
        (Real.sin ((1 - lam) * θ) / s) • u + (Real.sin (lam * θ) / s) • v⟫ =
        (Real.sin ((1 - lam) * θ) / s) * (Real.sin (lam * θ) / s) *
          (⟪u, (b : E)⟫ + ⟪(a : E), v⟫) := by
      rw [coe_slerp_of_ne_of_ne_neg hne hneg]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu, hv, hbu]
      ring
    have hcos_sum : Real.cos (lam * θ) * Real.cos ((1 - lam) * θ) -
        Real.sin (lam * θ) * Real.sin ((1 - lam) * θ) = Real.cos θ := by
      have hc := Real.cos_add (lam * θ) ((1 - lam) * θ)
      rw [show lam * θ + (1 - lam) * θ = θ by ring] at hc
      linarith
    have hsin_sum : Real.cos (lam * θ) * Real.sin ((1 - lam) * θ) +
        Real.sin (lam * θ) * Real.cos ((1 - lam) * θ) = s := by
      have hsn := Real.sin_add ((1 - lam) * θ) (lam * θ)
      rw [show (1 - lam) * θ + lam * θ = θ by ring] at hsn
      dsimp only [s]
      linarith
    rw [slerpDeriv_of_ne_of_ne_neg hne hneg]
    dsimp only
    rw [inner_add_right, inner_add_right, hvel, real_inner_smul_right, real_inner_smul_right,
      inner_slerp_left hneg lam, inner_slerp_right hneg lam]
    change (Real.sin ((1 - lam) * θ) / s) * (Real.sin (lam * θ) / s) *
        (⟪u, (b : E)⟫ + ⟪(a : E), v⟫) +
      (-(θ * Real.cos ((1 - lam) * θ) / s) * mu +
        ((1 - lam) * Real.cos ((1 - lam) * θ) * s - Real.sin ((1 - lam) * θ) * Real.cos θ) /
          s ^ 2 * (-(⟪u, (b : E)⟫ + ⟪(a : E), v⟫) / s)) * Real.cos (lam * θ) +
      (θ * Real.cos (lam * θ) / s * mu +
        (lam * Real.cos (lam * θ) * s - Real.sin (lam * θ) * Real.cos θ) /
          s ^ 2 * (-(⟪u, (b : E)⟫ + ⟪(a : E), v⟫) / s)) * Real.cos ((1 - lam) * θ) = 0
    field_simp [hs]
    have hident :
        Real.sin ((1 - lam) * θ) * s * Real.sin (lam * θ) * (⟪u, (b : E)⟫ + ⟪(a : E), v⟫) +
          (-(θ * Real.cos ((1 - lam) * θ)) * s ^ 2 * mu -
            ((1 - lam) * Real.cos ((1 - lam) * θ) * s - Real.sin ((1 - lam) * θ) * Real.cos θ) *
              (⟪u, (b : E)⟫ + ⟪(a : E), v⟫)) * Real.cos (lam * θ) +
          (θ * Real.cos (lam * θ) * s ^ 2 * mu -
            (lam * Real.cos (lam * θ) * s - Real.sin (lam * θ) * Real.cos θ) *
              (⟪u, (b : E)⟫ + ⟪(a : E), v⟫)) * Real.cos ((1 - lam) * θ) =
        -(⟪u, (b : E)⟫ + ⟪(a : E), v⟫) *
          (s * (Real.cos (lam * θ) * Real.cos ((1 - lam) * θ) -
              Real.sin (lam * θ) * Real.sin ((1 - lam) * θ) - Real.cos θ) +
            Real.cos θ * (s - (Real.cos (lam * θ) * Real.sin ((1 - lam) * θ) +
              Real.sin (lam * θ) * Real.cos ((1 - lam) * θ)))) := by ring
    linear_combination hident -
      (⟪u, (b : E)⟫ + ⟪(a : E), v⟫) * s * hcos_sum +
      (⟪u, (b : E)⟫ + ⟪(a : E), v⟫) * Real.cos θ * hsin_sum

/-- Submodule form of SLERP tangency: if `a ≠ -b`, `u ∈ sphereTangentSpace a`, and
`v ∈ sphereTangentSpace b`, then `slerpDeriv a b lam u v mu` lies in
`sphereTangentSpace (slerp a b lam)`. -/
theorem slerpDeriv_mem_sphereTangentSpace {a b : sphere (0 : E) 1} (hneg : a ≠ -b) {u v : E}
    (hu : u ∈ sphereTangentSpace a) (hv : v ∈ sphereTangentSpace b) (lam mu : ℝ) :
    slerpDeriv a b lam u v mu ∈ sphereTangentSpace (slerp a b lam) :=
  mem_sphereTangentSpace.2
    (inner_slerp_slerpDeriv_eq_zero hneg (mem_sphereTangentSpace.1 hu)
      (mem_sphereTangentSpace.1 hv) lam mu)

/-! ### Total Analytic Chain Rule (`hasDerivAt_slerp`) -/

private lemma abs_slerpCoeff₁_sub_le {θ lam : ℝ} (hθ : 1 / 2 ≤ Real.sinc θ) :
    |slerpCoeff₁ θ lam - lam| ≤ |lam| * (lam ^ 2 + 1) * θ ^ 2 := by
  have hsinc_pos : 0 < Real.sinc θ := by linarith
  have hrewrite : slerpCoeff₁ θ lam - lam =
      lam * ((Real.sinc (lam * θ) - 1) - (Real.sinc θ - 1)) / Real.sinc θ := by
    rw [slerpCoeff₁_def]
    field_simp [hsinc_pos.ne']
    ring
  rw [hrewrite, abs_div, abs_mul, abs_of_pos hsinc_pos]
  have hnum : |(Real.sinc (lam * θ) - 1) - (Real.sinc θ - 1)| ≤ (lam ^ 2 + 1) * θ ^ 2 / 6 := by
    have h1 := Real.abs_sinc_sub_one_le (lam * θ)
    have h2 := Real.abs_sinc_sub_one_le θ
    have htri := abs_sub (Real.sinc (lam * θ) - 1) (Real.sinc θ - 1)
    nlinarith
  have hdiv : |lam| * |(Real.sinc (lam * θ) - 1) - (Real.sinc θ - 1)| / Real.sinc θ ≤
      2 * (|lam| * |(Real.sinc (lam * θ) - 1) - (Real.sinc θ - 1)|) := by
    rw [div_le_iff₀ hsinc_pos]
    have hnn : 0 ≤ |lam| * |(Real.sinc (lam * θ) - 1) - (Real.sinc θ - 1)| := by positivity
    nlinarith
  have hmul : 2 * (|lam| * |(Real.sinc (lam * θ) - 1) - (Real.sinc θ - 1)|) ≤
      |lam| * (lam ^ 2 + 1) * θ ^ 2 := by
    have hlam_nn : 0 ≤ |lam| := abs_nonneg lam
    have hprod := mul_le_mul_of_nonneg_left hnum hlam_nn
    have hsq_nn : 0 ≤ |lam| * (lam ^ 2 + 1) * θ ^ 2 := by positivity
    linarith
  exact hdiv.trans hmul

private lemma tendsto_inv_sub_mul_norm_sq_zero {g : ℝ → E} {w : E} {t₀ : ℝ}
    (hg₀ : g t₀ = 0) (hg : HasDerivAt g w t₀) :
    Tendsto (fun t ↦ ‖t - t₀‖⁻¹ * ‖g t‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
  have hlim_err : Tendsto (fun t ↦ ‖t - t₀‖⁻¹ * ‖g t - g t₀ - (t - t₀) • w‖) (𝓝 t₀) (𝓝 0) :=
    hasDerivAt_iff_tendsto.1 hg
  have hlim_g : Tendsto (fun t ↦ ‖g t‖) (𝓝 t₀) (𝓝 0) := by
    simpa only [hg₀, norm_zero] using hg.continuousAt.norm.tendsto
  let upper : ℝ → ℝ :=
    fun t ↦ (‖t - t₀‖⁻¹ * ‖g t - g t₀ - (t - t₀) • w‖ + ‖w‖) * ‖g t‖
  have hupper_lim : Tendsto upper (𝓝 t₀) (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hlim_err.add tendsto_const_nhds).mul hlim_g
  refine squeeze_zero (fun t ↦ by positivity) (fun t ↦ ?_) hupper_lim
  have htri : ‖g t‖ ≤ ‖g t - g t₀ - (t - t₀) • w‖ + ‖t - t₀‖ * ‖w‖ := by
    rw [hg₀, sub_zero]
    calc
      ‖g t‖ = ‖(g t - (t - t₀) • w) + (t - t₀) • w‖ := by rw [sub_add_cancel]
      _ ≤ ‖g t - (t - t₀) • w‖ + ‖(t - t₀) • w‖ := norm_add_le _ _
      _ = ‖g t - (t - t₀) • w‖ + ‖t - t₀‖ * ‖w‖ := by rw [norm_smul]
  have hinv : ‖t - t₀‖⁻¹ * ‖g t‖ ≤ ‖t - t₀‖⁻¹ * ‖g t - g t₀ - (t - t₀) • w‖ + ‖w‖ := by
    rcases eq_or_ne (t - t₀) 0 with h0 | hne
    · rw [h0, norm_zero, inv_zero, zero_mul, zero_mul, zero_add]
      exact norm_nonneg w
    · have hpos : 0 < ‖t - t₀‖ := norm_pos_iff.2 hne
      calc
        ‖t - t₀‖⁻¹ * ‖g t‖ ≤
            ‖t - t₀‖⁻¹ * (‖g t - g t₀ - (t - t₀) • w‖ + ‖t - t₀‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hpos.le)
        _ = ‖t - t₀‖⁻¹ * ‖g t - g t₀ - (t - t₀) • w‖ + ‖w‖ := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  calc
    ‖t - t₀‖⁻¹ * ‖g t‖ ^ 2 = (‖t - t₀‖⁻¹ * ‖g t‖) * ‖g t‖ := by ring
    _ ≤ upper t := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

private lemma hasDerivAt_slerp_of_eq {a b : ℝ → sphere (0 : E) 1} {lam : ℝ → ℝ} {u v : E}
    {mu t₀ : ℝ} (ha : HasDerivAt (fun t ↦ (a t : E)) u t₀)
    (hb : HasDerivAt (fun t ↦ (b t : E)) v t₀) (hlam : HasDerivAt lam mu t₀)
    (heq : a t₀ = b t₀) :
    HasDerivAt (fun t ↦ (slerp (a t) (b t) (lam t) : E))
      (slerpDeriv (a t₀) (b t₀) (lam t₀) u v mu) t₀ := by
  rw [heq, slerpDeriv_self]
  let L : ℝ → E := fun t ↦ (1 - lam t) • (a t : E) + lam t • (b t : E)
  have h1lam : HasDerivAt (fun t ↦ 1 - lam t) (-mu) t₀ := hlam.const_sub 1
  have hL : HasDerivAt L ((1 - lam t₀) • u + lam t₀ • v) t₀ := by
    have hraw := (h1lam.smul ha).add (hlam.smul hb)
    have hsimp : ((1 - lam t₀) • u + (-mu) • (a t₀ : E)) +
        (lam t₀ • v + mu • (b t₀ : E)) = (1 - lam t₀) • u + lam t₀ • v := by
      rw [heq]
      module
    rwa [hsimp] at hraw
  let R : ℝ → E := fun t ↦ (slerp (a t) (b t) (lam t) : E) - L t
  have hR₀ : R t₀ = 0 := by
    dsimp only [R, L]
    rw [heq, slerp_self, ← add_smul, sub_add_cancel, one_smul, sub_self]
  suffices hR : HasDerivAt R 0 t₀ by
    have hsum := hR.add hL
    rw [zero_add] at hsum
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [R, L])
  rw [hasDerivAt_iff_tendsto]
  have hip_cont : ContinuousAt (fun t ↦ ⟪(a t : E), (b t : E)⟫) t₀ :=
    (ha.differentiableAt.inner ℝ hb.differentiableAt).continuousAt
  have hip_t0 : ⟪(a t₀ : E), (b t₀ : E)⟫ = 1 := (inner_unitSphere_eq_one_iff _ _).2 heq
  have hθ_cont : ContinuousAt (fun t ↦ Real.arccos ⟪(a t : E), (b t : E)⟫) t₀ :=
    Real.continuous_arccos.continuousAt.comp hip_cont
  have hsinc_cont : ContinuousAt (fun t ↦ Real.sinc (Real.arccos ⟪(a t : E), (b t : E)⟫)) t₀ :=
    Real.continuous_sinc.continuousAt.comp hθ_cont
  have hsinc_t0 : Real.sinc (Real.arccos ⟪(a t₀ : E), (b t₀ : E)⟫) = 1 := by
    rw [hip_t0, Real.arccos_one, Real.sinc_zero]
  have hev_sinc : ∀ᶠ t in 𝓝 t₀, 1 / 2 ≤ Real.sinc (Real.arccos ⟪(a t : E), (b t : E)⟫) :=
    hsinc_cont.eventually (le_mem_nhds
      (show (1 / 2 : ℝ) < Real.sinc (Real.arccos ⟪(a t₀ : E), (b t₀ : E)⟫) by
        rw [hsinc_t0]; norm_num))
  have hev_neg : ∀ᶠ t in 𝓝 t₀, a t ≠ -b t := by
    filter_upwards [hip_cont.eventually (lt_mem_nhds
      (show (-1 : ℝ) < ⟪(a t₀ : E), (b t₀ : E)⟫ by rw [hip_t0]; norm_num))] with t ht hneg_t
    rw [(inner_unitSphere_eq_neg_one_iff _ _).2 hneg_t] at ht
    exact lt_irrefl _ ht
  let B : ℝ := |lam t₀| + |1 - lam t₀| + 2
  have hev_lam : ∀ᶠ t in 𝓝 t₀, |lam t| ≤ B ∧ |1 - lam t| ≤ B := by
    have hlam1 := hlam.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖lam t₀‖ < |lam t₀| + 1 by rw [Real.norm_eq_abs]; linarith))
    have hlam2 := h1lam.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖1 - lam t₀‖ < |1 - lam t₀| + 1 by rw [Real.norm_eq_abs]; linarith))
    filter_upwards [hlam1, hlam2] with t ht1 ht2
    rw [Real.norm_eq_abs] at ht1 ht2
    exact ⟨by linarith [abs_nonneg (1 - lam t₀)], by linarith [abs_nonneg (lam t₀)]⟩
  let C : ℝ := 2 * B * (B ^ 2 + 1) * (Real.pi / 2) ^ 2
  have hsq_lim := tendsto_inv_sub_mul_norm_sq_zero
    (g := fun t ↦ (a t : E) - (b t : E)) (w := u - v)
    (by rw [heq, sub_self]) (ha.sub hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hsq_lim.const_mul C)
    (Eventually.of_forall fun t ↦ by positivity) ?_
  filter_upwards [hev_sinc, hev_neg, hev_lam] with t htsinc htneg ⟨hblam, hb1lam⟩
  rw [hR₀, sub_zero, smul_zero, sub_zero]
  set θt := Real.arccos ⟪(a t : E), (b t : E)⟫
  have hc1 := abs_slerpCoeff₁_sub_le (lam := lam t) htsinc
  have hc0 : |slerpCoeff₀ θt (lam t) - (1 - lam t)| ≤
      |1 - lam t| * ((1 - lam t) ^ 2 + 1) * θt ^ 2 := by
    rw [← slerpCoeff₁_one_sub]
    exact abs_slerpCoeff₁_sub_le (lam := 1 - lam t) htsinc
  have hR_le : ‖R t‖ ≤ C * ‖(a t : E) - (b t : E)‖ ^ 2 := by
    have hRt : R t = (slerpCoeff₀ θt (lam t) - (1 - lam t)) • (a t : E) +
        (slerpCoeff₁ θt (lam t) - lam t) • (b t : E) := by
      dsimp only [R, L]
      rw [coe_slerp_of_ne_neg htneg]
      module
    have hnorm_R : ‖R t‖ ≤ |slerpCoeff₀ θt (lam t) - (1 - lam t)| +
        |slerpCoeff₁ θt (lam t) - lam t| := by
      rw [hRt]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_eq_of_mem_sphere (a t), norm_eq_of_mem_sphere (b t), mul_one, mul_one]
    have hB_pos : 0 ≤ B := by dsimp only [B]; positivity
    have hB0 : |1 - lam t| * ((1 - lam t) ^ 2 + 1) ≤ B * (B ^ 2 + 1) := by
      have hsq : (1 - lam t) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (1 - lam t)]
        exact pow_le_pow_left₀ (abs_nonneg _) hb1lam 2
      exact mul_le_mul hb1lam (by linarith) (by positivity) hB_pos
    have hB1 : |lam t| * (lam t ^ 2 + 1) ≤ B * (B ^ 2 + 1) := by
      have hsq : lam t ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (lam t)]
        exact pow_le_pow_left₀ (abs_nonneg _) hblam 2
      exact mul_le_mul hblam (by linarith) (by positivity) hB_pos
    have hθ_sq : θt ^ 2 ≤ (Real.pi / 2) ^ 2 * ‖(a t : E) - (b t : E)‖ ^ 2 := by
      have hj := arccos_inner_le_pi_div_two_mul_norm_sub (a t) (b t)
      have hpow := pow_le_pow_left₀ (Real.arccos_nonneg _) hj 2
      linarith [show ((Real.pi / 2) * ‖(a t : E) - (b t : E)‖) ^ 2 =
        (Real.pi / 2) ^ 2 * ‖(a t : E) - (b t : E)‖ ^ 2 by ring]
    have hsum_θ : ‖R t‖ ≤ 2 * B * (B ^ 2 + 1) * θt ^ 2 := by
      have h0' := mul_le_mul_of_nonneg_right hB0 (sq_nonneg θt)
      have h1' := mul_le_mul_of_nonneg_right hB1 (sq_nonneg θt)
      linarith
    have hB_nn : 0 ≤ 2 * B * (B ^ 2 + 1) := by positivity
    calc
      ‖R t‖ ≤ 2 * B * (B ^ 2 + 1) * θt ^ 2 := hsum_θ
      _ ≤ 2 * B * (B ^ 2 + 1) * ((Real.pi / 2) ^ 2 * ‖(a t : E) - (b t : E)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hθ_sq hB_nn
      _ = C * ‖(a t : E) - (b t : E)‖ ^ 2 := by ring
  calc
    ‖t - t₀‖⁻¹ * ‖R t‖ ≤ ‖t - t₀‖⁻¹ * (C * ‖(a t : E) - (b t : E)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hR_le (inv_nonneg.2 (norm_nonneg _))
    _ = C * (‖t - t₀‖⁻¹ * ‖(a t : E) - (b t : E)‖ ^ 2) := by ring

private lemma hasDerivAt_slerp_of_ne {a b : ℝ → sphere (0 : E) 1} {lam : ℝ → ℝ} {u v : E}
    {mu t₀ : ℝ} (ha : HasDerivAt (fun t ↦ (a t : E)) u t₀)
    (hb : HasDerivAt (fun t ↦ (b t : E)) v t₀) (hlam : HasDerivAt lam mu t₀)
    (hne : a t₀ ≠ b t₀) (hneg : a t₀ ≠ -b t₀) :
    HasDerivAt (fun t ↦ (slerp (a t) (b t) (lam t) : E))
      (slerpDeriv (a t₀) (b t₀) (lam t₀) u v mu) t₀ := by
  let ip : ℝ → ℝ := fun t ↦ ⟪(a t : E), (b t : E)⟫
  let θfn : ℝ → ℝ := fun t ↦ Real.arccos (ip t)
  set θ₀ := θfn t₀
  set s := Real.sin θ₀
  have hip : HasDerivAt ip (⟪u, (b t₀ : E)⟫ + ⟪(a t₀ : E), v⟫) t₀ := by
    simpa only [add_comm] using ha.inner ℝ hb
  have hip_ne_neg1 : ip t₀ ≠ -1 := mt (inner_unitSphere_eq_neg_one_iff _ _).1 hneg
  have hip_ne_1 : ip t₀ ≠ 1 := mt (inner_unitSphere_eq_one_iff _ _).1 hne
  have hs_pos : 0 < s := sin_arccos_inner_pos_of_ne_of_ne_neg hne hneg
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_eq_sqrt : √(1 - ip t₀ ^ 2) = s := (Real.sin_arccos (ip t₀)).symm
  have hθ : HasDerivAt θfn (-(⟪u, (b t₀ : E)⟫ + ⟪(a t₀ : E), v⟫) / s) t₀ := by
    have harc : HasDerivAt θfn (-(1 / √(1 - ip t₀ ^ 2)) * (⟪u, (b t₀ : E)⟫ + ⟪(a t₀ : E), v⟫))
        t₀ := (Real.hasDerivAt_arccos hip_ne_neg1 hip_ne_1).comp t₀ hip
    rw [hs_eq_sqrt] at harc
    exact harc.congr_deriv (by ring)
  have h1lam : HasDerivAt (fun t ↦ 1 - lam t) (-mu) t₀ := hlam.const_sub 1
  have hsin_θ : HasDerivAt (fun t ↦ Real.sin (θfn t))
      (Real.cos θ₀ * (-(⟪u, (b t₀ : E)⟫ + ⟪(a t₀ : E), v⟫) / s)) t₀ := by
    simpa only [mul_comm] using hθ.sin
  let αLam := -(θ₀ * Real.cos ((1 - lam t₀) * θ₀) / s)
  let βLam := θ₀ * Real.cos (lam t₀ * θ₀) / s
  let αTheta := ((1 - lam t₀) * Real.cos ((1 - lam t₀) * θ₀) * s -
      Real.sin ((1 - lam t₀) * θ₀) * Real.cos θ₀) / s ^ 2
  let βTheta := (lam t₀ * Real.cos (lam t₀ * θ₀) * s -
      Real.sin (lam t₀ * θ₀) * Real.cos θ₀) / s ^ 2
  let td := -(⟪u, (b t₀ : E)⟫ + ⟪(a t₀ : E), v⟫) / s
  have hα : HasDerivAt (fun t ↦ Real.sin ((1 - lam t) * θfn t) / Real.sin (θfn t))
      (αLam * mu + αTheta * td) t₀ := by
    have hprod : HasDerivAt (fun t ↦ Real.sin ((1 - lam t) * θfn t))
        (Real.cos ((1 - lam t₀) * θ₀) * ((-mu) * θ₀ + (1 - lam t₀) * td)) t₀ :=
      (h1lam.mul hθ).sin
    have hquot : HasDerivAt (fun t ↦ Real.sin ((1 - lam t) * θfn t) / Real.sin (θfn t))
        ((Real.cos ((1 - lam t₀) * θ₀) * ((-mu) * θ₀ + (1 - lam t₀) * td) * s -
            Real.sin ((1 - lam t₀) * θ₀) * (Real.cos θ₀ * td)) / s ^ 2) t₀ :=
      hprod.div hsin_θ hs_ne
    exact hquot.congr_deriv (by dsimp only [αLam, αTheta]; field_simp [hs_ne]; ring)
  have hβ : HasDerivAt (fun t ↦ Real.sin (lam t * θfn t) / Real.sin (θfn t))
      (βLam * mu + βTheta * td) t₀ := by
    have hprod : HasDerivAt (fun t ↦ Real.sin (lam t * θfn t))
        (Real.cos (lam t₀ * θ₀) * (mu * θ₀ + lam t₀ * td)) t₀ :=
      (hlam.mul hθ).sin
    have hquot : HasDerivAt (fun t ↦ Real.sin (lam t * θfn t) / Real.sin (θfn t))
        ((Real.cos (lam t₀ * θ₀) * (mu * θ₀ + lam t₀ * td) * s -
            Real.sin (lam t₀ * θ₀) * (Real.cos θ₀ * td)) / s ^ 2) t₀ :=
      hprod.div hsin_θ hs_ne
    exact hquot.congr_deriv (by dsimp only [βLam, βTheta]; field_simp [hs_ne]; ring)
  let F : ℝ → E := fun t ↦
    (Real.sin ((1 - lam t) * θfn t) / Real.sin (θfn t)) • (a t : E) +
      (Real.sin (lam t * θfn t) / Real.sin (θfn t)) • (b t : E)
  have hF : HasDerivAt F (slerpDeriv (a t₀) (b t₀) (lam t₀) u v mu) t₀ := by
    rw [slerpDeriv_of_ne_of_ne_neg hne hneg]
    have hraw := (hα.smul ha).add (hβ.smul hb)
    exact hraw.congr_deriv (by dsimp only [αLam, βLam, αTheta, βTheta, td, θ₀, s, θfn, ip]; abel)
  have hev : (fun t ↦ (slerp (a t) (b t) (lam t) : E)) =ᶠ[𝓝 t₀] F := by
    have hev1 := hip.continuousAt.eventually (isOpen_ne.mem_nhds hip_ne_1)
    have hev2 := hip.continuousAt.eventually (isOpen_ne.mem_nhds hip_ne_neg1)
    filter_upwards [hev1, hev2] with t ht1 ht2
    exact coe_slerp_of_ne_of_ne_neg
      (mt (inner_unitSphere_eq_one_iff _ _).2 ht1)
      (mt (inner_unitSphere_eq_neg_one_iff _ _).2 ht2) (lam t)
  exact hF.congr_of_eventuallyEq hev

/-- Total chain rule for spherical linear interpolation: for differentiable ambient unit-sphere
curves `a, b : ℝ → sphere (0 : E) 1` and parameter curve `lam : ℝ → ℝ` with `a t₀ ≠ -b t₀`,
`t ↦ (slerp (a t) (b t) (lam t) : E)` has derivative `slerpDeriv (a t₀) (b t₀) (lam t₀) u v mu`
at `t₀` (both when `a t₀ ≠ b t₀` and when `a t₀ = b t₀`). -/
theorem hasDerivAt_slerp {a b : ℝ → sphere (0 : E) 1} {lam : ℝ → ℝ} {u v : E} {mu t₀ : ℝ}
    (ha : HasDerivAt (fun t ↦ (a t : E)) u t₀) (hb : HasDerivAt (fun t ↦ (b t : E)) v t₀)
    (hlam : HasDerivAt lam mu t₀) (hab : a t₀ ≠ -b t₀) :
    HasDerivAt (fun t ↦ (slerp (a t) (b t) (lam t) : E))
      (slerpDeriv (a t₀) (b t₀) (lam t₀) u v mu) t₀ := by
  rcases eq_or_ne (a t₀) (b t₀) with heq | hne
  · exact hasDerivAt_slerp_of_eq ha hb hlam heq
  · exact hasDerivAt_slerp_of_ne ha hb hlam hne hab

/-- Fixed-endpoint derivative of `lam ↦ (slerp x y lam : E)` at `t₀` when `x ≠ -y`. -/
theorem hasDerivAt_slerp_const {x y : sphere (0 : E) 1} (hxy : x ≠ -y) (t₀ : ℝ) :
    HasDerivAt (fun lam ↦ (slerp x y lam : E)) (slerpDeriv x y t₀ 0 0 1) t₀ :=
  hasDerivAt_slerp (hasDerivAt_const t₀ (x : E)) (hasDerivAt_const t₀ (y : E))
    (hasDerivAt_id t₀) hxy

/-- Initial velocity of the SLERP geodesic `lam ↦ (slerp x y lam : E)` at `lam = 0` equals
`sphereLog x y` whenever `x ≠ -y`. -/
theorem hasDerivAt_slerp_const_zero {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    HasDerivAt (fun lam ↦ (slerp x y lam : E)) (sphereLog x y) 0 := by
  simpa only [slerpDeriv_zero_left hxy, zero_add, one_smul] using hasDerivAt_slerp_const hxy 0

/-- Terminal velocity of the SLERP geodesic `lam ↦ (slerp x y lam : E)` at `lam = 1` equals
`-sphereLog y x` whenever `x ≠ -y`. -/
theorem hasDerivAt_slerp_const_one {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    HasDerivAt (fun lam ↦ (slerp x y lam : E)) (-sphereLog y x) 1 := by
  simpa only [slerpDeriv_one_right hxy, zero_sub, one_smul] using hasDerivAt_slerp_const hxy 1

end SlerpDeriv

/-! ### Concrete Tangency and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section EuclideanFinThreeDerivWitnesses

/-- Oblique positive tangency witness on `EuclideanSpace ℝ (Fin 3)`: at `a = e₀ = (1, 0, 0)` and
`b = slerp e₀ e₁ (1 / 2)` (oblique angle `π / 4`), with nonzero tangent velocities `u = v = e₂`,
the total derivative `slerpDeriv a b (1 / 2) e₂ e₂ 1` is nonzero and belongs to
`sphereTangentSpace (slerp a b (1 / 2))`. -/
theorem slerpDeriv_euclideanFinThree_oblique_mem_sphereTangentSpace :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    let e₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
    let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := slerp e₀ e₁ (1 / 2)
    e₀ ≠ d ∧ e₀ ≠ -d ∧
      slerpDeriv e₀ d (1 / 2) (e₂ : _) (e₂ : _) 1 ∈
        sphereTangentSpace (slerp e₀ d (1 / 2)) ∧
      slerpDeriv e₀ d (1 / 2) (e₂ : _) (e₂ : _) 1 ≠ 0 := by
  intro e₀ e₁ e₂ d
  have hd : (d : EuclideanSpace ℝ (Fin 3)) =
      (√2 / 2) • ((e₀ : EuclideanSpace ℝ (Fin 3)) + (e₁ : EuclideanSpace ℝ (Fin 3))) :=
    coe_slerp_euclideanFinThree_half
  have he01 : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he02 : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₂ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₂, EuclideanSpace.inner_single_right]
  have he12 : ⟪(e₁ : EuclideanSpace ℝ (Fin 3)), (e₂ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₁, e₂, EuclideanSpace.inner_single_right]
  have hinner_d : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (d : EuclideanSpace ℝ (Fin 3))⟫ = √2 / 2 := by
    rw [hd, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere e₀, one_pow, he01, add_zero, mul_one]
  have hsqrt_lt : √2 < 2 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hne : e₀ ≠ d := fun h ↦ by
    have h1 := (inner_unitSphere_eq_one_iff e₀ d).2 h
    linarith
  have hneg : e₀ ≠ -d := fun h ↦ by
    have h1 := (inner_unitSphere_eq_neg_one_iff e₀ d).2 h
    linarith
  have hd2 : ⟪(d : EuclideanSpace ℝ (Fin 3)), (e₂ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    rw [hd, real_inner_smul_left, inner_add_left, he02, he12, add_zero, mul_zero]
  refine ⟨hne, hneg, slerpDeriv_mem_sphereTangentSpace hneg
    (mem_sphereTangentSpace.2 he02) (mem_sphereTangentSpace.2 hd2) (1 / 2) 1, ?_⟩
  intro hzero
  have hproj : ⟪slerpDeriv e₀ d (1 / 2) (e₂ : _) (e₂ : _) 1,
      (e₂ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    rw [hzero, inner_zero_left]
  rw [slerpDeriv_half hne hneg] at hproj
  dsimp only at hproj
  have he2_self : ⟪(e₂ : EuclideanSpace ℝ (Fin 3)), (e₂ : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₂, one_pow]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, he02, hd2, he2_self, add_zero,
    sub_zero, mul_zero] at hproj
  have hφ := arccos_inner_mem_Ico_of_ne_neg hneg
  have hcos_pos :
      0 < Real.cos
        (Real.arccos ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (d : EuclideanSpace ℝ (Fin 3))⟫ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
  have hpos :
      0 < 1 / (2 * Real.cos
        (Real.arccos ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (d : EuclideanSpace ℝ (Fin 3))⟫ / 2)) *
        (1 + 1) := by
    positivity
  linarith

/-- Sharpness of endpoint tangency on `EuclideanSpace ℝ (Fin 3)`: at `a = e₀ = (1, 0, 0)`,
`b = e₁ = (0, 1, 0)`, and radial velocity `u = e₀` (`⟪a, u⟫ = 1 ≠ 0`), `v = 0`, `lam = 1 / 2`,
`mu = 0`, one has `⟪slerp e₀ e₁ (1 / 2), slerpDeriv e₀ e₁ (1 / 2) e₀ 0 0⟫ = 1 / 2 ≠ 0`, so
`slerpDeriv e₀ e₁ (1 / 2) e₀ 0 0 ∉ sphereTangentSpace (slerp e₀ e₁ (1 / 2))`. -/
theorem inner_slerp_slerpDeriv_euclideanFinThree_radial_ne_zero :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    ⟪(slerp e₀ e₁ (1 / 2) : EuclideanSpace ℝ (Fin 3)),
        slerpDeriv e₀ e₁ (1 / 2) (e₀ : _) 0 0⟫ = 1 / 2 ∧
      slerpDeriv e₀ e₁ (1 / 2) (e₀ : _) 0 0 ∉ sphereTangentSpace (slerp e₀ e₁ (1 / 2)) := by
  intro e₀ e₁
  have he01 : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have he10 : ⟪(e₁ : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    rw [real_inner_comm, he01]
  have he00 : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₀ : EuclideanSpace ℝ (Fin 3))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e₀, one_pow]
  have hne : e₀ ≠ e₁ := fun h ↦ by
    have h1 := (inner_unitSphere_eq_one_iff e₀ e₁).2 h
    linarith
  have hneg : e₀ ≠ -e₁ := fun h ↦ by
    have h1 := (inner_unitSphere_eq_neg_one_iff e₀ e₁).2 h
    linarith
  have hval : ⟪(slerp e₀ e₁ (1 / 2) : EuclideanSpace ℝ (Fin 3)),
      slerpDeriv e₀ e₁ (1 / 2) (e₀ : _) 0 0⟫ = 1 / 2 := by
    have hslerp : (slerp e₀ e₁ (1 / 2) : EuclideanSpace ℝ (Fin 3)) =
        (√2 / 2) • ((e₀ : EuclideanSpace ℝ (Fin 3)) + (e₁ : EuclideanSpace ℝ (Fin 3))) :=
      coe_slerp_euclideanFinThree_half
    have hderiv : slerpDeriv e₀ e₁ (1 / 2) (e₀ : _) 0 0 =
        (√2 / 2) • (e₀ : EuclideanSpace ℝ (Fin 3)) := by
      rw [slerpDeriv_of_ne_of_ne_neg hne hneg]
      dsimp only
      rw [he01, Real.arccos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two, inner_zero_right,
        show (1 - 1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 4 by ring, Real.sin_pi_div_four]
      module
    rw [hslerp, hderiv, real_inner_smul_left, real_inner_smul_right, inner_add_left, he00, he10,
      add_zero, mul_one]
    calc
      √2 / 2 * (√2 / 2) = √2 * √2 / 4 := by ring
      _ = 2 / 4 := by rw [Real.mul_self_sqrt zero_le_two]
      _ = 1 / 2 := by norm_num
  refine ⟨hval, fun hmem ↦ ?_⟩
  have h0 := mem_sphereTangentSpace.1 hmem
  linarith

end EuclideanFinThreeDerivWitnesses

end Metric
