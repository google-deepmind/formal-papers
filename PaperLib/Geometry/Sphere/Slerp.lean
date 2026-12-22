module

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Spherical Linear Interpolation and Logarithmic Maps on Unit Spheres

In a real inner product space `E`, any pair of non-antipodal unit vectors
`x, y : Metric.sphere (0 : E) 1` (`x ≠ -y`) is joined by the constant-speed great-circle arc
`Metric.slerp x y`. Writing the scalar interpolation weights `Metric.slerpCoeff₀` and
`Metric.slerpCoeff₁` in terms of `Real.sinc` removes the coordinate singularity at `x = y`,
yielding uniform formulas for spherical linear interpolation, the spherical logarithmic map
`Metric.sphereLog`, open-hemisphere geodesic convexity, exact chordal displacement and Lipschitz
bounds, and joint continuity away from the antipodal locus. Total differential calculus along
moving endpoints and parameters (`Metric.slerpDeriv`, `Metric.hasDerivAt_slerp`) is developed in
`PaperLib.Geometry.Sphere.SlerpDeriv`.

## Main declarations

* `Metric.sphereTangentSpace`: tangent hyperplane `(ℝ ∙ (x : E))ᗮ` at `x : sphere (0 : E) 1`,
  with `Metric.sphereTangentSpace_def`, `Metric.mem_sphereTangentSpace`, and
  `Metric.sphereTangentSpace_neg`.
* `Metric.slerpCoeff₀`, `Metric.slerpCoeff₁`: `sinc`-regularized scalar SLERP weights, with
  `Metric.slerpCoeff₀_zero`, `Metric.slerpCoeff₁_zero`, `Metric.slerpCoeff₀_one_sub`,
  `Metric.slerpCoeff₁_one_sub`, `Metric.slerpCoeff₀_eval_zero`, `Metric.slerpCoeff₁_eval_zero`,
  `Metric.slerpCoeff₀_eval_one`, `Metric.slerpCoeff₁_eval_one`, `Metric.slerpCoeff₀_eq_sin_div`,
  `Metric.slerpCoeff₁_eq_sin_div`, `Metric.slerpCoeff_norm_sq_eq_one`,
  `Metric.slerpCoeff₀_nonneg`, and `Metric.slerpCoeff₁_nonneg`.
* `Metric.slerp`: spherical linear interpolation on `sphere (0 : E) 1`, with
  `Metric.slerp_def`, `Metric.coe_slerp_of_ne_neg`, `Metric.coe_slerp_of_ne_of_ne_neg`,
  `Metric.slerp_self`, `Metric.slerp_zero`, `Metric.slerp_one`, `Metric.slerp_symm`,
  `Metric.coe_slerp_two`, `Metric.coe_slerp_half`, `Metric.coe_slerp_half_eq_inv_norm_smul`,
  `Metric.inner_slerp_pos_of_mem_openHemisphere`, `Metric.slerp_mem_openHemisphere`,
  `Metric.norm_slerp_sub_left`, `Metric.norm_slerp_sub_left_le`,
  `Metric.continuousAt_coe_slerp`, and `Metric.continuousAt_slerp`.
* `Metric.sphereLog`: spherical logarithmic map at `x : sphere (0 : E) 1`, with
  `Metric.sphereLog_def`, `Metric.sphereLog_of_ne_neg`, `Metric.sphereLog_of_ne_of_ne_neg`,
  `Metric.sphereLog_self`, `Metric.inner_sphereLog_self`,
  `Metric.mem_sphereTangentSpace_sphereLog`, and `Metric.norm_sphereLog`.
* `Metric.coe_slerp_euclideanFinThree_half`, `Metric.sphereLog_euclideanFinThree_ortho`,
  `Metric.slerp_euclideanFinThree_antipodal_one_ne`: concrete `EuclideanSpace ℝ (Fin 3)` midpoint,
  logarithmic-velocity, and antipodal-sharpness benchmarks.

## References

* Shingyu Leung, *Analytic First Derivatives of SIDER Interpolation*, arXiv:2606.13998 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

/-! ### Auxiliary `Real.sinc` Identities -/

namespace Real

/-- Double-angle factorization `sinc (2 * x) = cos x * sinc x`, valid for all `x : ℝ`. -/
theorem sinc_two_mul (x : ℝ) : sinc (2 * x) = cos x * sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mul_zero, sinc_zero, cos_zero, mul_one]
  · have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    rw [sinc_of_ne_zero h2x, sinc_of_ne_zero hx, sin_two_mul]
    field_simp [hx]

end Real

namespace Metric

/-! ### Tangent Hyperplane on the Unit Sphere -/

section TangentSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The tangent hyperplane to the unit sphere `sphere (0 : E) 1` at `x`, defined as the orthogonal
complement `(ℝ ∙ (x : E))ᗮ` of the radial line through `x`. -/
noncomputable def sphereTangentSpace (x : sphere (0 : E) 1) : Submodule ℝ E :=
  (ℝ ∙ (x : E))ᗮ

/-- Definitional unfolding of `Metric.sphereTangentSpace` as `(ℝ ∙ (x : E))ᗮ`. -/
theorem sphereTangentSpace_def (x : sphere (0 : E) 1) :
    sphereTangentSpace x = (ℝ ∙ (x : E))ᗮ :=
  (rfl)

/-- A vector `w : E` lies in `Metric.sphereTangentSpace x` if and only if `⟪(x : E), w⟫ = 0`. -/
@[simp, grind =]
theorem mem_sphereTangentSpace {x : sphere (0 : E) 1} {w : E} :
    w ∈ sphereTangentSpace x ↔ ⟪(x : E), w⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

/-- Antipodal points on `sphere (0 : E) 1` share the same tangent hyperplane. -/
@[simp]
theorem sphereTangentSpace_neg (x : sphere (0 : E) 1) :
    sphereTangentSpace (-x) = sphereTangentSpace x := by
  ext w
  simp only [mem_sphereTangentSpace, coe_neg_sphere, inner_neg_left, neg_eq_zero]

end TangentSpace

/-! ### `sinc`-Regularized Scalar Interpolation Weights -/

section SlerpCoeffs

/-- Left scalar SLERP weight `((1 - lam) * sinc ((1 - lam) * θ)) / sinc θ`. -/
noncomputable def slerpCoeff₀ (θ lam : ℝ) : ℝ :=
  (1 - lam) * Real.sinc ((1 - lam) * θ) / Real.sinc θ

/-- Right scalar SLERP weight `(lam * sinc (lam * θ)) / sinc θ`. -/
noncomputable def slerpCoeff₁ (θ lam : ℝ) : ℝ :=
  lam * Real.sinc (lam * θ) / Real.sinc θ

/-- Definitional unfolding of `Metric.slerpCoeff₀`. -/
theorem slerpCoeff₀_def (θ lam : ℝ) :
    slerpCoeff₀ θ lam = (1 - lam) * Real.sinc ((1 - lam) * θ) / Real.sinc θ :=
  (rfl)

/-- Definitional unfolding of `Metric.slerpCoeff₁`. -/
theorem slerpCoeff₁_def (θ lam : ℝ) :
    slerpCoeff₁ θ lam = lam * Real.sinc (lam * θ) / Real.sinc θ :=
  (rfl)

/-- At angle `θ = 0`, `slerpCoeff₀` reduces to the linear weight `1 - lam`. -/
@[simp, grind =]
theorem slerpCoeff₀_zero (lam : ℝ) :
    slerpCoeff₀ 0 lam = 1 - lam := by
  simp only [slerpCoeff₀, mul_zero, Real.sinc_zero, mul_one, div_one]

/-- At angle `θ = 0`, `slerpCoeff₁` reduces to the linear weight `lam`. -/
@[simp, grind =]
theorem slerpCoeff₁_zero (lam : ℝ) :
    slerpCoeff₁ 0 lam = lam := by
  simp only [slerpCoeff₁, mul_zero, Real.sinc_zero, mul_one, div_one]

/-- Reflecting `lam` to `1 - lam` swaps `slerpCoeff₀` into `slerpCoeff₁`. -/
theorem slerpCoeff₀_one_sub (θ lam : ℝ) :
    slerpCoeff₀ θ (1 - lam) = slerpCoeff₁ θ lam := by
  simp only [slerpCoeff₀, slerpCoeff₁, sub_sub_cancel]

/-- Reflecting `lam` to `1 - lam` swaps `slerpCoeff₁` into `slerpCoeff₀`. -/
theorem slerpCoeff₁_one_sub (θ lam : ℝ) :
    slerpCoeff₁ θ (1 - lam) = slerpCoeff₀ θ lam :=
  (rfl)

/-- At `lam = 0`, `slerpCoeff₀ θ 0 = 1` whenever `Real.sinc θ ≠ 0`. -/
@[simp]
theorem slerpCoeff₀_eval_zero {θ : ℝ} (hθ : Real.sinc θ ≠ 0) :
    slerpCoeff₀ θ 0 = 1 := by
  simp only [slerpCoeff₀, sub_zero, one_mul, div_self hθ]

/-- At `lam = 0`, `slerpCoeff₁ θ 0 = 0`. -/
@[simp]
theorem slerpCoeff₁_eval_zero (θ : ℝ) :
    slerpCoeff₁ θ 0 = 0 := by
  simp only [slerpCoeff₁, zero_mul, zero_div]

/-- At `lam = 1`, `slerpCoeff₀ θ 1 = 0`. -/
@[simp]
theorem slerpCoeff₀_eval_one (θ : ℝ) :
    slerpCoeff₀ θ 1 = 0 := by
  simp only [slerpCoeff₀, sub_self, zero_mul, zero_div]

/-- At `lam = 1`, `slerpCoeff₁ θ 1 = 1` whenever `Real.sinc θ ≠ 0`. -/
@[simp]
theorem slerpCoeff₁_eval_one {θ : ℝ} (hθ : Real.sinc θ ≠ 0) :
    slerpCoeff₁ θ 1 = 1 := by
  simp only [slerpCoeff₁, one_mul, div_self hθ]

/-- For nonzero angle `θ ≠ 0`, `slerpCoeff₀ θ lam` equals `sin ((1 - lam) * θ) / sin θ`. -/
theorem slerpCoeff₀_eq_sin_div {θ : ℝ} (hθ : θ ≠ 0) (lam : ℝ) :
    slerpCoeff₀ θ lam = Real.sin ((1 - lam) * θ) / Real.sin θ := by
  rw [slerpCoeff₀, Real.sinc_of_ne_zero hθ, div_div_eq_mul_div,
    show (1 - lam) * Real.sinc ((1 - lam) * θ) * θ =
      ((1 - lam) * θ) * Real.sinc ((1 - lam) * θ) by ring,
    Real.mul_sinc]

/-- For nonzero angle `θ ≠ 0`, `slerpCoeff₁ θ lam` equals `sin (lam * θ) / sin θ`. -/
theorem slerpCoeff₁_eq_sin_div {θ : ℝ} (hθ : θ ≠ 0) (lam : ℝ) :
    slerpCoeff₁ θ lam = Real.sin (lam * θ) / Real.sin θ := by
  rw [← slerpCoeff₀_one_sub, slerpCoeff₀_eq_sin_div hθ, sub_sub_cancel]

/-- Cosine-combination identity `slerpCoeff₀ θ lam + slerpCoeff₁ θ lam * cos θ = cos (lam * θ)`
whenever `Real.sinc θ ≠ 0`. -/
theorem slerpCoeff₀_add_slerpCoeff₁_mul_cos {θ : ℝ} (hθ : Real.sinc θ ≠ 0) (lam : ℝ) :
    slerpCoeff₀ θ lam + slerpCoeff₁ θ lam * Real.cos θ = Real.cos (lam * θ) := by
  rcases eq_or_ne θ 0 with rfl | hne
  · simp only [slerpCoeff₀_zero, slerpCoeff₁_zero, Real.cos_zero, mul_one, mul_zero,
      sub_add_cancel]
  · have hsin : Real.sin θ ≠ 0 := by
      rw [← Real.mul_sinc]
      exact mul_ne_zero hne hθ
    rw [slerpCoeff₀_eq_sin_div hne, slerpCoeff₁_eq_sin_div hne]
    have hsub : Real.sin ((1 - lam) * θ) + Real.sin (lam * θ) * Real.cos θ =
        Real.sin θ * Real.cos (lam * θ) := by
      rw [show (1 - lam) * θ = θ - lam * θ by ring, Real.sin_sub]
      ring
    field_simp [hsin]
    linarith [hsub]

/-- Dual cosine-combination identity
`slerpCoeff₀ θ lam * cos θ + slerpCoeff₁ θ lam = cos ((1 - lam) * θ)` whenever
`Real.sinc θ ≠ 0`. -/
theorem slerpCoeff₀_mul_cos_add_slerpCoeff₁ {θ : ℝ} (hθ : Real.sinc θ ≠ 0) (lam : ℝ) :
    slerpCoeff₀ θ lam * Real.cos θ + slerpCoeff₁ θ lam = Real.cos ((1 - lam) * θ) := by
  have h := slerpCoeff₀_add_slerpCoeff₁_mul_cos hθ (1 - lam)
  rw [slerpCoeff₀_one_sub, slerpCoeff₁_one_sub] at h
  linarith

/-- Whenever `Real.sinc θ ≠ 0`, the quadratic spherical norm form in `slerpCoeff₀ θ lam` and
`slerpCoeff₁ θ lam` at angle `θ` equals `1`. -/
theorem slerpCoeff_norm_sq_eq_one {θ : ℝ} (hθ : Real.sinc θ ≠ 0) (lam : ℝ) :
    slerpCoeff₀ θ lam ^ 2 + 2 * slerpCoeff₀ θ lam * slerpCoeff₁ θ lam * Real.cos θ +
      slerpCoeff₁ θ lam ^ 2 = 1 := by
  have h0 := slerpCoeff₀_add_slerpCoeff₁_mul_cos hθ lam
  have h1 := slerpCoeff₀_mul_cos_add_slerpCoeff₁ hθ lam
  have hlin : slerpCoeff₀ θ lam ^ 2 + 2 * slerpCoeff₀ θ lam * slerpCoeff₁ θ lam * Real.cos θ +
      slerpCoeff₁ θ lam ^ 2 =
      slerpCoeff₀ θ lam * (slerpCoeff₀ θ lam + slerpCoeff₁ θ lam * Real.cos θ) +
        slerpCoeff₁ θ lam * (slerpCoeff₀ θ lam * Real.cos θ + slerpCoeff₁ θ lam) := by ring
  rw [hlin, h0, h1]
  rcases eq_or_ne θ 0 with rfl | hne
  · simp only [slerpCoeff₀_zero, slerpCoeff₁_zero, mul_zero, Real.cos_zero, mul_one,
      sub_add_cancel]
  · have hsin : Real.sin θ ≠ 0 := by
      rw [← Real.mul_sinc]
      exact mul_ne_zero hne hθ
    rw [slerpCoeff₀_eq_sin_div hne, slerpCoeff₁_eq_sin_div hne]
    have hadd : Real.sin ((1 - lam) * θ) * Real.cos (lam * θ) +
        Real.sin (lam * θ) * Real.cos ((1 - lam) * θ) = Real.sin θ := by
      have hs := Real.sin_add ((1 - lam) * θ) (lam * θ)
      rw [show (1 - lam) * θ + lam * θ = θ by ring] at hs
      linarith
    field_simp [hsin]
    linarith [hadd]

/-- On the geodesic parameter domain `θ ∈ [0, π)` and `lam ∈ [0, 1]`, `slerpCoeff₁ θ lam` is
nonnegative. -/
theorem slerpCoeff₁_nonneg {θ lam : ℝ} (hθ : θ ∈ Ico 0 Real.pi) (hlam : lam ∈ Icc 0 1) :
    0 ≤ slerpCoeff₁ θ lam := by
  have hθ_sinc : 0 < Real.sinc θ := Real.sinc_pos (by rw [abs_of_nonneg hθ.1]; exact hθ.2)
  have hlamθ_nonneg : 0 ≤ lam * θ := mul_nonneg hlam.1 hθ.1
  have hlamθ_lt : lam * θ < Real.pi :=
    (mul_le_of_le_one_left hθ.1 hlam.2).trans_lt hθ.2
  have hlamθ_sinc : 0 < Real.sinc (lam * θ) :=
    Real.sinc_pos (by rw [abs_of_nonneg hlamθ_nonneg]; exact hlamθ_lt)
  exact div_nonneg (mul_nonneg hlam.1 hlamθ_sinc.le) hθ_sinc.le

/-- On the geodesic parameter domain `θ ∈ [0, π)` and `lam ∈ [0, 1]`, `slerpCoeff₀ θ lam` is
nonnegative. -/
theorem slerpCoeff₀_nonneg {θ lam : ℝ} (hθ : θ ∈ Ico 0 Real.pi) (hlam : lam ∈ Icc 0 1) :
    0 ≤ slerpCoeff₀ θ lam := by
  rw [← slerpCoeff₁_one_sub]
  exact slerpCoeff₁_nonneg hθ ⟨sub_nonneg.2 hlam.2, sub_le_self 1 hlam.1⟩

private lemma slerpCoeff_add_pos {θ lam : ℝ} (hθ : θ ∈ Ico 0 Real.pi) (hlam : lam ∈ Icc 0 1) :
    0 < slerpCoeff₀ θ lam + slerpCoeff₁ θ lam := by
  have hθ_sinc : 0 < Real.sinc θ := Real.sinc_pos (by rw [abs_of_nonneg hθ.1]; exact hθ.2)
  rcases hlam.1.eq_or_lt with rfl | hlam_pos
  · simp only [slerpCoeff₀_eval_zero hθ_sinc.ne', slerpCoeff₁_eval_zero, add_zero, zero_lt_one]
  · have hlamθ_sinc : 0 < Real.sinc (lam * θ) :=
      Real.sinc_pos (by
        rw [abs_of_nonneg (mul_nonneg hlam_pos.le hθ.1)]
        exact (mul_le_of_le_one_left hθ.1 hlam.2).trans_lt hθ.2)
    have h1 : 0 < slerpCoeff₁ θ lam := div_pos (mul_pos hlam_pos hlamθ_sinc) hθ_sinc
    linarith [slerpCoeff₀_nonneg hθ hlam]

end SlerpCoeffs

/-! ### Unit-Sphere Inner Product and Geodesic Angle Lemmas -/

section UnitSphereAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- No point on the unit sphere `sphere (0 : E) 1` equals its own antipode. -/
theorem unitSphere_ne_neg_self (x : sphere (0 : E) 1) : x ≠ -x := by
  intro h
  have hcoe : (x : E) = -(x : E) := congrArg Subtype.val h
  have hnorm : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hzero : (x : E) = 0 := by
    have h2 : (2 : ℝ) • (x : E) = 0 := by
      rw [two_smul]
      nth_rw 2 [hcoe]
      exact add_neg_cancel (x : E)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The inner product of any two points on `sphere (0 : E) 1` lies in `[-1, 1]`. -/
theorem inner_unitSphere_mem_Icc (x y : sphere (0 : E) 1) :
    ⟪(x : E), (y : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le]
  simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (x : E) (y : E)

/-- Two unit vectors have inner product `1` if and only if they are equal. -/
theorem inner_unitSphere_eq_one_iff (x y : sphere (0 : E) 1) :
    ⟪(x : E), (y : E)⟫ = 1 ↔ x = y := by
  rw [inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y),
    Subtype.ext_iff]

/-- Two unit vectors have inner product `-1` if and only if they are antipodal (`x = -y`). -/
theorem inner_unitSphere_eq_neg_one_iff (x y : sphere (0 : E) 1) :
    ⟪(x : E), (y : E)⟫ = -1 ↔ x = -y := by
  have h := inner_unitSphere_eq_one_iff x (-y)
  rw [coe_neg_sphere, inner_neg_right, neg_eq_iff_eq_neg] at h
  exact h

/-- `Real.arccos ⟪(x : E), (y : E)⟫ = 0` if and only if `x = y`. -/
theorem arccos_inner_eq_zero_iff (x y : sphere (0 : E) 1) :
    Real.arccos ⟪(x : E), (y : E)⟫ = 0 ↔ x = y := by
  rw [Real.arccos_eq_zero]
  exact ⟨fun h ↦ (inner_unitSphere_eq_one_iff x y).1
      (le_antisymm (inner_unitSphere_mem_Icc x y).2 h),
    fun h ↦ by rw [(inner_unitSphere_eq_one_iff x y).2 h]⟩

/-- `Real.arccos ⟪(x : E), (y : E)⟫ = π` if and only if `x = -y`. -/
theorem arccos_inner_eq_pi_iff (x y : sphere (0 : E) 1) :
    Real.arccos ⟪(x : E), (y : E)⟫ = Real.pi ↔ x = -y := by
  rw [Real.arccos_eq_pi]
  exact ⟨fun h ↦ (inner_unitSphere_eq_neg_one_iff x y).1
      (le_antisymm h (inner_unitSphere_mem_Icc x y).1),
    fun h ↦ by rw [(inner_unitSphere_eq_neg_one_iff x y).2 h]⟩

/-- When `x ≠ -y`, the geodesic angle `Real.arccos ⟪(x : E), (y : E)⟫` lies in `[0, π)`. -/
theorem arccos_inner_mem_Ico_of_ne_neg {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    Real.arccos ⟪(x : E), (y : E)⟫ ∈ Ico 0 Real.pi :=
  ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).lt_of_ne (mt (arccos_inner_eq_pi_iff x y).1 hxy)⟩

/-- When `x ≠ -y`, `Real.sinc (Real.arccos ⟪(x : E), (y : E)⟫)` is strictly positive. -/
theorem sinc_arccos_inner_pos_of_ne_neg {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    0 < Real.sinc (Real.arccos ⟪(x : E), (y : E)⟫) := by
  have hθ := arccos_inner_mem_Ico_of_ne_neg hxy
  exact Real.sinc_pos (by rw [abs_of_nonneg hθ.1]; exact hθ.2)

/-- When `x ≠ y` and `x ≠ -y`, `Real.sin (Real.arccos ⟪(x : E), (y : E)⟫)` is strictly positive. -/
theorem sin_arccos_inner_pos_of_ne_of_ne_neg {x y : sphere (0 : E) 1}
    (hne : x ≠ y) (hneg : x ≠ -y) :
    0 < Real.sin (Real.arccos ⟪(x : E), (y : E)⟫) := by
  have hθ := arccos_inner_mem_Ico_of_ne_neg hneg
  have hθ0 : 0 < Real.arccos ⟪(x : E), (y : E)⟫ :=
    hθ.1.lt_of_ne' (mt (arccos_inner_eq_zero_iff x y).1 hne)
  exact Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2

/-- For non-antipodal unit vectors `x ≠ -y`, the SLERP combination
`slerpCoeff₀ θ lam • x + slerpCoeff₁ θ lam • y` has unit norm for every `lam : ℝ`. -/
theorem norm_slerpCoeff_smul_add_eq_one {x y : sphere (0 : E) 1} (hxy : x ≠ -y) (lam : ℝ) :
    ‖slerpCoeff₀ (Real.arccos ⟪(x : E), (y : E)⟫) lam • (x : E) +
      slerpCoeff₁ (Real.arccos ⟪(x : E), (y : E)⟫) lam • (y : E)‖ = 1 := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hcos : Real.cos θ = ⟪(x : E), (y : E)⟫ :=
    Real.cos_arccos (inner_unitSphere_mem_Icc x y).1 (inner_unitSphere_mem_Icc x y).2
  have hsinc : Real.sinc θ ≠ 0 := (sinc_arccos_inner_pos_of_ne_neg hxy).ne'
  have hsq : ‖slerpCoeff₀ θ lam • (x : E) + slerpCoeff₁ θ lam • (y : E)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, ← hcos]
    linarith [slerpCoeff_norm_sq_eq_one hsinc lam]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

private lemma norm_sub_unitSphere_eq_two_mul_sin_half (x y : sphere (0 : E) 1) :
    ‖(x : E) - (y : E)‖ = 2 * Real.sin (Real.arccos ⟪(x : E), (y : E)⟫ / 2) := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (Real.arccos_nonneg _) zero_le_two)
      (by linarith [Real.arccos_le_pi ⟪(x : E), (y : E)⟫, Real.pi_pos])
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le hsin_nonneg), norm_sub_sq_real,
    norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]
  have hcos : ⟪(x : E), (y : E)⟫ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 : Real.cos θ = ⟪(x : E), (y : E)⟫ :=
      Real.cos_arccos (inner_unitSphere_mem_Icc x y).1 (inner_unitSphere_mem_Icc x y).2
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos]
  ring

/-- Jordan chordal-angle bound on `sphere (0 : E) 1`:
`Real.arccos ⟪(x : E), (y : E)⟫ ≤ (Real.pi / 2) * ‖(x : E) - (y : E)‖`. -/
theorem arccos_inner_le_pi_div_two_mul_norm_sub (x y : sphere (0 : E) 1) :
    Real.arccos ⟪(x : E), (y : E)⟫ ≤ (Real.pi / 2) * ‖(x : E) - (y : E)‖ := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have h0 : 0 ≤ θ / 2 := div_nonneg (Real.arccos_nonneg _) zero_le_two
  have hpi : θ / 2 ≤ Real.pi / 2 := div_le_div_of_nonneg_right (Real.arccos_le_pi _) zero_le_two
  have hjordan := Real.mul_le_sin h0 hpi
  have hmul : θ ≤ Real.pi * Real.sin (θ / 2) := by
    have hpos : 0 < Real.pi := Real.pi_pos
    have h1 : Real.pi * (2 / Real.pi * (θ / 2)) ≤ Real.pi * Real.sin (θ / 2) :=
      mul_le_mul_of_nonneg_left hjordan hpos.le
    have h2 : Real.pi * (2 / Real.pi * (θ / 2)) = θ := by
      field_simp [hpos.ne']
    linarith
  rw [norm_sub_unitSphere_eq_two_mul_sin_half]
  linarith

end UnitSphereAngle

/-! ### Spherical Linear Interpolation (`slerp`) -/

section Slerp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical linear interpolation on `sphere (0 : E) 1`: returns `x` when `x = -y`, and otherwise
returns `slerpCoeff₀ θ lam • x + slerpCoeff₁ θ lam • y` on the unit sphere where
`θ = Real.arccos ⟪(x : E), (y : E)⟫`. -/
noncomputable def slerp (x y : sphere (0 : E) 1) (lam : ℝ) : sphere (0 : E) 1 :=
  @dite _ (x = -y) (Classical.propDecidable _) (fun _ ↦ x) (fun h ↦
    ⟨slerpCoeff₀ (Real.arccos ⟪(x : E), (y : E)⟫) lam • (x : E) +
        slerpCoeff₁ (Real.arccos ⟪(x : E), (y : E)⟫) lam • (y : E),
      mem_sphere_zero_iff_norm.2 (norm_slerpCoeff_smul_add_eq_one h lam)⟩)

/-- Definitional unfolding of `Metric.slerp`. -/
theorem slerp_def (x y : sphere (0 : E) 1) (lam : ℝ) :
    slerp x y lam =
      @dite _ (x = -y) (Classical.propDecidable _) (fun _ ↦ x) (fun h ↦
        ⟨slerpCoeff₀ (Real.arccos ⟪(x : E), (y : E)⟫) lam • (x : E) +
            slerpCoeff₁ (Real.arccos ⟪(x : E), (y : E)⟫) lam • (y : E),
          mem_sphere_zero_iff_norm.2 (norm_slerpCoeff_smul_add_eq_one h lam)⟩) :=
  (rfl)

/-- For antipodal points `x = -y`, `slerp x y lam` returns `x`. -/
theorem slerp_of_eq_neg {x y : sphere (0 : E) 1} (hxy : x = -y) (lam : ℝ) :
    slerp x y lam = x := by
  rw [slerp_def, dite_eq_left hxy]

/-- Ambient vector formula for `slerp x y lam` when `x ≠ -y`. -/
theorem coe_slerp_of_ne_neg {x y : sphere (0 : E) 1} (hxy : x ≠ -y) (lam : ℝ) :
    (slerp x y lam : E) =
      slerpCoeff₀ (Real.arccos ⟪(x : E), (y : E)⟫) lam • (x : E) +
        slerpCoeff₁ (Real.arccos ⟪(x : E), (y : E)⟫) lam • (y : E) := by
  rw [slerp_def, dite_eq_right hxy]

/-- Classical sine-quotient formula for `(slerp x y lam : E)` when `x ≠ y` and `x ≠ -y`. -/
theorem coe_slerp_of_ne_of_ne_neg {x y : sphere (0 : E) 1} (hne : x ≠ y) (hneg : x ≠ -y)
    (lam : ℝ) :
    (slerp x y lam : E) =
      (Real.sin ((1 - lam) * Real.arccos ⟪(x : E), (y : E)⟫) /
          Real.sin (Real.arccos ⟪(x : E), (y : E)⟫)) • (x : E) +
        (Real.sin (lam * Real.arccos ⟪(x : E), (y : E)⟫) /
          Real.sin (Real.arccos ⟪(x : E), (y : E)⟫)) • (y : E) := by
  have hθ : Real.arccos ⟪(x : E), (y : E)⟫ ≠ 0 := mt (arccos_inner_eq_zero_iff x y).1 hne
  rw [coe_slerp_of_ne_neg hneg, slerpCoeff₀_eq_sin_div hθ, slerpCoeff₁_eq_sin_div hθ]

/-- Interpolating a unit vector `x` with itself returns `x` for every `lam : ℝ`. -/
@[simp, grind =]
theorem slerp_self (x : sphere (0 : E) 1) (lam : ℝ) :
    slerp x x lam = x := by
  apply Subtype.ext
  rw [coe_slerp_of_ne_neg (unitSphere_ne_neg_self x),
    (arccos_inner_eq_zero_iff x x).2 rfl, slerpCoeff₀_zero, slerpCoeff₁_zero, ← add_smul,
    sub_add_cancel, one_smul]

/-- At parameter `0`, `slerp x y 0 = x` for all `x, y : sphere (0 : E) 1`. -/
@[simp, grind =]
theorem slerp_zero (x y : sphere (0 : E) 1) :
    slerp x y 0 = x := by
  by_cases hxy : x = -y
  · exact slerp_of_eq_neg hxy 0
  · apply Subtype.ext
    rw [coe_slerp_of_ne_neg hxy, slerpCoeff₀_eval_zero (sinc_arccos_inner_pos_of_ne_neg hxy).ne',
      slerpCoeff₁_eval_zero, one_smul, zero_smul, add_zero]

/-- At parameter `1`, `slerp x y 1 = y` whenever `x ≠ -y`. -/
@[simp]
theorem slerp_one {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    slerp x y 1 = y := by
  apply Subtype.ext
  rw [coe_slerp_of_ne_neg hxy, slerpCoeff₀_eval_one,
    slerpCoeff₁_eval_one (sinc_arccos_inner_pos_of_ne_neg hxy).ne', zero_smul, one_smul, zero_add]

/-- Reversal symmetry of SLERP: `slerp x y (1 - lam) = slerp y x lam` whenever `x ≠ -y`. -/
theorem slerp_symm {x y : sphere (0 : E) 1} (hxy : x ≠ -y) (lam : ℝ) :
    slerp x y (1 - lam) = slerp y x lam := by
  have hyx : y ≠ -x := fun h ↦ hxy (by rw [h, neg_neg])
  apply Subtype.ext
  rw [coe_slerp_of_ne_neg hxy, coe_slerp_of_ne_neg hyx, real_inner_comm (y : E) (x : E),
    slerpCoeff₀_one_sub, slerpCoeff₁_one_sub, add_comm]

/-- Double-step reflection formula: `(slerp x y 2 : E) = (2 * ⟪(x : E), (y : E)⟫) • (y : E) - x`
whenever `x ≠ -y`. -/
theorem coe_slerp_two {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    (slerp x y 2 : E) = (2 * ⟪(x : E), (y : E)⟫) • (y : E) - (x : E) := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hsinc : Real.sinc θ ≠ 0 := (sinc_arccos_inner_pos_of_ne_neg hxy).ne'
  have hcos : Real.cos θ = ⟪(x : E), (y : E)⟫ :=
    Real.cos_arccos (inner_unitSphere_mem_Icc x y).1 (inner_unitSphere_mem_Icc x y).2
  have hc0 : slerpCoeff₀ θ 2 = -1 := by
    rw [slerpCoeff₀, show (1 - 2 : ℝ) * θ = -θ by ring, Real.sinc_neg]
    field_simp [hsinc]
    ring
  have hc1 : slerpCoeff₁ θ 2 = 2 * ⟪(x : E), (y : E)⟫ := by
    rw [slerpCoeff₁, Real.sinc_two_mul, hcos]
    field_simp [hsinc]
  rw [coe_slerp_of_ne_neg hxy, hc0, hc1, neg_one_smul, sub_eq_add_neg, add_comm]

/-- For any two unit vectors `x, y : sphere (0 : E) 1`, the chordal sum norm equals
`2 * Real.cos (Real.arccos ⟪(x : E), (y : E)⟫ / 2)`. -/
theorem norm_add_unitSphere_eq_two_mul_cos_half (x y : sphere (0 : E) 1) :
    ‖(x : E) + (y : E)‖ = 2 * Real.cos (Real.arccos ⟪(x : E), (y : E)⟫ / 2) := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hcos_nonneg : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.arccos_nonneg ⟪(x : E), (y : E)⟫, Real.pi_pos],
      div_le_div_of_nonneg_right (Real.arccos_le_pi _) zero_le_two⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le hcos_nonneg), norm_add_sq_real,
    norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]
  have hcos : ⟪(x : E), (y : E)⟫ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have h1 : Real.cos θ = ⟪(x : E), (y : E)⟫ :=
      Real.cos_arccos (inner_unitSphere_mem_Icc x y).1 (inner_unitSphere_mem_Icc x y).2
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith
  rw [hcos]
  ring

/-- Trigonometric midpoint formula for `slerp x y (1 / 2)` when `x ≠ -y`. -/
theorem coe_slerp_half {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    (slerp x y (1 / 2) : E) =
      (1 / (2 * Real.cos (Real.arccos ⟪(x : E), (y : E)⟫ / 2))) • ((x : E) + (y : E)) := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hθ := arccos_inner_mem_Ico_of_ne_neg hxy
  have hhalf_sinc : Real.sinc (θ / 2) ≠ 0 :=
    (Real.sinc_pos (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2, Real.pi_pos])).ne'
  have hhalf_cos : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have hc1 : slerpCoeff₁ θ (1 / 2) = 1 / (2 * Real.cos (θ / 2)) := by
    rw [slerpCoeff₁, show (1 / 2 : ℝ) * θ = θ / 2 by ring,
      show Real.sinc θ = Real.sinc (2 * (θ / 2)) by ring_nf, Real.sinc_two_mul]
    field_simp [hhalf_sinc, hhalf_cos]
  have hc0 : slerpCoeff₀ θ (1 / 2) = 1 / (2 * Real.cos (θ / 2)) := by
    rw [← slerpCoeff₁_one_sub, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hc1]
  rw [coe_slerp_of_ne_neg hxy, hc0, hc1, ← smul_add]

/-- Normalized chord-midpoint formula `(slerp x y (1 / 2) : E) = ‖x + y‖⁻¹ • (x + y)` when
`x ≠ -y`. -/
theorem coe_slerp_half_eq_inv_norm_smul {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    (slerp x y (1 / 2) : E) = ‖(x : E) + (y : E)‖⁻¹ • ((x : E) + (y : E)) := by
  rw [coe_slerp_half hxy, norm_add_unitSphere_eq_two_mul_cos_half, one_div]

/-- Inner product of `slerp x y lam` with the left endpoint `x` equals
`Real.cos (lam * Real.arccos ⟪(x : E), (y : E)⟫)` whenever `x ≠ -y`. -/
theorem inner_slerp_left {x y : sphere (0 : E) 1} (hxy : x ≠ -y) (lam : ℝ) :
    ⟪(slerp x y lam : E), (x : E)⟫ = Real.cos (lam * Real.arccos ⟪(x : E), (y : E)⟫) := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hsinc : Real.sinc θ ≠ 0 := (sinc_arccos_inner_pos_of_ne_neg hxy).ne'
  have hcos : ⟪(y : E), (x : E)⟫ = Real.cos θ := by
    rw [real_inner_comm]
    exact (Real.cos_arccos (inner_unitSphere_mem_Icc x y).1 (inner_unitSphere_mem_Icc x y).2).symm
  rw [coe_slerp_of_ne_neg hxy, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one, hcos]
  exact slerpCoeff₀_add_slerpCoeff₁_mul_cos hsinc lam

/-- Inner product of `slerp x y lam` with the right endpoint `y` equals
`Real.cos ((1 - lam) * Real.arccos ⟪(x : E), (y : E)⟫)` whenever `x ≠ -y`. -/
theorem inner_slerp_right {x y : sphere (0 : E) 1} (hxy : x ≠ -y) (lam : ℝ) :
    ⟪(slerp x y lam : E), (y : E)⟫ = Real.cos ((1 - lam) * Real.arccos ⟪(x : E), (y : E)⟫) := by
  have hyx : y ≠ -x := fun h ↦ hxy (by rw [h, neg_neg])
  have h := inner_slerp_left hyx (1 - lam)
  rw [← slerp_symm hxy, sub_sub_cancel, real_inner_comm (x : E) (y : E)] at h
  exact h

/-- Any two unit vectors in the same open hemisphere `0 < ⟪·, q⟫` are non-antipodal. -/
theorem ne_neg_of_inner_pos {x y : sphere (0 : E) 1} {q : E}
    (hx : 0 < ⟪(x : E), q⟫) (hy : 0 < ⟪(y : E), q⟫) :
    x ≠ -y := by
  intro hxy
  rw [hxy, coe_neg_sphere, inner_neg_left] at hx
  linarith

/-- Open hemispheres are geodesically convex under `slerp`: if `0 < ⟪(x : E), q⟫`,
`0 < ⟪(y : E), q⟫`, and `lam ∈ Set.Icc 0 1`, then `0 < ⟪(slerp x y lam : E), q⟫`. -/
theorem inner_slerp_pos_of_mem_openHemisphere {x y : sphere (0 : E) 1} {q : E} {lam : ℝ}
    (hx : 0 < ⟪(x : E), q⟫) (hy : 0 < ⟪(y : E), q⟫) (hlam : lam ∈ Icc 0 1) :
    0 < ⟪(slerp x y lam : E), q⟫ := by
  have hxy : x ≠ -y := ne_neg_of_inner_pos hx hy
  have hθ := arccos_inner_mem_Ico_of_ne_neg hxy
  have hc0 := slerpCoeff₀_nonneg hθ hlam
  have hc1 := slerpCoeff₁_nonneg hθ hlam
  have hpos := slerpCoeff_add_pos hθ hlam
  rw [coe_slerp_of_ne_neg hxy, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hm : 0 < min ⟪(x : E), q⟫ ⟪(y : E), q⟫ := lt_min hx hy
  have hle : (slerpCoeff₀ (Real.arccos ⟪(x : E), (y : E)⟫) lam +
      slerpCoeff₁ (Real.arccos ⟪(x : E), (y : E)⟫) lam) * min ⟪(x : E), q⟫ ⟪(y : E), q⟫ ≤
      slerpCoeff₀ (Real.arccos ⟪(x : E), (y : E)⟫) lam * ⟪(x : E), q⟫ +
        slerpCoeff₁ (Real.arccos ⟪(x : E), (y : E)⟫) lam * ⟪(y : E), q⟫ := by
    have h0 := mul_le_mul_of_nonneg_left (min_le_left ⟪(x : E), q⟫ ⟪(y : E), q⟫) hc0
    have h1 := mul_le_mul_of_nonneg_left (min_le_right ⟪(x : E), q⟫ ⟪(y : E), q⟫) hc1
    linarith
  exact lt_of_lt_of_le (mul_pos hpos hm) hle

/-- Set-level geodesic convexity of `Metric.openHemisphere` under `Metric.slerp` for
`lam ∈ Set.Icc 0 1`. -/
theorem slerp_mem_openHemisphere {x y : sphere (0 : E) 1} {q : E} {lam : ℝ}
    (hx : x ∈ openHemisphere q) (hy : y ∈ openHemisphere q) (hlam : lam ∈ Icc 0 1) :
    slerp x y lam ∈ openHemisphere q :=
  mem_openHemisphere.2
    (inner_slerp_pos_of_mem_openHemisphere (mem_openHemisphere.1 hx) (mem_openHemisphere.1 hy) hlam)

/-- Exact chordal displacement from the left endpoint: for `x ≠ -y`,
`‖(slerp x y lam : E) - (x : E)‖ = 2 * |Real.sin (lam * Real.arccos ⟪(x : E), (y : E)⟫ / 2)|`. -/
theorem norm_slerp_sub_left {x y : sphere (0 : E) 1} (hxy : x ≠ -y) (lam : ℝ) :
    ‖(slerp x y lam : E) - (x : E)‖ =
      2 * |Real.sin (lam * Real.arccos ⟪(x : E), (y : E)⟫ / 2)| := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real,
    norm_eq_of_mem_sphere (slerp x y lam), norm_eq_of_mem_sphere x, inner_slerp_left hxy]
  have hcos : Real.cos (lam * θ) = 1 - 2 * Real.sin (lam * θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (lam * θ / 2)
    rw [show 2 * (lam * θ / 2) = lam * θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (lam * θ / 2)]
  rw [hcos, mul_pow, sq_abs]
  ring

/-- Global chordal Lipschitz bound: for all `x, y : sphere (0 : E) 1` and `lam : ℝ`,
`‖(slerp x y lam : E) - (x : E)‖ ≤ |lam| * (Real.pi / 2) * ‖(x : E) - (y : E)‖`. -/
theorem norm_slerp_sub_left_le (x y : sphere (0 : E) 1) (lam : ℝ) :
    ‖(slerp x y lam : E) - (x : E)‖ ≤ |lam| * (Real.pi / 2) * ‖(x : E) - (y : E)‖ := by
  by_cases hxy : x = -y
  · rw [slerp_of_eq_neg hxy, sub_self, norm_zero]
    positivity
  · set θ := Real.arccos ⟪(x : E), (y : E)⟫
    have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
    rw [norm_slerp_sub_left hxy]
    have hsin : 2 * |Real.sin (lam * θ / 2)| ≤ |lam| * θ := by
      have h1 : |Real.sin (lam * θ / 2)| ≤ |lam * θ / 2| := Real.abs_sin_le_abs
      have h2 : |lam * θ / 2| = |lam| * θ / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg hθ_nn]
        norm_num
      linarith
    have hθ := arccos_inner_le_pi_div_two_mul_norm_sub x y
    calc
      2 * |Real.sin (lam * θ / 2)| ≤ |lam| * θ := hsin
      _ ≤ |lam| * ((Real.pi / 2) * ‖(x : E) - (y : E)‖) :=
        mul_le_mul_of_nonneg_left hθ (abs_nonneg lam)
      _ = |lam| * (Real.pi / 2) * ‖(x : E) - (y : E)‖ := by ring

/-- Joint continuity of `(x, y, lam) ↦ (slerp x y lam : E)` at every `(x₀, y₀, lam₀)` satisfying
`x₀ ≠ -y₀`. -/
theorem continuousAt_coe_slerp {x₀ y₀ : sphere (0 : E) 1} (hxy : x₀ ≠ -y₀) (lam₀ : ℝ) :
    ContinuousAt (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 × ℝ ↦ (slerp p.1 p.2.1 p.2.2 : E))
      (x₀, y₀, lam₀) := by
  let θfn : sphere (0 : E) 1 × sphere (0 : E) 1 × ℝ → ℝ :=
    fun p ↦ Real.arccos ⟪(p.1 : E), (p.2.1 : E)⟫
  let g : sphere (0 : E) 1 × sphere (0 : E) 1 × ℝ → E :=
    fun p ↦ slerpCoeff₀ (θfn p) p.2.2 • (p.1 : E) + slerpCoeff₁ (θfn p) p.2.2 • (p.2.1 : E)
  have hopen : IsOpen {p : sphere (0 : E) 1 × sphere (0 : E) 1 × ℝ | p.1 ≠ -p.2.1} :=
    isOpen_ne_fun continuous_fst (continuous_fst.comp continuous_snd).neg
  have hev : (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 × ℝ ↦ (slerp p.1 p.2.1 p.2.2 : E))
      =ᶠ[𝓝 (x₀, y₀, lam₀)] g := by
    filter_upwards [hopen.mem_nhds hxy] with p hp
    exact coe_slerp_of_ne_neg hp p.2.2
  have hθ_cont : Continuous θfn := by fun_prop
  have hsinc_ne : Real.sinc (θfn (x₀, y₀, lam₀)) ≠ 0 :=
    (sinc_arccos_inner_pos_of_ne_neg hxy).ne'
  have hc0_cont : ContinuousAt (fun p ↦ slerpCoeff₀ (θfn p) p.2.2) (x₀, y₀, lam₀) := by
    change ContinuousAt
      (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 × ℝ ↦
        (1 - p.2.2) * Real.sinc ((1 - p.2.2) * θfn p) / Real.sinc (θfn p))
      (x₀, y₀, lam₀)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hsinc_ne
  have hc1_cont : ContinuousAt (fun p ↦ slerpCoeff₁ (θfn p) p.2.2) (x₀, y₀, lam₀) := by
    change ContinuousAt
      (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 × ℝ ↦
        p.2.2 * Real.sinc (p.2.2 * θfn p) / Real.sinc (θfn p))
      (x₀, y₀, lam₀)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hsinc_ne
  have hg_cont : ContinuousAt g (x₀, y₀, lam₀) :=
    (hc0_cont.smul (continuous_subtypeVal.comp continuous_fst).continuousAt).add
      (hc1_cont.smul
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).continuousAt)
  exact hg_cont.congr_of_eventuallyEq hev

/-- Joint continuity of `(x, y, lam) ↦ slerp x y lam` into `sphere (0 : E) 1` at `(x₀, y₀, lam₀)`
when `x₀ ≠ -y₀`. -/
theorem continuousAt_slerp {x₀ y₀ : sphere (0 : E) 1} (hxy : x₀ ≠ -y₀) (lam₀ : ℝ) :
    ContinuousAt (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 × ℝ ↦ slerp p.1 p.2.1 p.2.2)
      (x₀, y₀, lam₀) :=
  Topology.IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_coe_slerp hxy lam₀)

end Slerp

/-! ### Spherical Logarithmic Map (`sphereLog`) -/

section SphereLog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical logarithmic map at `x : sphere (0 : E) 1`: returns `0` when `x = -y`, and otherwise
returns `(1 / Real.sinc (Real.arccos ⟪(x : E), (y : E)⟫)) • ((y : E) - ⟪(x : E), (y : E)⟫ • x)`. -/
noncomputable def sphereLog (x y : sphere (0 : E) 1) : E :=
  @ite _ (x = -y) (Classical.propDecidable _) 0
    ((1 / Real.sinc (Real.arccos ⟪(x : E), (y : E)⟫)) •
      ((y : E) - ⟪(x : E), (y : E)⟫ • (x : E)))

/-- Definitional unfolding of `Metric.sphereLog`. -/
theorem sphereLog_def (x y : sphere (0 : E) 1) :
    sphereLog x y =
      @ite _ (x = -y) (Classical.propDecidable _) 0
        ((1 / Real.sinc (Real.arccos ⟪(x : E), (y : E)⟫)) •
          ((y : E) - ⟪(x : E), (y : E)⟫ • (x : E))) :=
  (rfl)

/-- Unfolding of `sphereLog x y` away from the antipode `x ≠ -y`. -/
theorem sphereLog_of_ne_neg {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    sphereLog x y =
      (1 / Real.sinc (Real.arccos ⟪(x : E), (y : E)⟫)) •
        ((y : E) - ⟪(x : E), (y : E)⟫ • (x : E)) := by
  rw [sphereLog_def, ite_eq_right hxy]

/-- Classical sine-quotient formula `(θ / sin θ) • (y - ⟪x, y⟫ • x)` for `sphereLog x y` when
`x ≠ y` and `x ≠ -y`. -/
theorem sphereLog_of_ne_of_ne_neg {x y : sphere (0 : E) 1} (hne : x ≠ y) (hneg : x ≠ -y) :
    sphereLog x y =
      (Real.arccos ⟪(x : E), (y : E)⟫ / Real.sin (Real.arccos ⟪(x : E), (y : E)⟫)) •
        ((y : E) - ⟪(x : E), (y : E)⟫ • (x : E)) := by
  have hθ : Real.arccos ⟪(x : E), (y : E)⟫ ≠ 0 := mt (arccos_inner_eq_zero_iff x y).1 hne
  rw [sphereLog_of_ne_neg hneg, Real.sinc_of_ne_zero hθ, one_div_div]

/-- `sphereLog x x` vanishes for every `x : sphere (0 : E) 1`. -/
@[simp, grind =]
theorem sphereLog_self (x : sphere (0 : E) 1) :
    sphereLog x x = 0 := by
  rw [sphereLog_of_ne_neg (unitSphere_ne_neg_self x), real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, one_smul, sub_self, smul_zero]

/-- `sphereLog x y` is orthogonal to `x` for all `x, y : sphere (0 : E) 1`. -/
@[simp]
theorem inner_sphereLog_self (x y : sphere (0 : E) 1) :
    ⟪(x : E), sphereLog x y⟫ = 0 := by
  by_cases hxy : x = -y
  · rw [sphereLog_def, ite_eq_left hxy, inner_zero_right]
  · rw [sphereLog_of_ne_neg hxy, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one, sub_self, mul_zero]

/-- `sphereLog x y` belongs to the tangent hyperplane `sphereTangentSpace x`. -/
theorem mem_sphereTangentSpace_sphereLog (x y : sphere (0 : E) 1) :
    sphereLog x y ∈ sphereTangentSpace x :=
  mem_sphereTangentSpace.2 (inner_sphereLog_self x y)

/-- For `x ≠ -y`, the norm of `sphereLog x y` recovers the geodesic angle
`Real.arccos ⟪(x : E), (y : E)⟫`. -/
theorem norm_sphereLog {x y : sphere (0 : E) 1} (hxy : x ≠ -y) :
    ‖sphereLog x y‖ = Real.arccos ⟪(x : E), (y : E)⟫ := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hsinc_pos : 0 < Real.sinc θ := sinc_arccos_inner_pos_of_ne_neg hxy
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hcos : Real.cos θ = ⟪(x : E), (y : E)⟫ :=
    Real.cos_arccos (inner_unitSphere_mem_Icc x y).1 (inner_unitSphere_mem_Icc x y).2
  have hyx : ⟪(y : E), (x : E)⟫ = Real.cos θ := by rw [real_inner_comm, hcos]
  have hproj_norm : ‖(y : E) - ⟪(x : E), (y : E)⟫ • (x : E)‖ = Real.sin θ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hsin_nonneg, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one, sq_abs, real_inner_smul_right,
      hyx, ← hcos]
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [sphereLog_of_ne_neg hxy, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hsinc_pos.le),
    hproj_norm, ← Real.mul_sinc]
  field_simp [hsinc_pos.ne']

end SphereLog

/-! ### Concrete Benchmarks and Antipodal Sharpness on `EuclideanSpace ℝ (Fin 3)` -/

section EuclideanFinThreeBenchmarks

/-- On `EuclideanSpace ℝ (Fin 3)`, the SLERP midpoint between `e₀ = (1, 0, 0)` and `e₁ = (0, 1, 0)`
equals `(√2 / 2) • (e₀ + e₁)`. -/
theorem coe_slerp_euclideanFinThree_half :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    (slerp e₀ e₁ (1 / 2) : EuclideanSpace ℝ (Fin 3)) =
      (√2 / 2) • ((e₀ : EuclideanSpace ℝ (Fin 3)) + (e₁ : EuclideanSpace ℝ (Fin 3))) := by
  intro e₀ e₁
  have hinner : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have hneg : e₀ ≠ -e₁ := by
    intro h
    have h1 : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = -1 :=
      (inner_unitSphere_eq_neg_one_iff e₀ e₁).2 h
    linarith
  rw [coe_slerp_half hneg, hinner, Real.arccos_zero,
    show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have h2 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  congr 1
  calc
    1 / (2 * (√2 / 2)) = 1 / √2 := by ring
    _ = √2 / 2 := by
      rw [div_eq_div_iff h2 two_ne_zero, one_mul, Real.mul_self_sqrt zero_le_two]

/-- On `EuclideanSpace ℝ (Fin 3)`, the spherical logarithm `sphereLog e₀ e₁` equals
`(π / 2) • e₁`, lies in `sphereTangentSpace e₀`, and has norm `π / 2`. -/
theorem sphereLog_euclideanFinThree_ortho :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    sphereLog e₀ e₁ = (Real.pi / 2) • (e₁ : EuclideanSpace ℝ (Fin 3)) ∧
      sphereLog e₀ e₁ ∈ sphereTangentSpace e₀ ∧
      ‖sphereLog e₀ e₁‖ = Real.pi / 2 := by
  intro e₀ e₁
  have hinner : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have hne : e₀ ≠ e₁ := fun h ↦ by
    have h1 := (inner_unitSphere_eq_one_iff e₀ e₁).2 h
    linarith
  have hneg : e₀ ≠ -e₁ := fun h ↦ by
    have h1 := (inner_unitSphere_eq_neg_one_iff e₀ e₁).2 h
    linarith
  refine ⟨?_, mem_sphereTangentSpace_sphereLog e₀ e₁, ?_⟩
  · rw [sphereLog_of_ne_of_ne_neg hne hneg, hinner, Real.arccos_zero, Real.sin_pi_div_two,
      div_one, zero_smul, sub_zero]
  · rw [norm_sphereLog hneg, hinner, Real.arccos_zero]

/-- Antipodal sharpness on `EuclideanSpace ℝ (Fin 3)`: at `y = -e₀`, `slerp e₀ (-e₀) 1 = e₀ ≠ -e₀`
and `‖sphereLog e₀ (-e₀)‖ = 0 ≠ Real.arccos ⟪(e₀ : _), (-e₀ : _)⟫`, showing that the
non-antipodality hypothesis `x ≠ -y` in `slerp_one` and `norm_sphereLog` cannot be dropped. -/
theorem slerp_euclideanFinThree_antipodal_one_ne :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    slerp e₀ (-e₀) 1 ≠ -e₀ ∧
      ‖sphereLog e₀ (-e₀)‖ ≠
        Real.arccos ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), ((-e₀ : sphere _ 1) : _)⟫ := by
  intro e₀
  have heq : e₀ = -(-e₀) := (neg_neg e₀).symm
  refine ⟨?_, ?_⟩
  · rw [slerp_of_eq_neg heq]
    exact unitSphere_ne_neg_self e₀
  · rw [sphereLog_def, ite_eq_left heq, norm_zero,
      (arccos_inner_eq_pi_iff e₀ (-e₀)).2 heq]
    exact Real.pi_ne_zero.symm

end EuclideanFinThreeBenchmarks

end Metric
