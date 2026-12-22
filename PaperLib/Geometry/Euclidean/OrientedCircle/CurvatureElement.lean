module

public import PaperLib.Geometry.Euclidean.OrientedCircle.Basic
public import PaperLib.Geometry.Euclidean.PlanarCurve

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Curvature Elements and Canonical Closest-Point Representation

Curvature elements `{x₀, y₀, τ₀, k₀}` generating `EuclideanGeometry.OrientedCircle` in the plane
`EuclideanSpace ℝ (Fin 2)`:

* **Curvature elements**: `EuclideanGeometry.CurvatureElement`, unit tangent `(cos τ₀, sin τ₀)`,
  left unit normal `(-sin τ₀, cos τ₀)`, reversed element `CurvatureElement.reverse`, generated
  circle `CurvatureElement.toOrientedCircle`, shifted quadratic evaluation, and equivalence of
  curvature elements via pointwise polynomial equality.
* **Canonical constructors and closest representation**: `OrientedCircle.ofCenterCurvature`,
  `OrientedCircle.ofLinePointAngle`, `OrientedCircle.closestAngle`, and
  `OrientedCircle.closestElement` (together with arbitrary-angle origin-centered representation
  when `b = c = 0`).

## Main declarations

* `EuclideanGeometry.CurvatureElement`, `EuclideanGeometry.CurvatureElement.unitTangent`,
  `EuclideanGeometry.CurvatureElement.unitNormal`, `EuclideanGeometry.CurvatureElement.reverse`,
  `EuclideanGeometry.CurvatureElement.toOrientedCircle`,
  `EuclideanGeometry.CurvatureElement.toOrientedCircle_eval`,
  `EuclideanGeometry.CurvatureElement.toOrientedCircle_eq_iff_eval_eq`.
* `EuclideanGeometry.OrientedCircle.ofCenterCurvature`,
  `EuclideanGeometry.OrientedCircle.ofLinePointAngle`,
  `EuclideanGeometry.OrientedCircle.closestAngle`,
  `EuclideanGeometry.OrientedCircle.closestElement`,
  `EuclideanGeometry.OrientedCircle.closestElement_toOrientedCircle`,
  `EuclideanGeometry.OrientedCircle.origin_centered_toOrientedCircle`,
  `EuclideanGeometry.OrientedCircle.exists_curvatureElement_toOrientedCircle`.

## References

* Alexey Kurnosenko, *Apollonius problem in terms of oriented circles*, arXiv:2601.05795 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace EuclideanGeometry

/-! ### Section 1: Curvature Elements and Generated Oriented Circles -/

section CurvatureElements

/-- A planar curvature element `{x₀, y₀, τ₀, k₀}` consisting of a base point `base ∈ ℝ²`,
tangent slope angle `angle : ℝ`, and signed curvature `curvature : ℝ`. -/
@[ext]
structure CurvatureElement where
  /-- Base point `(x₀, y₀)` in `EuclideanSpace ℝ (Fin 2)`. -/
  base : EuclideanSpace ℝ (Fin 2)
  /-- Tangent slope angle `τ₀`. -/
  angle : ℝ
  /-- Signed curvature `k₀` (`0` for an oriented line). -/
  curvature : ℝ

namespace CurvatureElement

private lemma fin2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

/-- Unit tangent vector `(cos τ₀, sin τ₀)` of `γ`. -/
def unitTangent (γ : CurvatureElement) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos γ.angle, Real.sin γ.angle]

theorem unitTangent_def (γ : CurvatureElement) :
    γ.unitTangent = WithLp.toLp 2 ![Real.cos γ.angle, Real.sin γ.angle] := by rfl

/-- Unit left normal vector `(-sin τ₀, cos τ₀)` of `γ`. -/
def unitNormal (γ : CurvatureElement) : EuclideanSpace ℝ (Fin 2) :=
  rot90 γ.unitTangent

theorem unitNormal_def (γ : CurvatureElement) : γ.unitNormal = rot90 γ.unitTangent := by rfl

@[simp, grind =] theorem unitTangent_apply_zero (γ : CurvatureElement) :
    γ.unitTangent 0 = Real.cos γ.angle := by rfl

@[simp, grind =] theorem unitTangent_apply_one (γ : CurvatureElement) :
    γ.unitTangent 1 = Real.sin γ.angle := by rfl

@[simp, grind =] theorem unitNormal_apply_zero (γ : CurvatureElement) :
    γ.unitNormal 0 = -Real.sin γ.angle := by
  rw [unitNormal_def, rot90_apply_zero, unitTangent_apply_one]

@[simp, grind =] theorem unitNormal_apply_one (γ : CurvatureElement) :
    γ.unitNormal 1 = Real.cos γ.angle := by
  rw [unitNormal_def, rot90_apply_one, unitTangent_apply_zero]

@[simp]
theorem norm_unitTangent (γ : CurvatureElement) : ‖γ.unitTangent‖ = 1 := by
  have hsq : ‖γ.unitTangent‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    linear_combination Real.cos_sq_add_sin_sq γ.angle
  nlinarith [norm_nonneg γ.unitTangent]

@[simp]
theorem norm_unitNormal (γ : CurvatureElement) : ‖γ.unitNormal‖ = 1 := by
  rw [unitNormal_def, norm_rot90, norm_unitTangent]

@[simp]
theorem inner_unitTangent_unitNormal (γ : CurvatureElement) :
    ⟪γ.unitTangent, γ.unitNormal⟫_ℝ = 0 := inner_self_rot90 _

/-- Reversed curvature element `{x₀, y₀, τ₀ + π, -k₀}`. -/
def reverse (γ : CurvatureElement) : CurvatureElement :=
  ⟨γ.base, γ.angle + π, -γ.curvature⟩

theorem reverse_def (γ : CurvatureElement) :
    γ.reverse = ⟨γ.base, γ.angle + π, -γ.curvature⟩ := by rfl

@[simp, grind =] theorem reverse_base (γ : CurvatureElement) : γ.reverse.base = γ.base := by rfl

@[simp, grind =] theorem reverse_angle (γ : CurvatureElement) :
    γ.reverse.angle = γ.angle + π := by rfl

@[simp, grind =] theorem reverse_curvature (γ : CurvatureElement) :
    γ.reverse.curvature = -γ.curvature := by rfl

/-- The normalized `OrientedCircle` generated by curvature element `γ`. -/
def toOrientedCircle (γ : CurvatureElement) : OrientedCircle :=
  OrientedCircle.mkCoeffs
    γ.curvature
    (-γ.curvature * γ.base 0 + Real.sin γ.angle)
    (-γ.curvature * γ.base 1 - Real.cos γ.angle)
    (γ.curvature * (γ.base 0 ^ 2 + γ.base 1 ^ 2) -
      2 * γ.base 0 * Real.sin γ.angle + 2 * γ.base 1 * Real.cos γ.angle)
    (by linear_combination Real.sin_sq_add_cos_sq γ.angle)

@[simp, grind =]
theorem toOrientedCircle_a (γ : CurvatureElement) : γ.toOrientedCircle.a = γ.curvature := by
  rw [toOrientedCircle, OrientedCircle.mkCoeffs_a]

@[simp, grind =]
theorem toOrientedCircle_b (γ : CurvatureElement) :
    γ.toOrientedCircle.b = -γ.curvature * γ.base 0 + Real.sin γ.angle := by
  rw [toOrientedCircle, OrientedCircle.mkCoeffs_b]

@[simp, grind =]
theorem toOrientedCircle_c (γ : CurvatureElement) :
    γ.toOrientedCircle.c = -γ.curvature * γ.base 1 - Real.cos γ.angle := by
  rw [toOrientedCircle, OrientedCircle.mkCoeffs_c]

@[simp, grind =]
theorem toOrientedCircle_d (γ : CurvatureElement) :
    γ.toOrientedCircle.d = γ.curvature * (γ.base 0 ^ 2 + γ.base 1 ^ 2) -
      2 * γ.base 0 * Real.sin γ.angle + 2 * γ.base 1 * Real.cos γ.angle := by
  rw [toOrientedCircle, OrientedCircle.mkCoeffs_d]

/-- Polynomial evaluation of `γ.toOrientedCircle` in shifted base-point coordinates. -/
theorem toOrientedCircle_eval (γ : CurvatureElement) (p : EuclideanSpace ℝ (Fin 2)) :
    γ.toOrientedCircle.eval p =
      γ.curvature * dist p γ.base ^ 2 + 2 * (p 0 - γ.base 0) * Real.sin γ.angle -
        2 * (p 1 - γ.base 1) * Real.cos γ.angle := by
  rw [OrientedCircle.eval_def, toOrientedCircle_a, toOrientedCircle_b, toOrientedCircle_c,
    toOrientedCircle_d]
  have hp : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := fin2_norm_sq p
  have hd : dist p γ.base ^ 2 = (p 0 - γ.base 0) ^ 2 + (p 1 - γ.base 1) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  rw [hp, hd]
  ring

theorem base_mem_toOrientedCircle (γ : CurvatureElement) : γ.base ∈ γ.toOrientedCircle := by
  rw [OrientedCircle.mem_iff_eval_eq_zero, toOrientedCircle_eval]
  simp

@[simp]
theorem reverse_toOrientedCircle (γ : CurvatureElement) :
    γ.reverse.toOrientedCircle = -γ.toOrientedCircle := by
  apply OrientedCircle.ext_coeffs <;>
    simp [Real.sin_add_pi, Real.cos_add_pi] <;> ring

/-- Equivalence of curvature elements holds iff they generate the same `OrientedCircle`. -/
theorem toOrientedCircle_eq_iff_eval_eq (γ₁ γ₂ : CurvatureElement) :
    γ₁.toOrientedCircle = γ₂.toOrientedCircle ↔ ∀ p, γ₁.toOrientedCircle.eval p =
      γ₂.toOrientedCircle.eval p := by
  constructor
  · intro h p; rw [h]
  · intro h
    let ex : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ex' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let ey : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let ey' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    have hex : ‖ex‖ ^ 2 = 1 := by rw [fin2_norm_sq]; simp [ex]
    have hex' : ‖ex'‖ ^ 2 = 1 := by rw [fin2_norm_sq]; simp [ex']
    have hey : ‖ey‖ ^ 2 = 1 := by rw [fin2_norm_sq]; simp [ey]
    have hey' : ‖ey'‖ ^ 2 = 1 := by rw [fin2_norm_sq]; simp [ey']
    have h0 := h 0
    have hx := h ex
    have hx' := h ex'
    have hy := h ey
    have hy' := h ey'
    rw [OrientedCircle.eval_def, OrientedCircle.eval_def] at h0 hx hx' hy hy'
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      PiLp.zero_apply, add_zero, zero_add] at h0
    rw [hex] at hx; rw [hex'] at hx'; rw [hey] at hy; rw [hey'] at hy'
    simp only [ex, ex', ey, ey', Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      mul_zero, add_zero, zero_add] at hx hx' hy hy'
    apply OrientedCircle.ext_coeffs <;> linarith

end CurvatureElement

namespace OrientedCircle

/-! ### Section 2: Center-Curvature, Point-Angle, and Closest Representations -/

/-- Construct an `OrientedCircle` directly from center `f` and nonzero signed curvature `k`. -/
def ofCenterCurvature (f : EuclideanSpace ℝ (Fin 2)) (k : ℝ) (hk : k ≠ 0) : OrientedCircle :=
  mkCoeffs k (-k * f 0) (-k * f 1) (k * (f 0 ^ 2 + f 1 ^ 2) - 1 / k) (by field_simp [hk]; ring)

@[simp, grind =] theorem ofCenterCurvature_a (f : EuclideanSpace ℝ (Fin 2)) {k : ℝ} (hk : k ≠ 0) :
    (ofCenterCurvature f k hk).a = k := mkCoeffs_a ..

@[simp, grind =] theorem ofCenterCurvature_b (f : EuclideanSpace ℝ (Fin 2)) {k : ℝ} (hk : k ≠ 0) :
    (ofCenterCurvature f k hk).b = -k * f 0 := mkCoeffs_b ..

@[simp, grind =] theorem ofCenterCurvature_c (f : EuclideanSpace ℝ (Fin 2)) {k : ℝ} (hk : k ≠ 0) :
    (ofCenterCurvature f k hk).c = -k * f 1 := mkCoeffs_c ..

@[simp, grind =] theorem ofCenterCurvature_d (f : EuclideanSpace ℝ (Fin 2)) {k : ℝ} (hk : k ≠ 0) :
    (ofCenterCurvature f k hk).d = k * (f 0 ^ 2 + f 1 ^ 2) - 1 / k := mkCoeffs_d ..

@[simp]
theorem ofCenterCurvature_center (f : EuclideanSpace ℝ (Fin 2)) {k : ℝ} (hk : k ≠ 0) :
    (ofCenterCurvature f k hk).center = f := by
  ext i; fin_cases i <;> (simp [center_def]; field_simp [hk])

theorem ofCenterCurvature_eq_self {C : OrientedCircle} (ha : C.a ≠ 0) :
    ofCenterCurvature C.center C.a ha = C := by
  have hn := C.norm_eq
  apply ext_coeffs (ofCenterCurvature_a _ ha)
  · simp; field_simp [ha]
  · simp; field_simp [ha]
  · simp only [ofCenterCurvature_d, center_apply_zero, center_apply_one]
    field_simp [ha]
    linear_combination hn

/-- Construct an oriented line from a point `p` and tangent slope angle `τ`. -/
def ofLinePointAngle (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : OrientedCircle :=
  CurvatureElement.toOrientedCircle ⟨p, τ, 0⟩

theorem ofLinePointAngle_def (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    ofLinePointAngle p τ = CurvatureElement.toOrientedCircle ⟨p, τ, 0⟩ := by rfl

@[simp, grind =] theorem ofLinePointAngle_a (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (ofLinePointAngle p τ).a = 0 := CurvatureElement.toOrientedCircle_a _

@[simp, grind =] theorem ofLinePointAngle_b (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (ofLinePointAngle p τ).b = Real.sin τ := by simp [ofLinePointAngle_def]

@[simp, grind =] theorem ofLinePointAngle_c (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (ofLinePointAngle p τ).c = -Real.cos τ := by simp [ofLinePointAngle_def]

@[simp, grind =] theorem ofLinePointAngle_d (p : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (ofLinePointAngle p τ).d = 2 * p 1 * Real.cos τ - 2 * p 0 * Real.sin τ := by
  simp [ofLinePointAngle_def]; ring

/-- Canonical tangent slope angle `λ = arg(-c + i b)` of the closest-to-origin point of `C`. -/
def closestAngle (C : OrientedCircle) : ℝ :=
  Complex.arg ⟨-C.c, C.b⟩

theorem closestAngle_def (C : OrientedCircle) : C.closestAngle = Complex.arg ⟨-C.c, C.b⟩ := by
  rfl

/-- Canonical closest-to-origin curvature element `{-l sin λ, l cos λ, λ, a}` of `C`. -/
def closestElement (C : OrientedCircle) : CurvatureElement :=
  let l := C.signedDist 0
  let lam := C.closestAngle
  ⟨WithLp.toLp 2 ![-(l * Real.sin lam), l * Real.cos lam], lam, C.a⟩

theorem closestElement_def (C : OrientedCircle) :
    C.closestElement =
      ⟨WithLp.toLp 2 ![-(C.signedDist 0 * Real.sin C.closestAngle),
        C.signedDist 0 * Real.cos C.closestAngle], C.closestAngle, C.a⟩ := by rfl

@[simp, grind =]
theorem closestElement_base_zero (C : OrientedCircle) :
    C.closestElement.base 0 = -(C.signedDist 0 * Real.sin C.closestAngle) := by rfl

@[simp, grind =]
theorem closestElement_base_one (C : OrientedCircle) :
    C.closestElement.base 1 = C.signedDist 0 * Real.cos C.closestAngle := by rfl

@[simp, grind =]
theorem closestElement_angle (C : OrientedCircle) :
    C.closestElement.angle = C.closestAngle := by rfl

@[simp, grind =]
theorem closestElement_curvature (C : OrientedCircle) :
    C.closestElement.curvature = C.a := by rfl

private lemma one_add_a_d_eq (C : OrientedCircle) :
    1 + C.a * C.d = C.b ^ 2 + C.c ^ 2 := by linarith [C.norm_eq]

private lemma closest_coeffs_aux (C : OrientedCircle) (lam : ℝ) (r : ℝ)
    (hr : r ^ 2 = C.b ^ 2 + C.c ^ 2) (hr_nonneg : 0 ≤ r)
    (hcos : r * Real.cos lam = -C.c) (hsin : r * Real.sin lam = C.b) :
    let l := C.signedDist 0
    (C.a * l + 1) * Real.sin lam = C.b ∧
      -(C.a * l + 1) * Real.cos lam = C.c ∧
      l * (C.a * l + 2) = C.d := by
  dsimp only
  have hl_eq : C.signedDist 0 = C.d / (1 + r) := by
    rw [signedDist_def, eval_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      PiLp.zero_apply, add_zero, zero_add]
    rw [one_add_a_d_eq, ← hr, Real.sqrt_sq hr_nonneg]
  have h1r : 1 + r ≠ 0 := by linarith
  have had : C.a * C.d = r ^ 2 - 1 := by linarith [C.norm_eq, hr]
  have hmul : C.a * C.signedDist 0 + 1 = r := by
    rw [hl_eq]
    field_simp [h1r]
    linear_combination had
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul, hsin]
  · rw [show -(C.a * C.signedDist 0 + 1) * Real.cos lam = -((C.a * C.signedDist 0 + 1) *
      Real.cos lam) by ring, hmul, hcos, neg_neg]
  · rw [hl_eq]
    field_simp [h1r]
    linear_combination C.d * had

/-- Whenever `C` is not centered at the origin (`b² + c² ≠ 0`), its canonical closest element
`C.closestElement` generates `C`. -/
theorem closestElement_toOrientedCircle {C : OrientedCircle} (hbc : C.b ^ 2 + C.c ^ 2 ≠ 0) :
    C.closestElement.toOrientedCircle = C := by
  let z : ℂ := ⟨-C.c, C.b⟩
  have hz : z ≠ 0 := by
    intro h0
    have hre : z.re = 0 := by rw [h0]; simp
    have him : z.im = 0 := by rw [h0]; simp
    simp only [z] at hre him
    apply hbc; nlinarith
  let r := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz
  have hr_sq : r ^ 2 = C.b ^ 2 + C.c ^ 2 := by
    dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
  have hcos : r * Real.cos C.closestAngle = -C.c := by
    simp [r, z, closestAngle_def]
  have hsin : r * Real.sin C.closestAngle = C.b := by
    simp [r, z, closestAngle_def]
  obtain ⟨hb, hc, hd⟩ := closest_coeffs_aux C C.closestAngle r hr_sq hr_pos.le hcos hsin
  apply ext_coeffs
  · rw [CurvatureElement.toOrientedCircle_a, closestElement_curvature]
  · rw [CurvatureElement.toOrientedCircle_b, closestElement_base_zero, closestElement_angle,
      closestElement_curvature]
    linear_combination hb
  · rw [CurvatureElement.toOrientedCircle_c, closestElement_base_one, closestElement_angle,
      closestElement_curvature]
    linear_combination hc
  · rw [CurvatureElement.toOrientedCircle_d, closestElement_base_zero, closestElement_base_one,
      closestElement_angle, closestElement_curvature]
    have htrig := Real.sin_sq_add_cos_sq C.closestAngle
    linear_combination hd + (C.a * (C.signedDist 0) ^ 2 + 2 * C.signedDist 0) * htrig

/-- When `C` is centered at the origin (`b = c = 0`, `1 + ad = 0`), every angle `lam : ℝ` yields a
generating closest curvature element. -/
theorem origin_centered_toOrientedCircle {C : OrientedCircle} (hb : C.b = 0) (hc : C.c = 0)
    (lam : ℝ) :
    (CurvatureElement.mk (WithLp.toLp 2 ![-(C.signedDist 0 * Real.sin lam),
      C.signedDist 0 * Real.cos lam]) lam C.a).toOrientedCircle = C := by
  have hr_sq : (0 : ℝ) ^ 2 = C.b ^ 2 + C.c ^ 2 := by simp [hb, hc]
  obtain ⟨hb', hc', hd'⟩ := closest_coeffs_aux C lam 0 hr_sq le_rfl (by simp [hc]) (by simp [hb])
  apply ext_coeffs
  · rw [CurvatureElement.toOrientedCircle_a]
  · rw [CurvatureElement.toOrientedCircle_b]; simp only [Matrix.cons_val_zero]
    linear_combination hb'
  · rw [CurvatureElement.toOrientedCircle_c]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination hc'
  · rw [CurvatureElement.toOrientedCircle_d]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have htrig := Real.sin_sq_add_cos_sq lam
    linear_combination hd' + (C.a * (C.signedDist 0) ^ 2 + 2 * C.signedDist 0) * htrig

/-- Every `OrientedCircle` is generated by some `CurvatureElement`. -/
theorem exists_curvatureElement_toOrientedCircle (C : OrientedCircle) :
    ∃ γ : CurvatureElement, γ.toOrientedCircle = C := by
  by_cases hbc : C.b ^ 2 + C.c ^ 2 = 0
  · have hb : C.b = 0 := by nlinarith [sq_nonneg C.b, sq_nonneg C.c]
    have hc : C.c = 0 := by nlinarith [sq_nonneg C.b, sq_nonneg C.c]
    exact ⟨_, origin_centered_toOrientedCircle hb hc 0⟩
  · exact ⟨C.closestElement, closestElement_toOrientedCircle hbc⟩

end OrientedCircle

end CurvatureElements

end EuclideanGeometry
