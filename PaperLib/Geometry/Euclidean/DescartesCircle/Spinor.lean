module

public import Mathlib.Geometry.Euclidean.Sphere.Tangent

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Kocik Tangency Spinors for Descartes Circle Configurations

This module develops the spinorial formulation of Descartes' circle theorem due to Kocik under
standard Lean axioms:

1. **Kocik tangency spinors** (`sec:dc-spinor`, `def:dc-spinor-tangency`,
   `thm:dc-spinor-lagrange`, `thm:dc-spinor-rot-div`, `thm:dc-spinor-descartes`):
   - `EuclideanGeometry.IsTangencySpinor`, `EuclideanGeometry.normSq_of_isTangencySpinor`, and
     `EuclideanGeometry.norm_sq_of_isTangencySpinor`: $|u|^2 = \kappa_1 + \kappa_2$.
   - `EuclideanGeometry.complexDot`, `EuclideanGeometry.complexCross`,
     `EuclideanGeometry.complexDot_sq_add_complexCross_sq`,
     `EuclideanGeometry.complexCross_sq_of_isTangencySpinor`, and
     `EuclideanGeometry.complexDot_sq_of_isTangencySpinor`.
   - `EuclideanGeometry.descartes_of_tangencySpinor_div_zero` and
     `EuclideanGeometry.exists_coherent_tangencySpinors`: simultaneous
     $u_{01} + u_{12} + u_{20} = 0$ and $u_{03} + u_{13} + u_{23} = 0$.

## References

* Daniel Parrochia, *Descartes' Circle Theorem, Princess Elizabeth, and Spinors*,
  arXiv:2609.22388 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

section TangencySpinors

/-- A complex number `u` is a **Kocik tangency spinor** for two circles `c₁, c₂ : Sphere ℂ` if
`u ^ 2 = (c₂.center - c₁.center) / ((c₁.radius * c₂.radius : ℝ) : ℂ)`. -/
def IsTangencySpinor (c₁ c₂ : Sphere ℂ) (u : ℂ) : Prop :=
  u ^ 2 = (c₂.center - c₁.center) / ((c₁.radius * c₂.radius : ℝ) : ℂ)

lemma isTangencySpinor_def (c₁ c₂ : Sphere ℂ) (u : ℂ) :
    IsTangencySpinor c₁ c₂ u ↔
      u ^ 2 = (c₂.center - c₁.center) / ((c₁.radius * c₂.radius : ℝ) : ℂ) := Iff.rfl

@[simp] lemma isTangencySpinor_iff (c₁ c₂ : Sphere ℂ) (u : ℂ) :
    IsTangencySpinor c₁ c₂ u ↔
      u ^ 2 = (c₂.center - c₁.center) / ((c₁.radius * c₂.radius : ℝ) : ℂ) := Iff.rfl

/-- Negating a tangency spinor yields another tangency spinor for the same ordered pair. -/
lemma IsTangencySpinor.neg {c₁ c₂ : Sphere ℂ} {u : ℂ} (hu : IsTangencySpinor c₁ c₂ u) :
    IsTangencySpinor c₁ c₂ (-u) := by rw [isTangencySpinor_iff] at hu ⊢; rw [neg_sq, hu]

/-- Multiplying a tangency spinor for `(c₁, c₂)` by `Complex.I` yields a tangency spinor for the
reversed pair `(c₂, c₁)`. -/
lemma IsTangencySpinor.I_mul_symm {c₁ c₂ : Sphere ℂ} {u : ℂ} (hu : IsTangencySpinor c₁ c₂ u) :
    IsTangencySpinor c₂ c₁ (Complex.I * u) := by
  rw [isTangencySpinor_iff] at hu ⊢
  calc (Complex.I * u) ^ 2 = -u ^ 2 := by ring_nf; simp [Complex.I_sq]
    _ = -((c₂.center - c₁.center) / ((c₁.radius * c₂.radius : ℝ) : ℂ)) := by rw [hu]
    _ = (c₁.center - c₂.center) / ((c₂.radius * c₁.radius : ℝ) : ℂ) := by push_cast; ring

/-- Every ordered pair of circles in `ℂ` admits a tangency spinor. -/
lemma exists_isTangencySpinor (c₁ c₂ : Sphere ℂ) : ∃ u : ℂ, IsTangencySpinor c₁ c₂ u := by
  let z : ℂ := (c₂.center - c₁.center) / ((c₁.radius * c₂.radius : ℝ) : ℂ)
  by_cases hz : z = 0
  · exact ⟨0, by rw [isTangencySpinor_iff, sq, mul_zero]; exact hz.symm⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [isTangencySpinor_iff, ← Complex.exp_natCast_mul]
    simpa [z] using (congrArg Complex.exp (by ring : (2 : ℂ) * (Complex.log z / 2) =
      Complex.log z)).trans (Complex.exp_log hz)

/-- For two externally tangent circles with positive radii, `‖u‖ ^ 2 = c₁.radius⁻¹ + c₂.radius⁻¹`.
-/
theorem norm_sq_of_isTangencySpinor {c₁ c₂ : Sphere ℂ} {u : ℂ}
    (htan : c₁.IsExtTangent c₂) (hr₁ : 0 < c₁.radius) (hr₂ : 0 < c₂.radius)
    (hu : IsTangencySpinor c₁ c₂ u) :
    ‖u‖ ^ 2 = c₁.radius⁻¹ + c₂.radius⁻¹ := by
  have hdist : ‖c₂.center - c₁.center‖ = c₁.radius + c₂.radius := by
    rw [← dist_eq_norm, dist_comm]; exact htan.dist_center
  rw [isTangencySpinor_iff] at hu
  rw [← norm_pow u 2, hu, norm_div, Complex.norm_real, hdist,
    Real.norm_of_nonneg (mul_pos hr₁ hr₂).le]
  field_simp; ring

/-- For two externally tangent circles with positive radii,
`Complex.normSq u = c₁.radius⁻¹ + c₂.radius⁻¹`. -/
theorem normSq_of_isTangencySpinor {c₁ c₂ : Sphere ℂ} {u : ℂ}
    (htan : c₁.IsExtTangent c₂) (hr₁ : 0 < c₁.radius) (hr₂ : 0 < c₂.radius)
    (hu : IsTangencySpinor c₁ c₂ u) :
    Complex.normSq u = c₁.radius⁻¹ + c₂.radius⁻¹ := by
  rw [Complex.normSq_eq_norm_sq]; exact norm_sq_of_isTangencySpinor htan hr₁ hr₂ hu

/-- Real planar dot product of two complex numbers viewed as vectors in `ℝ²`. -/
def complexDot (u v : ℂ) : ℝ := (starRingEnd ℂ u * v).re

/-- Real planar cross product (signed area determinant) of two complex numbers in `ℝ²`. -/
def complexCross (u v : ℂ) : ℝ := (starRingEnd ℂ u * v).im

lemma complexDot_def (u v : ℂ) : complexDot u v = (starRingEnd ℂ u * v).re := rfl

lemma complexCross_def (u v : ℂ) : complexCross u v = (starRingEnd ℂ u * v).im := rfl

lemma complexDot_re_im (u v : ℂ) : complexDot u v = u.re * v.re + u.im * v.im := by
  simp [complexDot, Complex.mul_re]

lemma complexCross_re_im (u v : ℂ) : complexCross u v = u.re * v.im - u.im * v.re := by
  simp [complexCross, Complex.mul_im]; ring

lemma complexDot_comm (u v : ℂ) : complexDot u v = complexDot v u := by
  simp only [complexDot_re_im]; ring

lemma complexCross_anticomm (u v : ℂ) : complexCross u v = -complexCross v u := by
  simp only [complexCross_re_im]; ring

@[simp] lemma complexDot_self (u : ℂ) : complexDot u u = Complex.normSq u := by
  rw [complexDot_re_im, Complex.normSq_apply]

@[simp] lemma complexCross_self (u : ℂ) : complexCross u u = 0 := by
  rw [complexCross_re_im, mul_comm, sub_self]

@[simp] lemma complexDot_I_mul_self (u : ℂ) : complexDot (Complex.I * u) u = 0 := by
  rw [complexDot_re_im]; simp [mul_comm]

@[simp] lemma complexCross_I_mul_self (u : ℂ) :
    complexCross (Complex.I * u) u = -Complex.normSq u := by
  rw [complexCross_re_im, Complex.normSq_apply]; simp; ring

lemma complexDot_add_left (u₁ u₂ v : ℂ) :
    complexDot (u₁ + u₂) v = complexDot u₁ v + complexDot u₂ v := by simp [complexDot, add_mul]

lemma complexDot_add_right (u v₁ v₂ : ℂ) :
    complexDot u (v₁ + v₂) = complexDot u v₁ + complexDot u v₂ := by simp [complexDot, mul_add]

lemma complexDot_neg_left (u v : ℂ) : complexDot (-u) v = -complexDot u v := by simp [complexDot]

lemma complexDot_neg_right (u v : ℂ) : complexDot u (-v) = -complexDot u v := by simp [complexDot]

lemma complexCross_add_left (u₁ u₂ v : ℂ) :
    complexCross (u₁ + u₂) v = complexCross u₁ v + complexCross u₂ v := by
  simp [complexCross, add_mul]

lemma complexCross_add_right (u v₁ v₂ : ℂ) :
    complexCross u (v₁ + v₂) = complexCross u v₁ + complexCross u v₂ := by
  simp [complexCross, mul_add]

lemma complexCross_neg_left (u v : ℂ) :
    complexCross (-u) v = -complexCross u v := by simp [complexCross]

lemma complexCross_neg_right (u v : ℂ) :
    complexCross u (-v) = -complexCross u v := by simp [complexCross]

lemma complexNormSq_add_eq (u v : ℂ) :
    Complex.normSq (u + v) = Complex.normSq u + Complex.normSq v + 2 * complexDot u v := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, complexDot_re_im]; ring

lemma complexNormSq_sub_eq (u v : ℂ) :
    Complex.normSq (u - v) = Complex.normSq u + Complex.normSq v - 2 * complexDot u v := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, complexDot_re_im]; ring

/-- Lagrange's identity `complexDot u v ^ 2 + complexCross u v ^ 2 = normSq u * normSq v`. -/
theorem complexDot_sq_add_complexCross_sq (u v : ℂ) :
    complexDot u v ^ 2 + complexCross u v ^ 2 = Complex.normSq u * Complex.normSq v := by
  have hmul : Complex.normSq (starRingEnd ℂ u * v) = Complex.normSq u * Complex.normSq v := by
    rw [Complex.normSq_mul, Complex.normSq_conj]
  rw [Complex.normSq_apply] at hmul; simpa [complexDot, complexCross, sq] using hmul

private lemma normSq_center_sub_eq {c₁ c₂ : Sphere ℂ} (htan : c₁.IsExtTangent c₂) :
    Complex.normSq (c₂.center - c₁.center) = (c₁.radius + c₂.radius) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, dist_comm, htan.dist_center]

private lemma center_diff_eq_of_spinor {c₁ c₂ : Sphere ℂ} {u : ℂ}
    (hr₁ : 0 < c₁.radius) (hr₂ : 0 < c₂.radius) (hu : IsTangencySpinor c₁ c₂ u) :
    c₂.center - c₁.center = (c₁.radius : ℂ) * (c₂.radius : ℂ) * u ^ 2 := by
  rw [isTangencySpinor_iff] at hu
  have h1 : (c₁.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have h2 : (c₂.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  rw [hu, Complex.ofReal_mul]; field_simp [h1, h2]

private lemma spinor_cross_and_dot_sq {c₁ c₂ c₄ : Sphere ℂ} {u₁₄ u₂₄ : ℂ}
    (h₁₂ : c₁.IsExtTangent c₂) (h₁₄ : c₁.IsExtTangent c₄) (h₂₄ : c₂.IsExtTangent c₄)
    (hr₁ : 0 < c₁.radius) (hr₂ : 0 < c₂.radius) (hr₄ : 0 < c₄.radius)
    (hu₁₄ : IsTangencySpinor c₁ c₄ u₁₄) (hu₂₄ : IsTangencySpinor c₂ c₄ u₂₄) :
    complexCross u₁₄ u₂₄ ^ 2 = (c₄.radius⁻¹) ^ 2 ∧
      complexDot u₁₄ u₂₄ ^ 2 =
        c₁.radius⁻¹ * c₂.radius⁻¹ + c₂.radius⁻¹ * c₄.radius⁻¹ + c₄.radius⁻¹ * c₁.radius⁻¹ := by
  let r₁ := c₁.radius; let r₂ := c₂.radius; let r₄ := c₄.radius
  let w₁ : ℂ := c₄.center - c₁.center; let w₂ : ℂ := c₄.center - c₂.center
  have hw₁ := normSq_center_sub_eq h₁₄; have hw₂ := normSq_center_sub_eq h₂₄
  have hw₁₂ : Complex.normSq (w₁ - w₂) = (r₁ + r₂) ^ 2 := by
    rw [show w₁ - w₂ = c₂.center - c₁.center by simp only [w₁, w₂]; ring]
    exact normSq_center_sub_eq h₁₂
  have hdot_w : complexDot w₁ w₂ = r₄ ^ 2 + r₁ * r₄ + r₂ * r₄ - r₁ * r₂ := by
    have hpol := complexNormSq_sub_eq w₁ w₂; rw [hw₁, hw₂, hw₁₂] at hpol; linarith
  have hcross_w : complexCross w₁ w₂ ^ 2 = 4 * r₁ * r₂ * r₄ * (r₁ + r₂ + r₄) := by
    have hlag := complexDot_sq_add_complexCross_sq w₁ w₂; rw [hw₁, hw₂, hdot_w] at hlag; linarith
  let Z : ℂ := starRingEnd ℂ u₁₄ * u₂₄
  have hZ_sq : Z ^ 2 = (starRingEnd ℂ w₁ * w₂) / ((r₁ * r₂ * r₄ ^ 2 : ℝ) : ℂ) := by
    rw [isTangencySpinor_iff] at hu₁₄ hu₂₄
    calc Z ^ 2 = starRingEnd ℂ (u₁₄ ^ 2) * u₂₄ ^ 2 := by simp only [Z, map_pow]; ring
      _ = starRingEnd ℂ (w₁ / ((r₁ * r₄ : ℝ) : ℂ)) * (w₂ / ((r₂ * r₄ : ℝ) : ℂ)) := by
        rw [hu₁₄, hu₂₄]
      _ = (starRingEnd ℂ w₁ * w₂) / ((r₁ * r₂ * r₄ ^ 2 : ℝ) : ℂ) := by
        simp only [map_div₀, Complex.conj_ofReal]; push_cast; ring
  let x : ℝ := complexDot u₁₄ u₂₄; let y : ℝ := complexCross u₁₄ u₂₄
  have hdiff : x ^ 2 - y ^ 2 = (r₄ ^ 2 + r₁ * r₄ + r₂ * r₄ - r₁ * r₂) / (r₁ * r₂ * r₄ ^ 2) := by
    have hre := congrArg Complex.re hZ_sq
    rw [show (Z ^ 2).re = x ^ 2 - y ^ 2 by
      dsimp only [x, y, complexDot, complexCross, Z]; simp only [sq, Complex.mul_re],
      Complex.div_ofReal_re] at hre
    exact hre.trans (by rw [← hdot_w]; rfl)
  have him : 2 * x * y = complexCross w₁ w₂ / (r₁ * r₂ * r₄ ^ 2) := by
    have him' := congrArg Complex.im hZ_sq
    rw [show (Z ^ 2).im = 2 * x * y by
      dsimp only [x, y, complexDot, complexCross, Z]; simp only [sq, Complex.mul_im]; ring,
      Complex.div_ofReal_im] at him'
    exact him'
  have hprod : 4 * x ^ 2 * y ^ 2 = 4 * r₁ * r₂ * r₄ * (r₁ + r₂ + r₄) / (r₁ * r₂ * r₄ ^ 2) ^ 2 := by
    have hsq := congrArg (· ^ 2) him; rw [div_pow, hcross_w] at hsq; linarith
  let S : ℝ := r₁⁻¹ * r₂⁻¹ + r₂⁻¹ * r₄⁻¹ + r₄⁻¹ * r₁⁻¹; let K : ℝ := (r₄⁻¹) ^ 2
  have hdiff_SK : x ^ 2 - y ^ 2 = S - K := by
    rw [hdiff]; simp only [S, K, r₁, r₂, r₄]; field_simp
  have hprod_SK : 4 * x ^ 2 * y ^ 2 = 4 * S * K := by
    rw [hprod]; simp only [S, K, r₁, r₂, r₄]; field_simp; ring
  have hsum_SK : x ^ 2 + y ^ 2 = S + K := by
    have hsq : (x ^ 2 + y ^ 2) ^ 2 = (S + K) ^ 2 := by
      calc (x ^ 2 + y ^ 2) ^ 2 = (x ^ 2 - y ^ 2) ^ 2 + 4 * x ^ 2 * y ^ 2 := by ring
        _ = (S + K) ^ 2 := by rw [hdiff_SK, hprod_SK]; ring
    nlinarith [show 0 ≤ x ^ 2 + y ^ 2 by positivity, show 0 ≤ S + K by positivity]
  exact ⟨by change y ^ 2 = K; linarith, by change x ^ 2 = S; linarith⟩

/-- For three mutually externally tangent circles `c₁, c₂, c₄ : Sphere ℂ` with positive radii and
tangency spinors `u₁₄` for `(c₁, c₄)` and `u₂₄` for `(c₂, c₄)`,
`complexCross u₁₄ u₂₄ ^ 2 = (c₄.radius⁻¹) ^ 2`. -/
theorem complexCross_sq_of_isTangencySpinor {c₁ c₂ c₄ : Sphere ℂ} {u₁₄ u₂₄ : ℂ}
    (h₁₂ : c₁.IsExtTangent c₂) (h₁₄ : c₁.IsExtTangent c₄) (h₂₄ : c₂.IsExtTangent c₄)
    (hr₁ : 0 < c₁.radius) (hr₂ : 0 < c₂.radius) (hr₄ : 0 < c₄.radius)
    (hu₁₄ : IsTangencySpinor c₁ c₄ u₁₄) (hu₂₄ : IsTangencySpinor c₂ c₄ u₂₄) :
    complexCross u₁₄ u₂₄ ^ 2 = (c₄.radius⁻¹) ^ 2 :=
  (spinor_cross_and_dot_sq h₁₂ h₁₄ h₂₄ hr₁ hr₂ hr₄ hu₁₄ hu₂₄).1

/-- For three mutually externally tangent circles `c₁, c₂, c₄ : Sphere ℂ` with positive radii and
tangency spinors `u₁₄` for `(c₁, c₄)` and `u₂₄` for `(c₂, c₄)`,
`complexDot u₁₄ u₂₄ ^ 2 = c₁.radius⁻¹ * c₂.radius⁻¹ + c₂.radius⁻¹ * c₄.radius⁻¹ +
c₄.radius⁻¹ * c₁.radius⁻¹`. -/
theorem complexDot_sq_of_isTangencySpinor {c₁ c₂ c₄ : Sphere ℂ} {u₁₄ u₂₄ : ℂ}
    (h₁₂ : c₁.IsExtTangent c₂) (h₁₄ : c₁.IsExtTangent c₄) (h₂₄ : c₂.IsExtTangent c₄)
    (hr₁ : 0 < c₁.radius) (hr₂ : 0 < c₂.radius) (hr₄ : 0 < c₄.radius)
    (hu₁₄ : IsTangencySpinor c₁ c₄ u₁₄) (hu₂₄ : IsTangencySpinor c₂ c₄ u₂₄) :
    complexDot u₁₄ u₂₄ ^ 2 =
      c₁.radius⁻¹ * c₂.radius⁻¹ + c₂.radius⁻¹ * c₄.radius⁻¹ + c₄.radius⁻¹ * c₁.radius⁻¹ :=
  (spinor_cross_and_dot_sq h₁₂ h₁₄ h₂₄ hr₁ hr₂ hr₄ hu₁₄ hu₂₄).2

/-- **Spinorial Descartes Theorem**: if four circles `c₀, c₁, c₂, c₃ : Sphere ℂ` with positive radii
are externally tangent along `(0, 1), (0, 3), (1, 2), (1, 3), (2, 3)` and `u₀₃, u₁₃, u₂₃ : ℂ` are
tangency spinors for `(c₀, c₃), (c₁, c₃), (c₂, c₃)` satisfying `u₀₃ + u₁₃ + u₂₃ = 0`, then their
curvatures `κⱼ = cⱼ.radius⁻¹` satisfy
`(κ₀ + κ₁ + κ₂ + κ₃) ^ 2 = 2 * (κ₀ ^ 2 + κ₁ ^ 2 + κ₂ ^ 2 + κ₃ ^ 2)`. -/
theorem descartes_of_tangencySpinor_div_zero {c₀ c₁ c₂ c₃ : Sphere ℂ}
    (hr₀ : 0 < c₀.radius) (hr₁ : 0 < c₁.radius) (hr₂ : 0 < c₂.radius) (hr₃ : 0 < c₃.radius)
    (h₀₁ : c₀.IsExtTangent c₁) (h₀₃ : c₀.IsExtTangent c₃)
    (h₁₂ : c₁.IsExtTangent c₂) (h₁₃ : c₁.IsExtTangent c₃) (h₂₃ : c₂.IsExtTangent c₃)
    {u₀₃ u₁₃ u₂₃ : ℂ}
    (hu₀₃ : IsTangencySpinor c₀ c₃ u₀₃) (hu₁₃ : IsTangencySpinor c₁ c₃ u₁₃)
    (hu₂₃ : IsTangencySpinor c₂ c₃ u₂₃) (hdiv : u₀₃ + u₁₃ + u₂₃ = 0) :
    (c₀.radius⁻¹ + c₁.radius⁻¹ + c₂.radius⁻¹ + c₃.radius⁻¹) ^ 2 =
      2 * (c₀.radius⁻¹ ^ 2 + c₁.radius⁻¹ ^ 2 + c₂.radius⁻¹ ^ 2 + c₃.radius⁻¹ ^ 2) := by
  let κ₀ := c₀.radius⁻¹; let κ₁ := c₁.radius⁻¹; let κ₂ := c₂.radius⁻¹; let κ₃ := c₃.radius⁻¹
  have hdot12 : complexDot u₁₃ u₂₃ = -(complexDot u₀₃ u₁₃ + (κ₁ + κ₃)) := by
    rw [eq_neg_of_add_eq_zero_right hdiv, complexDot_neg_right, complexDot_add_right,
      complexDot_comm u₁₃ u₀₃, complexDot_self, normSq_of_isTangencySpinor h₁₃ hr₁ hr₃ hu₁₃]
  have hsq01 := complexDot_sq_of_isTangencySpinor h₀₁ h₀₃ h₁₃ hr₀ hr₁ hr₃ hu₀₃ hu₁₃
  have hsq12 := complexDot_sq_of_isTangencySpinor h₁₂ h₁₃ h₂₃ hr₁ hr₂ hr₃ hu₁₃ hu₂₃
  have hfac : (κ₁ + κ₃) * (2 * complexDot u₀₃ u₁₃ + κ₀ + κ₁ + κ₃ - κ₂) = 0 := by
    have h1 : (complexDot u₀₃ u₁₃ + (κ₁ + κ₃)) ^ 2 = κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₁ := by
      rw [← neg_sq, ← hdot12, hsq12]
    linear_combination h1 - hsq01
  have hpos13 : 0 < κ₁ + κ₃ := add_pos (inv_pos.mpr hr₁) (inv_pos.mpr hr₃)
  have hlin : 2 * complexDot u₀₃ u₁₃ = κ₂ - κ₀ - κ₁ - κ₃ := by
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  have hquad : 4 * (κ₀ * κ₁ + κ₁ * κ₃ + κ₃ * κ₀) = (κ₂ - κ₀ - κ₁ - κ₃) ^ 2 := by
    calc 4 * (κ₀ * κ₁ + κ₁ * κ₃ + κ₃ * κ₀) = (2 * complexDot u₀₃ u₁₃) ^ 2 := by rw [← hsq01]; ring
      _ = (κ₂ - κ₀ - κ₁ - κ₃) ^ 2 := by rw [hlin]
  change (κ₀ + κ₁ + κ₂ + κ₃) ^ 2 = 2 * (κ₀ ^ 2 + κ₁ ^ 2 + κ₂ ^ 2 + κ₃ ^ 2)
  linarith

private lemma three_circle_center_quadratic {c_a c_b c_c : Sphere ℂ}
    (hab : c_a.IsExtTangent c_b) (hac : c_a.IsExtTangent c_c) (hbc : c_b.IsExtTangent c_c)
    (hra : 0 < c_a.radius) (hrb : 0 < c_b.radius) (hrc : 0 < c_c.radius) :
    let r_a : ℂ := c_a.radius; let r_b : ℂ := c_b.radius; let r_c : ℂ := c_c.radius
    let w_b : ℂ := c_b.center - c_a.center; let w_c : ℂ := c_c.center - c_a.center
    (r_a + r_c) ^ 2 * w_b ^ 2 -
      2 * ((r_a + r_b) * (r_a + r_c) - 2 * r_b * r_c) * w_b * w_c +
      (r_a + r_b) ^ 2 * w_c ^ 2 = 0 := by
  intro r_a r_b r_c w_b w_c
  have hwb_ne : w_b ≠ 0 := by
    rw [← norm_ne_zero_iff, ← dist_eq_norm, dist_comm, hab.dist_center]; linarith
  have hwc_ne : w_c ≠ 0 := by
    rw [← norm_ne_zero_iff, ← dist_eq_norm, dist_comm, hac.dist_center]; linarith
  have hconj_b : starRingEnd ℂ w_b = (r_a + r_b) ^ 2 / w_b := eq_div_of_mul_eq hwb_ne (by
    dsimp only [w_b, r_a, r_b]; rw [mul_comm, Complex.mul_conj]
    exact_mod_cast normSq_center_sub_eq hab)
  have hconj_c : starRingEnd ℂ w_c = (r_a + r_c) ^ 2 / w_c := eq_div_of_mul_eq hwc_ne (by
    dsimp only [w_c, r_a, r_c]; rw [mul_comm, Complex.mul_conj]
    exact_mod_cast normSq_center_sub_eq hac)
  have hbc_sq : (w_c - w_b) * (starRingEnd ℂ w_c - starRingEnd ℂ w_b) = (r_b + r_c) ^ 2 := by
    dsimp only [w_b, w_c, r_b, r_c]
    rw [← map_sub, Complex.mul_conj, show c_c.center - c_a.center - (c_b.center - c_a.center) =
      c_c.center - c_b.center by ring]
    exact_mod_cast normSq_center_sub_eq hbc
  rw [hconj_b, hconj_c] at hbc_sq
  have hcleared : (w_c - w_b) * ((r_a + r_c) ^ 2 * w_b - (r_a + r_b) ^ 2 * w_c) =
      (r_b + r_c) ^ 2 * w_b * w_c := by
    calc (w_c - w_b) * ((r_a + r_c) ^ 2 * w_b - (r_a + r_b) ^ 2 * w_c)
      _ = ((w_c - w_b) * ((r_a + r_c) ^ 2 / w_c - (r_a + r_b) ^ 2 / w_b)) * (w_b * w_c) := by
        field_simp [hwb_ne, hwc_ne]
      _ = (r_b + r_c) ^ 2 * w_b * w_c := by rw [hbc_sq]; ring
  linear_combination -hcleared

private lemma three_circle_spinor_linear {c_a c_b c_c : Sphere ℂ}
    (hab : c_a.IsExtTangent c_b) (hac : c_a.IsExtTangent c_c) (hbc : c_b.IsExtTangent c_c)
    (hra : 0 < c_a.radius) (hrb : 0 < c_b.radius) (hrc : 0 < c_c.radius)
    {u_ab u_bc u_ca : ℂ}
    (hu_ab : IsTangencySpinor c_a c_b u_ab) (hu_bc : IsTangencySpinor c_b c_c u_bc)
    (hu_ca : IsTangencySpinor c_c c_a u_ca) :
    ∃ s₁ s₂ : ℂ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      u_ab + s₁ * u_bc + s₂ * u_ca = 0 := by
  let r_a : ℂ := c_a.radius; let r_b : ℂ := c_b.radius; let r_c : ℂ := c_c.radius
  let w_b : ℂ := c_b.center - c_a.center; let w_c : ℂ := c_c.center - c_a.center
  have hq := three_circle_center_quadratic hab hac hbc hra hrb hrc
  have hwb := center_diff_eq_of_spinor hra hrb hu_ab
  have hwbc := center_diff_eq_of_spinor hrb hrc hu_bc
  have hwc := center_diff_eq_of_spinor hrc hra hu_ca
  have hscale : (r_a * r_b * r_c) ^ 2 *
      ((u_ab + u_bc + u_ca) * (u_ab + u_bc - u_ca) *
        (u_ab - u_bc + u_ca) * (-u_ab + u_bc + u_ca)) = 0 := by
    have h1 : r_a * r_b * r_c * u_ab ^ 2 = r_c * w_b := by
      calc r_a * r_b * r_c * u_ab ^ 2 = r_c * (↑c_a.radius * ↑c_b.radius * u_ab ^ 2) := by ring
        _ = r_c * w_b := by rw [← hwb]
    have h2 : r_a * r_b * r_c * u_bc ^ 2 = r_a * (w_c - w_b) := by
      calc r_a * r_b * r_c * u_bc ^ 2 = r_a * (↑c_b.radius * ↑c_c.radius * u_bc ^ 2) := by ring
        _ = r_a * (c_c.center - c_b.center) := by rw [← hwbc]
        _ = r_a * (w_c - w_b) := by dsimp only [w_b, w_c]; ring
    have h3 : r_a * r_b * r_c * u_ca ^ 2 = -(r_b * w_c) := by
      calc r_a * r_b * r_c * u_ca ^ 2 = r_b * (↑c_c.radius * ↑c_a.radius * u_ca ^ 2) := by ring
        _ = r_b * (c_a.center - c_c.center) := by rw [← hwc]
        _ = -(r_b * w_c) := by dsimp only [w_c]; ring
    calc (r_a * r_b * r_c) ^ 2 *
        ((u_ab + u_bc + u_ca) * (u_ab + u_bc - u_ca) *
          (u_ab - u_bc + u_ca) * (-u_ab + u_bc + u_ca))
      _ = 4 * (r_a * r_b * r_c * u_ab ^ 2) * (r_a * r_b * r_c * u_bc ^ 2) -
          (r_a * r_b * r_c * u_ab ^ 2 + r_a * r_b * r_c * u_bc ^ 2 -
            r_a * r_b * r_c * u_ca ^ 2) ^ 2 := by ring
      _ = 4 * (r_c * w_b) * (r_a * (w_c - w_b)) -
          (r_c * w_b + r_a * (w_c - w_b) - -(r_b * w_c)) ^ 2 := by rw [h1, h2, h3]
      _ = -((r_a + r_c) ^ 2 * w_b ^ 2 -
          2 * ((r_a + r_b) * (r_a + r_c) - 2 * r_b * r_c) * w_b * w_c +
          (r_a + r_b) ^ 2 * w_c ^ 2) := by ring
      _ = 0 := by rw [hq, neg_zero]
  have hpre_ne : (r_a * r_b * r_c) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr hra.ne') (Complex.ofReal_ne_zero.mpr hrb.ne'))
    (Complex.ofReal_ne_zero.mpr hrc.ne'))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hscale).resolve_left hpre_ne) with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simpa using h1⟩
      · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by linear_combination h2⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by linear_combination h3⟩
  · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by linear_combination -h4⟩

private lemma spinor_of_sign {c₁ c₂ : Sphere ℂ} {s u : ℂ} (hs : s = 1 ∨ s = -1)
    (hu : IsTangencySpinor c₁ c₂ u) : IsTangencySpinor c₁ c₂ (s * u) := by
  rcases hs with rfl | rfl <;> [simpa using hu; simpa using hu.neg]

private lemma neg_sign_mem {s : ℂ} (hs : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases hs with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by norm_num)]

private lemma impossible_spinor_perp_sum {c_a c_b c_d c₃ : Sphere ℂ}
    (hra : 0 < c_a.radius) (hrb : 0 < c_b.radius) (hrd : 0 < c_d.radius) (hr₃ : 0 < c₃.radius)
    (hab : c_a.IsExtTangent c_b) (had : c_a.IsExtTangent c_d) (hbd : c_b.IsExtTangent c_d)
    (ha3 : c_a.IsExtTangent c₃) (hb3 : c_b.IsExtTangent c₃) (hd3 : c_d.IsExtTangent c₃)
    {v_a v_b v_d : ℂ}
    (hva : IsTangencySpinor c_a c₃ v_a) (hvb : IsTangencySpinor c_b c₃ v_b)
    (hvd : IsTangencySpinor c_d c₃ v_d) (hsum : v_a + v_b = Complex.I * v_d) : False := by
  let κ_a := c_a.radius⁻¹; let κ_b := c_b.radius⁻¹; let κ_d := c_d.radius⁻¹; let κ₃ := c₃.radius⁻¹
  have hnorm_sum : Complex.normSq (v_a + v_b) = Complex.normSq v_d := by
    rw [hsum, Complex.normSq_mul, Complex.normSq_I, one_mul]
  rw [complexNormSq_add_eq, normSq_of_isTangencySpinor ha3 hra hr₃ hva,
    normSq_of_isTangencySpinor hb3 hrb hr₃ hvb,
    normSq_of_isTangencySpinor hd3 hrd hr₃ hvd] at hnorm_sum
  have hdot_ab : 2 * complexDot v_a v_b = κ_d - κ_a - κ_b - κ₃ := by linarith
  have hdot_d : complexDot v_a v_d + complexDot v_b v_d = 0 := by
    rw [← complexDot_add_left, hsum, complexDot_I_mul_self]
  have hdot_ad_sq : complexDot v_a v_d ^ 2 = complexDot v_b v_d ^ 2 := by
    rw [eq_neg_of_add_eq_zero_left hdot_d, neg_sq]
  rw [complexDot_sq_of_isTangencySpinor had ha3 hd3 hra hrd hr₃ hva hvd,
    complexDot_sq_of_isTangencySpinor hbd hb3 hd3 hrb hrd hr₃ hvb hvd] at hdot_ad_sq
  have hκ_eq : κ_a = κ_b := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination hdot_ad_sq : (κ_a - κ_b) * (κ_d + κ₃) = 0)).resolve_right
    (add_pos (inv_pos.mpr hrd) (inv_pos.mpr hr₃)).ne')
  have hr_eq : c_a.radius = c_b.radius := inv_inj.mp hκ_eq
  let r_a : ℂ := c_a.radius; let r_d : ℂ := c_d.radius; let r₃ : ℂ := c₃.radius
  let w_a : ℂ := c_a.center - c₃.center; let w_b : ℂ := c_b.center - c₃.center
  let w_d : ℂ := c_d.center - c₃.center
  have hqa' := three_circle_center_quadratic ha3.symm hd3.symm had hr₃ hra hrd
  have hqb' : (r₃ + r_d) ^ 2 * w_b ^ 2 -
      2 * ((r₃ + r_a) * (r₃ + r_d) - 2 * r_a * r_d) * w_b * w_d +
      (r₃ + r_a) ^ 2 * w_d ^ 2 = 0 := by
    simpa [r_a, hr_eq] using three_circle_center_quadratic hb3.symm hd3.symm hbd hr₃ hrb hrd
  have hwab_ne : w_a - w_b ≠ 0 := by
    rw [show w_a - w_b = c_a.center - c_b.center by simp only [w_a, w_b]; ring,
      ← norm_ne_zero_iff, ← dist_eq_norm, hab.dist_center]; linarith
  have hvieta_sum : (r₃ + r_d) ^ 2 * (w_a + w_b) =
      2 * ((r₃ + r_a) * (r₃ + r_d) - 2 * r_a * r_d) * w_d := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination hqa' - hqb' : (w_a - w_b) * ((r₃ + r_d) ^ 2 * (w_a + w_b) -
      2 * ((r₃ + r_a) * (r₃ + r_d) - 2 * r_a * r_d) * w_d) = 0)).resolve_left hwab_ne)
  have hvieta_prod : (r₃ + r_d) ^ 2 * w_a * w_b = (r₃ + r_a) ^ 2 * w_d ^ 2 := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination w_b * hqa' - w_a * hqb' :
      (w_a - w_b) * ((r₃ + r_d) ^ 2 * w_a * w_b - (r₃ + r_a) ^ 2 * w_d ^ 2) = 0)).resolve_left
      hwab_ne)
  have hr₃_ne : r₃ ≠ 0 := Complex.ofReal_ne_zero.mpr hr₃.ne'
  have hwa_eq : w_a = -(r_a * r₃ * v_a ^ 2) := by
    have h := center_diff_eq_of_spinor hra hr₃ hva; dsimp only [w_a, r_a, r₃]; linear_combination -h
  have hwb_eq : w_b = -(r_a * r₃ * v_b ^ 2) := by
    have h := center_diff_eq_of_spinor hrb hr₃ hvb
    dsimp only [w_b, r_a, r₃]; rw [hr_eq]; linear_combination -h
  have hwd_eq : w_d = -(r_d * r₃ * v_d ^ 2) := by
    have h := center_diff_eq_of_spinor hrd hr₃ hvd; dsimp only [w_d, r_d, r₃]; linear_combination -h
  rw [hwa_eq, hwb_eq, hwd_eq] at hvieta_sum hvieta_prod
  have hv_sum_sq : (r₃ + r_d) ^ 2 * r_a * (v_a ^ 2 + v_b ^ 2) =
      2 * ((r₃ + r_a) * (r₃ + r_d) - 2 * r_a * r_d) * r_d * v_d ^ 2 := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination -hvieta_sum : r₃ * ((r₃ + r_d) ^ 2 * r_a *
      (v_a ^ 2 + v_b ^ 2) - 2 * ((r₃ + r_a) * (r₃ + r_d) - 2 * r_a * r_d) * r_d * v_d ^ 2) =
      0)).resolve_left hr₃_ne)
  have hv_prod_sq : ((r₃ + r_d) * r_a * v_a * v_b) ^ 2 = ((r₃ + r_a) * r_d * v_d ^ 2) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hvieta_prod : r₃ ^ 2 *
      (((r₃ + r_d) * r_a * v_a * v_b) ^ 2 - ((r₃ + r_a) * r_d * v_d ^ 2) ^ 2) = 0)).resolve_left
      (pow_ne_zero 2 hr₃_ne))
  have hvd_ne : v_d ≠ 0 := fun h0 ↦ by
    have hns := normSq_of_isTangencySpinor hd3 hrd hr₃ hvd; rw [h0, Complex.normSq_zero] at hns
    have := inv_pos.mpr hrd; have := inv_pos.mpr hr₃; linarith
  have hvab_sq : v_a ^ 2 + v_b ^ 2 = -v_d ^ 2 - 2 * v_a * v_b := by
    have hsq := congrArg (· ^ 2) hsum; rw [mul_pow, Complex.I_sq] at hsq; linear_combination hsq
  rw [hvab_sq] at hv_sum_sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv_prod_sq with hpos | hneg
  · have hre := congrArg Complex.re ((mul_eq_zero.mp (by
      linear_combination hv_sum_sq + 2 * (r₃ + r_d) * hpos :
      v_d ^ 2 * (-(r₃ + r_d) ^ 2 * r_a - 2 * (r₃ + r_d) * (r₃ + r_a) * r_d -
        2 * ((r₃ + r_a) * (r₃ + r_d) - 2 * r_a * r_d) * r_d) = 0)).resolve_left
      (pow_ne_zero 2 hvd_ne))
    simp only [r_a, r_d, r₃] at hre; norm_cast at hre
    have : 0 < (c₃.radius + c_d.radius) ^ 2 * c_a.radius +
        4 * c_d.radius * (c₃.radius ^ 2 + c₃.radius * c_d.radius + c_a.radius * c₃.radius) := by
      positivity
    linarith
  · have hre := congrArg Complex.re ((mul_eq_zero.mp (by
      linear_combination hv_sum_sq + 2 * (r₃ + r_d) * hneg :
      v_d ^ 2 * (-(r₃ + r_d) ^ 2 * r_a + 2 * (r₃ + r_d) * (r₃ + r_a) * r_d -
        2 * ((r₃ + r_a) * (r₃ + r_d) - 2 * r_a * r_d) * r_d) = 0)).resolve_left
      (pow_ne_zero 2 hvd_ne))
    simp only [r_a, r_d, r₃] at hre; norm_cast at hre
    have hfac : c_a.radius * (c₃.radius - c_d.radius) * (c₃.radius + 3 * c_d.radius) = 0 := by
      linarith
    have h3d : c₃.radius + 3 * c_d.radius ≠ 0 := by linarith
    have hr_d3 : c_d.radius = c₃.radius := (sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hfac).resolve_right h3d)).resolve_left hra.ne')).symm
    have hκ_d3 : κ_d = κ₃ := congrArg Inv.inv hr_d3
    have hdot_val : complexDot v_a v_b = -κ_a := by linarith
    have hdot_sq := complexDot_sq_of_isTangencySpinor hab ha3 hb3 hra hrb hr₃ hva hvb
    change complexDot v_a v_b ^ 2 = κ_a * κ_b + κ_b * κ₃ + κ₃ * κ_a at hdot_sq
    rw [hdot_val, ← hκ_eq] at hdot_sq; nlinarith [inv_pos.mpr hra, inv_pos.mpr hr₃]

private lemma mul_I_cancel {A B : ℂ} (hA : Complex.I * A + B = 0) : A - Complex.I * B = 0 := by
  calc A - Complex.I * B = -(Complex.I ^ 2) * A - Complex.I * B := by rw [Complex.I_sq]; ring
    _ = (-Complex.I) * (Complex.I * A + B) := by ring
    _ = 0 := by rw [hA, mul_zero]

/-- **Simultaneous Curl-Free and Divergence-Free Tangency Spinors**: for any four mutually
externally tangent circles `c : Fin 4 → Sphere ℂ` with positive radii, there exist tangency
spinors `u₀₁, u₁₂, u₂₀, u₀₃, u₁₃, u₂₃ : ℂ` for `(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)`
satisfying both `u₀₁ + u₁₂ + u₂₀ = 0` (`rot u = 0`) and `u₀₃ + u₁₃ + u₂₃ = 0` (`div u = 0`). -/
theorem exists_coherent_tangencySpinors (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    ∃ u₀₁ u₁₂ u₂₀ u₀₃ u₁₃ u₂₃ : ℂ,
      IsTangencySpinor (c 0) (c 1) u₀₁ ∧ IsTangencySpinor (c 1) (c 2) u₁₂ ∧
      IsTangencySpinor (c 2) (c 0) u₂₀ ∧ IsTangencySpinor (c 0) (c 3) u₀₃ ∧
      IsTangencySpinor (c 1) (c 3) u₁₃ ∧ IsTangencySpinor (c 2) (c 3) u₂₃ ∧
      u₀₁ + u₁₂ + u₂₀ = 0 ∧ u₀₃ + u₁₃ + u₂₃ = 0 := by
  have h01 := htan 0 1 (by decide); have h02 := htan 0 2 (by decide)
  have h12 := htan 1 2 (by decide); have h20 := htan 2 0 (by decide)
  have h03 := htan 0 3 (by decide); have h13 := htan 1 3 (by decide)
  have h23 := htan 2 3 (by decide)
  obtain ⟨u₀₁, hu₀₁⟩ := exists_isTangencySpinor (c 0) (c 1)
  obtain ⟨u₁₂', hu₁₂'⟩ := exists_isTangencySpinor (c 1) (c 2)
  obtain ⟨u₂₀', hu₂₀'⟩ := exists_isTangencySpinor (c 2) (c 0)
  obtain ⟨s₁, s₂, hs₁, hs₂, hrot⟩ :=
    three_circle_spinor_linear h01 h02 h12 (hr 0) (hr 1) (hr 2) hu₀₁ hu₁₂' hu₂₀'
  let u₁₂ := s₁ * u₁₂'; let u₂₀ := s₂ * u₂₀'
  have hu₁₂ := spinor_of_sign hs₁ hu₁₂'; have hu₂₀ := spinor_of_sign hs₂ hu₂₀'
  obtain ⟨u₀₃', hu₀₃'⟩ := exists_isTangencySpinor (c 0) (c 3)
  obtain ⟨u₁₃', hu₁₃'⟩ := exists_isTangencySpinor (c 1) (c 3)
  obtain ⟨u₂₃', hu₂₃'⟩ := exists_isTangencySpinor (c 2) (c 3)
  obtain ⟨a₁, b₁, ha₁, hb₁, h013⟩ :=
    three_circle_spinor_linear h01 h03 h13 (hr 0) (hr 1) (hr 3) hu₀₁ hu₁₃' hu₀₃'.I_mul_symm
  let u₁₃ := -a₁ * u₁₃'; let u₀₃ := -b₁ * u₀₃'
  have hu₁₃ := spinor_of_sign (neg_sign_mem ha₁) hu₁₃'
  have hu₀₃ := spinor_of_sign (neg_sign_mem hb₁) hu₀₃'
  have eq013 : u₀₁ = u₁₃ + Complex.I * u₀₃ :=
    sub_eq_zero.mp (by simp only [u₁₃, u₀₃]; linear_combination h013)
  obtain ⟨a₂, η₂, ha₂, hη₂, h123⟩ :=
    three_circle_spinor_linear h12 h13 h23 (hr 1) (hr 2) (hr 3) hu₁₂ hu₂₃' hu₁₃.I_mul_symm
  let u₂₃ := -a₂ * u₂₃'; have hu₂₃ := spinor_of_sign (neg_sign_mem ha₂) hu₂₃'
  have eq123 : u₁₂ = u₂₃ - η₂ * Complex.I * u₁₃ :=
    eq_sub_of_add_eq (by simp only [u₂₃]; linear_combination h123)
  obtain ⟨ε₀, η₀, hε₀, hη₀, h203⟩ :=
    three_circle_spinor_linear h20 h23 h03 (hr 2) (hr 0) (hr 3) hu₂₀ hu₀₃ hu₂₃.I_mul_symm
  have hcomb : (Complex.I - ε₀) * u₀₃ + (1 - η₂ * Complex.I) * u₁₃ +
      (1 - η₀ * Complex.I) * u₂₃ = 0 := by linear_combination hrot - eq013 - eq123 - h203
  let α₀ := (Complex.I - ε₀) * ((1 - Complex.I) / 2)
  let α₁ := (1 - η₂ * Complex.I) * ((1 - Complex.I) / 2)
  let α₂ := (1 - η₀ * Complex.I) * ((1 - Complex.I) / 2)
  have hcomb' : α₀ * u₀₃ + α₁ * u₁₃ + α₂ * u₂₃ = 0 := by
    simp only [α₀, α₁, α₂]; linear_combination ((1 - Complex.I) / 2) * hcomb
  have hα₀ : α₀ = 1 ∨ α₀ = Complex.I := by
    rcases hε₀ with rfl | rfl <;> [right; left] <;> apply Complex.ext <;> simp [α₀] <;> norm_num
  have hα₁ : α₁ = 1 ∨ α₁ = -Complex.I := by
    rcases hη₂ with rfl | rfl <;> [right; left] <;> apply Complex.ext <;> simp [α₁] <;> norm_num
  have hα₂ : α₂ = 1 ∨ α₂ = -Complex.I := by
    rcases hη₀ with rfl | rfl <;> [right; left] <;> apply Complex.ext <;> simp [α₂] <;> norm_num
  rcases hα₀ with h0 | h0 <;> rcases hα₁ with h1 | h1 <;> rcases hα₂ with h2 | h2 <;>
    rw [h0, h1, h2] at hcomb'
  · exact ⟨u₀₁, u₁₂, u₂₀, u₀₃, u₁₃, u₂₃, hu₀₁, hu₁₂, hu₂₀, hu₀₃, hu₁₃, hu₂₃, hrot,
      by simpa using hcomb'⟩
  · exact False.elim (impossible_spinor_perp_sum (hr 0) (hr 1) (hr 2) (hr 3) h01 h02 h12 h03 h13
      h23 hu₀₃ hu₁₃ hu₂₃ (by linear_combination hcomb'))
  · exact False.elim (impossible_spinor_perp_sum (hr 0) (hr 2) (hr 1) (hr 3) h02 h01 h12.symm h03
      h23 h13 hu₀₃ hu₂₃ hu₁₃ (by linear_combination hcomb'))
  · exact False.elim (impossible_spinor_perp_sum (hr 1) (hr 2) (hr 0) (hr 3) h12 h01.symm h20 h13
      h23 h03 hu₁₃ hu₂₃ hu₀₃.neg (sub_eq_zero.mp (mul_I_cancel
        (by linear_combination -hcomb' : Complex.I * (u₁₃ + u₂₃) + -u₀₃ = 0))))
  · exact False.elim (impossible_spinor_perp_sum (hr 1) (hr 2) (hr 0) (hr 3) h12 h01.symm h20 h13
      h23 h03 hu₁₃ hu₂₃ hu₀₃.neg (by linear_combination hcomb'))
  · exact False.elim (impossible_spinor_perp_sum (hr 0) (hr 2) (hr 1) (hr 3) h02 h01 h12.symm h03
      h23 h13 hu₀₃ hu₂₃.neg hu₁₃ (sub_eq_zero.mp (mul_I_cancel
        (by linear_combination hcomb' : Complex.I * (u₀₃ + -u₂₃) + u₁₃ = 0))))
  · exact False.elim (impossible_spinor_perp_sum (hr 0) (hr 1) (hr 2) (hr 3) h01 h02 h12 h03 h13
      h23 hu₀₃ hu₁₃.neg hu₂₃ (sub_eq_zero.mp (mul_I_cancel
        (by linear_combination hcomb' : Complex.I * (u₀₃ + -u₁₃) + u₂₃ = 0))))
  · exact ⟨u₀₁, u₁₂, u₂₀, u₀₃, -u₁₃, -u₂₃, hu₀₁, hu₁₂, hu₂₀, hu₀₃, hu₁₃.neg, hu₂₃.neg, hrot, by
      simpa using mul_I_cancel (by linear_combination hcomb' :
        Complex.I * (u₀₃ + -u₁₃ + -u₂₃) + 0 = 0)⟩

/-- **Classical Descartes Circle Theorem** via Kocik tangency spinors: for any four mutually
externally tangent circles `c : Fin 4 → Sphere ℂ` with positive radii, their curvatures
`κⱼ = (c j).radius⁻¹` satisfy
`(κ₀ + κ₁ + κ₂ + κ₃) ^ 2 = 2 * (κ₀ ^ 2 + κ₁ ^ 2 + κ₂ ^ 2 + κ₃ ^ 2)`. -/
theorem descartes_circle_theorem (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    ((c 0).radius⁻¹ + (c 1).radius⁻¹ + (c 2).radius⁻¹ + (c 3).radius⁻¹) ^ 2 =
      2 * ((c 0).radius⁻¹ ^ 2 + (c 1).radius⁻¹ ^ 2 + (c 2).radius⁻¹ ^ 2 + (c 3).radius⁻¹ ^ 2) := by
  obtain ⟨_, _, _, u₀₃, u₁₃, u₂₃, _, _, _, hu₀₃, hu₁₃, hu₂₃, _, hdiv⟩ :=
    exists_coherent_tangencySpinors c hr htan
  exact descartes_of_tangencySpinor_div_zero (hr 0) (hr 1) (hr 2) (hr 3)
    (htan 0 1 (by decide)) (htan 0 3 (by decide))
    (htan 1 2 (by decide)) (htan 1 3 (by decide)) (htan 2 3 (by decide))
    hu₀₃ hu₁₃ hu₂₃ hdiv

end TangencySpinors

end EuclideanGeometry
