/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.OrientedCircle.InversiveInvariant

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Direct Euclidean Rigid Motions on Oriented Circles

Action of direct planar rigid motions `p ↦ t + planarRot θ p` on `EuclideanGeometry.OrientedCircle`,
point-locus equivariance, preservation of the inversive invariant `Q(C₁, C₂)`, and canonical
normal-form reductions for pairs of lines and concentric circles. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `EuclideanGeometry.OrientedCircle.rigidMotion`: action of a direct Euclidean rigid motion
  `p ↦ t + planarRot θ p` on `OrientedCircle`.
* `EuclideanGeometry.OrientedCircle.rigidMotionEquiv`: invertible bijection on `OrientedCircle`
  induced by a direct rigid motion, with explicit inverse `rigidMotion (-(planarRot (-θ) t)) (-θ)`.

## Main results

* `EuclideanGeometry.OrientedCircle.eval_rigidMotion_apply`,
  `EuclideanGeometry.OrientedCircle.mem_rigidMotion_iff`: quadratic polynomial evaluation and
  point-locus equivariance under direct rigid motions.
* `EuclideanGeometry.OrientedCircle.rigidMotion_toOrientedCircle`: compatibility with
  `CurvatureElement.toOrientedCircle`.
* `EuclideanGeometry.OrientedCircle.rigidMotion_rigidMotion`: semidirect-product composition law
  for direct rigid motions on `OrientedCircle`.
* `EuclideanGeometry.OrientedCircle.inversiveInvariant_rigidMotion`: invariance of
  `EuclideanGeometry.inversiveInvariant` under direct rigid motions.
* `EuclideanGeometry.OrientedCircle.exists_rigidMotion_intersecting_lines`: simultaneous
  normal form for two intersecting oriented lines (`0 < Q < 1`).
* `EuclideanGeometry.OrientedCircle.exists_rigidMotion_parallel_lines`: simultaneous normal form
  for two parallel or counter-parallel oriented lines (`Q = 0` or `Q = 1`).
* `EuclideanGeometry.OrientedCircle.exists_rigidMotion_concentric`: simultaneous origin-centered
  curvature-element normal form for two concentric oriented circles (`a₁, a₂ ≠ 0`, `O₁ = O₂`).

## References

* M. Berger, *Geometry I*, Universitext, Springer-Verlag, 1987, ISBN 978-3-540-11658-5.
* T. E. Cecil, *Lie Sphere Geometry: With Applications to Submanifolds*, 2nd ed., Universitext,
  Springer, 2008.
* Alexey Kurnosenko, *Apollonius problem in terms of oriented circles*, arXiv:2601.05795 (2026)
  (source licensed under CC BY 4.0).

## Tags

oriented circle, Euclidean rigid motion, de Sitter quadric, inversive invariant, normal form
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace EuclideanGeometry

namespace OrientedCircle

section RigidMotion

private lemma fin2_norm_sq' (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two]; ring

private lemma rigidMotion_norm (C : OrientedCircle) (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let b' := C.b * Real.cos θ - C.c * Real.sin θ - C.a * t 0
    let c' := C.b * Real.sin θ + C.c * Real.cos θ - C.a * t 1
    let d' := C.a * (t 0 ^ 2 + t 1 ^ 2) -
      2 * t 0 * (C.b * Real.cos θ - C.c * Real.sin θ) -
      2 * t 1 * (C.b * Real.sin θ + C.c * Real.cos θ) + C.d
    b' ^ 2 + c' ^ 2 - C.a * d' = 1 := by
  have hn := C.norm_eq
  have htrig := Real.cos_sq_add_sin_sq θ
  linear_combination hn + (C.b ^ 2 + C.c ^ 2) * htrig

/-- Action of a direct planar rigid motion `p ↦ t + planarRot θ p` on `OrientedCircle`, defined so
that `N(t + planarRot θ p; rigidMotion t θ C) = N(p; C)`. -/
def rigidMotion (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (C : OrientedCircle) : OrientedCircle :=
  let b' := C.b * Real.cos θ - C.c * Real.sin θ - C.a * t 0
  let c' := C.b * Real.sin θ + C.c * Real.cos θ - C.a * t 1
  let d' := C.a * (t 0 ^ 2 + t 1 ^ 2) -
    2 * t 0 * (C.b * Real.cos θ - C.c * Real.sin θ) -
    2 * t 1 * (C.b * Real.sin θ + C.c * Real.cos θ) + C.d
  mkCoeffs C.a b' c' d' (rigidMotion_norm C t θ)

@[simp, grind =]
theorem rigidMotion_a (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (C : OrientedCircle) :
    (rigidMotion t θ C).a = C.a := mkCoeffs_a ..

@[simp, grind =]
theorem rigidMotion_b (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (C : OrientedCircle) :
    (rigidMotion t θ C).b = C.b * Real.cos θ - C.c * Real.sin θ - C.a * t 0 := mkCoeffs_b ..

@[simp, grind =]
theorem rigidMotion_c (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (C : OrientedCircle) :
    (rigidMotion t θ C).c = C.b * Real.sin θ + C.c * Real.cos θ - C.a * t 1 := mkCoeffs_c ..

@[simp, grind =]
theorem rigidMotion_d (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (C : OrientedCircle) :
    (rigidMotion t θ C).d = C.a * (t 0 ^ 2 + t 1 ^ 2) -
      2 * t 0 * (C.b * Real.cos θ - C.c * Real.sin θ) -
      2 * t 1 * (C.b * Real.sin θ + C.c * Real.cos θ) + C.d := mkCoeffs_d ..

@[simp]
theorem rigidMotion_zero_zero (C : OrientedCircle) : rigidMotion 0 0 C = C := by
  apply ext_coeffs <;> simp

@[simp]
theorem rigidMotion_neg (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (C : OrientedCircle) :
    rigidMotion t θ (-C) = -rigidMotion t θ C := by
  apply ext_coeffs <;>
    simp only [rigidMotion_a, rigidMotion_b, rigidMotion_c, rigidMotion_d,
      neg_a, neg_b, neg_c, neg_d] <;> ring

/-- Direct rigid motions evaluate on transformed points identically to the original polynomial. -/
theorem eval_rigidMotion_apply (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (C : OrientedCircle)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (rigidMotion t θ C).eval (t + planarRot θ p) = C.eval p := by
  rw [eval_def, eval_def, rigidMotion_a, rigidMotion_b, rigidMotion_c, rigidMotion_d,
    fin2_norm_sq', fin2_norm_sq']
  simp only [PiLp.add_apply, planarRot_apply_zero, planarRot_apply_one]
  have htrig := Real.cos_sq_add_sin_sq θ
  linear_combination (C.a * (p 0 ^ 2 + p 1 ^ 2) + 2 * (C.b * p 0 + C.c * p 1)) * htrig

/-- Direct rigid motions satisfy `q ∈ rigidMotion t θ C ↔ (planarRot (-θ)) (q - t) ∈ C`. -/
theorem mem_rigidMotion_iff (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (C : OrientedCircle)
    (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ rigidMotion t θ C ↔ planarRot (-θ) (q - t) ∈ C := by
  have hq : t + planarRot θ (planarRot (-θ) (q - t)) = q := by
    rw [planarRot_neg, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]
  rw [mem_iff_eval_eq_zero, mem_iff_eval_eq_zero, ← eval_rigidMotion_apply t θ C, hq]

/-- Action of a direct rigid motion on a curvature element matches
`CurvatureElement.toOrientedCircle`. -/
theorem rigidMotion_toOrientedCircle (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (γ : CurvatureElement) :
    rigidMotion t θ γ.toOrientedCircle =
      (CurvatureElement.mk (t + planarRot θ γ.base) (γ.angle + θ)
        γ.curvature).toOrientedCircle := by
  apply ext_coeffs
  · simp
  · simp only [rigidMotion_b, CurvatureElement.toOrientedCircle_a,
      CurvatureElement.toOrientedCircle_b, CurvatureElement.toOrientedCircle_c,
      PiLp.add_apply, planarRot_apply_zero, Real.sin_add]
    ring
  · simp only [rigidMotion_c, CurvatureElement.toOrientedCircle_a,
      CurvatureElement.toOrientedCircle_b, CurvatureElement.toOrientedCircle_c,
      PiLp.add_apply, planarRot_apply_one, Real.cos_add]
    ring
  · simp only [rigidMotion_d, CurvatureElement.toOrientedCircle_a,
      CurvatureElement.toOrientedCircle_b, CurvatureElement.toOrientedCircle_c,
      CurvatureElement.toOrientedCircle_d, PiLp.add_apply, planarRot_apply_zero,
      planarRot_apply_one, Real.sin_add, Real.cos_add]
    have htrig := Real.cos_sq_add_sin_sq θ
    linear_combination
      -(γ.curvature * (γ.base 0 ^ 2 + γ.base 1 ^ 2) - 2 * γ.base 0 * Real.sin γ.angle +
        2 * γ.base 1 * Real.cos γ.angle) * htrig

/-- Composition of direct Euclidean rigid motions on `OrientedCircle`. -/
theorem rigidMotion_rigidMotion (t₁ t₂ : EuclideanSpace ℝ (Fin 2)) (θ₁ θ₂ : ℝ)
    (C : OrientedCircle) :
    rigidMotion t₂ θ₂ (rigidMotion t₁ θ₁ C) =
      rigidMotion (t₂ + planarRot θ₂ t₁) (θ₁ + θ₂) C := by
  apply ext_coeffs
  · simp
  · simp only [rigidMotion_a, rigidMotion_b, rigidMotion_c, PiLp.add_apply,
      planarRot_apply_zero, Real.cos_add, Real.sin_add]
    ring
  · simp only [rigidMotion_a, rigidMotion_b, rigidMotion_c, PiLp.add_apply,
      planarRot_apply_one, Real.cos_add, Real.sin_add]
    ring
  · simp only [rigidMotion_a, rigidMotion_b, rigidMotion_c, rigidMotion_d, PiLp.add_apply,
      planarRot_apply_zero, planarRot_apply_one, Real.cos_add, Real.sin_add]
    have h2 := Real.cos_sq_add_sin_sq θ₂
    linear_combination
      -(C.a * (t₁ 0 ^ 2 + t₁ 1 ^ 2) - 2 * t₁ 0 * (C.b * Real.cos θ₁ - C.c * Real.sin θ₁) -
        2 * t₁ 1 * (C.b * Real.sin θ₁ + C.c * Real.cos θ₁)) * h2

/-- Every direct rigid motion is an invertible bijection on `OrientedCircle`. -/
def rigidMotionEquiv (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    OrientedCircle ≃ OrientedCircle where
  toFun := rigidMotion t θ
  invFun := rigidMotion (-(planarRot (-θ) t)) (-θ)
  left_inv C := by
    rw [rigidMotion_rigidMotion]
    have ht : -(planarRot (-θ) t) + planarRot (-θ) t = 0 := neg_add_cancel _
    rw [ht, add_neg_cancel, rigidMotion_zero_zero]
  right_inv C := by
    rw [rigidMotion_rigidMotion, map_neg, planarRot_neg, LinearIsometryEquiv.apply_symm_apply,
      add_neg_cancel, neg_add_cancel, rigidMotion_zero_zero]

@[simp, grind =]
theorem rigidMotionEquiv_apply (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (C : OrientedCircle) :
    rigidMotionEquiv t θ C = rigidMotion t θ C := by
  dsimp [rigidMotionEquiv]

/-- Direct rigid motions preserve the inversive invariant `Q(C₁, C₂)`. -/
@[simp]
theorem inversiveInvariant_rigidMotion (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (C₁ C₂ : OrientedCircle) :
    inversiveInvariant (rigidMotion t θ C₁) (rigidMotion t θ C₂) = inversiveInvariant C₁ C₂ := by
  rw [inversiveInvariant_def, inversiveInvariant_def]
  simp only [rigidMotion_a, rigidMotion_b, rigidMotion_c, rigidMotion_d]
  have htrig := Real.cos_sq_add_sin_sq θ
  linear_combination -(C₁.b * C₂.b + C₁.c * C₂.c) * htrig / 2

private lemma exists_angle_of_curvature_eq_zero {C : OrientedCircle} (ha : C.a = 0) :
    ∃ τ : ℝ, C.b = Real.sin τ ∧ C.c = -Real.cos τ := by
  have hn : C.b ^ 2 + C.c ^ 2 = 1 := by
    have := C.norm_eq
    rw [ha, zero_mul, sub_zero] at this
    exact this
  let z : ℂ := ⟨-C.c, C.b⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [z]
    linarith
  refine ⟨Complex.arg z, ?_, ?_⟩
  · have hsin := Complex.norm_mul_sin_arg z
    rw [hz, one_mul] at hsin
    exact hsin.symm
  · have hcos := Complex.norm_mul_cos_arg z
    rw [hz, one_mul] at hcos
    linarith [show Real.cos (Complex.arg z) = -C.c from hcos]

private lemma rigidMotion_intersecting_line_eq {C : OrientedCircle}
    {p : EuclideanSpace ℝ (Fin 2)} {τ θ α : ℝ}
    (ha : C.a = 0)
    (hp : 2 * (C.b * p 0 + C.c * p 1) + C.d = 0)
    (hsin : C.b = Real.sin τ) (hcos : C.c = -Real.cos τ)
    (hangle : τ + θ = α) :
    rigidMotion (-(planarRot θ p)) θ C = ofLinePointAngle 0 α := by
  apply ext_coeffs
  · simp [ha]
  · simp only [rigidMotion_b, ha, zero_mul, sub_zero, ofLinePointAngle_b]
    rw [hsin, hcos, ← hangle, Real.sin_add]
    ring
  · simp only [rigidMotion_c, ha, zero_mul, sub_zero, ofLinePointAngle_c]
    rw [hsin, hcos, ← hangle, Real.cos_add]
    ring
  · simp only [rigidMotion_d, ha, zero_mul, ofLinePointAngle_d, PiLp.zero_apply,
      mul_zero, sub_zero, PiLp.neg_apply, planarRot_apply_zero, planarRot_apply_one]
    have htrig := Real.cos_sq_add_sin_sq θ
    linear_combination hp + 2 * (C.b * p 0 + C.c * p 1) * htrig

/-- For two lines (`a₁ = a₂ = 0`) that intersect (`0 < Q₁₂ < 1`), there exists a direct rigid
motion sending them to `{0, 0, -α, 0}` and `{0, 0, α, 0}` with `sin α ^ 2 = Q(C₁, C₂)`. -/
theorem exists_rigidMotion_intersecting_lines {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0)
    (hlo : 0 < inversiveInvariant C₁ C₂) (hhi : inversiveInvariant C₁ C₂ < 1) :
    ∃ t : EuclideanSpace ℝ (Fin 2), ∃ θ α : ℝ,
      rigidMotion t θ C₁ = ofLinePointAngle 0 (-α) ∧
      rigidMotion t θ C₂ = ofLinePointAngle 0 α := by
  obtain ⟨p, hp₁, hp₂⟩ := exists_mem_of_inversiveInvariant_mem_Ioo hlo hhi
  have hp₁' : 2 * (C₁.b * p 0 + C₁.c * p 1) + C₁.d = 0 := by
    rw [mem_iff_eval_eq_zero, eval_def, ha₁, zero_mul, zero_add] at hp₁; exact hp₁
  have hp₂' : 2 * (C₂.b * p 0 + C₂.c * p 1) + C₂.d = 0 := by
    rw [mem_iff_eval_eq_zero, eval_def, ha₂, zero_mul, zero_add] at hp₂; exact hp₂
  obtain ⟨τ₁, hsin₁, hcos₁⟩ := exists_angle_of_curvature_eq_zero ha₁
  obtain ⟨τ₂, hsin₂, hcos₂⟩ := exists_angle_of_curvature_eq_zero ha₂
  let α := (τ₂ - τ₁) / 2
  let θ := -((τ₁ + τ₂) / 2)
  refine ⟨-(planarRot θ p), θ, α,
    rigidMotion_intersecting_line_eq ha₁ hp₁' hsin₁ hcos₁ (by dsimp [α, θ]; ring),
    rigidMotion_intersecting_line_eq ha₂ hp₂' hsin₂ hcos₂ (by dsimp [α, θ]; ring)⟩

private lemma rigidMotion_zero_line_eq_ofLinePointAngle {C : OrientedCircle} {τ' θ τ : ℝ}
    (ha : C.a = 0) (hsin : C.b = Real.sin τ') (hcos : C.c = -Real.cos τ')
    (hangle : τ' + θ = τ) :
    rigidMotion 0 θ C =
      ofLinePointAngle (WithLp.toLp 2 ![-(C.signedDist 0 * Real.sin τ),
        C.signedDist 0 * Real.cos τ]) τ := by
  have hl : C.signedDist 0 = C.d / 2 := by
    rw [C.signedDist_of_eq_zero ha, eval_def]
    simp only [ha, zero_mul, PiLp.zero_apply, mul_zero, add_zero, zero_add]
  apply ext_coeffs
  · simp [ha]
  · simp only [rigidMotion_b, ha, zero_mul, sub_zero, ofLinePointAngle_b]
    rw [hsin, hcos, ← hangle, Real.sin_add]
    ring
  · simp only [rigidMotion_c, ha, zero_mul, sub_zero, ofLinePointAngle_c]
    rw [hsin, hcos, ← hangle, Real.cos_add]
    ring
  · simp only [rigidMotion_d, ha, PiLp.zero_apply, zero_mul, mul_zero, sub_zero,
      ofLinePointAngle_d, Matrix.cons_val_zero, Matrix.cons_val_one, hl]
    have htrig := Real.cos_sq_add_sin_sq τ
    linear_combination -C.d * htrig

/-- For two parallel or counter-parallel lines (`a₁ = a₂ = 0` and `Q₁₂ = 0 ∨ Q₁₂ = 1`), a direct
rigid motion puts them into `{ -lᵢ sin τᵢ, lᵢ cos τᵢ, τᵢ, 0 }` form with `τ₁ = 0` and
`τ₂ ∈ {0, π}`. -/
theorem exists_rigidMotion_parallel_lines {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0)
    (hpar : inversiveInvariant C₁ C₂ = 0 ∨ inversiveInvariant C₁ C₂ = 1) :
    ∃ t : EuclideanSpace ℝ (Fin 2), ∃ θ τ₂ : ℝ,
      (τ₂ = 0 ∨ τ₂ = π) ∧
      rigidMotion t θ C₁ = ofLinePointAngle (WithLp.toLp 2 ![0, C₁.signedDist 0]) 0 ∧
      rigidMotion t θ C₂ = ofLinePointAngle (WithLp.toLp 2 ![-(C₂.signedDist 0 * Real.sin τ₂),
        C₂.signedDist 0 * Real.cos τ₂]) τ₂ := by
  have hn₁ : C₁.b ^ 2 + C₁.c ^ 2 = 1 := by
    have := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at this; exact this
  have hn₂ : C₂.b ^ 2 + C₂.c ^ 2 = 1 := by
    have := C₂.norm_eq; rw [ha₂, zero_mul, sub_zero] at this; exact this
  obtain ⟨τ₁, hsin₁, hcos₁⟩ := exists_angle_of_curvature_eq_zero ha₁
  let θ := -τ₁
  have hC₁ : rigidMotion 0 θ C₁ = ofLinePointAngle (WithLp.toLp 2 ![0, C₁.signedDist 0]) 0 := by
    simpa [Real.sin_zero, Real.cos_zero] using
      rigidMotion_zero_line_eq_ofLinePointAngle ha₁ hsin₁ hcos₁ (show τ₁ + θ = 0 by dsimp [θ]; ring)
  have hdot := two_mul_inversiveInvariant_of_lines ha₁ ha₂
  rcases hpar with hQ0 | hQ1
  · have hdot1 : C₁.b * C₂.b + C₁.c * C₂.c = 1 := by linarith
    have hb_eq : C₂.b = C₁.b := by
      nlinarith [hdot1, sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
    have hc_eq : C₂.c = C₁.c := by
      nlinarith [hdot1, sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
    exact ⟨0, θ, 0, Or.inl rfl, hC₁,
      rigidMotion_zero_line_eq_ofLinePointAngle ha₂ (hb_eq.trans hsin₁) (hc_eq.trans hcos₁)
        (by dsimp [θ]; ring)⟩
  · have hdot1 : C₁.b * C₂.b + C₁.c * C₂.c = -1 := by linarith
    have hb_eq : C₂.b = -C₁.b := by
      nlinarith [hdot1, sq_nonneg (C₁.b + C₂.b), sq_nonneg (C₁.c + C₂.c)]
    have hc_eq : C₂.c = -C₁.c := by
      nlinarith [hdot1, sq_nonneg (C₁.b + C₂.b), sq_nonneg (C₁.c + C₂.c)]
    have hsin₂ : C₂.b = Real.sin (τ₁ + π) := by rw [hb_eq, hsin₁, Real.sin_add_pi]
    have hcos₂ : C₂.c = -Real.cos (τ₁ + π) := by rw [hc_eq, hcos₁, Real.cos_add_pi]
    exact ⟨0, θ, π, Or.inr rfl, hC₁,
      rigidMotion_zero_line_eq_ofLinePointAngle ha₂ hsin₂ hcos₂ (by dsimp [θ]; ring)⟩

private lemma rigidMotion_neg_center_eq_toOrientedCircle {C : OrientedCircle} (ha : C.a ≠ 0) :
    rigidMotion (-C.center) 0 C =
      (CurvatureElement.mk (WithLp.toLp 2 ![0, -(C.a⁻¹)]) 0 C.a).toOrientedCircle := by
  have hn := C.norm_eq
  apply ext_coeffs
  · simp
  · simp only [rigidMotion_b, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_zero,
      PiLp.neg_apply, center_apply_zero, mul_neg, sub_neg_eq_add,
      CurvatureElement.toOrientedCircle_b, Matrix.cons_val_zero]
    field_simp [ha]; ring
  · simp only [rigidMotion_c, Real.sin_zero, mul_zero, Real.cos_zero, mul_one, zero_add,
      PiLp.neg_apply, center_apply_one, mul_neg, sub_neg_eq_add,
      CurvatureElement.toOrientedCircle_c, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [ha]; ring
  · simp only [rigidMotion_d, Real.cos_zero, Real.sin_zero, PiLp.neg_apply, neg_sq,
      mul_one, mul_zero, sub_zero, zero_add, mul_neg, CurvatureElement.toOrientedCircle_d,
      Matrix.cons_val_zero, Matrix.cons_val_one, center_apply_zero, center_apply_one, neg_neg]
    field_simp [ha]
    linear_combination -hn

/-- Translating the common center of two concentric circles (`a₁, a₂ ≠ 0`, `O₁ = O₂`) to the
origin puts both into `{ 0, -aᵢ⁻¹, 0, aᵢ }` curvature-element form. -/
theorem exists_rigidMotion_concentric {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) (hcen : C₁.center = C₂.center) :
    ∃ t : EuclideanSpace ℝ (Fin 2),
      rigidMotion t 0 C₁ =
        (CurvatureElement.mk (WithLp.toLp 2 ![0, -(C₁.a⁻¹)]) 0 C₁.a).toOrientedCircle ∧
      rigidMotion t 0 C₂ =
        (CurvatureElement.mk (WithLp.toLp 2 ![0, -(C₂.a⁻¹)]) 0 C₂.a).toOrientedCircle := by
  refine ⟨-C₁.center, rigidMotion_neg_center_eq_toOrientedCircle ha₁, ?_⟩
  rw [hcen]
  exact rigidMotion_neg_center_eq_toOrientedCircle ha₂

end RigidMotion

end OrientedCircle

end EuclideanGeometry
