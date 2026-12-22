/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Hyperplane Reflections, Spherical Caps, and Radial Symmetry

Under standard Lean axioms, this module develops the geometric and differential-calculus
foundations of the method of moving planes on balls in real inner product spaces: linear and
affine hyperplane reflections, open spherical caps cut off by oriented hyperplanes, and
center-relative radial symmetry.

## Main definitions

* `PaperLib.MovingPlanes.movingPlaneLinearReflect`: linear isometric reflection
  `v ↦ v - (2 * ⟪v, e⟫_ℝ) • e` across `eᗮ` for a unit vector `e`.
* `PaperLib.MovingPlanes.movingPlaneReflect`: affine isometric reflection
  `x ↦ x - (2 * (⟪x - c, e⟫_ℝ - μ)) • e` across `{x | ⟪x - c, e⟫_ℝ = μ}`.
* `PaperLib.MovingPlanes.movingPlaneCap`: the open, convex, preconnected spherical cap
  `Metric.ball c R ∩ {x | μ < ⟪x - c, e⟫_ℝ}`.
* `PaperLib.MovingPlanes.IsRadialAround`: radial symmetry of `u : E → F` around `c` on
  `s : Set E`.

## Main results

* `PaperLib.MovingPlanes.norm_movingPlaneReflect_sub_center_sq`,
  `PaperLib.MovingPlanes.movingPlaneReflect_mem_ball`,
  `PaperLib.MovingPlanes.movingPlaneReflect_mem_ball_of_mem_closedBall`,
  `PaperLib.MovingPlanes.movingPlaneReflect_mem_closedBall`: centered squared-norm identity and
  ball/closed-ball inclusion laws under affine hyperplane reflections.
* `PaperLib.MovingPlanes.fderiv_comp_movingPlaneReflect_apply_self`,
  `PaperLib.MovingPlanes.fderiv_movingPlaneReflect_sub_apply_self_of_inner_eq`,
  `PaperLib.MovingPlanes.laplacian_comp_movingPlaneReflect`: directional-derivative reversal and
  Euclidean Laplacian invariance for `PaperLib.MovingPlanes.movingPlaneReflect`.
* `PaperLib.MovingPlanes.isOpen_movingPlaneCap`,
  `PaperLib.MovingPlanes.convex_movingPlaneCap`,
  `PaperLib.MovingPlanes.isPreconnected_movingPlaneCap`,
  `PaperLib.MovingPlanes.nonempty_movingPlaneCap`: openness, convexity, preconnectedness, and
  nonemptiness of spherical caps.
* `PaperLib.MovingPlanes.isRadialAround_iff_exists_profile`,
  `PaperLib.MovingPlanes.isRadialAround_of_forall_movingPlaneReflect_zero_eq`: radial profile
  factorization and the central hyperplane reflection criterion for radial symmetry.

## References

* B. Gidas, W.-M. Ni, and L. Nirenberg, *Symmetry and related properties via the maximum
  principle*, Comm. Math. Phys. **68** (1979), no. 3, 209–243, `doi:10.1007/bf01221125`.
* J. Serrin, *A symmetry problem in potential theory*, Arch. Rational Mech. Anal. **43** (1971),
  no. 4, 304–318, `doi:10.1007/bf00250468`.
* H. Berestycki and L. Nirenberg, *On the method of moving planes and the sliding method*,
  Bol. Soc. Brasil. Mat. **22** (1991), no. 1, 1–37, `doi:10.1007/bf01244896`.
* L. E. Fraenkel, *An Introduction to Maximum Principles and Symmetry in Elliptic Problems*,
  Cambridge University Press, 2000, `doi:10.1017/cbo9780511569203`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, `doi:10.1007/978-3-642-61798-0`.
* Antonio Celentano, Alba Lia Masiello, Gloria Paoli, *A remark on solutions to semilinear
  equations with Robin boundary conditions*, arXiv:2304.00806 (2023) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

namespace PaperLib.MovingPlanes

open InnerProductSpace Laplacian Metric Set TauCeti

section LinearAndAffineReflect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sub_two_inner_smul {e : E} (he : ‖e‖ = 1) (v : E) :
    ‖v - (2 * ⟪v, e⟫_ℝ) • e‖ = ‖v‖ := by
  have he2 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
  have hsq : ‖v - (2 * ⟪v, e⟫_ℝ) • e‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he2]
    ring
  nlinarith [norm_nonneg (v - (2 * ⟪v, e⟫_ℝ) • e), norm_nonneg v]

private lemma sub_two_inner_smul_involutive {e : E} (he : ‖e‖ = 1) (v : E) :
    (v - (2 * ⟪v, e⟫_ℝ) • e) - (2 * ⟪v - (2 * ⟪v, e⟫_ℝ) • e, e⟫_ℝ) • e = v := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [inner_sub_left, real_inner_smul_left, hee, mul_one]
  have hcoef : 2 * (⟪v, e⟫_ℝ - 2 * ⟪v, e⟫_ℝ) = -(2 * ⟪v, e⟫_ℝ) := by ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Linear isometric reflection `v ↦ v - (2 * ⟪v, e⟫_ℝ) • e` across the orthogonal complement of a
unit vector `e` in a real inner product space `E`. -/
def movingPlaneLinearReflect (e : E) (he : ‖e‖ = 1) : E ≃ₗᵢ[ℝ] E where
  toFun v := v - (2 * ⟪v, e⟫_ℝ) • e
  map_add' x y := by
    rw [inner_add_left, mul_add, add_smul]
    abel
  map_smul' r x := by
    simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]
    congr 2
    ring
  invFun v := v - (2 * ⟪v, e⟫_ℝ) • e
  left_inv := sub_two_inner_smul_involutive he
  right_inv := sub_two_inner_smul_involutive he
  norm_map' := norm_sub_two_inner_smul he

/-- Pointwise evaluation formula for `movingPlaneLinearReflect`. -/
theorem movingPlaneLinearReflect_apply (e : E) (he : ‖e‖ = 1) (v : E) :
    movingPlaneLinearReflect e he v = v - (2 * ⟪v, e⟫_ℝ) • e := by
  rfl

/-- `movingPlaneLinearReflect` is symmetric as a `LinearIsometryEquiv`. -/
@[simp]
theorem movingPlaneLinearReflect_symm (e : E) (he : ‖e‖ = 1) :
    (movingPlaneLinearReflect e he).symm = movingPlaneLinearReflect e he := by
  rfl

/-- `movingPlaneLinearReflect e he` reverses the inner product with `e`. -/
@[simp]
theorem inner_movingPlaneLinearReflect_right (e : E) (he : ‖e‖ = 1) (v : E) :
    ⟪movingPlaneLinearReflect e he v, e⟫_ℝ = -⟪v, e⟫_ℝ := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [movingPlaneLinearReflect_apply, inner_sub_left, real_inner_smul_left, hee]
  ring

/-- Applying `movingPlaneLinearReflect e he` twice returns the original vector. -/
@[simp]
theorem movingPlaneLinearReflect_involutive (e : E) (he : ‖e‖ = 1) (v : E) :
    movingPlaneLinearReflect e he (movingPlaneLinearReflect e he v) = v :=
  sub_two_inner_smul_involutive he v

/-- `movingPlaneLinearReflect e he` is an involution on `E`. -/
theorem involutive_movingPlaneLinearReflect (e : E) (he : ‖e‖ = 1) :
    Function.Involutive (movingPlaneLinearReflect e he) :=
  movingPlaneLinearReflect_involutive e he

/-- `movingPlaneLinearReflect e he` sends the unit normal `e` to `-e`. -/
@[simp]
theorem movingPlaneLinearReflect_self (e : E) (he : ‖e‖ = 1) :
    movingPlaneLinearReflect e he e = -e := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [movingPlaneLinearReflect_apply, hee, mul_one, two_smul, sub_add_eq_sub_sub, sub_self,
    zero_sub]

/-- Vectors orthogonal to `e` are fixed by `movingPlaneLinearReflect e he`. -/
theorem movingPlaneLinearReflect_eq_self_of_inner_eq_zero {e v : E} (he : ‖e‖ = 1)
    (hv : ⟪v, e⟫_ℝ = 0) :
    movingPlaneLinearReflect e he v = v := by
  rw [movingPlaneLinearReflect_apply, hv, mul_zero, zero_smul, sub_zero]

/-- Affine isometric reflection `x ↦ x - (2 * (⟪x - c, e⟫_ℝ - μ)) • e` across the affine
hyperplane `{x : E | ⟪x - c, e⟫_ℝ = μ}` for a center `c : E`, unit vector `e : E`, and height
`μ : ℝ`. -/
def movingPlaneReflect (c e : E) (μ : ℝ) (he : ‖e‖ = 1) : E ≃ᵃⁱ[ℝ] E :=
  AffineIsometryEquiv.mk'
    (fun x ↦ x - (2 * (⟪x - c, e⟫_ℝ - μ)) • e)
    (movingPlaneLinearReflect e he)
    c
    fun x ↦ by
      simp only [vsub_eq_sub, vadd_eq_add, movingPlaneLinearReflect_apply, sub_self,
        inner_zero_left, zero_sub, mul_neg, neg_smul, sub_neg_eq_add, mul_sub, sub_smul]
      abel

/-- Pointwise evaluation formula for `movingPlaneReflect`. -/
theorem movingPlaneReflect_apply (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (x : E) :
    movingPlaneReflect c e μ he x = x - (2 * (⟪x - c, e⟫_ℝ - μ)) • e := by
  rfl

/-- The linear part of `movingPlaneReflect c e μ he` is `movingPlaneLinearReflect e he`. -/
@[simp]
theorem movingPlaneReflect_linearIsometryEquiv (c e : E) (μ : ℝ) (he : ‖e‖ = 1) :
    (movingPlaneReflect c e μ he).linearIsometryEquiv = movingPlaneLinearReflect e he := by
  ext v
  rfl

/-- Decomposition of `movingPlaneReflect c e μ he x - c` into its linear reflection and shift. -/
theorem movingPlaneReflect_sub_center (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (x : E) :
    movingPlaneReflect c e μ he x - c =
      movingPlaneLinearReflect e he (x - c) + (2 * μ) • e := by
  rw [movingPlaneReflect_apply, movingPlaneLinearReflect_apply, mul_sub, sub_smul]
  abel

/-- Displacement vector from `movingPlaneReflect c e μ he x` to `x`. -/
theorem sub_movingPlaneReflect (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (x : E) :
    x - movingPlaneReflect c e μ he x = (2 * (⟪x - c, e⟫_ℝ - μ)) • e := by
  rw [movingPlaneReflect_apply, sub_sub_cancel]

/-- Reflecting across `{x | ⟪x - c, e⟫_ℝ = μ}` reflects the signed height `⟪x - c, e⟫_ℝ` across
`μ`. -/
@[simp]
theorem inner_movingPlaneReflect_sub_center (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (x : E) :
    ⟪movingPlaneReflect c e μ he x - c, e⟫_ℝ = 2 * μ - ⟪x - c, e⟫_ℝ := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [movingPlaneReflect_sub_center, inner_add_left, inner_movingPlaneLinearReflect_right,
    real_inner_smul_left, hee]
  ring

/-- Applying `movingPlaneReflect c e μ he` twice returns the original point. -/
@[simp]
theorem movingPlaneReflect_involutive (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (x : E) :
    movingPlaneReflect c e μ he (movingPlaneReflect c e μ he x) = x := by
  nth_rw 1 [movingPlaneReflect_apply]
  rw [inner_movingPlaneReflect_sub_center, movingPlaneReflect_apply]
  have hcoef : 2 * (2 * μ - ⟪x - c, e⟫_ℝ - μ) = -(2 * (⟪x - c, e⟫_ℝ - μ)) := by ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- `movingPlaneReflect c e μ he` is an involution on `E`. -/
theorem involutive_movingPlaneReflect (c e : E) (μ : ℝ) (he : ‖e‖ = 1) :
    Function.Involutive (movingPlaneReflect c e μ he) :=
  movingPlaneReflect_involutive c e μ he

/-- `movingPlaneReflect` is its own inverse as an `AffineIsometryEquiv`. -/
@[simp]
theorem movingPlaneReflect_symm (c e : E) (μ : ℝ) (he : ‖e‖ = 1) :
    (movingPlaneReflect c e μ he).symm = movingPlaneReflect c e μ he := by
  ext x
  rw [AffineIsometryEquiv.symm_apply_eq, movingPlaneReflect_involutive]

/-- Every point on the hyperplane `{x | ⟪x - c, e⟫_ℝ = μ}` is fixed by
`movingPlaneReflect c e μ he`. -/
theorem movingPlaneReflect_eq_self_of_inner_eq {c e x : E} {μ : ℝ} (he : ‖e‖ = 1)
    (hx : ⟪x - c, e⟫_ℝ = μ) :
    movingPlaneReflect c e μ he x = x := by
  rw [movingPlaneReflect_apply, hx, sub_self, mul_zero, zero_smul, sub_zero]

/-- Reversing both the unit normal `e` and the height `μ` leaves `movingPlaneReflect` unchanged. -/
theorem movingPlaneReflect_neg_dir (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (he_neg : ‖-e‖ = 1) (x : E) :
    movingPlaneReflect c (-e) (-μ) he_neg x = movingPlaneReflect c e μ he x := by
  rw [movingPlaneReflect_apply, movingPlaneReflect_apply, inner_neg_right, smul_neg,
    sub_neg_eq_add]
  have hcoef : 2 * (-⟪x - c, e⟫_ℝ - -μ) = -(2 * (⟪x - c, e⟫_ℝ - μ)) := by ring
  rw [hcoef, neg_smul, ← sub_eq_add_neg]

/-- Centered squared-norm identity for `movingPlaneReflect`:
`‖R_{c,e,μ}(x) - c‖ ^ 2 = ‖x - c‖ ^ 2 - 4 * μ * (⟪x - c, e⟫_ℝ - μ)`. -/
theorem norm_movingPlaneReflect_sub_center_sq (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (x : E) :
    ‖movingPlaneReflect c e μ he x - c‖ ^ 2 = ‖x - c‖ ^ 2 - 4 * μ * (⟪x - c, e⟫_ℝ - μ) := by
  have he2 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
  have hsub : movingPlaneReflect c e μ he x - c = (x - c) - (2 * (⟪x - c, e⟫_ℝ - μ)) • e := by
    rw [movingPlaneReflect_apply, sub_right_comm]
  rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    he2]
  ring

/-- For `0 ≤ μ`, `movingPlaneReflect c e μ he` maps points of `Metric.ball c R` strictly above
height `μ` into `Metric.ball c R`. -/
theorem movingPlaneReflect_mem_ball {c e x : E} {R μ : ℝ} (he : ‖e‖ = 1) (hμ : 0 ≤ μ)
    (hx : x ∈ Metric.ball c R) (hgt : μ < ⟪x - c, e⟫_ℝ) :
    movingPlaneReflect c e μ he x ∈ Metric.ball c R := by
  rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
  have hR : 0 < R := (norm_nonneg (x - c)).trans_lt hx
  have hsq := norm_movingPlaneReflect_sub_center_sq c e μ he x
  have hnn : 0 ≤ ‖movingPlaneReflect c e μ he x - c‖ := norm_nonneg _
  nlinarith [norm_nonneg (x - c), hnn]

/-- For `0 < μ`, `movingPlaneReflect c e μ he` maps points of `Metric.closedBall c R` strictly
above height `μ` into the open ball `Metric.ball c R`. -/
theorem movingPlaneReflect_mem_ball_of_mem_closedBall {c e x : E} {R μ : ℝ} (he : ‖e‖ = 1)
    (hμ : 0 < μ) (hx : x ∈ Metric.closedBall c R) (hgt : μ < ⟪x - c, e⟫_ℝ) :
    movingPlaneReflect c e μ he x ∈ Metric.ball c R := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hR : 0 ≤ R := (norm_nonneg (x - c)).trans hx
  have hsq := norm_movingPlaneReflect_sub_center_sq c e μ he x
  have hnn : 0 ≤ ‖movingPlaneReflect c e μ he x - c‖ := norm_nonneg _
  have hprod : 0 < 4 * μ * (⟪x - c, e⟫_ℝ - μ) := by nlinarith
  nlinarith [norm_nonneg (x - c), hnn, hprod]

/-- For `0 ≤ μ`, `movingPlaneReflect c e μ he` maps points of `Metric.closedBall c R` at or above
height `μ` into `Metric.closedBall c R`. -/
theorem movingPlaneReflect_mem_closedBall {c e x : E} {R μ : ℝ} (he : ‖e‖ = 1) (hμ : 0 ≤ μ)
    (hx : x ∈ Metric.closedBall c R) (hle : μ ≤ ⟪x - c, e⟫_ℝ) :
    movingPlaneReflect c e μ he x ∈ Metric.closedBall c R := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  have hR : 0 ≤ R := (norm_nonneg (x - c)).trans hx
  have hsq := norm_movingPlaneReflect_sub_center_sq c e μ he x
  have hnn : 0 ≤ ‖movingPlaneReflect c e μ he x - c‖ := norm_nonneg _
  nlinarith [norm_nonneg (x - c), hnn]

/-- `movingPlaneReflect c e μ he` is smooth of every order `n`. -/
@[fun_prop]
theorem contDiff_movingPlaneReflect {n : WithTop ℕ∞} (c e : E) (μ : ℝ) (he : ‖e‖ = 1) :
    ContDiff ℝ n (movingPlaneReflect c e μ he) := by
  let L : E →L[ℝ] E := (movingPlaneLinearReflect e he).toLinearIsometry.toContinuousLinearMap
  have heq : ⇑(movingPlaneReflect c e μ he) = fun x ↦ L (x - c) + (c + (2 * μ) • e) := by
    ext x
    have hsub := movingPlaneReflect_sub_center c e μ he x
    calc
      movingPlaneReflect c e μ he x
        = movingPlaneReflect c e μ he x - c + c := (sub_add_cancel _ _).symm
      _ = L (x - c) + (c + (2 * μ) • e) := by
        rw [hsub]
        change movingPlaneLinearReflect e he (x - c) + (2 * μ) • e + c =
          movingPlaneLinearReflect e he (x - c) + (c + (2 * μ) • e)
        abel
  rw [heq]
  exact (L.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const

/-- `movingPlaneReflect c e μ he` has constant Fréchet derivative
`(movingPlaneLinearReflect e he).toLinearIsometry.toContinuousLinearMap` at every point `x : E`. -/
theorem hasFDerivAt_movingPlaneReflect (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (x : E) :
    HasFDerivAt (movingPlaneReflect c e μ he)
      (movingPlaneLinearReflect e he).toLinearIsometry.toContinuousLinearMap x := by
  let L : E →L[ℝ] E := (movingPlaneLinearReflect e he).toLinearIsometry.toContinuousLinearMap
  have heq : ⇑(movingPlaneReflect c e μ he) =
      fun z ↦ L z + (c - movingPlaneLinearReflect e he c + (2 * μ) • e) := by
    ext z
    have hsub := movingPlaneReflect_sub_center c e μ he z
    calc
      movingPlaneReflect c e μ he z
        = movingPlaneReflect c e μ he z - c + c := (sub_add_cancel _ _).symm
      _ = L z + (c - movingPlaneLinearReflect e he c + (2 * μ) • e) := by
        rw [hsub, map_sub]
        change movingPlaneLinearReflect e he z - movingPlaneLinearReflect e he c +
            (2 * μ) • e + c =
          movingPlaneLinearReflect e he z +
            (c - movingPlaneLinearReflect e he c + (2 * μ) • e)
        abel
  rw [heq]
  exact L.hasFDerivAt.add_const _

/-- Fréchet derivative of `movingPlaneReflect c e μ he` at `x`. -/
@[simp]
theorem fderiv_movingPlaneReflect (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (x : E) :
    fderiv ℝ (movingPlaneReflect c e μ he) x =
      (movingPlaneLinearReflect e he).toLinearIsometry.toContinuousLinearMap :=
  (hasFDerivAt_movingPlaneReflect c e μ he x).fderiv

end LinearAndAffineReflect

section ReflectionFDeriv

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composing a map `u : E → F` with `movingPlaneReflect c e μ he` reverses the directional
derivative along `e`: `D(u ∘ R_{c,e,μ})(x)(e) = -Du(R_{c,e,μ}(x))(e)`. -/
theorem fderiv_comp_movingPlaneReflect_apply_self {c e x : E} {μ : ℝ} {he : ‖e‖ = 1} {u : E → F}
    (hu : DifferentiableAt ℝ u (movingPlaneReflect c e μ he x)) :
    fderiv ℝ (fun z ↦ u (movingPlaneReflect c e μ he z)) x e =
      -fderiv ℝ u (movingPlaneReflect c e μ he x) e := by
  have hcomp : HasFDerivAt (fun z ↦ u (movingPlaneReflect c e μ he z))
      ((fderiv ℝ u (movingPlaneReflect c e μ he x)).comp
        (movingPlaneLinearReflect e he).toLinearIsometry.toContinuousLinearMap) x :=
    hu.hasFDerivAt.comp x (hasFDerivAt_movingPlaneReflect c e μ he x)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, movingPlaneLinearReflect_self, map_neg]

/-- At any point `x` on the reflecting hyperplane `{x | ⟪x - c, e⟫_ℝ = μ}`, the directional
derivative along `e` of `z ↦ u (R_{c,e,μ}(z)) - u z` equals `-(2 : ℝ) • fderiv ℝ u x e`. -/
theorem fderiv_movingPlaneReflect_sub_apply_self_of_inner_eq {c e x : E} {μ : ℝ} (he : ‖e‖ = 1)
    (hx : ⟪x - c, e⟫_ℝ = μ) {u : E → F} (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun z ↦ u (movingPlaneReflect c e μ he z) - u z) x e =
      -(2 : ℝ) • fderiv ℝ u x e := by
  have hfix : movingPlaneReflect c e μ he x = x := movingPlaneReflect_eq_self_of_inner_eq he hx
  have hu' : DifferentiableAt ℝ u (movingPlaneReflect c e μ he x) := by rwa [hfix]
  have hrefl_diff : DifferentiableAt ℝ (fun z ↦ u (movingPlaneReflect c e μ he z)) x :=
    hu'.comp x (hasFDerivAt_movingPlaneReflect c e μ he x).differentiableAt
  rw [fderiv_fun_sub hrefl_diff hu, sub_apply,
    fderiv_comp_movingPlaneReflect_apply_self hu', hfix, neg_smul, two_smul]
  abel

end ReflectionFDeriv

section ReflectionLaplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Geometric invariance of the Euclidean Laplacian under `movingPlaneReflect`:
`Δ (u ∘ R_{c,e,μ}) x = Δ u (R_{c,e,μ} x)` with no differentiability hypothesis on `u`. -/
theorem laplacian_comp_movingPlaneReflect (c e : E) (μ : ℝ) (he : ‖e‖ = 1) (u : E → F) (x : E) :
    Δ (fun z ↦ u (movingPlaneReflect c e μ he z)) x =
      Δ u (movingPlaneReflect c e μ he x) :=
  congrFun (laplacian_comp_affineIsometryEquiv_right (movingPlaneReflect c e μ he) u) x

end ReflectionLaplacian

section SphericalCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open spherical cap `Σ_μ := B_R(c) ∩ {x : E | μ < ⟪x - c, e⟫_ℝ}` cut off from
`Metric.ball c R` above signed height `μ` in direction `e`. -/
def movingPlaneCap (c e : E) (R μ : ℝ) : Set E :=
  Metric.ball c R ∩ {x : E | μ < ⟪x - c, e⟫_ℝ}

/-- Unfolding identity for `movingPlaneCap`. -/
theorem movingPlaneCap_def (c e : E) (R μ : ℝ) :
    movingPlaneCap c e R μ = Metric.ball c R ∩ {x : E | μ < ⟪x - c, e⟫_ℝ} := by
  rfl

@[simp, grind =]
theorem mem_movingPlaneCap_iff {c e x : E} {R μ : ℝ} :
    x ∈ movingPlaneCap c e R μ ↔ x ∈ Metric.ball c R ∧ μ < ⟪x - c, e⟫_ℝ := by
  rfl

/-- Every spherical cap `movingPlaneCap c e R μ` is contained in `Metric.ball c R`. -/
theorem movingPlaneCap_subset_ball (c e : E) (R μ : ℝ) :
    movingPlaneCap c e R μ ⊆ Metric.ball c R :=
  Set.inter_subset_left

/-- For `0 ≤ μ`, `movingPlaneReflect c e μ he` maps `movingPlaneCap c e R μ` into
`Metric.ball c R`. -/
theorem movingPlaneReflect_mem_ball_of_mem_movingPlaneCap {c e x : E} {R μ : ℝ} (he : ‖e‖ = 1)
    (hμ : 0 ≤ μ) (hx : x ∈ movingPlaneCap c e R μ) :
    movingPlaneReflect c e μ he x ∈ Metric.ball c R :=
  movingPlaneReflect_mem_ball he hμ hx.1 hx.2

/-- The spherical cap `movingPlaneCap c e R μ` is open. -/
theorem isOpen_movingPlaneCap (c e : E) (R μ : ℝ) :
    IsOpen (movingPlaneCap c e R μ) :=
  Metric.isOpen_ball.inter
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const))

/-- The spherical cap `movingPlaneCap c e R μ` is convex. -/
theorem convex_movingPlaneCap (c e : E) (R μ : ℝ) :
    Convex ℝ (movingPlaneCap c e R μ) := by
  refine (convex_ball c R).inter fun x hx y hy a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hsub : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc
      a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hy
  · rcases hb.eq_or_lt with rfl | hb_pos
    · simp only [add_zero] at hab
      subst hab
      simpa using hx
    · have haμ : a * μ < a * ⟪x - c, e⟫_ℝ := mul_lt_mul_of_pos_left hx ha_pos
      have hbμ : b * μ < b * ⟪y - c, e⟫_ℝ := mul_lt_mul_of_pos_left hy hb_pos
      have habμ : a * μ + b * μ = μ := by rw [← add_mul, hab, one_mul]
      linarith

/-- The spherical cap `movingPlaneCap c e R μ` is preconnected. -/
theorem isPreconnected_movingPlaneCap (c e : E) (R μ : ℝ) :
    IsPreconnected (movingPlaneCap c e R μ) :=
  (convex_movingPlaneCap c e R μ).isPreconnected

/-- Whenever `‖e‖ = 1` and `-R ≤ μ < R`, the open spherical cap `movingPlaneCap c e R μ` is
nonempty. -/
theorem nonempty_movingPlaneCap {c e : E} {R μ : ℝ} (he : ‖e‖ = 1) (hlo : -R ≤ μ) (hhi : μ < R) :
    (movingPlaneCap c e R μ).Nonempty := by
  refine ⟨c + ((μ + R) / 2) • e, ?_⟩
  rw [mem_movingPlaneCap_iff, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he,
    mul_one, Real.norm_eq_abs, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
    mul_one]
  refine ⟨?_, by linarith⟩
  rw [abs_of_nonneg (by linarith)]
  linarith

end SphericalCap

section RadialAround

variable {E F : Type*} [SeminormedAddCommGroup E]

/-- A map `u : E → F` is radially symmetric around `c : E` on `s : Set E` if `u x = u y` whenever
`x, y ∈ s` satisfy `‖x - c‖ = ‖y - c‖`. -/
def IsRadialAround (c : E) (s : Set E) (u : E → F) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ‖x - c‖ = ‖y - c‖ → u x = u y

/-- Unfolding identity for `IsRadialAround`. -/
theorem isRadialAround_def (c : E) (s : Set E) (u : E → F) :
    IsRadialAround c s u = (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ‖x - c‖ = ‖y - c‖ → u x = u y) := by
  rfl

@[grind =]
theorem isRadialAround_iff {c : E} {s : Set E} {u : E → F} :
    IsRadialAround c s u ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ‖x - c‖ = ‖y - c‖ → u x = u y := by
  rfl

/-- Subset monotonicity of `IsRadialAround`. -/
theorem IsRadialAround.mono {c : E} {s₁ s₂ : Set E} {u : E → F} (h : IsRadialAround c s₂ u)
    (hsub : s₁ ⊆ s₂) :
    IsRadialAround c s₁ u :=
  fun _ hx _ hy hnorm ↦ h (hsub hx) (hsub hy) hnorm

/-- Global origin-radiality `Function.IsRadial u` is equivalent to `IsRadialAround 0 Set.univ u`. -/
theorem isRadial_iff_isRadialAround_zero_univ {u : E → F} :
    Function.IsRadial u ↔ IsRadialAround (0 : E) Set.univ u := by
  simp [Function.isRadial_def, isRadialAround_iff]

/-- Every globally radial function is radially symmetric around `0` on any subset `s : Set E`. -/
theorem isRadialAround_zero_of_isRadial {u : E → F} (hu : Function.IsRadial u)
    {s : Set E} :
    IsRadialAround (0 : E) s u :=
  (isRadial_iff_isRadialAround_zero_univ.mp hu).mono (Set.subset_univ s)

/-- Radial profile factorization: when `F` is nonempty, `u` is radially symmetric around `c` on `s`
if and only if `u x = g ‖x - c‖` on `s` for some one-dimensional profile `g : ℝ → F`. -/
theorem isRadialAround_iff_exists_profile [hF : Nonempty F] {c : E} {s : Set E} {u : E → F} :
    IsRadialAround c s u ↔ ∃ g : ℝ → F, ∀ x ∈ s, u x = g ‖x - c‖ := by
  classical
  constructor
  · intro hu
    refine ⟨fun r ↦ if h : ∃ y ∈ s, ‖y - c‖ = r then u h.choose else Classical.choice hF,
      fun x hx ↦ ?_⟩
    have hex : ∃ y ∈ s, ‖y - c‖ = ‖x - c‖ := ⟨x, hx, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hu hx hex.choose_spec.1 hex.choose_spec.2.symm
  · rintro ⟨g, hg⟩ x hx y hy hnorm
    rw [hg x hx, hg y hy, hnorm]

end RadialAround

section RadialReflection

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any two distinct points `x, y : E` at equal distance from `c` are swapped by the central
hyperplane reflection `movingPlaneReflect c e 0 he` along `e := ‖x - y‖⁻¹ • (x - y)`. -/
theorem movingPlaneReflect_zero_eq_of_norm_sub_eq {c x y : E} (hx : x ≠ y)
    (hnorm : ‖x - c‖ = ‖y - c‖) :
    movingPlaneReflect c (‖x - y‖⁻¹ • (x - y)) 0
      (norm_smul_inv_norm (sub_ne_zero.mpr hx)) x = y := by
  have hd_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hyc : y - c = (x - c) - (x - y) := by abel
  have hinner : 2 * ⟪x - c, x - y⟫_ℝ = ‖x - y‖ ^ 2 := by
    have hsq : ‖y - c‖ ^ 2 = ‖x - c‖ ^ 2 - 2 * ⟪x - c, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
      rw [hyc, norm_sub_sq_real]
    rw [← hnorm] at hsq
    linarith
  rw [movingPlaneReflect_apply, sub_zero, real_inner_smul_right, smul_smul]
  have hcoef : 2 * (‖x - y‖⁻¹ * ⟪x - c, x - y⟫_ℝ) * ‖x - y‖⁻¹ = 1 := by
    calc
      2 * (‖x - y‖⁻¹ * ⟪x - c, x - y⟫_ℝ) * ‖x - y‖⁻¹
        = (2 * ⟪x - c, x - y⟫_ℝ) * (‖x - y‖ ^ 2)⁻¹ := by rw [sq, mul_inv]; ring
      _ = ‖x - y‖ ^ 2 * (‖x - y‖ ^ 2)⁻¹ := by rw [hinner]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hd_ne)
  rw [hcoef, one_smul, sub_sub_cancel]

/-- Invariance of `u` on `s` under all central hyperplane reflections `movingPlaneReflect c e 0 he`
(`‖e‖ = 1`) implies `IsRadialAround c s u`. -/
theorem isRadialAround_of_forall_movingPlaneReflect_zero_eq {c : E} {s : Set E} {u : E → F}
    (h : ∀ (e : E) (he : ‖e‖ = 1), ∀ x ∈ s, u (movingPlaneReflect c e 0 he x) = u x) :
    IsRadialAround c s u := by
  intro x hx y hy hnorm
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · have hrefl := h (‖x - y‖⁻¹ • (x - y)) (norm_smul_inv_norm (sub_ne_zero.mpr hxy)) x hx
    rwa [movingPlaneReflect_zero_eq_of_norm_sub_eq hxy hnorm, eq_comm] at hrefl

end RadialReflection

end PaperLib.MovingPlanes
