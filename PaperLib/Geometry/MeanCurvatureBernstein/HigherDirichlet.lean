/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.HigherVariational
public import PaperLib.Geometry.MeanCurvatureBernstein.HigherBarrier
import PaperLib.Geometry.MeanCurvatureBernstein.HigherBootstrap
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bombieri–De Giorgi–Giusti Dirichlet problem on `B_R ⊆ ℝ⁸`

For every radius `R ≥ 1`, this module constructs a smooth (`C^∞`) minimal graph `u_R` on the ball
`B_R = Metric.ball (0 : ℝ⁸) R`, continuous on `Metric.closedBall 0 R`, solving:

* `graphMeanCurvature u_R z = 0` on `B_R`,
* `u_R z = (1 / 4) * R * (halfSqA z - halfSqB z) = barrierSub z` on `∂B_R`,
* `u_R (swapCoord z) = -u_R z` and `u_R z = 0` on the Simons cone `{halfSqA z = halfSqB z}`,
* `barrierSub z ≤ u_R z ≤ barrierSuper z` on `closedBall 0 R ∩ barrierClosedSector`,
* `|u_R z| ≤ ‖z‖ ^ 3 + 30 * ‖z‖ ^ 2 + 500 * ‖z‖` for all `z ∈ closedBall 0 R`.

## Main results

* `TauCeti.dirichletBoundary`: the homogeneous quadratic boundary datum.
* `TauCeti.exists_bdg_dirichlet_minimal_graph`: existence of the smooth minimal graph `u_R` on
  `B_R` sandwiched between the Bombieri–De Giorgi–Giusti barriers.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open PaperLib.Geometry.MeanCurvatureBernstein
open TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti

local notation "E8" => EuclideanSpace ℝ (Fin 8)

/-- The Bombieri–De Giorgi–Giusti homogeneous quadratic Dirichlet boundary datum on `ℝ⁸`,
agreeing with `barrierSub` on the sphere `‖z‖ = R`. -/
@[expose] def dirichletBoundary (R : ℝ) (z : E8) : ℝ :=
  (1 / 4 : ℝ) * R * (halfSqA z - halfSqB z)

@[simp] theorem dirichletBoundary_zero (R : ℝ) : dirichletBoundary R 0 = 0 := by
  rw [dirichletBoundary, halfSqA_def, halfSqB_def]
  simp

private theorem dirichletBoundary_contDiff (R : ℝ) : ContDiff ℝ ∞ (dirichletBoundary R) :=
  contDiff_const.mul (contDiff_halfSqA.sub contDiff_halfSqB)

/-! ### Part 1: Affine barriers on `B_R` -/

section AffineBarriers

private def signVec (z : E8) : E8 :=
  WithLp.toLp 2 fun i : Fin 8 ↦ if i.val < 4 then z i else -z i

private theorem inner_signVec_left (y x : E8) :
    ⟪signVec y, x⟫_ℝ = ∑ i : Fin 8, (if i.val < 4 then y i else -y i) * x i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [signVec, RCLike.inner_apply, mul_comm]

private theorem norm_signVec (y : E8) : ‖signVec y‖ = ‖y‖ := by
  have h1 : ‖signVec y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [signVec]
    split_ifs <;> ring
  nlinarith [norm_nonneg (signVec y), norm_nonneg y]

private theorem halfSqA_sub_halfSqB_eq_inner (z : E8) :
    halfSqA z - halfSqB z = ⟪signVec z, z⟫_ℝ := by
  rw [inner_signVec_left]
  simp only [halfSqA_def, halfSqB_def]
  rw [Fin.sum_univ_eight]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private theorem dirichletBoundary_taylor (R : ℝ) (y₀ x : E8) :
    dirichletBoundary R x =
      dirichletBoundary R y₀ + (R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ +
        dirichletBoundary R (x - y₀) := by
  unfold dirichletBoundary
  rw [halfSqA_sub_halfSqB_eq_inner, halfSqA_sub_halfSqB_eq_inner, halfSqA_sub_halfSqB_eq_inner,
    inner_signVec_left, inner_signVec_left, inner_signVec_left, inner_signVec_left]
  have hsum : ∑ i : Fin 8, (if i.val < 4 then x i else -x i) * x i =
      ∑ i : Fin 8, (if i.val < 4 then y₀ i else -y₀ i) * y₀ i +
      2 * ∑ i : Fin 8, (if i.val < 4 then y₀ i else -y₀ i) * (x - y₀) i +
      ∑ i : Fin 8, (if i.val < 4 then (x - y₀) i else -(x - y₀) i) * (x - y₀) i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply]
    split_ifs <;> ring
  rw [hsum]
  ring

private theorem abs_dirichletBoundary_le (R : ℝ) (hR : 0 ≤ R) (z : E8) :
    |dirichletBoundary R z| ≤ (R / 4) * ‖z‖ ^ 2 := by
  unfold dirichletBoundary
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_of_nonneg hR]
  have h1 : |halfSqA z - halfSqB z| ≤ ‖z‖ ^ 2 := by
    rw [abs_le]
    have hA := halfSqA_nonneg z
    have hB := halfSqB_nonneg z
    have hsum := halfSqA_add_halfSqB z
    constructor <;> linarith
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 4 : ℝ) * R)
  linarith

private theorem norm_sq_sub_le_two_inner_on_ball {R : ℝ} {y₀ x : E8}
    (hy₀ : ‖y₀‖ = R) (hx : ‖x‖ ≤ R) :
    ‖x - y₀‖ ^ 2 ≤ 2 * ⟪y₀, y₀ - x⟫_ℝ := by
  have h1 : ‖x - y₀‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y₀⟫_ℝ + ‖y₀‖ ^ 2 := norm_sub_sq_real x y₀
  have h2 : 2 * ⟪y₀, y₀ - x⟫_ℝ = 2 * ‖y₀‖ ^ 2 - 2 * ⟪x, y₀⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y₀ x]; ring
  have hsq : ‖x‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by
    rw [hy₀]
    exact pow_le_pow_left₀ (norm_nonneg x) hx 2
  linarith

private def upperAffineBarrier (R : ℝ) (y₀ x : E8) : ℝ :=
  dirichletBoundary R y₀ + (R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ + (R / 2) * ⟪y₀, y₀ - x⟫_ℝ

private def lowerAffineBarrier (R : ℝ) (y₀ x : E8) : ℝ :=
  dirichletBoundary R y₀ + (R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ - (R / 2) * ⟪y₀, y₀ - x⟫_ℝ

private theorem dirichletBoundary_le_upperAffineBarrier {R : ℝ} (hR : 0 ≤ R) {y₀ x : E8}
    (hy₀ : ‖y₀‖ = R) (hx : ‖x‖ ≤ R) :
    dirichletBoundary R x ≤ upperAffineBarrier R y₀ x := by
  rw [dirichletBoundary_taylor R y₀ x]
  unfold upperAffineBarrier
  have h1 := (abs_le.1 (abs_dirichletBoundary_le R hR (x - y₀))).2
  have h2 := norm_sq_sub_le_two_inner_on_ball hy₀ hx
  nlinarith

private theorem lowerAffineBarrier_le_dirichletBoundary {R : ℝ} (hR : 0 ≤ R) {y₀ x : E8}
    (hy₀ : ‖y₀‖ = R) (hx : ‖x‖ ≤ R) :
    lowerAffineBarrier R y₀ x ≤ dirichletBoundary R x := by
  rw [dirichletBoundary_taylor R y₀ x]
  unfold lowerAffineBarrier
  have h1 := (abs_le.1 (abs_dirichletBoundary_le R hR (x - y₀))).1
  have h2 := norm_sq_sub_le_two_inner_on_ball hy₀ hx
  nlinarith

private theorem abs_upperAffineBarrier_sub_le {R : ℝ} (hR : 0 ≤ R) {y₀ x : E8} (hy₀ : ‖y₀‖ = R) :
    |upperAffineBarrier R y₀ x - dirichletBoundary R y₀| ≤ R ^ 2 * ‖x - y₀‖ := by
  unfold upperAffineBarrier
  have hsub : dirichletBoundary R y₀ + (R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ +
      (R / 2) * ⟪y₀, y₀ - x⟫_ℝ - dirichletBoundary R y₀ =
      (R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ + (R / 2) * ⟪y₀, y₀ - x⟫_ℝ := by ring
  rw [hsub]
  calc |(R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ + (R / 2) * ⟪y₀, y₀ - x⟫_ℝ|
      ≤ |(R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ| + |(R / 2) * ⟪y₀, y₀ - x⟫_ℝ| := abs_add_le _ _
    _ = (R / 2) * |⟪signVec y₀, x - y₀⟫_ℝ| + (R / 2) * |⟪y₀, y₀ - x⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R / 2)]
    _ ≤ (R / 2) * (‖signVec y₀‖ * ‖x - y₀‖) + (R / 2) * (‖y₀‖ * ‖y₀ - x‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
    _ = R ^ 2 * ‖x - y₀‖ := by
        rw [norm_signVec, hy₀, norm_sub_rev]; ring

private theorem abs_lowerAffineBarrier_sub_le {R : ℝ} (hR : 0 ≤ R) {y₀ x : E8} (hy₀ : ‖y₀‖ = R) :
    |lowerAffineBarrier R y₀ x - dirichletBoundary R y₀| ≤ R ^ 2 * ‖x - y₀‖ := by
  unfold lowerAffineBarrier
  have hsub : dirichletBoundary R y₀ + (R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ -
      (R / 2) * ⟪y₀, y₀ - x⟫_ℝ - dirichletBoundary R y₀ =
      (R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ + (-(R / 2) * ⟪y₀, y₀ - x⟫_ℝ) := by ring
  rw [hsub]
  calc |(R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ + -(R / 2) * ⟪y₀, y₀ - x⟫_ℝ|
      ≤ |(R / 2) * ⟪signVec y₀, x - y₀⟫_ℝ| + |-(R / 2) * ⟪y₀, y₀ - x⟫_ℝ| := abs_add_le _ _
    _ = (R / 2) * |⟪signVec y₀, x - y₀⟫_ℝ| + (R / 2) * |⟪y₀, y₀ - x⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ R / 2)]
    _ ≤ (R / 2) * (‖signVec y₀‖ * ‖x - y₀‖) + (R / 2) * (‖y₀‖ * ‖y₀ - x‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity))
    _ = R ^ 2 * ‖x - y₀‖ := by
        rw [norm_signVec, hy₀, norm_sub_rev]; ring

end AffineBarriers

/-! ### Part 2: `swapCoord` and `O(4) × O(4)` isometries -/

section Symmetries

private def swapCoordFun (z : E8) : E8 :=
  WithLp.toLp 2 fun i : Fin 8 ↦ z ⟨(i.val + 4) % 8, Nat.mod_lt _ (by omega)⟩

private def swapCoord : E8 ≃ₗᵢ[ℝ] E8 where
  toFun := swapCoordFun
  invFun := swapCoordFun
  left_inv z := by
    ext i
    simp only [swapCoordFun]
    have hidx : (⟨((i.val + 4) % 8 + 4) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
  right_inv z := by
    ext i
    simp only [swapCoordFun]
    have hidx : (⟨((i.val + 4) % 8 + 4) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
  map_add' x y := by ext i; simp [swapCoordFun]
  map_smul' c x := by ext i; simp [swapCoordFun]
  norm_map' z := by
    change ‖swapCoordFun z‖ = ‖z‖
    have hsq : ‖swapCoordFun z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_eight, Fin.sum_univ_eight]
      simp only [swapCoordFun]
      change z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2 + z 7 ^ 2 + z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 =
        z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2 + z 7 ^ 2
      ring
    nlinarith [norm_nonneg z, norm_nonneg (swapCoordFun z)]

private theorem halfSqA_swapCoord (z : E8) : halfSqA (swapCoord z) = halfSqB z := by
  rw [halfSqA_def, halfSqB_def]
  change (swapCoordFun z) 0 ^ 2 + (swapCoordFun z) 1 ^ 2 + (swapCoordFun z) 2 ^ 2 +
      (swapCoordFun z) 3 ^ 2 = z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2 + z 7 ^ 2
  simp [swapCoordFun]

private theorem halfSqB_swapCoord (z : E8) : halfSqB (swapCoord z) = halfSqA z := by
  rw [halfSqA_def, halfSqB_def]
  change (swapCoordFun z) 4 ^ 2 + (swapCoordFun z) 5 ^ 2 + (swapCoordFun z) 6 ^ 2 +
      (swapCoordFun z) 7 ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2
  simp [swapCoordFun]

private theorem dirichletBoundary_swapCoord (R : ℝ) (z : E8) :
    dirichletBoundary R (swapCoord z) = -dirichletBoundary R z := by
  unfold dirichletBoundary
  rw [halfSqA_swapCoord, halfSqB_swapCoord]
  ring

private def householder4Fun (u x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  x - ((2 * ⟪u, x⟫_ℝ) / ‖u‖ ^ 2) • u

private def householder4 (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  if hu : u = 0 then LinearIsometryEquiv.refl ℝ _
  else
    { toFun := householder4Fun u
      invFun := householder4Fun u
      left_inv := fun x ↦ by
        dsimp only [householder4Fun]
        have hpos : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hc : (2 * (⟪u, x⟫_ℝ - 2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2 * ‖u‖ ^ 2)) / ‖u‖ ^ 2 =
            -((2 * ⟪u, x⟫_ℝ) / ‖u‖ ^ 2) := by
          field_simp [hpos]; ring
        rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
      right_inv := fun x ↦ by
        dsimp only [householder4Fun]
        have hpos : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hc : (2 * (⟪u, x⟫_ℝ - 2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2 * ‖u‖ ^ 2)) / ‖u‖ ^ 2 =
            -((2 * ⟪u, x⟫_ℝ) / ‖u‖ ^ 2) := by
          field_simp [hpos]; ring
        rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
      map_add' := fun x y ↦ by
        dsimp only [householder4Fun]
        rw [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun c x ↦ by
        dsimp only [householder4Fun]
        rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring
      norm_map' := fun x ↦ by
        change ‖householder4Fun u x‖ = ‖x‖
        have hpos : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
        have hsq : ‖householder4Fun u x‖ ^ 2 = ‖x‖ ^ 2 := by
          dsimp only [householder4Fun]
          rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x u, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs]
          field_simp [hpos]; ring
        nlinarith [norm_nonneg x, norm_nonneg (householder4Fun u x)] }

private theorem exists_isometry4_to_first (v : EuclideanSpace ℝ (Fin 4)) :
    ∃ Q : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      Q v = ‖v‖ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
  let w : EuclideanSpace ℝ (Fin 4) := ‖v‖ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 4) := v - w
  refine ⟨householder4 u, ?_⟩
  have hnw : ‖w‖ = ‖v‖ := by
    have he0 : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 := by
      have hsq : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
        simp
      nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))]
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg v), he0, mul_one]
  by_cases hu : u = 0
  · rw [householder4, dite_eq_left hu]
    change v = w
    exact sub_eq_zero.1 hu
  · rw [householder4, dite_eq_right hu]
    change householder4Fun u v = w
    dsimp only [householder4Fun]
    have hpos : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
    have h2in : 2 * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 := by
      have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real v w
      have hin : ⟪u, v⟫_ℝ = ‖v‖ ^ 2 - ⟪v, w⟫_ℝ := by
        dsimp only [u]
        rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm w v]
      rw [hnw] at hsq
      linarith
    rw [h2in, div_self hpos, one_smul]
    dsimp only [u]
    abel

private def splitA (z : E8) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦ z ⟨j.val, by omega⟩

private def splitB (z : E8) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j : Fin 4 ↦ z ⟨j.val + 4, by omega⟩

private def joinAB (a b : EuclideanSpace ℝ (Fin 4)) : E8 :=
  WithLp.toLp 2 fun i : Fin 8 ↦
    if h : i.val < 4 then a ⟨i.val, h⟩ else b ⟨i.val - 4, by omega⟩

private theorem splitA_joinAB (a b : EuclideanSpace ℝ (Fin 4)) : splitA (joinAB a b) = a := by
  ext j; simp [splitA, joinAB]

private theorem splitB_joinAB (a b : EuclideanSpace ℝ (Fin 4)) : splitB (joinAB a b) = b := by
  ext j
  simp only [splitB, joinAB]
  have hnot : ¬ (j.val + 4 < 4) := by omega
  rw [dite_eq_right hnot]
  exact congrArg b (Fin.ext (by dsimp; omega))

private theorem joinAB_split (z : E8) : joinAB (splitA z) (splitB z) = z := by
  ext i
  simp only [joinAB, splitA, splitB]
  split_ifs with h
  · rfl
  · exact congrArg z (Fin.ext (by dsimp; omega))

private theorem norm_sq_joinAB (a b : EuclideanSpace ℝ (Fin 4)) :
    ‖joinAB a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [joinAB]
  norm_num
  ring

private theorem halfSqA_joinAB (a b : EuclideanSpace ℝ (Fin 4)) :
    halfSqA (joinAB a b) = ‖a‖ ^ 2 := by
  rw [halfSqA_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [joinAB]
  norm_num

private theorem halfSqB_joinAB (a b : EuclideanSpace ℝ (Fin 4)) :
    halfSqB (joinAB a b) = ‖b‖ ^ 2 := by
  rw [halfSqB_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [joinAB]
  norm_num

private def blockIsometry (Q₁ Q₂ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    E8 ≃ₗᵢ[ℝ] E8 where
  toFun z := joinAB (Q₁ (splitA z)) (Q₂ (splitB z))
  invFun z := joinAB (Q₁.symm (splitA z)) (Q₂.symm (splitB z))
  left_inv z := by
    simp only [splitA_joinAB, splitB_joinAB, LinearIsometryEquiv.symm_apply_apply, joinAB_split]
  right_inv z := by
    simp only [splitA_joinAB, splitB_joinAB, LinearIsometryEquiv.apply_symm_apply, joinAB_split]
  map_add' x y := by
    have hA : splitA (x + y) = splitA x + splitA y := by ext j; rfl
    have hB : splitB (x + y) = splitB x + splitB y := by ext j; rfl
    rw [hA, hB, map_add, map_add]
    ext i; simp only [joinAB, PiLp.add_apply]; split_ifs <;> rfl
  map_smul' c x := by
    have hA : splitA (c • x) = c • splitA x := by ext j; rfl
    have hB : splitB (c • x) = c • splitB x := by ext j; rfl
    rw [hA, hB, map_smul, map_smul]
    ext i; simp only [joinAB, PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
  norm_map' z := by
    change ‖joinAB (Q₁ (splitA z)) (Q₂ (splitB z))‖ = ‖z‖
    have hsq : ‖joinAB (Q₁ (splitA z)) (Q₂ (splitB z))‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_sq_joinAB, Q₁.norm_map, Q₂.norm_map, ← norm_sq_joinAB, joinAB_split]
    nlinarith [norm_nonneg z, norm_nonneg (joinAB (Q₁ (splitA z)) (Q₂ (splitB z)))]

private theorem dirichletBoundary_blockIsometry (R : ℝ)
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (z : E8) :
    dirichletBoundary R (blockIsometry Q₁ Q₂ z) = dirichletBoundary R z := by
  unfold dirichletBoundary
  have hA : halfSqA (blockIsometry Q₁ Q₂ z) = halfSqA z := by
    change halfSqA (joinAB (Q₁ (splitA z)) (Q₂ (splitB z))) = halfSqA z
    rw [halfSqA_joinAB, Q₁.norm_map, ← halfSqA_joinAB (splitA z) (splitB z), joinAB_split]
  have hB : halfSqB (blockIsometry Q₁ Q₂ z) = halfSqB z := by
    change halfSqB (joinAB (Q₁ (splitA z)) (Q₂ (splitB z))) = halfSqB z
    rw [halfSqB_joinAB, Q₂.norm_map, ← halfSqB_joinAB (splitA z) (splitB z), joinAB_split]
  rw [hA, hB]

end Symmetries

/-! ### Part 3: Modular steps for the Dirichlet solution on `B_R` -/

private theorem add_sub_eq_sub_add {V : Type*} [AddCommGroup V] (a b c : V) :
    a + b - c = (a - c) + b := by abel

private theorem neg_sub_neg_eq {V : Type*} [AddCommGroup V] (a b : V) :
    (-a) - (-b) = -(a - b) := by abel

private theorem neg_sub_neg_right_eq {V : Type*} [AddCommGroup V] (a b : V) :
    -(a - (-b)) = (-a) - b := by abel

private theorem bdg_affine_barriers {R M : ℝ} (hR_pos : 0 < R)
    {u₀ uW : W1p volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2}
    (hu₀_val : (W1p.value u₀ : E8 → ℝ) =ᵐ[volume.restrict (ball (0 : E8) R)] dirichletBoundary R)
    (huW_bdry : uW - u₀ ∈ w1p0Submodule volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2)
    (huW_sol : IsTruncAreaWeakSol M uW)
    {uSmooth : E8 → ℝ} (huSmooth_inf : ContDiffOn ℝ ∞ uSmooth (ball (0 : E8) R))
    (huSmooth_ae : (W1p.value uW : E8 → ℝ) =ᵐ[volume.restrict (ball (0 : E8) R)] uSmooth)
    (y₀ : E8) (hy₀ : y₀ ∈ sphere (0 : E8) R) :
    ∀ x ∈ ball (0 : E8) R,
      lowerAffineBarrier R y₀ x ≤ uSmooth x ∧ uSmooth x ≤ upperAffineBarrier R y₀ x := by
  let B : Opens E8 := ⟨ball (0 : E8) R, isOpen_ball⟩
  have hBb : Bornology.IsBounded (B : Set E8) := isBounded_ball
  have hy₀_norm : ‖y₀‖ = R := by simpa [mem_sphere_zero_iff_norm] using hy₀
  let cPos : ℝ := dirichletBoundary R y₀ - (R / 2) * ⟪signVec y₀, y₀⟫_ℝ +
    (R / 2) * ⟪y₀, y₀⟫_ℝ
  let vPos : E8 := (R / 2) • signVec y₀ - (R / 2) • y₀
  have hupper_eq : ∀ x : E8, upperAffineBarrier R y₀ x = cPos + ⟪vPos, x⟫_ℝ := fun x ↦ by
    unfold upperAffineBarrier
    dsimp only [cPos, vPos]
    rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_right, inner_sub_right]
    simp only [RCLike.conj_to_real]
    ring
  obtain ⟨LP, hLP_val, _, hLP_sol⟩ := isTruncAreaWeakSol_of_affine M (D := B) hBb cPos vPos
  have hφ_le_LP : ∀ᵐ x ∂volume.restrict (B : Set E8), W1p.value u₀ x ≤ W1p.value LP x := by
    filter_upwards [hu₀_val, hLP_val, ae_restrict_mem B.isOpen.measurableSet] with x hx1 hx2 hxB
    rw [hx1, hx2, ← hupper_eq x]
    exact dirichletBoundary_le_upperAffineBarrier hR_pos.le hy₀_norm
      (le_of_lt (by simpa [B, mem_ball_zero_iff] using hxB))
  have hu_le_LP := ae_le_of_isTruncAreaWeakSol_of_posPart_mem_w1p0 hBb huW_sol hLP_sol
    (posPart_sub_mem_w1p0_of_ae_le huW_bdry hφ_le_LP)
  have hu_le_upper_ae : ∀ᵐ x ∂volume.restrict (B : Set E8),
      uSmooth x ≤ upperAffineBarrier R y₀ x := by
    filter_upwards [huSmooth_ae, hu_le_LP, hLP_val] with x h1 h2 h3
    rw [← h1, hupper_eq x, ← h3]; exact h2
  let cNeg : ℝ := dirichletBoundary R y₀ - (R / 2) * ⟪signVec y₀, y₀⟫_ℝ -
    (R / 2) * ⟪y₀, y₀⟫_ℝ
  let vNeg : E8 := (R / 2) • signVec y₀ + (R / 2) • y₀
  have hlower_eq : ∀ x : E8, lowerAffineBarrier R y₀ x = cNeg + ⟪vNeg, x⟫_ℝ := fun x ↦ by
    unfold lowerAffineBarrier
    dsimp only [cNeg, vNeg]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_sub_right, inner_sub_right]
    simp only [RCLike.conj_to_real]
    ring
  obtain ⟨LN, hLN_val, _, hLN_sol⟩ := isTruncAreaWeakSol_of_affine M (D := B) hBb cNeg vNeg
  have hneg_bdry : (-uW) - (-u₀) ∈ w1p0Submodule volume B 2 := by
    rw [neg_sub_neg_eq]
    exact (w1p0Submodule volume B 2).neg_mem huW_bdry
  have hneg_le : ∀ᵐ x ∂volume.restrict (B : Set E8),
      W1p.value (-u₀) x ≤ W1p.value (-LN) x := by
    filter_upwards [W1p.value_neg_ae u₀, W1p.value_neg_ae LN, hu₀_val, hLN_val,
      ae_restrict_mem B.isOpen.measurableSet] with x h1 h2 h3 h4 hxB
    rw [h1, Pi.neg_apply, h2, Pi.neg_apply, h3, h4, ← hlower_eq x]
    exact neg_le_neg (lowerAffineBarrier_le_dirichletBoundary hR_pos.le hy₀_norm
      (le_of_lt (by simpa [B, mem_ball_zero_iff] using hxB)))
  have hneg_u := ae_le_of_isTruncAreaWeakSol_of_posPart_mem_w1p0 hBb
    (isTruncAreaWeakSol_neg huW_sol) (isTruncAreaWeakSol_neg hLN_sol)
    (posPart_sub_mem_w1p0_of_ae_le hneg_bdry hneg_le)
  have hlower_le_u_ae : ∀ᵐ x ∂volume.restrict (B : Set E8),
      lowerAffineBarrier R y₀ x ≤ uSmooth x := by
    filter_upwards [huSmooth_ae, hneg_u, W1p.value_neg_ae uW, W1p.value_neg_ae LN, hLN_val]
      with x h1 h2 h3 h4 h5
    rw [h3, Pi.neg_apply, h4, Pi.neg_apply] at h2
    rw [← h1, hlower_eq x, ← h5]; linarith
  have hupper_cont : Continuous (upperAffineBarrier R y₀) := by
    have heq : upperAffineBarrier R y₀ = fun x ↦ cPos + ⟪vPos, x⟫_ℝ := funext hupper_eq
    rw [heq]; exact continuous_const.add (innerSL ℝ vPos).continuous
  have hlower_cont : Continuous (lowerAffineBarrier R y₀) := by
    have heq : lowerAffineBarrier R y₀ = fun x ↦ cNeg + ⟪vNeg, x⟫_ℝ := funext hlower_eq
    rw [heq]; exact continuous_const.add (innerSL ℝ vNeg).continuous
  intro x hx
  constructor
  · have hle : ∀ y ∈ (B : Set E8), max (lowerAffineBarrier R y₀ y - uSmooth y) 0 = 0 := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ B.isOpen
        ((hlower_cont.continuousOn.sub huSmooth_inf.continuousOn).sup continuousOn_const)
        continuousOn_const
      filter_upwards [hlower_le_u_ae] with y hy
      exact max_eq_right (sub_nonpos.2 hy)
    have := hle x hx
    linarith [le_max_left (lowerAffineBarrier R y₀ x - uSmooth x) 0]
  · have hle : ∀ y ∈ (B : Set E8), max (uSmooth y - upperAffineBarrier R y₀ y) 0 = 0 := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ B.isOpen
        ((huSmooth_inf.continuousOn.sub hupper_cont.continuousOn).sup continuousOn_const)
        continuousOn_const
      filter_upwards [hu_le_upper_ae] with y hy
      exact max_eq_right (sub_nonpos.2 hy)
    have := hle x hx
    linarith [le_max_left (uSmooth x - upperAffineBarrier R y₀ x) 0]

private theorem bdg_shift_diff_fr {R : ℝ} {u : E8 → ℝ}
    (hu_cont : ContinuousOn u (closedBall (0 : E8) R))
    (hu_lip_bdry : ∀ y₀ ∈ sphere (0 : E8) R, ∀ x ∈ closedBall (0 : E8) R,
      |u x - u y₀| ≤ R ^ 2 * ‖x - y₀‖)
    (h : E8) :
    let Dh : Set E8 := ball (0 : E8) R ∩ (fun x ↦ x + h) ⁻¹' ball (0 : E8) R
    let diffFun : E8 → ℝ := fun x ↦ max (u (x + h) - (u x + R ^ 2 * ‖h‖)) 0
    ContinuousOn diffFun (closure Dh) ∧ ∀ z ∈ frontier Dh, diffFun z = 0 := by
  intro Dh diffFun
  have hDh_open : IsOpen Dh :=
    isOpen_ball.inter (isOpen_ball.preimage (continuous_add_const h))
  have hcl_Dh : closure Dh ⊆
      closedBall (0 : E8) R ∩ (fun x ↦ x + h) ⁻¹' closedBall (0 : E8) R :=
    closure_minimal
      (inter_subset_inter ball_subset_closedBall (preimage_mono ball_subset_closedBall))
      (isClosed_closedBall.inter (isClosed_closedBall.preimage (continuous_add_const h)))
  constructor
  · have hc1 : ContinuousOn (fun x ↦ u (x + h)) (closure Dh) :=
      hu_cont.comp (continuous_add_const h).continuousOn
        fun x hx ↦ Set.mem_preimage.1 (hcl_Dh hx).2
    have hc2 : ContinuousOn (fun x ↦ u x + R ^ 2 * ‖h‖) (closure Dh) :=
      (hu_cont.mono fun x hx ↦ (hcl_Dh hx).1).add continuousOn_const
    exact (hc1.sub hc2).sup continuousOn_const
  · intro z hz
    have hz_cl := hcl_Dh hz.1
    have hz_not : z ∉ Dh := fun hmem ↦ hz.2 (hDh_open.interior_eq.symm ▸ hmem)
    have hle_z : u (z + h) ≤ u z + R ^ 2 * ‖h‖ := by
      by_cases hzB : z ∈ ball (0 : E8) R
      · have hzh_not : z + h ∉ ball (0 : E8) R := fun hmem ↦ hz_not ⟨hzB, hmem⟩
        have hzhS : z + h ∈ sphere (0 : E8) R := by
          have h1 : ‖z + h‖ ≤ R := mem_closedBall_zero_iff.1 (Set.mem_preimage.1 hz_cl.2)
          have h2 : R ≤ ‖z + h‖ := by simpa [mem_ball_zero_iff, not_lt] using hzh_not
          simpa [mem_sphere_zero_iff_norm] using le_antisymm h1 h2
        have hbd := hu_lip_bdry (z + h) hzhS z hz_cl.1
        have hnorm : ‖z - (z + h)‖ = ‖h‖ := by
          rw [show z - (z + h) = -h by abel, norm_neg]
        rw [hnorm] at hbd
        linarith [(abs_le.1 hbd).1]
      · have hzS : z ∈ sphere (0 : E8) R := by
          have h1 : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz_cl.1
          have h2 : R ≤ ‖z‖ := by simpa [mem_ball_zero_iff, not_lt] using hzB
          simpa [mem_sphere_zero_iff_norm] using le_antisymm h1 h2
        have hbd := hu_lip_bdry z hzS (z + h) hz_cl.2
        have hnorm : ‖z + h - z‖ = ‖h‖ := by rw [add_sub_cancel_left]
        rw [hnorm] at hbd
        linarith [(abs_le.1 hbd).2]
    exact max_eq_right (sub_nonpos.2 hle_z)

private theorem bdg_shift_le_aux {R M : ℝ}
    {uW : W1p volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2} (huW_sol : IsTruncAreaWeakSol M uW)
    {uSmooth u : E8 → ℝ}
    (huSmooth_ae : (W1p.value uW : E8 → ℝ) =ᵐ[volume.restrict (ball (0 : E8) R)] uSmooth)
    (hu_on_ball : EqOn u uSmooth (ball (0 : E8) R))
    (hu_cont : ContinuousOn u (closedBall (0 : E8) R))
    (hu_lip_bdry : ∀ y₀ ∈ sphere (0 : E8) R, ∀ x ∈ closedBall (0 : E8) R,
      |u x - u y₀| ≤ R ^ 2 * ‖x - y₀‖)
    (h : E8) (Dh Vh : Opens E8)
    (hDh_def : (Dh : Set E8) = ball (0 : E8) R ∩ (fun x ↦ x + h) ⁻¹' ball (0 : E8) R)
    (hDh_sub : Dh ≤ ⟨ball (0 : E8) R, isOpen_ball⟩)
    (hVh_sub : Vh ≤ ⟨ball (0 : E8) R, isOpen_ball⟩)
    (hDh_b : Bornology.IsBounded (Dh : Set E8))
    [IsFiniteMeasure (volume.restrict (Dh : Set E8))]
    (g : E8 ≃ᵃⁱ[ℝ] E8) (hg_apply : ∀ x : E8, g x = x + h)
    (hDh_eq : (Dh : Set E8) = g ⁻¹' (Vh : Set E8)) :
    ∀ x ∈ (Dh : Set E8), u (x + h) ≤ u x + R ^ 2 * ‖h‖ := by
  let uShift : W1p volume Dh 2 :=
    W1p.compAffineIsometryEquivL g hDh_eq (W1p.restrictL hVh_sub uW)
  let uBase : W1p volume Dh 2 :=
    W1p.restrictL hDh_sub uW + W1p.const (mu := volume) (Omega := Dh) (p := 2) (R ^ 2 * ‖h‖)
  have huShift_sol : IsTruncAreaWeakSol M uShift :=
    isTruncAreaWeakSol_compAffineIsometry g hDh_eq (huW_sol.restrictL hVh_sub)
  have huBase_sol : IsTruncAreaWeakSol M uBase :=
    isTruncAreaWeakSol_add_const (huW_sol.restrictL hDh_sub) (R ^ 2 * ‖h‖)
  let diffFun : E8 → ℝ := fun x ↦ max (u (x + h) - (u x + R ^ 2 * ‖h‖)) 0
  obtain ⟨hdiff_cont0, hdiff_fr0⟩ := bdg_shift_diff_fr hu_cont hu_lip_bdry h
  have hdiff_cont : ContinuousOn diffFun (closure (Dh : Set E8)) := by rwa [hDh_def]
  have hdiff_fr : ∀ z ∈ frontier (Dh : Set E8), diffFun z = 0 := by rwa [hDh_def]
  have hpos_ae : (W1p.value (W1p.posPart (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
      (uShift - uBase)) : E8 → ℝ) =ᵐ[volume.restrict (Dh : Set E8)] diffFun := by
    have hmp : MeasurePreserving g (volume.restrict (Dh : Set E8))
        (volume.restrict (Vh : Set E8)) := by
      have h1 := g.measurePreserving.restrict_preimage Vh.isOpen.measurableSet
      rwa [← hDh_eq] at h1
    have huS_ae : (W1p.value uShift : E8 → ℝ) =ᵐ[volume.restrict (Dh : Set E8)]
        fun x ↦ u (x + h) := by
      have h1 := W1p.value_compAffineIsometryEquivL_ae g hDh_eq (W1p.restrictL hVh_sub uW)
      have h2 := hmp.quasiMeasurePreserving.ae (W1p.value_restrictL_ae hVh_sub uW)
      have h3 := hmp.quasiMeasurePreserving.ae
        (huSmooth_ae.filter_mono (ae_mono (Measure.restrict_mono hVh_sub le_rfl)))
      filter_upwards [h1, h2, h3, ae_restrict_mem Dh.isOpen.measurableSet]
        with x hx1 hx2 hx3 hxD
      rw [hx1, hx2, hx3, hg_apply x]
      have hxDh : x ∈ ball (0 : E8) R ∩ (fun x ↦ x + h) ⁻¹' ball (0 : E8) R := hDh_def ▸ hxD
      exact (hu_on_ball hxDh.2).symm
    have huB_ae : (W1p.value uBase : E8 → ℝ) =ᵐ[volume.restrict (Dh : Set E8)]
        fun x ↦ u x + R ^ 2 * ‖h‖ := by
      filter_upwards [W1p.value_add_const_ae (W1p.restrictL hDh_sub uW) (R ^ 2 * ‖h‖),
        W1p.value_restrictL_ae hDh_sub uW,
        huSmooth_ae.filter_mono (ae_mono (Measure.restrict_mono hDh_sub le_rfl)),
        ae_restrict_mem Dh.isOpen.measurableSet] with x h1 h2 h3 hxD
      have hxDh : x ∈ ball (0 : E8) R ∩ (fun x ↦ x + h) ⁻¹' ball (0 : E8) R := hDh_def ▸ hxD
      rw [h1, h2, h3, hu_on_ball hxDh.1]
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (uShift - uBase)),
      W1p.value_sub_ae uShift uBase, huS_ae, huB_ae] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4]
  have hpos_mem : W1p.posPart (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (uShift - uBase) ∈
      w1p0Submodule volume Dh 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
      hDh_b hdiff_cont hdiff_fr hpos_ae
  have hle_ae := ae_le_of_isTruncAreaWeakSol_of_posPart_mem_w1p0 hDh_b huShift_sol
    huBase_sol hpos_mem
  have hdiff0_ae : diffFun =ᵐ[volume.restrict (Dh : Set E8)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hpos_ae, hle_ae, Lp.coeFn_posPart (W1p.value (uShift - uBase)),
      W1p.value_sub_ae uShift uBase] with x h1 h2 h3 h4
    rw [← h1, W1p.value_posPart, h3, h4, Pi.sub_apply]
    exact max_eq_right (sub_nonpos.2 h2)
  have hdiff0 : EqOn diffFun (fun _ ↦ (0 : ℝ)) Dh :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hdiff0_ae Dh.isOpen (hdiff_cont.mono subset_closure)
      continuousOn_const
  intro x hxD
  have h0 : diffFun x = 0 := hdiff0 hxD
  have hle0 : u (x + h) - (u x + R ^ 2 * ‖h‖) ≤ 0 :=
    (le_max_left _ _).trans h0.le
  linarith

private theorem bdg_shift_le {R M : ℝ}
    {uW : W1p volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2} (huW_sol : IsTruncAreaWeakSol M uW)
    {uSmooth u : E8 → ℝ}
    (huSmooth_ae : (W1p.value uW : E8 → ℝ) =ᵐ[volume.restrict (ball (0 : E8) R)] uSmooth)
    (hu_on_ball : EqOn u uSmooth (ball (0 : E8) R))
    (hu_cont : ContinuousOn u (closedBall (0 : E8) R))
    (hu_lip_bdry : ∀ y₀ ∈ sphere (0 : E8) R, ∀ x ∈ closedBall (0 : E8) R,
      |u x - u y₀| ≤ R ^ 2 * ‖x - y₀‖)
    (h : E8) :
    ∀ x ∈ ball (0 : E8) R, x + h ∈ ball (0 : E8) R → u (x + h) ≤ u x + R ^ 2 * ‖h‖ := by
  let Dh : Opens E8 := ⟨ball (0 : E8) R ∩ (fun x ↦ x + h) ⁻¹' ball (0 : E8) R,
    isOpen_ball.inter (isOpen_ball.preimage (continuous_add_const h))⟩
  have hDh_sub : Dh ≤ ⟨ball (0 : E8) R, isOpen_ball⟩ := inter_subset_left
  have hDh_b : Bornology.IsBounded (Dh : Set E8) := isBounded_ball.subset hDh_sub
  have hfin : IsFiniteMeasure (volume.restrict (Dh : Set E8)) :=
    isFiniteMeasure_restrict.2 hDh_b.measure_lt_top.ne
  let g : E8 ≃ᵃⁱ[ℝ] E8 := AffineIsometryEquiv.vaddConst ℝ h
  have hg_apply : ∀ x : E8, g x = x + h := fun x ↦ by simp [g, vadd_eq_add, add_comm]
  let Vh : Opens E8 := ⟨g '' (Dh : Set E8), g.toHomeomorph.isOpen_image.2 Dh.isOpen⟩
  have hVh_sub : Vh ≤ ⟨ball (0 : E8) R, isOpen_ball⟩ := by
    rintro y ⟨x, hx, rfl⟩
    rw [hg_apply x]; exact hx.2
  have hDh_eq : (Dh : Set E8) = g ⁻¹' (Vh : Set E8) := by
    ext x; exact g.injective.mem_set_image.symm
  intro x hx hxh
  exact @bdg_shift_le_aux R M uW huW_sol uSmooth u huSmooth_ae hu_on_ball hu_cont hu_lip_bdry h
    Dh Vh rfl hDh_sub hVh_sub hDh_b hfin g hg_apply hDh_eq x ⟨hx, hxh⟩

private theorem bdg_grad_bound_of_lip {R : ℝ} {u : E8 → ℝ}
    (hu_inf : ContDiffOn ℝ ∞ u (ball (0 : E8) R))
    (hu_lip : ∀ x ∈ ball (0 : E8) R, ∀ y ∈ ball (0 : E8) R, |u y - u x| ≤ R ^ 2 * ‖y - x‖) :
    ∀ z ∈ ball (0 : E8) R, ‖∇ u z‖ ≤ R ^ 2 := by
  intro z hz
  have hfd : HasFDerivAt u (innerSL ℝ (∇ u z)) z := by
    have h1 := ((hu_inf.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
    refine h1.congr_fderiv ?_
    ext v; simp [inner_gradient_left]
  by_cases h0 : ∇ u z = 0
  · rw [h0, norm_zero]; positivity
  · let v : E8 := ‖∇ u z‖⁻¹ • ∇ u z
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    have hval : innerSL ℝ (∇ u z) v = ‖∇ u z‖ := by
      simp only [innerSL_apply_apply, v, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.2 h0]
    have hderiv : HasDerivAt (fun t : ℝ ↦ u (z + t • v)) ‖∇ u z‖ 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have hfd' : HasFDerivAt u (innerSL ℝ (∇ u z)) (z + (0 : ℝ) • v) := by simpa using hfd
      rw [← hval]
      exact hfd'.comp_hasDerivAt 0 hline
    have hlim := hderiv.tendsto_slope_zero_right
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ • (u (z + (0 + t) • v) - u (z + (0 : ℝ) • v)) ≤ R ^ 2 := by
      obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have hzt : z + t • v ∈ ball (0 : E8) R := by
        refine hδB ?_
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1.le, hv_norm, mul_one]
        exact ht.2
      rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul]
      have hlip_t := (abs_le.1 (hu_lip z hz (z + t • v) hzt)).2
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hv_norm, mul_one] at hlip_t
      exact (div_le_iff₀ ht.1).2 (by linarith)
    exact le_of_tendsto hlim hle_ev

private theorem bdg_swap_antisymm {R M : ℝ}
    {u₀ uW : W1p volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2}
    (hu₀_val : (W1p.value u₀ : E8 → ℝ) =ᵐ[volume.restrict (ball (0 : E8) R)] dirichletBoundary R)
    (huW_bdry : uW - u₀ ∈ w1p0Submodule volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2)
    (huW_min : ∀ w : W1p volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2,
      w - u₀ ∈ w1p0Submodule volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2 →
      truncAreaEnergy M uW ≤ truncAreaEnergy M w)
    (huW_uniq : ∀ w : W1p volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2,
      (w - u₀ ∈ w1p0Submodule volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2 ∧
        ∀ v, v - u₀ ∈ w1p0Submodule volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2 →
          truncAreaEnergy M w ≤ truncAreaEnergy M v) → w = uW)
    {uSmooth u : E8 → ℝ}
    (huSmooth_ae : (W1p.value uW : E8 → ℝ) =ᵐ[volume.restrict (ball (0 : E8) R)] uSmooth)
    (hu_on_ball : EqOn u uSmooth (ball (0 : E8) R))
    (hu_on_sphere : ∀ z ∈ sphere (0 : E8) R, u z = dirichletBoundary R z)
    (hu_inf : ContDiffOn ℝ ∞ u (ball (0 : E8) R)) :
    ∀ z ∈ closedBall (0 : E8) R, u (swapCoord z) = -u z := by
  let B : Opens E8 := ⟨ball (0 : E8) R, isOpen_ball⟩
  let g : E8 ≃ᵃⁱ[ℝ] E8 := swapCoord.toAffineIsometryEquiv
  have hBB : (B : Set E8) = g ⁻¹' (B : Set E8) := by
    ext z; simp [B, g]
  let uSym : W1p volume B 2 := -(W1p.compAffineIsometryEquivL g hBB uW)
  have hbdry_sym : uSym - u₀ ∈ w1p0Submodule volume B 2 := by
    have h1 : W1p.compAffineIsometryEquivL g hBB (uW - u₀) ∈ w1p0Submodule volume B 2 :=
      W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hBB huW_bdry
    have hu0_sym : W1p.compAffineIsometryEquivL g hBB u₀ = -u₀ := by
      refine W1p.ext_value (Lp.ext ?_)
      have hmp : MeasurePreserving g (volume.restrict (B : Set E8))
          (volume.restrict (B : Set E8)) := by
        have h := g.measurePreserving.restrict_preimage B.isOpen.measurableSet
        rwa [← hBB] at h
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae g hBB u₀,
        hmp.quasiMeasurePreserving.ae hu₀_val, W1p.value_neg_ae u₀, hu₀_val]
        with x h1 h2 h3 h4
      rw [h1, h2, h3, Pi.neg_apply, h4]
      exact dirichletBoundary_swapCoord R x
    have hneg := (w1p0Submodule volume B 2).neg_mem h1
    have heq : -(W1p.compAffineIsometryEquivL g hBB (uW - u₀)) = uSym - u₀ := by
      rw [map_sub, hu0_sym]
      exact neg_sub_neg_right_eq _ _
    rwa [heq] at hneg
  have hJ_sym : truncAreaEnergy M uSym = truncAreaEnergy M uW := by
    have hmp : MeasurePreserving g (volume.restrict (B : Set E8))
        (volume.restrict (B : Set E8)) := by
      have h := g.measurePreserving.restrict_preimage B.isOpen.measurableSet
      rwa [← hBB] at h
    rw [truncAreaEnergy_def, truncAreaEnergy_def]
    rw [← hmp.integral_comp g.toHomeomorph.measurableEmbedding
      (fun y ↦ truncAreaIntegrand M (W1p.gradient uW y))]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_neg_ae (W1p.compAffineIsometryEquivL g hBB uW),
      W1p.gradient_compAffineIsometryEquivL_ae g hBB uW] with x h1 h2
    rw [h1, Pi.neg_apply, h2, truncAreaIntegrand_neg]
    exact truncAreaIntegrand_comp_linearIsometry M g.linearIsometryEquiv.symm.toLinearIsometry _
  have huSym_eq : uSym = uW := huW_uniq uSym ⟨hbdry_sym, fun w hw ↦ hJ_sym.le.trans (huW_min w hw)⟩
  have hae : (fun z ↦ u (swapCoord z)) =ᵐ[volume.restrict (B : Set E8)] fun z ↦ -u z := by
    have hmp : MeasurePreserving g (volume.restrict (B : Set E8))
        (volume.restrict (B : Set E8)) := by
      have h := g.measurePreserving.restrict_preimage B.isOpen.measurableSet
      rwa [← hBB] at h
    have hval_eq : W1p.value uSym = W1p.value uW := by rw [huSym_eq]
    filter_upwards [show (W1p.value uSym : E8 → ℝ) =ᵐ[volume.restrict (B : Set E8)] W1p.value uW
        from by rw [hval_eq],
      W1p.value_neg_ae (W1p.compAffineIsometryEquivL g hBB uW),
      W1p.value_compAffineIsometryEquivL_ae g hBB uW,
      hmp.quasiMeasurePreserving.ae huSmooth_ae, huSmooth_ae,
      ae_restrict_mem B.isOpen.measurableSet] with z h1 h2 h3 h4 h5 hzB
    have hzS : swapCoord z ∈ ball (0 : E8) R := by
      simpa [B, mem_ball_zero_iff, swapCoord.norm_map] using hzB
    rw [hu_on_ball hzS, hu_on_ball hzB]
    have : -uSmooth (swapCoord z) = uSmooth z := by
      calc -uSmooth (swapCoord z) = -W1p.value uW (g z) := by
            change -uSmooth (g z) = -W1p.value uW (g z); rw [← h4]
        _ = -W1p.value (W1p.compAffineIsometryEquivL g hBB uW) z := by rw [h3]
        _ = W1p.value uSym z := by rw [h2]; rfl
        _ = W1p.value uW z := h1
        _ = uSmooth z := h5
    linarith
  have heq_ball : EqOn (fun z ↦ u (swapCoord z)) (fun z ↦ -u z) (ball (0 : E8) R) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hae B.isOpen
      (hu_inf.continuousOn.comp swapCoord.continuous.continuousOn
        fun z hz ↦ by simpa [mem_ball_zero_iff, swapCoord.norm_map] using hz)
      hu_inf.continuousOn.neg
  intro z hz
  by_cases hzB : z ∈ ball (0 : E8) R
  · exact heq_ball hzB
  · have hzS : z ∈ sphere (0 : E8) R := by
      simp only [mem_closedBall_zero_iff] at hz
      simp only [mem_ball_zero_iff, not_lt] at hzB
      simpa [mem_sphere_zero_iff_norm] using le_antisymm hz hzB
    have hswS : swapCoord z ∈ sphere (0 : E8) R := by
      simpa [mem_sphere_zero_iff_norm, swapCoord.norm_map] using hzS
    rw [hu_on_sphere _ hswS, hu_on_sphere _ hzS, dirichletBoundary_swapCoord]

private theorem bdg_block_symm {R M : ℝ}
    {u₀ uW : W1p volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2}
    (hu₀_val : (W1p.value u₀ : E8 → ℝ) =ᵐ[volume.restrict (ball (0 : E8) R)] dirichletBoundary R)
    (huW_bdry : uW - u₀ ∈ w1p0Submodule volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2)
    (huW_min : ∀ w : W1p volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2,
      w - u₀ ∈ w1p0Submodule volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2 →
      truncAreaEnergy M uW ≤ truncAreaEnergy M w)
    (huW_uniq : ∀ w : W1p volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2,
      (w - u₀ ∈ w1p0Submodule volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2 ∧
        ∀ v, v - u₀ ∈ w1p0Submodule volume ⟨ball (0 : E8) R, isOpen_ball⟩ 2 →
          truncAreaEnergy M w ≤ truncAreaEnergy M v) → w = uW)
    {uSmooth u : E8 → ℝ}
    (huSmooth_ae : (W1p.value uW : E8 → ℝ) =ᵐ[volume.restrict (ball (0 : E8) R)] uSmooth)
    (hu_on_ball : EqOn u uSmooth (ball (0 : E8) R))
    (hu_on_sphere : ∀ z ∈ sphere (0 : E8) R, u z = dirichletBoundary R z)
    (hu_inf : ContDiffOn ℝ ∞ u (ball (0 : E8) R))
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ∀ z ∈ closedBall (0 : E8) R, u (blockIsometry Q₁ Q₂ z) = u z := by
  let B : Opens E8 := ⟨ball (0 : E8) R, isOpen_ball⟩
  let T := blockIsometry Q₁ Q₂
  let g : E8 ≃ᵃⁱ[ℝ] E8 := T.toAffineIsometryEquiv
  have hBB : (B : Set E8) = g ⁻¹' (B : Set E8) := by
    ext z; simp [B, g]
  let uSym : W1p volume B 2 := W1p.compAffineIsometryEquivL g hBB uW
  have hbdry_sym : uSym - u₀ ∈ w1p0Submodule volume B 2 := by
    have h1 : W1p.compAffineIsometryEquivL g hBB (uW - u₀) ∈ w1p0Submodule volume B 2 :=
      W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hBB huW_bdry
    have hu0_sym : W1p.compAffineIsometryEquivL g hBB u₀ = u₀ := by
      refine W1p.ext_value (Lp.ext ?_)
      have hmp : MeasurePreserving g (volume.restrict (B : Set E8))
          (volume.restrict (B : Set E8)) := by
        have h := g.measurePreserving.restrict_preimage B.isOpen.measurableSet
        rwa [← hBB] at h
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae g hBB u₀,
        hmp.quasiMeasurePreserving.ae hu₀_val, hu₀_val] with x h1 h2 h3
      rw [h1, h2, h3]
      exact dirichletBoundary_blockIsometry R Q₁ Q₂ x
    rwa [map_sub, hu0_sym] at h1
  have hJ_sym : truncAreaEnergy M uSym = truncAreaEnergy M uW := by
    have hmp : MeasurePreserving g (volume.restrict (B : Set E8))
        (volume.restrict (B : Set E8)) := by
      have h := g.measurePreserving.restrict_preimage B.isOpen.measurableSet
      rwa [← hBB] at h
    rw [truncAreaEnergy_def, truncAreaEnergy_def]
    rw [← hmp.integral_comp g.toHomeomorph.measurableEmbedding
      (fun y ↦ truncAreaIntegrand M (W1p.gradient uW y))]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae g hBB uW] with x hx
    rw [hx]
    exact truncAreaIntegrand_comp_linearIsometry M g.linearIsometryEquiv.symm.toLinearIsometry _
  have huSym_eq : uSym = uW := huW_uniq uSym ⟨hbdry_sym, fun w hw ↦ hJ_sym.le.trans (huW_min w hw)⟩
  have hae : (fun z ↦ u (T z)) =ᵐ[volume.restrict (B : Set E8)] u := by
    have hmp : MeasurePreserving g (volume.restrict (B : Set E8))
        (volume.restrict (B : Set E8)) := by
      have h := g.measurePreserving.restrict_preimage B.isOpen.measurableSet
      rwa [← hBB] at h
    have hval_eq : W1p.value uSym = W1p.value uW := by rw [huSym_eq]
    filter_upwards [show (W1p.value uSym : E8 → ℝ) =ᵐ[volume.restrict (B : Set E8)] W1p.value uW
        from by rw [hval_eq],
      W1p.value_compAffineIsometryEquivL_ae g hBB uW,
      hmp.quasiMeasurePreserving.ae huSmooth_ae, huSmooth_ae,
      ae_restrict_mem B.isOpen.measurableSet] with z h1 h2 h3 h4 hzB
    have hzT : T z ∈ ball (0 : E8) R := by
      simpa [B, mem_ball_zero_iff, T.norm_map] using hzB
    rw [hu_on_ball hzT, hu_on_ball hzB]
    calc uSmooth (T z) = W1p.value uW (g z) := by
          change uSmooth (g z) = W1p.value uW (g z); rw [← h3]
      _ = W1p.value uSym z := by rw [h2]
      _ = W1p.value uW z := h1
      _ = uSmooth z := h4
  have heq_ball : EqOn (fun z ↦ u (T z)) u (ball (0 : E8) R) :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hae B.isOpen
      (hu_inf.continuousOn.comp T.continuous.continuousOn
        fun z hz ↦ by simpa [mem_ball_zero_iff, T.norm_map] using hz)
      hu_inf.continuousOn
  intro z hz
  by_cases hzB : z ∈ ball (0 : E8) R
  · exact heq_ball hzB
  · have hzS : z ∈ sphere (0 : E8) R := by
      simp only [mem_closedBall_zero_iff] at hz
      simp only [mem_ball_zero_iff, not_lt] at hzB
      simpa [mem_sphere_zero_iff_norm] using le_antisymm hz hzB
    have hTS : T z ∈ sphere (0 : E8) R := by
      simpa [mem_sphere_zero_iff_norm, T.norm_map] using hzS
    rw [hu_on_sphere _ hTS, hu_on_sphere _ hzS, dirichletBoundary_blockIsometry]

private theorem bdg_sector_bounds {R : ℝ} (hR_pos : 0 < R) {u : E8 → ℝ}
    (hu_inf : ContDiffOn ℝ ∞ u (ball (0 : E8) R))
    (hu_cont : ContinuousOn u (closedBall (0 : E8) R))
    (hu_H0 : ∀ z ∈ ball (0 : E8) R, graphMeanCurvature u z = 0)
    (hu_on_sphere : ∀ z ∈ sphere (0 : E8) R, u z = dirichletBoundary R z)
    (hu_swap : ∀ z ∈ closedBall (0 : E8) R, u (swapCoord z) = -u z)
    (hu_block : ∀ Q₁ Q₂ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ z ∈ closedBall (0 : E8) R, u (blockIsometry Q₁ Q₂ z) = u z) :
    (∀ z ∈ closedBall (0 : E8) R ∩ barrierClosedSector,
      barrierSub z ≤ u z ∧ u z ≤ barrierSuper z) ∧
    (∀ z ∈ closedBall (0 : E8) R, |u z| ≤ ‖z‖ ^ 3 + 30 * ‖z‖ ^ 2 + 500 * ‖z‖) := by
  have hu_cone : ∀ z ∈ closedBall (0 : E8) R, halfSqA z = halfSqB z → u z = 0 := by
    intro z hz heq
    obtain ⟨Q₁, hQ₁⟩ := exists_isometry4_to_first (splitA z)
    obtain ⟨Q₂, hQ₂⟩ := exists_isometry4_to_first (splitB z)
    have hnorm_eq : ‖splitA z‖ = ‖splitB z‖ := by
      have hsq : ‖splitA z‖ ^ 2 = ‖splitB z‖ ^ 2 := by
        rw [← halfSqA_joinAB (splitA z) (splitB z), ← halfSqB_joinAB (splitA z) (splitB z),
          joinAB_split]
        exact heq
      nlinarith [norm_nonneg (splitA z), norm_nonneg (splitB z)]
    let w : E8 := blockIsometry Q₁ Q₂ z
    have hw_eq : w = joinAB (‖splitA z‖ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
        (‖splitA z‖ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
      change joinAB (Q₁ (splitA z)) (Q₂ (splitB z)) = _
      rw [hQ₁, hQ₂, hnorm_eq]
    have hsw : swapCoord w = w := by
      rw [hw_eq]
      ext i
      change swapCoordFun (joinAB (‖splitA z‖ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
        (‖splitA z‖ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) i =
        joinAB (‖splitA z‖ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
          (‖splitA z‖ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) i
      simp only [swapCoordFun, joinAB]
      split_ifs with h1 h2 h3
      · omega
      · have hidx : (⟨(i.val + 4) % 8, h1⟩ : Fin 4) = ⟨i.val - 4, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
      · have hidx : (⟨(i.val + 4) % 8 - 4, by omega⟩ : Fin 4) = ⟨i.val, h3⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
      · omega
    have hw_cl : w ∈ closedBall (0 : E8) R := by
      simpa [w, mem_closedBall_zero_iff, (blockIsometry Q₁ Q₂).norm_map] using hz
    have h1 : u w = u z := hu_block Q₁ Q₂ z hz
    have h2 : u (swapCoord w) = -u w := hu_swap w hw_cl
    rw [hsw] at h2
    linarith
  -- Step 6: Classical interior maximum principle on `D = ball 0 R ∩ barrierSector`.
  let D : Set E8 := ball (0 : E8) R ∩ barrierSector
  have hDo : IsOpen D := isOpen_ball.inter isOpen_barrierSector
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_left
  have hclD : closure D ⊆ closedBall (0 : E8) R ∩ barrierClosedSector :=
    closure_minimal (inter_subset_inter ball_subset_closedBall barrierSector_subset_closed)
      (isClosed_closedBall.inter isClosed_barrierClosedSector)
  have hfrD : ∀ z ∈ frontier D, z ∈ sphere (0 : E8) R ∨ halfSqA z = halfSqB z := by
    intro z hz
    have hcl := hclD hz.1
    have hnot : z ∉ D := fun h ↦ hz.2 (hDo.interior_eq.symm ▸ h)
    by_cases hzB : z ∈ ball (0 : E8) R
    · right
      have hnotS : ¬ halfSqB z < halfSqA z := fun h ↦ hnot ⟨hzB, h⟩
      exact le_antisymm (not_lt.1 hnotS) hcl.2
    · left
      have h1 : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hcl.1
      have h2 : R ≤ ‖z‖ := by simpa [mem_ball_zero_iff, not_lt] using hzB
      simpa [mem_sphere_zero_iff_norm] using le_antisymm h1 h2
  have hsub_le_u : ∀ z ∈ closure D, barrierSub z ≤ u z := by
    refine le_of_graphMeanCurvature_lt hDo hDb
      (barrierSub_contDiffOn.of_le (by simp) |>.mono inter_subset_right)
      (hu_inf.of_le (by simp) |>.mono inter_subset_left)
      barrierSub_continuous.continuousOn
      (hu_cont.mono (hclD.trans inter_subset_left)) ?_ ?_
    · intro z hz
      rcases hfrD z hz with hzS | hcone
      · rw [hu_on_sphere z hzS, dirichletBoundary, barrierSub_on_sphere hR_pos.le
          (by simpa [mem_sphere_zero_iff_norm] using hzS)]
      · rw [barrierSub_eq_zero_of_eq hcone, hu_cone z (hclD hz.1).1 hcone]
    · intro z hz
      rw [hu_H0 z hz.1]
      exact graphMeanCurvature_barrierSub_pos hz.2
  have hu_le_super : ∀ z ∈ closure D, u z ≤ barrierSuper z := by
    refine le_of_graphMeanCurvature_lt hDo hDb
      (hu_inf.of_le (by simp) |>.mono inter_subset_left)
      (barrierSuper_contDiffOn.of_le (by simp) |>.mono inter_subset_right)
      (hu_cont.mono (hclD.trans inter_subset_left))
      (barrierSuper_continuousOn.mono (hclD.trans inter_subset_right)) ?_ ?_
    · intro z hz
      rcases hfrD z hz with hzS | hcone
      · rw [hu_on_sphere z hzS, dirichletBoundary, ← barrierSub_on_sphere hR_pos.le
          (by simpa [mem_sphere_zero_iff_norm] using hzS)]
        exact barrierSub_le_barrierSuper (hclD hz.1).2
      · rw [barrierSuper_eq_zero_of_eq hcone, hu_cone z (hclD hz.1).1 hcone]
    · intro z hz
      rw [hu_H0 z hz.1]
      exact graphMeanCurvature_barrierSuper_neg hz.2
  -- Extend from `closure D` to `closedBall 0 R ∩ barrierClosedSector` via radial contraction.
  have hsector_sub : closedBall (0 : E8) R ∩ barrierClosedSector ⊆
      closure D ∪ {z ∈ closedBall (0 : E8) R | halfSqA z = halfSqB z} := by
    intro z hz
    by_cases hcone : halfSqA z = halfSqB z
    · exact Or.inr ⟨hz.1, hcone⟩
    · left
      have hsec : z ∈ barrierSector := lt_of_le_of_ne hz.2 (Ne.symm hcone)
      refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
      let t : ℝ := max (1 / 2) (1 - ε / (2 * (‖z‖ + 1)))
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ht_lt1 : t < 1 := by
        refine max_lt (by norm_num) ?_
        have : 0 < ε / (2 * (‖z‖ + 1)) := by positivity
        linarith
      refine ⟨t • z, ⟨?_, ?_⟩, ?_⟩
      · simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz.1
        nlinarith
      · change halfSqB (t • z) < halfSqA (t • z)
        have hA : halfSqA (t • z) = t ^ 2 * halfSqA z := by
          rw [halfSqA_def, halfSqA_def]; simp [mul_pow]; ring
        have hB : halfSqB (t • z) = t ^ 2 * halfSqB z := by
          rw [halfSqB_def, halfSqB_def]; simp [mul_pow]; ring
        rw [hA, hB]
        exact mul_lt_mul_of_pos_left hsec (pow_pos ht_pos 2)
      · rw [dist_eq_norm, show z - t • z = (1 - t) • z by rw [sub_smul, one_smul], norm_smul,
          Real.norm_of_nonneg (by linarith)]
        have h1t : 1 - t ≤ ε / (2 * (‖z‖ + 1)) := by
          linarith [le_max_right (1 / 2 : ℝ) (1 - ε / (2 * (‖z‖ + 1)))]
        calc (1 - t) * ‖z‖ ≤ (ε / (2 * (‖z‖ + 1))) * ‖z‖ :=
              mul_le_mul_of_nonneg_right h1t (norm_nonneg z)
          _ < (ε / (2 * (‖z‖ + 1))) * (‖z‖ + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε / 2 := by field_simp [show ‖z‖ + 1 ≠ 0 by positivity]
          _ < ε := by linarith
  have hsector_bounds : ∀ z ∈ closedBall (0 : E8) R ∩ barrierClosedSector,
      barrierSub z ≤ u z ∧ u z ≤ barrierSuper z := by
    intro z hz
    rcases hsector_sub hz with hcl | ⟨hzR, hcone⟩
    · exact ⟨hsub_le_u z hcl, hu_le_super z hcl⟩
    · rw [barrierSub_eq_zero_of_eq hcone, barrierSuper_eq_zero_of_eq hcone, hu_cone z hzR hcone]
      exact ⟨le_rfl, le_rfl⟩
  have hpoly : ∀ z ∈ closedBall (0 : E8) R, |u z| ≤ ‖z‖ ^ 3 + 30 * ‖z‖ ^ 2 + 500 * ‖z‖ := by
    intro z hz
    by_cases hsec : halfSqB z ≤ halfSqA z
    · have hb := hsector_bounds z ⟨hz, hsec⟩
      have h0 : 0 ≤ u z := (barrierSub_nonneg hsec).trans hb.1
      rw [abs_of_nonneg h0]
      exact hb.2.trans (barrierSuper_le_poly hsec)
    · have hsec' : swapCoord z ∈ barrierClosedSector := by
        change halfSqB (swapCoord z) ≤ halfSqA (swapCoord z)
        rw [halfSqA_swapCoord, halfSqB_swapCoord]
        linarith
      have hz' : swapCoord z ∈ closedBall (0 : E8) R := by
        simpa [mem_closedBall_zero_iff, swapCoord.norm_map] using hz
      have hb := hsector_bounds (swapCoord z) ⟨hz', hsec'⟩
      have h0 : 0 ≤ u (swapCoord z) := (barrierSub_nonneg hsec').trans hb.1
      rw [hu_swap z hz] at h0 hb
      rw [abs_of_nonpos (by linarith)]
      have hle := hb.2.trans (barrierSuper_le_poly hsec')
      simpa [swapCoord.norm_map] using hle
  exact ⟨hsector_bounds, hpoly⟩

/-- **Bombieri–De Giorgi–Giusti Dirichlet solution on `B_R ⊆ ℝ⁸`.**
For every radius `R ≥ 1`, there exists a function `u : ℝ⁸ → ℝ` which is `C^∞` on `ball 0 R`,
continuous on `closedBall 0 R`, solves `graphMeanCurvature u z = 0` on `ball 0 R`, agrees with
`dirichletBoundary R` on `sphere 0 R`, satisfies `barrierSub z ≤ u z ≤ barrierSuper z` on
`closedBall 0 R ∩ barrierClosedSector`, and satisfies the global cubic bound
`|u z| ≤ ‖z‖ ^ 3 + 30 * ‖z‖ ^ 2 + 500 * ‖z‖` on `closedBall 0 R`. -/
theorem exists_bdg_dirichlet_minimal_graph {R : ℝ} (hR : 1 ≤ R) :
    ∃ u : E8 → ℝ,
      ContDiffOn ℝ ∞ u (ball (0 : E8) R) ∧
      ContinuousOn u (closedBall (0 : E8) R) ∧
      (∀ z ∈ ball (0 : E8) R, graphMeanCurvature u z = 0) ∧
      (∀ z ∈ sphere (0 : E8) R, u z = dirichletBoundary R z) ∧
      (∀ z ∈ closedBall (0 : E8) R ∩ barrierClosedSector,
        barrierSub z ≤ u z ∧ u z ≤ barrierSuper z) ∧
      (∀ z ∈ closedBall (0 : E8) R,
        |u z| ≤ ‖z‖ ^ 3 + 30 * ‖z‖ ^ 2 + 500 * ‖z‖) := by
  classical
  have hR_pos : 0 < R := by linarith
  let B : Opens E8 := ⟨ball (0 : E8) R, isOpen_ball⟩
  have hBb : Bornology.IsBounded (B : Set E8) := isBounded_ball
  let M : ℝ := R ^ 2 + 1
  obtain ⟨u₀, hu₀_val, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := B)
      (p := 2) isOpen_univ (((dirichletBoundary_contDiff R).of_le (by simp)).contDiffOn)
      hBb.isCompact_closure subset_closure (Set.subset_univ _)
  obtain ⟨uW, ⟨huW_bdry, huW_min⟩, huW_uniq⟩ :=
    exists_unique_minimizer_truncAreaEnergy M hR_pos (c := (0 : E8)) (R := R) subset_rfl u₀
  have huW_sol : IsTruncAreaWeakSol M uW := by
    refine isTruncAreaWeakSol_of_isMinimizer M hBb fun v ↦ huW_min (uW + v) ?_
    rw [add_sub_eq_sub_add]
    exact (w1p0Submodule volume B 2).add_mem huW_bdry v.property
  obtain ⟨uSmooth, huSmooth_inf, huSmooth_ae⟩ :=
    exists_contDiffOn_infty_of_isTruncAreaWeakSol huW_sol
  have hbarriers : ∀ y₀ ∈ sphere (0 : E8) R, ∀ x ∈ ball (0 : E8) R,
      lowerAffineBarrier R y₀ x ≤ uSmooth x ∧ uSmooth x ≤ upperAffineBarrier R y₀ x :=
    fun y₀ hy₀ ↦ bdg_affine_barriers hR_pos hu₀_val huW_bdry huW_sol huSmooth_inf huSmooth_ae y₀ hy₀
  let u : E8 → ℝ := fun x ↦ if x ∈ ball (0 : E8) R then uSmooth x else dirichletBoundary R x
  have hu_on_ball : EqOn u uSmooth (ball (0 : E8) R) := fun x hx ↦ ite_eq_left hx
  have hu_on_sphere : ∀ z ∈ sphere (0 : E8) R, u z = dirichletBoundary R z := fun z hz ↦ by
    have hnot : z ∉ ball (0 : E8) R := by
      simp only [mem_sphere_zero_iff_norm] at hz; simp [hz]
    exact ite_eq_right hnot
  have hu_inf : ContDiffOn ℝ ∞ u (ball (0 : E8) R) := huSmooth_inf.congr hu_on_ball
  have hu_lip_bdry : ∀ y₀ ∈ sphere (0 : E8) R, ∀ x ∈ closedBall (0 : E8) R,
      |u x - u y₀| ≤ R ^ 2 * ‖x - y₀‖ := by
    intro y₀ hy₀ x hx
    have hy₀_norm : ‖y₀‖ = R := by simpa [mem_sphere_zero_iff_norm] using hy₀
    have hx_norm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hx
    rw [hu_on_sphere y₀ hy₀]
    have hbounds : lowerAffineBarrier R y₀ x ≤ u x ∧ u x ≤ upperAffineBarrier R y₀ x := by
      by_cases hxB : x ∈ ball (0 : E8) R
      · rw [hu_on_ball hxB]; exact hbarriers y₀ hy₀ x hxB
      · simp only [u, ite_eq_right hxB]
        exact ⟨lowerAffineBarrier_le_dirichletBoundary hR_pos.le hy₀_norm hx_norm,
          dirichletBoundary_le_upperAffineBarrier hR_pos.le hy₀_norm hx_norm⟩
    have hU := (abs_le.1 (abs_upperAffineBarrier_sub_le hR_pos.le hy₀_norm (x := x))).2
    have hL := (abs_le.1 (abs_lowerAffineBarrier_sub_le hR_pos.le hy₀_norm (x := x))).1
    rw [abs_le]; constructor <;> linarith
  have hu_cont : ContinuousOn u (closedBall (0 : E8) R) := by
    intro x hx
    by_cases hxB : x ∈ ball (0 : E8) R
    · exact ((hu_inf.continuousOn.continuousAt (isOpen_ball.mem_nhds hxB)).continuousWithinAt)
    · have hxS : x ∈ sphere (0 : E8) R := by
        simp only [mem_closedBall_zero_iff] at hx
        simp only [mem_ball_zero_iff, not_lt] at hxB
        simpa [mem_sphere_zero_iff_norm] using le_antisymm hx hxB
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / (R ^ 2 + 1), by positivity, fun y hy hyx ↦ ?_⟩
      rw [Real.dist_eq]
      calc |u y - u x| ≤ R ^ 2 * ‖y - x‖ := hu_lip_bdry x hxS y hy
        _ = R ^ 2 * dist y x := by rw [dist_eq_norm]
        _ < R ^ 2 * (ε / (R ^ 2 + 1)) := mul_lt_mul_of_pos_left hyx (by positivity)
        _ < ε := by
            have : R ^ 2 * (ε / (R ^ 2 + 1)) = ε * (R ^ 2 / (R ^ 2 + 1)) := by ring
            rw [this]
            have hlt1 : R ^ 2 / (R ^ 2 + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
            nlinarith
  have hu_lip : ∀ x ∈ ball (0 : E8) R, ∀ y ∈ ball (0 : E8) R, |u y - u x| ≤ R ^ 2 * ‖y - x‖ := by
    intro x hx y hy
    rw [abs_le]
    constructor
    · have h1 := bdg_shift_le huW_sol huSmooth_ae hu_on_ball hu_cont hu_lip_bdry (x - y) y hy
        (by simpa [add_sub_cancel] using hx)
      rw [add_sub_cancel, norm_sub_rev] at h1; linarith
    · have h2 := bdg_shift_le huW_sol huSmooth_ae hu_on_ball hu_cont hu_lip_bdry (y - x) x hx
        (by simpa [add_sub_cancel] using hy)
      rw [add_sub_cancel] at h2; linarith
  have hgrad_bound := bdg_grad_bound_of_lip hu_inf hu_lip
  have hu_H0 : ∀ z ∈ ball (0 : E8) R, graphMeanCurvature u z = 0 := by
    refine graphMeanCurvature_eq_zero_of_isTruncAreaWeakSol (M := M) (Omega := B) huW_sol
      (hu_inf.of_le (by simp)) ?_ ?_
    · filter_upwards [huSmooth_ae, ae_restrict_mem B.isOpen.measurableSet] with z h1 h2
      rw [h1, hu_on_ball h2]
    · intro z hz
      exact (hgrad_bound z hz).trans (by dsimp only [M]; linarith)
  have hu_swap := bdg_swap_antisymm hu₀_val huW_bdry huW_min huW_uniq huSmooth_ae hu_on_ball
    hu_on_sphere hu_inf
  have hu_block := bdg_block_symm hu₀_val huW_bdry huW_min huW_uniq huSmooth_ae hu_on_ball
    hu_on_sphere hu_inf
  obtain ⟨hsector_bounds, hpoly⟩ :=
    bdg_sector_bounds hR_pos hu_inf hu_cont hu_H0 hu_on_sphere hu_swap hu_block
  exact ⟨u, hu_inf, hu_cont, hu_H0, hu_on_sphere, hsector_bounds, hpoly⟩

end TauCeti
