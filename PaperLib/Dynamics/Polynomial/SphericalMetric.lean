/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.EventualStability
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Nonarchimedean Spherical Metric on the Projective Line

This module equips the projective line $\mathbb{P}^1(K)$ (`P1 K`) over an ultrametric normed field
$K$ with the nonarchimedean spherical ultrametric
$$\rho([x_1 : y_1], [x_2 : y_2]) =
  \frac{\lVert x_1 y_2 - x_2 y_1 \rVert}{\max(\lVert x_1 \rVert, \lVert y_1 \rVert)
    \max(\lVert x_2 \rVert, \lVert y_2 \rVert)},$$
constructed via canonical coordinate vectors `P1.toVec` and scoped as a `MetricSpace (P1 K)` and
`IsUltrametricDist (P1 K)` in `P1.Spherical`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `P1.sphericalDist`: the nonarchimedean spherical distance function on `P1 K`.
* `P1.invMap`: coordinate inversion $z \mapsto 1/z$ on `P1 K`.
* `P1.sphericalMetricSpace`, `P1.instIsUltrametricDistSpherical`: scoped metric and ultrametric
  typeclass structures on `P1 K` in `P1.Spherical`.

## Main results

* `P1.sphericalDist_mkHom`, `P1.sphericalDist_finite_finite`,
  `P1.sphericalDist_finite_finite_of_norm_le_one`, `P1.sphericalDist_finite_infty`,
  `P1.sphericalDist_triangle_max`: homogeneous and coordinate formulas, unit-ball isometry, and
  ultrametric triangle inequality.
* `P1.sphericalDist_invMap`, `P1.isometry_invMap`, `P1.continuous_invMap`: spherical isometry and
  continuity of coordinate inversion `P1.invMap`.
* `P1.lipschitzWith_finite`, `P1.isOpenEmbedding_finite`, `P1.continuousAt_mkHom`: open
  `1`-Lipschitz embedding of $K$ into $\mathbb{P}^1(K)$ and joint continuity of `P1.mkHom` away
  from $(0, 0)$.
* `MvPolynomial.continuous_homEvalP1`, `Polynomial.continuous_evalP1`, `RatFunc.continuous_evalP1`:
  continuity of homogeneous polynomial and rational self-maps on $\mathbb{P}^1(L)$.
* `P1.compactSpace_of_isCompact_closedBall`: compactness of $\mathbb{P}^1(K)$ whenever the closed
  unit ball of $K$ is compact.

## Implementation notes

The metric and ultrametric instances `P1.sphericalMetricSpace` and
`P1.instIsUltrametricDistSpherical` are scoped inside `P1.Spherical` so that `P1 K` carries no
global `MetricSpace` or `TopologicalSpace` diamond.

## References

* [J. H. Silverman, *The Arithmetic of Dynamical Systems*][silverman_2007_arithmetic_dynamics],
  Graduate Texts in Mathematics **241**, Springer, New York, 2007, Ch. 2,
  doi:10.1007/978-0-387-69904-2.
* Aihua Fan, Shilei Fan, Yahia Mwanis, Yuefei Wang, *$p$-adic rational maps having empty Fatou
  set*, arXiv:2401.06314 (2024) (source licensed under CC BY 4.0).

## Tags

projective line, spherical metric, nonarchimedean, ultrametric, rational map, arithmetic dynamics
-/

public section

open Filter Function Metric Set Topology

namespace P1

section NormedFieldDistance

variable {K : Type*} [NormedField K]

private def vecNormMax (v : Fin 2 → K) : ℝ := max ‖v 0‖ ‖v 1‖

private lemma vecNormMax_pos_of_ne_zero {v : Fin 2 → K} (hv : v ≠ 0) :
    0 < vecNormMax v := by
  by_contra! hle
  apply hv
  ext i
  have h0 : ‖v 0‖ ≤ 0 := (le_max_left _ _).trans hle
  have h1 : ‖v 1‖ ≤ 0 := (le_max_right _ _).trans hle
  fin_cases i
  · exact norm_le_zero_iff.mp h0
  · exact norm_le_zero_iff.mp h1

private lemma vecNormMax_toVec_pos (z : P1 K) : 0 < vecNormMax z.toVec :=
  vecNormMax_pos_of_ne_zero z.toVec_ne_zero

/-- The nonarchimedean spherical distance $\rho(z, w)$ on $\mathbb{P}^1(K)$ over a normed field
$K$, defined on canonical coordinate vectors $\mathbf{v}(z) = (x_1, y_1)$ and
$\mathbf{v}(w) = (x_2, y_2)$ by
$\lVert x_1 y_2 - x_2 y_1 \rVert / (\max(\lVert x_1 \rVert, \lVert y_1 \rVert)
\max(\lVert x_2 \rVert, \lVert y_2 \rVert))$. -/
@[expose] noncomputable def sphericalDist (z w : P1 K) : ℝ :=
  ‖z.toVec 0 * w.toVec 1 - w.toVec 0 * z.toVec 1‖ /
    (max ‖z.toVec 0‖ ‖z.toVec 1‖ * max ‖w.toVec 0‖ ‖w.toVec 1‖)

/-- Definitional unfolding of `P1.sphericalDist`. -/
lemma sphericalDist_def (z w : P1 K) :
    sphericalDist z w =
      ‖z.toVec 0 * w.toVec 1 - w.toVec 0 * z.toVec 1‖ /
        (max ‖z.toVec 0‖ ‖z.toVec 1‖ * max ‖w.toVec 0‖ ‖w.toVec 1‖) := rfl

/-- Nonnegativity of `P1.sphericalDist`. -/
theorem sphericalDist_nonneg (z w : P1 K) : 0 ≤ sphericalDist z w := by
  rw [sphericalDist_def]
  exact div_nonneg (norm_nonneg _)
    (mul_nonneg (vecNormMax_toVec_pos z).le (vecNormMax_toVec_pos w).le)

/-- Self-distance vanishes for `P1.sphericalDist`. -/
@[simp, grind =]
theorem sphericalDist_self (z : P1 K) : sphericalDist z z = 0 := by
  simp [sphericalDist_def]

/-- Symmetry of `P1.sphericalDist`. -/
theorem sphericalDist_comm (z w : P1 K) : sphericalDist z w = sphericalDist w z := by
  rw [sphericalDist_def, sphericalDist_def, ← norm_neg, neg_sub,
    mul_comm (max ‖z.toVec 0‖ ‖z.toVec 1‖)]

/-- Identity of indiscernibles for `P1.sphericalDist`. -/
@[simp, grind =]
theorem sphericalDist_eq_zero_iff {z w : P1 K} : sphericalDist z w = 0 ↔ z = w := by
  constructor
  · intro h
    have hden : max ‖z.toVec 0‖ ‖z.toVec 1‖ * max ‖w.toVec 0‖ ‖w.toVec 1‖ ≠ 0 :=
      (mul_pos (vecNormMax_toVec_pos z) (vecNormMax_toVec_pos w)).ne'
    rw [sphericalDist_def, div_eq_zero_iff, or_iff_left hden, norm_eq_zero, sub_eq_zero] at h
    cases z with
    | finite x =>
      cases w with
      | finite y =>
        simp only [toVec_finite, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h
        rw [h]
      | infty =>
        simp only [toVec_finite, toVec_infty, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
          one_mul] at h
        exact absurd h.symm one_ne_zero
    | infty =>
      cases w with
      | finite y =>
        simp only [toVec_infty, toVec_finite, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
          mul_zero] at h
        exact absurd h one_ne_zero
      | infty => rfl
  · rintro rfl
    exact sphericalDist_self z

/-- Homogeneous-coordinate formula for `P1.sphericalDist` on `[x₁ : y₁]` and `[x₂ : y₂]` whenever
both coordinate pairs are nonzero. -/
theorem sphericalDist_mkHom {x₁ y₁ x₂ y₂ : K} (h₁ : x₁ ≠ 0 ∨ y₁ ≠ 0) (h₂ : x₂ ≠ 0 ∨ y₂ ≠ 0) :
    sphericalDist (P1.mkHom x₁ y₁) (P1.mkHom x₂ y₂) =
      ‖x₁ * y₂ - x₂ * y₁‖ / (max ‖x₁‖ ‖y₁‖ * max ‖x₂‖ ‖y₂‖) := by
  obtain ⟨c₁, hc₁⟩ := exists_smul_toVec_mkHom h₁
  obtain ⟨c₂, hc₂⟩ := exists_smul_toVec_mkHom h₂
  let u₁ : K := (P1.mkHom x₁ y₁).toVec 0
  let v₁ : K := (P1.mkHom x₁ y₁).toVec 1
  let u₂ : K := (P1.mkHom x₂ y₂).toVec 0
  let v₂ : K := (P1.mkHom x₂ y₂).toVec 1
  have hx₁ : x₁ = (c₁ : K) * u₁ := (hc₁ 0).symm
  have hy₁ : y₁ = (c₁ : K) * v₁ := (hc₁ 1).symm
  have hx₂ : x₂ = (c₂ : K) * u₂ := (hc₂ 0).symm
  have hy₂ : y₂ = (c₂ : K) * v₂ := (hc₂ 1).symm
  have hnc₁ : 0 < ‖(c₁ : K)‖ := norm_pos_iff.mpr c₁.ne_zero
  have hnc₂ : 0 < ‖(c₂ : K)‖ := norm_pos_iff.mpr c₂.ne_zero
  have hnum : ‖x₁ * y₂ - x₂ * y₁‖ = (‖(c₁ : K)‖ * ‖(c₂ : K)‖) * ‖u₁ * v₂ - u₂ * v₁‖ := by
    rw [hx₁, hy₁, hx₂, hy₂,
      show (c₁ : K) * u₁ * ((c₂ : K) * v₂) - (c₂ : K) * u₂ * ((c₁ : K) * v₁) =
        ((c₁ : K) * (c₂ : K)) * (u₁ * v₂ - u₂ * v₁) by ring,
      norm_mul, norm_mul]
  have hm₁ : max ‖x₁‖ ‖y₁‖ = ‖(c₁ : K)‖ * max ‖u₁‖ ‖v₁‖ := by
    rw [hx₁, hy₁, norm_mul, norm_mul, mul_max_of_nonneg _ _ hnc₁.le]
  have hm₂ : max ‖x₂‖ ‖y₂‖ = ‖(c₂ : K)‖ * max ‖u₂‖ ‖v₂‖ := by
    rw [hx₂, hy₂, norm_mul, norm_mul, mul_max_of_nonneg _ _ hnc₂.le]
  rw [hnum, hm₁, hm₂]
  have hprod_ne : ‖(c₁ : K)‖ * ‖(c₂ : K)‖ ≠ 0 := (mul_pos hnc₁ hnc₂).ne'
  rw [show (‖(c₁ : K)‖ * max ‖u₁‖ ‖v₁‖) * (‖(c₂ : K)‖ * max ‖u₂‖ ‖v₂‖) =
      (‖(c₁ : K)‖ * ‖(c₂ : K)‖) * (max ‖u₁‖ ‖v₁‖ * max ‖u₂‖ ‖v₂‖) by ring,
    mul_div_mul_left _ _ hprod_ne, sphericalDist_def]

/-- Spherical distance between two finite points `P1.finite x` and `P1.finite y`. -/
theorem sphericalDist_finite_finite (x y : K) :
    sphericalDist (P1.finite x) (P1.finite y) = ‖x - y‖ / (max ‖x‖ 1 * max ‖y‖ 1) := by
  simp [sphericalDist_def, toVec_finite]

/-- On the closed unit ball $\{x \in K \mid \lVert x \rVert \le 1\}$, the spherical distance
coincides with the field metric $\lVert x - y \rVert$. -/
theorem sphericalDist_finite_finite_of_norm_le_one {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    sphericalDist (P1.finite x) (P1.finite y) = ‖x - y‖ := by
  rw [sphericalDist_finite_finite, max_eq_right hx, max_eq_right hy, mul_one, div_one]

/-- Spherical distance from a finite point `P1.finite x` to `P1.infty`. -/
theorem sphericalDist_finite_infty (x : K) :
    sphericalDist (P1.finite x) (P1.infty : P1 K) = 1 / max ‖x‖ 1 := by
  simp [sphericalDist_def, toVec_finite, toVec_infty]

/-- Spherical distance from `P1.infty` to a finite point `P1.finite x`. -/
theorem sphericalDist_infty_finite (x : K) :
    sphericalDist (P1.infty : P1 K) (P1.finite x) = 1 / max ‖x‖ 1 := by
  rw [sphericalDist_comm, sphericalDist_finite_infty]

/-- Spherical distance between finite points is bounded above by the field distance `‖x - y‖`. -/
theorem sphericalDist_finite_finite_le (x y : K) :
    sphericalDist (P1.finite x) (P1.finite y) ≤ ‖x - y‖ := by
  rw [sphericalDist_finite_finite]
  refine div_le_self (norm_nonneg _) ?_
  calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ max ‖x‖ 1 * max ‖y‖ 1 :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _) zero_le_one
          (le_trans zero_le_one (le_max_right _ _))

/-- The spherical distance separates `0` and `1` on $\mathbb{P}^1(K)$, giving distance `1`. -/
lemma sphericalDist_finite_zero_one :
    sphericalDist (P1.finite (0 : K)) (P1.finite (1 : K)) = 1 := by
  simp [sphericalDist_finite_finite]

end NormedFieldDistance

section UltrametricDistance

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- `P1.sphericalDist` is bounded above by `1`. -/
theorem sphericalDist_le_one (z w : P1 K) : sphericalDist z w ≤ 1 := by
  rw [sphericalDist_def]
  have hden : 0 < max ‖z.toVec 0‖ ‖z.toVec 1‖ * max ‖w.toVec 0‖ ‖w.toVec 1‖ :=
    mul_pos (vecNormMax_toVec_pos z) (vecNormMax_toVec_pos w)
  rw [div_le_one hden]
  have hultra : ‖z.toVec 0 * w.toVec 1 - w.toVec 0 * z.toVec 1‖ ≤
      max ‖z.toVec 0 * w.toVec 1‖ ‖w.toVec 0 * z.toVec 1‖ := by
    simpa only [sub_eq_add_neg, norm_neg] using
      (IsUltrametricDist.isNonarchimedean_norm (z.toVec 0 * w.toVec 1) (-(w.toVec 0 * z.toVec 1)))
  refine hultra.trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
      (vecNormMax_toVec_pos z).le
  · rw [norm_mul, mul_comm ‖w.toVec 0‖ ‖z.toVec 1‖]
    exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _)
      (vecNormMax_toVec_pos z).le

/-- The nonarchimedean spherical distance satisfies the ultrametric triangle inequality. -/
theorem sphericalDist_triangle_max (z₁ z₂ z₃ : P1 K) :
    sphericalDist z₁ z₃ ≤ max (sphericalDist z₁ z₂) (sphericalDist z₂ z₃) := by
  let x₁ := z₁.toVec 0; let y₁ := z₁.toVec 1
  let x₂ := z₂.toVec 0; let y₂ := z₂.toVec 1
  let x₃ := z₃.toVec 0; let y₃ := z₃.toVec 1
  let M₁ := vecNormMax z₁.toVec
  let M₂ := vecNormMax z₂.toVec
  let M₃ := vecNormMax z₃.toVec
  have hM₁ : 0 < M₁ := vecNormMax_toVec_pos z₁
  have hM₂ : 0 < M₂ := vecNormMax_toVec_pos z₂
  have hM₃ : 0 < M₃ := vecNormMax_toVec_pos z₃
  -- Step 1: Plücker determinant identities in each coordinate of `z₂`.
  have plucker_x : (x₁ * y₃ - x₃ * y₁) * x₂ =
      (x₁ * y₂ - x₂ * y₁) * x₃ + (x₂ * y₃ - x₃ * y₂) * x₁ := by ring
  have plucker_y : (x₁ * y₃ - x₃ * y₁) * y₂ =
      (x₁ * y₂ - x₂ * y₁) * y₃ + (x₂ * y₃ - x₃ * y₂) * y₁ := by ring
  -- Step 2: Ultrametric norm bounds for the `x₂`, `y₂`, and combined `M₂` numerators.
  have h_bound_x : ‖x₁ * y₃ - x₃ * y₁‖ * ‖x₂‖ ≤
      max (‖x₁ * y₂ - x₂ * y₁‖ * M₃) (‖x₂ * y₃ - x₃ * y₂‖ * M₁) := by
    rw [← norm_mul, plucker_x]
    refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le_max ?_ ?_)
    · simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
    · simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  have h_bound_y : ‖x₁ * y₃ - x₃ * y₁‖ * ‖y₂‖ ≤
      max (‖x₁ * y₂ - x₂ * y₁‖ * M₃) (‖x₂ * y₃ - x₃ * y₂‖ * M₁) := by
    rw [← norm_mul, plucker_y]
    refine (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le_max ?_ ?_)
    · simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
    · simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
  have h_main : ‖x₁ * y₃ - x₃ * y₁‖ * M₂ ≤
      max (‖x₁ * y₂ - x₂ * y₁‖ * M₃) (‖x₂ * y₃ - x₃ * y₂‖ * M₁) := by
    rw [show M₂ = max ‖x₂‖ ‖y₂‖ from rfl, mul_max_of_nonneg _ _ (norm_nonneg _)]
    exact max_le h_bound_x h_bound_y
  -- Step 3: Clear positive denominators to deduce the ultrametric inequality.
  simp only [sphericalDist_def, show max ‖z₁.toVec 0‖ ‖z₁.toVec 1‖ = M₁ from rfl,
    show max ‖z₂.toVec 0‖ ‖z₂.toVec 1‖ = M₂ from rfl,
    show max ‖z₃.toVec 0‖ ‖z₃.toVec 1‖ = M₃ from rfl]
  rcases le_max_iff.mp h_main with h12 | h23
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_div_iff₀ (mul_pos hM₁ hM₃) (mul_pos hM₁ hM₂)]
    calc ‖x₁ * y₃ - x₃ * y₁‖ * (M₁ * M₂)
        = (‖x₁ * y₃ - x₃ * y₁‖ * M₂) * M₁ := by ring
      _ ≤ (‖x₁ * y₂ - x₂ * y₁‖ * M₃) * M₁ := mul_le_mul_of_nonneg_right h12 hM₁.le
      _ = ‖x₁ * y₂ - x₂ * y₁‖ * (M₁ * M₃) := by ring
  · refine le_trans ?_ (le_max_right _ _)
    rw [div_le_div_iff₀ (mul_pos hM₁ hM₃) (mul_pos hM₂ hM₃)]
    calc ‖x₁ * y₃ - x₃ * y₁‖ * (M₂ * M₃)
        = (‖x₁ * y₃ - x₃ * y₁‖ * M₂) * M₃ := by ring
      _ ≤ (‖x₂ * y₃ - x₃ * y₂‖ * M₁) * M₃ := mul_le_mul_of_nonneg_right h23 hM₃.le
      _ = ‖x₂ * y₃ - x₃ * y₂‖ * (M₁ * M₃) := by ring

/-- Ordinary triangle inequality for `P1.sphericalDist`. -/
theorem sphericalDist_triangle (z₁ z₂ z₃ : P1 K) :
    sphericalDist z₁ z₃ ≤ sphericalDist z₁ z₂ + sphericalDist z₂ z₃ :=
  (sphericalDist_triangle_max z₁ z₂ z₃).trans
    (max_le_add_of_nonneg (sphericalDist_nonneg _ _) (sphericalDist_nonneg _ _))

end UltrametricDistance

section CoordinateInversion

variable {K : Type*} [Field K]

/-- Coordinate inversion $z \mapsto 1/z$ on $\mathbb{P}^1(K)$, sending `[x : y]` to `[y : x]`
(equivalently `finite 0 ↦ infty`, `infty ↦ finite 0`, and `finite x ↦ finite x⁻¹` for
$x \neq 0$). -/
@[expose] noncomputable def invMap : P1 K → P1 K
  | finite x => mkHom 1 x
  | infty => finite 0

/-- Definitional unfolding of `P1.invMap`. -/
lemma invMap_def (z : P1 K) :
    invMap z = match z with | finite x => mkHom 1 x | infty => finite 0 := rfl

/-- On a nonzero finite point `P1.finite x`, `P1.invMap` acts as `P1.finite x⁻¹`. -/
@[simp]
lemma invMap_finite_of_ne_zero {x : K} (hx : x ≠ 0) :
    invMap (P1.finite x) = P1.finite x⁻¹ := by
  simp [invMap_def, hx, one_div]

/-- `P1.invMap` sends `P1.finite 0` to `P1.infty`. -/
@[simp]
lemma invMap_finite_zero : invMap (P1.finite (0 : K)) = P1.infty := by
  simp [invMap_def]

/-- `P1.invMap` sends `P1.infty` to `P1.finite 0`. -/
@[simp]
lemma invMap_infty : invMap (P1.infty : P1 K) = P1.finite 0 := rfl

/-- `P1.invMap` is an involution on $\mathbb{P}^1(K)$. -/
@[simp]
lemma invMap_invMap (z : P1 K) : invMap (invMap z) = z := by
  cases z with
  | finite x =>
    by_cases hx : x = 0
    · subst hx; simp
    · simp [hx]
  | infty => simp

/-- Homogeneous formula `P1.invMap z = [z.toVec 1 : z.toVec 0]`. -/
lemma invMap_eq_mkHom (z : P1 K) :
    invMap z = P1.mkHom (z.toVec 1) (z.toVec 0) := by
  cases z with
  | finite x => rfl
  | infty => simp

/-- On `P1.mkHom x y` with `(x, y) ≠ (0, 0)`, `P1.invMap` swaps the two homogeneous coordinates. -/
lemma invMap_mkHom {x y : K} (h : x ≠ 0 ∨ y ≠ 0) :
    invMap (P1.mkHom x y) = P1.mkHom y x := by
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := h.resolve_right (not_not.mpr rfl)
    simp [hx]
  · rw [mkHom_of_ne_zero _ hy]
    by_cases hx : x = 0
    · subst hx; simp [zero_div, mkHom_zero_right]
    · simp [hx, hy, inv_div]

end CoordinateInversion

section InvMapDistance

variable {K : Type*} [NormedField K]

/-- Coordinate inversion `P1.invMap` is an isometry of `P1.sphericalDist`. -/
@[simp]
theorem sphericalDist_invMap (z w : P1 K) :
    sphericalDist (invMap z) (invMap w) = sphericalDist z w := by
  rw [invMap_eq_mkHom z, invMap_eq_mkHom w]
  have hz : z.toVec 1 ≠ 0 ∨ z.toVec 0 ≠ 0 := by
    cases z with
    | finite x => exact Or.inl one_ne_zero
    | infty => exact Or.inr one_ne_zero
  have hw : w.toVec 1 ≠ 0 ∨ w.toVec 0 ≠ 0 := by
    cases w with
    | finite x => exact Or.inl one_ne_zero
    | infty => exact Or.inr one_ne_zero
  rw [sphericalDist_mkHom hz hw, sphericalDist_def,
    show z.toVec 1 * w.toVec 0 - w.toVec 1 * z.toVec 0 =
      -(z.toVec 0 * w.toVec 1 - w.toVec 0 * z.toVec 1) by ring,
    norm_neg, max_comm ‖z.toVec 1‖ ‖z.toVec 0‖, max_comm ‖w.toVec 1‖ ‖w.toVec 0‖]

/-- Witness of a nontrivial spherical distance: $\rho(\iota(0), \iota(1)) = 1 > 0$. -/
lemma exists_sphericalDist_gt_zero_witness :
    ∃ z w : P1 K, 0 < sphericalDist z w :=
  ⟨P1.finite 0, P1.finite 1, by simp [sphericalDist_finite_zero_one]⟩

end InvMapDistance

section MetricStructure

/-- Canonical nonarchimedean spherical metric space structure on `P1 K`. Scoped in `P1.Spherical`
so no global `MetricSpace` or `TopologicalSpace` diamond is introduced on `P1`. -/
@[instance_reducible, expose]
noncomputable def sphericalMetricSpace (K : Type*) [NormedField K] [IsUltrametricDist K] :
    MetricSpace (P1 K) where
  dist := sphericalDist
  dist_self := sphericalDist_self
  dist_comm := sphericalDist_comm
  dist_triangle := sphericalDist_triangle
  eq_of_dist_eq_zero := sphericalDist_eq_zero_iff.mp

scoped[P1.Spherical] attribute [instance] P1.sphericalMetricSpace

section ScopedMetric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

attribute [local instance] P1.sphericalMetricSpace

/-- Under `P1.sphericalMetricSpace`, `dist` coincides with `P1.sphericalDist`. -/
@[simp]
lemma sphericalMetricSpace_dist (z w : P1 K) : dist z w = sphericalDist z w := rfl

/-- `P1.sphericalMetricSpace` is an ultrametric space. -/
lemma instIsUltrametricDistSpherical : IsUltrametricDist (P1 K) :=
  ⟨sphericalDist_triangle_max⟩

scoped[P1.Spherical] attribute [instance] P1.instIsUltrametricDistSpherical

/-- The affine inclusion `P1.finite : K → P1 K` is `1`-Lipschitz for the spherical metric. -/
theorem lipschitzWith_finite : LipschitzWith 1 (P1.finite : K → P1 K) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, sphericalMetricSpace_dist, dist_eq_norm]
  exact sphericalDist_finite_finite_le x y

/-- The affine inclusion `P1.finite : K → P1 K` is continuous for the spherical metric. -/
@[fun_prop]
theorem continuous_finite : Continuous (P1.finite : K → P1 K) :=
  lipschitzWith_finite.continuous

/-- Coordinate inversion `P1.invMap : P1 K → P1 K` is an isometry for the spherical metric. -/
theorem isometry_invMap : Isometry (P1.invMap : P1 K → P1 K) :=
  Isometry.of_dist_eq fun z w ↦ sphericalDist_invMap z w

/-- Coordinate inversion `P1.invMap : P1 K → P1 K` is continuous for the spherical metric. -/
@[fun_prop]
theorem continuous_invMap : Continuous (P1.invMap : P1 K → P1 K) :=
  isometry_invMap.continuous

private noncomputable def unfinite : P1 K → K
  | finite x => x
  | infty => 0

private lemma continuousAt_unfinite (x₀ : K) : ContinuousAt (unfinite (K := K)) (P1.finite x₀) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M₀ : ℝ := max ‖x₀‖ 1
  have hM₀ : 1 ≤ M₀ := le_max_right _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀
  refine ⟨min (1 / M₀) (ε / M₀ ^ 2), lt_min (one_div_pos.mpr hM₀_pos)
    (div_pos hε (sq_pos_of_pos hM₀_pos)), fun z hz ↦ ?_⟩
  rw [sphericalMetricSpace_dist] at hz
  have hz₁ : sphericalDist z (P1.finite x₀) < 1 / M₀ := hz.trans_le (min_le_left _ _)
  have hz₂ : sphericalDist z (P1.finite x₀) < ε / M₀ ^ 2 := hz.trans_le (min_le_right _ _)
  -- Step 1: Rule out `∞` and points with `‖x‖ > M₀` using `sphericalDist < 1 / M₀`.
  cases z with
  | infty =>
    rw [sphericalDist_infty_finite] at hz₁
    exact absurd hz₁ (lt_irrefl _)
  | finite x =>
    have hx_le : ‖x‖ ≤ M₀ := by
      by_contra! hgt
      have hx1 : 1 ≤ ‖x‖ := le_trans hM₀ hgt.le
      have hx0 : ‖x₀‖ < ‖x‖ := (le_max_left _ _).trans_lt hgt
      have hsub : ‖x - x₀‖ = ‖x‖ := by
        simpa only [sub_eq_add_neg, norm_neg, max_eq_left hx0.le] using
          (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := -x₀)
            (by simpa [norm_neg] using hx0.ne'))
      rw [sphericalDist_finite_finite, hsub, max_eq_left hx1] at hz₁
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hM₀_pos hgt.le
      have h1 : ‖x‖ / (‖x‖ * M₀) = 1 / M₀ := by
        rw [div_mul_eq_div_div, div_self hx_pos.ne']
      rw [h1] at hz₁
      exact absurd hz₁ (lt_irrefl _)
    -- Step 2: Bound `‖x - x₀‖ ≤ M₀² · ρ(ι(x), ι(x₀)) < ε`.
    have hM_le : max ‖x‖ 1 ≤ M₀ := max_le hx_le hM₀
    have hnorm : ‖x - x₀‖ = sphericalDist (P1.finite x) (P1.finite x₀) * (max ‖x‖ 1 * M₀) := by
      rw [sphericalDist_finite_finite]
      have hden_ne : max ‖x‖ 1 * M₀ ≠ 0 :=
        (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hM₀_pos).ne'
      exact (div_mul_cancel₀ _ hden_ne).symm
    rw [dist_eq_norm, unfinite, unfinite, hnorm]
    calc sphericalDist (P1.finite x) (P1.finite x₀) * (max ‖x‖ 1 * M₀)
        ≤ sphericalDist (P1.finite x) (P1.finite x₀) * (M₀ * M₀) := by
          gcongr
          exact sphericalDist_nonneg _ _
      _ < (ε / M₀ ^ 2) * (M₀ * M₀) := by gcongr
      _ = ε := by rw [← sq, div_mul_cancel₀ _ (sq_pos_of_pos hM₀_pos).ne']

/-- The affine inclusion `P1.finite : K → P1 K` is an open embedding for the spherical metric. -/
theorem isOpenEmbedding_finite : Topology.IsOpenEmbedding (P1.finite : K → P1 K) := by
  refine Topology.IsOpenEmbedding.mk ?_ ?_
  · refine Topology.IsEmbedding.mk ?_ finite_injective
    rw [Topology.isInducing_iff_nhds]
    intro x₀
    refine le_antisymm (Filter.tendsto_iff_comap.mp continuous_finite.continuousAt) ?_
    intro s hs
    exact Filter.mem_comap.mpr ⟨unfinite ⁻¹' s, continuousAt_unfinite x₀ hs, fun _ h ↦ h⟩
  · have hr : Set.range (P1.finite : K → P1 K) = {(P1.infty : P1 K)}ᶜ := by
      ext z; cases z <;> simp
    rw [hr]
    exact isClosed_singleton.isOpen_compl

/-- The homogeneous coordinate constructor `P1.mkHom` is jointly continuous on $K \times K$ away
from $(0, 0)$. -/
theorem continuousAt_mkHom {x₀ y₀ : K} (h₀ : x₀ ≠ 0 ∨ y₀ ≠ 0) :
    ContinuousAt (fun p : K × K ↦ P1.mkHom p.1 p.2) (x₀, y₀) := by
  let M₀ : ℝ := max ‖x₀‖ ‖y₀‖
  have hM₀ : 0 < M₀ := by
    rcases h₀ with hx | hy
    · exact (norm_pos_iff.mpr hx).trans_le (le_max_left _ _)
    · exact (norm_pos_iff.mpr hy).trans_le (le_max_right _ _)
  have hcont : ContinuousAt (fun p : K × K ↦ ‖p.1 * y₀ - x₀ * p.2‖ / M₀ ^ 2) (x₀, y₀) := by
    fun_prop
  have hval : ‖x₀ * y₀ - x₀ * y₀‖ / M₀ ^ 2 = 0 := by simp
  dsimp only [ContinuousAt] at hcont
  rw [hval] at hcont
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (x₀, y₀) hM₀, hcont (Metric.ball_mem_nhds 0 hε)] with p
    hp_ball hp_lim
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp_ball
  have hx_lt : ‖p.1 - x₀‖ < M₀ := hp_ball.1
  have hy_lt : ‖p.2 - y₀‖ < M₀ := hp_ball.2
  -- Step 1: On the open ball of radius `M₀`, the ultrametric isosceles principle fixes `max = M₀`.
  have hnorm₁_le : ‖p.1‖ ≤ M₀ := by
    rw [show p.1 = x₀ + (p.1 - x₀) by ring]
    exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le (le_max_left _ _) hx_lt.le)
  have hnorm₂_le : ‖p.2‖ ≤ M₀ := by
    rw [show p.2 = y₀ + (p.2 - y₀) by ring]
    exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le (le_max_right _ _) hy_lt.le)
  have hM₀_le : M₀ ≤ max ‖p.1‖ ‖p.2‖ := by
    rcases le_total ‖y₀‖ ‖x₀‖ with hle | hle
    · have hMx : M₀ = ‖x₀‖ := max_eq_left hle
      have hx_ne : ‖x₀‖ ≠ ‖p.1 - x₀‖ := (hMx ▸ hx_lt).ne'
      have hp₁_eq : ‖p.1‖ = M₀ := by
        rw [show p.1 = x₀ + (p.1 - x₀) by ring,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx_ne,
          max_eq_left (hMx ▸ hx_lt).le, hMx]
      exact hp₁_eq ▸ le_max_left _ _
    · have hMy : M₀ = ‖y₀‖ := max_eq_right hle
      have hy_ne : ‖y₀‖ ≠ ‖p.2 - y₀‖ := (hMy ▸ hy_lt).ne'
      have hp₂_eq : ‖p.2‖ = M₀ := by
        rw [show p.2 = y₀ + (p.2 - y₀) by ring,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy_ne,
          max_eq_left (hMy ▸ hy_lt).le, hMy]
      exact hp₂_eq ▸ le_max_right _ _
  have hmax_eq : max ‖p.1‖ ‖p.2‖ = M₀ := le_antisymm (max_le hnorm₁_le hnorm₂_le) hM₀_le
  -- Step 2: Rewrite `sphericalDist` using `sphericalDist_mkHom` and apply the numerator bound.
  have hp_ne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra! hzero
    have h0 : max ‖p.1‖ ‖p.2‖ = 0 := by simp [hzero]
    linarith
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg _))] at hp_lim
  rw [sphericalMetricSpace_dist, sphericalDist_mkHom hp_ne h₀, hmax_eq,
    show M₀ * M₀ = M₀ ^ 2 by ring]
  exact hp_lim

end ScopedMetric

end MetricStructure

end P1

section RationalContinuityAndCompactness

open P1
open scoped P1.Spherical

private lemma continuous_mvPolynomial_aeval {X R L : Type*} [TopologicalSpace X] [CommSemiring R]
    [NormedField L] [Algebra R L] {g : X → Fin 2 → L} (hg : ∀ i, Continuous fun x ↦ g x i)
    (F : MvPolynomial (Fin 2) R) :
    Continuous fun x ↦ MvPolynomial.aeval (g x) F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C] using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hg i)

private lemma continuous_mvPolynomial_aeval_pair {X R L : Type*} [TopologicalSpace X]
    [CommSemiring R] [NormedField L] [Algebra R L] {g : X → Fin 2 → L}
    (hg : ∀ i, Continuous fun x ↦ g x i) (P Q : MvPolynomial (Fin 2) R) :
    Continuous fun x ↦ (MvPolynomial.aeval (g x) P, MvPolynomial.aeval (g x) Q) :=
  (continuous_mvPolynomial_aeval hg P).prodMk (continuous_mvPolynomial_aeval hg Q)

namespace MvPolynomial

/-- Over an ultrametric normed field $L$ that is an $R$-algebra, a homogeneous bivariate
polynomial pair $(P, Q)$ with no common projective root over $L$ induces a continuous self-map
`MvPolynomial.homEvalP1 L P Q` on $\mathbb{P}^1(L)$ for the spherical metric. -/
@[fun_prop]
theorem continuous_homEvalP1 {R L : Type*} [CommSemiring R] [NormedField L] [IsUltrametricDist L]
    [Algebra R L] {P Q : MvPolynomial (Fin 2) R} {d : ℕ} (hP : P.IsHomogeneous d)
    (hQ : Q.IsHomogeneous d) (hPQ : HasNoCommonProjRoot L P Q) :
    Continuous (homEvalP1 L P Q) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  cases z₀ with
  | finite x₀ =>
    -- Step 1: On the affine chart `P1.finite`, pull back along the open embedding `P1.finite`.
    have hcomp : ContinuousAt
        (fun x : L ↦ P1.mkHom (aeval ![x, 1] P) (aeval ![x, 1] Q)) x₀ := by
      have hmk : ContinuousAt (fun p : L × L ↦ P1.mkHom p.1 p.2)
          (aeval ![x₀, (1 : L)] P, aeval ![x₀, (1 : L)] Q) :=
        continuousAt_mkHom (by simpa [P1.toVec_finite] using hPQ.aeval_toVec_ne_zero (P1.finite x₀))
      refine hmk.comp (f := fun x : L ↦ (aeval ![x, 1] P, aeval ![x, 1] Q)) ?_
      exact (continuous_mvPolynomial_aeval_pair
        (fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]) P Q).continuousAt
    exact (isOpenEmbedding_finite.continuousAt_iff (g := homEvalP1 L P Q)).mp hcomp
  | infty =>
    -- Step 2: At `P1.infty`, conjugate by `P1.invMap` to reduce to `x = 0` on the affine chart.
    have hinv_cont : ContinuousAt ((homEvalP1 L P Q) ∘ invMap) (P1.finite 0) := by
      have heq : (fun x : L ↦ (homEvalP1 L P Q) (invMap (P1.finite x))) =
          (fun x : L ↦ P1.mkHom (aeval ![1, x] P) (aeval ![1, x] Q)) := by
        ext x
        by_cases hx : x = 0
        · subst hx; simp [homEvalP1_infty]
        · rw [invMap_finite_of_ne_zero hx, homEvalP1_finite]
          have hvec : ![x⁻¹, (1 : L)] = ![x⁻¹ * 1, x⁻¹ * x] := by
            ext i; fin_cases i <;> simp [hx]
          rw [hvec, aeval_scale_of_isHomogeneous hP x⁻¹ 1 x,
            aeval_scale_of_isHomogeneous hQ x⁻¹ 1 x,
            P1.mkHom_mul_left _ _ (pow_ne_zero d (inv_ne_zero hx))]
      have hcomp : ContinuousAt
          (fun x : L ↦ (homEvalP1 L P Q) (invMap (P1.finite x))) 0 := by
        rw [heq]
        have hmk : ContinuousAt (fun p : L × L ↦ P1.mkHom p.1 p.2)
            (aeval ![(1 : L), 0] P, aeval ![(1 : L), 0] Q) :=
          continuousAt_mkHom (by simpa [P1.toVec_infty] using hPQ.aeval_toVec_ne_zero P1.infty)
        refine hmk.comp (f := fun x : L ↦ (aeval ![1, x] P, aeval ![1, x] Q)) ?_
        exact (continuous_mvPolynomial_aeval_pair
          (fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id])
          P Q).continuousAt
      exact (isOpenEmbedding_finite.continuousAt_iff (g := (homEvalP1 L P Q) ∘ invMap)).mp hcomp
    have hrew : homEvalP1 L P Q = ((homEvalP1 L P Q) ∘ invMap) ∘ invMap := by
      ext z; simp [Function.comp_apply]
    rw [hrew]
    refine ContinuousAt.comp ?_ continuous_invMap.continuousAt
    simpa [invMap_infty] using hinv_cont

end MvPolynomial

namespace Polynomial

/-- A rational map pair $(p, q)$ of formal degree $d$ over a field $K$ induces a continuous
self-map `Polynomial.evalP1 L d p q` on $\mathbb{P}^1(L)$ for any ultrametric normed field
extension $L / K$. -/
@[fun_prop]
theorem continuous_evalP1 {K L : Type*} [Field K] [NormedField L] [IsUltrametricDist L]
    [Algebra K L] {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) :
    Continuous (evalP1 L d p q) :=
  MvPolynomial.continuous_homEvalP1 (isHomogeneous_homogenize p) (isHomogeneous_homogenize q)
    h.hasNoCommonProjRoot

end Polynomial

namespace RatFunc

/-- Any rational function $\phi \in K(X)$ induces a continuous self-map `RatFunc.evalP1 L φ` on
$\mathbb{P}^1(L)$ for any ultrametric normed field extension $L / K$. -/
@[fun_prop]
theorem continuous_evalP1 {K L : Type*} [Field K] [NormedField L] [IsUltrametricDist L]
    [Algebra K L] (φ : RatFunc K) :
    Continuous (φ.evalP1 L) :=
  Polynomial.continuous_evalP1 φ.isRationalMapPair_num_denom

end RatFunc

namespace P1

/-- If the closed unit ball $\{x \in K \mid \lVert x \rVert \le 1\}$ is compact in an ultrametric
normed field $K$, then $\mathbb{P}^1(K)$ equipped with `P1.sphericalMetricSpace` is compact. -/
theorem compactSpace_of_isCompact_closedBall (K : Type*) [NormedField K] [IsUltrametricDist K]
    (hcompact : IsCompact (Metric.closedBall (0 : K) 1)) :
    CompactSpace (P1 K) := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (P1 K)) =
      P1.finite '' Metric.closedBall (0 : K) 1 ∪
        (P1.invMap ∘ P1.finite) '' Metric.closedBall (0 : K) 1 := by
    ext z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_image, Metric.mem_closedBall, dist_zero_right,
      Function.comp_apply, true_iff]
    cases z with
    | infty => exact Or.inr ⟨0, by simp, invMap_finite_zero⟩
    | finite x =>
      rcases le_or_gt ‖x‖ 1 with hx | hx
      · exact Or.inl ⟨x, hx, rfl⟩
      · have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
        refine Or.inr ⟨x⁻¹, ?_, ?_⟩
        · rw [norm_inv]
          exact inv_le_one_of_one_le₀ hx.le
        · rw [invMap_finite_of_ne_zero (inv_ne_zero hx0), inv_inv]
  rw [huniv]
  exact (hcompact.image continuous_finite).union
    (hcompact.image (continuous_invMap.comp continuous_finite))

end P1

end RationalContinuityAndCompactness
