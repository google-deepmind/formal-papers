/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.Euclidean.Rodrigues
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chasles' Screw-Motion Theorem on $\mathbb{R}^3$

This module formalizes **Chasles' theorem** on three-dimensional oriented Euclidean space
$\mathbb{R}^3 = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 3)$, building directly on
Rodrigues' exponential parametrization and $\mathrm{SO}(3)$ surjectivity from
`PaperLib.Geometry.Euclidean.Rodrigues` together with the unitary/Euclidean linear isometry
equivalence `Matrix.UnitaryGroup.toLinearIsometryEquiv`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Axis-angle rotations `EuclideanGeometry.rotAxisLinearIsometryEquiv`**:
   for every unit vector $u \in \mathbb{R}^3$ ($\|u\| = 1$) and angle $\theta \in \mathbb{R}$,
   we construct the proper linear isometry $R_{u,\theta} \in \mathrm{SO}(\mathbb{R}^3)$
   whose vector action reproduces Rodrigues' formula, satisfies the additive group law
   $R_{u,\theta_1} R_{u,\theta_2} = R_{u,\theta_1 + \theta_2}$, fixes $\mathbb{R} u$, and acts on
   $u^\perp$ with displacement norm squared $2(1 - \cos\theta)\|v\|^2$.
2. **Screw motions `EuclideanGeometry.screwMotion3`**:
   for a base point $x_1 \in \mathbb{R}^3$, unit axis direction $u \in \mathbb{R}^3$, rotation
   angle $\theta \in \mathbb{R}$, and axial translation $\delta \in \mathbb{R}$, the affine
   isometry $M(x) = x_1 + R_{u,\theta}(x - x_1) + \delta u$ is a proper Euclidean rigid motion
   shifting the affine axis line $x_1 + \mathbb{R} u$ along itself by $\delta u$, with iterates
   `screwMotion3 hu x₁ (n * θ) (n * δ)`.
3. **Chasles' theorem and axis uniqueness**:
   every proper Euclidean rigid motion $M \in \mathrm{Iso}^+(\mathbb{R}^3)$
   ($\det M_{\mathrm{lin}} = 1$) equals `screwMotion3 hu x₁ θ δ` for some unit $u$, base point
   $x_1$, angle $\theta \in [0, \pi]$, and axial shift $\delta \in \mathbb{R}$; moreover, when
   $M_{\mathrm{lin}} \neq \mathrm{id}$, the axis line $x_1 + \mathbb{R} u$ equals the
   fixed-displacement locus $\{x \mid M(x) - x = \delta u\}$, so the axis line, displacement
   vector $\delta u$, and parallel direction $\pm u$ are uniquely determined.

## Main definitions

* `EuclideanGeometry.rotAxisLinearIsometryEquiv`: proper linear isometry of rotation by $\theta$
  around a unit axis $u \in \mathbb{R}^3$.
* `EuclideanGeometry.screwMotion3`: screw motion about the affine line $x_1 + \mathbb{R} u$.

## Main results

* `EuclideanGeometry.exists_screwMotion3_of_det_eq_one`: Chasles' screw-motion theorem for proper
  affine isometries of $\mathbb{R}^3$.
* `EuclideanGeometry.screwMotion3_sub_self_eq_iff`,
  `EuclideanGeometry.screwMotion3_axis_eq_of_eq`: fixed-displacement characterization and
  uniqueness of the screw axis for nontrivial rotations.

## References

* M. Berger, *Geometry I*, Universitext, Springer, 1987, `doi:10.1007/978-3-540-93815-6`,
  `ISBN 978-3-540-11658-5`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2012, `doi:10.1007/978-1-4419-9982-5`.
* J. S. Dai, *Finite Displacement Screw Operators With Embedded Chasles' Motion*, J. Mech. Robot.
  **4** (2012), `doi:10.1115/1.4006951`.
* J. E. D'Atri and H. K. Nickerson, *The existence of special orthonormal frames*, J. Differential
  Geom. **2** (1968), `doi:10.4310/jdg/1214428656`.
* Gil Bor, Connor Jackman, Serge Tabachnikov, *Bicycling geodesics are Kirchhoff rods*,
  arXiv:2208.11242 (2022) (source licensed under CC BY 4.0).

## Tags

Chasles theorem, screw motion, Rodrigues formula, rigid motion, special Euclidean group
-/

public section

open scoped EuclideanSpace Matrix RealInnerProductSpace
open WithLp

namespace EuclideanGeometry

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_eq_dot (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_self_of_norm_eq_one {u : ℝ³} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

private lemma dot_self_of_norm_eq_one {u : ℝ³} (hu : ‖u‖ = 1) :
    ofLp u ⬝ᵥ ofLp u = 1 := by
  rw [← inner_eq_dot, inner_self_of_norm_eq_one hu]

private lemma norm_toLp_eq_one_of_dot {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    ‖toLp 2 v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    inner_eq_dot]
  exact hv

/-! ### 1. Axis-angle rotations and Rodrigues action in `ℝ³` -/

section AxisRotation

/-- Proper orthogonal linear isometry of $\mathbb{R}^3$ rotating by angle `θ` around the unit
axis `u` (`‖u‖ = 1`). -/
noncomputable def rotAxisLinearIsometryEquiv {u : ℝ³} (_hu : ‖u‖ = 1) (θ : ℝ) :
    ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ (ofLp u)),
      (Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup θ (ofLp u)).1⟩

/-- Definitional unfolding of `EuclideanGeometry.rotAxisLinearIsometryEquiv`. -/
theorem rotAxisLinearIsometryEquiv_def {u : ℝ³} (hu : ‖u‖ = 1) (θ : ℝ) :
    rotAxisLinearIsometryEquiv hu θ =
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ (ofLp u)),
          (Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup θ (ofLp u)).1⟩ := by
  rfl

/-- Explicit Rodrigues vector action of `EuclideanGeometry.rotAxisLinearIsometryEquiv`:
$R_{u,\theta}(v) = (\cos\theta)v + (\sin\theta)(u \times v) + (1-\cos\theta)\langle u,v\rangle u$.
-/
@[simp, grind =]
theorem rotAxisLinearIsometryEquiv_apply {u : ℝ³} (hu : ‖u‖ = 1) (θ : ℝ) (v : ℝ³) :
    rotAxisLinearIsometryEquiv hu θ v =
      Real.cos θ • v + Real.sin θ • InnerProductGeometry.cross3 u v +
        ((1 - Real.cos θ) * ⟪u, v⟫) • u := by
  rw [rotAxisLinearIsometryEquiv_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  dsimp only
  rw [Matrix.exp_smul_crossProductMatrix_mulVec_of_unit (dot_self_of_norm_eq_one hu)]
  ext i
  simp [InnerProductGeometry.cross3_def, inner_eq_dot]

/-- Every axis-angle rotation `rotAxisLinearIsometryEquiv hu θ` has determinant `1`. -/
@[simp, grind =]
theorem det_rotAxisLinearIsometryEquiv {u : ℝ³} (hu : ‖u‖ = 1) (θ : ℝ) :
    (rotAxisLinearIsometryEquiv hu θ).toLinearMap.det = 1 := by
  rw [rotAxisLinearIsometryEquiv_def]
  change (Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ (ofLp u)),
      (Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup θ (ofLp u)).1⟩
    ).toLinearIsometry.toLinearMap.det = 1
  rw [Matrix.UnitaryGroup.det_toLinearIsometryEquiv]
  exact (Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup θ (ofLp u)).2

/-- Rotation by angle `0` around any unit axis is the identity linear isometry. -/
@[simp]
theorem rotAxisLinearIsometryEquiv_zero {u : ℝ³} (hu : ‖u‖ = 1) :
    rotAxisLinearIsometryEquiv hu 0 = 1 := by
  ext v i
  simp

/-- Rotation around `u` fixes `u`: $R_{u,\theta}(u) = u$. -/
theorem rotAxisLinearIsometryEquiv_self {u : ℝ³} (hu : ‖u‖ = 1) (θ : ℝ) :
    rotAxisLinearIsometryEquiv hu θ u = u := by
  rw [rotAxisLinearIsometryEquiv_apply, InnerProductGeometry.cross3_self, smul_zero, add_zero,
    inner_self_of_norm_eq_one hu, mul_one, ← add_smul, add_sub_cancel, one_smul]

/-- Composition of coaxial rotations adds their angles:
$R_{u,\theta_1} \circ R_{u,\theta_2} = R_{u,\theta_1 + \theta_2}$. -/
@[simp]
theorem rotAxisLinearIsometryEquiv_mul {u : ℝ³} (hu : ‖u‖ = 1) (θ₁ θ₂ : ℝ) :
    rotAxisLinearIsometryEquiv hu θ₁ * rotAxisLinearIsometryEquiv hu θ₂ =
      rotAxisLinearIsometryEquiv hu (θ₁ + θ₂) := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  change rotAxisLinearIsometryEquiv hu θ₁ (rotAxisLinearIsometryEquiv hu θ₂ v) =
    rotAxisLinearIsometryEquiv hu (θ₁ + θ₂) v
  have hu2 : ⟪u, u⟫ = 1 := inner_self_of_norm_eq_one hu
  have hcross2 :
      InnerProductGeometry.cross3 u (InnerProductGeometry.cross3 u v) = ⟪u, v⟫ • u - v := by
    rw [InnerProductGeometry.cross3_cross3_right, hu2, one_smul]
  have hin1 : ⟪u, InnerProductGeometry.cross3 u v⟫ = 0 :=
    InnerProductGeometry.inner_self_cross3 u v
  rw [rotAxisLinearIsometryEquiv_apply, rotAxisLinearIsometryEquiv_apply,
    rotAxisLinearIsometryEquiv_apply]
  simp only [InnerProductGeometry.cross3_add_right, InnerProductGeometry.cross3_smul_right,
    InnerProductGeometry.cross3_self, smul_zero, add_zero, hcross2, inner_add_right,
    real_inner_smul_right, hin1, hu2, mul_zero, mul_one, Real.cos_add, Real.sin_add]
  module

/-- Vector composition law for coaxial rotations:
$R_{u,\theta_1}(R_{u,\theta_2}(v)) = R_{u,\theta_1 + \theta_2}(v)$. -/
theorem rotAxisLinearIsometryEquiv_comp_apply {u : ℝ³} (hu : ‖u‖ = 1) (θ₁ θ₂ : ℝ) (v : ℝ³) :
    rotAxisLinearIsometryEquiv hu θ₁ (rotAxisLinearIsometryEquiv hu θ₂ v) =
      rotAxisLinearIsometryEquiv hu (θ₁ + θ₂) v := by
  change (rotAxisLinearIsometryEquiv hu θ₁ * rotAxisLinearIsometryEquiv hu θ₂) v =
    rotAxisLinearIsometryEquiv hu (θ₁ + θ₂) v
  rw [rotAxisLinearIsometryEquiv_mul]

/-- The inverse of `rotAxisLinearIsometryEquiv hu θ` is `rotAxisLinearIsometryEquiv hu (-θ)`. -/
@[simp]
theorem rotAxisLinearIsometryEquiv_symm {u : ℝ³} (hu : ‖u‖ = 1) (θ : ℝ) :
    (rotAxisLinearIsometryEquiv hu θ).symm = rotAxisLinearIsometryEquiv hu (-θ) := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq, rotAxisLinearIsometryEquiv_comp_apply, add_neg_cancel]
  simp

/-- Reversing the axis direction negates the rotation angle:
$R_{-u,\theta} = R_{u,-\theta}$. -/
theorem rotAxisLinearIsometryEquiv_neg_axis {u : ℝ³} (hu : ‖u‖ = 1) (θ : ℝ) :
    rotAxisLinearIsometryEquiv (norm_neg u ▸ hu) θ = rotAxisLinearIsometryEquiv hu (-θ) := by
  ext v i
  simp [Real.cos_neg, Real.sin_neg]

/-- Action of `rotAxisLinearIsometryEquiv hu θ` on a vector `v` orthogonal to `u`:
$R_{u,\theta}(v) = (\cos\theta) v + (\sin\theta)(u \times v)$. -/
theorem rotAxisLinearIsometryEquiv_apply_of_inner_eq_zero {u v : ℝ³} (hu : ‖u‖ = 1)
    (huv : ⟪u, v⟫ = 0) (θ : ℝ) :
    rotAxisLinearIsometryEquiv hu θ v =
      Real.cos θ • v + Real.sin θ • InnerProductGeometry.cross3 u v := by
  rw [rotAxisLinearIsometryEquiv_apply, huv, mul_zero, zero_smul, add_zero]

/-- Squared displacement of an orthogonal vector `v ⊥ u` under `rotAxisLinearIsometryEquiv hu θ`:
$\|v - R_{u,\theta}(v)\|^2 = 2(1 - \cos\theta)\|v\|^2$. -/
theorem norm_sub_rotAxisLinearIsometryEquiv_sq_of_inner_eq_zero {u v : ℝ³} (hu : ‖u‖ = 1)
    (huv : ⟪u, v⟫ = 0) (θ : ℝ) :
    ‖v - rotAxisLinearIsometryEquiv hu θ v‖ ^ 2 = 2 * (1 - Real.cos θ) * ‖v‖ ^ 2 := by
  rw [rotAxisLinearIsometryEquiv_apply_of_inner_eq_zero hu huv]
  have hsub : v - (Real.cos θ • v + Real.sin θ • InnerProductGeometry.cross3 u v) =
      (1 - Real.cos θ) • v - Real.sin θ • InnerProductGeometry.cross3 u v := by
    rw [sub_smul, one_smul]; abel
  have hcross_orth : ⟪InnerProductGeometry.cross3 u v, v⟫ = 0 :=
    InnerProductGeometry.inner_cross3_right_self u v
  rw [hsub, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    InnerProductGeometry.inner_cross3_self u v, hcross_orth,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    InnerProductGeometry.norm_cross3_of_inner_eq_zero huv, hu, one_mul]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- If `rotAxisLinearIsometryEquiv hu θ ≠ 1`, then `Real.cos θ < 1`. -/
theorem cos_lt_one_of_rotAxisLinearIsometryEquiv_ne_one {u : ℝ³} (hu : ‖u‖ = 1) {θ : ℝ}
    (hne : rotAxisLinearIsometryEquiv hu θ ≠ 1) : Real.cos θ < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one θ) fun hcos ↦ hne ?_
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [hcos] at hsc
  have hsin : Real.sin θ = 0 := sq_eq_zero_iff.mp (by linarith)
  ext v i
  simp [hcos, hsin]

/-- For a nontrivial rotation `R = rotAxisLinearIsometryEquiv hu θ ≠ 1`, the fixed-point subspace
equals `Submodule.span ℝ {u}`. -/
theorem rotAxisLinearIsometryEquiv_apply_eq_self_iff {u : ℝ³} (hu : ‖u‖ = 1) {θ : ℝ}
    (hne : rotAxisLinearIsometryEquiv hu θ ≠ 1) (w : ℝ³) :
    rotAxisLinearIsometryEquiv hu θ w = w ↔ w ∈ Submodule.span ℝ ({u} : Set ℝ³) := by
  constructor
  · intro hw
    -- Step 1: Project `w` onto `u^\perp` and verify the orthogonal part is also fixed.
    let w_perp : ℝ³ := w - ⟪u, w⟫ • u
    have horth : ⟪u, w_perp⟫ = 0 := by
      simp only [w_perp, inner_sub_right, real_inner_smul_right, inner_self_of_norm_eq_one hu,
        mul_one, sub_self]
    have hfix_perp : rotAxisLinearIsometryEquiv hu θ w_perp = w_perp := by
      simp only [w_perp, map_sub, map_smul, hw, rotAxisLinearIsometryEquiv_self]
    -- Step 2: Use `cos θ < 1` and the orthogonal displacement formula to deduce `w_perp = 0`.
    have hnsq := norm_sub_rotAxisLinearIsometryEquiv_sq_of_inner_eq_zero hu horth θ
    rw [hfix_perp, sub_self, norm_zero, zero_pow two_ne_zero] at hnsq
    have hcos_lt := cos_lt_one_of_rotAxisLinearIsometryEquiv_ne_one hu hne
    have hw_sq : ‖w_perp‖ ^ 2 = 0 := by nlinarith
    have hw0 : w_perp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)
    have heq : w = ⟪u, w⟫ • u := sub_eq_zero.mp hw0
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  · intro hw
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hw
    rw [← ht, map_smul, rotAxisLinearIsometryEquiv_self]

/-- Algebraic axis-offset solution: if `Real.cos θ ≠ 1` and `⟪u, c_perp⟫ = 0`, then taking
$x_1 = \frac{1}{2} c_\perp + \frac{\sin\theta}{2(1 - \cos\theta)} (u \times c_\perp)$
yields `⟪u, x₁⟫ = 0` and $x_1 - R_{u,\theta}(x_1) = c_\perp$. -/
theorem sub_rotAxisLinearIsometryEquiv_halfCot_eq {u c_perp : ℝ³} (hu : ‖u‖ = 1)
    (horth : ⟪u, c_perp⟫ = 0) {θ : ℝ} (hcos : Real.cos θ ≠ 1) :
    let x₁ : ℝ³ := (1 / 2 : ℝ) • c_perp +
      (Real.sin θ / (2 * (1 - Real.cos θ))) • InnerProductGeometry.cross3 u c_perp
    ⟪u, x₁⟫ = 0 ∧ x₁ - rotAxisLinearIsometryEquiv hu θ x₁ = c_perp := by
  intro x₁
  -- Step 1: Verify `x₁` is orthogonal to `u` and compute `u × x₁`.
  have hx_orth : ⟪u, x₁⟫ = 0 := by
    simp only [x₁, inner_add_right, real_inner_smul_right, horth, mul_zero,
      InnerProductGeometry.inner_self_cross3, add_zero]
  refine ⟨hx_orth, ?_⟩
  rw [rotAxisLinearIsometryEquiv_apply_of_inner_eq_zero hu hx_orth]
  have hcross_x : InnerProductGeometry.cross3 u x₁ =
      (1 / 2 : ℝ) • InnerProductGeometry.cross3 u c_perp -
        (Real.sin θ / (2 * (1 - Real.cos θ))) • c_perp := by
    simp only [x₁, InnerProductGeometry.cross3_add_right, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_cross3_right, horth, zero_smul,
      inner_self_of_norm_eq_one hu, one_smul]
    module
  -- Step 2: Combine coefficients of `c_perp` and `u × c_perp` using `sin^2 θ + cos^2 θ = 1`.
  rw [hcross_x]
  have h1c : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr hcos.symm
  have hc1 : (1 - Real.cos θ) * (1 / 2 : ℝ) +
      Real.sin θ * (Real.sin θ / (2 * (1 - Real.cos θ))) = 1 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [h1c]
    linarith
  have hc2 : (1 - Real.cos θ) * (Real.sin θ / (2 * (1 - Real.cos θ))) -
      Real.sin θ * (1 / 2 : ℝ) = 0 := by
    field_simp [h1c]
    ring
  calc x₁ - (Real.cos θ • x₁ + Real.sin θ • ((1 / 2 : ℝ) • InnerProductGeometry.cross3 u c_perp -
        (Real.sin θ / (2 * (1 - Real.cos θ))) • c_perp))
      = ((1 - Real.cos θ) * (1 / 2 : ℝ) +
          Real.sin θ * (Real.sin θ / (2 * (1 - Real.cos θ)))) • c_perp +
        ((1 - Real.cos θ) * (Real.sin θ / (2 * (1 - Real.cos θ))) -
          Real.sin θ * (1 / 2 : ℝ)) • InnerProductGeometry.cross3 u c_perp := by
          simp only [x₁]
          module
    _ = c_perp := by simp only [hc1, hc2, one_smul, zero_smul, add_zero]

end AxisRotation

/-! ### 2. Screw motions and Chasles' theorem on `ℝ³` -/

section ScrewMotionAndChasles

/-- Screw motion of $\mathbb{R}^3$ with unit axis direction `u` (`‖u‖ = 1`), axis base point
`x₁`, rotation angle `θ`, and axial translation `δ`:
$M(x) = x_1 + R_{u,\theta}(x - x_1) + \delta u$. -/
noncomputable def screwMotion3 {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ : ℝ) : ℝ³ ≃ᵃⁱ[ℝ] ℝ³ :=
  AffineIsometryEquiv.mk'
    (fun x ↦ x₁ + rotAxisLinearIsometryEquiv hu θ (x - x₁) + δ • u)
    (rotAxisLinearIsometryEquiv hu θ) x₁ fun x ↦ by
      simp only [vsub_eq_sub, sub_self, map_zero, vadd_eq_add, add_zero]
      abel

/-- Definitional evaluation formula for `EuclideanGeometry.screwMotion3`. -/
@[simp, grind =]
theorem screwMotion3_apply {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ : ℝ) (x : ℝ³) :
    screwMotion3 hu x₁ θ δ x = x₁ + rotAxisLinearIsometryEquiv hu θ (x - x₁) + δ • u := by
  rfl

/-- The linear part of `screwMotion3 hu x₁ θ δ` is `rotAxisLinearIsometryEquiv hu θ`. -/
@[simp, grind =]
theorem screwMotion3_linearIsometryEquiv {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ : ℝ) :
    (screwMotion3 hu x₁ θ δ).linearIsometryEquiv = rotAxisLinearIsometryEquiv hu θ := by
  rfl

/-- Every screw motion `screwMotion3 hu x₁ θ δ` is orientation-preserving ($\det = 1$). -/
theorem det_screwMotion3 {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ : ℝ) :
    (screwMotion3 hu x₁ θ δ).linearIsometryEquiv.toLinearMap.det = 1 :=
  det_rotAxisLinearIsometryEquiv hu θ

/-- Along the axis line $x_1 + t u$, `screwMotion3` acts as translation by $\delta u$. -/
theorem screwMotion3_axis_apply {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ t : ℝ) :
    screwMotion3 hu x₁ θ δ (x₁ + t • u) = x₁ + (t + δ) • u := by
  simp only [screwMotion3_apply, add_sub_cancel_left, map_smul, rotAxisLinearIsometryEquiv_self,
    add_smul, add_assoc]

/-- Composing two screw motions about the same axis line $x_1 + \mathbb{R} u$ adds both their
angles and their axial translations. -/
theorem screwMotion3_comp_same_axis {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ₁ θ₂ δ₁ δ₂ : ℝ) :
    (screwMotion3 hu x₁ θ₂ δ₂).trans (screwMotion3 hu x₁ θ₁ δ₁) =
      screwMotion3 hu x₁ (θ₁ + θ₂) (δ₁ + δ₂) := by
  ext x
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, screwMotion3_apply]
  have hdiff : x₁ + rotAxisLinearIsometryEquiv hu θ₂ (x - x₁) + δ₂ • u - x₁ =
      rotAxisLinearIsometryEquiv hu θ₂ (x - x₁) + δ₂ • u := by abel
  rw [hdiff, map_add, map_smul, rotAxisLinearIsometryEquiv_self,
    rotAxisLinearIsometryEquiv_comp_apply, add_smul]
  abel

/-- Squaring a screw motion doubles its angle and its axial translation:
`(screwMotion3 hu x₁ θ δ).trans (screwMotion3 hu x₁ θ δ) = screwMotion3 hu x₁ (2 * θ) (2 * δ)`. -/
theorem screwMotion3_sq {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ : ℝ) :
    (screwMotion3 hu x₁ θ δ).trans (screwMotion3 hu x₁ θ δ) =
      screwMotion3 hu x₁ (2 * θ) (2 * δ) := by
  simpa [two_mul] using screwMotion3_comp_same_axis hu x₁ θ θ δ δ

/-- Iterating a screw motion `n : ℕ` times multiplies its angle and axial translation by `n`. -/
theorem screwMotion3_iterate {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ : ℝ) (n : ℕ) (x : ℝ³) :
    (screwMotion3 hu x₁ θ δ)^[n] x = screwMotion3 hu x₁ (n * θ) (n * δ) x := by
  induction n with
  | zero => simp
  | succ k hk =>
    rw [Function.iterate_succ', Function.comp_apply, hk]
    have hcomp := congrFun (congrArg DFunLike.coe
      (screwMotion3_comp_same_axis hu x₁ θ (k * θ) δ (k * δ))) x
    simpa [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using hcomp

/-- A zero-angle screw motion `screwMotion3 hu x₁ 0 δ` is pure translation by `δ • u`. -/
theorem screwMotion3_zero_angle {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (δ : ℝ) :
    screwMotion3 hu x₁ 0 δ = AffineIsometryEquiv.constVAdd ℝ ℝ³ (δ • u) := by
  ext x
  simp [add_comm]

/-- Reversing the axis direction of `screwMotion3` negates both the angle and the axial shift:
`screwMotion3 (-u) x₁ θ δ = screwMotion3 u x₁ (-θ) (-δ)`. -/
theorem screwMotion3_neg_axis {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ : ℝ) :
    screwMotion3 (norm_neg u ▸ hu) x₁ θ δ = screwMotion3 hu x₁ (-θ) (-δ) := by
  ext x
  simp [rotAxisLinearIsometryEquiv_neg_axis hu θ]

/-- The axial projection of `screwMotion3 hu x₁ θ δ x - x` along `u` equals `δ` at every `x`. -/
theorem inner_screwMotion3_sub_self {u : ℝ³} (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ : ℝ) (x : ℝ³) :
    ⟪u, screwMotion3 hu x₁ θ δ x - x⟫ = δ := by
  have hL : ⟪u, rotAxisLinearIsometryEquiv hu θ (x - x₁)⟫ = ⟪u, x - x₁⟫ := by
    calc ⟪u, rotAxisLinearIsometryEquiv hu θ (x - x₁)⟫
        = ⟪rotAxisLinearIsometryEquiv hu θ u, rotAxisLinearIsometryEquiv hu θ (x - x₁)⟫ := by
            rw [rotAxisLinearIsometryEquiv_self]
      _ = ⟪u, x - x₁⟫ := (rotAxisLinearIsometryEquiv hu θ).inner_map_map u (x - x₁)
  have hdecomp : screwMotion3 hu x₁ θ δ x - x =
      (rotAxisLinearIsometryEquiv hu θ (x - x₁) - (x - x₁)) + δ • u := by
    simp only [screwMotion3_apply]
    abel
  rw [hdecomp, inner_add_right, inner_sub_right, hL, sub_self, zero_add, real_inner_smul_right,
    inner_self_of_norm_eq_one hu, mul_one]

/-- **Fixed-displacement characterization of the screw axis**: when the rotational part of
`M = screwMotion3 hu x₁ θ δ` is nontrivial (`rotAxisLinearIsometryEquiv hu θ ≠ 1`), a point `x`
satisfies `M x - x = δ • u` if and only if `x` lies on the axis line `x₁ + ℝ • u`. -/
theorem screwMotion3_sub_self_eq_iff {u : ℝ³} (hu : ‖u‖ = 1) {θ : ℝ}
    (hne : rotAxisLinearIsometryEquiv hu θ ≠ 1) (x₁ : ℝ³) (δ : ℝ) (x : ℝ³) :
    screwMotion3 hu x₁ θ δ x - x = δ • u ↔ ∃ t : ℝ, x = x₁ + t • u := by
  have hsub : screwMotion3 hu x₁ θ δ x - x =
      (rotAxisLinearIsometryEquiv hu θ (x - x₁) - (x - x₁)) + δ • u := by
    simp only [screwMotion3_apply]
    abel
  rw [hsub, add_eq_right, sub_eq_zero, rotAxisLinearIsometryEquiv_apply_eq_self_iff hu hne,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, sub_eq_iff_eq_add'.mp ht.symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

/-- **Uniqueness of the screw axis for nontrivial rotations**: if two screw representations
`screwMotion3 hu₁ x₁ θ₁ δ₁ = screwMotion3 hu₂ x₂ θ₂ δ₂` coincide and the rotational part is
nontrivial (`rotAxisLinearIsometryEquiv hu₁ θ₁ ≠ 1`), then their axis directions are parallel
(`u₂ = u₁ ∨ u₂ = -u₁`), their displacement vectors coincide (`δ₂ • u₂ = δ₁ • u₁`), and their
affine axis lines `Set.range (fun t ↦ x₁ + t • u₁)` and `Set.range (fun t ↦ x₂ + t • u₂)`
are identical. -/
theorem screwMotion3_axis_eq_of_eq {u₁ u₂ : ℝ³} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    {x₁ x₂ : ℝ³} {θ₁ θ₂ δ₁ δ₂ : ℝ}
    (heq : screwMotion3 hu₁ x₁ θ₁ δ₁ = screwMotion3 hu₂ x₂ θ₂ δ₂)
    (hne : rotAxisLinearIsometryEquiv hu₁ θ₁ ≠ 1) :
    (u₂ = u₁ ∨ u₂ = -u₁) ∧ δ₂ • u₂ = δ₁ • u₁ ∧
      Set.range (fun t : ℝ ↦ x₁ + t • u₁) = Set.range (fun t : ℝ ↦ x₂ + t • u₂) := by
  -- Step 1: Compare linear parts to deduce that `u₂` is fixed by `R₁`, hence `u₂ = ±u₁`.
  have hL : rotAxisLinearIsometryEquiv hu₁ θ₁ = rotAxisLinearIsometryEquiv hu₂ θ₂ :=
    congrArg AffineIsometryEquiv.linearIsometryEquiv heq
  have hu2_fix : rotAxisLinearIsometryEquiv hu₁ θ₁ u₂ = u₂ := by
    rw [hL, rotAxisLinearIsometryEquiv_self]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((rotAxisLinearIsometryEquiv_apply_eq_self_iff hu₁ hne u₂).mp hu2_fix)
  have hcsq : c ^ 2 = 1 := by
    have hn : ‖c • u₁‖ = 1 := hc ▸ hu₂
    rw [norm_smul, hu₁, mul_one, Real.norm_eq_abs] at hn
    calc c ^ 2 = |c| ^ 2 := (sq_abs c).symm
      _ = 1 := by rw [hn, one_pow]
  have hpar : u₂ = u₁ ∨ u₂ = -u₁ := by
    rcases sq_eq_one_iff.mp hcsq with rfl | rfl
    · left; simpa using hc.symm
    · right; simpa using hc.symm
  -- Step 2: Evaluate at `x₂` and project onto `u₁` to equate the displacement vectors `δ₂ • u₂`.
  have hM2 : screwMotion3 hu₁ x₁ θ₁ δ₁ x₂ - x₂ = δ₂ • u₂ := by
    rw [heq]
    have hx2 := screwMotion3_axis_apply hu₂ x₂ θ₂ δ₂ 0
    simp only [zero_smul, add_zero, zero_add] at hx2
    rw [hx2]
    abel
  have hdisp : δ₂ • u₂ = δ₁ • u₁ := by
    have hdot : ⟪u₁, δ₂ • u₂⟫ = δ₁ := by
      rw [← hM2, inner_screwMotion3_sub_self]
    rcases hpar with rfl | rfl
    · rw [real_inner_smul_right, inner_self_of_norm_eq_one hu₁, mul_one] at hdot
      rw [hdot]
    · rw [real_inner_smul_right, inner_neg_right, inner_self_of_norm_eq_one hu₁, mul_neg_one]
        at hdot
      rw [← hdot, neg_smul, smul_neg]
  -- Step 3: Place `x₂` on `x₁ + ℝ • u₁` and deduce equality of the two affine axis lines.
  obtain ⟨t₀, ht₀⟩ := (screwMotion3_sub_self_eq_iff hu₁ hne x₁ δ₁ x₂).mp (hM2.trans hdisp)
  refine ⟨hpar, hdisp, ?_⟩
  ext y
  rcases hpar with rfl | rfl
  · constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t - t₀, ?_⟩
      dsimp only
      rw [ht₀]
      module
    · rintro ⟨t, rfl⟩
      refine ⟨t₀ + t, ?_⟩
      dsimp only
      rw [ht₀]
      module
  · constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t₀ - t, ?_⟩
      dsimp only
      rw [ht₀]
      module
    · rintro ⟨t, rfl⟩
      refine ⟨t₀ - t, ?_⟩
      dsimp only
      rw [ht₀]
      module

/-- **Chasles' Theorem on $\mathbb{R}^3$**: every proper Euclidean rigid motion `M : ℝ³ ≃ᵃⁱ[ℝ] ℝ³`
(meaning `M.linearIsometryEquiv.toLinearMap.det = 1`) is a screw motion `screwMotion3 hu x₁ θ δ`
about some axis line $x_1 + \mathbb{R} u$ with unit axis direction `u` (`‖u‖ = 1`) and angle
`θ ∈ [0, π]`. Moreover, if `M.linearIsometryEquiv ≠ 1`, one may choose `0 < θ` and `⟪u, x₁⟫ = 0`.
-/
theorem exists_screwMotion3_of_det_eq_one {M : ℝ³ ≃ᵃⁱ[ℝ] ℝ³}
    (hdet : M.linearIsometryEquiv.toLinearMap.det = 1) :
    ∃ (u : ℝ³) (hu : ‖u‖ = 1) (x₁ : ℝ³) (θ δ : ℝ),
      0 ≤ θ ∧ θ ≤ Real.pi ∧ M = screwMotion3 hu x₁ θ δ ∧
      (M.linearIsometryEquiv ≠ 1 → 0 < θ ∧ ⟪u, x₁⟫ = 0) := by
  -- Step 1: Extract a matrix-exponential axis–angle representation for `L ∈ SO(3)`.
  let L : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := M.linearIsometryEquiv
  let U := Matrix.UnitaryGroup.ofLinearIsometryEquiv L
  have hUL : Matrix.UnitaryGroup.toLinearIsometryEquiv U = L :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv L
  have hdetU : (U : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    have h1 := Matrix.UnitaryGroup.det_toLinearIsometryEquiv U
    rw [hUL] at h1
    exact h1.symm.trans hdet
  have hSO : (U : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff).mpr ⟨U.property, hdetU⟩
  obtain ⟨n, θ, hn, hθ0, hθπ, hexp⟩ :=
    Matrix.exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup hSO
  let u : ℝ³ := toLp 2 n
  have hu : ‖u‖ = 1 := norm_toLp_eq_one_of_dot hn
  have hLrot : L = rotAxisLinearIsometryEquiv hu θ := by
    rw [rotAxisLinearIsometryEquiv_def, ← hUL]
    congr 1
    exact Subtype.ext hexp.symm
  let c : ℝ³ := M 0
  have hM_apply : ∀ x : ℝ³, M x = L x + c := fun x ↦ by
    have h1 := M.map_vadd (0 : ℝ³) x
    simpa only [vadd_eq_add, add_zero, c, L, add_comm] using h1
  -- Step 2: Handle the pure-translation branch `L = 1`.
  by_cases hL1 : L = 1
  · by_cases hc : c = 0
    · refine ⟨u, hu, 0, 0, 0, le_rfl, Real.pi_pos.le, ?_, fun hne ↦ absurd hL1 hne⟩
      ext x
      rw [hM_apply, hL1, hc]
      simp
    · let uc : ℝ³ := ‖c‖⁻¹ • c
      have huc : ‖uc‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
      refine ⟨uc, huc, 0, 0, ‖c‖, le_rfl, Real.pi_pos.le, ?_, fun hne ↦ absurd hL1 hne⟩
      ext x
      rw [hM_apply, hL1, screwMotion3_zero_angle]
      simp [uc, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), add_comm]
  -- Step 3: For `L ≠ 1`, split `c = c_perp + δ • u` and solve `x₁ - R_{u,θ}(x₁) = c_perp`.
  · have hrot_ne : rotAxisLinearIsometryEquiv hu θ ≠ 1 := hLrot ▸ hL1
    have hcos_lt : Real.cos θ < 1 := cos_lt_one_of_rotAxisLinearIsometryEquiv_ne_one hu hrot_ne
    have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h0 ↦ by
      rw [← h0, Real.cos_zero] at hcos_lt
      exact lt_irrefl 1 hcos_lt
    let δ : ℝ := ⟪u, c⟫
    let c_perp : ℝ³ := c - δ • u
    have hcorth : ⟪u, c_perp⟫ = 0 := by
      simp only [c_perp, δ, inner_sub_right, real_inner_smul_right,
        inner_self_of_norm_eq_one hu, mul_one, sub_self]
    obtain ⟨hx_orth, hsol⟩ :=
      sub_rotAxisLinearIsometryEquiv_halfCot_eq hu hcorth hcos_lt.ne
    let x₁ : ℝ³ := (1 / 2 : ℝ) • c_perp +
      (Real.sin θ / (2 * (1 - Real.cos θ))) • InnerProductGeometry.cross3 u c_perp
    change ⟪u, x₁⟫ = 0 at hx_orth
    change x₁ - rotAxisLinearIsometryEquiv hu θ x₁ = c_perp at hsol
    refine ⟨u, hu, x₁, θ, δ, hθ0, hθπ, ?_, fun _ ↦ ⟨hθpos, hx_orth⟩⟩
    ext x
    rw [hM_apply, hLrot, screwMotion3_apply, map_sub]
    have hcx : c = (x₁ - rotAxisLinearIsometryEquiv hu θ x₁) + δ • u := by
      rw [hsol]
      simp only [c_perp]
      abel
    rw [hcx]
    abel

/-! ### 3. Positive and negative witnesses -/

/-- Positive witness: rotating by `π / 2` around the `z`-axis `(0, 0, 1)` through `x₁ = (1, 0, 0)`
with axial shift `2` defines a proper rigid motion fixing the line `(1, 0, t)` up to `(0, 0, 2)`
shift and mapping the origin `(0, 0, 0)` to `(1, -1, 2)`. -/
theorem screwMotion3_z_axis_witness :
    let u : ℝ³ := toLp 2 ![0, 0, 1]
    let x₁ : ℝ³ := toLp 2 ![1, 0, 0]
    have hu : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
        inner_eq_dot]
      simp [u, dotProduct, Fin.sum_univ_three]
    let M := screwMotion3 hu x₁ (Real.pi / 2) 2
    M.linearIsometryEquiv.toLinearMap.det = 1 ∧
      M 0 = toLp 2 ![1, -1, 2] ∧
      M (x₁ + 3 • u) = x₁ + 5 • u := by
  intro u x₁ hu M
  refine ⟨det_screwMotion3 hu x₁ (Real.pi / 2) 2, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [M, u, x₁, inner_eq_dot, dotProduct, Fin.sum_univ_three,
        InnerProductGeometry.cross3_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · have h := screwMotion3_axis_apply hu x₁ (Real.pi / 2) 2 3
    rw [show (3 + 2 : ℝ) = 5 by norm_num] at h
    simpa only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using h

/-- Negative witness: reflection across the `xy`-plane `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)` is an
affine isometry with determinant `-1 ≠ 1`, hence is not a proper rigid motion. -/
theorem not_det_one_reflection_z :
    let R : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨Matrix.diagonal ![1, 1, -1], by
          rw [Matrix.mem_unitaryGroup_iff]
          ext i j
          fin_cases i <;> fin_cases j <;> simp⟩
    R.toAffineIsometryEquiv.linearIsometryEquiv.toLinearMap.det ≠ 1 := by
  intro R
  change R.toLinearIsometry.toLinearMap.det ≠ 1
  rw [Matrix.UnitaryGroup.det_toLinearIsometryEquiv]
  simp only [Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

end ScrewMotionAndChasles

end EuclideanGeometry
