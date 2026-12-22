/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Prolate Spheroidal Coordinates and Focal Ellipsoids in Euclidean Three-Space

Three-dimensional Euclidean coordinate assembly, horizontal plane reflections, horizontal planar
rigid motions, focal ellipsoids, and prolate spheroidal coordinates on `EuclideanSpace ℝ (Fin 3)`,
proved unconditionally under standard Lean axioms.

## Main definitions

* `EuclideanGeometry.euclid3`: coordinate vector constructor `(x₁, x₂, x₃)` in
  `EuclideanSpace ℝ (Fin 3)`.
* `EuclideanGeometry.reflectHorizontalPlane`, `EuclideanGeometry.reflectZ`: isometric reflections
  across `{x | x 2 = h}` and `{x | x 2 = 0}`.
* `EuclideanGeometry.horizontalRigidEquiv`: horizontal planar rigid motion centering `(c₁, c₂)`
  and rotating the first two coordinates by angle `α`.
* `EuclideanGeometry.focalEllipsoid3D`: three-dimensional focal ellipsoid
  `{x | dist x F₁ + dist x F₂ = L}`.
* `EuclideanGeometry.prolateSpheroidal`: prolate spheroidal coordinate map with foci `(±D, 0, 0)`.
* `EuclideanGeometry.prolateRho`, `EuclideanGeometry.prolatePhi`: inverse radial-ellipsoidal and
  colatitude prolate coordinates via `Real.arcosh` and `Real.arccos`.

## Main results

* `EuclideanGeometry.ext_iff_three`, `EuclideanGeometry.inner_eq_three`,
  `EuclideanGeometry.norm_sq_eq_three`, `EuclideanGeometry.norm_eq_sqrt_three`,
  `EuclideanGeometry.dist_sq_eq_three`, `EuclideanGeometry.dist_eq_sqrt_three`: coordinatewise
  extensionality, inner product, norm, and distance formulas on `EuclideanSpace ℝ (Fin 3)`.
* `EuclideanGeometry.reflectHorizontalPlane_eq_self_iff`,
  `EuclideanGeometry.dist_reflectHorizontalPlane_of_two_eq`,
  `EuclideanGeometry.ne_reflectHorizontalPlane_of_lt`,
  `EuclideanGeometry.ne_reflectHorizontalPlane_of_gt`: fixed-plane characterization, distance
  invariance from mirror points, and open half-space separation for horizontal reflections.
* `EuclideanGeometry.horizontalRigidEquiv_reflectHorizontalPlane`,
  `EuclideanGeometry.exists_cos_sin_of_hypot_pos`, `EuclideanGeometry.exists_cos_sin_of_ne_zero`,
  `EuclideanGeometry.horizontalRigidEquiv_posFocus`,
  `EuclideanGeometry.horizontalRigidEquiv_negFocus`: reflection commutation and coplanar focus
  alignment onto `(±D, 0, 0)`.
* `EuclideanGeometry.mem_focalEllipsoid3D_isometryEquiv_iff`,
  `EuclideanGeometry.centralSymm_focalEllipsoid3D_iff_eq_midpoint`: isometric equivariance and
  midpoint characterization of central symmetry for non-degenerate focal ellipsoids.
* `EuclideanGeometry.dist_prolateSpheroidal_posFocus`,
  `EuclideanGeometry.dist_prolateSpheroidal_negFocus`,
  `EuclideanGeometry.dist_sum_prolateSpheroidal`, `EuclideanGeometry.dist_sub_prolateSpheroidal`,
  `EuclideanGeometry.prolateRho_prolateSpheroidal`,
  `EuclideanGeometry.prolatePhi_prolateSpheroidal`: closed-form focal distances and left-inverse
  identities.
* `EuclideanGeometry.two_mul_le_dist_sum_foci`,
  `EuclideanGeometry.two_mul_lt_dist_sum_foci_of_transverse`,
  `EuclideanGeometry.prolateRho_pos_iff`, `EuclideanGeometry.cosh_prolateRho`,
  `EuclideanGeometry.cos_prolatePhi`, `EuclideanGeometry.exists_prolateSpheroidal_eq`:
  interfocal distance bounds, inverse coordinate regularity, and global surjectivity outside the
  closed focal segment.
* `EuclideanGeometry.prolate_rho_phi_eq`, `EuclideanGeometry.prolate_theta_eq_or_two_pi_sub`,
  `EuclideanGeometry.prolateSpheroidal_eq_or_reflectZ`,
  `EuclideanGeometry.prolateSpheroidal_benchmark_witness`,
  `EuclideanGeometry.dist_sum_eq_two_mul_of_mem_focal_segment`,
  `EuclideanGeometry.prolateRho_eq_zero_of_mem_focal_segment`: coordinate recovery, horizontal
  mirror-uniqueness recovery, and benchmark and focal-segment boundary sharpness results.

## References

* Marcel Berger, *Geometry II*, Springer Berlin Heidelberg, 1987,
  doi:10.1007/978-3-540-93816-3.
* Daniel Andre, Venky P. Krishnan, Clifford Nolan, *Artefact Analysis of Multistatic
  Three-Dimensional SAR Imaging with Two Linear Trajectories*, arXiv:2503.11323 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open scoped InnerProductSpace

namespace EuclideanGeometry

/-! ### 1. Coordinate constructor and metric structure on `EuclideanSpace ℝ (Fin 3)` -/

section Euclid3

/-- Assemble a vector `(x₁, x₂, x₃)` in `EuclideanSpace ℝ (Fin 3)` with the standard `L²` norm. -/
@[expose]
noncomputable def euclid3 (x₁ x₂ x₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x₁, x₂, x₃]

/-- Definitional unfolding of `EuclideanGeometry.euclid3`. -/
theorem euclid3_def (x₁ x₂ x₃ : ℝ) : euclid3 x₁ x₂ x₃ = WithLp.toLp 2 ![x₁, x₂, x₃] := rfl

@[simp, grind =] theorem euclid3_apply_zero (x₁ x₂ x₃ : ℝ) : euclid3 x₁ x₂ x₃ 0 = x₁ := rfl

@[simp, grind =] theorem euclid3_apply_one (x₁ x₂ x₃ : ℝ) : euclid3 x₁ x₂ x₃ 1 = x₂ := rfl

@[simp, grind =] theorem euclid3_apply_two (x₁ x₂ x₃ : ℝ) : euclid3 x₁ x₂ x₃ 2 = x₃ := rfl

/-- Every vector in `EuclideanSpace ℝ (Fin 3)` reconstructs from its three coordinates. -/
@[simp, grind =]
theorem euclid3_eta (x : EuclideanSpace ℝ (Fin 3)) : euclid3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise equality characterization on `EuclideanSpace ℝ (Fin 3)`. -/
theorem ext_iff_three {x y : EuclideanSpace ℝ (Fin 3)} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
   fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩

@[simp, grind =]
theorem euclid3_eq_iff {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} :
    euclid3 x₁ x₂ x₃ = euclid3 y₁ y₂ y₃ ↔ x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ := by
  rw [ext_iff_three]; simp

@[simp, grind =]
theorem euclid3_zero : euclid3 0 0 0 = 0 := by rw [ext_iff_three]; simp

@[simp, grind =]
theorem euclid3_add (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    euclid3 x₁ x₂ x₃ + euclid3 y₁ y₂ y₃ = euclid3 (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) := by
  rw [ext_iff_three]; simp

@[simp, grind =]
theorem euclid3_sub (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    euclid3 x₁ x₂ x₃ - euclid3 y₁ y₂ y₃ = euclid3 (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) := by
  rw [ext_iff_three]; simp

@[simp, grind =]
theorem euclid3_neg (x₁ x₂ x₃ : ℝ) : -euclid3 x₁ x₂ x₃ = euclid3 (-x₁) (-x₂) (-x₃) := by
  rw [ext_iff_three]; simp

@[simp, grind =]
theorem euclid3_smul (c x₁ x₂ x₃ : ℝ) :
    c • euclid3 x₁ x₂ x₃ = euclid3 (c * x₁) (c * x₂) (c * x₃) := by
  rw [ext_iff_three]; simp

/-- Explicit three-term inner product formula on `EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_eq_three (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring

@[simp, grind =]
theorem inner_euclid3 (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    ⟪euclid3 x₁ x₂ x₃, euclid3 y₁ y₂ y₃⟫_ℝ = x₁ * y₁ + x₂ * y₂ + x₃ * y₃ := by
  rw [inner_eq_three]; simp

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 3)` as the sum of squared coordinates. -/
theorem norm_sq_eq_three (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_three]; ring

/-- Euclidean norm on `EuclideanSpace ℝ (Fin 3)` as a square root of squared coordinates. -/
theorem norm_eq_sqrt_three (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eq_three]

/-- Squared Euclidean distance on `EuclideanSpace ℝ (Fin 3)` in terms of coordinate differences. -/
theorem dist_sq_eq_three (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq_three]; simp

/-- Euclidean distance on `EuclideanSpace ℝ (Fin 3)` as a square root of squared coordinate
differences. -/
theorem dist_eq_sqrt_three (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
  rw [dist_eq_norm, norm_eq_sqrt_three]; simp

end Euclid3

/-! ### 2. Horizontal plane reflections (`IsometryEquiv`) -/

section HorizontalReflection

/-- Isometric reflection across the horizontal plane `{x | x 2 = h}` in `EuclideanSpace ℝ (Fin 3)`,
sending `(x₀, x₁, x₂)` to `(x₀, x₁, 2 * h - x₂)`. -/
@[expose]
noncomputable def reflectHorizontalPlane (h : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) where
  toFun x := euclid3 (x 0) (x 1) (2 * h - x 2)
  invFun x := euclid3 (x 0) (x 1) (2 * h - x 2)
  left_inv x := by
    rw [ext_iff_three]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, true_and]; ring
  right_inv x := by
    rw [ext_iff_three]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, true_and]; ring
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_sqrt_three, dist_eq_sqrt_three]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two]; congr 1; ring

/-- Isometric reflection across the horizontal coordinate plane `{x | x 2 = 0}` in
`EuclideanSpace ℝ (Fin 3)`, sending `(x₀, x₁, x₂)` to `(x₀, x₁, -x₂)`. -/
@[expose]
noncomputable def reflectZ : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
  reflectHorizontalPlane 0

/-- Definitional unfolding of `EuclideanGeometry.reflectHorizontalPlane`. -/
theorem reflectHorizontalPlane_def (h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    reflectHorizontalPlane h x = euclid3 (x 0) (x 1) (2 * h - x 2) := rfl

/-- Definitional unfolding of `EuclideanGeometry.reflectZ`. -/
theorem reflectZ_def : reflectZ = reflectHorizontalPlane 0 := rfl

@[simp, grind =] theorem reflectHorizontalPlane_apply_zero (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : reflectHorizontalPlane h x 0 = x 0 := rfl

@[simp, grind =] theorem reflectHorizontalPlane_apply_one (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : reflectHorizontalPlane h x 1 = x 1 := rfl

@[simp, grind =] theorem reflectHorizontalPlane_apply_two (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : reflectHorizontalPlane h x 2 = 2 * h - x 2 := rfl

@[simp, grind =] theorem reflectHorizontalPlane_symm (h : ℝ) :
    (reflectHorizontalPlane h).symm = reflectHorizontalPlane h := rfl

@[simp, grind =] theorem reflectHorizontalPlane_apply_apply (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    reflectHorizontalPlane h (reflectHorizontalPlane h x) = x :=
  (reflectHorizontalPlane h).symm_apply_apply x

@[simp, grind =] theorem reflectZ_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    reflectZ x 0 = x 0 := rfl

@[simp, grind =] theorem reflectZ_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    reflectZ x 1 = x 1 := rfl

@[simp, grind =] theorem reflectZ_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    reflectZ x 2 = -x 2 := by change 2 * 0 - x 2 = -x 2; ring

@[simp, grind =] theorem reflectZ_symm : reflectZ.symm = reflectZ := rfl

@[simp, grind =] theorem reflectZ_apply_apply (x : EuclideanSpace ℝ (Fin 3)) :
    reflectZ (reflectZ x) = x := reflectZ.symm_apply_apply x

@[simp, grind =] theorem reflectHorizontalPlane_euclid3 (h x₁ x₂ x₃ : ℝ) :
    reflectHorizontalPlane h (euclid3 x₁ x₂ x₃) = euclid3 x₁ x₂ (2 * h - x₃) := rfl

@[simp, grind =] theorem reflectZ_euclid3 (x₁ x₂ x₃ : ℝ) :
    reflectZ (euclid3 x₁ x₂ x₃) = euclid3 x₁ x₂ (-x₃) := by rw [ext_iff_three]; simp

/-- `reflectHorizontalPlane h` fixes `x` if and only if `x 2 = h`. -/
@[simp]
theorem reflectHorizontalPlane_eq_self_iff {h : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    reflectHorizontalPlane h x = x ↔ x 2 = h := by
  rw [ext_iff_three]
  simp only [reflectHorizontalPlane_apply_zero, reflectHorizontalPlane_apply_one,
    reflectHorizontalPlane_apply_two, true_and]
  constructor <;> intro hx <;> linarith

/-- `reflectZ` fixes `x` if and only if `x 2 = 0`. -/
@[simp]
theorem reflectZ_eq_self_iff {x : EuclideanSpace ℝ (Fin 3)} : reflectZ x = x ↔ x 2 = 0 := by
  rw [reflectZ_def, reflectHorizontalPlane_eq_self_iff]

/-- Every point `p` in `{z | z 2 = h}` is equidistant from `x` and `reflectHorizontalPlane h x`. -/
theorem dist_reflectHorizontalPlane_of_two_eq {h : ℝ} {x p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 = h) :
    dist (reflectHorizontalPlane h x) p = dist x p := by
  have hp' : reflectHorizontalPlane h p = p := reflectHorizontalPlane_eq_self_iff.mpr hp
  calc
    dist (reflectHorizontalPlane h x) p
      = dist (reflectHorizontalPlane h x) (reflectHorizontalPlane h p) := by rw [hp']
    _ = dist x p := (reflectHorizontalPlane h).dist_eq x p

/-- Every point `p` in `{z | z 2 = 0}` is equidistant from `x` and `reflectZ x`. -/
theorem dist_reflectZ_of_two_eq_zero {x p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) :
    dist (reflectZ x) p = dist x p :=
  dist_reflectHorizontalPlane_of_two_eq hp

/-- Two points strictly below `{z | z 2 = h}` satisfy `x ≠ reflectHorizontalPlane h y`. -/
theorem ne_reflectHorizontalPlane_of_lt {h : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 < h) (hy : y 2 < h) : x ≠ reflectHorizontalPlane h y := by
  intro hxy
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hxy
  simp only [reflectHorizontalPlane_apply_two] at h2; linarith

/-- Two points strictly above `{z | z 2 = h}` satisfy `x ≠ reflectHorizontalPlane h y`. -/
theorem ne_reflectHorizontalPlane_of_gt {h : ℝ} {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : h < x 2) (hy : h < y 2) : x ≠ reflectHorizontalPlane h y := by
  intro hxy
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hxy
  simp only [reflectHorizontalPlane_apply_two] at h2; linarith

/-- Two points in the open lower half-space `z 2 < 0` satisfy `x ≠ reflectZ y`. -/
theorem ne_reflectZ_of_neg {x y : EuclideanSpace ℝ (Fin 3)} (hx : x 2 < 0) (hy : y 2 < 0) :
    x ≠ reflectZ y := ne_reflectHorizontalPlane_of_lt hx hy

/-- Two points in the open upper half-space `0 < z 2` satisfy `x ≠ reflectZ y`. -/
theorem ne_reflectZ_of_pos {x y : EuclideanSpace ℝ (Fin 3)} (hx : 0 < x 2) (hy : 0 < y 2) :
    x ≠ reflectZ y := ne_reflectHorizontalPlane_of_gt hx hy

end HorizontalReflection

/-! ### 3. Horizontal planar rigid motions and 3D focal ellipsoids -/

section HorizontalRigidAndEllipsoid

/-- Horizontal planar rigid motion of `EuclideanSpace ℝ (Fin 3)` centering `(c₁, c₂)` at the origin
and rotating the first two coordinates by angle `α` while preserving the third coordinate. -/
@[expose]
noncomputable def horizontalRigidEquiv (c₁ c₂ α : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) where
  toFun x :=
    euclid3 (Real.cos α * (x 0 - c₁) - Real.sin α * (x 1 - c₂))
      (Real.sin α * (x 0 - c₁) + Real.cos α * (x 1 - c₂)) (x 2)
  invFun y :=
    euclid3 (c₁ + Real.cos α * y 0 + Real.sin α * y 1)
      (c₂ - Real.sin α * y 0 + Real.cos α * y 1) (y 2)
  left_inv x := by
    have hcs := Real.cos_sq_add_sin_sq α
    rw [ext_iff_three]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, and_true]
    exact ⟨by linear_combination (x 0 - c₁) * hcs, by linear_combination (x 1 - c₂) * hcs⟩
  right_inv y := by
    have hcs := Real.cos_sq_add_sin_sq α
    rw [ext_iff_three]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, and_true]
    exact ⟨by linear_combination y 0 * hcs, by linear_combination y 1 * hcs⟩
  isometry_toFun := by
    have hcs := Real.cos_sq_add_sin_sq α
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_sqrt_three, dist_eq_sqrt_three]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two]; congr 1
    linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * hcs

/-- Definitional unfolding of `EuclideanGeometry.horizontalRigidEquiv`. -/
theorem horizontalRigidEquiv_def (c₁ c₂ α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizontalRigidEquiv c₁ c₂ α x =
      euclid3 (Real.cos α * (x 0 - c₁) - Real.sin α * (x 1 - c₂))
        (Real.sin α * (x 0 - c₁) + Real.cos α * (x 1 - c₂)) (x 2) := rfl

/-- Definitional unfolding of `(EuclideanGeometry.horizontalRigidEquiv c₁ c₂ α).symm`. -/
theorem horizontalRigidEquiv_symm_def (c₁ c₂ α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (horizontalRigidEquiv c₁ c₂ α).symm y =
      euclid3 (c₁ + Real.cos α * y 0 + Real.sin α * y 1)
        (c₂ - Real.sin α * y 0 + Real.cos α * y 1) (y 2) := rfl

@[simp, grind =]
theorem horizontalRigidEquiv_apply_zero (c₁ c₂ α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizontalRigidEquiv c₁ c₂ α x 0 = Real.cos α * (x 0 - c₁) - Real.sin α * (x 1 - c₂) := rfl

@[simp, grind =]
theorem horizontalRigidEquiv_apply_one (c₁ c₂ α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizontalRigidEquiv c₁ c₂ α x 1 = Real.sin α * (x 0 - c₁) + Real.cos α * (x 1 - c₂) := rfl

@[simp, grind =]
theorem horizontalRigidEquiv_apply_two (c₁ c₂ α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizontalRigidEquiv c₁ c₂ α x 2 = x 2 := rfl

@[simp, grind =]
theorem horizontalRigidEquiv_symm_apply_zero (c₁ c₂ α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (horizontalRigidEquiv c₁ c₂ α).symm y 0 = c₁ + Real.cos α * y 0 + Real.sin α * y 1 := rfl

@[simp, grind =]
theorem horizontalRigidEquiv_symm_apply_one (c₁ c₂ α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (horizontalRigidEquiv c₁ c₂ α).symm y 1 = c₂ - Real.sin α * y 0 + Real.cos α * y 1 := rfl

@[simp, grind =]
theorem horizontalRigidEquiv_symm_apply_two (c₁ c₂ α : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (horizontalRigidEquiv c₁ c₂ α).symm y 2 = y 2 := rfl

/-- Every horizontal planar rigid motion commutes with reflection across `{x | x 2 = h}`. -/
theorem horizontalRigidEquiv_reflectHorizontalPlane (c₁ c₂ α h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    horizontalRigidEquiv c₁ c₂ α (reflectHorizontalPlane h x) =
      reflectHorizontalPlane h (horizontalRigidEquiv c₁ c₂ α x) := by
  rw [ext_iff_three]; simp

/-- Every horizontal planar rigid motion commutes with `reflectZ`. -/
theorem horizontalRigidEquiv_reflectZ (c₁ c₂ α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizontalRigidEquiv c₁ c₂ α (reflectZ x) = reflectZ (horizontalRigidEquiv c₁ c₂ α x) :=
  horizontalRigidEquiv_reflectHorizontalPlane c₁ c₂ α 0 x

private lemma exists_mem_Icc_cos_sin_of_hypot_pos {u₁ u₂ : ℝ} (hD : 0 < √(u₁ ^ 2 + u₂ ^ 2)) :
    ∃ α ∈ Icc 0 (2 * Real.pi),
      u₁ = √(u₁ ^ 2 + u₂ ^ 2) * Real.cos α ∧ u₂ = √(u₁ ^ 2 + u₂ ^ 2) * Real.sin α := by
  set D := √(u₁ ^ 2 + u₂ ^ 2)
  have hD_sq : D ^ 2 = u₁ ^ 2 + u₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hc_sq : (u₁ / D) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hD), hD_sq]; linarith [sq_nonneg u₂]
  have hc_bounds : -1 ≤ u₁ / D ∧ u₁ / D ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  set α₀ := Real.arccos (u₁ / D)
  have hα₀_nonneg : 0 ≤ α₀ := Real.arccos_nonneg _
  have hα₀_le : α₀ ≤ Real.pi := Real.arccos_le_pi _
  have hcos₀ : Real.cos α₀ = u₁ / D := Real.cos_arccos hc_bounds.1 hc_bounds.2
  have hsin₀ : Real.sin α₀ = |u₂| / D := by
    rw [Real.sin_arccos]
    have h1 : 1 - (u₁ / D) ^ 2 = (u₂ / D) ^ 2 := by field_simp [hD.ne']; linarith [hD_sq]
    rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hD]
  by_cases hu₂ : 0 ≤ u₂
  · refine ⟨α₀, ⟨hα₀_nonneg, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
    · rw [hcos₀, mul_div_cancel₀ _ hD.ne']
    · rw [hsin₀, abs_of_nonneg hu₂, mul_div_cancel₀ _ hD.ne']
  · push Not at hu₂
    refine ⟨2 * Real.pi - α₀, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, hcos₀, mul_div_cancel₀ _ hD.ne']
    · rw [Real.sin_two_pi_sub, hsin₀, abs_of_neg hu₂]; field_simp [hD.ne']

/-- Polar angle representation of any planar pair `(u₁, u₂)` with `0 < √(u₁ ^ 2 + u₂ ^ 2)`. -/
theorem exists_cos_sin_of_hypot_pos {u₁ u₂ : ℝ} (hD : 0 < √(u₁ ^ 2 + u₂ ^ 2)) :
    ∃ α : ℝ, u₁ = √(u₁ ^ 2 + u₂ ^ 2) * Real.cos α ∧
      u₂ = √(u₁ ^ 2 + u₂ ^ 2) * Real.sin α := by
  obtain ⟨α, -, h1, h2⟩ := exists_mem_Icc_cos_sin_of_hypot_pos hD
  exact ⟨α, h1, h2⟩

/-- Polar angle representation of any nonzero planar pair `(u₁, u₂)` (`u₁ ≠ 0 ∨ u₂ ≠ 0`). -/
theorem exists_cos_sin_of_ne_zero {u₁ u₂ : ℝ} (hu : u₁ ≠ 0 ∨ u₂ ≠ 0) :
    ∃ α : ℝ, u₁ = √(u₁ ^ 2 + u₂ ^ 2) * Real.cos α ∧
      u₂ = √(u₁ ^ 2 + u₂ ^ 2) * Real.sin α := by
  apply exists_cos_sin_of_hypot_pos
  apply Real.sqrt_pos.mpr
  rcases hu with h1 | h2 <;> positivity

/-- If `u₁ = D * cos α` and `u₂ = D * sin α`, then `horizontalRigidEquiv c₁ c₂ α` maps the positive
coplanar focus `(c₁ + u₁, c₂ - u₂, 0)` to `(D, 0, 0)`. -/
theorem horizontalRigidEquiv_posFocus {c₁ c₂ α D u₁ u₂ : ℝ}
    (hu₁ : u₁ = D * Real.cos α) (hu₂ : u₂ = D * Real.sin α) :
    horizontalRigidEquiv c₁ c₂ α (euclid3 (c₁ + u₁) (c₂ - u₂) 0) = euclid3 D 0 0 := by
  rw [ext_iff_three]
  simp only [horizontalRigidEquiv_apply_zero, horizontalRigidEquiv_apply_one,
    horizontalRigidEquiv_apply_two, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two,
    hu₁, hu₂, and_true]
  exact ⟨by linear_combination D * Real.cos_sq_add_sin_sq α, by ring⟩

/-- If `u₁ = D * cos α` and `u₂ = D * sin α`, then `horizontalRigidEquiv c₁ c₂ α` maps the negative
coplanar focus `(c₁ - u₁, c₂ + u₂, 0)` to `(-D, 0, 0)`. -/
theorem horizontalRigidEquiv_negFocus {c₁ c₂ α D u₁ u₂ : ℝ}
    (hu₁ : u₁ = D * Real.cos α) (hu₂ : u₂ = D * Real.sin α) :
    horizontalRigidEquiv c₁ c₂ α (euclid3 (c₁ - u₁) (c₂ + u₂) 0) = euclid3 (-D) 0 0 := by
  rw [ext_iff_three]
  simp only [horizontalRigidEquiv_apply_zero, horizontalRigidEquiv_apply_one,
    horizontalRigidEquiv_apply_two, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two,
    hu₁, hu₂, and_true]
  exact ⟨by linear_combination -D * Real.cos_sq_add_sin_sq α, by ring⟩

/-- The three-dimensional focal ellipsoid `{x | dist x F₁ + dist x F₂ = L}` with foci `F₁, F₂` and
major-axis distance sum `L`. -/
@[expose]
def focalEllipsoid3D (F₁ F₂ : EuclideanSpace ℝ (Fin 3)) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  { x | dist x F₁ + dist x F₂ = L }

/-- Definitional unfolding of `EuclideanGeometry.focalEllipsoid3D`. -/
theorem focalEllipsoid3D_def (F₁ F₂ : EuclideanSpace ℝ (Fin 3)) (L : ℝ) :
    focalEllipsoid3D F₁ F₂ L = { x | dist x F₁ + dist x F₂ = L } := rfl

@[simp, grind =]
theorem mem_focalEllipsoid3D_iff {F₁ F₂ : EuclideanSpace ℝ (Fin 3)} {L : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ focalEllipsoid3D F₁ F₂ L ↔ dist x F₁ + dist x F₂ = L := Iff.rfl

/-- Every isometric equivalence of `EuclideanSpace ℝ (Fin 3)` maps `focalEllipsoid3D F₁ F₂ L` to
`focalEllipsoid3D (e F₁) (e F₂) L`. -/
@[grind =]
theorem mem_focalEllipsoid3D_isometryEquiv_iff
    (e : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    {F₁ F₂ x : EuclideanSpace ℝ (Fin 3)} {L : ℝ} :
    e x ∈ focalEllipsoid3D (e F₁) (e F₂) L ↔ x ∈ focalEllipsoid3D F₁ F₂ L := by
  simp [e.dist_eq]

/-- A non-degenerate three-dimensional focal ellipsoid (`dist F₁ F₂ < L`) is centrally symmetric
about `m` (`x ↦ 2 • m - x`) if and only if `m` is the midpoint `midpoint ℝ F₁ F₂`. -/
theorem centralSymm_focalEllipsoid3D_iff_eq_midpoint
    {F₁ F₂ m : EuclideanSpace ℝ (Fin 3)} {L : ℝ} (hL : dist F₁ F₂ < L) :
    (∀ x ∈ focalEllipsoid3D F₁ F₂ L, (2 : ℝ) • m - x ∈ focalEllipsoid3D F₁ F₂ L) ↔
      m = midpoint ℝ F₁ F₂ := by
  -- Step 1: Establish central symmetry about the midpoint c = midpoint ℝ F₁ F₂.
  set c := midpoint ℝ F₁ F₂
  have h2c : (2 : ℝ) • c = F₁ + F₂ := by rw [two_smul]; exact midpoint_add_self ℝ F₁ F₂
  have hc_symm : ∀ x ∈ focalEllipsoid3D F₁ F₂ L, (2 : ℝ) • c - x ∈ focalEllipsoid3D F₁ F₂ L := by
    intro x hx
    rw [mem_focalEllipsoid3D_iff] at hx ⊢
    have h1 : (2 : ℝ) • c - x - F₁ = F₂ - x := by rw [h2c]; abel
    have h2 : (2 : ℝ) • c - x - F₂ = F₁ - x := by rw [h2c]; abel
    rw [dist_eq_norm, dist_eq_norm, h1, h2, norm_sub_rev F₂ x, norm_sub_rev F₁ x,
      ← dist_eq_norm, ← dist_eq_norm, add_comm]
    exact hx
  constructor
  · -- Step 2: Assuming m ≠ c, use the intermediate value theorem along c + t • (m - c) to hit L.
    intro hm
    by_contra hmc
    set v := m - c
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hmc)
    have hL_pos : 0 < L := lt_of_le_of_lt dist_nonneg hL
    let g : ℝ → ℝ := fun t ↦ dist (c + t • v) F₁ + dist (c + t • v) F₂
    have hg_cont : Continuous g := by fun_prop
    have hg0 : g 0 = dist F₁ F₂ := by
      simp only [g, zero_smul, add_zero, dist_eq_norm, c, midpoint_sub_left, midpoint_sub_right,
        norm_smul, Real.norm_eq_abs]
      norm_num [norm_sub_rev F₂ F₁]; linarith
    set t₁ := L / ‖v‖
    have ht₁_pos : 0 < t₁ := div_pos hL_pos hv_pos
    have hgt₁ : L ≤ g t₁ := by
      have hvec : (c + t₁ • v - F₁) + (c + t₁ • v - F₂) = (2 * t₁) • v := by
        calc
          (c + t₁ • v - F₁) + (c + t₁ • v - F₂)
            = (2 : ℝ) • c - (F₁ + F₂) + (t₁ + t₁) • v := by rw [two_smul, add_smul]; abel
          _ = (2 * t₁) • v := by rw [h2c, sub_self, zero_add, two_mul]
      have htri : ‖(2 * t₁) • v‖ ≤ g t₁ := by
        simp only [g, dist_eq_norm]; rw [← hvec]; exact norm_add_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc,
        div_mul_cancel₀ _ hv_pos.ne'] at htri
      linarith
    obtain ⟨s, hs_mem, hgs⟩ :=
      intermediate_value_Icc ht₁_pos.le hg_cont.continuousOn ⟨by linarith, hgt₁⟩
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs_mem.1 with rfl | hs_pos
      · linarith
      · exact hs_pos
    -- Step 3: Reflect about c and m to get g (s + 2) = L, contradicting convexity of dist.
    have hx'_mem : c - s • v ∈ focalEllipsoid3D F₁ F₂ L := by
      have hx'_eq : (2 : ℝ) • c - (c + s • v) = c - s • v := by rw [two_smul]; abel
      rw [← hx'_eq]; exact hc_symm _ hgs
    have hrefl_eq : (2 : ℝ) • m - (c - s • v) = c + (s + 2) • v := by
      have hm_eq : m = c + v := by simp [v]
      rw [hm_eq, smul_add, add_smul, two_smul, two_smul]; abel
    have hgs2 : g (s + 2) = L := by
      have := hm (c - s • v) hx'_mem
      rwa [hrefl_eq, mem_focalEllipsoid3D_iff] at this
    have hconv : ∀ F : EuclideanSpace ℝ (Fin 3),
        (s + 2) * dist (c + s • v) F ≤ s * dist (c + (s + 2) • v) F + 2 * dist c F := by
      intro F
      have hid : (s + 2) • (c + s • v - F) = s • (c + (s + 2) • v - F) + (2 : ℝ) • (c - F) := by
        ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; ring
      calc
        (s + 2) * dist (c + s • v) F
          = ‖(s + 2) • (c + s • v - F)‖ := by
              rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        _ = ‖s • (c + (s + 2) • v - F) + (2 : ℝ) • (c - F)‖ := by rw [hid]
        _ ≤ ‖s • (c + (s + 2) • v - F)‖ + ‖(2 : ℝ) • (c - F)‖ := norm_add_le _ _
        _ = s * dist (c + (s + 2) • v) F + 2 * dist c F := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hs_pos, abs_of_pos zero_lt_two, dist_eq_norm, dist_eq_norm]
    have hsum : (s + 2) * g s ≤ s * g (s + 2) + 2 * g 0 := by
      simp only [g, zero_smul, add_zero]; linarith [hconv F₁, hconv F₂]
    rw [hgs, hgs2, hg0] at hsum; linarith
  · rintro rfl; exact hc_symm

end HorizontalRigidAndEllipsoid

/-! ### 4. Prolate spheroidal coordinates and mirror-uniqueness recovery -/

section ProlateSpheroidal

/-- Classical prolate spheroidal coordinate parameterization in `EuclideanSpace ℝ (Fin 3)` with
foci at `(±D, 0, 0)`:
`(D * cosh ρ * cos φ, D * sinh ρ * sin φ * cos θ, D * sinh ρ * sin φ * sin θ)`. -/
@[expose]
noncomputable def prolateSpheroidal (D ρ φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  euclid3 (D * Real.cosh ρ * Real.cos φ)
    (D * Real.sinh ρ * Real.sin φ * Real.cos θ)
    (D * Real.sinh ρ * Real.sin φ * Real.sin θ)

/-- Definitional unfolding of `EuclideanGeometry.prolateSpheroidal`. -/
theorem prolateSpheroidal_def (D ρ φ θ : ℝ) :
    prolateSpheroidal D ρ φ θ =
      euclid3 (D * Real.cosh ρ * Real.cos φ)
        (D * Real.sinh ρ * Real.sin φ * Real.cos θ)
        (D * Real.sinh ρ * Real.sin φ * Real.sin θ) := rfl

@[simp, grind =]
theorem prolateSpheroidal_apply_zero (D ρ φ θ : ℝ) :
    prolateSpheroidal D ρ φ θ 0 = D * Real.cosh ρ * Real.cos φ := rfl

@[simp, grind =]
theorem prolateSpheroidal_apply_one (D ρ φ θ : ℝ) :
    prolateSpheroidal D ρ φ θ 1 = D * Real.sinh ρ * Real.sin φ * Real.cos θ := rfl

@[simp, grind =]
theorem prolateSpheroidal_apply_two (D ρ φ θ : ℝ) :
    prolateSpheroidal D ρ φ θ 2 = D * Real.sinh ρ * Real.sin φ * Real.sin θ := rfl

/-- Horizontal reflection `reflectZ` acts on `prolateSpheroidal` by sending `θ` to `2 * π - θ`. -/
theorem reflectZ_prolateSpheroidal (D ρ φ θ : ℝ) :
    reflectZ (prolateSpheroidal D ρ φ θ) = prolateSpheroidal D ρ φ (2 * Real.pi - θ) := by
  rw [ext_iff_three]; simp [Real.cos_two_pi_sub, Real.sin_two_pi_sub]

/-- Horizontal reflection `reflectZ` acts on `prolateSpheroidal` by negating `θ`. -/
theorem reflectZ_prolateSpheroidal_neg (D ρ φ θ : ℝ) :
    reflectZ (prolateSpheroidal D ρ φ θ) = prolateSpheroidal D ρ φ (-θ) := by
  rw [ext_iff_three]; simp

/-- Closed-form Euclidean distance from `prolateSpheroidal D ρ φ θ` to the positive focus
`euclid3 D 0 0` when `0 ≤ D` and `0 ≤ ρ`. -/
theorem dist_prolateSpheroidal_posFocus {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (φ θ : ℝ) :
    dist (prolateSpheroidal D ρ φ θ) (euclid3 D 0 0) = D * (Real.cosh ρ - Real.cos φ) := by
  have hcosh : 1 ≤ Real.cosh ρ := Real.coshPartialEquiv.map_source' hρ
  have hnonneg : 0 ≤ D * (Real.cosh ρ - Real.cos φ) :=
    mul_nonneg hD (by linarith [Real.cos_le_one φ])
  rw [dist_eq_sqrt_three]
  simp only [prolateSpheroidal_apply_zero, prolateSpheroidal_apply_one,
    prolateSpheroidal_apply_two, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two,
    sub_zero]
  have hsq :
      (D * Real.cosh ρ * Real.cos φ - D) ^ 2 +
        (D * Real.sinh ρ * Real.sin φ * Real.cos θ) ^ 2 +
        (D * Real.sinh ρ * Real.sin φ * Real.sin θ) ^ 2 =
      (D * (Real.cosh ρ - Real.cos φ)) ^ 2 := by
    linear_combination
      (D * Real.sinh ρ * Real.sin φ) ^ 2 * Real.cos_sq_add_sin_sq θ +
      D ^ 2 * Real.sinh ρ ^ 2 * Real.sin_sq_add_cos_sq φ -
      D ^ 2 * (1 - Real.cos φ ^ 2) * Real.cosh_sq_sub_sinh_sq ρ
  rw [hsq, Real.sqrt_sq hnonneg]

/-- Closed-form Euclidean distance from `prolateSpheroidal D ρ φ θ` to the negative focus
`euclid3 (-D) 0 0` when `0 ≤ D` and `0 ≤ ρ`. -/
theorem dist_prolateSpheroidal_negFocus {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (φ θ : ℝ) :
    dist (prolateSpheroidal D ρ φ θ) (euclid3 (-D) 0 0) = D * (Real.cosh ρ + Real.cos φ) := by
  have h_eq : dist (prolateSpheroidal D ρ φ θ) (euclid3 (-D) 0 0) =
      dist (prolateSpheroidal D ρ (Real.pi - φ) θ) (euclid3 D 0 0) := by
    rw [dist_eq_sqrt_three, dist_eq_sqrt_three]
    simp only [prolateSpheroidal_apply_zero, prolateSpheroidal_apply_one,
      prolateSpheroidal_apply_two, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two,
      Real.cos_pi_sub, Real.sin_pi_sub, sub_zero]
    congr 1; ring
  rw [h_eq, dist_prolateSpheroidal_posFocus hD hρ, Real.cos_pi_sub]; ring

/-- Sum of distances from `prolateSpheroidal D ρ φ θ` to `euclid3 (-D) 0 0` and `euclid3 D 0 0`
equals `2 * D * cosh ρ` for `0 ≤ D` and `0 ≤ ρ`. -/
theorem dist_sum_prolateSpheroidal {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (φ θ : ℝ) :
    dist (prolateSpheroidal D ρ φ θ) (euclid3 (-D) 0 0) +
      dist (prolateSpheroidal D ρ φ θ) (euclid3 D 0 0) = 2 * D * Real.cosh ρ := by
  rw [dist_prolateSpheroidal_negFocus hD hρ, dist_prolateSpheroidal_posFocus hD hρ]; ring

/-- Difference of distances from `prolateSpheroidal D ρ φ θ` to `euclid3 (-D) 0 0` and
`euclid3 D 0 0` equals `2 * D * cos φ` for `0 ≤ D` and `0 ≤ ρ`. -/
theorem dist_sub_prolateSpheroidal {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (φ θ : ℝ) :
    dist (prolateSpheroidal D ρ φ θ) (euclid3 (-D) 0 0) -
      dist (prolateSpheroidal D ρ φ θ) (euclid3 D 0 0) = 2 * D * Real.cos φ := by
  rw [dist_prolateSpheroidal_negFocus hD hρ, dist_prolateSpheroidal_posFocus hD hρ]; ring

/-- Inverse radial-ellipsoidal prolate coordinate
`arcosh ((dist x (-D, 0, 0) + dist x (D, 0, 0)) / (2 * D))`. -/
@[expose]
noncomputable def prolateRho (D : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcosh ((dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0)) / (2 * D))

/-- Inverse colatitude prolate coordinate
`arccos ((dist x (-D, 0, 0) - dist x (D, 0, 0)) / (2 * D))`. -/
@[expose]
noncomputable def prolatePhi (D : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos ((dist x (euclid3 (-D) 0 0) - dist x (euclid3 D 0 0)) / (2 * D))

/-- Definitional unfolding of `EuclideanGeometry.prolateRho`. -/
theorem prolateRho_def (D : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    prolateRho D x =
      Real.arcosh ((dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0)) / (2 * D)) := rfl

/-- Definitional unfolding of `EuclideanGeometry.prolatePhi`. -/
theorem prolatePhi_def (D : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    prolatePhi D x =
      Real.arccos ((dist x (euclid3 (-D) 0 0) - dist x (euclid3 D 0 0)) / (2 * D)) := rfl

private lemma dist_foci_eq_two_mul {D : ℝ} (hD : 0 ≤ D) :
    dist (euclid3 (-D) 0 0) (euclid3 D 0 0) = 2 * D := by
  rw [dist_eq_sqrt_three]
  simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, sub_self]
  have hsq : (-D - D) ^ 2 + 0 ^ 2 + 0 ^ 2 = (2 * D) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- For every `D : ℝ` and `x : EuclideanSpace ℝ (Fin 3)`, the sum of distances to `(-D, 0, 0)` and
`(D, 0, 0)` is at least `2 * D`. -/
theorem two_mul_le_dist_sum_foci (D : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    2 * D ≤ dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0) := by
  by_cases hD : 0 ≤ D
  · calc
      2 * D = dist (euclid3 (-D) 0 0) (euclid3 D 0 0) := (dist_foci_eq_two_mul hD).symm
      _ ≤ dist (euclid3 (-D) 0 0) x + dist x (euclid3 D 0 0) := dist_triangle _ _ _
      _ = dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0) := by rw [dist_comm]
  · linarith [show 0 ≤ dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0) from
      add_nonneg dist_nonneg dist_nonneg]

/-- Any point `x` off the first coordinate axis (`x 1 ≠ 0 ∨ x 2 ≠ 0`) strictly exceeds the
interfocal distance `2 * D` (`0 < D`). -/
theorem two_mul_lt_dist_sum_foci_of_transverse {D : ℝ} (hD : 0 < D)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 1 ≠ 0 ∨ x 2 ≠ 0) :
    2 * D < dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0) := by
  have htrans : 0 < x 1 ^ 2 + x 2 ^ 2 := by rcases hx with h1 | h2 <;> positivity
  set p := euclid3 (x 0) 0 0
  have hp_neg : dist p (euclid3 (-D) 0 0) < dist x (euclid3 (-D) 0 0) := by
    rw [dist_eq_sqrt_three, dist_eq_sqrt_three]
    simp only [p, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, sub_zero]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hp_pos : dist p (euclid3 D 0 0) < dist x (euclid3 D 0 0) := by
    rw [dist_eq_sqrt_three, dist_eq_sqrt_three]
    simp only [p, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, sub_zero]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hp_sum : 2 * D ≤ dist p (euclid3 (-D) 0 0) + dist p (euclid3 D 0 0) := by
    rw [← dist_foci_eq_two_mul hD.le, dist_comm p]; exact dist_triangle _ _ _
  linarith

private lemma one_le_dist_sum_div_two_mul {D : ℝ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 3)) :
    1 ≤ (dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0)) / (2 * D) :=
  (one_le_div (by positivity)).mpr (two_mul_le_dist_sum_foci D x)

private lemma dist_sub_div_two_mul_mem_Icc {D : ℝ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 3)) :
    (dist x (euclid3 (-D) 0 0) - dist x (euclid3 D 0 0)) / (2 * D) ∈ Icc (-1 : ℝ) 1 := by
  have h2D : 0 < 2 * D := by positivity
  have habs : |dist x (euclid3 (-D) 0 0) - dist x (euclid3 D 0 0)| ≤ 2 * D := by
    rw [← dist_foci_eq_two_mul hD.le, dist_comm x (euclid3 (-D) 0 0), dist_comm x (euclid3 D 0 0)]
    exact abs_dist_sub_le (euclid3 (-D) 0 0) (euclid3 D 0 0) x
  rw [mem_Icc, ← abs_le, abs_div, abs_of_pos h2D]
  exact (div_le_one h2D).mpr habs

/-- For `0 < D`, the radial-ellipsoidal coordinate `prolateRho D x` is nonnegative. -/
theorem prolateRho_nonneg {D : ℝ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ prolateRho D x :=
  Real.arcosh_nonneg (one_le_dist_sum_div_two_mul hD x)

/-- For `0 < D`, `prolateRho D x` is strictly positive if and only if `x` lies strictly outside the
closed interfocal segment (`2 * D < dist x (-D, 0, 0) + dist x (D, 0, 0)`). -/
theorem prolateRho_pos_iff {D : ℝ} (hD : 0 < D) {x : EuclideanSpace ℝ (Fin 3)} :
    0 < prolateRho D x ↔ 2 * D < dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0) := by
  have h2D : 0 < 2 * D := by positivity
  have hq : 1 ≤ (dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0)) / (2 * D) :=
    one_le_dist_sum_div_two_mul hD x
  rw [prolateRho_def]
  constructor
  · intro hpos
    have hlt : 1 < (dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0)) / (2 * D) := by
      rcases eq_or_lt_of_le hq with heq | hlt
      · rw [← heq, Real.arcosh_zero] at hpos; exact False.elim (lt_irrefl 0 hpos)
      · exact hlt
    exact (one_lt_div h2D).mp hlt
  · exact fun hlt ↦ Real.arcosh_pos ((one_lt_div h2D).mpr hlt)

/-- For `0 < D`, `cosh (prolateRho D x)` recovers the normalized focal distance sum. -/
theorem cosh_prolateRho {D : ℝ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 3)) :
    Real.cosh (prolateRho D x) =
      (dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0)) / (2 * D) :=
  Real.cosh_arcosh (one_le_dist_sum_div_two_mul hD x)

/-- For `0 < D`, `cos (prolatePhi D x)` recovers the normalized focal distance difference. -/
theorem cos_prolatePhi {D : ℝ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 3)) :
    Real.cos (prolatePhi D x) =
      (dist x (euclid3 (-D) 0 0) - dist x (euclid3 D 0 0)) / (2 * D) :=
  Real.cos_arccos (dist_sub_div_two_mul_mem_Icc hD x).1 (dist_sub_div_two_mul_mem_Icc hD x).2

/-- For `0 < D`, the colatitude coordinate `prolatePhi D x` lies in `[0, π]`. -/
theorem prolatePhi_mem_Icc {D : ℝ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 3)) :
    prolatePhi D x ∈ Icc 0 Real.pi :=
  Real.cosPartialEquiv.map_target' (dist_sub_div_two_mul_mem_Icc hD x)

@[simp, grind =]
theorem prolateRho_reflectZ (D : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    prolateRho D (reflectZ x) = prolateRho D x := by
  simp only [prolateRho_def, dist_reflectZ_of_two_eq_zero (euclid3_apply_two _ _ _)]

@[simp, grind =]
theorem prolatePhi_reflectZ (D : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    prolatePhi D (reflectZ x) = prolatePhi D x := by
  simp only [prolatePhi_def, dist_reflectZ_of_two_eq_zero (euclid3_apply_two _ _ _)]

/-- Left-inverse identity for `prolateRho` on `ρ ≥ 0` when `0 < D`. -/
theorem prolateRho_prolateSpheroidal {D ρ : ℝ} (hD : 0 < D) (hρ : 0 ≤ ρ) (φ θ : ℝ) :
    prolateRho D (prolateSpheroidal D ρ φ θ) = ρ := by
  rw [prolateRho_def, dist_sum_prolateSpheroidal hD.le hρ,
    mul_div_cancel_left₀ _ (by positivity), Real.arcosh_cosh hρ]

/-- Left-inverse identity for `prolatePhi` on `ρ ≥ 0` and `φ ∈ [0, π]` when `0 < D`. -/
theorem prolatePhi_prolateSpheroidal {D ρ φ : ℝ} (hD : 0 < D) (hρ : 0 ≤ ρ)
    (hφ : φ ∈ Icc 0 Real.pi) (θ : ℝ) :
    prolatePhi D (prolateSpheroidal D ρ φ θ) = φ := by
  rw [prolatePhi_def, dist_sub_prolateSpheroidal hD.le hρ,
    mul_div_cancel_left₀ _ (by positivity), Real.arccos_cos hφ.1 hφ.2]

/-- Global surjectivity of prolate spheroidal coordinates outside the closed focal segment: for
`0 < D` and any `x` with `2 * D < dist x (-D, 0, 0) + dist x (D, 0, 0)`, there exists an azimuth
`θ ∈ [0, 2 * π]` such that `prolateSpheroidal D (prolateRho D x) (prolatePhi D x) θ = x`. -/
theorem exists_prolateSpheroidal_eq {D : ℝ} (hD : 0 < D) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 2 * D < dist x (euclid3 (-D) 0 0) + dist x (euclid3 D 0 0)) :
    ∃ θ ∈ Icc 0 (2 * Real.pi),
      prolateSpheroidal D (prolateRho D x) (prolatePhi D x) θ = x := by
  -- Step 1: Recover focal distance sum, difference, and first coordinate x 0.
  set ρ := prolateRho D x
  set φ := prolatePhi D x
  set r₁ := dist x (euclid3 D 0 0)
  set r₂ := dist x (euclid3 (-D) 0 0)
  have hρ_pos : 0 < ρ := (prolateRho_pos_iff hD).mpr hx
  have hsinh_pos : 0 < Real.sinh ρ := Real.sinh_pos_iff.mpr hρ_pos
  have hsin_nonneg : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc (prolatePhi_mem_Icc hD x)
  have hsum : r₂ + r₁ = 2 * D * Real.cosh ρ := by
    have hc := cosh_prolateRho hD x
    change Real.cosh ρ = (r₂ + r₁) / (2 * D) at hc; field_simp [hD.ne'] at hc; linarith
  have hdiff : r₂ - r₁ = 2 * D * Real.cos φ := by
    have hc := cos_prolatePhi hD x
    change Real.cos φ = (r₂ - r₁) / (2 * D) at hc; field_simp [hD.ne'] at hc; linarith
  have hr₁_eq : r₁ = D * (Real.cosh ρ - Real.cos φ) := by linarith
  have hr₁_sq : r₁ ^ 2 = (x 0 - D) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp only [r₁, dist_sq_eq_three, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two,
      sub_zero]
  have hr₂_sq : r₂ ^ 2 = (x 0 + D) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp only [r₂, dist_sq_eq_three, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two,
      sub_zero]; ring
  have hx0 : x 0 = D * Real.cosh ρ * Real.cos φ := by
    have h1 : 4 * D * x 0 = r₂ ^ 2 - r₁ ^ 2 := by linarith
    have h2 : r₂ ^ 2 - r₁ ^ 2 = (r₂ + r₁) * (r₂ - r₁) := by ring
    rw [h2, hsum, hdiff] at h1
    exact mul_left_cancel₀ (by positivity : 4 * D ≠ 0) (by linarith)
  -- Step 2: Express the transverse radius √(x 1 ^ 2 + x 2 ^ 2) as D * sinh ρ * sin φ.
  set R := D * Real.sinh ρ * Real.sin φ
  have hR_nonneg : 0 ≤ R := by positivity
  have hx12_sq : x 1 ^ 2 + x 2 ^ 2 = R ^ 2 := by
    have hpoly : x 1 ^ 2 + x 2 ^ 2 = r₁ ^ 2 - (x 0 - D) ^ 2 := by linarith [hr₁_sq]
    rw [hpoly, hr₁_eq, hx0]; dsimp only [R]
    linear_combination
      D ^ 2 * (1 - Real.cos φ ^ 2) * Real.cosh_sq_sub_sinh_sq ρ -
      D ^ 2 * Real.sinh ρ ^ 2 * Real.sin_sq_add_cos_sq φ
  have hsqrt : √(x 1 ^ 2 + x 2 ^ 2) = R := by rw [hx12_sq, Real.sqrt_sq hR_nonneg]
  -- Step 3: Recover the azimuth θ ∈ [0, 2 * π] in the axial (R = 0) and transverse (R > 0) cases.
  rcases eq_or_lt_of_le hR_nonneg with hR_zero | hR_pos
  · have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), hx12_sq, hR_zero]
    have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), hx12_sq, hR_zero]
    refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    rw [ext_iff_three]
    simp only [prolateSpheroidal_apply_zero, prolateSpheroidal_apply_one,
      prolateSpheroidal_apply_two, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    exact ⟨hx0.symm, by simp [R, ← hR_zero, hx1], hx2.symm⟩
  · obtain ⟨θ, hθ_mem, hθ1, hθ2⟩ :=
      exists_mem_Icc_cos_sin_of_hypot_pos (by rwa [hsqrt] : 0 < √(x 1 ^ 2 + x 2 ^ 2))
    rw [hsqrt] at hθ1 hθ2
    exact ⟨θ, hθ_mem, ext_iff_three.mpr ⟨hx0.symm, hθ1.symm, hθ2.symm⟩⟩

/-- Injectivity of `(ρ, φ) ↦ (cosh ρ, cos φ)` on the canonical prolate domain `ρ ≥ 0` and
`φ ∈ [0, π]`. -/
theorem prolate_rho_phi_eq {ρ ρ' φ φ' : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (hφ : φ ∈ Icc 0 Real.pi) (hφ' : φ' ∈ Icc 0 Real.pi)
    (hcosh : Real.cosh ρ = Real.cosh ρ') (hcos : Real.cos φ = Real.cos φ') :
    ρ = ρ' ∧ φ = φ' :=
  ⟨Real.cosh_injOn hρ hρ' hcosh, Real.injOn_cos hφ hφ' hcos⟩

/-- Away from the polar axis (`φ ∈ (0, π)`), equality of `sin φ * cos θ` on `[0, 2 * π]` determines
the azimuth up to `θ' = 2 * π - θ`. -/
theorem prolate_theta_eq_or_two_pi_sub {φ θ θ' : ℝ} (hφ : φ ∈ Ioo 0 Real.pi)
    (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hθ' : θ' ∈ Icc 0 (2 * Real.pi))
    (h : Real.sin φ * Real.cos θ = Real.sin φ * Real.cos θ') :
    θ = θ' ∨ θ' = 2 * Real.pi - θ := by
  have hcos : Real.cos θ = Real.cos θ' :=
    mul_left_cancel₀ (Real.sin_pos_of_mem_Ioo hφ).ne' h
  rcases le_total θ Real.pi with hθ_le | hθ_ge <;>
    rcases le_total θ' Real.pi with hθ'_le | hθ'_ge
  · exact Or.inl (Real.injOn_cos ⟨hθ.1, hθ_le⟩ ⟨hθ'.1, hθ'_le⟩ hcos)
  · right
    have heq : θ = 2 * Real.pi - θ' := Real.injOn_cos ⟨hθ.1, hθ_le⟩
      ⟨by linarith [hθ'.2], by linarith⟩ (by rw [Real.cos_two_pi_sub, hcos])
    linarith
  · right
    have heq : 2 * Real.pi - θ = θ' := Real.injOn_cos ⟨by linarith [hθ.2], by linarith⟩
      ⟨hθ'.1, hθ'_le⟩ (by rw [Real.cos_two_pi_sub, hcos])
    linarith
  · left
    have heq : 2 * Real.pi - θ = 2 * Real.pi - θ' := Real.injOn_cos
      ⟨by linarith [hθ.2], by linarith⟩ ⟨by linarith [hθ'.2], by linarith⟩
      (by rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos])
    linarith

/-- Global horizontal mirror-uniqueness recovery for prolate spheroidal coordinates: for all
`ρ, ρ' ≥ 0`, all `φ, φ' ∈ [0, π]` (including the poles `0` and `π`), and all `θ, θ' : ℝ`, matching
`cosh ρ`, `cos φ`, and `sin φ * cos θ` implies that the two points in `EuclideanSpace ℝ (Fin 3)`
either coincide or are `reflectZ` mirror images across `{z | z 2 = 0}`. -/
theorem prolateSpheroidal_eq_or_reflectZ {D ρ ρ' φ φ' θ θ' : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (hφ : φ ∈ Icc 0 Real.pi) (hφ' : φ' ∈ Icc 0 Real.pi)
    (hcosh : Real.cosh ρ = Real.cosh ρ') (hcos : Real.cos φ = Real.cos φ')
    (hsin_cos : Real.sin φ * Real.cos θ = Real.sin φ' * Real.cos θ') :
    prolateSpheroidal D ρ φ θ = prolateSpheroidal D ρ' φ' θ' ∨
      prolateSpheroidal D ρ φ θ = reflectZ (prolateSpheroidal D ρ' φ' θ') := by
  obtain ⟨rfl, rfl⟩ := prolate_rho_phi_eq hρ hρ' hφ hφ' hcosh hcos
  have hsq :
      (D * Real.sinh ρ * Real.sin φ * Real.sin θ) ^ 2 =
        (D * Real.sinh ρ * Real.sin φ * Real.sin θ') ^ 2 := by
    have hsc_sq : (Real.sin φ * Real.cos θ) ^ 2 = (Real.sin φ * Real.cos θ') ^ 2 :=
      congrArg (· ^ 2) hsin_cos
    linear_combination
      (D * Real.sinh ρ * Real.sin φ) ^ 2 * Real.sin_sq_add_cos_sq θ -
      (D * Real.sinh ρ * Real.sin φ) ^ 2 * Real.sin_sq_add_cos_sq θ' -
      (D * Real.sinh ρ) ^ 2 * hsc_sq
  have hcoord1 :
      D * Real.sinh ρ * Real.sin φ * Real.cos θ =
        D * Real.sinh ρ * Real.sin φ * Real.cos θ' := by
    calc
      D * Real.sinh ρ * Real.sin φ * Real.cos θ
        = D * Real.sinh ρ * (Real.sin φ * Real.cos θ) := by ring
      _ = D * Real.sinh ρ * (Real.sin φ * Real.cos θ') := by rw [hsin_cos]
      _ = D * Real.sinh ρ * Real.sin φ * Real.cos θ' := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h2_eq | h2_neg
  · exact Or.inl (ext_iff_three.mpr ⟨rfl, hcoord1, h2_eq⟩)
  · right
    rw [ext_iff_three]
    simp only [prolateSpheroidal_apply_zero, prolateSpheroidal_apply_one,
      prolateSpheroidal_apply_two, reflectZ_apply_zero, reflectZ_apply_one, reflectZ_apply_two,
      true_and]
    exact ⟨hcoord1, h2_neg⟩

/-! ### 5. Non-vacuity and focal-segment sharpness witnesses -/

/-- Non-degenerate benchmark witness at `D = 1`: the point
`p = prolateSpheroidal 1 (arcosh 2) (π / 3) (π / 6) = (1, 3 * √3 / 4, 3 / 4)` lies on
`focalEllipsoid3D (-1, 0, 0) (1, 0, 0) 4` with `prolateRho 1 p = arcosh 2`,
`prolatePhi 1 p = π / 3`, and its `reflectZ` mirror image is distinct yet also lies on the same
focal ellipsoid. -/
theorem prolateSpheroidal_benchmark_witness :
    let p := euclid3 1 (3 * √3 / 4) (3 / 4)
    prolateSpheroidal 1 (Real.arcosh 2) (Real.pi / 3) (Real.pi / 6) = p ∧
      p ∈ focalEllipsoid3D (euclid3 (-1) 0 0) (euclid3 1 0 0) 4 ∧
      prolateRho 1 p = Real.arcosh 2 ∧
      prolatePhi 1 p = Real.pi / 3 ∧
      reflectZ p ≠ p ∧
      reflectZ p ∈ focalEllipsoid3D (euclid3 (-1) 0 0) (euclid3 1 0 0) 4 := by
  dsimp only
  set p := euclid3 1 (3 * √3 / 4) (3 / 4)
  have hcosh : Real.cosh (Real.arcosh 2) = 2 := Real.cosh_arcosh (by norm_num)
  have hsinh : Real.sinh (Real.arcosh 2) = √3 := by rw [Real.sinh_arcosh (by norm_num)]; norm_num
  have hρ_nonneg : 0 ≤ Real.arcosh 2 := Real.arcosh_nonneg (by norm_num)
  have hφ_mem : Real.pi / 3 ∈ Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp_eq : prolateSpheroidal 1 (Real.arcosh 2) (Real.pi / 3) (Real.pi / 6) = p := by
    rw [ext_iff_three]
    simp only [p, prolateSpheroidal_apply_zero, prolateSpheroidal_apply_one,
      prolateSpheroidal_apply_two, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two,
      hcosh, hsinh, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_six,
      Real.sin_pi_div_six]
    exact ⟨by ring, by linear_combination (√3 / 4) * h3, by linear_combination (1 : ℝ) / 4 * h3⟩
  have hp_ell : p ∈ focalEllipsoid3D (euclid3 (-1) 0 0) (euclid3 1 0 0) 4 := by
    rw [← hp_eq, mem_focalEllipsoid3D_iff, dist_sum_prolateSpheroidal (by norm_num) hρ_nonneg,
      hcosh]; norm_num
  have hrefl_ne : reflectZ p ≠ p := by
    rw [ne_eq, reflectZ_eq_self_iff]; simp only [p, euclid3_apply_two]; norm_num
  have hrefl_ell : reflectZ p ∈ focalEllipsoid3D (euclid3 (-1) 0 0) (euclid3 1 0 0) 4 := by
    rw [mem_focalEllipsoid3D_iff,
      dist_reflectZ_of_two_eq_zero (euclid3_apply_two (-1) 0 0),
      dist_reflectZ_of_two_eq_zero (euclid3_apply_two 1 0 0)]
    exact hp_ell
  refine ⟨hp_eq, hp_ell, ?_, ?_, hrefl_ne, hrefl_ell⟩
  · rw [← hp_eq]; exact prolateRho_prolateSpheroidal zero_lt_one hρ_nonneg _ _
  · rw [← hp_eq]; exact prolatePhi_prolateSpheroidal zero_lt_one hρ_nonneg hφ_mem _

/-- Boundary sharpness along the closed interfocal segment: for `0 ≤ D` and `t ∈ [-D, D]`, the
point `euclid3 t 0 0` satisfies `dist (t, 0, 0) (-D, 0, 0) + dist (t, 0, 0) (D, 0, 0) = 2 * D`. -/
theorem dist_sum_eq_two_mul_of_mem_focal_segment {D t : ℝ} (hD : 0 ≤ D) (ht : t ∈ Icc (-D) D) :
    dist (euclid3 t 0 0) (euclid3 (-D) 0 0) + dist (euclid3 t 0 0) (euclid3 D 0 0) = 2 * D := by
  have hd1 : dist (euclid3 t 0 0) (euclid3 (-D) 0 0) = t + D := by
    rw [dist_eq_sqrt_three]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, sub_self]
    have hsq : (t - -D) ^ 2 + 0 ^ 2 + 0 ^ 2 = (t + D) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith [ht.1])]
  have hd2 : dist (euclid3 t 0 0) (euclid3 D 0 0) = D - t := by
    rw [dist_eq_sqrt_three]
    simp only [euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, sub_self]
    have hsq : (t - D) ^ 2 + 0 ^ 2 + 0 ^ 2 = (D - t) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith [ht.2])]
  calc
    dist (euclid3 t 0 0) (euclid3 (-D) 0 0) + dist (euclid3 t 0 0) (euclid3 D 0 0)
      = (t + D) + (D - t) := by rw [hd1, hd2]
    _ = dist (euclid3 (-D) 0 0) (euclid3 D 0 0) := by rw [dist_foci_eq_two_mul hD]; ring
    _ = 2 * D := dist_foci_eq_two_mul hD

/-- Along the closed interfocal segment (`t ∈ [-D, D]` with `0 < D`), the radial-ellipsoidal
coordinate vanishes: `prolateRho D (euclid3 t 0 0) = 0`. -/
theorem prolateRho_eq_zero_of_mem_focal_segment {D t : ℝ} (hD : 0 < D) (ht : t ∈ Icc (-D) D) :
    prolateRho D (euclid3 t 0 0) = 0 := by
  rw [prolateRho_def, dist_sum_eq_two_mul_of_mem_focal_segment hD.le ht,
    div_self (by positivity), Real.arcosh_zero]

/-- At `ρ = 0`, `prolateSpheroidal D 0 φ θ` collapses onto the focal segment `(D * cos φ, 0, 0)`
independently of the azimuth `θ`. -/
@[simp, grind =]
theorem prolateSpheroidal_zero_rho (D φ θ : ℝ) :
    prolateSpheroidal D 0 φ θ = euclid3 (D * Real.cos φ) 0 0 := by
  rw [ext_iff_three]; simp

end ProlateSpheroidal

end EuclideanGeometry
