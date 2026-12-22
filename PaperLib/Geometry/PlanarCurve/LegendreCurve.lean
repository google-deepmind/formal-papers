/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Legendre Curves in the Unit Tangent Bundle over the Euclidean Plane

Differential geometry of smooth Legendre curves `(γ, ν) : I → ℝ² × S¹` in the unit tangent
bundle `STℝ²` over the oriented Euclidean plane `EuclideanSpace ℝ (Fin 2)` (Fukunaga and
Takahashi, *J. Geom.* 104 (2013), 297–307; Nakatsuyama and Takahashi, *Bull. Braz. Math. Soc.
(N.S.)* 55 (2024), Paper No. 35):

1. **Planar quarter-turn and rotation isometries**: counterclockwise `π / 2` rotation
   `Geometry.rot90` and angle-`θ` proper rotation `Geometry.rotAngle θ` on
   `EuclideanSpace ℝ (Fin 2)`, orthonormal frame decomposition
   `w = ⟪w, u⟫ u + ⟪w, rot90 u⟫ rot90 u`, and differentiation rules.
2. **Legendre curves, moving normal, and Legendre curvatures**: `Geometry.IsLegendreCurveOn`,
   moving normal `Geometry.legendreMovingNormal ν t = rot90 (ν t)`, and the pair of Legendre
   curvatures `(ℓ, β)` (`Geometry.legendreCurvatureLOn`, `Geometry.legendreCurvatureBetaOn`,
   and open-domain versions `Geometry.legendreCurvatureL`, `Geometry.legendreCurvatureBeta`).
3. **Frenet-type equations and smoothness**: on any nontrivial convex interval `I ⊆ ℝ`,
   `ν' = ℓ • μ`, `μ' = -ℓ • ν`, and `γ' = β • μ`, with `ℓ, β ∈ C^∞(I)`.
4. **Legendre immersions, frontals, and wave fronts**: `Geometry.IsLegendreImmersionOn`,
   `Geometry.IsFrontalOn`, and `Geometry.IsFrontOn`, characterizing Legendre immersions by
   `(ℓ(t), β(t)) ≠ (0, 0)` and singular points of `γ` by `β(t) = 0`.
5. **Fundamental Existence and Uniqueness Theorems**: explicit integral realization of any
   smooth pair `(ℓ, β)` on a nontrivial convex interval
   (`Geometry.exists_isLegendreCurveOn_of_contDiffOn`) and classification up to constant proper
   Euclidean rigid motions (`Geometry.IsLegendreCongruentOn`,
   `Geometry.isLegendreCongruentOn_iff_curvature_eq`).
6. **Transformation laws**: parameter changes (`IsLegendreCurveOn.comp`), normal reversal and curve
   negation (`IsLegendreCurveOn.neg_normal`, `IsLegendreCurveOn.neg_curve`), target local
   diffeomorphisms (`IsLegendreCurveOn.comp_target_diffeomorph`), invertible linear maps
   (`IsLegendreCurveOn.comp_linear`), and coordinate reflection (`IsLegendreCurveOn.swap_coords`).
7. **Closed Legendre curves and examples**: `Geometry.IsClosedLegendreCurve`,
   unit circle examples with outward and inward normals, an involute wave front with a cusp
   singularity, and a non-orthogonal non-example.

## Main declarations

* `Geometry.rot90`, `Geometry.rot90_def`, `Geometry.rot90_apply_zero`, `Geometry.rot90_apply_one`,
  `Geometry.rot90_rot90`, `Geometry.inner_rot90_self`, `Geometry.inner_self_rot90`,
  `Geometry.inner_rot90_rot90`, `Geometry.rot90_orthonormal_frame`,
  `Geometry.eq_inner_smul_add_rot90`, `Geometry.hasDerivAt_rot90`,
  `Geometry.hasDerivWithinAt_rot90`, `Geometry.deriv_rot90`, `Geometry.derivWithin_rot90`,
  `Geometry.contDiffOn_rot90`.
* `Geometry.rotAngle`, `Geometry.rotAngle_def`, `Geometry.rotAngle_apply_zero`,
  `Geometry.rotAngle_apply_one`, `Geometry.rotAngle_zero`, `Geometry.rotAngle_add`,
  `Geometry.rotAngle_symm`, `Geometry.rotAngle_comm_rot90`.
* `Geometry.IsLegendreCurveOn`, `Geometry.isLegendreCurveOn_def`,
  `Geometry.IsLegendreCurveOn.mono`, `Geometry.IsLegendreCurveOn.deriv_inner_normal_eq_zero`.
* `Geometry.legendreMovingNormal`, `Geometry.legendreCurvatureLOn`,
  `Geometry.legendreCurvatureBetaOn`, `Geometry.legendreCurvatureL`,
  `Geometry.legendreCurvatureBeta`.
* `Geometry.IsLegendreCurveOn.derivWithin_normal_eq`,
  `Geometry.IsLegendreCurveOn.derivWithin_movingNormal_eq`,
  `Geometry.IsLegendreCurveOn.derivWithin_curve_eq`,
  `Geometry.IsLegendreCurveOn.contDiffOn_legendreCurvatureLOn`,
  `Geometry.IsLegendreCurveOn.contDiffOn_legendreCurvatureBetaOn`.
* `Geometry.IsLegendreImmersionOn`, `Geometry.IsFrontalOn`, `Geometry.IsFrontOn`,
  `Geometry.IsLegendreCurveOn.isLegendreImmersionOn_iff`,
  `Geometry.IsLegendreCurveOn.derivWithin_curve_eq_zero_iff`.
* `Geometry.exists_isLegendreCurveOn_of_contDiffOn`, `Geometry.IsLegendreCongruentOn`,
  `Geometry.isLegendreCongruentOn_iff_curvature_eq`.
* `Geometry.IsLegendreCurveOn.comp`, `Geometry.IsLegendreCurveOn.neg_normal`,
  `Geometry.IsLegendreCurveOn.neg_curve`, `Geometry.IsLegendreCurveOn.comp_target_diffeomorph`,
  `Geometry.IsLegendreCurveOn.comp_linear`, `Geometry.IsLegendreCurveOn.swap_coords`.
* `Geometry.IsClosedLegendreCurve`.

## References

* Nozomi Nakatsuyama, Masatomo Takahashi, Minoru Yamamoto, *Curvature equivalence for Legendre
  curves in the unit tangent bundle over Euclidean plane*, arXiv:2604.07898 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral RealInnerProductSpace

namespace Geometry

/-! ### Section 1: Planar Quarter-Turn and Proper Rotation Isometries -/

private lemma uniqueDiffWithinAt_of_convex_nontrivial {I : Set ℝ} (hI : Convex ℝ I)
    (hInt : I.Nontrivial) {t : ℝ} (ht : t ∈ I) : UniqueDiffWithinAt ℝ I t := by
  obtain ⟨y, hy, hne⟩ := hInt.exists_ne t
  rcases lt_or_gt_of_ne hne with hyt | hty
  · exact (uniqueDiffOn_Icc hyt t ⟨hyt.le, le_rfl⟩).mono (hI.ordConnected.out hy ht)
  · exact (uniqueDiffOn_Icc hty t ⟨le_rfl, hty.le⟩).mono (hI.ordConnected.out ht hy)

private lemma uniqueDiffOn_of_convex_nontrivial {I : Set ℝ} (hI : Convex ℝ I)
    (hInt : I.Nontrivial) : UniqueDiffOn ℝ I :=
  fun _ ht ↦ uniqueDiffWithinAt_of_convex_nontrivial hI hInt ht

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma fin2_ofLp_norm_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [fin2_norm_sq_eq]; simp

/-- Counterclockwise `π / 2` rotation `(v₀, v₁) ↦ (-v₁, v₀)` on `EuclideanSpace ℝ (Fin 2)`
bundled as a linear isometry equivalence. -/
noncomputable def rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 1, -v 0]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖(WithLp.toLp 2 ![-v 1, v 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖v‖
    have hsq : ‖(WithLp.toLp 2 ![-v 1, v 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-v 1, v 0] : EuclideanSpace ℝ (Fin 2)), norm_nonneg v]

/-- Definitional unfolding of `Geometry.rot90`. -/
theorem rot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 v = WithLp.toLp 2 ![-v 1, v 0] := by rfl

@[simp, grind =]
theorem rot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := by
  simp [rot90_def]

@[simp, grind =]
theorem rot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := by
  simp [rot90_def]

@[simp, grind =]
theorem rot90_symm_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90.symm v 0 = v 1 := by rfl

@[simp, grind =]
theorem rot90_symm_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot90.symm v 1 = -v 0 := by rfl

/-- Applying `rot90` twice negates any planar vector. -/
@[simp]
theorem rot90_rot90 (v : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 v) = -v := by
  ext i; fin_cases i <;> simp

/-- Every planar vector is orthogonal to its counterclockwise quarter-turn on the left. -/
@[simp]
theorem inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ (rot90 v) v = 0 := by
  rw [fin2_inner_eq]; simp; ring

/-- Every planar vector is orthogonal to its counterclockwise quarter-turn on the right. -/
@[simp]
theorem inner_self_rot90 (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ v (rot90 v) = 0 := by
  rw [real_inner_comm, inner_rot90_self]

/-- `rot90` preserves the Euclidean inner product. -/
theorem inner_rot90_rot90 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (rot90 u) (rot90 v) = inner ℝ u v :=
  rot90.inner_map_map u v

/-- Any unit vector `u` and its quarter-turn `rot90 u` form an orthonormal frame of `ℝ²`. -/
theorem rot90_orthonormal_frame {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    Orthonormal ℝ ![u, rot90 u] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hu]

/-- Orthonormal frame expansion `w = ⟪w, u⟫ u + ⟪w, rot90 u⟫ rot90 u` for any unit vector `u`. -/
theorem eq_inner_smul_add_rot90 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = (inner ℝ w u) • u + (inner ℝ w (rot90 u)) • rot90 u := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← fin2_norm_sq_eq, hu, one_pow]
  ext i; fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq,
      rot90_apply_zero, rot90_apply_one, Fin.zero_eta]
    linear_combination -w 0 * h1
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fin2_inner_eq,
      rot90_apply_zero, rot90_apply_one, Fin.mk_one]
    linear_combination -w 1 * h1

/-- Derivative of `s ↦ rot90 (f s)` at `t`. -/
theorem hasDerivAt_rot90 {f : ℝ → EuclideanSpace ℝ (Fin 2)} {f' : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ rot90 (f s)) (rot90 f') t :=
  rot90.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

/-- Derivative within `s` of `x ↦ rot90 (f x)` at `t`. -/
theorem hasDerivWithinAt_rot90 {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f' : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun x ↦ rot90 (f x)) (rot90 f') s t :=
  rot90.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hf

/-- `deriv` commutes with `rot90` at points of differentiability. -/
theorem deriv_rot90 {f : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ rot90 (f s)) t = rot90 (deriv f t) :=
  (hasDerivAt_rot90 hf.hasDerivAt).deriv

/-- `derivWithin` commutes with `rot90` at points of unique differentiability. -/
theorem derivWithin_rot90 {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hf : DifferentiableWithinAt ℝ f s t) (hs : UniqueDiffWithinAt ℝ s t) :
    derivWithin (fun x ↦ rot90 (f x)) s t = rot90 (derivWithin f s t) :=
  (hasDerivWithinAt_rot90 hf.hasDerivWithinAt).derivWithin hs

/-- Smoothness (`ContDiffOn`) is preserved under composition with `rot90`. -/
theorem contDiffOn_rot90 {n : WithTop ℕ∞} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ n (fun t ↦ rot90 (f t)) s :=
  rot90.toContinuousLinearMap.contDiff.comp_contDiffOn hf

/-- Proper planar rotation by angle `θ : ℝ` on `EuclideanSpace ℝ (Fin 2)`:
`(x, y) ↦ (cos θ * x - sin θ * y, sin θ * x + cos θ * y)`. -/
noncomputable def rotAngle (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2
    ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]
  invFun v := WithLp.toLp 2
    ![Real.cos θ * v 0 + Real.sin θ * v 1, -Real.sin θ * v 0 + Real.cos θ * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i; fin_cases i <;> simp
    · linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  right_inv v := by
    ext i; fin_cases i <;> simp
    · linear_combination v 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination v 1 * Real.cos_sq_add_sin_sq θ
  norm_map' v := by
    change ‖(WithLp.toLp 2
      ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] :
      EuclideanSpace ℝ (Fin 2))‖ = ‖v‖
    have hsq : ‖(WithLp.toLp 2
        ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      calc (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
              (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
        _ = v 0 ^ 2 + v 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    nlinarith [norm_nonneg (WithLp.toLp 2
      ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] :
      EuclideanSpace ℝ (Fin 2)), norm_nonneg v]

/-- Definitional unfolding of `Geometry.rotAngle`. -/
theorem rotAngle_def (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotAngle θ v = WithLp.toLp 2
      ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] := by rfl

@[simp, grind =]
theorem rotAngle_apply_zero (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotAngle θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := by
  simp [rotAngle_def]

@[simp, grind =]
theorem rotAngle_apply_one (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotAngle θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := by
  simp [rotAngle_def]

@[grind =]
theorem rotAngle_symm_apply_zero (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (rotAngle θ).symm v 0 = Real.cos θ * v 0 + Real.sin θ * v 1 := by rfl

@[grind =]
theorem rotAngle_symm_apply_one (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (rotAngle θ).symm v 1 = -Real.sin θ * v 0 + Real.cos θ * v 1 := by rfl

/-- Frame decomposition `rotAngle θ v = cos θ • v + sin θ • rot90 v`. -/
theorem rotAngle_apply_eq_cos_smul_add_sin_smul (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotAngle θ v = Real.cos θ • v + Real.sin θ • rot90 v := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg, add_comm]

/-- Rotation by `0` is the identity linear isometry equivalence. -/
@[simp]
theorem rotAngle_zero : rotAngle 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  apply LinearIsometryEquiv.ext; intro v
  ext i; fin_cases i <;> simp

/-- Composition of proper planar rotations adds their angles. -/
theorem rotAngle_add (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotAngle (θ₁ + θ₂) v = rotAngle θ₁ (rotAngle θ₂ v) := by
  ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Inverse of `rotAngle θ` is `rotAngle (-θ)`. -/
@[simp]
theorem rotAngle_symm (θ : ℝ) : (rotAngle θ).symm = rotAngle (-θ) := by
  apply LinearIsometryEquiv.ext; intro v
  ext i; fin_cases i <;>
    simp [rotAngle_symm_apply_zero, rotAngle_symm_apply_one, sub_eq_add_neg]

/-- `rotAngle θ` commutes with `rot90`. -/
theorem rotAngle_comm_rot90 (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotAngle θ (rot90 v) = rot90 (rotAngle θ v) := by
  ext i; fin_cases i <;> simp <;> ring

private lemma hasDerivWithinAt_rotAngle_apply {θ : ℝ → ℝ} {θ' : ℝ} {s : Set ℝ} {t : ℝ}
    (hθ : HasDerivWithinAt θ θ' s t) (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivWithinAt (fun x ↦ rotAngle (θ x) v) (θ' • rot90 (rotAngle (θ t) v)) s t := by
  rw [show (fun x ↦ rotAngle (θ x) v) = fun x ↦ Real.cos (θ x) • v + Real.sin (θ x) • rot90 v from
    funext fun x ↦ rotAngle_apply_eq_cos_smul_add_sin_smul (θ x) v]
  refine ((((Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t hθ).smul_const v).add
    (((Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t hθ).smul_const (rot90 v))).congr_deriv ?_
  ext i; fin_cases i <;> simp <;> ring

private lemma contDiffOn_rotAngle_apply {n : WithTop ℕ∞} {θ : ℝ → ℝ} {s : Set ℝ}
    (hθ : ContDiffOn ℝ n θ s) (v : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ n (fun t ↦ rotAngle (θ t) v) s := by
  rw [show (fun t ↦ rotAngle (θ t) v) = fun t ↦ Real.cos (θ t) • v + Real.sin (θ t) • rot90 v from
    funext fun t ↦ rotAngle_apply_eq_cos_smul_add_sin_smul (θ t) v]
  exact ((Real.contDiff_cos.comp_contDiffOn hθ).smul contDiffOn_const).add
    ((Real.contDiff_sin.comp_contDiffOn hθ).smul contDiffOn_const)

/-! ### Section 2: Legendre Curves, Moving Normal, and Legendre Curvatures -/

/-- A pair `(γ, ν) : ℝ → ℝ²` is a *Legendre curve* on `I ⊆ ℝ` (an integral curve of the canonical
contact distribution on the unit tangent bundle `STℝ²`) if `γ` and `ν` are `C^∞` on `I`,
`‖ν t‖ = 1` for all `t ∈ I`, and `⟪derivWithin γ I t, ν t⟫ = 0` for all `t ∈ I`. -/
def IsLegendreCurveOn (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ ν I ∧
    (∀ t ∈ I, ‖ν t‖ = 1) ∧ ∀ t ∈ I, inner ℝ (derivWithin γ I t) (ν t) = 0

/-- Definitional characterization of `Geometry.IsLegendreCurveOn`. -/
theorem isLegendreCurveOn_def (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) :
    IsLegendreCurveOn γ ν I ↔
      ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ ν I ∧
        (∀ t ∈ I, ‖ν t‖ = 1) ∧ ∀ t ∈ I, inner ℝ (derivWithin γ I t) (ν t) = 0 :=
  Iff.rfl

namespace IsLegendreCurveOn

variable {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}

/-- Smoothness of the base curve `γ` of a Legendre curve on `I`. -/
theorem contDiffOn_curve (h : IsLegendreCurveOn γ ν I) : ContDiffOn ℝ ∞ γ I := h.1

/-- Smoothness of the unit normal field `ν` of a Legendre curve on `I`. -/
theorem contDiffOn_normal (h : IsLegendreCurveOn γ ν I) : ContDiffOn ℝ ∞ ν I := h.2.1

/-- Unit-length condition `‖ν t‖ = 1` for all `t ∈ I`. -/
theorem norm_normal (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ I) : ‖ν t‖ = 1 :=
  h.2.2.1 t ht

/-- Orthogonality `⟪derivWithin γ I t, ν t⟫ = 0` for all `t ∈ I`. -/
theorem inner_derivWithin_normal (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ I) :
    inner ℝ (derivWithin γ I t) (ν t) = 0 :=
  h.2.2.2 t ht

/-- Differentiability within `I` of the base curve `γ` at `t ∈ I`. -/
theorem differentiableWithinAt_curve (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ I) :
    DifferentiableWithinAt ℝ γ I t :=
  h.contDiffOn_curve.differentiableOn (by simp) t ht

/-- Differentiability within `I` of the unit normal `ν` at `t ∈ I`. -/
theorem differentiableWithinAt_normal (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ I) :
    DifferentiableWithinAt ℝ ν I t :=
  h.contDiffOn_normal.differentiableOn (by simp) t ht

/-- `HasDerivWithinAt` for the base curve `γ` on `I` at `t ∈ I`. -/
theorem hasDerivWithinAt_curve (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt γ (derivWithin γ I t) I t :=
  (h.differentiableWithinAt_curve ht).hasDerivWithinAt

/-- `HasDerivWithinAt` for the unit normal `ν` on `I` at `t ∈ I`. -/
theorem hasDerivWithinAt_normal (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt ν (derivWithin ν I t) I t :=
  (h.differentiableWithinAt_normal ht).hasDerivWithinAt

/-- Restriction of a Legendre curve to a subset `J ⊆ I` having unique derivatives. -/
theorem mono (h : IsLegendreCurveOn γ ν I) {J : Set ℝ} (hJI : J ⊆ I) (hJ : UniqueDiffOn ℝ J) :
    IsLegendreCurveOn γ ν J := by
  refine ⟨h.contDiffOn_curve.mono hJI, h.contDiffOn_normal.mono hJI,
    fun t ht ↦ h.norm_normal (hJI ht), fun t ht ↦ ?_⟩
  have hderiv : derivWithin γ J t = derivWithin γ I t :=
    ((h.hasDerivWithinAt_curve (hJI ht)).mono hJI).derivWithin (hJ t ht)
  rw [hderiv, h.inner_derivWithin_normal (hJI ht)]

/-- At any interior point `t ∈ interior I`, the ordinary derivative `deriv γ t` is orthogonal
to `ν t`. -/
theorem deriv_inner_normal_eq_zero (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ interior I) :
    inner ℝ (deriv γ t) (ν t) = 0 := by
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]
  exact h.inner_derivWithin_normal (interior_subset ht)

end IsLegendreCurveOn

/-- The moving tangent-direction unit vector `μ(t) := rot90 (ν t)` associated to `ν`. -/
noncomputable def legendreMovingNormal (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  rot90 (ν t)

/-- Definitional unfolding of `Geometry.legendreMovingNormal`. -/
theorem legendreMovingNormal_def (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    legendreMovingNormal ν t = rot90 (ν t) := by rfl

@[simp, grind =]
theorem legendreMovingNormal_apply (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    legendreMovingNormal ν t = rot90 (ν t) := by rfl

theorem norm_legendreMovingNormal (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖legendreMovingNormal ν t‖ = ‖ν t‖ :=
  rot90.norm_map (ν t)

theorem inner_legendreMovingNormal_self (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inner ℝ (legendreMovingNormal ν t) (ν t) = 0 :=
  inner_rot90_self (ν t)

theorem inner_self_legendreMovingNormal (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    inner ℝ (ν t) (legendreMovingNormal ν t) = 0 :=
  inner_self_rot90 (ν t)

/-- The first Legendre curvature `ℓ(t) = ⟪derivWithin ν I t, μ(t)⟫` on `I`. -/
noncomputable def legendreCurvatureLOn (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (t : ℝ) : ℝ :=
  inner ℝ (derivWithin ν I t) (legendreMovingNormal ν t)

/-- Definitional unfolding of `Geometry.legendreCurvatureLOn`. -/
theorem legendreCurvatureLOn_def (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (t : ℝ) :
    legendreCurvatureLOn ν I t = inner ℝ (derivWithin ν I t) (legendreMovingNormal ν t) := by rfl

/-- The second Legendre curvature `β(t) = ⟪derivWithin γ I t, μ(t)⟫` on `I`. -/
noncomputable def legendreCurvatureBetaOn (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ)
    (t : ℝ) : ℝ :=
  inner ℝ (derivWithin γ I t) (legendreMovingNormal ν t)

/-- Definitional unfolding of `Geometry.legendreCurvatureBetaOn`. -/
theorem legendreCurvatureBetaOn_def (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (t : ℝ) :
    legendreCurvatureBetaOn γ ν I t =
      inner ℝ (derivWithin γ I t) (legendreMovingNormal ν t) := by rfl

/-- Open-domain first Legendre curvature `ℓ(t) = ⟪deriv ν t, μ(t)⟫`. -/
noncomputable def legendreCurvatureL (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  inner ℝ (deriv ν t) (legendreMovingNormal ν t)

/-- Definitional unfolding of `Geometry.legendreCurvatureL`. -/
theorem legendreCurvatureL_def (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    legendreCurvatureL ν t = inner ℝ (deriv ν t) (legendreMovingNormal ν t) := by rfl

/-- Open-domain second Legendre curvature `β(t) = ⟪deriv γ t, μ(t)⟫`. -/
noncomputable def legendreCurvatureBeta (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  inner ℝ (deriv γ t) (legendreMovingNormal ν t)

/-- Definitional unfolding of `Geometry.legendreCurvatureBeta`. -/
theorem legendreCurvatureBeta_def (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    legendreCurvatureBeta γ ν t = inner ℝ (deriv γ t) (legendreMovingNormal ν t) := by rfl

/-- On `interior I`, `legendreCurvatureLOn ν I t` agrees with `legendreCurvatureL ν t`. -/
theorem legendreCurvatureLOn_eq_of_mem_interior (ν : ℝ → EuclideanSpace ℝ (Fin 2)) {I : Set ℝ}
    {t : ℝ} (ht : t ∈ interior I) :
    legendreCurvatureLOn ν I t = legendreCurvatureL ν t := by
  rw [legendreCurvatureLOn_def, legendreCurvatureL_def,
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]

/-- On `interior I`, `legendreCurvatureBetaOn γ ν I t` agrees with `legendreCurvatureBeta γ ν t`. -/
theorem legendreCurvatureBetaOn_eq_of_mem_interior (γ ν : ℝ → EuclideanSpace ℝ (Fin 2))
    {I : Set ℝ} {t : ℝ} (ht : t ∈ interior I) :
    legendreCurvatureBetaOn γ ν I t = legendreCurvatureBeta γ ν t := by
  rw [legendreCurvatureBetaOn_def, legendreCurvatureBeta_def,
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]

/-! ### Section 3: Frenet-Type Equations and Smoothness of Curvatures -/

namespace IsLegendreCurveOn

variable {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}

private lemma inner_derivWithin_normal_self (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    inner ℝ (derivWithin ν I t) (ν t) = 0 := by
  have hνt := h.hasDerivWithinAt_normal ht
  have h_inner : HasDerivWithinAt (fun s ↦ inner ℝ (ν s) (ν s))
      (inner ℝ (ν t) (derivWithin ν I t) + inner ℝ (derivWithin ν I t) (ν t)) I t :=
    hνt.inner ℝ hνt
  have h_const : HasDerivWithinAt (fun s ↦ inner ℝ (ν s) (ν s)) 0 I t :=
    (hasDerivWithinAt_const t I (1 : ℝ)).congr
      (fun s hs ↦ by rw [real_inner_self_eq_norm_sq, h.norm_normal hs, one_pow])
      (by rw [real_inner_self_eq_norm_sq, h.norm_normal ht, one_pow])
  have hud := uniqueDiffWithinAt_of_convex_nontrivial hI hInt ht
  have heq : inner ℝ (ν t) (derivWithin ν I t) + inner ℝ (derivWithin ν I t) (ν t) = 0 :=
    (h_inner.derivWithin hud).symm.trans (h_const.derivWithin hud)
  rw [real_inner_comm] at heq
  linarith

/-- First Frenet-type equation for a Legendre curve: `ν'(t) = ℓ(t) • μ(t)`. -/
theorem derivWithin_normal_eq (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    derivWithin ν I t = legendreCurvatureLOn ν I t • legendreMovingNormal ν t := by
  have horth := h.inner_derivWithin_normal_self hI hInt ht
  calc derivWithin ν I t
      = (inner ℝ (derivWithin ν I t) (ν t)) • ν t +
          (inner ℝ (derivWithin ν I t) (rot90 (ν t))) • rot90 (ν t) :=
        eq_inner_smul_add_rot90 (h.norm_normal ht) (derivWithin ν I t)
    _ = legendreCurvatureLOn ν I t • legendreMovingNormal ν t := by
        rw [horth, zero_smul, zero_add, legendreCurvatureLOn_def, legendreMovingNormal_def]

/-- Second Frenet-type equation for a Legendre curve: `μ'(t) = -ℓ(t) • ν(t)`. -/
theorem derivWithin_movingNormal_eq (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    derivWithin (legendreMovingNormal ν) I t = -legendreCurvatureLOn ν I t • ν t := by
  have hud := uniqueDiffWithinAt_of_convex_nontrivial hI hInt ht
  calc derivWithin (legendreMovingNormal ν) I t
      = rot90 (derivWithin ν I t) :=
        derivWithin_rot90 (h.differentiableWithinAt_normal ht) hud
    _ = rot90 (legendreCurvatureLOn ν I t • legendreMovingNormal ν t) := by
        rw [h.derivWithin_normal_eq hI hInt ht]
    _ = legendreCurvatureLOn ν I t • rot90 (rot90 (ν t)) := by
        rw [map_smul, legendreMovingNormal_def]
    _ = -legendreCurvatureLOn ν I t • ν t := by
        rw [rot90_rot90, smul_neg, neg_smul]

/-- Velocity representation along the moving normal: `γ'(t) = β(t) • μ(t)`. -/
theorem derivWithin_curve_eq (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ I) :
    derivWithin γ I t = legendreCurvatureBetaOn γ ν I t • legendreMovingNormal ν t := by
  calc derivWithin γ I t
      = (inner ℝ (derivWithin γ I t) (ν t)) • ν t +
          (inner ℝ (derivWithin γ I t) (rot90 (ν t))) • rot90 (ν t) :=
        eq_inner_smul_add_rot90 (h.norm_normal ht) (derivWithin γ I t)
    _ = legendreCurvatureBetaOn γ ν I t • legendreMovingNormal ν t := by
        rw [h.inner_derivWithin_normal ht, zero_smul, zero_add,
          legendreCurvatureBetaOn_def, legendreMovingNormal_def]

/-- Smoothness (`C^∞`) of the first Legendre curvature `ℓ` on a nontrivial convex interval `I`. -/
theorem contDiffOn_legendreCurvatureLOn (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) :
    ContDiffOn ℝ ∞ (legendreCurvatureLOn ν I) I :=
  (h.contDiffOn_normal.derivWithin (uniqueDiffOn_of_convex_nontrivial hI hInt) le_rfl).inner ℝ
    (contDiffOn_rot90 h.contDiffOn_normal)

/-- Smoothness (`C^∞`) of the second Legendre curvature `β` on a nontrivial convex interval `I`. -/
theorem contDiffOn_legendreCurvatureBetaOn (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) :
    ContDiffOn ℝ ∞ (legendreCurvatureBetaOn γ ν I) I :=
  (h.contDiffOn_curve.derivWithin (uniqueDiffOn_of_convex_nontrivial hI hInt) le_rfl).inner ℝ
    (contDiffOn_rot90 h.contDiffOn_normal)

end IsLegendreCurveOn

/-! ### Section 4: Legendre Immersions, Frontals, and Wave Fronts -/

/-- A Legendre curve `(γ, ν)` on `I` is a *Legendre immersion* if `(γ'(t), ν'(t)) ≠ (0, 0)` for
every `t ∈ I`. -/
def IsLegendreImmersionOn (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  IsLegendreCurveOn γ ν I ∧ ∀ t ∈ I, derivWithin γ I t ≠ 0 ∨ derivWithin ν I t ≠ 0

/-- A smooth planar curve `γ` on `I` is a *frontal* if it admits a smooth unit normal field `ν`
such that `(γ, ν)` is a Legendre curve on `I`. -/
def IsFrontalOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ∃ ν, IsLegendreCurveOn γ ν I

/-- A smooth planar curve `γ` on `I` is a *front* (wave front) if it admits a smooth unit normal
field `ν` such that `(γ, ν)` is a Legendre immersion on `I`. -/
def IsFrontOn (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ∃ ν, IsLegendreImmersionOn γ ν I

/-- Every Legendre curve has a frontal base curve. -/
theorem IsLegendreCurveOn.isFrontalOn {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h : IsLegendreCurveOn γ ν I) : IsFrontalOn γ I :=
  ⟨ν, h⟩

/-- Every Legendre immersion has a wave front base curve. -/
theorem IsLegendreImmersionOn.isFrontOn {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h : IsLegendreImmersionOn γ ν I) : IsFrontOn γ I :=
  ⟨ν, h⟩

/-- Every wave front is a frontal. -/
theorem IsFrontOn.isFrontalOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h : IsFrontOn γ I) : IsFrontalOn γ I :=
  let ⟨ν, hν⟩ := h
  ⟨ν, hν.1⟩

namespace IsLegendreCurveOn

variable {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}

private lemma legendreMovingNormal_ne_zero (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ I) :
    legendreMovingNormal ν t ≠ 0 := by
  intro hzero
  have hnorm := congrArg norm hzero
  rw [norm_legendreMovingNormal, h.norm_normal ht, norm_zero] at hnorm
  exact one_ne_zero hnorm

/-- Singular points of the base curve `γ` of a Legendre curve coincide with zeros of `β`. -/
theorem derivWithin_curve_eq_zero_iff (h : IsLegendreCurveOn γ ν I) {t : ℝ} (ht : t ∈ I) :
    derivWithin γ I t = 0 ↔ legendreCurvatureBetaOn γ ν I t = 0 := by
  rw [h.derivWithin_curve_eq ht, smul_eq_zero]
  exact or_iff_left (h.legendreMovingNormal_ne_zero ht)

/-- Points where `ν` is stationary coincide with zeros of `ℓ`. -/
theorem derivWithin_normal_eq_zero_iff (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    derivWithin ν I t = 0 ↔ legendreCurvatureLOn ν I t = 0 := by
  rw [h.derivWithin_normal_eq hI hInt ht, smul_eq_zero]
  exact or_iff_left (h.legendreMovingNormal_ne_zero ht)

/-- A Legendre curve `(γ, ν)` on a nontrivial convex interval `I` is a Legendre immersion if and
only if `(ℓ(t), β(t)) ≠ (0, 0)` at every `t ∈ I`. -/
theorem isLegendreImmersionOn_iff (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) :
    IsLegendreImmersionOn γ ν I ↔
      ∀ t ∈ I, (legendreCurvatureLOn ν I t, legendreCurvatureBetaOn γ ν I t) ≠ (0, 0) := by
  refine ⟨fun himm t ht ↦ ?_, fun hcurv ↦ ⟨h, fun t ht ↦ ?_⟩⟩
  · rcases himm.2 t ht with hγ | hν
    · intro hpair
      exact hγ ((h.derivWithin_curve_eq_zero_iff ht).mpr (Prod.mk.injEq .. ▸ hpair).2)
    · intro hpair
      exact hν ((h.derivWithin_normal_eq_zero_iff hI hInt ht).mpr (Prod.mk.injEq .. ▸ hpair).1)
  · have hor : legendreCurvatureLOn ν I t ≠ 0 ∨ legendreCurvatureBetaOn γ ν I t ≠ 0 := by
      have hp := hcurv t ht
      rw [ne_eq, Prod.mk.injEq, not_and_or] at hp
      exact hp
    rcases hor with hℓ | hβ
    · exact Or.inr (mt (h.derivWithin_normal_eq_zero_iff hI hInt ht).mp hℓ)
    · exact Or.inl (mt (h.derivWithin_curve_eq_zero_iff ht).mp hβ)

end IsLegendreCurveOn

/-! ### Section 5: Fundamental Existence and Uniqueness Theorems -/

section FundamentalTheorems

private lemma hasDerivWithinAt_of_subset_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (f' : E) {s : Set ℝ} {t : ℝ} (hs : s ⊆ {t}) :
    HasDerivWithinAt f f' s t := by
  rw [hasDerivWithinAt_iff_tendsto]
  have hle : 𝓝[s] t ≤ pure t := by
    calc 𝓝[s] t ≤ 𝓝[{t}] t := nhdsWithin_mono t hs
      _ = pure t := nhdsWithin_singleton t
  have hpure : Tendsto (fun x ↦ ‖x - t‖⁻¹ * ‖f x - f t - (x - t) • f'‖) (pure t) (𝓝 0) := by
    simpa using tendsto_pure_nhds (fun x ↦ ‖x - t‖⁻¹ * ‖f x - f t - (x - t) • f'‖) t
  exact hpure.mono_left hle

private lemma intervalIntegral_hasDerivWithinAt_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → E}
    (hf : ContinuousOn f I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, f s) (f t) I t := by
  have hint : IntervalIntegrable f volume t₀ t :=
    (hf.mono (hI.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  have hright : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, f s) (f t) (I ∩ Ici t) t := by
    by_cases hy : ∃ y ∈ I, t < y
    · rcases hy with ⟨y, hyI, hty⟩
      have hsub : Icc t y ⊆ I := hI.ordConnected.out ht hyI
      have hmem : Icc t y ∈ 𝓝[Ioi t] t := Icc_mem_nhdsGT hty
      obtain ⟨s₀, hs₀, hmeas₀⟩ :=
        (hf.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
      have hmeas : StronglyMeasurableAtFilter f (𝓝[Ioi t] t) :=
        ⟨s₀, nhdsWithin_le_of_mem hmem hs₀, hmeas₀⟩
      have hcont : ContinuousWithinAt f (Ioi t) t :=
        ((hf t ht).mono hsub).mono_left (nhdsWithin_le_of_mem hmem)
      exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t)
        hint hmeas hcont).mono inter_subset_right
    · push Not at hy
      exact hasDerivWithinAt_of_subset_singleton (f t) fun x hx ↦ le_antisymm (hy x hx.1) hx.2
  have hleft : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, f s) (f t) (I ∩ Iic t) t := by
    by_cases hx : ∃ x ∈ I, x < t
    · rcases hx with ⟨x, hxI, hxt⟩
      have hsub : Icc x t ⊆ I := hI.ordConnected.out hxI ht
      have hmem : Icc x t ∈ 𝓝[Iic t] t := Icc_mem_nhdsLE hxt
      obtain ⟨s₀, hs₀, hmeas₀⟩ :=
        (hf.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
      have hmeas : StronglyMeasurableAtFilter f (𝓝[Iic t] t) :=
        ⟨s₀, nhdsWithin_le_of_mem hmem hs₀, hmeas₀⟩
      have hcont : ContinuousWithinAt f (Iic t) t :=
        ((hf t ht).mono hsub).mono_left (nhdsWithin_le_of_mem hmem)
      exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic t) (t := Iic t)
        hint hmeas hcont).mono inter_subset_right
    · push Not at hx
      exact hasDerivWithinAt_of_subset_singleton (f t) fun z hz ↦ le_antisymm hz.2 (hx z hz.1)
  have hunion : (I ∩ Ici t) ∪ (I ∩ Iic t) = I := by
    rw [← inter_union_distrib_left, Ici_union_Iic, inter_univ]
  simpa only [hunion] using hright.union hleft

private lemma intervalIntegral_contDiffOn_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ} (hI : Convex ℝ I) (hInt : I.Nontrivial)
    {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ContDiffOn ℝ ∞ (fun u ↦ ∫ s in t₀..u, f s) I := by
  have hud : UniqueDiffOn ℝ I := uniqueDiffOn_of_convex_nontrivial hI hInt
  rw [contDiffOn_infty_iff_derivWithin hud]
  refine ⟨fun t ht ↦ (intervalIntegral_hasDerivWithinAt_of_convex hI hf.continuousOn ht₀ ht
    ).differentiableWithinAt, ?_⟩
  exact hf.congr fun t ht ↦ (intervalIntegral_hasDerivWithinAt_of_convex hI hf.continuousOn ht₀ ht
    ).derivWithin (hud t ht)

/-- **Fundamental Existence Theorem for Legendre Curves**: given any smooth pair of functions
`ℓ, β : ℝ → ℝ` on a nontrivial convex interval `I ⊆ ℝ` and a basepoint `t₀ ∈ I`, the explicit
integral construction
`θ(t) = ∫_{t₀}^t ℓ(s) ds`, `ν(t) = (cos θ(t), sin θ(t))`,
`γ(t) = ∫_{t₀}^t β(s) rot90(ν(s)) ds`
yields a Legendre curve `(γ, ν)` on `I` whose first and second Legendre curvatures equal `ℓ`
and `β` everywhere on `I`. -/
theorem exists_isLegendreCurveOn_of_contDiffOn {I : Set ℝ} (hI : Convex ℝ I) (hInt : I.Nontrivial)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {ℓ β : ℝ → ℝ} (hℓ : ContDiffOn ℝ ∞ ℓ I) (hβ : ContDiffOn ℝ ∞ β I) :
    ∃ γ ν : ℝ → EuclideanSpace ℝ (Fin 2),
      IsLegendreCurveOn γ ν I ∧
      (∀ t ∈ I, legendreCurvatureLOn ν I t = ℓ t) ∧
      (∀ t ∈ I, legendreCurvatureBetaOn γ ν I t = β t) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [fin2_ofLp_norm_sq]; ring
    nlinarith [norm_nonneg e₀]
  let θ : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, ℓ s
  let ν : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ rotAngle (θ t) e₀
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∫ s in t₀..t, β s • legendreMovingNormal ν s
  have hud : UniqueDiffOn ℝ I := uniqueDiffOn_of_convex_nontrivial hI hInt
  have hθ_smooth : ContDiffOn ℝ ∞ θ I := intervalIntegral_contDiffOn_of_convex hI hInt hℓ ht₀
  have hθ_deriv : ∀ t ∈ I, HasDerivWithinAt θ (ℓ t) I t :=
    fun t ht ↦ intervalIntegral_hasDerivWithinAt_of_convex hI hℓ.continuousOn ht₀ ht
  have hν_smooth : ContDiffOn ℝ ∞ ν I := contDiffOn_rotAngle_apply hθ_smooth e₀
  have hν_norm : ∀ t ∈ I, ‖ν t‖ = 1 := fun t _ ↦ by rw [(rotAngle (θ t)).norm_map, he₀]
  have hν_deriv : ∀ t ∈ I, derivWithin ν I t = ℓ t • legendreMovingNormal ν t := fun t ht ↦
    (hasDerivWithinAt_rotAngle_apply (hθ_deriv t ht) e₀).derivWithin (hud t ht)
  have hintegrand_smooth : ContDiffOn ℝ ∞ (fun s ↦ β s • legendreMovingNormal ν s) I :=
    hβ.smul (contDiffOn_rot90 hν_smooth)
  have hγ_smooth : ContDiffOn ℝ ∞ γ I :=
    intervalIntegral_contDiffOn_of_convex hI hInt hintegrand_smooth ht₀
  have hγ_deriv : ∀ t ∈ I, derivWithin γ I t = β t • legendreMovingNormal ν t := fun t ht ↦
    (intervalIntegral_hasDerivWithinAt_of_convex hI hintegrand_smooth.continuousOn ht₀ ht
      ).derivWithin (hud t ht)
  have hleg : IsLegendreCurveOn γ ν I := by
    refine ⟨hγ_smooth, hν_smooth, hν_norm, fun t ht ↦ ?_⟩
    rw [hγ_deriv t ht, inner_smul_left, inner_legendreMovingNormal_self, mul_zero]
  refine ⟨γ, ν, hleg, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [legendreCurvatureLOn_def, hν_deriv t ht, inner_smul_left,
      real_inner_self_eq_norm_sq, norm_legendreMovingNormal, hν_norm t ht]
    simp
  · rw [legendreCurvatureBetaOn_def, hγ_deriv t ht, inner_smul_left,
      real_inner_self_eq_norm_sq, norm_legendreMovingNormal, hν_norm t ht]
    simp

/-- Two Legendre curves `(γ₁, ν₁)` and `(γ₂, ν₂)` on `I` are *congruent* if there exist a
constant rotation angle `θ : ℝ` and a constant translation `a : EuclideanSpace ℝ (Fin 2)` such
that `γ₂ t = rotAngle θ (γ₁ t) + a` and `ν₂ t = rotAngle θ (ν₁ t)` for all `t ∈ I`. -/
def IsLegendreCongruentOn (γ₁ ν₁ γ₂ ν₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ∃ (θ : ℝ) (a : EuclideanSpace ℝ (Fin 2)),
    ∀ t ∈ I, γ₂ t = rotAngle θ (γ₁ t) + a ∧ ν₂ t = rotAngle θ (ν₁ t)

/-- Congruence of Legendre curves is reflexive. -/
theorem isLegendreCongruentOn_refl (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) :
    IsLegendreCongruentOn γ ν γ ν I :=
  ⟨0, 0, fun _ _ ↦ by simp⟩

/-- Congruence of Legendre curves is symmetric. -/
theorem IsLegendreCongruentOn.symm {γ₁ ν₁ γ₂ ν₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h : IsLegendreCongruentOn γ₁ ν₁ γ₂ ν₂ I) :
    IsLegendreCongruentOn γ₂ ν₂ γ₁ ν₁ I := by
  rcases h with ⟨θ, a, hcong⟩
  refine ⟨-θ, -(rotAngle (-θ) a), fun t ht ↦ ?_⟩
  rcases hcong t ht with ⟨hγ, hν⟩
  refine ⟨?_, ?_⟩
  · calc γ₁ t = rotAngle (-θ) (rotAngle θ (γ₁ t)) := by rw [← rotAngle_add]; simp
      _ = rotAngle (-θ) (γ₂ t - a) := by rw [hγ, add_sub_cancel_right]
      _ = rotAngle (-θ) (γ₂ t) + -(rotAngle (-θ) a) := by rw [map_sub, sub_eq_add_neg]
  · calc ν₁ t = rotAngle (-θ) (rotAngle θ (ν₁ t)) := by rw [← rotAngle_add]; simp
      _ = rotAngle (-θ) (ν₂ t) := by rw [hν]

/-- Congruence of Legendre curves is transitive. -/
theorem IsLegendreCongruentOn.trans {γ₁ ν₁ γ₂ ν₂ γ₃ ν₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h₁₂ : IsLegendreCongruentOn γ₁ ν₁ γ₂ ν₂ I) (h₂₃ : IsLegendreCongruentOn γ₂ ν₂ γ₃ ν₃ I) :
    IsLegendreCongruentOn γ₁ ν₁ γ₃ ν₃ I := by
  rcases h₁₂ with ⟨θ₁, a₁, hc₁₂⟩
  rcases h₂₃ with ⟨θ₂, a₂, hc₂₃⟩
  refine ⟨θ₂ + θ₁, rotAngle θ₂ a₁ + a₂, fun t ht ↦ ?_⟩
  rcases hc₁₂ t ht with ⟨hγ₁, hν₁⟩
  rcases hc₂₃ t ht with ⟨hγ₂, hν₂⟩
  exact ⟨by rw [hγ₂, hγ₁, map_add, rotAngle_add, add_assoc], by rw [hν₂, hν₁, rotAngle_add]⟩

private lemma exists_rotAngle_of_norm_eq_one {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ θ : ℝ, v = rotAngle θ u := by
  let c : ℝ := inner ℝ v u
  let s : ℝ := inner ℝ v (rot90 u)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hdecomp := eq_inner_smul_add_rot90 hu v
    have hnorm : ‖c • u + s • rot90 u‖ ^ 2 = c ^ 2 + s ^ 2 := by
      have hip : inner ℝ (c • u) (s • rot90 u) = 0 := by
        rw [inner_smul_left, inner_smul_right, inner_self_rot90, mul_zero, mul_zero]
      rw [norm_add_sq_real, hip, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hu, rot90.norm_map, hu]
      simp only [mul_one, mul_zero, add_zero, sq_abs]
    rw [← hdecomp, hv, one_pow] at hnorm
    exact hnorm.symm
  let z : ℂ := ⟨c, s⟩
  have hz_norm : ‖z‖ = 1 := by
    have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_apply]; dsimp [z]; linarith
    have hsq : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq]
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := fun hz0 ↦ zero_ne_one (by rwa [hz0, norm_zero] at hz_norm)
  refine ⟨Complex.arg z, ?_⟩
  have hcos : Real.cos (Complex.arg z) = c := by rw [Complex.cos_arg hz_ne, hz_norm, div_one]
  have hsin : Real.sin (Complex.arg z) = s := by rw [Complex.sin_arg, hz_norm, div_one]
  rw [rotAngle_apply_eq_cos_smul_add_sin_smul, hcos, hsin]
  exact eq_inner_smul_add_rot90 hu v

private lemma is_const_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : Convex ℝ I) (hud : UniqueDiffOn ℝ I)
    {g : ℝ → E} (hg : ∀ t ∈ I, HasDerivWithinAt g 0 I t) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    g t = g t₀ :=
  hI.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hg x hx).differentiableWithinAt)
    (fun x hx ↦ by rw [HasFDerivWithinAt.fderivWithin (hg x hx) (hud x hx)]; simp)
    ht ht₀

/-- **Fundamental Uniqueness Theorem for Legendre Curves**: two Legendre curves `(γ₁, ν₁)` and
`(γ₂, ν₂)` on a nontrivial convex interval `I ⊆ ℝ` are congruent by a constant proper planar
rotation and translation if and only if their Legendre curvatures `(ℓ, β)` coincide on `I`. -/
theorem isLegendreCongruentOn_iff_curvature_eq
    {γ₁ ν₁ γ₂ ν₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : Convex ℝ I) (hInt : I.Nontrivial)
    (h₁ : IsLegendreCurveOn γ₁ ν₁ I) (h₂ : IsLegendreCurveOn γ₂ ν₂ I) :
    IsLegendreCongruentOn γ₁ ν₁ γ₂ ν₂ I ↔
      (∀ t ∈ I, legendreCurvatureLOn ν₁ I t = legendreCurvatureLOn ν₂ I t) ∧
      (∀ t ∈ I, legendreCurvatureBetaOn γ₁ ν₁ I t = legendreCurvatureBetaOn γ₂ ν₂ I t) := by
  have hud : UniqueDiffOn ℝ I := uniqueDiffOn_of_convex_nontrivial hI hInt
  constructor
  · rintro ⟨θ, a, hcong⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hdν : derivWithin ν₂ I t = rotAngle θ (derivWithin ν₁ I t) := by
        have hd1 : HasDerivWithinAt (fun s ↦ rotAngle θ (ν₁ s))
            (rotAngle θ (derivWithin ν₁ I t)) I t :=
          (rotAngle θ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
            (h₁.hasDerivWithinAt_normal ht)
        exact (hd1.congr (fun s hs ↦ (hcong s hs).2) (hcong t ht).2).derivWithin (hud t ht)
      rw [legendreCurvatureLOn_def, legendreCurvatureLOn_def, hdν,
        legendreMovingNormal_def, legendreMovingNormal_def, (hcong t ht).2,
        ← rotAngle_comm_rot90, (rotAngle θ).inner_map_map]
    · have hdγ : derivWithin γ₂ I t = rotAngle θ (derivWithin γ₁ I t) := by
        have hd1 : HasDerivWithinAt (fun s ↦ rotAngle θ (γ₁ s) + a)
            (rotAngle θ (derivWithin γ₁ I t)) I t :=
          ((rotAngle θ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
            (h₁.hasDerivWithinAt_curve ht)).add_const a
        exact (hd1.congr (fun s hs ↦ (hcong s hs).1) (hcong t ht).1).derivWithin (hud t ht)
      rw [legendreCurvatureBetaOn_def, legendreCurvatureBetaOn_def, hdγ,
        legendreMovingNormal_def, legendreMovingNormal_def, (hcong t ht).2,
        ← rotAngle_comm_rot90, (rotAngle θ).inner_map_map]
  · rintro ⟨hL, hB⟩
    obtain ⟨t₀, ht₀⟩ := hInt.nonempty
    obtain ⟨θ, hν₀⟩ := exists_rotAngle_of_norm_eq_one (h₁.norm_normal ht₀) (h₂.norm_normal ht₀)
    let ν₁' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ rotAngle θ (ν₁ t)
    have hν₁'_deriv : ∀ t ∈ I,
        HasDerivWithinAt ν₁' (legendreCurvatureLOn ν₂ I t • rot90 (ν₁' t)) I t := by
      intro t ht
      have hd : HasDerivWithinAt ν₁' (rotAngle θ (derivWithin ν₁ I t)) I t :=
        (rotAngle θ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
          (h₁.hasDerivWithinAt_normal ht)
      dsimp only [ν₁']
      rw [h₁.derivWithin_normal_eq hI hInt ht, hL t ht, map_smul,
        legendreMovingNormal_def, rotAngle_comm_rot90] at hd
      exact hd
    have hν₂_deriv : ∀ t ∈ I,
        HasDerivWithinAt ν₂ (legendreCurvatureLOn ν₂ I t • rot90 (ν₂ t)) I t := by
      intro t ht
      have hd := h₂.hasDerivWithinAt_normal ht
      rw [h₂.derivWithin_normal_eq hI hInt ht, legendreMovingNormal_def] at hd
      exact hd
    let energy : ℝ → ℝ := fun t ↦ inner ℝ (ν₁' t - ν₂ t) (ν₁' t - ν₂ t)
    have henergy_zero : ∀ t ∈ I, HasDerivWithinAt energy 0 I t := by
      intro t ht
      have hdiff := (hν₁'_deriv t ht).sub (hν₂_deriv t ht)
      have hinner := hdiff.inner (𝕜 := ℝ) hdiff
      dsimp only [Pi.sub_apply] at hinner
      have horth : inner ℝ (ν₁' t - ν₂ t) (legendreCurvatureLOn ν₂ I t • rot90 (ν₁' t) -
          legendreCurvatureLOn ν₂ I t • rot90 (ν₂ t)) = 0 := by
        rw [real_inner_comm, ← smul_sub, ← map_sub, inner_smul_left, inner_rot90_self, mul_zero]
      rw [horth, real_inner_comm, horth, add_zero] at hinner
      exact hinner
    have hν_eq : ∀ t ∈ I, ν₂ t = rotAngle θ (ν₁ t) := by
      intro t ht
      have he := is_const_of_hasDerivWithinAt_zero hI hud henergy_zero ht₀ ht
      dsimp [energy, ν₁'] at he
      rw [← hν₀, sub_self, inner_zero_left, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
        norm_eq_zero, sub_eq_zero] at he
      exact he.symm
    let a : EuclideanSpace ℝ (Fin 2) := γ₂ t₀ - rotAngle θ (γ₁ t₀)
    let diffγ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ₂ t - (rotAngle θ (γ₁ t) + a)
    have hdiffγ_zero : ∀ t ∈ I, HasDerivWithinAt diffγ 0 I t := by
      intro t ht
      have hd₁ : HasDerivWithinAt γ₂ (legendreCurvatureBetaOn γ₂ ν₂ I t • rot90 (ν₂ t)) I t := by
        have hd := h₂.hasDerivWithinAt_curve ht
        rw [h₂.derivWithin_curve_eq ht, legendreMovingNormal_def] at hd
        exact hd
      have hd₂ : HasDerivWithinAt (fun s ↦ rotAngle θ (γ₁ s) + a)
          (legendreCurvatureBetaOn γ₂ ν₂ I t • rot90 (ν₂ t)) I t := by
        have hd : HasDerivWithinAt (fun s ↦ rotAngle θ (γ₁ s) + a)
            (rotAngle θ (derivWithin γ₁ I t)) I t :=
          ((rotAngle θ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
            (h₁.hasDerivWithinAt_curve ht)).add_const a
        rw [h₁.derivWithin_curve_eq ht, hB t ht, map_smul,
          legendreMovingNormal_def, rotAngle_comm_rot90, ← hν_eq t ht] at hd
        exact hd
      have hsub := hd₁.sub hd₂
      rw [sub_self] at hsub
      exact hsub
    refine ⟨θ, a, fun t ht ↦ ⟨?_, hν_eq t ht⟩⟩
    have hd := is_const_of_hasDerivWithinAt_zero hI hud hdiffγ_zero ht₀ ht
    dsimp [diffγ] at hd
    have h0 : γ₂ t₀ - (rotAngle θ (γ₁ t₀) + a) = 0 := sub_eq_zero.mpr (by dsimp [a]; abel)
    rw [h0, sub_eq_zero] at hd
    exact hd

end FundamentalTheorems

/-! ### Section 6: Parameter Changes, Normal Reversal, and Target Transformations -/

namespace IsLegendreCurveOn

variable {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}

/-- **Reparametrization law**: if `(γ, ν)` is a Legendre curve on `I` and `φ : J → I` is `C^∞` on a
domain `J` with unique derivatives, then `(γ ∘ φ, ν ∘ φ)` is a Legendre curve on `J` with
curvatures `(ℓ(φ(u)) φ'(u), β(φ(u)) φ'(u))`. -/
theorem comp (h : IsLegendreCurveOn γ ν I) {J : Set ℝ} {φ : ℝ → ℝ}
    (hJ : UniqueDiffOn ℝ J) (hφ : ContDiffOn ℝ ∞ φ J) (hmap : Set.MapsTo φ J I) :
    IsLegendreCurveOn (γ ∘ φ) (ν ∘ φ) J ∧
      (∀ u ∈ J, legendreCurvatureLOn (ν ∘ φ) J u =
        legendreCurvatureLOn ν I (φ u) * derivWithin φ J u) ∧
      (∀ u ∈ J, legendreCurvatureBetaOn (γ ∘ φ) (ν ∘ φ) J u =
        legendreCurvatureBetaOn γ ν I (φ u) * derivWithin φ J u) := by
  have hdφ : ∀ u ∈ J, HasDerivWithinAt φ (derivWithin φ J u) J u :=
    fun u hu ↦ (hφ.differentiableOn (by simp) u hu).hasDerivWithinAt
  have hdγ : ∀ u ∈ J, derivWithin (γ ∘ φ) J u = derivWithin φ J u • derivWithin γ I (φ u) :=
    fun u hu ↦ ((h.hasDerivWithinAt_curve (hmap hu)).scomp u (hdφ u hu) hmap).derivWithin (hJ u hu)
  have hdν : ∀ u ∈ J, derivWithin (ν ∘ φ) J u = derivWithin φ J u • derivWithin ν I (φ u) :=
    fun u hu ↦ ((h.hasDerivWithinAt_normal (hmap hu)).scomp u (hdφ u hu) hmap).derivWithin (hJ u hu)
  have hleg : IsLegendreCurveOn (γ ∘ φ) (ν ∘ φ) J := by
    refine ⟨h.contDiffOn_curve.comp hφ hmap, h.contDiffOn_normal.comp hφ hmap,
      fun u hu ↦ h.norm_normal (hmap hu), fun u hu ↦ ?_⟩
    change inner ℝ (derivWithin (γ ∘ φ) J u) (ν (φ u)) = 0
    rw [hdγ u hu, inner_smul_left, h.inner_derivWithin_normal (hmap hu), mul_zero]
  refine ⟨hleg, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [legendreCurvatureLOn_def, hdν u hu, inner_smul_left,
      legendreMovingNormal_def, Function.comp_apply, ← legendreMovingNormal_def,
      ← legendreCurvatureLOn_def, starRingEnd_apply, star_trivial, mul_comm]
  · rw [legendreCurvatureBetaOn_def, hdγ u hu, inner_smul_left,
      legendreMovingNormal_def, Function.comp_apply, ← legendreMovingNormal_def,
      ← legendreCurvatureBetaOn_def, starRingEnd_apply, star_trivial, mul_comm]

/-- **Normal reversal**: `(γ, -ν)` is a Legendre curve on `I` with curvatures `(ℓ, -β)`. -/
theorem neg_normal (h : IsLegendreCurveOn γ ν I) (hI : UniqueDiffOn ℝ I) :
    IsLegendreCurveOn γ (fun t ↦ -ν t) I ∧
      (∀ t ∈ I, legendreCurvatureLOn (fun t ↦ -ν t) I t = legendreCurvatureLOn ν I t) ∧
      (∀ t ∈ I, legendreCurvatureBetaOn γ (fun t ↦ -ν t) I t =
        -legendreCurvatureBetaOn γ ν I t) := by
  have hdν : ∀ t ∈ I, derivWithin (fun s ↦ -ν s) I t = -derivWithin ν I t :=
    fun t ht ↦ (h.hasDerivWithinAt_normal ht).neg.derivWithin (hI t ht)
  have hleg : IsLegendreCurveOn γ (fun t ↦ -ν t) I := by
    refine ⟨h.contDiffOn_curve, h.contDiffOn_normal.neg,
      fun t ht ↦ by rw [norm_neg, h.norm_normal ht], fun t ht ↦ ?_⟩
    rw [inner_neg_right, h.inner_derivWithin_normal ht, neg_zero]
  refine ⟨hleg, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [legendreCurvatureLOn_def, hdν t ht, legendreMovingNormal_def, map_neg,
      inner_neg_left, inner_neg_right, neg_neg, ← legendreMovingNormal_def,
      ← legendreCurvatureLOn_def]
  · rw [legendreCurvatureBetaOn_def, legendreMovingNormal_def, map_neg,
      inner_neg_right, ← legendreMovingNormal_def, ← legendreCurvatureBetaOn_def]

/-- **Curve negation**: `(-γ, ν)` is a Legendre curve on `I` with curvatures `(ℓ, -β)`. -/
theorem neg_curve (h : IsLegendreCurveOn γ ν I) (hI : UniqueDiffOn ℝ I) :
    IsLegendreCurveOn (fun t ↦ -γ t) ν I ∧
      (∀ t ∈ I, legendreCurvatureBetaOn (fun t ↦ -γ t) ν I t =
        -legendreCurvatureBetaOn γ ν I t) := by
  have hdγ : ∀ t ∈ I, derivWithin (fun s ↦ -γ s) I t = -derivWithin γ I t :=
    fun t ht ↦ (h.hasDerivWithinAt_curve ht).neg.derivWithin (hI t ht)
  have hleg : IsLegendreCurveOn (fun t ↦ -γ t) ν I := by
    refine ⟨h.contDiffOn_curve.neg, h.contDiffOn_normal,
      fun t ht ↦ h.norm_normal ht, fun t ht ↦ ?_⟩
    rw [hdγ t ht, inner_neg_left, h.inner_derivWithin_normal ht, neg_zero]
  refine ⟨hleg, fun t ht ↦ ?_⟩
  rw [legendreCurvatureBetaOn_def, hdγ t ht, inner_neg_left, ← legendreCurvatureBetaOn_def]

/-- **Target local diffeomorphism covariance** (Nakatsuyama and Takahashi, 2024): if
`Φ : ℝ² → ℝ²` is `C^∞` with invertible differential along `γ(I)`, then `Φ ∘ γ` becomes a
Legendre curve with unit normal `ν̃(t) = -‖DΦ_{γ(t)}(μ(t))‖⁻¹ • rot90(DΦ_{γ(t)}(μ(t)))`,
second curvature `β̃(t) = β(t) ‖DΦ_{γ(t)}(μ(t))‖`, and first curvature
`ℓ̃(t) = ⟪rot90(DΦ_{γ(t)}(μ(t))), β(t) D²Φ_{γ(t)}(μ(t), μ(t)) - ℓ(t) DΦ_{γ(t)}(ν(t))⟫ /
‖DΦ_{γ(t)}(μ(t))‖²`. -/
theorem comp_target_diffeomorph (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I)
    (hInt : I.Nontrivial) {Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΦ : ContDiff ℝ ∞ Φ) (hinv : ∀ t ∈ I, (fderiv ℝ Φ (γ t)).IsInvertible) :
    let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ fderiv ℝ Φ (γ t) (legendreMovingNormal ν t)
    let ν' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(‖V t‖⁻¹ • rot90 (V t))
    IsLegendreCurveOn (Φ ∘ γ) ν' I ∧
      (∀ t ∈ I, legendreCurvatureBetaOn (Φ ∘ γ) ν' I t =
        legendreCurvatureBetaOn γ ν I t * ‖V t‖) ∧
      (∀ t ∈ I, legendreCurvatureLOn ν' I t =
        inner ℝ (rot90 (V t))
          (legendreCurvatureBetaOn γ ν I t •
              fderiv ℝ (fderiv ℝ Φ) (γ t) (legendreMovingNormal ν t) (legendreMovingNormal ν t) -
            legendreCurvatureLOn ν I t • fderiv ℝ Φ (γ t) (ν t)) / ‖V t‖ ^ 2) := by
  intro V ν'
  have hud : UniqueDiffOn ℝ I := uniqueDiffOn_of_convex_nontrivial hI hInt
  have hV_ne : ∀ t ∈ I, V t ≠ 0 := by
    intro t ht
    obtain ⟨L, hL⟩ := hinv t ht
    intro hVz
    have hVeq : V t = L (legendreMovingNormal ν t) := by
      dsimp [V]; rw [← hL]; rfl
    apply h.legendreMovingNormal_ne_zero ht
    rw [← L.symm_apply_apply (legendreMovingNormal ν t), ← hVeq, hVz, map_zero]
  have hdf_smooth : ContDiffOn ℝ ∞ (fun t ↦ fderiv ℝ Φ (γ t)) I :=
    (hΦ.fderiv_right (by simp)).comp_contDiffOn h.contDiffOn_curve
  have hV_smooth : ContDiffOn ℝ ∞ V I :=
    hdf_smooth.clm_apply (contDiffOn_rot90 h.contDiffOn_normal)
  have hV_norm_smooth : ContDiffOn ℝ ∞ (fun t ↦ ‖V t‖) I :=
    ContDiffOn.norm ℝ hV_smooth hV_ne
  have hν'_smooth : ContDiffOn ℝ ∞ ν' I :=
    ((hV_norm_smooth.inv (fun t ht ↦ norm_ne_zero_iff.mpr (hV_ne t ht))).smul
      (contDiffOn_rot90 hV_smooth)).neg
  have hν'_norm : ∀ t ∈ I, ‖ν' t‖ = 1 := by
    intro t ht
    have hpos : 0 < ‖V t‖ := norm_pos_iff.mpr (hV_ne t ht)
    dsimp [ν']
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      rot90.norm_map, inv_mul_cancel₀ hpos.ne']
  have hμ'_eq : ∀ t ∈ I, legendreMovingNormal ν' t = ‖V t‖⁻¹ • V t := by
    intro t _
    dsimp [legendreMovingNormal, ν']
    rw [map_neg, map_smul, rot90_rot90, smul_neg, neg_neg]
  have hdγ_comp : ∀ t ∈ I, derivWithin (Φ ∘ γ) I t =
      legendreCurvatureBetaOn γ ν I t • V t := by
    intro t ht
    have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ (γ t)) (γ t) :=
      (hΦ.differentiable (by simp) (γ t)).hasFDerivAt
    have hd := hdΦ.comp_hasDerivWithinAt t (h.hasDerivWithinAt_curve ht)
    rw [h.derivWithin_curve_eq ht, map_smul] at hd
    exact hd.derivWithin (hud t ht)
  have hleg : IsLegendreCurveOn (Φ ∘ γ) ν' I := by
    refine ⟨hΦ.comp_contDiffOn h.contDiffOn_curve, hν'_smooth, hν'_norm, fun t ht ↦ ?_⟩
    rw [hdγ_comp t ht]
    dsimp [ν']
    rw [inner_smul_left, inner_neg_right, inner_smul_right, inner_self_rot90, mul_zero,
      neg_zero, mul_zero]
  have hβ_eq : ∀ t ∈ I, legendreCurvatureBetaOn (Φ ∘ γ) ν' I t =
      legendreCurvatureBetaOn γ ν I t * ‖V t‖ := by
    intro t ht
    have hpos : 0 < ‖V t‖ := norm_pos_iff.mpr (hV_ne t ht)
    rw [legendreCurvatureBetaOn_def, hdγ_comp t ht, hμ'_eq t ht,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      starRingEnd_apply, star_trivial]
    field_simp [hpos.ne']
  have hV_deriv : ∀ t ∈ I, HasDerivWithinAt V
      (legendreCurvatureBetaOn γ ν I t •
          fderiv ℝ (fderiv ℝ Φ) (γ t) (legendreMovingNormal ν t) (legendreMovingNormal ν t) -
        legendreCurvatureLOn ν I t • fderiv ℝ Φ (γ t) (ν t)) I t := by
    intro t ht
    have hddf : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (γ t)) (γ t) :=
      ((hΦ.fderiv_right (m := 1) (by simp)).differentiable (by simp) (γ t)).hasFDerivAt
    have hd_clm : HasDerivWithinAt (fun s ↦ fderiv ℝ Φ (γ s))
        ((fderiv ℝ (fderiv ℝ Φ) (γ t)) (derivWithin γ I t)) I t :=
      hddf.comp_hasDerivWithinAt t (h.hasDerivWithinAt_curve ht)
    have hd_mu : HasDerivWithinAt (legendreMovingNormal ν)
        (-legendreCurvatureLOn ν I t • ν t) I t := by
      have hd' := hasDerivWithinAt_rot90 (h.hasDerivWithinAt_normal ht)
      rw [h.derivWithin_normal_eq hI hInt ht, map_smul, legendreMovingNormal_def,
        rot90_rot90, smul_neg, ← neg_smul] at hd'
      exact hd'
    convert hd_clm.clm_apply hd_mu using 1
    rw [h.derivWithin_curve_eq ht, map_smul, smul_apply,
      map_smul, neg_smul, sub_eq_add_neg]
  refine ⟨hleg, hβ_eq, fun t ht ↦ ?_⟩
  have hpos : 0 < ‖V t‖ := norm_pos_iff.mpr (hV_ne t ht)
  let W := legendreCurvatureBetaOn γ ν I t •
      fderiv ℝ (fderiv ℝ Φ) (γ t) (legendreMovingNormal ν t) (legendreMovingNormal ν t) -
    legendreCurvatureLOn ν I t • fderiv ℝ Φ (γ t) (ν t)
  have hd_rotV : HasDerivWithinAt (fun s ↦ rot90 (V s)) (rot90 W) I t :=
    hasDerivWithinAt_rot90 (hV_deriv t ht)
  have hd_inv : DifferentiableWithinAt ℝ (fun s ↦ ‖V s‖⁻¹) I t :=
    (hV_norm_smooth.differentiableOn (by simp) t ht).inv (norm_ne_zero_iff.mpr (hV_ne t ht))
  have hd_ν' : HasDerivWithinAt ν'
      (-(‖V t‖⁻¹ • rot90 W + derivWithin (fun s ↦ ‖V s‖⁻¹) I t • rot90 (V t))) I t :=
    (hd_inv.hasDerivWithinAt.smul hd_rotV).neg
  rw [legendreCurvatureLOn_def, hd_ν'.derivWithin (hud t ht), hμ'_eq t ht,
    inner_neg_left, inner_add_left]
  have hterm2 : inner ℝ (derivWithin (fun s ↦ ‖V s‖⁻¹) I t • rot90 (V t)) (‖V t‖⁻¹ • V t) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_rot90_self, mul_zero, mul_zero]
  rw [hterm2, add_zero, inner_smul_left, inner_smul_right,
    ← inner_rot90_rot90 (rot90 W) (V t), rot90_rot90, inner_neg_left,
    real_inner_comm W (rot90 (V t)), starRingEnd_apply, star_trivial]
  field_simp [hpos.ne']

/-- **Invertible linear transformation law** (Nakatsuyama and Takahashi, 2024): for any
invertible linear map `A : ℝ² ≃ₗ[ℝ] ℝ²`, `(A ∘ γ, ν̃)` is a Legendre curve with curvatures
`ℓ̃(t) = ℓ(t) · det A / ‖A(μ(t))‖²` and `β̃(t) = β(t) · ‖A(μ(t))‖`. -/
theorem comp_linear (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I) (hInt : I.Nontrivial)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ A (legendreMovingNormal ν t)
    let ν' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(‖V t‖⁻¹ • rot90 (V t))
    IsLegendreCurveOn (A ∘ γ) ν' I ∧
      (∀ t ∈ I, legendreCurvatureBetaOn (A ∘ γ) ν' I t =
        legendreCurvatureBetaOn γ ν I t * ‖V t‖) ∧
      (∀ t ∈ I, legendreCurvatureLOn ν' I t =
        legendreCurvatureLOn ν I t * LinearMap.det A.toLinearMap / ‖V t‖ ^ 2) := by
  let Ac : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    A.toLinearMap.toContinuousLinearMap
  have hAc_apply : ∀ v, Ac v = A v := fun _ ↦ rfl
  have hAc_smooth : ContDiff ℝ ∞ Ac := Ac.contDiff
  have hAc_fderiv : ∀ x, fderiv ℝ Ac x = Ac := fun x ↦ Ac.fderiv
  have hAc_inv : ∀ t ∈ I, (fderiv ℝ Ac (γ t)).IsInvertible := by
    intro t _
    rw [hAc_fderiv]
    refine ⟨{ toLinearEquiv := A
              continuous_toFun := A.toLinearMap.continuous_of_finiteDimensional
              continuous_invFun := A.symm.toLinearMap.continuous_of_finiteDimensional }, rfl⟩
  obtain ⟨hleg, hβ, hL⟩ := h.comp_target_diffeomorph hI hInt hAc_smooth hAc_inv
  simp only [hAc_fderiv, hAc_apply] at hleg hβ hL
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet_eq : LinearMap.det A.toLinearMap =
      (LinearMap.toMatrix b b A.toLinearMap).det :=
    (LinearMap.det_toMatrix b A.toLinearMap).symm
  have hA_coord : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      A v i = LinearMap.toMatrix b b A.toLinearMap i 0 * v 0 +
        LinearMap.toMatrix b b A.toLinearMap i 1 * v 1 := by
    intro v i
    have hv : v = v 0 • b 0 + v 1 • b 1 := by
      ext k; fin_cases k <;> simp [b]
    have h0 : (A.toLinearMap (b 0)) i = LinearMap.toMatrix b b A.toLinearMap i 0 := by
      rw [LinearMap.toMatrix_apply]; simp [b]
    have h1 : (A.toLinearMap (b 1)) i = LinearMap.toMatrix b b A.toLinearMap i 1 := by
      rw [LinearMap.toMatrix_apply]; simp [b]
    calc A v i = (A.toLinearMap v) i := rfl
      _ = (A.toLinearMap (v 0 • b 0 + v 1 • b 1)) i := by rw [← hv]
      _ = v 0 * (A.toLinearMap (b 0)) i + v 1 * (A.toLinearMap (b 1)) i := by
        simp [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      _ = LinearMap.toMatrix b b A.toLinearMap i 0 * v 0 +
            LinearMap.toMatrix b b A.toLinearMap i 1 * v 1 := by
        rw [h0, h1]; ring
  have hdet_inner : ∀ t ∈ I, inner ℝ (rot90 (A (legendreMovingNormal ν t))) (-(A (ν t))) =
      LinearMap.det A.toLinearMap := by
    intro t ht
    let M := LinearMap.toMatrix b b A.toLinearMap
    have h1 : ν t 0 ^ 2 + ν t 1 ^ 2 = 1 := by
      rw [← fin2_norm_sq_eq, h.norm_normal ht, one_pow]
    have hμ0 : legendreMovingNormal ν t 0 = -ν t 1 := rot90_apply_zero (ν t)
    have hμ1 : legendreMovingNormal ν t 1 = ν t 0 := rot90_apply_one (ν t)
    rw [fin2_inner_eq, PiLp.neg_apply, PiLp.neg_apply, rot90_apply_zero, rot90_apply_one,
      hA_coord _ 0, hA_coord _ 1, hA_coord _ 0, hA_coord _ 1,
      hμ0, hμ1, hdet_eq, Matrix.det_fin_two]
    change (-(M 1 0 * -ν t 1 + M 1 1 * ν t 0)) * -(M 0 0 * ν t 0 + M 0 1 * ν t 1) +
        (M 0 0 * -ν t 1 + M 0 1 * ν t 0) * -(M 1 0 * ν t 0 + M 1 1 * ν t 1) =
      M 0 0 * M 1 1 - M 0 1 * M 1 0
    linear_combination (M 0 0 * M 1 1 - M 0 1 * M 1 0) * h1
  have hddf_zero : ∀ x, fderiv ℝ (fderiv ℝ Ac) x = 0 := by
    intro x
    have hconst : fderiv ℝ Ac = fun _ ↦ Ac := funext hAc_fderiv
    rw [hconst, fderiv_const_apply]
  refine ⟨hleg, hβ, fun t ht ↦ ?_⟩
  rw [hL t ht, hddf_zero (γ t)]
  simp only [zero_apply, smul_zero, zero_sub, inner_smul_right, ← smul_neg, hdet_inner t ht]

/-- **Coordinate swap covariance** (Nakatsuyama and Takahashi, 2024): under the planar reflection
`S(x, y) = (y, x)`, a Legendre curve `(γ, ν)` with `ν(t) = (a(t), b(t))` transforms into a
Legendre curve `(S ∘ γ, ν_swap)` with unit normal `ν_swap(t) = (-b(t), -a(t))` and Legendre
curvatures `(-ℓ(t), β(t))`. -/
theorem swap_coords (h : IsLegendreCurveOn γ ν I) (hI : Convex ℝ I) (hInt : I.Nontrivial) :
    let S : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v ↦ WithLp.toLp 2 ![v 1, v 0]
        invFun := fun v ↦ WithLp.toLp 2 ![v 1, v 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp
        left_inv := fun v ↦ by ext i; fin_cases i <;> simp
        right_inv := fun v ↦ by ext i; fin_cases i <;> simp
        norm_map' := fun v ↦ by
          change ‖(WithLp.toLp 2 ![v 1, v 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖v‖
          have hsq : ‖(WithLp.toLp 2 ![v 1, v 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [fin2_norm_sq_eq, fin2_norm_sq_eq]; simp; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![v 1, v 0] : EuclideanSpace ℝ (Fin 2)),
            norm_nonneg v] }
    let νSwap : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-ν t 1, -ν t 0]
    IsLegendreCurveOn (S ∘ γ) νSwap I ∧
      (∀ t ∈ I, legendreCurvatureLOn νSwap I t = -legendreCurvatureLOn ν I t) ∧
      (∀ t ∈ I, legendreCurvatureBetaOn (S ∘ γ) νSwap I t = legendreCurvatureBetaOn γ ν I t) := by
  intro S νSwap
  obtain ⟨hleg', hβ', hL'⟩ := h.comp_linear hI hInt S.toLinearEquiv
  have hnormV : ∀ t ∈ I, ‖S.toLinearEquiv (legendreMovingNormal ν t)‖ = 1 := by
    intro t ht
    change ‖S (legendreMovingNormal ν t)‖ = 1
    rw [S.norm_map, norm_legendreMovingNormal, h.norm_normal ht]
  have hν_eq : ∀ t ∈ I, νSwap t =
      -(‖S.toLinearEquiv (legendreMovingNormal ν t)‖⁻¹ •
        rot90 (S.toLinearEquiv (legendreMovingNormal ν t))) := by
    intro t ht
    rw [hnormV t ht, inv_one, one_smul]
    ext i; fin_cases i <;> simp [νSwap, S, legendreMovingNormal]
  have hν_congr : EqOn νSwap (fun t ↦ -(‖S.toLinearEquiv (legendreMovingNormal ν t)‖⁻¹ •
      rot90 (S.toLinearEquiv (legendreMovingNormal ν t)))) I := fun t ht ↦ hν_eq t ht
  have hdν_congr : ∀ t ∈ I, derivWithin νSwap I t =
      derivWithin (fun s ↦ -(‖S.toLinearEquiv (legendreMovingNormal ν s)‖⁻¹ •
        rot90 (S.toLinearEquiv (legendreMovingNormal ν s)))) I t :=
    fun t ht ↦ derivWithin_congr hν_congr (hν_eq t ht)
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdetS : LinearMap.det S.toLinearEquiv.toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, b, S]
  have hleg : IsLegendreCurveOn (S ∘ γ) νSwap I := by
    refine ⟨hleg'.contDiffOn_curve, hleg'.contDiffOn_normal.congr hν_congr,
      fun t ht ↦ by rw [hν_eq t ht]; exact hleg'.norm_normal ht, fun t ht ↦ ?_⟩
    rw [hν_eq t ht]
    exact hleg'.inner_derivWithin_normal ht
  refine ⟨hleg, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [legendreCurvatureLOn_def, hdν_congr t ht, legendreMovingNormal_def, hν_eq t ht]
    change legendreCurvatureLOn
      (fun t ↦ -(‖(fun t ↦ S.toLinearEquiv (legendreMovingNormal ν t)) t‖⁻¹ •
        rot90 ((fun t ↦ S.toLinearEquiv (legendreMovingNormal ν t)) t))) I t =
      -legendreCurvatureLOn ν I t
    rw [hL' t ht, hnormV t ht, hdetS]
    ring
  · rw [legendreCurvatureBetaOn_def, legendreMovingNormal_def, hν_eq t ht]
    change legendreCurvatureBetaOn (S.toLinearEquiv ∘ γ)
      (fun t ↦ -(‖(fun t ↦ S.toLinearEquiv (legendreMovingNormal ν t)) t‖⁻¹ •
        rot90 ((fun t ↦ S.toLinearEquiv (legendreMovingNormal ν t)) t))) I t =
      legendreCurvatureBetaOn γ ν I t
    rw [hβ' t ht, hnormV t ht, mul_one]

end IsLegendreCurveOn

/-! ### Section 7: Closed Legendre Curves and Intended-Domain Witnesses -/

/-- A Legendre curve `(γ, ν)` on `[a, b]` (`a < b`) is *closed* (smoothly periodic of all orders)
if `a < b`, `IsLegendreCurveOn γ ν (Set.Icc a b)`, and every iterated derivative within `[a, b]`
of `γ` and `ν` agrees at `a` and `b`. -/
def IsClosedLegendreCurve (γ ν : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : Prop :=
  a < b ∧ IsLegendreCurveOn γ ν (Set.Icc a b) ∧
    ∀ k : ℕ,
      iteratedDerivWithin k γ (Set.Icc a b) a = iteratedDerivWithin k γ (Set.Icc a b) b ∧
      iteratedDerivWithin k ν (Set.Icc a b) a = iteratedDerivWithin k ν (Set.Icc a b) b

private lemma contDiff_fin2 {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t ↦ (WithLp.toLp 2 ![f t, g t] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption)

private lemma hasDerivAt_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f s, g s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![f', g']) t := by
  convert (hf.smul_const (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).add
    (hg.smul_const (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
  · ext s i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

private lemma iteratedDeriv_comp_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ f (s + c)) t = iteratedDeriv k f (t + c) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s ↦ f (s + c)) = fun s ↦ iteratedDeriv k f (s + c) :=
      funext ih
    rw [hfun, deriv_comp_add_const]

/-- **Positive witness (unit circle with outward normal)**: `γ(t) = (cos t, sin t)` and
`ν(t) = (cos t, sin t)` form a closed Legendre immersion on `[0, 2π]` with constant Legendre
curvatures `(ℓ, β) = (1, 1)`. -/
theorem unitCircle_outward_isClosedLegendreCurve :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    IsClosedLegendreCurve γ γ 0 (2 * Real.pi) ∧
      IsLegendreImmersionOn γ γ (Set.Icc 0 (2 * Real.pi)) ∧
      (∀ t : ℝ, legendreCurvatureL γ t = 1) ∧
      (∀ t : ℝ, legendreCurvatureBeta γ γ t = 1) := by
  intro γ
  have hγ_smooth : ContDiff ℝ ∞ γ := contDiff_fin2 Real.contDiff_cos Real.contDiff_sin
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (WithLp.toLp 2 ![-Real.sin t, Real.cos t]) t :=
    fun t ↦ hasDerivAt_fin2 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := by
    intro t
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      rw [fin2_norm_sq_eq]; simp [γ, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (γ t)]
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    uniqueDiffOn_Icc Real.two_pi_pos
  have hderiv_ic : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      derivWithin γ (Set.Icc 0 (2 * Real.pi)) t = WithLp.toLp 2 ![-Real.sin t, Real.cos t] :=
    fun t ht ↦ (hγ_deriv t).hasDerivWithinAt.derivWithin (hud t ht)
  have hleg_ic : IsLegendreCurveOn γ γ (Set.Icc 0 (2 * Real.pi)) := by
    refine ⟨hγ_smooth.contDiffOn, hγ_smooth.contDiffOn, fun t _ ↦ hγ_norm t, fun t ht ↦ ?_⟩
    rw [hderiv_ic t ht, fin2_inner_eq]
    simp [γ]; ring
  have hper : ∀ t : ℝ, γ (t + 2 * Real.pi) = γ t := by
    intro t
    ext i; fin_cases i <;> simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hclosed : IsClosedLegendreCurve γ γ 0 (2 * Real.pi) := by
    refine ⟨Real.two_pi_pos, hleg_ic, fun k ↦ ?_⟩
    have h0 : iteratedDerivWithin k γ (Set.Icc 0 (2 * Real.pi)) 0 = iteratedDeriv k γ 0 :=
      iteratedDerivWithin_eq_iteratedDeriv hud (hγ_smooth.of_le (by simp)).contDiffAt
        (Set.left_mem_Icc.mpr Real.two_pi_pos.le)
    have h2pi : iteratedDerivWithin k γ (Set.Icc 0 (2 * Real.pi)) (2 * Real.pi) =
        iteratedDeriv k γ (2 * Real.pi) :=
      iteratedDerivWithin_eq_iteratedDeriv hud (hγ_smooth.of_le (by simp)).contDiffAt
        (Set.right_mem_Icc.mpr Real.two_pi_pos.le)
    have heq_it : iteratedDeriv k γ (2 * Real.pi) = iteratedDeriv k γ 0 := by
      have hfun : (fun s ↦ γ (s + 2 * Real.pi)) = γ := funext hper
      have h0' := iteratedDeriv_comp_add_const γ (2 * Real.pi) k 0
      rw [hfun, zero_add] at h0'
      exact h0'.symm
    exact ⟨h0.trans (heq_it.symm.trans h2pi.symm), h0.trans (heq_it.symm.trans h2pi.symm)⟩
  have hcurv : ∀ t : ℝ, legendreCurvatureL γ t = 1 := by
    intro t
    rw [legendreCurvatureL_def, (hγ_deriv t).deriv, legendreMovingNormal_def, fin2_inner_eq]
    simp only [rot90_apply_zero, rot90_apply_one, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination Real.sin_sq_add_cos_sq t
  refine ⟨hclosed, ⟨hleg_ic, fun t ht ↦ Or.inl ?_⟩, hcurv, hcurv⟩
  intro hz
  have hnm := congrArg norm hz
  rw [hderiv_ic t ht, norm_zero] at hnm
  have hsq : ‖(WithLp.toLp 2 ![-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [fin2_ofLp_norm_sq]; simp [Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2))]

/-- **Positive witness (unit circle with inward normal)**: `γ(t) = (cos t, sin t)` and
`ν(t) = (-cos t, -sin t)` form a closed Legendre curve on `[0, 2π]` with constant Legendre
curvatures `(ℓ, β) = (1, -1)`. -/
theorem unitCircle_inward_isClosedLegendreCurve :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    let ν : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-Real.cos t, -Real.sin t]
    IsClosedLegendreCurve γ ν 0 (2 * Real.pi) ∧
      (∀ t : ℝ, legendreCurvatureL ν t = 1) ∧
      (∀ t : ℝ, legendreCurvatureBeta γ ν t = -1) := by
  intro γ ν
  obtain ⟨⟨hpos, hleg_out, hper_out⟩, _, _, _⟩ := unitCircle_outward_isClosedLegendreCurve
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    uniqueDiffOn_Icc Real.two_pi_pos
  have hν_eq : ν = fun t ↦ -γ t := by
    ext t i; fin_cases i <;> simp [γ, ν]
  obtain ⟨hleg_in, _, _⟩ := hleg_out.neg_normal hud
  rw [← hν_eq] at hleg_in
  have hν_deriv : ∀ t : ℝ, HasDerivAt ν (WithLp.toLp 2 ![Real.sin t, -Real.cos t]) t := by
    intro t
    convert hasDerivAt_fin2 (Real.hasDerivAt_cos t).neg (Real.hasDerivAt_sin t).neg using 2
    simp
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (WithLp.toLp 2 ![-Real.sin t, Real.cos t]) t :=
    fun t ↦ hasDerivAt_fin2 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
  refine ⟨⟨hpos, hleg_in, fun k ↦ ?_⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine ⟨(hper_out k).1, ?_⟩
    rw [hν_eq]
    change iteratedDerivWithin k (-γ) (Set.Icc 0 (2 * Real.pi)) 0 =
      iteratedDerivWithin k (-γ) (Set.Icc 0 (2 * Real.pi)) (2 * Real.pi)
    rw [iteratedDerivWithin_neg γ, iteratedDerivWithin_neg γ, (hper_out k).1]
  · rw [legendreCurvatureL_def, (hν_deriv t).deriv, legendreMovingNormal_def, fin2_inner_eq]
    simp [ν]; linear_combination Real.sin_sq_add_cos_sq t
  · rw [legendreCurvatureBeta_def, (hγ_deriv t).deriv, legendreMovingNormal_def, fin2_inner_eq]
    simp [ν]; linear_combination -(Real.sin_sq_add_cos_sq t)

/-- **Positive wave-front witness with a cusp singularity (circle involute)**:
`γ(t) = (t cos t - sin t, t sin t + cos t - 1)` and `ν(t) = (cos t, sin t)` form a Legendre
immersion (hence a wave front) on `ℝ` with curvatures `(ℓ(t), β(t)) = (1, t)`, even though
`γ'(0) = 0`. -/
theorem circleInvolute_isFrontOn :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![t * Real.cos t - Real.sin t, t * Real.sin t + Real.cos t - 1]
    let ν : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    IsLegendreImmersionOn γ ν univ ∧ IsFrontOn γ univ ∧ deriv γ 0 = 0 := by
  intro γ ν
  have hγ_smooth : ContDiff ℝ ∞ γ :=
    contDiff_fin2 ((contDiff_id.mul Real.contDiff_cos).sub Real.contDiff_sin)
      (((contDiff_id.mul Real.contDiff_sin).add Real.contDiff_cos).sub contDiff_const)
  have hν_smooth : ContDiff ℝ ∞ ν := contDiff_fin2 Real.contDiff_cos Real.contDiff_sin
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (WithLp.toLp 2 ![-t * Real.sin t, t * Real.cos t]) t := by
    intro t
    have h0 : HasDerivAt (fun s : ℝ ↦ s * Real.cos s - Real.sin s) (-t * Real.sin t) t :=
      (((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)).congr_deriv
        (by simp)
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.sin s + Real.cos s - 1) (t * Real.cos t) t :=
      ((((hasDerivAt_id t).mul (Real.hasDerivAt_sin t)).add
        (Real.hasDerivAt_cos t)).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by simp)
    exact hasDerivAt_fin2 h0 h1
  have hν_deriv : ∀ t : ℝ, HasDerivAt ν (WithLp.toLp 2 ![-Real.sin t, Real.cos t]) t :=
    fun t ↦ hasDerivAt_fin2 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
  have hν_norm : ∀ t : ℝ, ‖ν t‖ = 1 := by
    intro t
    have hsq : ‖ν t‖ ^ 2 = 1 := by
      rw [fin2_norm_sq_eq]; simp [ν, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (ν t)]
  have hleg : IsLegendreCurveOn γ ν univ := by
    refine ⟨hγ_smooth.contDiffOn, hν_smooth.contDiffOn, fun t _ ↦ hν_norm t, fun t _ ↦ ?_⟩
    rw [derivWithin_univ, (hγ_deriv t).deriv, fin2_inner_eq]
    simp [ν]; ring
  have himm : IsLegendreImmersionOn γ ν univ := by
    refine ⟨hleg, fun t _ ↦ Or.inr ?_⟩
    rw [derivWithin_univ, (hν_deriv t).deriv]
    intro hz
    have hnm := congrArg norm hz
    rw [norm_zero] at hnm
    have hsq : ‖(WithLp.toLp 2 ![-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [fin2_ofLp_norm_sq]; simp [Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 2))]
  refine ⟨himm, himm.isFrontOn, ?_⟩
  rw [(hγ_deriv 0).deriv]
  ext i; fin_cases i <;> simp

/-- **Negative witness**: the line `γ(t) = (t, 0)` paired with the parallel unit vector field
`ν(t) = (1, 0)` is smooth with `‖ν(t)‖ = 1`, but fails `IsLegendreCurveOn` because
`⟪γ'(t), ν(t)⟫ = 1 ≠ 0`. -/
theorem not_isLegendreCurveOn_parallel_line :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
    let ν : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    ¬ IsLegendreCurveOn γ ν univ := by
  intro γ ν hleg
  have horth := hleg.deriv_inner_normal_eq_zero (t := 0) (by simp)
  have hγ_deriv : HasDerivAt γ (WithLp.toLp 2 ![1, 0]) 0 :=
    hasDerivAt_fin2 (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [hγ_deriv.deriv, fin2_inner_eq] at horth
  simp [ν] at horth

end Geometry
