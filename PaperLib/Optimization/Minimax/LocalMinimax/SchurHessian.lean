/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.Gradient

/-!
# Operator Definiteness and Schur-Complement Hessians

Coordinate-free operator definiteness, finite-dimensional spectral criteria, and Schur-complement
block Hessians on real inner product and Hilbert spaces:

1. **Operator definiteness and spectral criteria**: `PaperLib.Optimization.IsPosSemidefOp`,
   `PaperLib.Optimization.IsPosDefOp`, `PaperLib.Optimization.IsNegSemidefOp`,
   `PaperLib.Optimization.IsNegDefOp`, coercivity and invertibility on finite-dimensional spaces,
   inverse sign preservation, and spectral characterizations via
   `LinearMap.IsSymmetric.eigenvalues`.
2. **Partial gradients, block Hessians, and the Schur complement**: coordinate-free
   `PaperLib.Optimization.gradFst`, `PaperLib.Optimization.gradSnd`,
   `PaperLib.Optimization.hessFstFst`, `PaperLib.Optimization.hessSndSnd`,
   `PaperLib.Optimization.hessFstSnd`, `PaperLib.Optimization.hessSndFst`, and
   `PaperLib.Optimization.schurHessian`, Schwarz symmetry and adjoint identities, and
   `PaperLib.Optimization.exists_implicitBestResponse_schurHessian`.

## Main definitions

* `PaperLib.Optimization.IsPosSemidefOp`, `PaperLib.Optimization.IsPosDefOp`,
  `PaperLib.Optimization.IsNegSemidefOp`, `PaperLib.Optimization.IsNegDefOp`: coordinate-free
  positive and negative (semi)definiteness predicates for continuous linear endomorphisms on real
  inner product spaces.
* `PaperLib.Optimization.gradFst`, `PaperLib.Optimization.gradSnd`: partial Riesz gradients
  `∇_x f(x, y)` and `∇_y f(x, y)` on real Hilbert spaces.
* `PaperLib.Optimization.hessFstFst`, `PaperLib.Optimization.hessSndSnd`,
  `PaperLib.Optimization.hessFstSnd`, `PaperLib.Optimization.hessSndFst`: partial and cross-block
  Hessian Fréchet derivative operators.
* `PaperLib.Optimization.schurHessian`: Schur-complement Hessian operator
  `∇²_{xx} f(x, y) - ∇²_{xy} f(x, y) (∇²_{yy} f(x, y))⁻¹ ∇²_{yx} f(x, y)`.

## Main results

* `PaperLib.Optimization.IsPosSemidefOp.isPosDefOp_of_injective`,
  `PaperLib.Optimization.IsNegSemidefOp.isNegDefOp_of_injective`: symmetry and injectivity upgrade
  semidefiniteness to strict definiteness.
* `PaperLib.Optimization.isSymmetric_inverse_of_isInvertible`,
  `PaperLib.Optimization.isPosSemidefOp_inverse_of_isInvertible`,
  `PaperLib.Optimization.isPosDefOp_inverse_of_isInvertible`,
  `PaperLib.Optimization.isNegSemidefOp_inverse_of_isInvertible`,
  `PaperLib.Optimization.isNegDefOp_inverse_of_isInvertible`: symmetry and definiteness
  preservation under operator inversion.
* `PaperLib.Optimization.IsPosDefOp.exists_mul_norm_sq_le`,
  `PaperLib.Optimization.IsPosDefOp.isInvertible`,
  `PaperLib.Optimization.IsNegDefOp.exists_le_neg_mul_norm_sq`,
  `PaperLib.Optimization.IsNegDefOp.isInvertible`: finite-dimensional coercivity and
  invertibility.
* `PaperLib.Optimization.isPosSemidefOp_iff_eigenvalues_nonneg`,
  `PaperLib.Optimization.isPosDefOp_iff_eigenvalues_pos`,
  `PaperLib.Optimization.isNegSemidefOp_iff_eigenvalues_nonpos`,
  `PaperLib.Optimization.isNegDefOp_iff_eigenvalues_neg`: finite-dimensional eigenvalue
  characterizations of operator definiteness.
* `PaperLib.Optimization.inner_hessFstFst_eq`, `PaperLib.Optimization.inner_hessFstSnd_eq`,
  `PaperLib.Optimization.inner_hessSndFst_eq`, `PaperLib.Optimization.inner_hessSndSnd_eq`,
  `PaperLib.Optimization.isSymmetric_hessFstFst`, `PaperLib.Optimization.isSymmetric_hessSndSnd`,
  `PaperLib.Optimization.inner_hessFstSnd_eq_inner_hessSndFst`: bilinear second-derivative
  identities, Schwarz symmetry, and cross-block Hilbert adjointness.
* `PaperLib.Optimization.isSymmetric_schurHessian`,
  `PaperLib.Optimization.isPosSemidefOp_neg_schurCorrection`,
  `PaperLib.Optimization.isPosSemidefOp_schurHessian_of_isPosSemidefOp`,
  `PaperLib.Optimization.exists_implicitBestResponse_schurHessian`: symmetry and Loewner dominance
  of the Schur-complement Hessian, and the implicit best-response envelope Hessian theorem.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
* C. Jin, P. Netrapalli, and M. I. Jordan, *What is local optimality in nonconvex-nonconcave
  minimax optimization?*, Proc. 37th International Conference on Machine Learning (ICML 2020),
  PMLR **119**, 4880–4889, arXiv:1902.00618.
* Geetika, Somya Tyagi, Bapi Chatterjee, *Federated Instrumental Variable Analysis via Federated
  Generalized Method of Moments*, arXiv:2505.21012 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology TauCeti
open scoped ContDiff InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Symmetric, positive, and negative (semi)definite operators -/

section OperatorDefiniteness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive semidefiniteness of a continuous linear endomorphism: `∀ v, 0 ≤ ⟪T v, v⟫_ℝ`. -/
@[expose] def IsPosSemidefOp (T : E →L[ℝ] E) : Prop := ∀ v : E, 0 ≤ ⟪T v, v⟫_ℝ

/-- Definitional formula for `PaperLib.Optimization.IsPosSemidefOp`. -/
theorem isPosSemidefOp_def (T : E →L[ℝ] E) :
    IsPosSemidefOp T = (∀ v : E, 0 ≤ ⟪T v, v⟫_ℝ) := rfl

/-- Characterization of `PaperLib.Optimization.IsPosSemidefOp`. -/
@[grind =]
theorem isPosSemidefOp_iff {T : E →L[ℝ] E} :
    IsPosSemidefOp T ↔ ∀ v : E, 0 ≤ ⟪T v, v⟫_ℝ := Iff.rfl

/-- Strict positive definiteness of a continuous linear endomorphism:
`∀ v ≠ 0, 0 < ⟪T v, v⟫_ℝ`. -/
@[expose] def IsPosDefOp (T : E →L[ℝ] E) : Prop := ∀ v : E, v ≠ 0 → 0 < ⟪T v, v⟫_ℝ

/-- Definitional formula for `PaperLib.Optimization.IsPosDefOp`. -/
theorem isPosDefOp_def (T : E →L[ℝ] E) :
    IsPosDefOp T = (∀ v : E, v ≠ 0 → 0 < ⟪T v, v⟫_ℝ) := rfl

/-- Characterization of `PaperLib.Optimization.IsPosDefOp`. -/
@[grind =]
theorem isPosDefOp_iff {T : E →L[ℝ] E} :
    IsPosDefOp T ↔ ∀ v : E, v ≠ 0 → 0 < ⟪T v, v⟫_ℝ := Iff.rfl

/-- Negative semidefiniteness of a continuous linear endomorphism: `∀ v, ⟪T v, v⟫_ℝ ≤ 0`. -/
@[expose] def IsNegSemidefOp (T : E →L[ℝ] E) : Prop := ∀ v : E, ⟪T v, v⟫_ℝ ≤ 0

/-- Definitional formula for `PaperLib.Optimization.IsNegSemidefOp`. -/
theorem isNegSemidefOp_def (T : E →L[ℝ] E) :
    IsNegSemidefOp T = (∀ v : E, ⟪T v, v⟫_ℝ ≤ 0) := rfl

/-- Characterization of `PaperLib.Optimization.IsNegSemidefOp`. -/
@[grind =]
theorem isNegSemidefOp_iff {T : E →L[ℝ] E} :
    IsNegSemidefOp T ↔ ∀ v : E, ⟪T v, v⟫_ℝ ≤ 0 := Iff.rfl

/-- Strict negative definiteness of a continuous linear endomorphism:
`∀ v ≠ 0, ⟪T v, v⟫_ℝ < 0`. -/
@[expose] def IsNegDefOp (T : E →L[ℝ] E) : Prop := ∀ v : E, v ≠ 0 → ⟪T v, v⟫_ℝ < 0

/-- Definitional formula for `PaperLib.Optimization.IsNegDefOp`. -/
theorem isNegDefOp_def (T : E →L[ℝ] E) :
    IsNegDefOp T = (∀ v : E, v ≠ 0 → ⟪T v, v⟫_ℝ < 0) := rfl

/-- Characterization of `PaperLib.Optimization.IsNegDefOp`. -/
@[grind =]
theorem isNegDefOp_iff {T : E →L[ℝ] E} :
    IsNegDefOp T ↔ ∀ v : E, v ≠ 0 → ⟪T v, v⟫_ℝ < 0 := Iff.rfl

/-- Negative semidefiniteness of `T` is positive semidefiniteness of `-T`. -/
theorem isNegSemidefOp_iff_neg {T : E →L[ℝ] E} : IsNegSemidefOp T ↔ IsPosSemidefOp (-T) := by
  simp only [isNegSemidefOp_iff, isPosSemidefOp_iff, neg_apply, inner_neg_left, neg_nonneg]

/-- Negative definiteness of `T` is positive definiteness of `-T`. -/
theorem isNegDefOp_iff_neg {T : E →L[ℝ] E} : IsNegDefOp T ↔ IsPosDefOp (-T) := by
  simp only [isNegDefOp_iff, isPosDefOp_iff, neg_apply, inner_neg_left, neg_pos]

/-- Positive definiteness implies positive semidefiniteness. -/
theorem IsPosDefOp.isPosSemidefOp {T : E →L[ℝ] E} (hT : IsPosDefOp T) : IsPosSemidefOp T :=
  fun v ↦ by classical exact if hv : v = 0 then by simp [hv] else (hT v hv).le

/-- Negative definiteness implies negative semidefiniteness. -/
theorem IsNegDefOp.isNegSemidefOp {T : E →L[ℝ] E} (hT : IsNegDefOp T) : IsNegSemidefOp T :=
  isNegSemidefOp_iff_neg.2 (isNegDefOp_iff_neg.1 hT).isPosSemidefOp

/-- Sum of two positive semidefinite operators is positive semidefinite. -/
theorem IsPosSemidefOp.add {T S : E →L[ℝ] E} (hT : IsPosSemidefOp T) (hS : IsPosSemidefOp S) :
    IsPosSemidefOp (T + S) := fun v ↦ by
  simpa only [add_apply, inner_add_left] using add_nonneg (hT v) (hS v)

/-- Positive definite plus positive semidefinite is positive definite. -/
theorem IsPosDefOp.add_posSemidefOp {T S : E →L[ℝ] E} (hT : IsPosDefOp T)
    (hS : IsPosSemidefOp S) : IsPosDefOp (T + S) := fun v hv ↦ by
  simpa only [add_apply, inner_add_left] using add_pos_of_pos_of_nonneg (hT v hv) (hS v)

/-- Bridge to Mathlib's `ContinuousLinearMap.IsPositive`: a real operator is positive iff it is
symmetric and `IsPosSemidefOp`. -/
theorem isPositive_iff_isSymmetric_and_isPosSemidefOp {T : E →L[ℝ] E} :
    T.IsPositive ↔ (T : E →ₗ[ℝ] E).IsSymmetric ∧ IsPosSemidefOp T := by
  rw [ContinuousLinearMap.isPositive_iff]; rfl

/-- Every positive definite operator is injective. -/
theorem IsPosDefOp.injective {T : E →L[ℝ] E} (hT : IsPosDefOp T) : Function.Injective T := by
  intro u v huv; by_contra hne
  have hpos := hT (u - v) (sub_ne_zero.2 hne)
  have hzero : T (u - v) = 0 := by rw [map_sub, huv, sub_self]
  rw [hzero, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- Every negative definite operator is injective. -/
theorem IsNegDefOp.injective {T : E →L[ℝ] E} (hT : IsNegDefOp T) : Function.Injective T :=
  fun _ _ huv ↦ (isNegDefOp_iff_neg.1 hT).injective (by simp [huv])

/-- A symmetric, positive semidefinite, injective operator is strictly positive definite. -/
theorem IsPosSemidefOp.isPosDefOp_of_injective {T : E →L[ℝ] E} (hT : IsPosSemidefOp T)
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) (hinj : Function.Injective T) : IsPosDefOp T := by
  intro v hv
  refine lt_of_le_of_ne (hT v) fun heq ↦ ?_
  have hTv_ne : T v ≠ 0 := fun h0 ↦ hv (hinj (by simpa using h0))
  have hTv_pos : 0 < ‖T v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hTv_ne)
  let M : ℝ := |⟪T (T v), T v⟫_ℝ| + 1
  have hM : 0 < M := by positivity
  let t : ℝ := -‖T v‖ ^ 2 / M
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hTv_pos) hM
  have hquad : 0 ≤ ⟪T (v + t • T v), v + t • T v⟫_ℝ := hT (v + t • T v)
  have hexp : ⟪T (v + t • T v), v + t • T v⟫_ℝ =
      ⟪T v, v⟫_ℝ + 2 * t * ‖T v‖ ^ 2 + t ^ 2 * ⟪T (T v), T v⟫_ℝ := by
    have h1 : ⟪T (T v), v⟫_ℝ = ⟪T v, T v⟫_ℝ := by simpa using hsym (T v) v
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      h1, real_inner_self_eq_norm_sq]
    ring
  have hbound : t ^ 2 * ⟪T (T v), T v⟫_ℝ ≤ t ^ 2 * |⟪T (T v), T v⟫_ℝ| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)
  have hlt : 2 * t * ‖T v‖ ^ 2 + t ^ 2 * |⟪T (T v), T v⟫_ℝ| < 0 := by
    have ht_eq : t * M = -‖T v‖ ^ 2 := div_mul_cancel₀ _ hM.ne'
    have h2 : t * (2 * ‖T v‖ ^ 2 + t * |⟪T (T v), T v⟫_ℝ|) < 0 := by
      refine mul_neg_of_neg_of_pos ht_neg ?_
      have hsub : 0 ≤ ‖T v‖ ^ 2 + t * |⟪T (T v), T v⟫_ℝ| := by
        have hM_ge : |⟪T (T v), T v⟫_ℝ| ≤ M := by simp [M]
        have hmul : -t * |⟪T (T v), T v⟫_ℝ| ≤ -t * M :=
          mul_le_mul_of_nonneg_left hM_ge (neg_nonneg.2 ht_neg.le)
        linarith [hmul]
      linarith [hsub]
    linarith
  linarith

/-- A symmetric, negative semidefinite, injective operator is strictly negative definite. -/
theorem IsNegSemidefOp.isNegDefOp_of_injective {T : E →L[ℝ] E} (hT : IsNegSemidefOp T)
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) (hinj : Function.Injective T) : IsNegDefOp T := by
  have hsym_neg : ((-T : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun u v ↦ by
    simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply, inner_neg_left,
      inner_neg_right, neg_inj]
    exact hsym u v
  exact isNegDefOp_iff_neg.2 <| (isNegSemidefOp_iff_neg.1 hT).isPosDefOp_of_injective hsym_neg
    (fun _ _ huv ↦ hinj (by simpa using neg_inj.1 huv))

/-- Any coercive lower bound `c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ` yields `c * ‖v‖ ≤ ‖T v‖`. -/
theorem mul_norm_le_norm_of_mul_norm_sq_le {T : E →L[ℝ] E} {c : ℝ}
    (hco : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) (v : E) : c * ‖v‖ ≤ ‖T v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hcs := (hco v).trans (real_inner_le_norm (T v) v)
    nlinarith

/-- If `T` is invertible, then `T.inverse` inherits symmetry from `T`. -/
theorem isSymmetric_inverse_of_isInvertible {T : E →L[ℝ] E}
    (hinv : T.IsInvertible) (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) :
    (T.inverse : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  calc ⟪T.inverse u, v⟫_ℝ
      = ⟪T.inverse u, T (T.inverse v)⟫_ℝ := by rw [hinv.self_apply_inverse]
    _ = ⟪T (T.inverse u), T.inverse v⟫_ℝ := (hsym (T.inverse u) (T.inverse v)).symm
    _ = ⟪u, T.inverse v⟫_ℝ := by rw [hinv.self_apply_inverse]

/-- Over `ℝ`, invertibility preserves `IsPosSemidefOp`. -/
theorem isPosSemidefOp_inverse_of_isInvertible {T : E →L[ℝ] E}
    (hinv : T.IsInvertible) (hT : IsPosSemidefOp T) : IsPosSemidefOp T.inverse := fun u ↦ by
  have heq : ⟪T.inverse u, u⟫_ℝ = ⟪T (T.inverse u), T.inverse u⟫_ℝ := by
    nth_rw 2 [← hinv.self_apply_inverse u]
    rw [real_inner_comm]
  exact heq ▸ hT (T.inverse u)

/-- Over `ℝ`, invertibility preserves `IsPosDefOp`. -/
theorem isPosDefOp_inverse_of_isInvertible {T : E →L[ℝ] E}
    (hinv : T.IsInvertible) (hT : IsPosDefOp T) : IsPosDefOp T.inverse := fun u hu ↦ by
  have hne : T.inverse u ≠ 0 :=
    fun h0 ↦ hu (by simpa [h0] using (hinv.self_apply_inverse u).symm)
  have heq : ⟪T.inverse u, u⟫_ℝ = ⟪T (T.inverse u), T.inverse u⟫_ℝ := by
    nth_rw 2 [← hinv.self_apply_inverse u]
    rw [real_inner_comm]
  exact heq ▸ hT (T.inverse u) hne

/-- Over `ℝ`, invertibility preserves `IsNegSemidefOp`. -/
theorem isNegSemidefOp_inverse_of_isInvertible {T : E →L[ℝ] E}
    (hinv : T.IsInvertible) (hT : IsNegSemidefOp T) : IsNegSemidefOp T.inverse := fun u ↦ by
  have heq : ⟪T.inverse u, u⟫_ℝ = ⟪T (T.inverse u), T.inverse u⟫_ℝ := by
    nth_rw 2 [← hinv.self_apply_inverse u]
    rw [real_inner_comm]
  exact heq ▸ hT (T.inverse u)

/-- Over `ℝ`, invertibility preserves `IsNegDefOp`. -/
theorem isNegDefOp_inverse_of_isInvertible {T : E →L[ℝ] E}
    (hinv : T.IsInvertible) (hT : IsNegDefOp T) : IsNegDefOp T.inverse := fun u hu ↦ by
  have hne : T.inverse u ≠ 0 :=
    fun h0 ↦ hu (by simpa [h0] using (hinv.self_apply_inverse u).symm)
  have heq : ⟪T.inverse u, u⟫_ℝ = ⟪T (T.inverse u), T.inverse u⟫_ℝ := by
    nth_rw 2 [← hinv.self_apply_inverse u]
    rw [real_inner_comm]
  exact heq ▸ hT (T.inverse u) hne

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- **Finite-dimensional quadratic coercivity** of a strictly positive definite operator. -/
theorem IsPosDefOp.exists_mul_norm_sq_le {T : E →L[ℝ] E} (hT : IsPosDefOp T) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨1, one_pos, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  have hSne : (Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩
  have hcont : ContinuousOn (fun v : E ↦ ⟪T v, v⟫_ℝ) (Metric.sphere (0 : E) 1) :=
    (T.continuous.inner continuous_id).continuousOn
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hSne hcont
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀
  refine ⟨⟪T u₀, u₀⟫_ℝ, hT u₀ hu₀_ne, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hnv.ne']
    have hle : ⟪T u₀, u₀⟫_ℝ ≤ (‖v‖ ^ 2)⁻¹ * ⟪T v, v⟫_ℝ := by
      have h : ⟪T u₀, u₀⟫_ℝ ≤ ⟪T (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫_ℝ := hmin hu
      rwa [map_smul, real_inner_smul_left, real_inner_smul_right,
        show (‖v‖⁻¹ * (‖v‖⁻¹ * ⟪T v, v⟫_ℝ)) = (‖v‖ ^ 2)⁻¹ * ⟪T v, v⟫_ℝ by
          field_simp [hnv.ne']] at h
    have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv
    exact (mul_le_mul_of_nonneg_right hle hnv2.le).trans_eq (by field_simp [hnv2.ne'])

/-- **Finite-dimensional linear coercivity** `c * ‖v‖ ≤ ‖T v‖` for `IsPosDefOp T`. -/
theorem IsPosDefOp.exists_mul_norm_le_norm {T : E →L[ℝ] E} (hT : IsPosDefOp T) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ≤ ‖T v‖ :=
  let ⟨c, hc, hco⟩ := hT.exists_mul_norm_sq_le
  ⟨c, hc, mul_norm_le_norm_of_mul_norm_sq_le hco⟩

/-- **Finite-dimensional invertibility** of a strictly positive definite operator. -/
theorem IsPosDefOp.isInvertible {T : E →L[ℝ] E} (hT : IsPosDefOp T) : T.IsInvertible := by
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨hT.injective, LinearMap.injective_iff_surjective.1 hT.injective⟩
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective T.toLinearMap hbij
  refine ⟨{ toLinearEquiv := e
            continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
            continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }, ?_⟩
  ext x; rfl

/-- **Finite-dimensional quadratic coercivity** of a strictly negative definite operator. -/
theorem IsNegDefOp.exists_le_neg_mul_norm_sq {T : E →L[ℝ] E} (hT : IsNegDefOp T) :
    ∃ c > 0, ∀ v : E, ⟪T v, v⟫_ℝ ≤ -c * ‖v‖ ^ 2 := by
  obtain ⟨c, hc, hco⟩ := (isNegDefOp_iff_neg.1 hT).exists_mul_norm_sq_le
  refine ⟨c, hc, fun v ↦ ?_⟩
  have hv := hco v
  simp only [neg_apply, inner_neg_left] at hv
  linarith

/-- **Finite-dimensional linear coercivity** `c * ‖v‖ ≤ ‖T v‖` for `IsNegDefOp T`. -/
theorem IsNegDefOp.exists_mul_norm_le_norm {T : E →L[ℝ] E} (hT : IsNegDefOp T) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ≤ ‖T v‖ := by
  obtain ⟨c, hc, hco⟩ := (isNegDefOp_iff_neg.1 hT).exists_mul_norm_le_norm
  exact ⟨c, hc, fun v ↦ by simpa using hco v⟩

/-- **Finite-dimensional invertibility** of a strictly negative definite operator. -/
theorem IsNegDefOp.isInvertible {T : E →L[ℝ] E} (hT : IsNegDefOp T) : T.IsInvertible := by
  have hinv := (isNegDefOp_iff_neg.1 hT).isInvertible
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := -(-T).inverse) ?_ ?_
  · ext x; simpa using hinv.self_apply_inverse x
  · ext x; simpa using hinv.inverse_apply_self x

omit [FiniteDimensional ℝ E] in
/-- A symmetric negative semidefinite invertible operator is strictly negative definite. -/
theorem IsNegSemidefOp.isNegDefOp_of_isInvertible {T : E →L[ℝ] E} (hT : IsNegSemidefOp T)
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) (hinv : T.IsInvertible) : IsNegDefOp T :=
  hT.isNegDefOp_of_injective hsym hinv.bijective.1

private lemma inner_eq_sum_eigenvalues_mul_sq {T : E →L[ℝ] E}
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) (u : E) :
    ⟪T u, u⟫_ℝ =
      ∑ i : Fin n, hsym.eigenvalues hn i * ((hsym.eigenvectorBasis hn).repr u i) ^ 2 := by
  let b := hsym.eigenvectorBasis hn
  rw [← b.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have happ := hsym.eigenvectorBasis_apply_self_apply hn u i
  change b.repr (T u) i = hsym.eigenvalues hn i * b.repr u i at happ
  rw [RCLike.inner_apply, conj_trivial, happ]
  ring

omit [FiniteDimensional ℝ E] in
private lemma basis_ne_zero {n : ℕ} {b : OrthonormalBasis (Fin n) ℝ E} (i : Fin n) : b i ≠ 0 := by
  intro h0
  have h1 := b.orthonormal.1 i
  rw [h0, norm_zero] at h1
  exact one_ne_zero h1.symm

private lemma inner_eigenvectorBasis_self {T : E →L[ℝ] E} (hsym : (T : E →ₗ[ℝ] E).IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n) :
    ⟪T (hsym.eigenvectorBasis hn i), hsym.eigenvectorBasis hn i⟫_ℝ = hsym.eigenvalues hn i := by
  change ⟪(T : E →ₗ[ℝ] E) (hsym.eigenvectorBasis hn i), hsym.eigenvectorBasis hn i⟫_ℝ = _
  rw [hsym.apply_eigenvectorBasis hn i, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (hsym.eigenvectorBasis hn).orthonormal.1 i, one_pow, mul_one]
  simp

/-- Spectral characterization of `IsPosSemidefOp` for symmetric operators in finite dimensions. -/
theorem isPosSemidefOp_iff_eigenvalues_nonneg {T : E →L[ℝ] E}
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    IsPosSemidefOp T ↔ ∀ i : Fin n, 0 ≤ hsym.eigenvalues hn i := by
  refine ⟨fun hT i ↦ inner_eigenvectorBasis_self hsym hn i ▸ hT _, fun hev u ↦ ?_⟩
  rw [inner_eq_sum_eigenvalues_mul_sq hsym hn u]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev i) (sq_nonneg _)

/-- Spectral characterization of `IsPosDefOp` for symmetric operators in finite dimensions. -/
theorem isPosDefOp_iff_eigenvalues_pos {T : E →L[ℝ] E}
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    IsPosDefOp T ↔ ∀ i : Fin n, 0 < hsym.eigenvalues hn i := by
  let b := hsym.eigenvectorBasis hn
  refine ⟨fun hT i ↦ inner_eigenvectorBasis_self hsym hn i ▸ hT (b i) (basis_ne_zero i),
    fun hev u hu ↦ ?_⟩
  rw [inner_eq_sum_eigenvalues_mul_sq hsym hn u]
  have hnonzero : ∃ i : Fin n, b.repr u i ≠ 0 := by
    by_contra h0; push Not at h0
    exact hu (b.repr.injective (by ext i; simpa using h0 i))
  obtain ⟨i₀, hi₀⟩ := hnonzero
  exact (mul_pos (hev i₀) (sq_pos_of_ne_zero hi₀)).trans_le <|
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hev i).le (sq_nonneg _)) (Finset.mem_univ i₀)

/-- Spectral characterization of `IsNegSemidefOp` for symmetric operators in finite dimensions. -/
theorem isNegSemidefOp_iff_eigenvalues_nonpos {T : E →L[ℝ] E}
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    IsNegSemidefOp T ↔ ∀ i : Fin n, hsym.eigenvalues hn i ≤ 0 := by
  refine ⟨fun hT i ↦ inner_eigenvectorBasis_self hsym hn i ▸ hT _, fun hev u ↦ ?_⟩
  rw [inner_eq_sum_eigenvalues_mul_sq hsym hn u]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hev i) (sq_nonneg _)

/-- Spectral characterization of `IsNegDefOp` for symmetric operators in finite dimensions. -/
theorem isNegDefOp_iff_eigenvalues_neg {T : E →L[ℝ] E}
    (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    IsNegDefOp T ↔ ∀ i : Fin n, hsym.eigenvalues hn i < 0 := by
  let b := hsym.eigenvectorBasis hn
  refine ⟨fun hT i ↦ inner_eigenvectorBasis_self hsym hn i ▸ hT (b i) (basis_ne_zero i),
    fun hev u hu ↦ ?_⟩
  rw [inner_eq_sum_eigenvalues_mul_sq hsym hn u]
  have hnonzero : ∃ i : Fin n, b.repr u i ≠ 0 := by
    by_contra h0; push Not at h0
    exact hu (b.repr.injective (by ext i; simpa using h0 i))
  obtain ⟨i₀, hi₀⟩ := hnonzero
  have hneg_term : hsym.eigenvalues hn i₀ * (b.repr u i₀) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (hev i₀) (sq_pos_of_ne_zero hi₀)
  have hsum_le : ∑ i : Fin n, hsym.eigenvalues hn i * (b.repr u i) ^ 2 ≤
      hsym.eigenvalues hn i₀ * (b.repr u i₀) ^ 2 := by
    let f_neg : Fin n → ℝ := fun i ↦ -(hsym.eigenvalues hn i * (b.repr u i) ^ 2)
    have hneg : f_neg i₀ ≤ ∑ i : Fin n, f_neg i := Finset.single_le_sum
      (fun i _ ↦ neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (hev i).le (sq_nonneg _)))
      (Finset.mem_univ i₀)
    dsimp only [f_neg] at hneg
    simp only [Finset.sum_neg_distrib] at hneg
    linarith
  exact hsum_le.trans_lt hneg_term

end FiniteDim

end OperatorDefiniteness

/-! ### 2. Partial gradients, block Hessians, and Schur complement -/

section BlockHessian

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Partial gradient `∇_x f(x, y)` with respect to the first variable. -/
@[expose] def gradFst (f : X → Y → ℝ) (x : X) (y : Y) : X := gradient (fun x' ↦ f x' y) x

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Definitional formula for `PaperLib.Optimization.gradFst`. -/
theorem gradFst_def (f : X → Y → ℝ) (x : X) (y : Y) :
    gradFst f x y = gradient (fun x' ↦ f x' y) x := rfl

/-- Partial gradient `∇_y f(x, y)` with respect to the second variable. -/
@[expose] def gradSnd (f : X → Y → ℝ) (x : X) (y : Y) : Y := gradient (f x) y

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Definitional formula for `PaperLib.Optimization.gradSnd`. -/
theorem gradSnd_def (f : X → Y → ℝ) (x : X) (y : Y) : gradSnd f x y = gradient (f x) y := rfl

/-- First-block Hessian operator `∇²_{xx} f(x, y) : X →L[ℝ] X`. -/
@[expose] def hessFstFst (f : X → Y → ℝ) (x : X) (y : Y) : X →L[ℝ] X :=
  fderiv ℝ (fun x' ↦ gradFst f x' y) x

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Definitional formula for `PaperLib.Optimization.hessFstFst`. -/
theorem hessFstFst_def (f : X → Y → ℝ) (x : X) (y : Y) :
    hessFstFst f x y = fderiv ℝ (fun x' ↦ gradFst f x' y) x := rfl

/-- Second-block Hessian operator `∇²_{yy} f(x, y) : Y →L[ℝ] Y`. -/
@[expose] def hessSndSnd (f : X → Y → ℝ) (x : X) (y : Y) : Y →L[ℝ] Y :=
  fderiv ℝ (fun y' ↦ gradSnd f x y') y

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Definitional formula for `PaperLib.Optimization.hessSndSnd`. -/
theorem hessSndSnd_def (f : X → Y → ℝ) (x : X) (y : Y) :
    hessSndSnd f x y = fderiv ℝ (fun y' ↦ gradSnd f x y') y := rfl

/-- Cross-block Hessian operator `∇²_{xy} f(x, y) : Y →L[ℝ] X` (`D_y(∇_x f)`). -/
@[expose] def hessFstSnd (f : X → Y → ℝ) (x : X) (y : Y) : Y →L[ℝ] X :=
  fderiv ℝ (fun y' ↦ gradFst f x y') y

omit [CompleteSpace Y] in
/-- Definitional formula for `PaperLib.Optimization.hessFstSnd`. -/
theorem hessFstSnd_def (f : X → Y → ℝ) (x : X) (y : Y) :
    hessFstSnd f x y = fderiv ℝ (fun y' ↦ gradFst f x y') y := rfl

/-- Cross-block Hessian operator `∇²_{yx} f(x, y) : X →L[ℝ] Y` (`D_x(∇_y f)`). -/
@[expose] def hessSndFst (f : X → Y → ℝ) (x : X) (y : Y) : X →L[ℝ] Y :=
  fderiv ℝ (fun x' ↦ gradSnd f x' y) x

omit [CompleteSpace X] in
/-- Definitional formula for `PaperLib.Optimization.hessSndFst`. -/
theorem hessSndFst_def (f : X → Y → ℝ) (x : X) (y : Y) :
    hessSndFst f x y = fderiv ℝ (fun x' ↦ gradSnd f x' y) x := rfl

/-- Schur complement Hessian operator
`∇²_{xx} f(x, y) - ∇²_{xy} f(x, y) (∇²_{yy} f(x, y))⁻¹ ∇²_{yx} f(x, y)`. -/
@[expose] def schurHessian (f : X → Y → ℝ) (x : X) (y : Y) : X →L[ℝ] X :=
  hessFstFst f x y - (hessFstSnd f x y).comp ((hessSndSnd f x y).inverse.comp (hessSndFst f x y))

/-- Definitional formula for `PaperLib.Optimization.schurHessian`. -/
theorem schurHessian_def (f : X → Y → ℝ) (x : X) (y : Y) :
    schurHessian f x y = hessFstFst f x y -
      (hessFstSnd f x y).comp ((hessSndSnd f x y).inverse.comp (hessSndFst f x y)) := rfl

omit [CompleteSpace Y] in
/-- Representation of `gradFst` via the Riesz dual of `fderiv ℝ (Function.uncurry f)` composed
with `ContinuousLinearMap.inl`. -/
theorem gradFst_eq_toDual_symm_of_differentiableAt {f : X → Y → ℝ} {x : X} {y : Y}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    gradFst f x y =
      (toDual ℝ X).symm ((fderiv ℝ (Function.uncurry f) (x, y)).comp
        (ContinuousLinearMap.inl ℝ X Y)) := by
  have hm : HasFDerivAt (fun e : X ↦ (e, y)) (ContinuousLinearMap.inl ℝ X Y) x :=
    hasFDerivAt_prodMk_left x y
  have hs : HasFDerivAt (fun x' ↦ f x' y)
      ((fderiv ℝ (Function.uncurry f) (x, y)).comp (ContinuousLinearMap.inl ℝ X Y)) x := by
    simpa [Function.comp_def] using hf.hasFDerivAt.comp x hm
  rw [gradFst_def, gradient, hs.fderiv]

omit [CompleteSpace X] in
/-- Representation of `gradSnd` via the Riesz dual of `fderiv ℝ (Function.uncurry f)` composed
with `ContinuousLinearMap.inr`. -/
theorem gradSnd_eq_toDual_symm_of_differentiableAt {f : X → Y → ℝ} {x : X} {y : Y}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    gradSnd f x y =
      (toDual ℝ Y).symm ((fderiv ℝ (Function.uncurry f) (x, y)).comp
        (ContinuousLinearMap.inr ℝ X Y)) := by
  have hm : HasFDerivAt (fun e : Y ↦ (x, e)) (ContinuousLinearMap.inr ℝ X Y) y :=
    hasFDerivAt_prodMk_right x y
  have hs : HasFDerivAt (f x)
      ((fderiv ℝ (Function.uncurry f) (x, y)).comp (ContinuousLinearMap.inr ℝ X Y)) y := by
    simpa [Function.comp_def] using hf.hasFDerivAt.comp y hm
  rw [gradSnd_def, gradient, hs.fderiv]

omit [CompleteSpace Y] in
/-- `C¹` regularity of `(x, y) ↦ gradFst f x y` at a `C²` point. -/
theorem contDiffAt_gradFst_uncurry {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) :
    ContDiffAt ℝ 1 (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, y₀) := by
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hev : (fun p : X × Y ↦ gradFst f p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
      fun p : X × Y ↦ (toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inl ℝ X Y)) :=
    hev_diff.mono fun _ hp ↦ gradFst_eq_toDual_symm_of_differentiableAt hp
  have hcomp_cd : ContDiffAt ℝ 1
      (fun p : X × Y ↦
        (fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inl ℝ X Y)) (x₀, y₀) := by
    let T := (ContinuousLinearMap.compL ℝ X (X × Y) ℝ).flip (ContinuousLinearMap.inl ℝ X Y)
    exact T.contDiff.contDiffAt.comp (x₀, y₀) (hf.fderiv_right (m := 1) (by norm_num))
  have hmap : ContDiffAt ℝ 1
      (fun p : X × Y ↦ (toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inl ℝ X Y))) (x₀, y₀) :=
    (toDual ℝ X).symm.contDiff.contDiffAt.comp (x₀, y₀) hcomp_cd
  exact hmap.congr_of_eventuallyEq hev

omit [CompleteSpace X] in
/-- `C¹` regularity of `(x, y) ↦ gradSnd f x y` at a `C²` point. -/
theorem contDiffAt_gradSnd_uncurry {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) :
    ContDiffAt ℝ 1 (fun p : X × Y ↦ gradSnd f p.1 p.2) (x₀, y₀) := by
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hev : (fun p : X × Y ↦ gradSnd f p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
      fun p : X × Y ↦ (toDual ℝ Y).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ X Y)) :=
    hev_diff.mono fun _ hp ↦ gradSnd_eq_toDual_symm_of_differentiableAt hp
  have hcomp_cd : ContDiffAt ℝ 1
      (fun p : X × Y ↦
        (fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ X Y)) (x₀, y₀) := by
    let T := (ContinuousLinearMap.compL ℝ Y (X × Y) ℝ).flip (ContinuousLinearMap.inr ℝ X Y)
    exact T.contDiff.contDiffAt.comp (x₀, y₀) (hf.fderiv_right (m := 1) (by norm_num))
  have hmap : ContDiffAt ℝ 1
      (fun p : X × Y ↦ (toDual ℝ Y).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ X Y))) (x₀, y₀) :=
    (toDual ℝ Y).symm.contDiff.contDiffAt.comp (x₀, y₀) hcomp_cd
  exact hmap.congr_of_eventuallyEq hev

omit [CompleteSpace Y] in
/-- Continuity of `gradFst` at a `C¹` point. -/
theorem continuousAt_gradFst_of_contDiffAt {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, y₀)) :
    ContinuousAt (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, y₀) := by
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero
  have hev : (fun p : X × Y ↦ gradFst f p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
      fun p : X × Y ↦ (toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inl ℝ X Y)) :=
    hev_diff.mono fun _ hp ↦ gradFst_eq_toDual_symm_of_differentiableAt hp
  have hcont : ContinuousAt
      (fun p : X × Y ↦ (toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inl ℝ X Y))) (x₀, y₀) :=
    (toDual ℝ X).symm.continuous.continuousAt.comp
      (((ContinuousLinearMap.compL ℝ X (X × Y) ℝ).flip
        (ContinuousLinearMap.inl ℝ X Y)).continuous.continuousAt.comp
        (hf.continuousAt_fderiv one_ne_zero))
  exact hcont.congr_of_eventuallyEq hev

omit [CompleteSpace X] in
/-- Continuity of `gradSnd` at a `C¹` point. -/
theorem continuousAt_gradSnd_of_contDiffAt {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (x₀, y₀)) :
    ContinuousAt (fun p : X × Y ↦ gradSnd f p.1 p.2) (x₀, y₀) := by
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero
  have hev : (fun p : X × Y ↦ gradSnd f p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
      fun p : X × Y ↦ (toDual ℝ Y).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ X Y)) :=
    hev_diff.mono fun _ hp ↦ gradSnd_eq_toDual_symm_of_differentiableAt hp
  have hcont : ContinuousAt
      (fun p : X × Y ↦ (toDual ℝ Y).symm
        ((fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ X Y))) (x₀, y₀) :=
    (toDual ℝ Y).symm.continuous.continuousAt.comp
      (((ContinuousLinearMap.compL ℝ Y (X × Y) ℝ).flip
        (ContinuousLinearMap.inr ℝ X Y)).continuous.continuousAt.comp
        (hf.continuousAt_fderiv one_ne_zero))
  exact hcont.congr_of_eventuallyEq hev

omit [CompleteSpace X] in
/-- Continuity of `hessSndSnd` at a `C²` point. -/
theorem continuousAt_hessSndSnd_of_contDiffAt {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) :
    ContinuousAt (fun p : X × Y ↦ hessSndSnd f p.1 p.2) (x₀, y₀) := by
  have hcd := contDiffAt_gradSnd_uncurry hf
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀),
      DifferentiableAt ℝ (fun q : X × Y ↦ gradSnd f q.1 q.2) p :=
    (hcd.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt one_ne_zero
  have hev : (fun p : X × Y ↦ hessSndSnd f p.1 p.2) =ᶠ[𝓝 (x₀, y₀)]
      fun p : X × Y ↦
        (fderiv ℝ (fun q : X × Y ↦ gradSnd f q.1 q.2) p).comp (ContinuousLinearMap.inr ℝ X Y) :=
    hev_diff.mono fun p hp ↦ by
      dsimp only
      rw [hessSndSnd_def]
      have hm : HasFDerivAt (fun e : Y ↦ (p.1, e)) (ContinuousLinearMap.inr ℝ X Y) p.2 :=
        hasFDerivAt_prodMk_right p.1 p.2
      exact (hp.hasFDerivAt.comp p.2 hm).fderiv
  have hcont : ContinuousAt
      (fun p : X × Y ↦
        (fderiv ℝ (fun q : X × Y ↦ gradSnd f q.1 q.2) p).comp (ContinuousLinearMap.inr ℝ X Y))
      (x₀, y₀) :=
    ((ContinuousLinearMap.compL ℝ Y (X × Y) Y).flip
      (ContinuousLinearMap.inr ℝ X Y)).continuous.continuousAt.comp
      (hcd.continuousAt_fderiv one_ne_zero)
  exact hcont.congr_of_eventuallyEq hev

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma inner_hess_block_eq {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀))
    {Z W : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {a : W} {γ : W → X × Y} {K : W →L[ℝ] X × Y} (hγ : HasFDerivAt γ K a) (hγa : γ a = (x₀, y₀))
    {J : Z →L[ℝ] X × Y} {g : W → Z}
    (hg : g =ᶠ[𝓝 a] fun w ↦ (toDual ℝ Z).symm ((fderiv ℝ (Function.uncurry f) (γ w)).comp J))
    (u : W) (v : Z) :
    ⟪fderiv ℝ g a u, v⟫_ℝ = fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x₀, y₀) (K u) (J v) := by
  have hfd_at : HasFDerivAt (fderiv ℝ (Function.uncurry f))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x₀, y₀)) (γ a) := by
    rw [hγa]
    exact hf.hasFDerivAt_fderiv le_rfl
  have hfd_comp : HasFDerivAt (fun w ↦ fderiv ℝ (Function.uncurry f) (γ w))
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x₀, y₀)).comp K) a :=
    hfd_at.comp a hγ
  have h_eval : HasFDerivAt (fun w ↦ fderiv ℝ (Function.uncurry f) (γ w) (J v))
      (((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x₀, y₀)).comp K).flip (J v)) a := by
    simpa using hfd_comp.clm_apply (hasFDerivAt_const (J v) a)
  have hev_in : (fun w ↦ ⟪g w, v⟫_ℝ) =ᶠ[𝓝 a]
      fun w ↦ fderiv ℝ (Function.uncurry f) (γ w) (J v) :=
    hg.mono fun _ hw ↦ by
      dsimp only at hw ⊢
      rw [hw, ← toDual_apply_apply, (toDual ℝ Z).apply_symm_apply]
      rfl
  have hg_diff : DifferentiableAt ℝ g a := by
    have hcompJ : DifferentiableAt ℝ (fun w ↦ (fderiv ℝ (Function.uncurry f) (γ w)).comp J) a :=
      hfd_comp.differentiableAt.clm_comp (differentiableAt_const J)
    exact ((toDual ℝ Z).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp
      a hcompJ).congr_of_eventuallyEq hg
  have h_in_g : HasFDerivAt (fun w ↦ ⟪g w, v⟫_ℝ)
      ((innerSL ℝ v).comp (fderiv ℝ g a)) a := by
    have h := (hg_diff.hasFDerivAt).inner ℝ (hasFDerivAt_const v a)
    refine h.congr_fderiv ?_
    ext x; simp [real_inner_comm]
  have hf_eq := (h_eval.congr_of_eventuallyEq hev_in).unique h_in_g
  have h_u := congrArg (fun M : W →L[ℝ] ℝ ↦ M u) hf_eq
  simpa [real_inner_comm] using h_u.symm

omit [CompleteSpace Y] in
/-- Bilinear form identity for `hessFstFst` via the second Fréchet derivative of `uncurry f`. -/
theorem inner_hessFstFst_eq {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) (u u' : X) :
    ⟪hessFstFst f x₀ y₀ u, u'⟫_ℝ =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x₀, y₀) (u, 0) (u', 0) := by
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hm : HasFDerivAt (fun e : X ↦ (e, y₀)) (ContinuousLinearMap.inl ℝ X Y) x₀ :=
    hasFDerivAt_prodMk_left x₀ y₀
  have hev : (fun x' ↦ gradFst f x' y₀) =ᶠ[𝓝 x₀]
      fun x' ↦ (toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry f) (x', y₀)).comp (ContinuousLinearMap.inl ℝ X Y)) :=
    (hm.continuousAt.eventually hev_diff).mono fun _ hx ↦
      gradFst_eq_toDual_symm_of_differentiableAt hx
  rw [hessFstFst_def]
  simpa using inner_hess_block_eq hf hm rfl hev u u'

omit [CompleteSpace Y] in
/-- Bilinear form identity for `hessFstSnd` via the second Fréchet derivative of `uncurry f`. -/
theorem inner_hessFstSnd_eq {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) (v : Y) (u' : X) :
    ⟪hessFstSnd f x₀ y₀ v, u'⟫_ℝ =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x₀, y₀) (0, v) (u', 0) := by
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hm : HasFDerivAt (fun e : Y ↦ (x₀, e)) (ContinuousLinearMap.inr ℝ X Y) y₀ :=
    hasFDerivAt_prodMk_right x₀ y₀
  have hev : (fun y' ↦ gradFst f x₀ y') =ᶠ[𝓝 y₀]
      fun y' ↦ (toDual ℝ X).symm
        ((fderiv ℝ (Function.uncurry f) (x₀, y')).comp (ContinuousLinearMap.inl ℝ X Y)) :=
    (hm.continuousAt.eventually hev_diff).mono fun _ hy ↦
      gradFst_eq_toDual_symm_of_differentiableAt hy
  rw [hessFstSnd_def]
  simpa using inner_hess_block_eq hf hm rfl hev v u'

omit [CompleteSpace X] in
/-- Bilinear form identity for `hessSndFst` via the second Fréchet derivative of `uncurry f`. -/
theorem inner_hessSndFst_eq {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) (u : X) (v' : Y) :
    ⟪hessSndFst f x₀ y₀ u, v'⟫_ℝ =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x₀, y₀) (u, 0) (0, v') := by
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hm : HasFDerivAt (fun e : X ↦ (e, y₀)) (ContinuousLinearMap.inl ℝ X Y) x₀ :=
    hasFDerivAt_prodMk_left x₀ y₀
  have hev : (fun x' ↦ gradSnd f x' y₀) =ᶠ[𝓝 x₀]
      fun x' ↦ (toDual ℝ Y).symm
        ((fderiv ℝ (Function.uncurry f) (x', y₀)).comp (ContinuousLinearMap.inr ℝ X Y)) :=
    (hm.continuousAt.eventually hev_diff).mono fun _ hx ↦
      gradSnd_eq_toDual_symm_of_differentiableAt hx
  rw [hessSndFst_def]
  simpa using inner_hess_block_eq hf hm rfl hev u v'

omit [CompleteSpace X] in
/-- Bilinear form identity for `hessSndSnd` via the second Fréchet derivative of `uncurry f`. -/
theorem inner_hessSndSnd_eq {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) (v v' : Y) :
    ⟪hessSndSnd f x₀ y₀ v, v'⟫_ℝ =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x₀, y₀) (0, v) (0, v') := by
  have hev_diff : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hm : HasFDerivAt (fun e : Y ↦ (x₀, e)) (ContinuousLinearMap.inr ℝ X Y) y₀ :=
    hasFDerivAt_prodMk_right x₀ y₀
  have hev : (fun y' ↦ gradSnd f x₀ y') =ᶠ[𝓝 y₀]
      fun y' ↦ (toDual ℝ Y).symm
        ((fderiv ℝ (Function.uncurry f) (x₀, y')).comp (ContinuousLinearMap.inr ℝ X Y)) :=
    (hm.continuousAt.eventually hev_diff).mono fun _ hy ↦
      gradSnd_eq_toDual_symm_of_differentiableAt hy
  rw [hessSndSnd_def]
  simpa using inner_hess_block_eq hf hm rfl hev v v'

omit [CompleteSpace Y] in
/-- Schwarz symmetry of `hessFstFst` at a `C²` point. -/
theorem isSymmetric_hessFstFst {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) :
    (hessFstFst f x₀ y₀ : X →ₗ[ℝ] X).IsSymmetric := fun u u' ↦ by
  change ⟪hessFstFst f x₀ y₀ u, u'⟫_ℝ = ⟪u, hessFstFst f x₀ y₀ u'⟫_ℝ
  rw [inner_hessFstFst_eq hf, real_inner_comm, inner_hessFstFst_eq hf]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (u, 0) (u', 0)

omit [CompleteSpace X] in
/-- Schwarz symmetry of `hessSndSnd` at a `C²` point. -/
theorem isSymmetric_hessSndSnd {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) :
    (hessSndSnd f x₀ y₀ : Y →ₗ[ℝ] Y).IsSymmetric := fun v v' ↦ by
  change ⟪hessSndSnd f x₀ y₀ v, v'⟫_ℝ = ⟪v, hessSndSnd f x₀ y₀ v'⟫_ℝ
  rw [inner_hessSndSnd_eq hf, real_inner_comm, inner_hessSndSnd_eq hf]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (0, v) (0, v')

/-- Exact Hilbert-space adjoint identity `⟪∇²_{xy} f(x₀, y₀) w, u⟫_ℝ = ⟪∇²_{yx} f(x₀, y₀) u, w⟫_ℝ`
at a `C²` point. -/
theorem inner_hessFstSnd_eq_inner_hessSndFst {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀)) (w : Y) (u : X) :
    ⟪hessFstSnd f x₀ y₀ w, u⟫_ℝ = ⟪hessSndFst f x₀ y₀ u, w⟫_ℝ := by
  rw [inner_hessFstSnd_eq hf, inner_hessSndFst_eq hf]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (0, w) (u, 0)

/-- Symmetry of `schurHessian` at a `C²` point where `hessSndSnd` is invertible. -/
theorem isSymmetric_schurHessian {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀))
    (hinv : (hessSndSnd f x₀ y₀).IsInvertible) :
    (schurHessian f x₀ y₀ : X →ₗ[ℝ] X).IsSymmetric := by
  intro u u'
  change ⟪schurHessian f x₀ y₀ u, u'⟫_ℝ = ⟪u, schurHessian f x₀ y₀ u'⟫_ℝ
  rw [schurHessian_def]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left, inner_sub_right]
  have h1 : ⟪hessFstFst f x₀ y₀ u, u'⟫_ℝ = ⟪u, hessFstFst f x₀ y₀ u'⟫_ℝ :=
    isSymmetric_hessFstFst hf u u'
  have h2 :
      ⟪hessFstSnd f x₀ y₀ ((hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u)), u'⟫_ℝ =
        ⟪u, hessFstSnd f x₀ y₀ ((hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u'))⟫_ℝ := by
    calc ⟪hessFstSnd f x₀ y₀ ((hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u)), u'⟫_ℝ
        = ⟪hessSndFst f x₀ y₀ u', (hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u)⟫_ℝ := by
          rw [inner_hessFstSnd_eq_inner_hessSndFst hf, real_inner_comm]
      _ = ⟪(hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u'), hessSndFst f x₀ y₀ u⟫_ℝ :=
          (isSymmetric_inverse_of_isInvertible hinv (isSymmetric_hessSndSnd hf) _ _).symm
      _ = ⟪hessSndFst f x₀ y₀ u, (hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u')⟫_ℝ :=
          real_inner_comm _ _
      _ = ⟪u, hessFstSnd f x₀ y₀ ((hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u'))⟫_ℝ := by
          rw [← inner_hessFstSnd_eq_inner_hessSndFst hf, real_inner_comm]
  rw [h1, h2]

/-- When `hessSndSnd` is invertible and negative semidefinite at a `C²` point, the negated Schur
correction `-∇²_{xy} f (∇²_{yy} f)⁻¹ ∇²_{yx} f` is positive semidefinite. -/
theorem isPosSemidefOp_neg_schurCorrection {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀))
    (hinv : (hessSndSnd f x₀ y₀).IsInvertible)
    (hneg : IsNegSemidefOp (hessSndSnd f x₀ y₀)) :
    IsPosSemidefOp
      (-((hessFstSnd f x₀ y₀).comp ((hessSndSnd f x₀ y₀).inverse.comp (hessSndFst f x₀ y₀)))) := by
  intro u
  simp only [neg_apply, ContinuousLinearMap.comp_apply, inner_neg_left]
  rw [inner_hessFstSnd_eq_inner_hessSndFst hf, real_inner_comm]
  linarith [isNegSemidefOp_inverse_of_isInvertible hinv hneg (hessSndFst f x₀ y₀ u)]

/-- If `hessFstFst` is positive semidefinite and `hessSndSnd` is invertible and negative
semidefinite, then `schurHessian` is positive semidefinite. -/
theorem isPosSemidefOp_schurHessian_of_isPosSemidefOp {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀))
    (hinv : (hessSndSnd f x₀ y₀).IsInvertible)
    (hneg : IsNegSemidefOp (hessSndSnd f x₀ y₀)) (hxx : IsPosSemidefOp (hessFstFst f x₀ y₀)) :
    IsPosSemidefOp (schurHessian f x₀ y₀) := by
  rw [schurHessian_def, sub_eq_add_neg]
  exact hxx.add (isPosSemidefOp_neg_schurCorrection hf hinv hneg)

/-- **Implicit Best-Response and Schur-Complement Envelope Theorem**: at a `C²` point `(x₀, y₀)`
with `gradSnd f x₀ y₀ = 0` and invertible `hessSndSnd f x₀ y₀`, the equation `gradSnd f x (r x) = 0`
admits a unique local `C¹` solution `r : X → Y` near `x₀` (`r x₀ = y₀`), and the critical envelope
`Φ x := f x (r x)` is `C²` at `x₀` with `gradient Φ x = gradFst f x (r x)` near `x₀` and
`hessianOperator Φ x₀ = schurHessian f x₀ y₀`. -/
theorem exists_implicitBestResponse_schurHessian {f : X → Y → ℝ} {x₀ : X} {y₀ : Y}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x₀, y₀))
    (hgs : gradSnd f x₀ y₀ = 0) (hinv : (hessSndSnd f x₀ y₀).IsInvertible) :
    ∃ r : X → Y,
      r x₀ = y₀ ∧
      ContDiffAt ℝ 1 r x₀ ∧
      HasStrictFDerivAt r (-((hessSndSnd f x₀ y₀).inverse.comp (hessSndFst f x₀ y₀))) x₀ ∧
      (∀ᶠ x in 𝓝 x₀, gradSnd f x (r x) = 0) ∧
      (∀ᶠ p : X × Y in 𝓝 (x₀, y₀), gradSnd f p.1 p.2 = 0 ↔ r p.1 = p.2) ∧
      (∀ᶠ x in 𝓝 x₀,
        HasFDerivAt (fun x' ↦ f x' (r x')) (innerSL ℝ (gradFst f x (r x))) x) ∧
      HasFDerivAt (fun x' ↦ gradient (fun x'' ↦ f x'' (r x'')) x')
        (schurHessian f x₀ y₀) x₀ ∧
      ContDiffAt ℝ 2 (fun x' ↦ f x' (r x')) x₀ ∧
      hessianOperator (fun x' ↦ f x' (r x')) x₀ = schurHessian f x₀ y₀ := by
  let G : X × Y → Y := fun p ↦ gradSnd f p.1 p.2
  have hG_cd : ContDiffAt ℝ 1 G (x₀, y₀) := contDiffAt_gradSnd_uncurry hf
  have hG_diff : DifferentiableAt ℝ G (x₀, y₀) := hG_cd.differentiableAt one_ne_zero
  have hG_inl : (fderiv ℝ G (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ X Y) =
      hessSndFst f x₀ y₀ := by
    rw [hessSndFst_def]
    have hm : HasFDerivAt (fun e : X ↦ (e, y₀)) (ContinuousLinearMap.inl ℝ X Y) x₀ :=
      hasFDerivAt_prodMk_left x₀ y₀
    exact (hG_diff.hasFDerivAt.comp x₀ hm).fderiv.symm
  have hG_inr : (fderiv ℝ G (x₀, y₀)).comp (ContinuousLinearMap.inr ℝ X Y) =
      hessSndSnd f x₀ y₀ := by
    rw [hessSndSnd_def]
    have hm : HasFDerivAt (fun e : Y ↦ (x₀, e)) (ContinuousLinearMap.inr ℝ X Y) y₀ :=
      hasFDerivAt_prodMk_right x₀ y₀
    exact (hG_diff.hasFDerivAt.comp y₀ hm).fderiv.symm
  have hinv_inr : (fderiv ℝ G (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible := by
    change ((fderiv ℝ G (x₀, y₀)).comp (ContinuousLinearMap.inr ℝ X Y)).IsInvertible
    rwa [hG_inr]
  let r : X → Y := hG_cd.implicitFunction one_ne_zero hinv_inr
  have hr_self : r x₀ = y₀ := hG_cd.implicitFunction_apply_self one_ne_zero hinv_inr
  have hr_cd : ContDiffAt ℝ 1 r x₀ := hG_cd.contDiffAt_implicitFunction one_ne_zero hinv_inr
  have hr_strict : HasStrictFDerivAt r
      (-((hessSndSnd f x₀ y₀).inverse.comp (hessSndFst f x₀ y₀))) x₀ := by
    have h := hG_cd.hasStrictFDerivAt_implicitFunction one_ne_zero hinv_inr
    rwa [show -(fderiv ℝ G (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ X Y).inverse ∘L
        (fderiv ℝ G (x₀, y₀) ∘L ContinuousLinearMap.inl ℝ X Y) =
        -((hessSndSnd f x₀ y₀).inverse.comp (hessSndFst f x₀ y₀)) by
      change -((fderiv ℝ G (x₀, y₀)).comp (ContinuousLinearMap.inr ℝ X Y)).inverse.comp
          ((fderiv ℝ G (x₀, y₀)).comp (ContinuousLinearMap.inl ℝ X Y)) = _
      rw [hG_inr, hG_inl]] at h
  have hr_eq : ∀ᶠ x in 𝓝 x₀, gradSnd f x (r x) = 0 := by
    filter_upwards [hG_cd.eventually_apply_implicitFunction one_ne_zero hinv_inr] with x hx
    simpa [G, hgs] using hx
  have hr_uniq : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), gradSnd f p.1 p.2 = 0 ↔ r p.1 = p.2 := by
    filter_upwards [hG_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv_inr] with p hp
    simpa [G, hgs] using hp
  have hr_diff_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ r x :=
    (hr_cd.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt one_ne_zero
  have hf_diff_ev : ∀ᶠ p : X × Y in 𝓝 (x₀, y₀), DifferentiableAt ℝ (Function.uncurry f) p :=
    (hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hpair_diff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ (Function.uncurry f) (x, r x) := by
    refine (continuousAt_id.prodMk hr_cd.continuousAt).tendsto.eventually ?_
    simpa [hr_self] using hf_diff_ev
  have hPhi_fderiv : ∀ᶠ x in 𝓝 x₀,
      HasFDerivAt (fun x' ↦ f x' (r x')) (innerSL ℝ (gradFst f x (r x))) x := by
    filter_upwards [hpair_diff, hr_diff_ev, hr_eq] with x hfx hrx hgx0
    have hm : HasFDerivAt (fun x' : X ↦ (x', r x'))
        ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ r x)) x :=
      (hasFDerivAt_id x).prodMk hrx.hasFDerivAt
    have hcomp : HasFDerivAt (fun x' ↦ f x' (r x'))
        ((fderiv ℝ (Function.uncurry f) (x, r x)).comp
          ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ r x))) x := by
      simpa [Function.comp_def] using hfx.hasFDerivAt.comp x hm
    refine hcomp.congr_fderiv ?_
    ext v
    have hsplit : (v, fderiv ℝ r x v) = (v, 0) + (0, fderiv ℝ r x v) := by simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply]
    rw [hsplit, map_add]
    have h1 : fderiv ℝ (Function.uncurry f) (x, r x) (v, 0) = ⟪gradFst f x (r x), v⟫_ℝ := by
      rw [gradFst_eq_toDual_symm_of_differentiableAt hfx]; simp
    have h2 : fderiv ℝ (Function.uncurry f) (x, r x) (0, fderiv ℝ r x v) =
        ⟪gradSnd f x (r x), fderiv ℝ r x v⟫_ℝ := by
      rw [gradSnd_eq_toDual_symm_of_differentiableAt hfx]; simp
    rw [h1, h2, hgx0, inner_zero_left, add_zero, real_inner_comm]
  have hPhi_grad_ev : (fun x' ↦ gradient (fun x'' ↦ f x'' (r x'')) x') =ᶠ[𝓝 x₀]
      fun x' ↦ gradFst f x' (r x') :=
    hPhi_fderiv.mono fun _ hx ↦
      (_root_.Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.2 hx).gradient
  have hGx_cd : ContDiffAt ℝ 1 (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, y₀) :=
    contDiffAt_gradFst_uncurry hf
  have hGx_diff : DifferentiableAt ℝ (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, y₀) :=
    hGx_cd.differentiableAt one_ne_zero
  have hcomp_grad : HasFDerivAt (fun x' ↦ gradFst f x' (r x'))
      ((fderiv ℝ (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, y₀)).comp
        ((ContinuousLinearMap.id ℝ X).prod
          (-((hessSndSnd f x₀ y₀).inverse.comp (hessSndFst f x₀ y₀))))) x₀ := by
    have h : HasFDerivAt (fun p : X × Y ↦ gradFst f p.1 p.2)
        (fderiv ℝ (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, y₀)) (x₀, r x₀) := by
      simpa [hr_self] using hGx_diff.hasFDerivAt
    have hm : HasFDerivAt (fun x' : X ↦ (x', r x'))
        ((ContinuousLinearMap.id ℝ X).prod
          (-((hessSndSnd f x₀ y₀).inverse.comp (hessSndFst f x₀ y₀)))) x₀ :=
      (hasFDerivAt_id x₀).prodMk hr_strict.hasFDerivAt
    exact h.comp x₀ hm
  have hGx_inl : (fderiv ℝ (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, y₀)).comp
      (ContinuousLinearMap.inl ℝ X Y) = hessFstFst f x₀ y₀ := by
    rw [hessFstFst_def]
    have hm : HasFDerivAt (fun e : X ↦ (e, y₀)) (ContinuousLinearMap.inl ℝ X Y) x₀ :=
      hasFDerivAt_prodMk_left x₀ y₀
    exact (hGx_diff.hasFDerivAt.comp x₀ hm).fderiv.symm
  have hGx_inr : (fderiv ℝ (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, y₀)).comp
      (ContinuousLinearMap.inr ℝ X Y) = hessFstSnd f x₀ y₀ := by
    rw [hessFstSnd_def]
    have hm : HasFDerivAt (fun e : Y ↦ (x₀, e)) (ContinuousLinearMap.inr ℝ X Y) y₀ :=
      hasFDerivAt_prodMk_right x₀ y₀
    exact (hGx_diff.hasFDerivAt.comp y₀ hm).fderiv.symm
  have hderiv_eq :
      (fderiv ℝ (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, y₀)).comp
        ((ContinuousLinearMap.id ℝ X).prod
          (-((hessSndSnd f x₀ y₀).inverse.comp (hessSndFst f x₀ y₀)))) =
        schurHessian f x₀ y₀ := by
    ext u
    have hsplit : (u, -((hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u))) =
        (u, 0) + (0, -((hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u))) := by simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, neg_apply, schurHessian_def, sub_apply]
    rw [hsplit, map_add]
    have h1 := congrArg (fun L : X →L[ℝ] X ↦ L u) hGx_inl
    have h2 := congrArg (fun L : Y →L[ℝ] X ↦
      L (-((hessSndSnd f x₀ y₀).inverse (hessSndFst f x₀ y₀ u)))) hGx_inr
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply] at h1 h2
    rw [h1, h2, map_neg, sub_eq_add_neg]
  have hgrad_fderiv :
      HasFDerivAt (fun x' ↦ gradient (fun x'' ↦ f x'' (r x'')) x')
        (schurHessian f x₀ y₀) x₀ := by
    rw [← hderiv_eq]
    exact hcomp_grad.congr_of_eventuallyEq hPhi_grad_ev
  have hPhi_cd2 : ContDiffAt ℝ 2 (fun x' ↦ f x' (r x')) x₀ := by
    have hGx_cd' : ContDiffAt ℝ 1 (fun p : X × Y ↦ gradFst f p.1 p.2) (x₀, r x₀) := by
      rwa [hr_self]
    have hgrad_cd1 : ContDiffAt ℝ 1 (fun x' ↦ gradFst f x' (r x')) x₀ := by
      simpa [Function.comp_def] using hGx_cd'.comp x₀ (contDiffAt_id.prodMk hr_cd)
    have hfd_cd1 : ContDiffAt ℝ 1 (fderiv ℝ (fun x' ↦ f x' (r x'))) x₀ := by
      have hev_fd : fderiv ℝ (fun x' ↦ f x' (r x')) =ᶠ[𝓝 x₀]
          fun x' ↦ innerSL ℝ (gradFst f x' (r x')) :=
        hPhi_fderiv.mono fun _ hx ↦ hx.fderiv
      have hmap : ContDiffAt ℝ 1 (fun x' ↦ innerSL ℝ (gradFst f x' (r x'))) x₀ :=
        ((toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
          x₀ hgrad_cd1).congr_of_eventuallyEq (.of_forall fun z ↦ by ext v; simp)
      exact hmap.congr_of_eventuallyEq hev_fd
    rw [show (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 from rfl,
      contDiffAt_succ_iff_hasFDerivAt (n := 1)]
    obtain ⟨u, hu, huf⟩ := (hPhi_fderiv.mono fun _ hx ↦ hx.differentiableAt.hasFDerivAt).exists_mem
    exact ⟨fderiv ℝ (fun x' ↦ f x' (r x')), ⟨u, hu, huf⟩, hfd_cd1⟩
  have hhess_eq : hessianOperator (fun x' ↦ f x' (r x')) x₀ = schurHessian f x₀ y₀ := by
    rw [← fderiv_gradient, hgrad_fderiv.fderiv]
  exact ⟨r, hr_self, hr_cd, hr_strict, hr_eq, hr_uniq, hPhi_fderiv, hgrad_fderiv, hPhi_cd2,
    hhess_eq⟩

end BlockHessian

end PaperLib.Optimization

end
