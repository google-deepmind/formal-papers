/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Optimization.FirstOrder.ConvexGradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Non-Negative Least Squares over Finite-Dimensional Euclidean Spaces

Foundational convex duality, spectral curvature, column-reduction, distance-bound, and
multi-right-hand-side theory for Non-Negative Least Squares (NNLS),
$\min_{x \in \mathbb{R}_{\ge 0}^n} \frac{1}{2}\|A x - b\|_2^2$, over finite index types $m, n$
modeled on `EuclideanSpace ℝ m`, `EuclideanSpace ℝ n`, and `ProperCone.nonnegOrthant`.

## Main declarations

- Duality, KKT, smoothness: `NNLS.primalObj`, `NNLS.primalGrad`, `NNLS.dualObj`,
  `NNLS.dualFeasible`, `NNLS.IsPrimalOptimal`, `NNLS.IsDualOptimal`, `NNLS.IsKKT`,
  `NNLS.primalObj_sub_dualObj`, `NNLS.dualObj_le_primalObj`,
  `NNLS.isKKT_iff_isPrimalOptimal_and_eq`, `NNLS.isPrimalOptimal_iff_isKKT_residual`,
  `NNLS.IsKKT.isDualOptimal`, `NNLS.hasGradientAt_primalObj`, `NNLS.hasLipschitzGrad_primalObj`.
- Column reduction & spectral curvature: `NNLS.reducedMatrix`, `NNLS.restrict`, `NNLS.zeroPad`,
  `NNLS.minSingularValSq`, `NNLS.minSingularValSq_mul_norm_sq_le`,
  `NNLS.minSingularValSq_eq_min_eigenvalue_gram`, `NNLS.minSingularValSq_pos_iff_injective`,
  `NNLS.minSingularValSq_pos_iff_det_transpose_mul_ne_zero`,
  `NNLS.strongConvexOn_primalObj_of_coercive`, `NNLS.strongConvexOn_primalObj_minSingularValSq`,
  `NNLS.existsUnique_isPrimalOptimal_of_injective`,
  `NNLS.det_transpose_mul_self_eq_zero_of_card_lt`, `NNLS.not_strictConvexOn_primalObj_of_card_lt`,
  `NNLS.not_strongConvexOn_primalObj_of_card_lt`.
- Attainment, error bounds, multi-RHS, witnesses: `NNLS.exists_isPrimalOptimal`,
  `NNLS.exists_isDualOptimal`, `NNLS.primalOptEquivOfSupportSubset`,
  `NNLS.existsUnique_isPrimalOptimal_of_support_subset`,
  `NNLS.norm_sub_sq_le_two_div_mul_primal_gap`, `NNLS.norm_sub_sq_le_two_div_mul_dual_gap`,
  `NNLS.norm_zeroPad_restrict_sub_sq_le_two_div_mul_dual_gap`, `NNLS.multiRhsObj`,
  `NNLS.IsMultiRhsOptimal`, `NNLS.isMultiRhsOptimal_iff_forall`,
  `NNLS.existsUnique_isMultiRhsOptimal_of_forall`, and `Fin 2` separation witnesses.
-/

@[expose] public section

open PaperLib.Optimization.FirstOrder
open scoped Matrix RealInnerProductSpace

namespace NNLS

/-! ### Private Euclidean matrix-vector helpers -/

private lemma inner_mulVec_eq_inner_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (ν : EuclideanSpace ℝ m) :
    ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), ν⟫ = ⟪x, WithLp.toLp 2 (Aᵀ *ᵥ ν.ofLp)⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_col_eq_transpose_mulVec {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (ν : EuclideanSpace ℝ m) (j : n) :
    ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫ = (Aᵀ *ᵥ ν.ofLp) j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_mulVec_sq_eq_inner_gram {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 = ⟪x, WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_mulVec_eq_inner_transpose]
  congr 1; ext j; simp [Matrix.mulVec_mulVec]

/-! ### Dual objective, dual feasibility, dual optimality, and Gram symmetry -/

section DualDefs
variable {m n : Type*} [Fintype m]

/-- The real Gram matrix `Aᵀ * A` is symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_transpose_mul_self (A : Matrix m n ℝ) : (Aᵀ * A).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self A

/-- Fenchel dual objective `ν ↦ -(1 / 2) * ‖ν + b‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2` for NNLS. -/
noncomputable def dualObj (b ν : EuclideanSpace ℝ m) : ℝ :=
  -(1 / 2 : ℝ) * ‖ν + b‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2

lemma dualObj_def (b ν : EuclideanSpace ℝ m) :
    dualObj b ν = -(1 / 2 : ℝ) * ‖ν + b‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 := rfl

@[simp, grind =] lemma dualObj_zero (b : EuclideanSpace ℝ m) : dualObj b 0 = 0 := by
  simp [dualObj_def]

/-- Expanded form of `NNLS.dualObj`: `dualObj b ν = -(1 / 2) * ‖ν‖ ^ 2 - ⟪b, ν⟫`. -/
theorem dualObj_eq_neg_half_norm_sq_sub_inner (b ν : EuclideanSpace ℝ m) :
    dualObj b ν = -(1 / 2 : ℝ) * ‖ν‖ ^ 2 - ⟪b, ν⟫ := by
  rw [dualObj_def, norm_add_sq_real, real_inner_comm]; ring

/-- NNLS dual feasible cone `{ν | ∀ j, 0 ≤ ⟪a_j, ν⟫}` for columns `a_j` of `A`. -/
def dualFeasible (A : Matrix m n ℝ) : Set (EuclideanSpace ℝ m) :=
  {ν | ∀ j : n, 0 ≤ ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫}

lemma dualFeasible_def (A : Matrix m n ℝ) :
    dualFeasible A = {ν | ∀ j : n, 0 ≤ ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫} := rfl

@[simp, grind =] lemma mem_dualFeasible_iff {A : Matrix m n ℝ} {ν : EuclideanSpace ℝ m} :
    ν ∈ dualFeasible A ↔ ∀ j : n, 0 ≤ ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫ := Iff.rfl

lemma zero_mem_dualFeasible (A : Matrix m n ℝ) :
    (0 : EuclideanSpace ℝ m) ∈ dualFeasible A := by simp [mem_dualFeasible_iff]

/-- Dual feasibility `ν ∈ dualFeasible A` iff `Aᵀ ν ∈ ProperCone.nonnegOrthant n`. -/
theorem mem_dualFeasible_iff_transpose_mem_nonnegOrthant {A : Matrix m n ℝ}
    {ν : EuclideanSpace ℝ m} :
    ν ∈ dualFeasible A ↔ WithLp.toLp 2 (Aᵀ *ᵥ ν.ofLp) ∈ ProperCone.nonnegOrthant n := by
  simp only [mem_dualFeasible_iff, ProperCone.mem_nonnegOrthant_iff, inner_col_eq_transpose_mulVec]

/-- Dual optimality predicate for NNLS: `ν ∈ dualFeasible A` maximizes `dualObj b`. -/
def IsDualOptimal (A : Matrix m n ℝ) (b ν : EuclideanSpace ℝ m) : Prop :=
  ν ∈ dualFeasible A ∧ ∀ μ ∈ dualFeasible A, dualObj b μ ≤ dualObj b ν

@[simp, grind =] lemma isDualOptimal_iff {A : Matrix m n ℝ} {b ν : EuclideanSpace ℝ m} :
    IsDualOptimal A b ν ↔
      ν ∈ dualFeasible A ∧ ∀ μ ∈ dualFeasible A, dualObj b μ ≤ dualObj b ν := Iff.rfl
end DualDefs

/-! ### Primal objective, KKT optimality, weak duality, and smoothness -/

section PrimalDualKKT
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The NNLS primal objective `x ↦ (1 / 2) * ‖A x - b‖ ^ 2` on `EuclideanSpace ℝ n`. -/
noncomputable def primalObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2

lemma primalObj_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    primalObj A b x = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 := rfl

lemma primalObj_nonneg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    0 ≤ primalObj A b x := by rw [primalObj_def]; positivity

lemma primalObj_eq_toEuclideanLin [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    primalObj A b x = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := rfl

/-- The Euclidean gradient `x ↦ Aᵀ (A x - b)` of `NNLS.primalObj A b`. -/
def primalGrad (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - b.ofLp))

lemma primalGrad_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    primalGrad A b x = WithLp.toLp 2 (Aᵀ *ᵥ (A *ᵥ x.ofLp - b.ofLp)) := rfl

@[simp, grind =] lemma primalGrad_apply (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (j : n) :
    (primalGrad A b x).ofLp j =
      ⟪WithLp.toLp 2 (fun i ↦ A i j), WithLp.toLp 2 (A *ᵥ x.ofLp) - b⟫ := by
  rw [primalGrad_def, inner_col_eq_transpose_mulVec]; rfl

lemma primalGrad_eq_toEuclideanLin [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    primalGrad A b x = Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) := rfl

/-- Exact quadratic expansion of `NNLS.primalObj A b` between `x` and `y`. -/
theorem primalObj_sub_primalObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x y : EuclideanSpace ℝ n) :
    primalObj A b y - primalObj A b x =
      ⟪primalGrad A b x, y - x⟫ +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖ ^ 2 := by
  have hy : WithLp.toLp 2 (A *ᵥ y.ofLp) - b =
      (WithLp.toLp 2 (A *ᵥ x.ofLp) - b) + WithLp.toLp 2 (A *ᵥ (y - x).ofLp) := by
    ext i; simp [Matrix.mulVec_sub]
  have hinner : ⟪WithLp.toLp 2 (A *ᵥ x.ofLp) - b, WithLp.toLp 2 (A *ᵥ (y - x).ofLp)⟫ =
      ⟪primalGrad A b x, y - x⟫ := by
    rw [real_inner_comm, inner_mulVec_eq_inner_transpose, real_inner_comm]; rfl
  rw [primalObj_def, primalObj_def, hy, norm_add_sq_real, hinner]; ring

/-- Primal optimality predicate for NNLS: `x ≥ 0` minimizes `primalObj A b`. -/
def IsPrimalOptimal (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : Prop :=
  x ∈ ProperCone.nonnegOrthant n ∧
    ∀ y ∈ ProperCone.nonnegOrthant n, primalObj A b x ≤ primalObj A b y

@[simp, grind =] lemma isPrimalOptimal_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} :
    IsPrimalOptimal A b x ↔
      x ∈ ProperCone.nonnegOrthant n ∧
        ∀ y ∈ ProperCone.nonnegOrthant n, primalObj A b x ≤ primalObj A b y := Iff.rfl

/-- The NNLS KKT conditions for `(x, ν)`: primal feasibility, dual feasibility, stationarity
`ν = A x - b`, and complementary slackness `x_j * ⟪a_j, ν⟫ = 0`. -/
def IsKKT (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (ν : EuclideanSpace ℝ m) : Prop :=
  x ∈ ProperCone.nonnegOrthant n ∧ ν ∈ dualFeasible A ∧
    ν = WithLp.toLp 2 (A *ᵥ x.ofLp) - b ∧
    ∀ j : n, x j * ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫ = 0

@[simp, grind =] lemma isKKT_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} {ν : EuclideanSpace ℝ m} :
    IsKKT A b x ν ↔
      x ∈ ProperCone.nonnegOrthant n ∧ ν ∈ dualFeasible A ∧
        ν = WithLp.toLp 2 (A *ᵥ x.ofLp) - b ∧
        ∀ j : n, x j * ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫ = 0 := Iff.rfl

private lemma inner_transpose_nonneg {A : Matrix m n ℝ} {x : EuclideanSpace ℝ n}
    {ν : EuclideanSpace ℝ m}
    (hx : x ∈ ProperCone.nonnegOrthant n) (hν : ν ∈ dualFeasible A) :
    0 ≤ ⟪x, WithLp.toLp 2 (Aᵀ *ᵥ ν.ofLp)⟫ := by
  rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun j _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, ← inner_col_eq_transpose_mulVec]
    exact mul_nonneg (hν j) (hx j)

private lemma inner_transpose_eq_zero {A : Matrix m n ℝ} {x : EuclideanSpace ℝ n}
    {ν : EuclideanSpace ℝ m}
    (hcs : ∀ j : n, x j * ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫ = 0) :
    ⟪x, WithLp.toLp 2 (Aᵀ *ᵥ ν.ofLp)⟫ = 0 := by
  rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, ← inner_col_eq_transpose_mulVec]
    simpa only [mul_comm] using hcs j

private lemma inner_primalGrad_sub_nonneg {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x y : EuclideanSpace ℝ n} {ν : EuclideanSpace ℝ m}
    (hres : ν = WithLp.toLp 2 (A *ᵥ x.ofLp) - b) (hν : ν ∈ dualFeasible A)
    (hcs : ∀ j : n, x j * ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫ = 0)
    (hy : y ∈ ProperCone.nonnegOrthant n) : 0 ≤ ⟪primalGrad A b x, y - x⟫ := by
  have hgrad : primalGrad A b x = WithLp.toLp 2 (Aᵀ *ᵥ ν.ofLp) := by
    ext j; rw [primalGrad_apply, ← hres, inner_col_eq_transpose_mulVec]
  rw [hgrad, real_inner_comm, inner_sub_left, inner_transpose_eq_zero hcs, sub_zero]
  exact inner_transpose_nonneg hy hν

/-- Exact duality-gap identity for NNLS:
`primalObj A b x - dualObj b ν = (1 / 2) * ‖(A x - b) - ν‖ ^ 2 + ⟪x, Aᵀ ν⟫`. -/
theorem primalObj_sub_dualObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (ν : EuclideanSpace ℝ m) :
    primalObj A b x - dualObj b ν =
      (1 / 2 : ℝ) * ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) - b) - ν‖ ^ 2 +
        ⟪x, WithLp.toLp 2 (Aᵀ *ᵥ ν.ofLp)⟫ := by
  rw [primalObj_def, dualObj_eq_neg_half_norm_sq_sub_inner,
    norm_sub_sq_real (WithLp.toLp 2 (A *ᵥ x.ofLp) - b) ν, inner_sub_left,
    ← inner_mulVec_eq_inner_transpose]; ring

/-- Weak duality for NNLS: `dualObj b ν ≤ primalObj A b x` for feasible `x` and `ν`. -/
theorem dualObj_le_primalObj {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} {ν : EuclideanSpace ℝ m}
    (hx : x ∈ ProperCone.nonnegOrthant n) (hν : ν ∈ dualFeasible A) :
    dualObj b ν ≤ primalObj A b x := by
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) - b) - ν‖ ^ 2 := by
    positivity
  linarith [primalObj_sub_dualObj A b x ν, inner_transpose_nonneg hx hν]

/-- KKT optimality equivalence for NNLS: `(x, ν)` satisfies the KKT conditions if and only if `x`
is primal optimal and `ν = A x - b`. -/
theorem isKKT_iff_isPrimalOptimal_and_eq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (ν : EuclideanSpace ℝ m) :
    IsKKT A b x ν ↔ IsPrimalOptimal A b x ∧ ν = WithLp.toLp 2 (A *ᵥ x.ofLp) - b := by
  classical
  constructor
  · rintro ⟨hx, hν, hres, hcs⟩; refine ⟨⟨hx, fun y hy ↦ ?_⟩, hres⟩
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖ ^ 2 := by positivity
    linarith [primalObj_sub_primalObj A b x y, inner_primalGrad_sub_nonneg hres hν hcs hy]
  · rintro ⟨⟨hx, hmin⟩, rfl⟩; let ν := WithLp.toLp 2 (A *ᵥ x.ofLp) - b
    have hpert : ∀ (j : n) (s : ℝ), 0 ≤ x j + s →
        0 ≤ s * ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫ +
          (1 / 2 : ℝ) * (s ^ 2 * ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2) := fun j s hs ↦ by
      have hy : x + s • EuclideanSpace.single j (1 : ℝ) ∈ ProperCone.nonnegOrthant n :=
        fun k ↦ by
          simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
          split_ifs with hkj <;> [subst hkj; skip] <;> linarith [hx k]
      have hcol : WithLp.toLp 2 (A *ᵥ (s • EuclideanSpace.single j (1 : ℝ)).ofLp) =
          s • WithLp.toLp 2 (fun i ↦ A i j) := by
        ext i; simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hd := primalObj_sub_primalObj A b x (x + s • EuclideanSpace.single j (1 : ℝ))
      rw [add_sub_cancel_left, hcol, inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
        starRingEnd_apply, star_trivial, primalGrad_apply, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at hd; linarith [hmin _ hy]
    have hdual : ν ∈ dualFeasible A := fun j ↦ by
      by_contra hlt; push Not at hlt; let a := WithLp.toLp 2 (fun i ↦ A i j)
      have ht : 0 < -⟪a, ν⟫ / (‖a‖ ^ 2 + 1) := div_pos (neg_pos.mpr hlt) (by positivity)
      have htd : -⟪a, ν⟫ / (‖a‖ ^ 2 + 1) * (‖a‖ ^ 2 + 1) = -⟪a, ν⟫ :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith [hpert j (-⟪a, ν⟫ / (‖a‖ ^ 2 + 1)) (by linarith [hx j]), sq_nonneg ‖a‖]
    refine ⟨hx, hdual, rfl, fun j ↦ ?_⟩
    by_cases hxj : x j = 0
    · rw [hxj, zero_mul]
    · suffices h0 : ⟪WithLp.toLp 2 (fun i ↦ A i j), ν⟫ = 0 by rw [h0, mul_zero]
      refine le_antisymm ?_ (hdual j); by_contra hgt; push Not at hgt
      let a := WithLp.toLp 2 (fun i ↦ A i j); let t := min (x j) (⟪a, ν⟫ / (‖a‖ ^ 2 + 1))
      have ht : 0 < t := lt_min (lt_of_le_of_ne (hx j) (Ne.symm hxj)) (div_pos hgt (by positivity))
      have htq : t * (‖a‖ ^ 2 + 1) ≤ ⟪a, ν⟫ :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith [hpert j (-t) (by linarith [min_le_left (x j) (⟪a, ν⟫ / (‖a‖ ^ 2 + 1))]),
        sq_nonneg ‖a‖]

/-- Primal optimality of `x` is equivalent to the KKT conditions for `(x, A x - b)`. -/
theorem isPrimalOptimal_iff_isKKT_residual (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    IsPrimalOptimal A b x ↔ IsKKT A b x (WithLp.toLp 2 (A *ᵥ x.ofLp) - b) := by
  rw [isKKT_iff_isPrimalOptimal_and_eq]; exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

/-- Every KKT pair `(x, ν)` attains zero duality gap `primalObj A b x = dualObj b ν`. -/
theorem IsKKT.primalObj_eq_dualObj {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} {ν : EuclideanSpace ℝ m} (h : IsKKT A b x ν) :
    primalObj A b x = dualObj b ν := by
  have hgap := primalObj_sub_dualObj A b x ν
  rw [← h.2.2.1, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    inner_transpose_eq_zero h.2.2.2, add_zero] at hgap; linarith

/-- Every KKT dual vector `ν` is globally dual optimal (`NNLS.IsDualOptimal`). -/
theorem IsKKT.isDualOptimal {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} {ν : EuclideanSpace ℝ m} (h : IsKKT A b x ν) :
    IsDualOptimal A b ν :=
  ⟨h.2.1, fun _ hμ ↦ (dualObj_le_primalObj h.1 hμ).trans_eq h.primalObj_eq_dualObj⟩

/-- The residual `A x - b` of any primal optimal point `x` is globally dual optimal. -/
theorem IsPrimalOptimal.isDualOptimal_residual {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} (hx : IsPrimalOptimal A b x) :
    IsDualOptimal A b (WithLp.toLp 2 (A *ᵥ x.ofLp) - b) :=
  ((isPrimalOptimal_iff_isKKT_residual A b x).mp hx).isDualOptimal

/-- Fréchet differentiability of `NNLS.primalObj A b` with derivative
`innerSL ℝ (primalGrad A b x)`. -/
theorem hasFDerivAt_primalObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    HasFDerivAt (primalObj A b) (innerSL ℝ (primalGrad A b x)) x := by
  classical
  let T := A.toEuclideanLin.toContinuousLinearMap; rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * ‖T‖ ^ 2)
    (g := fun h : EuclideanSpace ℝ n ↦ ‖h‖ ^ 2) (Filter.Eventually.of_forall fun h ↦ ?_))
    |>.trans_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  · have hexp := primalObj_sub_primalObj A b x (x + h); rw [add_sub_cancel_left] at hexp
    have heq : primalObj A b (x + h) - primalObj A b x - innerSL ℝ (primalGrad A b x) h =
        (1 / 2 : ℝ) * ‖T h‖ ^ 2 := by
      simp only [innerSL_apply_apply]
      change _ = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ h.ofLp)‖ ^ 2; linarith
    rw [heq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
    have hTh := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm h) 2; rw [mul_pow] at hTh; linarith
  · filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ n) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh; rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

/-- Gradient of `NNLS.primalObj A b`: `HasGradientAt (primalObj A b) (primalGrad A b x) x`. -/
theorem hasGradientAt_primalObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : HasGradientAt (primalObj A b) (primalGrad A b x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_primalObj A b x)

/-- Global $L$-smoothness of `NNLS.primalObj A b` with Lipschitz constant
`‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2`. -/
theorem hasLipschitzGrad_primalObj [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    TauCeti.HasLipschitzGrad (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2)
      (primalObj A b) (primalGrad A b) := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  refine ⟨sq_nonneg _, hasFDerivAt_primalObj A b, fun x y ↦ ?_⟩
  have hdiff : primalGrad A b x - primalGrad A b y = T.adjoint (T (x - y)) := by
    refine ext_inner_right ℝ fun z ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪primalGrad A b x - primalGrad A b y, z⟫ =
      ⟪WithLp.toLp 2 (A *ᵥ (x - y).ofLp), WithLp.toLp 2 (A *ᵥ z.ofLp)⟫
    rw [real_inner_comm (WithLp.toLp 2 (A *ᵥ z.ofLp)), inner_mulVec_eq_inner_transpose,
      real_inner_comm]; congr 1; ext j; simp [primalGrad_def, Matrix.mulVec_sub]
  rw [hdiff]
  calc ‖T.adjoint (T (x - y))‖ ≤ ‖T.adjoint‖ * ‖T (x - y)‖ := T.adjoint.le_opNorm _
    _ = ‖T‖ * ‖T (x - y)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ ‖T‖ * (‖T‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ ^ 2 * ‖x - y‖ := by ring
end PrimalDualKKT

/-! ### Column restriction and zero-padding -/

section ColumnReduction
variable {m n : Type*}

/-- Submatrix `A_S : Matrix m S ℝ` obtained by restricting the columns of `A` to `S`. -/
def reducedMatrix (A : Matrix m n ℝ) (S : Finset n) : Matrix m S ℝ := A.submatrix id Subtype.val

lemma reducedMatrix_def (A : Matrix m n ℝ) (S : Finset n) :
    reducedMatrix A S = A.submatrix id Subtype.val := rfl

@[simp, grind =] lemma reducedMatrix_apply (A : Matrix m n ℝ) (S : Finset n) (i : m) (j : S) :
    reducedMatrix A S i j = A i j.val := rfl

/-- Restricts `x : EuclideanSpace ℝ n` to the coordinate subset `S : Finset n`. -/
def restrict (S : Finset n) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun j : S ↦ x.ofLp j.val

lemma restrict_def (S : Finset n) (x : EuclideanSpace ℝ n) :
    restrict S x = WithLp.toLp 2 (fun j : S ↦ x.ofLp j.val) := rfl

@[simp, grind =] lemma restrict_apply (S : Finset n) (x : EuclideanSpace ℝ n) (j : S) :
    (restrict S x).ofLp j = x.ofLp j.val := rfl

lemma restrict_mem_nonnegOrthant (S : Finset n) {x : EuclideanSpace ℝ n}
    (hx : x ∈ ProperCone.nonnegOrthant n) : restrict S x ∈ ProperCone.nonnegOrthant S :=
  fun j ↦ hx j.val

/-- Extends `u : EuclideanSpace ℝ S` to `EuclideanSpace ℝ n` by zero-padding outside `S`. -/
def zeroPad [DecidableEq n] (S : Finset n) (u : EuclideanSpace ℝ S) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun j : n ↦ if h : j ∈ S then u.ofLp ⟨j, h⟩ else 0

lemma zeroPad_def [DecidableEq n] (S : Finset n) (u : EuclideanSpace ℝ S) :
    zeroPad S u = WithLp.toLp 2 (fun j : n ↦ if h : j ∈ S then u.ofLp ⟨j, h⟩ else 0) := rfl

@[simp, grind =] lemma zeroPad_apply [DecidableEq n] (S : Finset n) (u : EuclideanSpace ℝ S)
    (j : n) : (zeroPad S u).ofLp j = if h : j ∈ S then u.ofLp ⟨j, h⟩ else 0 := rfl

lemma zeroPad_apply_of_mem [DecidableEq n] (S : Finset n) (u : EuclideanSpace ℝ S)
    {j : n} (hj : j ∈ S) : (zeroPad S u).ofLp j = u.ofLp ⟨j, hj⟩ := dite_eq_left hj

lemma zeroPad_apply_of_notMem [DecidableEq n] (S : Finset n) (u : EuclideanSpace ℝ S)
    {j : n} (hj : j ∉ S) : (zeroPad S u).ofLp j = 0 := dite_eq_right hj

@[simp, grind =] lemma restrict_zeroPad [DecidableEq n] (S : Finset n) (u : EuclideanSpace ℝ S) :
    restrict S (zeroPad S u) = u := by ext j; simp

lemma zeroPad_sub [DecidableEq n] (S : Finset n) (u v : EuclideanSpace ℝ S) :
    zeroPad S (u - v) = zeroPad S u - zeroPad S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

lemma zeroPad_mem_nonnegOrthant_iff [DecidableEq n] (S : Finset n) (u : EuclideanSpace ℝ S) :
    zeroPad S u ∈ ProperCone.nonnegOrthant n ↔ u ∈ ProperCone.nonnegOrthant S :=
  ⟨fun h j ↦ by simpa [j.property] using h j.val, fun h j ↦ by
    by_cases hj : j ∈ S <;> [simpa [hj] using h ⟨j, hj⟩; simp [hj]]⟩

/-- If `x` vanishes outside `S`, then `zeroPad S (restrict S x) = x`. -/
theorem zeroPad_restrict_of_eq_zero [DecidableEq n] (S : Finset n) {x : EuclideanSpace ℝ n}
    (hx : ∀ j ∉ S, x j = 0) : zeroPad S (restrict S x) = x := by
  ext j; by_cases hj : j ∈ S <;> simp [hj, hx]

/-- Zero-padding preserves the Euclidean `ℓ²` norm. -/
theorem norm_zeroPad [Fintype n] [DecidableEq n] (S : Finset n) (u : EuclideanSpace ℝ S) :
    ‖zeroPad S u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_subset (Finset.subset_univ S),
    ← Finset.sum_coe_sort S fun j ↦ ((zeroPad S u).ofLp j) ^ 2]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [zeroPad_apply_of_mem S u j.property]
  · intro j _ hj; change ((zeroPad S u).ofLp j) ^ 2 = 0
    rw [zeroPad_apply_of_notMem S u hj, zero_pow two_ne_zero]

/-- Matrix-vector multiplication by `reducedMatrix A S` agrees with `A *ᵥ (zeroPad S u)`. -/
theorem reducedMatrix_mul_eq_mul_zeroPad [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (S : Finset n) (u : EuclideanSpace ℝ S) :
    WithLp.toLp 2 ((reducedMatrix A S) *ᵥ u.ofLp) =
      WithLp.toLp 2 (A *ᵥ (zeroPad S u).ofLp) := by
  ext i
  change ∑ j : S, reducedMatrix A S i j * u.ofLp j = ∑ j : n, A i j * (zeroPad S u).ofLp j
  rw [← Finset.sum_subset (Finset.subset_univ S),
    ← Finset.sum_coe_sort S fun j ↦ A i j * (zeroPad S u).ofLp j]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [reducedMatrix_apply, zeroPad_apply_of_mem S u j.property]
  · intro j _ hj; rw [zeroPad_apply_of_notMem S u hj, mul_zero]

/-- Evaluating `primalObj` on `reducedMatrix A S` at `u` equals `primalObj A b (zeroPad S u)`. -/
theorem primalObj_reducedMatrix_eq_primalObj_zeroPad [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (S : Finset n) (u : EuclideanSpace ℝ S) :
    primalObj (reducedMatrix A S) b u = primalObj A b (zeroPad S u) := by
  rw [primalObj_def, primalObj_def, reducedMatrix_mul_eq_mul_zeroPad]
end ColumnReduction

/-! ### Smallest singular value, strong convexity, and underdetermined singularity -/

section SpectralCurvature
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Squared smallest singular value of `A : Matrix m n ℝ`, defined as the infimum of
`‖A x‖ ^ 2` over the unit sphere `{x | ‖x‖ = 1}` (defaulting to `0` when `IsEmpty n`). -/
noncomputable def minSingularValSq (A : Matrix m n ℝ) : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ n ↦ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2) ''
    {x : EuclideanSpace ℝ n | ‖x‖ = 1})

lemma minSingularValSq_def (A : Matrix m n ℝ) :
    minSingularValSq A =
      sInf ((fun x : EuclideanSpace ℝ n ↦ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2) ''
        {x : EuclideanSpace ℝ n | ‖x‖ = 1}) := rfl

lemma minSingularValSq_nonneg (A : Matrix m n ℝ) : 0 ≤ minSingularValSq A :=
  Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ sq_nonneg _

/-- Rayleigh quotient lower bound: `minSingularValSq A * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2`. -/
theorem minSingularValSq_mul_norm_sq_le (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    minSingularValSq A * ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx; let u := (‖x‖)⁻¹ • x
    have hle : minSingularValSq A ≤ ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 :=
      csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ sq_nonneg _⟩
        ⟨u, by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne'], rfl⟩
    have hsc : WithLp.toLp 2 (A *ᵥ u.ofLp) =
        (‖x‖)⁻¹ • WithLp.toLp 2 (A *ᵥ x.ofLp) := by ext i; simp [u, Matrix.mulVec_smul]
    rw [hsc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow, inv_pow] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
    rwa [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'), one_mul] at hmul

private lemma gram_eigenvalue_eq_norm_sq [DecidableEq n] (A : Matrix m n ℝ) (i : n) :
    (isHermitian_transpose_mul_self A).eigenvalues i =
      ‖A.toEuclideanLin ((isHermitian_transpose_mul_self A).eigenvectorBasis i)‖ ^ 2 := by
  let hH := isHermitian_transpose_mul_self A; let v := hH.eigenvectorBasis i
  have hmv : WithLp.toLp 2 ((Aᵀ * A) *ᵥ v.ofLp) = hH.eigenvalues i • v := by
    ext j; simpa [v, Pi.smul_apply] using congrFun (hH.mulVec_eigenvectorBasis i) j
  change hH.eigenvalues i = ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2
  rw [norm_mulVec_sq_eq_inner_gram, hmv, inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]

/-- Spectral characterization: on a nonempty index type `n`, `NNLS.minSingularValSq A` equals the
minimum eigenvalue of the real symmetric Gram matrix `Aᵀ * A`. -/
theorem minSingularValSq_eq_min_eigenvalue_gram [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ) :
    minSingularValSq A =
      Finset.univ.inf' Finset.univ_nonempty (isHermitian_transpose_mul_self A).eigenvalues := by
  let hH := isHermitian_transpose_mul_self A; let e := hH.eigenvectorBasis
  let lmin := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  refine le_antisymm ?_ (le_csInf ⟨_, e i₀, e.orthonormal.1 i₀, rfl⟩ ?_)
  · have hle : minSingularValSq A ≤ ‖A.toEuclideanLin (e i₀)‖ ^ 2 :=
      csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ sq_nonneg _⟩
        ⟨e i₀, e.orthonormal.1 i₀, rfl⟩
    rwa [← gram_eigenvalue_eq_norm_sq A i₀, ← hi₀] at hle
  · rintro _ ⟨x, hx_norm, rfl⟩; dsimp only
    have hAx : WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp) =
        ∑ i : n, (⟪e i, x⟫ * hH.eigenvalues i) • e i := by
      conv_lhs => rw [(e.sum_repr' x).symm]
      change (Aᵀ * A).toEuclideanLin (∑ i : n, ⟪e i, x⟫ • e i) = _
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]
      have hmv : WithLp.toLp 2 ((Aᵀ * A) *ᵥ (e i).ofLp) = hH.eigenvalues i • e i := by
        ext j; simpa [e, Pi.smul_apply] using congrFun (hH.mulVec_eigenvectorBasis i) j
      change ⟪e i, x⟫ • WithLp.toLp 2 ((Aᵀ * A) *ᵥ (e i).ofLp) = _; rw [hmv, smul_smul]
    have hparseval : ∑ i : n, ⟪e i, x⟫ ^ 2 = 1 := by
      have hp := e.sum_sq_norm_inner_right x
      simp only [Real.norm_eq_abs, sq_abs] at hp; rw [hp, hx_norm, one_pow]
    rw [norm_mulVec_sq_eq_inner_gram, hAx, inner_sum]
    calc lmin = ∑ i : n, lmin * ⟪e i, x⟫ ^ 2 := by rw [← Finset.mul_sum, hparseval, mul_one]
      _ ≤ ∑ i : n, hH.eigenvalues i * ⟪e i, x⟫ ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
      _ = ∑ i : n, ⟪x, (⟪e i, x⟫ * hH.eigenvalues i) • e i⟫ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [inner_smul_right, real_inner_comm x (e i)]; ring

/-- On a nonempty index type `n`, `0 < minSingularValSq A` iff `A.toEuclideanLin` is injective. -/
theorem minSingularValSq_pos_iff_injective [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ) :
    0 < minSingularValSq A ↔ Function.Injective A.toEuclideanLin := by
  refine ⟨fun hpos ↦ (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun hinj ↦ ?_⟩
  · have hle : minSingularValSq A * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 :=
      minSingularValSq_mul_norm_sq_le A x
    rw [hx, norm_zero, zero_pow two_ne_zero] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  · rw [minSingularValSq_eq_min_eigenvalue_gram, Finset.lt_inf'_iff]; intro i _
    rw [gram_eigenvalue_eq_norm_sq]
    have hv_ne := (isHermitian_transpose_mul_self A).eigenvectorBasis.orthonormal.ne_zero i
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv_ne (hinj (h0.trans (map_zero _).symm)))

/-- On a nonempty index type `n`, `0 < minSingularValSq A` iff `(Aᵀ * A).det ≠ 0`. -/
theorem minSingularValSq_pos_iff_det_transpose_mul_ne_zero [DecidableEq n] [Nonempty n]
    (A : Matrix m n ℝ) : 0 < minSingularValSq A ↔ (Aᵀ * A).det ≠ 0 := by
  let hH := isHermitian_transpose_mul_self A
  have hnn : ∀ i : n, 0 ≤ hH.eigenvalues i := fun i ↦ by
    rw [gram_eigenvalue_eq_norm_sq]; positivity
  rw [minSingularValSq_eq_min_eigenvalue_gram, Finset.lt_inf'_iff, hH.det_eq_prod_eigenvalues,
    Finset.prod_ne_zero_iff]
  exact forall_congr' fun i ↦ imp_congr_right fun _ ↦
    ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hnn i) hne.symm⟩

/-- On a nonempty index type `n`, `0 < minSingularValSq A` iff `A.col` is linearly independent. -/
theorem minSingularValSq_pos_iff_linearIndependent [Nonempty n] (A : Matrix m n ℝ) :
    0 < minSingularValSq A ↔ LinearIndependent ℝ A.col := by
  classical
  rw [minSingularValSq_pos_iff_injective, ← Matrix.mulVec_injective_iff]
  exact ⟨fun h x y hxy ↦ congrArg WithLp.ofLp (h (congrArg (WithLp.toLp 2) hxy)),
    fun h x y hxy ↦ WithLp.ofLp_injective 2 (h (congrArg WithLp.ofLp hxy))⟩

/-- Coercivity implies global strong convexity of `NNLS.primalObj A b`. -/
theorem strongConvexOn_primalObj_of_coercive (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {μ : ℝ} (hcoerc : ∀ x : EuclideanSpace ℝ n,
      μ * ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2) :
    StrongConvexOn Set.univ μ (primalObj A b) := by
  rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_primalObj A b x)]
  intro x _ y _; linarith [primalObj_sub_primalObj A b x y, hcoerc (y - x)]

/-- Global strong convexity of `NNLS.primalObj A b` with modulus `NNLS.minSingularValSq A`. -/
theorem strongConvexOn_primalObj_minSingularValSq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    StrongConvexOn Set.univ (minSingularValSq A) (primalObj A b) :=
  strongConvexOn_primalObj_of_coercive A b (minSingularValSq_mul_norm_sq_le A)

/-- Injectivity of `A.toEuclideanLin` implies existence and uniqueness of the NNLS minimizer. -/
theorem existsUnique_isPrimalOptimal_of_injective [DecidableEq n] {A : Matrix m n ℝ}
    (hinj : Function.Injective A.toEuclideanLin) (b : EuclideanSpace ℝ m) :
    ∃! x : EuclideanSpace ℝ n, IsPrimalOptimal A b x := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, ⟨fun j ↦ isEmptyElim j, fun y _ ↦ by rw [Subsingleton.elim y 0]⟩,
      fun y _ ↦ Subsingleton.elim y 0⟩
  · have hμ : 0 < minSingularValSq A := (minSingularValSq_pos_iff_injective A).mpr hinj
    have hcont : Continuous (primalObj A b) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasFDerivAt_primalObj A b x).continuousAt
    have h0K : (0 : EuclideanSpace ℝ n) ∈ (ProperCone.nonnegOrthant n : Set _) ∩
        {x | primalObj A b x ≤ primalObj A b 0} :=
      ⟨(ProperCone.nonnegOrthant n).zero_mem,
        show primalObj A b 0 ≤ primalObj A b 0 from le_rfl⟩
    obtain ⟨xStar, hxStar_K, hxStar_min⟩ :=
      ((isCompact_sublevel_of_strongConvexOn hμ
          (strongConvexOn_primalObj_minSingularValSq A b) (primalObj A b 0)).inter_left
        (ProperCone.nonnegOrthant n).isClosed).exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
    have hxStar_opt : IsPrimalOptimal A b xStar := ⟨hxStar_K.1, fun y hy ↦ by
      by_cases hle : primalObj A b y ≤ primalObj A b 0
      · exact hxStar_min ⟨hy, hle⟩
      · exact (hxStar_min h0K).trans (lt_of_not_ge hle).le⟩
    refine ⟨xStar, hxStar_opt, fun y hy ↦ ?_⟩
    rcases (isPrimalOptimal_iff_isKKT_residual A b xStar).mp hxStar_opt with ⟨_, hν, _, hcs⟩
    have hnorm : ‖A.toEuclideanLin (y - xStar)‖ ^ 2 ≤ 0 := by
      change ‖WithLp.toLp 2 (A *ᵥ (y - xStar).ofLp)‖ ^ 2 ≤ 0
      linarith [primalObj_sub_primalObj A b xStar y, inner_primalGrad_sub_nonneg rfl hν hcs hy.1,
        le_antisymm (hxStar_opt.2 y hy.1) (hy.2 xStar hxStar_opt.1)]
    exact sub_eq_zero.mp (hinj ((norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hnorm (sq_nonneg _)))).trans (map_zero _).symm))

/-- Full column rank (`A.rank = Fintype.card n`) implies unique NNLS primal optimality. -/
theorem existsUnique_isPrimalOptimal_of_rank_eq {A : Matrix m n ℝ}
    (hrk : A.rank = Fintype.card n) (b : EuclideanSpace ℝ m) :
    ∃! x : EuclideanSpace ℝ n, IsPrimalOptimal A b x := by
  classical
  refine existsUnique_isPrimalOptimal_of_injective ?_ b
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hsum := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace, hrk] at hsum; omega

/-- In the underdetermined regime `Fintype.card m < Fintype.card n`, `(Aᵀ * A).det = 0`. -/
theorem det_transpose_mul_self_eq_zero_of_card_lt [DecidableEq n] (A : Matrix m n ℝ)
    (hmn : Fintype.card m < Fintype.card n) : (Aᵀ * A).det = 0 := by
  by_contra hdet
  have hrk := Matrix.rank_of_det_ne_zero hdet
  have hle := (Matrix.rank_mul_le_right Aᵀ A).trans A.rank_le_card_height; omega

/-- In the underdetermined regime `Fintype.card m < Fintype.card n`, `NNLS.primalObj A b` is not
strictly convex on `Set.univ`. -/
theorem not_strictConvexOn_primalObj_of_card_lt (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (hmn : Fintype.card m < Fintype.card n) : ¬ StrictConvexOn ℝ Set.univ (primalObj A b) := by
  classical
  intro hstrict
  have hnot_inj : ¬ Function.Injective A.toEuclideanLin := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_euclideanSpace, finrank_euclideanSpace] at hle; omega
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨v, hv0, hv_ne⟩ := hnot_inj
  have hlt := hstrict.2 (Set.mem_univ (0 : EuclideanSpace ℝ n)) (Set.mem_univ v) hv_ne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [primalObj_eq_toEuclideanLin, smul_zero, zero_add, map_smul, hv0, map_zero,
    smul_eq_mul] at hlt; linarith

/-- In the underdetermined regime `Fintype.card m < Fintype.card n`, `NNLS.primalObj A b` is not
`μ`-strongly convex on `Set.univ` for any `μ > 0`. -/
theorem not_strongConvexOn_primalObj_of_card_lt (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (hmn : Fintype.card m < Fintype.card n) {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn Set.univ μ (primalObj A b) :=
  fun hsc ↦ not_strictConvexOn_primalObj_of_card_lt A b hmn (hsc.strictConvexOn hμ)
end SpectralCurvature

/-! ### Unconditional NNLS attainment and reduced optimal-set bijection -/

section AttainmentAndReduction

private lemma exists_injective_support_mulVec_eq {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (hx : x ∈ ProperCone.nonnegOrthant n) :
    ∃ (T : Finset n) (u : EuclideanSpace ℝ T),
      Function.Injective (reducedMatrix A T).toEuclideanLin ∧ u ∈ ProperCone.nonnegOrthant T ∧
      WithLp.toLp 2 ((reducedMatrix A T) *ᵥ u.ofLp) = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  let supp (z : EuclideanSpace ℝ n) : Finset n := Finset.univ.filter fun j ↦ z j ≠ 0
  suffices h : ∀ k : ℕ, ∀ z ∈ ProperCone.nonnegOrthant n, (supp z).card = k →
      ∃ (T : Finset n) (u : EuclideanSpace ℝ T),
        Function.Injective (reducedMatrix A T).toEuclideanLin ∧
        u ∈ ProperCone.nonnegOrthant T ∧
        WithLp.toLp 2 ((reducedMatrix A T) *ᵥ u.ofLp) = WithLp.toLp 2 (A *ᵥ z.ofLp) from
    h (supp x).card x hx rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hz hcard; let S := supp z
    by_cases hinj : Function.Injective (reducedMatrix A S).toEuclideanLin
    · refine ⟨S, restrict S z, hinj, restrict_mem_nonnegOrthant S hz, ?_⟩
      rw [reducedMatrix_mul_eq_mul_zeroPad, zeroPad_restrict_of_eq_zero S]
      exact fun j hj ↦ by_contra fun hne ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    · rw [injective_iff_map_eq_zero] at hinj; push Not at hinj
      obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := hinj
      obtain ⟨j₁, hj₁⟩ : ∃ j : S, w₀ j ≠ 0 :=
        by_contra fun hall ↦ hw₀_ne (by push Not at hall; ext j; exact hall j)
      let w : EuclideanSpace ℝ S := if 0 < w₀ j₁ then w₀ else -w₀
      have hw_ker : (reducedMatrix A S).toEuclideanLin w = 0 := by
        dsimp only [w]; split_ifs <;> simp [hw₀_ker]
      let P : Finset S := Finset.univ.filter fun j : S ↦ 0 < w j
      have hP_ne : P.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by
        dsimp only [w]; split_ifs with hgt
        · exact hgt
        · simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hgt) hj₁)⟩⟩
      obtain ⟨j₀, hj₀_P, hj₀_min⟩ := P.exists_min_image (fun j : S ↦ z j.val / w j) hP_ne
      let t := z j₀.val / w j₀; have hwj₀ : 0 < w j₀ := (Finset.mem_filter.mp hj₀_P).2
      have ht_pos : 0 < t :=
        div_pos (lt_of_le_of_ne (hz j₀.val) (Ne.symm (Finset.mem_filter.mp j₀.property).2)) hwj₀
      let z' := z - t • zeroPad S w
      have hz'_nn : z' ∈ ProperCone.nonnegOrthant n := fun j ↦ by
        simp only [z', WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j ∈ S
        · rw [zeroPad_apply_of_mem S w hj]; by_cases hwp : 0 < w ⟨j, hj⟩
          · linarith [(le_div_iff₀ hwp).mp (hj₀_min ⟨j, hj⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp⟩))]
          · linarith [hz j, mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hwp)]
        · rw [zeroPad_apply_of_notMem S w hj, mul_zero, sub_zero]; exact hz j
      have hz'_mul : WithLp.toLp 2 (A *ᵥ z'.ofLp) = WithLp.toLp 2 (A *ᵥ z.ofLp) := by
        have hpw := (reducedMatrix_mul_eq_mul_zeroPad A S w).symm.trans hw_ker
        ext i; have hi := congrArg (fun v : EuclideanSpace ℝ m ↦ v.ofLp i) hpw
        simp only [WithLp.ofLp_zero, Pi.zero_apply] at hi
        simp [z', Matrix.mulVec_sub, Matrix.mulVec_smul, hi]
      have hsupp_sub : supp z' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ by
        by_contra hnotS
        have hzj0 : z j = 0 := by_contra fun hzj ↦
          hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩)
        exact (Finset.mem_filter.mp hj).2 (by
          change z.ofLp j - t * (zeroPad S w).ofLp j = 0
          rw [zeroPad_apply_of_notMem S w hnotS, mul_zero, sub_zero]; exact hzj0), fun heq ↦
        (Finset.mem_filter.mp (heq.symm ▸ j₀.property : j₀.val ∈ supp z')).2 (by
          change z.ofLp j₀.val - t * (zeroPad S w).ofLp j₀.val = 0
          rw [zeroPad_apply_of_mem S w j₀.property]; dsimp only [t]
          rw [div_mul_cancel₀ _ hwj₀.ne', sub_self])⟩
      obtain ⟨T, u, hT_inj, hu_nn, hT_eq⟩ :=
        ih (supp z').card (hcard ▸ Finset.card_lt_card hsupp_sub) z' hz'_nn rfl
      exact ⟨T, u, hT_inj, hu_nn, hT_eq.trans hz'_mul⟩

variable {m n : Type*} [Fintype m]

/-- Every finite-dimensional NNLS problem admits a global primal optimal solution. -/
theorem exists_isPrimalOptimal [Fintype n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ∃ x : EuclideanSpace ℝ n, IsPrimalOptimal A b x := by
  classical
  let L := Finset.univ.filter fun T : Finset n ↦
    Function.Injective (reducedMatrix A T).toEuclideanLin
  let optU (T : Finset n) (hT : Function.Injective (reducedMatrix A T).toEuclideanLin) :=
    Classical.choose (existsUnique_isPrimalOptimal_of_injective hT b)
  let val (T : Finset n) : ℝ :=
    if hT : Function.Injective (reducedMatrix A T).toEuclideanLin then
      primalObj (reducedMatrix A T) b (optU T hT) else 0
  obtain ⟨T₀, hT₀_L, hT₀_min⟩ := L.exists_min_image val
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, fun u v _ ↦ Subsingleton.elim u v⟩⟩
  have hT₀_inj := (Finset.mem_filter.mp hT₀_L).2
  have hoptU (T : Finset n) (hT : Function.Injective (reducedMatrix A T).toEuclideanLin) :=
    (Classical.choose_spec (existsUnique_isPrimalOptimal_of_injective hT b)).1
  refine ⟨zeroPad T₀ (optU T₀ hT₀_inj),
    (zeroPad_mem_nonnegOrthant_iff T₀ _).mpr (hoptU T₀ hT₀_inj).1, fun y hy ↦ ?_⟩
  obtain ⟨T, u, hT_inj, hu_nn, hT_eq⟩ := exists_injective_support_mulVec_eq A y hy
  have hval_le := hT₀_min T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_inj⟩)
  simp only [val, dite_eq_left hT₀_inj, dite_eq_left hT_inj] at hval_le
  calc primalObj A b (zeroPad T₀ (optU T₀ hT₀_inj))
      = primalObj (reducedMatrix A T₀) b (optU T₀ hT₀_inj) :=
        (primalObj_reducedMatrix_eq_primalObj_zeroPad A b T₀ _).symm
    _ ≤ primalObj (reducedMatrix A T) b (optU T hT_inj) := hval_le
    _ ≤ primalObj (reducedMatrix A T) b u := (hoptU T hT_inj).2 u hu_nn
    _ = primalObj A b y := by rw [primalObj_def, primalObj_def, hT_eq]

/-- Every finite-dimensional NNLS problem admits a global dual optimal solution. -/
theorem exists_isDualOptimal [Finite n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ∃ ν : EuclideanSpace ℝ m, IsDualOptimal A b ν := by
  let _ := Fintype.ofFinite n
  obtain ⟨x, hx⟩ := exists_isPrimalOptimal A b
  exact ⟨WithLp.toLp 2 (A *ᵥ x.ofLp) - b, hx.isDualOptimal_residual⟩

/-- Bijection between the primal optimal sets of `(A, b)` and `(reducedMatrix A S, b)` whenever
every primal optimal solution of `(A, b)` vanishes outside `S`. -/
def primalOptEquivOfSupportSubset [Fintype n] [DecidableEq n] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {S : Finset n}
    (hS : ∀ x, IsPrimalOptimal A b x → ∀ j ∉ S, x j = 0) :
    {x : EuclideanSpace ℝ n // IsPrimalOptimal A b x} ≃
      {u : EuclideanSpace ℝ S // IsPrimalOptimal (reducedMatrix A S) b u} where
  toFun x := ⟨restrict S x.val, restrict_mem_nonnegOrthant S x.property.1, fun v hv ↦ by
    rw [primalObj_reducedMatrix_eq_primalObj_zeroPad, primalObj_reducedMatrix_eq_primalObj_zeroPad,
      zeroPad_restrict_of_eq_zero S (hS x.val x.property)]
    exact x.property.2 (zeroPad S v) ((zeroPad_mem_nonnegOrthant_iff S v).mpr hv)⟩
  invFun u := ⟨zeroPad S u.val,
      (zeroPad_mem_nonnegOrthant_iff S u.val).mpr u.property.1, fun y hy ↦ by
    obtain ⟨x₀, hx₀⟩ := exists_isPrimalOptimal A b
    have h1 := u.property.2 (restrict S x₀) (restrict_mem_nonnegOrthant S hx₀.1)
    rw [primalObj_reducedMatrix_eq_primalObj_zeroPad, primalObj_reducedMatrix_eq_primalObj_zeroPad,
      zeroPad_restrict_of_eq_zero S (hS x₀ hx₀)] at h1
    exact h1.trans (hx₀.2 y hy)⟩
  left_inv x := Subtype.ext (zeroPad_restrict_of_eq_zero S (hS x.val x.property))
  right_inv u := Subtype.ext (restrict_zeroPad S u.val)

@[simp, grind =] lemma primalOptEquivOfSupportSubset_apply [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {S : Finset n}
    (hS : ∀ x, IsPrimalOptimal A b x → ∀ j ∉ S, x j = 0)
    (x : {x : EuclideanSpace ℝ n // IsPrimalOptimal A b x}) :
    (primalOptEquivOfSupportSubset hS x).val = restrict S x.val := rfl

@[simp, grind =] lemma primalOptEquivOfSupportSubset_symm_apply [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {S : Finset n}
    (hS : ∀ x, IsPrimalOptimal A b x → ∀ j ∉ S, x j = 0)
    (u : {u : EuclideanSpace ℝ S // IsPrimalOptimal (reducedMatrix A S) b u}) :
    ((primalOptEquivOfSupportSubset hS).symm u).val = zeroPad S u.val := rfl

/-- Uniqueness transfer across column reduction: if every optimal solution vanishes outside `S`
and `(reducedMatrix A S, b)` has a unique optimal solution, then `(A, b)` does as well. -/
theorem existsUnique_isPrimalOptimal_of_support_subset [Fintype n] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {S : Finset n}
    (hS : ∀ x, IsPrimalOptimal A b x → ∀ j ∉ S, x j = 0)
    (huniq : ∃! u : EuclideanSpace ℝ S, IsPrimalOptimal (reducedMatrix A S) b u) :
    ∃! x : EuclideanSpace ℝ n, IsPrimalOptimal A b x := by
  classical
  let e := primalOptEquivOfSupportSubset hS; obtain ⟨u, hu, hu_uniq⟩ := huniq
  refine ⟨(e.symm ⟨u, hu⟩).val, (e.symm ⟨u, hu⟩).property, fun y hy ↦ ?_⟩
  exact congrArg Subtype.val (e.injective
    ((Subtype.ext (hu_uniq (e ⟨y, hy⟩).val (e ⟨y, hy⟩).property)).trans
      (e.apply_symm_apply ⟨u, hu⟩).symm))
end AttainmentAndReduction

/-! ### Reduced-submatrix primal and dual distance error bounds -/

section ReducedDistanceBounds
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Primal-suboptimality distance bound on a coercive active subset `S`. -/
theorem norm_sub_sq_le_two_div_mul_primal_gap [DecidableEq n] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {S : Finset n} {xHat xStar : EuclideanSpace ℝ n} {μ : ℝ}
    (hxStar : IsPrimalOptimal A b xStar) (hxStar_zero : ∀ j ∉ S, xStar j = 0)
    (hxHat : xHat ∈ ProperCone.nonnegOrthant n) (hxHat_zero : ∀ j ∉ S, xHat j = 0)
    (hμ : 0 < μ) (hcoerc : ∀ u : EuclideanSpace ℝ S,
      μ * ‖u‖ ^ 2 ≤ ‖(reducedMatrix A S).toEuclideanLin u‖ ^ 2) :
    ‖xHat - xStar‖ ^ 2 ≤ (2 / μ) * (primalObj A b xHat - primalObj A b xStar) := by
  rcases (isPrimalOptimal_iff_isKKT_residual A b xStar).mp hxStar with ⟨_, hν_feas, _, hcs⟩
  let u := restrict S (xHat - xStar)
  have hpad : zeroPad S u = xHat - xStar := zeroPad_restrict_of_eq_zero S fun j hj ↦ by
    change xHat.ofLp j - xStar.ofLp j = 0; rw [hxHat_zero j hj, hxStar_zero j hj, sub_self]
  have hcoerc_u :
      μ * ‖xHat - xStar‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ (xHat - xStar).ofLp)‖ ^ 2 := by
    have h1 := hcoerc u; rw [← norm_zeroPad S u, hpad] at h1
    change μ * ‖xHat - xStar‖ ^ 2 ≤
      ‖WithLp.toLp 2 ((reducedMatrix A S) *ᵥ u.ofLp)‖ ^ 2 at h1
    rwa [reducedMatrix_mul_eq_mul_zeroPad, hpad] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  linarith [primalObj_sub_primalObj A b xStar xHat,
    inner_primalGrad_sub_nonneg rfl hν_feas hcs hxHat]

/-- Computable duality-gap distance bound on a coercive active subset `S`. -/
theorem norm_sub_sq_le_two_div_mul_dual_gap [DecidableEq n] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {S : Finset n} {xHat xStar : EuclideanSpace ℝ n}
    {νHat : EuclideanSpace ℝ m} {μ : ℝ}
    (hxStar : IsPrimalOptimal A b xStar) (hxStar_zero : ∀ j ∉ S, xStar j = 0)
    (hxHat : xHat ∈ ProperCone.nonnegOrthant n) (hxHat_zero : ∀ j ∉ S, xHat j = 0)
    (hνHat : νHat ∈ dualFeasible A) (hμ : 0 < μ) (hcoerc : ∀ u : EuclideanSpace ℝ S,
      μ * ‖u‖ ^ 2 ≤ ‖(reducedMatrix A S).toEuclideanLin u‖ ^ 2) :
    ‖xHat - xStar‖ ^ 2 ≤ (2 / μ) * (primalObj A b xHat - dualObj b νHat) :=
  (norm_sub_sq_le_two_div_mul_primal_gap hxStar hxStar_zero hxHat hxHat_zero hμ hcoerc).trans
    (mul_le_mul_of_nonneg_left (by linarith [dualObj_le_primalObj (b := b) hxStar.1 hνHat])
      (by positivity))

/-- Zero-padded duality-gap distance bound for an arbitrary primal feasible `xHat ≥ 0`. -/
theorem norm_zeroPad_restrict_sub_sq_le_two_div_mul_dual_gap [DecidableEq n] {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {S : Finset n} {xHat xStar : EuclideanSpace ℝ n}
    {νHat : EuclideanSpace ℝ m} {μ : ℝ}
    (hxStar : IsPrimalOptimal A b xStar) (hxStar_zero : ∀ j ∉ S, xStar j = 0)
    (hxHat : xHat ∈ ProperCone.nonnegOrthant n) (hνHat : νHat ∈ dualFeasible A) (hμ : 0 < μ)
    (hcoerc : ∀ u : EuclideanSpace ℝ S,
      μ * ‖u‖ ^ 2 ≤ ‖(reducedMatrix A S).toEuclideanLin u‖ ^ 2) :
    ‖zeroPad S (restrict S xHat) - xStar‖ ^ 2 ≤
      (2 / μ) * (primalObj (reducedMatrix A S) b (restrict S xHat) - dualObj b νHat) := by
  rw [primalObj_reducedMatrix_eq_primalObj_zeroPad]
  exact norm_sub_sq_le_two_div_mul_dual_gap hxStar hxStar_zero
    ((zeroPad_mem_nonnegOrthant_iff S _).mpr (restrict_mem_nonnegOrthant S hxHat))
    (fun _ hj ↦ zeroPad_apply_of_notMem S _ hj) hνHat hμ hcoerc
end ReducedDistanceBounds

/-! ### Multi-RHS Frobenius NNLS decomposition -/

section MultiRhs
variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- Multi-right-hand-side Frobenius NNLS objective `∑ j : k, primalObj A (B j) (X j)`. -/
noncomputable def multiRhsObj (A : Matrix m n ℝ) (B : k → EuclideanSpace ℝ m)
    (X : k → EuclideanSpace ℝ n) : ℝ := ∑ j : k, primalObj A (B j) (X j)

lemma multiRhsObj_def (A : Matrix m n ℝ) (B : k → EuclideanSpace ℝ m)
    (X : k → EuclideanSpace ℝ n) : multiRhsObj A B X = ∑ j : k, primalObj A (B j) (X j) := rfl

lemma multiRhsObj_nonneg (A : Matrix m n ℝ) (B : k → EuclideanSpace ℝ m)
    (X : k → EuclideanSpace ℝ n) : 0 ≤ multiRhsObj A B X :=
  Finset.sum_nonneg fun j _ ↦ primalObj_nonneg A (B j) (X j)

/-- Matrix Frobenius norm identity for `NNLS.multiRhsObj`. -/
theorem multiRhsObj_eq_half_sum_sq (A : Matrix m n ℝ) (B : Matrix m k ℝ) (X : Matrix n k ℝ) :
    multiRhsObj A (fun l ↦ WithLp.toLp 2 (fun i ↦ B i l))
        (fun l ↦ WithLp.toLp 2 (fun j ↦ X j l)) =
      (1 / 2 : ℝ) * ∑ i : m, ∑ l : k, ((A * X - B) i l) ^ 2 := by
  rw [multiRhsObj_def, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [primalObj_def, EuclideanSpace.norm_sq_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Global optimality predicate for the multi-RHS NNLS problem over coordinatewise nonnegative
families. -/
def IsMultiRhsOptimal (A : Matrix m n ℝ) (B : k → EuclideanSpace ℝ m)
    (X : k → EuclideanSpace ℝ n) : Prop :=
  (∀ j : k, X j ∈ ProperCone.nonnegOrthant n) ∧
    ∀ Y : k → EuclideanSpace ℝ n, (∀ j : k, Y j ∈ ProperCone.nonnegOrthant n) →
      multiRhsObj A B X ≤ multiRhsObj A B Y

@[simp, grind =] lemma isMultiRhsOptimal_iff {A : Matrix m n ℝ} {B : k → EuclideanSpace ℝ m}
    {X : k → EuclideanSpace ℝ n} :
    IsMultiRhsOptimal A B X ↔
      (∀ j : k, X j ∈ ProperCone.nonnegOrthant n) ∧
        ∀ Y : k → EuclideanSpace ℝ n, (∀ j : k, Y j ∈ ProperCone.nonnegOrthant n) →
          multiRhsObj A B X ≤ multiRhsObj A B Y := Iff.rfl

/-- Columnwise separability of multi-RHS NNLS optimality. -/
theorem isMultiRhsOptimal_iff_forall (A : Matrix m n ℝ) (B : k → EuclideanSpace ℝ m)
    (X : k → EuclideanSpace ℝ n) :
    IsMultiRhsOptimal A B X ↔ ∀ j : k, IsPrimalOptimal A (B j) (X j) := by
  classical
  refine ⟨fun ⟨hX, hmin⟩ j ↦ ⟨hX j, fun y hy ↦ ?_⟩, fun hall ↦
    ⟨fun j ↦ (hall j).1, fun Y hY ↦ Finset.sum_le_sum fun j _ ↦ (hall j).2 _ (hY j)⟩⟩
  let Y := Function.update X j y
  have hY : ∀ l : k, Y l ∈ ProperCone.nonnegOrthant n := fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; simpa [Y] using hy
    · simpa [Y, hlj] using hX l
  have hle := hmin Y hY
  rw [multiRhsObj_def, multiRhsObj_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (a := j) _ _ (Finset.mem_univ j)] at hle
  have hsame : ∑ l ∈ Finset.univ.erase j, primalObj A (B l) (X l) =
      ∑ l ∈ Finset.univ.erase j, primalObj A (B l) (Y l) := Finset.sum_congr rfl fun l hl ↦ by
    simp [Y, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hsame, show Y j = y from Function.update_self j y X] at hle; linarith

/-- Columnwise uniqueness implies unique optimality for the multi-RHS NNLS problem. -/
theorem existsUnique_isMultiRhsOptimal_of_forall {A : Matrix m n ℝ}
    {B : k → EuclideanSpace ℝ m}
    (huniq : ∀ j : k, ∃! x : EuclideanSpace ℝ n, IsPrimalOptimal A (B j) x) :
    ∃! X : k → EuclideanSpace ℝ n, IsMultiRhsOptimal A B X := by
  let XStar := fun j ↦ Classical.choose (huniq j)
  have hXStar (j : k) := Classical.choose_spec (huniq j)
  refine ⟨XStar, (isMultiRhsOptimal_iff_forall A B XStar).mpr fun j ↦ (hXStar j).1,
    fun Y hY ↦ funext fun j ↦
      (hXStar j).2 (Y j) ((isMultiRhsOptimal_iff_forall A B Y).mp hY j)⟩
end MultiRhs

/-! ### Nontrivial positive and negative separation witnesses on `Fin 2` -/

section SeparationWitnesses

private lemma primalObj_one_fin_two (b x : EuclideanSpace ℝ (Fin 2)) :
    primalObj (1 : Matrix (Fin 2) (Fin 2) ℝ) b x =
      (1 / 2 : ℝ) * ((x 0 - b 0) ^ 2 + (x 1 - b 1) ^ 2) := by
  rw [primalObj_def, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-- Positive KKT witness on `Fin 2`: `((1, 0), (0, 1))` for `A = I₂`, `b = (1, -1)`. -/
theorem isKKT_fin_two_witness :
    IsKKT (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[1, -1] !₂[1, 0] !₂[0, 1] := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j ↦ ?_, by ext i; fin_cases i <;> simp,
    fun j ↦ by fin_cases j <;> simp [PiLp.inner_apply, Matrix.one_apply]⟩
  fin_cases j <;> simp [PiLp.inner_apply, Matrix.one_apply]

/-- Negative KKT witness on `Fin 2`: `(0, (-1, 1))` fails dual feasibility. -/
theorem not_isKKT_fin_two_witness :
    ¬ IsKKT (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[1, -1]
        (0 : EuclideanSpace ℝ (Fin 2)) !₂[-1, 1] := by
  intro h; have h0 := h.2.1 0; simp [PiLp.inner_apply, Matrix.one_apply] at h0; norm_num at h0

/-- Positive primal-optimality witness on `Fin 2`: `x = 0` for `A = I₂`, `b = (-1, -1)`. -/
theorem isPrimalOptimal_zero_fin_two :
    IsPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[-1, -1] 0 := by
  rw [isPrimalOptimal_iff_isKKT_residual]
  refine ⟨fun _ ↦ by simp, fun j ↦ ?_, rfl, fun _ ↦ by simp⟩
  fin_cases j <;> simp [PiLp.inner_apply, Matrix.one_apply]

/-- Negative primal-optimality witness on `Fin 2`: `x = (1, 1)` for `A = I₂`, `b = (-1, -1)`. -/
theorem not_isPrimalOptimal_one_fin_two :
    ¬ IsPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[-1, -1] !₂[1, 1] := by
  intro h; have hle := h.2 0 (ProperCone.nonnegOrthant (Fin 2)).zero_mem
  rw [primalObj_one_fin_two, primalObj_one_fin_two] at hle; norm_num at hle

/-- Positive dual-optimality witness on `Fin 2`: `ν = 0` for `A = I₂`, `b = (1, 1)`. -/
theorem isDualOptimal_zero_fin_two :
    IsDualOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[1, 1] 0 :=
  (show IsKKT (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[1, 1] !₂[1, 1] 0 from
    ⟨fun j ↦ by fin_cases j <;> norm_num, zero_mem_dualFeasible _,
      by ext i; fin_cases i <;> simp, fun _ ↦ by simp⟩).isDualOptimal

/-- Negative dual-optimality witness on `Fin 2`: `ν = (1, 0)` for `A = I₂`, `b = (1, 1)`. -/
theorem not_isDualOptimal_fin_two_witness :
    ¬ IsDualOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[1, 1] !₂[1, 0] := by
  intro h; have hle := h.2 0 (zero_mem_dualFeasible _)
  have hval : dualObj (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = -(3 / 2 : ℝ) := by
    rw [dualObj_eq_neg_half_norm_sq_sub_inner, EuclideanSpace.norm_sq_eq]
    simp [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  rw [dualObj_zero, hval] at hle; linarith

/-- Positive multi-RHS optimality witness on `Fin 2`. -/
theorem isMultiRhsOptimal_fin_two_witness :
    IsMultiRhsOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun l : Fin 2 ↦ if l = 0 then !₂[1, -1] else !₂[-1, -1])
      (fun l : Fin 2 ↦ if l = 0 then !₂[1, 0] else 0) := by
  rw [isMultiRhsOptimal_iff_forall]; intro l; fin_cases l
  · simpa using ((isKKT_iff_isPrimalOptimal_and_eq _ _ _ _).mp isKKT_fin_two_witness).1
  · simpa using isPrimalOptimal_zero_fin_two

/-- Negative multi-RHS optimality witness on `Fin 2`. -/
theorem not_isMultiRhsOptimal_fin_two_witness :
    ¬ IsMultiRhsOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun l : Fin 2 ↦ if l = 0 then !₂[1, -1] else !₂[-1, -1]) (fun _ : Fin 2 ↦ 0) := by
  rw [isMultiRhsOptimal_iff_forall]; intro h
  have h0 : IsPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[1, -1] 0 := by simpa using h 0
  have hle := h0.2 !₂[1, 0] (fun j ↦ by fin_cases j <;> norm_num)
  rw [primalObj_one_fin_two, primalObj_one_fin_two] at hle; norm_num at hle
end SeparationWitnesses

end NNLS
