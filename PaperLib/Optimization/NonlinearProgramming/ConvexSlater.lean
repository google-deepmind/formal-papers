module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Boyd–Vandenberghe Convex KKT Optimality under Slater's Condition

First-order optimality for standard-form differentiable convex optimization problems
$$\min_{x \in D} f(x) \quad \text{subject to} \quad g_i(x) \le 0 \ (i \in \iota),\quad A x - b = 0$$
on real Hilbert and Euclidean spaces (Boyd and Vandenberghe, *Convex Optimization*, §5.5.3):

1. **First-order convexity subgradient inequalities**: Fréchet-derivative and Riesz-gradient
   tangent-plane bounds on convex domains `D : Set E`.
2. **Standard-form convex programs, matrix adjoints & NLP KKT bridge**: `IsStdConvexFeasible`,
   `stdConvexFeasibleSet`, `HasStdSlater`, `IsStdKKT`, `convex_stdConvexFeasibleSet`, adjoint
   rules for real `Matrix.toEuclideanLin`, and equivalence with `NonlinearProgram.IsKKTPoint`.
3. **Suboptimality certificate, KKT sufficiency & uniqueness**: `sub_le_of_convexOn_of_dual_nonneg`
   and `IsStdKKT.isMinOn` on arbitrary complete real inner product spaces with no constraint
   qualification or openness on `D`, plus primal uniqueness under `StrictConvexOn`.
4. **Boyd–Vandenberghe KKT necessity & equivalence under Slater's condition**:
   `exists_isStdKKT_of_isMinOn_of_hasStdSlater` and
   `isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT` (plus `IsOpen D` and `Set.univ` forms) with
   **no rank assumption** on `A`.
5. **Concrete nontrivial and sharpness witnesses**: nonlinear strictly convex disk witness on
   `EuclideanSpace ℝ (Fin 2)`, rank-deficient duplicate-row equality witness failing LICQ on
   `EuclideanSpace ℝ (Fin 2)`, and Slater-failure counterexample on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- `Optimization.hasFDerivAt_apply_sub_le_of_convexOn`,
  `Optimization.fderiv_apply_sub_le_of_convexOn`,
  `Optimization.hasGradientAt_inner_sub_le_of_convexOn`,
  `Optimization.inner_gradient_sub_le_of_convexOn`.
- `Optimization.IsStdConvexFeasible`, `Optimization.stdConvexFeasibleSet`,
  `Optimization.HasStdSlater`, `Optimization.IsStdKKT`, `Optimization.convex_stdConvexFeasibleSet`.
- `Optimization.adjoint_toEuclideanLin`,
  `Optimization.adjoint_toContinuousLinearMap_toEuclideanLin`,
  `Optimization.adjoint_toContinuousLinearMap_toEuclideanLin_apply`.
- `Optimization.stdConvexToNLP`, `Optimization.isStdConvexFeasible_iff_isFeasible_stdConvexToNLP`,
  `Optimization.isStdKKT_iff_isKKTPoint`, `Optimization.isStdKKT_univ_iff_isKKTPoint`.
- `Optimization.inner_sub_le_of_convexOn_of_dual_nonneg`,
  `Optimization.sub_le_of_convexOn_of_dual_nonneg`, `Optimization.IsStdKKT.isMinOn`,
  `Optimization.lt_of_ne_stdConvexFeasibleSet_of_strictConvexOn`,
  `Optimization.eq_of_isMinOn_stdConvexFeasibleSet_of_strictConvexOn`,
  `Optimization.IsStdKKT.lt_of_ne_of_strictConvexOn`,
  `Optimization.IsStdKKT.eq_of_isMinOn_of_strictConvexOn`.
- `Optimization.exists_isStdKKT_of_isMinOn_of_hasStdSlater`,
  `Optimization.exists_isStdKKT_of_isOpen_of_isMinOn_of_hasStdSlater`,
  `Optimization.exists_isStdKKT_univ_of_isMinOn_of_hasStdSlater`,
  `Optimization.isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT`,
  `Optimization.isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT_of_isOpen`,
  `Optimization.feasible_and_isMinOn_iff_exists_isStdKKT_of_isOpen`,
  `Optimization.isMinOn_stdConvexFeasibleSet_univ_iff_exists_isStdKKT`.
- `Optimization.exists_nonlinear_strictConvex_stdKKT_fin2`,
  `Optimization.exists_rankDeficient_hasStdSlater_stdKKT_fin2`,
  `Optimization.exists_convex_smooth_min_not_hasStdSlater_no_stdKKT_fin1`.

## References

* Carmine Delle Femine, *KKT-Informed Neural Network*, arXiv:2409.09087 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff Matrix

namespace Optimization

/-! ### 1. First-Order Subgradient Inequality for Differentiable Convex Functions -/

section SubgradientNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order subgradient inequality (`HasFDerivAt` form): if `f : E → ℝ` is convex on `D`,
`x, y ∈ D`, and `HasFDerivAt f f' x`, then `f' (y - x) ≤ f y - f x`. -/
theorem hasFDerivAt_apply_sub_le_of_convexOn {D : Set E} {f : E → ℝ} {f' : StrongDual ℝ E}
    {x y : E} (hf : ConvexOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D) (hf' : HasFDerivAt f f' x) :
    f' (y - x) ≤ f y - f x := by
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) :=
    (hf.comp_affineMap (AffineMap.lineMap x y)).subset
      (fun _ ht ↦ hf.1.lineMap_mem hx hy ht) (convex_Icc 0 1)
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) (f' (y - x)) 0 := by
    have hf0 : HasFDerivAt f f' (AffineMap.lineMap x y (0 : ℝ)) := by
      simpa only [AffineMap.lineMap_apply_zero] using hf'
    exact hf0.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
  simpa only [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, div_one] using hconv.le_slope_of_hasDerivAt (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_lt_one hderiv

/-- First-order subgradient inequality (`fderiv` form): if `f : E → ℝ` is convex on `D`, `x, y ∈ D`,
and `DifferentiableAt ℝ f x`, then `fderiv ℝ f x (y - x) ≤ f y - f x`. -/
theorem fderiv_apply_sub_le_of_convexOn {D : Set E} {f : E → ℝ} {x y : E}
    (hf : ConvexOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D) (hf' : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (y - x) ≤ f y - f x :=
  hasFDerivAt_apply_sub_le_of_convexOn hf hx hy hf'.hasFDerivAt
end SubgradientNormed

section SubgradientHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order subgradient inequality (`HasGradientAt` form) on a complete real inner product
space: if `f` is convex on `D`, `x, y ∈ D`, and `HasGradientAt f g x`, then
`⟪g, y - x⟫_ℝ ≤ f y - f x`. -/
theorem hasGradientAt_inner_sub_le_of_convexOn {D : Set E} {f : E → ℝ} {g x y : E}
    (hf : ConvexOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D) (hg : HasGradientAt f g x) :
    ⟪g, y - x⟫_ℝ ≤ f y - f x := by
  simpa only [InnerProductSpace.toDual_apply_apply] using
    hasFDerivAt_apply_sub_le_of_convexOn hf hx hy (hasGradientAt_iff_hasFDerivAt.1 hg)

/-- First-order subgradient inequality (`gradient` form) on a complete real inner product space:
if `f` is convex on `D`, `x, y ∈ D`, and `DifferentiableAt ℝ f x`, then
`⟪∇ f x, y - x⟫_ℝ ≤ f y - f x`. -/
theorem inner_gradient_sub_le_of_convexOn {D : Set E} {f : E → ℝ} {x y : E}
    (hf : ConvexOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D) (hf' : DifferentiableAt ℝ f x) :
    ⟪∇ f x, y - x⟫_ℝ ≤ f y - f x :=
  hasGradientAt_inner_sub_le_of_convexOn hf hx hy hf'.hasGradientAt
end SubgradientHilbert

/-! ### 2. Standard-Form Convex Programs, Matrix Adjoints, and Smooth NLP KKT Bridge -/

section StdConvexProgram
variable {E F ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Standard-form feasibility predicate: `x ∈ D`, `∀ i, g i x ≤ 0`, and `A x - b = 0`. -/
def IsStdConvexFeasible (D : Set E) (g : ι → E → ℝ) (A : E →L[ℝ] F) (b : F) (x : E) : Prop :=
  x ∈ D ∧ (∀ i, g i x ≤ 0) ∧ A x - b = 0

/-- Definitional unfolding of `Optimization.IsStdConvexFeasible`. -/
theorem isStdConvexFeasible_def (D : Set E) (g : ι → E → ℝ) (A : E →L[ℝ] F) (b : F) (x : E) :
    IsStdConvexFeasible D g A b x = (x ∈ D ∧ (∀ i, g i x ≤ 0) ∧ A x - b = 0) := rfl

/-- The feasible set `{x | IsStdConvexFeasible D g A b x}` of a standard-form convex program. -/
def stdConvexFeasibleSet (D : Set E) (g : ι → E → ℝ) (A : E →L[ℝ] F) (b : F) : Set E :=
  {x | IsStdConvexFeasible D g A b x}

/-- Definitional unfolding of `Optimization.stdConvexFeasibleSet`. -/
theorem stdConvexFeasibleSet_def (D : Set E) (g : ι → E → ℝ) (A : E →L[ℝ] F) (b : F) :
    stdConvexFeasibleSet D g A b = {x | IsStdConvexFeasible D g A b x} := rfl

/-- Slater's strict feasibility condition: `∃ x ∈ D, (∀ i, g i x < 0) ∧ A x - b = 0`. -/
def HasStdSlater (D : Set E) (g : ι → E → ℝ) (A : E →L[ℝ] F) (b : F) : Prop :=
  ∃ x ∈ D, (∀ i, g i x < 0) ∧ A x - b = 0

/-- Definitional unfolding of `Optimization.HasStdSlater`. -/
theorem hasStdSlater_def (D : Set E) (g : ι → E → ℝ) (A : E →L[ℝ] F) (b : F) :
    HasStdSlater D g A b = (∃ x ∈ D, (∀ i, g i x < 0) ∧ A x - b = 0) := rfl

section FeasibleLemmas
variable {D : Set E} {g : ι → E → ℝ} {A : E →L[ℝ] F} {b : F} {x : E}

@[simp, grind =] theorem isStdConvexFeasible_iff :
    IsStdConvexFeasible D g A b x ↔ x ∈ D ∧ (∀ i, g i x ≤ 0) ∧ A x - b = 0 := Iff.rfl

@[simp, grind =] theorem mem_stdConvexFeasibleSet_iff :
    x ∈ stdConvexFeasibleSet D g A b ↔ IsStdConvexFeasible D g A b x := Iff.rfl

@[simp, grind =] theorem hasStdSlater_iff :
    HasStdSlater D g A b ↔ ∃ y ∈ D, (∀ i, g i y < 0) ∧ A y - b = 0 := Iff.rfl

/-- Any program satisfying Slater's condition has a nonempty feasible set. -/
theorem HasStdSlater.nonempty_stdConvexFeasibleSet (h : HasStdSlater D g A b) :
    (stdConvexFeasibleSet D g A b).Nonempty := by
  obtain ⟨y, hyD, hyg, hA⟩ := h; exact ⟨y, hyD, fun i ↦ (hyg i).le, hA⟩

/-- Convexity of `stdConvexFeasibleSet` when `D` is convex and each `g i` is convex on `D`. -/
theorem convex_stdConvexFeasibleSet (hD : Convex ℝ D) (hg : ∀ i, ConvexOn ℝ D (g i)) :
    Convex ℝ (stdConvexFeasibleSet D g A b) := by
  rintro x₁ ⟨hxD, hxg, hxA⟩ y₁ ⟨hyD, hyg, hyA⟩ α β hα hβ hαβ
  refine ⟨hD hxD hyD hα hβ hαβ, fun i ↦ ?_, ?_⟩
  · calc g i (α • x₁ + β • y₁) ≤ α * g i x₁ + β * g i y₁ := (hg i).2 hxD hyD hα hβ hαβ
      _ ≤ α * 0 + β * 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (hxg i) hα) (mul_le_mul_of_nonneg_left (hyg i) hβ)
      _ = 0 := by ring
  · have hb : b = α • b + β • b := by rw [← add_smul, hαβ, one_smul]
    calc A (α • x₁ + β • y₁) - b = (α • A x₁ + β • A y₁) - (α • b + β • b) := by
          rw [map_add, map_smul, map_smul, ← hb]
      _ = α • (A x₁ - b) + β • (A y₁ - b) := by module
      _ = 0 := by rw [hxA, hyA, smul_zero, smul_zero, add_zero]
end FeasibleLemmas
end StdConvexProgram

section StdKKT
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Fintype ι]

/-- Standard-form Karush–Kuhn–Tucker conditions for minimizing `f` over `x ∈ D` subject to
`g i x ≤ 0` and `A x - b = 0`, with multipliers `lam : ι → ℝ` and `ν : F`. -/
def IsStdKKT (D : Set E) (f : E → ℝ) (g : ι → E → ℝ) (A : E →L[ℝ] F) (b : F)
    (x : E) (lam : ι → ℝ) (ν : F) : Prop :=
  x ∈ D ∧ A x - b = 0 ∧ (∀ i, g i x ≤ 0) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * g i x = 0) ∧
    ∇ f x + (∑ i, lam i • ∇ (g i) x) + A.adjoint ν = 0

/-- Definitional unfolding of `Optimization.IsStdKKT`. -/
theorem isStdKKT_def (D : Set E) (f : E → ℝ) (g : ι → E → ℝ) (A : E →L[ℝ] F) (b : F)
    (x : E) (lam : ι → ℝ) (ν : F) :
    IsStdKKT D f g A b x lam ν =
      (x ∈ D ∧ A x - b = 0 ∧ (∀ i, g i x ≤ 0) ∧ (∀ i, 0 ≤ lam i) ∧
        (∀ i, lam i * g i x = 0) ∧ ∇ f x + (∑ i, lam i • ∇ (g i) x) + A.adjoint ν = 0) := rfl

section Projections
variable {D : Set E} {f : E → ℝ} {g : ι → E → ℝ} {A : E →L[ℝ] F} {b : F}
  {x : E} {lam : ι → ℝ} {ν : F}

@[simp, grind =] theorem isStdKKT_iff :
    IsStdKKT D f g A b x lam ν ↔
      x ∈ D ∧ A x - b = 0 ∧ (∀ i, g i x ≤ 0) ∧ (∀ i, 0 ≤ lam i) ∧
        (∀ i, lam i * g i x = 0) ∧ ∇ f x + (∑ i, lam i • ∇ (g i) x) + A.adjoint ν = 0 := Iff.rfl

theorem IsStdKKT.mem_domain (h : IsStdKKT D f g A b x lam ν) : x ∈ D := h.1

theorem IsStdKKT.eq_con (h : IsStdKKT D f g A b x lam ν) : A x - b = 0 := h.2.1

theorem IsStdKKT.ineq_nonpos (h : IsStdKKT D f g A b x lam ν) (i : ι) : g i x ≤ 0 := h.2.2.1 i

theorem IsStdKKT.lam_nonneg (h : IsStdKKT D f g A b x lam ν) (i : ι) : 0 ≤ lam i := h.2.2.2.1 i

theorem IsStdKKT.compl_slackness (h : IsStdKKT D f g A b x lam ν) (i : ι) : lam i * g i x = 0 :=
  h.2.2.2.2.1 i

theorem IsStdKKT.stationarity (h : IsStdKKT D f g A b x lam ν) :
    ∇ f x + (∑ i, lam i • ∇ (g i) x) + A.adjoint ν = 0 := h.2.2.2.2.2

theorem IsStdKKT.feasible (h : IsStdKKT D f g A b x lam ν) : IsStdConvexFeasible D g A b x :=
  ⟨h.mem_domain, h.ineq_nonpos, h.eq_con⟩

theorem IsStdKKT.mem_stdConvexFeasibleSet (h : IsStdKKT D f g A b x lam ν) :
    x ∈ stdConvexFeasibleSet D g A b := h.feasible
end Projections
end StdKKT

section EuclideanMatrixBridge
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The Hilbert-space adjoint of `Matrix.toEuclideanLin M` for a real matrix `M : Matrix m n ℝ` is
`Matrix.toEuclideanLin Mᵀ`. -/
theorem adjoint_toEuclideanLin (M : Matrix m n ℝ) :
    (Matrix.toEuclideanLin M).adjoint = Matrix.toEuclideanLin Mᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm

/-- The continuous-linear-map Hilbert-space adjoint of
`(Matrix.toEuclideanLin M).toContinuousLinearMap` is
`(Matrix.toEuclideanLin Mᵀ).toContinuousLinearMap`. -/
theorem adjoint_toContinuousLinearMap_toEuclideanLin (M : Matrix m n ℝ) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap.adjoint =
      (Matrix.toEuclideanLin Mᵀ).toContinuousLinearMap := by
  rw [← LinearMap.adjoint_toContinuousLinearMap, adjoint_toEuclideanLin]

/-- Pointwise evaluation of `(Matrix.toEuclideanLin M).toContinuousLinearMap.adjoint` as
`Matrix.toEuclideanLin Mᵀ`. -/
@[simp, grind =] theorem adjoint_toContinuousLinearMap_toEuclideanLin_apply
    (M : Matrix m n ℝ) (ν : EuclideanSpace ℝ m) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap.adjoint ν = Matrix.toEuclideanLin Mᵀ ν := by
  rw [adjoint_toContinuousLinearMap_toEuclideanLin]; rfl
end EuclideanMatrixBridge

section NLPBridgeDef
variable {E κ ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Associated `Optimization.NonlinearProgram` for a standard-form program with equality codomain
`EuclideanSpace ℝ κ`, placing `(A x - b) k = 0` in `eqCon` and `-g i x ≥ 0` in `ineqCon`. -/
def stdConvexToNLP (f : E → ℝ) (g : ι → E → ℝ) (A : E →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) : NonlinearProgram E κ ι :=
  ⟨f, fun k x ↦ (A x - b).ofLp k, fun i x ↦ -g i x⟩

/-- Definitional unfolding of `Optimization.stdConvexToNLP`. -/
theorem stdConvexToNLP_def (f : E → ℝ) (g : ι → E → ℝ) (A : E →L[ℝ] EuclideanSpace ℝ κ)
    (b : EuclideanSpace ℝ κ) :
    stdConvexToNLP f g A b = ⟨f, fun k x ↦ (A x - b).ofLp k, fun i x ↦ -g i x⟩ := rfl

@[simp, grind =] theorem stdConvexToNLP_obj (f : E → ℝ) (g : ι → E → ℝ)
    (A : E →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) :
    (stdConvexToNLP f g A b).obj = f := rfl

@[simp, grind =] theorem stdConvexToNLP_eqCon (f : E → ℝ) (g : ι → E → ℝ)
    (A : E →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (k : κ) (x : E) :
    (stdConvexToNLP f g A b).eqCon k x = (A x - b).ofLp k := rfl

@[simp, grind =] theorem stdConvexToNLP_ineqCon (f : E → ℝ) (g : ι → E → ℝ)
    (A : E →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (i : ι) (x : E) :
    (stdConvexToNLP f g A b).ineqCon i x = -g i x := rfl

/-- Standard-form feasibility on `D` with equality codomain `EuclideanSpace ℝ κ` is equivalent to
`x ∈ D` together with `NonlinearProgram.IsFeasible` for `stdConvexToNLP f g A b`. -/
theorem isStdConvexFeasible_iff_isFeasible_stdConvexToNLP [Fintype κ] (D : Set E) (f : E → ℝ)
    (g : ι → E → ℝ) (A : E →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (x : E) :
    IsStdConvexFeasible D g A b x ↔ x ∈ D ∧ (stdConvexToNLP f g A b).IsFeasible x := by
  simp only [isStdConvexFeasible_iff, NonlinearProgram.isFeasible_iff, stdConvexToNLP_eqCon,
    stdConvexToNLP_ineqCon, Left.nonneg_neg_iff]
  exact ⟨fun ⟨hxD, hxg, hA⟩ ↦ ⟨hxD, fun k ↦ by rw [hA]; rfl, hxg⟩,
    fun ⟨hxD, hA, hxg⟩ ↦ ⟨hxD, hxg, by ext k; exact hA k⟩⟩
end NLPBridgeDef

section NLPBridgeKKT
variable {E κ ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype κ] [Fintype ι]

/-- Exact bridge from `IsStdKKT` (when `F = EuclideanSpace ℝ κ`) to `NonlinearProgram.IsKKTPoint`
for `stdConvexToNLP f g A b` with equality multipliers `-ν.ofLp`. -/
theorem isStdKKT_iff_isKKTPoint (D : Set E) (f : E → ℝ) (g : ι → E → ℝ)
    (A : E →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (x : E) (lam : ι → ℝ)
    (ν : EuclideanSpace ℝ κ) :
    IsStdKKT D f g A b x lam ν ↔
      x ∈ D ∧ (stdConvexToNLP f g A b).IsKKTPoint x (-ν.ofLp) lam := by
  classical
  rw [isStdKKT_iff, NonlinearProgram.isKKTPoint_iff_gradient]
  have hfeas_iff := isStdConvexFeasible_iff_isFeasible_stdConvexToNLP D f g A b x
  rw [isStdConvexFeasible_iff] at hfeas_iff
  have hgrad_eq : ∀ k : κ, ∇ ((stdConvexToNLP f g A b).eqCon k) x =
      A.adjoint (WithLp.toLp 2 (Pi.single k (1 : ℝ))) := fun k ↦ by
    let ek : EuclideanSpace ℝ κ := WithLp.toLp 2 (Pi.single k (1 : ℝ))
    have hfun : (stdConvexToNLP f g A b).eqCon k =
        fun y ↦ (InnerProductSpace.toDual ℝ E (A.adjoint ek)) y - b.ofLp k := by
      ext y; simp only [stdConvexToNLP_eqCon, PiLp.sub_apply, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.adjoint_inner_left]
      have hinner : ⟪ek, A y⟫_ℝ = (A y).ofLp k := by simp [ek, PiLp.inner_apply]
      rw [hinner]
    rw [hfun]; exact (hasGradientAt_iff_hasFDerivAt.2
      ((InnerProductSpace.toDual ℝ E (A.adjoint ek)).hasFDerivAt.sub_const (b.ofLp k))).gradient
  have hgrad_ineq : ∀ i : ι, ∇ ((stdConvexToNLP f g A b).ineqCon i) x = -∇ (g i) x := fun i ↦ by
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ -g i y) x) =
      -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (g i) x)
    rw [fderiv_fun_neg, map_neg]
  have hν_decomp : ν = ∑ k : κ, ν.ofLp k • WithLp.toLp 2 (Pi.single k (1 : ℝ)) := by
    ext j; simp [Pi.single_apply]
  have hsum_eq :
      (∑ k : κ, (-ν.ofLp) k • ∇ ((stdConvexToNLP f g A b).eqCon k) x) = -A.adjoint ν := by
    calc (∑ k : κ, (-ν.ofLp) k • ∇ ((stdConvexToNLP f g A b).eqCon k) x)
        = -(∑ k : κ, ν.ofLp k • A.adjoint (WithLp.toLp 2 (Pi.single k (1 : ℝ)))) := by
            simp [hgrad_eq, neg_smul, Finset.sum_neg_distrib]
      _ = -A.adjoint (∑ k : κ, ν.ofLp k • WithLp.toLp 2 (Pi.single k (1 : ℝ))) := by
            rw [map_sum]; simp
      _ = -A.adjoint ν := by rw [← hν_decomp]
  have hsum_ineq :
      (∑ i : ι, lam i • ∇ ((stdConvexToNLP f g A b).ineqCon i) x) = -(∑ i : ι, lam i • ∇ (g i) x) :=
    by simp [hgrad_ineq, smul_neg, Finset.sum_neg_distrib]
  have hstat_iff : (∇ f x + (∑ i : ι, lam i • ∇ (g i) x) + A.adjoint ν = 0) ↔
      (∇ (stdConvexToNLP f g A b).obj x -
        (∑ k : κ, (-ν.ofLp) k • ∇ ((stdConvexToNLP f g A b).eqCon k) x) -
        (∑ i : ι, lam i • ∇ ((stdConvexToNLP f g A b).ineqCon i) x) = 0) := by
    rw [stdConvexToNLP_obj, hsum_eq, hsum_ineq]
    exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [← h]; abel⟩
  have hcompl_iff : (∀ i : ι, lam i * g i x = 0) ↔
      (∀ i : ι, lam i * (stdConvexToNLP f g A b).ineqCon i x = 0) := by
    simp [stdConvexToNLP_ineqCon]
  rw [hcompl_iff, hstat_iff]; tauto

/-- On `D = Set.univ`, `IsStdKKT Set.univ f g A b x lam ν` is unconditionally equivalent to
`(stdConvexToNLP f g A b).IsKKTPoint x (-ν.ofLp) lam`. -/
theorem isStdKKT_univ_iff_isKKTPoint (f : E → ℝ) (g : ι → E → ℝ)
    (A : E →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (x : E) (lam : ι → ℝ)
    (ν : EuclideanSpace ℝ κ) :
    IsStdKKT Set.univ f g A b x lam ν ↔
      (stdConvexToNLP f g A b).IsKKTPoint x (-ν.ofLp) lam := by
  simpa using isStdKKT_iff_isKKTPoint Set.univ f g A b x lam ν
end NLPBridgeKKT

/-! ### 3. Quantitative Suboptimality Certificate, KKT Sufficiency, and Uniqueness -/

section Sufficiency
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Fintype ι]
  {D : Set E} {f : E → ℝ} {g : ι → E → ℝ} {A : E →L[ℝ] F} {b : F}

/-- Exact inner-product primal-dual suboptimality bound on arbitrary complete real inner product
spaces: `f x - f y ≤ ⟪rS, x - y⟫_ℝ - (∑ i, lam i * g i x) - ⟪ν, A x - b⟫_ℝ`. -/
theorem inner_sub_le_of_convexOn_of_dual_nonneg {x y : E} {lam : ι → ℝ} (ν : F)
    (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f x) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hx : x ∈ D) (hy : y ∈ stdConvexFeasibleSet D g A b) (hlam : ∀ i, 0 ≤ lam i) :
    f x - f y ≤ ⟪∇ f x + (∑ i, lam i • ∇ (g i) x) + A.adjoint ν, x - y⟫_ℝ -
      (∑ i, lam i * g i x) - ⟪ν, A x - b⟫_ℝ := by
  obtain ⟨hyD, hyg, hyA⟩ := hy
  have hf_sub : f x - f y ≤ ⟪∇ f x, x - y⟫_ℝ := by
    have h := inner_gradient_sub_le_of_convexOn hf hx hyD hf_diff
    rw [show y - x = -(x - y) by abel, inner_neg_right] at h; linarith
  have hg_sum : 0 ≤ ⟪∑ i, lam i • ∇ (g i) x, x - y⟫_ℝ - ∑ i, lam i * g i x := by
    rw [sum_inner, ← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun i _ ↦ ?_
    have hi := inner_gradient_sub_le_of_convexOn (hg i) hx hyD (hg_diff i)
    rw [show y - x = -(x - y) by abel, inner_neg_right] at hi
    rw [real_inner_smul_left]; nlinarith [hlam i, hyg i]
  have hA_eq : ⟪A.adjoint ν, x - y⟫_ℝ - ⟪ν, A x - b⟫_ℝ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub, sub_eq_zero.1 hyA, sub_self]
  rw [inner_add_left, inner_add_left]; linarith

/-- Quantitative primal-dual suboptimality certificate on arbitrary complete real inner product
spaces (requiring no constraint qualification and no openness on `D`):
`f x - f y ≤ ‖rS‖ * ‖x - y‖ - (∑ i, lam i * g i x) + ‖ν‖ * ‖A x - b‖`. -/
theorem sub_le_of_convexOn_of_dual_nonneg {x y : E} {lam : ι → ℝ} (ν : F)
    (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f x) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hx : x ∈ D) (hy : y ∈ stdConvexFeasibleSet D g A b) (hlam : ∀ i, 0 ≤ lam i) :
    let rS := ∇ f x + (∑ i, lam i • ∇ (g i) x) + A.adjoint ν
    f x - f y ≤ ‖rS‖ * ‖x - y‖ - (∑ i, lam i * g i x) + ‖ν‖ * ‖A x - b‖ := by
  intro rS
  have hinner := inner_sub_le_of_convexOn_of_dual_nonneg ν hf hg hf_diff hg_diff hx hy hlam
  have hcs₁ : ⟪rS, x - y⟫_ℝ ≤ ‖rS‖ * ‖x - y‖ := real_inner_le_norm rS (x - y)
  have hcs₂ : -⟪ν, A x - b⟫_ℝ ≤ ‖ν‖ * ‖A x - b‖ := by
    simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-ν) (A x - b)
  linarith

/-- **Convex KKT global sufficiency**: on any complete real inner product spaces `E, F` (with no
constraint qualification and no openness on `D`), any `IsStdKKT` point `xStar` at which `f` and
each `g i` are differentiable globally minimizes `f` on `stdConvexFeasibleSet D g A b`. -/
theorem IsStdKKT.isMinOn {xStar : E} {lam : ι → ℝ} {ν : F} (h : IsStdKKT D f g A b xStar lam ν)
    (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar) :
    IsMinOn f (stdConvexFeasibleSet D g A b) xStar := fun y hy ↦ by
  have hcert := sub_le_of_convexOn_of_dual_nonneg ν hf hg hf_diff hg_diff h.mem_domain hy
    h.lam_nonneg
  have hsum : (∑ i, lam i * g i xStar) = 0 := Finset.sum_eq_zero fun i _ ↦ h.compl_slackness i
  dsimp only at hcert
  rw [h.stationarity, norm_zero, zero_mul, hsum, h.eq_con, norm_zero, mul_zero] at hcert
  change f xStar ≤ f y; linarith
end Sufficiency

section UniquenessNormed
variable {E F ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Set E} {f : E → ℝ} {g : ι → E → ℝ} {A : E →L[ℝ] F} {b : F}

/-- Under `StrictConvexOn ℝ D f` and `ConvexOn ℝ D (g i)`, a global minimizer `xStar` on
`stdConvexFeasibleSet D g A b` satisfies `f xStar < f y` for every distinct feasible `y ≠ xStar`. -/
theorem lt_of_ne_stdConvexFeasibleSet_of_strictConvexOn {xStar y : E}
    (hf : StrictConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hx : IsStdConvexFeasible D g A b xStar) (hmin : IsMinOn f (stdConvexFeasibleSet D g A b) xStar)
    (hy : y ∈ stdConvexFeasibleSet D g A b) (hne : y ≠ xStar) : f xStar < f y := by
  by_contra! hle
  have hz_feas : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y ∈ stdConvexFeasibleSet D g A b :=
    convex_stdConvexFeasibleSet hf.1 hg hx hy (by norm_num) (by norm_num) (by norm_num)
  have hmin_z : f xStar ≤ f ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) := hmin hz_feas
  have hstrict : f ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y) <
      (1 / 2 : ℝ) * f xStar + (1 / 2 : ℝ) * f y := by
    simpa only [smul_eq_mul] using
      hf.2 hx.1 hy.1 hne.symm (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Uniqueness of the optimal primal solution on `stdConvexFeasibleSet D g A b` under
`StrictConvexOn ℝ D f` and `ConvexOn ℝ D (g i)`. -/
theorem eq_of_isMinOn_stdConvexFeasibleSet_of_strictConvexOn {x₁ x₂ : E}
    (hf : StrictConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hx₁ : x₁ ∈ stdConvexFeasibleSet D g A b) (hmin₁ : IsMinOn f (stdConvexFeasibleSet D g A b) x₁)
    (hx₂ : x₂ ∈ stdConvexFeasibleSet D g A b)
    (hmin₂ : IsMinOn f (stdConvexFeasibleSet D g A b) x₂) : x₁ = x₂ := by
  by_contra hne
  exact (lt_of_ne_stdConvexFeasibleSet_of_strictConvexOn hf hg hx₁ hmin₁ hx₂ (Ne.symm hne)).not_ge
    (hmin₂ hx₁)
end UniquenessNormed

section UniquenessKKT
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Fintype ι]
  {D : Set E} {f : E → ℝ} {g : ι → E → ℝ} {A : E →L[ℝ] F} {b : F}

/-- Strict global optimality of a standard-form KKT point under `StrictConvexOn ℝ D f`. -/
theorem IsStdKKT.lt_of_ne_of_strictConvexOn {xStar y : E} {lam : ι → ℝ} {ν : F}
    (h : IsStdKKT D f g A b xStar lam ν) (hf : StrictConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar)
    (hy : y ∈ stdConvexFeasibleSet D g A b) (hne : y ≠ xStar) : f xStar < f y :=
  lt_of_ne_stdConvexFeasibleSet_of_strictConvexOn hf hg h.feasible
    (h.isMinOn hf.convexOn hg hf_diff hg_diff) hy hne

/-- Any global minimizer on `stdConvexFeasibleSet D g A b` coincides with a standard-form KKT point
`xStar` under `StrictConvexOn ℝ D f`. -/
theorem IsStdKKT.eq_of_isMinOn_of_strictConvexOn {xStar y : E} {lam : ι → ℝ} {ν : F}
    (h : IsStdKKT D f g A b xStar lam ν) (hf : StrictConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar)
    (hy : y ∈ stdConvexFeasibleSet D g A b) (hmin : IsMinOn f (stdConvexFeasibleSet D g A b) y) :
    y = xStar :=
  eq_of_isMinOn_stdConvexFeasibleSet_of_strictConvexOn hf hg hy hmin h.mem_stdConvexFeasibleSet
    (h.isMinOn hf.convexOn hg hf_diff hg_diff)
end UniquenessKKT

/-! ### 4. Boyd–Vandenberghe Convex KKT Necessity and Equivalence under Slater's Condition -/

section SlaterSeparation
variable {E F ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

private lemma convex_combo_lt {a₁ b₁ a₂ b₂ α β : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) : α * a₁ + β * a₂ < α * b₁ + β * b₂ := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [zero_add] at hαβ; subst hαβ; linarith
  · nlinarith [mul_lt_mul_of_pos_left h₁ hα_pos, mul_le_mul_of_nonneg_left h₂.le hβ]

private lemma nonneg_of_forall_pos_mul_add_pos {a c : ℝ} (h : ∀ t > 0, 0 < a * t + c) : 0 ≤ a := by
  by_contra! ha
  set t : ℝ := (|c| + 1) / (-a) + 1 with ht_def
  have ht : 0 < t := add_pos_of_pos_of_nonneg (div_pos (by positivity) (neg_pos.2 ha)) zero_le_one
  have hp := h t ht
  have hm : (-a) * ((|c| + 1) / (-a)) = |c| + 1 := mul_div_cancel₀ _ (by linarith)
  nlinarith [le_abs_self c]

private lemma exists_nonneg_lagrangian_le_on_ker
    {D : Set E} {f : E → ℝ} {g : ι → E → ℝ} {A : E →L[ℝ] F} {b : F} {xStar : E}
    (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hSlater : HasStdSlater D g A b) (hx : IsStdConvexFeasible D g A b xStar)
    (hmin : IsMinOn f (stdConvexFeasibleSet D g A b) xStar) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∀ d : A.ker, xStar + (d : E) ∈ D →
      f xStar ≤ f (xStar + (d : E)) + ∑ i, lam i * g i (xStar + (d : E)) := by
  classical
  let N : Submodule ℝ E := A.ker
  let K : Set N := {d : N | xStar + (d : E) ∈ D}
  have h0K : (0 : N) ∈ K := by simpa [K] using hx.1
  have hcomb : ∀ (d₁ d₂ : N) {α β : ℝ}, α + β = 1 →
      xStar + ((α • d₁ + β • d₂ : N) : E) = α • (xStar + (d₁ : E)) + β • (xStar + (d₂ : E)) := by
    intro d₁ d₂ α β hαβ
    have hx_split : xStar = α • xStar + β • xStar := by rw [← add_smul, hαβ, one_smul]
    calc xStar + ((α • d₁ + β • d₂ : N) : E)
        = (α • xStar + β • xStar) + (α • (d₁ : E) + β • (d₂ : E)) := by rw [← hx_split]; rfl
      _ = α • (xStar + (d₁ : E)) + β • (xStar + (d₂ : E)) := by module
  have hK_conv : Convex ℝ K := fun d₁ hd₁ d₂ hd₂ α β hα hβ hαβ ↦ by
    change xStar + ((α • d₁ + β • d₂ : N) : E) ∈ D
    rw [hcomb d₁ d₂ hαβ]; exact hf.1 hd₁ hd₂ hα hβ hαβ
  let S : Set (ℝ × (ι → ℝ)) :=
    {p | ∃ d ∈ K, f (xStar + (d : E)) - f xStar < p.1 ∧ ∀ i, g i (xStar + (d : E)) < p.2 i}
  have hS_open : IsOpen S := by
    have hS_eq : S = ⋃ d ∈ K, Ioi (f (xStar + (d : E)) - f xStar) ×ˢ
        Set.pi Set.univ (fun i ↦ Ioi (g i (xStar + (d : E)))) := by
      ext ⟨t, u⟩
      simp only [mem_iUnion, exists_prop, mem_prod, mem_Ioi, Set.mem_pi, mem_univ, forall_true_left]
      rfl
    rw [hS_eq]
    exact isOpen_biUnion fun d _ ↦
      isOpen_Ioi.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)
  have hS_conv : Convex ℝ S := by
    rintro ⟨t₁, u₁⟩ ⟨d₁, hd₁, ht₁, hu₁⟩ ⟨t₂, u₂⟩ ⟨d₂, hd₂, ht₂, hu₂⟩ α β hα hβ hαβ
    dsimp only at ht₁ hu₁ ht₂ hu₂
    refine ⟨α • d₁ + β • d₂, hK_conv hd₁ hd₂ hα hβ hαβ, ?_, fun i ↦ ?_⟩
    · have hcf := hf.2 hd₁ hd₂ hα hβ hαβ
      rw [← hcomb d₁ d₂ hαβ, smul_eq_mul, smul_eq_mul] at hcf
      have hlt := convex_combo_lt ht₁ ht₂ hα hβ hαβ
      have hsplit : α * (f (xStar + (d₁ : E)) - f xStar) + β * (f (xStar + (d₂ : E)) - f xStar) =
          α * f (xStar + (d₁ : E)) + β * f (xStar + (d₂ : E)) - f xStar := by
        linear_combination -f xStar * hαβ
      change f (xStar + ((α • d₁ + β • d₂ : N) : E)) - f xStar < α * t₁ + β * t₂; linarith
    · have hcg := (hg i).2 hd₁ hd₂ hα hβ hαβ
      rw [← hcomb d₁ d₂ hαβ, smul_eq_mul, smul_eq_mul] at hcg
      have hlt := convex_combo_lt (hu₁ i) (hu₂ i) hα hβ hαβ
      change g i (xStar + ((α • d₁ + β • d₂ : N) : E)) < α * u₁ i + β * u₂ i; linarith
  have h0_not_mem : (0 : ℝ × (ι → ℝ)) ∉ S := by
    rintro ⟨d, hd, hft, hgu⟩
    dsimp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hft hgu
    have hy_feas : xStar + (d : E) ∈ stdConvexFeasibleSet D g A b :=
      ⟨hd, fun i ↦ (hgu i).le, by rw [map_add, show A (d : E) =
          0 from d.property, add_zero]; exact hx.2.2⟩
    have hmin_y : f xStar ≤ f (xStar + (d : E)) := hmin hy_feas; linarith
  obtain ⟨f_hb, hf_hb⟩ := _root_.geometric_hahn_banach_open_point hS_conv hS_open h0_not_mem
  let L : StrongDual ℝ (ℝ × (ι → ℝ)) := -f_hb
  have hL_pos : ∀ p ∈ S, 0 < L p := fun p hp ↦ by
    have hlt := hf_hb p hp; rw [map_zero] at hlt; simpa [L] using hlt
  let μ₀ : ℝ := L (1, 0)
  let lam₀ : ι → ℝ := fun i ↦ L (0, Pi.single i 1)
  have hL_eq : ∀ (t : ℝ) (u : ι → ℝ), L (t, u) = μ₀ * t + ∑ i, lam₀ i * u i := fun t u ↦ by
    let Lu : (ι → ℝ) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ))
    have hpair : ((t, u) : ℝ × (ι → ℝ)) = t • ((1 : ℝ), (0 : ι → ℝ)) + (0, u) := by ext <;> simp
    have hu : u = ∑ i : ι, u i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
    have hLu : L (0, u) = ∑ i, lam₀ i * u i := by
      change Lu u = ∑ i, lam₀ i * u i; conv_lhs => rw [hu]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul]; change u i * L (0, Pi.single i 1) = lam₀ i * u i; ring
    rw [hpair, map_add, map_smul, hLu]; simp [μ₀, mul_comm]
  have hL_one_pos : 0 < μ₀ + ∑ i, lam₀ i := by
    simpa [hL_eq] using hL_pos ((1 : ℝ), fun _ : ι ↦ (1 : ℝ))
      ⟨0, h0K, by simp, fun i ↦ by simpa using lt_of_le_of_lt (hx.2.1 i) zero_lt_one⟩
  have hμ₀_nonneg : 0 ≤ μ₀ := nonneg_of_forall_pos_mul_add_pos fun t ht ↦ by
    simpa [hL_eq] using hL_pos (t, fun _ : ι ↦ (1 : ℝ))
      ⟨0, h0K, by simpa using ht, fun i ↦ by simpa using lt_of_le_of_lt (hx.2.1 i) zero_lt_one⟩
  have hlam₀_nonneg : ∀ i, 0 ≤ lam₀ i := fun i ↦
    nonneg_of_forall_pos_mul_add_pos (c := μ₀ + ∑ j ∈ Finset.univ.erase i, lam₀ j) fun M hM ↦ by
      let uM : ι → ℝ := fun j ↦ if j = i then M else 1
      have hpos := hL_pos ((1 : ℝ), uM) ⟨0, h0K, by simp, fun j ↦ by
        by_cases hj : j = i
        · simpa [uM, hj] using lt_of_le_of_lt (hx.2.1 i) hM
        · simpa [uM, hj] using lt_of_le_of_lt (hx.2.1 j) zero_lt_one⟩
      rw [hL_eq, mul_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hpos
      have herase : ∑ j ∈ Finset.univ.erase i, lam₀ j * uM j =
          ∑ j ∈ Finset.univ.erase i, lam₀ j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [uM, Finset.ne_of_mem_erase hj]
      rw [herase, show lam₀ i * uM i = lam₀ i * M by simp [uM]] at hpos; linarith
  have hK_ineq : ∀ d ∈ K,
      0 ≤ μ₀ * (f (xStar + (d : E)) - f xStar) + ∑ i, lam₀ i * g i (xStar + (d : E)) := by
    intro d hd; by_contra! hneg
    set S₀ := μ₀ * (f (xStar + (d : E)) - f xStar) + ∑ i, lam₀ i * g i (xStar + (d : E))
    set C := μ₀ + ∑ i, lam₀ i
    let ε : ℝ := (-S₀) / (C + 1)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have hpos := hL_pos (f (xStar + (d : E)) - f xStar + ε, fun i ↦ g i (xStar + (d : E)) + ε)
      ⟨d, hd, by linarith, fun i ↦ by linarith⟩
    have hexpand : L (f (xStar + (d : E)) - f xStar + ε, fun i ↦ g i (xStar + (d : E)) + ε) =
        S₀ + ε * C := by
      rw [hL_eq]; simp only [S₀, C, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
    rw [hexpand] at hpos
    have hmul : ε * (C + 1) = -S₀ := div_mul_cancel₀ (-S₀) (by linarith)
    nlinarith
  have hμ₀_pos : 0 < μ₀ := by
    refine lt_of_le_of_ne hμ₀_nonneg fun hμ₀_zero ↦ ?_
    obtain ⟨xSl, hxSl_D, hxSl_neg, hxSl_eq⟩ := hSlater
    have hdSl_ker : xSl - xStar ∈ N := by
      change A (xSl - xStar) = 0
      rw [map_sub, sub_eq_zero.1 hxSl_eq, sub_eq_zero.1 hx.2.2, sub_self]
    have hSl_ineq := hK_ineq ⟨xSl - xStar, hdSl_ker⟩ (by simpa [K] using hxSl_D)
    rw [← hμ₀_zero, zero_mul, zero_add] at hSl_ineq; simp only [add_sub_cancel] at hSl_ineq
    have hall_np : ∀ i ∈ Finset.univ, lam₀ i * g i xSl ≤ 0 := fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam₀_nonneg i) (hxSl_neg i).le
    have hsum_zero := (Finset.sum_eq_zero_iff_of_nonpos hall_np).1
      (le_antisymm (Finset.sum_nonpos hall_np) hSl_ineq)
    have hlam₀_zero : ∀ i, lam₀ i = 0 := fun i ↦
      (mul_eq_zero.1 (hsum_zero i (Finset.mem_univ i))).resolve_right (hxSl_neg i).ne
    simp [← hμ₀_zero, hlam₀_zero] at hL_one_pos
  refine ⟨fun i ↦ lam₀ i / μ₀, fun i ↦ div_nonneg (hlam₀_nonneg i) hμ₀_pos.le, fun d hd ↦ ?_⟩
  have h := div_nonneg (hK_ineq d hd) hμ₀_pos.le
  have hdiv : (μ₀ * (f (xStar + (d : E)) - f xStar) + ∑ i, lam₀ i * g i (xStar + (d : E))) / μ₀ =
      (f (xStar + (d : E)) - f xStar) + ∑ i, (lam₀ i / μ₀) * g i (xStar + (d : E)) := by
    rw [add_div, mul_div_cancel_left₀ _ hμ₀_pos.ne', Finset.sum_div]; simp [div_mul_eq_mul_div]
  linarith
end SlaterSeparation

section SlaterNecessity
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
  {D : Set E} {f : E → ℝ} {g : ι → E → ℝ} {A : E →L[ℝ] F} {b : F} {xStar : E}

/-- **Boyd–Vandenberghe convex KKT necessity under Slater's condition** (with no rank or
surjectivity assumption on `A`): if `D ∈ 𝓝 xStar`, `f` and each `g i` are convex on `D` and
differentiable at `xStar`, `HasStdSlater D g A b` holds, and `xStar` is a global minimizer on
`stdConvexFeasibleSet D g A b`, then `xStar` admits standard-form KKT multipliers `(lam, ν)`. -/
theorem exists_isStdKKT_of_isMinOn_of_hasStdSlater
    (hD : D ∈ 𝓝 xStar) (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar)
    (hSlater : HasStdSlater D g A b) (hx : IsStdConvexFeasible D g A b xStar)
    (hmin : IsMinOn f (stdConvexFeasibleSet D g A b) xStar) :
    ∃ (lam : ι → ℝ) (ν : F), IsStdKKT D f g A b xStar lam ν := by
  obtain ⟨lam, hlam_nonneg, hK_norm⟩ := exists_nonneg_lagrangian_le_on_ker hf hg hSlater hx hmin
  have hcompl : ∀ i, lam i * g i xStar = 0 := by
    have h0_ineq : 0 ≤ ∑ i, lam i * g i xStar := by simpa using hK_norm 0 (by simpa using hx.1)
    have hall_np : ∀ i ∈ Finset.univ, lam i * g i xStar ≤ 0 := fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hx.2.1 i)
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hall_np).1
      (le_antisymm (Finset.sum_nonpos hall_np) h0_ineq)
    exact fun i ↦ hzero i (Finset.mem_univ i)
  let G : E := ∇ f xStar + ∑ i, lam i • ∇ (g i) xStar
  let Φ : E → ℝ := fun x ↦ f x + ∑ i, lam i * g i x
  have hΦ_grad : HasFDerivAt Φ (InnerProductSpace.toDual ℝ E G) xStar := by
    have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ E (∇ f xStar)) xStar :=
      hasGradientAt_iff_hasFDerivAt.1 hf_diff.hasGradientAt
    have hg' : ∀ i, HasFDerivAt (fun x ↦ lam i * g i x)
        (InnerProductSpace.toDual ℝ E (lam i • ∇ (g i) xStar)) xStar := fun i ↦ by
      rw [map_smul]; exact (hasGradientAt_iff_hasFDerivAt.1 (hg_diff i).hasGradientAt).const_mul _
    rw [show InnerProductSpace.toDual ℝ E G = InnerProductSpace.toDual ℝ E (∇ f xStar) +
        ∑ i, InnerProductSpace.toDual ℝ E (lam i • ∇ (g i) xStar) by simp [G, map_add, map_sum]]
    exact hf'.fun_add (HasFDerivAt.fun_sum fun i _ ↦ hg' i)
  have hK_nhds : {d : A.ker | xStar + (d : E) ∈ D} ∈ 𝓝 (0 : A.ker) :=
    (continuous_const.add continuous_subtypeVal).continuousAt.preimage_mem_nhds
      (by simpa using hD)
  have hG_orth : -G ∈ A.kerᗮ := by
    rw [Submodule.mem_orthogonal']; intro v hv
    let vN : A.ker := ⟨v, hv⟩
    let ψ : ℝ → ℝ := fun t ↦ Φ (xStar + t • v)
    have hψ_min : IsLocalMin ψ 0 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t • vN) 0 := continuousAt_id.smul continuousAt_const
      filter_upwards [hcont.preimage_mem_nhds (by simpa using hK_nhds)] with t ht
      have hΦ0 : ψ 0 = f xStar := by simp [ψ, Φ, Finset.sum_eq_zero fun i _ ↦ hcompl i]
      rw [hΦ0]; exact hK_norm (t • vN) ht
    have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xStar
    have hψ_deriv : HasDerivAt ψ ⟪G, v⟫_ℝ 0 := by
      have hΦ0 : HasFDerivAt Φ (InnerProductSpace.toDual ℝ E G) (xStar + (0 : ℝ) • v) := by
        simpa using hΦ_grad
      simpa [ψ, Function.comp_def] using hΦ0.comp_hasDerivAt (0 : ℝ) hline
    rw [inner_neg_left, hψ_min.hasDerivAt_eq_zero hψ_deriv, neg_zero]
  have horth_eq : A.kerᗮ = A.adjoint.range := by simpa using A.orthogonal_ker
  rw [horth_eq] at hG_orth; obtain ⟨ν, hν⟩ := hG_orth
  have hν' : A.adjoint ν = -G := hν
  refine ⟨lam, ν, hx.1, hx.2.2, hx.2.1, hlam_nonneg, hcompl, ?_⟩
  change G + A.adjoint ν = 0; rw [hν', add_neg_cancel]

/-- Specialization of `exists_isStdKKT_of_isMinOn_of_hasStdSlater` to `IsOpen D`. -/
theorem exists_isStdKKT_of_isOpen_of_isMinOn_of_hasStdSlater
    (hD : IsOpen D) (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar)
    (hSlater : HasStdSlater D g A b) (hx : IsStdConvexFeasible D g A b xStar)
    (hmin : IsMinOn f (stdConvexFeasibleSet D g A b) xStar) :
    ∃ (lam : ι → ℝ) (ν : F), IsStdKKT D f g A b xStar lam ν :=
  exists_isStdKKT_of_isMinOn_of_hasStdSlater (hD.mem_nhds hx.1) hf hg hf_diff hg_diff hSlater hx
    hmin

/-- Specialization of `exists_isStdKKT_of_isMinOn_of_hasStdSlater` to `D = Set.univ`. -/
theorem exists_isStdKKT_univ_of_isMinOn_of_hasStdSlater
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar)
    (hSlater : HasStdSlater Set.univ g A b) (hx : IsStdConvexFeasible Set.univ g A b xStar)
    (hmin : IsMinOn f (stdConvexFeasibleSet Set.univ g A b) xStar) :
    ∃ (lam : ι → ℝ) (ν : F), IsStdKKT Set.univ f g A b xStar lam ν :=
  exists_isStdKKT_of_isMinOn_of_hasStdSlater univ_mem hf hg hf_diff hg_diff hSlater hx hmin

/-- **Boyd–Vandenberghe necessary and sufficient KKT optimality theorem** (`D ∈ 𝓝 xStar` form). -/
theorem isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT
    (hD : D ∈ 𝓝 xStar) (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar)
    (hSlater : HasStdSlater D g A b) (hx : IsStdConvexFeasible D g A b xStar) :
    IsMinOn f (stdConvexFeasibleSet D g A b) xStar ↔
      ∃ (lam : ι → ℝ) (ν : F), IsStdKKT D f g A b xStar lam ν :=
  ⟨exists_isStdKKT_of_isMinOn_of_hasStdSlater hD hf hg hf_diff hg_diff hSlater hx,
   fun ⟨_, _, hkkt⟩ ↦ hkkt.isMinOn hf hg hf_diff hg_diff⟩

/-- **Boyd–Vandenberghe necessary and sufficient KKT optimality theorem** (`IsOpen D` form). -/
theorem isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT_of_isOpen
    (hD : IsOpen D) (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar)
    (hSlater : HasStdSlater D g A b) (hx : IsStdConvexFeasible D g A b xStar) :
    IsMinOn f (stdConvexFeasibleSet D g A b) xStar ↔
      ∃ (lam : ι → ℝ) (ν : F), IsStdKKT D f g A b xStar lam ν :=
  isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT (hD.mem_nhds hx.1) hf hg hf_diff hg_diff
    hSlater hx

/-- Combined feasibility-and-optimality KKT equivalence on an open convex domain `D`. -/
theorem feasible_and_isMinOn_iff_exists_isStdKKT_of_isOpen
    (hD : IsOpen D) (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar)
    (hSlater : HasStdSlater D g A b) :
    (IsStdConvexFeasible D g A b xStar ∧ IsMinOn f (stdConvexFeasibleSet D g A b) xStar) ↔
      ∃ (lam : ι → ℝ) (ν : F), IsStdKKT D f g A b xStar lam ν :=
  ⟨fun ⟨hx, hmin⟩ ↦ exists_isStdKKT_of_isOpen_of_isMinOn_of_hasStdSlater hD hf hg hf_diff hg_diff
      hSlater hx hmin,
   fun ⟨_, _, hkkt⟩ ↦ ⟨hkkt.feasible, hkkt.isMinOn hf hg hf_diff hg_diff⟩⟩

/-- **Boyd–Vandenberghe necessary and sufficient KKT optimality theorem** (`D = Set.univ` form). -/
theorem isMinOn_stdConvexFeasibleSet_univ_iff_exists_isStdKKT
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hf_diff : DifferentiableAt ℝ f xStar) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar)
    (hSlater : HasStdSlater Set.univ g A b) (hx : IsStdConvexFeasible Set.univ g A b xStar) :
    IsMinOn f (stdConvexFeasibleSet Set.univ g A b) xStar ↔
      ∃ (lam : ι → ℝ) (ν : F), IsStdKKT Set.univ f g A b xStar lam ν :=
  isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT univ_mem hf hg hf_diff hg_diff hSlater hx
end SlaterNecessity

/-! ### 5. Concrete Nontrivial and Sharpness Witnesses -/

section Witnesses

private lemma convex_combo_sq_sub {a b u v : ℝ} (hab : a + b = 1) :
    a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; ring

private lemma norm_sq_fin2_eq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma strictConvexOn_norm_sq_fin2 :
    StrictConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have hdiff_pos : 0 < (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    by_contra! hle
    have hsq0 := sq_nonneg (x.ofLp 0 - y.ofLp 0); have hsq1 := sq_nonneg (x.ofLp 1 - y.ofLp 1)
    have h0 : x.ofLp 0 = y.ofLp 0 := by nlinarith
    have h1 : x.ofLp 1 = y.ofLp 1 := by nlinarith
    exact hne (by ext i; fin_cases i <;> assumption)
  dsimp only; rw [norm_sq_fin2_eq, norm_sq_fin2_eq, norm_sq_fin2_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid₀ := convex_combo_sq_sub (u := x.ofLp 0) (v := y.ofLp 0) hab
  have hid₁ := convex_combo_sq_sub (u := x.ofLp 1) (v := y.ofLp 1) hab
  nlinarith [mul_pos (mul_pos ha hb) hdiff_pos]

private lemma hasGradientAt_coord_eucl {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp k)
      (WithLp.toLp 2 (Pi.single k (1 : ℝ))) x := by
  let ek : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp k) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ek := by
    ext y; simp [ek, PiLp.inner_apply]
  rw [hfun]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ek).hasFDerivAt

private lemma hasGradientAt_sub_sq_coord_eucl {n : ℕ} (k : Fin n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y.ofLp k - c) ^ 2)
      ((2 * (x.ofLp k - c)) • WithLp.toLp 2 (Pi.single k (1 : ℝ))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_coord_eucl k x)).sub_const c).pow 2
  convert h using 1; ext v; simp [pow_one, mul_assoc]

private lemma hasGradientAt_sq_coord_eucl {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y.ofLp k) ^ 2)
      ((2 * x.ofLp k) • WithLp.toLp 2 (Pi.single k (1 : ℝ))) x := by
  simpa only [sub_zero] using hasGradientAt_sub_sq_coord_eucl k 0 x

private lemma hasGradientAt_norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 * x.ofLp 0) • WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) +
        (2 * x.ofLp 1) • WithLp.toLp 2 (Pi.single 1 (1 : ℝ))) x := by
  have hfeq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 := by
    ext y; exact norm_sq_fin2_eq y
  rw [hfeq, hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_sq_coord_eucl 0 x).hasFDerivAt.fun_add
    (hasGradientAt_sq_coord_eucl 1 x).hasFDerivAt

/-- **Nonlinear strictly convex witness on `EuclideanSpace ℝ (Fin 2)`**: minimizing `f x = ‖x‖ ^ 2`
subject to the disk constraint `g 0 x = (x 0 - 2) ^ 2 + (x 1) ^ 2 - 1 ≤ 0` and equality `x 1 = 0`
satisfies `HasStdSlater` at `(2, 0)` and exact KKT optimality at `x* = (1, 0)` with `lam 0 = 1`
and `ν = 0`, making `(1, 0)` the unique global minimizer. -/
theorem exists_nonlinear_strictConvex_stdKKT_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ (x.ofLp 0 - 2) ^ 2 + (x.ofLp 1) ^ 2 - 1
    let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (Matrix.toEuclideanLin M).toContinuousLinearMap
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    StrictConvexOn ℝ Set.univ f ∧ (∀ i, ConvexOn ℝ Set.univ (g i)) ∧
      HasStdSlater Set.univ g A 0 ∧ IsStdKKT Set.univ f g A 0 xStar (fun _ ↦ 1) 0 ∧
      IsMinOn f (stdConvexFeasibleSet Set.univ g A 0) xStar ∧
      ∀ y ∈ stdConvexFeasibleSet Set.univ g A 0, y ≠ xStar → f xStar < f y := by
  intro f g M A xStar
  have hf_strict : StrictConvexOn ℝ Set.univ f := strictConvexOn_norm_sq_fin2
  have hg_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (g i) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hshift : a * x.ofLp 0 + b * y.ofLp 0 - 2 = a * (x.ofLp 0 - 2) + b * (y.ofLp 0 - 2) := by
      linear_combination 2 * hab
    rw [hshift]
    have hid₀ := convex_combo_sq_sub (u := x.ofLp 0 - 2) (v := y.ofLp 0 - 2) hab
    have hid₁ := convex_combo_sq_sub (u := x.ofLp 1) (v := y.ofLp 1) hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.ofLp 0 - 2 - (y.ofLp 0 - 2))),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.ofLp 1 - y.ofLp 1))]
  have hSlater : HasStdSlater Set.univ g A 0 :=
    ⟨WithLp.toLp 2 ![2, 0], mem_univ _, fun _ ↦ by norm_num [g],
      by ext k; fin_cases k; simp [A, M, Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩
  have hg_grad : HasGradientAt (g 0)
      ((2 * (xStar.ofLp 0 - 2)) • WithLp.toLp 2 (Pi.single 0 (1 : ℝ)) +
        (2 * xStar.ofLp 1) • WithLp.toLp 2 (Pi.single 1 (1 : ℝ))) xStar := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact ((hasGradientAt_sub_sq_coord_eucl 0 2 xStar).hasFDerivAt.fun_add
      (hasGradientAt_sq_coord_eucl 1 xStar).hasFDerivAt).sub_const 1
  have hkkt : IsStdKKT Set.univ f g A 0 xStar (fun _ ↦ 1) 0 := by
    refine ⟨mem_univ _, ?_, fun _ ↦ by norm_num [g, xStar], fun _ ↦ zero_le_one,
      fun _ ↦ by norm_num [g, xStar], ?_⟩
    · ext k; fin_cases k; simp [A, M, xStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    · rw [(hasGradientAt_norm_sq_fin2 xStar).gradient, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hg_grad.gradient, map_zero, add_zero]
      ext k; fin_cases k
      · norm_num [xStar]
      · simp [xStar]
  have hf_diff : DifferentiableAt ℝ f xStar :=
    (hasGradientAt_norm_sq_fin2 xStar).hasFDerivAt.differentiableAt
  have hg_diff : ∀ i, DifferentiableAt ℝ (g i) xStar := fun i ↦ by
    fin_cases i; exact hg_grad.hasFDerivAt.differentiableAt
  exact ⟨hf_strict, hg_conv, hSlater, hkkt,
    hkkt.isMinOn hf_strict.convexOn hg_conv hf_diff hg_diff,
    fun y hy hne ↦ hkkt.lt_of_ne_of_strictConvexOn hf_strict hg_conv hf_diff hg_diff hy hne⟩

/-- **Rank-deficient duplicate-row equality witness on `EuclideanSpace ℝ (Fin 2)`**: for
`M = Matrix.of ![![1, 1], ![1, 1]]`, `A` is non-surjective and `stdConvexToNLP` fails LICQ at
`x* = (1 / 2, 1 / 2)` due to identical equality rows, yet `HasStdSlater` holds at `(1, 0)` and
`exists_isStdKKT_univ_of_isMinOn_of_hasStdSlater` produces a KKT multiplier pair `(lam, ν)`. -/
theorem exists_rankDeficient_hasStdSlater_stdKKT_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ -x.ofLp 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Matrix.toEuclideanLin M).toContinuousLinearMap
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    ¬ Function.Surjective A ∧ ¬ (stdConvexToNLP f g A b).HasLICQ xStar ∧
      HasStdSlater Set.univ g A b ∧ IsMinOn f (stdConvexFeasibleSet Set.univ g A b) xStar ∧
      ∃ (lam : Fin 1 → ℝ) (ν : EuclideanSpace ℝ (Fin 2)),
        IsStdKKT Set.univ f g A b xStar lam ν := by
  intro f g M A b xStar
  have hnot_surj : ¬ Function.Surjective A := by
    rintro hsurj; obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 ![1, 0])
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hx
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hx
    simp [A, M, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] at h0 h1
    linarith
  have hnot_licq : ¬ (stdConvexToNLP f g A b).HasLICQ xStar := by
    rw [(stdConvexToNLP f g A b).hasLICQ_iff_forall_sum_eq_zero xStar]; intro hall
    have heq01 : (stdConvexToNLP f g A b).eqCon 0 = (stdConvexToNLP f g A b).eqCon 1 := by
      ext y; simp [stdConvexToNLP_eqCon, A, M, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_two]
    have hres := hall ![1, -1] 0 (fun _ _ ↦ rfl) (by rw [Fin.sum_univ_two]; simp [heq01])
    have h10 : (1 : ℝ) = 0 := congr_fun hres.1 0; norm_num at h10
  have hSlater : HasStdSlater Set.univ g A b :=
    ⟨WithLp.toLp 2 ![1, 0], mem_univ _, fun _ ↦ by norm_num [g],
      by ext k; fin_cases k <;> simp [A, M, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩
  have hx_feas : IsStdConvexFeasible Set.univ g A b xStar := by
    refine ⟨mem_univ _, fun _ ↦ by norm_num [g, xStar], ?_⟩
    ext k; fin_cases k <;> simp [A, M, b, xStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply] <;>
      norm_num
  have hmin : IsMinOn f (stdConvexFeasibleSet Set.univ g A b) xStar := fun y hy ↦ by
    have hy0 : y.ofLp 0 + y.ofLp 1 - 1 = 0 := by
      simpa [A, M, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
        using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hy.2.2
    change ‖xStar‖ ^ 2 ≤ ‖y‖ ^ 2; rw [norm_sq_fin2_eq xStar, norm_sq_fin2_eq y]
    have hx_val : (xStar.ofLp 0) ^ 2 + (xStar.ofLp 1) ^ 2 = 1 / 2 := by norm_num [xStar]
    rw [hx_val]; nlinarith [sq_nonneg (y.ofLp 0 - 1 / 2)]
  have hg_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (g i) := fun _ ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  have hf_diff : DifferentiableAt ℝ f xStar :=
    (hasGradientAt_norm_sq_fin2 xStar).hasFDerivAt.differentiableAt
  have hg_diff : ∀ i : Fin 1, DifferentiableAt ℝ (g i) xStar := fun _ ↦
    (hasGradientAt_coord_eucl 0 xStar).hasFDerivAt.fun_neg.differentiableAt
  exact ⟨hnot_surj, hnot_licq, hSlater, hmin,
    exists_isStdKKT_univ_of_isMinOn_of_hasStdSlater strictConvexOn_norm_sq_fin2.convexOn hg_conv
      hf_diff hg_diff hSlater hx_feas hmin⟩

/-- **Slater-failure sharpness counterexample on `EuclideanSpace ℝ (Fin 1)`**: for `f x = x 0` and
`g 0 x = (x 0) ^ 2` (`F = EuclideanSpace ℝ (Fin 0)`, `A = 0`, `b = 0`), `f` and `g 0` are `C^∞` and
convex on `Set.univ`, `0` is the unique global minimizer on `stdConvexFeasibleSet`, Slater's
condition fails, and no `(lam, ν)` satisfies `IsStdKKT Set.univ f g 0 0 0 lam ν`. -/
theorem exists_convex_smooth_min_not_hasStdSlater_no_stdKKT_fin1 :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x.ofLp 0
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (x.ofLp 0) ^ 2
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 0) := 0
    ContDiff ℝ ∞ f ∧ (∀ i, ContDiff ℝ ∞ (g i)) ∧
      ConvexOn ℝ Set.univ f ∧ (∀ i, ConvexOn ℝ Set.univ (g i)) ∧
      IsStdConvexFeasible Set.univ g A 0 0 ∧ IsMinOn f (stdConvexFeasibleSet Set.univ g A 0) 0 ∧
      (∀ y ∈ stdConvexFeasibleSet Set.univ g A 0, y = 0) ∧ ¬ HasStdSlater Set.univ g A 0 ∧
      ¬ ∃ (lam : Fin 1 → ℝ) (ν : EuclideanSpace ℝ (Fin 0)),
          IsStdKKT Set.univ f g A 0 0 lam ν := by
  intro f g A
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have hf_eq : f = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e0 := by
    ext y; simp [f, e0, PiLp.inner_apply]
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [hf_eq]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e0).contDiff
  have hg_smooth : ∀ i : Fin 1, ContDiff ℝ ∞ (g i) := fun _ ↦ hf_smooth.pow 2
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [f]⟩
  have hg_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (g i) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid := convex_combo_sq_sub (u := x.ofLp 0) (v := y.ofLp 0) hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.ofLp 0 - y.ofLp 0))]
  have hfeas0 : IsStdConvexFeasible Set.univ g A 0 0 :=
    ⟨mem_univ _, fun _ ↦ by simp [g], by simp [A]⟩
  have hfeas_eq_zero : ∀ y ∈ stdConvexFeasibleSet Set.univ g A 0, y = 0 := fun y hy ↦ by
    have hz : y.ofLp 0 = 0 := by nlinarith [hy.2.1 0, sq_nonneg (y.ofLp 0)]
    ext i; fin_cases i; exact hz
  have hmin : IsMinOn f (stdConvexFeasibleSet Set.univ g A 0) 0 := fun y hy ↦ by
    change f 0 ≤ f y; rw [hfeas_eq_zero y hy]
  have hnot_slater : ¬ HasStdSlater Set.univ g A 0 := by
    rintro ⟨x, _, hxg, _⟩; linarith [hxg 0, sq_nonneg (x.ofLp 0)]
  have hnot_kkt : ¬ ∃ (lam : Fin 1 → ℝ) (ν : EuclideanSpace ℝ (Fin 0)),
      IsStdKKT Set.univ f g A 0 0 lam ν := by
    rintro ⟨lam, ν, hkkt⟩
    have hf_grad : ∇ f 0 = e0 := (hasGradientAt_coord_eucl 0 0).gradient
    have hg_grad : ∇ (g 0) 0 = 0 := by simpa using (hasGradientAt_sq_coord_eucl 0 0).gradient
    have hstat := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hkkt.stationarity
    rw [hf_grad, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hg_grad,
      smul_zero, add_zero, show A.adjoint ν = 0 by simp [A], add_zero] at hstat
    simp [e0] at hstat
  exact ⟨hf_smooth, hg_smooth, hf_conv, hg_conv, hfeas0, hmin, hfeas_eq_zero, hnot_slater,
    hnot_kkt⟩
end Witnesses

end Optimization
