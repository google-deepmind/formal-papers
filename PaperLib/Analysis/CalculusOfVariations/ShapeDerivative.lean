/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Planar Curl Duality, Domain Perturbation Shape Calculus, and Riesz Shape Gradients

This module develops foundational shape-calculus infrastructure on Euclidean spaces, $2 \times 2$
domain perturbations, normed vector spaces, and coercive Hilbert spaces:

1. **Planar quarter-turn rotation and curl duality** on `EuclideanSpace ℝ (Fin 2)`: the isometric
   quarter-turn `EuclideanSpace.rotQuarterFinTwoₗᵢ` ($v \mapsto (-v_1, v_0)$) and planar curl
   `EuclideanSpace.curl2Dₗᵢ` ($g \mapsto (g_1, -g_0)$), their algebraic and orthogonality laws,
   bridges to `Matrix.rotQuarterFinTwo`, and the planar normal-tangent curl duality identity
   $\langle \mathrm{curl}_{2\mathrm{D}}(g), n \rangle = \langle g, J n \rangle$.
2. **Frobenius contraction bridges and sensitivity tensors**: outer-product and identity-trace
   contractions for `Matrix.frobInner`, Euclidean inner-product bridges, the symmetric diffusion
   shape-sensitivity tensor `Matrix.shapePerturbTension`, and the Laurain--Sturm magnetostatic
   shape tensor `Matrix.laurainSturmTensor`.
3. **First-order domain perturbation calculus**: the linear deformation gradient
   `Matrix.shapePerturb` ($I + t A$), cofactor-determinant inverse formulas, Jacobian and inverse
   Jacobian derivatives at $t = 0$, and exact shape derivatives of the pulled-back diffusion
   density `Matrix.pulledBackDiffusionDensity` and magnetization residual density
   `Matrix.pulledBackMagDensity`.
4. **Céa and averaged-adjoint Lagrangian differentiation**: abstract differentiation of parametrized
   linear evaluation curves, Céa's Lagrangian differentiation theorem
   (`Calculus.hasDerivAt_ceaLagrangian_zero` and parametric variant), Sturm's averaged-adjoint
   difference identity and differentiation theorem (`Calculus.hasDerivAt_averagedAdjoint_zero`),
   and derivative formulas for quadratic tracking functionals.
5. **Coercive Riesz shape-gradient descent**: `IsCoercive.rieszShapeGradient` built on
   `IsCoercive.solutionOfFunctional`, existence/uniqueness, coercive descent bounds, and the
   strict descent equivalence $dJ(\nabla_{\!B} J) < 0 \iff dJ \ne 0$.

## Main declarations

- `EuclideanSpace.rotQuarterFinTwoₗᵢ`, `EuclideanSpace.curl2Dₗᵢ`,
  `EuclideanSpace.inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ`,
  `EuclideanSpace.sq_inner_curl2Dₗᵢ_sub_eq`: planar rotation/curl isometries and normal-tangent
  duality.
- `Matrix.frobInner_vecMulVec_left`, `Matrix.frobInner_vecMulVec_right`,
  `Matrix.frobInner_one_left`, `Matrix.frobInner_one_right`, `Matrix.shapePerturbTension`,
  `Matrix.laurainSturmTensor`: Frobenius contraction bridges and sensitivity tensors.
- `Matrix.shapePerturb`, `Matrix.shapePerturb_det_eq`,
  `Matrix.hasDerivAt_det_shapePerturb_zero`, `Matrix.hasDerivAt_inv_det_shapePerturb_zero`,
  `Matrix.pulledBackDiffusionDensity`, `Matrix.hasDerivAt_pulledBackDiffusionDensity_zero`,
  `Matrix.pulledBackMagDensity`, `Matrix.hasDerivAt_pulledBackMagDensity_zero`: first-order domain
  perturbation calculus.
- `Calculus.hasDerivAt_clm_apply_zero`, `Calculus.hasDerivAt_ceaLagrangian_zero`,
  `Calculus.hasDerivAt_ceaLagrangian_timeDep_zero`, `Calculus.averagedAdjoint_sub_eq`,
  `Calculus.hasDerivAt_averagedAdjoint_zero`,
  `Calculus.hasFDerivAt_sq_norm_sub_continuousLinearMap`,
  `Calculus.hasDerivAt_sq_sub_continuousLinearMap_comp`: Céa / averaged-adjoint differentiation and
  quadratic tracking derivatives.
- `IsCoercive.rieszShapeGradient`, `IsCoercive.apply_rieszShapeGradient`,
  `IsCoercive.existsUnique_rieszShapeGradient`,
  `IsCoercive.dJ_rieszShapeGradient_le_neg_mul_norm_sq`,
  `IsCoercive.dJ_rieszShapeGradient_nonpos`, `IsCoercive.rieszShapeGradient_eq_zero_iff`,
  `IsCoercive.dJ_rieszShapeGradient_lt_zero_iff`: Riesz shape-gradient descent API.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

/-! ### Planar quarter-turn rotation and curl duality -/

namespace EuclideanSpace

/-- Counter-clockwise quarter-turn rotation on `EuclideanSpace ℝ (Fin 2)`, sending
$(v_0, v_1)$ to $(-v_1, v_0)$, packaged as a linear isometry equivalence. -/
@[expose] def rotQuarterFinTwoₗᵢ :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 1, -v 0]
  map_add' u v := by ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (-v 1) ^ 2 + (v 0) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    ring

/-- Explicit vector formula for `EuclideanSpace.rotQuarterFinTwoₗᵢ`. -/
lemma rotQuarterFinTwoₗᵢ_apply (v : EuclideanSpace ℝ (Fin 2)) :
    rotQuarterFinTwoₗᵢ v = WithLp.toLp 2 ![-v 1, v 0] := rfl

/-- The `0`-th coordinate of `EuclideanSpace.rotQuarterFinTwoₗᵢ v` is `-v 1`. -/
@[simp, grind =] lemma rotQuarterFinTwoₗᵢ_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rotQuarterFinTwoₗᵢ v 0 = -v 1 := rfl

/-- The `1`-st coordinate of `EuclideanSpace.rotQuarterFinTwoₗᵢ v` is `v 0`. -/
@[simp, grind =] lemma rotQuarterFinTwoₗᵢ_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    rotQuarterFinTwoₗᵢ v 1 = v 0 := rfl

/-- Explicit vector formula for `EuclideanSpace.rotQuarterFinTwoₗᵢ.symm`. -/
lemma rotQuarterFinTwoₗᵢ_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    rotQuarterFinTwoₗᵢ.symm v = WithLp.toLp 2 ![v 1, -v 0] := rfl

/-- The `0`-th coordinate of `EuclideanSpace.rotQuarterFinTwoₗᵢ.symm v` is `v 1`. -/
@[simp, grind =] lemma rotQuarterFinTwoₗᵢ_symm_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rotQuarterFinTwoₗᵢ.symm v 0 = v 1 := rfl

/-- The `1`-st coordinate of `EuclideanSpace.rotQuarterFinTwoₗᵢ.symm v` is `-v 0`. -/
@[simp, grind =] lemma rotQuarterFinTwoₗᵢ_symm_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    rotQuarterFinTwoₗᵢ.symm v 1 = -v 0 := rfl

/-- Applying `EuclideanSpace.rotQuarterFinTwoₗᵢ` twice negates the vector ($J^2 = -I$). -/
@[simp, grind =] theorem rotQuarterFinTwoₗᵢ_rotQuarterFinTwoₗᵢ (v : EuclideanSpace ℝ (Fin 2)) :
    rotQuarterFinTwoₗᵢ (rotQuarterFinTwoₗᵢ v) = -v := by
  ext i; fin_cases i <;> simp

/-- Every vector is orthogonal to its quarter-turn rotation. -/
@[simp, grind =] theorem inner_self_rotQuarterFinTwoₗᵢ (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, rotQuarterFinTwoₗᵢ v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rotQuarterFinTwoₗᵢ_apply_zero,
    rotQuarterFinTwoₗᵢ_apply_one]
  ring

/-- Every quarter-turn rotated vector is orthogonal to the original vector. -/
@[simp, grind =] theorem inner_rotQuarterFinTwoₗᵢ_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotQuarterFinTwoₗᵢ v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_rotQuarterFinTwoₗᵢ]

/-- Skew-symmetry of `EuclideanSpace.rotQuarterFinTwoₗᵢ` with respect to the Euclidean inner
product. -/
theorem inner_rotQuarterFinTwoₗᵢ_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotQuarterFinTwoₗᵢ u, v⟫_ℝ = -⟪u, rotQuarterFinTwoₗᵢ v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rotQuarterFinTwoₗᵢ_apply_zero,
    rotQuarterFinTwoₗᵢ_apply_one]
  ring

/-- Bridge between `EuclideanSpace.rotQuarterFinTwoₗᵢ` and `Matrix.rotQuarterFinTwo *ᵥ v.ofLp`. -/
theorem rotQuarterFinTwoₗᵢ_eq_toLp_mulVec (v : EuclideanSpace ℝ (Fin 2)) :
    rotQuarterFinTwoₗᵢ v = WithLp.toLp 2 (Matrix.rotQuarterFinTwo *ᵥ v.ofLp) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Bridge between `EuclideanSpace.rotQuarterFinTwoₗᵢ` and
`Matrix.rotQuarterFinTwo.toEuclideanLin`. -/
theorem rotQuarterFinTwoₗᵢ_eq_toEuclideanLin (v : EuclideanSpace ℝ (Fin 2)) :
    rotQuarterFinTwoₗᵢ v = Matrix.rotQuarterFinTwo.toEuclideanLin v := by
  rw [rotQuarterFinTwoₗᵢ_eq_toLp_mulVec, Matrix.toLpLin_apply]

/-- Planar $2\mathrm{D}$ curl operator on `EuclideanSpace ℝ (Fin 2)` sending
$g = (g_0, g_1)$ to $(g_1, -g_0)$ (corresponding to $\mathrm{curl}((0, 0, u)^{\mathsf{T}})$
applied to $\nabla u$), packaged as the inverse linear isometry equivalence
`rotQuarterFinTwoₗᵢ.symm`. -/
@[expose] def curl2Dₗᵢ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  rotQuarterFinTwoₗᵢ.symm

/-- Explicit vector formula for `EuclideanSpace.curl2Dₗᵢ`. -/
lemma curl2Dₗᵢ_apply (g : EuclideanSpace ℝ (Fin 2)) :
    curl2Dₗᵢ g = WithLp.toLp 2 ![g 1, -g 0] := rfl

/-- The `0`-th coordinate of `EuclideanSpace.curl2Dₗᵢ g` is `g 1`. -/
@[simp, grind =] lemma curl2Dₗᵢ_apply_zero (g : EuclideanSpace ℝ (Fin 2)) :
    curl2Dₗᵢ g 0 = g 1 := rfl

/-- The `1`-st coordinate of `EuclideanSpace.curl2Dₗᵢ g` is `-g 0`. -/
@[simp, grind =] lemma curl2Dₗᵢ_apply_one (g : EuclideanSpace ℝ (Fin 2)) :
    curl2Dₗᵢ g 1 = -g 0 := rfl

/-- `EuclideanSpace.curl2Dₗᵢ` is the inverse quarter-turn rotation `rotQuarterFinTwoₗᵢ.symm`. -/
lemma curl2Dₗᵢ_eq_rotQuarterFinTwoₗᵢ_symm : curl2Dₗᵢ = rotQuarterFinTwoₗᵢ.symm := rfl

/-- Pointwise relation $\mathrm{curl}_{2\mathrm{D}}(g) = -J_{\mathbb{R}^2}(g)$. -/
theorem curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ (g : EuclideanSpace ℝ (Fin 2)) :
    curl2Dₗᵢ g = -rotQuarterFinTwoₗᵢ g := by
  ext i; fin_cases i <;> simp

/-- Applying `EuclideanSpace.curl2Dₗᵢ` twice negates the vector. -/
@[simp, grind =] theorem curl2Dₗᵢ_curl2Dₗᵢ (g : EuclideanSpace ℝ (Fin 2)) :
    curl2Dₗᵢ (curl2Dₗᵢ g) = -g := by
  ext i; fin_cases i <;> simp

/-- Every vector is orthogonal to its planar curl. -/
@[simp, grind =] theorem inner_self_curl2Dₗᵢ (g : EuclideanSpace ℝ (Fin 2)) :
    ⟪g, curl2Dₗᵢ g⟫_ℝ = 0 := by
  rw [curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ, inner_neg_right, inner_self_rotQuarterFinTwoₗᵢ,
    neg_zero]

/-- Every planar curl vector is orthogonal to the original vector. -/
@[simp, grind =] theorem inner_curl2Dₗᵢ_self (g : EuclideanSpace ℝ (Fin 2)) :
    ⟪curl2Dₗᵢ g, g⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_curl2Dₗᵢ]

/-- Matrix representation of `EuclideanSpace.curl2Dₗᵢ` via `Matrix.rotQuarterFinTwoᵀ`. -/
theorem curl2Dₗᵢ_eq_toLp_mulVec (g : EuclideanSpace ℝ (Fin 2)) :
    curl2Dₗᵢ g = WithLp.toLp 2 (Matrix.rotQuarterFinTwoᵀ *ᵥ g.ofLp) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Bridge between `EuclideanSpace.curl2Dₗᵢ` and `Matrix.rotQuarterFinTwoᵀ.toEuclideanLin`. -/
theorem curl2Dₗᵢ_eq_toEuclideanLin (g : EuclideanSpace ℝ (Fin 2)) :
    curl2Dₗᵢ g = Matrix.rotQuarterFinTwoᵀ.toEuclideanLin g := by
  rw [curl2Dₗᵢ_eq_toLp_mulVec, Matrix.toLpLin_apply]

/-- **Planar Normal–Tangent Curl Duality**: the normal component of $\mathrm{curl}_{2\mathrm{D}}(g)$
along $n$ equals the tangential component of $g$ along $J_{\mathbb{R}^2}(n)$. -/
theorem inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ (g n : EuclideanSpace ℝ (Fin 2)) :
    ⟪curl2Dₗᵢ g, n⟫_ℝ = ⟪g, rotQuarterFinTwoₗᵢ n⟫_ℝ := by
  rw [curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ, inner_neg_left, inner_rotQuarterFinTwoₗᵢ_left,
    neg_neg]

/-- **Quadratic Planar Normal–Tangent Tracking Equivalence**:
$(\langle \mathrm{curl}_{2\mathrm{D}}(g), n \rangle - b_{\mathrm{d}})^2 =
(\langle g, J_{\mathbb{R}^2}(n) \rangle - b_{\mathrm{d}})^2$. -/
theorem sq_inner_curl2Dₗᵢ_sub_eq (g n : EuclideanSpace ℝ (Fin 2)) (b_d : ℝ) :
    (⟪curl2Dₗᵢ g, n⟫_ℝ - b_d) ^ 2 = (⟪g, rotQuarterFinTwoₗᵢ n⟫_ℝ - b_d) ^ 2 := by
  rw [inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ]

/-- Non-triviality witness for `EuclideanSpace.rotQuarterFinTwoₗᵢ`: rotating $e_0$ produces a
nonzero vector distinct from $e_0$. -/
theorem exists_rotQuarterFinTwoₗᵢ_ne_self :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ rotQuarterFinTwoₗᵢ v ≠ v := by
  refine ⟨EuclideanSpace.single (0 : Fin 2) 1, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at h0
  · intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at h0

/-- Active nonzero witness for planar curl duality: pairing $\mathrm{curl}_{2\mathrm{D}}(e_0)$ with
$e_1$ yields $-1 \ne 0$. -/
theorem exists_curl2Dₗᵢ_inner_ne_zero :
    ∃ g n : EuclideanSpace ℝ (Fin 2), ⟪curl2Dₗᵢ g, n⟫_ℝ ≠ 0 := by
  refine ⟨EuclideanSpace.single (0 : Fin 2) 1, EuclideanSpace.single (1 : Fin 2) 1, ?_⟩
  simp [PiLp.inner_apply]

/-- Orthogonality witness for `EuclideanSpace.curl2Dₗᵢ`: $e_0 \ne 0$ is orthogonal to
$\mathrm{curl}_{2\mathrm{D}}(e_0)$. -/
theorem curl2Dₗᵢ_inner_self_zero_witness :
    ∃ g : EuclideanSpace ℝ (Fin 2), g ≠ 0 ∧ ⟪curl2Dₗᵢ g, g⟫_ℝ = 0 := by
  refine ⟨EuclideanSpace.single (0 : Fin 2) 1, ?_, inner_curl2Dₗᵢ_self _⟩
  intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at h0

end EuclideanSpace

/-! ### Frobenius contraction bridges and sensitivity tensors -/

namespace Matrix

open scoped Matrix.Norms.Frobenius

section FrobeniusContraction

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Left Frobenius contraction against an outer product:
$\langle a \otimes b, C \rangle_{\mathrm{F}} = a \cdot (C b)$. -/
theorem frobInner_vecMulVec_left (a : m → ℝ) (b : n → ℝ) (C : Matrix m n ℝ) :
    frobInner (Matrix.vecMulVec a b) C = a ⬝ᵥ (C *ᵥ b) := by
  rw [frobInner_eq_sum]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right Frobenius contraction against an outer product:
$\langle C, a \otimes b \rangle_{\mathrm{F}} = a \cdot (C b)$. -/
theorem frobInner_vecMulVec_right (C : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ) :
    frobInner C (Matrix.vecMulVec a b) = a ⬝ᵥ (C *ᵥ b) := by
  rw [frobInner_comm, frobInner_vecMulVec_left]

/-- Pairing a matrix on the right with the identity matrix under `Matrix.frobInner` yields its
trace: $\langle A, I \rangle_{\mathrm{F}} = \mathrm{tr}(A)$. -/
@[simp, grind =] lemma frobInner_one_right {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) : frobInner A (1 : Matrix k k ℝ) = A.trace := by
  rw [frobInner_def, Matrix.transpose_one, Matrix.mul_one]

/-- Pairing the identity matrix on the left with a matrix under `Matrix.frobInner` yields its
trace: $\langle I, A \rangle_{\mathrm{F}} = \mathrm{tr}(A)$. -/
@[simp, grind =] lemma frobInner_one_left {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) : frobInner (1 : Matrix k k ℝ) A = A.trace := by
  rw [frobInner_comm, frobInner_one_right]

/-- Euclidean inner-product bridge for outer-product Frobenius contraction:
$\langle u, C v \rangle = \langle u \otimes v, C \rangle_{\mathrm{F}}$. -/
theorem inner_toLp_mulVec_eq_frobInner (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n)
    (C : Matrix m n ℝ) :
    ⟪u, WithLp.toLp 2 (C *ᵥ v.ofLp)⟫_ℝ = frobInner (Matrix.vecMulVec u.ofLp v.ofLp) C := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    frobInner_vecMulVec_left]

/-- Adjoint Euclidean inner-product bridge for outer-product Frobenius contraction:
$\langle C^{\mathsf{T}} u, v \rangle = \langle u \otimes v, C \rangle_{\mathrm{F}}$. -/
theorem inner_toLp_transpose_mulVec_eq_frobInner (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n)
    (C : Matrix m n ℝ) :
    ⟪WithLp.toLp 2 (Cᵀ *ᵥ u.ofLp), v⟫_ℝ = frobInner (Matrix.vecMulVec u.ofLp v.ofLp) C := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, WithLp.ofLp_toLp,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, frobInner_vecMulVec_left]

end FrobeniusContraction

section SensitivityTensors

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First-order diffusion (Eshelby/Maxwell) shape-sensitivity tensor associated to coefficient
$\nu \in \mathbb{R}$ and Euclidean gradient vectors $g_u, g_p \in \mathbb{R}^n$:
$\mathcal{T}_{\mathrm{diff}}(\nu, g_u, g_p) = \nu(\langle g_u, g_p \rangle I - g_u \otimes g_p -
g_p \otimes g_u)$. -/
@[expose] def shapePerturbTension (ν : ℝ) (g_u g_p : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  ν • (⟪g_u, g_p⟫_ℝ • (1 : Matrix n n ℝ) - Matrix.vecMulVec g_u.ofLp g_p.ofLp -
    Matrix.vecMulVec g_p.ofLp g_u.ofLp)

/-- Definitional formula for `Matrix.shapePerturbTension`. -/
lemma shapePerturbTension_def (ν : ℝ) (g_u g_p : EuclideanSpace ℝ n) :
    shapePerturbTension ν g_u g_p =
      ν • (⟪g_u, g_p⟫_ℝ • (1 : Matrix n n ℝ) - Matrix.vecMulVec g_u.ofLp g_p.ofLp -
        Matrix.vecMulVec g_p.ofLp g_u.ofLp) := rfl

/-- Entrywise evaluation of `Matrix.shapePerturbTension`. -/
@[simp, grind =] lemma shapePerturbTension_apply (ν : ℝ) (g_u g_p : EuclideanSpace ℝ n)
    (i j : n) :
    shapePerturbTension ν g_u g_p i j =
      ν * (⟪g_u, g_p⟫_ℝ * (1 : Matrix n n ℝ) i j - g_u i * g_p j - g_p i * g_u j) := rfl

/-- Symmetry of the diffusion shape-sensitivity tensor `Matrix.shapePerturbTension`. -/
theorem isSymm_shapePerturbTension (ν : ℝ) (g_u g_p : EuclideanSpace ℝ n) :
    (shapePerturbTension ν g_u g_p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, shapePerturbTension_apply, Matrix.one_apply, eq_comm]
  ring

/-- Frobenius contraction of `Matrix.shapePerturbTension` against a Jacobian perturbation $A$:
$\langle \mathcal{T}_{\mathrm{diff}}(\nu, g_u, g_p), A \rangle_{\mathrm{F}} =
\nu(\langle g_u, g_p \rangle\,\mathrm{tr}(A) - g_u \cdot (A g_p) - g_p \cdot (A g_u))$. -/
theorem frobInner_shapePerturbTension (ν : ℝ) (g_u g_p : EuclideanSpace ℝ n) (A : Matrix n n ℝ) :
    frobInner (shapePerturbTension ν g_u g_p) A =
      ν * (⟪g_u, g_p⟫_ℝ * A.trace - g_u.ofLp ⬝ᵥ (A *ᵥ g_p.ofLp) -
        g_p.ofLp ⬝ᵥ (A *ᵥ g_u.ofLp)) := by
  rw [shapePerturbTension_def, frobInner_smul_left, frobInner_sub_left, frobInner_sub_left,
    frobInner_smul_left, frobInner_one_left, frobInner_vecMulVec_left, frobInner_vecMulVec_left]

/-- Laurain--Sturm magnetostatic shape-sensitivity tensor associated to reluctivity $\nu$,
permanent-magnet reluctivity $\nu_{\mathrm{mag}}$, state gradient $g_u$, adjoint gradient $g_p$,
and perpendicular magnetization $m$:
$\mathcal{S}(\nu, \nu_{\mathrm{mag}}, g_u, g_p, m) =
(\nu \langle g_u, g_p \rangle - \nu_{\mathrm{mag}} \langle g_p, m \rangle) I +
\nu_{\mathrm{mag}} (g_p \otimes m) - \nu (g_p \otimes g_u) - \nu (g_u \otimes g_p)$. -/
@[expose] def laurainSturmTensor (ν ν_mag : ℝ) (g_u g_p m : EuclideanSpace ℝ n) :
    Matrix n n ℝ :=
  (ν * ⟪g_u, g_p⟫_ℝ - ν_mag * ⟪g_p, m⟫_ℝ) • (1 : Matrix n n ℝ) +
    ν_mag • Matrix.vecMulVec g_p.ofLp m.ofLp -
    ν • Matrix.vecMulVec g_p.ofLp g_u.ofLp -
    ν • Matrix.vecMulVec g_u.ofLp g_p.ofLp

/-- Definitional formula for `Matrix.laurainSturmTensor`. -/
lemma laurainSturmTensor_def (ν ν_mag : ℝ) (g_u g_p m : EuclideanSpace ℝ n) :
    laurainSturmTensor ν ν_mag g_u g_p m =
      (ν * ⟪g_u, g_p⟫_ℝ - ν_mag * ⟪g_p, m⟫_ℝ) • (1 : Matrix n n ℝ) +
        ν_mag • Matrix.vecMulVec g_p.ofLp m.ofLp -
        ν • Matrix.vecMulVec g_p.ofLp g_u.ofLp -
        ν • Matrix.vecMulVec g_u.ofLp g_p.ofLp := rfl

/-- Entrywise evaluation of `Matrix.laurainSturmTensor`. -/
@[simp, grind =] lemma laurainSturmTensor_apply (ν ν_mag : ℝ) (g_u g_p m : EuclideanSpace ℝ n)
    (i j : n) :
    laurainSturmTensor ν ν_mag g_u g_p m i j =
      (ν * ⟪g_u, g_p⟫_ℝ - ν_mag * ⟪g_p, m⟫_ℝ) * (1 : Matrix n n ℝ) i j +
        ν_mag * (g_p i * m j) - ν * (g_p i * g_u j) - ν * (g_u i * g_p j) := rfl

/-- Decomposition of `Matrix.laurainSturmTensor` into diffusion and magnetization sensitivity
tensors. -/
theorem laurainSturmTensor_eq_shapePerturbTension_add (ν ν_mag : ℝ)
    (g_u g_p m : EuclideanSpace ℝ n) :
    laurainSturmTensor ν ν_mag g_u g_p m =
      shapePerturbTension ν g_u g_p +
        ν_mag • (-(⟪g_p, m⟫_ℝ) • (1 : Matrix n n ℝ) + Matrix.vecMulVec g_p.ofLp m.ofLp) := by
  ext i j
  simp only [laurainSturmTensor_apply, shapePerturbTension_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- Frobenius contraction of `Matrix.laurainSturmTensor` against a Jacobian perturbation $A$. -/
theorem frobInner_laurainSturmTensor (ν ν_mag : ℝ) (g_u g_p m : EuclideanSpace ℝ n)
    (A : Matrix n n ℝ) :
    frobInner (laurainSturmTensor ν ν_mag g_u g_p m) A =
      (ν * ⟪g_u, g_p⟫_ℝ - ν_mag * ⟪g_p, m⟫_ℝ) * A.trace +
        ν_mag * (g_p.ofLp ⬝ᵥ (A *ᵥ m.ofLp)) -
        ν * (g_p.ofLp ⬝ᵥ (A *ᵥ g_u.ofLp)) -
        ν * (g_u.ofLp ⬝ᵥ (A *ᵥ g_p.ofLp)) := by
  rw [laurainSturmTensor_def, frobInner_sub_left, frobInner_sub_left, frobInner_add_left,
    frobInner_smul_left, frobInner_one_left, frobInner_smul_left, frobInner_vecMulVec_left,
    frobInner_smul_left, frobInner_vecMulVec_left, frobInner_smul_left, frobInner_vecMulVec_left]

end SensitivityTensors

/-! ### First-order domain perturbation calculus -/

section DomainPerturbation

/-- First-order deformation gradient $F_t(A) = I + t A$ associated to a Jacobian matrix $A$ and
step parameter $t$. -/
@[expose] def shapePerturb {n R : Type*} [Semiring R] [DecidableEq n] (t : R) (A : Matrix n n R) :
    Matrix n n R := 1 + t • A

/-- Definitional formula for `Matrix.shapePerturb`. -/
lemma shapePerturb_def {n R : Type*} [Semiring R] [DecidableEq n] (t : R) (A : Matrix n n R) :
    shapePerturb t A = 1 + t • A := rfl

/-- Entrywise evaluation of `Matrix.shapePerturb`. -/
@[simp, grind =] lemma shapePerturb_apply {n R : Type*} [Semiring R] [DecidableEq n]
    (t : R) (A : Matrix n n R) (i j : n) :
    shapePerturb t A i j = (1 : Matrix n n R) i j + t * A i j := rfl

/-- At $t = 0$, the domain perturbation Jacobian `Matrix.shapePerturb 0 A` is the identity `1`. -/
@[simp, grind =] lemma shapePerturb_zero {n R : Type*} [Semiring R] [DecidableEq n]
    (A : Matrix n n R) : shapePerturb (0 : R) A = 1 := by
  simp [shapePerturb_def]

/-- Transposition commutes with `Matrix.shapePerturb`. -/
@[simp, grind =] lemma shapePerturb_transpose {n R : Type*} [Semiring R] [DecidableEq n]
    (t : R) (A : Matrix n n R) : (shapePerturb t A)ᵀ = shapePerturb t Aᵀ := by
  simp [shapePerturb_def]

/-- Planar cofactor of `Matrix.shapePerturb t A`:
$\mathrm{cof}(I_2 + t A) = I_2 + t\,\mathrm{cof}(A)$. -/
@[simp, grind =] lemma cofactorFinTwo_shapePerturb (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo (shapePerturb t A) = 1 + t • cofactorFinTwo A := by
  rw [shapePerturb_def, cofactorFinTwo_add, cofactorFinTwo_one, cofactorFinTwo_smul]

/-- Planar $2 \times 2$ Cayley--Hamilton identity:
$\mathrm{cof}(A) = \mathrm{tr}(A) I_2 - A^{\mathsf{T}}$. -/
theorem cofactorFinTwo_eq_trace_smul_one_sub_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo A = A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Aᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace]

/-- Inverse-transpose cofactor formula in dimension two: whenever $\det M \ne 0$,
$(M^{\mathsf{T}})^{-1} = (\det M)^{-1}\,\mathrm{cof}(M)$. -/
theorem transpose_inv_fin_two_eq_inv_det_smul_cofactorFinTwo {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det ≠ 0) :
    (Mᵀ)⁻¹ = M.det⁻¹ • cofactorFinTwo M := by
  rw [← Matrix.transpose_nonsing_inv, M.nonsing_inv_apply (IsUnit.mk0 M.det hdet),
    Matrix.transpose_smul, cofactorFinTwo_eq_transpose_adjugate, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec]

/-- Exact quadratic expansion of $\det(I_2 + t A)$:
$\det(I_2 + t A) = 1 + t\,\mathrm{tr}(A) + t^2 \det A$. -/
theorem shapePerturb_det_eq (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (shapePerturb t A).det = 1 + t * A.trace + t ^ 2 * A.det := by
  rw [shapePerturb_def, det_add_smul_fin_two, Matrix.det_one, cofactorFinTwo_one,
    frobInner_one_left]

/-- Continuity of $t \mapsto \det(I_2 + t A)$. -/
theorem continuous_det_shapePerturb (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun t : ℝ ↦ (shapePerturb t A).det) := by
  simp_rw [shapePerturb_det_eq]
  fun_prop

/-- Non-singularity of $I_2 + t A$ in a neighborhood of $t = 0$. -/
theorem eventually_det_shapePerturb_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ᶠ t in nhds (0 : ℝ), (shapePerturb t A).det ≠ 0 := by
  have h0 : (shapePerturb (0 : ℝ) A).det ≠ 0 := by simp
  exact (continuous_det_shapePerturb A).continuousAt.eventually_ne h0

/-- Derivative of $t \mapsto \det(I_2 + t A)$ at arbitrary $t \in \mathbb{R}$. -/
theorem hasDerivAt_det_shapePerturb (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (shapePerturb s A).det) (A.trace + 2 * t * A.det) t := by
  have h : HasDerivAt (fun s : ℝ ↦ 1 + s * A.trace + s ^ 2 * A.det)
      (0 + 1 * A.trace + (2 * t ^ (2 - 1)) * A.det) t :=
    ((hasDerivAt_const t 1).add ((hasDerivAt_id t).mul_const A.trace)).add
      ((hasDerivAt_pow 2 t).mul_const A.det)
  have hderiv : 0 + 1 * A.trace + 2 * t ^ (2 - 1) * A.det = A.trace + 2 * t * A.det := by
    simp [mul_assoc]
  rw [hderiv] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ shapePerturb_det_eq s A)

/-- First-order Jacobian derivative at $t = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \det(I_2 + t A) =
\langle I_2, A \rangle_{\mathrm{F}} = \mathrm{tr}(A)$. -/
theorem hasDerivAt_det_shapePerturb_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (shapePerturb t A).det) (frobInner 1 A) 0 := by
  simpa [frobInner_one_left] using hasDerivAt_det_shapePerturb A 0

/-- First-order inverse Jacobian derivative at $t = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} (\det(I_2 + t A))^{-1} = -\mathrm{tr}(A)$. -/
theorem hasDerivAt_inv_det_shapePerturb_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((shapePerturb t A).det)⁻¹) (-A.trace) 0 := by
  have hinv : HasDerivAt (fun t : ℝ ↦ ((shapePerturb t A).det)⁻¹)
      (-(frobInner 1 A) / (shapePerturb 0 A).det ^ 2) 0 :=
    (hasDerivAt_det_shapePerturb_zero A).inv (by simp : (shapePerturb (0 : ℝ) A).det ≠ 0)
  have hval : -(frobInner 1 A) / (shapePerturb (0 : ℝ) A).det ^ 2 = -A.trace := by
    simp [frobInner_one_left]
  rwa [hval] at hinv

private lemma toLp_cofactor_shapePerturb_mulVec (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 (cofactorFinTwo (shapePerturb t A) *ᵥ g.ofLp) =
      g + t • WithLp.toLp 2 (cofactorFinTwo A *ᵥ g.ofLp) := by
  ext i
  rw [cofactorFinTwo_shapePerturb, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma hasDerivAt_toLp_cofactor_shapePerturb (A : Matrix (Fin 2) (Fin 2) ℝ)
    (g : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (cofactorFinTwo (shapePerturb t A) *ᵥ g.ofLp))
      (WithLp.toLp 2 (cofactorFinTwo A *ᵥ g.ofLp)) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) g).add
    ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 (cofactorFinTwo A *ᵥ g.ofLp)))
  simp only [zero_add, one_smul] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
    toLp_cofactor_shapePerturb_mulVec t A g)

private lemma inner_toLp_cofactorFinTwo_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 (cofactorFinTwo A *ᵥ u.ofLp), v⟫_ℝ =
      A.trace * ⟪u, v⟫_ℝ - u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have hmul : WithLp.toLp 2 (cofactorFinTwo A *ᵥ u.ofLp) =
      A.trace • u - WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp) := by
    rw [cofactorFinTwo_eq_trace_smul_one_sub_transpose, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    rfl
  rw [hmul, inner_sub_left, real_inner_smul_left, inner_toLp_transpose_mulVec_eq_frobInner u v A,
    frobInner_vecMulVec_left]

/-- Pulled-back planar diffusion integrand density under the domain perturbation $F_t = I_2 + t A$:
$\nu \det(F_t) \langle F_t^{-\mathsf{T}} g_u, F_t^{-\mathsf{T}} g_p \rangle$. -/
@[expose] def pulledBackDiffusionDensity (ν t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (g_u g_p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ν * (shapePerturb t A).det *
    ⟪WithLp.toLp 2 (((shapePerturb t A)ᵀ)⁻¹ *ᵥ g_u.ofLp),
      WithLp.toLp 2 (((shapePerturb t A)ᵀ)⁻¹ *ᵥ g_p.ofLp)⟫_ℝ

/-- Definitional formula for `Matrix.pulledBackDiffusionDensity`. -/
lemma pulledBackDiffusionDensity_def (ν t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (g_u g_p : EuclideanSpace ℝ (Fin 2)) :
    pulledBackDiffusionDensity ν t A g_u g_p =
      ν * (shapePerturb t A).det *
        ⟪WithLp.toLp 2 (((shapePerturb t A)ᵀ)⁻¹ *ᵥ g_u.ofLp),
          WithLp.toLp 2 (((shapePerturb t A)ᵀ)⁻¹ *ᵥ g_p.ofLp)⟫_ℝ := rfl

/-- At $t = 0$, `Matrix.pulledBackDiffusionDensity` reduces to $\nu \langle g_u, g_p \rangle$. -/
@[simp, grind =] lemma pulledBackDiffusionDensity_zero (ν : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (g_u g_p : EuclideanSpace ℝ (Fin 2)) :
    pulledBackDiffusionDensity ν 0 A g_u g_p = ν * ⟪g_u, g_p⟫_ℝ := by
  simp [pulledBackDiffusionDensity_def]

/-- Whenever $\det(I_2 + t A) \ne 0$, `Matrix.pulledBackDiffusionDensity` simplifies via
`cofactorFinTwo` to
$\nu (\det F_t)^{-1} \langle \mathrm{cof}(F_t) g_u, \mathrm{cof}(F_t) g_p \rangle$. -/
theorem pulledBackDiffusionDensity_eq_of_det_ne_zero (ν : ℝ) {t : ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : (shapePerturb t A).det ≠ 0)
    (g_u g_p : EuclideanSpace ℝ (Fin 2)) :
    pulledBackDiffusionDensity ν t A g_u g_p =
      ν * ((shapePerturb t A).det)⁻¹ *
        ⟪WithLp.toLp 2 (cofactorFinTwo (shapePerturb t A) *ᵥ g_u.ofLp),
          WithLp.toLp 2 (cofactorFinTwo (shapePerturb t A) *ᵥ g_p.ofLp)⟫_ℝ := by
  rw [pulledBackDiffusionDensity_def, transpose_inv_fin_two_eq_inv_det_smul_cofactorFinTwo hdet,
    Matrix.smul_mulVec, Matrix.smul_mulVec]
  change ν * (shapePerturb t A).det *
      ⟪((shapePerturb t A).det)⁻¹ • WithLp.toLp 2 (cofactorFinTwo (shapePerturb t A) *ᵥ g_u.ofLp),
        ((shapePerturb t A).det)⁻¹ •
          WithLp.toLp 2 (cofactorFinTwo (shapePerturb t A) *ᵥ g_p.ofLp)⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- First-order shape derivative of the pulled-back planar diffusion density at $t = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}
\rho_{\mathrm{diff}}(\nu, t, A, g_u, g_p) =
\nu \langle \langle g_u, g_p \rangle I_2 - g_u \otimes g_p -
g_p \otimes g_u, A \rangle_{\mathrm{F}}$. -/
theorem hasDerivAt_pulledBackDiffusionDensity_zero (ν : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (g_u g_p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ pulledBackDiffusionDensity ν t A g_u g_p)
      (ν * frobInner (⟪g_u, g_p⟫_ℝ • 1 - Matrix.vecMulVec g_u.ofLp g_p.ofLp -
        Matrix.vecMulVec g_p.ofLp g_u.ofLp) A) 0 := by
  have hinner := (hasDerivAt_toLp_cofactor_shapePerturb A g_u).inner ℝ
    (hasDerivAt_toLp_cofactor_shapePerturb A g_p)
  have h0u : WithLp.toLp 2 (cofactorFinTwo (shapePerturb (0 : ℝ) A) *ᵥ g_u.ofLp) = g_u := by simp
  have h0p : WithLp.toLp 2 (cofactorFinTwo (shapePerturb (0 : ℝ) A) *ᵥ g_p.ofLp) = g_p := by simp
  rw [h0u, h0p] at hinner
  have hscaled := ((hasDerivAt_inv_det_shapePerturb_zero A).mul hinner).const_mul ν
  rw [h0u, h0p] at hscaled
  have hdet0 : ((shapePerturb (0 : ℝ) A).det)⁻¹ = 1 := by simp
  have hfrob : ν * (-A.trace * ⟪g_u, g_p⟫_ℝ +
      ((shapePerturb (0 : ℝ) A).det)⁻¹ *
        (⟪g_u, WithLp.toLp 2 (cofactorFinTwo A *ᵥ g_p.ofLp)⟫_ℝ +
          ⟪WithLp.toLp 2 (cofactorFinTwo A *ᵥ g_u.ofLp), g_p⟫_ℝ)) =
      ν * frobInner (⟪g_u, g_p⟫_ℝ • 1 - Matrix.vecMulVec g_u.ofLp g_p.ofLp -
        Matrix.vecMulVec g_p.ofLp g_u.ofLp) A := by
    rw [hdet0, one_mul, real_inner_comm (WithLp.toLp 2 (cofactorFinTwo A *ᵥ g_p.ofLp)) g_u,
      inner_toLp_cofactorFinTwo_mulVec A g_p g_u, inner_toLp_cofactorFinTwo_mulVec A g_u g_p,
      frobInner_sub_left, frobInner_sub_left, frobInner_smul_left, frobInner_one_left,
      frobInner_vecMulVec_left, frobInner_vecMulVec_left, real_inner_comm g_u g_p]
    ring
  rw [hfrob] at hscaled
  refine hscaled.congr_of_eventuallyEq ?_
  filter_upwards [eventually_det_shapePerturb_ne_zero A] with t hdet
  rw [pulledBackDiffusionDensity_eq_of_det_ne_zero ν hdet, mul_assoc]
  rfl

/-- Pulled-back planar magnetization forcing residual density entering the weak magnetostatic
Lagrangian $-f_t(p)$:
$-\nu_{\mathrm{mag}} \det(F_t) \langle F_t^{-\mathsf{T}} g_p, m \rangle$. -/
@[expose] def pulledBackMagDensity (ν_mag t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (m g_p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -ν_mag * (shapePerturb t A).det *
    ⟪WithLp.toLp 2 (((shapePerturb t A)ᵀ)⁻¹ *ᵥ g_p.ofLp), m⟫_ℝ

/-- Definitional formula for `Matrix.pulledBackMagDensity`. -/
lemma pulledBackMagDensity_def (ν_mag t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (m g_p : EuclideanSpace ℝ (Fin 2)) :
    pulledBackMagDensity ν_mag t A m g_p =
      -ν_mag * (shapePerturb t A).det *
        ⟪WithLp.toLp 2 (((shapePerturb t A)ᵀ)⁻¹ *ᵥ g_p.ofLp), m⟫_ℝ := rfl

/-- At $t = 0$, `Matrix.pulledBackMagDensity` reduces to
$-\nu_{\mathrm{mag}} \langle g_p, m \rangle$. -/
@[simp, grind =] lemma pulledBackMagDensity_zero (ν_mag : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (m g_p : EuclideanSpace ℝ (Fin 2)) :
    pulledBackMagDensity ν_mag 0 A m g_p = -ν_mag * ⟪g_p, m⟫_ℝ := by
  simp [pulledBackMagDensity_def]

/-- Whenever $\det(I_2 + t A) \ne 0$, `Matrix.pulledBackMagDensity` simplifies via determinant
cancellation to $-\nu_{\mathrm{mag}} \langle \mathrm{cof}(F_t) g_p, m \rangle$. -/
theorem pulledBackMagDensity_eq_of_det_ne_zero (ν_mag : ℝ) {t : ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : (shapePerturb t A).det ≠ 0)
    (m g_p : EuclideanSpace ℝ (Fin 2)) :
    pulledBackMagDensity ν_mag t A m g_p =
      -ν_mag * ⟪WithLp.toLp 2 (cofactorFinTwo (shapePerturb t A) *ᵥ g_p.ofLp), m⟫_ℝ := by
  rw [pulledBackMagDensity_def, transpose_inv_fin_two_eq_inv_det_smul_cofactorFinTwo hdet,
    Matrix.smul_mulVec]
  change -ν_mag * (shapePerturb t A).det *
      ⟪((shapePerturb t A).det)⁻¹ • WithLp.toLp 2 (cofactorFinTwo (shapePerturb t A) *ᵥ g_p.ofLp),
        m⟫_ℝ = _
  rw [real_inner_smul_left]
  field_simp

/-- First-order shape derivative of the pulled-back magnetization forcing residual density at
$t = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}
\rho_{\mathrm{mag}}(\nu_{\mathrm{mag}}, t, A, m, g_p) =
\nu_{\mathrm{mag}} \langle -\langle g_p, m \rangle I_2 + g_p \otimes m, A \rangle_{\mathrm{F}}$. -/
theorem hasDerivAt_pulledBackMagDensity_zero (ν_mag : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (m g_p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ pulledBackMagDensity ν_mag t A m g_p)
      (ν_mag * frobInner (-(⟪g_p, m⟫_ℝ) • 1 + Matrix.vecMulVec g_p.ofLp m.ofLp) A) 0 := by
  have hinner := (hasDerivAt_toLp_cofactor_shapePerturb A g_p).inner ℝ (hasDerivAt_const (0 : ℝ) m)
  have h0p : WithLp.toLp 2 (cofactorFinTwo (shapePerturb (0 : ℝ) A) *ᵥ g_p.ofLp) = g_p := by simp
  rw [h0p] at hinner
  simp only [inner_zero_right, zero_add] at hinner
  have hscaled := hinner.const_mul (-ν_mag)
  have hfrob : -ν_mag * ⟪WithLp.toLp 2 (cofactorFinTwo A *ᵥ g_p.ofLp), m⟫_ℝ =
      ν_mag * frobInner (-(⟪g_p, m⟫_ℝ) • 1 + Matrix.vecMulVec g_p.ofLp m.ofLp) A := by
    rw [inner_toLp_cofactorFinTwo_mulVec A g_p m, frobInner_add_left, frobInner_smul_left,
      frobInner_one_left, frobInner_vecMulVec_left]
    ring
  rw [hfrob] at hscaled
  refine hscaled.congr_of_eventuallyEq ?_
  filter_upwards [eventually_det_shapePerturb_ne_zero A] with t hdet
  exact pulledBackMagDensity_eq_of_det_ne_zero ν_mag hdet m g_p

/-- Combined Laurain--Sturm magnetostatic shape derivative at $t = 0$: the sum of the pulled-back
diffusion and magnetization residual densities differentiates to
$\langle \mathcal{S}(\nu, \nu_{\mathrm{mag}}, g_u, g_p, m), A \rangle_{\mathrm{F}}$. -/
theorem hasDerivAt_pulledBackDiffusionDensity_add_pulledBackMagDensity_zero (ν ν_mag : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (g_u g_p m : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt
      (fun t : ℝ ↦ pulledBackDiffusionDensity ν t A g_u g_p +
        pulledBackMagDensity ν_mag t A m g_p)
      (frobInner (laurainSturmTensor ν ν_mag g_u g_p m) A) 0 := by
  have hsum := (hasDerivAt_pulledBackDiffusionDensity_zero ν A g_u g_p).add
    (hasDerivAt_pulledBackMagDensity_zero ν_mag A m g_p)
  have hlin : ν * frobInner (⟪g_u, g_p⟫_ℝ • 1 - Matrix.vecMulVec g_u.ofLp g_p.ofLp -
        Matrix.vecMulVec g_p.ofLp g_u.ofLp) A +
      ν_mag * frobInner (-(⟪g_p, m⟫_ℝ) • 1 + Matrix.vecMulVec g_p.ofLp m.ofLp) A =
      frobInner (laurainSturmTensor ν ν_mag g_u g_p m) A := by
    simp only [laurainSturmTensor_eq_shapePerturbTension_add, shapePerturbTension_def,
      frobInner_add_left, frobInner_smul_left]
  rwa [hlin] at hsum

/-- Active nonzero witness for `Matrix.hasDerivAt_pulledBackDiffusionDensity_zero`: perturbing along
$\mathrm{diag}_2(1, 0)$ with $g_u = g_p = e_0$ gives shape derivative $-1 \ne 0$. -/
theorem exists_hasDerivAt_pulledBackDiffusionDensity_zero_ne_zero :
    ∃ (ν : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (g_u g_p : EuclideanSpace ℝ (Fin 2)) (d : ℝ),
      HasDerivAt (fun t : ℝ ↦ pulledBackDiffusionDensity ν t A g_u g_p) d 0 ∧ d ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  refine ⟨1, diagFinTwo 1 0, e₀, e₀, -1, ?_, by norm_num⟩
  have h := hasDerivAt_pulledBackDiffusionDensity_zero 1 (diagFinTwo 1 0) e₀ e₀
  have hval : 1 * frobInner
      (⟪e₀, e₀⟫_ℝ • 1 - Matrix.vecMulVec e₀.ofLp e₀.ofLp - Matrix.vecMulVec e₀.ofLp e₀.ofLp)
      (diagFinTwo 1 0) = -1 := by
    rw [frobInner_fin_two]
    simp [e₀, Matrix.vecMulVec_apply]
  rwa [hval] at h

/-- Conformal invariance witness for `Matrix.hasDerivAt_pulledBackDiffusionDensity_zero`: isotropic
dilation $A = I_2$ in dimension two produces zero first-order diffusion shape derivative. -/
theorem exists_hasDerivAt_pulledBackDiffusionDensity_zero_eq_zero :
    ∃ (ν : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (g_u g_p : EuclideanSpace ℝ (Fin 2)),
      g_u ≠ 0 ∧ HasDerivAt (fun t : ℝ ↦ pulledBackDiffusionDensity ν t A g_u g_p) 0 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  refine ⟨1, 1, e₀, e₀, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e₀] at h0
  · have h := hasDerivAt_pulledBackDiffusionDensity_zero 1 1 e₀ e₀
    have hval : 1 * frobInner
        (⟪e₀, e₀⟫_ℝ • 1 - Matrix.vecMulVec e₀.ofLp e₀.ofLp - Matrix.vecMulVec e₀.ofLp e₀.ofLp)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      rw [frobInner_one_right]
      simp [e₀, Matrix.trace, Fin.sum_univ_two, Matrix.vecMulVec_apply]
      norm_num
    rwa [hval] at h

/-- Active nonzero witness for `Matrix.hasDerivAt_pulledBackMagDensity_zero`: perturbing along
$\mathrm{diag}_2(1, 0)$ with $m = g_p = e_1$ gives shape derivative $-1 \ne 0$. -/
theorem exists_hasDerivAt_pulledBackMagDensity_zero_ne_zero :
    ∃ (ν_mag : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (m g_p : EuclideanSpace ℝ (Fin 2)) (d : ℝ),
      HasDerivAt (fun t : ℝ ↦ pulledBackMagDensity ν_mag t A m g_p) d 0 ∧ d ≠ 0 := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  refine ⟨1, diagFinTwo 1 0, e₁, e₁, -1, ?_, by norm_num⟩
  have h := hasDerivAt_pulledBackMagDensity_zero 1 (diagFinTwo 1 0) e₁ e₁
  have hval : 1 * frobInner (-(⟪e₁, e₁⟫_ℝ) • 1 + Matrix.vecMulVec e₁.ofLp e₁.ofLp)
      (diagFinTwo 1 0) = -1 := by
    rw [frobInner_fin_two]
    simp [e₁, Matrix.vecMulVec_apply]
  rwa [hval] at h

end DomainPerturbation

end Matrix

/-! ### Céa and averaged-adjoint Lagrangian differentiation -/

namespace Calculus

section CeaLagrangian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiation of a parametrized linear-operator evaluation $t \mapsto A(t)(u(t))$ at $t = 0$
requiring only continuity of $t \mapsto A(t)$ at $0$, differentiability of $t \mapsto A(t)(u(0))$
at $0$, and differentiability of $u$ at $0$. -/
theorem hasDerivAt_clm_apply_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℝ → V →L[ℝ] W} {u : ℝ → V} {u' : V} {da : W}
    (hA : ContinuousAt A 0) (hda : HasDerivAt (fun t : ℝ ↦ A t (u 0)) da 0)
    (hu : HasDerivAt u u' 0) :
    HasDerivAt (fun t : ℝ ↦ A t (u t)) (da + A 0 u') 0 := by
  have hdiff : HasDerivAt (fun t : ℝ ↦ A t (u t - u 0)) (A 0 u') 0 := by
    have hF := hA.hasFDerivAt_clm_apply_zero
    have hzero : ((u 0 - u 0, (0 : ℝ)) : V × ℝ) = (0, 0) := by simp
    rw [← hzero] at hF
    let L : ℝ →L[ℝ] V × ℝ :=
      (ContinuousLinearMap.toSpanSingleton ℝ u').prod (ContinuousLinearMap.id ℝ ℝ)
    have hprod : HasFDerivAt (fun t : ℝ ↦ (u t - u 0, t)) L 0 :=
      (hu.sub_const (u 0)).hasFDerivAt.prodMk (hasFDerivAt_id (0 : ℝ))
    have hcomp : HasDerivAt (fun t : ℝ ↦ A t (u t - u 0))
        (((A 0).comp (ContinuousLinearMap.fst ℝ V ℝ)).comp L 1) 0 :=
      (hF.comp (f := fun t : ℝ ↦ (u t - u 0, t)) 0 hprod).hasDerivAt
    have hval : (((A 0).comp (ContinuousLinearMap.fst ℝ V ℝ)).comp L) 1 = A 0 u' := by
      simp [L]
    rwa [hval] at hcomp
  have hadd := hda.add hdiff
  refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [map_sub]

/-- **Céa Lagrangian Differentiation Theorem**: if $u(t)$ solves the state equation
$a(t)(u(t), p) = f(t)(p)$ near $t = 0$, $p$ solves the adjoint equation $a(0)(v, p) = -dJ(v)$
for all $v \in V$, and $u$ is differentiable at $0$, then the derivative of $t \mapsto J(u(t))$
at $0$ eliminates $u'(0)$ and equals $\partial_t a(0)(u(0), p) - \partial_t f(0)(p)$. -/
theorem hasDerivAt_ceaLagrangian_zero {u : ℝ → V} {u' : V} (hu : HasDerivAt u u' 0)
    {J : V → ℝ} {dJ : StrongDual ℝ V} (hJ : HasFDerivAt J dJ (u 0))
    {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {f : ℝ → StrongDual ℝ V} {p : V} {da df : ℝ}
    (hstate : ∀ᶠ t in nhds (0 : ℝ), a t (u t) p = f t p)
    (hadj : ∀ v : V, a 0 v p = -dJ v)
    (ha_cont : ContinuousAt (fun t : ℝ ↦ (a t).flip p) 0)
    (ha_deriv : HasDerivAt (fun t : ℝ ↦ a t (u 0) p) da 0)
    (hf_deriv : HasDerivAt (fun t : ℝ ↦ f t p) df 0) :
    HasDerivAt (fun t : ℝ ↦ J (u t)) (da - df) 0 := by
  have hJu : HasDerivAt (fun t : ℝ ↦ J (u t)) (dJ u') 0 := hJ.comp_hasDerivAt 0 hu
  have ha_u : HasDerivAt (fun t : ℝ ↦ a t (u t) p) (da + a 0 u' p) 0 :=
    hasDerivAt_clm_apply_zero (A := fun t ↦ (a t).flip p) ha_cont ha_deriv hu
  have hL : HasDerivAt (fun t : ℝ ↦ J (u t) + a t (u t) p - f t p)
      (dJ u' + (da + a 0 u' p) - df) 0 := (hJu.add ha_u).sub hf_deriv
  have hcancel : dJ u' + (da + a 0 u' p) - df = da - df := by rw [hadj u']; ring
  rw [hcancel] at hL
  refine hL.congr_of_eventuallyEq ?_
  filter_upwards [hstate] with t ht
  rw [ht, add_sub_cancel_right]

/-- Parametric **Céa Lagrangian Differentiation Theorem** for a $t$-dependent cost functional
$J : \mathbb{R} \to V \to \mathbb{R}$ jointly differentiable at $(0, u(0))$:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} J(t, u(t)) =
\partial_t J(0, u(0)) + \partial_t a(0)(u(0), p) - \partial_t f(0)(p)$. -/
theorem hasDerivAt_ceaLagrangian_timeDep_zero {u : ℝ → V} {u' : V} (hu : HasDerivAt u u' 0)
    {J : ℝ → V → ℝ} {dJ_tot : StrongDual ℝ (ℝ × V)}
    (hJ : HasFDerivAt (fun z : ℝ × V ↦ J z.1 z.2) dJ_tot (0, u 0))
    {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {f : ℝ → StrongDual ℝ V} {p : V} {da df : ℝ}
    (hstate : ∀ᶠ t in nhds (0 : ℝ), a t (u t) p = f t p)
    (hadj : ∀ v : V, a 0 v p = -dJ_tot (0, v))
    (ha_cont : ContinuousAt (fun t : ℝ ↦ (a t).flip p) 0)
    (ha_deriv : HasDerivAt (fun t : ℝ ↦ a t (u 0) p) da 0)
    (hf_deriv : HasDerivAt (fun t : ℝ ↦ f t p) df 0) :
    HasDerivAt (fun t : ℝ ↦ J t (u t)) (dJ_tot (1, 0) + da - df) 0 := by
  have hJu : HasDerivAt (fun t : ℝ ↦ J t (u t)) (dJ_tot (1, u')) 0 := by
    let L : ℝ →L[ℝ] ℝ × V :=
      (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ u')
    have hprod : HasFDerivAt (fun t : ℝ ↦ (t, u t)) L 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk hu.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ J t (u t)) (dJ_tot (L 1)) 0 :=
      (hJ.comp (f := fun t : ℝ ↦ (t, u t)) 0 hprod).hasDerivAt
    have hval : L 1 = (1, u') := by simp [L]
    rwa [hval] at hcomp
  have ha_u : HasDerivAt (fun t : ℝ ↦ a t (u t) p) (da + a 0 u' p) 0 :=
    hasDerivAt_clm_apply_zero (A := fun t ↦ (a t).flip p) ha_cont ha_deriv hu
  have hL : HasDerivAt (fun t : ℝ ↦ J t (u t) + a t (u t) p - f t p)
      (dJ_tot (1, u') + (da + a 0 u' p) - df) 0 := (hJu.add ha_u).sub hf_deriv
  have hsplit : dJ_tot (1, u') = dJ_tot (1, 0) + dJ_tot (0, u') := by
    have hpair : ((1 : ℝ), u') = ((1 : ℝ), (0 : V)) + ((0 : ℝ), u') := by ext <;> simp
    rw [hpair, map_add]
  have hcancel : dJ_tot (1, u') + (da + a 0 u' p) - df = dJ_tot (1, 0) + da - df := by
    rw [hsplit, hadj u']; ring
  rw [hcancel] at hL
  refine hL.congr_of_eventuallyEq ?_
  filter_upwards [hstate] with t ht
  rw [ht, add_sub_cancel_right]

/-- Algebraic **Averaged-Adjoint Difference Identity**: if $u(t)$ and $u(0)$ satisfy the state
equation tested against $p$ and $p$ solves the averaged-adjoint relation
$J(u(t)) - J(u(0)) + a(t)(u(t) - u(0), p) = 0$, then
$J(u(t)) - J(u(0)) = (a(t)(u(0), p) - a(0)(u(0), p)) - (f(t)(p) - f(0)(p))$ without assuming
differentiability of $t \mapsto u(t)$. -/
theorem averagedAdjoint_sub_eq {V₀ : Type*} [AddCommGroup V₀] [Module ℝ V₀]
    {J : V₀ → ℝ} {a : ℝ → V₀ →ₗ[ℝ] V₀ →ₗ[ℝ] ℝ} {f : ℝ → V₀ →ₗ[ℝ] ℝ}
    {u : ℝ → V₀} {p : V₀} {t : ℝ}
    (hstate_t : a t (u t) p = f t p) (hstate_zero : a 0 (u 0) p = f 0 p)
    (havg : J (u t) - J (u 0) + a t (u t - u 0) p = 0) :
    J (u t) - J (u 0) = (a t (u 0) p - a 0 (u 0) p) - (f t p - f 0 p) := by
  have hsub : a t (u t - u 0) p = a t (u t) p - a t (u 0) p := by
    rw [map_sub, LinearMap.sub_apply]
  linarith

/-- **Sturm's Averaged-Adjoint Differentiation Theorem**: without requiring differentiability of
$t \mapsto u(t)$, if $p(t) \to p_0$ solves the averaged-adjoint condition near $0$ and the
residual functional $t \mapsto a(t)(u(0)) - f(t) \in V^*$ is differentiable at $0$ with derivative
$R'_0$, then $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} J(u(t)) = R'_0(p_0)$. -/
theorem hasDerivAt_averagedAdjoint_zero {J : V → ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    {f : ℝ → StrongDual ℝ V} {u p : ℝ → V} {p₀ : V} {R₀' : StrongDual ℝ V}
    (hstate_zero : ∀ q : V, a 0 (u 0) q = f 0 q)
    (hstate_near : ∀ᶠ t in nhds (0 : ℝ), a t (u t) (p t) = f t (p t))
    (havg : ∀ᶠ t in nhds (0 : ℝ), J (u t) - J (u 0) + a t (u t - u 0) (p t) = 0)
    (hp : Filter.Tendsto p (nhds (0 : ℝ)) (nhds p₀))
    (hR : HasDerivAt (fun t : ℝ ↦ a t (u 0) - f t) R₀' 0) :
    HasDerivAt (fun t : ℝ ↦ J (u t)) (R₀' p₀) 0 := by
  let R₀ : ℝ → StrongDual ℝ V := fun t ↦ a t (u 0) - f t
  have hR0 : R₀ 0 = 0 := by ext q; simp [R₀, hstate_zero q]
  have hR_slope : Filter.Tendsto (slope R₀ 0) (nhdsWithin 0 {0}ᶜ) (nhds R₀') :=
    hasDerivAt_iff_tendsto_slope.mp hR
  have hp_within : Filter.Tendsto p (nhdsWithin 0 {0}ᶜ) (nhds p₀) :=
    hp.mono_left nhdsWithin_le_nhds
  have heval : Filter.Tendsto (fun t : ℝ ↦ (slope R₀ 0 t) (p t))
      (nhdsWithin 0 {0}ᶜ) (nhds (R₀' p₀)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := ℝ)).continuous.continuousAt.tendsto.comp
      (hR_slope.prodMk_nhds hp_within)
  rw [hasDerivAt_iff_tendsto_slope]
  refine heval.congr' ?_
  have hnear : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      a t (u t) (p t) = f t (p t) ∧ J (u t) - J (u 0) + a t (u t - u 0) (p t) = 0 :=
    (hstate_near.filter_mono nhdsWithin_le_nhds).and (havg.filter_mono nhdsWithin_le_nhds)
  filter_upwards [hnear] with t ⟨ht_state, ht_avg⟩
  have hdiff : J (u t) - J (u 0) = R₀ t (p t) := by
    have hadj := averagedAdjoint_sub_eq
      (a := fun s ↦ (a s).toLinearMap₁₂) (f := fun s ↦ (f s).toLinearMap)
      ht_state (hstate_zero (p t)) ht_avg
    simpa [R₀, hstate_zero (p t)] using hadj
  simp [slope_def_module, hdiff, hR0]

end CeaLagrangian

section TrackingFunctionals

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Fréchet derivative of the quadratic Hilbert-space tracking functional
$v \mapsto \|L v - b_{\mathrm{d}}\|^2$ at $v_0 \in V$. -/
theorem hasFDerivAt_sq_norm_sub_continuousLinearMap [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : V →L[ℝ] H) (b_d : H) (v₀ : V) :
    HasFDerivAt (fun v : V ↦ ‖L v - b_d‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ (L v₀ - b_d)).comp L) v₀ := by
  convert (L.hasFDerivAt.sub_const b_d).norm_sq using 1
  ext v
  simp [two_smul]

/-- Chain-rule derivative along a curve $u : \mathbb{R} \to V$ of the Hilbert-space tracking
functional $t \mapsto \|L(u(t)) - b_{\mathrm{d}}\|^2$:
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl|_{t=t_0} \|L(u(t)) - b_{\mathrm{d}}\|^2 =
2\langle L(u(t_0)) - b_{\mathrm{d}}, L(u'(t_0)) \rangle$. -/
theorem hasDerivAt_sq_sub_continuousLinearMap_comp [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : V →L[ℝ] H) (b_d : H) {u : ℝ → V} {u' : V} {t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t : ℝ ↦ ‖L (u t) - b_d‖ ^ 2)
      (2 * ⟪L (u t₀) - b_d, L u'⟫_ℝ) t₀ :=
  ((L.hasFDerivAt.comp_hasDerivAt t₀ hu).sub_const b_d).norm_sq

/-- Real-scalar specialization of `Calculus.hasDerivAt_sq_sub_continuousLinearMap_comp` for
$(L(u(t)) - b_{\mathrm{d}})^2$. -/
theorem hasDerivAt_sq_sub_strongDual_comp (L : StrongDual ℝ V) (b_d : ℝ)
    {u : ℝ → V} {u' : V} {t₀ : ℝ} (hu : HasDerivAt u u' t₀) :
    HasDerivAt (fun t : ℝ ↦ (L (u t) - b_d) ^ 2) (2 * (L (u t₀) - b_d) * L u') t₀ := by
  have h := hasDerivAt_sq_sub_continuousLinearMap_comp L b_d hu
  simpa [Real.norm_eq_abs, sq_abs, mul_assoc, mul_comm (L u')] using h

/-- Active witness for `Calculus.hasDerivAt_ceaLagrangian_zero` on `EuclideanSpace ℝ (Fin 2)` with
state curve $u(t) = (1 + t)^{-1} u_0$ solving
$(1 + t)\langle u(t), v \rangle = \langle u_0, v \rangle$. -/
private theorem exists_ceaLagrangian_zero_witness :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2)) (u' : EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → ℝ) (a : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (f : ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
      (d : ℝ),
      HasDerivAt u u' 0 ∧ HasDerivAt (fun t : ℝ ↦ J (u t)) d 0 ∧
        (∀ᶠ t in nhds (0 : ℝ), a t (u t) p = f t p) ∧ d ≠ 0 := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 + t)⁻¹ • u₀
  let u' : EuclideanSpace ℝ (Fin 2) := -u₀
  let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ ‖v - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2
  let dJ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := (2 : ℝ) • innerSL ℝ u₀
  let a : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun t ↦ (1 + t) • innerSL ℝ
  let f : ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ innerSL ℝ u₀
  let p : EuclideanSpace ℝ (Fin 2) := (-2 : ℝ) • u₀
  have hu : HasDerivAt u u' 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) (0 + 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)
    rw [zero_add] at h1
    have hinv : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-1 / (1 + 0) ^ 2) 0 := h1.inv (by norm_num)
    have hsmul : HasDerivAt u ((-1 / (1 + (0 : ℝ)) ^ 2) • u₀) 0 := hinv.smul_const u₀
    have hval : (-1 / (1 + (0 : ℝ)) ^ 2) • u₀ = u' := by norm_num [u']
    rwa [hval] at hsmul
  have hu0 : u 0 = u₀ := by simp [u]
  have hJ : HasFDerivAt J dJ (u 0) := by
    rw [hu0]
    simpa [J, dJ] using hasFDerivAt_sq_norm_sub_continuousLinearMap
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 u₀
  have hstate : ∀ᶠ t in nhds (0 : ℝ), a t (u t) p = f t p := by
    have hne : ∀ᶠ t in nhds (0 : ℝ), (1 + t : ℝ) ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num)
    filter_upwards [hne] with t ht
    simp only [a, u, f, smul_apply]
    change (1 + t) * ⟪(1 + t)⁻¹ • u₀, p⟫_ℝ = ⟪u₀, p⟫_ℝ
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  have hadj : ∀ v : EuclideanSpace ℝ (Fin 2), a 0 v p = -dJ v := fun v ↦ by
    simp only [a, p, dJ, add_zero, one_smul, smul_apply]
    change ⟪v, (-2 : ℝ) • u₀⟫_ℝ = -(2 * ⟪u₀, v⟫_ℝ)
    rw [real_inner_smul_right, real_inner_comm u₀ v]
    ring
  have ha_cont : ContinuousAt (fun t : ℝ ↦ (a t).flip p) 0 := by
    have heq : (fun t : ℝ ↦ (a t).flip p) = fun t ↦ (1 + t) • ((innerSL ℝ).flip p) := by
      ext t v; simp [a]
    rw [heq]
    exact ((continuous_const.add continuous_id).smul continuous_const).continuousAt
  have ha_deriv : HasDerivAt (fun t : ℝ ↦ a t (u 0) p) (-2) 0 := by
    have hu₀_norm : ⟪u₀, u₀⟫_ℝ = 1 := by simp [u₀]
    have heq : (fun t : ℝ ↦ a t (u 0) p) = fun t ↦ (1 + t) * (-2) := by
      ext t
      simp only [a, hu0, p, smul_apply]
      change (1 + t) * ⟪u₀, (-2 : ℝ) • u₀⟫_ℝ = (1 + t) * -2
      rw [real_inner_smul_right, hu₀_norm]
      ring
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) * (-2)) ((0 + 1) * (-2)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).mul_const (-2 : ℝ)
    simpa using h1
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ f t p) 0 0 := hasDerivAt_const 0 _
  have hcea := hasDerivAt_ceaLagrangian_zero hu hJ hstate hadj ha_cont ha_deriv hf_deriv
  refine ⟨u, u', J, a, f, p, -2 - 0, hu, hcea, hstate, by norm_num⟩

end TrackingFunctionals

end Calculus

/-! ### Coercive Riesz shape-gradient descent -/

namespace IsCoercive

section RieszShapeGradient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The coercive Riesz shape gradient $\nabla_{\!B} J \in V$ associated to a coercive continuous
bilinear form $B$ and shape derivative $dJ \in V^*$, defined via Lax--Milgram as the unique
solution to $B(\nabla_{\!B} J, \psi) = -dJ(\psi)$ for all $\psi \in V$. -/
@[expose] def rieszShapeGradient (hb : IsCoercive B) (dJ : StrongDual ℝ V) : V :=
  hb.solutionOfFunctional (-dJ)

/-- Definitional formula for `IsCoercive.rieszShapeGradient` via
`IsCoercive.solutionOfFunctional`. -/
lemma rieszShapeGradient_def (hb : IsCoercive B) (dJ : StrongDual ℝ V) :
    rieszShapeGradient hb dJ = hb.solutionOfFunctional (-dJ) := rfl

/-- Variational characterization of `IsCoercive.rieszShapeGradient`:
$B(\nabla_{\!B} J, v) = -dJ(v)$ for every $v \in V$. -/
@[simp, grind =] theorem apply_rieszShapeGradient (hb : IsCoercive B) (dJ : StrongDual ℝ V)
    (v : V) :
    B (rieszShapeGradient hb dJ) v = -dJ v := by
  rw [rieszShapeGradient_def, hb.apply_solutionOfFunctional_eq, neg_apply]

/-- Uniqueness of the Riesz shape gradient: any $g \in V$ satisfying $B(g, \psi) = -dJ(\psi)$ for
all $\psi \in V$ equals `IsCoercive.rieszShapeGradient hb dJ`. -/
theorem eq_rieszShapeGradient (hb : IsCoercive B) {dJ : StrongDual ℝ V} {g : V}
    (hg : ∀ ψ : V, B g ψ = -dJ ψ) :
    g = rieszShapeGradient hb dJ := by
  rw [rieszShapeGradient_def]
  exact hb.eq_solutionOfFunctional fun ψ ↦ by simpa using hg ψ

/-- Existence and uniqueness of the coercive Riesz shape gradient:
$\exists!\, g \in V,\ \forall \psi \in V,\ B(g, \psi) = -dJ(\psi)$. -/
theorem existsUnique_rieszShapeGradient (hb : IsCoercive B) (dJ : StrongDual ℝ V) :
    ∃! g : V, ∀ ψ : V, B g ψ = -dJ ψ :=
  ⟨rieszShapeGradient hb dJ, apply_rieszShapeGradient hb dJ,
    fun _ hg ↦ eq_rieszShapeGradient hb hg⟩

/-- The Riesz shape gradient of the zero shape derivative is `0`. -/
@[simp, grind =] theorem rieszShapeGradient_zero (hb : IsCoercive B) :
    rieszShapeGradient hb 0 = 0 := by
  rw [rieszShapeGradient_def, neg_zero, map_zero]

/-- Additivity of `IsCoercive.rieszShapeGradient` in the shape derivative. -/
@[simp, grind =] theorem rieszShapeGradient_add (hb : IsCoercive B) (dJ₁ dJ₂ : StrongDual ℝ V) :
    rieszShapeGradient hb (dJ₁ + dJ₂) =
      rieszShapeGradient hb dJ₁ + rieszShapeGradient hb dJ₂ := by
  rw [rieszShapeGradient_def, neg_add, map_add]
  rfl

/-- Negation equivariance of `IsCoercive.rieszShapeGradient`. -/
@[simp, grind =] theorem rieszShapeGradient_neg (hb : IsCoercive B) (dJ : StrongDual ℝ V) :
    rieszShapeGradient hb (-dJ) = -rieszShapeGradient hb dJ := by
  rw [rieszShapeGradient_def, map_neg]
  rfl

/-- Real-scalar homogeneity of `IsCoercive.rieszShapeGradient`. -/
@[simp, grind =] theorem rieszShapeGradient_smul (hb : IsCoercive B) (c : ℝ)
    (dJ : StrongDual ℝ V) :
    rieszShapeGradient hb (c • dJ) = c • rieszShapeGradient hb dJ := by
  rw [rieszShapeGradient_def, ← smul_neg, map_smul]
  rfl

/-- Pairing identity $dJ(\nabla_{\!B} J) = -B(\nabla_{\!B} J, \nabla_{\!B} J)$. -/
theorem dJ_rieszShapeGradient_eq_neg_bilin (hb : IsCoercive B) (dJ : StrongDual ℝ V) :
    dJ (rieszShapeGradient hb dJ) =
      -B (rieszShapeGradient hb dJ) (rieszShapeGradient hb dJ) := by
  rw [apply_rieszShapeGradient, neg_neg]

/-- Quantitative coercive descent bound for a given coercivity constant $C$:
$dJ(\nabla_{\!B} J) \le -C \|\nabla_{\!B} J\|^2$. -/
theorem dJ_rieszShapeGradient_le_of_coercive_const (hb : IsCoercive B) {C : ℝ}
    (hC : ∀ u : V, C * ‖u‖ * ‖u‖ ≤ B u u) (dJ : StrongDual ℝ V) :
    dJ (rieszShapeGradient hb dJ) ≤ -C * ‖rieszShapeGradient hb dJ‖ ^ 2 := by
  rw [dJ_rieszShapeGradient_eq_neg_bilin]
  have hle := hC (rieszShapeGradient hb dJ)
  linarith [show C * ‖rieszShapeGradient hb dJ‖ * ‖rieszShapeGradient hb dJ‖ =
      C * ‖rieszShapeGradient hb dJ‖ ^ 2 by ring]

/-- **Coercive Riesz Descent Bound**: there exists $C > 0$ (witnessed by coercivity of $B$) such
that $dJ(\nabla_{\!B} J) \le -C \|\nabla_{\!B} J\|^2$. -/
theorem dJ_rieszShapeGradient_le_neg_mul_norm_sq (hb : IsCoercive B) (dJ : StrongDual ℝ V) :
    ∃ C > 0, dJ (rieszShapeGradient hb dJ) ≤ -C * ‖rieszShapeGradient hb dJ‖ ^ 2 := by
  have ⟨C, hCpos, hC⟩ := hb
  exact ⟨C, hCpos, dJ_rieszShapeGradient_le_of_coercive_const hb hC dJ⟩

/-- Non-positivity of the directional shape derivative along `IsCoercive.rieszShapeGradient`:
$dJ(\nabla_{\!B} J) \le 0$. -/
theorem dJ_rieszShapeGradient_nonpos (hb : IsCoercive B) (dJ : StrongDual ℝ V) :
    dJ (rieszShapeGradient hb dJ) ≤ 0 := by
  rw [dJ_rieszShapeGradient_eq_neg_bilin]
  exact neg_nonpos.mpr (hb.apply_self_nonneg _)

/-- Vanishing characterization of `IsCoercive.rieszShapeGradient`:
$\nabla_{\!B} J = 0 \iff dJ = 0$. -/
@[simp, grind =] theorem rieszShapeGradient_eq_zero_iff (hb : IsCoercive B)
    (dJ : StrongDual ℝ V) :
    rieszShapeGradient hb dJ = 0 ↔ dJ = 0 := by
  constructor
  · intro hg
    ext v
    have h := apply_rieszShapeGradient hb dJ v
    rw [hg, map_zero, zero_apply] at h
    linarith [show (0 : StrongDual ℝ V) v = 0 by rfl]
  · rintro rfl
    exact rieszShapeGradient_zero hb

/-- **Strict Riesz Shape-Gradient Descent Equivalence**:
$dJ(\nabla_{\!B} J) < 0 \iff dJ \ne 0$. -/
theorem dJ_rieszShapeGradient_lt_zero_iff (hb : IsCoercive B) (dJ : StrongDual ℝ V) :
    dJ (rieszShapeGradient hb dJ) < 0 ↔ dJ ≠ 0 := by
  constructor
  · intro hlt hzero
    subst hzero
    simp at hlt
  · intro hdJ
    have hg : rieszShapeGradient hb dJ ≠ 0 := mt (rieszShapeGradient_eq_zero_iff hb dJ).mp hdJ
    rw [dJ_rieszShapeGradient_eq_neg_bilin]
    exact neg_lt_zero.mpr (hb.apply_self_pos hg)

/-- Positive strict-descent witness on any nontrivial real Hilbert space $V$ (including
`EuclideanSpace ℝ (Fin 2)`): for $B = \langle \cdot, \cdot \rangle$ and $dJ \ne 0$,
$dJ(\nabla_{\!B} J) < 0$. -/
theorem exists_rieszShapeGradient_strict_descent [Nontrivial V] :
    ∃ (B : V →L[ℝ] V →L[ℝ] ℝ) (hb : IsCoercive B) (dJ : StrongDual ℝ V),
      dJ ≠ 0 ∧ dJ (rieszShapeGradient hb dJ) < 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have hb : IsCoercive B := ⟨1, one_pos, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_mul_norm]⟩
  let dJ : StrongDual ℝ V := innerSL ℝ v₀
  have hdJ : dJ ≠ 0 := by
    intro h
    have hv : ⟪v₀, v₀⟫_ℝ = 0 := congrArg (fun f : StrongDual ℝ V ↦ f v₀) h
    exact hv₀ (inner_self_eq_zero.mp hv)
  exact ⟨B, hb, dJ, hdJ, (dJ_rieszShapeGradient_lt_zero_iff hb dJ).mpr hdJ⟩

/-- Stationary witness for `IsCoercive.rieszShapeGradient`: at $dJ = 0$, the Riesz shape
gradient vanishes and produces zero directional derivative. -/
theorem exists_rieszShapeGradient_zero_descent :
    ∃ (B : V →L[ℝ] V →L[ℝ] ℝ) (hb : IsCoercive B) (dJ : StrongDual ℝ V),
      dJ = 0 ∧ rieszShapeGradient hb dJ = 0 ∧ dJ (rieszShapeGradient hb dJ) = 0 := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have hb : IsCoercive B := ⟨1, one_pos, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_mul_norm]⟩
  refine ⟨B, hb, 0, rfl, rieszShapeGradient_zero hb, by simp⟩

end RieszShapeGradient

end IsCoercive
