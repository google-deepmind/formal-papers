module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Kronecker Products of Real Matrices with Hilbert-Space Identity

Reusable theory for the Kronecker product action `M ⊗ Id_H` of a finite real matrix
`M : Matrix ι κ ℝ` on product spaces `κ → H` and `PiLp 2 (fun _ : κ ↦ H)` over an arbitrary
(possibly infinite-dimensional) real module, normed space, or inner product space `H`.

This infrastructure underlies matrix-parametrized operator splitting methods, Lyapunov quadratic
forms on product Hilbert spaces, and coordinatewise weak convergence analyses.

## Main declarations

- `MonotoneOperator.kroneckerAct`, `MonotoneOperator.kroneckerActLinearMap`,
  `MonotoneOperator.kroneckerActLp`, `MonotoneOperator.kroneckerActCLM`: algebraic and
  bounded linear realizations of `M ⊗ Id_H`, together with the Frobenius norm bound
  `MonotoneOperator.sum_norm_sq_kroneckerAct_le`, `MonotoneOperator.norm_kroneckerActLp_le`,
  and `MonotoneOperator.opNorm_kroneckerActCLM_le`.
- `MonotoneOperator.kroneckerQuadForm`, `MonotoneOperator.sum_inner_kroneckerAct_left`,
  `MonotoneOperator.inner_kroneckerActLp_left`, `MonotoneOperator.kroneckerQuadForm_transpose`,
  `MonotoneOperator.kroneckerQuadForm_eq_symm_part`,
  `MonotoneOperator.kroneckerQuadForm_eq_zero_of_skew`,
  `MonotoneOperator.kroneckerQuadForm_add_of_symm`,
  `MonotoneOperator.kroneckerQuadForm_sub_of_symm`,
  `MonotoneOperator.kroneckerQuadForm_add_sub_polar`: Kronecker quadratic forms, adjoint
  identities, symmetry reduction, and polarization.
- `MonotoneOperator.kroneckerQuadForm_transpose_mul_self`,
  `MonotoneOperator.kroneckerQuadForm_transpose_mul_mul`,
  `MonotoneOperator.kroneckerQuadForm_nonneg_of_posSemidef`,
  `MonotoneOperator.kroneckerQuadForm_le_of_posSemidef_sub`,
  `MonotoneOperator.exists_pos_mul_sum_norm_sq_le_kroneckerQuadForm_of_posDef`,
  `MonotoneOperator.kroneckerQuadForm_eq_zero_iff_of_posDef`,
  `MonotoneOperator.kroneckerQuadForm_pos_of_posDef`,
  `MonotoneOperator.sum_inner_kroneckerAct_sq_le_of_posSemidef`: spectral lifting of matrix
  positive (semi)definiteness and Cauchy–Schwarz on arbitrary real inner product spaces.
- `MonotoneOperator.prodFun`, `MonotoneOperator.norm_sq_prodFun_sub_le_kroneckerQuadForm`,
  `MonotoneOperator.norm_prodFun_sub_le_sqrt_kroneckerQuadForm`,
  `MonotoneOperator.kroneckerQuadForm_le_inner_prodFun_sub`: diagonal product operators on
  `PiLp 2` and their diagonal-weighted Lipschitz and cocoercivity inequalities.
- `MonotoneOperator.tendsto_toWeakSpace_piLp_iff`,
  `MonotoneOperator.tendsto_toWeakSpace_kroneckerActLp`: coordinatewise characterization of
  weak convergence in finite `PiLp` products and weak continuity of `kroneckerActLp`.
- `MonotoneOperator.exists_kroneckerQuadForm_one_pos`,
  `MonotoneOperator.exists_not_posSemidef_kroneckerQuadForm_neg`,
  `MonotoneOperator.exists_posSemidef_nonzero_kroneckerQuadForm_zero`: nontrivial positive
  and hypothesis-sharpness witnesses.
-/

@[expose] public section

open Filter Topology
open scoped Matrix InnerProductSpace

namespace MonotoneOperator

/-! ### Algebraic Kronecker Action -/

section AddCommMonoid

variable {ι κ μ H : Type*} [Fintype κ] [AddCommMonoid H] [Module ℝ H]

/-- Action of the Kronecker product `M ⊗ Id_H` of a real matrix `M : Matrix ι κ ℝ` on a vector
`x : κ → H`, defined coordinatewise by `(kroneckerAct M x) i = ∑ j, M i j • x j`. -/
def kroneckerAct (M : Matrix ι κ ℝ) (x : κ → H) : ι → H := fun i ↦ ∑ j, M i j • x j

/-- Definitional unfolding of `kroneckerAct`. -/
theorem kroneckerAct_def (M : Matrix ι κ ℝ) (x : κ → H) :
    kroneckerAct M x = fun i ↦ ∑ j, M i j • x j := rfl

/-- Coordinatewise evaluation of `kroneckerAct`. -/
@[simp, grind =]
theorem kroneckerAct_apply (M : Matrix ι κ ℝ) (x : κ → H) (i : ι) :
    kroneckerAct M x i = ∑ j, M i j • x j := rfl

/-- The zero matrix acts as the zero map under `kroneckerAct`. -/
@[simp] theorem kroneckerAct_zero (x : κ → H) : kroneckerAct (0 : Matrix ι κ ℝ) x = 0 := by
  ext i; simp

/-- Every matrix maps the zero vector to zero under `kroneckerAct`. -/
@[simp] theorem kroneckerAct_zero_vec (M : Matrix ι κ ℝ) : kroneckerAct M (0 : κ → H) = 0 := by
  ext i; simp

/-- The identity matrix acts as the identity under `kroneckerAct`. -/
@[simp] theorem kroneckerAct_one [Fintype ι] [DecidableEq ι] (x : ι → H) :
    kroneckerAct (1 : Matrix ι ι ℝ) x = x := by ext i; simp [Matrix.one_apply]

/-- Additivity of `kroneckerAct` in the matrix argument. -/
theorem kroneckerAct_add_matrix (M N : Matrix ι κ ℝ) (x : κ → H) :
    kroneckerAct (M + N) x = kroneckerAct M x + kroneckerAct N x := by
  ext i; simp [add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `kroneckerAct` in the matrix argument. -/
theorem kroneckerAct_smul_matrix (c : ℝ) (M : Matrix ι κ ℝ) (x : κ → H) :
    kroneckerAct (c • M) x = c • kroneckerAct M x := by ext i; simp [mul_smul, Finset.smul_sum]

/-- Additivity of `kroneckerAct` in the vector argument. -/
theorem kroneckerAct_add (M : Matrix ι κ ℝ) (x y : κ → H) :
    kroneckerAct M (x + y) = kroneckerAct M x + kroneckerAct M y := by
  ext i; simp [smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `kroneckerAct` in the vector argument. -/
theorem kroneckerAct_smul (M : Matrix ι κ ℝ) (c : ℝ) (x : κ → H) :
    kroneckerAct M (c • x) = c • kroneckerAct M x := by
  ext i; simp [Finset.smul_sum, smul_smul, mul_comm]

/-- Associativity of the Kronecker action with matrix multiplication:
`((M * N) ⊗ Id_H) x = (M ⊗ Id_H) ((N ⊗ Id_H) x)`. -/
theorem kroneckerAct_mul [Fintype μ] (M : Matrix ι κ ℝ) (N : Matrix κ μ ℝ) (x : μ → H) :
    kroneckerAct (M * N) x = kroneckerAct M (kroneckerAct N x) := by
  ext i
  simp only [kroneckerAct_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- Action of a diagonal matrix `Matrix.diagonal d ⊗ Id_H` scales each coordinate `i` by `d i`. -/
theorem kroneckerAct_diagonal [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (x : ι → H) :
    kroneckerAct (Matrix.diagonal d) x = fun i ↦ d i • x i := by ext i; simp [Matrix.diagonal_apply]

/-- Action of `M ⊗ Id_H` on a constant tuple `fun _ ↦ v` scales `v` by the row sums of `M`. -/
theorem kroneckerAct_const (M : Matrix ι κ ℝ) (v : H) :
    kroneckerAct M (fun _ ↦ v) = fun i ↦ (∑ j, M i j) • v := by ext i; simp [Finset.sum_smul]

/-- The Kronecker product action `M ⊗ Id_H` bundled as an `ℝ`-linear map `(κ → H) →ₗ[ℝ] (ι → H)`. -/
def kroneckerActLinearMap (M : Matrix ι κ ℝ) : (κ → H) →ₗ[ℝ] (ι → H) where
  toFun := kroneckerAct M
  map_add' := kroneckerAct_add M
  map_smul' := kroneckerAct_smul M

/-- Definitional unfolding of `kroneckerActLinearMap`. -/
theorem kroneckerActLinearMap_def (M : Matrix ι κ ℝ) :
    ⇑(kroneckerActLinearMap (H := H) M) = kroneckerAct M := rfl

/-- Evaluation of `kroneckerActLinearMap`. -/
@[simp, grind =] theorem kroneckerActLinearMap_apply (M : Matrix ι κ ℝ) (x : κ → H) :
    kroneckerActLinearMap M x = kroneckerAct M x := rfl

/-- `kroneckerActLinearMap` sends the zero matrix to the zero linear map. -/
@[simp] theorem kroneckerActLinearMap_zero :
    kroneckerActLinearMap (H := H) (0 : Matrix ι κ ℝ) = 0 := by ext x i; simp

/-- `kroneckerActLinearMap` sends the identity matrix to `LinearMap.id`. -/
@[simp] theorem kroneckerActLinearMap_one [Fintype ι] [DecidableEq ι] :
    kroneckerActLinearMap (H := H) (1 : Matrix ι ι ℝ) = LinearMap.id := by
  apply LinearMap.ext; intro x; simp

/-- `kroneckerActLinearMap` respects matrix multiplication as linear map composition. -/
theorem kroneckerActLinearMap_mul [Fintype μ] (M : Matrix ι κ ℝ) (N : Matrix κ μ ℝ) :
    kroneckerActLinearMap (H := H) (M * N) =
      (kroneckerActLinearMap M).comp (kroneckerActLinearMap N) := by
  apply LinearMap.ext; intro x; exact kroneckerAct_mul M N x

end AddCommMonoid

section AddCommGroup

variable {ι κ H : Type*} [Fintype κ] [AddCommGroup H] [Module ℝ H]

/-- Negation of the matrix negates `kroneckerAct`. -/
theorem kroneckerAct_neg_matrix (M : Matrix ι κ ℝ) (x : κ → H) :
    kroneckerAct (-M) x = -kroneckerAct M x := by ext i; simp

/-- Subtractivity of `kroneckerAct` in the matrix argument. -/
theorem kroneckerAct_sub_matrix (M N : Matrix ι κ ℝ) (x : κ → H) :
    kroneckerAct (M - N) x = kroneckerAct M x - kroneckerAct N x := by
  rw [sub_eq_add_neg, kroneckerAct_add_matrix, kroneckerAct_neg_matrix, sub_eq_add_neg]

/-- Negation of the vector negates `kroneckerAct`. -/
theorem kroneckerAct_neg (M : Matrix ι κ ℝ) (x : κ → H) :
    kroneckerAct M (-x) = -kroneckerAct M x := by ext i; simp

/-- Subtractivity of `kroneckerAct` in the vector argument. -/
theorem kroneckerAct_sub (M : Matrix ι κ ℝ) (x y : κ → H) :
    kroneckerAct M (x - y) = kroneckerAct M x - kroneckerAct M y := by
  rw [sub_eq_add_neg, kroneckerAct_add, kroneckerAct_neg, sub_eq_add_neg]

end AddCommGroup

/-! ### `PiLp 2` Action, Frobenius Norm Bound, and Continuous Linear Map -/

section NormedSpace

variable {ι κ μ H : Type*} [Fintype κ] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The Kronecker product action `M ⊗ Id_H` on the `L²` product space `PiLp 2`. -/
def kroneckerActLp (M : Matrix ι κ ℝ) (x : PiLp 2 (fun _ : κ ↦ H)) :
    PiLp 2 (fun _ : ι ↦ H) :=
  WithLp.toLp 2 (kroneckerAct M (WithLp.ofLp x))

/-- Definitional unfolding of `kroneckerActLp`. -/
theorem kroneckerActLp_def (M : Matrix ι κ ℝ) (x : PiLp 2 (fun _ : κ ↦ H)) :
    kroneckerActLp M x = WithLp.toLp 2 (kroneckerAct M (WithLp.ofLp x)) := rfl

/-- Underlying tuple of `kroneckerActLp M x` equals `kroneckerAct M (WithLp.ofLp x)`. -/
theorem ofLp_kroneckerActLp (M : Matrix ι κ ℝ) (x : PiLp 2 (fun _ : κ ↦ H)) :
    WithLp.ofLp (kroneckerActLp M x) = kroneckerAct M (WithLp.ofLp x) := rfl

/-- Coordinatewise evaluation of `kroneckerActLp`. -/
@[simp, grind =] theorem kroneckerActLp_apply (M : Matrix ι κ ℝ) (x : PiLp 2 (fun _ : κ ↦ H))
    (i : ι) : kroneckerActLp M x i = ∑ j, M i j • x j := rfl

/-- The zero matrix acts as zero under `kroneckerActLp`. -/
@[simp] theorem kroneckerActLp_zero (x : PiLp 2 (fun _ : κ ↦ H)) :
    kroneckerActLp (0 : Matrix ι κ ℝ) x = 0 := by ext i; simp

/-- Every matrix maps the zero vector to zero under `kroneckerActLp`. -/
@[simp] theorem kroneckerActLp_zero_vec (M : Matrix ι κ ℝ) :
    kroneckerActLp M (0 : PiLp 2 (fun _ : κ ↦ H)) = 0 := by ext i; simp

/-- The identity matrix acts as the identity under `kroneckerActLp`. -/
@[simp] theorem kroneckerActLp_one [Fintype ι] [DecidableEq ι] (x : PiLp 2 (fun _ : ι ↦ H)) :
    kroneckerActLp (1 : Matrix ι ι ℝ) x = x := by ext i; simp [Matrix.one_apply]

/-- Additivity of `kroneckerActLp` in the vector argument. -/
theorem kroneckerActLp_add (M : Matrix ι κ ℝ) (x y : PiLp 2 (fun _ : κ ↦ H)) :
    kroneckerActLp M (x + y) = kroneckerActLp M x + kroneckerActLp M y := by
  ext i; simp [smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `kroneckerActLp` in the vector argument. -/
theorem kroneckerActLp_smul (M : Matrix ι κ ℝ) (c : ℝ) (x : PiLp 2 (fun _ : κ ↦ H)) :
    kroneckerActLp M (c • x) = c • kroneckerActLp M x := by
  ext i; simp [Finset.smul_sum, smul_smul, mul_comm]

/-- Negation of the vector negates `kroneckerActLp`. -/
theorem kroneckerActLp_neg (M : Matrix ι κ ℝ) (x : PiLp 2 (fun _ : κ ↦ H)) :
    kroneckerActLp M (-x) = -kroneckerActLp M x := by ext i; simp

/-- Subtractivity of `kroneckerActLp` in the vector argument. -/
theorem kroneckerActLp_sub (M : Matrix ι κ ℝ) (x y : PiLp 2 (fun _ : κ ↦ H)) :
    kroneckerActLp M (x - y) = kroneckerActLp M x - kroneckerActLp M y := by
  rw [sub_eq_add_neg, kroneckerActLp_add, kroneckerActLp_neg, sub_eq_add_neg]

/-- Associativity of `kroneckerActLp` with matrix multiplication. -/
theorem kroneckerActLp_mul [Fintype μ] (M : Matrix ι κ ℝ) (N : Matrix κ μ ℝ)
    (x : PiLp 2 (fun _ : μ ↦ H)) :
    kroneckerActLp (M * N) x = kroneckerActLp M (kroneckerActLp N x) := by
  ext i; exact congr_fun (kroneckerAct_mul M N (WithLp.ofLp x)) i

/-- Squared `L²` Frobenius bound for the Kronecker action `M ⊗ Id_H` on an arbitrary real normed
space `H`. -/
theorem sum_norm_sq_kroneckerAct_le [Fintype ι] (M : Matrix ι κ ℝ) (x : κ → H) :
    ∑ i, ‖kroneckerAct M x i‖ ^ 2 ≤ (∑ i, ∑ j, (M i j) ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
  have hrow : ∀ i : ι, ‖kroneckerAct M x i‖ ^ 2 ≤ (∑ j, (M i j) ^ 2) * ∑ j, ‖x j‖ ^ 2 := by
    intro i
    have htri : ‖kroneckerAct M x i‖ ≤ ∑ j, |M i j| * ‖x j‖ := by
      rw [kroneckerAct_apply]
      refine (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
    have hsq : ‖kroneckerAct M x i‖ ^ 2 ≤ (∑ j, |M i j| * ‖x j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (∑ j, |M i j| * ‖x j‖) ^ 2 ≤ (∑ j, |M i j| ^ 2) * ∑ j, ‖x j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |M i j|) (fun j ↦ ‖x j‖)
    simpa only [sq_abs] using hsq.trans hcs
  calc
    ∑ i, ‖kroneckerAct M x i‖ ^ 2
        ≤ ∑ i, (∑ j, (M i j) ^ 2) * ∑ j, ‖x j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i, ∑ j, (M i j) ^ 2) * ∑ j, ‖x j‖ ^ 2 := by rw [← Finset.sum_mul]

/-- Frobenius operator-norm estimate for `kroneckerActLp M` on `PiLp 2`. -/
theorem norm_kroneckerActLp_le [Fintype ι] (M : Matrix ι κ ℝ) (x : PiLp 2 (fun _ : κ ↦ H)) :
    ‖kroneckerActLp M x‖ ≤ Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) * ‖x‖ := by
  have hF : 0 ≤ ∑ i, ∑ j, (M i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖kroneckerActLp M x‖ ^ 2 ≤ (Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hF, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact sum_norm_sq_kroneckerAct_le M (WithLp.ofLp x)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- The Kronecker product action `M ⊗ Id_H` bundled as a continuous linear map
`PiLp 2 (fun _ : κ ↦ H) →L[ℝ] PiLp 2 (fun _ : ι ↦ H)`. -/
noncomputable def kroneckerActCLM [Fintype ι] (M : Matrix ι κ ℝ) :
    PiLp 2 (fun _ : κ ↦ H) →L[ℝ] PiLp 2 (fun _ : ι ↦ H) :=
  LinearMap.mkContinuous
    { toFun := kroneckerActLp M
      map_add' := kroneckerActLp_add M
      map_smul' := kroneckerActLp_smul M }
    (Real.sqrt (∑ i, ∑ j, (M i j) ^ 2))
    (norm_kroneckerActLp_le M)

/-- Definitional unfolding of `kroneckerActCLM`. -/
theorem kroneckerActCLM_def [Fintype ι] (M : Matrix ι κ ℝ) :
    ⇑(kroneckerActCLM (H := H) M) = kroneckerActLp M := rfl

/-- Evaluation of `kroneckerActCLM`. -/
@[simp, grind =]
theorem kroneckerActCLM_apply [Fintype ι] (M : Matrix ι κ ℝ) (x : PiLp 2 (fun _ : κ ↦ H)) :
    kroneckerActCLM M x = kroneckerActLp M x := rfl

/-- Operator norm bound for `kroneckerActCLM M` by the Frobenius norm of `M`. -/
theorem opNorm_kroneckerActCLM_le [Fintype ι] (M : Matrix ι κ ℝ) :
    ‖kroneckerActCLM (H := H) M‖ ≤ Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end NormedSpace

/-! ### Kronecker Quadratic Form and Adjoint Identities -/

section InnerProductSpace

variable {ι κ H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Kronecker quadratic form `x ↦ ∑ i, ⟪(M ⊗ Id_H) x i, x i⟫_ℝ` associated to a square real
matrix `M : Matrix ι ι ℝ` on an arbitrary real inner product space `H`. -/
def kroneckerQuadForm (M : Matrix ι ι ℝ) (x : ι → H) : ℝ :=
  ∑ i, ⟪kroneckerAct M x i, x i⟫_ℝ

/-- Definitional unfolding of `kroneckerQuadForm`. -/
theorem kroneckerQuadForm_def (M : Matrix ι ι ℝ) (x : ι → H) :
    kroneckerQuadForm M x = ∑ i, ⟪kroneckerAct M x i, x i⟫_ℝ := rfl

/-- Double-sum expansion of `kroneckerQuadForm M x`. -/
theorem kroneckerQuadForm_eq_sum_sum (M : Matrix ι ι ℝ) (x : ι → H) :
    kroneckerQuadForm M x = ∑ i, ∑ j, M i j * ⟪x j, x i⟫_ℝ := by
  simp only [kroneckerQuadForm_def, kroneckerAct_apply, sum_inner, real_inner_smul_left]

/-- The zero matrix induces the zero Kronecker quadratic form. -/
@[simp]
theorem kroneckerQuadForm_zero_matrix (x : ι → H) :
    kroneckerQuadForm (0 : Matrix ι ι ℝ) x = 0 := by
  simp [kroneckerQuadForm_def]

/-- The identity matrix induces the sum of squared coordinate norms. -/
@[simp]
theorem kroneckerQuadForm_one [DecidableEq ι] (x : ι → H) :
    kroneckerQuadForm (1 : Matrix ι ι ℝ) x = ∑ i, ‖x i‖ ^ 2 := by
  simp only [kroneckerQuadForm_def, kroneckerAct_one, real_inner_self_eq_norm_sq]

/-- Additivity of `kroneckerQuadForm` in the matrix argument. -/
theorem kroneckerQuadForm_add_matrix (M N : Matrix ι ι ℝ) (x : ι → H) :
    kroneckerQuadForm (M + N) x = kroneckerQuadForm M x + kroneckerQuadForm N x := by
  simp only [kroneckerQuadForm_def, kroneckerAct_add_matrix, Pi.add_apply, inner_add_left,
    Finset.sum_add_distrib]

/-- Negation of the matrix negates `kroneckerQuadForm`. -/
theorem kroneckerQuadForm_neg_matrix (M : Matrix ι ι ℝ) (x : ι → H) :
    kroneckerQuadForm (-M) x = -kroneckerQuadForm M x := by
  simp only [kroneckerQuadForm_def, kroneckerAct_neg_matrix, Pi.neg_apply, inner_neg_left,
    Finset.sum_neg_distrib]

/-- Subtractivity of `kroneckerQuadForm` in the matrix argument. -/
theorem kroneckerQuadForm_sub_matrix (M N : Matrix ι ι ℝ) (x : ι → H) :
    kroneckerQuadForm (M - N) x = kroneckerQuadForm M x - kroneckerQuadForm N x := by
  rw [sub_eq_add_neg, kroneckerQuadForm_add_matrix, kroneckerQuadForm_neg_matrix, sub_eq_add_neg]

/-- Scalar homogeneity of `kroneckerQuadForm` in the matrix argument. -/
theorem kroneckerQuadForm_smul_matrix (c : ℝ) (M : Matrix ι ι ℝ) (x : ι → H) :
    kroneckerQuadForm (c • M) x = c * kroneckerQuadForm M x := by
  simp only [kroneckerQuadForm_def, kroneckerAct_smul_matrix, Pi.smul_apply, real_inner_smul_left,
    Finset.mul_sum]

/-- Every Kronecker quadratic form vanishes at the zero vector. -/
@[simp]
theorem kroneckerQuadForm_zero_vec (M : Matrix ι ι ℝ) :
    kroneckerQuadForm M (0 : ι → H) = 0 := by
  simp [kroneckerQuadForm_def]

/-- Quadratic homogeneity of `kroneckerQuadForm` in the vector argument. -/
theorem kroneckerQuadForm_smul_vec (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → H) :
    kroneckerQuadForm M (c • x) = c ^ 2 * kroneckerQuadForm M x := by
  simp only [kroneckerQuadForm_def, kroneckerAct_smul, Pi.smul_apply, real_inner_smul_left,
    real_inner_smul_right, sq, mul_assoc, Finset.mul_sum]

/-- Evaluation of the Kronecker quadratic form of a diagonal matrix. -/
theorem kroneckerQuadForm_diagonal [DecidableEq ι] (d : ι → ℝ) (x : ι → H) :
    kroneckerQuadForm (Matrix.diagonal d) x = ∑ i, d i * ‖x i‖ ^ 2 := by
  simp only [kroneckerQuadForm_def, kroneckerAct_diagonal, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

/-- Adjoint identity for the Kronecker action: `(M ⊗ Id_H)^* = Mᵀ ⊗ Id_H`. -/
theorem sum_inner_kroneckerAct_left [Fintype κ] (M : Matrix ι κ ℝ) (x : κ → H) (y : ι → H) :
    ∑ i, ⟪kroneckerAct M x i, y i⟫_ℝ = ∑ j, ⟪x j, kroneckerAct Mᵀ y j⟫_ℝ := by
  simp only [kroneckerAct_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Adjoint identity for `kroneckerActLp` in the `PiLp 2` inner product. -/
theorem inner_kroneckerActLp_left [Fintype κ] (M : Matrix ι κ ℝ)
    (x : PiLp 2 (fun _ : κ ↦ H)) (y : PiLp 2 (fun _ : ι ↦ H)) :
    ⟪kroneckerActLp M x, y⟫_ℝ = ⟪x, kroneckerActLp Mᵀ y⟫_ℝ := by
  simp only [PiLp.inner_apply, kroneckerActLp_apply]
  exact sum_inner_kroneckerAct_left M (WithLp.ofLp x) (WithLp.ofLp y)

/-- Agreement between `kroneckerQuadForm` and the `PiLp 2` inner product with `kroneckerActLp`. -/
theorem kroneckerQuadForm_eq_inner_piLp (M : Matrix ι ι ℝ) (x : PiLp 2 (fun _ : ι ↦ H)) :
    kroneckerQuadForm M (WithLp.ofLp x) = ⟪kroneckerActLp M x, x⟫_ℝ := by
  simp [kroneckerQuadForm_def, PiLp.inner_apply, kroneckerActLp_apply]

/-- Transposing the matrix leaves the Kronecker quadratic form unchanged. -/
theorem kroneckerQuadForm_transpose (M : Matrix ι ι ℝ) (x : ι → H) :
    kroneckerQuadForm Mᵀ x = kroneckerQuadForm M x := by
  rw [kroneckerQuadForm_def, sum_inner_kroneckerAct_left, Matrix.transpose_transpose]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _

/-- The Kronecker quadratic form depends only on the symmetric part `(1 / 2) • (M + Mᵀ)`. -/
theorem kroneckerQuadForm_eq_symm_part (M : Matrix ι ι ℝ) (x : ι → H) :
    kroneckerQuadForm M x = kroneckerQuadForm ((1 / 2 : ℝ) • (M + Mᵀ)) x := by
  rw [kroneckerQuadForm_smul_matrix, kroneckerQuadForm_add_matrix, kroneckerQuadForm_transpose]
  ring

/-- The Kronecker quadratic form of a skew-symmetric matrix vanishes identically. -/
theorem kroneckerQuadForm_eq_zero_of_skew {M : Matrix ι ι ℝ} (hM : Mᵀ = -M) (x : ι → H) :
    kroneckerQuadForm M x = 0 := by
  have h := kroneckerQuadForm_transpose M x
  rw [hM, kroneckerQuadForm_neg_matrix] at h
  linarith

/-- Expansion of `kroneckerQuadForm M (x + y)` for a symmetric matrix `M`. -/
theorem kroneckerQuadForm_add_of_symm {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x y : ι → H) :
    kroneckerQuadForm M (x + y) =
      kroneckerQuadForm M x + 2 * ∑ i, ⟪kroneckerAct M x i, y i⟫_ℝ + kroneckerQuadForm M y := by
  have hcross : ∑ i, ⟪kroneckerAct M y i, x i⟫_ℝ = ∑ i, ⟪kroneckerAct M x i, y i⟫_ℝ := by
    rw [sum_inner_kroneckerAct_left, hM]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  simp only [kroneckerQuadForm_def, kroneckerAct_add, Pi.add_apply, inner_add_left,
    inner_add_right, Finset.sum_add_distrib]
  linarith

/-- Expansion of `kroneckerQuadForm M (x - y)` for a symmetric matrix `M`. -/
theorem kroneckerQuadForm_sub_of_symm {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x y : ι → H) :
    kroneckerQuadForm M (x - y) =
      kroneckerQuadForm M x - 2 * ∑ i, ⟪kroneckerAct M x i, y i⟫_ℝ + kroneckerQuadForm M y := by
  have h := kroneckerQuadForm_add_of_symm hM x (-y)
  have hneg : kroneckerQuadForm M (-y) = kroneckerQuadForm M y := by
    simpa using kroneckerQuadForm_smul_vec M (-1 : ℝ) y
  have hcross : ∑ i, ⟪kroneckerAct M x i, (-y) i⟫_ℝ = -∑ i, ⟪kroneckerAct M x i, y i⟫_ℝ := by
    simp [inner_neg_right, Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg, hneg, hcross] at h
  linarith

/-- Polarization identity for the Kronecker quadratic form of a symmetric matrix `M`. -/
theorem kroneckerQuadForm_add_sub_polar {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x y : ι → H) :
    kroneckerQuadForm M (x + y) - kroneckerQuadForm M (x - y) =
      4 * ∑ i, ⟪kroneckerAct M x i, y i⟫_ℝ := by
  rw [kroneckerQuadForm_add_of_symm hM, kroneckerQuadForm_sub_of_symm hM]
  ring

/-! ### Spectral Lifting and Positive (Semi)Definiteness -/

/-- Congruence identity for Kronecker quadratic forms:
`kroneckerQuadForm (Bᵀ * A * B) x = kroneckerQuadForm A (kroneckerAct B x)`. -/
theorem kroneckerQuadForm_transpose_mul_mul [Fintype κ]
    (A : Matrix κ κ ℝ) (B : Matrix κ ι ℝ) (x : ι → H) :
    kroneckerQuadForm (Bᵀ * A * B) x = kroneckerQuadForm A (kroneckerAct B x) := by
  rw [kroneckerQuadForm_def, Matrix.mul_assoc, kroneckerAct_mul, kroneckerAct_mul,
    sum_inner_kroneckerAct_left, Matrix.transpose_transpose]
  rfl

/-- Gram identity: `kroneckerQuadForm (Mᵀ * M) x = ∑ k, ‖kroneckerAct M x k‖ ^ 2`. -/
theorem kroneckerQuadForm_transpose_mul_self [Fintype κ] (M : Matrix κ ι ℝ) (x : ι → H) :
    kroneckerQuadForm (Mᵀ * M) x = ∑ k, ‖kroneckerAct M x k‖ ^ 2 := by
  rw [kroneckerQuadForm_def, kroneckerAct_mul, sum_inner_kroneckerAct_left,
    Matrix.transpose_transpose]
  simp only [real_inner_self_eq_norm_sq]

/-- Spectral diagonalization of `kroneckerQuadForm M x` for a symmetric real matrix `M`:
in the eigenbasis `U` of `M`, `kroneckerQuadForm M x = ∑ k, λ_k * ‖(Uᵀ ⊗ Id_H) x k‖ ^ 2`
while `∑ k, ‖(Uᵀ ⊗ Id_H) x k‖ ^ 2 = ∑ i, ‖x i‖ ^ 2`. -/
private lemma kroneckerQuadForm_spectral [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x : ι → H) :
    kroneckerQuadForm M x =
        ∑ k, hM.eigenvalues k *
          ‖kroneckerAct (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ x k‖ ^ 2 ∧
      ∑ k, ‖kroneckerAct (hM.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ x k‖ ^ 2 =
        ∑ i, ‖x i‖ ^ 2 := by
  set U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  have hspec : M = (Uᵀ)ᵀ * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hunit : (Uᵀ)ᵀ * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  constructor
  · conv_lhs => rw [hspec]
    rw [kroneckerQuadForm_transpose_mul_mul, kroneckerQuadForm_diagonal]
  · rw [← kroneckerQuadForm_transpose_mul_self, hunit, kroneckerQuadForm_one]

/-- Positive semidefiniteness lifts from `Matrix ι ι ℝ` to `kroneckerQuadForm` on any real inner
product space `H` (without finite-dimensionality assumptions on `H`). -/
theorem kroneckerQuadForm_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : ι → H) :
    0 ≤ kroneckerQuadForm M x := by
  classical
  rw [(kroneckerQuadForm_spectral hM.isHermitian x).1]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM.eigenvalues_nonneg k) (sq_nonneg _)

/-- Loewner order monotonicity for Kronecker quadratic forms: if `N - M` is positive semidefinite,
then `kroneckerQuadForm M x ≤ kroneckerQuadForm N x`. -/
theorem kroneckerQuadForm_le_of_posSemidef_sub {M N : Matrix ι ι ℝ} (hNM : (N - M).PosSemidef)
    (x : ι → H) :
    kroneckerQuadForm M x ≤ kroneckerQuadForm N x := by
  have h := kroneckerQuadForm_nonneg_of_posSemidef hNM x
  rw [kroneckerQuadForm_sub_matrix] at h
  linarith

/-- Uniform coercivity of the Kronecker quadratic form of a positive definite real matrix `M` on
any real inner product space `H`. -/
theorem exists_pos_mul_sum_norm_sq_le_kroneckerQuadForm_of_posDef {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    ∃ c > 0, ∀ x : ι → H, c * ∑ i, ‖x i‖ ^ 2 ≤ kroneckerQuadForm M x := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' hne hM.isHermitian.eigenvalues, ?_, fun x ↦ ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff]
      exact fun k _ ↦ hM.eigenvalues_pos k
    · obtain ⟨hquad, hnorm⟩ := kroneckerQuadForm_spectral hM.isHermitian x
      rw [hquad, ← hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ k)) (sq_nonneg _)
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hempty : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [kroneckerQuadForm_def, hempty]

/-- For a positive definite matrix `M`, `kroneckerQuadForm M x = 0` if and only if `x = 0`. -/
theorem kroneckerQuadForm_eq_zero_iff_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → H) :
    kroneckerQuadForm M x = 0 ↔ x = 0 := by
  constructor
  · intro hzero
    obtain ⟨c, hc, hle⟩ := exists_pos_mul_sum_norm_sq_le_kroneckerQuadForm_of_posDef (H := H) hM
    have hsum_nonpos : ∑ i, ‖x i‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ((hle x).trans_eq hzero) hc
    have hsum_zero : ∑ i, ‖x i‖ ^ 2 = 0 :=
      le_antisymm hsum_nonpos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_zero
    ext i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum_zero i (Finset.mem_univ i)))
  · rintro rfl
    exact kroneckerQuadForm_zero_vec M

/-- Strict positivity of `kroneckerQuadForm M x` for a positive definite matrix `M` and `x ≠ 0`. -/
theorem kroneckerQuadForm_pos_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : ι → H}
    (hx : x ≠ 0) :
    0 < kroneckerQuadForm M x :=
  lt_of_le_of_ne (kroneckerQuadForm_nonneg_of_posSemidef hM.posSemidef x)
    (Ne.symm (mt (kroneckerQuadForm_eq_zero_iff_of_posDef hM x).mp hx))

/-- Cauchy–Schwarz inequality for the positive semidefinite Kronecker bilinear form:
`(∑ i, ⟪(M ⊗ Id_H) x i, y i⟫_ℝ)^2 ≤ kroneckerQuadForm M x * kroneckerQuadForm M y`. -/
theorem sum_inner_kroneckerAct_sq_le_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (x y : ι → H) :
    (∑ i, ⟪kroneckerAct M x i, y i⟫_ℝ) ^ 2 ≤
      kroneckerQuadForm M x * kroneckerQuadForm M y := by
  have hsymm : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hquad : ∀ t : ℝ,
      0 ≤ kroneckerQuadForm M x * (t * t) +
        (2 * ∑ i, ⟪kroneckerAct M x i, y i⟫_ℝ) * t + kroneckerQuadForm M y := by
    intro t
    have hnn := kroneckerQuadForm_nonneg_of_posSemidef hM (t • x + y)
    rw [kroneckerQuadForm_add_of_symm hsymm, kroneckerQuadForm_smul_vec] at hnn
    have hcross : ∑ i, ⟪kroneckerAct M (t • x) i, y i⟫_ℝ =
        t * ∑ i, ⟪kroneckerAct M x i, y i⟫_ℝ := by
      simp only [kroneckerAct_smul, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]
    rw [hcross] at hnn
    linarith [sq t]
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  linarith

end InnerProductSpace

/-! ### Coordinatewise Weak Convergence on `PiLp` -/

section WeakConvergence

/-- A filter converges weakly in a finite `PiLp` product `PiLp p (fun _ : ι ↦ H)` if and only if
each coordinate converges weakly in `H`. -/
theorem tendsto_toWeakSpace_piLp_iff {ι α : Type*} [Finite ι] {p : ENNReal} {H : Type*}
    [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    {l : Filter α} {x : α → PiLp p (fun _ : ι ↦ H)} {y : PiLp p (fun _ : ι ↦ H)} :
    Tendsto (fun k ↦ toWeakSpace ℝ (PiLp p (fun _ : ι ↦ H)) (x k)) l
        (𝓝 (toWeakSpace ℝ (PiLp p (fun _ : ι ↦ H)) y)) ↔
      ∀ i, Tendsto (fun k ↦ toWeakSpace ℝ H (x k i)) l (𝓝 (toWeakSpace ℝ H (y i))) := by
  have := Fintype.ofFinite ι
  constructor
  · intro hx i
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx ⊢
    intro g
    let φ : StrongDual ℝ (PiLp p (fun _ : ι ↦ H)) :=
      g.comp ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (PiLp.continuousLinearEquiv p ℝ (fun _ : ι ↦ H)).toContinuousLinearMap)
    exact hx φ
  · intro hcoord
    classical
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    let incl : ι → H →L[ℝ] PiLp p (fun _ : ι ↦ H) := fun i ↦
      (PiLp.continuousLinearEquiv p ℝ (fun _ : ι ↦ H)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ (fun _ : ι ↦ H) i)
    have hdecomp : ∀ z : PiLp p (fun _ : ι ↦ H), f z = ∑ i, (f.comp (incl i)) (z i) := by
      intro z
      have hz : z = ∑ i, incl i (z i) := by ext j; simp [incl, Pi.single_apply]
      conv_lhs => rw [hz]
      simp [map_sum]
    simp_rw [hdecomp]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hcoord i)) (f.comp (incl i))

/-- The Kronecker action `kroneckerActLp M` preserves weak convergence on `PiLp 2`. -/
theorem tendsto_toWeakSpace_kroneckerActLp {ι κ α H : Type*} [Finite ι] [Fintype κ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (M : Matrix ι κ ℝ)
    {l : Filter α} {x : α → PiLp 2 (fun _ : κ ↦ H)} {y : PiLp 2 (fun _ : κ ↦ H)}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : κ ↦ H)) (x k)) l
      (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : κ ↦ H)) y))) :
    Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : ι ↦ H)) (kroneckerActLp M (x k))) l
      (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : ι ↦ H)) (kroneckerActLp M y))) := by
  have := Fintype.ofFinite ι
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx ⊢
  intro f
  simpa only [ContinuousLinearMap.comp_apply, kroneckerActCLM_apply] using
    hx (f.comp (kroneckerActCLM M))

end WeakConvergence

/-! ### Diagonal Product Operators: Weighted Lipschitz and Cocoercivity Bounds -/

section ProductOperators

variable {ι H : Type*}

/-- Coordinatewise diagonal product operator $\mathbf{F}(\mathbf{x})_i = F_i(x_i)$ on the
$\ell^2$-product space `PiLp 2 (fun _ : ι ↦ H)`. -/
def prodFun (F : ι → H → H) (x : PiLp 2 (fun _ : ι ↦ H)) : PiLp 2 (fun _ : ι ↦ H) :=
  WithLp.toLp 2 fun i ↦ F i (x i)

/-- Definitional unfolding of `MonotoneOperator.prodFun`. -/
theorem prodFun_def (F : ι → H → H) (x : PiLp 2 (fun _ : ι ↦ H)) :
    prodFun F x = WithLp.toLp 2 fun i ↦ F i (x i) :=
  rfl

/-- Coordinatewise evaluation of `MonotoneOperator.prodFun`. -/
@[simp, grind =]
theorem prodFun_apply (F : ι → H → H) (x : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    prodFun F x i = F i (x i) :=
  rfl

/-- Squared diagonal-weighted Lipschitz bound on a finite $\ell^2$-product Hilbert space:
if each $C_i : H \to H$ is $L_i$-Lipschitz ($L_i \ge 0$), then
$\|\mathbf{C}(\mathbf{x}) - \mathbf{C}(\mathbf{y})\|^2 \le
\langle (\mathrm{diag}(L_i^2) \otimes \mathrm{Id})(\mathbf{x} - \mathbf{y}),
\mathbf{x} - \mathbf{y}\rangle$. -/
theorem norm_sq_prodFun_sub_le_kroneckerQuadForm [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : ι → H → H} {L : ι → ℝ}
    (hL : ∀ i, ∀ a b : H, ‖C i a - C i b‖ ≤ L i * ‖a - b‖)
    (x y : PiLp 2 (fun _ : ι ↦ H)) :
    ‖prodFun C x - prodFun C y‖ ^ 2 ≤
      kroneckerQuadForm (Matrix.diagonal fun i ↦ (L i) ^ 2) (WithLp.ofLp (x - y)) := by
  rw [PiLp.norm_sq_eq_of_L2, kroneckerQuadForm_diagonal]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hci : ‖C i (x i) - C i (y i)‖ ≤ L i * ‖x i - y i‖ := hL i (x i) (y i)
  have hsq : ‖C i (x i) - C i (y i)‖ ^ 2 ≤ (L i * ‖x i - y i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hci 2
  simpa only [PiLp.sub_apply, prodFun_apply, WithLp.ofLp_sub, Pi.sub_apply, mul_pow] using hsq

/-- Norm form of the diagonal-weighted Lipschitz bound on a finite $\ell^2$-product Hilbert space:
$\|\mathbf{C}(\mathbf{x}) - \mathbf{C}(\mathbf{y})\| \le
\sqrt{\langle (\mathrm{diag}(L_i^2) \otimes \mathrm{Id})(\mathbf{x} - \mathbf{y}),
\mathbf{x} - \mathbf{y}\rangle}$. -/
theorem norm_prodFun_sub_le_sqrt_kroneckerQuadForm [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : ι → H → H} {L : ι → ℝ}
    (hL : ∀ i, ∀ a b : H, ‖C i a - C i b‖ ≤ L i * ‖a - b‖)
    (x y : PiLp 2 (fun _ : ι ↦ H)) :
    ‖prodFun C x - prodFun C y‖ ≤
      Real.sqrt
        (kroneckerQuadForm (Matrix.diagonal fun i ↦ (L i) ^ 2) (WithLp.ofLp (x - y))) :=
  Real.le_sqrt_of_sq_le (norm_sq_prodFun_sub_le_kroneckerQuadForm hL x y)

/-- Diagonal-weighted cocoercivity on a finite $\ell^2$-product Hilbert space:
if each $B_i : H \to H$ is $\sigma_i$-cocoercive, then
$\langle (\mathrm{diag}(\sigma_i) \otimes \mathrm{Id})(\mathbf{B}(\mathbf{x}) -
\mathbf{B}(\mathbf{y})), \mathbf{B}(\mathbf{x}) - \mathbf{B}(\mathbf{y})\rangle \le
\langle \mathbf{B}(\mathbf{x}) - \mathbf{B}(\mathbf{y}), \mathbf{x} - \mathbf{y}\rangle$. -/
theorem kroneckerQuadForm_le_inner_prodFun_sub [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : ι → H → H} {σ : ι → ℝ} (hB : ∀ i, IsCocoercive (σ i) (B i))
    (x y : PiLp 2 (fun _ : ι ↦ H)) :
    kroneckerQuadForm (Matrix.diagonal σ) (WithLp.ofLp (prodFun B x - prodFun B y)) ≤
      ⟪prodFun B x - prodFun B y, x - y⟫_ℝ := by
  rw [kroneckerQuadForm_diagonal, PiLp.inner_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [PiLp.sub_apply, prodFun_apply, WithLp.ofLp_sub, Pi.sub_apply,
    real_inner_comm (x i - y i)] using hB i (x i) (y i)

end ProductOperators

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]

/-- Positive non-vacuity witness: on any nontrivial real inner product space `H`, the identity
Kronecker quadratic form on `Fin 2 → H` attains a strictly positive value. -/
theorem exists_kroneckerQuadForm_one_pos :
    ∃ x : Fin 2 → H, x ≠ 0 ∧ 0 < kroneckerQuadForm (1 : Matrix (Fin 2) (Fin 2) ℝ) x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hx : (fun _ : Fin 2 ↦ v) ≠ 0 := fun h ↦ hv (congr_fun h 0)
  exact ⟨fun _ ↦ v, hx, kroneckerQuadForm_pos_of_posDef Matrix.PosDef.one hx⟩

/-- Sharpness witness for `kroneckerQuadForm_nonneg_of_posSemidef`: on any nontrivial real inner
product space `H`, the symmetric off-diagonal `2 × 2` swap matrix is not positive semidefinite
and its Kronecker quadratic form attains a strictly negative value. -/
theorem exists_not_posSemidef_kroneckerQuadForm_neg :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.IsHermitian ∧ ¬ M.PosSemidef ∧
      ∃ x : Fin 2 → H, kroneckerQuadForm M x < 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x : Fin 2 → H := fun i ↦ if i = 0 then v else -v
  have hneg : kroneckerQuadForm M x < 0 := by
    have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hcalc : kroneckerQuadForm M x = -(2 * ‖v‖ ^ 2) := by
      simp only [kroneckerQuadForm_def, kroneckerAct_apply, Fin.sum_univ_two, M, x,
        Matrix.of_apply, Fin.isValue]
      simp [inner_neg_left, inner_neg_right]
      ring
    linarith
  refine ⟨M, ?_, ?_, x, hneg⟩
  · ext i j; simp [M, Matrix.conjTranspose_apply, eq_comm]
  · exact fun hpsd ↦ not_lt_of_ge (kroneckerQuadForm_nonneg_of_posSemidef hpsd x) hneg

/-- Sharpness witness for `kroneckerQuadForm_pos_of_posDef`: a nonzero positive semidefinite
matrix can have a nontrivial vector in the nullspace of its Kronecker quadratic form. -/
theorem exists_posSemidef_nonzero_kroneckerQuadForm_zero :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → H),
      M.PosSemidef ∧ x ≠ 0 ∧ kroneckerQuadForm M x = 0 := by
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x : Fin 2 → H := fun i ↦ if i = 0 then 0 else v
  refine ⟨M, x, ?_, fun h ↦ hv (by simpa [x] using congr_fun h 1), ?_⟩
  · exact Matrix.PosSemidef.diagonal fun i ↦ by dsimp [d]; split_ifs <;> norm_num
  · simp [M, d, x, kroneckerQuadForm_diagonal]

end Witnesses

end MonotoneOperator
