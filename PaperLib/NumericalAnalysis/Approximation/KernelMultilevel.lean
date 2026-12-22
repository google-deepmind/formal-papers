/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kernel-Based Multilevel Approximation Operators and Representation Theory

Textbook foundations of kernel-based multilevel scattered-data approximation, following Kempf and
Wendland (*Numer. Math.* 154 (2023), 485–519) and Wendland (*Numer. Math.* 116 (2010), 493–517):

1. **Level-wise kernel Gramian, Lagrange/cardinal functions, and local approximation spaces**:
   kernel evaluation Gram matrices `gramMatrix`, Tikhonov-regularized Gram matrices
   `regularizedGramMatrix`, kernel evaluation vectors `kernelEvalVec`, interpolation and penalized
   least-squares weight vectors `interpCoeffVec` and `penalizedCoeffVec`, kernel trial basis
   functions `lagrangeFn`, local finite-dimensional kernel spaces `localApproxSpace`, span
   membership, the Kronecker-delta cardinal property for nonsingular Gramians, and a sharpness
   counterexample showing failure of the cardinal property under positive regularization.
2. **Single-level interpolants, combined multilevel operators, and the Kempf–Wendland
   representation theorem**: single-level operators `levelInterp`, transition path products
   `pathCoeff`, combined multilevel operators `combinedOp` indexed by ordered level subsets
   `u : Finset ℕ`, compositional identity under appending a strictly larger level, the recursive
   multilevel residual expansion `multilevelResidual`, the alternating-sign closed form
   `multilevelApprox`, the Kempf–Wendland representation theorem
   `multilevelResidual_eq_multilevelApprox`, and membership in the joint multilevel kernel space.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `KernelMultilevel.gramMatrix`, `KernelMultilevel.regularizedGramMatrix`,
  `KernelMultilevel.kernelEvalVec`, `KernelMultilevel.interpCoeffVec`,
  `KernelMultilevel.penalizedCoeffVec`, `KernelMultilevel.lagrangeFn`,
  `KernelMultilevel.localApproxSpace`: level-wise kernel Gramian, coefficient vectors, basis
  functions, and local approximation subspaces.
* `KernelMultilevel.levelInterp`, `KernelMultilevel.pathCoeff`, `KernelMultilevel.combinedOp`,
  `KernelMultilevel.multilevelResidual`, `KernelMultilevel.multilevelApprox`: single-level
  operators, combined multilevel operators over ordered level subsets, recursive multilevel
  residual interpolants, and alternating-sign approximations.

## Main results

* `KernelMultilevel.lagrangeFn_mem_localApproxSpace`,
  `KernelMultilevel.lagrangeFn_interp_apply_node_of_isUnit`,
  `KernelMultilevel.lagrangeFn_interp_apply_node`,
  `KernelMultilevel.not_lagrange_cardinal_of_penalized`: local space membership, cardinal
  Kronecker-delta property, and penalized least-squares sharpness counterexample.
* `KernelMultilevel.levelInterp_apply_node_of_cardinal`,
  `KernelMultilevel.combinedOp_singleton`, `KernelMultilevel.combinedOp_insert_of_lt`,
  `KernelMultilevel.combinedOp_insert_max`: single-level nodal reproduction and compositional
  identities for combined operators.
* `KernelMultilevel.multilevelResidual_eq_multilevelApprox`,
  `KernelMultilevel.combinedOp_mem_localApproxSpace`,
  `KernelMultilevel.multilevelApprox_mem_iSup`: Kempf–Wendland alternating-sum representation
  theorem and multilevel subspace membership.

## References

* K. Kempf and H. Wendland, *Numer. Math.* 154 (2023), 485–519.
* H. Wendland, *Numer. Math.* 116 (2010), 493–517.
* Markus Büttner, Rüdiger Kempf, Holger Wendland, *Numerical Aspects of the Tensor Product
  Multilevel Method for High-dimensional, Kernel-based Reconstruction on Sparse Grids*,
  arXiv:2502.03881 (2025) (source licensed under CC BY 4.0).

## Tags

kernel approximation, multilevel interpolation, Gram matrix, Lagrange basis,
Kempf–Wendland representation
-/

public section

namespace KernelMultilevel

open scoped Matrix

/-! ### 1. Level-Wise Kernel Gramian, Lagrange Functions, and Local Approximation Spaces -/

section LevelGramian

variable {Ω : Type*} {N : ℕ}

/-- Level-wise kernel Gram matrix `(Φ (x k) (x m))_{k, m}` evaluated at `N` sites `x`. -/
@[expose] def gramMatrix (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k m ↦ Φ (x k) (x m)

/-- Definitional unfolding of `KernelMultilevel.gramMatrix`. -/
theorem gramMatrix_def (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) :
    gramMatrix Φ x = Matrix.of fun k m ↦ Φ (x k) (x m) := rfl

/-- Entrywise evaluation of `KernelMultilevel.gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (k m : Fin N) :
    gramMatrix Φ x k m = Φ (x k) (x m) := rfl

/-- Symmetry of `gramMatrix Φ x` when the kernel `Φ` is symmetric. -/
theorem gramMatrix_isSymm_of_symm (Φ : Ω → Ω → ℝ) (x : Fin N → Ω)
    (hΦ : ∀ u v, Φ u v = Φ v u) : Matrix.IsSymm (gramMatrix Φ x) := by
  ext k m
  simp [gramMatrix_apply, hΦ]

/-- Entrywise evaluation of `gramMatrix` for a translation-invariant kernel `Φ(u, v) = Φ₀(u - v)`
on an additive commutative group. -/
theorem gramMatrix_sub {G : Type*} [AddCommGroup G] (Φ₀ : G → ℝ) (x : Fin N → G)
    (k m : Fin N) :
    gramMatrix (fun u v ↦ Φ₀ (u - v)) x k m = Φ₀ (x k - x m) := rfl

/-- Tikhonov-regularized kernel Gram matrix `M + reg • I`. -/
@[expose] def regularizedGramMatrix (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (reg : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  gramMatrix Φ x + reg • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Definitional unfolding of `KernelMultilevel.regularizedGramMatrix`. -/
theorem regularizedGramMatrix_def (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (reg : ℝ) :
    regularizedGramMatrix Φ x reg =
      gramMatrix Φ x + reg • (1 : Matrix (Fin N) (Fin N) ℝ) := rfl

/-- Entrywise evaluation of `KernelMultilevel.regularizedGramMatrix`. -/
@[simp, grind =]
theorem regularizedGramMatrix_apply (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (reg : ℝ) (k m : Fin N) :
    regularizedGramMatrix Φ x reg k m = Φ (x k) (x m) + if k = m then reg else 0 := by
  simp [regularizedGramMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]

/-- Zero regularization recovers the unregularized kernel Gram matrix. -/
@[simp, grind =]
theorem regularizedGramMatrix_zero (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) :
    regularizedGramMatrix Φ x 0 = gramMatrix Φ x := by
  simp [regularizedGramMatrix_def]

/-- Kernel evaluation vector `r(z) = (Φ z (x k))_k` at an evaluation point `z : Ω`. -/
@[expose] def kernelEvalVec (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (z : Ω) : Fin N → ℝ :=
  fun k ↦ Φ z (x k)

/-- Definitional unfolding of `KernelMultilevel.kernelEvalVec`. -/
theorem kernelEvalVec_def (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (z : Ω) :
    kernelEvalVec Φ x z = fun k ↦ Φ z (x k) := rfl

/-- Coordinate evaluation of `KernelMultilevel.kernelEvalVec`. -/
@[simp, grind =]
theorem kernelEvalVec_apply (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (z : Ω) (k : Fin N) :
    kernelEvalVec Φ x z k = Φ z (x k) := rfl

/-- Interpolation weight vector `α_k = M⁻¹ e_k` for the `k`-th cardinal basis function. -/
@[expose] noncomputable def interpCoeffVec (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (k : Fin N) :
    Fin N → ℝ :=
  (gramMatrix Φ x)⁻¹ *ᵥ Pi.single k 1

/-- Definitional unfolding of `KernelMultilevel.interpCoeffVec`. -/
theorem interpCoeffVec_def (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (k : Fin N) :
    interpCoeffVec Φ x k = (gramMatrix Φ x)⁻¹ *ᵥ Pi.single k 1 := rfl

/-- Penalized least-squares weight vector `α_k = (M + reg • I)⁻¹ e_k`. -/
@[expose] noncomputable def penalizedCoeffVec (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (reg : ℝ)
    (k : Fin N) : Fin N → ℝ :=
  (regularizedGramMatrix Φ x reg)⁻¹ *ᵥ Pi.single k 1

/-- Definitional unfolding of `KernelMultilevel.penalizedCoeffVec`. -/
theorem penalizedCoeffVec_def (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (reg : ℝ) (k : Fin N) :
    penalizedCoeffVec Φ x reg k = (regularizedGramMatrix Φ x reg)⁻¹ *ᵥ Pi.single k 1 := rfl

/-- Zero regularization reduces `penalizedCoeffVec` to `interpCoeffVec`. -/
@[simp, grind =]
theorem penalizedCoeffVec_zero (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (k : Fin N) :
    penalizedCoeffVec Φ x 0 k = interpCoeffVec Φ x k := by
  simp [penalizedCoeffVec_def, interpCoeffVec_def]

/-- Kernel trial basis function `χ_k(z) = α_k ⬝ᵥ r(z)` with coefficient rows `α`. -/
@[expose] def lagrangeFn (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (α : Fin N → Fin N → ℝ) (k : Fin N)
    (z : Ω) : ℝ :=
  α k ⬝ᵥ kernelEvalVec Φ x z

/-- Definitional unfolding of `KernelMultilevel.lagrangeFn`. -/
theorem lagrangeFn_def (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (α : Fin N → Fin N → ℝ) (k : Fin N) :
    lagrangeFn Φ x α k = fun z ↦ α k ⬝ᵥ kernelEvalVec Φ x z := rfl

/-- Pointwise evaluation of `KernelMultilevel.lagrangeFn`. -/
@[simp, grind =]
theorem lagrangeFn_apply (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (α : Fin N → Fin N → ℝ) (k : Fin N)
    (z : Ω) :
    lagrangeFn Φ x α k z = α k ⬝ᵥ kernelEvalVec Φ x z := rfl

/-- Local kernel approximation space `span { z ↦ Φ z (x k) | k : Fin N }`. -/
@[expose] def localApproxSpace (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin N ↦ fun z ↦ Φ z (x k))

/-- Definitional unfolding of `KernelMultilevel.localApproxSpace`. -/
theorem localApproxSpace_def (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) :
    localApproxSpace Φ x = Submodule.span ℝ (Set.range fun k : Fin N ↦ fun z ↦ Φ z (x k)) := rfl

/-- Each kernel section `z ↦ Φ z (x k)` belongs to `localApproxSpace Φ x`. -/
theorem kernelSection_mem_localApproxSpace (Φ : Ω → Ω → ℝ) (x : Fin N → Ω) (k : Fin N) :
    (fun z ↦ Φ z (x k)) ∈ localApproxSpace Φ x :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Every kernel trial function `lagrangeFn Φ x α k` belongs to `localApproxSpace Φ x`. -/
theorem lagrangeFn_mem_localApproxSpace (Φ : Ω → Ω → ℝ) (x : Fin N → Ω)
    (α : Fin N → Fin N → ℝ) (k : Fin N) :
    lagrangeFn Φ x α k ∈ localApproxSpace Φ x := by
  have hfun : lagrangeFn Φ x α k = ∑ m : Fin N, α k m • (fun z ↦ Φ z (x m)) := by
    ext z
    simp [lagrangeFn_apply, dotProduct, kernelEvalVec_apply]
  rw [hfun]
  exact Submodule.sum_mem _ fun m _ ↦
    Submodule.smul_mem _ (α k m) (kernelSection_mem_localApproxSpace Φ x m)

/-- Cardinal (Kronecker-delta) property of `lagrangeFn Φ x (interpCoeffVec Φ x)` whenever the
Gram matrix `gramMatrix Φ x` is nonsingular. Symmetry of `Φ` is not required. -/
theorem lagrangeFn_interp_apply_node_of_isUnit (Φ : Ω → Ω → ℝ) (x : Fin N → Ω)
    (hM : IsUnit (gramMatrix Φ x)) (k m : Fin N) :
    lagrangeFn Φ x (interpCoeffVec Φ x) k (x m) = if k = m then 1 else 0 := by
  have hinv : gramMatrix Φ x * (gramMatrix Φ x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (A := gramMatrix Φ x)
      ((Matrix.isUnit_iff_isUnit_det (gramMatrix Φ x)).mp hM)
  have hrow : kernelEvalVec Φ x (x m) = gramMatrix Φ x m := by
    ext j
    rfl
  rw [lagrangeFn_apply, interpCoeffVec_def, hrow, dotProduct_comm]
  have hmul :
      gramMatrix Φ x m ⬝ᵥ ((gramMatrix Φ x)⁻¹ *ᵥ Pi.single k 1) =
        (gramMatrix Φ x *ᵥ ((gramMatrix Φ x)⁻¹ *ᵥ Pi.single k 1)) m := rfl
  rw [hmul, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Pi.single_apply]
  by_cases h : k = m <;> simp [h, eq_comm]

/-- Cardinal (Kronecker-delta) property of `lagrangeFn Φ x (interpCoeffVec Φ x)` when the
kernel `Φ` is symmetric and the Gram matrix `gramMatrix Φ x` is nonsingular. See
`lagrangeFn_interp_apply_node_of_isUnit` for the version without the symmetry hypothesis. -/
theorem lagrangeFn_interp_apply_node (Φ : Ω → Ω → ℝ) (x : Fin N → Ω)
    (hΦ : ∀ u v, Φ u v = Φ v u) (hM : IsUnit (gramMatrix Φ x)) (k m : Fin N) :
    lagrangeFn Φ x (interpCoeffVec Φ x) k (x m) = if k = m then 1 else 0 :=
  (fun _ ↦ lagrangeFn_interp_apply_node_of_isUnit Φ x hM k m) hΦ

/-- Sharpness counterexample showing that penalized least-squares basis functions (`reg = 1` on
`Fin 1` with constant unit kernel) violate the Kronecker-delta cardinal condition:
`χ₀(x₀) = 1 / 2 ≠ 1`. -/
theorem not_lagrange_cardinal_of_penalized :
    let Φ : PUnit → PUnit → ℝ := fun _ _ ↦ 1
    let x : Fin 1 → PUnit := fun _ ↦ PUnit.unit
    lagrangeFn Φ x (penalizedCoeffVec Φ x 1) 0 (x 0) = 1 / 2 ∧
      lagrangeFn Φ x (penalizedCoeffVec Φ x 1) 0 (x 0) ≠ if (0 : Fin 1) = 0 then 1 else 0 := by
  intro Φ x
  let A : Matrix (Fin 1) (Fin 1) ℝ := regularizedGramMatrix Φ x 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, B, Φ, x, Matrix.mul_apply]
    norm_num
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  have hval : lagrangeFn Φ x (penalizedCoeffVec Φ x 1) 0 (x 0) = 1 / 2 := by
    change (A⁻¹ *ᵥ Pi.single 0 1) ⬝ᵥ kernelEvalVec Φ x (x 0) = 1 / 2
    rw [hinv]
    simp [B, Φ, x, dotProduct, Matrix.mulVec]
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num

end LevelGramian

/-! ### 2. Single-Level Interpolants, Combined Operators, and Kempf–Wendland Representation -/

section MultilevelOperators

variable {Ω : Type*}

/-- Single-level interpolation or quasi-interpolation operator
`s_i(f)(z) = ∑ k, f(x_{i,k}) * χ_{i,k}(z)`. -/
@[expose] def levelInterp (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ℕ) (f : Ω → ℝ) (z : Ω) : ℝ :=
  ∑ k : Fin (N i), f (x i k) * χ i k z

/-- Definitional unfolding of `KernelMultilevel.levelInterp`. -/
theorem levelInterp_def (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ℕ) (f : Ω → ℝ) :
    levelInterp N x χ i f = fun z ↦ ∑ k : Fin (N i), f (x i k) * χ i k z := rfl

/-- Pointwise evaluation of `KernelMultilevel.levelInterp`. -/
@[simp, grind =]
theorem levelInterp_apply (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ℕ) (f : Ω → ℝ) (z : Ω) :
    levelInterp N x χ i f z = ∑ k : Fin (N i), f (x i k) * χ i k z := rfl

/-- `levelInterp` vanishes on the zero function. -/
@[simp, grind =]
theorem levelInterp_zero (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ℕ) :
    levelInterp N x χ i 0 = 0 := by
  ext z
  simp [levelInterp_apply]

/-- Additivity of `levelInterp` in the target function `f`. -/
theorem levelInterp_add (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ℕ) (f g : Ω → ℝ) :
    levelInterp N x χ i (f + g) = levelInterp N x χ i f + levelInterp N x χ i g := by
  ext z
  simp [levelInterp_apply, add_mul, Finset.sum_add_distrib]

/-- Subtraction equivariance of `levelInterp` in the target function `f`. -/
theorem levelInterp_sub (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ℕ) (f g : Ω → ℝ) :
    levelInterp N x χ i (fun z ↦ f z - g z) =
      fun z ↦ levelInterp N x χ i f z - levelInterp N x χ i g z := by
  ext z
  simp [levelInterp_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `levelInterp` in the target function `f`. -/
theorem levelInterp_smul (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ℕ) (c : ℝ) (f : Ω → ℝ) :
    levelInterp N x χ i (c • f) = c • levelInterp N x χ i f := by
  ext z
  simp [levelInterp_apply, mul_assoc, Finset.mul_sum]

/-- Finite-sum linearity of `levelInterp` in the target function. -/
theorem levelInterp_sum {ι : Type*} (S : Finset ι) (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (i : ℕ) (F : ι → Ω → ℝ) (z : Ω) :
    levelInterp N x χ i (fun w ↦ ∑ u ∈ S, F u w) z =
      ∑ u ∈ S, levelInterp N x χ i (F u) z := by
  simp only [levelInterp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Exact nodal interpolation when the level-`i` basis functions satisfy the cardinal
Kronecker-delta condition. -/
theorem levelInterp_apply_node_of_cardinal (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (i : ℕ)
    (hcard : ∀ k m : Fin (N i), χ i k (x i m) = if k = m then 1 else 0)
    (f : Ω → ℝ) (m : Fin (N i)) :
    levelInterp N x χ i f (x i m) = f (x i m) := by
  simp [levelInterp_apply, hcard]

/-- Membership of `levelInterp N x χ i f` in `localApproxSpace (Φ i) (x i)` when each basis
function `χ i k` lies in `localApproxSpace (Φ i) (x i)`. -/
theorem levelInterp_mem_localApproxSpace (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ) (i : ℕ)
    (hχ : ∀ k : Fin (N i), χ i k ∈ localApproxSpace (Φ i) (x i)) (f : Ω → ℝ) :
    levelInterp N x χ i f ∈ localApproxSpace (Φ i) (x i) := by
  have hfun : levelInterp N x χ i f = ∑ k : Fin (N i), f (x i k) • χ i k := by
    ext z
    simp [levelInterp_apply]
  rw [hfun]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (f (x i k)) (hχ k)

/-- Transition path weight `∏_{m=0}^{|u|-2} χ_{i_{m+1}, k_m}(x_{i_{m+2}, k_{m+1}})` along the
sorted elements of a finite level subset `u : Finset ℕ`. -/
@[expose] def pathCoeff {N : ℕ → ℕ} (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (u : Finset ℕ) (k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r))) : ℝ :=
  ∏ m : Fin (u.card - 1),
    χ (u.orderEmbOfFin rfl ⟨m.val, by omega⟩) (k ⟨m.val, by omega⟩)
      (x (u.orderEmbOfFin rfl ⟨m.val + 1, by omega⟩) (k ⟨m.val + 1, by omega⟩))

/-- Definitional unfolding of `KernelMultilevel.pathCoeff`. -/
theorem pathCoeff_def {N : ℕ → ℕ} (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (u : Finset ℕ) (k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r))) :
    pathCoeff x χ u k =
      ∏ m : Fin (u.card - 1),
        χ (u.orderEmbOfFin rfl ⟨m.val, by omega⟩) (k ⟨m.val, by omega⟩)
          (x (u.orderEmbOfFin rfl ⟨m.val + 1, by omega⟩) (k ⟨m.val + 1, by omega⟩)) := rfl

/-- On a singleton level set `{i}`, `pathCoeff` equals `1`. -/
@[simp, grind =]
theorem pathCoeff_singleton {N : ℕ → ℕ} (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ℕ) (k : (r : Fin ({i} : Finset ℕ).card) →
      Fin (N (({i} : Finset ℕ).orderEmbOfFin rfl r))) :
    pathCoeff x χ {i} k = 1 := by
  simp [pathCoeff_def]

/-- Combined multilevel operator `s_u(f)(z)` associated with a finite level subset `u : Finset ℕ`,
evaluating to `0` when `u` is empty and to the sequential composition `s_{i_p} ∘ ⋯ ∘ s_{i_1}`
when `u = {i_1 < ⋯ < i_p}`. -/
@[expose] def combinedOp (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (u : Finset ℕ) (f : Ω → ℝ) (z : Ω) : ℝ :=
  if hu : u.Nonempty then
    ∑ k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)),
      pathCoeff x χ u k *
        f (x (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) (k ⟨0, hu.card_pos⟩)) *
        χ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)
          (k ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩) z
  else 0

/-- Definitional unfolding of `KernelMultilevel.combinedOp`. -/
theorem combinedOp_def (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (u : Finset ℕ) (f : Ω → ℝ) :
    combinedOp N x χ u f = fun z ↦
      if hu : u.Nonempty then
        ∑ k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)),
          pathCoeff x χ u k *
            f (x (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) (k ⟨0, hu.card_pos⟩)) *
            χ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)
              (k ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩) z
      else 0 := rfl

/-- On the empty level set, `combinedOp` vanishes identically. -/
@[simp, grind =]
theorem combinedOp_empty (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (f : Ω → ℝ) :
    combinedOp N x χ ∅ f = 0 := by
  ext z
  simp [combinedOp_def]

/-- Sequential chain sum along an arbitrary level sequence `g : Fin p → ℕ` (`0 < p`). -/
private def chainSum (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ)
    (p : ℕ) (hp : 0 < p) (g : Fin p → ℕ) (f : Ω → ℝ) (z : Ω) : ℝ :=
  ∑ k : (r : Fin p) → Fin (N (g r)),
    (∏ m : Fin (p - 1),
      χ (g ⟨m.val, by omega⟩) (k ⟨m.val, by omega⟩)
        (x (g ⟨m.val + 1, by omega⟩) (k ⟨m.val + 1, by omega⟩))) *
      f (x (g ⟨0, hp⟩) (k ⟨0, hp⟩)) *
      χ (g ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) (k ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩) z

private theorem fin_cast_app {α : Sort*} (N : ℕ → ℕ) (F : ∀ i, Fin (N i) → α)
    {i j : ℕ} (hij : i = j) (a : Fin (N i)) :
    F j (Fin.cast (congrArg N hij) a) = F i a := by
  subst hij
  rfl

private theorem combinedOp_eq_chainSum (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) {u : Finset ℕ} (hu : u.Nonempty)
    {p : ℕ} (hp_eq : u.card = p) {g : Fin p → ℕ}
    (hg : ∀ r : Fin p, u.orderEmbOfFin hp_eq r = g r) (f : Ω → ℝ) (z : Ω) :
    combinedOp N x χ u f z = chainSum N x χ p (hp_eq ▸ hu.card_pos) g f z := by
  subst hp_eq
  dsimp only [combinedOp, pathCoeff, chainSum]
  rw [dite_eq_left_of_eq_true (eq_true hu)]
  let e : ((r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r))) ≃
      ((r : Fin u.card) → Fin (N (g r))) :=
    Equiv.piCongrRight fun r ↦
      { toFun := Fin.cast (congrArg N (hg r))
        invFun := Fin.cast (congrArg N (hg r).symm)
        left_inv := fun a ↦ by ext; rfl
        right_inv := fun a ↦ by ext; rfl }
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  have hx_eq : ∀ r : Fin u.card, x (g r) (e k r) = x (u.orderEmbOfFin rfl r) (k r) :=
    fun r ↦ fin_cast_app N x (hg r) (k r)
  have hχ_eq : ∀ (r : Fin u.card) (w : Ω),
      χ (g r) (e k r) w = χ (u.orderEmbOfFin rfl r) (k r) w :=
    fun r w ↦ fin_cast_app N (fun i a ↦ χ i a w) (hg r) (k r)
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hx_eq ⟨j.val + 1, by omega⟩, hχ_eq ⟨j.val, by omega⟩]
    · rw [hx_eq ⟨0, hu.card_pos⟩]
  · exact (hχ_eq ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩ z).symm

private theorem chainSum_const_one (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (i : ℕ) (f : Ω → ℝ) (z : Ω) :
    chainSum N x χ 1 Nat.zero_lt_one (fun _ : Fin 1 ↦ i) f z = levelInterp N x χ i f z := by
  rw [chainSum, levelInterp_apply]
  refine Fintype.sum_equiv (Equiv.piUnique fun _ : Fin 1 ↦ Fin (N i)) _ _ fun k ↦ ?_
  simp

private theorem chainSum_snoc (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (p : ℕ) (hp : 0 < p) (g : Fin p → ℕ) (m : ℕ)
    (f : Ω → ℝ) (z : Ω) :
    chainSum N x χ (p + 1) (Nat.succ_pos p)
        (Fin.snoc (α := fun _ : Fin (p + 1) ↦ ℕ) g m) f z =
      levelInterp N x χ m (chainSum N x χ p hp g f) z := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  let g' : Fin (q + 2) → ℕ := Fin.snoc (α := fun _ : Fin (q + 2) ↦ ℕ) g m
  let α : Fin (q + 2) → Type := fun r ↦ Fin (N (g' r))
  have hg'_cast : ∀ r : Fin (q + 1), g r = g' r.castSucc := fun r ↦
    (Fin.snoc_castSucc (α := fun _ : Fin (q + 2) ↦ ℕ) m g r).symm
  have hg'_last : m = g' (Fin.last (q + 1)) :=
    (Fin.snoc_last (α := fun _ : Fin (q + 2) ↦ ℕ) m g).symm
  -- Step 1: split `(Fin (q + 2) → α r)` into prefix multi-indices and terminal index `km`.
  let e : ((r : Fin (q + 1)) → Fin (N (g r))) × Fin (N m) ≃ ((r : Fin (q + 2)) → α r) :=
    { toFun := fun ⟨k, km⟩ ↦
        Fin.snoc (α := α)
          (fun r ↦ Fin.cast (congrArg N (hg'_cast r)) (k r))
          (Fin.cast (congrArg N hg'_last) km)
      invFun := fun k' ↦
        ⟨fun r ↦ Fin.cast (congrArg N (hg'_cast r).symm) (k' r.castSucc),
          Fin.cast (congrArg N hg'_last.symm) (k' (Fin.last (q + 1)))⟩
      left_inv := fun ⟨k, km⟩ ↦ by
        ext r
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun k' ↦ by
        ext r
        refine Fin.lastCases ?_ ?_ r
        · simp [Fin.snoc_last]
        · intro j
          simp [Fin.snoc_castSucc] }
  have he_cast_x : ∀ (k : (r : Fin (q + 1)) → Fin (N (g r))) (km : Fin (N m))
      (r : Fin (q + 1)), x (g' r.castSucc) (e ⟨k, km⟩ r.castSucc) = x (g r) (k r) := by
    intro k km r
    simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc (α := α)]
    exact fin_cast_app N x (hg'_cast r) (k r)
  have he_cast_χ : ∀ (k : (r : Fin (q + 1)) → Fin (N (g r))) (km : Fin (N m))
      (r : Fin (q + 1)) (w : Ω),
      χ (g' r.castSucc) (e ⟨k, km⟩ r.castSucc) w = χ (g r) (k r) w := by
    intro k km r w
    simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc (α := α)]
    exact fin_cast_app N (fun i a ↦ χ i a w) (hg'_cast r) (k r)
  have he_last_x : ∀ (k : (r : Fin (q + 1)) → Fin (N (g r))) (km : Fin (N m)),
      x (g' (Fin.last (q + 1))) (e ⟨k, km⟩ (Fin.last (q + 1))) = x m km := by
    intro k km
    simp only [e, Equiv.coe_fn_mk, Fin.snoc_last (α := α)]
    exact fin_cast_app N x hg'_last km
  have he_last_χ : ∀ (k : (r : Fin (q + 1)) → Fin (N (g r))) (km : Fin (N m)) (w : Ω),
      χ (g' (Fin.last (q + 1))) (e ⟨k, km⟩ (Fin.last (q + 1))) w = χ m km w := by
    intro k km w
    simp only [e, Equiv.coe_fn_mk, Fin.snoc_last (α := α)]
    exact fin_cast_app N (fun i a ↦ χ i a w) hg'_last km
  -- Step 2: reindex the outer sum over `e` and pull `km` to the outside.
  conv_lhs =>
    dsimp only [chainSum]
    rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl, Fintype.sum_prod_type, Finset.sum_comm]
  rw [levelInterp_apply]
  refine Finset.sum_congr rfl fun km _ ↦ ?_
  dsimp only [chainSum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- Step 3: factor off the last transition weight `χ (g q) (k q) (x m km)` and match terms.
  have hprod :
      (∏ j : Fin (q + 1),
        χ (g' ⟨j.val, by omega⟩) (e ⟨k, km⟩ ⟨j.val, by omega⟩)
          (x (g' ⟨j.val + 1, by omega⟩) (e ⟨k, km⟩ ⟨j.val + 1, by omega⟩))) =
        (∏ j : Fin q,
          χ (g ⟨j.val, by omega⟩) (k ⟨j.val, by omega⟩)
            (x (g ⟨j.val + 1, by omega⟩) (k ⟨j.val + 1, by omega⟩))) *
          χ (g ⟨q, Nat.lt_succ_self q⟩) (k ⟨q, Nat.lt_succ_self q⟩) (x m km) := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hi0 : (⟨(j.castSucc : Fin (q + 1)).val, by omega⟩ : Fin (q + 2)) =
          (⟨j.val, by omega⟩ : Fin (q + 1)).castSucc := rfl
      have hi1 : (⟨(j.castSucc : Fin (q + 1)).val + 1, by omega⟩ : Fin (q + 2)) =
          (⟨j.val + 1, by omega⟩ : Fin (q + 1)).castSucc := rfl
      rw [hi0, hi1, he_cast_x, he_cast_χ]
    · have hlast_idx0 : (⟨(Fin.last q : Fin (q + 1)).val, by omega⟩ : Fin (q + 2)) =
          (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)).castSucc := rfl
      have hlast_idx1 : (⟨(Fin.last q : Fin (q + 1)).val + 1, by omega⟩ : Fin (q + 2)) =
          Fin.last (q + 1) := rfl
      rw [hlast_idx0, hlast_idx1, he_last_x, he_cast_χ]
  have hf0 :
      f (x (g' ⟨0, Nat.succ_pos (q + 1)⟩) (e ⟨k, km⟩ ⟨0, Nat.succ_pos (q + 1)⟩)) =
        f (x (g ⟨0, hp⟩) (k ⟨0, hp⟩)) := by
    have h0 : (⟨0, Nat.succ_pos (q + 1)⟩ : Fin (q + 2)) = (⟨0, hp⟩ : Fin (q + 1)).castSucc := rfl
    rw [h0, he_cast_x]
  have hχ_last :
      χ (g' ⟨q + 1, Nat.lt_succ_self (q + 1)⟩)
        (e ⟨k, km⟩ ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) z =
        χ m km z := by
    have hlast : (⟨q + 1, Nat.lt_succ_self (q + 1)⟩ : Fin (q + 2)) = Fin.last (q + 1) := rfl
    rw [hlast, he_last_χ]
  change (∏ j : Fin (q + 1),
      χ (g' ⟨j.val, by omega⟩) (e ⟨k, km⟩ ⟨j.val, by omega⟩)
        (x (g' ⟨j.val + 1, by omega⟩) (e ⟨k, km⟩ ⟨j.val + 1, by omega⟩))) *
    f (x (g' ⟨0, Nat.succ_pos (q + 1)⟩) (e ⟨k, km⟩ ⟨0, Nat.succ_pos (q + 1)⟩)) *
    χ (g' ⟨q + 1, Nat.lt_succ_self (q + 1)⟩)
      (e ⟨k, km⟩ ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) z = _
  rw [hprod, hf0, hχ_last]
  simp only [Nat.succ_sub_one]
  ring

/-- On a singleton level set `{i}`, `combinedOp N x χ {i} f = levelInterp N x χ i f`. -/
theorem combinedOp_singleton (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (i : ℕ) (f : Ω → ℝ) :
    combinedOp N x χ {i} f = levelInterp N x χ i f := by
  ext z
  have hne : ({i} : Finset ℕ).Nonempty := Finset.singleton_nonempty i
  have hg : ∀ r : Fin 1, ({i} : Finset ℕ).orderEmbOfFin (Finset.card_singleton i) r = i :=
    Finset.orderEmbOfFin_singleton i
  rw [combinedOp_eq_chainSum N x χ hne (Finset.card_singleton i) hg f z, chainSum_const_one]

/-- Compositional identity for appending a strictly larger level `m` to a nonempty level subset
`u : Finset ℕ`: `s_{u ∪ {m}}(f) = s_m(s_u(f))`. -/
theorem combinedOp_insert_of_lt (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) {u : Finset ℕ} (hu : u.Nonempty) {m : ℕ}
    (hlt : ∀ j ∈ u, j < m) (f : Ω → ℝ) :
    combinedOp N x χ (insert m u) f = levelInterp N x χ m (combinedOp N x χ u f) := by
  ext z
  have hm_not_mem : m ∉ u := fun hm ↦ Nat.lt_irrefl m (hlt m hm)
  have hcard : (insert m u).card = u.card + 1 := Finset.card_insert_of_notMem hm_not_mem
  have hne_ins : (insert m u).Nonempty := Finset.insert_nonempty m u
  let g : Fin (u.card + 1) → ℕ :=
    Fin.snoc (α := fun _ : Fin (u.card + 1) ↦ ℕ) (u.orderEmbOfFin rfl) m
  have hg_mem : ∀ r : Fin (u.card + 1), g r ∈ insert m u := by
    intro r
    refine Fin.lastCases ?_ ?_ r
    · simp [g]
    · intro j
      simp [g, Finset.orderEmbOfFin_mem]
  have hg_mono : StrictMono g := by
    intro a b
    revert b
    refine Fin.lastCases ?_ (fun ja ↦ ?_) a
    · intro b hab
      exact absurd hab (not_lt_of_ge (Fin.le_last b))
    · refine Fin.lastCases ?_ (fun jb ↦ ?_)
      · intro _
        simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
        exact hlt _ (Finset.orderEmbOfFin_mem u rfl ja)
      · intro hab
        simp only [g, Fin.snoc_castSucc]
        exact (u.orderEmbOfFin rfl).strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)
  have hg_eq : ∀ r : Fin (u.card + 1), (insert m u).orderEmbOfFin hcard r = g r := by
    have huniq := Finset.orderEmbOfFin_unique hcard hg_mem hg_mono
    intro r
    exact congrFun huniq.symm r
  rw [combinedOp_eq_chainSum N x χ hne_ins hcard hg_eq f z,
    chainSum_snoc N x χ u.card hu.card_pos (u.orderEmbOfFin rfl) m f z]
  congr 1
  ext w
  exact (combinedOp_eq_chainSum N x χ hu rfl (fun _ ↦ rfl) f w).symm

/-- Compositional identity for inserting level `L + 1` into any nonempty subset
`u ⊆ Finset.Icc 1 L` (`Kempf–Wendland`, *Numer. Math.* 154 (2023), Lemma 2.2). -/
theorem combinedOp_insert_max (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) {L : ℕ} {u : Finset ℕ} (hu : u.Nonempty)
    (hu_sub : u ⊆ Finset.Icc 1 L) (f : Ω → ℝ) :
    combinedOp N x χ (insert (L + 1) u) f = levelInterp N x χ (L + 1) (combinedOp N x χ u f) :=
  combinedOp_insert_of_lt N x χ hu
    (fun _ hj ↦ Nat.lt_succ_of_le (Finset.mem_Icc.mp (hu_sub hj)).2) f

/-! ### 3. Recursive Multilevel Residual Expansion and Kempf–Wendland Representation Theorem -/

/-- Recursive multilevel residual interpolant `f_L` defined by `f_0 = 0` and
`f_{L + 1} = f_L + s_{L + 1}(f - f_L)`. -/
@[expose] def multilevelResidual (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) : ℕ → (Ω → ℝ) → (Ω → ℝ)
  | 0, _ => 0
  | L + 1, f =>
    multilevelResidual N x χ L f +
      levelInterp N x χ (L + 1) (fun z ↦ f z - multilevelResidual N x χ L f z)

/-- Base case `L = 0` of `KernelMultilevel.multilevelResidual`. -/
@[simp, grind =]
theorem multilevelResidual_zero (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (f : Ω → ℝ) :
    multilevelResidual N x χ 0 f = 0 := rfl

/-- Recursive step `L + 1` of `KernelMultilevel.multilevelResidual`. -/
@[simp, grind =]
theorem multilevelResidual_succ (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (L : ℕ) (f : Ω → ℝ) :
    multilevelResidual N x χ (L + 1) f =
      multilevelResidual N x χ L f +
        levelInterp N x χ (L + 1) (fun z ↦ f z - multilevelResidual N x χ L f z) := rfl

/-- Closed-form alternating-sign multilevel approximation
`∑_{∅ ≠ u ⊆ {1, …, L}} (-1)^{|u| + 1} s_u(f)`. -/
@[expose] def multilevelApprox (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (L : ℕ) (f : Ω → ℝ) (z : Ω) : ℝ :=
  ∑ u ∈ (Finset.Icc 1 L).powerset.filter Finset.Nonempty,
    ((-1 : ℝ) ^ (u.card + 1)) * combinedOp N x χ u f z

/-- Definitional unfolding of `KernelMultilevel.multilevelApprox`. -/
theorem multilevelApprox_def (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (L : ℕ) (f : Ω → ℝ) :
    multilevelApprox N x χ L f = fun z ↦
      ∑ u ∈ (Finset.Icc 1 L).powerset.filter Finset.Nonempty,
        ((-1 : ℝ) ^ (u.card + 1)) * combinedOp N x χ u f z := rfl

/-- Pointwise evaluation of `KernelMultilevel.multilevelApprox`. -/
@[simp, grind =]
theorem multilevelApprox_apply (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (L : ℕ) (f : Ω → ℝ) (z : Ω) :
    multilevelApprox N x χ L f z =
      ∑ u ∈ (Finset.Icc 1 L).powerset.filter Finset.Nonempty,
        ((-1 : ℝ) ^ (u.card + 1)) * combinedOp N x χ u f z := rfl

/-- Base case `L = 0` of `KernelMultilevel.multilevelApprox`. -/
@[simp, grind =]
theorem multilevelApprox_zero (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (f : Ω → ℝ) :
    multilevelApprox N x χ 0 f = 0 := by
  ext z
  rw [multilevelApprox_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hmem := Finset.mem_filter.mp hu
  have hsub : u ⊆ Finset.Icc 1 0 := Finset.mem_powerset.mp hmem.1
  obtain ⟨j, hj⟩ := hmem.2
  have := Finset.mem_Icc.mp (hsub hj)
  omega

private theorem sum_powerset_nonempty_Icc_succ (L : ℕ) (F : Finset ℕ → ℝ) :
    ∑ u ∈ (Finset.Icc 1 (L + 1)).powerset.filter Finset.Nonempty, F u =
      (∑ u ∈ (Finset.Icc 1 L).powerset.filter Finset.Nonempty, F u) +
        F {L + 1} +
        ∑ u ∈ (Finset.Icc 1 L).powerset.filter Finset.Nonempty, F (insert (L + 1) u) := by
  let P0 := (Finset.Icc 1 L).powerset.filter Finset.Nonempty
  let P1 := (Finset.Icc 1 (L + 1)).powerset.filter Finset.Nonempty
  have hnot_mem : ∀ u ∈ P0, L + 1 ∉ u := by
    intro u hu hm
    have hsub : u ⊆ Finset.Icc 1 L :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
    have hle := (Finset.mem_Icc.mp (hsub hm)).2
    omega
  -- Step 1: decompose `P1` into `P0`, `{L + 1}`, and `insert (L + 1) '' P0`.
  have hP1_eq : P1 = P0 ∪ ({ {L + 1} } ∪ P0.image (insert (L + 1))) := by
    ext u
    simp only [P1, P0, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hne⟩
      by_cases hm : L + 1 ∈ u
      · by_cases hsing : u = {L + 1}
        · exact Or.inr (Or.inl hsing)
        · right; right
          refine ⟨u.erase (L + 1), ⟨⟨?_, ?_⟩, ?_⟩⟩
          · intro j hj
            have hj_u : j ∈ u := Finset.mem_of_mem_erase hj
            have hj_ne : j ≠ L + 1 := Finset.ne_of_mem_erase hj
            have hj_icc := Finset.mem_Icc.mp (hsub hj_u)
            exact Finset.mem_Icc.mpr ⟨hj_icc.1, by omega⟩
          · obtain ⟨j, hj_u, hj_ne⟩ : ∃ j ∈ u, j ≠ L + 1 := by
              by_contra hall
              push Not at hall
              apply hsing
              ext j
              simp only [Finset.mem_singleton]
              exact ⟨fun hj ↦ hall j hj, fun hj ↦ hj ▸ hm⟩
            exact ⟨j, Finset.mem_erase.mpr ⟨hj_ne, hj_u⟩⟩
          · exact Finset.insert_erase hm
      · left
        refine ⟨fun j hj ↦ ?_, hne⟩
        have hj_icc := Finset.mem_Icc.mp (hsub hj)
        have hj_ne : j ≠ L + 1 := fun h ↦ hm (h ▸ hj)
        exact Finset.mem_Icc.mpr ⟨hj_icc.1, by omega⟩
    · rintro (⟨hsub, hne⟩ | rfl | ⟨v, ⟨hsub, _⟩, rfl⟩)
      · refine ⟨fun j hj ↦ ?_, hne⟩
        have hj_icc := Finset.mem_Icc.mp (hsub hj)
        exact Finset.mem_Icc.mpr ⟨hj_icc.1, Nat.le_succ_of_le hj_icc.2⟩
      · refine ⟨fun j hj ↦ ?_, Finset.singleton_nonempty (L + 1)⟩
        rw [Finset.mem_singleton.mp hj]
        exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      · refine ⟨fun j hj ↦ ?_, Finset.insert_nonempty (L + 1) v⟩
        rcases Finset.mem_insert.mp hj with rfl | hjv
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · have hj_icc := Finset.mem_Icc.mp (hsub hjv)
          exact Finset.mem_Icc.mpr ⟨hj_icc.1, Nat.le_succ_of_le hj_icc.2⟩
  -- Step 2: verify pairwise disjointness of the three pieces and injectivity of `insert (L + 1)`.
  have hdisj1 : Disjoint P0 ({ {L + 1} } ∪ P0.image (insert (L + 1))) := by
    rw [Finset.disjoint_left]
    intro u hu hmem
    rcases Finset.mem_union.mp hmem with hsing | himg
    · rw [Finset.mem_singleton] at hsing
      subst hsing
      exact hnot_mem {L + 1} hu (Finset.mem_singleton_self _)
    · rcases Finset.mem_image.mp himg with ⟨v, _, rfl⟩
      exact hnot_mem (insert (L + 1) v) hu (Finset.mem_insert_self _ _)
  have hdisj2 : Disjoint ({ {L + 1} } : Finset (Finset ℕ)) (P0.image (insert (L + 1))) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨v, hv, heq⟩
    have hv_not : L + 1 ∉ v := hnot_mem v hv
    have hcard : (insert (L + 1) v).card = v.card + 1 := Finset.card_insert_of_notMem hv_not
    have hne_v : v.Nonempty := (Finset.mem_filter.mp hv).2
    have hpos : 0 < v.card := hne_v.card_pos
    have hcard1 : ({L + 1} : Finset ℕ).card = 1 := Finset.card_singleton (L + 1)
    rw [← heq] at hcard1
    omega
  have hinj : Set.InjOn (insert (L + 1)) (P0 : Set (Finset ℕ)) := by
    intro u hu v hv heq
    have hu_not : L + 1 ∉ u := hnot_mem u hu
    have hv_not : L + 1 ∉ v := hnot_mem v hv
    ext j
    by_cases hj : j = L + 1
    · subst hj
      exact ⟨fun h ↦ absurd h hu_not, fun h ↦ absurd h hv_not⟩
    · have hmem : j ∈ insert (L + 1) u ↔ j ∈ insert (L + 1) v := by rw [heq]
      simpa [hj] using hmem
  -- Step 3: split the sum over the disjoint union.
  change ∑ u ∈ P1, F u = (∑ u ∈ P0, F u) + F {L + 1} + ∑ u ∈ P0, F (insert (L + 1) u)
  rw [hP1_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
    Finset.sum_image hinj, ← add_assoc]

/-- **Kempf–Wendland Representation Theorem** (*Numer. Math.* 154 (2023), Lemma 2.2):
the recursive multilevel residual interpolant `f_L` equals the closed-form alternating-sign
combination of combined operators `∑_{∅ ≠ u ⊆ {1, …, L}} (-1)^{|u| + 1} s_u(f)`. -/
theorem multilevelResidual_eq_multilevelApprox (N : ℕ → ℕ) (x : ∀ i, Fin (N i) → Ω)
    (χ : ∀ i, Fin (N i) → Ω → ℝ) (L : ℕ) (f : Ω → ℝ) :
    multilevelResidual N x χ L f = multilevelApprox N x χ L f := by
  induction L with
  | zero =>
    rw [multilevelResidual_zero, multilevelApprox_zero]
  | succ L ih =>
    ext z
    rw [multilevelResidual_succ, Pi.add_apply, ih,
      levelInterp_sub, multilevelApprox_apply, multilevelApprox_apply,
      sum_powerset_nonempty_Icc_succ]
    -- Step 1: evaluate the singleton `{L + 1}` term.
    have hsing :
        ((-1 : ℝ) ^ (({L + 1} : Finset ℕ).card + 1)) * combinedOp N x χ {L + 1} f z =
          levelInterp N x χ (L + 1) f z := by
      rw [combinedOp_singleton, Finset.card_singleton]
      norm_num
    -- Step 2: push `s_{L + 1}` inside `A_L(f)` using linearity and `combinedOp_insert_max`.
    have hlin :
        levelInterp N x χ (L + 1) (multilevelApprox N x χ L f) z =
          ∑ u ∈ (Finset.Icc 1 L).powerset.filter Finset.Nonempty,
            ((-1 : ℝ) ^ (u.card + 1)) * combinedOp N x χ (insert (L + 1) u) f z := by
      simp only [multilevelApprox_def]
      rw [levelInterp_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hfu :
          (fun w ↦ ((-1 : ℝ) ^ (u.card + 1)) * combinedOp N x χ u f w) =
            ((-1 : ℝ) ^ (u.card + 1)) • combinedOp N x χ u f := rfl
      rw [hfu, levelInterp_smul, Pi.smul_apply, smul_eq_mul]
      have hne : u.Nonempty := (Finset.mem_filter.mp hu).2
      have hsub : u ⊆ Finset.Icc 1 L :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
      rw [combinedOp_insert_max N x χ hne hsub f]
    -- Step 3: flip the alternating sign upon inserting `L + 1`.
    have hins_sum :
        (∑ u ∈ (Finset.Icc 1 L).powerset.filter Finset.Nonempty,
          ((-1 : ℝ) ^ ((insert (L + 1) u).card + 1)) *
            combinedOp N x χ (insert (L + 1) u) f z) =
          -(∑ u ∈ (Finset.Icc 1 L).powerset.filter Finset.Nonempty,
            ((-1 : ℝ) ^ (u.card + 1)) * combinedOp N x χ (insert (L + 1) u) f z) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hsub : u ⊆ Finset.Icc 1 L :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
      have hnot : L + 1 ∉ u := fun hm ↦ by
        have hle := (Finset.mem_Icc.mp (hsub hm)).2
        omega
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    rw [hsing, hins_sum, ← hlin]
    ring

/-- For a nonempty level subset `u`, `combinedOp N x χ u f` lies in the local approximation space
of the finest level `max u` whenever the basis functions at level `max u` lie in that space. -/
theorem combinedOp_mem_localApproxSpace (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ) {u : Finset ℕ} (hu : u.Nonempty)
    (hχ : ∀ k : Fin (N (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)),
      χ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩) k ∈
        localApproxSpace (Φ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
          (x (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)))
    (f : Ω → ℝ) :
    combinedOp N x χ u f ∈
      localApproxSpace (Φ (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩))
        (x (u.orderEmbOfFin rfl ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩)) := by
  let idx_last : Fin u.card := ⟨u.card - 1, Nat.sub_lt hu.card_pos zero_lt_one⟩
  let i_last : ℕ := u.orderEmbOfFin rfl idx_last
  have hfun :
      combinedOp N x χ u f =
        ∑ k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)),
          (pathCoeff x χ u k *
            f (x (u.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) (k ⟨0, hu.card_pos⟩))) •
            χ i_last (k idx_last) := by
    ext z
    simp [combinedOp_def, hu, idx_last, i_last, mul_assoc]
  rw [hfun]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hχ (k idx_last))

/-- Every `L`-level approximation `multilevelApprox N x χ L f` lies in the joint multilevel kernel
approximation space `⨆ i ∈ Finset.Icc 1 L, localApproxSpace (Φ i) (x i)`. -/
theorem multilevelApprox_mem_iSup (Φ : ℕ → Ω → Ω → ℝ) (N : ℕ → ℕ)
    (x : ∀ i, Fin (N i) → Ω) (χ : ∀ i, Fin (N i) → Ω → ℝ) (L : ℕ)
    (hχ : ∀ i ∈ Finset.Icc 1 L, ∀ k : Fin (N i), χ i k ∈ localApproxSpace (Φ i) (x i))
    (f : Ω → ℝ) :
    multilevelApprox N x χ L f ∈ ⨆ i ∈ Finset.Icc 1 L, localApproxSpace (Φ i) (x i) := by
  have hfun :
      multilevelApprox N x χ L f =
        ∑ u ∈ (Finset.Icc 1 L).powerset.filter Finset.Nonempty,
          ((-1 : ℝ) ^ (u.card + 1)) • combinedOp N x χ u f := by
    ext z
    simp [multilevelApprox_apply]
  rw [hfun]
  refine Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _ ?_
  have hne : u.Nonempty := (Finset.mem_filter.mp hu).2
  have hsub : u ⊆ Finset.Icc 1 L :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
  let idx_last : Fin u.card := ⟨u.card - 1, Nat.sub_lt hne.card_pos zero_lt_one⟩
  let i_last : ℕ := u.orderEmbOfFin rfl idx_last
  have hi_mem : i_last ∈ Finset.Icc 1 L :=
    hsub (Finset.orderEmbOfFin_mem u rfl idx_last)
  have hmem_loc : combinedOp N x χ u f ∈ localApproxSpace (Φ i_last) (x i_last) :=
    combinedOp_mem_localApproxSpace Φ N x χ hne (hχ i_last hi_mem) f
  exact le_biSup (fun i ↦ localApproxSpace (Φ i) (x i)) hi_mem hmem_loc

end MultilevelOperators

end KernelMultilevel
